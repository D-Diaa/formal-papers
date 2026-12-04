/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Quasiconvexity, Uniqueness of Extrema, and One-Dimensional Unimodality

Foundational theory of strictly quasiconvex and strictly quasiconcave functions on ordered modules,
global uniqueness and local-to-global optimality on real vector and topological vector spaces,
one-dimensional turning-point and derivative-sign unimodality criteria, root localization, and
separation witnesses:

1. **Strict quasiconvexity and strict quasiconcavity**: definitions
   (`PaperLib.Convex.StrictQuasiconvexOn`, `PaperLib.Convex.StrictQuasiconcaveOn`), definitional
   and `grind` characterizations, linear-order `max`/`min` equivalences, order duality, domain
   convexity, relaxation to `QuasiconvexOn` / `QuasiconcaveOn`, preservation under strictly
   monotone and strictly antitone post-composition, and sufficient criteria from strict
   convexity/concavity and strict monotonicity/antitonicity.
2. **Uniqueness and local-to-global optimality**: strict suboptimality away from a global
   maximizer (`PaperLib.Convex.StrictQuasiconcaveOn.lt_of_isMaxOn`), uniqueness of global
   maximizers (`PaperLib.Convex.StrictQuasiconcaveOn.eq_of_isMaxOn`,
   `PaperLib.Convex.StrictQuasiconcaveOn.existsUnique_isMaxOn_of_isMaxOn`), local-to-global
   maximality on real topological vector spaces
   (`PaperLib.Convex.StrictQuasiconcaveOn.isMaxOn_of_isLocalMaxOn`), and the dual minimization
   results for `PaperLib.Convex.StrictQuasiconvexOn`.
3. **One-dimensional turning-point and derivative-sign unimodality**: strict quasiconcavity and
   unique global maximality (including truncated upper-bounded domains `s ∩ Set.Iic xmax`) for
   functions increasing up to a turning point `x₀` and decreasing beyond `x₀`, first-derivative
   sign criteria on `(0, ∞)` and `[0, ∞)`, and existence, uniqueness, and sign separation of roots
   for continuous strictly decreasing functions on `(0, ∞)`.
4. **Separation and sharpness examples**: `x ↦ x * Real.exp (-x)` as a strictly quasiconcave
   non-concave example on `[0, ∞)`, and `fun _ ↦ (1 : ℝ)` as a quasiconcave
   non-strictly-quasiconcave sharpness example on `[0, ∞)`.

## Main declarations

* Definitions & API: `PaperLib.Convex.StrictQuasiconvexOn`,
  `PaperLib.Convex.strictQuasiconvexOn_def`, `PaperLib.Convex.strictQuasiconvexOn_iff`,
  `PaperLib.Convex.strictQuasiconvexOn_iff_lt_max`, `PaperLib.Convex.StrictQuasiconcaveOn`,
  `PaperLib.Convex.strictQuasiconcaveOn_def`, `PaperLib.Convex.strictQuasiconcaveOn_iff`,
  `PaperLib.Convex.strictQuasiconcaveOn_iff_min_lt`, `PaperLib.Convex.StrictQuasiconvexOn.dual`,
  `PaperLib.Convex.StrictQuasiconcaveOn.dual`, `PaperLib.Convex.StrictQuasiconvexOn.convex`,
  `PaperLib.Convex.StrictQuasiconcaveOn.convex`,
  `PaperLib.Convex.StrictQuasiconvexOn.toQuasiconvexOn`,
  `PaperLib.Convex.StrictQuasiconcaveOn.toQuasiconcaveOn`,
  `PaperLib.Convex.StrictQuasiconvexOn.strictMono_comp`,
  `PaperLib.Convex.StrictQuasiconvexOn.strictAnti_comp`,
  `PaperLib.Convex.StrictQuasiconcaveOn.strictMono_comp`,
  `PaperLib.Convex.StrictQuasiconcaveOn.strictAnti_comp`,
  `PaperLib.Convex.StrictConvexOn.strictQuasiconvexOn`,
  `PaperLib.Convex.StrictConcaveOn.strictQuasiconcaveOn`,
  `PaperLib.Convex.StrictMonoOn.strictQuasiconcaveOn`,
  `PaperLib.Convex.StrictAntiOn.strictQuasiconcaveOn`.
* Optimality & uniqueness: `PaperLib.Convex.StrictQuasiconcaveOn.lt_of_isMaxOn`,
  `PaperLib.Convex.StrictQuasiconcaveOn.eq_of_isMaxOn`,
  `PaperLib.Convex.StrictQuasiconcaveOn.existsUnique_isMaxOn_of_isMaxOn`,
  `PaperLib.Convex.StrictQuasiconcaveOn.isMaxOn_of_isLocalMaxOn`,
  `PaperLib.Convex.StrictQuasiconvexOn.gt_of_isMinOn`,
  `PaperLib.Convex.StrictQuasiconvexOn.eq_of_isMinOn`,
  `PaperLib.Convex.StrictQuasiconvexOn.existsUnique_isMinOn_of_isMinOn`,
  `PaperLib.Convex.StrictQuasiconvexOn.isMinOn_of_isLocalMinOn`.
* One-dimensional unimodality & roots:
  `PaperLib.Convex.strictQuasiconcaveOn_of_strictMonoOn_strictAntiOn`,
  `PaperLib.Convex.isMaxOn_of_strictMonoOn_strictAntiOn`,
  `PaperLib.Convex.isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn`,
  `PaperLib.Convex.existsUnique_isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn`,
  `PaperLib.Convex.strictMonoOn_Ioc_of_deriv_pos`,
  `PaperLib.Convex.strictMonoOn_Icc_of_deriv_pos`,
  `PaperLib.Convex.strictAntiOn_Ici_of_deriv_neg`,
  `PaperLib.Convex.strictQuasiconcaveOn_Ioi_of_deriv_sign`,
  `PaperLib.Convex.isMaxOn_Ioi_of_deriv_sign`,
  `PaperLib.Convex.existsUnique_isMaxOn_Ioi_of_deriv_sign`,
  `PaperLib.Convex.strictQuasiconcaveOn_Ici_of_deriv_sign`,
  `PaperLib.Convex.isMaxOn_Ici_of_deriv_sign`,
  `PaperLib.Convex.existsUnique_isMaxOn_Ici_of_deriv_sign`,
  `PaperLib.Convex.isMaxOn_Icc_of_deriv_sign`,
  `PaperLib.Convex.existsUnique_isMaxOn_Icc_of_deriv_sign`,
  `PaperLib.Convex.existsUnique_root_Ioi_of_strictAntiOn`,
  `PaperLib.Convex.existsUnique_root_Ioi_of_strictAntiOn_with_sign`.
* Separation & sharpness examples: `PaperLib.Convex.strictQuasiconcaveOn_id_mul_exp_neg`,
  `PaperLib.Convex.existsUnique_isMaxOn_id_mul_exp_neg`,
  `PaperLib.Convex.not_concaveOn_id_mul_exp_neg`,
  `PaperLib.Convex.strictQuasiconcaveOn_not_concaveOn_id_mul_exp_neg`,
  `PaperLib.Convex.quasiconcaveOn_const_one`,
  `PaperLib.Convex.not_strictQuasiconcaveOn_const_one`,
  `PaperLib.Convex.quasiconcaveOn_not_strictQuasiconcaveOn_const_one`.
-/

public section

open Filter Function OrderDual Set
open scoped Topology

namespace PaperLib.Convex

/-! ### 1. Strict quasiconvexity and strict quasiconcavity -/

section OrderedSemiring

/-- A function `f : E → β` is *strictly quasiconvex* on `s` with scalars `𝕜` if `s` is `𝕜`-convex
and for any distinct `x, y ∈ s` and `0 < a, b` with `a + b = 1`, `f (a • x + b • y)` is strictly
less than `f x` or `f y`. -/
@[expose]
def StrictQuasiconvexOn (𝕜 : Type*) {E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Preorder β] (s : Set E) (f : E → β) : Prop :=
  Convex 𝕜 s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
      f (a • x + b • y) < f x ∨ f (a • x + b • y) < f y

/-- Definitional equality for `PaperLib.Convex.StrictQuasiconvexOn`. -/
theorem strictQuasiconvexOn_def (𝕜 : Type*) {E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Preorder β] (s : Set E) (f : E → β) :
    StrictQuasiconvexOn 𝕜 s f =
      (Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
          f (a • x + b • y) < f x ∨ f (a • x + b • y) < f y) :=
  rfl

/-- A function `f : E → β` is *strictly quasiconcave* on `s` with scalars `𝕜` if `s` is `𝕜`-convex
and for any distinct `x, y ∈ s` and `0 < a, b` with `a + b = 1`, `f (a • x + b • y)` is strictly
greater than `f x` or `f y`. -/
@[expose]
def StrictQuasiconcaveOn (𝕜 : Type*) {E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Preorder β] (s : Set E) (f : E → β) : Prop :=
  Convex 𝕜 s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
      f x < f (a • x + b • y) ∨ f y < f (a • x + b • y)

/-- Definitional equality for `PaperLib.Convex.StrictQuasiconcaveOn`. -/
theorem strictQuasiconcaveOn_def (𝕜 : Type*) {E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Preorder β] (s : Set E) (f : E → β) :
    StrictQuasiconcaveOn 𝕜 s f =
      (Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
          f x < f (a • x + b • y) ∨ f y < f (a • x + b • y)) :=
  rfl

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [Preorder β]

/-- Equivalence characterization of `PaperLib.Convex.StrictQuasiconvexOn`. -/
@[grind =]
theorem strictQuasiconvexOn_iff {s : Set E} {f : E → β} :
    StrictQuasiconvexOn 𝕜 s f ↔
      Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
          f (a • x + b • y) < f x ∨ f (a • x + b • y) < f y :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Convex.StrictQuasiconcaveOn`. -/
@[grind =]
theorem strictQuasiconcaveOn_iff {s : Set E} {f : E → β} :
    StrictQuasiconcaveOn 𝕜 s f ↔
      Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
          f x < f (a • x + b • y) ∨ f y < f (a • x + b • y) :=
  Iff.rfl

/-- Order duality: `f` is strictly quasiconvex on `s` if and only if `toDual ∘ f` is strictly
quasiconcave on `s`. -/
theorem StrictQuasiconvexOn.dual {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn 𝕜 s f) : StrictQuasiconcaveOn 𝕜 s (toDual ∘ f) :=
  hf

/-- Order duality: `f` is strictly quasiconcave on `s` if and only if `toDual ∘ f` is strictly
quasiconvex on `s`. -/
theorem StrictQuasiconcaveOn.dual {s : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn 𝕜 s f) : StrictQuasiconvexOn 𝕜 s (toDual ∘ f) :=
  hf

/-- The domain of a strictly quasiconvex function is convex. -/
theorem StrictQuasiconvexOn.convex {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn 𝕜 s f) : Convex 𝕜 s :=
  hf.1

/-- The domain of a strictly quasiconcave function is convex. -/
theorem StrictQuasiconcaveOn.convex {s : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn 𝕜 s f) : Convex 𝕜 s :=
  hf.1

/-- Restricting a strictly quasiconvex function to a convex subset preserves strict
quasiconvexity. -/
theorem StrictQuasiconvexOn.mono {s t : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn 𝕜 s f) (hts : t ⊆ s) (ht : Convex 𝕜 t) :
    StrictQuasiconvexOn 𝕜 t f :=
  ⟨ht, fun _ hx _ hy ↦ hf.2 (hts hx) (hts hy)⟩

/-- Restricting a strictly quasiconcave function to a convex subset preserves strict
quasiconcavity. -/
theorem StrictQuasiconcaveOn.mono {s t : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn 𝕜 s f) (hts : t ⊆ s) (ht : Convex 𝕜 t) :
    StrictQuasiconcaveOn 𝕜 t f :=
  hf.dual.mono hts ht

/-- Congruence of `StrictQuasiconvexOn` along functions agreeing on `s`. -/
theorem StrictQuasiconvexOn.congr {s : Set E} {f g : E → β}
    (hf : StrictQuasiconvexOn 𝕜 s f) (hfg : EqOn f g s) : StrictQuasiconvexOn 𝕜 s g := by
  refine ⟨hf.convex, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ s := hf.convex hx hy ha.le hb.le hab
  simpa only [← hfg hx, ← hfg hy, ← hfg hmem] using hf.2 hx hy hxy ha hb hab

/-- Congruence of `StrictQuasiconcaveOn` along functions agreeing on `s`. -/
theorem StrictQuasiconcaveOn.congr {s : Set E} {f g : E → β}
    (hf : StrictQuasiconcaveOn 𝕜 s f) (hfg : EqOn f g s) : StrictQuasiconcaveOn 𝕜 s g :=
  hf.dual.congr hfg

end OrderedSemiring

section LinearOrderCodomain

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [LinearOrder β]

/-- Characterization of `StrictQuasiconvexOn` into a linear order in terms of
`< max (f x) (f y)`. -/
theorem strictQuasiconvexOn_iff_lt_max {s : Set E} {f : E → β} :
    StrictQuasiconvexOn 𝕜 s f ↔
      Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
          f (a • x + b • y) < max (f x) (f y) := by
  simp only [strictQuasiconvexOn_iff, lt_max_iff]

/-- Characterization of `StrictQuasiconcaveOn` into a linear order in terms of
`min (f x) (f y) <`. -/
theorem strictQuasiconcaveOn_iff_min_lt {s : Set E} {f : E → β} :
    StrictQuasiconcaveOn 𝕜 s f ↔
      Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
          min (f x) (f y) < f (a • x + b • y) := by
  simp only [strictQuasiconcaveOn_iff, min_lt_iff]

/-- A strictly quasiconvex function into a linear order lies strictly below `max (f x) (f y)` on
the open segment between distinct points `x, y ∈ s`. -/
theorem StrictQuasiconvexOn.lt_on_openSegment {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn 𝕜 s f) {x y z : E} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hz : z ∈ openSegment 𝕜 x y) : f z < max (f x) (f y) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  exact (strictQuasiconvexOn_iff_lt_max.mp hf).2 hx hy hxy ha hb hab

/-- A strictly quasiconcave function into a linear order lies strictly above `min (f x) (f y)` on
the open segment between distinct points `x, y ∈ s`. -/
theorem StrictQuasiconcaveOn.lt_on_openSegment {s : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn 𝕜 s f) {x y z : E} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hz : z ∈ openSegment 𝕜 x y) : min (f x) (f y) < f z :=
  hf.dual.lt_on_openSegment hx hy hxy hz

end LinearOrderCodomain

section ModuleWeakening

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Preorder β]

/-- Every strictly quasiconvex function is quasiconvex. -/
theorem StrictQuasiconvexOn.toQuasiconvexOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn 𝕜 s f) : QuasiconvexOn 𝕜 s f := by
  classical
  intro r x hx y hy a b ha hb hab
  refine ⟨hf.convex hx.1 hy.1 ha hb hab, ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_add] at hab
    subst hab
    simpa using hy.2
  · have ha_pos : 0 < a := lt_of_le_of_ne ha ha0.symm
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [add_zero] at hab
      subst hab
      simpa using hx.2
    · have hb_pos : 0 < b := lt_of_le_of_ne hb hb0.symm
      rcases eq_or_ne x y with rfl | hxy
      · rw [_root_.Convex.combo_self hab]
        exact hx.2
      · rcases hf.2 hx.1 hy.1 hxy ha_pos hb_pos hab with hlt | hlt
        · exact (hlt.trans_le hx.2).le
        · exact (hlt.trans_le hy.2).le

/-- Every strictly quasiconcave function is quasiconcave. -/
theorem StrictQuasiconcaveOn.toQuasiconcaveOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn 𝕜 s f) : QuasiconcaveOn 𝕜 s f :=
  hf.dual.toQuasiconvexOn

end ModuleWeakening

section Composition

variable {𝕜 E β γ : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [Preorder β] [Preorder γ]

/-- Post-composition of a strictly quasiconvex function with a map strictly monotone on its image
is strictly quasiconvex. -/
theorem StrictQuasiconvexOn.strictMonoOn_comp {s : Set E} {f : E → β} {g : β → γ}
    (hf : StrictQuasiconvexOn 𝕜 s f) (hg : StrictMonoOn g (f '' s)) :
    StrictQuasiconvexOn 𝕜 s (g ∘ f) := by
  refine ⟨hf.convex, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ s := hf.convex hx hy ha.le hb.le hab
  rcases hf.2 hx hy hxy ha hb hab with hlt | hlt
  · exact Or.inl (hg (mem_image_of_mem f hmem) (mem_image_of_mem f hx) hlt)
  · exact Or.inr (hg (mem_image_of_mem f hmem) (mem_image_of_mem f hy) hlt)

/-- Post-composition of a strictly quasiconvex function with a map strictly antitone on its image
is strictly quasiconcave. -/
theorem StrictQuasiconvexOn.strictAntiOn_comp {s : Set E} {f : E → β} {g : β → γ}
    (hf : StrictQuasiconvexOn 𝕜 s f) (hg : StrictAntiOn g (f '' s)) :
    StrictQuasiconcaveOn 𝕜 s (g ∘ f) :=
  hf.strictMonoOn_comp (γ := γᵒᵈ) hg

/-- Post-composition of a strictly quasiconcave function with a map strictly monotone on its image
is strictly quasiconcave. -/
theorem StrictQuasiconcaveOn.strictMonoOn_comp {s : Set E} {f : E → β} {g : β → γ}
    (hf : StrictQuasiconcaveOn 𝕜 s f) (hg : StrictMonoOn g (f '' s)) :
    StrictQuasiconcaveOn 𝕜 s (g ∘ f) :=
  hf.dual.strictMonoOn_comp hg.dual

/-- Post-composition of a strictly quasiconcave function with a map strictly antitone on its image
is strictly quasiconvex. -/
theorem StrictQuasiconcaveOn.strictAntiOn_comp {s : Set E} {f : E → β} {g : β → γ}
    (hf : StrictQuasiconcaveOn 𝕜 s f) (hg : StrictAntiOn g (f '' s)) :
    StrictQuasiconvexOn 𝕜 s (g ∘ f) :=
  hf.dual.strictAntiOn_comp hg.dual

/-- Post-composition of a strictly quasiconvex function with a strictly monotone map is strictly
quasiconvex. -/
theorem StrictQuasiconvexOn.strictMono_comp {s : Set E} {f : E → β} {g : β → γ}
    (hf : StrictQuasiconvexOn 𝕜 s f) (hg : StrictMono g) :
    StrictQuasiconvexOn 𝕜 s (g ∘ f) :=
  hf.strictMonoOn_comp (hg.strictMonoOn _)

/-- Post-composition of a strictly quasiconvex function with a strictly antitone map is strictly
quasiconcave. -/
theorem StrictQuasiconvexOn.strictAnti_comp {s : Set E} {f : E → β} {g : β → γ}
    (hf : StrictQuasiconvexOn 𝕜 s f) (hg : StrictAnti g) :
    StrictQuasiconcaveOn 𝕜 s (g ∘ f) :=
  hf.strictAntiOn_comp (hg.strictAntiOn _)

/-- Post-composition of a strictly quasiconcave function with a strictly monotone map is strictly
quasiconcave. -/
theorem StrictQuasiconcaveOn.strictMono_comp {s : Set E} {f : E → β} {g : β → γ}
    (hf : StrictQuasiconcaveOn 𝕜 s f) (hg : StrictMono g) :
    StrictQuasiconcaveOn 𝕜 s (g ∘ f) :=
  hf.strictMonoOn_comp (hg.strictMonoOn _)

/-- Post-composition of a strictly quasiconcave function with a strictly antitone map is strictly
quasiconvex. -/
theorem StrictQuasiconcaveOn.strictAnti_comp {s : Set E} {f : E → β} {g : β → γ}
    (hf : StrictQuasiconcaveOn 𝕜 s f) (hg : StrictAnti g) :
    StrictQuasiconvexOn 𝕜 s (g ∘ f) :=
  hf.strictAntiOn_comp (hg.strictAntiOn _)

end Composition

section Negation

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]

/-- Pointwise negation converts a strictly quasiconvex function into a strictly quasiconcave
function. -/
theorem StrictQuasiconvexOn.neg {s : Set E} {f : E → β} (hf : StrictQuasiconvexOn 𝕜 s f) :
    StrictQuasiconcaveOn 𝕜 s (-f) :=
  hf.strictAnti_comp fun _ _ h ↦ neg_lt_neg h

/-- Pointwise negation converts a strictly quasiconcave function into a strictly quasiconvex
function. -/
theorem StrictQuasiconcaveOn.neg {s : Set E} {f : E → β} (hf : StrictQuasiconcaveOn 𝕜 s f) :
    StrictQuasiconvexOn 𝕜 s (-f) :=
  hf.strictAnti_comp fun _ _ h ↦ neg_lt_neg h

end Negation

section StrictConvexAndMonotone

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]

/-- Every strictly convex function into a linearly ordered module with monotone positive scalar
multiplication is strictly quasiconvex. -/
theorem StrictConvexOn.strictQuasiconvexOn [AddCommMonoid E] [SMul 𝕜 E]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β]
    {s : Set E} {f : E → β} (hf : StrictConvexOn 𝕜 s f) : StrictQuasiconvexOn 𝕜 s f := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt : f (a • x + b • y) < a • f x + b • f y := hf.2 hx hy hxy ha hb hab
  rcases le_total (f x) (f y) with hfx | hfy
  · have hle : a • f x + b • f y ≤ f y := by
      calc
        a • f x + b • f y ≤ a • f y + b • f y := by gcongr
        _ = f y := _root_.Convex.combo_self hab (f y)
    exact Or.inr (hlt.trans_le hle)
  · have hle : a • f x + b • f y ≤ f x := by
      calc
        a • f x + b • f y ≤ a • f x + b • f x := by gcongr
        _ = f x := _root_.Convex.combo_self hab (f x)
    exact Or.inl (hlt.trans_le hle)

/-- Every strictly concave function into a linearly ordered module with monotone positive scalar
multiplication is strictly quasiconcave. -/
theorem StrictConcaveOn.strictQuasiconcaveOn [AddCommMonoid E] [SMul 𝕜 E]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β]
    {s : Set E} {f : E → β} (hf : StrictConcaveOn 𝕜 s f) : StrictQuasiconcaveOn 𝕜 s f :=
  StrictConvexOn.strictQuasiconvexOn hf.dual

section OrderedDomain

variable [AddCommMonoid E] [LinearOrder E] [IsOrderedCancelAddMonoid E] [Module 𝕜 E]
  [PosSMulStrictMono 𝕜 E] [Preorder β] {s : Set E} {f : E → β}

/-- A strictly monotone function on a convex subset of a linearly ordered module is strictly
quasiconvex. -/
theorem StrictMonoOn.strictQuasiconvexOn (hf : StrictMonoOn f s) (hs : Convex 𝕜 s) :
    StrictQuasiconvexOn 𝕜 s f := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ s := hs hx hy ha.le hb.le hab
  rcases hxy.lt_or_gt with hlt | hlt
  · have hlt' : a • x + b • y < y := by
      calc
        a • x + b • y < a • y + b • y :=
          add_lt_add_left (smul_lt_smul_of_pos_left hlt ha) (b • y)
        _ = y := _root_.Convex.combo_self hab y
    exact Or.inr (hf hmem hy hlt')
  · have hlt' : a • x + b • y < x := by
      calc
        a • x + b • y < a • x + b • x :=
          add_lt_add_right (smul_lt_smul_of_pos_left hlt hb) (a • x)
        _ = x := _root_.Convex.combo_self hab x
    exact Or.inl (hf hmem hx hlt')

/-- A strictly monotone function on a convex subset of a linearly ordered module is strictly
quasiconcave. -/
theorem StrictMonoOn.strictQuasiconcaveOn (hf : StrictMonoOn f s) (hs : Convex 𝕜 s) :
    StrictQuasiconcaveOn 𝕜 s f := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ s := hs hx hy ha.le hb.le hab
  rcases hxy.lt_or_gt with hlt | hlt
  · have hlt' : x < a • x + b • y := by
      calc
        x = a • x + b • x := (_root_.Convex.combo_self hab x).symm
        _ < a • x + b • y := add_lt_add_right (smul_lt_smul_of_pos_left hlt hb) (a • x)
    exact Or.inl (hf hx hmem hlt')
  · have hlt' : y < a • x + b • y := by
      calc
        y = a • y + b • y := (_root_.Convex.combo_self hab y).symm
        _ < a • x + b • y := add_lt_add_left (smul_lt_smul_of_pos_left hlt ha) (b • y)
    exact Or.inr (hf hy hmem hlt')

/-- A strictly antitone function on a convex subset of a linearly ordered module is strictly
quasiconvex. -/
theorem StrictAntiOn.strictQuasiconvexOn (hf : StrictAntiOn f s) (hs : Convex 𝕜 s) :
    StrictQuasiconvexOn 𝕜 s f :=
  StrictMonoOn.strictQuasiconcaveOn (f := toDual ∘ f) (fun _ ha _ hb hab ↦ hf ha hb hab) hs

/-- A strictly antitone function on a convex subset of a linearly ordered module is strictly
quasiconcave. -/
theorem StrictAntiOn.strictQuasiconcaveOn (hf : StrictAntiOn f s) (hs : Convex 𝕜 s) :
    StrictQuasiconcaveOn 𝕜 s f :=
  StrictMonoOn.strictQuasiconvexOn (f := toDual ∘ f) (fun _ ha _ hb hab ↦ hf ha hb hab) hs

/-- A globally strictly monotone function on a linearly ordered module is strictly quasiconvex. -/
theorem StrictMono.strictQuasiconvexOn (hf : StrictMono f) : StrictQuasiconvexOn 𝕜 univ f :=
  StrictMonoOn.strictQuasiconvexOn (hf.strictMonoOn univ) convex_univ

/-- A globally strictly antitone function on a linearly ordered module is strictly quasiconvex. -/
theorem StrictAnti.strictQuasiconvexOn (hf : StrictAnti f) : StrictQuasiconvexOn 𝕜 univ f :=
  StrictAntiOn.strictQuasiconvexOn (hf.strictAntiOn univ) convex_univ

/-- A globally strictly monotone function on a linearly ordered module is strictly quasiconcave. -/
theorem StrictMono.strictQuasiconcaveOn (hf : StrictMono f) : StrictQuasiconcaveOn 𝕜 univ f :=
  StrictMonoOn.strictQuasiconcaveOn (hf.strictMonoOn univ) convex_univ

/-- A globally strictly antitone function on a linearly ordered module is strictly quasiconcave. -/
theorem StrictAnti.strictQuasiconcaveOn (hf : StrictAnti f) : StrictQuasiconcaveOn 𝕜 univ f :=
  StrictAntiOn.strictQuasiconcaveOn (hf.strictAntiOn univ) convex_univ

end OrderedDomain

end StrictConvexAndMonotone

/-! ### 2. Global maximizer uniqueness and local-to-global optimality on `ℝ` -/

section Optimality

section PreorderOptimality

variable {E β : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder β]

/-- Every point `y ∈ s` distinct from a global maximizer `x₀ ∈ s` of a strictly quasiconcave
function has strictly smaller value `f y < f x₀`. -/
theorem StrictQuasiconcaveOn.lt_of_isMaxOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn ℝ s f) {x₀ : E} (hx₀ : x₀ ∈ s) (hmax : IsMaxOn f s x₀)
    ⦃y : E⦄ (hy : y ∈ s) (hyx₀ : y ≠ x₀) : f y < f x₀ := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hz : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀ ∈ s :=
    hf.convex hy hx₀ hhalf.le hhalf.le hsum
  rcases hf.2 hy hx₀ hyx₀ hhalf hhalf hsum with hlt | hlt
  · exact hlt.trans_le (hmax hz)
  · exact absurd (hlt.trans_le (hmax hz)) (lt_irrefl _)

/-- Uniqueness of global maximizers for a strictly quasiconcave function on `s`. -/
theorem StrictQuasiconcaveOn.eq_of_isMaxOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn ℝ s f) {x₀ y : E} (hx₀ : x₀ ∈ s) (hy : y ∈ s)
    (hmax₀ : IsMaxOn f s x₀) (hmax₁ : IsMaxOn f s y) : x₀ = y := by
  by_contra hne
  exact not_lt_of_ge (hmax₁ hx₀) (hf.lt_of_isMaxOn hx₀ hmax₀ hy (Ne.symm hne))

/-- Existence and uniqueness of a global maximizer of a strictly quasiconcave function once one
global maximizer in `s` is known. -/
theorem StrictQuasiconcaveOn.existsUnique_isMaxOn_of_isMaxOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn ℝ s f) {x₀ : E} (hx₀ : x₀ ∈ s) (hmax : IsMaxOn f s x₀) :
    ∃! x ∈ s, IsMaxOn f s x :=
  ⟨x₀, ⟨hx₀, hmax⟩, fun _ ⟨hy, hmaxy⟩ ↦ hf.eq_of_isMaxOn hy hx₀ hmaxy hmax⟩

/-- Every point `y ∈ s` distinct from a global minimizer `x₀ ∈ s` of a strictly quasiconvex
function has strictly larger value `f x₀ < f y`. -/
theorem StrictQuasiconvexOn.gt_of_isMinOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn ℝ s f) {x₀ : E} (hx₀ : x₀ ∈ s) (hmin : IsMinOn f s x₀)
    ⦃y : E⦄ (hy : y ∈ s) (hyx₀ : y ≠ x₀) : f x₀ < f y :=
  hf.dual.lt_of_isMaxOn hx₀ hmin hy hyx₀

/-- Uniqueness of global minimizers for a strictly quasiconvex function on `s`. -/
theorem StrictQuasiconvexOn.eq_of_isMinOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn ℝ s f) {x₀ y : E} (hx₀ : x₀ ∈ s) (hy : y ∈ s)
    (hmin₀ : IsMinOn f s x₀) (hmin₁ : IsMinOn f s y) : x₀ = y :=
  hf.dual.eq_of_isMaxOn hx₀ hy hmin₀ hmin₁

/-- Existence and uniqueness of a global minimizer of a strictly quasiconvex function once one
global minimizer in `s` is known. -/
theorem StrictQuasiconvexOn.existsUnique_isMinOn_of_isMinOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn ℝ s f) {x₀ : E} (hx₀ : x₀ ∈ s) (hmin : IsMinOn f s x₀) :
    ∃! x ∈ s, IsMinOn f s x :=
  hf.dual.existsUnique_isMaxOn_of_isMaxOn hx₀ hmin

end PreorderOptimality

section LocalToGlobal

variable {E β : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [LinearOrder β]

/-- On a convex subset of a real topological vector space, every local maximizer relative to `s` of
a strictly quasiconcave function is a global maximizer on `s`. -/
theorem StrictQuasiconcaveOn.isMaxOn_of_isLocalMaxOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconcaveOn ℝ s f) {x₀ : E} (hx₀ : x₀ ∈ s)
    (hloc : IsLocalMaxOn f s x₀) : IsMaxOn f s x₀ := by
  intro y hy
  by_contra hlt
  have hlt' : f x₀ < f y := lt_of_not_ge hlt
  have hyx₀ : y ≠ x₀ := by
    rintro rfl
    exact hlt'.ne rfl
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x₀ + t • y) := by fun_prop
  have hev : ∀ᶠ z in 𝓝 x₀, z ∈ s → f z ≤ f x₀ :=
    eventually_nhdsWithin_iff.mp hloc
  have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ),
      (1 - t) • x₀ + t • y ∈ s → f ((1 - t) • x₀ + t • y) ≤ f x₀ := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 - t) • x₀ + t • y) (𝓝 0) (𝓝 x₀) := by
      simpa using hcont.tendsto 0
    exact h0.eventually hev
  rw [Metric.eventually_nhds_iff] at hev_t
  obtain ⟨δ, hδ, hδ_prop⟩ := hev_t
  set t : ℝ := min (1 / 2) (δ / 2)
  have ht0 : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hmem : (1 - t) • x₀ + t • y ∈ s :=
    hf.convex hx₀ hy h1t.le ht0.le (sub_add_cancel 1 t)
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hle : f ((1 - t) • x₀ + t • y) ≤ f x₀ := hδ_prop hdist hmem
  rcases hf.2 hx₀ hy hyx₀.symm h1t ht0 (sub_add_cancel 1 t) with hfx₀ | hfy
  · exact not_lt_of_ge hle hfx₀
  · exact not_lt_of_ge hle (hlt'.trans hfy)

/-- On a convex subset of a real topological vector space, every local minimizer relative to `s` of
a strictly quasiconvex function is a global minimizer on `s`. -/
theorem StrictQuasiconvexOn.isMinOn_of_isLocalMinOn {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn ℝ s f) {x₀ : E} (hx₀ : x₀ ∈ s)
    (hloc : IsLocalMinOn f s x₀) : IsMinOn f s x₀ :=
  hf.dual.isMaxOn_of_isLocalMaxOn hx₀ hloc

end LocalToGlobal

end Optimality

/-! ### 3. One-dimensional turning-point and derivative-sign unimodality on `ℝ` -/

section OneDimTurningPoint

variable {β : Type*} [Preorder β]

/-- A function on a convex subset `s ⊆ ℝ` that is strictly increasing on `s ∩ (-∞, x₀]` and
strictly decreasing on `s ∩ [x₀, ∞)` for some turning point `x₀ ∈ s` is strictly quasiconcave
on `s`. -/
theorem strictQuasiconcaveOn_of_strictMonoOn_strictAntiOn {s : Set ℝ} {f : ℝ → β} {x₀ : ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    (hmono : StrictMonoOn f (s ∩ Set.Iic x₀))
    (hanti : StrictAntiOn f (s ∩ Set.Ici x₀)) :
    StrictQuasiconcaveOn ℝ s f := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  wlog hlt : x < y generalizing x y a b
  · rw [add_comm (a • x) (b • y), or_comm]
    exact this y hy x hx hxy.symm b a hb ha (add_comm a b ▸ hab)
      (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
  have hz : a • x + b • y ∈ s := hs hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hz ⊢
  have h1 : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
  have h2 : a * y + b * y = y := by rw [← add_mul, hab, one_mul]
  have hxz : x < a * x + b * y := by nlinarith
  have hzy : a * x + b * y < y := by nlinarith
  rcases lt_trichotomy (a * x + b * y) x₀ with hzx₀ | hzx₀ | hx₀z
  · exact Or.inl (hmono ⟨hx, (hxz.trans hzx₀).le⟩ ⟨hz, hzx₀.le⟩ hxz)
  · rw [hzx₀] at hxz ⊢
    exact Or.inl (hmono ⟨hx, hxz.le⟩ ⟨hx₀, le_rfl⟩ hxz)
  · exact Or.inr (hanti ⟨hz, hx₀z.le⟩ ⟨hy, (hx₀z.trans hzy).le⟩ hzy)

/-- If `x₀ ∈ s` and `f : ℝ → β` is strictly increasing on `s ∩ (-∞, x₀]` and strictly decreasing on
`s ∩ [x₀, ∞)`, then every `y ∈ s \ {x₀}` satisfies `f y < f x₀`. -/
theorem lt_of_ne_of_strictMonoOn_strictAntiOn {s : Set ℝ} {f : ℝ → β} {x₀ : ℝ}
    (hx₀ : x₀ ∈ s) (hmono : StrictMonoOn f (s ∩ Set.Iic x₀))
    (hanti : StrictAntiOn f (s ∩ Set.Ici x₀)) ⦃y : ℝ⦄ (hy : y ∈ s) (hyx₀ : y ≠ x₀) :
    f y < f x₀ := by
  rcases hyx₀.lt_or_gt with hlt | hlt
  · exact hmono ⟨hy, hlt.le⟩ ⟨hx₀, le_rfl⟩ hlt
  · exact hanti ⟨hx₀, le_rfl⟩ ⟨hy, hlt.le⟩ hlt

/-- If `x₀ ∈ s` and `f : ℝ → β` is strictly increasing on `s ∩ (-∞, x₀]` and strictly decreasing on
`s ∩ [x₀, ∞)`, then `x₀` is a global maximizer of `f` on `s`. -/
theorem isMaxOn_of_strictMonoOn_strictAntiOn {s : Set ℝ} {f : ℝ → β} {x₀ : ℝ}
    (hx₀ : x₀ ∈ s) (hmono : StrictMonoOn f (s ∩ Set.Iic x₀))
    (hanti : StrictAntiOn f (s ∩ Set.Ici x₀)) : IsMaxOn f s x₀ := by
  intro y hy
  rcases eq_or_ne y x₀ with rfl | hyx₀
  · exact le_rfl
  · exact (lt_of_ne_of_strictMonoOn_strictAntiOn hx₀ hmono hanti hy hyx₀).le

/-- Uniqueness and existence of the global maximizer on `s` when `f : ℝ → β` is strictly
increasing on `s ∩ (-∞, x₀]` and strictly decreasing on `s ∩ [x₀, ∞)`. -/
theorem existsUnique_isMaxOn_of_strictMonoOn_strictAntiOn {s : Set ℝ} {f : ℝ → β} {x₀ : ℝ}
    (hx₀ : x₀ ∈ s) (hmono : StrictMonoOn f (s ∩ Set.Iic x₀))
    (hanti : StrictAntiOn f (s ∩ Set.Ici x₀)) : ∃! x ∈ s, IsMaxOn f s x := by
  refine ⟨x₀, ⟨hx₀, isMaxOn_of_strictMonoOn_strictAntiOn hx₀ hmono hanti⟩, fun y ⟨hy, hmax⟩ ↦ ?_⟩
  by_contra hyx₀
  exact not_lt_of_ge (hmax hx₀) (lt_of_ne_of_strictMonoOn_strictAntiOn hx₀ hmono hanti hy hyx₀)

private lemma turning_point_restrict_Iic {s : Set ℝ} {f : ℝ → β} {x₀ xmax : ℝ}
    (hx₀ : x₀ ∈ s) (hxmax : xmax ∈ s)
    (hmono : StrictMonoOn f (s ∩ Set.Iic x₀))
    (hanti : StrictAntiOn f (s ∩ Set.Ici x₀)) :
    (if x₀ ≤ xmax then x₀ else xmax) ∈ s ∩ Set.Iic xmax ∧
      StrictMonoOn f ((s ∩ Set.Iic xmax) ∩ Set.Iic (if x₀ ≤ xmax then x₀ else xmax)) ∧
      StrictAntiOn f ((s ∩ Set.Iic xmax) ∩ Set.Ici (if x₀ ≤ xmax then x₀ else xmax)) := by
  by_cases hle : x₀ ≤ xmax
  · simp only [hle, ↓reduceIte]
    refine ⟨⟨hx₀, hle⟩, hmono.mono fun z hz ↦ ⟨hz.1.1, hz.2⟩,
      hanti.mono fun z hz ↦ ⟨hz.1.1, hz.2⟩⟩
  · have hlt : xmax < x₀ := lt_of_not_ge hle
    simp only [hle, ↓reduceIte]
    have hsub : ((s ∩ Set.Iic xmax) ∩ Set.Ici xmax).Subsingleton := fun u hu v hv ↦
      le_antisymm (hu.1.2.trans hv.2) (hv.1.2.trans hu.2)
    exact ⟨⟨hxmax, le_rfl⟩, hmono.mono fun z hz ↦ ⟨hz.1.1, hz.2.trans hlt.le⟩,
      hsub.strictAntiOn f⟩

/-- Truncated turning-point optimality: if `f : ℝ → β` is strictly increasing on `s ∩ (-∞, x₀]`
and strictly decreasing on `s ∩ [x₀, ∞)` with `x₀, xmax ∈ s`, then `min x₀ xmax` is a global
maximizer of `f` on `s ∩ (-∞, xmax]`. -/
theorem isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn {s : Set ℝ} {f : ℝ → β} {x₀ xmax : ℝ}
    (hx₀ : x₀ ∈ s) (hxmax : xmax ∈ s)
    (hmono : StrictMonoOn f (s ∩ Set.Iic x₀))
    (hanti : StrictAntiOn f (s ∩ Set.Ici x₀)) :
    IsMaxOn f (s ∩ Set.Iic xmax) (if x₀ ≤ xmax then x₀ else xmax) := by
  obtain ⟨hmem, hmono', hanti'⟩ := turning_point_restrict_Iic hx₀ hxmax hmono hanti
  exact isMaxOn_of_strictMonoOn_strictAntiOn hmem hmono' hanti'

/-- Uniqueness of the maximizer on the upper-bounded domain `s ∩ (-∞, xmax]` under turning-point
unimodality. -/
theorem eq_of_isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn {s : Set ℝ} {f : ℝ → β}
    {x₀ xmax : ℝ} (hx₀ : x₀ ∈ s) (hxmax : xmax ∈ s)
    (hmono : StrictMonoOn f (s ∩ Set.Iic x₀))
    (hanti : StrictAntiOn f (s ∩ Set.Ici x₀))
    ⦃y : ℝ⦄ (hy : y ∈ s ∩ Set.Iic xmax) (hmax : IsMaxOn f (s ∩ Set.Iic xmax) y) :
    y = if x₀ ≤ xmax then x₀ else xmax := by
  obtain ⟨hmem, hmono', hanti'⟩ := turning_point_restrict_Iic hx₀ hxmax hmono hanti
  by_contra hy_ne
  exact not_lt_of_ge (hmax hmem)
    (lt_of_ne_of_strictMonoOn_strictAntiOn hmem hmono' hanti' hy hy_ne)

/-- Existence and uniqueness of the global maximizer on `s ∩ (-∞, xmax]` under turning-point
unimodality. -/
theorem existsUnique_isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn {s : Set ℝ} {f : ℝ → β}
    {x₀ xmax : ℝ} (hx₀ : x₀ ∈ s) (hxmax : xmax ∈ s)
    (hmono : StrictMonoOn f (s ∩ Set.Iic x₀))
    (hanti : StrictAntiOn f (s ∩ Set.Ici x₀)) :
    ∃! x ∈ s ∩ Set.Iic xmax, IsMaxOn f (s ∩ Set.Iic xmax) x := by
  obtain ⟨hmem, hmono', hanti'⟩ := turning_point_restrict_Iic hx₀ hxmax hmono hanti
  exact existsUnique_isMaxOn_of_strictMonoOn_strictAntiOn hmem hmono' hanti'

end OneDimTurningPoint

section DerivSignAndRoots

/-- A function continuous on `(0, x₀]` with strictly positive derivative on `(0, x₀)` is strictly
monotone on `(0, x₀]`. -/
theorem strictMonoOn_Ioc_of_deriv_pos {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Ioc 0 x₀))
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x) :
    StrictMonoOn f (Set.Ioc 0 x₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x₀) hf fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hpos x hx).1.deriv]
  exact (hpos x hx).2

/-- A function continuous on `[0, x₀]` with strictly positive derivative on `(0, x₀)` is strictly
monotone on `[0, x₀]`. -/
theorem strictMonoOn_Icc_of_deriv_pos {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 x₀))
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x) :
    StrictMonoOn f (Set.Icc 0 x₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) hf fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hpos x hx).1.deriv]
  exact (hpos x hx).2

/-- A function continuous on `[x₀, ∞)` with strictly negative derivative on `(x₀, ∞)` is strictly
antitone on `[x₀, ∞)`. -/
theorem strictAntiOn_Ici_of_deriv_neg {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Ici x₀))
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    StrictAntiOn f (Set.Ici x₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici x₀) hf fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hneg x hx).1.deriv]
  exact (hneg x hx).2

/-- First-derivative sign criterion on `(0, ∞)`: a continuous function on `(0, ∞)` whose
derivative is strictly positive on `(0, x₀)` and strictly negative on `(x₀, ∞)` for some `x₀ > 0`
is strictly quasiconcave on `(0, ∞)`. -/
theorem strictQuasiconcaveOn_Ioi_of_deriv_sign {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hx₀ : 0 < x₀)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    StrictQuasiconcaveOn ℝ (Set.Ioi 0) f := by
  refine strictQuasiconcaveOn_of_strictMonoOn_strictAntiOn (convex_Ioi 0) hx₀ ?_ ?_
  · rw [Set.Ioi_inter_Iic]
    exact strictMonoOn_Ioc_of_deriv_pos (hf.mono Set.Ioc_subset_Ioi_self) hpos
  · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hx₀)]
    exact strictAntiOn_Ici_of_deriv_neg (hf.mono (Set.Ici_subset_Ioi.mpr hx₀)) hneg

/-- Under the first-derivative sign criterion on `(0, ∞)`, `x₀` is a global maximizer of `f` on
`(0, ∞)`. -/
theorem isMaxOn_Ioi_of_deriv_sign {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hx₀ : 0 < x₀)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    IsMaxOn f (Set.Ioi 0) x₀ := by
  refine isMaxOn_of_strictMonoOn_strictAntiOn hx₀ ?_ ?_
  · rw [Set.Ioi_inter_Iic]
    exact strictMonoOn_Ioc_of_deriv_pos (hf.mono Set.Ioc_subset_Ioi_self) hpos
  · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hx₀)]
    exact strictAntiOn_Ici_of_deriv_neg (hf.mono (Set.Ici_subset_Ioi.mpr hx₀)) hneg

/-- Under the first-derivative sign criterion on `(0, ∞)`, `f` admits a unique global maximizer on
`(0, ∞)`. -/
theorem existsUnique_isMaxOn_Ioi_of_deriv_sign {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hx₀ : 0 < x₀)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    ∃! x ∈ Set.Ioi 0, IsMaxOn f (Set.Ioi 0) x :=
  (strictQuasiconcaveOn_Ioi_of_deriv_sign hf hx₀ hpos hneg).existsUnique_isMaxOn_of_isMaxOn
    hx₀ (isMaxOn_Ioi_of_deriv_sign hf hx₀ hpos hneg)

/-- Under the first-derivative sign criterion on `(0, ∞)`, for any `xmax > 0`, `min x₀ xmax` is a
global maximizer of `f` on `(0, xmax]`. -/
theorem isMaxOn_Ioc_of_deriv_sign {f f' : ℝ → ℝ} {x₀ xmax : ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hx₀ : 0 < x₀) (hxmax : 0 < xmax)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    IsMaxOn f (Set.Ioc 0 xmax) (if x₀ ≤ xmax then x₀ else xmax) := by
  rw [← Set.Ioi_inter_Iic]
  refine isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn hx₀ hxmax ?_ ?_
  · rw [Set.Ioi_inter_Iic]
    exact strictMonoOn_Ioc_of_deriv_pos (hf.mono Set.Ioc_subset_Ioi_self) hpos
  · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hx₀)]
    exact strictAntiOn_Ici_of_deriv_neg (hf.mono (Set.Ici_subset_Ioi.mpr hx₀)) hneg

/-- Under the first-derivative sign criterion on `(0, ∞)`, for any `xmax > 0`, `f` admits a unique
global maximizer on `(0, xmax]`. -/
theorem existsUnique_isMaxOn_Ioc_of_deriv_sign {f f' : ℝ → ℝ} {x₀ xmax : ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hx₀ : 0 < x₀) (hxmax : 0 < xmax)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    ∃! x ∈ Set.Ioc 0 xmax, IsMaxOn f (Set.Ioc 0 xmax) x := by
  rw [← Set.Ioi_inter_Iic]
  refine existsUnique_isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn hx₀ hxmax ?_ ?_
  · rw [Set.Ioi_inter_Iic]
    exact strictMonoOn_Ioc_of_deriv_pos (hf.mono Set.Ioc_subset_Ioi_self) hpos
  · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hx₀)]
    exact strictAntiOn_Ici_of_deriv_neg (hf.mono (Set.Ici_subset_Ioi.mpr hx₀)) hneg

/-- First-derivative sign criterion on `[0, ∞)`: a continuous function on `[0, ∞)` whose
derivative is strictly positive on `(0, x₀)` and strictly negative on `(x₀, ∞)` for some `x₀ > 0`
is strictly quasiconcave on `[0, ∞)`. -/
theorem strictQuasiconcaveOn_Ici_of_deriv_sign {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hx₀ : 0 < x₀)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    StrictQuasiconcaveOn ℝ (Set.Ici 0) f := by
  refine strictQuasiconcaveOn_of_strictMonoOn_strictAntiOn (convex_Ici 0) hx₀.le ?_ ?_
  · rw [Set.Ici_inter_Iic]
    exact strictMonoOn_Icc_of_deriv_pos (hf.mono Set.Icc_subset_Ici_self) hpos
  · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr hx₀.le)]
    exact strictAntiOn_Ici_of_deriv_neg (hf.mono (Set.Ici_subset_Ici.mpr hx₀.le)) hneg

/-- Under the first-derivative sign criterion on `[0, ∞)`, `x₀` is a global maximizer of `f` on
`[0, ∞)`. -/
theorem isMaxOn_Ici_of_deriv_sign {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hx₀ : 0 < x₀)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    IsMaxOn f (Set.Ici 0) x₀ := by
  refine isMaxOn_of_strictMonoOn_strictAntiOn hx₀.le ?_ ?_
  · rw [Set.Ici_inter_Iic]
    exact strictMonoOn_Icc_of_deriv_pos (hf.mono Set.Icc_subset_Ici_self) hpos
  · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr hx₀.le)]
    exact strictAntiOn_Ici_of_deriv_neg (hf.mono (Set.Ici_subset_Ici.mpr hx₀.le)) hneg

/-- Under the first-derivative sign criterion on `[0, ∞)`, `f` admits a unique global maximizer on
`[0, ∞)`. -/
theorem existsUnique_isMaxOn_Ici_of_deriv_sign {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hx₀ : 0 < x₀)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    ∃! x ∈ Set.Ici 0, IsMaxOn f (Set.Ici 0) x :=
  (strictQuasiconcaveOn_Ici_of_deriv_sign hf hx₀ hpos hneg).existsUnique_isMaxOn_of_isMaxOn
    hx₀.le (isMaxOn_Ici_of_deriv_sign hf hx₀ hpos hneg)

/-- Under the first-derivative sign criterion on `[0, ∞)`, for any `xmax ≥ 0`, `min x₀ xmax` is a
global maximizer of `f` on `[0, xmax]`. -/
theorem isMaxOn_Icc_of_deriv_sign {f f' : ℝ → ℝ} {x₀ xmax : ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hx₀ : 0 < x₀) (hxmax : 0 ≤ xmax)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    IsMaxOn f (Set.Icc 0 xmax) (if x₀ ≤ xmax then x₀ else xmax) := by
  rw [← Set.Ici_inter_Iic]
  refine isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn hx₀.le hxmax ?_ ?_
  · rw [Set.Ici_inter_Iic]
    exact strictMonoOn_Icc_of_deriv_pos (hf.mono Set.Icc_subset_Ici_self) hpos
  · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr hx₀.le)]
    exact strictAntiOn_Ici_of_deriv_neg (hf.mono (Set.Ici_subset_Ici.mpr hx₀.le)) hneg

/-- Under the first-derivative sign criterion on `[0, ∞)`, for any `xmax ≥ 0`, `f` admits a unique
global maximizer on `[0, xmax]`. -/
theorem existsUnique_isMaxOn_Icc_of_deriv_sign {f f' : ℝ → ℝ} {x₀ xmax : ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hx₀ : 0 < x₀) (hxmax : 0 ≤ xmax)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hneg : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x ∧ f' x < 0) :
    ∃! x ∈ Set.Icc 0 xmax, IsMaxOn f (Set.Icc 0 xmax) x := by
  rw [← Set.Ici_inter_Iic]
  refine existsUnique_isMaxOn_inter_Iic_of_strictMonoOn_strictAntiOn hx₀.le hxmax ?_ ?_
  · rw [Set.Ici_inter_Iic]
    exact strictMonoOn_Icc_of_deriv_pos (hf.mono Set.Icc_subset_Ici_self) hpos
  · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr hx₀.le)]
    exact strictAntiOn_Ici_of_deriv_neg (hf.mono (Set.Ici_subset_Ici.mpr hx₀.le)) hneg

/-- A strictly antitone function on `(0, ∞)` vanishing at `x₀ > 0` is strictly positive on
`(0, x₀)`. -/
theorem pos_on_Ioo_of_strictAntiOn_root {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Ioi 0)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioi 0) (hg₀ : g x₀ = 0)
    ⦃x : ℝ⦄ (hx : x ∈ Set.Ioo 0 x₀) : 0 < g x := by
  rw [← hg₀]
  exact hanti hx.1 hx₀ hx.2

/-- A strictly antitone function on `(0, ∞)` vanishing at `x₀ > 0` is strictly negative on
`(x₀, ∞)`. -/
theorem neg_on_Ioi_of_strictAntiOn_root {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Ioi 0)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioi 0) (hg₀ : g x₀ = 0)
    ⦃x : ℝ⦄ (hx : x ∈ Set.Ioi x₀) : g x < 0 := by
  rw [← hg₀]
  exact hanti hx₀ (hx₀.trans hx) hx

/-- Existence and uniqueness of a positive root for a continuous strictly decreasing function on
`(0, ∞)` that takes both positive and negative values on `(0, ∞)`. -/
theorem existsUnique_root_Ioi_of_strictAntiOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0)) (hanti : StrictAntiOn g (Set.Ioi 0))
    (ha : ∃ a > 0, 0 < g a) (hb : ∃ b > 0, g b < 0) :
    ∃! x₀ ∈ Set.Ioi 0, g x₀ = 0 := by
  obtain ⟨a, ha0, hga⟩ := ha
  obtain ⟨b, hb0, hgb⟩ := hb
  have hab : a < b := by
    by_contra hba
    rcases eq_or_lt_of_le (le_of_not_gt hba) with rfl | hlt
    · linarith
    · have hlt' : g a < g b := hanti hb0 ha0 hlt
      linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ ha0.trans_le hx.1
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc' hab.le (hg.mono hsub) ⟨hgb.le, hga.le⟩
  refine ⟨x₀, ⟨hsub hx₀_mem, hx₀_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  exact hanti.injOn hy_mem (hsub hx₀_mem) (hy_eq.trans hx₀_eq.symm)

/-- Existence and uniqueness of a positive root for a continuous strictly decreasing function on
`(0, ∞)` changing sign, bundled with strict positivity on `(0, x₀)` and strict negativity on
`(x₀, ∞)`. -/
theorem existsUnique_root_Ioi_of_strictAntiOn_with_sign {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0)) (hanti : StrictAntiOn g (Set.Ioi 0))
    (ha : ∃ a > 0, 0 < g a) (hb : ∃ b > 0, g b < 0) :
    ∃! x₀ ∈ Set.Ioi 0, g x₀ = 0 ∧
      (∀ x ∈ Set.Ioo 0 x₀, 0 < g x) ∧ (∀ x ∈ Set.Ioi x₀, g x < 0) := by
  obtain ⟨x₀, ⟨hx₀, hg₀⟩, huniq⟩ := existsUnique_root_Ioi_of_strictAntiOn hg hanti ha hb
  refine ⟨x₀, ⟨hx₀, hg₀, fun x hx ↦ pos_on_Ioo_of_strictAntiOn_root hanti hx₀ hg₀ hx,
    fun x hx ↦ neg_on_Ioi_of_strictAntiOn_root hanti hx₀ hg₀ hx⟩,
    fun y ⟨hy, hgy, _⟩ ↦ huniq y ⟨hy, hgy⟩⟩

end DerivSignAndRoots

/-! ### 4. Positive non-concave witness and sharpness witness -/

section Witnesses

private lemma hasDerivAt_id_mul_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - x) * Real.exp (-x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t))
      (1 * Real.exp (-x) + x * (Real.exp (-x) * (-1))) x :=
    (hasDerivAt_id x).mul hexp
  convert hmul using 1
  ring

/-- Positive non-concave witness: `x ↦ x * Real.exp (-x)` is strictly quasiconcave on `[0, ∞)`. -/
theorem strictQuasiconcaveOn_id_mul_exp_neg :
    StrictQuasiconcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x * Real.exp (-x)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ici (0 : ℝ)) := by fun_prop
  refine strictQuasiconcaveOn_Ici_of_deriv_sign (f' := fun x : ℝ ↦ (1 - x) * Real.exp (-x))
    hcont zero_lt_one (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · refine ⟨hasDerivAt_id_mul_exp_neg x, ?_⟩
    exact mul_pos (sub_pos.mpr hx.2) (Real.exp_pos (-x))
  · refine ⟨hasDerivAt_id_mul_exp_neg x, ?_⟩
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (Real.exp_pos (-x))

/-- Positive non-concave witness: `x ↦ x * Real.exp (-x)` attains a unique global maximum on
`[0, ∞)` (at `x = 1`). -/
theorem existsUnique_isMaxOn_id_mul_exp_neg :
    ∃! x ∈ Set.Ici (0 : ℝ), IsMaxOn (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Ici (0 : ℝ)) x := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ici (0 : ℝ)) := by fun_prop
  refine existsUnique_isMaxOn_Ici_of_deriv_sign (f' := fun x : ℝ ↦ (1 - x) * Real.exp (-x))
    hcont zero_lt_one (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · refine ⟨hasDerivAt_id_mul_exp_neg x, ?_⟩
    exact mul_pos (sub_pos.mpr hx.2) (Real.exp_pos (-x))
  · refine ⟨hasDerivAt_id_mul_exp_neg x, ?_⟩
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (Real.exp_pos (-x))

/-- Positive non-concave witness: `x ↦ x * Real.exp (-x)` fails to be concave on `[0, ∞)`. -/
theorem not_concaveOn_id_mul_exp_neg :
    ¬ ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x * Real.exp (-x)) := by
  intro hconc
  have hmid := hconc.2 (show (2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (4 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (2 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = 3 := by norm_num
  rw [hcomb] at hmid
  simp only [smul_eq_mul] at hmid
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hpoly : 3 * Real.exp 1 < Real.exp 1 ^ 2 + 2 := by nlinarith
  have hmul_lt : 3 * Real.exp (-3) <
      (1 / 2 : ℝ) * (2 * Real.exp (-2)) + (1 / 2 : ℝ) * (4 * Real.exp (-4)) := by
    have h1 : (3 * Real.exp 1) * Real.exp (-4) = 3 * Real.exp (-3) := by
      rw [mul_assoc, ← Real.exp_add]
      norm_num
    have h2 : (Real.exp 1 ^ 2 + 2) * Real.exp (-4) =
        (1 / 2 : ℝ) * (2 * Real.exp (-2)) + (1 / 2 : ℝ) * (4 * Real.exp (-4)) := by
      have hsq : Real.exp 1 ^ 2 = Real.exp 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      rw [hsq, add_mul, ← Real.exp_add]
      norm_num
      ring
    have hlt_mul : (3 * Real.exp 1) * Real.exp (-4) <
        (Real.exp 1 ^ 2 + 2) * Real.exp (-4) :=
      mul_lt_mul_of_pos_right hpoly (Real.exp_pos (-4))
    linarith
  linarith

/-- Combined separation example: `x ↦ x * Real.exp (-x)` is strictly quasiconcave on `[0, ∞)`
without being concave on `[0, ∞)`. -/
theorem strictQuasiconcaveOn_not_concaveOn_id_mul_exp_neg :
    StrictQuasiconcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x * Real.exp (-x)) ∧
      ¬ ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x * Real.exp (-x)) :=
  ⟨strictQuasiconcaveOn_id_mul_exp_neg, not_concaveOn_id_mul_exp_neg⟩

/-- Sharpness example: the constant function `fun _ ↦ (1 : ℝ)` is quasiconcave on `[0, ∞)`. -/
theorem quasiconcaveOn_const_one :
    QuasiconcaveOn ℝ (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) :=
  (concaveOn_const (1 : ℝ) (convex_Ici 0)).quasiconcaveOn

/-- Sharpness example: the constant function `fun _ ↦ (1 : ℝ)` fails to be strictly quasiconcave
on `[0, ∞)`. -/
theorem not_strictQuasiconcaveOn_const_one :
    ¬ StrictQuasiconcaveOn ℝ (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro hsqc
  have hlt := hsqc.2 (show (0 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) zero_ne_one
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rcases hlt with h | h <;> exact lt_irrefl (1 : ℝ) h

/-- Combined sharpness example: `fun _ ↦ (1 : ℝ)` is quasiconcave on `[0, ∞)` but not strictly
quasiconcave on `[0, ∞)`. -/
theorem quasiconcaveOn_not_strictQuasiconcaveOn_const_one :
    QuasiconcaveOn ℝ (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ StrictQuasiconcaveOn ℝ (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) :=
  ⟨quasiconcaveOn_const_one, not_strictQuasiconcaveOn_const_one⟩

end Witnesses

end PaperLib.Convex
