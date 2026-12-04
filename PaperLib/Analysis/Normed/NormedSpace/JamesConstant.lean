/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormedSpace.UniformSmoothness

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The James Non-Squareness Constant

This module develops, under standard Lean axioms, the James non-squareness constant
`PaperLib.NormedSpace.jamesConstant`, the class `PaperLib.NormedSpace.IsUniformlyNonSquare` of
uniformly non-square seminormed spaces, the Gao–Lau modulus-of-convexity criterion
$J(E) < 2 \iff \exists \varepsilon \in (0, 2),\, \delta_E(\varepsilon) > 0$,
and the Kato–Maligranda–Takahashi two-sided duality inequalities between $J(E)$ and $J(E^*)$ over
`RCLike` scalars without completeness or reflexivity hypotheses.

## Main definitions

- `PaperLib.NormedSpace.jamesConstant`: the James constant
  $J(E) = \sup\{\min(\|x + y\|, \|x - y\|) : x, y \in B_E\}$.
- `PaperLib.NormedSpace.IsUniformlyNonSquare`: uniform non-squareness of a seminormed space `E`.

## Main results

- `PaperLib.NormedSpace.isUniformlyNonSquare_iff_jamesConstant_lt_two`,
  `PaperLib.NormedSpace.one_le_jamesConstant`, `PaperLib.NormedSpace.jamesConstant_real`,
  `PaperLib.NormedSpace.isUniformlyNonSquare_real`: characterization $J(E) < 2$, lower bound
  $1 \le J(E)$ for nontrivial real seminorms, $J(\mathbb{R}) = 1$, and uniform non-squareness of
  $\mathbb{R}$.
- `PaperLib.LinearIsometry.jamesConstant_le`, `PaperLib.LinearIsometryEquiv.jamesConstant_eq`,
  `PaperLib.Submodule.isUniformlyNonSquare`,
  `PaperLib.LinearIsometryEquiv.isUniformlyNonSquare_iff`: isometric monotonicity, invariance, and
  subspace inheritance.
- `PaperLib.NormedSpace.jamesConstant_lt_two_iff_exists_modulusOfConvexity_pos`,
  `PaperLib.NormedSpace.isUniformlyNonSquare_iff_exists_modulusOfConvexity_pos`,
  `PaperLib.UniformConvexSpace.toIsUniformlyNonSquare`: Gao–Lau bridge to
  `TauCeti.modulusOfConvexity` and uniform non-squareness of uniformly convex spaces.
- `PaperLib.NormedSpace.two_mul_jamesConstant_sub_two_le_strongDual`,
  `PaperLib.NormedSpace.two_mul_jamesConstant_strongDual_sub_two_le`,
  `PaperLib.NormedSpace.jamesConstant_le_doubleDual`,
  `PaperLib.NormedSpace.jamesConstant_strongDual_lt_two_iff`,
  `PaperLib.NormedSpace.isUniformlyNonSquare_strongDual_iff`,
  `PaperLib.NormedSpace.IsUniformlySmooth.toIsUniformlyNonSquare`: Kato–Maligranda–Takahashi
  duality bounds, dual equivalence of uniform non-squareness, and uniform non-squareness of
  uniformly smooth spaces.
- `PaperLib.InnerProductSpace.jamesConstant_le_sqrt_two`,
  `PaperLib.InnerProductSpace.jamesConstant_eq_sqrt_two_of_ortho`,
  `PaperLib.NormedSpace.jamesConstant_pi_fin_two`,
  `PaperLib.NormedSpace.not_isUniformlyNonSquare_pi_fin_two`: exact Hilbert-space constant
  $\sqrt{2}$ and $\ell^\infty_2$ squareness witness $J(\ell^\infty_2) = 2$.

## References

* Robert C. James, *Uniformly non-square Banach spaces*, Annals of Mathematics, vol. 80, no. 3,
  1964, pp. 542–550, doi:10.2307/1970663.
* Ji Gao and Ka-Sing Lau, *On the geometry of spheres in normed linear spaces*, Journal of the
  Australian Mathematical Society (Series A), vol. 48, no. 1, 1990, pp. 101–112.
* Mikio Kato, Lech Maligranda, and Yasuji Takahashi, *On James and Jordan–von Neumann constants
  and the normal structure coefficient of Banach spaces*, Studia Mathematica, vol. 144, no. 3,
  2001, pp. 275–295.
* Robert E. Megginson, *An Introduction to Banach Space Theory*, Graduate Texts in Mathematics,
  vol. 183, Springer-Verlag, New York, 1998, ISBN 978-0-387-98431-5.

## Tags

James constant, uniformly non-square, modulus of convexity, duality, Banach space
-/

public section

open Metric RCLike Real Set
open scoped InnerProductSpace
open _root_.NormedSpace (IsUniformlySmooth inclusionInDoubleDualLi
  isUniformlySmooth_iff_uniformConvexSpace_strongDual)

namespace PaperLib

namespace NormedSpace

section Seminormed

variable (E : Type*) [SeminormedAddCommGroup E]

/-- The James non-squareness constant of a seminormed space `E`:
$J(E) = \sup\{\min(\|x + y\|, \|x - y\|) : \|x\| \le 1, \|y\| \le 1\}$. -/
noncomputable def jamesConstant : ℝ :=
  sSup {d | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ d = min ‖x + y‖ ‖x - y‖}

/-- Defining supremum formula for `PaperLib.NormedSpace.jamesConstant`. -/
theorem jamesConstant_def :
    jamesConstant E = sSup {d | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ d = min ‖x + y‖ ‖x - y‖} := by
  rfl

private lemma jamesSet_nonempty :
    {d : ℝ | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ d = min ‖x + y‖ ‖x - y‖}.Nonempty :=
  ⟨0, 0, 0, by simp, by simp, by simp⟩

private lemma bddAbove_jamesSet :
    BddAbove {d : ℝ | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ d = min ‖x + y‖ ‖x - y‖} := by
  refine ⟨2, ?_⟩
  rintro d ⟨x, y, hx, hy, rfl⟩
  exact (min_le_left _ _).trans ((norm_add_le x y).trans (by linarith))

/-- Upper-bound characterization of `PaperLib.NormedSpace.jamesConstant` without unfolding `sSup`:
$J(E) \le c$ holds if and only if $\min(\|x + y\|, \|x - y\|) \le c$ for all $x, y \in B_E$. -/
theorem jamesConstant_le_iff {c : ℝ} :
    jamesConstant E ≤ c ↔
      ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → min ‖x + y‖ ‖x - y‖ ≤ c := by
  rw [jamesConstant, csSup_le_iff (bddAbove_jamesSet E) (jamesSet_nonempty E)]
  constructor
  · intro h x y hx hy
    exact h _ ⟨x, y, hx, hy, rfl⟩
  · rintro h d ⟨x, y, hx, hy, rfl⟩
    exact h hx hy

/-- Every pair in the closed unit ball has $\min(\|x + y\|, \|x - y\|) \le J(E)$. -/
theorem min_norm_add_norm_sub_le_jamesConstant {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    min ‖x + y‖ ‖x - y‖ ≤ jamesConstant E :=
  (jamesConstant_le_iff E).1 le_rfl hx hy

/-- The James constant is nonnegative. -/
theorem jamesConstant_nonneg : 0 ≤ jamesConstant E := by
  simpa using min_norm_add_norm_sub_le_jamesConstant E
    (by simp : ‖(0 : E)‖ ≤ 1) (by simp : ‖(0 : E)‖ ≤ 1)

/-- The James constant is at most `2`. -/
theorem jamesConstant_le_two : jamesConstant E ≤ 2 := by
  rw [jamesConstant_le_iff]
  intro x y hx hy
  exact (min_le_left _ _).trans ((norm_add_le x y).trans (by linarith))

/-- When the seminorm of `E` vanishes identically, $J(E) = 0$. -/
theorem jamesConstant_eq_zero_of_forall_norm_eq_zero (hE : ∀ x : E, ‖x‖ = 0) :
    jamesConstant E = 0 := by
  refine le_antisymm ?_ (jamesConstant_nonneg E)
  rw [jamesConstant_le_iff]
  intro x y _ _
  simp [hE]

/-- In a subsingleton space, $J(E) = 0$. -/
@[simp]
theorem jamesConstant_eq_zero_of_subsingleton [Subsingleton E] : jamesConstant E = 0 :=
  jamesConstant_eq_zero_of_forall_norm_eq_zero E fun x ↦ by simp [Subsingleton.elim x 0]

/-- A seminormed space `E` is uniformly non-square if there exists $\delta > 0$ such that
$\min(\|x + y\|, \|x - y\|) \le 2(1 - \delta)$ for all $x, y \in B_E$. -/
class IsUniformlyNonSquare : Prop where
  /-- Uniform strict separation from `2` of $\min(\|x + y\|, \|x - y\|)$ on the closed unit ball. -/
  exists_pos_forall_min_le :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → min ‖x + y‖ ‖x - y‖ ≤ 2 * (1 - δ)

/-- Unfolding characterization of `PaperLib.NormedSpace.IsUniformlyNonSquare`. -/
theorem isUniformlyNonSquare_iff :
    IsUniformlyNonSquare E ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → min ‖x + y‖ ‖x - y‖ ≤ 2 * (1 - δ) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A seminormed space is uniformly non-square if and only if its James constant is strictly less
than `2`. -/
theorem isUniformlyNonSquare_iff_jamesConstant_lt_two :
    IsUniformlyNonSquare E ↔ jamesConstant E < 2 := by
  rw [isUniformlyNonSquare_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    have hle : jamesConstant E ≤ 2 * (1 - δ) := (jamesConstant_le_iff E).2 h
    linarith
  · intro hlt
    refine ⟨(2 - jamesConstant E) / 4, by linarith, fun x y hx hy ↦ ?_⟩
    have hxy := min_norm_add_norm_sub_le_jamesConstant E hx hy
    linarith

/-- Every subsingleton seminormed space is uniformly non-square. -/
instance (priority := 100) instIsUniformlyNonSquareOfSubsingleton [Subsingleton E] :
    IsUniformlyNonSquare E := by
  rw [isUniformlyNonSquare_iff_jamesConstant_lt_two, jamesConstant_eq_zero_of_subsingleton]
  exact two_pos

end Seminormed

section RealSeminormed

variable (E : Type*) [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] [NontrivialTopology E]

/-- In any real seminormed space with nontrivial seminorm, $1 \le J(E)$. -/
theorem one_le_jamesConstant : 1 ≤ jamesConstant E := by
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  simpa [hu] using min_norm_add_norm_sub_le_jamesConstant E hu.le (by simp : ‖(0 : E)‖ ≤ 1)

/-- **Gao–Lau modulus-of-convexity criterion.** A real seminormed space `E` with nontrivial
seminorm satisfies $J(E) < 2$ if and only if $\delta_E(\varepsilon) > 0$ for some
$\varepsilon \in (0, 2)$. -/
theorem jamesConstant_lt_two_iff_exists_modulusOfConvexity_pos :
    jamesConstant E < 2 ↔ ∃ ε ∈ Ioo (0 : ℝ) 2, 0 < TauCeti.modulusOfConvexity E ε := by
  constructor
  · intro hJ
    have hJ1 : 1 ≤ jamesConstant E := one_le_jamesConstant E
    refine ⟨(jamesConstant E + 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hpos : 0 < 1 - jamesConstant E / 2 := by linarith
    refine hpos.trans_le ((TauCeti.le_modulusOfConvexity_iff E).2 ⟨by linarith, ?_⟩)
    intro x y hx hy hxy
    have hmin := min_norm_add_norm_sub_le_jamesConstant E hx hy
    have hlt_sub : min ‖x + y‖ ‖x - y‖ < ‖x - y‖ := by linarith
    have hmin_eq : min ‖x + y‖ ‖x - y‖ = ‖x + y‖ := by
      rcases min_cases ‖x + y‖ ‖x - y‖ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · linarith
    rw [hmin_eq] at hmin
    linarith
  · rintro ⟨ε, ⟨_, hε2⟩, hδ⟩
    set c := max ε (2 - 2 * TauCeti.modulusOfConvexity E ε)
    have hc_lt : c < 2 := max_lt hε2 (by linarith)
    refine lt_of_le_of_lt ((jamesConstant_le_iff E).2 fun x y hx hy ↦ ?_) hc_lt
    rcases lt_or_ge ‖x - y‖ ε with hxy | hxy
    · exact (min_le_right _ _).trans (hxy.le.trans (le_max_left _ _))
    · have hmod := TauCeti.modulusOfConvexity_le E hx hy hxy
      have hadd : ‖x + y‖ ≤ 2 - 2 * TauCeti.modulusOfConvexity E ε := by linarith
      exact (min_le_left _ _).trans (hadd.trans (le_max_right _ _))

/-- On a real seminormed space with nontrivial seminorm, `IsUniformlyNonSquare` is equivalent to
the positivity of `TauCeti.modulusOfConvexity` at some separation in `(0, 2)`. -/
theorem isUniformlyNonSquare_iff_exists_modulusOfConvexity_pos :
    IsUniformlyNonSquare E ↔ ∃ ε ∈ Ioo (0 : ℝ) 2, 0 < TauCeti.modulusOfConvexity E ε :=
  (isUniformlyNonSquare_iff_jamesConstant_lt_two E).trans
    (jamesConstant_lt_two_iff_exists_modulusOfConvexity_pos E)

end RealSeminormed

/-- The James constant of the real line is `1`. -/
@[simp, grind =]
theorem jamesConstant_real : jamesConstant ℝ = 1 := by
  refine le_antisymm ?_ (one_le_jamesConstant ℝ)
  rw [jamesConstant_le_iff]
  intro x y hx hy
  rw [Real.norm_eq_abs, abs_le] at hx hy
  simp only [Real.norm_eq_abs]
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
  · exact (min_le_right _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact (min_le_left _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact (min_le_left _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact (min_le_right _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The real line `ℝ` is uniformly non-square. -/
theorem isUniformlyNonSquare_real : IsUniformlyNonSquare ℝ := by
  rw [isUniformlyNonSquare_iff_jamesConstant_lt_two, jamesConstant_real]
  norm_num

end NormedSpace

namespace UniformConvexSpace

/-- Every uniformly convex real seminormed space is uniformly non-square. -/
instance (priority := 100) toIsUniformlyNonSquare
    {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] [_root_.UniformConvexSpace E] :
    NormedSpace.IsUniformlyNonSquare E := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub E one_pos
  set η := min (1 / 2) (δ / 2)
  have hη : 0 < η := lt_min one_half_pos (half_pos hδ)
  refine ⟨η, hη, fun x y hx hy ↦ ?_⟩
  rcases lt_or_ge ‖x - y‖ 1 with hxy | hxy
  · have h1 : min ‖x + y‖ ‖x - y‖ ≤ 1 := (min_le_right _ _).trans hxy.le
    have h2 : η ≤ 1 / 2 := min_le_left _ _
    linarith
  · have h1 : min ‖x + y‖ ‖x - y‖ ≤ 2 - δ := (min_le_left _ _).trans (h hx hy hxy)
    have h2 : η ≤ δ / 2 := min_le_right _ _
    linarith

end UniformConvexSpace

namespace LinearIsometry

variable {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- Linear isometric embeddings over any scalar semiring satisfy $J(E) \le J(F)$. -/
theorem jamesConstant_le (f : E →ₗᵢ[𝕜] F) :
    NormedSpace.jamesConstant E ≤ NormedSpace.jamesConstant F := by
  rw [NormedSpace.jamesConstant_le_iff]
  intro x y hx hy
  simpa only [← map_add, ← map_sub, f.norm_map] using
    NormedSpace.min_norm_add_norm_sub_le_jamesConstant F
      (by simpa using hx : ‖f x‖ ≤ 1) (by simpa using hy : ‖f y‖ ≤ 1)

end LinearIsometry

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- Linear isometric equivalences over any scalar semiring preserve
`PaperLib.NormedSpace.jamesConstant`. -/
theorem jamesConstant_eq (f : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.jamesConstant E = NormedSpace.jamesConstant F :=
  le_antisymm (LinearIsometry.jamesConstant_le f.toLinearIsometry)
    (LinearIsometry.jamesConstant_le f.symm.toLinearIsometry)

/-- Linear isometric equivalences preserve `PaperLib.NormedSpace.IsUniformlyNonSquare`. -/
theorem isUniformlyNonSquare_iff (f : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.IsUniformlyNonSquare E ↔ NormedSpace.IsUniformlyNonSquare F := by
  simp only [NormedSpace.isUniformlyNonSquare_iff_jamesConstant_lt_two, jamesConstant_eq f]

end LinearIsometryEquiv

namespace Submodule

variable {R E : Type*} [Ring R] [SeminormedAddCommGroup E] [Module R E]
  [NormedSpace.IsUniformlyNonSquare E]

/-- Every submodule of a uniformly non-square seminormed space is uniformly non-square under the
induced seminorm. -/
instance isUniformlyNonSquare (s : _root_.Submodule R E) : NormedSpace.IsUniformlyNonSquare s := by
  rw [NormedSpace.isUniformlyNonSquare_iff_jamesConstant_lt_two]
  exact lt_of_le_of_lt (LinearIsometry.jamesConstant_le s.subtypeₗᵢ)
    ((NormedSpace.isUniformlyNonSquare_iff_jamesConstant_lt_two E).1 inferInstance)

end Submodule

namespace NormedSpace

section Duality

private lemma add_le_jamesConstant_add_two {F : Type*} [SeminormedAddCommGroup F]
    {u v : F} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u + v‖ + ‖u - v‖ ≤ jamesConstant F + 2 := by
  have hmin := min_norm_add_norm_sub_le_jamesConstant F hu hv
  have hmax : max ‖u + v‖ ‖u - v‖ ≤ 2 :=
    max_le ((norm_add_le u v).trans (by linarith)) ((norm_sub_le u v).trans (by linarith))
  have hsum : ‖u + v‖ + ‖u - v‖ = min ‖u + v‖ ‖u - v‖ + max ‖u + v‖ ‖u - v‖ :=
    (min_add_max ‖u + v‖ ‖u - v‖).symm
  linarith

section KMTBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [_root_.NormedSpace 𝕜 E]

/-- **Kato–Maligranda–Takahashi lower dual bound.** For every normed space `E` over `𝕜`,
$2 J(E) - 2 \le J(E^*)$. -/
theorem two_mul_jamesConstant_sub_two_le_strongDual :
    2 * jamesConstant E - 2 ≤ jamesConstant (StrongDual 𝕜 E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · simp
  · suffices jamesConstant E ≤ (jamesConstant (StrongDual 𝕜 E) + 2) / 2 by linarith
    rw [jamesConstant_le_iff]
    intro x y hx hy
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector' 𝕜 (x + y)
    obtain ⟨g, hg, hgy⟩ := exists_dual_vector' 𝕜 (x - y)
    have hfx_re : re (f x) + re (f y) = ‖x + y‖ := by
      simpa [map_add] using congrArg re hfx
    have hgy_re : re (g x) - re (g y) = ‖x - y‖ := by
      simpa [map_sub] using congrArg re hgy
    have halg : re ((f + g) x) + re ((f - g) y) =
        (re (f x) + re (f y)) + (re (g x) - re (g y)) := by
      simp only [add_apply, sub_apply, map_add, map_sub]
      ring
    have hb1 : re ((f + g) x) ≤ ‖f + g‖ :=
      (re_le_norm _).trans (((f + g).le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx))
    have hb2 : re ((f - g) y) ≤ ‖f - g‖ :=
      (re_le_norm _).trans (((f - g).le_opNorm y).trans
        (mul_le_of_le_one_right (norm_nonneg _) hy))
    have hfg := add_le_jamesConstant_add_two hf.le hg.le
    have h2min : 2 * min ‖x + y‖ ‖x - y‖ ≤ ‖x + y‖ + ‖x - y‖ := by
      linarith [min_le_left ‖x + y‖ ‖x - y‖, min_le_right ‖x + y‖ ‖x - y‖]
    linarith

/-- **Kato–Maligranda–Takahashi upper dual bound.** For every normed space `E` over `𝕜`,
$2 J(E^*) - 2 \le J(E)$. -/
theorem two_mul_jamesConstant_strongDual_sub_two_le :
    2 * jamesConstant (StrongDual 𝕜 E) - 2 ≤ jamesConstant E := by
  suffices jamesConstant (StrongDual 𝕜 E) ≤ (jamesConstant E + 2) / 2 by linarith
  rw [jamesConstant_le_iff]
  intro f g hf hg
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨x, hx, hfx⟩ := (f + g).exists_norm_le_one_re_ge hη
  obtain ⟨y, hy, hgy⟩ := (f - g).exists_norm_le_one_re_ge hη
  have halg : re ((f + g) x) + re ((f - g) y) = re (f (x + y)) + re (g (x - y)) := by
    simp only [add_apply, sub_apply, map_add, map_sub]
    ring
  have hb1 : re (f (x + y)) ≤ ‖x + y‖ :=
    (re_le_norm _).trans ((f.le_of_opNorm_le hf _).trans_eq (one_mul _))
  have hb2 : re (g (x - y)) ≤ ‖x - y‖ :=
    (re_le_norm _).trans ((g.le_of_opNorm_le hg _).trans_eq (one_mul _))
  have hxy := add_le_jamesConstant_add_two hx hy
  have h2min : 2 * min ‖f + g‖ ‖f - g‖ ≤ ‖f + g‖ + ‖f - g‖ := by
    linarith [min_le_left ‖f + g‖ ‖f - g‖, min_le_right ‖f + g‖ ‖f - g‖]
  linarith

/-- Canonical bidual monotonicity $J(E) \le J(E^{**})$ induced by the isometric embedding
`NormedSpace.inclusionInDoubleDualLi`. -/
theorem jamesConstant_le_doubleDual :
    jamesConstant E ≤ jamesConstant (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  LinearIsometry.jamesConstant_le (inclusionInDoubleDualLi 𝕜 (E := E))

/-- The James constant of `StrongDual 𝕜 E` is strictly below `2` if and only if the James constant
of `E` is strictly below `2`. -/
@[simp]
theorem jamesConstant_strongDual_lt_two_iff :
    jamesConstant (StrongDual 𝕜 E) < 2 ↔ jamesConstant E < 2 := by
  have h1 := two_mul_jamesConstant_sub_two_le_strongDual (𝕜 := 𝕜) (E := E)
  have h2 := two_mul_jamesConstant_strongDual_sub_two_le (𝕜 := 𝕜) (E := E)
  constructor <;> intro h <;> linarith

/-- The continuous dual `StrongDual 𝕜 E` is uniformly non-square if and only if `E` is uniformly
non-square. -/
theorem isUniformlyNonSquare_strongDual_iff :
    IsUniformlyNonSquare (StrongDual 𝕜 E) ↔ IsUniformlyNonSquare E := by
  simp only [isUniformlyNonSquare_iff_jamesConstant_lt_two, jamesConstant_strongDual_lt_two_iff]

end KMTBounds

/-- Every uniformly smooth normed space is uniformly non-square. -/
instance (priority := 100) IsUniformlySmooth.toIsUniformlyNonSquare
    {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsUniformlySmooth E] :
    IsUniformlyNonSquare E := by
  have : _root_.UniformConvexSpace (StrongDual ℝ E) :=
    (isUniformlySmooth_iff_uniformConvexSpace_strongDual (𝕜 := ℝ) (E := E)).1 inferInstance
  exact (isUniformlyNonSquare_strongDual_iff (𝕜 := ℝ) (E := E)).1 inferInstance

end Duality

end NormedSpace

namespace InnerProductSpace

section RCLikeBound

/-- In any inner product space `H` over `𝕜`, the James constant satisfies $J(H) \le \sqrt{2}$. -/
theorem jamesConstant_le_sqrt_two (𝕜 : Type*) [RCLike 𝕜] {H : Type*}
    [SeminormedAddCommGroup H] [_root_.InnerProductSpace 𝕜 H] :
    NormedSpace.jamesConstant H ≤ √2 := by
  rw [NormedSpace.jamesConstant_le_iff]
  intro x y hx hy
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    parallelogram_law_with_norm 𝕜 x y
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hmin1 : min ‖x + y‖ ‖x - y‖ ^ 2 ≤ ‖x + y‖ ^ 2 :=
    pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _) 2
  have hmin2 : min ‖x + y‖ ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_right _ _) 2
  exact le_sqrt_of_sq_le (by linarith)

end RCLikeBound

section RCLikeOrtho

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [_root_.InnerProductSpace 𝕜 H]

/-- Whenever an inner product space `H` over `𝕜` contains two orthogonal unit vectors `u` and `v`,
its James constant equals $\sqrt{2}$. -/
theorem jamesConstant_eq_sqrt_two_of_ortho {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hortho : ⟪u, v⟫_𝕜 = 0) :
    NormedSpace.jamesConstant H = √2 := by
  refine le_antisymm (jamesConstant_le_sqrt_two 𝕜 (H := H)) ?_
  have hortho_neg : ⟪u, -v⟫_𝕜 = 0 := by rw [inner_neg_right, hortho, neg_zero]
  have hsq1 : ‖u + v‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v hortho, hu, hv]
    norm_num
  have hsq2 : ‖u - v‖ ^ 2 = 2 := by
    rw [sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (-v) hortho_neg, hu, norm_neg, hv]
    norm_num
  have hn1 : ‖u + v‖ = √2 := by rw [← hsq1, sqrt_sq (norm_nonneg _)]
  have hn2 : ‖u - v‖ = √2 := by rw [← hsq2, sqrt_sq (norm_nonneg _)]
  simpa [hn1, hn2] using NormedSpace.min_norm_add_norm_sub_le_jamesConstant H hu.le hv.le

end RCLikeOrtho

end InnerProductSpace

namespace NormedSpace

/-- On the two-dimensional supremum plane $\ell^\infty_2 = (\mathbb{R}^2, \|\cdot\|_\infty)$, the
James constant attains its maximal value $J(\ell^\infty_2) = 2$. -/
@[simp]
theorem jamesConstant_pi_fin_two : jamesConstant (Fin 2 → ℝ) = 2 := by
  refine le_antisymm (jamesConstant_le_two (Fin 2 → ℝ)) ?_
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![1, -1]
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [x]
  have hy : ‖y‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [y]
  have hadd : 2 ≤ ‖x + y‖ := by
    have h0 := norm_le_pi_norm (x + y) 0
    have hval : ‖(x + y) 0‖ = 2 := by
      simp only [Pi.add_apply, Matrix.cons_val_zero, x, y, Real.norm_eq_abs]
      norm_num
    rwa [hval] at h0
  have hsub : 2 ≤ ‖x - y‖ := by
    have h1 := norm_le_pi_norm (x - y) 1
    have hval : ‖(x - y) 1‖ = 2 := by
      simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, x, y, Real.norm_eq_abs]
      norm_num
    rwa [hval] at h1
  exact (le_min hadd hsub).trans (min_norm_add_norm_sub_le_jamesConstant (Fin 2 → ℝ) hx hy)

/-- The supremum plane $\ell^\infty_2 = (\mathbb{R}^2, \|\cdot\|_\infty)$ is not uniformly
non-square. -/
theorem not_isUniformlyNonSquare_pi_fin_two : ¬ IsUniformlyNonSquare (Fin 2 → ℝ) := by
  rw [isUniformlyNonSquare_iff_jamesConstant_lt_two, jamesConstant_pi_fin_two]
  exact lt_irrefl 2

end NormedSpace

end PaperLib
