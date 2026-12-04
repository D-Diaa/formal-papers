/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.HarmonicConvex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Toader $m$-Convex Sets and Harmonically $(\alpha, m)$-Convex Functions

This module extends `PaperLib.Analysis.Convex.HarmonicConvex` with the general theory of
Toader's $m$-convex sets in real modules, harmonically $m$-convex subsets of `ℝ` (including
their star-shapedness toward `0` for `0 < m < 1` and sharpness at `m = 1`), and İşcan's
harmonically $(\alpha, m)$-convex and harmonically $m$-convex real functions together with
upper harmonic Hermite--Hadamard inequalities and sharpness of the $m$-weight, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.IsMConvexSet`: Toader's $m$-convexity for subsets of a real module.
* `PaperLib.IsHarmonicallyMConvexSet`: harmonically $m$-convex subsets of `ℝ \ {0}`.
* `PaperLib.HarmonicallyAlphaMConvexOn`: İşcan's harmonically $(\alpha, m)$-convex real functions.
* `PaperLib.HarmonicallyMConvexOn`: harmonically $m$-convex real functions.

## Main results

* `PaperLib.isMConvexSet_one_iff_convex`, `PaperLib.isMConvexSet_zero_iff_starConvex`,
  `PaperLib.isMConvexSet_singleton_iff`, `PaperLib.IsMConvexSet.smul_mem`,
  `PaperLib.IsMConvexSet.inter`, `PaperLib.isMConvexSet_iInter`,
  `PaperLib.IsMConvexSet.linear_image`, `PaperLib.IsMConvexSet.prod`,
  `PaperLib.IsMConvexSet.add`, `PaperLib.IsMConvexSet.smul`: endpoint specializations and
  structural closure of Toader $m$-convex sets.
* `PaperLib.isHarmonicallyMConvexSet_Ioi_zero`, `PaperLib.isHarmonicallyMConvexSet_Ioc_zero`,
  `PaperLib.isHarmonicallyMConvexSet_one_Icc_pos`, `PaperLib.IsHarmonicallyMConvexSet.inter`,
  `PaperLib.isHarmonicallyMConvexSet_iff_isMConvexSet_inv`,
  `PaperLib.IsHarmonicallyMConvexSet.mul_mem`, `PaperLib.IsHarmonicallyMConvexSet.smul_subset`,
  `PaperLib.isHarmonicallyMConvexSet_one_Icc_not_smul_subset`: examples, reciprocal
  $m^{-1}$-convexity duality, star-shapedness for `0 < m < 1`, and sharpness at `m = 1`.
* `PaperLib.harmonicallyAlphaMConvexOn_one_iff`, `PaperLib.harmonicallyMConvexOn_one_iff`,
  `PaperLib.HarmonicallyMConvexOn.add`, `PaperLib.HarmonicallyMConvexOn.smul`,
  `PaperLib.HarmonicallyMConvexOn.sup`, `PaperLib.harmonicallyMConvexOn_id_Ioi`,
  `PaperLib.harmonicallyMConvexOn_sq_Ioi`, `PaperLib.harmonicallyMConvexOn_neg_inv_Ioi`,
  `PaperLib.harmonicallyMConvexOn_const_nonpos`: parameter reductions, cone/lattice closure,
  and model examples.
* `PaperLib.HarmonicallyAlphaMConvexOn.hermiteHadamard_le`,
  `PaperLib.HarmonicallyMConvexOn.hermiteHadamard_le`,
  `PaperLib.HarmonicallyMConvexOn.hermiteHadamard_le_Ioi`,
  `PaperLib.HarmonicallyMConvexOn.hermiteHadamard_le_unscaled_of_nonneg`,
  `PaperLib.exists_harmonicallyMConvexOn_gt_unscaled_hermiteHadamard`: İşcan's upper harmonic
  $(\alpha, m)$-convex and $m$-convex Hermite--Hadamard inequalities and sharpness of the
  $m$-weight.

## References

* G. Toader (1984), *Some generalizations of the convexity*, Proceedings of the Colloquium
  on Approximation and Optimization, Cluj-Napoca, 329--338.
* İ. İşcan (2016), *Hermite--Hadamard type inequalities for harmonically $(\alpha, m)$-convex
  functions*, Hacettepe Journal of Mathematics and Statistics 45(2), 381--390.
* E. Set, M. Sardari, M. E. Özdemir, and J. Rooin (2012), *On Generalizations of the
  Hadamard Inequality for $(\alpha, m)$-Convex Functions*, Kyungpook Mathematical Journal
  52(3), `doi:10.5666/kmj.2012.52.3.307`.
* C. P. Niculescu and L.-E. Persson (2004), *Old and New on the Hermite--Hadamard
  Inequality*, Real Analysis Exchange 29(2), `doi:10.14321/realanalexch.29.2.0663`.
* C. P. Niculescu and L.-E. Persson (2018), *Convex Functions and Their Applications*,
  Springer, `doi:10.1007/978-3-319-78337-6`.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace PaperLib

/-! ### 1. Toader $m$-Convex Sets in Real Modules -/

section MConvexSet

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- Toader's $m$-convexity for subsets of a real module: $s \subseteq E$ is *$m$-convex* if
$t \cdot b + (m (1 - t)) \cdot a \in s$ for all $a, b \in s$ and $t \in [0, 1]$. -/
@[expose]
def IsMConvexSet (m : ℝ) (s : Set E) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    t • b + (m * (1 - t)) • a ∈ s

/-- Definitional unfolding of `PaperLib.IsMConvexSet`. -/
theorem isMConvexSet_def (m : ℝ) (s : Set E) :
    IsMConvexSet m s =
      (∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t • b + (m * (1 - t)) • a ∈ s) := rfl

/-- Characterization of `PaperLib.IsMConvexSet`. -/
@[grind =]
theorem isMConvexSet_iff {m : ℝ} {s : Set E} :
    IsMConvexSet m s ↔
      ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t • b + (m * (1 - t)) • a ∈ s := Iff.rfl

/-- At $m = 1$, Toader $m$-convexity coincides with classical `ℝ`-convexity. -/
theorem isMConvexSet_one_iff_convex {s : Set E} :
    IsMConvexSet 1 s ↔ Convex ℝ s := by
  constructor
  · intro hs x hx y hy a b ha hb hab
    have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    have h := hs hy hx ha_mem
    rwa [one_mul, show 1 - a = b by linarith] at h
  · intro hs a ha b hb t ht
    rw [one_mul]
    exact hs hb ha ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)

/-- At $m = 0$, Toader $m$-convexity coincides with star-convexity at the origin `0`. -/
theorem isMConvexSet_zero_iff_starConvex {s : Set E} :
    IsMConvexSet 0 s ↔ StarConvex ℝ 0 s := by
  constructor
  · intro hs y hy a b ha hb hab
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have h := hs hy hy hb_mem
    rw [zero_mul, zero_smul, add_zero] at h
    rwa [smul_zero, zero_add]
  · intro hs _ _ b hb t ht
    rw [zero_mul, zero_smul, add_zero]
    have h := hs hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rwa [smul_zero, zero_add] at h

/-- Every $m$-convex set is closed under scalar multiplication by $m$ (evaluating at $t = 0$). -/
theorem IsMConvexSet.smul_mem {m : ℝ} {s : Set E} (hs : IsMConvexSet m s)
    {a : E} (ha : a ∈ s) : m • a ∈ s := by
  have h := hs ha ha ⟨le_rfl, zero_le_one⟩
  rwa [zero_smul, zero_add, sub_zero, mul_one] at h

/-- Any $m$-convex set containing `0` is star-shaped at `0`: `t • b ∈ s` for all `b ∈ s` and
`t ∈ [0, 1]`. -/
theorem IsMConvexSet.smul_mem_of_zero_mem {m : ℝ} {s : Set E} (hs : IsMConvexSet m s)
    (h0 : (0 : E) ∈ s) {b : E} (hb : b ∈ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • b ∈ s := by
  have h := hs h0 hb ht
  rwa [smul_zero, add_zero] at h

/-- The empty set is $m$-convex for every $m \in \mathbb{R}$. -/
theorem isMConvexSet_empty (m : ℝ) : IsMConvexSet m (∅ : Set E) :=
  fun _ ha ↦ False.elim ha

/-- The whole module `univ` is $m$-convex for every $m \in \mathbb{R}$. -/
theorem isMConvexSet_univ (m : ℝ) : IsMConvexSet m (univ : Set E) :=
  fun _ _ _ _ _ _ ↦ mem_univ _

/-- The singleton `{0}` is $m$-convex for every $m \in \mathbb{R}$. -/
theorem isMConvexSet_zero (m : ℝ) : IsMConvexSet m ({0} : Set E) := by
  rintro a rfl b rfl t _
  simp

/-- A singleton `{x}` is $m$-convex if and only if $m \cdot x = x$. -/
theorem isMConvexSet_singleton_iff {m : ℝ} {x : E} :
    IsMConvexSet m ({x} : Set E) ↔ m • x = x := by
  constructor
  · intro hs
    exact hs.smul_mem (mem_singleton x)
  · rintro hmx a rfl b rfl t _
    rw [mem_singleton_iff, mul_comm m (1 - t), mul_smul, hmx, ← add_smul,
      add_sub_cancel, one_smul]

/-- At $m = 1$, every singleton `{x}` is $1$-convex. -/
theorem isMConvexSet_one_singleton (x : E) : IsMConvexSet 1 ({x} : Set E) :=
  isMConvexSet_singleton_iff.mpr (one_smul ℝ x)

/-- Binary intersection of $m$-convex sets is $m$-convex. -/
theorem IsMConvexSet.inter {m : ℝ} {s₁ s₂ : Set E}
    (h₁ : IsMConvexSet m s₁) (h₂ : IsMConvexSet m s₂) :
    IsMConvexSet m (s₁ ∩ s₂) :=
  fun _ ha _ hb _ ht ↦ ⟨h₁ ha.1 hb.1 ht, h₂ ha.2 hb.2 ht⟩

/-- Arbitrary indexed intersection of $m$-convex sets is $m$-convex. -/
theorem isMConvexSet_iInter {ι : Sort*} {m : ℝ} {s : ι → Set E}
    (hs : ∀ i, IsMConvexSet m (s i)) :
    IsMConvexSet m (⋂ i, s i) :=
  fun _ ha _ hb _ ht ↦ mem_iInter.mpr fun i ↦ hs i (mem_iInter.mp ha i) (mem_iInter.mp hb i) ht

/-- Image of an $m$-convex set under an `ℝ`-linear map is $m$-convex. -/
theorem IsMConvexSet.linear_image {m : ℝ} {s : Set E} (hs : IsMConvexSet m s)
    (L : E →ₗ[ℝ] F) : IsMConvexSet m (L '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht
  refine ⟨t • b + (m * (1 - t)) • a, hs ha hb ht, ?_⟩
  rw [map_add, map_smul, map_smul]

/-- Preimage of an $m$-convex set under an `ℝ`-linear map is $m$-convex. -/
theorem IsMConvexSet.linear_preimage {m : ℝ} {u : Set F} (hu : IsMConvexSet m u)
    (L : E →ₗ[ℝ] F) : IsMConvexSet m (L ⁻¹' u) := by
  intro a ha b hb t ht
  change L (t • b + (m * (1 - t)) • a) ∈ u
  rw [map_add, map_smul, map_smul]
  exact hu ha hb ht

/-- Cartesian product of two $m$-convex sets is $m$-convex. -/
theorem IsMConvexSet.prod {m : ℝ} {s : Set E} {u : Set F}
    (hs : IsMConvexSet m s) (hu : IsMConvexSet m u) :
    IsMConvexSet m (s ×ˢ u) :=
  fun _ ha _ hb _ ht ↦ ⟨hs ha.1 hb.1 ht, hu ha.2 hb.2 ht⟩

/-- Pointwise Minkowski sum of two $m$-convex sets is $m$-convex. -/
theorem IsMConvexSet.add {m : ℝ} {s₁ s₂ : Set E}
    (h₁ : IsMConvexSet m s₁) (h₂ : IsMConvexSet m s₂) :
    IsMConvexSet m (s₁ + s₂) := by
  rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩ _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩ t ht
  refine ⟨t • b₁ + (m * (1 - t)) • a₁, h₁ ha₁ hb₁ ht,
    t • b₂ + (m * (1 - t)) • a₂, h₂ ha₂ hb₂ ht, ?_⟩
  rw [smul_add, smul_add, add_add_add_comm]

/-- Pointwise real scalar multiple `c • s` of an $m$-convex set is $m$-convex for any `c : ℝ`. -/
theorem IsMConvexSet.smul {m : ℝ} {s : Set E} (hs : IsMConvexSet m s) (c : ℝ) :
    IsMConvexSet m (c • s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht
  refine ⟨t • b + (m * (1 - t)) • a, hs ha hb ht, ?_⟩
  dsimp only
  rw [smul_add, smul_comm c t b, smul_comm c (m * (1 - t)) a]

end MConvexSet

/-! ### 2. Harmonically $m$-Convex Subsets of `ℝ` and Star-Shapedness -/

section HarmonicallyMConvexSet

/-- A subset $s \subseteq \mathbb{R}$ is *harmonically $m$-convex* if $0 \notin s$ and for all
$x, y \in s$ and $t \in [0, 1]$, the denominator $t m x + (1 - t) y$ is nonzero and the weighted
harmonic combination $\frac{m x y}{t m x + (1 - t) y}$ belongs to $s$. -/
@[expose]
def IsHarmonicallyMConvexSet (m : ℝ) (s : Set ℝ) : Prop :=
  (0 : ℝ) ∉ s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * m * x + (1 - t) * y ≠ 0 ∧ m * x * y / (t * m * x + (1 - t) * y) ∈ s

/-- Definitional unfolding of `PaperLib.IsHarmonicallyMConvexSet`. -/
theorem isHarmonicallyMConvexSet_def (m : ℝ) (s : Set ℝ) :
    IsHarmonicallyMConvexSet m s =
      ((0 : ℝ) ∉ s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * m * x + (1 - t) * y ≠ 0 ∧ m * x * y / (t * m * x + (1 - t) * y) ∈ s) := rfl

/-- Characterization of `PaperLib.IsHarmonicallyMConvexSet`. -/
@[grind =]
theorem isHarmonicallyMConvexSet_iff {m : ℝ} {s : Set ℝ} :
    IsHarmonicallyMConvexSet m s ↔
      (0 : ℝ) ∉ s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * m * x + (1 - t) * y ≠ 0 ∧ m * x * y / (t * m * x + (1 - t) * y) ∈ s := Iff.rfl

/-- Every element of a harmonically $m$-convex set is nonzero. -/
theorem IsHarmonicallyMConvexSet.ne_zero {m : ℝ} {s : Set ℝ}
    (hs : IsHarmonicallyMConvexSet m s) {x : ℝ} (hx : x ∈ s) : x ≠ 0 := by
  rintro rfl
  exact hs.1 hx

/-- Evaluating at $t = 0$ with $y = x$ shows $m x \in s$ for every $x \in s$. -/
theorem IsHarmonicallyMConvexSet.mul_self_mem {m : ℝ} {s : Set ℝ}
    (hs : IsHarmonicallyMConvexSet m s) {x : ℝ} (hx : x ∈ s) : m * x ∈ s := by
  have hx0 : x ≠ 0 := hs.ne_zero hx
  have h := (hs.2 hx hx ⟨le_rfl, zero_le_one⟩).2
  rwa [zero_mul, zero_mul, zero_add, sub_zero, one_mul, mul_div_cancel_right₀ _ hx0] at h

/-- The empty set is harmonically $m$-convex for every $m \in \mathbb{R}$. -/
theorem isHarmonicallyMConvexSet_empty (m : ℝ) : IsHarmonicallyMConvexSet m ∅ :=
  ⟨notMem_empty 0, fun _ hx ↦ False.elim hx⟩

private lemma harmonicMComb_den_pos {m x y t : ℝ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < t * m * x + (1 - t) * y := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos ht_pos hm) hx)
      (mul_nonneg (sub_nonneg.mpr ht.2) hy.le)

/-- The open positive half-line $(0, \infty)$ is harmonically $m$-convex for every $m > 0$. -/
theorem isHarmonicallyMConvexSet_Ioi_zero {m : ℝ} (hm : 0 < m) :
    IsHarmonicallyMConvexSet m (Ioi 0) := by
  refine ⟨fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl 0 h, fun x hx y hy t ht ↦ ?_⟩
  have hden : 0 < t * m * x + (1 - t) * y := harmonicMComb_den_pos hm hx hy ht
  exact ⟨hden.ne', div_pos (mul_pos (mul_pos hm hx) hy) hden⟩

/-- Every half-open interval $(0, b]$ is harmonically $m$-convex for $0 < m \le 1$. -/
theorem isHarmonicallyMConvexSet_Ioc_zero {m b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    IsHarmonicallyMConvexSet m (Ioc 0 b) := by
  refine ⟨fun h ↦ lt_irrefl 0 h.1, fun x hx y hy t ht ↦ ?_⟩
  have hden : 0 < t * m * x + (1 - t) * y := harmonicMComb_den_pos hm0 hx.1 hy.1 ht
  refine ⟨hden.ne', div_pos (mul_pos (mul_pos hm0 hx.1) hy.1) hden, ?_⟩
  rw [div_le_iff₀ hden]
  have hmx : m * x ≤ b := by
    calc m * x ≤ 1 * b := mul_le_mul hm1 hx.2 hx.1.le zero_le_one
      _ = b := one_mul b
  have h1 : t * m * x * y ≤ t * m * x * b :=
    mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (mul_nonneg ht.1 hm0.le) hx.1.le)
  have h2 : (1 - t) * (m * x) * y ≤ (1 - t) * b * y :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmx (sub_nonneg.mpr ht.2)) hy.1.le
  linarith

/-- At $m = 1$, every positive closed interval $[a, b]$ ($a > 0$) is harmonically $1$-convex. -/
theorem isHarmonicallyMConvexSet_one_Icc_pos {a b : ℝ} (ha : 0 < a) :
    IsHarmonicallyMConvexSet 1 (Icc a b) := by
  refine ⟨fun h ↦ (ha.trans_le h.1).false, fun x hx y hy t ht ↦ ?_⟩
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hy_pos : 0 < y := ha.trans_le hy.1
  have hden : 0 < t * 1 * x + (1 - t) * y := harmonicMComb_den_pos zero_lt_one hx_pos hy_pos ht
  refine ⟨hden.ne', ?_, ?_⟩
  · rw [le_div_iff₀ hden]
    have h1 : t * a * x ≤ t * y * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 ht.1) hx_pos.le
    have h2 : (1 - t) * a * y ≤ (1 - t) * x * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2)) hy_pos.le
    linarith
  · rw [div_le_iff₀ hden]
    have h1 : t * x * y ≤ t * x * b :=
      mul_le_mul_of_nonneg_left hy.2 (mul_nonneg ht.1 hx_pos.le)
    have h2 : (1 - t) * x * y ≤ (1 - t) * b * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2)) hy_pos.le
    linarith

/-- Binary intersection of harmonically $m$-convex sets is harmonically $m$-convex. -/
theorem IsHarmonicallyMConvexSet.inter {m : ℝ} {s₁ s₂ : Set ℝ}
    (h₁ : IsHarmonicallyMConvexSet m s₁) (h₂ : IsHarmonicallyMConvexSet m s₂) :
    IsHarmonicallyMConvexSet m (s₁ ∩ s₂) :=
  ⟨fun h ↦ h₁.1 h.1, fun _ hx _ hy _ ht ↦
    ⟨(h₁.2 hx.1 hy.1 ht).1, (h₁.2 hx.1 hy.1 ht).2, (h₂.2 hx.2 hy.2 ht).2⟩⟩

/-- **Reciprocal Duality with Toader $m^{-1}$-Convexity**: for $m > 0$ and
$s \subseteq (0, \infty)$, $s$ is harmonically $m$-convex if and only if its reciprocal image
$s^{-1}$ is Toader $m^{-1}$-convex. -/
theorem isHarmonicallyMConvexSet_iff_isMConvexSet_inv {m : ℝ} (hm : 0 < m) {s : Set ℝ}
    (hs_pos : s ⊆ Ioi (0 : ℝ)) :
    IsHarmonicallyMConvexSet m s ↔ IsMConvexSet m⁻¹ (Inv.inv '' s) := by
  have hm_ne : m ≠ 0 := hm.ne'
  constructor
  · rintro hs _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
    have hx_pos : 0 < x := hs_pos hx
    have hy_pos : 0 < y := hs_pos hy
    obtain ⟨hden, hz⟩ := hs.2 hx hy ht
    refine ⟨m * x * y / (t * m * x + (1 - t) * y), hz, ?_⟩
    simp only [smul_eq_mul]
    field_simp [hx_pos.ne', hy_pos.ne', hm_ne, hden]
  · intro hinv
    refine ⟨fun h0 ↦ lt_irrefl 0 (hs_pos h0), fun x hx y hy t ht ↦ ?_⟩
    have hx_pos : 0 < x := hs_pos hx
    have hy_pos : 0 < y := hs_pos hy
    have hden : 0 < t * m * x + (1 - t) * y := harmonicMComb_den_pos hm hx_pos hy_pos ht
    obtain ⟨z, hz, hzeq⟩ := hinv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ht
    refine ⟨hden.ne', ?_⟩
    have hinv_eq : (z⁻¹)⁻¹ = (t • y⁻¹ + (m⁻¹ * (1 - t)) • x⁻¹)⁻¹ := congrArg Inv.inv hzeq
    rw [inv_inv] at hinv_eq
    have hrhs : (t • y⁻¹ + (m⁻¹ * (1 - t)) • x⁻¹)⁻¹ =
        m * x * y / (t * m * x + (1 - t) * y) := by
      simp only [smul_eq_mul]
      field_simp [hx_pos.ne', hy_pos.ne', hm_ne, hden.ne']
    rwa [← hrhs, ← hinv_eq]

private lemma mul_mem_of_mem_Icc_base {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) {s : Set ℝ}
    (hs : IsHarmonicallyMConvexSet m s) {r : ℝ} (hr : r ∈ Icc m 1) {x : ℝ} (hx : x ∈ s) :
    r * x ∈ s := by
  have hx0 : x ≠ 0 := hs.ne_zero hx
  have hm_pos : 0 < m := hm.1
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm.2
  have hr_pos : 0 < r := hm_pos.trans_le hr.1
  have hden_u : 0 < r * (1 - m) := mul_pos hr_pos h1m_pos
  let u : ℝ := (r - m) / (r * (1 - m))
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hr.1) hden_u.le, (div_le_one hden_u).mpr ?_⟩
    nlinarith [hr.2]
  have hmem := (hs.2 hx hx hu).2
  have hden_eq : u * m * x + (1 - u) * x = m * x / r := by
    dsimp only [u]
    field_simp [h1m_pos.ne', hr_pos.ne']
    ring
  have heq : m * x * x / (u * m * x + (1 - u) * x) = r * x := by
    rw [hden_eq]
    field_simp [hx0, hm_pos.ne', hr_pos.ne']
  rwa [heq] at hmem

private lemma mul_mem_of_mem_Icc_pow {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) {s : Set ℝ}
    (hs : IsHarmonicallyMConvexSet m s) :
    ∀ n : ℕ, ∀ {r : ℝ}, r ∈ Icc (m ^ (n + 1)) (m ^ n) → ∀ {x : ℝ}, x ∈ s → r * x ∈ s
  | 0, r, hr, x, hx => by
    rw [pow_one, pow_zero] at hr
    exact mul_mem_of_mem_Icc_base hm hs hr hx
  | n + 1, r, hr, x, hx => by
    have hm_pos : 0 < m := hm.1
    have hmx : m * x ∈ s := mul_mem_of_mem_Icc_base hm hs ⟨le_rfl, hm.2.le⟩ hx
    have hr_div : r / m ∈ Icc (m ^ (n + 1)) (m ^ n) := by
      refine ⟨(le_div_iff₀ hm_pos).mpr ?_, (div_le_iff₀ hm_pos).mpr ?_⟩
      · simpa only [pow_succ] using hr.1
      · simpa only [pow_succ] using hr.2
    have hmem := mul_mem_of_mem_Icc_pow hm hs n hr_div hmx
    rwa [← mul_assoc, div_mul_cancel₀ r hm_pos.ne'] at hmem

/-- **Star-Shapedness of Harmonically $m$-Convex Sets for $0 < m < 1$** (pointwise form): if
$m \in (0, 1)$ and $s \subseteq \mathbb{R}$ is harmonically $m$-convex, then $t x \in s$ for every
$t \in (0, 1]$ and $x \in s$. -/
theorem IsHarmonicallyMConvexSet.mul_mem {m : ℝ} {s : Set ℝ}
    (hs : IsHarmonicallyMConvexSet m s) (hm : m ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ s) : t * x ∈ s := by
  classical
  have hex : ∃ n : ℕ, m ^ (n + 1) ≤ t := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ht.1 hm.2
    refine ⟨N, le_trans ?_ hN.le⟩
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hm.1.le N) hm.2.le
  let n : ℕ := Nat.find hex
  have hn_lo : m ^ (n + 1) ≤ t := Nat.find_spec hex
  have hn_hi : t ≤ m ^ n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, pow_zero]
      exact ht.2
    · obtain ⟨k, hnk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hlt : k < n := hnk ▸ Nat.lt_succ_self k
      have hnot : ¬ m ^ (k + 1) ≤ t := Nat.find_min hex hlt
      rw [hnk]
      exact le_of_not_ge hnot
  exact mul_mem_of_mem_Icc_pow hm hs n ⟨hn_lo, hn_hi⟩ hx

/-- **Star-Shapedness of Harmonically $m$-Convex Sets for $0 < m < 1$** (set-scaling form): if
$m \in (0, 1)$ and $s \subseteq \mathbb{R}$ is harmonically $m$-convex, then $t \cdot s \subseteq s$
for every $t \in (0, 1]$. -/
theorem IsHarmonicallyMConvexSet.smul_subset {m : ℝ} {s : Set ℝ}
    (hs : IsHarmonicallyMConvexSet m s) (hm : m ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : t • s ⊆ s := by
  rintro _ ⟨x, hx, rfl⟩
  exact hs.mul_mem hm ht hx

/-- **Sharpness of $m < 1$ in `PaperLib.IsHarmonicallyMConvexSet.smul_subset`**: at the boundary
$m = 1$, the compact interval $[1, 2]$ is harmonically $1$-convex, yet
$(1/2) \cdot [1, 2] \nsubseteq [1, 2]$. -/
theorem isHarmonicallyMConvexSet_one_Icc_not_smul_subset :
    IsHarmonicallyMConvexSet 1 (Icc (1 : ℝ) 2) ∧
      ¬ ((2⁻¹ : ℝ) • Icc (1 : ℝ) 2 ⊆ Icc (1 : ℝ) 2) := by
  refine ⟨isHarmonicallyMConvexSet_one_Icc_pos zero_lt_one, fun hsub ↦ ?_⟩
  have hmem : (2⁻¹ : ℝ) • (1 : ℝ) ∈ Icc (1 : ℝ) 2 :=
    hsub (smul_mem_smul_set ⟨le_rfl, by norm_num⟩)
  simp only [smul_eq_mul, mul_one, mem_Icc] at hmem
  norm_num at hmem

end HarmonicallyMConvexSet

/-! ### 3. Harmonically $(\alpha, m)$-Convex and Harmonically $m$-Convex Functions -/

section HarmonicallyAlphaMConvexOn

/-- İşcan's *harmonically $(\alpha, m)$-convex* real-valued functions on $s \subseteq \mathbb{R}$:
$s$ is harmonically $m$-convex and
$f\left(\frac{m x y}{t m x + (1 - t) y}\right) \le t^\alpha f(y) + m (1 - t)^\alpha f(x)$
for all $x, y \in s$ and $t \in [0, 1]$. -/
@[expose]
def HarmonicallyAlphaMConvexOn (α m : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsHarmonicallyMConvexSet m s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (m * x * y / (t * m * x + (1 - t) * y)) ≤ t ^ α * f y + m * (1 - t) ^ α * f x

/-- Definitional unfolding of `PaperLib.HarmonicallyAlphaMConvexOn`. -/
theorem harmonicallyAlphaMConvexOn_def (α m : ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    HarmonicallyAlphaMConvexOn α m s f =
      (IsHarmonicallyMConvexSet m s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (m * x * y / (t * m * x + (1 - t) * y)) ≤ t ^ α * f y + m * (1 - t) ^ α * f x) := rfl

/-- Characterization of `PaperLib.HarmonicallyAlphaMConvexOn`. -/
@[grind =]
theorem harmonicallyAlphaMConvexOn_iff {α m : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyAlphaMConvexOn α m s f ↔
      IsHarmonicallyMConvexSet m s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (m * x * y / (t * m * x + (1 - t) * y)) ≤ t ^ α * f y + m * (1 - t) ^ α * f x := Iff.rfl

/-- A real-valued function $f$ is *harmonically $m$-convex* on $s \subseteq \mathbb{R}$ if $s$ is
harmonically $m$-convex and
$f\left(\frac{m x y}{t m x + (1 - t) y}\right) \le t f(y) + m (1 - t) f(x)$ for all $x, y \in s$
and $t \in [0, 1]$. -/
@[expose]
def HarmonicallyMConvexOn (m : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsHarmonicallyMConvexSet m s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (m * x * y / (t * m * x + (1 - t) * y)) ≤ t * f y + m * (1 - t) * f x

/-- Definitional unfolding of `PaperLib.HarmonicallyMConvexOn`. -/
theorem harmonicallyMConvexOn_def (m : ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    HarmonicallyMConvexOn m s f =
      (IsHarmonicallyMConvexSet m s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (m * x * y / (t * m * x + (1 - t) * y)) ≤ t * f y + m * (1 - t) * f x) := rfl

/-- Characterization of `PaperLib.HarmonicallyMConvexOn`. -/
@[grind =]
theorem harmonicallyMConvexOn_iff {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyMConvexOn m s f ↔
      IsHarmonicallyMConvexSet m s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (m * x * y / (t * m * x + (1 - t) * y)) ≤ t * f y + m * (1 - t) * f x := Iff.rfl

/-- At $\alpha = 1$, harmonic $(\alpha, m)$-convexity coincides with harmonic $m$-convexity. -/
theorem harmonicallyAlphaMConvexOn_one_iff {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyAlphaMConvexOn 1 m s f ↔ HarmonicallyMConvexOn m s f := by
  rw [harmonicallyAlphaMConvexOn_iff, harmonicallyMConvexOn_iff]
  refine and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [Real.rpow_one, Real.rpow_one]

/-- At $m = 1$, harmonic $m$-convexity coincides with `PaperLib.HarmonicallyConvexOn`. -/
theorem harmonicallyMConvexOn_one_iff {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyMConvexOn 1 s f ↔ HarmonicallyConvexOn s f := by
  rw [harmonicallyMConvexOn_iff, isHarmonicallyMConvexSet_iff, harmonicallyConvexOn_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ forall₂_congr fun t _ ↦ ?_
    rw [mul_one, one_mul]
  · refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ forall₂_congr fun t _ ↦ ?_
    rw [mul_one, one_mul, one_mul]

/-- Sum of two harmonically $(\alpha, m)$-convex functions on $s$ is harmonically
$(\alpha, m)$-convex on $s$. -/
theorem HarmonicallyAlphaMConvexOn.add {α m : ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HarmonicallyAlphaMConvexOn α m s f) (hg : HarmonicallyAlphaMConvexOn α m s g) :
    HarmonicallyAlphaMConvexOn α m s (f + g) :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.add_apply]
    linarith [hf.2 hx hy ht, hg.2 hx hy ht]⟩

/-- Scaling a harmonically $(\alpha, m)$-convex function by a nonnegative constant preserves
harmonic $(\alpha, m)$-convexity. -/
theorem HarmonicallyAlphaMConvexOn.smul {α m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyAlphaMConvexOn α m s f) {c : ℝ} (hc : 0 ≤ c) :
    HarmonicallyAlphaMConvexOn α m s (c • f) :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ht) hc
    linarith⟩

/-- Pointwise maximum of two harmonically $(\alpha, m)$-convex functions on $s$ is harmonically
$(\alpha, m)$-convex when $m \ge 0$. -/
theorem HarmonicallyAlphaMConvexOn.sup {α m : ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HarmonicallyAlphaMConvexOn α m s f) (hg : HarmonicallyAlphaMConvexOn α m s g)
    (hm : 0 ≤ m) :
    HarmonicallyAlphaMConvexOn α m s (fun x ↦ max (f x) (g x)) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ max_le ?_ ?_⟩
  · have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht.1 α
    have h1tα : 0 ≤ m * (1 - t) ^ α := mul_nonneg hm (Real.rpow_nonneg (sub_nonneg.mpr ht.2) α)
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (f y) (g y)) htα
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (f x) (g x)) h1tα
    linarith [hf.2 hx hy ht]
  · have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht.1 α
    have h1tα : 0 ≤ m * (1 - t) ^ α := mul_nonneg hm (Real.rpow_nonneg (sub_nonneg.mpr ht.2) α)
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (f y) (g y)) htα
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (f x) (g x)) h1tα
    linarith [hg.2 hx hy ht]

/-- Sum of two harmonically $m$-convex functions on $s$ is harmonically $m$-convex on $s$. -/
theorem HarmonicallyMConvexOn.add {m : ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HarmonicallyMConvexOn m s f) (hg : HarmonicallyMConvexOn m s g) :
    HarmonicallyMConvexOn m s (f + g) :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.add_apply]
    linarith [hf.2 hx hy ht, hg.2 hx hy ht]⟩

/-- Scaling a harmonically $m$-convex function by a nonnegative constant preserves harmonic
$m$-convexity. -/
theorem HarmonicallyMConvexOn.smul {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyMConvexOn m s f) {c : ℝ} (hc : 0 ≤ c) :
    HarmonicallyMConvexOn m s (c • f) :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ht) hc
    linarith⟩

/-- Pointwise maximum `fun x ↦ max (f x) (g x)` of two harmonically $m$-convex functions is
harmonically $m$-convex whenever $m \ge 0$. -/
theorem HarmonicallyMConvexOn.sup {m : ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HarmonicallyMConvexOn m s f) (hg : HarmonicallyMConvexOn m s g) (hm : 0 ≤ m) :
    HarmonicallyMConvexOn m s (fun x ↦ max (f x) (g x)) := by
  rw [← harmonicallyAlphaMConvexOn_one_iff] at hf hg ⊢
  exact hf.sup hg hm

/-- The identity function `fun x ↦ x` is harmonically $m$-convex on $(0, \infty)$ for every
$m \in (0, 1]$. -/
theorem harmonicallyMConvexOn_id_Ioi {m : ℝ} (hm : m ∈ Ioc (0 : ℝ) 1) :
    HarmonicallyMConvexOn m (Ioi 0) (fun x ↦ x) := by
  refine ⟨isHarmonicallyMConvexSet_Ioi_zero hm.1, fun x hx y hy t ht ↦ ?_⟩
  have hden : 0 < t * m * x + (1 - t) * y := harmonicMComb_den_pos hm.1 hx hy ht
  rw [div_le_iff₀ hden]
  have hsq : 0 ≤ t * (1 - t) * (y - m * x) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  nlinarith

/-- The quadratic function `fun x ↦ x ^ 2` is harmonically $m$-convex on $(0, \infty)$ for every
$m \in (0, 1]$. -/
theorem harmonicallyMConvexOn_sq_Ioi {m : ℝ} (hm : m ∈ Ioc (0 : ℝ) 1) :
    HarmonicallyMConvexOn m (Ioi 0) (fun x ↦ x ^ 2) := by
  refine ⟨isHarmonicallyMConvexSet_Ioi_zero hm.1, fun x hx y hy t ht ↦ ?_⟩
  have hden : 0 < t * m * x + (1 - t) * y := harmonicMComb_den_pos hm.1 hx hy ht
  have hid := (harmonicallyMConvexOn_id_Ioi hm).2 hx hy ht
  have hpos : 0 ≤ m * x * y / (t * m * x + (1 - t) * y) :=
    div_nonneg (mul_nonneg (mul_nonneg hm.1.le hx.le) hy.le) hden.le
  have hsq1 : (m * x * y / (t * m * x + (1 - t) * y)) ^ 2 ≤ (t * y + m * (1 - t) * x) ^ 2 :=
    pow_le_pow_left₀ hpos hid 2
  have hterm1 : 0 ≤ t * (1 - t) * (y - m * x) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  have hterm2 : 0 ≤ m * (1 - m) * (1 - t) * x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hm.1.le (sub_nonneg.mpr hm.2)) (sub_nonneg.mpr ht.2))
      (sq_nonneg x)
  nlinarith

/-- The negative reciprocal function `fun x ↦ -x⁻¹` is harmonically $m$-convex on $(0, \infty)$
for every $m \in (0, 1]$. -/
theorem harmonicallyMConvexOn_neg_inv_Ioi {m : ℝ} (hm : m ∈ Ioc (0 : ℝ) 1) :
    HarmonicallyMConvexOn m (Ioi 0) (fun x ↦ -x⁻¹) := by
  refine ⟨isHarmonicallyMConvexSet_Ioi_zero hm.1, fun x hx y hy t ht ↦ ?_⟩
  have hm_ne : m ≠ 0 := hm.1.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hy_ne : y ≠ 0 := hy.ne'
  have hden : 0 < t * m * x + (1 - t) * y := harmonicMComb_den_pos hm.1 hx hy ht
  have hlhs : -(m * x * y / (t * m * x + (1 - t) * y))⁻¹ =
      -t * y⁻¹ - (1 - t) / (m * x) := by
    field_simp [hm_ne, hx_ne, hy_ne, hden.ne']
    ring
  dsimp only
  rw [hlhs]
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
  have hgap : m * (1 - t) * x⁻¹ ≤ (1 - t) / (m * x) := by
    rw [show m * (1 - t) * x⁻¹ = m * (1 - t) / x by ring]
    rw [div_le_div_iff₀ hx (mul_pos hm.1 hx)]
    have hnonneg : 0 ≤ (1 - m ^ 2) * (1 - t) * x :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hm_sq) (sub_nonneg.mpr ht.2)) hx.le
    nlinarith
  linarith

/-- Any nonpositive constant function `fun _ ↦ c` ($c \le 0$) is harmonically $m$-convex on a
harmonically $m$-convex set $s$ whenever $m \le 1$. -/
theorem harmonicallyMConvexOn_const_nonpos {m c : ℝ} {s : Set ℝ}
    (hs : IsHarmonicallyMConvexSet m s) (hm : m ≤ 1) (hc : c ≤ 0) :
    HarmonicallyMConvexOn m s (fun _ ↦ c) := by
  refine ⟨hs, fun _ _ _ _ t ht ↦ ?_⟩
  have hnonneg : 0 ≤ (1 - m) * (1 - t) * (-c) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht.2)) (neg_nonneg.mpr hc)
  nlinarith

/-- Any nonpositive constant function `fun _ ↦ c` ($c \le 0$) is harmonically $m$-convex on
$(0, \infty)$ for $m \in (0, 1]$. -/
theorem harmonicallyMConvexOn_const_nonpos_Ioi {m c : ℝ} (hm : m ∈ Ioc (0 : ℝ) 1) (hc : c ≤ 0) :
    HarmonicallyMConvexOn m (Ioi 0) (fun _ ↦ c) :=
  harmonicallyMConvexOn_const_nonpos (isHarmonicallyMConvexSet_Ioi_zero hm.1) hm.2 hc

end HarmonicallyAlphaMConvexOn

/-! ### 4. İşcan's Scalar Harmonic $m$-Convex Hermite--Hadamard Inequality and Sharpness -/

section HermiteHadamardMConvex

private lemma unit_integral_reciprocal_affine {f : ℝ → ℝ} {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) :
    let d := a⁻¹ - b⁻¹
    IntervalIntegrable (fun t : ℝ ↦ f (d * t + b⁻¹)⁻¹) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ ↦ f (d * (1 - t) + b⁻¹)⁻¹) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, f (d * t + b⁻¹)⁻¹) =
        a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ∧
      (∫ t in (0 : ℝ)..1, f (d * (1 - t) + b⁻¹)⁻¹) =
        a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) := by
  have hb0 : 0 < b := ha0.trans hab
  have h0 : (0 : ℝ) ∉ Icc a b := fun h ↦ (ha0.trans_le h.1).false
  obtain ⟨hba_inv, hint_iff, hval⟩ := integral_div_sq_eq_integral_inv (f := f) hab h0
  have hu_int : IntervalIntegrable (fun u : ℝ ↦ f u⁻¹) volume b⁻¹ a⁻¹ :=
    hint_iff.mp (intervalIntegrable_div_sq_of_zero_notMem hab.le h0 hfi)
  set d := a⁻¹ - b⁻¹ with hd_def
  have hab_inv_ne : a⁻¹ - b⁻¹ ≠ 0 := (sub_pos.mpr hba_inv).ne'
  have hd_ne : d ≠ 0 := hab_inv_ne
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ f (d * t + b⁻¹)⁻¹) volume 0 1 := by
    simpa [hd_def, hab_inv_ne] using (hu_int.comp_add_right b⁻¹).comp_mul_left (c := d)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ f (d * (1 - t) + b⁻¹)⁻¹) volume 0 1 := by
    simpa using (hint1.comp_sub_left 1).symm
  have hlen : d⁻¹ = a * b / (b - a) := by
    rw [hd_def]
    field_simp [ha0.ne', hb0.ne']
  have hi1 : (∫ t in (0 : ℝ)..1, f (d * t + b⁻¹)⁻¹) =
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) := by
    rw [intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ f u⁻¹) hd_ne b⁻¹]
    simp only [mul_zero, zero_add, mul_one, hd_def, sub_add_cancel, smul_eq_mul]
    rw [← hd_def, hlen, ← hval]
  have hi2 : (∫ t in (0 : ℝ)..1, f (d * (1 - t) + b⁻¹)⁻¹) =
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ f (d * u + b⁻¹)⁻¹) 1]
    simpa using hi1
  exact ⟨hint1, hint2, hi1, hi2⟩

/-- **İşcan's Upper Hermite--Hadamard Inequality for Harmonically $(\alpha, m)$-Convex Functions**:
for $\alpha \ge 0$, $m > 0$, $0 < a < b$ with $a, b, a/m, b/m \in s$, if $f$ is harmonically
$(\alpha, m)$-convex on $s$ and interval integrable on $[a, b]$, then
$$\frac{a b}{b - a} \int_a^b \frac{f(x)}{x^2}\,dx
  \le \min\left(\frac{f(a) + m f(b / m)}{\alpha + 1},\,
    \frac{f(b) + m f(a / m)}{\alpha + 1}\right).$$ -/
theorem HarmonicallyAlphaMConvexOn.hermiteHadamard_le {α m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyAlphaMConvexOn α m s f) (hα : 0 ≤ α) (hm : 0 < m)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (ha : a ∈ s) (hb : b ∈ s)
    (ham : a / m ∈ s) (hbm : b / m ∈ s) (hfi : IntervalIntegrable f volume a b) :
    a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤
      min ((f a + m * f (b / m)) / (α + 1)) ((f b + m * f (a / m)) / (α + 1)) := by
  have hb0 : 0 < b := ha0.trans hab
  have hm_ne : m ≠ 0 := hm.ne'
  have hα_gt : -1 < α := by linarith
  have hα1_pos : 0 < α + 1 := by linarith
  obtain ⟨hint1, hint2, hi1, hi2⟩ := unit_integral_reciprocal_affine ha0 hab hfi
  have hrpow1 : IntervalIntegrable (fun t : ℝ ↦ t ^ α) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hα_gt
  have hrpow2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ α) volume 0 1 := by
    simpa using (hrpow1.comp_sub_left 1).symm
  have hint_t : (∫ t in (0 : ℝ)..1, t ^ α) = 1 / (α + 1) := by
    rw [integral_rpow (Or.inl hα_gt), Real.one_rpow, Real.zero_rpow hα1_pos.ne', sub_zero]
  have hint_1t : (∫ t in (0 : ℝ)..1, (1 - t) ^ α) = 1 / (α + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ α) 1, sub_self, sub_zero, hint_t]
  refine le_min ?_ ?_
  · rw [← hi1]
    have hrhs_int : IntervalIntegrable
        (fun t : ℝ ↦ t ^ α * f a + m * (1 - t) ^ α * f (b / m)) volume 0 1 := by
      have h1 := hrpow1.mul_const (f a)
      have h2 := (hrpow2.const_mul m).mul_const (f (b / m))
      simpa only [mul_assoc] using h1.add h2
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hrhs_int fun t ht ↦ by
      have hden_pos : 0 < t * b + (1 - t) * a := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simpa using ha0
        · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos hb0)
            (mul_nonneg (sub_nonneg.mpr ht.2) ha0.le)
      have harg : ((a⁻¹ - b⁻¹) * t + b⁻¹)⁻¹ =
          m * (b / m) * a / (t * m * (b / m) + (1 - t) * a) := by
        field_simp [ha0.ne', hb0.ne', hm_ne, hden_pos.ne']
        ring
      rw [harg]
      exact hf.2 hbm ha ht
    have hrhs_val : (∫ t in (0 : ℝ)..1, (t ^ α * f a + m * (1 - t) ^ α * f (b / m))) =
        (f a + m * f (b / m)) / (α + 1) := by
      have h1 := hrpow1.mul_const (f a)
      have h2 : IntervalIntegrable (fun t : ℝ ↦ m * (1 - t) ^ α * f (b / m)) volume 0 1 := by
        simpa only [mul_assoc] using (hrpow2.const_mul m).mul_const (f (b / m))
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
        show (fun t : ℝ ↦ m * (1 - t) ^ α * f (b / m)) =
          fun t : ℝ ↦ (m * f (b / m)) * (1 - t) ^ α by ext t; ring,
        intervalIntegral.integral_const_mul, hint_t, hint_1t]
      field_simp [hα1_pos.ne']
    rwa [hrhs_val] at hmono
  · rw [← hi2]
    have hrhs_int : IntervalIntegrable
        (fun t : ℝ ↦ t ^ α * f b + m * (1 - t) ^ α * f (a / m)) volume 0 1 := by
      have h1 := hrpow1.mul_const (f b)
      have h2 := (hrpow2.const_mul m).mul_const (f (a / m))
      simpa only [mul_assoc] using h1.add h2
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint2 hrhs_int fun t ht ↦ by
      have hden_pos : 0 < t * a + (1 - t) * b := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simpa using hb0
        · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos ha0)
            (mul_nonneg (sub_nonneg.mpr ht.2) hb0.le)
      have harg : ((a⁻¹ - b⁻¹) * (1 - t) + b⁻¹)⁻¹ =
          m * (a / m) * b / (t * m * (a / m) + (1 - t) * b) := by
        field_simp [ha0.ne', hb0.ne', hm_ne, hden_pos.ne']
        ring
      rw [harg]
      exact hf.2 ham hb ht
    have hrhs_val : (∫ t in (0 : ℝ)..1, (t ^ α * f b + m * (1 - t) ^ α * f (a / m))) =
        (f b + m * f (a / m)) / (α + 1) := by
      have h1 := hrpow1.mul_const (f b)
      have h2 : IntervalIntegrable (fun t : ℝ ↦ m * (1 - t) ^ α * f (a / m)) volume 0 1 := by
        simpa only [mul_assoc] using (hrpow2.const_mul m).mul_const (f (a / m))
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
        show (fun t : ℝ ↦ m * (1 - t) ^ α * f (a / m)) =
          fun t : ℝ ↦ (m * f (a / m)) * (1 - t) ^ α by ext t; ring,
        intervalIntegral.integral_const_mul, hint_t, hint_1t]
      field_simp [hα1_pos.ne']
    rwa [hrhs_val] at hmono

/-- **İşcan's Upper Hermite--Hadamard Inequality for Harmonically $m$-Convex Functions**
(general $m > 0$ form). -/
theorem HarmonicallyMConvexOn.hermiteHadamard_le_of_pos {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyMConvexOn m s f) (hm : 0 < m)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (ha : a ∈ s) (hb : b ∈ s)
    (ham : a / m ∈ s) (hbm : b / m ∈ s) (hfi : IntervalIntegrable f volume a b) :
    a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤
      min ((f a + m * f (b / m)) / 2) ((f b + m * f (a / m)) / 2) := by
  have h := (harmonicallyAlphaMConvexOn_one_iff.mpr hf).hermiteHadamard_le zero_le_one hm
    ha0 hab ha hb ham hbm hfi
  rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h

/-- **İşcan's Scalar Harmonic $m$-Convex Hermite--Hadamard Inequality**: for $m \in (0, 1]$,
$0 < a < b$ with $a, b, a/m, b/m \in s$, if $f$ is harmonically $m$-convex on $s$ and interval
integrable on $[a, b]$, then
$$\frac{a b}{b - a} \int_a^b \frac{f(x)}{x^2}\,dx
  \le \min\left(\frac{f(a) + m f(b / m)}{2},\, \frac{f(b) + m f(a / m)}{2}\right).$$ -/
theorem HarmonicallyMConvexOn.hermiteHadamard_le {m : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyMConvexOn m s f) (hm : m ∈ Ioc (0 : ℝ) 1)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (ha : a ∈ s) (hb : b ∈ s)
    (ham : a / m ∈ s) (hbm : b / m ∈ s) (hfi : IntervalIntegrable f volume a b) :
    a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤
      min ((f a + m * f (b / m)) / 2) ((f b + m * f (a / m)) / 2) :=
  hf.hermiteHadamard_le_of_pos hm.1 ha0 hab ha hb ham hbm hfi

/-- Specialization of İşcan's harmonic $m$-convex Hermite--Hadamard inequality on $(0, \infty)$. -/
theorem HarmonicallyMConvexOn.hermiteHadamard_le_Ioi {m : ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyMConvexOn m (Ioi 0) f) (hm : m ∈ Ioc (0 : ℝ) 1)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hfi : IntervalIntegrable f volume a b) :
    a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤
      min ((f a + m * f (b / m)) / 2) ((f b + m * f (a / m)) / 2) :=
  hf.hermiteHadamard_le hm ha0 hab ha0 (ha0.trans hab) (div_pos ha0 hm.1)
    (div_pos (ha0.trans hab) hm.1) hfi

/-- Unscaled corollary of İşcan's harmonic $m$-convex Hermite--Hadamard inequality: when
$m \in (0, 1]$ and $f(b / m) \ge 0$, $f(a / m) \ge 0$, one has $m f(b / m) \le f(b / m)$ and
$m f(a / m) \le f(a / m)$, so
$$\frac{a b}{b - a} \int_a^b \frac{f(x)}{x^2}\,dx
  \le \min\left(\frac{f(a) + f(b / m)}{2},\, \frac{f(b) + f(a / m)}{2}\right).$$ -/
theorem HarmonicallyMConvexOn.hermiteHadamard_le_unscaled_of_nonneg {m : ℝ} {s : Set ℝ}
    {f : ℝ → ℝ} (hf : HarmonicallyMConvexOn m s f) (hm : m ∈ Ioc (0 : ℝ) 1)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (ha : a ∈ s) (hb : b ∈ s)
    (ham : a / m ∈ s) (hbm : b / m ∈ s) (hfi : IntervalIntegrable f volume a b)
    (hfbm : 0 ≤ f (b / m)) (hfam : 0 ≤ f (a / m)) :
    a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤
      min ((f a + f (b / m)) / 2) ((f b + f (a / m)) / 2) := by
  refine (hf.hermiteHadamard_le hm ha0 hab ha hb ham hbm hfi).trans (min_le_min ?_ ?_)
  · have h : m * f (b / m) ≤ 1 * f (b / m) := mul_le_mul_of_nonneg_right hm.2 hfbm
    linarith
  · have h : m * f (a / m) ≤ 1 * f (a / m) := mul_le_mul_of_nonneg_right hm.2 hfam
    linarith

private lemma piecewiseRecip_harmonicallyMConvexOn :
    HarmonicallyMConvexOn (1 / 2) (Ioi 0)
      (fun x : ℝ ↦ max (-11) (min (-10) (-9 - 2 / x))) := by
  let g : ℝ → ℝ := fun w ↦ max (-11) (min (-10) (-9 - 2 * w))
  have hg_lo : ∀ w : ℝ, -11 ≤ g w := fun w ↦ le_max_left (-11) _
  have hg_hi : ∀ w : ℝ, g w ≤ -10 := fun w ↦ max_le (by norm_num) (min_le_left (-10) _)
  refine ⟨isHarmonicallyMConvexSet_Ioi_zero (by norm_num), fun x hx y hy t ht ↦ ?_⟩
  have hden : 0 < t * (1 / 2) * x + (1 - t) * y :=
    harmonicMComb_den_pos (by norm_num) hx hy ht
  let u : ℝ := x⁻¹
  let v : ℝ := y⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hx
  have harg : -9 - 2 / ((1 / 2 : ℝ) * x * y / (t * (1 / 2) * x + (1 - t) * y)) =
      -9 - 2 * (t * v + 2 * (1 - t) * u) := by
    dsimp only [u, v]
    field_simp [hx.ne', hy.ne', hden.ne']
  have hfx : max (-11 : ℝ) (min (-10) (-9 - 2 / x)) = g u := by
    dsimp only [g, u]
    rw [div_eq_mul_inv]
  have hfy : max (-11 : ℝ) (min (-10) (-9 - 2 / y)) = g v := by
    dsimp only [g, v]
    rw [div_eq_mul_inv]
  dsimp only
  rw [harg, hfx, hfy]
  change g (t * v + 2 * (1 - t) * u) ≤ t * g v + (1 / 2) * (1 - t) * g u
  rcases le_total v (1 / 2) with hv_le | hv_ge
  · have hgv : g v = -10 := by
      dsimp only [g]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have hw_hi := hg_hi (t * v + 2 * (1 - t) * u)
    have hgu_lo := hg_lo u
    rw [hgv]
    nlinarith [ht.1, ht.2]
  · have hgv_ge : -9 - 2 * v ≤ g v := by
      dsimp only [g]
      rw [min_eq_right (by linarith)]
      exact le_max_right (-11) (-9 - 2 * v)
    have hgv_lo := hg_lo v
    have hgu_lo := hg_lo u
    dsimp only [g]
    refine max_le ?_ ?_
    · nlinarith [ht.1, ht.2]
    · have hmin : min (-10 : ℝ) (-9 - 2 * (t * v + 2 * (1 - t) * u)) ≤
          -9 - 2 * (t * v + 2 * (1 - t) * u) := min_le_right _ _
      nlinarith [ht.1, ht.2]

/-- **Sharpness of the $m$-Weight in İşcan's Harmonic $m$-Convex Hermite--Hadamard Inequality**:
there exists a continuous harmonically $(1/2)$-convex function $f$ on $(0, \infty)$ (explicitly
$f(x) = \max(-11, \min(-10, -9 - 2/x))$) such that on $[a, b] = [1, 4]$ with $m = 1/2$, the
weighted integral mean equals $-31/3$ while the unscaled endpoint expression
$\min\left(\frac{f(1) + f(4 / (1/2))}{2}, \frac{f(4) + f(1 / (1/2))}{2}\right)$ equals $-21/2$,
strictly smaller than $-31/3$. -/
theorem exists_harmonicallyMConvexOn_gt_unscaled_hermiteHadamard :
    ∃ f : ℝ → ℝ,
      ContinuousOn f (Ioi 0) ∧
      IntervalIntegrable f volume 1 4 ∧
      HarmonicallyMConvexOn (1 / 2) (Ioi 0) f ∧
      (1 * 4 / (4 - 1 : ℝ)) * (∫ x in (1 : ℝ)..4, f x / x ^ 2) = -31 / 3 ∧
      min ((f 1 + f (4 / (1 / 2 : ℝ))) / 2) ((f 4 + f (1 / (1 / 2 : ℝ))) / 2) = -21 / 2 ∧
      min ((f 1 + f (4 / (1 / 2 : ℝ))) / 2) ((f 4 + f (1 / (1 / 2 : ℝ))) / 2) <
        (1 * 4 / (4 - 1 : ℝ)) * (∫ x in (1 : ℝ)..4, f x / x ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ max (-11) (min (-10) (-9 - 2 / x))
  have hf_cont : ContinuousOn f (Ioi 0) :=
    continuousOn_const.sup
      (continuousOn_const.inf
        (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx)))
  have hf_int : IntervalIntegrable f volume 1 4 :=
    (hf_cont.mono fun x (hx : x ∈ Icc (1 : ℝ) 4) ↦
      lt_of_lt_of_le zero_lt_one hx.1).intervalIntegrable_of_Icc (by norm_num)
  have h0 : (0 : ℝ) ∉ Icc (1 : ℝ) 4 := fun h ↦ by linarith [h.1]
  obtain ⟨_, _, hval⟩ := integral_div_sq_eq_integral_inv (f := f)
    (by norm_num : (1 : ℝ) < 4) h0
  have heq1 : EqOn (fun u : ℝ ↦ f u⁻¹) (fun _ : ℝ ↦ (-10 : ℝ))
      (uIcc (4⁻¹ : ℝ) (1 / 2)) := by
    rw [uIcc_of_le (by norm_num : (4⁻¹ : ℝ) ≤ 1 / 2)]
    intro u hu
    dsimp only [f]
    rw [div_inv_eq_mul, min_eq_left (by linarith [hu.2]), max_eq_right (by norm_num)]
  have heq2 : EqOn (fun u : ℝ ↦ f u⁻¹) (fun u : ℝ ↦ -9 - 2 * u)
      (uIcc (1 / 2 : ℝ) (1⁻¹ : ℝ)) := by
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1⁻¹)]
    intro u hu
    have hu_hi : u ≤ 1 := by simpa using hu.2
    dsimp only [f]
    rw [div_inv_eq_mul, min_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu_hi])]
  have hint_left : IntervalIntegrable (fun u : ℝ ↦ f u⁻¹) volume (4⁻¹ : ℝ) (1 / 2) :=
    intervalIntegrable_const.congr (heq1.symm.mono uIoc_subset_uIcc)
  have hcont_aff : Continuous (fun u : ℝ ↦ -9 - 2 * u) := by fun_prop
  have hint_right : IntervalIntegrable (fun u : ℝ ↦ f u⁻¹) volume (1 / 2 : ℝ) (1⁻¹ : ℝ) :=
    (hcont_aff.intervalIntegrable _ _).congr (heq2.symm.mono uIoc_subset_uIcc)
  have hcalc1 : (∫ u in (4⁻¹ : ℝ)..(1 / 2), f u⁻¹) = -5 / 2 := by
    rw [intervalIntegral.integral_congr heq1, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hcalc2 : (∫ u in (1 / 2 : ℝ)..(1⁻¹ : ℝ), f u⁻¹) = -21 / 4 := by
    have h2u : IntervalIntegrable (fun u : ℝ ↦ 2 * u) volume (1 / 2) 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable _ _
    rw [intervalIntegral.integral_congr heq2, inv_one,
      intervalIntegral.integral_sub intervalIntegrable_const h2u,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    norm_num
  have hmean : (1 * 4 / (4 - 1 : ℝ)) * (∫ x in (1 : ℝ)..4, f x / x ^ 2) = -31 / 3 := by
    rw [hval, ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
      hcalc1, hcalc2]
    norm_num
  have hrhs :
      min ((f 1 + f (4 / (1 / 2 : ℝ))) / 2) ((f 4 + f (1 / (1 / 2 : ℝ))) / 2) = -21 / 2 := by
    dsimp only [f]
    norm_num
  refine ⟨f, hf_cont, hf_int, piecewiseRecip_harmonicallyMConvexOn, hmean, hrhs, ?_⟩
  rw [hmean, hrhs]
  norm_num

end HermiteHadamardMConvex

end PaperLib
