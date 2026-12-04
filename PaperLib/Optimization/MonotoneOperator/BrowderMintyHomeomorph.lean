/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import PaperLib.Optimization.MonotoneOperator.Basic
public import PaperLib.Optimization.MonotoneOperator.BrowderMinty

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Browder–Minty Homeomorphism Theorem for Uniformly Lower-Bounded Monotone Operators

This module establishes the Browder–Minty homeomorphism theorem for continuous operators
$T : B \to B^*$ from a reflexive real normed space $B$ into its strong dual $B^*$ satisfying a
uniform lower monotonicity bound $\langle T x - T y, x - y \rangle \ge \alpha(\|x - y\|)\|x - y\|$
for a coercive modulus $\alpha : \mathbb{R} \to \mathbb{R}$ continuous and strictly positive on
$(0, +\infty)$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MonotoneOperator.browderMintyHomeomorph`: global homeomorphism $B \simeq_t B^*$ induced by
  a continuous uniformly lower-bounded monotone operator on a reflexive real normed space.

## Main results

* `MonotoneOperator.isHemicontinuous_of_continuous`,
  `MonotoneOperator.isStrictlyMonotone_of_uniform_lower`,
  `MonotoneOperator.isCoercive_of_uniform_lower`: bridge lemmas deriving hemicontinuity, strict
  monotonicity, and coercivity from strong continuity and the uniform lower bound.
* `MonotoneOperator.browderMintyHomeomorph_apply`,
  `MonotoneOperator.browderMintyHomeomorph_apply_symm`: forward and inverse evaluation laws for
  `MonotoneOperator.browderMintyHomeomorph`.
* `MonotoneOperator.browderMinty_homeomorph_cubic_euclidean2`: non-vacuity witness showing that
  $T(x) = \langle (1 + \|x\|^2)x, \cdot \rangle$ on $\mathbb{R}^2$ gives a nonlinear
  Browder–Minty homeomorphism.
* `MonotoneOperator.exists_strictlyMonotone_continuous_not_surjective`,
  `MonotoneOperator.exists_stronglyMonotone_coercive_not_surjective_of_not_hemicontinuous`:
  sharpness witnesses showing failure of surjectivity when coercivity or hemicontinuity is dropped.

## References

* F. E. Browder, *Nonlinear maximal monotone operators in Banach space*, Mathematische Annalen
  (1968), doi:10.1007/bf01418765.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, American Mathematical Society, Providence, RI, 2013, doi:10.1090/surv/049.
* E. Zeidler, *Nonlinear Functional Analysis and Its Applications, II/A: Linear Monotone
  Operators*, Springer-Verlag, New York, 1989.

## Tags

monotone operator, Browder-Minty theorem, homeomorphism, reflexive Banach space, uniform
monotonicity
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### Bridge Lemmas from Continuity and Uniform Lower Bounds -/

section Bridges

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Strong continuity implies hemicontinuity in the sense of `MonotoneOperator.IsHemicontinuous`.
-/
theorem isHemicontinuous_of_continuous {T : B → StrongDual ℝ B} (hT : Continuous T) :
    IsHemicontinuous T := by
  rw [isHemicontinuous_iff]
  intro u v
  have hray : Continuous (fun t : ℝ ↦ u + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have heval : Continuous (fun φ : StrongDual ℝ B ↦ φ v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous
  exact heval.comp (hT.comp hray)

/-- A uniform lower bound $\langle T x - T y, x - y \rangle \ge \alpha(\|x - y\|)\|x - y\|$
with $\alpha(t) > 0$ for $t > 0$ implies `MonotoneOperator.IsStrictlyMonotone`. -/
theorem isStrictlyMonotone_of_uniform_lower {T : B → StrongDual ℝ B} {α : ℝ → ℝ}
    (hα_pos : ∀ t > 0, 0 < α t)
    (hstrong : ∀ x y : B, α ‖x - y‖ * ‖x - y‖ ≤ (T x - T y) (x - y)) :
    IsStrictlyMonotone T := by
  rw [isStrictlyMonotone_iff]
  intro u v huv
  have hnorm : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  exact lt_of_lt_of_le (mul_pos (hα_pos _ hnorm) hnorm) (hstrong u v)

/-- A uniform lower bound $\langle T x - T y, x - y \rangle \ge \alpha(\|x - y\|)\|x - y\|$
with $\lim_{t \to +\infty} \alpha(t) = +\infty$ implies `MonotoneOperator.IsCoercive`. -/
theorem isCoercive_of_uniform_lower {T : B → StrongDual ℝ B} {α : ℝ → ℝ}
    (hα_top : Tendsto α atTop atTop)
    (hstrong : ∀ x y : B, α ‖x - y‖ * ‖x - y‖ ≤ (T x - T y) (x - y)) :
    IsCoercive T := by
  rw [isCoercive_iff, Filter.tendsto_atTop]
  intro b
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hα_top (b + ‖T 0‖))
  refine (Filter.hasBasis_cobounded_norm (E := B)).eventually_iff.mpr
    ⟨max R₀ 1, trivial, fun u hu ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hu)
  have hα_ge : b + ‖T 0‖ ≤ α ‖u‖ := hR₀ ‖u‖ ((le_max_left R₀ 1).trans hu)
  have h1 : α ‖u‖ * ‖u‖ ≤ T u u - T 0 u := by
    simpa only [sub_zero, sub_apply] using hstrong u 0
  have hT0 : -(T 0 u) ≤ ‖T 0‖ * ‖u‖ := (neg_le_abs (T 0 u)).trans ((T 0).le_opNorm u)
  rw [le_div_iff₀ hu_pos]
  calc b * ‖u‖ = (b + ‖T 0‖) * ‖u‖ - ‖T 0‖ * ‖u‖ := by ring
    _ ≤ α ‖u‖ * ‖u‖ - ‖T 0‖ * ‖u‖ :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right hα_ge hu_pos.le) _
    _ ≤ α ‖u‖ * ‖u‖ + T 0 u := sub_le_iff_le_add.mpr (by linarith [hT0])
    _ ≤ T u u := by linarith

end Bridges

/-! ### Browder–Minty Homeomorphism Theorem -/

section Homeomorphism

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **Browder–Minty homeomorphism theorem**: let $B$ be a reflexive real normed space and let
$T : B \to B^*$ be continuous and satisfy
$\langle T x - T y, x - y \rangle \ge \alpha(\|x - y\|)\|x - y\|$ for all $x, y \in B$, where
$\alpha : \mathbb{R} \to \mathbb{R}$ is continuous and strictly positive on $(0, +\infty)$ and
satisfies $\lim_{t \to +\infty} \alpha(t) = +\infty$. Then $T$ defines a homeomorphism
$B \simeq_t B^*$. -/
@[expose] noncomputable def browderMintyHomeomorph
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B} {α : ℝ → ℝ}
    (hcont : Continuous T)
    (hα_pos : ∀ t > 0, 0 < α t) (hα_cont : ContinuousOn α (Set.Ioi 0))
    (hα_top : Tendsto α atTop atTop)
    (hstrong : ∀ x y : B, α ‖x - y‖ * ‖x - y‖ ≤ (T x - T y) (x - y)) :
    B ≃ₜ StrongDual ℝ B where
  toEquiv := Equiv.ofBijective T
    (bijective_of_isStrictlyMonotone_of_isHemicontinuous_of_isCoercive hrefl
      (isStrictlyMonotone_of_uniform_lower hα_pos hstrong)
      (isHemicontinuous_of_continuous hcont)
      (isCoercive_of_uniform_lower hα_top hstrong))
  continuous_toFun := hcont
  continuous_invFun := by
    let e : B ≃ StrongDual ℝ B := Equiv.ofBijective T
      (bijective_of_isStrictlyMonotone_of_isHemicontinuous_of_isCoercive hrefl
        (isStrictlyMonotone_of_uniform_lower hα_pos hstrong)
        (isHemicontinuous_of_continuous hcont)
        (isCoercive_of_uniform_lower hα_top hstrong))
    -- Step 1: Fix `r = ε / 2` and bound `α` below on `[r, max r M₀]` and `[M₀, +∞)`.
    rw [Metric.continuous_iff]
    intro g₀ ε hε
    let r : ℝ := ε / 2
    have hr : 0 < r := half_pos hε
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hα_top 1)
    let M : ℝ := max r M₀
    have hrM : r ≤ M := le_max_left r M₀
    have hIcc_sub : Set.Icc r M ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le hr ht.1
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨r, left_mem_Icc.mpr hrM⟩ (hα_cont.mono hIcc_sub)
    have ht₀_pos : 0 < α t₀ := hα_pos t₀ (hIcc_sub ht₀_mem)
    let c : ℝ := min 1 (α t₀)
    have hc : 0 < c := lt_min zero_lt_one ht₀_pos
    -- Step 2: Deduce `‖e.symm g - e.symm g₀‖ < ε` whenever `‖g - g₀‖ < c` by contradiction.
    refine ⟨c, hc, fun g hg ↦ ?_⟩
    rw [dist_eq_norm] at hg ⊢
    by_contra! hge
    have hr_le : r ≤ ‖e.symm g - e.symm g₀‖ := le_trans (half_le_self hε.le) hge
    have hnorm_pos : 0 < ‖e.symm g - e.symm g₀‖ := lt_of_lt_of_le hr hr_le
    have hc_le_α : c ≤ α ‖e.symm g - e.symm g₀‖ := by
      by_cases hleM : ‖e.symm g - e.symm g₀‖ ≤ M
      · exact le_trans (min_le_right 1 _) (ht₀_min ⟨hr_le, hleM⟩)
      · push Not at hleM
        exact le_trans (min_le_left 1 _) (hM₀ _ (le_trans (le_max_right r M₀) hleM.le))
    have hpair : α ‖e.symm g - e.symm g₀‖ * ‖e.symm g - e.symm g₀‖ ≤
        (g - g₀) (e.symm g - e.symm g₀) := by
      have h := hstrong (e.symm g) (e.symm g₀)
      rwa [show T (e.symm g) = g from e.apply_symm_apply g,
        show T (e.symm g₀) = g₀ from e.apply_symm_apply g₀] at h
    have hchain : c * ‖e.symm g - e.symm g₀‖ < c * ‖e.symm g - e.symm g₀‖ :=
      calc c * ‖e.symm g - e.symm g₀‖
          ≤ α ‖e.symm g - e.symm g₀‖ * ‖e.symm g - e.symm g₀‖ :=
            mul_le_mul_of_nonneg_right hc_le_α hnorm_pos.le
        _ ≤ (g - g₀) (e.symm g - e.symm g₀) := hpair
        _ ≤ ‖g - g₀‖ * ‖e.symm g - e.symm g₀‖ :=
            le_trans (Real.le_norm_self _) ((g - g₀).le_opNorm _)
        _ < c * ‖e.symm g - e.symm g₀‖ := mul_lt_mul_of_pos_right hg hnorm_pos
    exact lt_irrefl _ hchain

/-- Forward evaluation of `MonotoneOperator.browderMintyHomeomorph` coincides with `T`. -/
@[simp]
theorem browderMintyHomeomorph_apply
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B} {α : ℝ → ℝ}
    (hcont : Continuous T)
    (hα_pos : ∀ t > 0, 0 < α t) (hα_cont : ContinuousOn α (Set.Ioi 0))
    (hα_top : Tendsto α atTop atTop)
    (hstrong : ∀ x y : B, α ‖x - y‖ * ‖x - y‖ ≤ (T x - T y) (x - y)) (x : B) :
    browderMintyHomeomorph hrefl hcont hα_pos hα_cont hα_top hstrong x = T x :=
  rfl

/-- Inverse evaluation of `MonotoneOperator.browderMintyHomeomorph` solves `T u = g`. -/
theorem browderMintyHomeomorph_apply_symm
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B} {α : ℝ → ℝ}
    (hcont : Continuous T)
    (hα_pos : ∀ t > 0, 0 < α t) (hα_cont : ContinuousOn α (Set.Ioi 0))
    (hα_top : Tendsto α atTop atTop)
    (hstrong : ∀ x y : B, α ‖x - y‖ * ‖x - y‖ ≤ (T x - T y) (x - y)) (g : StrongDual ℝ B) :
    T ((browderMintyHomeomorph hrefl hcont hα_pos hα_cont hα_top hstrong).symm g) = g :=
  (browderMintyHomeomorph hrefl hcont hα_pos hα_cont hα_top hstrong).apply_symm_apply g

end Homeomorphism

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma inner_cubic_radial_sub_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    0 ≤ ⟪‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y, x - y⟫_ℝ := by
  have hexp : ⟪‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y, x - y⟫_ℝ =
      ‖x‖ ^ 4 + ‖y‖ ^ 4 - (‖x‖ ^ 2 + ‖y‖ ^ 2) * ⟪x, y⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm y x]
    simp only [conj_trivial]
    ring
  have hcs : (‖x‖ ^ 2 + ‖y‖ ^ 2) * ⟪x, y⟫_ℝ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (by positivity)
  have hnonneg : 0 ≤ (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  calc 0 ≤ (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) := hnonneg
    _ = ‖x‖ ^ 4 + ‖y‖ ^ 4 - (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) := by ring
    _ ≤ ‖x‖ ^ 4 + ‖y‖ ^ 4 - (‖x‖ ^ 2 + ‖y‖ ^ 2) * ⟪x, y⟫_ℝ := sub_le_sub_left hcs _
    _ = ⟪‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y, x - y⟫_ℝ := hexp.symm

/-- **Concrete nonlinear homeomorphism witness on $\mathbb{R}^2$**: on
`EuclideanSpace ℝ (Fin 2)`, the cubic radial monotone operator
$T(x) = \langle (1 + \|x\|^2) x, \cdot \rangle$ satisfies all hypotheses of
`MonotoneOperator.browderMintyHomeomorph` with $\alpha(t) = t$, yielding a nonlinear
homeomorphism onto `StrongDual ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem browderMinty_homeomorph_cubic_euclidean2 :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let T₂ : E₂ → StrongDual ℝ E₂ :=
      fun x ↦ InnerProductSpace.toDual ℝ E₂ ((1 + ‖x‖ ^ 2) • x)
    ∃ Φ : E₂ ≃ₜ StrongDual ℝ E₂,
      (∀ x : E₂, Φ x = T₂ x) ∧ ∃ x : E₂, T₂ ((2 : ℝ) • x) ≠ (2 : ℝ) • T₂ x := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let T₂ : E₂ → StrongDual ℝ E₂ :=
    fun x ↦ InnerProductSpace.toDual ℝ E₂ ((1 + ‖x‖ ^ 2) • x)
  -- Step 1: Verify continuity and the uniform lower bound with `α = id`.
  have hcont : Continuous T₂ :=
    (InnerProductSpace.toDual ℝ E₂).continuous.comp
      ((continuous_const.add (continuous_norm.pow 2)).smul continuous_id)
  have hstrong : ∀ x y : E₂, id ‖x - y‖ * ‖x - y‖ ≤ (T₂ x - T₂ y) (x - y) := by
    intro x y
    simp only [T₂, id_eq, sub_apply, InnerProductSpace.toDual_apply_apply, ← inner_sub_left]
    have hsplit : (1 + ‖x‖ ^ 2) • x - (1 + ‖y‖ ^ 2) • y =
        (x - y) + (‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y) := by
      simp only [add_smul, one_smul]
      abel
    rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq, sq]
    linarith [inner_cubic_radial_sub_nonneg x y]
  -- Step 2: Apply `browderMintyHomeomorph` and witness nonlinearity at `e₀`.
  let Φ := browderMintyHomeomorph
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    hcont (fun _ ht ↦ ht) continuous_id.continuousOn tendsto_id hstrong
  let e₀ : E₂ := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  refine ⟨Φ, fun _ ↦ rfl, e₀, ?_⟩
  intro heq
  have hv : (1 + ‖(2 : ℝ) • e₀‖ ^ 2) • ((2 : ℝ) • e₀) =
      (2 : ℝ) • ((1 + ‖e₀‖ ^ 2) • e₀) := by
    apply (InnerProductSpace.toDual ℝ E₂).injective
    simpa only [T₂, map_smul] using heq
  have hnorm1 : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hnorm2 : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, hnorm1, Real.norm_of_nonneg (by norm_num), mul_one]
  rw [hnorm1, hnorm2] at hv
  have hv' : (((1 : ℝ) + 2 ^ 2) * 2) • e₀ = (2 * ((1 : ℝ) + 1 ^ 2)) • e₀ := by
    simpa only [smul_smul] using hv
  have hsub : (((1 : ℝ) + 2 ^ 2) * 2 - 2 * ((1 : ℝ) + 1 ^ 2)) • e₀ = 0 := by
    rw [sub_smul, hv', sub_self]
  rcases smul_eq_zero.mp hsub with hc | he0
  · norm_num at hc
  · have h0 := congrArg (fun u : E₂ ↦ u.ofLp 0) he0
    dsimp [e₀] at h0
    norm_num at h0

/-- **Sharpness of coercivity**: on $\mathbb{R}$, the arctangent operator
$T(x) = \arctan(x) \cdot (\cdot)$ is continuous and strictly monotone, yet fails to be
surjective onto $\mathbb{R}^*$. -/
theorem exists_strictlyMonotone_continuous_not_surjective :
    ∃ T : ℝ → StrongDual ℝ ℝ,
      Continuous T ∧ IsStrictlyMonotone T ∧ ¬ Function.Surjective T := by
  let T : ℝ → StrongDual ℝ ℝ :=
    fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Real.arctan x)
  refine ⟨T, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      Real.continuous_arctan
  · rw [isStrictlyMonotone_iff]
    intro x y hxy
    simp only [T, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_sub, mul_comm]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.arctan_strictMono hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (Real.arctan_strictMono hgt)) (sub_pos.mpr hgt)
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Real.pi / 2))
    have hx1 := congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1) hx
    simp only [T, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, one_mul] at hx1
    exact (Real.arctan_lt_pi_div_two x).ne hx1

/-- **Sharpness of continuity/hemicontinuity**: on $\mathbb{R}$, the discontinuous step-perturbed
identity operator $T(x) = (x + \mathrm{sgn}_+(x)) \cdot (\cdot)$ with $\mathrm{sgn}_+(x) = 1$
for $x > 0$ and $-1$ for $x \le 0$ satisfies $\langle T(x) - T(y), x - y \rangle \ge \|x - y\|^2$,
yet fails `MonotoneOperator.IsHemicontinuous` and is not surjective. -/
theorem exists_stronglyMonotone_coercive_not_surjective_of_not_hemicontinuous :
    ∃ T : ℝ → StrongDual ℝ ℝ,
      (∀ x y : ℝ, ‖x - y‖ * ‖x - y‖ ≤ (T x - T y) (x - y)) ∧
        ¬ IsHemicontinuous T ∧ ¬ Function.Surjective T := by
  let f : ℝ → ℝ := fun x ↦ if 0 < x then x + 1 else x - 1
  let T : ℝ → StrongDual ℝ ℝ :=
    fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (f x)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x y
    simp only [T, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul_abs_self]
    dsimp only [f]
    split_ifs with hx hy hy <;> nlinarith
  · intro hhemi
    have hc := hhemi.continuous 0 1
    have hfun : (fun t : ℝ ↦ T ((0 : ℝ) + t • (1 : ℝ)) (1 : ℝ)) = f := by
      ext t
      simp only [T, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, one_mul, mul_one, zero_add]
    rw [hfun] at hc
    have hlim_pos : Tendsto (fun t : ℝ ↦ t + 1) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      simpa only [id_eq, zero_add] using
        ((continuous_id.tendsto (0 : ℝ)).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    have hlim_f : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f t = t + 1 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim
    have hlim_f' : Tendsto (fun t : ℝ ↦ t + 1) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
      have hf0 : f 0 = -1 := by simp [f]
      rw [hf0] at hlim_f
      exact hlim_f.congr' hev
    have h1eq : (1 : ℝ) = -1 := tendsto_nhds_unique hlim_pos hlim_f'
    norm_num at h1eq
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj 0
    have hx1 := congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1) hx
    simp only [T, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, one_mul, zero_apply, f] at hx1
    split_ifs at hx1 with hpos <;> linarith

end Witnesses

end MonotoneOperator
