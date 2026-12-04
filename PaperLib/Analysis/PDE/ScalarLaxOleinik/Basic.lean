module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.FluxLegendre
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# One-Dimensional Lax–Oleinik Variational Formula and Genuine Characteristics

Develops the variational Lax–Oleinik value function, minimizer set, non-crossing monotonicity,
sharp $L^\infty$ bound, and exact straight-line backward characteristics for one-dimensional
scalar conservation laws $\partial_t u + \partial_x(f(u)) = 0$ with a strictly convex flux.

## Main declarations

* `TauCeti.PDE.laxOleinikFunctional`, `TauCeti.PDE.laxOleinikValue` (bridged to
  `TauCeti.hopfLax`), `TauCeti.PDE.laxOleinikArgmin`, `TauCeti.PDE.laxOleinikMinArg` ($y_-$),
  `TauCeti.PDE.laxOleinikMaxArg` ($y_+$), `TauCeti.PDE.laxOleinikSol` ($u_{\mathrm{LO}}$), and
  `TauCeti.PDE.laxOleinikCharMap` ($\xi(x, T; t) = x - (T - t) f'(u_T(x))$).
* `TauCeti.PDE.laxOleinikArgmin_compact_nonempty`, `TauCeti.PDE.laxOleinik_noncrossing`,
  `TauCeti.PDE.laxOleinikMaxArg_le_laxOleinikMinArg_of_lt`,
  `TauCeti.PDE.monotone_laxOleinikMinArg`, `TauCeti.PDE.continuousOn_laxOleinikValue`,
  `TauCeti.PDE.tendsto_argmin_of_unique`, and `TauCeti.PDE.countable_laxOleinikMinArg_ne_maxArg`.
* `TauCeti.PDE.abs_laxOleinikSol_le`: sharp $L^\infty$ bound $|u_{\mathrm{LO}}(t, x)| \le M$ for
  $M$-Lipschitz initial potentials $U_0$.
* `TauCeti.PDE.laxOleinik_characteristic_unique_argmin`,
  `TauCeti.PDE.laxOleinikSol_const_along_characteristic`, and
  `TauCeti.PDE.laxOleinik_charMap_properties`: exact straight-line characteristic uniqueness,
  constancy $u_{\mathrm{LO}}(t, \xi(x, T; t)) = u_{\mathrm{LO}}(T, x)$ on $(0, T]$, and
  homeomorphism/monotonicity properties under continuity of $x \mapsto f'(u_{\mathrm{LO}}(T, x))$.
* `TauCeti.PDE.burgersFlux_laxOleinik_witness`: explicit non-vacuity witness for the inviscid
  Burgers flux $f(u) = \frac{1}{2} u^2$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology

/-! ### Section 1: Lax–Oleinik Functional, Value Function, Minimizers, and Non-Crossing -/

section LaxOleinikCore

/-- The Lax–Oleinik variational functional `G(t, x, y) = U₀(y) + t * L((x - y) / t)`. -/
def laxOleinikFunctional (L U₀ : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  U₀ y + t * L ((x - y) / t)

@[simp, grind =]
theorem laxOleinikFunctional_apply (L U₀ : ℝ → ℝ) (t x y : ℝ) :
    laxOleinikFunctional L U₀ t x y = U₀ y + t * L ((x - y) / t) :=
  rfl

/-- The Lax–Oleinik value function `U(t, x) = ⨅ y, (U₀(y) + t * L((x - y) / t))`. -/
def laxOleinikValue (L U₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ⨅ y : ℝ, laxOleinikFunctional L U₀ t x y

/-- Definitional formula for `laxOleinikValue`. -/
theorem laxOleinikValue_def (L U₀ : ℝ → ℝ) (t x : ℝ) :
    laxOleinikValue L U₀ t x = ⨅ y : ℝ, laxOleinikFunctional L U₀ t x y :=
  rfl

/-- Bridge to `TauCeti.hopfLax`: on `ℝ`, `laxOleinikValue L U₀ t x = TauCeti.hopfLax L U₀ t x`. -/
theorem laxOleinikValue_eq_hopfLax (L U₀ : ℝ → ℝ) (t x : ℝ) :
    laxOleinikValue L U₀ t x = TauCeti.hopfLax L U₀ t x := by
  rw [laxOleinikValue_def, TauCeti.hopfLax_def]
  refine iInf_congr fun y ↦ ?_
  rw [laxOleinikFunctional_apply, smul_eq_mul, inv_mul_eq_div]

/-- The set of global minimizers of `y ↦ laxOleinikFunctional L U₀ t x y`. -/
def laxOleinikArgmin (L U₀ : ℝ → ℝ) (t x : ℝ) : Set ℝ :=
  {y : ℝ | laxOleinikFunctional L U₀ t x y = laxOleinikValue L U₀ t x}

@[simp, grind =]
theorem mem_laxOleinikArgmin_iff {L U₀ : ℝ → ℝ} {t x y : ℝ} :
    y ∈ laxOleinikArgmin L U₀ t x ↔ laxOleinikFunctional L U₀ t x y = laxOleinikValue L U₀ t x :=
  Iff.rfl

/-- The minimal backward characteristic foot `y_-(t, x) = inf argmin_y G(t, x, y)`. -/
def laxOleinikMinArg (L U₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  sInf (laxOleinikArgmin L U₀ t x)

/-- Definitional formula for `laxOleinikMinArg`. -/
theorem laxOleinikMinArg_def (L U₀ : ℝ → ℝ) (t x : ℝ) :
    laxOleinikMinArg L U₀ t x = sInf (laxOleinikArgmin L U₀ t x) :=
  rfl

/-- The maximal backward characteristic foot `y_+(t, x) = sup argmin_y G(t, x, y)`. -/
def laxOleinikMaxArg (L U₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  sSup (laxOleinikArgmin L U₀ t x)

/-- Definitional formula for `laxOleinikMaxArg`. -/
theorem laxOleinikMaxArg_def (L U₀ : ℝ → ℝ) (t x : ℝ) :
    laxOleinikMaxArg L U₀ t x = sSup (laxOleinikArgmin L U₀ t x) :=
  rfl

/-- The canonical Lax–Oleinik solution `u_LO(t, x) = L'((x - y_-(t, x)) / t)` for `t > 0`. -/
def laxOleinikSol (L U₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv L ((x - laxOleinikMinArg L U₀ t x) / t)

@[simp, grind =]
theorem laxOleinikSol_apply (L U₀ : ℝ → ℝ) (t x : ℝ) :
    laxOleinikSol L U₀ t x = deriv L ((x - laxOleinikMinArg L U₀ t x) / t) :=
  rfl

/-- Straight-line backward characteristic map `ξ(x, T; t) = x - (T - t) * f'(u_T(x))`. -/
def laxOleinikCharMap (f uT : ℝ → ℝ) (T t x : ℝ) : ℝ :=
  x - (T - t) * deriv f (uT x)

@[simp, grind =]
theorem laxOleinikCharMap_apply (f uT : ℝ → ℝ) (T t x : ℝ) :
    laxOleinikCharMap f uT T t x = x - (T - t) * deriv f (uT x) :=
  rfl

/-- Quantitative coercivity lower bound for `laxOleinikFunctional` when `U₀` is `M`-Lipschitz
and `L` satisfies the linear lower bound `(M + 1) * |v| - C ≤ L v`. -/
theorem laxOleinikFunctional_coercive {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hU₀ : LipschitzWith M U₀) (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v)
    (ht : 0 < t) (x y : ℝ) :
    U₀ x + |x - y| - t * C ≤ laxOleinikFunctional L U₀ t x y := by
  have hlip : |U₀ y - U₀ x| ≤ (M : ℝ) * |x - y| := by
    have h := hU₀.dist_le_mul y x
    rwa [Real.dist_eq, Real.dist_eq, abs_sub_comm y x] at h
  have hL_bound := hL ((x - y) / t)
  rw [abs_div, abs_of_pos ht] at hL_bound
  have hmul : ((M : ℝ) + 1) * |x - y| - t * C ≤ t * L ((x - y) / t) := by
    have h1 := mul_le_mul_of_nonneg_left hL_bound ht.le
    have hne : t ≠ 0 := ht.ne'
    have heq : t * (((M : ℝ) + 1) * (|x - y| / t) - C) = ((M : ℝ) + 1) * |x - y| - t * C := by
      field_simp
    linarith
  rw [laxOleinikFunctional_apply]
  linarith [(abs_le.mp hlip).1]

/-- Boundedness below of `y ↦ laxOleinikFunctional L U₀ t x y` for `t > 0`. -/
theorem bddBelow_laxOleinikFunctional {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hU₀ : LipschitzWith M U₀) (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v)
    (ht : 0 < t) (x : ℝ) :
    BddBelow (range (laxOleinikFunctional L U₀ t x)) :=
  ⟨U₀ x - t * C, forall_mem_range.2 fun y ↦ by
    linarith [laxOleinikFunctional_coercive hU₀ hL ht x y, abs_nonneg (x - y)]⟩

/-- `laxOleinikValue L U₀ t x ≤ laxOleinikFunctional L U₀ t x y` for all `y`. -/
theorem laxOleinikValue_le {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hU₀ : LipschitzWith M U₀) (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v)
    (ht : 0 < t) (x y : ℝ) :
    laxOleinikValue L U₀ t x ≤ laxOleinikFunctional L U₀ t x y :=
  ciInf_le (bddBelow_laxOleinikFunctional hU₀ hL ht x) y

/-- Compactness, nonemptiness, and quantitative radius bound for `laxOleinikArgmin L U₀ t x`. -/
theorem laxOleinikArgmin_compact_nonempty {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hLc : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) (x : ℝ) :
    (laxOleinikArgmin L U₀ t x).Nonempty ∧
      IsCompact (laxOleinikArgmin L U₀ t x) ∧
      ∀ y ∈ laxOleinikArgmin L U₀ t x, |x - y| ≤ t * (L 0 + C) := by
  let R : ℝ := max (t * (L 0 + C)) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hG_cont : Continuous (laxOleinikFunctional L U₀ t x) := by
    refine hU₀.continuous.add (continuous_const.mul (hLc.comp ?_))
    fun_prop
  have hle_x : laxOleinikValue L U₀ t x ≤ U₀ x + t * L 0 := by
    simpa [laxOleinikFunctional_apply] using laxOleinikValue_le hU₀ hL ht x x
  have hrad : ∀ y, laxOleinikFunctional L U₀ t x y ≤ U₀ x + t * L 0 →
      |x - y| ≤ t * (L 0 + C) := fun y hy ↦ by
    linarith [laxOleinikFunctional_coercive hU₀ hL ht x y]
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_Icc (a := x - R) (b := x + R) |>.exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) hG_cont.continuousOn
  have hy₀_glob : ∀ y, laxOleinikFunctional L U₀ t x y₀ ≤ laxOleinikFunctional L U₀ t x y := by
    intro y
    by_cases hy : y ∈ Icc (x - R) (x + R)
    · exact hy₀_min hy
    · have hfar : R < |x - y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with h1 | h2
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      have hx_mem : x ∈ Icc (x - R) (x + R) := ⟨by linarith, by linarith⟩
      have h1 : laxOleinikFunctional L U₀ t x y₀ ≤ U₀ x + t * L 0 := by
        simpa [laxOleinikFunctional_apply] using hy₀_min hx_mem
      have h2 : U₀ x + t * L 0 < laxOleinikFunctional L U₀ t x y := by
        by_contra hle
        push Not at hle
        linarith [hrad y hle, le_max_left (t * (L 0 + C)) 0]
      exact h1.trans h2.le
  have hy₀_eq : laxOleinikFunctional L U₀ t x y₀ = laxOleinikValue L U₀ t x :=
    le_antisymm (le_ciInf hy₀_glob) (laxOleinikValue_le hU₀ hL ht x y₀)
  have hsub : laxOleinikArgmin L U₀ t x ⊆ Icc (x - R) (x + R) := fun y hy ↦ by
    have h1 : |x - y| ≤ R := (hrad y (hy.symm ▸ hle_x)).trans (le_max_left _ _)
    rw [abs_le] at h1
    exact ⟨by linarith, by linarith⟩
  have hclosed : IsClosed (laxOleinikArgmin L U₀ t x) :=
    isClosed_eq hG_cont continuous_const
  exact ⟨⟨y₀, hy₀_eq⟩, (isCompact_Icc).of_isClosed_subset hclosed hsub,
    fun y hy ↦ hrad y (hy.symm ▸ hle_x)⟩

/-- `laxOleinikMinArg` is an attained minimizer. -/
theorem laxOleinikMinArg_mem {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hLc : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) (x : ℝ) :
    laxOleinikMinArg L U₀ t x ∈ laxOleinikArgmin L U₀ t x := by
  obtain ⟨hne, hcomp, _⟩ := laxOleinikArgmin_compact_nonempty hLc hU₀ hL ht x
  exact hcomp.isClosed.csInf_mem hne hcomp.bddBelow

/-- `laxOleinikMaxArg` is an attained minimizer. -/
theorem laxOleinikMaxArg_mem {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hLc : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) (x : ℝ) :
    laxOleinikMaxArg L U₀ t x ∈ laxOleinikArgmin L U₀ t x := by
  obtain ⟨hne, hcomp, _⟩ := laxOleinikArgmin_compact_nonempty hLc hU₀ hL ht x
  exact hcomp.isClosed.csSup_mem hne hcomp.bddAbove

/-- Every minimizer lies in `[laxOleinikMinArg, laxOleinikMaxArg]`. -/
theorem laxOleinikMinArg_le_of_mem {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hLc : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) {x y : ℝ}
    (hy : y ∈ laxOleinikArgmin L U₀ t x) :
    laxOleinikMinArg L U₀ t x ≤ y ∧ y ≤ laxOleinikMaxArg L U₀ t x := by
  obtain ⟨_, hcomp, _⟩ := laxOleinikArgmin_compact_nonempty hLc hU₀ hL ht x
  exact ⟨csInf_le hcomp.bddBelow hy, le_csSup hcomp.bddAbove hy⟩

/-- `laxOleinikMinArg L U₀ t x ≤ laxOleinikMaxArg L U₀ t x`. -/
theorem laxOleinikMinArg_le_laxOleinikMaxArg {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hLc : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) (x : ℝ) :
    laxOleinikMinArg L U₀ t x ≤ laxOleinikMaxArg L U₀ t x :=
  (laxOleinikMinArg_le_of_mem hLc hU₀ hL ht (laxOleinikMinArg_mem hLc hU₀ hL ht x)).2

/-- **Non-crossing theorem for minimizers**: for strictly convex `L` and `t > 0`, if `x₁ < x₂` and
`y₁, y₂` minimize `G(t, x₁, ·)` and `G(t, x₂, ·)` respectively, then `y₁ ≤ y₂`. -/
theorem laxOleinik_noncrossing {L U₀ : ℝ → ℝ} {M : NNReal} {C t x₁ x₂ y₁ y₂ : ℝ}
    (hLsc : StrictConvexOn ℝ univ L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) (hx : x₁ < x₂)
    (hy₁ : y₁ ∈ laxOleinikArgmin L U₀ t x₁) (hy₂ : y₂ ∈ laxOleinikArgmin L U₀ t x₂) :
    y₁ ≤ y₂ := by
  by_contra hgt
  push Not at hgt
  let a : ℝ := (x₁ - y₁) / t
  let b : ℝ := (x₂ - y₂) / t
  let c : ℝ := (x₁ - y₂) / t
  let d : ℝ := (x₂ - y₁) / t
  have hab : a ≠ b := by
    dsimp only [a, b]
    intro heq
    have : x₁ - y₁ = x₂ - y₂ := (div_left_inj₀ ht.ne').mp heq
    linarith
  let denom : ℝ := (x₂ - x₁) + (y₁ - y₂)
  have hdenom : 0 < denom := by dsimp only [denom]; linarith
  let lam : ℝ := (y₁ - y₂) / denom
  have hlam_pos : 0 < lam := div_pos (by linarith) hdenom
  have h1lam_pos : 0 < 1 - lam := by
    dsimp only [lam, denom]
    rw [sub_pos, div_lt_one hdenom]
    linarith
  have hc : (1 - lam) • a + lam • b = c := by
    dsimp only [a, b, c, lam, denom]
    rw [smul_eq_mul, smul_eq_mul]
    have htne : t ≠ 0 := ht.ne'
    have hdne : x₂ - x₁ + (y₁ - y₂) ≠ 0 := hdenom.ne'
    field_simp; ring
  have hd : lam • a + (1 - lam) • b = d := by
    dsimp only [a, b, d, lam, denom]
    rw [smul_eq_mul, smul_eq_mul]
    have htne : t ≠ 0 := ht.ne'
    have hdne : x₂ - x₁ + (y₁ - y₂) ≠ 0 := hdenom.ne'
    field_simp; ring
  have hsc1 := hLsc.2 (mem_univ a) (mem_univ b) hab h1lam_pos hlam_pos (by ring)
  have hsc2 := hLsc.2 (mem_univ a) (mem_univ b) hab hlam_pos h1lam_pos (by ring)
  rw [hc, smul_eq_mul, smul_eq_mul] at hsc1
  rw [hd, smul_eq_mul, smul_eq_mul] at hsc2
  have hsum : L c + L d < L a + L b := by linarith
  have h1 : laxOleinikFunctional L U₀ t x₁ y₁ ≤ laxOleinikFunctional L U₀ t x₁ y₂ :=
    hy₁.symm ▸ laxOleinikValue_le hU₀ hL ht x₁ y₂
  have h2 : laxOleinikFunctional L U₀ t x₂ y₂ ≤ laxOleinikFunctional L U₀ t x₂ y₁ :=
    hy₂.symm ▸ laxOleinikValue_le hU₀ hL ht x₂ y₁
  rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply] at h1 h2
  nlinarith

/-- Non-crossing monotonicity `x₁ < x₂ → y_+(t, x₁) ≤ y_-(t, x₂)`. -/
theorem laxOleinikMaxArg_le_laxOleinikMinArg_of_lt {L U₀ : ℝ → ℝ} {M : NNReal} {C t x₁ x₂ : ℝ}
    (hLc : Continuous L) (hLsc : StrictConvexOn ℝ univ L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) (hx : x₁ < x₂) :
    laxOleinikMaxArg L U₀ t x₁ ≤ laxOleinikMinArg L U₀ t x₂ :=
  laxOleinik_noncrossing hLsc hU₀ hL ht hx
    (laxOleinikMaxArg_mem hLc hU₀ hL ht x₁) (laxOleinikMinArg_mem hLc hU₀ hL ht x₂)

/-- `x ↦ laxOleinikMinArg L U₀ t x` is monotone nondecreasing on `ℝ`. -/
theorem monotone_laxOleinikMinArg {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hLc : Continuous L) (hLsc : StrictConvexOn ℝ univ L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) :
    Monotone (laxOleinikMinArg L U₀ t) := by
  intro x₁ x₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (laxOleinikMinArg_le_laxOleinikMaxArg hLc hU₀ hL ht x₁).trans
      (laxOleinikMaxArg_le_laxOleinikMinArg_of_lt hLc hLsc hU₀ hL ht hlt)

/-- `x ↦ laxOleinikMaxArg L U₀ t x` is monotone nondecreasing on `ℝ`. -/
theorem monotone_laxOleinikMaxArg {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hLc : Continuous L) (hLsc : StrictConvexOn ℝ univ L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) :
    Monotone (laxOleinikMaxArg L U₀ t) := by
  intro x₁ x₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (laxOleinikMaxArg_le_laxOleinikMinArg_of_lt hLc hLsc hU₀ hL ht hlt).trans
      (laxOleinikMinArg_le_laxOleinikMaxArg hLc hU₀ hL ht x₂)

/-- Joint continuity of `laxOleinikValue L U₀` on `(0, ∞) × ℝ`. -/
theorem continuousOn_laxOleinikValue {L U₀ : ℝ → ℝ} {M : NNReal} {C : ℝ}
    (hLc : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) :
    ContinuousOn (fun q : ℝ × ℝ ↦ laxOleinikValue L U₀ q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  have ht₀_pos : 0 < t₀ := ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let t₁ : ℝ := t₀ / 2
  let t₂ : ℝ := 2 * t₀
  have ht₁ : 0 < t₁ := half_pos ht₀_pos
  let R : ℝ := max (t₂ * (L 0 + C)) 0 + 1
  have hR : 0 ≤ R := by positivity
  let K : Set ((ℝ × ℝ) × ℝ) := (Icc t₁ t₂ ×ˢ Icc (x₀ - 1) (x₀ + 1)) ×ˢ Icc (x₀ - R) (x₀ + R)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hG_cont :
      ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ laxOleinikFunctional L U₀ z.1.1 z.1.2 z.2) K := by
    refine (hU₀.continuous.comp continuous_snd).continuousOn.add
      ((continuous_fst.comp continuous_fst).continuousOn.mul
        (hLc.comp_continuousOn ?_))
    refine ContinuousOn.div ((continuous_snd.comp continuous_fst).continuousOn.sub
      continuous_snd.continuousOn) (continuous_fst.comp continuous_fst).continuousOn ?_
    intro z hz
    exact ne_of_gt (lt_of_lt_of_le ht₁ hz.1.1.1)
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG_cont)) ε hε
  have hnhds : Ioo t₁ t₂ ×ˢ Ioo (x₀ - 1) (x₀ + 1) ∈ 𝓝 (t₀, x₀) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨half_lt_self ht₀_pos, by dsimp only [t₂]; linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hball : Metric.ball (t₀, x₀) δ ∈ 𝓝 (t₀, x₀) := Metric.ball_mem_nhds _ hδ_pos
  filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hnhds hball)] with q ⟨⟨hq_t, hq_x⟩, hq_d⟩
  have hq_pos : 0 < q.1 := ht₁.trans hq_t.1
  have hq_mem : q ∈ Icc t₁ t₂ ×ˢ Icc (x₀ - 1) (x₀ + 1) :=
    ⟨⟨hq_t.1.le, hq_t.2.le⟩, ⟨hq_x.1.le, hq_x.2.le⟩⟩
  have h0_mem : (t₀, x₀) ∈ Icc t₁ t₂ ×ˢ Icc (x₀ - 1) (x₀ + 1) :=
    ⟨⟨(half_lt_self ht₀_pos).le, by dsimp only [t₂]; linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (x₀ - 1) (x₀ + 1), ∀ y ∈ laxOleinikArgmin L U₀ p.1 p.2,
      y ∈ Icc (x₀ - R) (x₀ + R) := fun p hp y hy ↦ by
    have hp_pos : 0 < p.1 := ht₁.trans_le hp.1.1
    have hrad := (laxOleinikArgmin_compact_nonempty hLc hU₀ hL hp_pos p.2).2.2 y hy
    have h1 : |p.2 - y| ≤ max (t₂ * (L 0 + C)) 0 := by
      rcases le_total 0 (L 0 + C) with hnn | hnp
      · exact (hrad.trans (mul_le_mul_of_nonneg_right hp.1.2 hnn)).trans (le_max_left _ _)
      · exact (hrad.trans (mul_nonpos_of_nonneg_of_nonpos hp_pos.le hnp)).trans (le_max_right _ _)
    rw [abs_le] at h1
    exact ⟨by dsimp only [R]; linarith [hp.2.1], by dsimp only [R]; linarith [hp.2.2]⟩
  obtain ⟨y₀, hy₀⟩ := (laxOleinikArgmin_compact_nonempty hLc hU₀ hL ht₀_pos x₀).1
  obtain ⟨yq, hyq⟩ := (laxOleinikArgmin_compact_nonempty hLc hU₀ hL hq_pos q.2).1
  have hy₀_I : y₀ ∈ Icc (x₀ - R) (x₀ + R) := hsub (t₀, x₀) h0_mem y₀ hy₀
  have hyq_I : yq ∈ Icc (x₀ - R) (x₀ + R) := hsub q hq_mem yq hyq
  have hd0 : dist (q, y₀) ((t₀, x₀), y₀) < δ := by
    rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hq_d) hδ_pos
  have hdq : dist (q, yq) ((t₀, x₀), yq) < δ := by
    rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hq_d) hδ_pos
  have hdiff0 := hδ (q, y₀) ⟨hq_mem, hy₀_I⟩ ((t₀, x₀), y₀) ⟨h0_mem, hy₀_I⟩ hd0
  have hdiffq := hδ (q, yq) ⟨hq_mem, hyq_I⟩ ((t₀, x₀), yq) ⟨h0_mem, hyq_I⟩ hdq
  rw [Real.dist_eq] at hdiff0 hdiffq ⊢
  have hup : laxOleinikValue L U₀ q.1 q.2 - laxOleinikValue L U₀ t₀ x₀ < ε := by
    have h1 := laxOleinikValue_le hU₀ hL hq_pos q.2 y₀
    rw [← hy₀]
    linarith [(abs_lt.mp hdiff0).2]
  have hlo : laxOleinikValue L U₀ t₀ x₀ - laxOleinikValue L U₀ q.1 q.2 < ε := by
    have h1 := laxOleinikValue_le hU₀ hL ht₀_pos x₀ yq
    rw [← hyq]
    linarith [(abs_lt.mp hdiffq).1]
  exact abs_lt.mpr ⟨by linarith, hup⟩

/-- Upper hemicontinuity of minimizers: if `(t_k, x_k) → (t₀, x₀)` with `t₀ > 0`, `y_k` minimizes
`G(t_k, x_k, ·)`, and `y*` is the unique minimizer at `(t₀, x₀)`, then `y_k → y*`. -/
theorem tendsto_argmin_of_unique {L U₀ : ℝ → ℝ} {M : NNReal} {C t₀ x₀ yStar : ℝ}
    (hLc : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht₀ : 0 < t₀)
    (huniq : ∀ y ∈ laxOleinikArgmin L U₀ t₀ x₀, y = yStar)
    {ι : Type*} {l : Filter ι} {tSeq xSeq ySeq : ι → ℝ}
    (ht : Tendsto tSeq l (𝓝 t₀)) (hx : Tendsto xSeq l (𝓝 x₀))
    (hy : ∀ᶠ i in l, ySeq i ∈ laxOleinikArgmin L U₀ (tSeq i) (xSeq i)) :
    Tendsto ySeq l (𝓝 yStar) := by
  let R : ℝ := max (2 * t₀ * (L 0 + C)) 0 + 1
  have hmem : ∀ᶠ i in l, ySeq i ∈ Icc (x₀ - R) (x₀ + R) := by
    filter_upwards [ht.eventually (Ioo_mem_nhds (half_lt_self ht₀) (by linarith : t₀ < 2 * t₀)),
      hx.eventually (Ioo_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)), hy]
      with i hti hxi hyi
    have hpos : 0 < tSeq i := (half_pos ht₀).trans hti.1
    have hrad := (laxOleinikArgmin_compact_nonempty hLc hU₀ hL hpos (xSeq i)).2.2 (ySeq i) hyi
    have h1 : |xSeq i - ySeq i| ≤ max (2 * t₀ * (L 0 + C)) 0 := by
      rcases le_total 0 (L 0 + C) with hnn | hnp
      · exact (hrad.trans (mul_le_mul_of_nonneg_right hti.2.le hnn)).trans (le_max_left _ _)
      · exact (hrad.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le hnp)).trans (le_max_right _ _)
    rw [abs_le] at h1
    exact ⟨by dsimp only [R]; linarith [hxi.1], by dsimp only [R]; linarith [hxi.2]⟩
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem fun y _ hyc ↦ ?_
  have hG_cont : ContinuousAt (fun z : (ℝ × ℝ) × ℝ ↦ laxOleinikFunctional L U₀ z.1.1 z.1.2 z.2)
      ((t₀, x₀), y) := by
    refine (hU₀.continuous.comp continuous_snd).continuousAt.add
      ((continuous_fst.comp continuous_fst).continuousAt.mul
        (hLc.continuousAt.comp ?_))
    exact ContinuousAt.div ((continuous_snd.comp continuous_fst).continuousAt.sub
      continuous_snd.continuousAt) (continuous_fst.comp continuous_fst).continuousAt ht₀.ne'
  have hU_cont : ContinuousAt (fun q : ℝ × ℝ ↦ laxOleinikValue L U₀ q.1 q.2) (t₀, x₀) :=
    (continuousOn_laxOleinikValue hLc hU₀ hL).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)
  let F := l ⊓ comap ySeq (𝓝 y)
  have hF_ne : NeBot F := by
    have hcl : NeBot (𝓝 y ⊓ map ySeq l) := hyc
    rw [← Filter.push_pull', inf_comm] at hcl
    exact Filter.NeBot.of_map hcl
  have hFt : Tendsto tSeq F (𝓝 t₀) := ht.mono_left inf_le_left
  have hFx : Tendsto xSeq F (𝓝 x₀) := hx.mono_left inf_le_left
  have hFy : Tendsto ySeq F (𝓝 y) := tendsto_comap.mono_left inf_le_right
  have h1 : Tendsto (fun i ↦ laxOleinikFunctional L U₀ (tSeq i) (xSeq i) (ySeq i)) F
      (𝓝 (laxOleinikFunctional L U₀ t₀ x₀ y)) :=
    hG_cont.tendsto.comp ((hFt.prodMk_nhds hFx).prodMk_nhds hFy)
  have h2 : Tendsto (fun i ↦ laxOleinikValue L U₀ (tSeq i) (xSeq i)) F
      (𝓝 (laxOleinikValue L U₀ t₀ x₀)) :=
    hU_cont.tendsto.comp (hFt.prodMk_nhds hFx)
  have heq : (fun i ↦ laxOleinikFunctional L U₀ (tSeq i) (xSeq i) (ySeq i)) =ᶠ[F]
      fun i ↦ laxOleinikValue L U₀ (tSeq i) (xSeq i) :=
    Filter.Eventually.filter_mono inf_le_left hy
  exact huniq y (tendsto_nhds_unique h1 (h2.congr' heq.symm))

/-- If `x ↦ laxOleinikMinArg L U₀ t x` is continuous at `x₀`, then `y_-(t, x₀) = y_+(t, x₀)`. -/
theorem laxOleinikMinArg_eq_maxArg_of_continuousAt {L U₀ : ℝ → ℝ} {M : NNReal} {C t x₀ : ℝ}
    (hLc : Continuous L) (hLsc : StrictConvexOn ℝ univ L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t)
    (hcont : ContinuousAt (laxOleinikMinArg L U₀ t) x₀) :
    laxOleinikMinArg L U₀ t x₀ = laxOleinikMaxArg L U₀ t x₀ := by
  refine le_antisymm (laxOleinikMinArg_le_laxOleinikMaxArg hLc hU₀ hL ht x₀) ?_
  have hle : ∀ᶠ x in 𝓝[>] x₀, laxOleinikMaxArg L U₀ t x₀ ≤ laxOleinikMinArg L U₀ t x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x₀ < x)
    exact laxOleinikMaxArg_le_laxOleinikMinArg_of_lt hLc hLsc hU₀ hL ht hx
  exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hle

/-- At all but countably many `x ∈ ℝ` (in particular almost everywhere), `y_-(t, x) = y_+(t, x)`. -/
theorem countable_laxOleinikMinArg_ne_maxArg {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hLc : Continuous L) (hLsc : StrictConvexOn ℝ univ L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) :
    Set.Countable {x : ℝ | laxOleinikMinArg L U₀ t x ≠ laxOleinikMaxArg L U₀ t x} := by
  have hmono := monotone_laxOleinikMinArg hLc hLsc hU₀ hL ht
  refine hmono.countable_not_continuousAt.mono ?_
  intro x hx hcont
  exact hx (laxOleinikMinArg_eq_maxArg_of_continuousAt hLc hLsc hU₀ hL ht hcont)

/-- **Sharp $L^\infty$ bound for the Lax–Oleinik solution**: if `U₀` is `M`-Lipschitz and `L` is
$C^1$ with superlinear lower bound, then `|deriv L ((x - y*) / t)| ≤ M` for every minimizer
`y* ∈ laxOleinikArgmin L U₀ t x`. -/
theorem abs_deriv_le_of_mem_laxOleinikArgmin {L U₀ : ℝ → ℝ} {M : NNReal} {C t x yStar : ℝ}
    (hL1 : ContDiff ℝ 1 L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t)
    (hy : yStar ∈ laxOleinikArgmin L U₀ t x) :
    |deriv L ((x - yStar) / t)| ≤ M := by
  set v : ℝ := (x - yStar) / t
  have hLd : HasDerivAt L (deriv L v) v := (hL1.differentiable one_ne_zero v).hasDerivAt
  have hmin : ∀ h : ℝ, t * (L v - L (v - h / t)) ≤ (M : ℝ) * |h| := fun h ↦ by
    have hle : laxOleinikFunctional L U₀ t x yStar ≤ laxOleinikFunctional L U₀ t x (yStar + h) :=
      hy.symm ▸ laxOleinikValue_le hU₀ hL ht x (yStar + h)
    have harg : (x - (yStar + h)) / t = v - h / t := by dsimp only [v]; ring
    rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply, harg] at hle
    have hlip : U₀ (yStar + h) - U₀ yStar ≤ (M : ℝ) * |h| := by
      have hd := hU₀.dist_le_mul (yStar + h) yStar
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hd
      exact (le_abs_self _).trans hd
    linarith
  rw [abs_le]
  constructor
  · have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), -(M : ℝ) ≤ slope L v (v + δ) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have h1 := hmin (-(t * δ))
      have harg : v - (-(t * δ)) / t = v + δ := by
        have htne : t ≠ 0 := ht.ne'; field_simp; ring
      rw [harg, abs_neg, abs_of_pos (mul_pos ht hδ)] at h1
      rw [slope_def_field, add_sub_cancel_left, le_div_iff₀ hδ]
      nlinarith
    have htend : Tendsto (fun δ : ℝ ↦ slope L v (v + δ)) (𝓝[>] 0) (𝓝 (deriv L v)) := by
      have h0 : Tendsto (fun δ : ℝ ↦ v + δ) (𝓝[>] 0) (𝓝 v) := by
        simpa [add_zero] using
          tendsto_const_nhds (x := v).add
            ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      have h1 : Tendsto (fun δ : ℝ ↦ v + δ) (𝓝[>] 0) (𝓝[≠] v) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
          (by filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
              exact mem_compl_singleton_iff.mpr (by linarith))
      exact hLd.tendsto_slope.comp h1
    exact ge_of_tendsto htend hpos
  · have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), slope L v (v - δ) ≤ (M : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have h1 := hmin (t * δ)
      have harg : v - (t * δ) / t = v - δ := by
        have htne : t ≠ 0 := ht.ne'; field_simp
      rw [harg, abs_of_pos (mul_pos ht hδ)] at h1
      rw [slope_def_field, show v - δ - v = -δ by ring, div_le_iff_of_neg (neg_lt_zero.mpr hδ)]
      nlinarith
    have htend : Tendsto (fun δ : ℝ ↦ slope L v (v - δ)) (𝓝[>] 0) (𝓝 (deriv L v)) := by
      have h0 : Tendsto (fun δ : ℝ ↦ v - δ) (𝓝[>] 0) (𝓝 v) := by
        simpa [sub_zero] using
          tendsto_const_nhds (x := v).sub
            ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      have h1 : Tendsto (fun δ : ℝ ↦ v - δ) (𝓝[>] 0) (𝓝[≠] v) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
          (by filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
              exact mem_compl_singleton_iff.mpr (by linarith))
      exact hLd.tendsto_slope.comp h1
    exact le_of_tendsto htend hpos

/-- Sharp $L^\infty$ bound `|laxOleinikSol L U₀ t x| ≤ M` for `M`-Lipschitz `U₀`. -/
theorem abs_laxOleinikSol_le {L U₀ : ℝ → ℝ} {M : NNReal} {C t : ℝ}
    (hL1 : ContDiff ℝ 1 L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) (ht : 0 < t) (x : ℝ) :
    |laxOleinikSol L U₀ t x| ≤ M :=
  abs_deriv_le_of_mem_laxOleinikArgmin hL1 hU₀ hL ht
    (laxOleinikMinArg_mem hL1.continuous hU₀ hL ht x)

/-- Velocity identity `deriv f (laxOleinikSol (scalarLegendre f) U₀ t x) = (x - y_-(t, x)) / t`. -/
theorem deriv_flux_laxOleinikSol {f U₀ : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (t x : ℝ) :
    deriv f (laxOleinikSol (scalarLegendre f) U₀ t x) =
      (x - laxOleinikMinArg (scalarLegendre f) U₀ t x) / t := by
  rw [laxOleinikSol_apply, deriv_scalarLegendre hf hfc hTop hBot,
    deriv_scalarFluxDerivInv hf hTop hBot]

end LaxOleinikCore

/-! ### Section 2: Exact Straight-Line Characteristics and Continuity Consequences -/

section Characteristics

/-- **Exact straight-line characteristic uniqueness**: if `y*` minimizes `G(T, x, ·)` and
`0 < t < T`, then `y*` is the **unique** minimizer of `G(t, ξ(t), ·)` at the intermediate point
`ξ(t) = y* + (t / T) * (x - y*)`. -/
theorem laxOleinik_characteristic_unique_argmin {L U₀ : ℝ → ℝ} {M : NNReal} {C T t x yStar : ℝ}
    (hLsc : StrictConvexOn ℝ univ L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v)
    (ht : 0 < t) (htT : t < T) (hyStar : yStar ∈ laxOleinikArgmin L U₀ T x) :
    laxOleinikArgmin L U₀ t (yStar + (t / T) * (x - yStar)) = {yStar} := by
  have hT : 0 < T := ht.trans htT
  let ξ : ℝ := yStar + (t / T) * (x - yStar)
  have hstrict : ∀ y : ℝ, y ≠ yStar →
      laxOleinikFunctional L U₀ t ξ yStar < laxOleinikFunctional L U₀ t ξ y := by
    intro y hne
    let w₁ : ℝ := (ξ - y) / t
    let w₂ : ℝ := (x - yStar) / T
    have hξ_sub : (ξ - yStar) / t = w₂ := by
      dsimp only [ξ, w₂]
      have htne : t ≠ 0 := ht.ne'
      have hTne : T ≠ 0 := hT.ne'
      field_simp; ring
    have hw_ne : w₁ ≠ w₂ := by
      rw [← hξ_sub]
      intro heq
      have : ξ - y = ξ - yStar := (div_left_inj₀ ht.ne').mp heq
      exact hne (by linarith)
    have hcomb : (t / T) • w₁ + ((T - t) / T) • w₂ = (x - y) / T := by
      dsimp only [w₁, w₂, ξ]
      rw [smul_eq_mul, smul_eq_mul]
      have htne : t ≠ 0 := ht.ne'
      have hTne : T ≠ 0 := hT.ne'
      field_simp; ring
    have hsc := hLsc.2 (mem_univ w₁) (mem_univ w₂) hw_ne (div_pos ht hT)
      (div_pos (sub_pos.mpr htT) hT) (by field_simp; ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hsc
    have hmul : T * L ((x - y) / T) < t * L w₁ + (T - t) * L w₂ := by
      have h1 := mul_lt_mul_of_pos_left hsc hT
      have hTne : T ≠ 0 := hT.ne'
      have heq : T * (t / T * L w₁ + (T - t) / T * L w₂) = t * L w₁ + (T - t) * L w₂ := by
        field_simp
      linarith
    have hminT : laxOleinikFunctional L U₀ T x yStar ≤ laxOleinikFunctional L U₀ T x y :=
      hyStar.symm ▸ laxOleinikValue_le hU₀ hL hT x y
    rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply] at hminT ⊢
    rw [hξ_sub]
    dsimp only [w₁, w₂] at hmul
    linarith
  refine Set.ext fun y ↦ ?_
  rw [mem_laxOleinikArgmin_iff, mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    have hlt := hstrict y hne
    have hle := laxOleinikValue_le hU₀ hL ht ξ yStar
    linarith
  · intro hy
    rw [hy]
    refine le_antisymm ?_ (laxOleinikValue_le hU₀ hL ht ξ yStar)
    refine le_ciInf fun z ↦ ?_
    rcases eq_or_ne z yStar with rfl | hne
    · exact le_rfl
    · exact (hstrict z hne).le

/-- **Constancy along genuine backward characteristics**: for every `t ∈ (0, T]` and `x ∈ ℝ`,
`u_LO(t, ξ(x, T; t)) = u_LO(T, x)` where `ξ(x, T; t) = x - (T - t) * f'(u_LO(T, x))`. -/
theorem laxOleinikSol_const_along_characteristic {f U₀ : ℝ → ℝ} {M : NNReal}
    (hf : ContDiff ℝ 1 f) (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (hU₀ : LipschitzWith M U₀) {T t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : ℝ) :
    laxOleinikSol (scalarLegendre f) U₀ t
      (laxOleinikCharMap f (laxOleinikSol (scalarLegendre f) U₀ T) T t x) =
      laxOleinikSol (scalarLegendre f) U₀ T x := by
  let L := scalarLegendre f
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf hfc hTop hBot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hf hfc hTop hBot
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hf hfc hTop hBot ((M : ℝ) + 1)
  have hT : 0 < T := ht.trans_le htT
  have hξ : laxOleinikCharMap f (laxOleinikSol L U₀ T) T t x =
      laxOleinikMinArg L U₀ T x + (t / T) * (x - laxOleinikMinArg L U₀ T x) := by
    rw [laxOleinikCharMap_apply, deriv_flux_laxOleinikSol hf hfc hTop hBot T x]
    have hTne : T ≠ 0 := hT.ne'
    field_simp; ring
  rcases eq_or_lt_of_le htT with rfl | hlt
  · simp [laxOleinikCharMap_apply]
  · have huniq := laxOleinik_characteristic_unique_argmin hLsc hU₀ hC ht hlt
      (laxOleinikMinArg_mem hL1.continuous hU₀ hC hT x)
    have hmin_eq : laxOleinikMinArg L U₀ t
        (laxOleinikMinArg L U₀ T x + (t / T) * (x - laxOleinikMinArg L U₀ T x)) =
        laxOleinikMinArg L U₀ T x := by
      rw [laxOleinikMinArg_def, huniq, csInf_singleton]
    rw [hξ, laxOleinikSol_apply, hmin_eq, laxOleinikSol_apply]
    congr 1
    have htne : t ≠ 0 := ht.ne'
    have hTne : T ≠ 0 := hT.ne'
    field_simp; ring

/-- When `x ↦ deriv f (u_LO(T, x))` is continuous, the backward characteristic map `ξ(·, T; t)`
satisfies: `y_-(T, x) = y_+(T, x)` for all `x`, `ξ(·, T; t)` is continuous for all `t`,
monotone nondecreasing at `t = 0`, strictly increasing and bijective `ℝ → ℝ` for every
`t ∈ (0, T]`, and `u_LO(t, ·)` is continuous on `ℝ` for every `t ∈ (0, T]`. -/
theorem laxOleinik_charMap_properties {f U₀ : ℝ → ℝ} {M : NNReal}
    (hf : ContDiff ℝ 1 f) (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (hU₀ : LipschitzWith M U₀) {T : ℝ} (hT : 0 < T)
    (hcont : Continuous (fun x ↦ deriv f (laxOleinikSol (scalarLegendre f) U₀ T x))) :
    (∀ x, laxOleinikMinArg (scalarLegendre f) U₀ T x =
        laxOleinikMaxArg (scalarLegendre f) U₀ T x) ∧
      (∀ t, Continuous (laxOleinikCharMap f (laxOleinikSol (scalarLegendre f) U₀ T) T t)) ∧
      Monotone (laxOleinikCharMap f (laxOleinikSol (scalarLegendre f) U₀ T) T 0) ∧
      (∀ t ∈ Ioc 0 T,
        StrictMono (laxOleinikCharMap f (laxOleinikSol (scalarLegendre f) U₀ T) T t) ∧
          Function.Bijective (laxOleinikCharMap f (laxOleinikSol (scalarLegendre f) U₀ T) T t) ∧
          Continuous (laxOleinikSol (scalarLegendre f) U₀ t)) := by
  let L := scalarLegendre f
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf hfc hTop hBot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hf hfc hTop hBot
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hf hfc hTop hBot ((M : ℝ) + 1)
  have hy_eq : ∀ x, laxOleinikMinArg L U₀ T x = x - T * deriv f (laxOleinikSol L U₀ T x) := by
    intro x
    rw [deriv_flux_laxOleinikSol hf hfc hTop hBot T x]
    have hTne : T ≠ 0 := hT.ne'
    field_simp; ring
  have hy_cont : Continuous (laxOleinikMinArg L U₀ T) := by
    rw [show laxOleinikMinArg L U₀ T = fun x ↦ x - T * deriv f (laxOleinikSol L U₀ T x) from
      funext hy_eq]
    fun_prop
  have hy_mono : Monotone (laxOleinikMinArg L U₀ T) :=
    monotone_laxOleinikMinArg hL1.continuous hLsc hU₀ hC hT
  have hξ_eq : ∀ t x, laxOleinikCharMap f (laxOleinikSol L U₀ T) T t x =
      (t / T) * x + (1 - t / T) * laxOleinikMinArg L U₀ T x := fun t x ↦ by
    rw [laxOleinikCharMap_apply, hy_eq x]
    have hTne : T ≠ 0 := hT.ne'
    field_simp; ring
  have hξ_cont : ∀ t, Continuous (laxOleinikCharMap f (laxOleinikSol L U₀ T) T t) := fun t ↦ by
    rw [show laxOleinikCharMap f (laxOleinikSol L U₀ T) T t =
        fun x ↦ x - (T - t) * deriv f (laxOleinikSol L U₀ T x) from
      funext (laxOleinikCharMap_apply f (laxOleinikSol L U₀ T) T t)]
    fun_prop
  have huT_cont : Continuous (laxOleinikSol L U₀ T) := by
    have heq : laxOleinikSol L U₀ T =
        fun x ↦ scalarFluxDerivInv f (deriv f (laxOleinikSol L U₀ T x)) :=
      funext fun x ↦ (scalarFluxDerivInv_deriv hf hfc _).symm
    rw [heq]
    exact (continuous_scalarFluxDerivInv hf hfc hTop hBot).comp hcont
  refine ⟨fun x ↦ laxOleinikMinArg_eq_maxArg_of_continuousAt hL1.continuous hLsc hU₀ hC hT
    hy_cont.continuousAt, hξ_cont, ?_, fun t ⟨ht, htT⟩ ↦ ?_⟩
  · have h0 : laxOleinikCharMap f (laxOleinikSol L U₀ T) T 0 = laxOleinikMinArg L U₀ T := by
      ext x; rw [hξ_eq 0 x]; simp
    rw [h0]
    exact hy_mono
  · have hsm : StrictMono (laxOleinikCharMap f (laxOleinikSol L U₀ T) T t) := by
      intro x₁ x₂ hx
      rw [hξ_eq t x₁, hξ_eq t x₂]
      have h1 : 0 < t / T := div_pos ht hT
      have h2 : 0 ≤ 1 - t / T := sub_nonneg.mpr ((div_le_one hT).mpr htT)
      have h3 := hy_mono hx.le
      nlinarith
    have hrad : ∀ x, |x - laxOleinikMinArg L U₀ T x| ≤ T * (L 0 + C) := fun x ↦
      (laxOleinikArgmin_compact_nonempty hL1.continuous hU₀ hC hT x).2.2 _
        (laxOleinikMinArg_mem hL1.continuous hU₀ hC hT x)
    have hTopξ : Tendsto (laxOleinikCharMap f (laxOleinikSol L U₀ T) T t) atTop atTop := by
      refine tendsto_atTop_mono (fun x ↦ ?_)
        (tendsto_atTop_add_const_right atTop (-(T * (L 0 + C))) tendsto_id)
      have h1 : x - T * (L 0 + C) ≤ laxOleinikMinArg L U₀ T x := by
        linarith [(abs_le.mp (hrad x)).2]
      have h2 : 0 ≤ 1 - t / T := sub_nonneg.mpr ((div_le_one hT).mpr htT)
      dsimp only [id_eq]
      rw [hξ_eq t x]
      nlinarith [div_pos ht hT, show t / T + (1 - t / T) = 1 by ring,
        show (0 : ℝ) ≤ T * (L 0 + C) from
          (abs_nonneg (x - laxOleinikMinArg L U₀ T x)).trans (hrad x)]
    have hBotξ : Tendsto (laxOleinikCharMap f (laxOleinikSol L U₀ T) T t) atBot atBot := by
      refine tendsto_atBot_mono (fun x ↦ ?_)
        (tendsto_atBot_add_const_right atBot (T * (L 0 + C)) tendsto_id)
      have h1 : laxOleinikMinArg L U₀ T x ≤ x + T * (L 0 + C) := by
        linarith [(abs_le.mp (hrad x)).1]
      have h2 : 0 ≤ 1 - t / T := sub_nonneg.mpr ((div_le_one hT).mpr htT)
      dsimp only [id_eq]
      rw [hξ_eq t x]
      nlinarith [div_pos ht hT, show t / T + (1 - t / T) = 1 by ring,
        show (0 : ℝ) ≤ T * (L 0 + C) from
          (abs_nonneg (x - laxOleinikMinArg L U₀ T x)).trans (hrad x)]
    have hsurj : Function.Surjective (laxOleinikCharMap f (laxOleinikSol L U₀ T) T t) :=
      (hξ_cont t).surjective hTopξ hBotξ
    let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective _ hsm hsurj).toHomeomorph
    have hut_eq : laxOleinikSol L U₀ t = fun z ↦ laxOleinikSol L U₀ T (e.symm z) := by
      ext z
      have hz := laxOleinikSol_const_along_characteristic hf hfc hTop hBot hU₀ ht htT (e.symm z)
      have he : laxOleinikCharMap f (laxOleinikSol L U₀ T) T t (e.symm z) = z :=
        e.apply_symm_apply z
      rwa [he] at hz
    exact ⟨hsm, ⟨hsm.injective, hsurj⟩, hut_eq ▸ huT_cont.comp e.continuous_symm⟩

/-- **Non-vacuity witness for the Burgers flux** `f(u) = (1 / 2) * u ^ 2`: its Legendre transform
is `v ↦ (1 / 2) * v ^ 2`, and for a constant initial state `u₀ ≡ c` (`U₀(y) = c * y`), the
Lax–Oleinik solution equals `c` at every `(t, x)` with `t > 0`. -/
theorem burgersFlux_laxOleinik_witness (c : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    scalarLegendre burgersFlux x = burgersFlux x ∧
      laxOleinikSol (scalarLegendre burgersFlux) (fun y ↦ c * y) t x = c := by
  have hf1 : ContDiff ℝ 1 burgersFlux := by
    rw [contDiff_one_iff_deriv]
    exact ⟨differentiable_burgersFlux, by
      rw [show deriv burgersFlux = id from funext deriv_burgersFlux]; exact continuous_id⟩
  have hTop : Tendsto (deriv burgersFlux) atTop atTop := by
    have heq : deriv burgersFlux = id := funext deriv_burgersFlux
    rw [heq]; exact tendsto_id
  have hBot : Tendsto (deriv burgersFlux) atBot atBot := by
    have heq : deriv burgersFlux = id := funext deriv_burgersFlux
    rw [heq]; exact tendsto_id
  have hinv : ∀ v, scalarFluxDerivInv burgersFlux v = v := fun v ↦ by
    have h := deriv_scalarFluxDerivInv hf1 hTop hBot v
    rwa [deriv_burgersFlux] at h
  have hL_eq : scalarLegendre burgersFlux = burgersFlux := by
    ext v; rw [scalarLegendre_apply, hinv v, burgersFlux_apply]; ring
  have hquad : ∀ y, laxOleinikFunctional burgersFlux (fun z ↦ c * z) t x y =
      c * x - t * (1 / 2 : ℝ) * c ^ 2 + (1 / (2 * t)) * (y - (x - t * c)) ^ 2 := fun y ↦ by
    rw [laxOleinikFunctional_apply, burgersFlux_apply]
    have htne : t ≠ 0 := ht.ne'
    field_simp; ring
  have hval : laxOleinikValue burgersFlux (fun z ↦ c * z) t x =
      c * x - t * (1 / 2 : ℝ) * c ^ 2 := by
    have hnn : ∀ y, 0 ≤ (1 / (2 * t)) * (y - (x - t * c)) ^ 2 := fun y ↦ by positivity
    refine le_antisymm ?_ (le_ciInf fun y ↦ by rw [hquad y]; linarith [hnn y])
    have hbdd : BddBelow (range (laxOleinikFunctional burgersFlux (fun z ↦ c * z) t x)) :=
      ⟨c * x - t * (1 / 2 : ℝ) * c ^ 2, forall_mem_range.2 fun y ↦ by
        rw [hquad y]; linarith [hnn y]⟩
    have hle := ciInf_le hbdd (x - t * c)
    rw [hquad (x - t * c), sub_self] at hle
    rw [laxOleinikValue_def]
    linarith [show (1 / (2 * t)) * (0 : ℝ) ^ 2 = 0 by ring]
  have harg : laxOleinikArgmin burgersFlux (fun z ↦ c * z) t x = {x - t * c} := by
    ext y
    rw [mem_laxOleinikArgmin_iff, mem_singleton_iff, hquad y, hval]
    constructor
    · intro h
      have hsq : (y - (x - t * c)) ^ 2 = 0 := by nlinarith [div_pos one_pos (mul_pos two_pos ht)]
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl; ring
  refine ⟨congrFun hL_eq x, ?_⟩
  rw [hL_eq, laxOleinikSol_apply, laxOleinikMinArg_def, harg, csInf_singleton, deriv_burgersFlux]
  have htne : t ≠ 0 := ht.ne'
  field_simp; ring

end Characteristics

end TauCeti.PDE
