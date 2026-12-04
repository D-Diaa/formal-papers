/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Stability.BogomolovDiscriminant
public import PaperLib.FieldTheory.PurelyInseparable.CartierDescent
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Frobenius Semistability, Langer's Bogomolov Inequality, and Boundedness

This module develops strong Frobenius semistability for slope-lattice towers in positive
characteristic, closure under duals, twists, equal-slope extensions, and Langer's asymptotic
tensor-product stability, Langer's pigeonhole Harder–Narasimhan separation theorem, Langer's
characteristic-`p` Bogomolov discriminant inequality, and hyperplane-restriction `h⁰` bounds and
numerical finiteness of Chern-class pairs. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.IsStronglyFrobeniusSemistable`: strong
  Frobenius semistability (`∀ k, Order.IsLatticeSemistable (rk k) (deg k)`).
- `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.dualLatticeRank` and
  `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.dualLatticeDegree`: dual rank and dual
  degree on the order-dual lattice `Lᵒᵈ`.

## Main results

- `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.isStronglyFrobeniusSemistable_shift`,
  `isStronglyFrobeniusSemistable_of_rk_eq_one`, and
  `isStronglyFrobeniusSemistable_iff_asymptoticSlopes_eq`: shift-invariance, rank-1, and
  asymptotic-slope characterizations of strong Frobenius semistability.
- `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.stronglyFrobSemistable_dualExtLowTensor`:
  closure under duals (order-dual lattice), line-bundle twists, equal-slope extensions, and
  Langer's asymptotic tensor-product stability.
- `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.langer_hn_stabilization_cut`: Langer's
  pigeonhole Harder–Narasimhan separation step yielding permanently separated sub/quotient towers.
- `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.langerBogomolov_charPDiscriminant_nonneg`:
  strongly `F`-semistable Bogomolov inequality `Δ ≥ 0` and general characteristic-`p` Langer–
  Bogomolov inequality `H² · Δ + r² (L_max - μ)(μ - L_min) ≥ 0`.
- `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.linearSystem_h0_le_of_restriction_bound`
  and `PaperLib.AlgebraicGeometry.LangerFrobeniusStability.bogomolov_numerical_pairs_finite`:
  hyperplane-restriction `h⁰` upper bound and finiteness of admissible numerical pairs
  `(c₁ · H, c₂)`.

## References

- A. Langer, *Semistable sheaves in positive characteristic*, Ann. of Math. (2) 159 (2004),
  251–276, Theorems 2.7, 3.2, 3.3, and 4.4.
- M. Raynaud, *Contre-exemple au "vanishing theorem" en caractéristique `p > 0`*, C. P. Ramanujam
  — A Tribute, Springer (1978), 273–278.
-/

open AlgebraicGeometry.LangerFrobeniusStability

namespace PaperLib.AlgebraicGeometry.LangerFrobeniusStability

open scoped BigOperators

public section

/-! ### Strong Frobenius Semistability -/

section StrongFrobeniusSemistability

/-- A Frobenius pullback tower `(L k, rk k, deg k)` is **strongly Frobenius semistable** if every
iterated Frobenius pullback `(L k, rk k, deg k)` is slope semistable. -/
def IsStronglyFrobeniusSemistable {L : ℕ → Type*} [∀ k, Lattice (L k)] [∀ k, BoundedOrder (L k)]
    (rk : ∀ k, L k → ℕ) (deg : ∀ k, L k → ℤ) : Prop :=
  ∀ k : ℕ, Order.IsLatticeSemistable (rk k) (deg k)

/-- Definitional unfolding of `IsStronglyFrobeniusSemistable`. -/
theorem isStronglyFrobeniusSemistable_def {L : ℕ → Type*} [∀ k, Lattice (L k)]
    [∀ k, BoundedOrder (L k)] (rk : ∀ k, L k → ℕ) (deg : ∀ k, L k → ℤ) :
    IsStronglyFrobeniusSemistable rk deg = ∀ k : ℕ, Order.IsLatticeSemistable (rk k) (deg k) := by
  rfl

/-- Characterization of strong Frobenius semistability as levelwise lattice semistability. -/
theorem isStronglyFrobeniusSemistable_iff {L : ℕ → Type*} [∀ k, Lattice (L k)]
    [∀ k, BoundedOrder (L k)] {rk : ∀ k, L k → ℕ} {deg : ∀ k, L k → ℤ} :
    IsStronglyFrobeniusSemistable rk deg ↔ ∀ k : ℕ, Order.IsLatticeSemistable (rk k) (deg k) :=
  Iff.rfl

/-- Shifting a Frobenius tower by `m` steps preserves strong Frobenius semistability. -/
theorem isStronglyFrobeniusSemistable_shift {L : ℕ → Type*} [∀ k, Lattice (L k)]
    [∀ k, BoundedOrder (L k)] {rk : ∀ k, L k → ℕ} {deg : ∀ k, L k → ℤ}
    (h : IsStronglyFrobeniusSemistable rk deg) (m : ℕ) :
    IsStronglyFrobeniusSemistable (fun k ↦ rk (k + m)) (fun k ↦ deg (k + m)) :=
  fun k ↦ h (k + m)

/-- Every rank-1 Frobenius tower (`rk k ⊤ = 1` for all `k`) is strongly Frobenius semistable. -/
theorem isStronglyFrobeniusSemistable_of_rk_eq_one {L : ℕ → Type*} [∀ k, Lattice (L k)]
    [∀ k, BoundedOrder (L k)] (rk : ∀ k, L k → ℕ) (deg : ∀ k, L k → ℤ)
    [∀ k, Order.IsModularRank (rk k)] [∀ k, Order.IsConcaveDegree (deg k)]
    (hrk : ∀ k, rk k ⊤ = 1) : IsStronglyFrobeniusSemistable rk deg := by
  intro k
  rw [Order.isLatticeSemistable_iff]
  have hbot_lt_top : (⊥ : L k) < ⊤ := by
    apply bot_lt_iff_ne_bot.mpr
    intro h
    have h1 := hrk k
    rw [h, Order.IsModularRank.rk_bot (rk := rk k)] at h1
    omega
  refine ⟨hbot_lt_top, fun x ↦ ?_⟩
  rw [Order.relSlopeDet_def, Order.IsConcaveDegree.deg_bot (deg := deg k),
    Order.IsModularRank.rk_bot (rk := rk k)]
  by_cases hx0 : x = ⊥
  · subst hx0
    simp [Order.IsModularRank.rk_bot (rk := rk k), Order.IsConcaveDegree.deg_bot (deg := deg k)]
  · have hx_pos : 0 < rk k x := (Order.IsModularRank.rk_pos_iff (rk := rk k)).mpr
      (bot_lt_iff_ne_bot.mpr hx0)
    have hx_le : rk k x ≤ rk k ⊤ := Order.IsModularRank.strictMono.monotone le_top
    have hx_top : x = ⊤ := by
      by_contra hne
      have hlt := Order.IsModularRank.strictMono (rk := rk k) (lt_top_iff_ne_top.mpr hne)
      have := hrk k; omega
    subst hx_top; simp

/-- Strong Frobenius semistability is equivalent to `L_max(E) = μ(E)` and `L_min(E) = μ(E)`. -/
theorem isStronglyFrobeniusSemistable_iff_asymptoticSlopes_eq
    {p : ℕ} (hp : 1 < p) {L : ℕ → Type*} [∀ k, Lattice (L k)] [∀ k, BoundedOrder (L k)]
    [∀ k, Nontrivial (L k)] (rk : ∀ k, L k → ℕ) (deg : ∀ k, L k → ℤ)
    [∀ k, Order.IsModularRank (rk k)] [∀ k, Order.IsConcaveDegree (deg k)]
    (f : ∀ k, LTSeries (L k)) (hf : ∀ k, Order.IsHarderNarasimhanFiltration (rk k) (deg k) (f k))
    (hrk : ∀ k, rk k ⊤ = rk 0 ⊤) (hdeg : ∀ k, deg k ⊤ = (p : ℤ) ^ k * deg 0 ⊤)
    (α : ℝ)
    (hmax_mono : ∀ k, (p : ℝ) * (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ) ≤
      (hnMaxSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1)) (hnLength_pos (hf (k + 1))) : ℝ))
    (hmax_step : ∀ k, (hnMaxSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1))
        (hnLength_pos (hf (k + 1))) : ℝ) ≤
      (p : ℝ) * (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ) +
        ((rk 0 ⊤ - 1 : ℕ) : ℝ) * max 0 α)
    (hmin_anti : ∀ k, (hnMinSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1))
        (hnLength_pos (hf (k + 1))) : ℝ) ≤
      (p : ℝ) * (hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ))
    (hmin_step : ∀ k, (p : ℝ) * (hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ) -
        ((rk 0 ⊤ - 1 : ℕ) : ℝ) * max 0 α ≤
      (hnMinSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1)) (hnLength_pos (hf (k + 1))) : ℝ)) :
    let μMax : ℕ → ℝ := fun k ↦ (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ)
    let μMin : ℕ → ℝ := fun k ↦ (hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ)
    let μ₀ : ℝ := (deg 0 ⊤ : ℝ) / (rk 0 ⊤ : ℝ)
    IsStronglyFrobeniusSemistable rk deg ↔
      (asymptoticMaxSlope p μMax = μ₀ ∧ asymptoticMinSlope p μMin = μ₀) := by
  intro μMax μMin μ₀
  -- Step 1: Express the normalized total slope and sandwich it between normalized HN slopes.
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot : ∀ k : ℕ, (((deg k ⊤ : ℚ) / (rk k ⊤ : ℚ) : ℚ) : ℝ) = (p : ℝ) ^ k * μ₀ := fun k ↦ by
    simp only [μ₀, hrk k, hdeg k]
    push_cast; ring
  have hsand : ∀ k : ℕ, normalizedMinSlope p μMin k ≤ μ₀ ∧ μ₀ ≤ normalizedMaxSlope p μMax k := by
    intro k
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    have hbound := hnMinSlope_le_totalSlope_le_hnMaxSlope (hf k)
    rw [Order.latticeSlope_def] at hbound
    have h1 : μMin k ≤ (p : ℝ) ^ k * μ₀ := by
      have hq := Rat.cast_le (K := ℝ).mpr hbound.1
      change μMin k ≤ (((deg k ⊤ : ℚ) / (rk k ⊤ : ℚ) : ℚ) : ℝ) at hq
      rwa [htot k] at hq
    have h2 : (p : ℝ) ^ k * μ₀ ≤ μMax k := by
      have hq := Rat.cast_le (K := ℝ).mpr hbound.2
      change (((deg k ⊤ : ℚ) / (rk k ⊤ : ℚ) : ℚ) : ℝ) ≤ μMax k at hq
      rwa [htot k] at hq
    rw [normalizedMinSlope_def, normalizedMaxSlope_def, div_le_iff₀ hpk_pos, le_div_iff₀ hpk_pos]
    exact ⟨by linarith, by linarith⟩
  -- Step 2: Establish monotone/antitone convergence of normalized maximal and minimal slopes.
  have hr0 : 1 ≤ rk 0 ⊤ := (Order.IsModularRank.rk_pos_iff (rk := rk 0)).mpr bot_lt_top
  have hcast_r : ((rk 0 ⊤ - 1 : ℕ) : ℝ) = (rk 0 ⊤ : ℝ) - 1 := by
    rw [Nat.cast_sub hr0, Nat.cast_one]
  have hconv_max := normalizedMaximalSlope_monotoneConverge hp hr0 μMax α hmax_mono
    (fun k ↦ by rw [← hcast_r]; exact hmax_step k)
  have hconv_min := normalizedMinimalSlope_antitoneConverge hp hr0 μMin α hmin_anti
    (fun k ↦ by rw [← hcast_r]; exact hmin_step k)
  -- Step 3: Prove both directions of the characterization.
  constructor
  · intro hss
    have heq_k : ∀ k : ℕ, μMax k = (p : ℝ) ^ k * μ₀ ∧ μMin k = (p : ℝ) ^ k * μ₀ := fun k ↦ by
      have heqQ := (isLatticeSemistable_iff_hnMaxSlope_eq_hnMinSlope (hf k)).mp (hss k)
      have heqR : μMax k = μMin k := Rat.cast_inj (α := ℝ).mpr heqQ
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
      have hs := hsand k
      rw [normalizedMinSlope_def, normalizedMaxSlope_def, div_le_iff₀ hpk_pos,
        le_div_iff₀ hpk_pos] at hs
      exact ⟨by linarith, by linarith⟩
    have hnorm_max : normalizedMaxSlope p μMax = fun _ ↦ μ₀ := by
      ext k; rw [normalizedMaxSlope_def, (heq_k k).1]
      have hpk_ne : (p : ℝ) ^ k ≠ 0 := (pow_pos hp_pos k).ne'
      field_simp [hpk_ne]
    have hnorm_min : normalizedMinSlope p μMin = fun _ ↦ μ₀ := by
      ext k; rw [normalizedMinSlope_def, (heq_k k).2]
      have hpk_ne : (p : ℝ) ^ k ≠ 0 := (pow_pos hp_pos k).ne'
      field_simp [hpk_ne]
    exact ⟨by rw [asymptoticMaxSlope_def, hnorm_max, ciSup_const],
      by rw [asymptoticMinSlope_def, hnorm_min, ciInf_const]⟩
  · rintro ⟨hLmax, hLmin⟩ k
    rw [isLatticeSemistable_iff_hnMaxSlope_eq_hnMinSlope (hf k)]
    have hbdd_max : BddAbove (Set.range (normalizedMaxSlope p μMax)) :=
      ⟨μMax 0 + ((rk 0 ⊤ : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α,
        by rintro _ ⟨j, rfl⟩; exact hconv_max.2.1 j⟩
    have hbdd_min : BddBelow (Set.range (normalizedMinSlope p μMin)) :=
      ⟨μMin 0 - ((rk 0 ⊤ : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α,
        by rintro _ ⟨j, rfl⟩; exact hconv_min.2.1 j⟩
    have hle : normalizedMaxSlope p μMax k ≤ μ₀ := by
      rw [← hLmax, asymptoticMaxSlope_def]; exact le_ciSup hbdd_max k
    have hge : μ₀ ≤ normalizedMinSlope p μMin k := by
      rw [← hLmin, asymptoticMinSlope_def]; exact ciInf_le hbdd_min k
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    have h1 : μMax k = μMin k := by
      have hs := hsand k
      have heq_norm : normalizedMaxSlope p μMax k = normalizedMinSlope p μMin k := by linarith
      rw [normalizedMaxSlope_def, normalizedMinSlope_def] at heq_norm
      exact (div_left_inj₀ hpk_pos.ne').mp heq_norm
    exact Rat.cast_inj (α := ℝ).mp h1

end StrongFrobeniusSemistability

/-! ### Closure Under Duals, Twists, Equal-Slope Extensions, and Tensor Products -/

section ClosureProperties

/-- Dual rank `rk*(x) = rk ⊤ - rk x` on the order-dual lattice `Lᵒᵈ`. -/
def dualLatticeRank {L : Type*} [LE L] [BoundedOrder L] (rk : L → ℕ) (x : Lᵒᵈ) : ℕ :=
  rk ⊤ - rk (OrderDual.ofDual x)

/-- Definitional unfolding of `dualLatticeRank`. -/
theorem dualLatticeRank_def {L : Type*} [LE L] [BoundedOrder L] (rk : L → ℕ)
    (x : Lᵒᵈ) : dualLatticeRank rk x = rk ⊤ - rk (OrderDual.ofDual x) := by rfl

/-- Characterization of `dualLatticeRank` on `OrderDual.toDual`. -/
@[simp] theorem dualLatticeRank_toDual {L : Type*} [LE L] [BoundedOrder L] (rk : L → ℕ) (x : L) :
    dualLatticeRank rk (OrderDual.toDual x) = rk ⊤ - rk x := by
  rw [dualLatticeRank_def]; rfl

/-- The dual rank of `⊥ : Lᵒᵈ` is `0`. -/
@[simp] theorem dualLatticeRank_bot {L : Type*} [LE L] [BoundedOrder L] (rk : L → ℕ) :
    dualLatticeRank rk (⊥ : Lᵒᵈ) = 0 := by
  rw [dualLatticeRank_def]; exact Nat.sub_self _

/-- The dual rank of `⊤ : Lᵒᵈ` equals `rk ⊤`. -/
@[simp] theorem dualLatticeRank_top {L : Type*} [Lattice L] [BoundedOrder L]
    (rk : L → ℕ) [Order.IsModularRank rk] :
    dualLatticeRank rk (⊤ : Lᵒᵈ) = rk ⊤ := by
  rw [dualLatticeRank_def]
  change rk ⊤ - rk ⊥ = rk ⊤
  rw [Order.IsModularRank.rk_bot (rk := rk), Nat.sub_zero]

/-- Dual degree `deg*(x) = deg x - deg ⊤ = -(deg ⊤ - deg x)` on the order-dual lattice `Lᵒᵈ`. -/
def dualLatticeDegree {L : Type*} [LE L] [BoundedOrder L] (deg : L → ℤ) (x : Lᵒᵈ) : ℤ :=
  deg (OrderDual.ofDual x) - deg ⊤

/-- Definitional unfolding of `dualLatticeDegree`. -/
theorem dualLatticeDegree_def {L : Type*} [LE L] [BoundedOrder L] (deg : L → ℤ)
    (x : Lᵒᵈ) : dualLatticeDegree deg x = deg (OrderDual.ofDual x) - deg ⊤ := by rfl

/-- Characterization of `dualLatticeDegree` on `OrderDual.toDual`. -/
@[simp] theorem dualLatticeDegree_toDual {L : Type*} [LE L] [BoundedOrder L]
    (deg : L → ℤ) (x : L) :
    dualLatticeDegree deg (OrderDual.toDual x) = deg x - deg ⊤ := by
  rw [dualLatticeDegree_def]; rfl

/-- The dual degree of `⊥ : Lᵒᵈ` is `0`. -/
@[simp] theorem dualLatticeDegree_bot {L : Type*} [LE L] [BoundedOrder L] (deg : L → ℤ) :
    dualLatticeDegree deg (⊥ : Lᵒᵈ) = 0 := by
  rw [dualLatticeDegree_def]; exact sub_self _

/-- The dual degree of `⊤ : Lᵒᵈ` equals `-deg ⊤`. -/
@[simp] theorem dualLatticeDegree_top {L : Type*} [Lattice L] [BoundedOrder L]
    (deg : L → ℤ) [Order.IsConcaveDegree deg] :
    dualLatticeDegree deg (⊤ : Lᵒᵈ) = -deg ⊤ := by
  rw [dualLatticeDegree_def]
  change deg ⊥ - deg ⊤ = -deg ⊤
  rw [Order.IsConcaveDegree.deg_bot (deg := deg), zero_sub]

/-- Slope semistability passes to the order-dual lattice `(Lᵒᵈ, rk*, deg*)`. -/
theorem isLatticeSemistable_dual {L : Type*} [Lattice L] [BoundedOrder L]
    {rk : L → ℕ} {deg : L → ℤ} (hss : Order.IsLatticeSemistable rk deg)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg] :
    Order.IsLatticeSemistable (dualLatticeRank rk) (dualLatticeDegree deg) := by
  rw [Order.isLatticeSemistable_iff] at hss ⊢
  refine ⟨hss.1, fun x ↦ ?_⟩
  set y : L := OrderDual.ofDual x
  rw [Order.relSlopeDet_def, dualLatticeRank_bot, dualLatticeDegree_bot,
    dualLatticeRank_top, dualLatticeDegree_top, dualLatticeRank_def, dualLatticeDegree_def]
  have hle : rk y ≤ rk ⊤ := Order.IsModularRank.strictMono.monotone le_top
  have hsub : ((rk ⊤ - rk y : ℕ) : ℤ) = (rk ⊤ : ℤ) - (rk y : ℤ) := Nat.cast_sub hle
  rw [hsub]
  have hy := hss.2 y
  rw [Order.relSlopeDet_def, Order.IsModularRank.rk_bot (rk := rk),
    Order.IsConcaveDegree.deg_bot (deg := deg)] at hy
  simp only [Nat.cast_zero, sub_zero] at hy ⊢
  linarith

/-- Twisting the degree function by `c * rk x` preserves slope semistability. -/
theorem isLatticeSemistable_twist {L : Type*} [Lattice L] [BoundedOrder L]
    {rk : L → ℕ} {deg : L → ℤ} (hss : Order.IsLatticeSemistable rk deg)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg] (c : ℤ) :
    Order.IsLatticeSemistable rk (fun x ↦ deg x + c * (rk x : ℤ)) := by
  rw [Order.isLatticeSemistable_iff] at hss ⊢
  refine ⟨hss.1, fun x ↦ ?_⟩
  have hx := hss.2 x
  rw [Order.relSlopeDet_def, Order.IsModularRank.rk_bot (rk := rk),
    Order.IsConcaveDegree.deg_bot (deg := deg)] at hx ⊢
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero] at hx ⊢
  nlinarith

/-- **Closure of Strong Frobenius Semistability Under Duals, Twists, Equal-Slope Extensions, and
Langer's Asymptotic Tensor-Product Stability.**
1. **(Duals)** If `(L, rk, deg)` is strongly `F`-semistable, so is `(Lᵒᵈ, rk*, deg*)`.
2. **(Line-bundle twists)** If `(L, rk, deg)` is strongly `F`-semistable, so is any Frobenius-
   compatible twist `deg_tw k x = deg k x + p^k · c · rk k x`.
3. **(Equal-slope extensions)** If `G k` has the same slope as `⊤` at every level `k` and both
   sub-intervals `[⊥, G k]` and `[G k, ⊤]` are semistable for all `k`, then `(L, rk, deg)` is
   strongly `F`-semistable.
4. **(Asymptotic tensor-product stability)** Given two strongly `F`-semistable towers with slopes
   `μ₁, μ₂` and a tensor-product tower `(L⊗, rk⊗, deg⊗)` with `deg⊗ k ⊤ / rk⊗ k ⊤ = p^k (μ₁ + μ₂)`
   satisfying Frobenius monotonicity `p · μMax⊗ k ≤ μMax⊗ (k + 1)` and Langer's bounded defect
   `μMax⊗ k ≤ p^k (μ₁ + μ₂) + C` for all `k`, `(L⊗, rk⊗, deg⊗)` is strongly `F`-semistable. -/
theorem stronglyFrobSemistable_dualExtLowTensor :
    (∀ {L : ℕ → Type*} [∀ k, Lattice (L k)] [∀ k, BoundedOrder (L k)]
      {rk : ∀ k, L k → ℕ} {deg : ∀ k, L k → ℤ}
      [∀ k, Order.IsModularRank (rk k)] [∀ k, Order.IsConcaveDegree (deg k)],
      IsStronglyFrobeniusSemistable rk deg →
        IsStronglyFrobeniusSemistable (fun k ↦ dualLatticeRank (rk k))
          (fun k ↦ dualLatticeDegree (deg k))) ∧
    (∀ {L : ℕ → Type*} [∀ k, Lattice (L k)] [∀ k, BoundedOrder (L k)]
      {rk : ∀ k, L k → ℕ} {deg : ∀ k, L k → ℤ}
      [∀ k, Order.IsModularRank (rk k)] [∀ k, Order.IsConcaveDegree (deg k)] (p : ℕ) (c : ℤ),
      IsStronglyFrobeniusSemistable rk deg →
        IsStronglyFrobeniusSemistable rk (fun k x ↦ deg k x + (p : ℤ) ^ k * c * (rk k x : ℤ))) ∧
    (∀ {L : ℕ → Type*} [∀ k, Lattice (L k)] [∀ k, BoundedOrder (L k)]
      {rk : ∀ k, L k → ℕ} {deg : ∀ k, L k → ℤ}
      [∀ k, Order.IsModularRank (rk k)] [∀ k, Order.IsConcaveDegree (deg k)]
      (G : ∀ k, L k),
      (∀ k, deg k (G k) * (rk k ⊤ : ℤ) = deg k ⊤ * (rk k (G k) : ℤ)) →
      (∀ k, Order.IsIntervalSemistable (rk k) (deg k) ⊥ (G k)) →
      (∀ k, Order.IsIntervalSemistable (rk k) (deg k) (G k) ⊤) →
      IsStronglyFrobeniusSemistable rk deg) ∧
    (∀ {p : ℕ} (_hp : 1 < p) {L : ℕ → Type*} [∀ k, Lattice (L k)] [∀ k, BoundedOrder (L k)]
      [∀ k, Nontrivial (L k)] {rk : ∀ k, L k → ℕ} {deg : ∀ k, L k → ℤ}
      [∀ k, Order.IsModularRank (rk k)] [∀ k, Order.IsConcaveDegree (deg k)]
      (f : ∀ k, LTSeries (L k)) (hf : ∀ k, Order.IsHarderNarasimhanFiltration (rk k) (deg k) (f k))
      (μ₁ μ₂ C : ℝ),
      (∀ k, (((deg k ⊤ : ℚ) / (rk k ⊤ : ℚ)) : ℝ) = (p : ℝ) ^ k * (μ₁ + μ₂)) →
      (∀ k, (p : ℝ) * (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ) ≤
        (hnMaxSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1)) (hnLength_pos (hf (k + 1))) : ℝ)) →
      (∀ k, (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ) ≤
        (p : ℝ) ^ k * (μ₁ + μ₂) + C) →
      IsStronglyFrobeniusSemistable rk deg) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _ _ rk deg _ _ hss k; exact isLatticeSemistable_dual (hss k)
  · intro L _ _ rk deg _ _ p c hss k; exact isLatticeSemistable_twist (hss k) ((p : ℤ) ^ k * c)
  · intro L _ _ rk deg _ _ G hslope hsub hquot k
    rw [Order.isLatticeSemistable_def]
    have hdet : Order.relSlopeDet (rk k) (deg k) ⊥ (G k) (G k) ⊤ = 0 := by
      simp only [Order.relSlopeDet_def, Order.IsConcaveDegree.deg_bot (deg := deg k),
        Order.IsModularRank.rk_bot (rk := rk k), Nat.cast_zero, sub_zero]
      linarith [hslope k]
    exact (hsub k).trans_of_relSlopeDet_eq_zero (hquot k) hdet
  · intro p hp L _ _ _ rk deg _ _ f hf μ₁ μ₂ C htot hmono hcap k
    have hpR : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    let μMax : ℕ → ℝ := fun j ↦ (hnMaxSlope (rk j) (deg j) (f j) (hnLength_pos (hf j)) : ℝ)
    have hmon : Monotone (normalizedMaxSlope p μMax) := monotone_nat_of_le_succ fun j ↦ by
      rw [normalizedMaxSlope_def, normalizedMaxSlope_def, pow_succ]
      have hpj := pow_pos hp_pos j
      rw [div_le_div_iff₀ hpj (mul_pos hpj hp_pos)]; nlinarith [hmono j]
    have hle_sum : normalizedMaxSlope p μMax k ≤ μ₁ + μ₂ := by
      by_contra hgt
      push Not at hgt
      set ε : ℝ := normalizedMaxSlope p μMax k - (μ₁ + μ₂)
      have hε : 0 < ε := sub_pos.mpr hgt
      have hlim : Filter.Tendsto (fun j : ℕ ↦ C / (p : ℝ) ^ j) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt hpR)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
      let m : ℕ := max k N
      have hdist := hN m (le_max_right k N)
      rw [Real.dist_eq, sub_zero] at hdist
      have hcm : C / (p : ℝ) ^ m < ε := lt_of_le_of_lt (le_abs_self _) hdist
      have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
      have hcap_m : normalizedMaxSlope p μMax m ≤ μ₁ + μ₂ + C / (p : ℝ) ^ m := by
        rw [normalizedMaxSlope_def]
        have h1 := div_le_div_of_nonneg_right (hcap m) hpm_pos.le
        have hrew : ((p : ℝ) ^ m * (μ₁ + μ₂) + C) / (p : ℝ) ^ m =
            μ₁ + μ₂ + C / (p : ℝ) ^ m := by field_simp [hpm_pos.ne']
        rwa [hrew] at h1
      have hmono_km := hmon (le_max_left k N)
      linarith
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    have hmax_le_tot : μMax k ≤ (((deg k ⊤ : ℚ) / (rk k ⊤ : ℚ)) : ℝ) := by
      rw [htot k]
      rw [normalizedMaxSlope_def, div_le_iff₀ hpk_pos] at hle_sum
      linarith
    rw [Order.isLatticeSemistable_iff]
    refine ⟨bot_lt_top, fun x ↦ ?_⟩
    rw [Order.relSlopeDet_def, Order.IsModularRank.rk_bot (rk := rk k),
      Order.IsConcaveDegree.deg_bot (deg := deg k)]
    simp only [Nat.cast_zero, sub_zero]
    by_cases hx : x = ⊥
    · subst hx
      simp [Order.IsModularRank.rk_bot (rk := rk k), Order.IsConcaveDegree.deg_bot (deg := deg k)]
    · have hpos : ⊥ < x := bot_lt_iff_ne_bot.mpr hx
      have hx_le := latticeSlope_le_hnMaxSlope (hf k) hpos
      have hx_le_R : ((Order.latticeSlope (rk k) (fun z ↦ (deg k z : ℚ)) x : ℚ) : ℝ) ≤
          (((deg k ⊤ : ℚ) / (rk k ⊤ : ℚ) : ℚ) : ℝ) := by
        have h1 : ((Order.latticeSlope (rk k) (fun z ↦ (deg k z : ℚ)) x : ℚ) : ℝ) ≤ μMax k :=
          Rat.cast_le (K := ℝ).mpr hx_le
        have h2 : (((deg k ⊤ : ℚ) / (rk k ⊤ : ℚ)) : ℝ) =
            (((deg k ⊤ : ℚ) / (rk k ⊤ : ℚ) : ℚ) : ℝ) := by push_cast; rfl
        linarith
      have hx_le_Q : (deg k x : ℚ) / (rk k x : ℚ) ≤ (deg k ⊤ : ℚ) / (rk k ⊤ : ℚ) := by
        have h1 := Rat.cast_le (K := ℝ).mp hx_le_R
        rwa [Order.latticeSlope_def] at h1
      have hrx_pos : (0 : ℚ) < (rk k x : ℚ) :=
        Nat.cast_pos.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk k)).mpr hpos)
      have hrt_pos : (0 : ℚ) < (rk k ⊤ : ℚ) :=
        Nat.cast_pos.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk k)).mpr bot_lt_top)
      rw [div_le_div_iff₀ hrx_pos hrt_pos] at hx_le_Q
      have hZ : deg k x * (rk k ⊤ : ℤ) ≤ deg k ⊤ * (rk k x : ℤ) := by exact_mod_cast hx_le_Q
      linarith

end ClosureProperties

/-! ### Langer's Pigeonhole Harder–Narasimhan Stabilization -/

section LangerStabilization

/-- **Langer's Pigeonhole HN Separation Step (Ann. of Math. 2004, Theorem 2.7).**
If a Frobenius tower has strictly positive asymptotic slope spread `L_min(E) < L_max(E)`, then for
some level `k` the Harder–Narasimhan filtration `f k` has a consecutive slope gap strictly
exceeding `((r - 1) / (p - 1)) max 0 α`. -/
theorem langer_hn_stabilization_cut
    {p : ℕ} (hp : 1 < p) {L : ℕ → Type*} [∀ k, Lattice (L k)] [∀ k, BoundedOrder (L k)]
    [∀ k, Nontrivial (L k)] (rk : ∀ k, L k → ℕ) (deg : ∀ k, L k → ℤ)
    [∀ k, Order.IsModularRank (rk k)]
    (f : ∀ k, LTSeries (L k)) (hf : ∀ k, Order.IsHarderNarasimhanFiltration (rk k) (deg k) (f k))
    (hrk : ∀ k, rk k ⊤ = rk 0 ⊤) (α : ℚ)
    (hmax_mono : ∀ k, (p : ℝ) * (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ) ≤
      (hnMaxSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1)) (hnLength_pos (hf (k + 1))) : ℝ))
    (hmax_step : ∀ k, (hnMaxSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1))
        (hnLength_pos (hf (k + 1))) : ℝ) ≤
      (p : ℝ) * (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ) +
        ((rk 0 ⊤ - 1 : ℕ) : ℝ) * max 0 (α : ℝ))
    (hmin_anti : ∀ k, (hnMinSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1))
        (hnLength_pos (hf (k + 1))) : ℝ) ≤
      (p : ℝ) * (hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ))
    (hmin_step : ∀ k, (p : ℝ) * (hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ) -
        ((rk 0 ⊤ - 1 : ℕ) : ℝ) * max 0 (α : ℝ) ≤
      (hnMinSlope (rk (k + 1)) (deg (k + 1)) (f (k + 1)) (hnLength_pos (hf (k + 1))) : ℝ))
    (hspread_pos :
      asymptoticMinSlope p (fun k ↦ (hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ)) <
      asymptoticMaxSlope p (fun k ↦ (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ))) :
    ∃ k : ℕ, ∃ i : ℕ, ∃ hi : i + 1 < (f k).length,
      ((rk 0 ⊤ - 1 : ℕ) : ℚ) / ((p : ℚ) - 1) * max 0 α <
        hnStepSlope (rk k) (deg k) (f k) ⟨i, Nat.lt_of_succ_lt hi⟩ -
          hnStepSlope (rk k) (deg k) (f k) ⟨i + 1, hi⟩ := by
  -- Step 1: Set up normalized HN slope convergence and positive asymptotic spread `δ`.
  let μMax : ℕ → ℝ := fun k ↦ (hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ)
  let μMin : ℕ → ℝ := fun k ↦ (hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℝ)
  have hpR : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := Nat.one_lt_cast.mpr hp; linarith
  have hr0 : 1 ≤ rk 0 ⊤ := (Order.IsModularRank.rk_pos_iff (rk := rk 0)).mpr bot_lt_top
  have hcast_r : ((rk 0 ⊤ - 1 : ℕ) : ℝ) = (rk 0 ⊤ : ℝ) - 1 := by
    rw [Nat.cast_sub hr0, Nat.cast_one]
  have hconv_max := normalizedMaximalSlope_monotoneConverge hp hr0 μMax (α : ℝ) hmax_mono
    (fun k ↦ by rw [← hcast_r]; exact hmax_step k)
  have hconv_min := normalizedMinimalSlope_antitoneConverge hp hr0 μMin (α : ℝ) hmin_anti
    (fun k ↦ by rw [← hcast_r]; exact hmin_step k)
  set δ : ℝ := asymptoticMaxSlope p μMax - asymptoticMinSlope p μMin
  have hδ : 0 < δ := sub_pos.mpr hspread_pos
  -- Step 2: Choose `k` large enough that `p^k (δ/2)` exceeds `(r - 1) B`.
  have htend_diff := hconv_max.2.2.1.sub hconv_min.2.2.1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_diff) (δ / 2) (by linarith)
  let B : ℚ := ((rk 0 ⊤ - 1 : ℕ) : ℚ) / ((p : ℚ) - 1) * max 0 α
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hp1_pos.le) (le_max_left 0 α)
  set M : ℝ := ((((rk 0 ⊤ - 1 : ℕ) : ℚ) * B) : ℝ)
  obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt hpR) (2 * (M + 1) / δ)
  let k : ℕ := max N₁ N₂
  have h1 := hN₁ k (le_max_left N₁ N₂)
  rw [Real.dist_eq] at h1
  have hdiff_ge : δ / 2 < normalizedMaxSlope p μMax k - normalizedMinSlope p μMin k := by
    have := (abs_lt.mp h1).1; linarith
  have hpk_ge : 2 * (M + 1) / δ ≤ (p : ℝ) ^ k := hN₂ k (le_max_right N₁ N₂)
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  have hspread_gt_R : M < μMax k - μMin k := by
    have hmul : (p : ℝ) ^ k * (δ / 2) <
        (p : ℝ) ^ k * (normalizedMaxSlope p μMax k - normalizedMinSlope p μMin k) :=
      mul_lt_mul_of_pos_left hdiff_ge hpk_pos
    have hrew : (p : ℝ) ^ k * (normalizedMaxSlope p μMax k - normalizedMinSlope p μMin k) =
        μMax k - μMin k := by
      rw [normalizedMaxSlope_def, normalizedMinSlope_def]; field_simp [hpk_pos.ne']
    have hM1 : M + 1 ≤ (p : ℝ) ^ k * (δ / 2) := by
      have := mul_le_mul_of_nonneg_right hpk_ge (by linarith : 0 ≤ δ / 2)
      have hsimp : 2 * (M + 1) / δ * (δ / 2) = M + 1 := by field_simp [hδ.ne']
      linarith
    linarith
  -- Step 3: Conclude by contrapositive of the telescoping HN step-gap bound.
  have hspread_gt_Q : ((rk k ⊤ - 1 : ℕ) : ℚ) * B <
      hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) -
        hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) := by
    rw [hrk k]
    have hR : ((((rk 0 ⊤ - 1 : ℕ) : ℚ) * B : ℚ) : ℝ) <
        ((hnMaxSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) -
          hnMinSlope (rk k) (deg k) (f k) (hnLength_pos (hf k)) : ℚ) : ℝ) := by
      simpa [M, μMax, μMin] using hspread_gt_R
    exact Rat.cast_lt (K := ℝ).mp hR
  refine ⟨k, ?_⟩
  by_contra hno
  push Not at hno
  have hle := hnSlopeSpread_le_of_gap_bound (hf k) hB_nonneg hno
  linarith

end LangerStabilization

/-! ### Langer's Characteristic-`p` Bogomolov Discriminant Inequality -/

section LangerBogomolov

/-- **Strongly Frobenius Semistable Bogomolov Inequality (`Δ(Q) ≥ 0`).**
If `Q` has rank `r > 0` and discriminant `Δ`, and along Frobenius pullbacks of prime `p > 1`
Hirzebruch–Riemann–Roch and uniform `h⁰` bounds yield `r² χ - p^{2k} Δ ≤ C` for all `k : ℕ`,
then `0 ≤ Δ`. -/
theorem stronglyFrobSemistable_bogomolovDisc_nonneg {p : ℕ} (hp : 1 < p)
    (r : ℕ) (Δ χ C : ℝ)
    (hrr : ∀ k : ℕ, (r : ℝ) ^ 2 * χ - ((p : ℝ) ^ k) ^ 2 * Δ ≤ C) :
    0 ≤ Δ := by
  by_contra hlt
  push Not at hlt
  have hneg : 0 < -Δ := neg_pos.mpr hlt
  have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := by
    have hpR : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp; nlinarith
  obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt hp2) ((C - (r : ℝ) ^ 2 * χ) / (-Δ) + 1)
  have hbound := hrr k
  have hpow : ((p : ℝ) ^ k) ^ 2 = ((p : ℝ) ^ 2) ^ k := by ring
  rw [hpow] at hbound
  have hmul := mul_le_mul_of_nonneg_right (hk k le_rfl) hneg.le
  have hsimp : ((C - (r : ℝ) ^ 2 * χ) / (-Δ) + 1) * (-Δ) = C - (r : ℝ) ^ 2 * χ + (-Δ) := by
    rw [add_mul, div_mul_cancel₀ _ hneg.ne', one_mul]
  rw [hsimp, mul_neg] at hmul
  linarith

/-- **Langer's Characteristic-`p` Bogomolov Inequality (Ann. of Math. 2004, Thm. 3.2).**
Let `(N, B, H)` be a polarized surface Néron–Severi lattice satisfying the Hodge index theorem
`HasHodgeIndexAt B H` (`B H H > 0`). Suppose an object of rank `r > 0` and Chern classes
`(c₁, c₂)` stabilizes at Frobenius pullback level `k₀` into `m > 0` strongly `F`-semistable
graded pieces of positive ranks `r_i` (`∑ r_i = r`), Chern classes `(c₁_i, c₂_i)` satisfying
Whitney's sum formula for `(p^{k₀} c₁, p^{2 k₀} c₂)`, each with nonnegative discriminant
`0 ≤ Δ_i` and slope in `[p^{k₀} L_min, p^{k₀} L_max]`. Then
\[
  0 \le H^2 \cdot \Delta(E) + r^2 (L_{\max} - \mu(E))(\mu(E) - L_{\min}).
\] -/
theorem langerBogomolov_charPDiscriminant_nonneg
    {N : Type*} [AddCommGroup N]
    {B : LinearMap.BilinForm ℤ N} {H : N}
    (hSymm : B.IsSymm) (hHI : B.HasHodgeIndexAt H)
    {p k₀ m r : ℕ} (hp : 0 < p) (hm : 0 < m)
    (c₁ : N) (c₂ : ℤ)
    (r_i : Fin m → ℕ) (c₁_i : Fin m → N) (c₂_i : Fin m → ℤ)
    (hr_i : ∀ i, 0 < r_i i) (hsum_r : ∑ i : Fin m, r_i i = r)
    (hsum_c₁ : ∑ i : Fin m, c₁_i i = ((p : ℤ) ^ k₀) • c₁)
    (hsum_c₂ : whitneySecondChern B c₁_i c₂_i = ((p : ℤ) ^ k₀) ^ 2 * c₂)
    (hdisc_i : ∀ i : Fin m, 0 ≤ surfaceBogomolovDisc B (r_i i) (c₁_i i) (c₂_i i))
    (L_max L_min : ℝ)
    (hslope_min : ∀ i : Fin m,
      (p : ℝ) ^ k₀ * L_min ≤ (surfacePolarizedSlope B H (r_i i) (c₁_i i) : ℝ))
    (hslope_max : ∀ i : Fin m,
      (surfacePolarizedSlope B H (r_i i) (c₁_i i) : ℝ) ≤ (p : ℝ) ^ k₀ * L_max) :
    0 ≤ (B H H : ℝ) * (surfaceBogomolovDisc B r c₁ c₂ : ℝ) +
      (r : ℝ) ^ 2 * (L_max - (surfacePolarizedSlope B H r c₁ : ℝ)) *
        ((surfacePolarizedSlope B H r c₁ : ℝ) - L_min) := by
  -- Step 1: Apply the Hodge-index Bhatia–Davis discriminant lower bound at level `k₀`.
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k₀ := pow_pos (Nat.cast_pos.mpr hp) k₀
  have hpk2_pos : (0 : ℝ) < ((p : ℝ) ^ k₀) ^ 2 := sq_pos_of_pos hpk_pos
  let μ_i : Fin m → ℚ := fun i ↦ surfacePolarizedSlope B H (r_i i) (c₁_i i)
  let μ_min : ℚ := Finset.univ.inf' Finset.univ_nonempty μ_i
  let μ_max : ℚ := Finset.univ.sup' Finset.univ_nonempty μ_i
  have hminQ : ∀ i, μ_min ≤ μ_i i := fun i ↦ Finset.inf'_le μ_i (Finset.mem_univ i)
  have hmaxQ : ∀ i, μ_i i ≤ μ_max := fun i ↦ Finset.le_sup' μ_i (Finset.mem_univ i)
  have hbdQ := bogomolovDiscriminant_hn_bhatiaDavis_ge B hSymm hHI hm r_i hr_i c₁_i c₂_i
    μ_min μ_max hminQ hmaxQ
  dsimp only at hbdQ
  have hsum_disc_nonneg : 0 ≤ ∑ i : Fin m,
      (surfaceBogomolovDisc B (r_i i) (c₁_i i) (c₂_i i) : ℚ) / (r_i i : ℚ) :=
    Finset.sum_nonneg fun i _ ↦
      div_nonneg (by exact_mod_cast hdisc_i i) (Nat.cast_nonneg _)
  have hBHH_nonneg : (0 : ℚ) ≤ (B H H : ℚ) := by exact_mod_cast hHI.self_pos.le
  have hbdQ0 : (0 : ℚ) ≤
      (B H H : ℚ) * (surfaceBogomolovDisc B (∑ i, r_i i) (∑ i, c₁_i i)
        (whitneySecondChern B c₁_i c₂_i) : ℚ) +
      ((∑ i, r_i i : ℕ) : ℚ) ^ 2 * (μ_max - surfacePolarizedSlope B H (∑ i, r_i i) (∑ i, c₁_i i)) *
        (surfacePolarizedSlope B H (∑ i, r_i i) (∑ i, c₁_i i) - μ_min) :=
    le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBHH_nonneg) hsum_disc_nonneg) hbdQ
  -- Step 2: Rescale discriminant and slope using the Whitney sum formulas.
  rw [hsum_r, hsum_c₁, hsum_c₂] at hbdQ0
  have hdisc_scale : surfaceBogomolovDisc B r (((p : ℤ) ^ k₀) • c₁) (((p : ℤ) ^ k₀) ^ 2 * c₂) =
      ((p : ℤ) ^ k₀) ^ 2 * surfaceBogomolovDisc B r c₁ c₂ := by
    simp only [surfaceBogomolovDisc_def, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
      Int.cast_id]; ring
  have hslope_scale : surfacePolarizedSlope B H r (((p : ℤ) ^ k₀) • c₁) =
      ((p : ℚ) ^ k₀) * surfacePolarizedSlope B H r c₁ := by
    simp only [surfacePolarizedSlope_def, map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
    ring
  rw [hdisc_scale, hslope_scale] at hbdQ0
  have hbdR : (0 : ℝ) ≤ (B H H : ℝ) * (((p : ℝ) ^ k₀) ^ 2 * (surfaceBogomolovDisc B r c₁ c₂ : ℝ)) +
      (r : ℝ) ^ 2 * ((μ_max : ℝ) - (p : ℝ) ^ k₀ * (surfacePolarizedSlope B H r c₁ : ℝ)) *
        ((p : ℝ) ^ k₀ * (surfacePolarizedSlope B H r c₁ : ℝ) - (μ_min : ℝ)) := by
    have := Rat.cast_le (K := ℝ).mpr hbdQ0
    simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_intCast,
      Rat.cast_natCast] using this
  -- Step 3: Enlarge `[μ_min, μ_max]` to `[p^{k₀} L_min, p^{k₀} L_max]` and cancel `p^{2k₀}`.
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty μ_i
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ_i
  have hμ_min_ge : (p : ℝ) ^ k₀ * L_min ≤ (μ_min : ℝ) := by
    dsimp only [μ_min]; rw [hi_min]; exact hslope_min i_min
  have hμ_max_le : (μ_max : ℝ) ≤ (p : ℝ) ^ k₀ * L_max := by
    dsimp only [μ_max]; rw [hi_max]; exact hslope_max i_max
  have hR_pos : 0 < r := by
    rw [← hsum_r]
    exact lt_of_lt_of_le (hr_i ⟨0, hm⟩)
      (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (r_i i)) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  have hμ_between : (μ_min : ℝ) ≤ (p : ℝ) ^ k₀ * (surfacePolarizedSlope B H r c₁ : ℝ) ∧
      (p : ℝ) ^ k₀ * (surfacePolarizedSlope B H r c₁ : ℝ) ≤ (μ_max : ℝ) := by
    have hsum_deg : ∑ i : Fin m, (r_i i : ℚ) * μ_i i =
        (r : ℚ) * ((p : ℚ) ^ k₀ * surfacePolarizedSlope B H r c₁) := by
      have hpt : ∀ i : Fin m, (r_i i : ℚ) * μ_i i = (B H (c₁_i i) : ℚ) := fun i ↦ by
        simp only [μ_i, surfacePolarizedSlope_def]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hr_i i).ne')
      simp_rw [hpt]
      have hsumB : (∑ i : Fin m, (B H (c₁_i i) : ℚ)) = ((p : ℚ) ^ k₀) * (B H c₁ : ℚ) := by
        have hZ : ∑ i : Fin m, B H (c₁_i i) = ((p : ℤ) ^ k₀) * B H c₁ := by
          rw [← map_sum, hsum_c₁, map_zsmul, zsmul_eq_mul, Int.cast_id]
        simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using congrArg (Int.cast (R := ℚ)) hZ
      rw [hsumB, surfacePolarizedSlope_def]
      have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      field_simp [hrQ]
    have hlo : (r : ℚ) * μ_min ≤ (r : ℚ) * ((p : ℚ) ^ k₀ * surfacePolarizedSlope B H r c₁) := by
      rw [← hsum_deg, ← hsum_r, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hminQ i) (Nat.cast_nonneg _)
    have hhi : (r : ℚ) * ((p : ℚ) ^ k₀ * surfacePolarizedSlope B H r c₁) ≤ (r : ℚ) * μ_max := by
      rw [← hsum_deg, ← hsum_r, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmaxQ i) (Nat.cast_nonneg _)
    have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hR_pos
    exact ⟨by simpa using Rat.cast_le (K := ℝ).mpr (le_of_mul_le_mul_left hlo hrQ),
      by simpa using Rat.cast_le (K := ℝ).mpr (le_of_mul_le_mul_left hhi hrQ)⟩
  have hprod_le : ((μ_max : ℝ) - (p : ℝ) ^ k₀ * (surfacePolarizedSlope B H r c₁ : ℝ)) *
        ((p : ℝ) ^ k₀ * (surfacePolarizedSlope B H r c₁ : ℝ) - (μ_min : ℝ)) ≤
      ((p : ℝ) ^ k₀ * L_max - (p : ℝ) ^ k₀ * (surfacePolarizedSlope B H r c₁ : ℝ)) *
        ((p : ℝ) ^ k₀ * (surfacePolarizedSlope B H r c₁ : ℝ) - (p : ℝ) ^ k₀ * L_min) :=
    mul_le_mul (by linarith) (by linarith) (by linarith [hμ_between.1]) (by linarith [hμ_between.2])
  have hscaled : 0 ≤ ((p : ℝ) ^ k₀) ^ 2 * ((B H H : ℝ) * (surfaceBogomolovDisc B r c₁ c₂ : ℝ) +
      (r : ℝ) ^ 2 * (L_max - (surfacePolarizedSlope B H r c₁ : ℝ)) *
        ((surfacePolarizedSlope B H r c₁ : ℝ) - L_min)) := by
    have hmul_r := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg (r : ℝ))
    linarith
  exact nonneg_of_mul_nonneg_right hscaled hpk2_pos

/-- Effective characteristic-`p` Bogomolov lower bound combining Langer's inequality with the
effective asymptotic spread bound `0 ≤ L_max - L_min ≤ S`. -/
theorem langerBogomolov_effective_discriminant_ge
    {N : Type*} [AddCommGroup N]
    {B : LinearMap.BilinForm ℤ N} {H : N} (r : ℕ) (c₁ : N) (c₂ : ℤ) (L_max L_min S : ℝ)
    (hLB : 0 ≤ (B H H : ℝ) * (surfaceBogomolovDisc B r c₁ c₂ : ℝ) +
      (r : ℝ) ^ 2 * (L_max - (surfacePolarizedSlope B H r c₁ : ℝ)) *
        ((surfacePolarizedSlope B H r c₁ : ℝ) - L_min))
    (horder : L_min ≤ L_max) (hS : L_max - L_min ≤ S) :
    -((r : ℝ) ^ 2 * S ^ 2 / 4) ≤ (B H H : ℝ) * (surfaceBogomolovDisc B r c₁ c₂ : ℝ) := by
  set μ : ℝ := (surfacePolarizedSlope B H r c₁ : ℝ)
  have hamgm : (L_max - μ) * (μ - L_min) ≤ (L_max - L_min) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((L_max - μ) - (μ - L_min))]
  have hsq : (L_max - L_min) ^ 2 ≤ S ^ 2 := by nlinarith
  nlinarith [sq_nonneg (r : ℝ)]

end LangerBogomolov

/-! ### Linear-System `h⁰` Restriction Bound and Numerical Boundedness -/

section Boundedness

/-- **Hyperplane-Restriction `h⁰` Induction Bound.**
If `h⁰(m) ≤ h⁰(m + 1) + g(m)` for all `m` and `h⁰(m₀) = 0`, then `h⁰(0) ≤ ∑_{j < m₀} g(j)`. -/
theorem linearSystem_h0_le_of_restriction_bound (h0 g : ℕ → ℕ) (m₀ : ℕ)
    (hstep : ∀ m, h0 m ≤ h0 (m + 1) + g m) (hvan : h0 m₀ = 0) :
    h0 0 ≤ ∑ j ∈ Finset.range m₀, g j := by
  have htail : ∀ k : ℕ, h0 0 ≤ h0 k + ∑ j ∈ Finset.range k, g j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; have := hstep k; omega
  have := htail m₀; omega

/-- **Numerical Finiteness of Bounded-Discriminant Chern-Class Pairs.**
For fixed rank `r ≥ 1`, polarization degree `H² > 0`, slope window `[d_min, d_max]`, upper bound
`c₂ ≤ c₂_max`, and Langer–Bogomolov discriminant constant `K`, the set of integer pairs
`(d, c₂) ∈ ℤ × ℤ` satisfying `d_min ≤ d ≤ d_max`, `c₂ ≤ c₂_max`, and
`0 ≤ 2 r H² c₂ - (r - 1) d² + K` is finite. -/
theorem bogomolov_numerical_pairs_finite (r : ℕ) (hr : 0 < r)
    (H2 : ℝ) (hH2 : 0 < H2) (d_min d_max c₂_max : ℤ) (K : ℝ) :
    Set.Finite {p : ℤ × ℤ | d_min ≤ p.1 ∧ p.1 ≤ d_max ∧ p.2 ≤ c₂_max ∧
      0 ≤ 2 * (r : ℝ) * H2 * (p.2 : ℝ) - ((r : ℝ) - 1) * (p.1 : ℝ) ^ 2 + K} := by
  have h2rH2_pos : 0 < 2 * (r : ℝ) * H2 := by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    positivity
  set c₂_min : ℤ := Int.floor (-K / (2 * (r : ℝ) * H2))
  refine ((Set.finite_Icc d_min d_max).prod (Set.finite_Icc c₂_min c₂_max)).subset ?_
  rintro ⟨d, c₂⟩ ⟨hd1, hd2, hc2_max, hLB⟩
  refine ⟨⟨hd1, hd2⟩, ⟨?_, hc2_max⟩⟩
  have hr1_nonneg : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith
  have h1 : -K ≤ 2 * (r : ℝ) * H2 * (c₂ : ℝ) := by
    have : 0 ≤ ((r : ℝ) - 1) * (d : ℝ) ^ 2 := mul_nonneg hr1_nonneg (sq_nonneg _)
    linarith
  have h2 : -K / (2 * (r : ℝ) * H2) ≤ (c₂ : ℝ) := (div_le_iff₀ h2rH2_pos).mpr (by linarith)
  exact Int.cast_le (R := ℝ).mp (le_trans (Int.floor_le _) h2)

end Boundedness

/-! ### Concrete Rank-2 Raynaud-Type Witness -/

section RaynaudWitness

/-- Distinguished rank-1 line `L₀ = span {(1, 0)} ⊂ (ZMod p)²`. -/
private def raynaudDistinguishedLine (p : ℕ) :
    Submodule (ZMod p) (Fin 2 → ZMod p) :=
  Submodule.span (ZMod p) {(fun i : Fin 2 ↦ if i = 0 then (1 : ZMod p) else 0)}

/-- Rank function on the Raynaud witness lattice `Submodule (ZMod p) (Fin 2 → ZMod p)`. -/
private noncomputable def raynaudRk (p : ℕ) : Submodule (ZMod p) (Fin 2 → ZMod p) → ℕ :=
  fun U ↦ Module.finrank (ZMod p) U

/-- Degree function on the Raynaud witness lattice at Frobenius level `k`. -/
private noncomputable def raynaudDeg (p : ℕ) (k : ℕ)
    (U : Submodule (ZMod p) (Fin 2 → ZMod p)) : ℤ :=
  if U = ⊥ ∨ U = ⊤ then 0
  else if k = 0 then -2
  else if U = raynaudDistinguishedLine p then 2 * (p : ℤ) ^ k
  else -(2 * (p : ℤ) ^ k)

private theorem raynaudRk_isModularRank (p : ℕ) [Fact p.Prime] :
    Order.IsModularRank (raynaudRk p) :=
  { rk_bot := finrank_bot (ZMod p) (Fin 2 → ZMod p)
    strictMono := fun _ _ hxy ↦ Submodule.finrank_lt_finrank_of_lt hxy
    rk_sup_add_rk_inf := fun x y ↦ Submodule.finrank_sup_add_finrank_inf_eq x y }

private theorem raynaudDeg_isConcaveDegree (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Order.IsConcaveDegree (raynaudDeg p k) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hmod := raynaudRk_isModularRank p
  have htop_rk : raynaudRk p ⊤ = 2 := by simp [raynaudRk, finrank_top]
  have hbot_rk : raynaudRk p ⊥ = 0 := hmod.rk_bot
  refine ⟨by simp only [raynaudDeg, true_or, ↓reduceIte], fun x y ↦ ?_⟩
  by_cases hxy : x ≤ y
  · rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy]; linarith
  · by_cases hyx : y ≤ x
    · rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]
    · have hx_ne_bot : x ≠ ⊥ := fun h ↦ hxy (h ▸ bot_le)
      have hx_ne_top : x ≠ ⊤ := fun h ↦ hyx (h ▸ le_top)
      have hy_ne_bot : y ≠ ⊥ := fun h ↦ hyx (h ▸ bot_le)
      have hy_ne_top : y ≠ ⊤ := fun h ↦ hxy (h ▸ le_top)
      have hne : x ≠ y := fun h ↦ hxy (h ▸ le_rfl)
      have hrx_pos : 0 < raynaudRk p x := by
        rw [← hbot_rk]; exact hmod.strictMono (bot_lt_iff_ne_bot.mpr hx_ne_bot)
      have hrx_lt : raynaudRk p x < 2 := by
        rw [← htop_rk]; exact hmod.strictMono (lt_top_iff_ne_top.mpr hx_ne_top)
      have hry_pos : 0 < raynaudRk p y := by
        rw [← hbot_rk]; exact hmod.strictMono (bot_lt_iff_ne_bot.mpr hy_ne_bot)
      have hry_lt : raynaudRk p y < 2 := by
        rw [← htop_rk]; exact hmod.strictMono (lt_top_iff_ne_top.mpr hy_ne_top)
      have hinf_lt : x ⊓ y < x := lt_of_le_of_ne inf_le_left (fun h ↦ hxy (h ▸ inf_le_right))
      have hinf_rk : raynaudRk p (x ⊓ y) = 0 := by have := hmod.strictMono hinf_lt; omega
      have hinf_bot : x ⊓ y = ⊥ := by
        by_contra hnb
        have := hmod.strictMono (bot_lt_iff_ne_bot.mpr hnb); rw [hbot_rk] at this; omega
      have hsup_rk : raynaudRk p (x ⊔ y) = 2 := by have := hmod.rk_sup_add_rk_inf x y; omega
      have hsup_top : x ⊔ y = ⊤ := by
        by_contra hnt
        have := hmod.strictMono (lt_top_iff_ne_top.mpr hnt); rw [htop_rk] at this; omega
      rw [hsup_top, hinf_bot]
      have hdeg_top : raynaudDeg p k ⊤ = 0 := by simp only [raynaudDeg, or_true, ↓reduceIte]
      have hdeg_bot : raynaudDeg p k ⊥ = 0 := by simp only [raynaudDeg, true_or, ↓reduceIte]
      rw [hdeg_top, hdeg_bot, add_zero]
      have hpk_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ k := pow_nonneg hp_pos.le k
      have hdx : raynaudDeg p k x = if k = 0 then -2
          else if x = raynaudDistinguishedLine p then 2 * (p : ℤ) ^ k else -(2 * (p : ℤ) ^ k) := by
        simp only [raynaudDeg, hx_ne_bot, hx_ne_top, or_self, ↓reduceIte]
      have hdy : raynaudDeg p k y = if k = 0 then -2
          else if y = raynaudDistinguishedLine p then 2 * (p : ℤ) ^ k else -(2 * (p : ℤ) ^ k) := by
        simp only [raynaudDeg, hy_ne_bot, hy_ne_top, or_self, ↓reduceIte]
      rw [hdx, hdy]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]; norm_num
      · simp only [hk0, ↓reduceIte]
        by_cases hxL : x = raynaudDistinguishedLine p
        · have hyL : y ≠ raynaudDistinguishedLine p := fun h ↦ hne (hxL.trans h.symm)
          simp only [hxL, hyL, ↓reduceIte]; linarith
        · by_cases hyL : y = raynaudDistinguishedLine p
          · simp only [hxL, hyL, ↓reduceIte]; linarith
          · simp only [hxL, hyL, ↓reduceIte]; linarith

/-- **Concrete Rank-2 Raynaud-Type Frobenius Destabilization & Sharp Langer–Bogomolov Witness.**
For every prime `p`, on the rank-2 submodule lattice `Submodule (ZMod p) (Fin 2 → ZMod p)` paired
with the Hodge-index surface form `polarizedRankTwoForm 1` on `ℤ × ℤ` (`H = (1, 0)`, `H² = 2`),
Chern classes `c₁ = (0, 0)`, `c₂ = -2`, and discriminant `Δ = -8 < 0`, there exists a Frobenius
tower `(rk, deg)` that:
1. Is **slope semistable** (in fact strictly stable) at `k = 0`;
2. **Frobenius-destabilizes** at every `k ≥ 1` (hence is NOT strongly Frobenius semistable);
3. Has discriminant `Δ = -8 < 0` (violating char-0 Bogomolov) yet achieves **sharp equality**
   `H² · Δ + 2² (2 - μ)(μ - (-2)) = 0` in Langer's char-`p` Bogomolov inequality;
4. Stabilizes at `k₀ = 1` into two rank-1 strongly `F`-semistable pieces with Chern classes
   `c₁(Q₁) = (p, 0)`, `c₁(Q₂) = (-p, 0)`, `c₂ = 0`, `Δ(Q₁) = Δ(Q₂) = 0`, and slopes `±2 p`. -/
private theorem raynaudTypeRankTwo_frobeniusJump_witness (p : ℕ) [Fact p.Prime] :
    let B := LinearMap.BilinForm.polarizedRankTwoForm 1
    let H : ℤ × ℤ := (1, 0)
    let c₁ : ℤ × ℤ := (0, 0)
    let c₂ : ℤ := -2
    let L₀ : Submodule (ZMod p) (Fin 2 → ZMod p) :=
      Submodule.span (ZMod p) {(fun i : Fin 2 ↦ if i = 0 then (1 : ZMod p) else 0)}
    B.HasHodgeIndexAt H ∧
    ∃ (rk : ∀ _k : ℕ, Submodule (ZMod p) (Fin 2 → ZMod p) → ℕ)
      (deg : ∀ _k : ℕ, Submodule (ZMod p) (Fin 2 → ZMod p) → ℤ),
      (∀ k, Order.IsModularRank (rk k)) ∧
      (∀ k, Order.IsConcaveDegree (deg k)) ∧
      (∀ k, rk k ⊤ = 2 ∧ deg k ⊤ = 0) ∧
      (∀ k, 1 ≤ k → rk k L₀ = 1 ∧ deg k L₀ = 2 * (p : ℤ) ^ k) ∧
      Order.IsLatticeSemistable (rk 0) (deg 0) ∧
      (∀ k : ℕ, 1 ≤ k → ¬ Order.IsLatticeSemistable (rk k) (deg k)) ∧
      ¬ IsStronglyFrobeniusSemistable rk deg ∧
      surfaceBogomolovDisc B 2 c₁ c₂ = -8 ∧
      (B H H : ℝ) * (surfaceBogomolovDisc B 2 c₁ c₂ : ℝ) +
        (2 : ℝ) ^ 2 * (2 - (surfacePolarizedSlope B H 2 c₁ : ℝ)) *
          ((surfacePolarizedSlope B H 2 c₁ : ℝ) - (-2)) = 0 ∧
      (let c₁_1 : ℤ × ℤ := ((p : ℤ), 0)
       let c₁_2 : ℤ × ℤ := (-(p : ℤ), 0)
       c₁_1 + c₁_2 = ((p : ℤ) ^ 1) • c₁ ∧
       B c₁_1 c₁_2 = ((p : ℤ) ^ 1) ^ 2 * c₂ ∧
       surfaceBogomolovDisc B 1 c₁_1 0 = 0 ∧
       surfaceBogomolovDisc B 1 c₁_2 0 = 0 ∧
       surfacePolarizedSlope B H 1 c₁_1 = (p : ℚ) ^ 1 * 2 ∧
       surfacePolarizedSlope B H 1 c₁_2 = (p : ℚ) ^ 1 * (-2)) := by
  intro B H c₁ c₂ L₀
  have hH : B.HasHodgeIndexAt H := LinearMap.BilinForm.hasHodgeIndexAt_polarizedRankTwoForm le_rfl
  refine ⟨hH, fun _ ↦ raynaudRk p, raynaudDeg p, ?_⟩
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  let e₀ : Fin 2 → ZMod p := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ZMod p := fun i ↦ if i = 1 then 1 else 0
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [e₀] at h0
  have hL0_eq : L₀ = raynaudDistinguishedLine p := rfl
  have hL0_ne_bot : raynaudDistinguishedLine p ≠ ⊥ := fun h ↦ by
    have hmem : e₀ ∈ raynaudDistinguishedLine p := Submodule.subset_span (Set.mem_singleton e₀)
    rw [h, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [e₀] at h0
  have hL0_ne_top : raynaudDistinguishedLine p ≠ ⊤ := fun h ↦ by
    have hmem : e₁ ∈ raynaudDistinguishedLine p := by rw [h]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrFun ha 1
    simp [e₁] at h1
  have hbot_lt_top : (⊥ : Submodule (ZMod p) (Fin 2 → ZMod p)) < ⊤ :=
    bot_lt_iff_ne_bot.mpr (fun h ↦ hL0_ne_bot (le_antisymm (h ▸ le_top) bot_le))
  have htop_rk : raynaudRk p ⊤ = 2 := by simp [raynaudRk, finrank_top]
  have hbot_rk : raynaudRk p ⊥ = 0 := (raynaudRk_isModularRank p).rk_bot
  have htop_rk_deg : ∀ k, raynaudRk p ⊤ = 2 ∧ raynaudDeg p k ⊤ = 0 := fun k ↦
    ⟨htop_rk, by simp only [raynaudDeg, or_true, ↓reduceIte]⟩
  have hL0_props : ∀ k, 1 ≤ k → raynaudRk p L₀ = 1 ∧ raynaudDeg p k L₀ = 2 * (p : ℤ) ^ k := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    refine ⟨finrank_span_singleton he₀_ne, ?_⟩
    rw [hL0_eq]
    simp only [raynaudDeg, hL0_ne_bot, hL0_ne_top, or_self, ↓reduceIte, hk0]
  have hss0 : Order.IsLatticeSemistable (raynaudRk p) (raynaudDeg p 0) := by
    rw [Order.isLatticeSemistable_iff]
    refine ⟨hbot_lt_top, fun U ↦ ?_⟩
    rw [Order.relSlopeDet_def]
    have hd_bot : raynaudDeg p 0 ⊥ = 0 := by simp only [raynaudDeg, true_or, ↓reduceIte]
    have hd_top : raynaudDeg p 0 ⊤ = 0 := by simp only [raynaudDeg, or_true, ↓reduceIte]
    rw [hd_bot, hd_top, hbot_rk, htop_rk]
    by_cases hbt : U = ⊥ ∨ U = ⊤
    · have : raynaudDeg p 0 U = 0 := by simp only [raynaudDeg, hbt, ↓reduceIte]
      rw [this]; norm_num
    · have : raynaudDeg p 0 U = -2 := by simp only [raynaudDeg, hbt, ↓reduceIte]
      rw [this]; norm_num
  have hdestab : ∀ k : ℕ, 1 ≤ k → ¬ Order.IsLatticeSemistable (raynaudRk p) (raynaudDeg p k) := by
    intro k hk hss
    rw [Order.isLatticeSemistable_iff] at hss
    have hL0 := hss.2 L₀
    rw [Order.relSlopeDet_def] at hL0
    have hd_bot : raynaudDeg p k ⊥ = 0 := by simp only [raynaudDeg, true_or, ↓reduceIte]
    have hd_top : raynaudDeg p k ⊤ = 0 := by simp only [raynaudDeg, or_true, ↓reduceIte]
    have hd_L0 : raynaudDeg p k L₀ = 2 * (p : ℤ) ^ k := (hL0_props k hk).2
    rw [hd_bot, hd_top, hd_L0, hbot_rk, htop_rk] at hL0
    have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos hp_pos k
    norm_num at hL0; linarith
  have hnot_sf : ¬ IsStronglyFrobeniusSemistable (fun _ ↦ raynaudRk p) (raynaudDeg p) :=
    fun h ↦ hdestab 1 le_rfl (h 1)
  have hBHH : B H H = 2 := by simp [B, H, LinearMap.BilinForm.polarizedRankTwoForm_apply]
  have hBc1c1 : B c₁ c₁ = 0 := by simp [B, c₁, LinearMap.BilinForm.polarizedRankTwoForm_apply]
  have hBHc1 : B H c₁ = 0 := by simp [B, H, c₁, LinearMap.BilinForm.polarizedRankTwoForm_apply]
  have hdisc : surfaceBogomolovDisc B 2 c₁ c₂ = -8 := by
    rw [surfaceBogomolovDisc_def, hBc1c1]; norm_num [c₂]
  have hslope0 : surfacePolarizedSlope B H 2 c₁ = 0 := by
    rw [surfacePolarizedSlope_def, hBHc1]; norm_num
  have hsharp : (B H H : ℝ) * (surfaceBogomolovDisc B 2 c₁ c₂ : ℝ) +
      (2 : ℝ) ^ 2 * (2 - (surfacePolarizedSlope B H 2 c₁ : ℝ)) *
        ((surfacePolarizedSlope B H 2 c₁ : ℝ) - (-2)) = 0 := by
    rw [hBHH, hdisc, hslope0]; norm_num
  refine ⟨fun _ ↦ raynaudRk_isModularRank p, raynaudDeg_isConcaveDegree p, htop_rk_deg, hL0_props,
    hss0, hdestab, hnot_sf, hdisc, hsharp, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [c₁]
  · simp [B, c₂, LinearMap.BilinForm.polarizedRankTwoForm_apply]; ring
  · rw [surfaceBogomolovDisc_def]; norm_num
  · rw [surfaceBogomolovDisc_def]; norm_num
  · rw [surfacePolarizedSlope_def]
    simp [B, H, LinearMap.BilinForm.polarizedRankTwoForm_apply]; ring
  · rw [surfacePolarizedSlope_def]
    simp [B, H, LinearMap.BilinForm.polarizedRankTwoForm_apply]; ring

example (p : ℕ) [Fact p.Prime] :
    let B := LinearMap.BilinForm.polarizedRankTwoForm 1
    let H : ℤ × ℤ := (1, 0)
    let c₁ : ℤ × ℤ := (0, 0)
    let c₂ : ℤ := -2
    let L₀ : Submodule (ZMod p) (Fin 2 → ZMod p) :=
      Submodule.span (ZMod p) {(fun i : Fin 2 ↦ if i = 0 then (1 : ZMod p) else 0)}
    B.HasHodgeIndexAt H ∧
    ∃ (rk : ∀ _k : ℕ, Submodule (ZMod p) (Fin 2 → ZMod p) → ℕ)
      (deg : ∀ _k : ℕ, Submodule (ZMod p) (Fin 2 → ZMod p) → ℤ),
      (∀ k, Order.IsModularRank (rk k)) ∧
      (∀ k, Order.IsConcaveDegree (deg k)) ∧
      (∀ k, rk k ⊤ = 2 ∧ deg k ⊤ = 0) ∧
      (∀ k, 1 ≤ k → rk k L₀ = 1 ∧ deg k L₀ = 2 * (p : ℤ) ^ k) ∧
      Order.IsLatticeSemistable (rk 0) (deg 0) ∧
      (∀ k : ℕ, 1 ≤ k → ¬ Order.IsLatticeSemistable (rk k) (deg k)) ∧
      ¬ IsStronglyFrobeniusSemistable rk deg ∧
      surfaceBogomolovDisc B 2 c₁ c₂ = -8 ∧
      (B H H : ℝ) * (surfaceBogomolovDisc B 2 c₁ c₂ : ℝ) +
        (2 : ℝ) ^ 2 * (2 - (surfacePolarizedSlope B H 2 c₁ : ℝ)) *
          ((surfacePolarizedSlope B H 2 c₁ : ℝ) - (-2)) = 0 ∧
      (let c₁_1 : ℤ × ℤ := ((p : ℤ), 0)
       let c₁_2 : ℤ × ℤ := (-(p : ℤ), 0)
       c₁_1 + c₁_2 = ((p : ℤ) ^ 1) • c₁ ∧
       B c₁_1 c₁_2 = ((p : ℤ) ^ 1) ^ 2 * c₂ ∧
       surfaceBogomolovDisc B 1 c₁_1 0 = 0 ∧
       surfaceBogomolovDisc B 1 c₁_2 0 = 0 ∧
       surfacePolarizedSlope B H 1 c₁_1 = (p : ℚ) ^ 1 * 2 ∧
       surfacePolarizedSlope B H 1 c₁_2 = (p : ℚ) ^ 1 * (-2)) :=
  raynaudTypeRankTwo_frobeniusJump_witness p

end RaynaudWitness
end
end PaperLib.AlgebraicGeometry.LangerFrobeniusStability
