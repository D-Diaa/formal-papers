module

public import PaperLib.Analysis.Semigroups.Approximation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Analysis.Semigroups.UniformlyContinuous

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Favard Spaces, Lipschitz Semigroup Orbits, Reflexive Saturation, and Operator-Norm Rigidity

Favard saturation spaces, Lipschitz orbit regularity, weak Yosida cluster criteria, reflexive
saturation `F₁(S) = D(A)`, and operator-norm difference-quotient / small-jump rigidity for
`StronglyContinuousSemigroup` and `ContractionSemigroup` on real normed and Banach spaces,
together with separation and small-jump witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

* `StronglyContinuousSemigroup.HasLocallyLipschitzOrbit`,
  `StronglyContinuousSemigroup.favardSubmodule`, `StronglyContinuousSemigroup.eFavardSeminorm`,
  `StronglyContinuousSemigroup.favardSeminorm`,
  `StronglyContinuousSemigroup.mem_favardSubmodule_iff_eFavardSeminorm_lt_top`
* `StronglyContinuousSemigroup.domain_le_favardSubmodule`,
  `StronglyContinuousSemigroup.map_mem_favardSubmodule`,
  `StronglyContinuousSemigroup.norm_realOperator_sub_self_le_of_mem_domain`,
  `StronglyContinuousSemigroup.eFavardSeminorm_zero_le_of_mem_domain`,
  `StronglyContinuousSemigroup.mem_favardSubmodule_tfae`
* `StronglyContinuousSemigroup.mem_domain_and_generator_eq_of_weak_tendsto_yosidaApproximation`,
  `StronglyContinuousSemigroup.favardSubmodule_eq_domain_of_reflexive`
* `StronglyContinuousSemigroup.eq_id_of_forall_pos_exists_norm_realOperator_sub_id_lt`,
  `StronglyContinuousSemigroup.eq_id_of_tendsto_inv_mul_norm_sub_id_zero`,
  `StronglyContinuousSemigroup.domain_eq_top_of_norm_sub_id_le`,
  `StronglyContinuousSemigroup.continuous_of_norm_sub_id_le`,
  `StronglyContinuousSemigroup.exists_le_and_lt_norm_sub_id_of_not_continuous`,
  `TauCeti.Semigroups.exists_mem_and_exists_notMem_favardSubmodule_lp_two`
-/

public section
noncomputable section

open Filter Function MeasureTheory NormedSpace Set
open scoped NNReal ENNReal Topology

namespace TauCeti.Semigroups

/-! ### 1. Favard spaces and shifted Favard seminorms -/

namespace StronglyContinuousSemigroup

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A vector `x : X` has a locally Lipschitz orbit at time zero under `S` if there exist `δ > 0`
and `L ≥ 0` such that `‖S.realOperator t x - x‖ ≤ L * t` for all `t ∈ Set.Ioc 0 δ`. -/
def HasLocallyLipschitzOrbit (S : StronglyContinuousSemigroup X) (x : X) : Prop :=
  ∃ δ > 0, ∃ L ≥ 0, ∀ t ∈ Ioc 0 δ, ‖S.realOperator t x - x‖ ≤ L * t

/-- Unfolding equation for `StronglyContinuousSemigroup.HasLocallyLipschitzOrbit`. -/
theorem hasLocallyLipschitzOrbit_def (S : StronglyContinuousSemigroup X) (x : X) :
    S.HasLocallyLipschitzOrbit x =
      (∃ δ > 0, ∃ L ≥ 0, ∀ t ∈ Ioc 0 δ, ‖S.realOperator t x - x‖ ≤ L * t) := (rfl)

/-- Equivalence form of `StronglyContinuousSemigroup.HasLocallyLipschitzOrbit`. -/
@[grind =]
theorem hasLocallyLipschitzOrbit_iff {S : StronglyContinuousSemigroup X} {x : X} :
    S.HasLocallyLipschitzOrbit x ↔
      ∃ δ > 0, ∃ L ≥ 0, ∀ t ∈ Ioc 0 δ, ‖S.realOperator t x - x‖ ≤ L * t := Iff.rfl

/-- The zero vector has a locally Lipschitz orbit at time zero. -/
theorem hasLocallyLipschitzOrbit_zero (S : StronglyContinuousSemigroup X) :
    S.HasLocallyLipschitzOrbit 0 := ⟨1, zero_lt_one, 0, le_rfl, fun _ _ ↦ by simp⟩

/-- Locally Lipschitz orbits at zero are closed under addition. -/
theorem HasLocallyLipschitzOrbit.add {S : StronglyContinuousSemigroup X} {x y : X}
    (hx : S.HasLocallyLipschitzOrbit x) (hy : S.HasLocallyLipschitzOrbit y) :
    S.HasLocallyLipschitzOrbit (x + y) := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hb₁⟩ := hx
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hb₂⟩ := hy
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, L₁ + L₂, add_nonneg hL₁ hL₂, fun t ht ↦ ?_⟩
  calc ‖S.realOperator t (x + y) - (x + y)‖
      = ‖(S.realOperator t x - x) + (S.realOperator t y - y)‖ := by
        rw [(S.realOperator t).map_add]; congr 1; abel
    _ ≤ ‖S.realOperator t x - x‖ + ‖S.realOperator t y - y‖ := norm_add_le _ _
    _ ≤ L₁ * t + L₂ * t := add_le_add (hb₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
        (hb₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
    _ = (L₁ + L₂) * t := (add_mul L₁ L₂ t).symm

/-- Locally Lipschitz orbits at zero are closed under real scalar multiplication. -/
theorem HasLocallyLipschitzOrbit.smul {S : StronglyContinuousSemigroup X} (c : ℝ) {x : X}
    (hx : S.HasLocallyLipschitzOrbit x) : S.HasLocallyLipschitzOrbit (c • x) := by
  obtain ⟨δ, hδ, L, hL, hb⟩ := hx
  refine ⟨δ, hδ, |c| * L, mul_nonneg (abs_nonneg c) hL, fun t ht ↦ ?_⟩
  rw [(S.realOperator t).map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg c)

/-- Locally Lipschitz orbits at zero are closed under negation. -/
theorem HasLocallyLipschitzOrbit.neg {S : StronglyContinuousSemigroup X} {x : X}
    (hx : S.HasLocallyLipschitzOrbit x) : S.HasLocallyLipschitzOrbit (-x) := by
  simpa only [neg_one_smul] using hx.smul (-1)

/-- The **Favard space** (or first-order saturation class) `F₁(S)` of `S`, bundled as the
`ℝ`-submodule of vectors whose orbits are locally Lipschitz at `0⁺`. -/
def favardSubmodule (S : StronglyContinuousSemigroup X) : Submodule ℝ X where
  carrier := {x : X | S.HasLocallyLipschitzOrbit x}
  add_mem' hx hy := hx.add hy
  zero_mem' := S.hasLocallyLipschitzOrbit_zero
  smul_mem' c _ hx := hx.smul c

/-- Carrier equation for `StronglyContinuousSemigroup.favardSubmodule`. -/
theorem favardSubmodule_def (S : StronglyContinuousSemigroup X) :
    (S.favardSubmodule : Set X) = {x : X | S.HasLocallyLipschitzOrbit x} := (rfl)

/-- Membership in `S.favardSubmodule` is equivalent to `S.HasLocallyLipschitzOrbit`. -/
@[simp, grind =]
theorem mem_favardSubmodule_iff {S : StronglyContinuousSemigroup X} {x : X} :
    x ∈ S.favardSubmodule ↔ S.HasLocallyLipschitzOrbit x := Iff.rfl

/-- Explicit local-Lipschitz characterization of membership in `S.favardSubmodule`. -/
theorem mem_favardSubmodule_iff_exists_pos (S : StronglyContinuousSemigroup X) (x : X) :
    x ∈ S.favardSubmodule ↔
      ∃ δ > 0, ∃ L ≥ 0, ∀ t ∈ Ioc 0 δ, ‖S.realOperator t x - x‖ ≤ L * t := Iff.rfl

/-- Every vector in `S.domain` belongs to `S.favardSubmodule`, without completeness of `X`. -/
theorem mem_favardSubmodule_of_mem_domain (S : StronglyContinuousSemigroup X) {x : X}
    (hx : x ∈ S.domain) : x ∈ S.favardSubmodule := by
  obtain ⟨y, hy⟩ := (S.mem_domain_iff_tendsto x).mp hx
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy 1 zero_lt_one
  refine ⟨δ / 2, half_pos hδ, ‖y‖ + 1, by positivity, fun t ht ↦ ?_⟩
  have hlt := hclose ht.1 (by
    rw [Real.dist_0_eq_abs, abs_of_pos ht.1]; exact ht.2.trans_lt (half_lt_self hδ))
  rw [dist_eq_norm] at hlt
  have hquot : ‖(1 / t) • (S.realOperator t x - x)‖ ≤ ‖y‖ + 1 := by
    linarith [norm_le_insert' ((1 / t) • (S.realOperator t x - x)) y]
  rwa [norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos ht.1,
    inv_mul_le_iff₀ ht.1, mul_comm] at hquot

/-- Inclusion of submodules `S.domain ≤ S.favardSubmodule` on an arbitrary normed space `X`. -/
theorem domain_le_favardSubmodule (S : StronglyContinuousSemigroup X) :
    S.domain ≤ S.favardSubmodule := fun _ hx ↦ S.mem_favardSubmodule_of_mem_domain hx

/-- The Favard submodule `S.favardSubmodule` is invariant under every semigroup operator `S s`. -/
theorem map_mem_favardSubmodule (S : StronglyContinuousSemigroup X) (s : ℝ≥0) {x : X}
    (hx : x ∈ S.favardSubmodule) : S s x ∈ S.favardSubmodule := by
  obtain ⟨δ, hδ, L, hL, hb⟩ := hx
  refine ⟨δ, hδ, ‖S s‖ * L, mul_nonneg (norm_nonneg _) hL, fun t ht ↦ ?_⟩
  have hcomm : S.realOperator t (S s x) - S s x = S s (S.realOperator t x - x) := by
    rw [← S.realOperator_coe s, ← S.realOperator_add_apply t (s : ℝ) ht.1.le s.coe_nonneg,
      add_comm, S.realOperator_add_apply (s : ℝ) t s.coe_nonneg ht.1.le, S.realOperator_coe,
      (S s).map_sub]
  rw [hcomm, mul_assoc]
  exact ((S s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _))

/-- Real-time semigroup invariance of `S.favardSubmodule`. -/
theorem realOperator_mem_favardSubmodule (S : StronglyContinuousSemigroup X) (s : ℝ) {x : X}
    (hx : x ∈ S.favardSubmodule) : S.realOperator s x ∈ S.favardSubmodule := by
  rw [S.realOperator_def]; exact S.map_mem_favardSubmodule s.toNNReal hx

/-- Extended-real `ω`-shifted Favard seminorm of `x : X` for `S`:
`|x|_{F₁, ω} = sup_{t > 0} ofReal (exp (-ω * t) * ‖S.realOperator t x - x‖ / t) ∈ ℝ≥0∞`. -/
def eFavardSeminorm (S : StronglyContinuousSemigroup X) (ω : ℝ) (x : X) : ℝ≥0∞ :=
  sSup ((fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t)) '' Ioi 0)

/-- Unfolding equation for `StronglyContinuousSemigroup.eFavardSeminorm`. -/
theorem eFavardSeminorm_def (S : StronglyContinuousSemigroup X) (ω : ℝ) (x : X) :
    S.eFavardSeminorm ω x = sSup ((fun t : ℝ ↦
      ENNReal.ofReal (Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t)) '' Ioi 0) := (rfl)

/-- Pointwise lower bound on `S.eFavardSeminorm ω x` from any time `t > 0`. -/
theorem ofReal_exp_mul_norm_sub_div_le_eFavardSeminorm (S : StronglyContinuousSemigroup X)
    (ω : ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t) ≤ S.eFavardSeminorm ω x := by
  rw [eFavardSeminorm_def]; exact le_sSup ⟨t, ht, rfl⟩

/-- Upper-bound characterization of `S.eFavardSeminorm ω x ≤ c` over all `t > 0`. -/
theorem eFavardSeminorm_le_iff (S : StronglyContinuousSemigroup X) (ω : ℝ) (x : X) (c : ℝ≥0∞) :
    S.eFavardSeminorm ω x ≤ c ↔
      ∀ t > 0, ENNReal.ofReal (Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t) ≤ c := by
  rw [eFavardSeminorm_def, sSup_image']; simp

/-- The extended-real `ω`-shifted Favard seminorm vanishes at `0`. -/
@[simp]
theorem eFavardSeminorm_zero (S : StronglyContinuousSemigroup X) (ω : ℝ) :
    S.eFavardSeminorm ω 0 = 0 :=
  le_antisymm ((S.eFavardSeminorm_le_iff ω 0 0).mpr fun _ _ ↦ by simp) bot_le

/-- The extended-real `ω`-shifted Favard seminorm is invariant under negation. -/
@[simp]
theorem eFavardSeminorm_neg (S : StronglyContinuousSemigroup X) (ω : ℝ) (x : X) :
    S.eFavardSeminorm ω (-x) = S.eFavardSeminorm ω x := by
  rw [eFavardSeminorm_def, eFavardSeminorm_def]; congr 1; ext y
  refine ⟨?_, ?_⟩ <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩ <;>
    · dsimp only; rw [(S.realOperator t).map_neg, ← neg_add', norm_neg, sub_eq_add_neg]

/-- Absolute homogeneity of `S.eFavardSeminorm ω` under real scalar multiplication. -/
theorem eFavardSeminorm_smul (S : StronglyContinuousSemigroup X) (ω : ℝ) (c : ℝ) (x : X) :
    S.eFavardSeminorm ω (c • x) = ENNReal.ofReal |c| * S.eFavardSeminorm ω x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hle : ∀ (d : ℝ) (y : X),
      S.eFavardSeminorm ω (d • y) ≤ ENNReal.ofReal |d| * S.eFavardSeminorm ω y := fun d y ↦ by
    rw [S.eFavardSeminorm_le_iff]; intro t ht
    rw [(S.realOperator t).map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
      show Real.exp (-ω * t) * (|d| * ‖S.realOperator t y - y‖) / t =
        |d| * (Real.exp (-ω * t) * ‖S.realOperator t y - y‖ / t) by ring,
      ENNReal.ofReal_mul (abs_nonneg d)]
    exact mul_le_mul_right (S.ofReal_exp_mul_norm_sub_div_le_eFavardSeminorm ω y ht) _
  refine le_antisymm (hle c x) ?_
  calc ENNReal.ofReal |c| * S.eFavardSeminorm ω x
      = ENNReal.ofReal |c| * S.eFavardSeminorm ω (c⁻¹ • (c • x)) := by rw [inv_smul_smul₀ hc]
    _ ≤ ENNReal.ofReal |c| * (ENNReal.ofReal |c⁻¹| * S.eFavardSeminorm ω (c • x)) :=
        mul_le_mul_right (hle c⁻¹ (c • x)) _
    _ = (ENNReal.ofReal |c| * ENNReal.ofReal |c⁻¹|) * S.eFavardSeminorm ω (c • x) :=
        (mul_assoc _ _ _).symm
    _ = S.eFavardSeminorm ω (c • x) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg c), abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hc),
          ENNReal.ofReal_one, one_mul]

/-- Subadditivity (triangle inequality) of `S.eFavardSeminorm ω`. -/
theorem eFavardSeminorm_add_le (S : StronglyContinuousSemigroup X) (ω : ℝ) (x y : X) :
    S.eFavardSeminorm ω (x + y) ≤ S.eFavardSeminorm ω x + S.eFavardSeminorm ω y := by
  rw [S.eFavardSeminorm_le_iff]; intro t ht
  have hsub : S.realOperator t (x + y) - (x + y) =
      (S.realOperator t x - x) + (S.realOperator t y - y) := by
    rw [(S.realOperator t).map_add]; abel
  have htri : Real.exp (-ω * t) * ‖S.realOperator t (x + y) - (x + y)‖ / t ≤
      Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t +
        Real.exp (-ω * t) * ‖S.realOperator t y - y‖ / t := by
    rw [hsub, ← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)) ht.le
  calc ENNReal.ofReal (Real.exp (-ω * t) * ‖S.realOperator t (x + y) - (x + y)‖ / t)
      ≤ ENNReal.ofReal (Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t +
          Real.exp (-ω * t) * ‖S.realOperator t y - y‖ / t) := ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal (Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t) +
          ENNReal.ofReal (Real.exp (-ω * t) * ‖S.realOperator t y - y‖ / t) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _ ≤ S.eFavardSeminorm ω x + S.eFavardSeminorm ω y :=
        add_le_add (S.ofReal_exp_mul_norm_sub_div_le_eFavardSeminorm ω x ht)
          (S.ofReal_exp_mul_norm_sub_div_le_eFavardSeminorm ω y ht)

/-- Antitonicity of `S.eFavardSeminorm ω x` in the exponential shift parameter `ω`. -/
theorem eFavardSeminorm_anti (S : StronglyContinuousSemigroup X) {ω₁ ω₂ : ℝ} (hω : ω₁ ≤ ω₂)
    (x : X) : S.eFavardSeminorm ω₂ x ≤ S.eFavardSeminorm ω₁ x := by
  rw [S.eFavardSeminorm_le_iff]; intro t ht
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (S.ofReal_exp_mul_norm_sub_div_le_eFavardSeminorm ω₁ x ht)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)) ht.le

/-- The extended-real `ω`-shifted Favard seminorm vanishes at `x` iff `x` is fixed by `S`. -/
@[grind =]
theorem eFavardSeminorm_eq_zero_iff (S : StronglyContinuousSemigroup X) (ω : ℝ) (x : X) :
    S.eFavardSeminorm ω x = 0 ↔ ∀ t : ℝ≥0, S t x = x := by
  rw [← nonpos_iff_eq_zero, S.eFavardSeminorm_le_iff]
  constructor
  · intro h t
    rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
    · have ht_zero : t = 0 := NNReal.eq ht0.symm
      rw [ht_zero, S.map_zero_apply]
    · have hle := h (t : ℝ) ht_pos
      rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      have hnorm : ‖S.realOperator (t : ℝ) x - x‖ ≤ 0 := by
        by_contra hpos; push Not at hpos
        linarith [div_pos (mul_pos (Real.exp_pos (-ω * (t : ℝ))) hpos) ht_pos]
      rw [S.realOperator_coe] at hnorm
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  · intro h t ht
    have htx : S.realOperator t x = x := by
      rw [← Real.coe_toNNReal t ht.le, S.realOperator_coe]; exact h t.toNNReal
    simp [htx]

/-- Real-valued `ω`-shifted Favard seminorm `sup_{t > 0} (exp (-ω * t) * ‖S(t) x - x‖ / t)`,
meaningful when bounded above on `Set.Ioi 0` (in particular for `x ∈ S.favardSubmodule` under
`S.HasGrowthBound ω M` with `0 ≤ ω`). -/
def favardSeminorm (S : StronglyContinuousSemigroup X) (ω : ℝ) (x : X) : ℝ :=
  sSup ((fun t : ℝ ↦ Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t) '' Ioi 0)

/-- Unfolding equation for `StronglyContinuousSemigroup.favardSeminorm`. -/
theorem favardSeminorm_def (S : StronglyContinuousSemigroup X) (ω : ℝ) (x : X) :
    S.favardSeminorm ω x =
      sSup ((fun t : ℝ ↦ Real.exp (-ω * t) * ‖S.realOperator t x - x‖ / t) '' Ioi 0) := (rfl)

/-- The real-valued `ω`-shifted Favard seminorm vanishes at `0`. -/
@[simp]
theorem favardSeminorm_zero (S : StronglyContinuousSemigroup X) (ω : ℝ) :
    S.favardSeminorm ω 0 = 0 := by
  rw [favardSeminorm_def]
  have himg : ((fun t : ℝ ↦ Real.exp (-ω * t) * ‖S.realOperator t (0 : X) - 0‖ / t) '' Ioi 0) =
      {(0 : ℝ)} := by
    ext y; exact ⟨by rintro ⟨_, _, rfl⟩; simp, by rintro rfl; exact ⟨1, zero_lt_one, by simp⟩⟩
  rw [himg, csSup_singleton]

/-! ### 2. Global exponential Lipschitz equivalence and seminorm characterization -/

/-- Under `S.HasGrowthBound ω M` (without completeness of `X`), `x ∈ S.favardSubmodule` iff
`‖S.realOperator t x - x‖ ≤ C * t * exp (max ω 0 * t)` for all `t > 0`. -/
theorem mem_favardSubmodule_iff_exists_exp_bound {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) :
    x ∈ S.favardSubmodule ↔
      ∃ C ≥ 0, ∀ t > 0, ‖S.realOperator t x - x‖ ≤ C * t * Real.exp (max ω 0 * t) := by
  let ω' : ℝ := max ω 0
  have hω'0 : 0 ≤ ω' := le_max_right ω 0
  have hb' : S.HasGrowthBound ω' M := hb.mono_omega (le_max_left ω 0)
  constructor
  · rintro ⟨δ, hδ, L, hL, hloc⟩
    let C : ℝ := max L (δ⁻¹ * (M + 1) * ‖x‖)
    have hC_nn : 0 ≤ C := le_trans hL (le_max_left _ _)
    refine ⟨C, hC_nn, fun t ht ↦ ?_⟩
    rcases le_or_gt t δ with htδ | htδ
    · calc ‖S.realOperator t x - x‖
          ≤ L * t := hloc t ⟨ht, htδ⟩
        _ ≤ C * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le
        _ = C * t * 1 := (mul_one _).symm
        _ ≤ C * t * Real.exp (ω' * t) := mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg hω'0 ht.le)) (mul_nonneg hC_nn ht.le)
    · have hfar : ‖S.realOperator t x - x‖ ≤ (M + 1) * Real.exp (ω' * t) * ‖x‖ := by
        calc ‖S.realOperator t x - x‖
            ≤ ‖S.realOperator t x‖ + ‖x‖ := norm_sub_le _ _
          _ ≤ M * Real.exp (ω' * t) * ‖x‖ + 1 * Real.exp (ω' * t) * ‖x‖ := add_le_add
              (((S.realOperator t).le_opNorm x).trans
                (mul_le_mul_of_nonneg_right (hb'.bound t ht.le) (norm_nonneg x)))
              (by nlinarith [Real.one_le_exp (mul_nonneg hω'0 ht.le), norm_nonneg x])
          _ = (M + 1) * Real.exp (ω' * t) * ‖x‖ := by ring
      have h1lt : 1 ≤ δ⁻¹ * t := by rw [inv_mul_eq_div, one_le_div hδ]; exact htδ.le
      calc ‖S.realOperator t x - x‖
          ≤ 1 * ((M + 1) * Real.exp (ω' * t) * ‖x‖) := by rw [one_mul]; exact hfar
        _ ≤ (δ⁻¹ * t) * ((M + 1) * Real.exp (ω' * t) * ‖x‖) :=
            mul_le_mul_of_nonneg_right h1lt (by positivity [hb.one_le])
        _ = (δ⁻¹ * (M + 1) * ‖x‖) * t * Real.exp (ω' * t) := by ring
        _ ≤ C * t * Real.exp (ω' * t) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le) (Real.exp_nonneg _)
  · rintro ⟨C, hC, hglob⟩
    refine ⟨1, zero_lt_one, C * Real.exp ω', mul_nonneg hC (Real.exp_nonneg _), fun t ht ↦ ?_⟩
    calc ‖S.realOperator t x - x‖
        ≤ C * t * Real.exp (ω' * t) := hglob t ht.1
      _ ≤ C * t * Real.exp (ω' * 1) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hω'0)) (mul_nonneg hC ht.1.le)
      _ = (C * Real.exp ω') * t := by rw [mul_one, mul_right_comm]

/-- Extended-seminorm characterization of `S.favardSubmodule`: under `S.HasGrowthBound ω M`, a
vector `x` belongs to `S.favardSubmodule` if and only if `S.eFavardSeminorm (max ω 0) x < ⊤`. -/
theorem mem_favardSubmodule_iff_eFavardSeminorm_lt_top {S : StronglyContinuousSemigroup X}
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x : X) :
    x ∈ S.favardSubmodule ↔ S.eFavardSeminorm (max ω 0) x < ⊤ := by
  rw [S.mem_favardSubmodule_iff_exists_exp_bound hb]
  let ω' : ℝ := max ω 0
  constructor
  · rintro ⟨C, _, hbound⟩
    refine (?_ : S.eFavardSeminorm ω' x ≤ ENNReal.ofReal C).trans_lt ENNReal.ofReal_lt_top
    rw [S.eFavardSeminorm_le_iff]; intro t ht
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ ht).mpr ?_)
    calc Real.exp (-ω' * t) * ‖S.realOperator t x - x‖
        ≤ Real.exp (-ω' * t) * (C * t * Real.exp (ω' * t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_nonneg _)
      _ = C * t * (Real.exp (-ω' * t) * Real.exp (ω' * t)) := by ring
      _ = C * t := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  · intro hlt
    let c : ℝ≥0 := (S.eFavardSeminorm ω' x).toNNReal
    have hc_eq : (c : ℝ≥0∞) = S.eFavardSeminorm ω' x := ENNReal.coe_toNNReal hlt.ne
    refine ⟨(c : ℝ), c.coe_nonneg, fun t ht ↦ ?_⟩
    have hreal : Real.exp (-ω' * t) * ‖S.realOperator t x - x‖ ≤ (c : ℝ) * t :=
      (div_le_iff₀ ht).mp ((ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp
        (hc_eq ▸ S.ofReal_exp_mul_norm_sub_div_le_eFavardSeminorm ω' x ht))
    calc ‖S.realOperator t x - x‖
        = Real.exp (ω' * t) * (Real.exp (-ω' * t) * ‖S.realOperator t x - x‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (ω' * t) * ((c : ℝ) * t) :=
          mul_le_mul_of_nonneg_left hreal (Real.exp_nonneg _)
      _ = (c : ℝ) * t * Real.exp (ω' * t) := by ring

/-- Under `S.HasGrowthBound ω M`, the defining supremum set of `S.favardSeminorm (max ω 0) x`
is bounded above for every `x ∈ S.favardSubmodule`. -/
theorem bddAbove_favardSeminorm_set {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {x : X} (hx : x ∈ S.favardSubmodule) :
    BddAbove ((fun t : ℝ ↦ Real.exp (-max ω 0 * t) * ‖S.realOperator t x - x‖ / t) '' Ioi 0) := by
  obtain ⟨C, _, hC⟩ := (S.mem_favardSubmodule_iff_exists_exp_bound hb x).mp hx
  refine ⟨C, ?_⟩; rintro _ ⟨t, ht : 0 < t, rfl⟩; dsimp only; rw [div_le_iff₀ ht]
  calc Real.exp (-max ω 0 * t) * ‖S.realOperator t x - x‖
      ≤ Real.exp (-max ω 0 * t) * (C * t * Real.exp (max ω 0 * t)) :=
        mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_nonneg _)
    _ = C * t * (Real.exp (-max ω 0 * t) * Real.exp (max ω 0 * t)) := by ring
    _ = C * t := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- Under `S.HasGrowthBound ω M` and `x ∈ S.favardSubmodule`, `S.eFavardSeminorm (max ω 0) x`
agrees with `ENNReal.ofReal (S.favardSeminorm (max ω 0) x)`. -/
theorem eFavardSeminorm_eq_ofReal_favardSeminorm {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {x : X} (hx : x ∈ S.favardSubmodule) :
    S.eFavardSeminorm (max ω 0) x = ENNReal.ofReal (S.favardSeminorm (max ω 0) x) := by
  have hbdd := S.bddAbove_favardSeminorm_set hb hx
  have hne : ((fun t : ℝ ↦ Real.exp (-max ω 0 * t) * ‖S.realOperator t x - x‖ / t) ''
      Ioi (0 : ℝ)).Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  refine le_antisymm ((S.eFavardSeminorm_le_iff _ _ _).mpr fun t ht ↦
    ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t, ht, rfl⟩)) ?_
  have hlt := (S.mem_favardSubmodule_iff_eFavardSeminorm_lt_top hb x).mp hx
  let c : ℝ≥0 := (S.eFavardSeminorm (max ω 0) x).toNNReal
  have hc_eq : (c : ℝ≥0∞) = S.eFavardSeminorm (max ω 0) x := ENNReal.coe_toNNReal hlt.ne
  rw [← hc_eq, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (csSup_le hne ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp
    (hc_eq ▸ S.ofReal_exp_mul_norm_sub_div_le_eFavardSeminorm (max ω 0) x ht)

/-- Quantitative orbit increment bound by `S.favardSeminorm (max ω 0) x` for all `0 ≤ t` when
`S.HasGrowthBound ω M` and `x ∈ S.favardSubmodule`. -/
theorem norm_realOperator_sub_self_le_favardSeminorm {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {x : X} (hx : x ∈ S.favardSubmodule) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x - x‖ ≤
      S.favardSeminorm (max ω 0) x * t * Real.exp (max ω 0 * t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hle := (div_le_iff₀ ht_pos).mp
    (le_csSup (S.bddAbove_favardSeminorm_set hb hx) ⟨t, ht_pos, rfl⟩)
  calc ‖S.realOperator t x - x‖
      = Real.exp (max ω 0 * t) * (Real.exp (-max ω 0 * t) * ‖S.realOperator t x - x‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (max ω 0 * t) * (S.favardSeminorm (max ω 0) x * t) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    _ = S.favardSeminorm (max ω 0) x * t * Real.exp (max ω 0 * t) := by ring

end NormedSpace

/-! ### 3. Generator bounds and four-way Yosida characterization on Banach spaces -/

section BanachCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Quantitative orbit increment bound on `S.domain`: under `S.HasGrowthBound ω M` and `0 ≤ t`,
`‖S.realOperator t x - x‖ ≤ M * t * max 1 (exp (ω * t)) * ‖A x‖`. -/
theorem norm_realOperator_sub_self_le_of_mem_domain {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : S.domain) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t (x : X) - (x : X)‖ ≤
      M * t * max 1 (Real.exp (ω * t)) *
        ‖S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩‖ := by
  let Ax : X := S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ S.realOperator s Ax) (Icc 0 t) :=
    (S.realOperator_continuousOn_Ici Ax).mono Icc_subset_Ici_self
  have hftc : ∫ s in (0 : ℝ)..t, S.realOperator s Ax = S.realOperator t (x : X) - (x : X) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      ((S.realOperator_continuousOn_Ici (x : X)).mono Icc_subset_Ici_self)
      (fun s hs ↦ (S.realOperator_hasDerivWithinAt_map_generator x hs.1.le).mono
        Ioi_subset_Ici_self)
      (hcont.intervalIntegrable_of_Icc ht) |>.trans (by rw [S.realOperator_zero_apply])
  rw [← hftc]
  have hbound : ∀ s ∈ uIoc (0 : ℝ) t,
      ‖S.realOperator s Ax‖ ≤ M * max 1 (Real.exp (ω * t)) * ‖Ax‖ := fun s hs ↦ by
    rw [uIoc_of_le ht] at hs
    have hexp : Real.exp (ω * s) ≤ max 1 (Real.exp (ω * t)) := by
      rcases le_total ω 0 with hω | hω
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hω hs.1.le)).trans
          (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hω)).trans (le_max_right _ _)
    calc ‖S.realOperator s Ax‖
        ≤ ‖S.realOperator s‖ * ‖Ax‖ := (S.realOperator s).le_opNorm Ax
      _ ≤ (M * Real.exp (ω * s)) * ‖Ax‖ :=
          mul_le_mul_of_nonneg_right (hb.bound s hs.1.le) (norm_nonneg Ax)
      _ ≤ (M * max 1 (Real.exp (ω * t))) * ‖Ax‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (zero_le_one.trans hb.one_le)) (norm_nonneg Ax)
  calc ‖∫ s in (0 : ℝ)..t, S.realOperator s Ax‖
      ≤ (M * max 1 (Real.exp (ω * t)) * ‖Ax‖) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = M * t * max 1 (Real.exp (ω * t)) * ‖Ax‖ := by rw [sub_zero, abs_of_nonneg ht]; ring

/-- For a quasi-bounded semigroup `S.HasGrowthBound 0 M` on a Banach space `X` and `x : S.domain`,
the unshifted Favard seminorm satisfies `S.eFavardSeminorm 0 x ≤ ENNReal.ofReal (M * ‖A x‖)`. -/
theorem eFavardSeminorm_zero_le_of_mem_domain {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (x : S.domain) :
    S.eFavardSeminorm 0 (x : X) ≤
      ENNReal.ofReal (M * ‖S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩‖) := by
  rw [S.eFavardSeminorm_le_iff]; intro t ht; refine ENNReal.ofReal_le_ofReal ?_
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, div_le_iff₀ ht]
  simpa only [zero_mul, Real.exp_zero, max_self, mul_one, mul_right_comm M t] using
    S.norm_realOperator_sub_self_le_of_mem_domain hb x ht.le

/-- Real-valued counterpart of `eFavardSeminorm_zero_le_of_mem_domain`: when `S.HasGrowthBound 0 M`
and `x : S.domain`, `S.favardSeminorm 0 x ≤ M * ‖A x‖`. -/
theorem favardSeminorm_zero_le_of_mem_domain {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (x : S.domain) :
    S.favardSeminorm 0 (x : X) ≤
      M * ‖S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩‖ := by
  have heq := S.eFavardSeminorm_eq_ofReal_favardSeminorm hb (S.domain_le_favardSubmodule x.property)
  rw [max_self] at heq
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (zero_le_one.trans hb.one_le) (norm_nonneg _))).mp
      (heq ▸ S.eFavardSeminorm_zero_le_of_mem_domain hb x)

/-- Laplace-transform estimate on Yosida approximations: if `S.HasGrowthBound ω M` and
`‖S.realOperator t x - x‖ ≤ C * t * exp (max ω 0 * t)` for all `t > 0`, then for every
`lam > max ω 0`, `‖A_lam x‖ ≤ C * lam ^ 2 / (lam - max ω 0) ^ 2`. -/
theorem norm_yosidaApproximation_le_of_exp_bound {S : StronglyContinuousSemigroup X} {ω M C : ℝ}
    (hb : S.HasGrowthBound ω M) {x : X}
    (hx : ∀ t > 0, ‖S.realOperator t x - x‖ ≤ C * t * Real.exp (max ω 0 * t))
    {lam : ℝ} (hlam : max ω 0 < lam) :
    ‖LinearPMap.yosidaApproximation S.generator lam x‖ ≤
      C * lam ^ 2 / (lam - max ω 0) ^ 2 := by
  let ω' : ℝ := max ω 0
  have hb' : S.HasGrowthBound ω' M := hb.mono_omega (le_max_left ω 0)
  have hpos : 0 < lam := (le_max_right ω 0).trans_lt hlam
  have hd : 0 < lam - ω' := sub_pos.mpr hlam
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) = lam⁻¹ := by
    simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      one_div] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hpos
  have hint_const : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) • x) (Ioi 0) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hpos).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi).smul_const x
  have hyos : LinearPMap.yosidaApproximation S.generator lam x =
      lam ^ 2 • ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • (S.realOperator t x - x) := by
    rw [LinearPMap.yosidaApproximation_apply, S.generator_resolvent_eq hb' hlam,
      S.resolvent_apply hb' lam hlam x]
    have hsub : (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S.realOperator t x) - lam⁻¹ • x =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • (S.realOperator t x - x) := by
      rw [← h1, ← integral_smul_const, ← integral_sub
        (S.integrableOn_resolvent_integrand hb' lam hlam x).integrable hint_const.integrable]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (smul_sub _ _ _).symm
    calc lam ^ 2 • (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S.realOperator t x) - lam • x
        = lam ^ 2 • ((∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S.realOperator t x) -
            lam⁻¹ • x) := by rw [smul_sub, smul_smul, show lam ^ 2 * lam⁻¹ = lam by field_simp]
      _ = lam ^ 2 • ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • (S.realOperator t x - x) := by
          rw [hsub]
  rw [hyos, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hpos 2)]
  have hmaj_int : IntegrableOn (fun t : ℝ ↦ C * (t * Real.exp (-((lam - ω') * t)))) (Ioi 0) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hd).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi).const_mul C
  have hnorm_int : ‖∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • (S.realOperator t x - x)‖ ≤
      C / (lam - ω') ^ 2 := by
    calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • (S.realOperator t x - x)‖
        ≤ ∫ t in Ioi (0 : ℝ), C * (t * Real.exp (-((lam - ω') * t))) := by
          refine norm_integral_le_of_norm_le hmaj_int.integrable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-(lam * t)) * ‖S.realOperator t x - x‖
              ≤ Real.exp (-(lam * t)) * (C * t * Real.exp (ω' * t)) :=
                mul_le_mul_of_nonneg_left (hx t ht) (Real.exp_nonneg _)
            _ = C * (t * Real.exp (-((lam - ω') * t))) := by
                have hexp : -((lam - ω') * t) = -(lam * t) + ω' * t := by ring
                rw [hexp, Real.exp_add]; ring
      _ = C * ∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-((lam - ω') * t)) := by
          rw [integral_const_mul]; simp_rw [pow_one]
      _ = C / (lam - ω') ^ 2 := by
          rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hd, Nat.factorial_one, Nat.cast_one,
            mul_one_div]
  calc lam ^ 2 * ‖∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • (S.realOperator t x - x)‖
      ≤ lam ^ 2 * (C / (lam - ω') ^ 2) := mul_le_mul_of_nonneg_left hnorm_int (sq_nonneg lam)
    _ = C * lam ^ 2 / (lam - ω') ^ 2 := by ring

/-- **Sequential Yosida boundedness implies Favard membership**: if `lam n → +∞` and
`‖A_{lam n} x‖ ≤ K` for all `n`, then `x ∈ S.favardSubmodule`. -/
theorem mem_favardSubmodule_of_tendsto_yosidaApproximation_le {S : StronglyContinuousSemigroup X}
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {x : X} {lam : ℕ → ℝ} {K : ℝ}
    (hlam : Tendsto lam atTop atTop) (hK : 0 ≤ K)
    (hbound : ∀ n, ‖LinearPMap.yosidaApproximation S.generator (lam n) x‖ ≤ K) :
    x ∈ S.favardSubmodule := by
  let ω' : ℝ := max ω 0
  let L : ℝ := M * Real.exp (2 * ω') * K
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)) hK
  refine ⟨1, zero_lt_one, L, hL, fun t ht ↦ ?_⟩
  let tn : ℝ≥0 := ⟨t, ht.1.le⟩
  have hconv : Tendsto (fun n ↦ NormedSpace.exp (t •
      LinearPMap.yosidaApproximation S.generator (lam n)) x - x)
      atTop (𝓝 (S.realOperator t x - x)) := by
    have h1 := (S.tendsto_exp_yosidaApproximation_generator tn x).comp hlam
    rw [DFunLike.congr_fun (S.realOperator_coe tn).symm x] at h1
    exact h1.sub_const x
  refine le_of_tendsto hconv.norm ?_
  filter_upwards [hlam.eventually_ge_atTop (2 * ω' + 1)] with n hn
  let An : X →L[ℝ] X := LinearPMap.yosidaApproximation S.generator (lam n)
  rw [ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral An t x]
  have hint_le : ∀ u ∈ uIoc (0 : ℝ) t, ‖NormedSpace.exp (u • An) (An x)‖ ≤ L := fun u hu ↦ by
    rw [uIoc_of_le ht.1.le] at hu
    have hexp_u : ‖NormedSpace.exp (u • An)‖ ≤ M * Real.exp (2 * ω') :=
      (norm_exp_smul_yosidaApproximation_generator_le_of_ge hb hn hu.1.le).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp only [ω']; nlinarith [le_max_right ω 0, hu.2, ht.2]))
          (zero_le_one.trans hb.one_le))
    exact ((NormedSpace.exp (u • An)).le_opNorm _).trans
      (mul_le_mul hexp_u (hbound n) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)))
  calc ‖∫ u in (0 : ℝ)..t, NormedSpace.exp (u • An) (An x)‖
      ≤ L * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hint_le
    _ = L * t := by rw [sub_zero, abs_of_nonneg ht.1.le]

/-- **Four-way characterization of `S.favardSubmodule`** on a Banach space `X` under
`S.HasGrowthBound ω M`: (1) local Lipschitz orbit near `0⁺`, (2) global `max ω 0`-exponential
Lipschitz bound on `(0, ∞)`, (3) uniform Yosida bound on `(max ω 0 + 1, ∞)`, and (4) sequential
Yosida bound along some `lam n → +∞`. -/
theorem mem_favardSubmodule_tfae {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) :
    List.TFAE
      [x ∈ S.favardSubmodule,
       ∃ C ≥ 0, ∀ t > 0, ‖S.realOperator t x - x‖ ≤ C * t * Real.exp (max ω 0 * t),
       ∃ K ≥ 0, ∀ lam : ℝ, max ω 0 + 1 < lam →
         ‖LinearPMap.yosidaApproximation S.generator lam x‖ ≤ K,
       ∃ (lam : ℕ → ℝ) (K : ℝ), Tendsto lam atTop atTop ∧ 0 ≤ K ∧
         ∀ n, ‖LinearPMap.yosidaApproximation S.generator (lam n) x‖ ≤ K] := by
  tfae_have 1 ↔ 2 := S.mem_favardSubmodule_iff_exists_exp_bound hb x
  tfae_have 2 → 3 := by
    rintro ⟨C, hC, hbound⟩
    let ω' : ℝ := max ω 0
    have hω'0 : 0 ≤ ω' := le_max_right ω 0
    refine ⟨C * (1 + ω') ^ 2, mul_nonneg hC (sq_nonneg _), fun lam hlam ↦ ?_⟩
    have hlt : ω' < lam := by dsimp only [ω'] at *; linarith
    have hd : 1 < lam - ω' := by dsimp only [ω'] at *; linarith
    have hquot : lam / (lam - ω') ≤ 1 + ω' := by
      rw [div_le_iff₀ (zero_lt_one.trans hd)]; nlinarith
    calc ‖LinearPMap.yosidaApproximation S.generator lam x‖
        ≤ C * lam ^ 2 / (lam - ω') ^ 2 :=
          S.norm_yosidaApproximation_le_of_exp_bound hb hbound hlt
      _ = C * (lam / (lam - ω')) ^ 2 := by rw [div_pow, mul_div_assoc]
      _ ≤ C * (1 + ω') ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (hω'0.trans hlt.le) (zero_lt_one.trans hd).le) hquot 2) hC
  tfae_have 3 → 4 := fun ⟨K, hK, hbound⟩ ↦
    ⟨fun n : ℕ ↦ max ω 0 + 2 + (n : ℝ), K,
      tendsto_atTop_add_const_left _ (max ω 0 + 2) tendsto_natCast_atTop_atTop, hK,
      fun n ↦ hbound _ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  tfae_have 4 → 1 := fun ⟨_, _, hlam, hK, hbound⟩ ↦
    S.mem_favardSubmodule_of_tendsto_yosidaApproximation_le hb hlam hK hbound
  tfae_finish

/-- Resolvent / Yosida characterization of `S.favardSubmodule` via uniform boundedness of
`‖A_lam x‖` on `(max ω 0 + 1, ∞)`. -/
theorem mem_favardSubmodule_iff_exists_yosidaApproximation_le {S : StronglyContinuousSemigroup X}
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x : X) :
    x ∈ S.favardSubmodule ↔
      ∃ K ≥ 0, ∀ lam : ℝ, max ω 0 + 1 < lam →
        ‖LinearPMap.yosidaApproximation S.generator lam x‖ ≤ K :=
  (S.mem_favardSubmodule_tfae hb x).out 1 3

/-- Sequential Yosida characterization of `S.favardSubmodule` via boundedness along a sequence
`lam n → +∞`. -/
theorem mem_favardSubmodule_iff_exists_seq_yosidaApproximation_le
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x : X) :
    x ∈ S.favardSubmodule ↔
      ∃ (lam : ℕ → ℝ) (K : ℝ), Tendsto lam atTop atTop ∧ 0 ≤ K ∧
        ∀ n, ‖LinearPMap.yosidaApproximation S.generator (lam n) x‖ ≤ K :=
  (S.mem_favardSubmodule_tfae hb x).out 1 4

end BanachCharacterization

/-! ### 4. Weak Yosida cluster criterion and reflexive saturation `F₁(S) = D(A)` -/

section ReflexiveSaturation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Weak Yosida cluster criterion**: on a Banach space `X`, if `lam n → +∞` and `A_{lam n} x`
converges weakly to `y : X`, then `x ∈ S.domain` and `S.generator x = y`. -/
theorem mem_domain_and_generator_eq_of_weak_tendsto_yosidaApproximation
    (S : StronglyContinuousSemigroup X) {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {x y : X}
    (hw : ∀ f : StrongDual ℝ X,
      Tendsto (fun n ↦ f (LinearPMap.yosidaApproximation S.generator (lam n) x))
        atTop (𝓝 (f y))) :
    ∃ hx : x ∈ S.domain,
      S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩ = y := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let u : ℕ → X := fun n ↦ lam n • LinearPMap.resolvent S.generator (lam n) x
  have hu_tendsto : Tendsto u atTop (𝓝 x) := by
    refine ((tendsto_smul_resolventFun_apply S hb x).comp hlam).congr' ?_
    filter_upwards [hlam.eventually_gt_atTop ω] with n hn
    dsimp only [Function.comp_apply, u]
    rw [S.resolventFun_of_lt hb hn, S.generator_resolvent_eq hb hn]
  have hmem : ∀ᶠ n in atTop,
      (u n, LinearPMap.yosidaApproximation S.generator (lam n) x) ∈
        (S.generator.graph : Set (X × X)) := by
    filter_upwards [hlam.eventually_gt_atTop ω] with n hn
    have hres : lam n ∈ LinearPMap.resolventSet S.generator :=
      S.mem_resolventSet_generator hb hn
    let rn : S.generator.domain :=
      ⟨LinearPMap.resolvent S.generator (lam n) x, LinearPMap.resolvent_mem_domain hres x⟩
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    refine ⟨lam n • rn, rfl, ?_⟩
    rw [LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent hres x]
    exact S.generator.map_smul (lam n) rn
  have hxy_mem : (x, y) ∈ (S.generator.graph : Set (X × X)) := by
    by_contra hnot
    obtain ⟨Φ, α, hΦG, hαxy⟩ :=
      geometric_hahn_banach_closed_point S.generator.graph.convex S.isClosed_generator hnot
    let f₁ : StrongDual ℝ X := Φ.comp (ContinuousLinearMap.inl ℝ X X)
    let f₂ : StrongDual ℝ X := Φ.comp (ContinuousLinearMap.inr ℝ X X)
    have hΦ_decomp : ∀ p : X × X, Φ p = f₁ p.1 + f₂ p.2 := fun p ↦ by
      change Φ (p.1, p.2) = Φ (p.1, 0) + Φ (0, p.2)
      rw [← Φ.map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hΦ_tendsto : Tendsto
        (fun n ↦ Φ (u n, LinearPMap.yosidaApproximation S.generator (lam n) x))
        atTop (𝓝 (Φ (x, y))) := by
      simp_rw [hΦ_decomp]
      exact ((f₁.continuous.tendsto x).comp hu_tendsto).add (hw f₂)
    have hlt : ∀ᶠ n in atTop,
        Φ (u n, LinearPMap.yosidaApproximation S.generator (lam n) x) < α :=
      hmem.mono fun n hn ↦ hΦG _ hn
    exact not_lt_of_ge (le_of_tendsto hΦ_tendsto (hlt.mono fun _ h ↦ h.le)) hαxy
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hxy_mem
  obtain ⟨z, hz1, hz2⟩ := hxy_mem
  dsimp only at hz1 hz2
  have hx : x ∈ S.domain := by rw [← S.generator_domain, ← hz1]; exact z.property
  exact ⟨hx, hz2 ▸ congrArg S.generator (Subtype.ext hz1.symm)⟩

omit [CompleteSpace X] in
/-- **Reflexive saturation theorem (`F₁(S) = D(A)`)**: if `inclusionInDoubleDual ℝ X` is
surjective, then `S.favardSubmodule = S.domain` for every `C₀`-semigroup `S` on `X`. -/
theorem favardSubmodule_eq_domain_of_reflexive (S : StronglyContinuousSemigroup X)
    (hrefl : Surjective (inclusionInDoubleDual ℝ X)) :
    S.favardSubmodule = S.domain := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  refine le_antisymm ?_ S.domain_le_favardSubmodule
  intro x hx
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨μ, K, hμ, _, hK⟩ :=
    (S.mem_favardSubmodule_iff_exists_seq_yosidaApproximation_le hb x).mp hx
  let v : ℕ → X := fun k ↦ LinearPMap.yosidaApproximation S.generator (μ k) x
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 K)
  obtain ⟨_, ⟨y, _, rfl⟩, φ, hφ, hlim⟩ :=
    hseq (x := fun k ↦ toWeakSpace ℝ X (v k)) fun k ↦ mem_image_of_mem _
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hK k)
  exact (S.mem_domain_and_generator_eq_of_weak_tendsto_yosidaApproximation
    (hμ.comp hφ.tendsto_atTop) fun f ↦
      (WeakBilin.eval_continuous (topDualPairing ℝ X).flip f).tendsto _ |>.comp hlim).1

end ReflexiveSaturation

/-! ### 5. Operator-norm difference-quotient and small-jump rigidity -/

section NormRigidity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `liminf_{t → 0⁺} t⁻¹ ‖S.realOperator t - id‖ = 0`, then `S.generator` vanishes identically on
`S.domain`, without requiring completeness of `X`. -/
theorem generator_apply_eq_zero_of_forall_pos_exists_norm_sub_id_le
    (S : StronglyContinuousSemigroup X)
    (hsmall : ∀ ε > 0, ∀ η > 0, ∃ t ∈ Ioo 0 η,
      ‖S.realOperator t - ContinuousLinearMap.id ℝ X‖ ≤ ε * t)
    (x : S.domain) :
    S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩ = 0 := by
  let Ax : X := S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩
  by_contra hne
  have hpos : 0 < ‖Ax‖ := norm_pos_iff.mpr hne
  let ε : ℝ := ‖Ax‖ / (2 * (‖(x : X)‖ + 1))
  obtain ⟨η, hη, hquot⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (S.generator_tendsto x) (‖Ax‖ / 2) (half_pos hpos)
  obtain ⟨t, ht, hnorm_t⟩ := hsmall ε (div_pos hpos (by positivity)) η hη
  have hclose : ‖(1 / t) • (S.realOperator t (x : X) - (x : X)) - Ax‖ < ‖Ax‖ / 2 := by
    simpa only [dist_eq_norm, Ax] using
      hquot ht.1 (by rw [Real.dist_0_eq_abs, abs_of_pos ht.1]; exact ht.2)
  have hstep : ‖(1 / t) • (S.realOperator t (x : X) - (x : X))‖ ≤ ε * ‖(x : X)‖ := by
    rw [norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos ht.1, inv_mul_le_iff₀ ht.1]
    calc ‖S.realOperator t (x : X) - (x : X)‖
        ≤ ‖S.realOperator t - ContinuousLinearMap.id ℝ X‖ * ‖(x : X)‖ :=
          (S.realOperator t - ContinuousLinearMap.id ℝ X).le_opNorm _
      _ ≤ (ε * t) * ‖(x : X)‖ := mul_le_mul_of_nonneg_right hnorm_t (norm_nonneg _)
      _ = t * (ε * ‖(x : X)‖) := by ring
  have hεx : ε * ‖(x : X)‖ < ‖Ax‖ / 2 := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [norm_nonneg (x : X)]
  have htri := norm_le_insert' Ax ((1 / t) • (S.realOperator t (x : X) - (x : X)))
  rw [norm_sub_rev] at hclose
  linarith

variable [CompleteSpace X]

/-- **Zero-limit operator-norm difference-quotient rigidity** (`liminf` form): if every `(0, η)`
contains `t` with `‖S.realOperator t - id‖ ≤ ε * t`, then `S = StronglyContinuousSemigroup.id X`. -/
theorem eq_id_of_forall_pos_exists_norm_realOperator_sub_id_lt
    (S : StronglyContinuousSemigroup X)
    (hsmall : ∀ ε > 0, ∀ η > 0, ∃ t ∈ Ioo 0 η,
      ‖S.realOperator t - ContinuousLinearMap.id ℝ X‖ ≤ ε * t) :
    S = StronglyContinuousSemigroup.id X := by
  ext t y
  rw [id_apply_apply, ← S.realOperator_coe]
  exact sub_eq_zero.mp ((S.generator_integral_orbit y (t : ℝ)).symm.trans
    (S.generator_apply_eq_zero_of_forall_pos_exists_norm_sub_id_le hsmall
      ⟨_, S.integral_orbit_mem_domain y (t : ℝ)⟩))

/-- Full domain and zero generator conclusion under `liminf_{t → 0⁺} t⁻¹ ‖S(t) - id‖ = 0`. -/
theorem domain_eq_top_and_generator_eq_zero_of_norm_sub_id_le
    (S : StronglyContinuousSemigroup X)
    (hsmall : ∀ ε > 0, ∀ η > 0, ∃ t ∈ Ioo 0 η,
      ‖S.realOperator t - ContinuousLinearMap.id ℝ X‖ ≤ ε * t) :
    S.domain = ⊤ ∧ S.generator = 0 := by
  rw [S.eq_id_of_forall_pos_exists_norm_realOperator_sub_id_lt hsmall]
  exact ⟨id_domain_eq_top, id_generator_eq_zero⟩

/-- **Zero-limit operator-norm difference-quotient rigidity** (`Tendsto` form): if
`t⁻¹ * ‖S.realOperator t - id‖ → 0` as `t → 0⁺`, then `S = StronglyContinuousSemigroup.id X`. -/
theorem eq_id_of_tendsto_inv_mul_norm_sub_id_zero (S : StronglyContinuousSemigroup X)
    (htend : Tendsto (fun t : ℝ ↦ t⁻¹ * ‖S.realOperator t - ContinuousLinearMap.id ℝ X‖)
      (𝓝[>] 0) (𝓝 0)) :
    S = StronglyContinuousSemigroup.id X := by
  refine S.eq_id_of_forall_pos_exists_norm_realOperator_sub_id_lt fun ε hε η hη ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
  let t : ℝ := min η δ / 2
  have ht_pos : 0 < t := half_pos (lt_min hη hδ)
  have ht_δ : dist t 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact (half_lt_self (lt_min hη hδ)).trans_le (min_le_right η δ)
  have hlt := hclose ht_pos ht_δ
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (norm_nonneg _)),
    inv_mul_lt_iff₀ ht_pos, mul_comm] at hlt
  exact ⟨t, ⟨ht_pos, (half_lt_self (lt_min hη hδ)).trans_le (min_le_left η δ)⟩, hlt.le⟩

/-- **Small-jump bounded-generator rigidity** (domain form): if `‖S t - id‖ ≤ θ < 1` on `[0, δ]`
(`δ > 0`), then `S.domain = ⊤` (via the pointwise orbit average `B_δ`). -/
theorem domain_eq_top_of_norm_sub_id_le (S : StronglyContinuousSemigroup X)
    {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1)
    (hbound : ∀ t : ℝ≥0, (t : ℝ) ≤ δ → ‖S t - ContinuousLinearMap.id ℝ X‖ ≤ θ) :
    S.domain = ⊤ := by
  let θ' : ℝ := max θ 0
  have hθ'_nn : 0 ≤ θ' := le_max_right θ 0
  have hθ'_lt : θ' < 1 := max_lt hθ zero_lt_one
  have hsub_le : ∀ s ∈ Icc (0 : ℝ) δ, ‖S.realOperator s - 1‖ ≤ θ' := fun s hs ↦ by
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    rw [S.realOperator_def, ContinuousLinearMap.one_def]
    exact (hbound s.toNNReal (hs_coe.trans_le hs.2)).trans (le_max_left θ 0)
  let L : X →ₗ[ℝ] X :=
    { toFun := fun x ↦ δ⁻¹ • ∫ s in (0 : ℝ)..δ, S.realOperator s x
      map_add' := fun x y ↦ by
        simp_rw [(S.realOperator _).map_add]
        rw [intervalIntegral.integral_add
          ((S.continuous_realOperator_apply x).intervalIntegrable 0 δ)
          ((S.continuous_realOperator_apply y).intervalIntegrable 0 δ), smul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, (S.realOperator _).map_smul,
          intervalIntegral.integral_smul, smul_comm δ⁻¹ c] }
  have hL_sub : ∀ x : X, ‖L x - x‖ ≤ θ' * ‖x‖ := fun x ↦ by
    have hx_eq : L x - x = δ⁻¹ • ∫ s in (0 : ℝ)..δ, (S.realOperator s x - x) := by
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [intervalIntegral.integral_sub
        ((S.continuous_realOperator_apply x).intervalIntegrable 0 δ)
        (continuous_const.intervalIntegrable 0 δ),
        intervalIntegral.integral_const, smul_sub, smul_smul, sub_zero,
        inv_mul_cancel₀ hδ.ne', one_smul]
    rw [hx_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
    have hint_le : ‖∫ s in (0 : ℝ)..δ, (S.realOperator s x - x)‖ ≤ (θ' * ‖x‖) * |δ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le hδ.le] at hs
      have h1 : S.realOperator s x - x = (S.realOperator s - 1) x := by simp
      rw [h1]
      exact ((S.realOperator s - 1).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hsub_le s ⟨hs.1.le, hs.2⟩) (norm_nonneg x))
    calc δ⁻¹ * ‖∫ s in (0 : ℝ)..δ, (S.realOperator s x - x)‖
        ≤ δ⁻¹ * ((θ' * ‖x‖) * |δ - 0|) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hδ.le)
      _ = θ' * ‖x‖ := by rw [sub_zero, abs_of_pos hδ]; field_simp
  let B : X →L[ℝ] X := L.mkContinuous (θ' + 1) fun x ↦ by
    linarith [norm_le_insert' (L x) x, hL_sub x]
  have h1subB : ‖(1 : X →L[ℝ] X) - B‖ ≤ θ' := by
    refine ContinuousLinearMap.opNorm_le_bound _ hθ'_nn fun x ↦ ?_
    change ‖x - L x‖ ≤ θ' * ‖x‖; rw [norm_sub_rev]; exact hL_sub x
  have hunit : IsUnit B := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (h1subB.trans_lt hθ'_lt)
  apply top_unique; intro y _
  obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2 y
  rw [← hx]; change δ⁻¹ • (∫ s in (0 : ℝ)..δ, S.realOperator s x) ∈ S.domain
  rw [intervalIntegral.integral_of_le hδ.le]
  exact S.domain.smul_mem δ⁻¹ (S.integral_orbit_mem_domain x δ)

/-- **Small-jump bounded-generator rigidity** (norm-continuity form): if `‖S t - id‖ ≤ θ < 1` on
`[0, δ]` (`δ > 0`), then `t ↦ S t` is continuous in operator norm on `ℝ≥0`. -/
theorem continuous_of_norm_sub_id_le (S : StronglyContinuousSemigroup X)
    {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1)
    (hbound : ∀ t : ℝ≥0, (t : ℝ) ≤ δ → ‖S t - ContinuousLinearMap.id ℝ X‖ ≤ θ) :
    Continuous (fun t : ℝ≥0 ↦ S t) :=
  S.continuous_iff_domain_eq_top.mpr (S.domain_eq_top_of_norm_sub_id_le hδ hθ hbound)

/-- Contrapositive small-jump lower bound: if `S` is not norm-continuous, then for all `δ > 0` and
`θ < 1`, some `t : ℝ≥0` with `(t : ℝ) ≤ δ` satisfies `θ < ‖S t - id‖`. -/
theorem exists_le_and_lt_norm_sub_id_of_not_continuous (S : StronglyContinuousSemigroup X)
    (hnot : ¬ Continuous (fun t : ℝ≥0 ↦ S t)) {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1) :
    ∃ t : ℝ≥0, (t : ℝ) ≤ δ ∧ θ < ‖S t - ContinuousLinearMap.id ℝ X‖ := by
  by_contra hall; push Not at hall
  exact hnot (S.continuous_of_norm_sub_id_le hδ hθ hall)

end NormRigidity

end StronglyContinuousSemigroup

/-- Reflexive saturation specialization for `ContractionSemigroup`. -/
theorem ContractionSemigroup.favardSubmodule_eq_domain_of_reflexive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : ContractionSemigroup X)
    (hrefl : Surjective (inclusionInDoubleDual ℝ X)) :
    S.toStronglyContinuousSemigroup.favardSubmodule =
      S.toStronglyContinuousSemigroup.domain :=
  S.toStronglyContinuousSemigroup.favardSubmodule_eq_domain_of_reflexive hrefl

/-! ### 6. Domain-authentic nontrivial separation witnesses on `ℓ²(ℕ)` -/

section Witnesses

/-- Domain-authentic separation witness on `lp (fun _ : ℕ ↦ ℝ) 2`: for diagonal multiplication
`m n = n + 1`, `favardSubmodule = domain`, `lp.single 2 0 1 ∈ favardSubmodule`, the harmonic vector
`x_n = (n + 1)⁻¹ ∉ favardSubmodule`, and `sup_{t ∈ [0, δ]} ‖S t - id‖ ≥ 1` for all `δ > 0`. -/
theorem exists_mem_and_exists_notMem_favardSubmodule_lp_two :
    let hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    let S := (ContractionSemigroup.ofLpMultiplication hp
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup
    S.favardSubmodule = S.domain ∧
    (∃ x : lp (fun _ : ℕ ↦ ℝ) 2, x ≠ 0 ∧ x ∈ S.favardSubmodule) ∧
    (∃ x : lp (fun _ : ℕ ↦ ℝ) 2, x ∉ S.favardSubmodule) ∧
    (∀ δ > 0, ∀ θ < 1, ∃ t : ℝ≥0, (t : ℝ) ≤ δ ∧
      θ < ‖S t - ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)‖) := by
  have hp_fact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp_ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let C := ContractionSemigroup.ofLpMultiplication hp_ne (fun n : ℕ ↦ (n : ℝ≥0) + 1)
  let S := C.toStronglyContinuousSemigroup
  have hrefl : Surjective (inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    lp.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) hp_ne
  have hfav_eq : S.favardSubmodule = S.domain := S.favardSubmodule_eq_domain_of_reflexive hrefl
  refine ⟨hfav_eq, ?_, ?_, ?_⟩
  · let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      have h1 : (e₀ : ℕ → ℝ) 0 = 0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (v : ℕ → ℝ) 0) h0
      simp [e₀] at h1
    have he₀_dom : e₀ ∈ S.domain := by
      rw [show S.domain = C.toStronglyContinuousSemigroup.domain from rfl,
        ContractionSemigroup.ofLpMultiplication_mem_domain_iff]
      have hsingle : (fun i : ℕ ↦ (((i : ℝ≥0) + 1 : ℝ≥0) : ℝ) * e₀ i) =
          ⇑(lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) := by
        funext i; rcases eq_or_ne i 0 with rfl | hi
        · simp [e₀]
        · simp [e₀, lp.single_apply, hi]
      rw [hsingle]; exact lp.memℓp _
    exact ⟨e₀, he₀_ne, hfav_eq ▸ he₀_dom⟩
  · have hmem : Memℓp (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
        Nat.succ_injective).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofNat, Real.rpow_two,
        Real.norm_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1)), div_pow, one_pow]
      push_cast; rfl
    let x : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), hmem⟩
    refine ⟨x, ?_⟩
    rw [hfav_eq, show S.domain = C.toStronglyContinuousSemigroup.domain from rfl,
      ContractionSemigroup.ofLpMultiplication_mem_domain_iff]
    intro hdom
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hdom
    have hconst : (fun i : ℕ ↦ ‖(((i : ℝ≥0) + 1 : ℝ≥0) : ℝ) * x i‖ ^ (2 : ℝ≥0∞).toReal) =
        fun _ : ℕ ↦ (1 : ℝ) := by
      funext i
      have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
      have hprod : (((i : ℝ≥0) + 1 : ℝ≥0) : ℝ) * x i = 1 := by
        change ((i : ℝ) + 1) * (1 / ((i : ℝ) + 1)) = 1; field_simp [hi]
      rw [hprod, norm_one, Real.one_rpow]
    rw [hconst] at hdom
    exact absurd hdom.tendsto_atTop_zero (by simp)
  · intro δ hδ θ hθ
    have hnot_cont : ¬ Continuous (fun t : ℝ≥0 ↦ S t) := fun hcont ↦
      ContractionSemigroup.ofLpMultiplication_nat_not_continuousAt_zero hp_ne hcont.continuousAt
    exact S.exists_le_and_lt_norm_sub_id_of_not_continuous hnot_cont hδ hθ

end Witnesses

end TauCeti.Semigroups
end
end
