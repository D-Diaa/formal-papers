/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.BihariOsgood

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-Dimensional Filippov Differential Inclusions, $\delta$-Approximations,
  and One-Sided Stability

This module develops Filippov differential-inclusion existence, $\delta$-approximation
convergence, and one-sided Grönwall stability on real normed spaces and in dimension one:

1. **1D Filippov interval (`ODE.filippovInterval`)**: the closed unordered interval `[min a b,
   max a b]` (`Set.uIcc a b`) representing the convex hull of left/right limits at a scalar
   switching point, with membership, symmetry, convexity, compactness, and `convexHull` API.
2. **$\delta$-approximate solutions (`ODE.IsDeltaNonautDiffInclusionSolOn`)**:
   finite-horizon Bochner-integral absolutely continuous trajectories whose velocity lies in the
   graphical $\delta$-enlargement of $F(t, \gamma(t))$ almost everywhere, with monotonicity in
   $\delta$, subinterval restriction, field enlargement, and $\delta = 0$ equivalence.
3. **$\delta$-approximation convergence (`ODE.isNonautDiffInclusionSolOn_of_tendsto_deltaSol`)**:
   uniform limits of $\delta_k$-solutions with $\delta_k \to 0$ solve the exact differential
   inclusion when $F$ is uniformly bounded with nonempty closed convex values and jointly upper
   semicontinuous along the limit curve almost everywhere.
4. **General Filippov existence (`ODE.exists_isNonautDiffInclusionSolOn_filippov`,
   `ODE.exists_isNonautDiffInclusionSolFrom_filippov`)**: finite-horizon and global forward
   existence via Euler polygonal selections, Arzelà–Ascoli compactness, convex slope averaging,
   and unit-step gluing.
5. **1D one-sided Filippov stability and uniqueness (`ODE.sq_sub_le_of_oneSided_filippov`,
   `ODE.sq_sub_le_of_oneSided_invTime_filippov`)**: exponential and inverse-time polynomial
   quadratic difference bounds for one-sided integrable rates, together with uniqueness
   corollaries for Filippov inclusions.
6. **Non-vacuity and sharpness witnesses**: sliding-mode uniqueness for the discontinuous negative
   signum inclusion, non-uniqueness for the repulsive `setValuedSgn` inclusion violating one-sided
   dissipativity, strict $\delta$-solution vs exact-solution separation, and inverse-time equality
   saturation.

## Main declarations

- `ODE.filippovInterval`, `ODE.filippovInterval_def`, `ODE.mem_filippovInterval_iff`,
  `ODE.filippovInterval_of_le`, `ODE.filippovInterval_of_ge`, `ODE.filippovInterval_comm`,
  `ODE.filippovInterval_self`, `ODE.convex_filippovInterval`, `ODE.isCompact_filippovInterval`,
  `ODE.nonempty_filippovInterval`, `ODE.convexHull_pair_eq_filippovInterval`.
- `ODE.IsDeltaNonautDiffInclusionSolOn`, `ODE.isDeltaNonautDiffInclusionSolOn_def`,
  `ODE.isDeltaNonautDiffInclusionSolOn_iff`,
  `ODE.IsDeltaNonautDiffInclusionSolOn.isAbsolutelyContinuousOn`,
  `ODE.IsDeltaNonautDiffInclusionSolOn.mono_delta`,
  `ODE.IsDeltaNonautDiffInclusionSolOn.of_isNonautDiffInclusionSolOn`,
  `ODE.IsDeltaNonautDiffInclusionSolOn.mono_Icc`,
  `ODE.IsDeltaNonautDiffInclusionSolOn.mono_field`,
  `ODE.isDeltaNonautDiffInclusionSolOn_zero_iff`.
- `ODE.isNonautDiffInclusionSolOn_of_tendsto_deltaSol`.
- `ODE.exists_isNonautDiffInclusionSolOn_filippov`,
  `ODE.exists_isNonautDiffInclusionSolFrom_filippov`.
- `ODE.sq_sub_le_of_oneSided_filippov`, `ODE.eqOn_of_oneSided_filippov`,
  `ODE.sq_sub_le_of_oneSided_invTime_filippov`, `ODE.eqOn_of_oneSided_invTime_filippov`,
  `ODE.sq_sub_le_of_isNonautDiffInclusionSolOn_oneSided`,
  `ODE.eqOn_of_isNonautDiffInclusionSolOn_oneSided`,
  `ODE.eqOn_of_isNonautDiffInclusionSolFrom_oneSided`.
- `ODE.exists_isDeltaNonautDiffInclusionSolOn_and_not`,
  `ODE.exists_unique_isNonautDiffInclusionSolFrom_sliding1D`,
  `ODE.sq_sub_le_of_oneSided_invTime_filippov_witness`,
  `ODE.exists_nonunique_isNonautDiffInclusionSolFrom_setValuedSgn`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped BoundedContinuousFunction NNReal Pointwise Topology

namespace ODE

/-! ## 1. One-Dimensional Filippov Interval -/

section FilippovInterval

/-- The closed 1D Filippov interval between `a` and `b`, defined as `Set.uIcc a b` (the closed
interval `[min a b, max a b]`). -/
def filippovInterval (a b : ℝ) : Set ℝ := Set.uIcc a b

/-- Definitional unfolding of `ODE.filippovInterval`. -/
theorem filippovInterval_def (a b : ℝ) : filippovInterval a b = Set.uIcc a b := rfl

/-- Membership characterization for `ODE.filippovInterval`. -/
@[simp, grind =]
theorem mem_filippovInterval_iff {a b x : ℝ} :
    x ∈ filippovInterval a b ↔ min a b ≤ x ∧ x ≤ max a b := Iff.rfl

/-- When `a ≤ b`, `ODE.filippovInterval a b` equals `Set.Icc a b`. -/
theorem filippovInterval_of_le {a b : ℝ} (h : a ≤ b) :
    filippovInterval a b = Set.Icc a b := Set.uIcc_of_le h

/-- When `b ≤ a`, `ODE.filippovInterval a b` equals `Set.Icc b a`. -/
theorem filippovInterval_of_ge {a b : ℝ} (h : b ≤ a) :
    filippovInterval a b = Set.Icc b a := Set.uIcc_of_ge h

/-- Symmetry of `ODE.filippovInterval` in its endpoints. -/
theorem filippovInterval_comm (a b : ℝ) :
    filippovInterval a b = filippovInterval b a := Set.uIcc_comm a b

/-- Degenerate `ODE.filippovInterval a a` reduces to `{a}`. -/
@[simp, grind =]
theorem filippovInterval_self (a : ℝ) : filippovInterval a a = {a} := by
  simp [filippovInterval_def]

/-- The left endpoint belongs to `ODE.filippovInterval a b`. -/
theorem left_mem_filippovInterval (a b : ℝ) : a ∈ filippovInterval a b := Set.left_mem_uIcc

/-- The right endpoint belongs to `ODE.filippovInterval a b`. -/
theorem right_mem_filippovInterval (a b : ℝ) : b ∈ filippovInterval a b := Set.right_mem_uIcc

/-- Every `ODE.filippovInterval a b` is convex. -/
theorem convex_filippovInterval (a b : ℝ) : Convex ℝ (filippovInterval a b) := convex_Icc _ _

/-- Every `ODE.filippovInterval a b` is compact. -/
theorem isCompact_filippovInterval (a b : ℝ) : IsCompact (filippovInterval a b) := isCompact_uIcc

/-- Every `ODE.filippovInterval a b` is nonempty. -/
theorem nonempty_filippovInterval (a b : ℝ) : (filippovInterval a b).Nonempty := Set.nonempty_uIcc

/-- The real closed segment `[a -[ℝ] b]` equals `ODE.filippovInterval a b`. -/
theorem segment_eq_filippovInterval (a b : ℝ) :
    segment ℝ a b = filippovInterval a b := segment_eq_uIcc a b

/-- The convex hull of `{a, b}` in `ℝ` equals `ODE.filippovInterval a b`. -/
theorem convexHull_pair_eq_filippovInterval (a b : ℝ) :
    convexHull ℝ ({a, b} : Set ℝ) = filippovInterval a b := by
  rw [convexHull_pair, segment_eq_filippovInterval]

end FilippovInterval

/-! ## 2. $\delta$-Approximate Differential Inclusion Solutions -/

section DeltaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite-horizon `δ`-approximate solution of $\dot{\gamma}(t) \in F(t, \gamma(t))$ on
`[a, b]`: `γ` is Bochner-integral absolutely continuous on `[a, b]` with velocity `v` satisfying
`∃ y ∈ Metric.closedBall (γ t) δ, ∃ w ∈ F t y, ‖v t - w‖ ≤ δ` almost everywhere on
`Set.Icc a b`. -/
def IsDeltaNonautDiffInclusionSolOn (F : ℝ → E → Set E) (δ a b : ℝ) (γ : ℝ → E) : Prop :=
  IsAbsolutelyContinuousOn γ a b ∧
    ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
      (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        ∃ y ∈ Metric.closedBall (γ t) δ, ∃ w ∈ F t y, ‖v t - w‖ ≤ δ

/-- Definitional unfolding of `ODE.IsDeltaNonautDiffInclusionSolOn`. -/
theorem isDeltaNonautDiffInclusionSolOn_def (F : ℝ → E → Set E) (δ a b : ℝ) (γ : ℝ → E) :
    IsDeltaNonautDiffInclusionSolOn F δ a b γ =
      (IsAbsolutelyContinuousOn γ a b ∧
        ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
          (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
            ∃ y ∈ Metric.closedBall (γ t) δ, ∃ w ∈ F t y, ‖v t - w‖ ≤ δ) := rfl

/-- Characterization of `ODE.IsDeltaNonautDiffInclusionSolOn`. -/
@[simp, grind =]
theorem isDeltaNonautDiffInclusionSolOn_iff {F : ℝ → E → Set E} {δ a b : ℝ} {γ : ℝ → E} :
    IsDeltaNonautDiffInclusionSolOn F δ a b γ ↔
      IsAbsolutelyContinuousOn γ a b ∧
        ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
          (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
            ∃ y ∈ Metric.closedBall (γ t) δ, ∃ w ∈ F t y, ‖v t - w‖ ≤ δ := Iff.rfl

/-- Every `δ`-approximate differential inclusion solution is absolutely continuous on `[a, b]`. -/
theorem IsDeltaNonautDiffInclusionSolOn.isAbsolutelyContinuousOn {F : ℝ → E → Set E}
    {δ a b : ℝ} {γ : ℝ → E} (hγ : IsDeltaNonautDiffInclusionSolOn F δ a b γ) :
    IsAbsolutelyContinuousOn γ a b := hγ.1

/-- Monotonicity of `ODE.IsDeltaNonautDiffInclusionSolOn` with respect to the approximation radius
`δ₁ ≤ δ₂`. -/
theorem IsDeltaNonautDiffInclusionSolOn.mono_delta {F : ℝ → E → Set E} {δ₁ δ₂ a b : ℝ}
    {γ : ℝ → E} (hγ : IsDeltaNonautDiffInclusionSolOn F δ₁ a b γ) (hδ : δ₁ ≤ δ₂) :
    IsDeltaNonautDiffInclusionSolOn F δ₂ a b γ := by
  refine ⟨hγ.1, ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hγ.2
  refine ⟨v, hv, hrep, hae.mono fun t ⟨y, hy, w, hw, hvw⟩ ↦ ?_⟩
  exact ⟨y, Metric.closedBall_subset_closedBall hδ hy, w, hw, hvw.trans hδ⟩

/-- Every exact solution `ODE.IsNonautDiffInclusionSolOn F a b γ` is a `δ`-solution whenever
`0 ≤ δ`. -/
theorem IsDeltaNonautDiffInclusionSolOn.of_isNonautDiffInclusionSolOn {F : ℝ → E → Set E}
    {δ a b : ℝ} {γ : ℝ → E} (hγ : IsNonautDiffInclusionSolOn F a b γ) (hδ : 0 ≤ δ) :
    IsDeltaNonautDiffInclusionSolOn F δ a b γ := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  refine ⟨⟨v, hv, hrep⟩, v, hv, hrep, hae.mono fun t ht ↦ ?_⟩
  exact ⟨γ t, Metric.mem_closedBall_self hδ, v t, ht,
    by simpa only [sub_self, norm_zero] using hδ⟩

/-- Restricting a `δ`-approximate solution from `[a, b]` to a subinterval `[a', b'] ⊆ [a, b]`. -/
theorem IsDeltaNonautDiffInclusionSolOn.mono_Icc {F : ℝ → E → Set E} {δ a b a' b' : ℝ}
    {γ : ℝ → E} (hγ : IsDeltaNonautDiffInclusionSolOn F δ a b γ)
    (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b) :
    IsDeltaNonautDiffInclusionSolOn F δ a' b' γ := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ.2
  have hab : a ≤ b := (ha.trans hab').trans hb
  have hsub : Set.Icc a' b' ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  have hv' : IntervalIntegrable v volume a' b' :=
    hv.mono_set (by rw [uIcc_of_le hab', uIcc_of_le hab]; exact hsub)
  have hrep' : ∀ t ∈ Set.Icc a' b', γ t = γ a' + ∫ s in a'..t, v s := fun t ht ↦ by
    have h1 : IntervalIntegrable v volume a a' := hv.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right (hab'.trans hb))
    have h2 : IntervalIntegrable v volume a' t := hv.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc ha (ht.2.trans hb))
    rw [hrep t (hsub ht), hrep a' ⟨ha, hab'.trans hb⟩, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals h1 h2]
  exact ⟨⟨v, hv', hrep'⟩, v, hv', hrep', ae_restrict_of_ae_restrict_of_subset hsub hae⟩

/-- Enlarging the set-valued map `F₁ t x ⊆ F₂ t x` on `[a, b]` preserves
`ODE.IsDeltaNonautDiffInclusionSolOn`. -/
theorem IsDeltaNonautDiffInclusionSolOn.mono_field {F₁ F₂ : ℝ → E → Set E} {δ a b : ℝ}
    {γ : ℝ → E} (hγ : IsDeltaNonautDiffInclusionSolOn F₁ δ a b γ)
    (hsub : ∀ t ∈ Set.Icc a b, ∀ x, F₁ t x ⊆ F₂ t x) :
    IsDeltaNonautDiffInclusionSolOn F₂ δ a b γ := by
  refine ⟨hγ.1, ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hγ.2
  refine ⟨v, hv, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ⟨y, hy, w, hw, hvw⟩ ht
  exact ⟨y, hy, w, hsub t ht y hw, hvw⟩

/-- At tolerance `δ = 0`, `ODE.IsDeltaNonautDiffInclusionSolOn F 0 a b γ` is equivalent to
exact membership `ODE.IsNonautDiffInclusionSolOn F a b γ`. -/
theorem isDeltaNonautDiffInclusionSolOn_zero_iff {F : ℝ → E → Set E} {a b : ℝ} {γ : ℝ → E} :
    IsDeltaNonautDiffInclusionSolOn F 0 a b γ ↔ IsNonautDiffInclusionSolOn F a b γ := by
  constructor
  · rintro ⟨_, v, hv, hrep, hae⟩
    refine ⟨v, hv, hrep, hae.mono fun t ⟨y, hy, w, hw, hvw⟩ ↦ ?_⟩
    have hy_eq : y = γ t := by simpa only [Metric.closedBall_zero, Set.mem_singleton_iff] using hy
    have hvw_eq : v t = w := sub_eq_zero.mp (norm_le_zero_iff.mp hvw)
    rwa [hvw_eq, ← hy_eq]
  · exact fun h ↦ IsDeltaNonautDiffInclusionSolOn.of_isNonautDiffInclusionSolOn h le_rfl

end DeltaSolutions

/-! ## 3. Convergence of $\delta$-Approximations and Filippov Existence -/

section FilippovConvergenceAndExistence

section Helpers

private lemma exists_right_step_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → E} {t b c ε : ℝ} {w : E} (htb : t < b) (hc : 0 < c) (hε : 0 < ε)
    (hd : HasDerivAt ψ w t) :
    ∃ h : ℝ, 0 < h ∧ h < b - t ∧ h < c ∧ dist (h⁻¹ • (ψ (t + h) - ψ t)) w < ε := by
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 (b - t) := Ioo_mem_nhdsGT (sub_pos.mpr htb)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 c := Ioo_mem_nhdsGT hc
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (ψ (t + h) - ψ t)) w < ε :=
    (HasDerivAt.tendsto_slope_zero_right hd).eventually (Metric.ball_mem_nhds w hε)
      |>.mono fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hh3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨h, hh1.1, hh1.2, hh2.2, hh3⟩

private noncomputable def eulerGridIdx (a b : ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  min n ⌊((n : ℝ) + 1) * (s - a) / (b - a)⌋₊

private lemma measurable_eulerGridIdx (a b : ℝ) (n : ℕ) : Measurable (eulerGridIdx a b n) :=
  measurable_const.min
    (((measurable_const.mul (measurable_id.sub measurable_const)).div_const (b - a)).nat_floor)

private lemma eulerGridIdx_le (a b : ℝ) (n : ℕ) (s : ℝ) :
    eulerGridIdx a b n s ≤ n := min_le_left _ _

private lemma eulerGrid_mem_Icc {a b : ℝ} (hab : a < b) {n k : ℕ} (hk : k ≤ n + 1) :
    a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hh : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hba (by positivity)
  have hmul : (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ b - a := by
    calc (k : ℝ) * ((b - a) / ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
      _ = b - a := by field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hh.le], by linarith⟩

private lemma eulerGridIdx_eq_of_mem_Ico {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k ≤ n) {s : ℝ}
    (hs1 : a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ s)
    (hs2 : s < a + ((k + 1 : ℕ) : ℝ) * ((b - a) / ((n : ℝ) + 1))) :
    eulerGridIdx a b n s = k := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := ((n : ℝ) + 1) * (s - a) / (b - a)
  have hu1 : (k : ℝ) ≤ u := by
    rw [le_div_iff₀ hba]
    have hcancel : ((n : ℝ) + 1) * ((k : ℝ) * ((b - a) / ((n : ℝ) + 1))) = (k : ℝ) * (b - a) := by
      field_simp [hn1.ne']
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hs1) hn1.le]
  have hu2 : u < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hba]
    have hsub : s - a < ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) := by push_cast at hs2; linarith
    have hcancel : ((n : ℝ) + 1) * (((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) =
        ((k : ℝ) + 1) * (b - a) := by field_simp [hn1.ne']
    linarith [mul_lt_mul_of_pos_left hsub hn1]
  have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans hu1)).mpr ⟨hu1, hu2⟩
  simp only [eulerGridIdx, u] at hfl ⊢; rw [hfl, min_eq_right hk]

private lemma dist_eulerGrid_le {a b : ℝ} (hab : a < b) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    dist s (a + (eulerGridIdx a b n s : ℝ) * ((b - a) / ((n : ℝ) + 1))) ≤
      (b - a) / ((n : ℝ) + 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := (b - a) / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hba hn1
  set u : ℝ := ((n : ℝ) + 1) * (s - a) / (b - a)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hn1.le (sub_nonneg.mpr hs.1)) hba.le
  have hu_le : u ≤ (n : ℝ) + 1 := by rw [div_le_iff₀ hba]; nlinarith [hs.2]
  have hidx_le : (eulerGridIdx a b n s : ℝ) ≤ u :=
    le_trans (by exact_mod_cast min_le_right n ⌊u⌋₊) (Nat.floor_le hu0)
  have hu_sub : u - (eulerGridIdx a b n s : ℝ) ≤ 1 := by
    dsimp only [eulerGridIdx]
    by_cases hfl : ⌊u⌋₊ ≤ n
    · rw [min_eq_right hfl]; linarith [Nat.lt_floor_add_one u]
    · rw [min_eq_left (le_of_not_ge hfl)]; linarith
  have hs_eq : s - a = u * h := by dsimp only [u, h]; field_simp [hba.ne', hn1.ne']
  rw [Real.dist_eq, show s - (a + (eulerGridIdx a b n s : ℝ) * h) = (u - eulerGridIdx a b n s) * h
    by linarith, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hidx_le) hh.le)]
  exact (mul_le_mul_of_nonneg_right hu_sub hh.le).trans (by rw [one_mul])

private lemma exists_subseq_tendstoUniformlyOn_Icc_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {M : ℝ≥0} {K : Set E} (hK : IsCompact K) {γn : ℕ → ℝ → E}
    (hmem : ∀ n, ∀ t ∈ Set.Icc a b, γn n t ∈ K)
    (hlip : ∀ n, LipschitzOnWith M (γn n) (Set.Icc a b)) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E), StrictMono φ ∧ LipschitzOnWith M γ (Set.Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b) := by
  classical
  let f : ℕ → (Set.Icc a b) →ᵇ E := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ γn n t.1, (hlip n).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have heq : Equicontinuous (fun (p : Set.range f) (t : Set.Icc a b) ↦ p.1 t) := by
    intro t; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((M : ℝ) + 1), by positivity, fun s hst ⟨_, n, rfl⟩ ↦ ?_⟩
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip n)) t.1 t.2 s.1 s.2
    have hpos : 0 < (M : ℝ) + 1 := by positivity
    rw [dist_comm] at hst
    exact h1.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left hst hpos).trans_eq (by field_simp [hpos.ne'])
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (Set.range f)
      (by rintro _ t ⟨n, rfl⟩; exact hmem n t.1 t.2) heq
  obtain ⟨f_lim, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  let γ : ℝ → E := fun t ↦ if ht : t ∈ Set.Icc a b then f_lim ⟨t, ht⟩ else 0
  have hunif : TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    have hdist : dist (f (φ k) ⟨t, ht⟩) (f_lim ⟨t, ht⟩) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN k hk)
    rw [dist_comm] at hdist
    simpa only [γ, dite_eq_left ht, f, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] using hdist
  have hγ_lip : LipschitzOnWith M γ (Set.Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    exact le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
      (Eventually.of_forall fun k ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) s hs t ht)
  exact ⟨φ, γ, hφ, hγ_lip, hunif⟩

private lemma isNonautDiffInclusionSolOn_of_tendsto_spaceTimeApprox
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → E → Set E} {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hF_val : ∀ t ∈ Set.Icc a b, ∀ x, (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x))
    (hF_bdd : ∀ t ∈ Set.Icc a b, ∀ x w, w ∈ F t x → ‖w‖ ≤ M)
    {γ : ℝ → E}
    (hF_usc : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ∀ ε > 0, ∃ η > 0,
      ∀ s ∈ Set.Icc a b, |s - t| < η → ∀ y, dist y (γ t) < η →
        ∀ w ∈ F s y, Metric.infDist w (F t (γ t)) < ε)
    {δ₁ δ₂ δ₃ : ℕ → ℝ} (hδ₁ : Tendsto δ₁ atTop (𝓝 0)) (hδ₂ : Tendsto δ₂ atTop (𝓝 0))
    (hδ₃ : Tendsto δ₃ atTop (𝓝 0))
    {γn vn : ℕ → ℝ → E}
    (hvn_int : ∀ k, IntervalIntegrable (vn k) volume a b)
    (hγn_rep : ∀ k, ∀ t ∈ Set.Icc a b, γn k t = γn k a + ∫ s in a..t, vn k s)
    (hvn_approx : ∀ k, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      ∃ s' ∈ Set.Icc a b, |s' - s| ≤ δ₂ k ∧ ∃ y, dist y (γn k s) ≤ δ₁ k ∧
        ∃ w ∈ F s' y, ‖vn k s - w‖ ≤ δ₃ k)
    (hunif : TendstoUniformlyOn γn γ atTop (Set.Icc a b)) :
    IsNonautDiffInclusionSolOn F a b γ := by
  let δnn (k : ℕ) : ℝ≥0 := ⟨M + |δ₃ k|, by positivity⟩
  have hγn_lip : ∀ k, LipschitzOnWith (δnn k) (γn k) (Set.Icc a b) := by
    intro k
    refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hvn_int k) (hγn_rep k) ?_
    filter_upwards [hvn_approx k] with s ⟨s', hs', _, y, _, w, hw, hvw⟩
    have h1 := norm_sub_norm_le (vn k s) w
    have h2 := hF_bdd s' hs' y w hw
    have h3 : δ₃ k ≤ |δ₃ k| := le_abs_self _
    change ‖vn k s‖ ≤ M + |δ₃ k|
    linarith
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  have hγ_lip : LipschitzOnWith Mnn γ (Set.Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have hlhs : Tendsto (fun k ↦ dist (γn k s) (γn k t)) atTop (𝓝 (dist (γ s) (γ t))) :=
      (hunif.tendsto_at hs).dist (hunif.tendsto_at ht)
    have hrhs : Tendsto (fun k ↦ (M + |δ₃ k|) * dist s t) atTop (𝓝 (M * dist s t)) := by
      have h0 : Tendsto (fun k ↦ M + |δ₃ k|) atTop (𝓝 M) := by
        simpa only [add_zero, abs_zero] using tendsto_const_nhds.add hδ₃.abs
      exact h0.mul_const (dist s t)
    exact le_of_tendsto_of_tendsto hlhs hrhs <| Eventually.of_forall fun k ↦
      (lipschitzOnWith_iff_dist_le_mul.mp (hγn_lip k)) s hs t ht
  obtain ⟨v, hv_int, hrep, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hab.le hγ_lip
  refine ⟨v, hv_int, hrep, ?_⟩
  have hae_neb : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ≠ b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t htb _
    exact htb
  filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, hae_neb, hF_usc] with
    t ⟨hdt, _⟩ htmem htb ht_usc
  rw [(hF_val t htmem (γ t)).2.1.mem_iff_infDist_zero (hF_val t htmem (γ t)).1]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨η, hη, hη_usc⟩ := ht_usc (ε / 4) (by positivity)
  obtain ⟨h, hh_pos, hhb, hhη, hh_slope⟩ := exists_right_step_of_hasDerivAt
    (htmem.2.lt_of_ne htb) (show 0 < min (η / 2) ((η / 4) / (M + 1)) by positivity)
    (half_pos hε) hdt
  have hth_mem : t + h ∈ Set.Icc a b := ⟨by linarith [htmem.1], by linarith⟩
  have hsub_at : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [uIcc_of_le htmem.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right htmem.2
  have hsub_th : Set.uIcc t (t + h) ⊆ Set.uIcc a b := by
    rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hab.le]
    exact Set.Icc_subset_Icc htmem.1 hth_mem.2
  have hv_avg_eq : ∀ k, h⁻¹ • (∫ s in t..(t + h), vn k s) =
      h⁻¹ • (γn k (t + h) - γn k t) := fun k ↦ by
    congr 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hvn_int k).mono_set hsub_at) ((hvn_int k).mono_set hsub_th)
    rw [hγn_rep k (t + h) hth_mem, hγn_rep k t htmem, add_sub_add_left_eq_sub, ← hadj,
      add_sub_cancel_left]
  have hslope_lim : Tendsto (fun k ↦ h⁻¹ • (∫ s in t..(t + h), vn k s)) atTop
      (𝓝 (h⁻¹ • (γ (t + h) - γ t))) := by
    simp_rw [hv_avg_eq]
    exact (((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).const_smul h⁻¹)
  have hmem_clos : h⁻¹ • (γ (t + h) - γ t) ∈
      closure (Metric.thickening (ε / 2) (F t (γ t))) := by
    refine isClosed_closure.mem_of_tendsto hslope_lim ?_
    have hδ₁_abs : Tendsto (fun k ↦ |δ₁ k|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hδ₁.abs
    have hδ₂_abs : Tendsto (fun k ↦ |δ₂ k|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hδ₂.abs
    have hδ₃_abs : Tendsto (fun k ↦ |δ₃ k|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hδ₃.abs
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (η / 4) (by positivity),
      hδ₁_abs.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4)),
      hδ₂_abs.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2)),
      hδ₃_abs.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with
      k hk_u hk_d1 hk_d2 hk_d3
    have hvol_ne0 : volume (Set.Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
    have hvol_top : volume (Set.Ioc t (t + h)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hsub_Ioc : Set.Ioc t (t + h) ⊆ Set.Icc a b :=
      fun _ hs ↦ ⟨htmem.1.trans hs.1.le, hs.2.trans hth_mem.2⟩
    have hv_thick : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))),
        vn k s ∈ Metric.thickening (ε / 2) (F t (γ t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioc (hvn_approx k)] with
        s hsmem ⟨s', hs', hs's, y, hy, w, hw, hvw⟩
      have hsI : s ∈ Set.Icc a b := hsub_Ioc hsmem
      have hst : |s - t| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.mpr hsmem.1.le)]; linarith [hsmem.2]
      have hs't : |s' - t| < η := by
        have htri : |s' - t| ≤ |s' - s| + |s - t| := by
          simpa [Real.dist_eq] using dist_triangle s' s t
        linarith [le_abs_self (δ₂ k), hhη.trans_le (min_le_left _ _)]
      have hdist_γ : dist (γ s) (γ t) < η / 4 := by
        have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) s hsI t htmem
        have hpos : 0 < M + 1 := by positivity
        have h2 : M * h < η / 4 := by
          have hh2 : h < (η / 4) / (M + 1) := hhη.trans_le (min_le_right _ _)
          exact (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le).trans_lt <|
            (mul_lt_mul_of_pos_left hh2 hpos).trans_eq (by field_simp [hpos.ne'])
        have hst_dist : dist s t ≤ h := by simpa [Real.dist_eq] using hst
        exact h1.trans_lt ((mul_le_mul_of_nonneg_left hst_dist hM).trans_lt h2)
      have hdist_u : dist (γn k s) (γ s) < η / 4 := by rw [dist_comm]; exact hk_u s hsI
      have hdist_y : dist y (γ t) < η := by
        have htri1 := dist_triangle y (γn k s) (γ t)
        have htri2 := dist_triangle (γn k s) (γ s) (γ t)
        linarith [le_abs_self (δ₁ k)]
      have hinf : Metric.infDist w (F t (γ t)) < ε / 4 :=
        hη_usc s' hs' hs't y hdist_y w hw
      obtain ⟨u, hu, hwu⟩ := (Metric.infDist_lt_iff (hF_val t htmem (γ t)).1).mp hinf
      refine Metric.mem_thickening_iff.mpr ⟨u, hu, ?_⟩
      have hvw_dist : dist (vn k s) w ≤ |δ₃ k| := by
        rw [dist_eq_norm]; exact hvw.trans (le_abs_self _)
      exact (dist_triangle (vn k s) w u).trans_lt (by linarith)
    have havg := ((hF_val t htmem (γ t)).2.2.thickening (ε / 2)).set_average_mem_closure
      hvol_ne0 hvol_top hv_thick ((hvn_int k).mono_set hsub_th).1
    have havg_eq : ⨍ s in Set.Ioc t (t + h), vn k s ∂volume =
        h⁻¹ • ∫ s in t..(t + h), vn k s := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
    rwa [← havg_eq]
  have hinf1 : Metric.infDist (h⁻¹ • (γ (t + h) - γ t)) (F t (γ t)) ≤ ε / 2 := by
    rw [Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| Metric.mem_cthickening_iff.mp <|
      closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
        hmem_clos
  have hinf2 : Metric.infDist (v t) (F t (γ t)) ≤
      Metric.infDist (h⁻¹ • (γ (t + h) - γ t)) (F t (γ t)) +
        dist (v t) (h⁻¹ • (γ (t + h) - γ t)) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at hinf2
  linarith

private lemma exists_isNonautDiffInclusionSolFrom_of_unit_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → Set E} {t₀ : ℝ} (x₀ : E)
    (hstep : ∀ (k : ℕ) (y : E), ∃ σ : ℝ → E,
      σ (t₀ + k) = y ∧ IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) σ) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ IsNonautDiffInclusionSolFrom F t₀ γ := by
  classical
  let step : ℕ → (E × (ℝ → E)) := Nat.rec (x₀, (hstep 0 x₀).choose) fun k p ↦
    let yNext := p.2 (t₀ + (k + 1 : ℕ))
    (yNext, (hstep (k + 1) yNext).choose)
  let σ (k : ℕ) : ℝ → E := (step k).2
  have hσ_sol (k : ℕ) : IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) (σ k) := by
    cases k with
    | zero => exact (hstep 0 x₀).choose_spec.2
    | succ k => exact (hstep (k + 1) _).choose_spec.2
  have hσ_init_zero : σ 0 t₀ = x₀ := by
    change (hstep 0 x₀).choose t₀ = x₀
    simpa only [Nat.cast_zero, add_zero] using (hstep 0 x₀).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) (t₀ + (k + 1 : ℕ)) = σ k (t₀ + (k + 1 : ℕ)) :=
    (hstep (k + 1) ((step k).2 (t₀ + (k + 1 : ℕ)))).choose_spec.1
  let γ : ℝ → E := fun t ↦ if t ≤ t₀ then x₀ else σ ⌊t - t₀⌋₊ t
  have hγ_t₀ : γ t₀ = x₀ := ite_eq_left le_rfl
  have hγ_nat : ∀ k : ℕ, γ (t₀ + (k + 1 : ℕ)) = σ (k + 1) (t₀ + (k + 1 : ℕ)) := fun k ↦ by
    have hgt : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), add_sub_cancel_left, Nat.floor_natCast]
  have hγ_on_cell : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) → γ t = σ k t := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases k with
      | zero => simp [γ, hσ_init_zero]
      | succ k => exact hγ_nat k
    · have hgt : t₀ < t := lt_of_le_of_lt (by linarith) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hγ_nat k, hσ_match k]
      · have hfl : ⌊t - t₀⌋₊ = k := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hγ_N : ∀ N : ℕ, 0 < N → IsNonautDiffInclusionSolOn F t₀ (t₀ + N) γ := by
    intro N hN
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih =>
      cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := hσ_sol 0
        simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one] at hv hrep hae ⊢
        refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
        · rw [hγ_on_cell 0 (by simpa using ht), hγ_t₀, ← hσ_init_zero]; exact hrep t ht
        · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
          rwa [hγ_on_cell 0 (by simpa using htmem)]
      | succ N =>
        have hprev := ih (Nat.succ_pos N)
        have hnext : IsNonautDiffInclusionSolOn F (t₀ + (N + 1 : ℕ)) (t₀ + (N + 2 : ℕ)) γ := by
          obtain ⟨v, hv, hrep, hae⟩ := hσ_sol (N + 1)
          refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
          · rw [hγ_on_cell (N + 1) ht,
              hγ_on_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]
            exact hrep t ht
          · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
            rwa [hγ_on_cell (N + 1) htmem]
        simpa only [ite_self] using hprev.concat (by linarith) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > t₀, IsNonautDiffInclusionSolOn F t₀ T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith
    exact (hγ_N N hNpos).mono le_rfl hT.le (by linarith)
  have hcont : ContinuousOn γ (Set.Ici t₀) := fun t ht ↦
    ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
      (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  exact ⟨γ, hγ_t₀, hcont, hsol_all⟩

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Filippov $\delta$-approximation convergence theorem.**
On a finite-dimensional real normed space `E`, let `a < b`, let `F : ℝ → E → Set E` have
nonempty closed convex values and uniform bound `M ≥ 0` on `[a, b]`, and suppose `F` is jointly
upper semicontinuous along `γ` for a.e. `t ∈ [a, b]`. If `γ_n` are `δ_n`-solutions of `F` on
`[a, b]` with `δ_n → 0` converging uniformly on `[a, b]` to `γ`, then `γ` is an exact solution
`ODE.IsNonautDiffInclusionSolOn F a b γ`. -/
theorem isNonautDiffInclusionSolOn_of_tendsto_deltaSol
    {F : ℝ → E → Set E} {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hF_val : ∀ t ∈ Set.Icc a b, ∀ x, (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x))
    (hF_bdd : ∀ t ∈ Set.Icc a b, ∀ x w, w ∈ F t x → ‖w‖ ≤ M)
    {γ : ℝ → E}
    (hF_usc : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ∀ ε > 0, ∃ η > 0,
      ∀ s ∈ Set.Icc a b, |s - t| < η → ∀ y, dist y (γ t) < η →
        ∀ w ∈ F s y, Metric.infDist w (F t (γ t)) < ε)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {γ_n : ℕ → ℝ → E}
    (hsol : ∀ k, IsDeltaNonautDiffInclusionSolOn F (δ k) a b (γ_n k))
    (hunif : TendstoUniformlyOn γ_n γ atTop (Set.Icc a b)) :
    IsNonautDiffInclusionSolOn F a b γ := by
  classical
  choose vn hvn_int hγn_rep hvn_ae using fun k ↦ (hsol k).2
  have hδ_abs : Tendsto (fun k ↦ |δ k|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hδ.abs
  refine isNonautDiffInclusionSolOn_of_tendsto_spaceTimeApprox hab hM hF_val hF_bdd hF_usc
    hδ_abs tendsto_const_nhds hδ_abs hvn_int hγn_rep ?_ hunif
  intro k
  filter_upwards [ae_restrict_mem measurableSet_Icc, hvn_ae k] with s hs ⟨y, hy, w, hw, hvw⟩
  exact ⟨s, hs, by simp, y, (Metric.mem_closedBall.mp hy).trans (le_abs_self _), w, hw,
    hvw.trans (le_abs_self _)⟩

/-- **General finite-horizon Filippov existence theorem.**
On a finite-dimensional real normed space `E`, if `a < b` and `F : ℝ → E → Set E` has nonempty
closed convex values, uniform norm bound `M ≥ 0` on `[a, b] × E`, and is jointly upper
semicontinuous on `[a, b] × E`, then for every initial state `x₀ : E` there exists an exact
solution `γ` on `[a, b]` with `γ a = x₀`. -/
theorem exists_isNonautDiffInclusionSolOn_filippov
    {F : ℝ → E → Set E} {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hF_val : ∀ t ∈ Set.Icc a b, ∀ x, (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x))
    (hF_bdd : ∀ t ∈ Set.Icc a b, ∀ x w, w ∈ F t x → ‖w‖ ≤ M)
    (hF_usc : ∀ t ∈ Set.Icc a b, ∀ x : E, ∀ ε > 0, ∃ η > 0,
      ∀ s ∈ Set.Icc a b, |s - t| < η → ∀ y, dist y x < η →
        ∀ w ∈ F s y, Metric.infDist w (F t x) < ε)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧ IsNonautDiffInclusionSolOn F a b γ := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  let sel : ℝ → E → E := fun t x ↦ if ht : t ∈ Set.Icc a b then (hF_val t ht x).1.choose else 0
  have hsel_mem : ∀ t (ht : t ∈ Set.Icc a b), ∀ x, sel t x ∈ F t x := fun t ht x ↦ by
    simp only [sel, dite_eq_left ht]; exact (hF_val t ht x).1.choose_spec
  have hsel_norm : ∀ t ∈ Set.Icc a b, ∀ x, ‖sel t x‖ ≤ M :=
    fun t ht x ↦ hF_bdd t ht x (sel t x) (hsel_mem t ht x)
  let hstep (n : ℕ) : ℝ := (b - a) / ((n : ℝ) + 1)
  have hh_pos (n : ℕ) : 0 < hstep n := div_pos hba (by positivity)
  let tGrid (n k : ℕ) : ℝ := a + (k : ℝ) * hstep n
  let z (n : ℕ) : ℕ → E := Nat.rec x₀ fun k zk ↦ zk + hstep n • sel (tGrid n k) zk
  let v_pw (n : ℕ) (s : ℝ) : E :=
    sel (tGrid n (eulerGridIdx a b n s)) (z n (eulerGridIdx a b n s))
  have hv_norm (n : ℕ) (s : ℝ) : ‖v_pw n s‖ ≤ M :=
    hsel_norm _ (eulerGrid_mem_Icc hab ((eulerGridIdx_le a b n s).trans (Nat.le_succ n))) _
  have hv_int (n : ℕ) : IntervalIntegrable (v_pw n) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
        (((StronglyMeasurable.of_discrete (f := fun k ↦ sel (tGrid n k) (z n k))).comp_measurable
          (measurable_eulerGridIdx a b n)).aestronglyMeasurable)
        (Eventually.of_forall (hv_norm n))
  let γn (n : ℕ) (t : ℝ) : E := x₀ + ∫ s in a..t, v_pw n s
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  have hγn_lip (n : ℕ) : LipschitzOnWith Mnn (γn n) (Set.Icc a b) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hv_int n) (fun _ _ ↦ by simp [γn])
      (Eventually.of_forall (hv_norm n))
  have hγn_grid : ∀ n k, k ≤ n + 1 → γn n (tGrid n k) = z n k := fun n k hk ↦ by
    induction k with
    | zero => simp [γn, tGrid, z]
    | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hk1 : tGrid n k ≤ tGrid n (k + 1) := by
        dsimp only [tGrid]; push_cast; nlinarith [hh_pos n]
      have ha_k : a ≤ tGrid n k := (eulerGrid_mem_Icc hab (hkn.trans (Nat.le_succ n))).1
      have hsub1 : Set.uIcc a (tGrid n k) ⊆ Set.uIcc a b := by
        rw [uIcc_of_le ha_k, uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc_right (eulerGrid_mem_Icc hab (hkn.trans (Nat.le_succ n))).2
      have hsub2 : Set.uIcc (tGrid n k) (tGrid n (k + 1)) ⊆ Set.uIcc a b := by
        rw [uIcc_of_le hk1, uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc ha_k (eulerGrid_mem_Icc hab hk).2
      have hcongr : ∫ s in (tGrid n k)..(tGrid n (k + 1)), v_pw n s =
          ∫ _ in (tGrid n k)..(tGrid n (k + 1)), sel (tGrid n k) (z n k) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ tGrid n (k + 1) by simp [ae_iff, measure_singleton]]
          with s hsne hsmem
        rw [uIoc_of_le hk1] at hsmem
        have hidx := eulerGridIdx_eq_of_mem_Ico hab n k hkn hsmem.1.le
          (lt_of_le_of_ne hsmem.2 hsne)
        simp only [v_pw, hidx]
      have hcell_eq : ∫ s in (tGrid n k)..(tGrid n (k + 1)), v_pw n s =
          hstep n • sel (tGrid n k) (z n k) := by
        rw [hcongr, intervalIntegral.integral_const,
          show tGrid n (k + 1) - tGrid n k = hstep n by dsimp only [tGrid]; push_cast; ring]
      have ih' := ih (hkn.trans (Nat.le_succ n))
      dsimp only [γn] at ih' ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals ((hv_int n).mono_set hsub1)
        ((hv_int n).mono_set hsub2), ← add_assoc, ih', hcell_eq]
  have hmem_ball : ∀ n, ∀ t ∈ Set.Icc a b, γn n t ∈ closedBall x₀ (M * (b - a)) := fun n t ht ↦ by
    have hdist :=
      (lipschitzOnWith_iff_dist_le_mul.mp (hγn_lip n)) t ht a (left_mem_Icc.mpr hab.le)
    rw [show γn n a = x₀ by simp [γn]] at hdist
    refine mem_closedBall.mpr (hdist.trans (mul_le_mul_of_nonneg_left ?_ hM))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
  obtain ⟨φ, γ, hφ_mono, _, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitz (isCompact_closedBall x₀ (M * (b - a)))
      hmem_ball hγn_lip
  have hγ_a : γ a = x₀ := tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.mpr hab.le))
    (by simpa only [show ∀ k, γn (φ k) a = x₀ from fun _ ↦ by simp [γn]] using tendsto_const_nhds)
  have hstep_lim : Tendsto (fun k ↦ hstep (φ k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    simpa only [hstep, div_eq_mul_inv, mul_zero] using hinv.const_mul (b - a)
  have hMstep_lim : Tendsto (fun k ↦ M * hstep (φ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstep_lim.const_mul M
  have hγn_rep : ∀ k, ∀ t ∈ Set.Icc a b, γn (φ k) t = γn (φ k) a + ∫ s in a..t, v_pw (φ k) s :=
    fun k t _ ↦ by simp [γn]
  have happrox : ∀ k, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      ∃ s' ∈ Set.Icc a b, |s' - s| ≤ hstep (φ k) ∧ ∃ y, dist y (γn (φ k) s) ≤ M * hstep (φ k) ∧
        ∃ w ∈ F s' y, ‖v_pw (φ k) s - w‖ ≤ (0 : ℝ) := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hk_le : eulerGridIdx a b (φ k) s ≤ φ k + 1 :=
      (eulerGridIdx_le a b (φ k) s).trans (Nat.le_succ _)
    have hs'_mem : tGrid (φ k) (eulerGridIdx a b (φ k) s) ∈ Set.Icc a b :=
      eulerGrid_mem_Icc hab hk_le
    refine ⟨tGrid (φ k) (eulerGridIdx a b (φ k) s), hs'_mem, ?_,
      z (φ k) (eulerGridIdx a b (φ k) s), ?_, v_pw (φ k) s, hsel_mem _ hs'_mem _, by simp⟩
    · rw [abs_sub_comm, ← Real.dist_eq]
      exact dist_eulerGrid_le hab (φ k) hs
    · rw [← hγn_grid (φ k) _ hk_le]
      have hdist := (lipschitzOnWith_iff_dist_le_mul.mp (hγn_lip (φ k))) _ hs'_mem s hs
      exact hdist.trans (mul_le_mul_of_nonneg_left
        (by rw [dist_comm]; exact dist_eulerGrid_le hab (φ k) hs) hM)
  have hF_usc_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ∀ ε > 0, ∃ η > 0,
      ∀ s ∈ Set.Icc a b, |s - t| < η → ∀ y, dist y (γ t) < η →
        ∀ w ∈ F s y, Metric.infDist w (F t (γ t)) < ε := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hF_usc t ht (γ t)
  exact ⟨γ, hγ_a, isNonautDiffInclusionSolOn_of_tendsto_spaceTimeApprox hab hM hF_val hF_bdd
    hF_usc_ae hMstep_lim hstep_lim tendsto_const_nhds (fun k ↦ hv_int (φ k)) hγn_rep happrox
    hunif⟩

/-- **General global forward Filippov existence theorem.**
On a finite-dimensional real normed space `E`, if `F : ℝ → E → Set E` has nonempty closed convex
values on `[t₀, ∞) × E`, is uniformly bounded on every compact time slice `[t₀, T] × E`, and is
jointly upper semicontinuous on `[t₀, ∞) × E`, then for every initial state `x₀ : E` there exists
a global forward solution `γ` with `γ t₀ = x₀` and `ODE.IsNonautDiffInclusionSolFrom F t₀ γ`. -/
theorem exists_isNonautDiffInclusionSolFrom_filippov
    {F : ℝ → E → Set E} {t₀ : ℝ}
    (hF_val : ∀ t ≥ t₀, ∀ x, (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x))
    (hF_bdd : ∀ T > t₀, ∃ M ≥ (0 : ℝ), ∀ t ∈ Set.Icc t₀ T, ∀ x w, w ∈ F t x → ‖w‖ ≤ M)
    (hF_usc : ∀ t ≥ t₀, ∀ x : E, ∀ ε > 0, ∃ η > 0,
      ∀ s ≥ t₀, |s - t| < η → ∀ y, dist y x < η →
        ∀ w ∈ F s y, Metric.infDist w (F t x) < ε)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ IsNonautDiffInclusionSolFrom F t₀ γ := by
  refine exists_isNonautDiffInclusionSolFrom_of_unit_step x₀ fun k y ↦ ?_
  have hT : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
  obtain ⟨M, hM, hMb⟩ := hF_bdd (t₀ + (k + 1 : ℕ)) hT
  have hsub : Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) ⊆ Set.Icc t₀ (t₀ + (k + 1 : ℕ)) :=
    Set.Icc_subset_Icc_left (by linarith)
  exact exists_isNonautDiffInclusionSolOn_filippov (by push_cast; linarith) hM
    (fun t ht ↦ hF_val t (hsub ht).1) (fun t ht ↦ hMb t (hsub ht))
    (fun t ht x ε hε ↦ by
      obtain ⟨η, hη, husc⟩ := hF_usc t (hsub ht).1 x ε hε
      exact ⟨η, hη, fun s hs ↦ husc s (hsub hs).1⟩) y

end FilippovConvergenceAndExistence

/-! ## 4. One-Dimensional One-Sided Filippov Stability and Uniqueness -/

section OneSidedStability

private lemma sq_sub_le_of_oneSided_filippov_endpoint {a b : ℝ} (hab : a ≤ b)
    {x y l : ℝ → ℝ} (hx : IsAbsolutelyContinuousOn x a b) (hy : IsAbsolutelyContinuousOn y a b)
    (hl : IntervalIntegrable l volume a b)
    (hoss : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      (x t - y t) * (deriv x t - deriv y t) ≤ l t * (x t - y t) ^ 2) :
    (x b - y b) ^ 2 ≤ (x a - y a) ^ 2 * Real.exp (2 * ∫ s in a..b, l s) := by
  obtain ⟨vx, hvx, hrepx⟩ := hx
  obtain ⟨vy, hvy, hrepy⟩ := hy
  let z : ℝ → ℝ := fun t ↦ x t - y t
  let vz : ℝ → ℝ := fun t ↦ vx t - vy t
  have hvz : IntervalIntegrable vz volume a b := hvx.sub hvy
  have hrepz : ∀ t ∈ Set.Icc a b, z t = z a + ∫ s in a..t, vz s := fun t ht ↦ by
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2
    dsimp only [z, vz]
    rw [intervalIntegral.integral_sub (hvx.mono_set hsub) (hvy.mono_set hsub), hrepx t ht,
      hrepy t ht]
    ring
  have hz_ac : AbsolutelyContinuousOnInterval z a b := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ z a) a b :=
      (LipschitzWith.const (z a)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hint : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in a..t, vz s) a b :=
      hvz.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    exact (hconst.add hint).congr fun t ht ↦ (hrepz t (uIcc_of_le hab ▸ ht)).symm
  have hu_ac : AbsolutelyContinuousOnInterval (fun t ↦ (z t) ^ 2) a b :=
    (hz_ac.mul hz_ac).congr fun t _ ↦ by change z t * z t = (z t) ^ 2; ring
  let L : ℝ → ℝ := fun t ↦ 2 * ∫ s in a..t, l s
  let e : ℝ → ℝ := fun t ↦ Real.exp (-L t)
  have hnegL_ac : AbsolutelyContinuousOnInterval (fun t ↦ -L t) a b := by
    have hint := (hl.const_mul (-2 : ℝ)).absolutelyContinuousOnInterval_intervalIntegral'
      (left_mem_uIcc (a := a) (b := b))
    refine hint.congr fun t _ ↦ ?_
    simp only [L, intervalIntegral.integral_const_mul]; ring
  have he_ac : AbsolutelyContinuousOnInterval e a b :=
    hnegL_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  let Φ : ℝ → ℝ := fun t ↦ (z t) ^ 2 * e t
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a b := hu_ac.mul he_ac
  have hΦ_isAC : IsAbsolutelyContinuousOn Φ a b := by
    refine ⟨deriv Φ, hΦ_ac.intervalIntegrable_deriv, fun t ht ↦ ?_⟩
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2
    rw [(hΦ_ac.mono hsub).integral_deriv_eq_sub, add_sub_cancel]
  have hae_l : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt (fun u ↦ ∫ s in a..u, l s) (l t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hl.ae_hasDerivAt_integral] with t ht htmem
    exact ht (uIcc_of_le hab ▸ htmem) a left_mem_uIcc
  have hΦ_nonpos : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv Φ t ≤ 0 := by
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab hvx hrepx,
      IsAbsolutelyContinuousOn.ae_hasDerivAt hab hvy hrepy, hae_l, hoss] with
      t hdx hdy hdl hle
    have hdz : HasDerivAt z (deriv x t - deriv y t) t := by
      rw [hdx.deriv, hdy.deriv]
      exact hdx.sub hdy
    have hdu : HasDerivAt (fun r ↦ (z r) ^ 2) (2 * z t * (deriv x t - deriv y t)) t :=
      (hdz.pow 2).congr_deriv (by ring)
    have hde : HasDerivAt e (-2 * l t * e t) t := by
      have h1 : HasDerivAt (fun u ↦ -L u) (-2 * l t) t := by
        refine (hdl.const_mul (-2)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
        dsimp only [L]; ring
      exact h1.exp.congr_deriv (by ring)
    have hdΦ : HasDerivAt Φ
        (2 * ((x t - y t) * (deriv x t - deriv y t) - l t * (x t - y t) ^ 2) * e t) t :=
      (hdu.mul hde).congr_deriv (by dsimp only [z]; ring)
    rw [hdΦ.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (by linarith)) (Real.exp_nonneg _)
  have hanti : Φ b ≤ Φ a :=
    antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab hΦ_isAC hΦ_nonpos
  have hΦa : Φ a = (x a - y a) ^ 2 := by simp [Φ, z, e, L]
  rw [hΦa] at hanti
  have hmul := mul_le_mul_of_nonneg_right hanti (Real.exp_nonneg (L b))
  have hcancel : Φ b * Real.exp (L b) = (x b - y b) ^ 2 := by
    dsimp only [Φ, z, e]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

/-- **One-dimensional one-sided Filippov Grönwall stability bound.**
If `x, y : ℝ → ℝ` are Bochner-integral absolutely continuous on `[t₀, T]` (`t₀ ≤ T`), `l` is
interval-integrable on `[t₀, T]`, and
`(x t - y t) * (deriv x t - deriv y t) ≤ l t * (x t - y t)^2`
almost everywhere on `[t₀, T]`, then
`(x t - y t) ^ 2 ≤ (x t₀ - y t₀) ^ 2 * Real.exp (2 * ∫ s in t₀..t, l s)` for all `t ∈ [t₀, T]`. -/
theorem sq_sub_le_of_oneSided_filippov {t₀ T : ℝ} (hT : t₀ ≤ T) {x y l : ℝ → ℝ}
    (hx : IsAbsolutelyContinuousOn x t₀ T) (hy : IsAbsolutelyContinuousOn y t₀ T)
    (hl : IntervalIntegrable l volume t₀ T)
    (hoss : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      (x t - y t) * (deriv x t - deriv y t) ≤ l t * (x t - y t) ^ 2) :
    ∀ t ∈ Set.Icc t₀ T,
      (x t - y t) ^ 2 ≤ (x t₀ - y t₀) ^ 2 * Real.exp (2 * ∫ s in t₀..t, l s) := by
  intro t ht
  have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
  have hsub_Icc : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
  obtain ⟨vx, hvx, hrepx⟩ := hx
  obtain ⟨vy, hvy, hrepy⟩ := hy
  exact sq_sub_le_of_oneSided_filippov_endpoint ht.1
    ⟨vx, hvx.mono_set hsub, fun s hs ↦ hrepx s (hsub_Icc hs)⟩
    ⟨vy, hvy.mono_set hsub, fun s hs ↦ hrepy s (hsub_Icc hs)⟩
    (hl.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub_Icc hoss)

/-- **One-dimensional one-sided Filippov uniqueness on `[t₀, T]`.**
Under the hypotheses of `ODE.sq_sub_le_of_oneSided_filippov`, if `x t₀ = y t₀`, then `x` and `y`
agree everywhere on `Set.Icc t₀ T`. -/
theorem eqOn_of_oneSided_filippov {t₀ T : ℝ} (hT : t₀ ≤ T) {x y l : ℝ → ℝ}
    (hx : IsAbsolutelyContinuousOn x t₀ T) (hy : IsAbsolutelyContinuousOn y t₀ T)
    (hl : IntervalIntegrable l volume t₀ T)
    (hoss : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      (x t - y t) * (deriv x t - deriv y t) ≤ l t * (x t - y t) ^ 2)
    (hinit : x t₀ = y t₀) :
    Set.EqOn x y (Set.Icc t₀ T) := fun t ht ↦ by
  have hsq := sq_sub_le_of_oneSided_filippov hT hx hy hl hoss t ht
  rw [hinit, sub_self, zero_pow two_ne_zero, zero_mul] at hsq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- **Inverse-time one-sided Filippov stability bound.**
If `0 < t₀ ≤ T`, `x, y : ℝ → ℝ` are Bochner-integral absolutely continuous on `[t₀, T]`, and
`(x t - y t) * (deriv x t - deriv y t) ≤ (C / t) * (x t - y t) ^ 2` a.e. on `[t₀, T]`, then
`(x t - y t) ^ 2 ≤ (x t₀ - y t₀) ^ 2 * (t / t₀) ^ (2 * C)` for all `t ∈ [t₀, T]`. -/
theorem sq_sub_le_of_oneSided_invTime_filippov {t₀ T C : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    {x y : ℝ → ℝ} (hx : IsAbsolutelyContinuousOn x t₀ T) (hy : IsAbsolutelyContinuousOn y t₀ T)
    (hoss : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      (x t - y t) * (deriv x t - deriv y t) ≤ (C / t) * (x t - y t) ^ 2) :
    ∀ t ∈ Set.Icc t₀ T, (x t - y t) ^ 2 ≤ (x t₀ - y t₀) ^ 2 * (t / t₀) ^ (2 * C) := by
  have hl : IntervalIntegrable (fun t ↦ C / t) volume t₀ T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT]
      exact continuousOn_const.div continuousOn_id fun t ht ↦ (ht₀.trans_le ht.1).ne')
  intro t ht
  have hbd := sq_sub_le_of_oneSided_filippov hT hx hy hl hoss t ht
  have ht_pos : 0 < t := ht₀.trans_le ht.1
  have hint_eq : ∫ s in t₀..t, C / s = C * Real.log (t / t₀) := by
    rw [show (fun s ↦ C / s) = fun s ↦ C * s⁻¹ from funext fun s ↦ div_eq_mul_inv C s,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ht₀ ht_pos]
  rw [hint_eq, show 2 * (C * Real.log (t / t₀)) = Real.log (t / t₀) * (2 * C) by ring,
    ← Real.rpow_def_of_pos (div_pos ht_pos ht₀)] at hbd
  exact hbd

/-- **Inverse-time one-sided Filippov uniqueness on `[t₀, T]`.**
Under the inverse-time one-sided Filippov condition on `0 < t₀ ≤ T`, `x t₀ = y t₀` implies
`Set.EqOn x y (Set.Icc t₀ T)`. -/
theorem eqOn_of_oneSided_invTime_filippov {t₀ T C : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    {x y : ℝ → ℝ} (hx : IsAbsolutelyContinuousOn x t₀ T) (hy : IsAbsolutelyContinuousOn y t₀ T)
    (hoss : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      (x t - y t) * (deriv x t - deriv y t) ≤ (C / t) * (x t - y t) ^ 2)
    (hinit : x t₀ = y t₀) :
    Set.EqOn x y (Set.Icc t₀ T) := fun t ht ↦ by
  have hsq := sq_sub_le_of_oneSided_invTime_filippov ht₀ hT hx hy hoss t ht
  rw [hinit, sub_self, zero_pow two_ne_zero, zero_mul] at hsq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- **One-sided Filippov stability for finite-horizon 1D differential inclusion solutions.**
If `F : ℝ → ℝ → Set ℝ` satisfies `(x₁ - x₂) * (v₁ - v₂) ≤ l t * (x₁ - x₂) ^ 2` for a.e.
`t ∈ [t₀, T]` and all `v₁ ∈ F t x₁, v₂ ∈ F t x₂`, then any two finite-horizon solutions `x, y`
satisfy `(x t - y t) ^ 2 ≤ (x t₀ - y t₀) ^ 2 * Real.exp (2 * ∫ s in t₀..t, l s)` on `[t₀, T]`. -/
theorem sq_sub_le_of_isNonautDiffInclusionSolOn_oneSided {F : ℝ → ℝ → Set ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) {l x y : ℝ → ℝ} (hl : IntervalIntegrable l volume t₀ T)
    (hoss : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      ∀ x₁ x₂ : ℝ, ∀ v₁ ∈ F t x₁, ∀ v₂ ∈ F t x₂,
        (x₁ - x₂) * (v₁ - v₂) ≤ l t * (x₁ - x₂) ^ 2)
    (hx : IsNonautDiffInclusionSolOn F t₀ T x) (hy : IsNonautDiffInclusionSolOn F t₀ T y) :
    ∀ t ∈ Set.Icc t₀ T,
      (x t - y t) ^ 2 ≤ (x t₀ - y t₀) ^ 2 * Real.exp (2 * ∫ s in t₀..t, l s) := by
  have hderiv_oss : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      (x t - y t) * (deriv x t - deriv y t) ≤ l t * (x t - y t) ^ 2 := by
    filter_upwards [hx.ae_hasDerivAt_mem hT, hy.ae_hasDerivAt_mem hT, hoss] with
      t ⟨_, hxmem⟩ ⟨_, hymem⟩ ht
    exact ht (x t) (y t) (deriv x t) hxmem (deriv y t) hymem
  exact sq_sub_le_of_oneSided_filippov hT hx.isAbsolutelyContinuousOn
    hy.isAbsolutelyContinuousOn hl hderiv_oss

/-- **One-sided Filippov uniqueness for finite-horizon 1D differential inclusion solutions.** -/
theorem eqOn_of_isNonautDiffInclusionSolOn_oneSided {F : ℝ → ℝ → Set ℝ} {t₀ T : ℝ}
    (hT : t₀ ≤ T) {l x y : ℝ → ℝ} (hl : IntervalIntegrable l volume t₀ T)
    (hoss : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      ∀ x₁ x₂ : ℝ, ∀ v₁ ∈ F t x₁, ∀ v₂ ∈ F t x₂,
        (x₁ - x₂) * (v₁ - v₂) ≤ l t * (x₁ - x₂) ^ 2)
    (hx : IsNonautDiffInclusionSolOn F t₀ T x) (hy : IsNonautDiffInclusionSolOn F t₀ T y)
    (hinit : x t₀ = y t₀) :
    Set.EqOn x y (Set.Icc t₀ T) := fun t ht ↦ by
  have hsq := sq_sub_le_of_isNonautDiffInclusionSolOn_oneSided hT hl hoss hx hy t ht
  rw [hinit, sub_self, zero_pow two_ne_zero, zero_mul] at hsq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- **Global one-sided Filippov uniqueness for 1D differential inclusion solutions on `[t₀, ∞)`.**
-/
theorem eqOn_of_isNonautDiffInclusionSolFrom_oneSided {F : ℝ → ℝ → Set ℝ} {t₀ : ℝ}
    {l x y : ℝ → ℝ} (hl : ∀ T > t₀, IntervalIntegrable l volume t₀ T)
    (hoss : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      ∀ x₁ x₂ : ℝ, ∀ v₁ ∈ F t x₁, ∀ v₂ ∈ F t x₂,
        (x₁ - x₂) * (v₁ - v₂) ≤ l t * (x₁ - x₂) ^ 2)
    (hx : IsNonautDiffInclusionSolFrom F t₀ x) (hy : IsNonautDiffInclusionSolFrom F t₀ y)
    (hinit : x t₀ = y t₀) :
    Set.EqOn x y (Set.Ici t₀) := fun t ht ↦ by
  rcases ht.eq_or_lt with rfl | hlt
  · exact hinit
  · exact eqOn_of_isNonautDiffInclusionSolOn_oneSided hlt.le (hl t hlt) (hoss t hlt)
      (hx.2 t hlt) (hy.2 t hlt) hinit ⟨ht, le_rfl⟩

end OneSidedStability

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative witnesses separating `ODE.IsDeltaNonautDiffInclusionSolOn` from exact
solutions: on `[0, 1]`, `t ↦ (1 / 2) * t` is a `(1 / 2)`-solution of `F t x = {0}` that is
neither a `(1 / 4)`-solution nor an exact `0`-solution. -/
theorem exists_isDeltaNonautDiffInclusionSolOn_and_not :
    let F : ℝ → ℝ → Set ℝ := fun _ _ ↦ {0}
    let γ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t
    IsDeltaNonautDiffInclusionSolOn F (1 / 2) 0 1 γ ∧
      ¬ IsDeltaNonautDiffInclusionSolOn F (1 / 4) 0 1 γ ∧
      ¬ IsNonautDiffInclusionSolOn F 0 1 γ := by
  dsimp only
  have hrep : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * t = (1 / 2 : ℝ) * 0 + ∫ _ in (0 : ℝ)..t, (1 / 2 : ℝ) := fun t _ ↦ by
    simp [mul_comm]
  refine ⟨⟨⟨fun _ ↦ 1 / 2, intervalIntegrable_const, hrep⟩, fun _ ↦ 1 / 2,
    intervalIntegrable_const, hrep, Eventually.of_forall fun t ↦
      ⟨(1 / 2 : ℝ) * t, Metric.mem_closedBall_self (by norm_num), 0, rfl, by norm_num⟩⟩, ?_, ?_⟩
  · intro hsol
    obtain ⟨_, v, hv, hrep', hae⟩ := hsol
    have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (v t) t :=
      IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one hv hrep'
    have hne0 : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨fun h0 ↦ by
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Icc 0 1)) h0
      simp [Real.volume_Icc] at h1⟩
    obtain ⟨t, hdt, _, _, w, hw, hvw⟩ := (hderiv.and hae).exists
    rw [Set.mem_singleton_iff] at hw
    have hdt' : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
    rw [hdt.unique hdt', hw, sub_zero, Real.norm_eq_abs] at hvw
    norm_num at hvw
  · intro hsol
    have hne0 : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨fun h0 ↦ by
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Icc 0 1)) h0
      simp [Real.volume_Icc] at h1⟩
    obtain ⟨t, hdt, hmem⟩ := (hsol.ae_hasDerivAt_mem zero_le_one).exists
    rw [Set.mem_singleton_iff] at hmem
    have hdt' : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
    rw [hdt'.deriv] at hmem
    norm_num at hmem

/-- **Positive sliding-mode witness**: for the discontinuous Filippov right-hand side
`F t x = if x < 0 then {1} else if 0 < x then {-1} else Set.Icc (-1) 1`, `F` satisfies every
hypothesis of `ODE.exists_isNonautDiffInclusionSolFrom_filippov`, the sliding curve
`t ↦ max (1 - t) 0` is an exact global Filippov solution starting at `1`, and every global
solution starting at `1` agrees with `t ↦ max (1 - t) 0` on `[0, ∞)` by one-sided Filippov
uniqueness. -/
theorem exists_unique_isNonautDiffInclusionSolFrom_sliding1D :
    let F : ℝ → ℝ → Set ℝ :=
      fun _ x ↦ if x < 0 then {1} else if 0 < x then {-1} else Set.Icc (-1) 1
    let γ_slide : ℝ → ℝ := fun t ↦ max (1 - t) 0
    (∀ t ≥ (0 : ℝ), ∀ x, (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x)) ∧
    (∀ T > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ x w, w ∈ F t x → ‖w‖ ≤ M) ∧
    (∀ t ≥ (0 : ℝ), ∀ x : ℝ, ∀ ε > 0, ∃ η > 0,
      ∀ s ≥ (0 : ℝ), |s - t| < η → ∀ y, dist y x < η →
        ∀ w ∈ F s y, Metric.infDist w (F t x) < ε) ∧
    γ_slide 0 = 1 ∧
    IsNonautDiffInclusionSolFrom F 0 γ_slide ∧
    (∀ γ : ℝ → ℝ, IsNonautDiffInclusionSolFrom F 0 γ → γ 0 = 1 →
      Set.EqOn γ γ_slide (Set.Ici 0)) := by
  intro F γ_slide
  have hF_eq : ∀ t x, F t x = -setValuedSgn x := fun t x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [setValuedSgn_of_neg hx]; dsimp only [F]; rw [ite_eq_left hx]; simp
    · rw [setValuedSgn_zero]; dsimp only [F]; simp
    · rw [setValuedSgn_of_pos hx]; dsimp only [F]
      rw [ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]; simp
  have hF_mem : ∀ t x w, w ∈ F t x ↔ |w| ≤ 1 ∧ x * w = -|x| := fun t x w ↦ by
    rw [hF_eq t x, Set.mem_neg, mem_setValuedSgn_iff, abs_neg, mul_neg, neg_eq_iff_eq_neg]
  have hF_val : ∀ t ≥ (0 : ℝ), ∀ x, (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x) := by
    intro t _ x; rw [hF_eq t x]
    exact ⟨(isMarchaudMap_setValuedSgn.nonempty x).neg,
      (isMarchaudMap_setValuedSgn.isClosed_apply x).neg,
      (isMarchaudMap_setValuedSgn.convex x).neg⟩
  have hF_bdd : ∀ T > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ x w, w ∈ F t x → ‖w‖ ≤ M :=
    fun _ _ ↦ ⟨1, zero_le_one, fun t _ x w hw ↦ by
      rw [Real.norm_eq_abs]; exact ((hF_mem t x w).mp hw).1⟩
  have hF_usc : ∀ t ≥ (0 : ℝ), ∀ x : ℝ, ∀ ε > 0, ∃ η > 0,
      ∀ s ≥ (0 : ℝ), |s - t| < η → ∀ y, dist y x < η →
        ∀ w ∈ F s y, Metric.infDist w (F t x) < ε := by
    intro t _ x ε hε
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine ⟨-x, neg_pos.mpr hx, fun s _ _ y hy w hw ↦ ?_⟩
      have hy_neg : y < 0 := by rw [Real.dist_eq, abs_lt] at hy; linarith
      have hFx : F t x = {1} := by dsimp only [F]; rw [ite_eq_left hx]
      have hFy : F s y = {1} := by dsimp only [F]; rw [ite_eq_left hy_neg]
      rw [hFy, Set.mem_singleton_iff] at hw; rw [hFx, hw, Metric.infDist_singleton, dist_self]
      exact hε
    · refine ⟨1, one_pos, fun s _ _ y _ w hw ↦ ?_⟩
      have hF0 : F t 0 = Set.Icc (-1) 1 := by dsimp only [F]; simp
      have hw_mem : w ∈ F t 0 := by rw [hF0]; exact abs_le.mp ((hF_mem s y w).mp hw).1
      rw [Metric.infDist_zero_of_mem hw_mem]; exact hε
    · refine ⟨x, hx, fun s _ _ y hy w hw ↦ ?_⟩
      have hy_pos : 0 < y := by rw [Real.dist_eq, abs_lt] at hy; linarith
      have hFx : F t x = {-1} := by
        dsimp only [F]; rw [ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]
      have hFy : F s y = {-1} := by
        dsimp only [F]; rw [ite_eq_right (not_lt.mpr hy_pos.le), ite_eq_left hy_pos]
      rw [hFy, Set.mem_singleton_iff] at hw; rw [hFx, hw, Metric.infDist_singleton, dist_self]
      exact hε
  have hγ_init : γ_slide 0 = 1 := by simp [γ_slide]
  have hγ_cont : ContinuousOn γ_slide (Set.Ici 0) :=
    ((continuous_const.sub continuous_id).max continuous_const).continuousOn
  let v : ℝ → ℝ := fun s ↦ if s < 1 then -1 else 0
  have hv_meas : Measurable v :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hγ_sol : IsNonautDiffInclusionSolFrom F 0 γ_slide := by
    refine ⟨hγ_cont, fun T hT ↦ ?_⟩
    have hv_int : IntervalIntegrable v volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr <|
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          hv_meas.aestronglyMeasurable
          (Eventually.of_forall fun s ↦ by dsimp only [v]; split_ifs <;> norm_num)
    refine ⟨v, hv_int, fun t ht ↦ ?_, ?_⟩
    · rcases le_or_gt t 1 with ht1 | ht1
      · have hcongr : ∫ s in (0 : ℝ)..t, v s = ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [show ∀ᵐ s : ℝ, s ≠ 1 by simp [ae_iff, measure_singleton]]
            with s hsne hsmem
          rw [uIoc_of_le ht.1] at hsmem
          have hlt : s < 1 := lt_of_le_of_ne (hsmem.2.trans ht1) hsne
          exact ite_eq_left hlt
        rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hγ_init]
        simp only [γ_slide, max_eq_left (sub_nonneg.mpr ht1)]; ring
      · have hsub1 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc 0 T := by
          rw [uIcc_of_le zero_le_one, uIcc_of_le hT.le]
          exact Set.Icc_subset_Icc_right (ht1.le.trans ht.2)
        have hsub2 : Set.uIcc (1 : ℝ) t ⊆ Set.uIcc 0 T := by
          rw [uIcc_of_le ht1.le, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc zero_le_one ht.2
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hv_int.mono_set hsub1) (hv_int.mono_set hsub2)
        have hint1 : ∫ s in (0 : ℝ)..1, v s = -1 := by
          have hcongr : ∫ s in (0 : ℝ)..1, v s = ∫ _ in (0 : ℝ)..1, (-1 : ℝ) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [show ∀ᵐ s : ℝ, s ≠ 1 by simp [ae_iff, measure_singleton]]
              with s hsne hsmem
            rw [uIoc_of_le zero_le_one] at hsmem
            exact ite_eq_left (lt_of_le_of_ne hsmem.2 hsne)
          rw [hcongr]; simp
        have hint2 : ∫ s in (1 : ℝ)..t, v s = 0 := by
          have hcongr : ∫ s in (1 : ℝ)..t, v s = ∫ _ in (1 : ℝ)..t, (0 : ℝ) :=
            intervalIntegral.integral_congr (fun s hs ↦ by
              rw [uIcc_of_le ht1.le] at hs; exact ite_eq_right (not_lt.mpr hs.1))
          rw [hcongr]; simp
        rw [← hadj, hint1, hint2, add_zero, hγ_init]
        simp [γ_slide, max_eq_right (sub_nonpos.mpr ht1.le)]
    · filter_upwards with t
      rw [hF_mem t]
      rcases lt_or_ge t 1 with ht1 | ht1
      · simp only [v, ite_eq_left ht1, γ_slide, max_eq_left (sub_nonneg.mpr ht1.le),
          abs_of_pos (sub_pos.mpr ht1)]
        exact ⟨by norm_num, by ring⟩
      · simp only [v, ite_eq_right (not_lt.mpr ht1), γ_slide, max_eq_right (sub_nonpos.mpr ht1)]
        norm_num
  refine ⟨hF_val, hF_bdd, hF_usc, hγ_init, hγ_sol, fun γ hγ hinit ↦ ?_⟩
  refine eqOn_of_isNonautDiffInclusionSolFrom_oneSided (l := fun _ ↦ 0)
    (fun _ _ ↦ intervalIntegrable_const)
    (fun T _ ↦ Eventually.of_forall fun t x₁ x₂ v₁ hv₁ v₂ hv₂ ↦ ?_)
    hγ hγ_sol (by rw [hinit, hγ_init])
  obtain ⟨hv₁_abs, hx₁⟩ := (hF_mem t x₁ v₁).mp hv₁
  obtain ⟨hv₂_abs, hx₂⟩ := (hF_mem t x₂ v₂).mp hv₂
  have hcross₁ : -x₁ * v₂ ≤ |x₁| := by
    calc -x₁ * v₂ ≤ |-x₁ * v₂| := le_abs_self _
      _ = |x₁| * |v₂| := by rw [abs_mul, abs_neg]
      _ ≤ |x₁| * 1 := mul_le_mul_of_nonneg_left hv₂_abs (abs_nonneg _)
      _ = |x₁| := mul_one _
  have hcross₂ : -x₂ * v₁ ≤ |x₂| := by
    calc -x₂ * v₁ ≤ |-x₂ * v₁| := le_abs_self _
      _ = |x₂| * |v₁| := by rw [abs_mul, abs_neg]
      _ ≤ |x₂| * 1 := mul_le_mul_of_nonneg_left hv₁_abs (abs_nonneg _)
      _ = |x₂| := mul_one _
  calc (x₁ - x₂) * (v₁ - v₂)
      = (x₁ * v₁ - x₁ * v₂) + (x₂ * v₂ - x₂ * v₁) := by ring
    _ = (-|x₁| + -x₁ * v₂) + (-|x₂| + -x₂ * v₁) := by rw [hx₁, hx₂]; ring
    _ ≤ 0 := by linarith
    _ = 0 * (x₁ - x₂) ^ 2 := by ring

/-- **Inverse-time stability equality witness**: on `[1, 2]`, `x t = t` and `y t = 0` satisfy
the hypotheses of `ODE.sq_sub_le_of_oneSided_invTime_filippov` with `C = 1` and saturate the
algebraic growth bound `(x t - y t) ^ 2 ≤ (x 1 - y 1) ^ 2 * (t / 1) ^ (2 * 1)` with equality. -/
theorem sq_sub_le_of_oneSided_invTime_filippov_witness :
    let x : ℝ → ℝ := id
    let y : ℝ → ℝ := fun _ ↦ 0
    IsAbsolutelyContinuousOn x 1 2 ∧ IsAbsolutelyContinuousOn y 1 2 ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
        (x t - y t) * (deriv x t - deriv y t) ≤ (1 / t) * (x t - y t) ^ 2) ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2, (x t - y t) ^ 2 ≤ (x 1 - y 1) ^ 2 * (t / 1) ^ (2 * (1 : ℝ))) ∧
      (x 2 - y 2) ^ 2 = (x 1 - y 1) ^ 2 * ((2 : ℝ) / 1) ^ (2 * (1 : ℝ)) := by
  dsimp only
  have hx : IsAbsolutelyContinuousOn id 1 2 :=
    ⟨fun _ ↦ 1, intervalIntegrable_const, fun t _ ↦ by simp⟩
  have hy : IsAbsolutelyContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) 1 2 :=
    ⟨fun _ ↦ 0, intervalIntegrable_const, fun t _ ↦ by simp⟩
  have hoss : ∀ᵐ t ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      (id t - (0 : ℝ)) * (deriv id t - deriv (fun _ : ℝ ↦ (0 : ℝ)) t) ≤
        (1 / t) * (id t - (0 : ℝ)) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    have hdid : deriv id t = 1 := (hasDerivAt_id t).deriv
    simp only [id_eq, sub_zero, hdid, deriv_const']
    have heq : (1 / t) * t ^ 2 = t := by field_simp [ht_ne]
    linarith
  refine ⟨hx, hy, hoss,
    sq_sub_le_of_oneSided_invTime_filippov zero_lt_one one_le_two hx hy hoss, ?_⟩
  norm_num

/-- **Sharpness witness (non-uniqueness without one-sided Filippov dissipativity)**: the
repulsive inclusion `F t x = setValuedSgn x` violates every uniform one-sided bound
`(x₁ - x₂) * (v₁ - v₂) ≤ L * (x₁ - x₂) ^ 2` and admits two distinct global forward solutions
`γ₀ t = 0` and `γ₁ t = t` from `t₀ = 0` with `γ₀ 0 = γ₁ 0 = 0` yet `γ₀ 1 ≠ γ₁ 1`. -/
theorem exists_nonunique_isNonautDiffInclusionSolFrom_setValuedSgn :
    let F : ℝ → ℝ → Set ℝ := fun _ x ↦ setValuedSgn x
    let γ₀ : ℝ → ℝ := fun _ ↦ 0
    let γ₁ : ℝ → ℝ := id
    IsNonautDiffInclusionSolFrom F 0 γ₀ ∧ IsNonautDiffInclusionSolFrom F 0 γ₁ ∧
      γ₀ 0 = 0 ∧ γ₁ 0 = 0 ∧ γ₀ 1 ≠ γ₁ 1 ∧
      ∀ L : ℝ, ∃ x₁ x₂ v₁ v₂ : ℝ, v₁ ∈ F 0 x₁ ∧ v₂ ∈ F 0 x₂ ∧
        L * (x₁ - x₂) ^ 2 < (x₁ - x₂) * (v₁ - v₂) := by
  dsimp only
  refine ⟨⟨continuousOn_const, fun T _ ↦ ⟨fun _ ↦ 0, intervalIntegrable_const,
    fun _ _ ↦ by simp, Eventually.of_forall fun _ ↦ by simp⟩⟩, ?_, rfl, rfl, by norm_num, ?_⟩
  · refine ⟨continuous_id.continuousOn, fun T _ ↦ ⟨fun _ ↦ 1, intervalIntegrable_const,
      fun t _ ↦ by simp, ?_⟩⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton]] with t ht0 htmem
    have ht_pos : 0 < t := lt_of_le_of_ne htmem.1 ht0.symm
    simp [ht_pos]
  · intro L
    let x₁ : ℝ := (|L| + 2)⁻¹
    have hx₁ : 0 < x₁ := by positivity
    refine ⟨x₁, 0, 1, 0, by simp [hx₁], by simp, ?_⟩
    have h1 : L * x₁ ≤ |L| * x₁ := mul_le_mul_of_nonneg_right (le_abs_self L) hx₁.le
    have h2 : |L| * x₁ < 1 := by
      have hpos : 0 < |L| + 2 := by positivity
      calc |L| * x₁ < (|L| + 2) * x₁ := mul_lt_mul_of_pos_right (by linarith) hx₁
        _ = 1 := by dsimp only [x₁]; field_simp [hpos.ne']
    have h3 : L * (x₁ - 0) ^ 2 < (x₁ - 0) * (1 - 0) := by
      simpa only [sub_zero, mul_one, one_mul, sq, ← mul_assoc] using
        mul_lt_mul_of_pos_right (h1.trans_lt h2) hx₁
    exact h3

end Witnesses

end ODE
