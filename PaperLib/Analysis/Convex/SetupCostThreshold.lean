/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perturbed Monotonicity, Setup-Cost $(s, S)$ Thresholds, and Four-Region Convex Envelopes

General real-line convex analysis infrastructure for setup-cost minimization on compact intervals
and its envelope competition against concave non-decreasing reset costs:

1. **Perturbed monotonicity and Lipschitz oscillation**:
   - `Convex.monotoneOn_add_mul_of_deriv_ge_of_mul_le` and
     `Convex.monotoneOn_add_mul_of_deriv_ge_of_le_div`: a function `f` with derivative bounded below
     by `M` on `[a, b]` remains monotone after adding `lam * g` whenever `g` is `L`-Lipschitz on
     `[a, b]` and `lam * L ≤ M`, together with `Convex.continuousOn_add_mul_of_hasDerivWithinAt`.
   - `Convex.abs_le_mul_sub_add_abs_Icc` and `Convex.abs_le_mul_sub_add_abs_of_lipschitzOnWith`:
     pointwise uniform oscillation bound `|f x| ≤ L * (b - a) + |f y|` on `[a, b]`.
2. **Compact-interval $(s, S)$ setup-cost minimization**:
   - `Convex.setupOrderObj`, `Convex.setupOrderValue`, `Convex.reorderLevelSet`,
     `Convex.reorderLevel`, and `Convex.setupOrderTarget`.
   - For any continuous convex `G : ℝ → ℝ` on `[0, c]` (`0 ≤ c`) and fixed setup cost `K ≥ 0`,
     there exists a minimizer `S ∈ [0, c]` of `G`, and `s := reorderLevel G S K ∈ [0, S]` yields
     exact `(s, S)` optimality: `G` is antitone on `[0, s]`, satisfies `G s = G S + K` when
     `0 < s` (and `G S + K ≤ G z` on `[0, s]` when `G S + K ≤ G 0`), satisfies `G y ≤ G z + K`
     for all `s ≤ y ≤ z ≤ c`, attains `IsLeast` of `setupOrderObj G K x '' Icc x c` at
     `setupOrderTarget G S K x`, and renders `setupOrderValue G c K` continuous on `[0, c]`.
3. **Convex-vs-concave four-region envelope geometry**:
   - `Convex.noResetEnvelope`, `Convex.resetEnvelope`, `Convex.noResetZone`,
     `Convex.noResetLower`, `Convex.noResetReorder`, `Convex.noResetUpper`, and
     `Convex.resetEnvelopeMin`.
   - When `c₀ ≥ 0` and `R : ℝ → ℝ` is continuous, concave, and non-decreasing on `[0, c]`, the
     no-reset region `noResetZone` is a closed subinterval of `[0, c]` (empty or `[σ, σ']`),
     yielding exact four-region characterization of `min (resetEnvelope J₀ R x)
     (noResetEnvelope c₀ G c K x)` on `[0, c]` with ordered thresholds `0 ≤ σ ≤ s' ≤ Σ`
     (and `s' ≤ S` whenever `σ < s'`, plus `S ≤ σ'` whenever `noResetZone` is nonempty) and
     continuity of the composite envelope on `[0, c]`.
4. **Non-vacuity and sharpness witnesses**:
   - Concrete quadratic `G(z) = (z - 2)^2` on `[0, 6]` with `K = 1`, `c₀ = 0`, `J₀ = 2/3`, and
     `R(x) = (5/3) * x`, exhibiting all four nontrivial regions `[0, 1/5)`, `[1/5, 1)`, `[1, 5)`,
     and `[5, 6]` with `σ = 1/5`, `s = 1`, `S = 2`, and `Σ = 5`.
   - Boundary witness where `s = 0` and `G 0 < G S + K`, and a perturbed-monotonicity sharpness
     counterexample when `lam * L > M`.

## Main declarations

* Perturbed monotonicity and Lipschitz bounds: `Convex.continuousOn_add_mul_of_hasDerivWithinAt`,
  `Convex.monotoneOn_add_mul_of_deriv_ge_of_mul_le`,
  `Convex.monotoneOn_add_mul_of_deriv_ge_of_le_div`,
  `Convex.monotoneOn_add_mul_of_deriv_ge_of_eq_div`, `Convex.abs_le_mul_sub_add_abs_Icc`,
  `Convex.abs_le_mul_sub_add_abs_of_lipschitzOnWith`.
* Compact-interval `(s, S)` setup-cost minimization: `Convex.setupOrderObj`,
  `Convex.setupOrderValue`, `Convex.reorderLevelSet`, `Convex.reorderLevel`,
  `Convex.setupOrderTarget`, `Convex.exists_isLeast_image_Icc`,
  `Convex.reorderLevel_mem_Icc`, `Convex.apply_reorderLevel_le`,
  `Convex.apply_reorderLevel_eq_of_pos`, `Convex.apply_reorderLevel_eq_of_le_zero`,
  `Convex.antitoneOn_Icc_of_isLeast`, `Convex.monotoneOn_Icc_of_isLeast`,
  `Convex.antitoneOn_Icc_reorderLevel`, `Convex.add_lt_of_mem_Ico_reorderLevel`,
  `Convex.add_le_of_mem_Icc_reorderLevel`, `Convex.le_add_of_reorderLevel_le`,
  `Convex.isLeast_setupOrderObj_of_lt_reorderLevel`,
  `Convex.isLeast_setupOrderObj_of_reorderLevel_le`, `Convex.isLeast_setupOrderObj_target`,
  `Convex.setupOrderValue_eq_ite`, `Convex.continuousOn_setupOrderValue`.
* Four-region envelope geometry: `Convex.noResetEnvelope`, `Convex.resetEnvelope`,
  `Convex.noResetZone`, `Convex.noResetLower`, `Convex.noResetReorder`, `Convex.noResetUpper`,
  `Convex.resetEnvelopeMin`, `Convex.antitoneOn_noResetEnvelope_sub_resetEnvelope`,
  `Convex.convexOn_noResetEnvelope_sub_resetEnvelope`, `Convex.continuousOn_noResetEnvelope`,
  `Convex.continuousOn_resetEnvelopeMin`, `Convex.isClosed_noResetZone`,
  `Convex.ordConnected_noResetZone`, `Convex.noResetZone_eq_Icc_of_nonempty`,
  `Convex.noResetLower_nonneg`, `Convex.noResetLower_le_noResetReorder`,
  `Convex.noResetReorder_le_noResetUpper`, `Convex.minimizer_le_sSup_noResetZone`,
  `Convex.noResetReorder_le_minimizer_of_lt`, `Convex.resetEnvelopeMin_eq_of_lt_noResetLower`,
  `Convex.resetEnvelopeMin_eq_of_mem_Ico_reorder`,
  `Convex.resetEnvelopeMin_eq_of_mem_Ico_upper`,
  `Convex.resetEnvelopeMin_eq_of_noResetUpper_le`.
* Witnesses: `Convex.setupOrder_quadratic_witness`, `Convex.setupOrder_zeroReorder_witness`,
  `Convex.not_monotoneOn_add_mul_sharpness_witness`.
-/

@[expose] public section

namespace Convex

open Set

/-! ### 1. Perturbed Monotonicity and Lipschitz Endpoint Oscillation -/

section PerturbedMonotonicity

/-- A function `f + lam • g` is continuous on `[a, b]` when `f` has a derivative within `[a, b]`
at every point of `[a, b]` and `g` is `L`-Lipschitz on `[a, b]`. -/
theorem continuousOn_add_mul_of_hasDerivWithinAt {a b L lam : ℝ} {f f' g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hL : 0 ≤ L)
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|) :
    ContinuousOn (fun x ↦ f x + lam * g x) (Icc a b) := by
  have hf_cont : ContinuousOn f (Icc a b) := fun x hx ↦ (hf x hx).continuousWithinAt
  have hg_lip : LipschitzOnWith (Real.toNNReal L) g (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hg x hx y hy
  exact hf_cont.add (continuousOn_const.mul hg_lip.continuousOn)

/-- If `f` has derivative within `[a, b]` bounded below by `M`, `g` is `L`-Lipschitz on `[a, b]`,
and `0 ≤ lam` with `lam * L ≤ M`, then `x ↦ f x + lam * g x` is monotone on `[a, b]`. -/
theorem monotoneOn_add_mul_of_deriv_ge_of_mul_le {a b M L lam : ℝ} {f f' g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf'_ge : ∀ x ∈ Icc a b, M ≤ f' x)
    (hlam : 0 ≤ lam) (hlamL : lam * L ≤ M)
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|) :
    MonotoneOn (fun x ↦ f x + lam * g x) (Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hf_cont : ContinuousOn f (Icc x y) :=
    fun z hz ↦ (hf z (hsub hz)).continuousWithinAt.mono hsub
  have hf_diff : ∀ z ∈ Ioo x y, HasDerivAt f (f' z) z := by
    intro z hz
    have hnhds : Icc a b ∈ nhds z :=
      Icc_mem_nhds (lt_of_le_of_lt hx.1 hz.1) (lt_of_lt_of_le hz.2 hy.2)
    exact (hf z (hsub (Ioo_subset_Icc_self hz))).hasDerivAt hnhds
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hf_cont hf_diff
  have hf_inc : M * (y - x) ≤ f y - f x := by
    have hMξ : M ≤ (f y - f x) / (y - x) := hslope ▸ hf'_ge ξ (hsub (Ioo_subset_Icc_self hξ))
    exact (le_div_iff₀ (sub_pos.2 hlt)).1 hMξ
  have hg_lip : |g y - g x| ≤ L * (y - x) := by
    have h := hg y hy x hx
    rwa [abs_of_nonneg (sub_nonneg.2 hxy)] at h
  have hg_lower : -(L * (y - x)) ≤ g y - g x := (abs_le.1 hg_lip).1
  have hstep : 0 ≤ (M - lam * L) * (y - x) := mul_nonneg (sub_nonneg.2 hlamL) (sub_nonneg.2 hxy)
  have hcomb : (M - lam * L) * (y - x) ≤ (f y - f x) + lam * (g y - g x) := by
    have hmul : -(lam * (L * (y - x))) ≤ lam * (g y - g x) := by
      have := mul_le_mul_of_nonneg_left hg_lower hlam
      linarith
    linarith
  linarith

/-- Quotient-form corollary of `monotoneOn_add_mul_of_deriv_ge_of_mul_le` for `0 < L` and
`0 ≤ lam ≤ M / L`. -/
theorem monotoneOn_add_mul_of_deriv_ge_of_le_div {a b M L lam : ℝ} {f f' g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf'_ge : ∀ x ∈ Icc a b, M ≤ f' x)
    (hL : 0 < L) (hlam : 0 ≤ lam) (hlam_div : lam ≤ M / L)
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|) :
    MonotoneOn (fun x ↦ f x + lam * g x) (Icc a b) :=
  monotoneOn_add_mul_of_deriv_ge_of_mul_le hf hf'_ge hlam ((le_div_iff₀ hL).1 hlam_div) hg

/-- Boundary-case corollary of `monotoneOn_add_mul_of_deriv_ge_of_le_div` at `lam = M / L`. -/
theorem monotoneOn_add_mul_of_deriv_ge_of_eq_div {a b M L : ℝ} {f f' g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf'_ge : ∀ x ∈ Icc a b, M ≤ f' x)
    (hM : 0 ≤ M) (hL : 0 < L)
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|) :
    MonotoneOn (fun x ↦ f x + (M / L) * g x) (Icc a b) :=
  monotoneOn_add_mul_of_deriv_ge_of_le_div hf hf'_ge hL (div_nonneg hM hL.le) le_rfl hg

/-- Uniform oscillation bound on `[a, b]` for a function satisfying an `L`-Lipschitz estimate on
`[a, b]`. -/
theorem abs_le_mul_sub_add_abs_Icc {a b L x y : ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x| ≤ L * (b - a) + |f y| := by
  have hxy : |x - y| ≤ b - a := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have h1 : |f x| ≤ |f x - f y| + |f y| := by
    have := abs_add_le (f x - f y) (f y)
    rwa [sub_add_cancel] at this
  have h2 : |f x - f y| ≤ L * |x - y| := hf x hx y hy
  have h3 : L * |x - y| ≤ L * (b - a) := mul_le_mul_of_nonneg_left hxy hL
  linarith

/-- `LipschitzOnWith` specialization of `abs_le_mul_sub_add_abs_Icc`. -/
theorem abs_le_mul_sub_add_abs_of_lipschitzOnWith {a b x y : ℝ} {L : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x| ≤ (L : ℝ) * (b - a) + |f y| := by
  refine abs_le_mul_sub_add_abs_Icc L.coe_nonneg (fun u hu v hv ↦ ?_) hx hy
  simpa [Real.dist_eq] using hf.dist_le_mul u hu v hv

end PerturbedMonotonicity

/-! ### 2. Compact-Interval `(s, S)` Setup-Cost Minimization -/

section SetupCostMinimization

/-- Setup-cost order objective: base cost `G z` plus fixed setup cost `K` whenever `x < z`. -/
noncomputable def setupOrderObj (G : ℝ → ℝ) (K x z : ℝ) : ℝ :=
  G z + if x < z then K else 0

/-- Definitional expansion of `Convex.setupOrderObj`. -/
theorem setupOrderObj_def (G : ℝ → ℝ) (K x z : ℝ) :
    setupOrderObj G K x z = G z + if x < z then K else 0 := rfl

/-- At `z = x`, no setup cost is incurred. -/
@[simp]
theorem setupOrderObj_self (G : ℝ → ℝ) (K x : ℝ) :
    setupOrderObj G K x x = G x := by
  simp [setupOrderObj]

/-- For `x < z`, the setup cost `K` is added to `G z`. -/
@[simp]
theorem setupOrderObj_of_lt {G : ℝ → ℝ} {K x z : ℝ} (hxz : x < z) :
    setupOrderObj G K x z = G z + K := by
  simp [setupOrderObj, hxz]

/-- For `z ≤ x`, no setup cost is incurred. -/
@[simp]
theorem setupOrderObj_of_le {G : ℝ → ℝ} {K x z : ℝ} (hzx : z ≤ x) :
    setupOrderObj G K x z = G z := by
  simp [setupOrderObj, not_lt.2 hzx]

/-- With zero setup cost `K = 0`, `setupOrderObj` reduces to `G`. -/
@[simp]
theorem setupOrderObj_zero_cost (G : ℝ → ℝ) (x z : ℝ) :
    setupOrderObj G 0 x z = G z := by
  simp [setupOrderObj]

/-- Optimal setup-cost order value over target levels `z ∈ [x, c]`. -/
noncomputable def setupOrderValue (G : ℝ → ℝ) (c K x : ℝ) : ℝ :=
  sInf (setupOrderObj G K x '' Icc x c)

/-- Definitional expansion of `Convex.setupOrderValue`. -/
theorem setupOrderValue_def (G : ℝ → ℝ) (c K x : ℝ) :
    setupOrderValue G c K x = sInf (setupOrderObj G K x '' Icc x c) := rfl

/-- At the upper boundary `x = c`, the only feasible target is `c` itself. -/
@[simp]
theorem setupOrderValue_self (G : ℝ → ℝ) (c K : ℝ) :
    setupOrderValue G c K c = G c := by
  simp [setupOrderValue]

/-- Sublevel set `{z ∈ [0, S] | G z ≤ G S + K}` defining the reorder threshold `s`. -/
def reorderLevelSet (G : ℝ → ℝ) (S K : ℝ) : Set ℝ :=
  {z ∈ Icc 0 S | G z ≤ G S + K}

/-- Membership characterization of `Convex.reorderLevelSet`. -/
@[simp]
theorem mem_reorderLevelSet {G : ℝ → ℝ} {S K z : ℝ} :
    z ∈ reorderLevelSet G S K ↔ z ∈ Icc 0 S ∧ G z ≤ G S + K := Iff.rfl

/-- Canonical reorder threshold `s := sInf {z ∈ [0, S] | G z ≤ G S + K}`. -/
noncomputable def reorderLevel (G : ℝ → ℝ) (S K : ℝ) : ℝ :=
  sInf (reorderLevelSet G S K)

/-- Definitional expansion of `Convex.reorderLevel`. -/
theorem reorderLevel_def (G : ℝ → ℝ) (S K : ℝ) :
    reorderLevel G S K = sInf (reorderLevelSet G S K) := rfl

/-- When `S = 0` and `0 ≤ K`, the reorder threshold is `0`. -/
@[simp]
theorem reorderLevel_zero {G : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) :
    reorderLevel G 0 K = 0 := by
  have hset : reorderLevelSet G 0 K = {0} := by
    ext z
    simp only [mem_reorderLevelSet, Icc_self, mem_singleton_iff]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, le_add_of_nonneg_right hK⟩
  rw [reorderLevel, hset, csInf_singleton]

/-- Canonical `(s, S)` order-up-to target level: order up to `S` if `x < reorderLevel G S K`, else
stay at `x`. -/
noncomputable def setupOrderTarget (G : ℝ → ℝ) (S K x : ℝ) : ℝ :=
  if x < reorderLevel G S K then S else x

/-- Definitional expansion of `Convex.setupOrderTarget`. -/
theorem setupOrderTarget_def (G : ℝ → ℝ) (S K x : ℝ) :
    setupOrderTarget G S K x = if x < reorderLevel G S K then S else x := rfl

/-- Below the reorder level, the target is `S`. -/
@[simp]
theorem setupOrderTarget_of_lt {G : ℝ → ℝ} {S K x : ℝ} (hx : x < reorderLevel G S K) :
    setupOrderTarget G S K x = S := by
  simp [setupOrderTarget, hx]

/-- At or above the reorder level, the target is `x`. -/
@[simp]
theorem setupOrderTarget_of_le {G : ℝ → ℝ} {S K x : ℝ} (hx : reorderLevel G S K ≤ x) :
    setupOrderTarget G S K x = x := by
  simp [setupOrderTarget, not_lt.2 hx]

/-- Every continuous function on `[0, c]` (`0 ≤ c`) attains its minimum at some `S ∈ [0, c]`. -/
theorem exists_isLeast_image_Icc {c : ℝ} {G : ℝ → ℝ} (hc : 0 ≤ c)
    (hG_cont : ContinuousOn G (Icc 0 c)) :
    ∃ S ∈ Icc 0 c, IsLeast (G '' Icc 0 c) (G S) := by
  obtain ⟨S, hS_mem, hS_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hc) hG_cont
  refine ⟨S, hS_mem, ⟨S, hS_mem, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hS_min hz

/-- For a continuous function `G` on `[0, c]` with minimizer `S ∈ [0, c]` and `0 ≤ K`, the set
`reorderLevelSet G S K` is closed and nonempty, and its infimum `reorderLevel G S K` lies in
`reorderLevelSet G S K`. -/
theorem reorderLevel_mem_reorderLevelSet {c S K : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c)) :
    reorderLevel G S K ∈ reorderLevelSet G S K := by
  have hsub : Icc 0 S ⊆ Icc 0 c := Icc_subset_Icc_right hS.2
  have hclosed : IsClosed (reorderLevelSet G S K) := by
    have hcontS : ContinuousOn G (Icc 0 S) := hG_cont.mono hsub
    have heq : reorderLevelSet G S K = Icc 0 S ∩ G ⁻¹' Iic (G S + K) := by
      ext z; simp [reorderLevelSet]
    rw [heq]
    exact hcontS.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : (reorderLevelSet G S K).Nonempty :=
    ⟨S, ⟨hS.1, le_rfl⟩, le_add_of_nonneg_right hK⟩
  have hbdd : BddBelow (reorderLevelSet G S K) := ⟨0, fun z hz ↦ hz.1.1⟩
  exact hclosed.csInf_mem hne hbdd

/-- The reorder level `s = reorderLevel G S K` lies in `[0, S]`. -/
theorem reorderLevel_mem_Icc {c S K : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c)) :
    reorderLevel G S K ∈ Icc 0 S :=
  (reorderLevel_mem_reorderLevelSet hS hK hG_cont).1

/-- At the reorder level, `G (reorderLevel G S K) ≤ G S + K`. -/
theorem apply_reorderLevel_le {c S K : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c)) :
    G (reorderLevel G S K) ≤ G S + K :=
  (reorderLevel_mem_reorderLevelSet hS hK hG_cont).2

/-- Strictly below `reorderLevel G S K` in `[0, S]`, `G z > G S + K`. -/
theorem add_lt_of_mem_Ico_reorderLevel {c S K z : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hz : z ∈ Ico 0 (reorderLevel G S K)) :
    G S + K < G z := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  by_contra hle
  push Not at hle
  have hz_mem : z ∈ reorderLevelSet G S K := ⟨⟨hz.1, hz.2.le.trans hs_mem.2⟩, hle⟩
  have hbdd : BddBelow (reorderLevelSet G S K) := ⟨0, fun u hu ↦ hu.1.1⟩
  exact (not_le_of_gt hz.2) (csInf_le hbdd hz_mem)

/-- Whenever `0 < reorderLevel G S K`, continuity forces exact equality
`G (reorderLevel G S K) = G S + K`. -/
theorem apply_reorderLevel_eq_of_pos {c S K : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hs_pos : 0 < reorderLevel G S K) :
    G (reorderLevel G S K) = G S + K := by
  set s := reorderLevel G S K
  have hs_mem : s ∈ Icc 0 S := reorderLevel_mem_Icc hS hK hG_cont
  have hle : G s ≤ G S + K := apply_reorderLevel_le hS hK hG_cont
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hcont_at : ContinuousWithinAt G (Icc 0 c) s := hG_cont s ⟨hs_mem.1, hs_mem.2.trans hS.2⟩
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (G S + K - G s) (sub_pos.2 hlt)
  set z := max 0 (s - δ / 2)
  have hz_lt_s : z < s := max_lt hs_pos (by linarith)
  have hz_mem_Icc : z ∈ Icc 0 c := ⟨le_max_left _ _, hz_lt_s.le.trans (hs_mem.2.trans hS.2)⟩
  have hz_dist : dist z s < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hz_lt_s)]
    have : s - δ / 2 ≤ z := le_max_right _ _
    linarith
  have hz_lt : G z < G S + K := by
    have h := hδ hz_mem_Icc hz_dist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).2]
  have hz_gt : G S + K < G z :=
    add_lt_of_mem_Ico_reorderLevel hS hK hG_cont ⟨le_max_left _ _, hz_lt_s⟩
  exact (not_lt_of_gt hz_gt) hz_lt

/-- Whenever `G S + K ≤ G 0`, `G (reorderLevel G S K) = G S + K` unconditionally (including the
case `reorderLevel G S K = 0`). -/
theorem apply_reorderLevel_eq_of_le_zero {c S K : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (h0 : G S + K ≤ G 0) :
    G (reorderLevel G S K) = G S + K := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  rcases eq_or_lt_of_le hs_mem.1 with hzero | hpos
  · exact le_antisymm (apply_reorderLevel_le hS hK hG_cont) (hzero ▸ h0)
  · exact apply_reorderLevel_eq_of_pos hS hK hG_cont hpos

/-- For `z ∈ [0, reorderLevel G S K]` and `G S + K ≤ G 0`, we have `G S + K ≤ G z`. -/
theorem add_le_of_mem_Icc_reorderLevel {c S K z : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (h0 : G S + K ≤ G 0) (hz : z ∈ Icc 0 (reorderLevel G S K)) :
    G S + K ≤ G z := by
  rcases eq_or_lt_of_le hz.2 with rfl | hlt
  · exact (apply_reorderLevel_eq_of_le_zero hS hK hG_cont h0).ge
  · exact (add_lt_of_mem_Ico_reorderLevel hS hK hG_cont ⟨hz.1, hlt⟩).le

/-- Convexity implies `G` is antitone on `[0, S]` for any minimizer `S ∈ [0, c]` of `G` on
`[0, c]`. -/
theorem antitoneOn_Icc_of_isLeast {c S : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) :
    AntitoneOn G (Icc 0 S) := by
  intro z₁ hz₁ z₂ hz₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hz₂.2 with rfl | h2S
  · exact hS_min.2 ⟨z₁, ⟨hz₁.1, hz₁.2.trans hS.2⟩, rfl⟩
  have hdenom : 0 < S - z₁ := by linarith
  set a : ℝ := (S - z₂) / (S - z₁)
  set b : ℝ := (z₂ - z₁) / (S - z₁)
  have ha : 0 ≤ a := div_nonneg (by linarith) hdenom.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hdenom.le
  have hab : a + b = 1 := by
    dsimp [a, b]; field_simp; ring
  have hcomb : a * z₁ + b * S = z₂ := by
    dsimp [a, b]; field_simp; ring
  have hconv := hG_conv.2 ⟨hz₁.1, hz₁.2.trans hS.2⟩ hS ha hb hab
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hconv
  have hGS_le : G S ≤ G z₁ := hS_min.2 ⟨z₁, ⟨hz₁.1, hz₁.2.trans hS.2⟩, rfl⟩
  have hbGS : b * G S ≤ b * G z₁ := mul_le_mul_of_nonneg_left hGS_le hb
  have hsum : a * G z₁ + b * G z₁ = G z₁ := by
    calc a * G z₁ + b * G z₁ = (a + b) * G z₁ := by ring
      _ = G z₁ := by rw [hab, one_mul]
  linarith

/-- Convexity implies `G` is monotone on `[S, c]` for any minimizer `S ∈ [0, c]` of `G` on
`[0, c]`. -/
theorem monotoneOn_Icc_of_isLeast {c S : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) :
    MonotoneOn G (Icc S c) := by
  intro z₁ hz₁ z₂ hz₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hz₁.1 with rfl | hS1
  · exact hS_min.2 ⟨z₂, ⟨hS.1.trans hz₂.1, hz₂.2⟩, rfl⟩
  have hdenom : 0 < z₂ - S := by linarith
  set a : ℝ := (z₂ - z₁) / (z₂ - S)
  set b : ℝ := (z₁ - S) / (z₂ - S)
  have ha : 0 ≤ a := div_nonneg (by linarith) hdenom.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hdenom.le
  have hab : a + b = 1 := by
    dsimp [a, b]; field_simp; ring
  have hcomb : a * S + b * z₂ = z₁ := by
    dsimp [a, b]; field_simp; ring
  have hconv := hG_conv.2 hS ⟨hS.1.trans hz₂.1, hz₂.2⟩ ha hb hab
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hconv
  have hGS_le : G S ≤ G z₂ := hS_min.2 ⟨z₂, ⟨hS.1.trans hz₂.1, hz₂.2⟩, rfl⟩
  have haGS : a * G S ≤ a * G z₂ := mul_le_mul_of_nonneg_left hGS_le ha
  have hsum : a * G z₂ + b * G z₂ = G z₂ := by
    calc a * G z₂ + b * G z₂ = (a + b) * G z₂ := by ring
      _ = G z₂ := by rw [hab, one_mul]
  linarith

/-- `G` is antitone on `[0, reorderLevel G S K]`. -/
theorem antitoneOn_Icc_reorderLevel {c S K : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) :
    AntitoneOn G (Icc 0 (reorderLevel G S K)) :=
  (antitoneOn_Icc_of_isLeast hS hS_min hG_conv).mono
    (Icc_subset_Icc_right (reorderLevel_mem_Icc hS hK hG_cont).2)

/-- For all `reorderLevel G S K ≤ y ≤ z ≤ c`, `G y ≤ G z + K`. -/
theorem le_add_of_reorderLevel_le {c S K y z : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G)
    (hy : y ∈ Icc (reorderLevel G S K) c) (hz : z ∈ Icc y c) :
    G y ≤ G z + K := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  by_cases hyS : y ≤ S
  · have hGy : G y ≤ G (reorderLevel G S K) :=
      antitoneOn_Icc_of_isLeast hS hS_min hG_conv hs_mem ⟨hs_mem.1.trans hy.1, hyS⟩ hy.1
    have hGs : G (reorderLevel G S K) ≤ G S + K := apply_reorderLevel_le hS hK hG_cont
    have hGS : G S ≤ G z := hS_min.2 ⟨z, ⟨hs_mem.1.trans (hy.1.trans hz.1), hz.2⟩, rfl⟩
    linarith
  · push Not at hyS
    have hGy : G y ≤ G z :=
      monotoneOn_Icc_of_isLeast hS hS_min hG_conv ⟨hyS.le, hy.2⟩ ⟨hyS.le.trans hz.1, hz.2⟩ hz.1
    linarith

/-- Below `reorderLevel G S K`, ordering up to `S` achieves the exact minimum `G S + K` of
`setupOrderObj G K x` on `[x, c]`. -/
theorem isLeast_setupOrderObj_of_lt_reorderLevel {c S K x : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hx : x ∈ Ico 0 (reorderLevel G S K)) :
    IsLeast (setupOrderObj G K x '' Icc x c) (G S + K) := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  have hxS : x < S := lt_of_lt_of_le hx.2 hs_mem.2
  refine ⟨⟨S, ⟨hxS.le, hS.2⟩, by simp [hxS]⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hlt
  · rw [setupOrderObj_self]
    exact (add_lt_of_mem_Ico_reorderLevel hS hK hG_cont hx).le
  · rw [setupOrderObj_of_lt hlt]
    have hGS : G S ≤ G z := hS_min.2 ⟨z, ⟨hx.1.trans hz.1, hz.2⟩, rfl⟩
    linarith

/-- At or above `reorderLevel G S K`, ordering nothing (`z = x`) achieves the exact minimum `G x`
of `setupOrderObj G K x` on `[x, c]`. -/
theorem isLeast_setupOrderObj_of_reorderLevel_le {c S K x : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G)
    (hx : x ∈ Icc (reorderLevel G S K) c) :
    IsLeast (setupOrderObj G K x '' Icc x c) (G x) := by
  refine ⟨⟨x, ⟨le_rfl, hx.2⟩, setupOrderObj_self G K x⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hlt
  · rw [setupOrderObj_self]
  · rw [setupOrderObj_of_lt hlt]
    exact le_add_of_reorderLevel_le hS hS_min hK hG_cont hG_conv hx hz

/-- Unified `(s, S)` attainment: for every `x ∈ [0, c]`, `setupOrderTarget G S K x` lies in
`[x, c]` and attains `IsLeast` of `setupOrderObj G K x '' Icc x c`. -/
theorem isLeast_setupOrderObj_target {c S K x : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hx : x ∈ Icc 0 c) :
    setupOrderTarget G S K x ∈ Icc x c ∧
      IsLeast (setupOrderObj G K x '' Icc x c)
        (setupOrderObj G K x (setupOrderTarget G S K x)) := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  by_cases hlt : x < reorderLevel G S K
  · have hxS : x < S := lt_of_lt_of_le hlt hs_mem.2
    rw [setupOrderTarget_of_lt hlt, setupOrderObj_of_lt hxS]
    exact ⟨⟨hxS.le, hS.2⟩,
      isLeast_setupOrderObj_of_lt_reorderLevel hS hS_min hK hG_cont ⟨hx.1, hlt⟩⟩
  · push Not at hlt
    rw [setupOrderTarget_of_le hlt, setupOrderObj_self]
    exact ⟨⟨le_rfl, hx.2⟩,
      isLeast_setupOrderObj_of_reorderLevel_le hS hS_min hK hG_cont hG_conv ⟨hlt, hx.2⟩⟩

/-- Closed-form formula for `setupOrderValue G c K x` on `[0, c]`. -/
theorem setupOrderValue_eq_ite {c S K x : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hx : x ∈ Icc 0 c) :
    setupOrderValue G c K x = if x < reorderLevel G S K then G S + K else G x := by
  by_cases hlt : x < reorderLevel G S K
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hlt h)]
    exact (isLeast_setupOrderObj_of_lt_reorderLevel hS hS_min hK hG_cont ⟨hx.1, hlt⟩).csInf_eq
  · push Not at hlt
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h (not_lt.2 hlt))]
    exact (isLeast_setupOrderObj_of_reorderLevel_le hS hS_min hK hG_cont hG_conv
      ⟨hlt, hx.2⟩).csInf_eq

/-- For `x ∈ [0, reorderLevel G S K]`, `setupOrderValue G c K x = G S + K` whenever
`0 < reorderLevel G S K`. -/
theorem setupOrderValue_eq_add_on_Icc {c S K x : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G)
    (hs_pos : 0 < reorderLevel G S K) (hx : x ∈ Icc 0 (reorderLevel G S K)) :
    setupOrderValue G c K x = G S + K := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  rw [setupOrderValue_eq_ite hS hS_min hK hG_cont hG_conv ⟨hx.1, hx.2.trans (hs_mem.2.trans hS.2)⟩]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp [apply_reorderLevel_eq_of_pos hS hK hG_cont hs_pos]
  · simp [hlt]

/-- For `x ∈ [reorderLevel G S K, c]`, `setupOrderValue G c K x = G x`. -/
theorem setupOrderValue_eq_apply_on_Icc {c S K x : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hx : x ∈ Icc (reorderLevel G S K) c) :
    setupOrderValue G c K x = G x := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  rw [setupOrderValue_eq_ite hS hS_min hK hG_cont hG_conv ⟨hs_mem.1.trans hx.1, hx.2⟩]
  simp [not_lt.2 hx.1]

/-- `setupOrderValue G c K` is continuous on `[0, c]`. -/
theorem continuousOn_setupOrderValue {c S K : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) :
    ContinuousOn (setupOrderValue G c K) (Icc 0 c) := by
  set s := reorderLevel G S K with hs_def
  have hs_mem : s ∈ Icc 0 S := reorderLevel_mem_Icc hS hK hG_cont
  have hs_c : s ≤ c := hs_mem.2.trans hS.2
  rcases eq_or_lt_of_le hs_mem.1 with hzero | hpos
  · refine hG_cont.congr fun x hx ↦ ?_
    have hx' : x ∈ Icc (reorderLevel G S K) c := ⟨by linarith [hx.1], hx.2⟩
    exact setupOrderValue_eq_apply_on_Icc hS hS_min hK hG_cont hG_conv hx'
  · have hleft : ContinuousOn (setupOrderValue G c K) (Icc 0 s) :=
      continuousOn_const.congr fun x hx ↦
        setupOrderValue_eq_add_on_Icc hS hS_min hK hG_cont hG_conv hpos hx
    have hright : ContinuousOn (setupOrderValue G c K) (Icc s c) :=
      (hG_cont.mono (Icc_subset_Icc_left hs_mem.1)).congr fun x hx ↦
        setupOrderValue_eq_apply_on_Icc hS hS_min hK hG_cont hG_conv hx
    have hunion : Icc 0 s ∪ Icc s c = Icc 0 c := Icc_union_Icc_eq_Icc hs_mem.1 hs_c
    rw [← hunion]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

end SetupCostMinimization

/-! ### 3. Convex-vs-Concave Four-Region Envelope Geometry -/

section FourRegionEnvelope

/-- No-reset value envelope `setupOrderValue G c K x - c₀ * x`. -/
noncomputable def noResetEnvelope (c₀ : ℝ) (G : ℝ → ℝ) (c K x : ℝ) : ℝ :=
  setupOrderValue G c K x - c₀ * x

/-- Definitional expansion of `Convex.noResetEnvelope`. -/
theorem noResetEnvelope_def (c₀ : ℝ) (G : ℝ → ℝ) (c K x : ℝ) :
    noResetEnvelope c₀ G c K x = setupOrderValue G c K x - c₀ * x := rfl

/-- Reset value envelope `J₀ + R x`. -/
def resetEnvelope (J₀ : ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  J₀ + R x

/-- Definitional expansion of `Convex.resetEnvelope`. -/
@[simp]
theorem resetEnvelope_def (J₀ : ℝ) (R : ℝ → ℝ) (x : ℝ) :
    resetEnvelope J₀ R x = J₀ + R x := rfl

/-- Composite envelope `min (resetEnvelope J₀ R x) (noResetEnvelope c₀ G c K x)`. -/
noncomputable def resetEnvelopeMin (c₀ : ℝ) (G : ℝ → ℝ) (c K J₀ : ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  min (resetEnvelope J₀ R x) (noResetEnvelope c₀ G c K x)

/-- Definitional expansion of `Convex.resetEnvelopeMin`. -/
theorem resetEnvelopeMin_def (c₀ : ℝ) (G : ℝ → ℝ) (c K J₀ : ℝ) (R : ℝ → ℝ) (x : ℝ) :
    resetEnvelopeMin c₀ G c K J₀ R x = min (resetEnvelope J₀ R x) (noResetEnvelope c₀ G c K x) :=
  rfl

/-- Region of `[0, c]` where no-reset weakly dominates reset. -/
def noResetZone (c₀ : ℝ) (G : ℝ → ℝ) (c K J₀ : ℝ) (R : ℝ → ℝ) : Set ℝ :=
  {x ∈ Icc 0 c | noResetEnvelope c₀ G c K x ≤ resetEnvelope J₀ R x}

/-- Membership characterization of `Convex.noResetZone`. -/
@[simp]
theorem mem_noResetZone {c₀ : ℝ} {G : ℝ → ℝ} {c K J₀ : ℝ} {R : ℝ → ℝ} {x : ℝ} :
    x ∈ noResetZone c₀ G c K J₀ R ↔
      x ∈ Icc 0 c ∧ noResetEnvelope c₀ G c K x ≤ resetEnvelope J₀ R x := Iff.rfl

/-- Lower threshold `σ` of the four-region envelope: `sInf (noResetZone ...)` when nonempty,
else `0`. -/
noncomputable def noResetLower (c₀ : ℝ) (G : ℝ → ℝ) (c K J₀ : ℝ) (R : ℝ → ℝ) : ℝ :=
  @ite _ (noResetZone c₀ G c K J₀ R).Nonempty (Classical.propDecidable _)
    (sInf (noResetZone c₀ G c K J₀ R)) 0

/-- Middle reorder threshold `s'` of the four-region envelope: clamped into `[σ, Σ]` so that
`0 ≤ σ ≤ s' ≤ Σ` unconditionally. -/
noncomputable def noResetReorder (c₀ : ℝ) (G : ℝ → ℝ) (c S K J₀ : ℝ) (R : ℝ → ℝ) : ℝ :=
  @ite _ (noResetZone c₀ G c K J₀ R).Nonempty (Classical.propDecidable _)
    (min (max (reorderLevel G S K) (sInf (noResetZone c₀ G c K J₀ R)))
      (if sSup (noResetZone c₀ G c K J₀ R) < c then sSup (noResetZone c₀ G c K J₀ R) else c + 1))
    0

/-- Upper threshold `Σ` of the four-region envelope: `sSup (noResetZone ...)` when `< c`,
`c + 1` when `sSup = c` (so `[σ, Σ) ∩ [0, c] = [σ, c]`), and `0` when `noResetZone` is empty. -/
noncomputable def noResetUpper (c₀ : ℝ) (G : ℝ → ℝ) (c K J₀ : ℝ) (R : ℝ → ℝ) : ℝ :=
  @ite _ (noResetZone c₀ G c K J₀ R).Nonempty (Classical.propDecidable _)
    (if sSup (noResetZone c₀ G c K J₀ R) < c then sSup (noResetZone c₀ G c K J₀ R) else c + 1)
    0

/-- When `noResetZone` is empty, `noResetLower = 0`. -/
@[simp]
theorem noResetLower_of_eq_empty {c₀ : ℝ} {G : ℝ → ℝ} {c K J₀ : ℝ} {R : ℝ → ℝ}
    (hempty : noResetZone c₀ G c K J₀ R = ∅) :
    noResetLower c₀ G c K J₀ R = 0 := by
  simp [noResetLower, hempty]

/-- When `noResetZone` is empty, `noResetReorder = 0`. -/
@[simp]
theorem noResetReorder_of_eq_empty {c₀ : ℝ} {G : ℝ → ℝ} {c S K J₀ : ℝ} {R : ℝ → ℝ}
    (hempty : noResetZone c₀ G c K J₀ R = ∅) :
    noResetReorder c₀ G c S K J₀ R = 0 := by
  simp [noResetReorder, hempty]

/-- When `noResetZone` is empty, `noResetUpper = 0`. -/
@[simp]
theorem noResetUpper_of_eq_empty {c₀ : ℝ} {G : ℝ → ℝ} {c K J₀ : ℝ} {R : ℝ → ℝ}
    (hempty : noResetZone c₀ G c K J₀ R = ∅) :
    noResetUpper c₀ G c K J₀ R = 0 := by
  simp [noResetUpper, hempty]

/-- On `[0, reorderLevel G S K]`, the gap `noResetEnvelope - resetEnvelope` is antitone. -/
theorem antitoneOn_noResetEnvelope_sub_resetEnvelope (J₀ : ℝ) {c c₀ S K : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_mono : MonotoneOn R (Icc 0 c)) :
    AntitoneOn (fun x ↦ noResetEnvelope c₀ G c K x - resetEnvelope J₀ R x)
      (Icc 0 (reorderLevel G S K)) := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hs_mem.1 with hzero | hpos
  · have hx0 : x = 0 := le_antisymm (hzero ▸ hx.2) hx.1
    have hy0 : y = 0 := le_antisymm (hzero ▸ hy.2) hy.1
    rw [hx0, hy0]
  · have hvx := setupOrderValue_eq_add_on_Icc hS hS_min hK hG_cont hG_conv hpos hx
    have hvy := setupOrderValue_eq_add_on_Icc hS hS_min hK hG_cont hG_conv hpos hy
    have hRxy : R x ≤ R y :=
      hR_mono ⟨hx.1, hx.2.trans (hs_mem.2.trans hS.2)⟩
        ⟨hy.1, hy.2.trans (hs_mem.2.trans hS.2)⟩ hxy
    have hcxy : c₀ * x ≤ c₀ * y := mul_le_mul_of_nonneg_left hxy hc₀
    simp only [noResetEnvelope, resetEnvelope, hvx, hvy]
    linarith

/-- On `[reorderLevel G S K, c]`, the gap `noResetEnvelope - resetEnvelope` is convex. -/
theorem convexOn_noResetEnvelope_sub_resetEnvelope (c₀ J₀ : ℝ) {c S K : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_conc : ConcaveOn ℝ (Icc 0 c) R) :
    ConvexOn ℝ (Icc (reorderLevel G S K) c)
      (fun x ↦ noResetEnvelope c₀ G c K x - resetEnvelope J₀ R x) := by
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  have hsub : Icc (reorderLevel G S K) c ⊆ Icc 0 c := Icc_subset_Icc_left hs_mem.1
  have hG' : ConvexOn ℝ (Icc (reorderLevel G S K) c) G := hG_conv.subset hsub (convex_Icc _ _)
  have hnegR : ConvexOn ℝ (Icc (reorderLevel G S K) c) (fun x ↦ -R x) :=
    (hR_conc.subset hsub (convex_Icc _ _)).neg
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Icc (reorderLevel G S K) c := (convex_Icc _ _) hx hy ha hb hab
  have hGxy := hG'.2 hx hy ha hb hab
  have hRxy := hnegR.2 hx hy ha hb hab
  have hvx := setupOrderValue_eq_apply_on_Icc hS hS_min hK hG_cont hG_conv hx
  have hvy := setupOrderValue_eq_apply_on_Icc hS hS_min hK hG_cont hG_conv hy
  have hvxy := setupOrderValue_eq_apply_on_Icc hS hS_min hK hG_cont hG_conv hxy
  simp only [noResetEnvelope, resetEnvelope, smul_eq_mul] at hGxy hRxy hvxy ⊢
  rw [hvx, hvy, hvxy]
  have haff : -(c₀ * (a * x + b * y)) - J₀ =
      a * (-(c₀ * x) - J₀) + b * (-(c₀ * y) - J₀) := by
    calc -(c₀ * (a * x + b * y)) - J₀
        = -(c₀ * (a * x + b * y)) - (a + b) * J₀ := by rw [hab, one_mul]
      _ = a * (-(c₀ * x) - J₀) + b * (-(c₀ * y) - J₀) := by ring
  linarith

/-- Continuity of `noResetEnvelope c₀ G c K` on `[0, c]`. -/
theorem continuousOn_noResetEnvelope (c₀ : ℝ) {c S K : ℝ} {G : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) :
    ContinuousOn (noResetEnvelope c₀ G c K) (Icc 0 c) :=
  (continuousOn_setupOrderValue hS hS_min hK hG_cont hG_conv).sub
    (continuousOn_const.mul continuousOn_id)

/-- Continuity of the composite envelope `resetEnvelopeMin c₀ G c K J₀ R` on `[0, c]`. -/
theorem continuousOn_resetEnvelopeMin (c₀ J₀ : ℝ) {c S K : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_cont : ContinuousOn R (Icc 0 c)) :
    ContinuousOn (resetEnvelopeMin c₀ G c K J₀ R) (Icc 0 c) := by
  have h1 : ContinuousOn (resetEnvelope J₀ R) (Icc 0 c) := continuousOn_const.add hR_cont
  have h2 : ContinuousOn (noResetEnvelope c₀ G c K) (Icc 0 c) :=
    continuousOn_noResetEnvelope c₀ hS hS_min hK hG_cont hG_conv
  exact h1.inf h2

/-- `noResetZone c₀ G c K J₀ R` is a closed subset of `ℝ`. -/
theorem isClosed_noResetZone (c₀ J₀ : ℝ) {c S K : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_cont : ContinuousOn R (Icc 0 c)) :
    IsClosed (noResetZone c₀ G c K J₀ R) := by
  have hcont : ContinuousOn (fun x ↦ noResetEnvelope c₀ G c K x - resetEnvelope J₀ R x)
      (Icc 0 c) :=
    (continuousOn_noResetEnvelope c₀ hS hS_min hK hG_cont hG_conv).sub
      (continuousOn_const.add hR_cont)
  have heq : noResetZone c₀ G c K J₀ R =
      Icc 0 c ∩ (fun x ↦ noResetEnvelope c₀ G c K x - resetEnvelope J₀ R x) ⁻¹' Iic 0 := by
    ext x
    simp [noResetZone]
  rw [heq]
  exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

/-- Key geometric theorem: `noResetZone` is order-connected (convex), hence an interval. -/
theorem ordConnected_noResetZone (J₀ : ℝ) {c c₀ S K : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G)
    (hR_conc : ConcaveOn ℝ (Icc 0 c) R) (hR_mono : MonotoneOn R (Icc 0 c)) :
    (noResetZone c₀ G c K J₀ R).OrdConnected := by
  set s := reorderLevel G S K
  have hs_mem : s ∈ Icc 0 S := reorderLevel_mem_Icc hS hK hG_cont
  have hanti := antitoneOn_noResetEnvelope_sub_resetEnvelope J₀
    hS hS_min hc₀ hK hG_cont hG_conv hR_mono
  have hconv := convexOn_noResetEnvelope_sub_resetEnvelope c₀ J₀
    hS hS_min hK hG_cont hG_conv hR_conc
  refine ⟨fun x₁ hx₁ x₂ hx₂ x hx ↦ ?_⟩
  have hx_Icc : x ∈ Icc 0 c := ⟨hx₁.1.1.trans hx.1, hx.2.trans hx₂.1.2⟩
  refine ⟨hx_Icc, ?_⟩
  have hd1 : noResetEnvelope c₀ G c K x₁ - resetEnvelope J₀ R x₁ ≤ 0 := sub_nonpos.2 hx₁.2
  have hd2 : noResetEnvelope c₀ G c K x₂ - resetEnvelope J₀ R x₂ ≤ 0 := sub_nonpos.2 hx₂.2
  suffices hdx : noResetEnvelope c₀ G c K x - resetEnvelope J₀ R x ≤ 0 from sub_nonpos.1 hdx
  by_cases hxs : x ≤ s
  · exact (hanti ⟨hx₁.1.1, hx.1.trans hxs⟩ ⟨hx_Icc.1, hxs⟩ hx.1).trans hd1
  · push Not at hxs
    have hconvex_step : ∀ u ∈ Icc s c, u ≤ x →
        noResetEnvelope c₀ G c K u - resetEnvelope J₀ R u ≤ 0 →
        noResetEnvelope c₀ G c K x - resetEnvelope J₀ R x ≤ 0 := by
      intro u hu hux hdu
      rcases eq_or_lt_of_le (hux.trans hx.2) with hux2 | hlt
      · have hxeq : x = u := le_antisymm (hux2 ▸ hx.2) hux
        rwa [hxeq]
      · have hdenom : 0 < x₂ - u := sub_pos.2 hlt
        set a : ℝ := (x₂ - x) / (x₂ - u)
        set b : ℝ := (x - u) / (x₂ - u)
        have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hx.2) hdenom.le
        have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 hux) hdenom.le
        have hab : a + b = 1 := by
          dsimp [a, b]; field_simp; ring
        have hcomb : a • u + b • x₂ = x := by
          simp only [smul_eq_mul, a, b]; field_simp; ring
        have hstep := hconv.2 hu ⟨hu.1.trans hlt.le, hx₂.1.2⟩ ha hb hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hstep
        have ha0 : a * (noResetEnvelope c₀ G c K u - resetEnvelope J₀ R u) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ha hdu
        have hb0 : b * (noResetEnvelope c₀ G c K x₂ - resetEnvelope J₀ R x₂) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hb hd2
        linarith
    by_cases hx1s : s ≤ x₁
    · exact hconvex_step x₁ ⟨hx1s, hx₁.1.2⟩ hx.1 hd1
    · push Not at hx1s
      have hds : noResetEnvelope c₀ G c K s - resetEnvelope J₀ R s ≤ 0 :=
        (hanti ⟨hx₁.1.1, hx1s.le⟩ ⟨hs_mem.1, le_rfl⟩ hx1s.le).trans hd1
      exact hconvex_step s ⟨le_rfl, hs_mem.2.trans hS.2⟩ hxs.le hds

/-- When nonempty, `noResetZone` equals the closed interval `[sInf noResetZone, sSup noResetZone]`
inside `[0, c]`. -/
theorem noResetZone_eq_Icc_of_nonempty {c c₀ S K J₀ : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_cont : ContinuousOn R (Icc 0 c))
    (hR_conc : ConcaveOn ℝ (Icc 0 c) R) (hR_mono : MonotoneOn R (Icc 0 c))
    (hne : (noResetZone c₀ G c K J₀ R).Nonempty) :
    noResetZone c₀ G c K J₀ R =
      Icc (sInf (noResetZone c₀ G c K J₀ R)) (sSup (noResetZone c₀ G c K J₀ R)) := by
  have hcl := isClosed_noResetZone c₀ J₀ hS hS_min hK hG_cont hG_conv hR_cont
  have hord := ordConnected_noResetZone J₀ hS hS_min hc₀ hK hG_cont hG_conv hR_conc hR_mono
  have hbddB : BddBelow (noResetZone c₀ G c K J₀ R) := ⟨0, fun x hx ↦ hx.1.1⟩
  have hbddA : BddAbove (noResetZone c₀ G c K J₀ R) := ⟨c, fun x hx ↦ hx.1.2⟩
  have hinf_mem : sInf (noResetZone c₀ G c K J₀ R) ∈ noResetZone c₀ G c K J₀ R :=
    hcl.csInf_mem hne hbddB
  have hsup_mem : sSup (noResetZone c₀ G c K J₀ R) ∈ noResetZone c₀ G c K J₀ R :=
    hcl.csSup_mem hne hbddA
  ext x
  constructor
  · intro hx
    exact ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
  · intro hx
    exact hord.out hinf_mem hsup_mem hx

/-- Threshold ordering: `0 ≤ noResetLower`. -/
theorem noResetLower_nonneg {c c₀ K J₀ : ℝ} {G R : ℝ → ℝ} :
    0 ≤ noResetLower c₀ G c K J₀ R := by
  unfold noResetLower
  split_ifs with hne
  · exact le_csInf hne fun x hx ↦ hx.1.1
  · exact le_rfl

/-- Threshold ordering: `noResetLower ≤ noResetReorder`. -/
theorem noResetLower_le_noResetReorder {c c₀ S K J₀ : ℝ} {G R : ℝ → ℝ} :
    noResetLower c₀ G c K J₀ R ≤ noResetReorder c₀ G c S K J₀ R := by
  unfold noResetLower noResetReorder
  split_ifs with hne hlt
  · refine le_min (le_max_right _ _) ?_
    have hbddB : BddBelow (noResetZone c₀ G c K J₀ R) := ⟨0, fun x hx ↦ hx.1.1⟩
    have hbddA : BddAbove (noResetZone c₀ G c K J₀ R) := ⟨c, fun x hx ↦ hx.1.2⟩
    exact csInf_le_csSup hne hbddB hbddA
  · refine le_min (le_max_right _ _) ?_
    obtain ⟨x, hx⟩ := hne
    have hbddB : BddBelow (noResetZone c₀ G c K J₀ R) := ⟨0, fun y hy ↦ hy.1.1⟩
    exact (csInf_le hbddB hx).trans (hx.1.2.trans (by linarith))
  · exact le_rfl

/-- Threshold ordering: `noResetReorder ≤ noResetUpper`. -/
theorem noResetReorder_le_noResetUpper {c c₀ S K J₀ : ℝ} {G R : ℝ → ℝ} :
    noResetReorder c₀ G c S K J₀ R ≤ noResetUpper c₀ G c K J₀ R := by
  unfold noResetReorder noResetUpper
  split_ifs
  · exact min_le_right _ _
  · exact min_le_right _ _
  · exact le_rfl

/-- Whenever the no-reset zone is nonempty, `S` cannot strictly exceed `sSup (noResetZone ...)`. -/
theorem minimizer_le_sSup_noResetZone {c c₀ S K J₀ : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_cont : ContinuousOn R (Icc 0 c))
    (hR_mono : MonotoneOn R (Icc 0 c))
    (hne : (noResetZone c₀ G c K J₀ R).Nonempty) :
    S ≤ sSup (noResetZone c₀ G c K J₀ R) := by
  set σ' := sSup (noResetZone c₀ G c K J₀ R)
  have hcl := isClosed_noResetZone c₀ J₀ hS hS_min hK hG_cont hG_conv hR_cont
  have hbddA : BddAbove (noResetZone c₀ G c K J₀ R) := ⟨c, fun x hx ↦ hx.1.2⟩
  have hσ'_mem : σ' ∈ noResetZone c₀ G c K J₀ R := hcl.csSup_mem hne hbddA
  by_contra hlt
  push Not at hlt
  have hS_not : S ∉ noResetZone c₀ G c K J₀ R := fun hmem ↦ (not_le_of_gt hlt) (le_csSup hbddA hmem)
  have hS_strict : resetEnvelope J₀ R S < noResetEnvelope c₀ G c K S := by
    by_contra hle
    push Not at hle
    exact hS_not ⟨hS, hle⟩
  have hSN : noResetEnvelope c₀ G c K S = G S - c₀ * S := by
    have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
    rw [noResetEnvelope, setupOrderValue_eq_apply_on_Icc hS hS_min hK hG_cont hG_conv
      ⟨hs_mem.2, hS.2⟩]
  have hσ'N_ge : G S - c₀ * S ≤ noResetEnvelope c₀ G c K σ' := by
    rw [noResetEnvelope, setupOrderValue_eq_ite hS hS_min hK hG_cont hG_conv hσ'_mem.1]
    have hc_le : c₀ * σ' ≤ c₀ * S := mul_le_mul_of_nonneg_left hlt.le hc₀
    split_ifs
    · linarith
    · have hGS : G S ≤ G σ' := hS_min.2 ⟨σ', hσ'_mem.1, rfl⟩
      linarith
  have hR_le : R σ' ≤ R S := hR_mono hσ'_mem.1 hS hlt.le
  have hR_env : resetEnvelope J₀ R σ' ≤ resetEnvelope J₀ R S := by
    simp only [resetEnvelope]; linarith
  linarith [hσ'_mem.2]

/-- Whenever the order-up-to region `[σ, s')` is nonempty (i.e. `noResetLower < noResetReorder`),
the reorder threshold satisfies `noResetReorder ≤ S`. -/
theorem noResetReorder_le_minimizer_of_lt {c c₀ S K J₀ : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hlt : noResetLower c₀ G c K J₀ R < noResetReorder c₀ G c S K J₀ R) :
    noResetReorder c₀ G c S K J₀ R ≤ S := by
  have hne : (noResetZone c₀ G c K J₀ R).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hlt
  have hs_mem := reorderLevel_mem_Icc hS hK hG_cont
  unfold noResetLower at hlt
  unfold noResetReorder at hlt ⊢
  simp only [hne, ↓reduceIte] at hlt ⊢
  have hσ_lt_s : sInf (noResetZone c₀ G c K J₀ R) < reorderLevel G S K := by
    by_contra hle
    push Not at hle
    have hmax : max (reorderLevel G S K) (sInf (noResetZone c₀ G c K J₀ R)) =
        sInf (noResetZone c₀ G c K J₀ R) := max_eq_right hle
    rw [hmax] at hlt
    exact (not_le_of_gt hlt) (min_le_left _ _)
  have hmax : max (reorderLevel G S K) (sInf (noResetZone c₀ G c K J₀ R)) =
      reorderLevel G S K := max_eq_left hσ_lt_s.le
  rw [hmax]
  exact (min_le_left _ _).trans hs_mem.2

/-- Region 1 (`x < σ`): resetting strictly dominates not resetting, so
`resetEnvelopeMin = J₀ + R x`. -/
theorem resetEnvelopeMin_eq_of_lt_noResetLower {c c₀ K J₀ x : ℝ} {G R : ℝ → ℝ}
    (hx : x ∈ Icc 0 c) (hxl : x < noResetLower c₀ G c K J₀ R) :
    resetEnvelope J₀ R x < noResetEnvelope c₀ G c K x ∧
      resetEnvelopeMin c₀ G c K J₀ R x = J₀ + R x := by
  have hne : (noResetZone c₀ G c K J₀ R).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [noResetLower_of_eq_empty hempty] at hxl
    linarith [hx.1]
  have hlt_inf : x < sInf (noResetZone c₀ G c K J₀ R) := by
    simpa [noResetLower, hne] using hxl
  have hnot : x ∉ noResetZone c₀ G c K J₀ R := fun hmem ↦
    (not_le_of_gt hlt_inf) (csInf_le ⟨0, fun y hy ↦ hy.1.1⟩ hmem)
  have hstrict : resetEnvelope J₀ R x < noResetEnvelope c₀ G c K x := by
    by_contra hle
    push Not at hle
    exact hnot ⟨hx, hle⟩
  refine ⟨hstrict, ?_⟩
  rw [resetEnvelopeMin, min_eq_left hstrict.le, resetEnvelope]

/-- Region 2 (`σ ≤ x < s'`): not resetting weakly dominates resetting, `x < reorderLevel G S K`,
and `resetEnvelopeMin = G S + K - c₀ * x`. -/
theorem resetEnvelopeMin_eq_of_mem_Ico_reorder {c c₀ S K J₀ x : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_cont : ContinuousOn R (Icc 0 c))
    (hR_conc : ConcaveOn ℝ (Icc 0 c) R) (hR_mono : MonotoneOn R (Icc 0 c))
    (hx : x ∈ Icc 0 c)
    (hx_lo : noResetLower c₀ G c K J₀ R ≤ x)
    (hx_hi : x < noResetReorder c₀ G c S K J₀ R) :
    noResetEnvelope c₀ G c K x ≤ resetEnvelope J₀ R x ∧
      x < reorderLevel G S K ∧
      resetEnvelopeMin c₀ G c K J₀ R x = G S + K - c₀ * x := by
  have hne : (noResetZone c₀ G c K J₀ R).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [noResetLower_of_eq_empty hempty] at hx_lo
    rw [noResetReorder_of_eq_empty hempty] at hx_hi
    linarith
  have hinf_le : sInf (noResetZone c₀ G c K J₀ R) ≤ x := by
    simpa [noResetLower, hne] using hx_lo
  have hlt_min : x < min (max (reorderLevel G S K) (sInf (noResetZone c₀ G c K J₀ R)))
      (if sSup (noResetZone c₀ G c K J₀ R) < c then sSup (noResetZone c₀ G c K J₀ R)
        else c + 1) := by
    simpa [noResetReorder, hne] using hx_hi
  have hlt_s : x < reorderLevel G S K := by
    have h1 := lt_of_lt_of_le hlt_min (min_le_left _ _)
    rcases lt_max_iff.1 h1 with h | h
    · exact h
    · exact absurd h (not_lt.2 hinf_le)
  have hle_sup : x ≤ sSup (noResetZone c₀ G c K J₀ R) := by
    have h2 := lt_of_lt_of_le hlt_min (min_le_right _ _)
    split_ifs at h2 with hsup_lt
    · exact h2.le
    · push Not at hsup_lt
      exact hx.2.trans hsup_lt
  have hzone := noResetZone_eq_Icc_of_nonempty hS hS_min hc₀ hK hG_cont hG_conv hR_cont hR_conc
    hR_mono hne
  have hx_mem : x ∈ noResetZone c₀ G c K J₀ R := hzone.symm ▸ ⟨hinf_le, hle_sup⟩
  have hval : setupOrderValue G c K x = G S + K := by
    rw [setupOrderValue_eq_ite hS hS_min hK hG_cont hG_conv hx]
    simp [hlt_s]
  refine ⟨hx_mem.2, hlt_s, ?_⟩
  rw [resetEnvelopeMin, min_eq_right hx_mem.2, noResetEnvelope, hval]

/-- Region 3 (`s' ≤ x < Σ`): not resetting weakly dominates resetting, `reorderLevel G S K ≤ x`,
and `resetEnvelopeMin = G x - c₀ * x`. -/
theorem resetEnvelopeMin_eq_of_mem_Ico_upper {c c₀ S K J₀ x : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_cont : ContinuousOn R (Icc 0 c))
    (hR_conc : ConcaveOn ℝ (Icc 0 c) R) (hR_mono : MonotoneOn R (Icc 0 c))
    (hx : x ∈ Icc 0 c)
    (hx_lo : noResetReorder c₀ G c S K J₀ R ≤ x)
    (hx_hi : x < noResetUpper c₀ G c K J₀ R) :
    noResetEnvelope c₀ G c K x ≤ resetEnvelope J₀ R x ∧
      reorderLevel G S K ≤ x ∧
      resetEnvelopeMin c₀ G c K J₀ R x = G x - c₀ * x := by
  have hne : (noResetZone c₀ G c K J₀ R).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [noResetReorder_of_eq_empty hempty] at hx_lo
    rw [noResetUpper_of_eq_empty hempty] at hx_hi
    linarith
  have hx_lt_U : x < (if sSup (noResetZone c₀ G c K J₀ R) < c then
      sSup (noResetZone c₀ G c K J₀ R) else c + 1) := by
    simpa [noResetUpper, hne] using hx_hi
  have hmax_le : max (reorderLevel G S K) (sInf (noResetZone c₀ G c K J₀ R)) ≤ x := by
    have hmin_le : min (max (reorderLevel G S K) (sInf (noResetZone c₀ G c K J₀ R)))
        (if sSup (noResetZone c₀ G c K J₀ R) < c then sSup (noResetZone c₀ G c K J₀ R)
          else c + 1) ≤ x := by
      simpa [noResetReorder, hne] using hx_lo
    rcases min_le_iff.1 hmin_le with h | h
    · exact h
    · exact absurd hx_lt_U (not_lt.2 h)
  have hs_le : reorderLevel G S K ≤ x := (le_max_left _ _).trans hmax_le
  have hinf_le : sInf (noResetZone c₀ G c K J₀ R) ≤ x := (le_max_right _ _).trans hmax_le
  have hle_sup : x ≤ sSup (noResetZone c₀ G c K J₀ R) := by
    split_ifs at hx_lt_U with hsup_lt
    · exact hx_lt_U.le
    · push Not at hsup_lt
      exact hx.2.trans hsup_lt
  have hzone := noResetZone_eq_Icc_of_nonempty hS hS_min hc₀ hK hG_cont hG_conv hR_cont hR_conc
    hR_mono hne
  have hx_mem : x ∈ noResetZone c₀ G c K J₀ R := hzone.symm ▸ ⟨hinf_le, hle_sup⟩
  have hval : setupOrderValue G c K x = G x :=
    setupOrderValue_eq_apply_on_Icc hS hS_min hK hG_cont hG_conv ⟨hs_le, hx.2⟩
  refine ⟨hx_mem.2, hs_le, ?_⟩
  rw [resetEnvelopeMin, min_eq_right hx_mem.2, noResetEnvelope, hval]

/-- Region 4 (`Σ ≤ x` in `[0, c]`): resetting weakly dominates not resetting, so
`resetEnvelopeMin = J₀ + R x`. (Equality can hold at the single endpoint `x = Σ < c`.) -/
theorem resetEnvelopeMin_eq_of_noResetUpper_le {c c₀ S K J₀ x : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_cont : ContinuousOn R (Icc 0 c))
    (hx : x ∈ Icc 0 c) (hxu : noResetUpper c₀ G c K J₀ R ≤ x) :
    resetEnvelope J₀ R x ≤ noResetEnvelope c₀ G c K x ∧
      resetEnvelopeMin c₀ G c K J₀ R x = J₀ + R x := by
  by_cases hne : (noResetZone c₀ G c K J₀ R).Nonempty
  · have hU_le : (if sSup (noResetZone c₀ G c K J₀ R) < c then
        sSup (noResetZone c₀ G c K J₀ R) else c + 1) ≤ x := by
      simpa [noResetUpper, hne] using hxu
    have hsup_lt : sSup (noResetZone c₀ G c K J₀ R) < c := by
      by_contra hge
      simp only [hge, ↓reduceIte] at hU_le
      linarith [hx.2]
    simp only [hsup_lt, ↓reduceIte] at hU_le
    rcases eq_or_lt_of_le hU_le with hEq | hGt
    · have hcont_diff : ContinuousOn
          (fun y ↦ noResetEnvelope c₀ G c K y - resetEnvelope J₀ R y) (Icc 0 c) :=
        (continuousOn_noResetEnvelope c₀ hS hS_min hK hG_cont hG_conv).sub
          (continuousOn_const.add hR_cont)
      have hnonneg : 0 ≤ noResetEnvelope c₀ G c K x - resetEnvelope J₀ R x := by
        by_contra hneg
        push Not at hneg
        have hcw := hcont_diff x hx
        rw [Metric.continuousWithinAt_iff] at hcw
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          hcw (-(noResetEnvelope c₀ G c K x - resetEnvelope J₀ R x)) (neg_pos.2 hneg)
        have hxc : x < c := hEq ▸ hsup_lt
        set y := min c (x + δ / 2)
        have hxy : x < y := lt_min hxc (by linarith)
        have hy_Icc : y ∈ Icc 0 c := ⟨hx.1.trans hxy.le, min_le_left _ _⟩
        have hy_dist : dist y x < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hxy)]
          have : y ≤ x + δ / 2 := min_le_right _ _
          linarith
        have hy_lt : noResetEnvelope c₀ G c K y - resetEnvelope J₀ R y < 0 := by
          have h := hδ hy_Icc hy_dist
          rw [Real.dist_eq] at h
          linarith [(abs_lt.1 h).2]
        have hy_mem : y ∈ noResetZone c₀ G c K J₀ R := ⟨hy_Icc, sub_nonpos.1 hy_lt.le⟩
        have hy_le : y ≤ sSup (noResetZone c₀ G c K J₀ R) :=
          le_csSup ⟨c, fun u hu ↦ hu.1.2⟩ hy_mem
        linarith
      have hle : resetEnvelope J₀ R x ≤ noResetEnvelope c₀ G c K x := sub_nonneg.1 hnonneg
      exact ⟨hle, by rw [resetEnvelopeMin, min_eq_left hle, resetEnvelope]⟩
    · have hnot : x ∉ noResetZone c₀ G c K J₀ R := fun hmem ↦
        (not_le_of_gt hGt) (le_csSup ⟨c, fun u hu ↦ hu.1.2⟩ hmem)
      have hstrict : resetEnvelope J₀ R x < noResetEnvelope c₀ G c K x := by
        by_contra hle
        push Not at hle
        exact hnot ⟨hx, hle⟩
      exact ⟨hstrict.le, by rw [resetEnvelopeMin, min_eq_left hstrict.le, resetEnvelope]⟩
  · have hempty : noResetZone c₀ G c K J₀ R = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hnot : x ∉ noResetZone c₀ G c K J₀ R := by rw [hempty]; exact notMem_empty x
    have hstrict : resetEnvelope J₀ R x < noResetEnvelope c₀ G c K x := by
      by_contra hle
      push Not at hle
      exact hnot ⟨hx, hle⟩
    exact ⟨hstrict.le, by rw [resetEnvelopeMin, min_eq_left hstrict.le, resetEnvelope]⟩

end FourRegionEnvelope

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete quadratic witness on `[0, 6]` with `G(z) = (z - 2)^2`, `K = 1`, `c₀ = 0`,
`J₀ = 2/3`, and `R(x) = (5/3) * x`, exhibiting all four nontrivial regions `[0, 1/5)`,
`[1/5, 1)`, `[1, 5)`, and `[5, 6]` with `σ = 1/5`, `s = 1`, `S = 2`, and `Σ = 5`. -/
theorem setupOrder_quadratic_witness :
    let G : ℝ → ℝ := fun z ↦ (z - 2) ^ 2
    let R : ℝ → ℝ := fun x ↦ (5 / 3) * x
    IsLeast (G '' Icc 0 6) (G 2) ∧
      reorderLevel G 2 1 = 1 ∧
      noResetLower 0 G 6 1 (2 / 3) R = 1 / 5 ∧
      noResetReorder 0 G 6 2 1 (2 / 3) R = 1 ∧
      noResetUpper 0 G 6 1 (2 / 3) R = 5 := by
  intro G R
  have hS : (2 : ℝ) ∈ Icc 0 6 := by norm_num
  have hS_min : IsLeast (G '' Icc 0 6) (G 2) := by
    refine ⟨⟨2, hS, rfl⟩, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    dsimp [G]
    nlinarith [sq_nonneg (z - 2)]
  have hG_cont : ContinuousOn G (Icc 0 6) := by fun_prop
  have hG_conv : ConvexOn ℝ (Icc 0 6) G := by
    refine ⟨convex_Icc 0 6, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [G]
    change (a * x + b * y - 2) ^ 2 ≤ a * (x - 2) ^ 2 + b * (y - 2) ^ 2
    have h2 : a * x + b * y - 2 = a * (x - 2) + b * (y - 2) := by
      calc a * x + b * y - 2 = a * x + b * y - (a + b) * 2 := by rw [hab, one_mul]
        _ = a * (x - 2) + b * (y - 2) := by ring
    rw [h2]
    have hdiff : a * (x - 2) ^ 2 + b * (y - 2) ^ 2 - (a * (x - 2) + b * (y - 2)) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have ha' : 1 - a = b := by linarith
      have hb' : 1 - b = a := by linarith
      calc a * (x - 2) ^ 2 + b * (y - 2) ^ 2 - (a * (x - 2) + b * (y - 2)) ^ 2
          = (a * (1 - a)) * (x - 2) ^ 2 + (b * (1 - b)) * (y - 2) ^ 2 -
              2 * a * b * (x - 2) * (y - 2) := by ring
        _ = (a * b) * (x - 2) ^ 2 + (b * a) * (y - 2) ^ 2 -
              2 * a * b * (x - 2) * (y - 2) := by rw [ha', hb']
        _ = a * b * (x - y) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hs_set : reorderLevelSet G 2 1 = Icc 1 2 := by
    ext z
    simp only [mem_reorderLevelSet, G]
    constructor
    · rintro ⟨⟨hz0, hz2⟩, hle⟩
      exact ⟨by nlinarith, hz2⟩
    · rintro ⟨hz1, hz2⟩
      exact ⟨⟨by linarith, hz2⟩, by nlinarith⟩
  have hs_eq : reorderLevel G 2 1 = 1 := by
    rw [reorderLevel, hs_set, csInf_Icc (by norm_num)]
  have hzone_eq : noResetZone 0 G 6 1 (2 / 3) R = Icc (1 / 5) 5 := by
    ext x
    simp only [mem_noResetZone, noResetEnvelope, resetEnvelope, zero_mul, sub_zero]
    constructor
    · rintro ⟨hx, hle⟩
      rw [setupOrderValue_eq_ite hS hS_min (by norm_num) hG_cont hG_conv hx, hs_eq] at hle
      dsimp [G, R] at hle
      split_ifs at hle with hlt
      · exact ⟨by linarith, by linarith⟩
      · have hfac : (x - 2 / 3) * (x - 5) ≤ 0 := by nlinarith
        have hpos : 0 < x - 2 / 3 := by linarith
        have hx5 : x - 5 ≤ 0 := nonpos_of_mul_nonpos_right hfac hpos
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      have hx : x ∈ Icc (0 : ℝ) 6 := ⟨by linarith, by linarith⟩
      refine ⟨hx, ?_⟩
      rw [setupOrderValue_eq_ite hS hS_min (by norm_num) hG_cont hG_conv hx, hs_eq]
      dsimp [G, R]
      split_ifs with hlt
      · linarith
      · have hfac : (x - 2 / 3) * (x - 5) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        nlinarith
  have hne : (noResetZone 0 G 6 1 (2 / 3) R).Nonempty := by
    rw [hzone_eq]; exact nonempty_Icc.2 (by norm_num)
  have hinf : sInf (noResetZone 0 G 6 1 (2 / 3) R) = 1 / 5 := by
    rw [hzone_eq, csInf_Icc (by norm_num)]
  have hsup : sSup (noResetZone 0 G 6 1 (2 / 3) R) = 5 := by
    rw [hzone_eq, csSup_Icc (by norm_num)]
  refine ⟨hS_min, hs_eq, ?_, ?_, ?_⟩
  · unfold noResetLower
    simp only [hne, ↓reduceIte, hinf]
  · unfold noResetReorder
    simp only [hne, ↓reduceIte, hs_eq, hinf, hsup]
    norm_num
  · unfold noResetUpper
    simp only [hne, ↓reduceIte, hsup]
    norm_num

/-- Boundary sharpness witness showing that when `G 0 < G S + K`, the reorder level hits `0` and
`G (reorderLevel G S K) ≠ G S + K`, confirming the `0 < reorderLevel G S K` (or `G S + K ≤ G 0`)
guard in `apply_reorderLevel_eq_of_pos`. -/
theorem setupOrder_zeroReorder_witness :
    let G : ℝ → ℝ := fun z ↦ (z - 1) ^ 2
    IsLeast (G '' Icc 0 2) (G 1) ∧
      reorderLevel G 1 2 = 0 ∧
      G (reorderLevel G 1 2) < G 1 + 2 := by
  intro G
  have hS_min : IsLeast (G '' Icc 0 2) (G 1) := by
    refine ⟨⟨1, by norm_num, rfl⟩, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    dsimp [G]
    nlinarith [sq_nonneg (z - 1)]
  have hset : reorderLevelSet G 1 2 = Icc 0 1 := by
    ext z
    simp only [mem_reorderLevelSet, G]
    constructor
    · exact And.left
    · intro hz
      exact ⟨hz, by nlinarith [hz.1, hz.2]⟩
  have hs0 : reorderLevel G 1 2 = 0 := by
    rw [reorderLevel, hset, csInf_Icc (by norm_num)]
  refine ⟨hS_min, hs0, ?_⟩
  rw [hs0]
  dsimp [G]
  norm_num

/-- Sharpness counterexample for `monotoneOn_add_mul_of_deriv_ge_of_mul_le`: when `lam * L > M`
(here `f(x) = x` with `M = 1`, `g(x) = -x` with `L = 1`, and `lam = 2 > 1 = M / L`), `f + lam * g`
fails to be monotone on `[0, 1]`. -/
theorem not_monotoneOn_add_mul_sharpness_witness :
    let f : ℝ → ℝ := fun x ↦ x
    let g : ℝ → ℝ := fun x ↦ -x
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 1 (Icc 0 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ 1 * |x - y|) ∧
      ¬ MonotoneOn (fun x ↦ f x + 2 * g x) (Icc 0 1) := by
  refine ⟨fun x _ ↦ hasDerivWithinAt_id x (Icc 0 1), fun x _ y _ ↦ ?_, fun hmono ↦ ?_⟩
  · have : |-x - -y| = |x - y| := by
      rw [← abs_neg]; ring_nf
    linarith
  · have h := hmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      (by norm_num)
    norm_num at h

end Witnesses

end Convex
