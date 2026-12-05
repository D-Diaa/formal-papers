/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Line Sobolev Representatives and the Real-Line Energy Space

Whole-line one-dimensional Sobolev continuous representatives and the finite-energy Banach space
`E(ℝ) = {f ∈ C_b(ℝ, ℝ) | f' ∈ L²(ℝ)}` on the real line:

1. **Smooth partition-of-unity cutoffs (`MeasureTheory.CutoffPair`,
   `MeasureTheory.CutoffPair.canonical`)**: smooth partitions `χ⁻ + χ⁺ = 1` on `ℝ` with
   `0 ≤ χ⁺ ≤ 1`, `tsupport χ⁻ ⊆ (-∞, 1)`, and `tsupport χ⁺ ⊆ (-1, ∞)`, together with compact
   support of `deriv χ±` and `χ₁⁺ - χ₂⁺`.
2. **Whole-line `H¹(ℝ)` and `W^{1,∞}(ℝ)` continuous representatives and constructors**:
   `MeasureTheory.h1ContinuousRep : W1p volume ⊤ 2 →L[ℝ] C₀(ℝ, ℝ)`,
   `MeasureTheory.h1OfWeakDeriv`, `MeasureTheory.h1OfLocallyLipschitz`,
   `MeasureTheory.w1InftyRep : W1p volume ⊤ ⊤ →L[ℝ] (ℝ →ᵇ ℝ)`,
   `MeasureTheory.w1InftyOfWeakDeriv`, `MeasureTheory.w1InftyOfLipschitz`, and the exact range
   characterization `MeasureTheory.mem_range_w1InftyRep_iff`.
3. **Real-line finite-energy Banach space (`MeasureTheory.RealLineEnergySpace`)**: the Banach
   space `E(ℝ) = {f ∈ C_b(ℝ, ℝ) | f' ∈ L²(ℝ)}` with norm `‖f‖ = ‖f.toBCF‖ + ‖f.dx‖`,
   weak-derivative fundamental theorem of calculus (`sub_eq_intervalIntegral_dx`), constructors
   `ofWeakDeriv` and `ofLocallyLipschitz`, and the bounded-displacement `L²` difference estimate
   `MeasureTheory.RealLineEnergySpace.memLp_comp_sub_of_bounded_disp`.
4. **Cutoff energy lifts and separating witnesses**: `MeasureTheory.CutoffPair.chiPlusEnergy` and
   `MeasureTheory.CutoffPair.chiMinusEnergy`, demonstrating that `CutoffPair.canonical.chiPlus`
   belongs to `RealLineEnergySpace` and `Set.range w1InftyRep` with limit `1` at `+∞` (hence
   outside `Set.range h1ContinuousRep`), while the globally Lipschitz identity `x ↦ x` belongs to
   neither `Set.range w1InftyRep` nor `RealLineEnergySpace`.

## Main declarations

* `MeasureTheory.CutoffPair`, `MeasureTheory.CutoffPair.ext`,
  `MeasureTheory.CutoffPair.canonical`
* `MeasureTheory.tendsto_cocompact_zero_of_holderWith_memLp`,
  `MeasureTheory.h1ContinuousRep`, `MeasureTheory.h1ContinuousRep_ae_eq`,
  `MeasureTheory.h1ContinuousRep_injective`,
  `MeasureTheory.h1ContinuousRep_sub_eq_intervalIntegral`, `MeasureTheory.h1OfWeakDeriv`,
  `MeasureTheory.h1OfLocallyLipschitz`
* `MeasureTheory.w1InftyRep`, `MeasureTheory.w1InftyRep_ae_eq`,
  `MeasureTheory.lipschitzWith_w1InftyRep`,
  `MeasureTheory.w1InftyRep_sub_eq_intervalIntegral`, `MeasureTheory.w1InftyRep_injective`,
  `MeasureTheory.w1InftyOfWeakDeriv`, `MeasureTheory.w1InftyOfLipschitz`,
  `MeasureTheory.mem_range_w1InftyRep_iff`
* `MeasureTheory.RealLineEnergySpace`, `MeasureTheory.RealLineEnergySpace.toBCF`,
  `MeasureTheory.RealLineEnergySpace.dx`, `MeasureTheory.RealLineEnergySpace.norm_def`,
  `MeasureTheory.RealLineEnergySpace.sub_eq_intervalIntegral_dx`,
  `MeasureTheory.RealLineEnergySpace.ofWeakDeriv`,
  `MeasureTheory.RealLineEnergySpace.ofLocallyLipschitz`,
  `MeasureTheory.RealLineEnergySpace.memLp_comp_sub_of_bounded_disp`
* `MeasureTheory.CutoffPair.chiPlusEnergy`, `MeasureTheory.CutoffPair.chiMinusEnergy`,
  `MeasureTheory.tendsto_atTop_canonical_chiPlusEnergy`,
  `MeasureTheory.not_exists_h1ContinuousRep_canonical_chiPlus`,
  `MeasureTheory.mem_range_w1InftyRep_canonical_chiPlus`,
  `MeasureTheory.not_mem_range_w1InftyRep_id`,
  `MeasureTheory.not_exists_realLineEnergySpace_id`
-/

public section

noncomputable section

open BoundedContinuousFunction ContinuousLinearMap Filter Metric Set TauCeti
  TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology
  ZeroAtInfty

namespace MeasureTheory

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

local instance instFactOneLeTwoRealLineEnergy : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instFactOneLeTopRealLineEnergy : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

private lemma sub_eq_intervalIntegral_of_hasWeakLineDerivOn {f f' : ℝ → ℝ}
    (hf : Continuous f) (hf' : LocallyIntegrable f' (volume : Measure ℝ))
    (hw : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1) (a b : ℝ) :
    f b - f a = ∫ x in a..b, f' x := by
  have haux : ∀ u v : ℝ, u ≤ v → f v - f u = ∫ x in u..v, f' x := fun u v huv ↦ by
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · have hint : IntegrableOn f' (Ioo u v) volume :=
        IntegrableOn.mono_set (hf'.integrableOn_isCompact isCompact_Icc) Ioo_subset_Icc_self
      exact ((hw.mono le_top).integral_eq_sub hint hf.continuousOn EventuallyEq.rfl
        (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)).symm
  rcases le_total a b with hab | hba
  · exact haux a b hab
  · rw [intervalIntegral.integral_symm, ← haux b a hba, neg_sub]

/-! ### Section 1: Smooth partition-of-unity cutoffs -/

/-- A smooth partition of unity `{χ⁻, χ⁺}` on `ℝ` separating `(-∞, 1)` and `(-1, ∞)`. -/
structure CutoffPair where
  /-- Left smooth cutoff `χ⁻ : ℝ → ℝ`. -/
  chiMinus : ℝ → ℝ
  /-- Right smooth cutoff `χ⁺ : ℝ → ℝ`. -/
  chiPlus : ℝ → ℝ
  /-- Smoothness of `χ⁻`. -/
  contDiff_chiMinus : ContDiff ℝ ∞ chiMinus
  /-- Smoothness of `χ⁺`. -/
  contDiff_chiPlus : ContDiff ℝ ∞ chiPlus
  /-- Pointwise partition-of-unity identity `χ⁻(x) + χ⁺(x) = 1`. -/
  add_eq_one : ∀ x, chiMinus x + chiPlus x = 1
  /-- Pointwise nonnegativity `0 ≤ χ⁺(x)`. -/
  nonneg_chiPlus : ∀ x, 0 ≤ chiPlus x
  /-- Pointwise upper bound `χ⁺(x) ≤ 1`. -/
  chiPlus_le_one : ∀ x, chiPlus x ≤ 1
  /-- Topological support of `χ⁻` is contained in `(-∞, 1)`. -/
  tsupport_chiMinus_subset : tsupport chiMinus ⊆ Set.Iio 1
  /-- Topological support of `χ⁺` is contained in `(-1, ∞)`. -/
  tsupport_chiPlus_subset : tsupport chiPlus ⊆ Set.Ioi (-1)

namespace CutoffPair

/-- Two `CutoffPair`s coincide if their left and right cutoffs agree pointwise. -/
@[ext] theorem ext {c₁ c₂ : CutoffPair} (hMinus : ∀ x, c₁.chiMinus x = c₂.chiMinus x)
    (hPlus : ∀ x, c₁.chiPlus x = c₂.chiPlus x) : c₁ = c₂ := by
  have hm := funext hMinus; have hp := funext hPlus
  cases c₁; cases c₂; simp only [mk.injEq]; exact ⟨hm, hp⟩

/-- Two `CutoffPair`s coincide as soon as their right cutoffs `chiPlus` agree pointwise. -/
theorem ext_chiPlus {c₁ c₂ : CutoffPair} (hPlus : ∀ x, c₁.chiPlus x = c₂.chiPlus x) : c₁ = c₂ :=
  ext (fun x ↦ by linarith [c₁.add_eq_one x, c₂.add_eq_one x, hPlus x]) hPlus

/-- Every `c : CutoffPair` satisfies `0 ≤ c.chiMinus x` for all `x : ℝ`. -/
theorem nonneg_chiMinus (c : CutoffPair) (x : ℝ) : 0 ≤ c.chiMinus x := by
  linarith [c.add_eq_one x, c.chiPlus_le_one x]

/-- Every `c : CutoffPair` satisfies `c.chiMinus x ≤ 1` for all `x : ℝ`. -/
theorem chiMinus_le_one (c : CutoffPair) (x : ℝ) : c.chiMinus x ≤ 1 := by
  linarith [c.add_eq_one x, c.nonneg_chiPlus x]

/-- On `[1, ∞)`, `c.chiMinus` vanishes identically. -/
theorem chiMinus_eq_zero_of_one_le (c : CutoffPair) {x : ℝ} (hx : 1 ≤ x) : c.chiMinus x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ not_lt_of_ge hx (c.tsupport_chiMinus_subset h)

/-- On `(-∞, -1]`, `c.chiPlus` vanishes identically. -/
theorem chiPlus_eq_zero_of_le_neg_one (c : CutoffPair) {x : ℝ} (hx : x ≤ -1) : c.chiPlus x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ not_lt_of_ge hx (c.tsupport_chiPlus_subset h)

/-- On `[1, ∞)`, `c.chiPlus` equals `1`. -/
theorem chiPlus_eq_one_of_one_le (c : CutoffPair) {x : ℝ} (hx : 1 ≤ x) : c.chiPlus x = 1 := by
  linarith [c.add_eq_one x, c.chiMinus_eq_zero_of_one_le hx]

/-- On `(-∞, -1]`, `c.chiMinus` equals `1`. -/
theorem chiMinus_eq_one_of_le_neg_one (c : CutoffPair) {x : ℝ} (hx : x ≤ -1) :
    c.chiMinus x = 1 := by linarith [c.add_eq_one x, c.chiPlus_eq_zero_of_le_neg_one hx]

private lemma hasCompactSupport_deriv_of_const_outside {f : ℝ → ℝ}
    (h0 : ∀ x ≤ -1, f x = 0) (h1 : ∀ x, 1 ≤ x → f x = 1) : HasCompactSupport (deriv f) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun x hx ↦ ?_
  by_contra hxIcc; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxIcc; apply hx
  rcases hxIcc with hlt | hgt
  · have hev : f =ᶠ[𝓝 x] 0 := by filter_upwards [Iio_mem_nhds hlt] with y hy; exact h0 y hy.le
    rw [hev.deriv_eq]; simp
  · have hev : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy; exact h1 y hy.le
    rw [hev.deriv_eq]; simp

/-- The derivative `deriv c.chiPlus` has compact support on `ℝ`. -/
theorem hasCompactSupport_deriv_chiPlus (c : CutoffPair) : HasCompactSupport (deriv c.chiPlus) :=
  hasCompactSupport_deriv_of_const_outside
    (fun _ hx ↦ c.chiPlus_eq_zero_of_le_neg_one hx) (fun _ hx ↦ c.chiPlus_eq_one_of_one_le hx)

/-- The derivative `deriv c.chiMinus` has compact support on `ℝ`. -/
theorem hasCompactSupport_deriv_chiMinus (c : CutoffPair) :
    HasCompactSupport (deriv c.chiMinus) := by
  have heq : ∀ x, deriv c.chiMinus x = -deriv (fun y ↦ 1 - c.chiMinus y) x := fun x ↦ by
    have hd := ((c.contDiff_chiMinus.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt
    rw [(hd.const_sub 1).deriv, neg_neg]
  have hsupp : Function.support (deriv c.chiMinus) =
      Function.support (deriv (fun y ↦ 1 - c.chiMinus y)) := by
    ext x; simp only [Function.mem_support, heq x, neg_ne_zero]
  change IsCompact (closure (Function.support (deriv c.chiMinus)))
  rw [hsupp]
  exact hasCompactSupport_deriv_of_const_outside
    (fun x hx ↦ by rw [c.chiMinus_eq_one_of_le_neg_one hx, sub_self])
    (fun x hx ↦ by rw [c.chiMinus_eq_zero_of_one_le hx, sub_zero])

/-- For any two admissible cutoff pairs `c₁, c₂`, `c₁.chiPlus - c₂.chiPlus` is compactly
supported on `ℝ`. -/
theorem hasCompactSupport_chiPlus_sub (c₁ c₂ : CutoffPair) :
    HasCompactSupport (fun x ↦ c₁.chiPlus x - c₂.chiPlus x) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun x hx ↦ ?_
  by_contra hxIcc; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxIcc; apply hx; dsimp only
  rcases hxIcc with hlt | hgt
  · rw [c₁.chiPlus_eq_zero_of_le_neg_one hlt.le, c₂.chiPlus_eq_zero_of_le_neg_one hlt.le, sub_zero]
  · rw [c₁.chiPlus_eq_one_of_one_le hgt.le, c₂.chiPlus_eq_one_of_one_le hgt.le, sub_self]

/-- Canonical smooth cutoff pair constructed via `Real.smoothTransition (x + 1 / 2)`. -/
@[expose] def canonical : CutoffPair where
  chiMinus x := 1 - Real.smoothTransition (x + 1 / 2)
  chiPlus x := Real.smoothTransition (x + 1 / 2)
  contDiff_chiMinus := contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.add contDiff_const))
  contDiff_chiPlus :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.add contDiff_const)
  add_eq_one x := sub_add_cancel 1 _
  nonneg_chiPlus x := Real.smoothTransition.nonneg _
  chiPlus_le_one x := Real.smoothTransition.le_one _
  tsupport_chiMinus_subset := by
    have hsub : Function.support (fun x : ℝ ↦ 1 - Real.smoothTransition (x + 1 / 2)) ⊆
        Set.Iic (1 / 2) := fun x hx ↦ by
      by_contra hlt; rw [Set.mem_Iic, not_le] at hlt
      exact hx (by dsimp; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self])
    exact (closure_minimal hsub isClosed_Iic).trans (Set.Iic_subset_Iio.mpr (by norm_num))
  tsupport_chiPlus_subset := by
    have hsub : Function.support (fun x : ℝ ↦ Real.smoothTransition (x + 1 / 2)) ⊆
        Set.Ici (-1 / 2) := fun x hx ↦ by
      by_contra hlt; rw [Set.mem_Ici, not_le] at hlt
      exact hx (Real.smoothTransition.zero_of_nonpos (by linarith))
    exact (closure_minimal hsub isClosed_Ici).trans (Set.Ici_subset_Ioi.mpr (by norm_num))

@[simp, grind =] theorem canonical_chiPlus_apply (x : ℝ) :
    canonical.chiPlus x = Real.smoothTransition (x + 1 / 2) := rfl

@[simp, grind =] theorem canonical_chiMinus_apply (x : ℝ) :
    canonical.chiMinus x = 1 - Real.smoothTransition (x + 1 / 2) := rfl

end CutoffPair

/-! ### Section 2: Whole-line `H¹(ℝ)` and `W^{1,∞}(ℝ)` representatives and constructors -/

/-- Any `1 / 2`-Hölder-continuous function in `L²(ℝ)` vanishes along the cocompact filter. -/
theorem tendsto_cocompact_zero_of_holderWith_memLp {f : ℝ → ℝ} {C : ℝ≥0} {α : ℝ≥0}
    (hα : (α : ℝ) = 1 / 2) (hf_hol : HolderWith C α f)
    (hf_mem : MemLp f 2 (volume : Measure ℝ)) : Tendsto f (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ R : ℝ, ∃ x : ℝ, R ≤ |x| ∧ ε ≤ |f x| := fun R ↦ by
    obtain ⟨x, hfx, hxR⟩ := (hfreq.and_eventually
      (isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact).exists
    rw [mem_Icc, not_and_or, not_le, not_le] at hxR
    rcases hxR with h | h
    · exact ⟨x, le_trans (by linarith) (neg_le_abs x), by simpa [Real.dist_eq] using hfx⟩
    · exact ⟨x, le_trans h.le (le_abs_self x), by simpa [Real.dist_eq] using hfx⟩
  let δ : ℝ := min 1 ((ε / (2 * ((C : ℝ) + 1))) ^ 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hosc : ∀ x y : ℝ, |y - x| < δ → |f y - f x| ≤ ε / 2 := fun x y hyx ↦ by
    have hed := hf_hol y x
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, hα,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (y - x)) (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at hed
    have hle : |f y - f x| ≤ (C : ℝ) * |y - x| ^ (1 / 2 : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
    have hsq : |y - x| ^ (1 / 2 : ℝ) ≤ ε / (2 * ((C : ℝ) + 1)) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hyx.le.trans (min_le_right _ _)⟩
    have h1 : (C : ℝ) * (ε / (2 * ((C : ℝ) + 1))) = ((C : ℝ) / ((C : ℝ) + 1)) * (ε / 2) := by
      rw [mul_comm 2 ((C : ℝ) + 1), ← div_div]; ring
    have hdiv : ((C : ℝ) / ((C : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc |f y - f x| ≤ (C : ℝ) * (ε / (2 * ((C : ℝ) + 1))) :=
          hle.trans (mul_le_mul_of_nonneg_left hsq (NNReal.coe_nonneg C))
      _ = ((C : ℝ) / ((C : ℝ) + 1)) * (ε / 2) := h1
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = ε / 2 := one_mul _
  let step : ℝ → ℝ := fun r ↦ Classical.choose (hfreq' (r + 3))
  let x : ℕ → ℝ := Nat.rec (step 0) (fun _ prev ↦ step |prev|)
  have hx_val (n : ℕ) : ε ≤ |f (x n)| := by
    induction n with
    | zero => exact (Classical.choose_spec (hfreq' (0 + 3))).2
    | succ n _ => exact (Classical.choose_spec (hfreq' (|x n| + 3))).2
  have hx_gap {m n : ℕ} (hmn : m < n) : |x m| + 3 ≤ |x n| := by
    induction n with
    | zero => exact absurd hmn (Nat.not_lt_zero _)
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact (ih hlt).trans ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans
          (Classical.choose_spec (hfreq' (|x n| + 3))).1)
      · exact (Classical.choose_spec (hfreq' (|x m| + 3))).1
  have hdisj : Pairwise fun m n ↦ Disjoint (ball (x m) δ) (ball (x n) δ) := by
    have hlt {m n : ℕ} (hmn : m < n) : Disjoint (ball (x m) δ) (ball (x n) δ) := by
      rw [Set.disjoint_iff]; rintro y ⟨hym, hyn⟩; rw [mem_ball, Real.dist_eq] at hym hyn
      have h1 : |x n| - |x m| ≤ |x n - x m| := abs_sub_abs_le_abs_sub _ _
      have h2 : |x n - x m| ≤ |y - x m| + |y - x n| := by
        simpa [Real.dist_eq, abs_sub_comm, add_comm] using dist_triangle (x n) y (x m)
      have hδ1 : δ ≤ 1 := min_le_left _ _; linarith [hx_gap hmn]
    intro m n hmn; rcases lt_trichotomy m n with h | rfl | h
    · exact hlt h
    · exact absurd rfl hmn
    · exact (hlt h).symm
  have hint_sq : Integrable (fun y : ℝ ↦ (f y) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf_mem.aestronglyMeasurable).mp hf_mem
  have hball_lb (n : ℕ) : (ε / 2) ^ 2 * (2 * δ) ≤ ∫ y in ball (x n) δ, (f y) ^ 2 := by
    have hmono : ∫ _ in ball (x n) δ, (ε / 2) ^ 2 ≤ ∫ y in ball (x n) δ, (f y) ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_sq.integrableOn
        measurableSet_ball fun y hy ↦ ?_
      rw [mem_ball, Real.dist_eq] at hy
      have h3 : ε / 2 ≤ |f y| := by
        have hosc' : |f (x n) - f y| ≤ ε / 2 := by rw [abs_sub_comm]; exact hosc (x n) y hy
        linarith [hx_val n, abs_sub_abs_le_abs_sub (f (x n)) (f y)]
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h3 2
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_ball hδ_pos.le] at hmono; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ y : ℝ, (f y) ^ 2) / ((ε / 2) ^ 2 * (2 * δ)))
  have hsum : (N : ℝ) * ((ε / 2) ^ 2 * (2 * δ)) ≤ ∫ y : ℝ, (f y) ^ 2 := by
    calc (N : ℝ) * ((ε / 2) ^ 2 * (2 * δ))
        = ∑ _ ∈ Finset.range N, (ε / 2) ^ 2 * (2 * δ) := by simp
      _ ≤ ∑ n ∈ Finset.range N, ∫ y in ball (x n) δ, (f y) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hball_lb n
      _ = ∫ y in (⋃ n ∈ Finset.range N, ball (x n) δ), (f y) ^ 2 :=
          (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_ball)
            (hdisj.set_pairwise _) (fun _ _ ↦ hint_sq.integrableOn)).symm
      _ ≤ ∫ y : ℝ, (f y) ^ 2 :=
          setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hpos_c : 0 < (ε / 2) ^ 2 * (2 * δ) := by positivity
  rw [div_lt_iff₀ hpos_c] at hN; linarith

/-- Canonical continuous representative map `H¹(ℝ) →L[ℝ] C₀(ℝ, ℝ)` via Morrey's embedding. -/
def h1ContinuousRep : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] C₀(ℝ, ℝ) :=
  let emb : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) →L[ℝ] (ℝ →ᵇ ℝ) :=
    HolderSpace.toBoundedContinuousFunctionCLM.comp
      (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)))
  let toC0 : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) → C₀(ℝ, ℝ) := fun u ↦
    let g := W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) u
    { toContinuousMap := (HolderSpace.toBoundedContinuousFunctionCLM g).toContinuousMap
      zero_at_infty' := by
        have hv : MemLp (W1p.value u : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞) (volume : Measure ℝ) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value u)
        have hae := W1p.value_ae_eq_morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
          (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) u
        simpa [HolderSpace.toBoundedContinuousFunctionCLM_apply] using
          tendsto_cocompact_zero_of_holderWith_memLp (by norm_num) g.holderWith (hv.ae_eq hae) }
  LinearMap.mkContinuous
    { toFun := fun u ↦ toC0 u
      map_add' := fun u v ↦ ZeroAtInftyContinuousMap.toBCF_injective ℝ ℝ <| by
        change emb (u + v) = emb u + emb v; exact map_add emb u v
      map_smul' := fun c u ↦ ZeroAtInftyContinuousMap.toBCF_injective ℝ ℝ <| by
        change emb (c • u) = c • emb u; exact map_smul emb c u }
    ‖emb‖ fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact emb.le_opNorm u

/-- For every `u ∈ H¹(ℝ)`, `h1ContinuousRep u` agrees almost everywhere with `W1p.value u`. -/
theorem h1ContinuousRep_ae_eq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ContinuousRep u : ℝ → ℝ) =ᵐ[volume] W1p.value u := by
  let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
  filter_upwards [(W1p.value_ae_eq_morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
    (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) u').symm] with x hx
  dsimp only [h1ContinuousRep]; rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change ((HolderSpace.toBoundedContinuousFunctionCLM
    (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) u') : ℝ →ᵇ ℝ) : ℝ → ℝ) x =
    (W1p.value u : ℝ → ℝ) x
  rw [HolderSpace.toBoundedContinuousFunctionCLM_apply,
    HolderSpace.toBoundedContinuousFunction_apply]
  exact hx

/-- The continuous representative map `h1ContinuousRep` on `H¹(ℝ)` is injective. -/
theorem h1ContinuousRep_injective : Function.Injective h1ContinuousRep := by
  intro u v huv; apply W1p.ext_value; apply Lp.ext
  have hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume] W1p.value v :=
    (h1ContinuousRep_ae_eq u).symm.trans ((congrArg (fun f : C₀(ℝ, ℝ) ↦ (f : ℝ → ℝ)) huv) ▸
      h1ContinuousRep_ae_eq v)
  simpa only [Opens.coe_top, Measure.restrict_univ] using hae

/-- Fundamental theorem of calculus for `h1ContinuousRep u` along any interval `a..b`. -/
theorem h1ContinuousRep_sub_eq_intervalIntegral (u : W1p (volume : Measure ℝ) ⊤ 2) (a b : ℝ) :
    h1ContinuousRep u b - h1ContinuousRep u a = ∫ x in a..b, W1p.gradient u x := by
  have hloc : LocallyIntegrable (W1p.gradient u : ℝ → ℝ) (volume : Measure ℝ) :=
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.memLp (W1p.gradient u) : MemLp _ 2 _).locallyIntegrable (by norm_num)
  have hw : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (h1ContinuousRep u : ℝ → ℝ)
      (W1p.gradient u : ℝ → ℝ) 1 :=
    (((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1).congr_ae
      (ae_restrict_of_ae (h1ContinuousRep_ae_eq u).symm)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)
  exact sub_eq_intervalIntegral_of_hasWeakLineDerivOn (map_continuous (h1ContinuousRep u)) hloc hw
    a b

/-- Construct an element of `H¹(ℝ)` from `f, f' ∈ L²(ℝ)` such that `f'` is the weak derivative
of `f` on `ℝ`. -/
def h1OfWeakDeriv {f f' : ℝ → ℝ}
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp f' 2 (volume : Measure ℝ))
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  have hf0' : MemLp f 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  have hf1' : MemLp f' 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  W1p.mk (hf0'.toLp f) (hf1'.toLp f') <| by
    have hw : HasWeakFDerivOn (volume : Measure ℝ) ⊤ f (fun x ↦ innerSL ℝ (f' x)) := by
      refine hasWeakFDerivOn_iff.mpr fun t ↦ ?_
      have hs := hweak.smul_direction t; rw [smul_eq_mul, mul_one] at hs
      exact hs.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
    refine (hw.congr_ae hf0'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hf1'.coeFn_toLp] with x hx; rw [hx]

/-- When `f` is continuous, `h1ContinuousRep (h1OfWeakDeriv hf0 hf1 hweak)` equals `f`
everywhere on `ℝ`. -/
@[grind =] theorem h1ContinuousRep_h1OfWeakDeriv {f f' : ℝ → ℝ}
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp f' 2 (volume : Measure ℝ))
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1) (hf_cont : Continuous f) :
    (h1ContinuousRep (h1OfWeakDeriv hf0 hf1 hweak) : ℝ → ℝ) = f := by
  refine (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (map_continuous (h1ContinuousRep _)) hf_cont).mp ?_
  have hf0' : MemLp f 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  refine (h1ContinuousRep_ae_eq _).trans ?_; rw [h1OfWeakDeriv, W1p.value_mk]
  exact hf0'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)

/-- Almost-everywhere weak gradient formula for `h1OfWeakDeriv`. -/
theorem gradient_h1OfWeakDeriv_ae {f f' : ℝ → ℝ}
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp f' 2 (volume : Measure ℝ))
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1) :
    (W1p.gradient (h1OfWeakDeriv hf0 hf1 hweak) : ℝ → ℝ) =ᵐ[volume] f' := by
  have hf1' : MemLp f' 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  rw [h1OfWeakDeriv, W1p.gradient_mk]
  exact hf1'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)

/-- Construct an element of `H¹(ℝ)` from a locally Lipschitz function `f : ℝ → ℝ` with
`f, deriv f ∈ L²(ℝ)`. -/
def h1OfLocallyLipschitz {f : ℝ → ℝ} (hf_lip : LocallyLipschitzOn (⊤ : Opens ℝ) f)
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp (deriv f) 2 (volume : Measure ℝ)) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  h1OfWeakDeriv hf0 hf1 <|
    ((hf_lip.hasWeakFDerivOn_fderiv
      (μ := (volume : Measure ℝ))).hasWeakLineDerivOn 1).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)

/-- Pointwise agreement of `h1ContinuousRep (h1OfLocallyLipschitz hf_lip hf0 hf1)` with `f`. -/
@[grind =] theorem h1ContinuousRep_h1OfLocallyLipschitz {f : ℝ → ℝ}
    (hf_lip : LocallyLipschitzOn (⊤ : Opens ℝ) f)
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp (deriv f) 2 (volume : Measure ℝ)) :
    (h1ContinuousRep (h1OfLocallyLipschitz hf_lip hf0 hf1) : ℝ → ℝ) = f :=
  h1ContinuousRep_h1OfWeakDeriv hf0 hf1 _ (continuousOn_univ.mp hf_lip.continuousOn)

/-- Almost-everywhere weak gradient formula for `h1OfLocallyLipschitz`. -/
theorem gradient_h1OfLocallyLipschitz_ae {f : ℝ → ℝ}
    (hf_lip : LocallyLipschitzOn (⊤ : Opens ℝ) f)
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp (deriv f) 2 (volume : Measure ℝ)) :
    (W1p.gradient (h1OfLocallyLipschitz hf_lip hf0 hf1) : ℝ → ℝ) =ᵐ[volume] deriv f :=
  gradient_h1OfWeakDeriv_ae hf0 hf1 _

/-- Canonical bounded Lipschitz representative map `W^{1,∞}(ℝ) →L[ℝ] (ℝ →ᵇ ℝ)`. -/
def w1InftyRep : W1p (volume : Measure ℝ) ⊤ ⊤ →L[ℝ] (ℝ →ᵇ ℝ) :=
  let mkFun : W1p (volume : Measure ℝ) ⊤ ⊤ → (ℝ →ᵇ ℝ) := fun u ↦
    let hw : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (W1p.value u : ℝ → ℝ)
        (W1p.gradient u : ℝ → ℝ) 1 :=
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by simp)
    let hex := hw.exists_ae_eq_add_intervalIntegral_top 0
    let g : ℝ → ℝ := fun t ↦ Classical.choose hex + ∫ s in (0 : ℝ)..t, (W1p.gradient u : ℝ → ℝ) s
    let hg_int : LocallyIntegrable (W1p.gradient u : ℝ → ℝ) (volume : Measure ℝ) :=
      locallyIntegrableOn_univ.mp (W1p.locallyIntegrableOn_gradient u)
    let hg_cont : Continuous g := continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦
        MeasureTheory.IntegrableOn.intervalIntegrable
          (hg_int.integrableOn_isCompact isCompact_uIcc)) 0)
    have hall : ∀ x : ℝ, ‖g x‖ ≤ ‖W1p.value u‖ := by
      have hv : ∀ᵐ x ∂volume, ‖(W1p.value u : ℝ → ℝ) x‖ ≤ ‖W1p.value u‖ := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.ae_norm_le_norm_top (W1p.value u)
      have hval_bnd : ∀ᵐ x ∂volume, ‖g x‖ ≤ ‖W1p.value u‖ := by
        filter_upwards [Classical.choose_spec hex, hv] with x h1 h2
        change ‖Classical.choose hex + ∫ s in (0 : ℝ)..x, (W1p.gradient u : ℝ → ℝ) s‖ ≤
          ‖W1p.value u‖
        rw [← h1]; exact h2
      exact Set.eq_univ_iff_forall.mp
        ((isClosed_le hg_cont.norm continuous_const).ae_eq_univ_iff_eq.mp (ae_eq_univ.mpr hval_bnd))
    BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont ‖W1p.value u‖ hall
  have hae : ∀ u, (mkFun u : ℝ → ℝ) =ᵐ[volume] W1p.value u := fun u ↦
    (Classical.choose_spec ((((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)).exists_ae_eq_add_intervalIntegral_top 0)).symm
  LinearMap.mkContinuous
    { toFun := mkFun
      map_add' := fun u v ↦ BoundedContinuousFunction.ext fun x ↦ by
        refine congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ)
          (map_continuous (mkFun (u + v)))
          ((map_continuous (mkFun u)).add (map_continuous (mkFun v)))).mp ?_) x
        have hval : (W1p.value (u + v) : ℝ → ℝ) =ᵐ[volume]
            (W1p.value u : ℝ → ℝ) + (W1p.value v : ℝ → ℝ) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using W1p.value_add_ae u v
        exact (hae (u + v)).trans (hval.trans ((hae u).symm.add (hae v).symm))
      map_smul' := fun c u ↦ BoundedContinuousFunction.ext fun x ↦ by
        refine congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ)
          (map_continuous (mkFun (c • u)))
          ((map_continuous (mkFun u)).const_smul c)).mp ?_) x
        have hval : (W1p.value (c • u) : ℝ → ℝ) =ᵐ[volume] c • (W1p.value u : ℝ → ℝ) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using W1p.value_smul_ae c u
        exact (hae (c • u)).trans (hval.trans ((hae u).symm.const_smul c)) }
    1 fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
        (norm_nonneg (W1p.value u)) _).trans (W1p.norm_value_le u)

/-- For every `u ∈ W^{1,∞}(ℝ)`, `w1InftyRep u` agrees almost everywhere with `W1p.value u`. -/
theorem w1InftyRep_ae_eq (u : W1p (volume : Measure ℝ) ⊤ ⊤) :
    (w1InftyRep u : ℝ → ℝ) =ᵐ[volume] W1p.value u :=
  (Classical.choose_spec ((((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1).congr_ae_deriv
    (Eventually.of_forall fun _ ↦ by simp)).exists_ae_eq_add_intervalIntegral_top 0)).symm

/-- Fundamental theorem of calculus for `w1InftyRep u` along any interval `a..b`. -/
theorem w1InftyRep_sub_eq_intervalIntegral (u : W1p (volume : Measure ℝ) ⊤ ⊤) (a b : ℝ) :
    w1InftyRep u b - w1InftyRep u a = ∫ x in a..b, W1p.gradient u x := by
  have hloc : LocallyIntegrable (W1p.gradient u : ℝ → ℝ) (volume : Measure ℝ) :=
    locallyIntegrableOn_univ.mp (W1p.locallyIntegrableOn_gradient u)
  have hw : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (w1InftyRep u : ℝ → ℝ)
      (W1p.gradient u : ℝ → ℝ) 1 :=
    (((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)).congr_ae (ae_restrict_of_ae (w1InftyRep_ae_eq u).symm)
  exact sub_eq_intervalIntegral_of_hasWeakLineDerivOn (map_continuous (w1InftyRep u)) hloc hw a b

/-- Every `w1InftyRep u` is globally Lipschitz with Lipschitz constant `‖W1p.gradient u‖₊`. -/
theorem lipschitzWith_w1InftyRep (u : W1p (volume : Measure ℝ) ⊤ ⊤) :
    LipschitzWith ‖W1p.gradient u‖₊ (w1InftyRep u) := by
  have hloc : LocallyIntegrable (W1p.gradient u : ℝ → ℝ) (volume : Measure ℝ) :=
    locallyIntegrableOn_univ.mp (W1p.locallyIntegrableOn_gradient u)
  have hg_bnd : ∀ᵐ x ∂volume, ‖(W1p.gradient u : ℝ → ℝ) x‖ ≤ ‖W1p.gradient u‖ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.ae_norm_le_norm_top (W1p.gradient u)
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, w1InftyRep_sub_eq_intervalIntegral u b a, ← Real.norm_eq_abs]
  have hle : ‖∫ s in b..a, (W1p.gradient u : ℝ → ℝ) s‖ ≤
      ∫ s in Ι b a, ‖(W1p.gradient u : ℝ → ℝ) s‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hint1 : IntegrableOn (fun s ↦ ‖(W1p.gradient u : ℝ → ℝ) s‖) (Ι b a) volume :=
    IntegrableOn.mono_set (hloc.integrableOn_isCompact isCompact_uIcc).norm uIoc_subset_uIcc
  have hmeas_uIoc : volume (Ι b a) ≠ ⊤ := by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top
  have hmono : ∫ s in Ι b a, ‖(W1p.gradient u : ℝ → ℝ) s‖ ≤ ∫ _ in Ι b a, ‖W1p.gradient u‖ :=
    setIntegral_mono_ae_restrict hint1 (integrableOn_const hmeas_uIoc) (ae_restrict_of_ae hg_bnd)
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_uIoc,
    ENNReal.toReal_ofReal (abs_nonneg _), mul_comm, ← coe_nnNorm] at hmono
  exact hle.trans hmono

/-- The continuous representative map `w1InftyRep` on `W^{1,∞}(ℝ)` is injective. -/
theorem w1InftyRep_injective : Function.Injective w1InftyRep := by
  intro u v huv; apply W1p.ext_value; apply Lp.ext
  have hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume] W1p.value v :=
    (w1InftyRep_ae_eq u).symm.trans ((congrArg (fun f : ℝ →ᵇ ℝ ↦ (f : ℝ → ℝ)) huv) ▸
      w1InftyRep_ae_eq v)
  simpa only [Opens.coe_top, Measure.restrict_univ] using hae

/-- Construct an element of `W^{1,∞}(ℝ)` from a bounded continuous function `f : ℝ → ℝ` with
weak derivative `f' ∈ L^∞(ℝ)`. -/
def w1InftyOfWeakDeriv {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1)
    (hf' : MemLp f' ⊤ (volume : Measure ℝ)) : W1p (volume : Measure ℝ) ⊤ ⊤ :=
  have hf0 : MemLp f ⊤ (volume : Measure ℝ) :=
    memLp_top_of_bound hf_cont.aestronglyMeasurable hf_bdd.choose
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd.choose_spec x)
  have hf0' : MemLp f ⊤ ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  have hf1' : MemLp f' ⊤ ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  W1p.mk (hf0'.toLp f) (hf1'.toLp f') <| by
    have hw : HasWeakFDerivOn (volume : Measure ℝ) ⊤ f (fun x ↦ innerSL ℝ (f' x)) := by
      refine hasWeakFDerivOn_iff.mpr fun t ↦ ?_
      have hs := hweak.smul_direction t; rw [smul_eq_mul, mul_one] at hs
      exact hs.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
    refine (hw.congr_ae hf0'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hf1'.coeFn_toLp] with x hx; rw [hx]

/-- Pointwise agreement of `w1InftyRep (w1InftyOfWeakDeriv hf_cont hf_bdd hweak hf')` with `f`. -/
@[grind =] theorem w1InftyRep_w1InftyOfWeakDeriv {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1)
    (hf' : MemLp f' ⊤ (volume : Measure ℝ)) :
    (w1InftyRep (w1InftyOfWeakDeriv hf_cont hf_bdd hweak hf') : ℝ → ℝ) = f := by
  refine (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (map_continuous (w1InftyRep _)) hf_cont).mp ?_
  have hf0 : MemLp f ⊤ (volume : Measure ℝ) :=
    memLp_top_of_bound hf_cont.aestronglyMeasurable hf_bdd.choose
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd.choose_spec x)
  have hf0' : MemLp f ⊤ ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  refine (w1InftyRep_ae_eq _).trans ?_; rw [w1InftyOfWeakDeriv, W1p.value_mk]
  exact hf0'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)

/-- Construct an element of `W^{1,∞}(ℝ)` from a bounded globally Lipschitz function `f : ℝ → ℝ`. -/
def w1InftyOfLipschitz {f : ℝ → ℝ} {K : ℝ≥0} (hf_lip : LipschitzWith K f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) : W1p (volume : Measure ℝ) ⊤ ⊤ :=
  have hf_loc : LocallyLipschitzOn (⊤ : Opens ℝ) f := fun x _ ↦
    let ⟨C, t, ht, hC⟩ := hf_lip.locallyLipschitz x
    ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  have hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f (deriv f) 1 :=
    ((hf_loc.hasWeakFDerivOn_fderiv
      (μ := (volume : Measure ℝ))).hasWeakLineDerivOn 1).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)
  have hf' : MemLp (deriv f) ⊤ (volume : Measure ℝ) := by
    refine memLp_top_of_bound (aestronglyMeasurable_deriv f volume) (K : ℝ)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hdiff : DifferentiableAt ℝ f x
    · have hslope : Tendsto (fun y : ℝ ↦ ‖(y - x)⁻¹ • (f y - f x)‖) (𝓝[≠] x)
          (𝓝 ‖deriv f x‖) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).norm
      refine le_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
      rw [smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
      have hdist : |f y - f x| ≤ (K : ℝ) * |y - x| := by
        simpa [Real.dist_eq] using hf_lip.dist_le_mul y x
      have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hy)
      calc |y - x|⁻¹ * |f y - f x| ≤ |y - x|⁻¹ * ((K : ℝ) * |y - x|) :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hpos.le)
        _ = K := by field_simp
    · rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero]; exact K.coe_nonneg
  w1InftyOfWeakDeriv hf_lip.continuous hf_bdd hweak hf'

/-- Pointwise agreement of `w1InftyRep (w1InftyOfLipschitz hf_lip hf_bdd)` with `f`. -/
@[grind =] theorem w1InftyRep_w1InftyOfLipschitz {f : ℝ → ℝ} {K : ℝ≥0}
    (hf_lip : LipschitzWith K f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) :
    (w1InftyRep (w1InftyOfLipschitz hf_lip hf_bdd) : ℝ → ℝ) = f := by
  dsimp only [w1InftyOfLipschitz]
  exact w1InftyRep_w1InftyOfWeakDeriv hf_lip.continuous hf_bdd _ _

/-- A function `f : ℝ → ℝ` lies in the range of `w1InftyRep` if and only if `f` is bounded and
globally Lipschitz on `ℝ`. -/
theorem mem_range_w1InftyRep_iff {f : ℝ → ℝ} :
    f ∈ Set.range (fun u : W1p (volume : Measure ℝ) ⊤ ⊤ ↦ (w1InftyRep u : ℝ → ℝ)) ↔
      (∃ M, ∀ x, |f x| ≤ M) ∧ (∃ K : ℝ≥0, LipschitzWith K f) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨‖w1InftyRep u‖, fun x ↦ ?_⟩, ⟨‖W1p.gradient u‖₊, lipschitzWith_w1InftyRep u⟩⟩
    simpa only [Real.norm_eq_abs] using (w1InftyRep u).norm_coe_le_norm x
  · rintro ⟨hf_bdd, ⟨K, hf_lip⟩⟩
    exact ⟨w1InftyOfLipschitz hf_lip hf_bdd, w1InftyRep_w1InftyOfLipschitz hf_lip hf_bdd⟩

/-! ### Section 3: The whole-line energy space `E(ℝ) = {f ∈ C_b(ℝ, ℝ) | f' ∈ L²(ℝ)}` -/

/-- The whole-line finite-energy Banach space `E(ℝ) = {f ∈ C_b(ℝ, ℝ) | f' ∈ L²(ℝ)}` equipped
with the norm `‖f‖ = ‖f‖_{C_b(ℝ)} + ‖f'‖_{L²(ℝ)}`. -/
structure RealLineEnergySpace where
  /-- Underlying bounded continuous function `ℝ →ᵇ ℝ`. -/
  toBCFFun : ℝ →ᵇ ℝ
  /-- Weak derivative in `L²(ℝ)`. -/
  dxFun : Lp ℝ 2 (volume : Measure ℝ)
  /-- Proof that `dxFun` is the weak derivative of `toBCFFun` on `ℝ`. -/
  hasWeakDeriv' : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ toBCFFun dxFun 1

namespace RealLineEnergySpace

/-- Coercion from `RealLineEnergySpace` to functions `ℝ → ℝ`. -/
instance instCoeFun : CoeFun RealLineEnergySpace (fun _ ↦ ℝ → ℝ) :=
  ⟨fun f x ↦ f.toBCFFun x⟩

/-- Two elements of `RealLineEnergySpace` are equal if and only if they agree pointwise on `ℝ`. -/
@[ext] theorem ext {f g : RealLineEnergySpace} (h : ∀ x, f x = g x) : f = g := by
  have hb : f.toBCFFun = g.toBCFFun := BoundedContinuousFunction.ext h
  have hd : f.dxFun = g.dxFun := Lp.ext <| by
    have h1 : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (f.toBCFFun : ℝ → ℝ) f.dxFun 1 :=
      f.hasWeakDeriv'
    have h2 : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (f.toBCFFun : ℝ → ℝ) g.dxFun 1 := by
      simpa only [hb] using g.hasWeakDeriv'
    simpa only [Opens.coe_top, Measure.restrict_univ] using h1.ae_eq h2
  cases f; cases g; simp only [mk.injEq]; exact ⟨hb, hd⟩

/-- Zero element of `RealLineEnergySpace`. -/
instance instZero : Zero RealLineEnergySpace :=
  ⟨⟨0, 0, ((hasWeakLineDerivOn_zero :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (0 : ℝ → ℝ) (0 : ℝ → ℝ) 1).congr_ae_deriv
    ((Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)).symm.filter_mono
      (ae_mono Measure.restrict_le_self)))⟩⟩

/-- Pointwise addition on `RealLineEnergySpace`. -/
instance instAdd : Add RealLineEnergySpace :=
  ⟨fun f g ↦ ⟨f.toBCFFun + g.toBCFFun, f.dxFun + g.dxFun,
    (f.hasWeakDeriv'.add g.hasWeakDeriv').congr_ae_deriv
      ((Lp.coeFn_add f.dxFun g.dxFun).symm.filter_mono (ae_mono Measure.restrict_le_self))⟩⟩

/-- Pointwise negation on `RealLineEnergySpace`. -/
instance instNeg : Neg RealLineEnergySpace :=
  ⟨fun f ↦ ⟨-f.toBCFFun, -f.dxFun,
    f.hasWeakDeriv'.neg.congr_ae_deriv
      ((Lp.coeFn_neg f.dxFun).symm.filter_mono (ae_mono Measure.restrict_le_self))⟩⟩

/-- Pointwise subtraction on `RealLineEnergySpace`. -/
instance instSub : Sub RealLineEnergySpace :=
  ⟨fun f g ↦ ⟨f.toBCFFun - g.toBCFFun, f.dxFun - g.dxFun,
    (f.hasWeakDeriv'.sub g.hasWeakDeriv').congr_ae_deriv
      ((Lp.coeFn_sub f.dxFun g.dxFun).symm.filter_mono (ae_mono Measure.restrict_le_self))⟩⟩

/-- Natural-number scalar multiplication on `RealLineEnergySpace`. -/
instance instSMulNat : SMul ℕ RealLineEnergySpace :=
  ⟨fun n f ↦ ⟨n • f.toBCFFun, n • f.dxFun, by
    have h := (f.hasWeakDeriv'.const_smul (n : ℝ)).congr_ae_deriv
      ((Lp.coeFn_smul (n : ℝ) f.dxFun).symm.filter_mono (ae_mono Measure.restrict_le_self))
    simpa only [← Nat.cast_smul_eq_nsmul ℝ, FunLike.coe_smul] using h⟩⟩

/-- Integer scalar multiplication on `RealLineEnergySpace`. -/
instance instSMulInt : SMul ℤ RealLineEnergySpace :=
  ⟨fun n f ↦ ⟨n • f.toBCFFun, n • f.dxFun, by
    have h := (f.hasWeakDeriv'.const_smul (n : ℝ)).congr_ae_deriv
      ((Lp.coeFn_smul (n : ℝ) f.dxFun).symm.filter_mono (ae_mono Measure.restrict_le_self))
    simpa only [← Int.cast_smul_eq_zsmul ℝ, FunLike.coe_smul] using h⟩⟩

/-- Real scalar multiplication on `RealLineEnergySpace`. -/
instance instSMulReal : SMul ℝ RealLineEnergySpace :=
  ⟨fun c f ↦ ⟨c • f.toBCFFun, c • f.dxFun,
    (f.hasWeakDeriv'.const_smul c).congr_ae_deriv
      ((Lp.coeFn_smul c f.dxFun).symm.filter_mono (ae_mono Measure.restrict_le_self))⟩⟩

@[simp] theorem zero_apply (x : ℝ) : (0 : RealLineEnergySpace) x = 0 := rfl

@[simp] theorem add_apply (f g : RealLineEnergySpace) (x : ℝ) : (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : RealLineEnergySpace) (x : ℝ) : (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : RealLineEnergySpace) (x : ℝ) : (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (c : ℝ) (f : RealLineEnergySpace) (x : ℝ) : (c • f) x = c * f x := rfl

/-- Additive commutative group structure on `RealLineEnergySpace`. -/
instance instAddCommGroup : AddCommGroup RealLineEnergySpace :=
  Function.Injective.addCommGroup toBCFFun
    (fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `RealLineEnergySpace`. -/
instance instModule : Module ℝ RealLineEnergySpace :=
  Function.Injective.module ℝ
    ({ toFun := toBCFFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      RealLineEnergySpace →+ (ℝ →ᵇ ℝ))
    (fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x) (fun _ _ ↦ rfl)

/-- Norm `‖f‖ = ‖f.toBCFFun‖ + ‖f.dxFun‖` on `RealLineEnergySpace`. -/
instance instNorm : Norm RealLineEnergySpace := ⟨fun f ↦ ‖f.toBCFFun‖ + ‖f.dxFun‖⟩

/-- Normed additive commutative group structure on `RealLineEnergySpace`. -/
instance instNormedAddCommGroup : NormedAddCommGroup RealLineEnergySpace where
  dist f g := ‖-f + g‖
  dist_self f := by
    have h0 : -f + f = 0 := neg_add_cancel f
    change ‖(-f + f).toBCFFun‖ + ‖(-f + f).dxFun‖ = 0; rw [h0]
    change ‖(0 : ℝ →ᵇ ℝ)‖ + ‖(0 : Lp ℝ 2 (volume : Measure ℝ))‖ = 0; simp
  dist_comm f g := by
    change ‖-f.toBCFFun + g.toBCFFun‖ + ‖-f.dxFun + g.dxFun‖ =
      ‖-g.toBCFFun + f.toBCFFun‖ + ‖-g.dxFun + f.dxFun‖
    rw [show -f.toBCFFun + g.toBCFFun = -(-g.toBCFFun + f.toBCFFun) by abel, norm_neg,
      show -f.dxFun + g.dxFun = -(-g.dxFun + f.dxFun) by abel, norm_neg]
  dist_triangle f g h := by
    change ‖-f.toBCFFun + h.toBCFFun‖ + ‖-f.dxFun + h.dxFun‖ ≤
      (‖-f.toBCFFun + g.toBCFFun‖ + ‖-f.dxFun + g.dxFun‖) +
      (‖-g.toBCFFun + h.toBCFFun‖ + ‖-g.dxFun + h.dxFun‖)
    rw [show -f.toBCFFun + h.toBCFFun = (-f.toBCFFun + g.toBCFFun) + (-g.toBCFFun + h.toBCFFun)
        by abel,
      show -f.dxFun + h.dxFun = (-f.dxFun + g.dxFun) + (-g.dxFun + h.dxFun) by abel]
    linarith [norm_add_le (-f.toBCFFun + g.toBCFFun) (-g.toBCFFun + h.toBCFFun),
      norm_add_le (-f.dxFun + g.dxFun) (-g.dxFun + h.dxFun)]
  eq_of_dist_eq_zero {f g} hfg := by
    change ‖-f.toBCFFun + g.toBCFFun‖ + ‖-f.dxFun + g.dxFun‖ = 0 at hfg
    have h1 : ‖-f.toBCFFun + g.toBCFFun‖ = 0 := by
      linarith [norm_nonneg (-f.toBCFFun + g.toBCFFun), norm_nonneg (-f.dxFun + g.dxFun)]
    exact ext fun x ↦ DFunLike.congr_fun (neg_add_eq_zero.mp (norm_eq_zero.mp h1)) x
  dist_eq _ _ := rfl

/-- Real normed space structure on `RealLineEnergySpace`. -/
instance instNormedSpace : NormedSpace ℝ RealLineEnergySpace where
  norm_smul_le c f := by
    change ‖c • f.toBCFFun‖ + ‖c • f.dxFun‖ ≤ ‖c‖ * (‖f.toBCFFun‖ + ‖f.dxFun‖)
    rw [norm_smul, norm_smul, mul_add]

/-- Continuous linear inclusion `RealLineEnergySpace →L[ℝ] (ℝ →ᵇ ℝ)`. -/
def toBCF : RealLineEnergySpace →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := toBCFFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]; change ‖f.toBCFFun‖ ≤ ‖f.toBCFFun‖ + ‖f.dxFun‖; linarith [norm_nonneg f.dxFun]

/-- Continuous linear weak-derivative map `RealLineEnergySpace →L[ℝ] Lp ℝ 2 volume`. -/
def dx : RealLineEnergySpace →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := dxFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]; change ‖f.dxFun‖ ≤ ‖f.toBCFFun‖ + ‖f.dxFun‖; linarith [norm_nonneg f.toBCFFun]

@[simp, grind =] theorem toBCF_apply (f : RealLineEnergySpace) (x : ℝ) : f.toBCF x = f x := by
  rw [toBCF]; rfl

/-- Defining norm formula `‖f‖ = ‖f.toBCF‖ + ‖f.dx‖` on `RealLineEnergySpace`. -/
theorem norm_def (f : RealLineEnergySpace) : ‖f‖ = ‖f.toBCF‖ + ‖f.dx‖ := by
  rw [toBCF, dx]; rfl

/-- The `C_b(ℝ)` norm is bounded by the `RealLineEnergySpace` norm. -/
theorem norm_toBCF_le (f : RealLineEnergySpace) : ‖f.toBCF‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (norm_nonneg f.dx)

/-- The `L²(ℝ)` derivative norm is bounded by the `RealLineEnergySpace` norm. -/
theorem norm_dx_le (f : RealLineEnergySpace) : ‖f.dx‖ ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg f.toBCF)

/-- Every `f : RealLineEnergySpace` is continuous on `ℝ`. -/
theorem continuous (f : RealLineEnergySpace) : Continuous (f : ℝ → ℝ) := f.toBCF.continuous

/-- Pointwise bound `|f x| ≤ ‖f.toBCF‖` for `f : RealLineEnergySpace`. -/
theorem abs_le_norm_toBCF (f : RealLineEnergySpace) (x : ℝ) : |f x| ≤ ‖f.toBCF‖ := by
  change |f.toBCF x| ≤ ‖f.toBCF‖
  simpa only [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm x

/-- Pointwise bound `|f x| ≤ ‖f‖` for `f : RealLineEnergySpace`. -/
theorem abs_le_norm (f : RealLineEnergySpace) (x : ℝ) : |f x| ≤ ‖f‖ :=
  (f.abs_le_norm_toBCF x).trans f.norm_toBCF_le

/-- Weak derivative property for `f : RealLineEnergySpace` with weak derivative `f.dx`. -/
theorem hasWeakLineDerivOn_dx (f : RealLineEnergySpace) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (f : ℝ → ℝ) (f.dx : ℝ → ℝ) 1 := f.hasWeakDeriv'

/-- Fundamental theorem of calculus for `f : RealLineEnergySpace` along any interval `a..b`. -/
theorem sub_eq_intervalIntegral_dx (f : RealLineEnergySpace) (a b : ℝ) :
    f b - f a = ∫ x in a..b, f.dx x :=
  sub_eq_intervalIntegral_of_hasWeakLineDerivOn f.continuous
    ((Lp.memLp f.dx).locallyIntegrable (by norm_num)) f.hasWeakLineDerivOn_dx a b

/-- Completeness of `RealLineEnergySpace` under the graph norm `‖f.toBCF‖ + ‖f.dx‖`. -/
instance instCompleteSpace : CompleteSpace RealLineEnergySpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete
    (toBCF.lipschitzWith.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (dx.lipschitzWith.uniformContinuous.comp_cauchySeq hu)
  have hf' : Tendsto (fun n ↦ ‖(u n).toBCF - f‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_iff_norm_sub_tendsto_zero.mp hf
  have hg' : Tendsto (fun n ↦ ‖(u n).dx - g‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_iff_norm_sub_tendsto_zero.mp hg
  have hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (f : ℝ → ℝ) (g : ℝ → ℝ) 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
      f.continuous.locallyIntegrable.locallyIntegrableOn _,
      ((Lp.memLp g).locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun φ ↦ ?_⟩
    let K : Set ℝ := tsupport (φ : ℝ → ℝ)
    have hK_comp : IsCompact K := φ.hasCompactSupport.isCompact
    obtain ⟨M, hM⟩ :=
      (TestFunction.lineDerivCLM (k := ⊤) ℝ (1 : ℝ) φ).continuous.bounded_above_of_compact_support
        (TestFunction.lineDerivCLM (k := ⊤) ℝ (1 : ℝ) φ).hasCompactSupport
    have hM' : ∀ x : ℝ, |lineDeriv ℝ (φ : ℝ → ℝ) x 1| ≤ M := fun x ↦ by
      have h := hM x
      rw [TestFunction.lineDerivCLM_apply_of_le le_top, Real.norm_eq_abs] at h
      exact h
    have hlim1 : Tendsto (fun n ↦ ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (u n) x) atTop
        (𝓝 (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • f x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n : ℕ, ‖(∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (u n) x) -
          ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • f x‖ ≤ M * volume.real K * ‖(u n).toBCF - f‖ := by
        intro n
        rw [← integral_sub (integrable_lineDeriv_smul_of_locallyIntegrableOn
          (u n).hasWeakLineDerivOn_dx.locallyIntegrableOn φ 1)
          (integrable_lineDeriv_smul_of_locallyIntegrableOn
            (f.continuous.locallyIntegrable.locallyIntegrableOn _) φ 1)]
        have hsupp : ∫ x, (lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (u n) x -
            lineDeriv ℝ (φ : ℝ → ℝ) x 1 • f x) =
            ∫ x in K, (lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (u n) x -
              lineDeriv ℝ (φ : ℝ → ℝ) x 1 • f x) := by
          symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
          rw [lineDeriv_of_notMem_tsupport hx 1, zero_smul, zero_smul, sub_zero]
        rw [hsupp]
        have hle := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
          hK_comp.measure_lt_top (fun x _ ↦
            show ‖lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (u n) x -
                lineDeriv ℝ (φ : ℝ → ℝ) x 1 • f x‖ ≤ M * ‖(u n).toBCF - f‖ by
              rw [smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs]
              exact mul_le_mul (hM' x)
                (by simpa [Real.norm_eq_abs] using ((u n).toBCF - f).norm_coe_le_norm x)
                (norm_nonneg _) (by linarith [abs_nonneg (lineDeriv ℝ (φ : ℝ → ℝ) x 1), hM' x]))
        exact hle.trans_eq (by ring)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound <| by
        simpa only [mul_zero] using hf'.const_mul (M * volume.real K)
    have hlim2 : Tendsto (fun n ↦ ∫ x, (φ : ℝ → ℝ) x • (u n).dx x) atTop
        (𝓝 (∫ x, (φ : ℝ → ℝ) x • g x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hφ2 : MemLp (φ : ℝ → ℝ) 2 (volume : Measure ℝ) :=
        φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
      have hbound : ∀ n : ℕ, ‖(∫ x, (φ : ℝ → ℝ) x • (u n).dx x) -
          ∫ x, (φ : ℝ → ℝ) x • g x‖ ≤ ‖hφ2.toLp (φ : ℝ → ℝ)‖ * ‖(u n).dx - g‖ := by
        intro n
        change ‖(∫ x, ((φ : ℝ → ℝ) * (u n).dx) x) - ∫ x, ((φ : ℝ → ℝ) * g) x‖ ≤
          ‖hφ2.toLp (φ : ℝ → ℝ)‖ * ‖(u n).dx - g‖
        rw [← integral_sub
          (hφ2.integrable_mul (Lp.memLp (u n).dx)) (hφ2.integrable_mul (Lp.memLp g))]
        have hint_eq : ∫ x, ((φ : ℝ → ℝ) * (u n).dx) x - ((φ : ℝ → ℝ) * g) x =
            inner ℝ (hφ2.toLp (φ : ℝ → ℝ)) ((u n).dx - g) := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hφ2.coeFn_toLp, Lp.coeFn_sub (u n).dx g] with x h1 h2
          simp only [Pi.mul_apply, h1, h2, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
        rw [Real.norm_eq_abs, hint_eq]
        exact abs_real_inner_le_norm (hφ2.toLp (φ : ℝ → ℝ)) ((u n).dx - g)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound <| by
        simpa only [mul_zero] using hg'.const_mul ‖hφ2.toLp (φ : ℝ → ℝ)‖
    refine tendsto_nhds_unique ?_ hlim2.neg
    simpa only [(u _).hasWeakLineDerivOn_dx.integral_lineDeriv_smul_eq_neg_integral_smul φ]
      using hlim1
  refine ⟨⟨f, g, hweak⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun e ↦ ‖(u e).toBCF - f‖ + ‖(u e).dx - g‖) atTop (𝓝 0)
  simpa only [add_zero] using hf'.add hg'

/-- Construct an element of `RealLineEnergySpace` from a bounded continuous function `f : ℝ → ℝ`
and a weak derivative `f' ∈ L²(ℝ)`. -/
def ofWeakDeriv {f f' : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1)
    (hf' : MemLp f' 2 (volume : Measure ℝ)) : RealLineEnergySpace where
  toBCFFun := BoundedContinuousFunction.ofNormedAddCommGroup f hf_cont hf_bdd.choose
    (fun x ↦ by simpa only [Real.norm_eq_abs] using hf_bdd.choose_spec x)
  dxFun := hf'.toLp f'
  hasWeakDeriv' := hweak.congr_ae_deriv
    (hf'.coeFn_toLp.symm.filter_mono (ae_mono Measure.restrict_le_self))

@[simp, grind =] theorem coe_ofWeakDeriv {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1)
    (hf' : MemLp f' 2 (volume : Measure ℝ)) :
    (ofWeakDeriv hf_cont hf_bdd hweak hf' : ℝ → ℝ) = f := by
  rw [ofWeakDeriv]; rfl

/-- Almost-everywhere derivative formula for `RealLineEnergySpace.ofWeakDeriv`. -/
theorem dx_ofWeakDeriv_ae {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1)
    (hf' : MemLp f' 2 (volume : Measure ℝ)) :
    ((ofWeakDeriv hf_cont hf_bdd hweak hf').dx : ℝ → ℝ) =ᵐ[volume] f' := by
  rw [dx, ofWeakDeriv]; exact hf'.coeFn_toLp

/-- Construct an element of `RealLineEnergySpace` from a bounded locally Lipschitz function
`f : ℝ → ℝ` with `deriv f ∈ L²(ℝ)`. -/
def ofLocallyLipschitz {f : ℝ → ℝ} (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hf_lip : LocallyLipschitzOn (⊤ : Opens ℝ) f)
    (hf_deriv : MemLp (deriv f) 2 (volume : Measure ℝ)) : RealLineEnergySpace :=
  ofWeakDeriv (continuousOn_univ.mp hf_lip.continuousOn) hf_bdd
    (((hf_lip.hasWeakFDerivOn_fderiv
      (μ := (volume : Measure ℝ))).hasWeakLineDerivOn 1).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp))
    hf_deriv

@[simp, grind =] theorem coe_ofLocallyLipschitz {f : ℝ → ℝ} (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hf_lip : LocallyLipschitzOn (⊤ : Opens ℝ) f)
    (hf_deriv : MemLp (deriv f) 2 (volume : Measure ℝ)) :
    (ofLocallyLipschitz hf_bdd hf_lip hf_deriv : ℝ → ℝ) = f := by
  rw [ofLocallyLipschitz, coe_ofWeakDeriv]

/-- Almost-everywhere derivative formula for `RealLineEnergySpace.ofLocallyLipschitz`. -/
theorem dx_ofLocallyLipschitz_ae {f : ℝ → ℝ} (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hf_lip : LocallyLipschitzOn (⊤ : Opens ℝ) f)
    (hf_deriv : MemLp (deriv f) 2 (volume : Measure ℝ)) :
    ((ofLocallyLipschitz hf_bdd hf_lip hf_deriv).dx : ℝ → ℝ) =ᵐ[volume] deriv f := by
  rw [ofLocallyLipschitz]; exact dx_ofWeakDeriv_ae _ _ _ _

/-- Bounded-displacement `L²` difference estimate on `RealLineEnergySpace`: if `φ : ℝ → ℝ` is
Borel measurable and satisfies `|φ x - x| ≤ M` everywhere (`0 ≤ M`), then
`x ↦ F (φ x) - F x` belongs to `L²(ℝ)`. -/
theorem memLp_comp_sub_of_bounded_disp (F : RealLineEnergySpace) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (hφ_disp : ∀ x, |φ x - x| ≤ M) :
    MemLp (fun x ↦ F (φ x) - F x) 2 (volume : Measure ℝ) := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · refine (MemLp.zero (p := 2) (μ := (volume : Measure ℝ))).ae_eq
      (Eventually.of_forall fun x ↦ ?_)
    have hx : φ x = x := sub_eq_zero.mp (abs_nonpos_iff.mp (hφ_disp x))
    simp [hx]
  have hd_meas : Measurable fun x ↦ F (φ x) - F x :=
    (F.continuous.measurable.comp hφ_meas).sub F.continuous.measurable
  let g : ℝ → ℝ := (Lp.memLp F.dx).aestronglyMeasurable.mk F.dx
  have hg_meas : Measurable g :=
    (Lp.memLp F.dx).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : (F.dx : ℝ → ℝ) =ᵐ[volume] g := (Lp.memLp F.dx).aestronglyMeasurable.ae_eq_mk
  have hg_mem : MemLp g 2 (volume : Measure ℝ) := (Lp.memLp F.dx).ae_eq hg_ae
  have hg_sq : Integrable (fun t ↦ (g t) ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mp hg_mem
  have hg_loc : LocallyIntegrable (fun t ↦ |g t|) (volume : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hg_mem.norm.locallyIntegrable (by norm_num)
  have hpt_sq (x : ℝ) :
      (F (φ x) - F x) ^ 2 ≤ (2 * M) * ∫ t in Icc (x - M) (x + M), (g t) ^ 2 := by
    have hftc : F (φ x) - F x = ∫ t in x..φ x, g t := by
      rw [F.sub_eq_intervalIntegral_dx x (φ x)]
      exact intervalIntegral.integral_congr_ae (hg_ae.mono fun _ ht _ ↦ ht)
    have hsub_Icc : Ι x (φ x) ⊆ Icc (x - M) (x + M) := by
      refine uIoc_subset_uIcc.trans (Icc_subset_Icc ?_ ?_)
      · exact le_min (by linarith) (by linarith [(abs_le.mp (hφ_disp x)).1])
      · exact max_le (by linarith) (by linarith [(abs_le.mp (hφ_disp x)).2])
    let S : Set ℝ := Icc (x - M) (x + M)
    have hint_abs : IntegrableOn (fun t ↦ |g t|) S volume :=
      hg_loc.integrableOn_isCompact isCompact_Icc
    have hint_sqS : IntegrableOn (fun t ↦ (g t) ^ 2) S volume := hg_sq.integrableOn
    have habs_le : |F (φ x) - F x| ≤ ∫ t in S, |g t| := by
      rw [hftc, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      simpa only [Real.norm_eq_abs] using setIntegral_mono_set hint_abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub_Icc)
    let I : ℝ := ∫ t in S, |g t|
    let a : ℝ := I / (2 * M)
    have hquad : ∫ t in S, (2 * a * |g t| - a ^ 2) ≤ ∫ t in S, (g t) ^ 2 := by
      refine setIntegral_mono_on
        ((hint_abs.const_mul (2 * a)).sub (integrableOn_const isCompact_Icc.measure_lt_top.ne))
        hint_sqS measurableSet_Icc fun t _ ↦ ?_
      nlinarith [sq_nonneg (|g t| - a), sq_abs (g t)]
    have hvolS : volume.real S = 2 * M := by
      rw [Measure.real, Real.volume_Icc, show (x + M) - (x - M) = 2 * M by ring,
        ENNReal.toReal_ofReal (by positivity)]
    have hlhs : ∫ t in S, (2 * a * |g t| - a ^ 2) = I ^ 2 / (2 * M) := by
      rw [integral_sub (hint_abs.const_mul (2 * a))
        (integrableOn_const isCompact_Icc.measure_lt_top.ne),
        integral_const_mul, setIntegral_const, smul_eq_mul, hvolS]
      change 2 * a * I - 2 * M * a ^ 2 = I ^ 2 / (2 * M)
      dsimp only [a]
      field_simp [hM_pos.ne']
      ring
    rw [hlhs, div_le_iff₀ (by positivity)] at hquad
    rw [mul_comm] at hquad
    calc (F (φ x) - F x) ^ 2 = |F (φ x) - F x| ^ 2 := (sq_abs _).symm
      _ ≤ I ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ (2 * M) * ∫ t in S, (g t) ^ 2 := hquad
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - M ≤ p.2 ∧ p.2 ≤ p.1 + M}
  have hK_meas : MeasurableSet K :=
    (measurableSet_le (measurable_fst.sub_const M) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const M))
  let H : ℝ × ℝ → ℝ≥0∞ := K.indicator fun p ↦ ENNReal.ofReal ((g p.2) ^ 2)
  have hH_meas : Measurable H :=
    ((hg_meas.comp measurable_snd).pow_const 2).ennreal_ofReal.indicator hK_meas
  have hswap : ∫⁻ x, ∫⁻ t, H (x, t) = ∫⁻ t, ∫⁻ x, H (x, t) :=
    lintegral_lintegral_swap hH_meas.aemeasurable
  have hslice_x (x : ℝ) :
      ∫⁻ t in Icc (x - M) (x + M), ENNReal.ofReal ((g t) ^ 2) = ∫⁻ t, H (x, t) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    dsimp only [H]
    by_cases ht : t ∈ Icc (x - M) (x + M)
    · have hp : (x, t) ∈ K := ht
      rw [indicator_of_mem ht, indicator_of_mem hp]
    · have hp : (x, t) ∉ K := ht
      rw [indicator_of_notMem ht, indicator_of_notMem hp]
  have hslice_t (t : ℝ) :
      ∫⁻ x, H (x, t) = ENNReal.ofReal ((g t) ^ 2) * ENNReal.ofReal (2 * M) := by
    have heq : (fun x ↦ H (x, t)) =
        (Icc (t - M) (t + M)).indicator fun _ ↦ ENNReal.ofReal ((g t) ^ 2) := by
      ext x
      have hiff : (x, t) ∈ K ↔ x ∈ Icc (t - M) (t + M) := by
        simp only [K, mem_ofPred_eq, mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      by_cases hx : x ∈ Icc (t - M) (t + M)
      · rw [indicator_of_mem hx, show H (x, t) = _ from indicator_of_mem (hiff.mpr hx) _]
      · rw [indicator_of_notMem hx, show H (x, t) = _ from indicator_of_notMem (mt hiff.mp hx) _]
    rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      show (t + M) - (t - M) = 2 * M by ring]
  have hlint_lt : ∫⁻ x, ENNReal.ofReal ((F (φ x) - F x) ^ 2) < ⊤ := by
    have hle : ∫⁻ x, ENNReal.ofReal ((F (φ x) - F x) ^ 2) ≤
        ENNReal.ofReal (2 * M) * ∫⁻ x, ∫⁻ t, H (x, t) := by
      rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right' hH_meas)]
      refine lintegral_mono fun x ↦ ?_
      calc ENNReal.ofReal ((F (φ x) - F x) ^ 2)
          ≤ ENNReal.ofReal ((2 * M) * ∫ t in Icc (x - M) (x + M), (g t) ^ 2) :=
            ENNReal.ofReal_le_ofReal (hpt_sq x)
        _ = ENNReal.ofReal (2 * M) *
            ENNReal.ofReal (∫ t in Icc (x - M) (x + M), (g t) ^ 2) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (2 * M) *
            ∫⁻ t in Icc (x - M) (x + M), ENNReal.ofReal ((g t) ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal hg_sq.integrableOn
              (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        _ = ENNReal.ofReal (2 * M) * ∫⁻ t, H (x, t) := by rw [hslice_x x]
    refine hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [hswap, lintegral_congr hslice_t, lintegral_mul_const _
      (hg_meas.pow_const 2).ennreal_ofReal]
    exact ENNReal.mul_lt_top
      ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
        hg_sq.hasFiniteIntegral)
      ENNReal.ofReal_lt_top
  exact (memLp_two_iff_integrable_sq hd_meas.aestronglyMeasurable).mpr
    ⟨(hd_meas.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hlint_lt⟩

end RealLineEnergySpace

/-! ### Section 4: Cutoff energy lifts and separating witnesses -/

namespace CutoffPair

/-- Right cutoff `χ.chiPlus` realized as an element of `RealLineEnergySpace`. -/
def chiPlusEnergy (χ : CutoffPair) : RealLineEnergySpace :=
  RealLineEnergySpace.ofLocallyLipschitz
    ⟨1, fun x ↦ by rw [abs_of_nonneg (χ.nonneg_chiPlus x)]; exact χ.chiPlus_le_one x⟩
    ((χ.contDiff_chiPlus.of_le (by simp)).contDiffOn.locallyLipschitzOn convex_univ)
    (((χ.contDiff_chiPlus.of_le (by simp)).continuous_deriv le_rfl).memLp_of_hasCompactSupport
      χ.hasCompactSupport_deriv_chiPlus)

/-- Left cutoff `χ.chiMinus` realized as an element of `RealLineEnergySpace`. -/
def chiMinusEnergy (χ : CutoffPair) : RealLineEnergySpace :=
  RealLineEnergySpace.ofLocallyLipschitz
    ⟨1, fun x ↦ by rw [abs_of_nonneg (χ.nonneg_chiMinus x)]; exact χ.chiMinus_le_one x⟩
    ((χ.contDiff_chiMinus.of_le (by simp)).contDiffOn.locallyLipschitzOn convex_univ)
    (((χ.contDiff_chiMinus.of_le (by simp)).continuous_deriv le_rfl).memLp_of_hasCompactSupport
      χ.hasCompactSupport_deriv_chiMinus)

@[simp, grind =] theorem chiPlusEnergy_apply (χ : CutoffPair) (x : ℝ) :
    χ.chiPlusEnergy x = χ.chiPlus x := by
  rw [chiPlusEnergy]; exact congrFun (RealLineEnergySpace.coe_ofLocallyLipschitz _ _ _) x

@[simp, grind =] theorem chiMinusEnergy_apply (χ : CutoffPair) (x : ℝ) :
    χ.chiMinusEnergy x = χ.chiMinus x := by
  rw [chiMinusEnergy]; exact congrFun (RealLineEnergySpace.coe_ofLocallyLipschitz _ _ _) x

end CutoffPair

/-- Concrete positive witness in `RealLineEnergySpace`: `CutoffPair.canonical.chiPlusEnergy`
converges to `1 ≠ 0` at `+∞`. -/
theorem tendsto_atTop_canonical_chiPlusEnergy :
    Tendsto (CutoffPair.canonical.chiPlusEnergy : ℝ → ℝ) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (CutoffPair.canonical.chiPlus_eq_one_of_one_le hx).symm

/-- `CutoffPair.canonical.chiPlus` does not arise as `h1ContinuousRep u` for any `u ∈ H¹(ℝ)`. -/
theorem not_exists_h1ContinuousRep_canonical_chiPlus :
    ¬ ∃ u : W1p (volume : Measure ℝ) ⊤ 2,
      (h1ContinuousRep u : ℝ → ℝ) = CutoffPair.canonical.chiPlus := by
  rintro ⟨u, hu⟩
  have h0 : Tendsto (h1ContinuousRep u : ℝ → ℝ) atTop (𝓝 0) :=
    (zero_at_infty (h1ContinuousRep u)).mono_left atTop_le_cocompact
  have h1 : Tendsto CutoffPair.canonical.chiPlus atTop (𝓝 1) :=
    tendsto_atTop_canonical_chiPlusEnergy
  rw [hu] at h0
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- Concrete positive witness in `W^{1,∞}(ℝ)`: `CutoffPair.canonical.chiPlus` lies in the range
of `w1InftyRep`. -/
theorem mem_range_w1InftyRep_canonical_chiPlus :
    CutoffPair.canonical.chiPlus ∈
      Set.range (fun u : W1p (volume : Measure ℝ) ⊤ ⊤ ↦ (w1InftyRep u : ℝ → ℝ)) := by
  rw [mem_range_w1InftyRep_iff]
  obtain ⟨M, hM⟩ :=
    ((CutoffPair.canonical.contDiff_chiPlus.of_le (by simp)).continuous_deriv
      le_rfl).bounded_above_of_compact_support
      CutoffPair.canonical.hasCompactSupport_deriv_chiPlus
  have hdiff : Differentiable ℝ CutoffPair.canonical.chiPlus :=
    (CutoffPair.canonical.contDiff_chiPlus.of_le (by simp)).differentiable one_ne_zero
  refine ⟨⟨1, fun x ↦ by
    rw [abs_of_nonneg (CutoffPair.canonical.nonneg_chiPlus x)]
    exact CutoffPair.canonical.chiPlus_le_one x⟩,
    ⟨⟨max M 0, le_max_right M 0⟩, lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_⟩⟩
  change ‖deriv CutoffPair.canonical.chiPlus x‖ ≤ max M 0
  exact (hM x).trans (le_max_left M 0)

/-- Concrete negative witness for `w1InftyRep`: the smooth globally `1`-Lipschitz identity map
`id : ℝ → ℝ` does not lie in the range of `w1InftyRep`. -/
theorem not_mem_range_w1InftyRep_id :
    (id : ℝ → ℝ) ∉ Set.range (fun u : W1p (volume : Measure ℝ) ⊤ ⊤ ↦ (w1InftyRep u : ℝ → ℝ)) := by
  intro hmem
  obtain ⟨⟨M, hM⟩, _⟩ := mem_range_w1InftyRep_iff.mp hmem
  have h := hM (|M| + 1)
  rw [id_eq, abs_of_pos (by positivity)] at h
  linarith [le_abs_self M]

/-- Concrete negative witness for `RealLineEnergySpace`: the identity map `x ↦ x` does not belong
to `RealLineEnergySpace`. -/
theorem not_exists_realLineEnergySpace_id :
    ¬ ∃ F : RealLineEnergySpace, ∀ x, F x = x := by
  rintro ⟨F, hF⟩
  have h := F.abs_le_norm (‖F‖ + 1)
  rw [hF, abs_of_pos (by linarith [norm_nonneg F])] at h
  linarith

end MeasureTheory
