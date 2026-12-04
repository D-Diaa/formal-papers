/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HadamardFactorization.WeierstrassFactor
public import PaperLib.Analysis.Complex.HadamardOrderTwo

import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Exponential Polynomial Rigidity, Growth Order, and Hadamard's Factorization Theorem

This module proves arbitrary-order exponential polynomial rigidity via Borel--Carathéodory and
Cauchy estimates, establishes attainment of the numerical growth order `Complex.growthOrder` and
its classical maximum-modulus limit-superior formula `limsup_{r → ∞} (log log M_f(r) / log r)`,
factors out arbitrary origin zero multiplicities `z ^ analyticOrderNatAt f 0`, and proves the
general Hadamard factorization theorem (existence, uniqueness up to integer multiples of `2πi`,
and unique branch-normalized polynomial exponent) for nonzero entire functions of finite order.

## Main declarations

* `Complex.eq_polynomial_of_cexp_orderLE`,
  `Complex.exists_eq_cexp_polynomial_of_orderLE_ne_zero`: exponential polynomial rigidity and
  representation of zero-free entire functions of order at most `ρ ≥ 0` by polynomials of degree
  at most `⌊ρ⌋₊`.
* `Complex.orderLE_growthOrder`, `Complex.orderLE_iff_growthOrder_le`,
  `Complex.growthOrder_of_isConst`, `Complex.maxModulus`,
  `Complex.tendsto_maxModulus_atTop`, `Complex.growthOrder_eq_limsup_log_log_maxModulus`:
  attainment of `Complex.growthOrder` and maximum-modulus limit-superior characterization.
* `Complex.exists_div_pow_analyticOrderNatAt_zero`,
  `Complex.summable_nonzeroZeroDivisor_mul_norm_rpow`,
  `Complex.differentiable_canonicalProduct`, `Complex.analyticOrderNatAt_canonicalProduct`,
  `Complex.orderLE_canonicalProduct`: origin-multiplicity extraction, reciprocal-power summability
  of nonzero zeros for every exponent `p > ρ`, and entirety and growth of `canonicalProduct ⌊ρ⌋₊ f`.
* `Complex.exists_hadamard_factorization_of_orderLE`,
  `Complex.hadamard_factorization_entire_unique`, `Complex.hadamard_factorization_unique`,
  `Complex.exists_hadamard_factorization`,
  `Complex.exists_unique_normalized_hadamard_factorization`: general Hadamard factorization at
  prescribed order `ρ ≥ 0` and unconditionally for finite-order entire functions, together with
  uniqueness of origin multiplicity, nonzero zero divisor, and polynomial exponent.
* `Complex.growthOrder_cexp_cube`, `Complex.nonzeroZeroDivisor_cexp_cube`,
  `Complex.canonicalProduct_cexp_cube`, `Complex.growthOrder_sq_mul_one_sub`,
  `Complex.analyticOrderNatAt_sq_mul_one_sub_zero`,
  `Complex.nonzeroZeroDivisor_sq_mul_one_sub`, `Complex.canonicalProduct_sq_mul_one_sub`:
  concrete finite-order benchmark witnesses at orders `3` and `0`.
-/

public section

open Filter MeasureTheory Metric Bornology Set Topology Asymptotics
open PaperLib.Complex
open scoped BigOperators

namespace Complex

/-! ### 1. Exponential polynomial rigidity and maximum-modulus growth order -/

/-- **Exponential polynomial rigidity at arbitrary finite order.**
If `0 ≤ ρ`, `H : ℂ → ℂ` is entire, and `z ↦ Complex.exp (H z)` has growth order at most `ρ`,
then `H` is evaluation of a complex polynomial of degree at most `⌊ρ⌋₊`. -/
theorem eq_polynomial_of_cexp_orderLE {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hH : Differentiable ℂ H) (ho : TauCeti.OrderLE (fun z ↦ Complex.exp (H z)) ρ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊ρ⌋₊ ∧ ∀ z : ℂ, H z = P.eval z := by
  set p : ℕ := ⌊ρ⌋₊
  have hρ_lt : ρ < (p : ℝ) + 1 := Nat.lt_floor_add_one ρ
  set α : ℝ := (ρ + ((p : ℝ) + 1)) / 2
  have hα_nonneg : 0 ≤ α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) p]
  have hρα : ρ < α := by dsimp [α]; linarith
  have hα_lt : α < (p : ℝ) + 1 := by dsimp [α]; linarith
  have hg : H =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ α :=
    hH.isBigO_of_cexp_isBigO hα_nonneg (ho.isBigO hρα)
  have hr_real : (fun r : ℝ ↦ r ^ α) =o[atTop] fun r : ℝ ↦ r ^ (p + 1) := by
    refine (isLittleO_iff_tendsto' ?_).mpr
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (p : ℝ) + 1 - α)).congr' ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hz
      exact False.elim ((pow_ne_zero (p + 1) hr.ne') hz)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [← Real.rpow_natCast, ← Real.rpow_sub hr]
      congr 1; push_cast; ring
  have hr : (fun z : ℂ ↦ ‖z‖ ^ α) =o[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (p + 1) :=
    (hr_real.comp_tendsto
      (tendsto_norm_cobounded_atTop : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop)).congr
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hHo : H =o[cobounded ℂ] (· ^ (p + 1)) :=
    hg.trans_isLittleO (hr.trans_isBigO (isBigO_of_le _ fun z ↦ by simp [norm_pow]))
  obtain ⟨P, hP_deg, hP_eq⟩ := hH.exists_eq_polynomial_eval_of_isLittleO_pow (n := p) hHo
  exact ⟨P, hP_deg, congrFun hP_eq⟩

/-- Every nowhere-vanishing entire function `f : ℂ → ℂ` of growth order at most `ρ` (`0 ≤ ρ`) is
the exponential of a complex polynomial of degree at most `⌊ρ⌋₊`. -/
theorem exists_eq_cexp_polynomial_of_orderLE_ne_zero {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : Differentiable ℂ f) (ho : TauCeti.OrderLE f ρ) (hf0 : ∀ z : ℂ, f z ≠ 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊ρ⌋₊ ∧ ∀ z : ℂ, f z = Complex.exp (P.eval z) := by
  obtain ⟨H, hH, heq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf.differentiableOn
    (by simpa only [Set.mem_image, Set.mem_univ, true_and, not_exists] using hf0)
  have he : (fun z ↦ Complex.exp (H z)) = f := funext fun z ↦ heq (mem_univ z)
  obtain ⟨P, hP_deg, hP_eq⟩ :=
    eq_polynomial_of_cexp_orderLE hρ (differentiableOn_univ.mp hH) (he.symm ▸ ho)
  exact ⟨P, hP_deg, fun z ↦ (heq (mem_univ z)).symm.trans (congrArg Complex.exp (hP_eq z))⟩

/-- Every function `f : ℂ → ℂ` of finite order attains its numerical growth order:
`TauCeti.OrderLE f (growthOrder f)`. -/
theorem orderLE_growthOrder {f : ℂ → ℂ} (hfin : TauCeti.IsFiniteOrder f) :
    TauCeti.OrderLE f (growthOrder f) := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  exact (orderLE_of_growthOrder_lt hfin (by linarith : growthOrder f < (growthOrder f + A') / 2))
    |>.isBigO (by linarith)

/-- For a finite-order function `f : ℂ → ℂ` and `0 ≤ A`, `TauCeti.OrderLE f A` holds if and only
if `growthOrder f ≤ A`. -/
theorem orderLE_iff_growthOrder_le {f : ℂ → ℂ} {A : ℝ} (hfin : TauCeti.IsFiniteOrder f)
    (hA : 0 ≤ A) : TauCeti.OrderLE f A ↔ growthOrder f ≤ A :=
  ⟨growthOrder_le_of_orderLE hA, fun h ↦ (orderLE_growthOrder hfin).mono h⟩

/-- Every constant function `f : ℂ → ℂ` has numerical growth order `0`. -/
theorem growthOrder_of_isConst {f : ℂ → ℂ} (hc : f.IsConst) : growthOrder f = 0 := by
  have hf₀ : f = fun _ : ℂ ↦ f 0 := funext fun z ↦ hc z 0
  exact le_antisymm (growthOrder_le_of_orderLE le_rfl (hf₀ ▸ TauCeti.orderLE_const (f 0) 0))
    (growthOrder_nonneg f)

/-- Constant maps `fun _ : ℂ ↦ c` have numerical growth order `0`. -/
@[simp] theorem growthOrder_const (c : ℂ) : growthOrder (fun _ : ℂ ↦ c) = 0 :=
  growthOrder_of_isConst fun _ _ ↦ rfl

/-- The maximum modulus `M_f(r) = sup_{‖z‖ = r} ‖f z‖` of `f : ℂ → ℂ` on the circle of radius `r`
centered at the origin. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖f z‖) '' Metric.sphere (0 : ℂ) r)

/-- Definitional formula for `Complex.maxModulus`. -/
theorem maxModulus_def (f : ℂ → ℂ) (r : ℝ) :
    maxModulus f r = sSup ((fun z : ℂ ↦ ‖f z‖) '' Metric.sphere (0 : ℂ) r) := by
  rfl

@[simp, grind =] theorem maxModulus_zero_right (f : ℂ → ℂ) : maxModulus f 0 = ‖f 0‖ := by
  simp [maxModulus_def]

@[simp] theorem maxModulus_const (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    maxModulus (fun _ : ℂ ↦ c) r = ‖c‖ := by
  rw [maxModulus_def, (NormedSpace.sphere_nonempty.mpr hr).image_const, csSup_singleton]

/-- Pointwise upper bound on `Metric.sphere 0 r` (`r ≥ 0`) by `maxModulus f r` for continuous
functions `f : ℂ → ℂ`. -/
theorem norm_le_maxModulus {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) : ‖f z‖ ≤ maxModulus f r :=
  le_csSup ((isCompact_sphere (0 : ℂ) r).bddAbove_image hf.continuousOn.norm) ⟨z, hz, rfl⟩

/-- Every point `z : ℂ` satisfies `‖f z‖ ≤ maxModulus f ‖z‖` when `f` is continuous. -/
theorem norm_le_maxModulus_self {f : ℂ → ℂ} (hf : Continuous f) (z : ℂ) :
    ‖f z‖ ≤ maxModulus f ‖z‖ :=
  norm_le_maxModulus hf (by simp)

/-- Least-upper-bound characterization of `maxModulus f r` for continuous `f` and `0 ≤ r`. -/
theorem maxModulus_le_iff {f : ℂ → ℂ} (hf : Continuous f) {r M : ℝ} (hr : 0 ≤ r) :
    maxModulus f r ≤ M ↔ ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ M := by
  rw [maxModulus_def, csSup_le_iff
    ((isCompact_sphere (0 : ℂ) r).bddAbove_image hf.continuousOn.norm)
    ((NormedSpace.sphere_nonempty.mpr hr).image _), forall_mem_image]

/-- For continuous `f : ℂ → ℂ` and `0 ≤ r`, `maxModulus f r` is nonnegative. -/
theorem maxModulus_nonneg {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ maxModulus f r := by
  obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (x := (0 : ℂ)).mpr hr
  exact (norm_nonneg (f z)).trans (norm_le_maxModulus hf hz)

/-- Maximum-modulus bound on `Metric.closedBall 0 r` for an entire function `f : ℂ → ℂ`. -/
theorem norm_le_maxModulus_of_mem_closedBall {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) : ‖f z‖ ≤ maxModulus f r := by
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hz)
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [Metric.closedBall_zero, Set.mem_singleton_iff] at hz
    subst hz; simp
  · refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      ⟨hf.differentiableOn, hf.continuous.continuousOn⟩
      (fun ζ hζ ↦ norm_le_maxModulus hf.continuous (Metric.frontier_ball_subset_sphere hζ)) ?_
    rwa [closure_ball (0 : ℂ) hr_pos.ne']

/-- Monotonicity of `maxModulus f` on `[0, ∞)` for an entire function `f : ℂ → ℂ`, proved via the
maximum modulus principle. -/
theorem maxModulus_mono {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) : maxModulus f r₁ ≤ maxModulus f r₂ :=
  (maxModulus_le_iff hf.continuous hr₁).mpr fun _ hz ↦
    norm_le_maxModulus_of_mem_closedBall hf
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr) hz)

/-- For every nonconstant entire function `f : ℂ → ℂ`, `maxModulus f r → ∞` as `r → ∞`. -/
theorem tendsto_maxModulus_atTop {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnc : ¬ f.IsConst) :
    Tendsto (maxModulus f) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hex : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ B ≤ maxModulus f R₀ := by
    by_contra! hall
    have hbd : Bornology.IsBounded (Set.range f) :=
      isBounded_iff_forall_norm_le.mpr ⟨B, by
        rintro _ ⟨z, rfl⟩
        exact (norm_le_maxModulus_self hf.continuous z).trans (hall ‖z‖ (norm_nonneg z)).le⟩
    exact hnc fun z w ↦ hf.apply_eq_apply_of_bounded hbd z w
  obtain ⟨R₀, hR₀, hB⟩ := hex
  exact ⟨R₀, fun r hr ↦ hB.trans (maxModulus_mono hf hR₀ hr)⟩

/-- **Maximum-modulus limit-superior characterization of the numerical growth order.**
For every nonconstant entire function `f : ℂ → ℂ` of finite order,
`growthOrder f = limsup_{r → ∞} (log (log (maxModulus f r)) / log r)`. -/
theorem growthOrder_eq_limsup_log_log_maxModulus {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfin : TauCeti.IsFiniteOrder f) (hnc : ¬ f.IsConst) :
    growthOrder f =
      Filter.limsup (fun r : ℝ ↦ Real.log (Real.log (maxModulus f r)) / Real.log r) atTop := by
  set q : ℝ → ℝ := fun r ↦ Real.log (Real.log (maxModulus f r)) / Real.log r
  have hev_exp : ∀ᶠ r : ℝ in atTop, Real.exp 1 ≤ maxModulus f r :=
    (tendsto_maxModulus_atTop hf hnc).eventually_ge_atTop (Real.exp 1)
  have hev_nonneg : ∀ᶠ r : ℝ in atTop, 0 ≤ q r := by
    filter_upwards [hev_exp, eventually_gt_atTop (1 : ℝ)] with r hM hr1
    have hlogM : 1 ≤ Real.log (maxModulus f r) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM
    exact div_nonneg (Real.log_nonneg hlogM) (Real.log_pos hr1).le
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop q :=
    isCoboundedUnder_le_of_eventually_le atTop hev_nonneg
  have hev_upper : ∀ A' > growthOrder f, ∀ᶠ r : ℝ in atTop, q r ≤ A' := by
    intro A' hA'
    set A'' : ℝ := (growthOrder f + A') / 2
    have hA''_pos : 0 < A'' := by have := growthOrder_nonneg f; dsimp [A'']; linarith
    have hA''_gt : growthOrder f < A'' := by dsimp [A'']; linarith
    have hA''_lt : A'' < A' := by dsimp [A'']; linarith
    obtain ⟨C, hC_pos, hO⟩ := ((orderLE_growthOrder hfin).isBigO hA''_gt).exists_pos
    obtain ⟨R₀, _, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hO.bound
    set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
    have hev_rpow : ∀ᶠ r : ℝ in atTop, Real.log C' ≤ r ^ A'' :=
      (tendsto_rpow_atTop hA''_pos).eventually_ge_atTop (Real.log C')
    have hev_log2 : ∀ᶠ r : ℝ in atTop, Real.log 2 / Real.log r ≤ A' - A'' :=
      ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually
        (gt_mem_nhds (sub_pos.mpr hA''_lt))).mono fun _ h ↦ h.le
    filter_upwards [hev_exp, eventually_gt_atTop (max R₀ 1), hev_rpow, hev_log2]
      with r hM hrR hlogC hlog2
    have hr1 : 1 < r := (le_max_right R₀ 1).trans_lt hrR
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hM_le : maxModulus f r ≤ Real.exp (2 * r ^ A'') := by
      have hsph : maxModulus f r ≤ C' * Real.exp (r ^ A'') := by
        refine (maxModulus_le_iff hf.continuous hr_pos.le).mpr fun z hz ↦ ?_
        have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
        have h := hR₀ (hz_norm.symm ▸ ((le_max_left R₀ 1).trans hrR.le))
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hz_norm] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      refine hsph.trans ?_
      rw [← Real.exp_log hC'_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlogM_ge1 : 1 ≤ Real.log (maxModulus f r) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM
    have hlogM_le : Real.log (maxModulus f r) ≤ 2 * r ^ A'' := by
      simpa only [Real.log_exp] using
        Real.log_le_log ((Real.exp_pos 1).trans_le hM) hM_le
    have hloglog_le :
        Real.log (Real.log (maxModulus f r)) ≤ Real.log 2 + A'' * Real.log r := by
      calc Real.log (Real.log (maxModulus f r))
          ≤ Real.log (2 * r ^ A'') := Real.log_le_log (zero_lt_one.trans_le hlogM_ge1) hlogM_le
        _ = Real.log 2 + A'' * Real.log r := by
            rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hr_pos A'').ne',
              Real.log_rpow hr_pos]
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
    have hq_le : q r ≤ Real.log 2 / Real.log r + A'' := by
      dsimp [q]
      rw [div_le_iff₀ hlogr_pos, add_mul, div_mul_cancel₀ _ hlogr_pos.ne']
      exact hloglog_le
    linarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop q :=
    isBoundedUnder_of_eventually_le (hev_upper (growthOrder f + 1) (by linarith))
  set L : ℝ := Filter.limsup q atTop
  have hL_le : L ≤ growthOrder f := by
    by_contra! hlt
    exact lt_irrefl _ ((Filter.limsup_le_of_le hcobdd
      (hev_upper ((growthOrder f + L) / 2) (by linarith))).trans_lt (by linarith))
  have hL_nonneg : 0 ≤ L :=
    Filter.le_limsup_of_frequently_le hev_nonneg.frequently hbdd
  have hoL : TauCeti.OrderLE f L := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    set B : ℝ := (L + A') / 2
    have hLB : L < B := by dsimp [B]; linarith
    have hBA' : B ≤ A' := by dsimp [B]; linarith
    have hev_lt : ∀ᶠ r : ℝ in atTop, q r < B := Filter.eventually_lt_of_limsup_lt hLB hbdd
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
      (hev_exp.and ((eventually_gt_atTop (1 : ℝ)).and hev_lt))
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm (max R₁ 1)] with z hz
    have hzR₁ : R₁ ≤ ‖z‖ := (le_max_left R₁ 1).trans hz
    obtain ⟨hM, hr1, hqB⟩ := hR₁ ‖z‖ hzR₁
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hr1
    have hlogr_pos : 0 < Real.log ‖z‖ := Real.log_pos hr1
    have hlogM_pos : 0 < Real.log (maxModulus f ‖z‖) :=
      zero_lt_one.trans_le (by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM)
    have h1 : Real.log (Real.log (maxModulus f ‖z‖)) ≤ Real.log (‖z‖ ^ B) := by
      rw [Real.log_rpow hz_pos]
      exact (div_le_iff₀ hlogr_pos).mp hqB.le
    have h2 : Real.log (maxModulus f ‖z‖) ≤ ‖z‖ ^ B := by
      rw [← Real.exp_log hlogM_pos, ← Real.exp_log (Real.rpow_pos_of_pos hz_pos B)]
      exact Real.exp_le_exp.mpr h1
    have h3 : maxModulus f ‖z‖ ≤ Real.exp (‖z‖ ^ A') := by
      rw [← Real.exp_log ((Real.exp_pos 1).trans_le hM)]
      exact Real.exp_le_exp.mpr (h2.trans (Real.rpow_le_rpow_of_exponent_le hr1.le hBA'))
    simpa only [one_mul, Real.norm_eq_abs, Real.abs_exp] using
      (norm_le_maxModulus_self hf.continuous z).trans h3
  exact le_antisymm (growthOrder_le_of_orderLE hL_nonneg hoL) hL_le

/-! ### 2. Origin-multiplicity extraction and zero summability -/

private theorem analyticOrderAt_ne_top_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  have hex : ∃ z₀ ∈ (Set.univ : Set ℂ), f z₀ ≠ 0 := by
    by_contra! hall
    exact hne (funext fun w ↦ hall w (mem_univ w))
  have han : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ hex (mem_univ z)
  rw [(hf.analyticAt z).meromorphicOrderAt_eq] at hm
  exact fun h ↦ hm (by simp [h])

private theorem meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (z : ℂ) :
    meromorphicOrderAt f z = (analyticOrderNatAt f z : WithTop ℤ) := by
  rw [(hf.analyticAt z).meromorphicOrderAt_eq, analyticOrderNatAt,
    ← ENat.natCast_toNat (analyticOrderAt_ne_top_of_differentiable hf hne z)]
  simp

/-- Dividing a nonzero entire function `f` of order at most `ρ` by `z ^ analyticOrderNatAt f 0`
produces an entire function `f₀` with `f₀ 0 ≠ 0`, `TauCeti.OrderLE f₀ ρ`,
`f z = z ^ analyticOrderNatAt f 0 * f₀ z`, and `nonzeroZeroDivisor f₀ = nonzeroZeroDivisor f`. -/
theorem exists_div_pow_analyticOrderNatAt_zero {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f ρ) :
    ∃ f₀ : ℂ → ℂ, Differentiable ℂ f₀ ∧ f₀ 0 ≠ 0 ∧ TauCeti.OrderLE f₀ ρ ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * f₀ z) ∧
      nonzeroZeroDivisor f₀ = nonzeroZeroDivisor f := by
  set m₀ : ℕ := analyticOrderNatAt f 0
  have hpow_an (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m₀) z := by fun_prop
  set q : ℂ → ℂ := f / fun w : ℂ ↦ w ^ m₀
  have hqm : MeromorphicOn q Set.univ :=
    MeromorphicOn.div (fun z _ ↦ (hf.analyticAt z).meromorphicAt)
      (fun z _ ↦ (hpow_an z).meromorphicAt)
  set f₀ : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hf₀_nf : MeromorphicNFOn f₀ Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hord_pow (z : ℂ) :
      meromorphicOrderAt (fun w : ℂ ↦ w ^ m₀) z = if z = 0 then (m₀ : WithTop ℤ) else 0 := by
    by_cases hz : z = 0
    · subst hz
      have heq : (fun w : ℂ ↦ w ^ m₀) = fun x : ℂ ↦ (x - 0) ^ m₀ := by ext w; simp
      rw [heq, ite_eq_left rfl]
      exact meromorphicOrderAt_pow_id_sub_const
    · simp [hz, (hpow_an z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (pow_ne_zero m₀ hz)]
  have hord_f₀ (z : ℂ) :
      meromorphicOrderAt f₀ z = if z = 0 then 0 else (analyticOrderNatAt f z : WithTop ℤ) := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (mem_univ z),
      meromorphicOrderAt_div (hf.analyticAt z).meromorphicAt (hpow_an z).meromorphicAt,
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf hne z, hord_pow z]
    split_ifs with hz
    · subst hz; simp [m₀]
    · simp
  have hf₀_an (z : ℂ) : AnalyticAt ℂ f₀ z :=
    (hf₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [hord_f₀ z]; split_ifs <;> simp)
  have hf₀_diff : Differentiable ℂ f₀ := fun z ↦ (hf₀_an z).differentiableAt
  have hf₀_0 : f₀ 0 ≠ 0 :=
    (hf₀_nf (mem_univ 0)).meromorphicOrderAt_eq_zero_iff.mp (by simp [hord_f₀ 0])
  have hf₀_eq_mul (z : ℂ) : f z = z ^ m₀ * f₀ z := by
    have hne0 : ∀ᶠ w in 𝓝[≠] z, w ≠ 0 := by
      by_cases hz : z = 0
      · subst hz; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)
    have hev : f =ᶠ[𝓝[≠] z] fun w ↦ w ^ m₀ * f₀ w := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z), hne0]
        with w hw hw0
      change f w = w ^ m₀ * toMeromorphicNFOn q Set.univ w
      rw [hw]
      simp only [q, Pi.div_apply, mul_div_cancel₀ _ (pow_ne_zero m₀ hw0)]
    exact (((hf.analyticAt z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((hpow_an z).mul (hf₀_an z)).continuousAt)).mp hev).eq_of_nhds
  have hf₀_bigO : f₀ =O[cobounded ℂ] f := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm 1] with z hz1
    have heq := congrArg norm (hf₀_eq_mul z)
    rw [norm_mul, norm_pow] at heq
    rw [one_mul, heq]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz1)
  have hf₀_div : nonzeroZeroDivisor f₀ = nonzeroZeroDivisor f := by
    ext w
    rw [nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hf₀_diff,
      nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hf]
    split_ifs with hw
    · rfl
    · have hm := hord_f₀ w
      rw [ite_eq_right hw, meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf₀_diff
        (fun h ↦ hf₀_0 (by simp [h])) w] at hm
      exact_mod_cast WithTop.coe_inj.mp hm
  exact ⟨f₀, hf₀_diff, hf₀_0, hf₀_bigO.orderLE ho, hf₀_eq_mul, hf₀_div⟩

private theorem divisor_univ_eq_natCast_nonzeroZeroDivisor_of_ne_zero {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g 0 ≠ 0) (w : ℂ) :
    MeromorphicOn.divisor g Set.univ w = (nonzeroZeroDivisor g w : ℤ) := by
  have han : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ hg.analyticAt z
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hg.analyticAt w) (mem_univ w),
    nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hg]
  by_cases hw : w = 0
  · subst hw
    simp [analyticOrderNatAt, (hg.analyticAt 0).analyticOrderAt_eq_zero.mpr hg0]
  · simp [hw]

/-- For every nonzero entire function `f : ℂ → ℂ` of growth order at most `ρ` (allowing arbitrary
origin multiplicity) and every `p > ρ`, the divisor-weighted reciprocal `p`-th powers of the
nonzero zeros of `f` are summable. -/
theorem summable_nonzeroZeroDivisor_mul_norm_rpow {f : ℂ → ℂ} {ρ p : ℝ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f ρ) (hρp : ρ < p) :
    Summable (fun u : Function.support (nonzeroZeroDivisor f) ↦
      (nonzeroZeroDivisor f u : ℝ) * ‖(u : ℂ)‖ ^ (-p)) := by
  obtain ⟨f₀, hf₀, hf₀0, ho₀, _, hdiv⟩ := exists_div_pow_analyticOrderNatAt_zero hf hne ho
  have hsum₀ := ho₀.summable_divisor_mul_norm_rpow hf₀ hρp
  have hd_eq (w : ℂ) : MeromorphicOn.divisor f₀ Set.univ w = (nonzeroZeroDivisor f w : ℤ) := by
    rw [divisor_univ_eq_natCast_nonzeroZeroDivisor_of_ne_zero hf₀ hf₀0 w, hdiv]
  let e : Function.support (nonzeroZeroDivisor f) ≃ (MeromorphicOn.divisor f₀ Set.univ).support :=
    ⟨fun u ↦ ⟨(u : ℂ), by rw [Function.mem_support, hd_eq]; exact_mod_cast u.2⟩,
     fun u ↦ ⟨(u : ℂ), by
       have h := u.2; rw [Function.mem_support, hd_eq] at h; exact_mod_cast h⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (e.summable_iff.mpr hsum₀).congr fun u ↦ ?_
  dsimp [e]
  rw [hd_eq]; norm_cast

/-- For a nonzero entire function `f : ℂ → ℂ` of growth order at most `ρ`, the genus-`⌊ρ⌋₊`
canonical product `canonicalProduct ⌊ρ⌋₊ f` is entire. -/
theorem differentiable_canonicalProduct {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f ρ) :
    Differentiable ℂ (canonicalProduct ⌊ρ⌋₊ f) := by
  rw [show canonicalProduct ⌊ρ⌋₊ f = divisorCanonicalProduct ⌊ρ⌋₊ (nonzeroZeroDivisor f) from
    funext (canonicalProduct_def ⌊ρ⌋₊ f)]
  exact differentiable_divisorCanonicalProduct (isCanonicalDivisor_nonzeroZeroDivisor f)
    (summable_nonzeroZeroDivisor_mul_norm_rpow hf hne ho (Nat.lt_floor_add_one ρ))

/-- For a nonzero entire function `f : ℂ → ℂ` of growth order at most `ρ`, the analytic
vanishing order of `canonicalProduct ⌊ρ⌋₊ f` at every `z : ℂ` equals `nonzeroZeroDivisor f z`. -/
theorem analyticOrderNatAt_canonicalProduct {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f ρ) (z : ℂ) :
    analyticOrderNatAt (canonicalProduct ⌊ρ⌋₊ f) z = nonzeroZeroDivisor f z := by
  rw [show canonicalProduct ⌊ρ⌋₊ f = divisorCanonicalProduct ⌊ρ⌋₊ (nonzeroZeroDivisor f) from
    funext (canonicalProduct_def ⌊ρ⌋₊ f)]
  exact analyticOrderNatAt_divisorCanonicalProduct (isCanonicalDivisor_nonzeroZeroDivisor f)
    (summable_nonzeroZeroDivisor_mul_norm_rpow hf hne ho (Nat.lt_floor_add_one ρ)) z

/-- For a nonzero entire function `f : ℂ → ℂ` of growth order at most `ρ` (`0 ≤ ρ`), the
genus-`⌊ρ⌋₊` canonical product `canonicalProduct ⌊ρ⌋₊ f` has growth order at most `ρ`. -/
theorem orderLE_canonicalProduct {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f ρ) :
    TauCeti.OrderLE (canonicalProduct ⌊ρ⌋₊ f) ρ := by
  rw [show canonicalProduct ⌊ρ⌋₊ f = divisorCanonicalProduct ⌊ρ⌋₊ (nonzeroZeroDivisor f) from
    funext (canonicalProduct_def ⌊ρ⌋₊ f), TauCeti.orderLE_def]
  intro A' hA'
  set p : ℕ := ⌊ρ⌋₊
  have hp_le : (p : ℝ) ≤ ρ := Nat.floor_le hρ
  have hρ_lt : ρ < (p : ℝ) + 1 := Nat.lt_floor_add_one ρ
  set r : ℝ := (ρ + min A' ((p : ℝ) + 1)) / 2
  have hmin : ρ < min A' ((p : ℝ) + 1) := lt_min hA' hρ_lt
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : (p : ℝ) ≤ r := by dsimp [r]; linarith
  have hr2 : r ≤ (p : ℝ) + 1 := by have := min_le_right A' ((p : ℝ) + 1); dsimp [r]; linarith
  have hρr : ρ < r := by dsimp [r]; linarith
  have hrA' : r < A' := by have := min_le_left A' ((p : ℝ) + 1); dsimp [r]; linarith
  exact (orderLE_divisorCanonicalProduct (isCanonicalDivisor_nonzeroZeroDivisor f) hr0 hr1 hr2
    (summable_nonzeroZeroDivisor_mul_norm_rpow hf hne ho hρr)).isBigO hrA'

/-! ### 3. General Hadamard factorization: existence, uniqueness, and master theorems -/

private theorem exists_real_avoiding_balls_of_summable {ι : Type*}
    (c : ι → ℂ) (ε : ι → ℝ) (hε : Summable ε) (R₀ : ℝ) :
    ∃ R : ℝ, max R₀ 0 ≤ R ∧
      R ≤ max R₀ 0 + (2 * (∑' i : ι, max (ε i) 0) + 1) ∧
      ∀ (i : ι) (z : ℂ), ‖z‖ = R → z ∉ Metric.ball (c i) (ε i) := by
  have : Countable ε.support := hε.countable_support
  have hsum_max : Summable (fun i : ι ↦ max (ε i) 0) :=
    hε.norm.of_nonneg_of_le (fun _ ↦ le_max_right _ _) fun i ↦
      max_le (le_abs_self _) (abs_nonneg _)
  set M : ℝ := ∑' i : ι, max (ε i) 0
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ le_max_right _ _
  set L : ℝ := 2 * M + 1
  have hL_pos : 0 < L := by positivity
  set R₁ : ℝ := max R₀ 0
  have hmeas : ¬ (Set.Icc R₁ (R₁ + L) ⊆
      ⋃ i : ε.support, Set.Ioo (‖c i‖ - max (ε i) 0) (‖c i‖ + max (ε i) 0)) := by
    intro hsub
    have hvol := MeasureTheory.measure_mono (μ := volume) hsub
    rw [Real.volume_Icc, add_sub_cancel_left] at hvol
    have hunion : volume (⋃ i : ε.support, Set.Ioo (‖c i‖ - max (ε i) 0) (‖c i‖ + max (ε i) 0)) ≤
        ∑' i : ε.support, ENNReal.ofReal (2 * max (ε i) 0) := by
      refine (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ ?_)
      rw [Real.volume_Ioo]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have htsum_eq :
        ∑' i : ε.support, ENNReal.ofReal (2 * max (ε i) 0) = ENNReal.ofReal (2 * M) := by
      have hsum_pos : Summable (fun i : ι ↦ 2 * max (ε i) 0) := hsum_max.mul_left 2
      have hsup : ∑' i : ε.support, (2 * max (ε (i : ι)) 0) = ∑' i : ι, (2 * max (ε i) 0) := by
        refine tsum_subtype_eq_of_support_subset (f := fun i ↦ 2 * max (ε i) 0) (s := ε.support)
          fun i hi ↦ ?_
        by_contra hi0
        rw [Function.mem_support, not_not] at hi0
        exact hi (by simp [hi0])
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg zero_le_two (le_max_right _ _))
          (hsum_pos.subtype (· ∈ ε.support)), hsup, tsum_mul_left]
    have hlt : ENNReal.ofReal (2 * M) < ENNReal.ofReal L :=
      (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by dsimp [L]; linarith)
    exact lt_irrefl _ ((hvol.trans (hunion.trans_eq htsum_eq)).trans_lt hlt)
  obtain ⟨R, ⟨hR_lo, hR_hi⟩, hR_not⟩ := Set.not_subset.mp hmeas
  refine ⟨R, hR_lo, hR_hi, fun i z hz hzball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hzball
  have htri : |R - ‖c i‖| ≤ ‖z - c i‖ := hz ▸ abs_norm_sub_norm_le z (c i)
  have hε_pos : 0 < ε i := lt_of_le_of_lt (norm_nonneg _) hzball
  have habs : |R - ‖c i‖| < max (ε i) 0 := by rw [max_eq_left hε_pos.le]; exact htri.trans_lt hzball
  rw [abs_sub_lt_iff] at habs
  exact hR_not (Set.mem_iUnion.mpr ⟨⟨i, Function.mem_support.mpr hε_pos.ne'⟩,
    by linarith, by linarith⟩)

/-- **Hadamard's Factorization Theorem at prescribed growth order `ρ ≥ 0`.**
Every nonzero entire function `f : ℂ → ℂ` of growth order at most `ρ` (`0 ≤ ρ`) admits a complex
polynomial `P` of degree at most `⌊ρ⌋₊` such that
`f z = z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) * canonicalProduct ⌊ρ⌋₊ f z`
for all `z : ℂ`. -/
theorem exists_hadamard_factorization_of_orderLE {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f ρ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊ρ⌋₊ ∧
      ∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) *
        canonicalProduct ⌊ρ⌋₊ f z := by
  obtain ⟨f₀, hf₀, hf₀0, ho₀, hfac₀, hdiv₀⟩ := exists_div_pow_analyticOrderNatAt_zero hf hne ho
  set p : ℕ := ⌊ρ⌋₊
  have hp_le : (p : ℝ) ≤ ρ := Nat.floor_le hρ
  have hρ_lt : ρ < (p : ℝ) + 1 := Nat.lt_floor_add_one ρ
  set r : ℝ := (ρ + ((p : ℝ) + 1)) / 2
  set r' : ℝ := (r + ((p : ℝ) + 1)) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : (p : ℝ) ≤ r := by dsimp [r]; linarith
  have hρr : ρ < r := by dsimp [r]; linarith
  have hr_lt : r < (p : ℝ) + 1 := by dsimp [r]; linarith
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'_lt : r' < (p : ℝ) + 1 := by dsimp [r']; linarith
  have hr2 : r ≤ (p : ℝ) + 1 := hr_lt.le
  set D : ℂ → ℕ := nonzeroZeroDivisor f
  have hD : IsCanonicalDivisor D := isCanonicalDivisor_nonzeroZeroDivisor f
  have hsum_r : Summable (fun u : Function.support D ↦ (D u : ℝ) * ‖(u : ℂ)‖ ^ (-r)) :=
    summable_nonzeroZeroDivisor_mul_norm_rpow hf hne ho hρr
  have hsum_p1 : Summable (fun u : Function.support D ↦ (D u : ℝ) * ‖(u : ℂ)‖ ^ (-(p + 1 : ℝ))) :=
    hD.summable_mul_norm_rpow_of_le hr2 hsum_r
  have hsum_eps : Summable (fun u : Function.support D ↦ ‖(u : ℂ)‖ ^ (-r)) :=
    summable_norm_rpow_of_summable_divisor_mul hsum_r
  set P_can : ℂ → ℂ := divisorCanonicalProduct p D
  have hP_diff : Differentiable ℂ P_can := differentiable_divisorCanonicalProduct hD hsum_p1
  have hf₀_an : AnalyticOnNhd ℂ f₀ Set.univ := fun z _ ↦ hf₀.analyticAt z
  have hP_an : AnalyticOnNhd ℂ P_can Set.univ := fun z _ ↦ hP_diff.analyticAt z
  have hdiv_eq : MeromorphicOn.divisor f₀ Set.univ = MeromorphicOn.divisor P_can Set.univ := by
    ext z
    rw [divisor_univ_eq_natCast_nonzeroZeroDivisor_of_ne_zero hf₀ hf₀0 z, hdiv₀,
      MeromorphicOn.divisor_eq_analyticOrderNatAt hP_an.meromorphicOn (hP_diff.analyticAt z)
        (mem_univ z),
      analyticOrderNatAt_divisorCanonicalProduct hD hsum_p1 z]
  obtain ⟨H, hH_on, hH_fac⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf₀_an hP_an
    ⟨0, mem_univ 0, hf₀0⟩ ⟨0, mem_univ 0, by simp [P_can]⟩ hdiv_eq
  have hH_diff : Differentiable ℂ H := differentiableOn_univ.mp hH_on
  obtain ⟨c, hc_pos, C_P, hCP_pos, hP_low⟩ :=
    exists_norm_divisorCanonicalProduct_ge_exp_neg_rpow hD hr0 hr1 hr2 hrr' hsum_r
  obtain ⟨C_f, hCf_pos, hCf_O⟩ := (ho₀.isBigO (hρr.trans hrr')).exists_pos
  obtain ⟨L₀, _, hL₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hCf_O.bound
  set C_f' : ℝ := max C_f 1
  have hCf'_pos : 0 < C_f' := zero_lt_one.trans_le (le_max_right _ _)
  set M_eps : ℝ := ∑' u : Function.support D, ‖(u : ℂ)‖ ^ (-r)
  set K : ℝ := (1 + C_P) * (2 : ℝ) ^ r'
  have hcexp_bigO : (fun w ↦ Complex.exp (H w)) =O[cobounded ℂ]
      fun w : ℂ ↦ Real.exp (K * ‖w‖ ^ r') := by
    refine IsBigO.of_bound (C_f' / c) ?_
    filter_upwards [eventually_cobounded_le_norm (max L₀ (2 * M_eps + 2))] with w hw
    have hwL₀ : L₀ ≤ ‖w‖ := (le_max_left L₀ _).trans hw
    have hwM : 2 * M_eps + 2 ≤ ‖w‖ := (le_max_right L₀ _).trans hw
    obtain ⟨R, hR_lo, hR_hi, hR_avoid⟩ := exists_real_avoiding_balls_of_summable
      (fun u : Function.support D ↦ (u : ℂ)) (fun u ↦ ‖(u : ℂ)‖ ^ (-r)) hsum_eps (‖w‖ + 1)
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ ‖w‖ + 1)] at hR_lo hR_hi
    rw [show (∑' u : Function.support D, max (‖(u : ℂ)‖ ^ (-r)) 0) = M_eps from
      tsum_congr fun u ↦ max_eq_left (Real.rpow_nonneg (norm_nonneg _) _)] at hR_hi
    have hR_w : ‖w‖ < R := by linarith
    have hR_le_2w : R ≤ 2 * ‖w‖ := by linarith
    have hR_L₀ : L₀ ≤ R := hwL₀.trans hR_w.le
    have hR_pos : 0 < R := (norm_nonneg w).trans_lt hR_w
    have hsph : ∀ ζ ∈ sphere (0 : ℂ) R,
        ‖Complex.exp (H ζ)‖ ≤ (C_f' / c) * Real.exp (K * ‖w‖ ^ r') := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm] using hζ
      have hPζ : c * Real.exp (-C_P * R ^ r') ≤ ‖P_can ζ‖ := by
        simpa [P_can, hζ_norm] using hP_low ζ (fun u ↦ hR_avoid u ζ hζ_norm)
      have hPζ_pos : 0 < ‖P_can ζ‖ := lt_of_lt_of_le (by positivity) hPζ
      have hfζ : ‖f₀ ζ‖ ≤ C_f' * Real.exp (R ^ r') := by
        have h := hL₀ (hζ_norm.symm ▸ hR_L₀)
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hζ_norm] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      have hdiv : ‖Complex.exp (H ζ)‖ = ‖f₀ ζ‖ / ‖P_can ζ‖ :=
        (eq_div_iff hPζ_pos.ne').mpr (by rw [mul_comm, hH_fac (mem_univ ζ), norm_mul])
      have hRr'_2w : R ^ r' ≤ (2 : ℝ) ^ r' * ‖w‖ ^ r' := by
        rw [← Real.mul_rpow zero_le_two (norm_nonneg w)]
        exact Real.rpow_le_rpow hR_pos.le hR_le_2w (hr0.trans hrr').le
      rw [hdiv, div_le_iff₀ hPζ_pos]
      calc ‖f₀ ζ‖ ≤ C_f' * Real.exp (R ^ r') := hfζ
        _ = (C_f' / c) * Real.exp ((1 + C_P) * R ^ r') * (c * Real.exp (-C_P * R ^ r')) := by
            have h1 : Real.exp ((1 + C_P) * R ^ r') * Real.exp (-C_P * R ^ r') =
                Real.exp (R ^ r') := by rw [← Real.exp_add]; congr 1; ring
            calc C_f' * Real.exp (R ^ r')
                = (C_f' / c) * c * (Real.exp ((1 + C_P) * R ^ r') *
                    Real.exp (-C_P * R ^ r')) := by rw [div_mul_cancel₀ _ hc_pos.ne', h1]
              _ = (C_f' / c) * Real.exp ((1 + C_P) * R ^ r') *
                    (c * Real.exp (-C_P * R ^ r')) := by ring
        _ ≤ (C_f' / c) * Real.exp (K * ‖w‖ ^ r') * ‖P_can ζ‖ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              (div_nonneg hCf'_pos.le hc_pos.le)) hPζ (by positivity) (by positivity)
            calc (1 + C_P) * R ^ r' ≤ (1 + C_P) * ((2 : ℝ) ^ r' * ‖w‖ ^ r') :=
                  mul_le_mul_of_nonneg_left hRr'_2w (by positivity)
              _ = K * ‖w‖ ^ r' := by dsimp [K]; ring
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R)
      Metric.isBounded_ball ⟨hH_diff.cexp.differentiableOn, hH_diff.cexp.continuous.continuousOn⟩
      (fun ζ hζ ↦ hsph ζ (Metric.frontier_ball_subset_sphere hζ))
      (subset_closure (by simpa [mem_ball] using hR_w))
    simpa only [Real.norm_eq_abs, Real.abs_exp] using hmax
  have hcexp_ord : TauCeti.OrderLE (fun z ↦ Complex.exp (H z)) r' :=
    TauCeti.orderLE_def.mpr fun A' hA' ↦ hcexp_bigO.trans (TauCeti.isBigO_exp_mul_norm_rpow K hA')
  obtain ⟨P, hP_deg, hP_eq⟩ := eq_polynomial_of_cexp_orderLE (hr0.trans hrr').le hH_diff hcexp_ord
  have hfloor_r' : ⌊r'⌋₊ = p :=
    (Nat.floor_eq_iff (hr0.trans hrr').le).mpr ⟨hr1.trans hrr'.le, hr'_lt⟩
  refine ⟨P, hfloor_r' ▸ hP_deg, fun z ↦ ?_⟩
  have hf₀z : f₀ z = P_can z * Complex.exp (H z) := hH_fac (mem_univ z)
  rw [hfac₀ z, hf₀z, hP_eq z, canonicalProduct_def]
  dsimp [P_can, D, p]; ring

/-- Exact analytic vanishing order of a Hadamard product
`w ↦ w ^ m * Complex.exp (H w) * divisorCanonicalProduct p D w`: equal to `m` at `z = 0` and
`D z` at every `z ≠ 0`. -/
theorem analyticOrderNatAt_pow_mul_cexp_mul_divisorCanonicalProduct
    {p m : ℕ} {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun u : Function.support D ↦ (D u : ℝ) * ‖(u : ℂ)‖ ^ (-(p + 1 : ℝ))))
    {H : ℂ → ℂ} (hH : Differentiable ℂ H) (z : ℂ) :
    analyticOrderNatAt
      (fun w : ℂ ↦ w ^ m * Complex.exp (H w) * divisorCanonicalProduct p D w) z =
        if z = 0 then m else D z := by
  have hP_diff : Differentiable ℂ (divisorCanonicalProduct p D) :=
    differentiable_divisorCanonicalProduct hD hsum
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl]
    have hg_an : AnalyticAt ℂ
        (fun w : ℂ ↦ Complex.exp (H w) * divisorCanonicalProduct p D w) 0 :=
      (hH.cexp.mul hP_diff).analyticAt 0
    have hg0 : Complex.exp (H 0) * divisorCanonicalProduct p D 0 ≠ 0 := by
      rw [divisorCanonicalProduct_zero, mul_one]; exact Complex.exp_ne_zero _
    have hid_ord : analyticOrderAt (id : ℂ → ℂ) 0 = 1 :=
      analyticAt_id.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp)
    have hpow_ord : analyticOrderAt ((id : ℂ → ℂ) ^ m) 0 = (m : ℕ∞) := by
      rw [analyticOrderAt_pow analyticAt_id m, hid_ord, nsmul_eq_mul, mul_one]
    have htot : analyticOrderAt
        (((id : ℂ → ℂ) ^ m) *
          (fun w : ℂ ↦ Complex.exp (H w) * divisorCanonicalProduct p D w)) 0 = (m : ℕ∞) := by
      rw [analyticOrderAt_mul (analyticAt_id.pow m) hg_an, hpow_ord,
        hg_an.analyticOrderAt_eq_zero.mpr hg0, add_zero]
    have hfun : (fun w : ℂ ↦ w ^ m * Complex.exp (H w) * divisorCanonicalProduct p D w) =
        ((id : ℂ → ℂ) ^ m) * (fun w : ℂ ↦ Complex.exp (H w) * divisorCanonicalProduct p D w) := by
      ext w; simp [mul_assoc]
    rw [hfun, analyticOrderNatAt, htot, ENat.toNat_natCast]
  · rw [ite_eq_right hz]
    have hg_an : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m * Complex.exp (H w)) z :=
      ((differentiable_id.pow m).mul hH.cexp).analyticAt z
    have hg0 : z ^ m * Complex.exp (H z) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m hz) (Complex.exp_ne_zero _)
    have htot : analyticOrderAt
        ((fun w : ℂ ↦ w ^ m * Complex.exp (H w)) * divisorCanonicalProduct p D) z =
          analyticOrderAt (divisorCanonicalProduct p D) z := by
      rw [analyticOrderAt_mul hg_an (hP_diff.analyticAt z),
        hg_an.analyticOrderAt_eq_zero.mpr hg0, zero_add]
    have hfun : (fun w : ℂ ↦ w ^ m * Complex.exp (H w) * divisorCanonicalProduct p D w) =
        (fun w : ℂ ↦ w ^ m * Complex.exp (H w)) * divisorCanonicalProduct p D := rfl
    rw [hfun, analyticOrderNatAt, htot, ← analyticOrderNatAt,
      analyticOrderNatAt_divisorCanonicalProduct hD hsum z]

/-- Exact nonzero zero divisor of a Hadamard product
`w ↦ w ^ m * Complex.exp (H w) * divisorCanonicalProduct p D w`. -/
theorem nonzeroZeroDivisor_pow_mul_cexp_mul_divisorCanonicalProduct
    {p m : ℕ} {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun u : Function.support D ↦ (D u : ℝ) * ‖(u : ℂ)‖ ^ (-(p + 1 : ℝ))))
    {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    nonzeroZeroDivisor
      (fun w : ℂ ↦ w ^ m * Complex.exp (H w) * divisorCanonicalProduct p D w) = D := by
  have hdiff : Differentiable ℂ
      (fun w : ℂ ↦ w ^ m * Complex.exp (H w) * divisorCanonicalProduct p D w) :=
    ((differentiable_id.pow m).mul hH.cexp).mul (differentiable_divisorCanonicalProduct hD hsum)
  ext z
  rw [nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hdiff,
    analyticOrderNatAt_pow_mul_cexp_mul_divisorCanonicalProduct hD hsum hH z]
  by_cases hz : z = 0
  · subst hz; simp [hD.apply_zero]
  · simp [hz]

/-- **Uniqueness of Hadamard-type factorizations with entire exponents.**
If two factorizations `z ^ m₁ * exp (H₁ z) * Π_p(D₁)(z) = z ^ m₂ * exp (H₂ z) * Π_p(D₂)(z)`
with canonical `(p + 1)`-summable divisors `D₁, D₂` and entire functions `H₁, H₂` agree on `ℂ`,
then `m₁ = m₂`, `D₁ = D₂`, `exp (H₁ z) = exp (H₂ z)` for all `z : ℂ`, and there exists a unique
`k : ℤ` such that `H₁ z - H₂ z = 2 * π * I * k` for all `z : ℂ`. -/
theorem hadamard_factorization_entire_unique {p m₁ m₂ : ℕ} {D₁ D₂ : ℂ → ℕ}
    (hD₁ : IsCanonicalDivisor D₁) (hD₂ : IsCanonicalDivisor D₂)
    (hsum₁ : Summable (fun u : Function.support D₁ ↦ (D₁ u : ℝ) * ‖(u : ℂ)‖ ^ (-(p + 1 : ℝ))))
    (hsum₂ : Summable (fun u : Function.support D₂ ↦ (D₂ u : ℝ) * ‖(u : ℂ)‖ ^ (-(p + 1 : ℝ))))
    {H₁ H₂ : ℂ → ℂ} (hH₁ : Differentiable ℂ H₁) (hH₂ : Differentiable ℂ H₂)
    (heq : ∀ z : ℂ, z ^ m₁ * Complex.exp (H₁ z) * divisorCanonicalProduct p D₁ z =
      z ^ m₂ * Complex.exp (H₂ z) * divisorCanonicalProduct p D₂ z) :
    m₁ = m₂ ∧ D₁ = D₂ ∧ (∀ z : ℂ, Complex.exp (H₁ z) = Complex.exp (H₂ z)) ∧
      ∃! k : ℤ, ∀ z : ℂ, H₁ z - H₂ z = 2 * Real.pi * Complex.I * (k : ℂ) := by
  have hfn_eq : (fun z : ℂ ↦ z ^ m₁ * Complex.exp (H₁ z) * divisorCanonicalProduct p D₁ z) =
      fun z : ℂ ↦ z ^ m₂ * Complex.exp (H₂ z) * divisorCanonicalProduct p D₂ z := funext heq
  have hord_eq (z : ℂ) : (if z = 0 then m₁ else D₁ z) = if z = 0 then m₂ else D₂ z := by
    rw [← analyticOrderNatAt_pow_mul_cexp_mul_divisorCanonicalProduct hD₁ hsum₁ hH₁ z,
      ← analyticOrderNatAt_pow_mul_cexp_mul_divisorCanonicalProduct hD₂ hsum₂ hH₂ z, hfn_eq]
  have hm : m₁ = m₂ := by simpa using hord_eq 0
  subst hm
  have hD_eq : D₁ = D₂ := by
    ext z
    by_cases hz : z = 0
    · subst hz; rw [hD₁.apply_zero, hD₂.apply_zero]
    · simpa [hz] using hord_eq z
  subst hD_eq
  have hexp_eq : ∀ z : ℂ, Complex.exp (H₁ z) = Complex.exp (H₂ z) := by
    have hP_cont : Continuous (divisorCanonicalProduct p D₁) :=
      (differentiable_divisorCanonicalProduct hD₁ hsum₁).continuous
    have hP_nhds : ∀ᶠ w : ℂ in 𝓝 0, divisorCanonicalProduct p D₁ w ≠ 0 :=
      hP_cont.continuousAt.eventually_ne (by simp)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hP_nhds
    set z₀ : ℂ := ((δ / 2 : ℝ) : ℂ)
    have hball_sub : Metric.ball z₀ (δ / 2) ⊆ Metric.ball (0 : ℂ) δ \ {0} := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hz₀_norm : ‖z₀‖ = δ / 2 := by
        dsimp [z₀]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        linarith [norm_le_norm_add_norm_sub' w z₀]
      · intro hw0
        subst hw0
        rw [zero_sub, norm_neg, hz₀_norm] at hw
        exact lt_irrefl _ hw
    have hΔ_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp (H₁ z) - Complex.exp (H₂ z)) Set.univ :=
      fun z _ ↦ (hH₁.cexp.sub hH₂.cexp).analyticAt z
    have hΔ_ev : (fun z : ℂ ↦ Complex.exp (H₁ z) - Complex.exp (H₂ z)) =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ_pos))]
        with w hw
      obtain ⟨hw_ball, hw_ne⟩ := hball_sub hw
      have hgw_ne : w ^ m₁ * divisorCanonicalProduct p D₁ w ≠ 0 :=
        mul_ne_zero (pow_ne_zero m₁ hw_ne) (hδ_ball w hw_ball)
      have hmul0 : (w ^ m₁ * divisorCanonicalProduct p D₁ w) *
          (Complex.exp (H₁ w) - Complex.exp (H₂ w)) = 0 := by
        linear_combination heq w
      exact (mul_eq_zero.mp hmul0).resolve_left hgw_ne
    intro z
    exact sub_eq_zero.mp
      (hΔ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z₀)
        hΔ_ev (mem_univ z))
  have hexp_diff_zero : Complex.exp (H₁ 0 - H₂ 0) = 1 := by
    rw [Complex.exp_sub, hexp_eq 0, div_self (Complex.exp_ne_zero _)]
  have hconst_diff : ∀ z : ℂ, H₁ z - H₂ z = H₁ 0 - H₂ 0 := by
    have hagree := TauCeti.eqOn_of_eqOn_exp_comp isOpen_univ isPreconnected_univ
      hH₁.differentiableOn (hH₂.add_const (H₁ 0 - H₂ 0)).differentiableOn
      (fun _ _ ↦ rfl)
      (fun w _ ↦ by
        simp only [Function.comp_apply, Complex.exp_add, hexp_diff_zero, mul_one, hexp_eq w])
      (mem_univ (0 : ℂ)) (by ring)
    intro z
    linear_combination hagree (mem_univ z)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_diff_zero
  refine ⟨rfl, rfl, hexp_eq, k, fun z ↦ by rw [hconst_diff z, hk]; ring, fun k' hk' ↦ ?_⟩
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hkk' : (2 : ℂ) * Real.pi * Complex.I * (k' : ℂ) =
      (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by
    rw [← hk' 0, hconst_diff 0, hk]; ring
  exact Int.cast_injective (mul_left_cancel₀ h2pi_ne hkk')

/-- **Uniqueness of Hadamard factorizations with polynomial exponents.**
If `z ^ m₁ * exp (P₁.eval z) * Π_p(D₁)(z) = z ^ m₂ * exp (P₂.eval z) * Π_p(D₂)(z)` for all `z : ℂ`
with canonical `(p + 1)`-summable divisors `D₁, D₂` and complex polynomials `P₁, P₂`, then
`m₁ = m₂`, `D₁ = D₂`, `exp (P₁.eval z) = exp (P₂.eval z)` for all `z : ℂ`, and
`P₁ - P₂ = Polynomial.C (2 * π * I * k)` for some integer `k : ℤ`. -/
theorem hadamard_factorization_unique {p m₁ m₂ : ℕ} {D₁ D₂ : ℂ → ℕ}
    (hD₁ : IsCanonicalDivisor D₁) (hD₂ : IsCanonicalDivisor D₂)
    (hsum₁ : Summable (fun u : Function.support D₁ ↦ (D₁ u : ℝ) * ‖(u : ℂ)‖ ^ (-(p + 1 : ℝ))))
    (hsum₂ : Summable (fun u : Function.support D₂ ↦ (D₂ u : ℝ) * ‖(u : ℂ)‖ ^ (-(p + 1 : ℝ))))
    {P₁ P₂ : Polynomial ℂ}
    (heq : ∀ z : ℂ, z ^ m₁ * Complex.exp (P₁.eval z) * divisorCanonicalProduct p D₁ z =
      z ^ m₂ * Complex.exp (P₂.eval z) * divisorCanonicalProduct p D₂ z) :
    m₁ = m₂ ∧ D₁ = D₂ ∧ (∀ z : ℂ, Complex.exp (P₁.eval z) = Complex.exp (P₂.eval z)) ∧
      ∃ k : ℤ, P₁ - P₂ = Polynomial.C (2 * Real.pi * Complex.I * (k : ℂ)) := by
  have hpoly_diff (Q : Polynomial ℂ) : Differentiable ℂ (fun z : ℂ ↦ Q.eval z) := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [show (fun z : ℂ ↦ (p + q).eval z) = fun z ↦ p.eval z + q.eval z from
        funext fun _ ↦ Polynomial.eval_add]
      exact hp.fun_add hq
    | monomial n a =>
      rw [show (fun z : ℂ ↦ (Polynomial.monomial n a).eval z) = fun z ↦ a * z ^ n from
        funext fun _ ↦ Polynomial.eval_monomial]
      fun_prop
  obtain ⟨hm, hD, hexp, k, hk, _⟩ :=
    hadamard_factorization_entire_unique hD₁ hD₂ hsum₁ hsum₂
      (hpoly_diff P₁) (hpoly_diff P₂) heq
  refine ⟨hm, hD, hexp, k, Polynomial.funext fun z ↦ ?_⟩
  rw [Polynomial.eval_sub, Polynomial.eval_C, hk z]

/-- **Unconditional Hadamard Factorization Theorem for finite-order entire functions.**
Every nonzero entire function `f : ℂ → ℂ` of finite growth order admits a complex polynomial `P`
of degree at most `⌊growthOrder f⌋₊` such that
`f z = z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) * canonicalProduct ⌊growthOrder f⌋₊ f z`
for all `z : ℂ`. -/
theorem exists_hadamard_factorization {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (hfin : TauCeti.IsFiniteOrder f) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊growthOrder f⌋₊ ∧
      ∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) *
        canonicalProduct ⌊growthOrder f⌋₊ f z :=
  exists_hadamard_factorization_of_orderLE (growthOrder_nonneg f) hf hne (orderLE_growthOrder hfin)

/-- **Normalized Unique Hadamard Factorization Theorem for finite-order entire functions.**
Every nonzero entire function `f : ℂ → ℂ` of finite growth order admits a unique complex polynomial
`P` satisfying `P.natDegree ≤ ⌊growthOrder f⌋₊`, `-π < (P.eval 0).im ≤ π`, and
`f z = z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) * canonicalProduct ⌊growthOrder f⌋₊ f z`
for all `z : ℂ`. -/
theorem exists_unique_normalized_hadamard_factorization {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (hfin : TauCeti.IsFiniteOrder f) :
    ∃! P : Polynomial ℂ, P.natDegree ≤ ⌊growthOrder f⌋₊ ∧
      -Real.pi < (P.eval 0).im ∧ (P.eval 0).im ≤ Real.pi ∧
      ∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) *
        canonicalProduct ⌊growthOrder f⌋₊ f z := by
  obtain ⟨P₀, hdeg₀, hfac₀⟩ := exists_hadamard_factorization hf hne hfin
  set w₀ : ℂ := P₀.eval 0
  set c₀ : ℂ := Complex.log (Complex.exp w₀) - w₀
  set P : Polynomial ℂ := P₀ + Polynomial.C c₀
  have hP_deg : P.natDegree ≤ ⌊growthOrder f⌋₊ :=
    (Polynomial.natDegree_add_le P₀ (Polynomial.C c₀)).trans
      (max_le hdeg₀ (by simp [Polynomial.natDegree_C]))
  have hP_eval0 : P.eval 0 = Complex.log (Complex.exp w₀) := by
    simp [P, c₀, w₀]
  have hP_im_gt : -Real.pi < (P.eval 0).im := by
    rw [hP_eval0, Complex.log_im]
    exact Complex.neg_pi_lt_arg _
  have hP_im_le : (P.eval 0).im ≤ Real.pi := by
    rw [hP_eval0, Complex.log_im]
    exact Complex.arg_le_pi _
  have hP_fac : ∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) *
      canonicalProduct ⌊growthOrder f⌋₊ f z := by
    intro z
    have hexp_c₀ : Complex.exp c₀ = 1 := by
      dsimp [c₀]
      rw [Complex.exp_sub, Complex.exp_log (Complex.exp_ne_zero w₀),
        div_self (Complex.exp_ne_zero w₀)]
    rw [hfac₀ z]
    simp [P, Complex.exp_add, hexp_c₀]
  refine ⟨P, ⟨hP_deg, hP_im_gt, hP_im_le, hP_fac⟩, fun Q ⟨_, hQ_gt, hQ_le, hQ_fac⟩ ↦ ?_⟩
  have hD : IsCanonicalDivisor (nonzeroZeroDivisor f) := isCanonicalDivisor_nonzeroZeroDivisor f
  have hsum : Summable (fun u : Function.support (nonzeroZeroDivisor f) ↦
      (nonzeroZeroDivisor f u : ℝ) * ‖(u : ℂ)‖ ^ (-(⌊growthOrder f⌋₊ + 1 : ℝ))) :=
    summable_nonzeroZeroDivisor_mul_norm_rpow hf hne (orderLE_growthOrder hfin)
      (Nat.lt_floor_add_one (growthOrder f))
  have heq : ∀ z : ℂ,
      z ^ analyticOrderNatAt f 0 * Complex.exp (Q.eval z) *
          divisorCanonicalProduct ⌊growthOrder f⌋₊ (nonzeroZeroDivisor f) z =
        z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) *
          divisorCanonicalProduct ⌊growthOrder f⌋₊ (nonzeroZeroDivisor f) z := by
    intro z
    simp only [← canonicalProduct_def]
    rw [← hQ_fac z, ← hP_fac z]
  obtain ⟨_, _, hexp_eq, k, hk⟩ := hadamard_factorization_unique hD hD hsum hsum heq
  have hQP0 : Q.eval 0 = P.eval 0 := by
    rw [← Complex.log_exp hQ_gt hQ_le, hexp_eq 0, Complex.log_exp hP_im_gt hP_im_le]
  have hc_zero : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = 0 := by
    have h0 := congrArg (Polynomial.eval 0) hk
    simpa [Polynomial.eval_sub, Polynomial.eval_C, hQP0] using h0.symm
  exact sub_eq_zero.mp (by rw [hk, hc_zero, Polynomial.C_0])

/-! ### 4. Concrete finite-order benchmarks -/

/-- Benchmark witness at order `3`: the zero-free entire function `z ↦ Complex.exp (z ^ 3)` has
exact numerical growth order `3`. -/
theorem growthOrder_cexp_cube :
    growthOrder (fun z : ℂ ↦ Complex.exp (z ^ 3)) = 3 := by
  have ho3 : TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (z ^ 3)) 3 :=
    (TauCeti.orderLE_cexp_pow_iff (n := 3) (by norm_num)).mpr (by norm_num)
  refine le_antisymm (growthOrder_le_of_orderLE (by norm_num) ho3) ?_
  exact (TauCeti.orderLE_cexp_pow_iff (n := 3) (by norm_num)).mp
    (orderLE_growthOrder ho3.isFiniteOrder)

/-- The zero-free cubic exponential `z ↦ Complex.exp (z ^ 3)` has identically zero nonzero zero
divisor. -/
@[simp] theorem nonzeroZeroDivisor_cexp_cube :
    nonzeroZeroDivisor (fun z : ℂ ↦ Complex.exp (z ^ 3)) = 0 := by
  ext w
  rw [nonzeroZeroDivisor_eq_ite_analyticOrderNatAt (by fun_prop)]
  split_ifs with hw
  · rfl
  · have han : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 3)) w := by fun_prop
    simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)]

/-- Every genus-`p` canonical product of `z ↦ Complex.exp (z ^ 3)` evaluates identically to `1`. -/
@[simp] theorem canonicalProduct_cexp_cube (p : ℕ) (z : ℂ) :
    canonicalProduct p (fun w : ℂ ↦ Complex.exp (w ^ 3)) z = 1 := by
  rw [canonicalProduct_def, nonzeroZeroDivisor_cexp_cube, divisorCanonicalProduct_zero_divisor]

/-- Benchmark witness at order `0`: the cubic polynomial `z ↦ z ^ 2 * (1 - z)` has numerical
growth order `0`. -/
theorem growthOrder_sq_mul_one_sub :
    growthOrder (fun z : ℂ ↦ z ^ 2 * (1 - z)) = 0 := by
  have heval : (fun z : ℂ ↦ z ^ 2 * (1 - z)) =
      (Polynomial.X ^ 2 * (1 - Polynomial.X : Polynomial ℂ)).eval := by
    ext z; simp
  refine le_antisymm (growthOrder_le_of_orderLE le_rfl ?_) (growthOrder_nonneg _)
  rw [heval]
  exact (Polynomial.X ^ 2 * (1 - Polynomial.X : Polynomial ℂ)).orderLE_eval

private theorem sq_mul_one_sub_eq_canonical :
    (fun z : ℂ ↦ z ^ 2 * (1 - z)) =
      fun z : ℂ ↦ z ^ 2 * Complex.exp (0 : ℂ) *
        divisorCanonicalProduct 0 (fun w : ℂ ↦ if w = 1 then 1 else 0) z := by
  ext z
  rw [Complex.exp_zero, mul_one, divisorCanonicalProduct_ite_eq, div_one, pow_one,
    Complex.weierstrassFactor_zero_left]

private theorem summable_ite_one (p : ℕ) :
    Summable (fun u : Function.support (fun w : ℂ ↦ if w = 1 then 1 else 0) ↦
      ((if (u : ℂ) = 1 then 1 else 0 : ℕ) : ℝ) * ‖(u : ℂ)‖ ^ (-(p + 1 : ℝ))) := by
  have : Finite (Function.support (fun w : ℂ ↦ if w = 1 then 1 else 0)) :=
    Set.Finite.to_subtype ((Set.finite_singleton (1 : ℂ)).subset fun w hw ↦
      Set.mem_singleton_iff.mpr (by by_contra hw1; exact hw (ite_eq_right hw1)))
  exact Summable.of_finite

/-- The function `z ↦ z ^ 2 * (1 - z)` has analytic vanishing order `2` at the origin. -/
theorem analyticOrderNatAt_sq_mul_one_sub_zero :
    analyticOrderNatAt (fun z : ℂ ↦ z ^ 2 * (1 - z)) 0 = 2 := by
  rw [sq_mul_one_sub_eq_canonical,
    analyticOrderNatAt_pow_mul_cexp_mul_divisorCanonicalProduct
      (isCanonicalDivisor_ite_eq one_ne_zero 1) (summable_ite_one 0)
      (differentiable_const (0 : ℂ)) 0,
    ite_eq_left rfl]

/-- The nonzero zero divisor of `z ↦ z ^ 2 * (1 - z)` is the unit point-mass divisor at `1`. -/
theorem nonzeroZeroDivisor_sq_mul_one_sub :
    nonzeroZeroDivisor (fun z : ℂ ↦ z ^ 2 * (1 - z)) = fun w : ℂ ↦ if w = 1 then 1 else 0 := by
  rw [sq_mul_one_sub_eq_canonical]
  exact nonzeroZeroDivisor_pow_mul_cexp_mul_divisorCanonicalProduct
    (isCanonicalDivisor_ite_eq one_ne_zero 1) (summable_ite_one 0) (differentiable_const (0 : ℂ))

/-- At genus `0 = ⌊growthOrder (z ↦ z ^ 2 * (1 - z))⌋₊`, the canonical product of
`z ↦ z ^ 2 * (1 - z)` evaluates explicitly to `1 - z`. -/
theorem canonicalProduct_sq_mul_one_sub (z : ℂ) :
    canonicalProduct 0 (fun w : ℂ ↦ w ^ 2 * (1 - w)) z = 1 - z := by
  rw [canonicalProduct_def, nonzeroZeroDivisor_sq_mul_one_sub, divisorCanonicalProduct_ite_eq,
    div_one, pow_one, Complex.weierstrassFactor_zero_left]

end Complex
