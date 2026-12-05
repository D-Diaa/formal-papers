/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PLaplaceSobolev

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Nash–Moser Iteration and Local Gradient Bounds for the Linearized `p`-Laplacian

This module completes, under standard Lean axioms, the quantitative Nash–Moser iteration engine on
complete boundaryless smooth Riemannian `n`-manifolds (`n ≥ 2`) with Ricci curvature bounded below
by `-(n - 1) κ g` (`κ ≥ 0`), starting from the local integral Sobolev inequality
`Manifold.plaplace_moser_integral_ineq` in `PaperLib.Geometry.Riemannian.PLaplaceSobolev`. For
any `C¹` function `w` on `B(o, R)` satisfying the differential `p`-Bochner inequality
`β f² - (n - 1) κ f - (C₁ / 2) ‖∇f‖ f^(1/2) ≤ f^(2 - α₀ - p/2) / (2α₀) * ℒ_w(f^α₀)` on
`{x ∈ B(o, R) | 0 < ‖∇w x‖²}` (`f = ‖∇w‖²`, `p > 1`, `α₀ > 3 / 2`, `β > 0`, `C₁ ≥ 0`), we prove:

1. **Initial `L^γ` gradient estimate on `B(o, 3R / 4)`**:
   Choosing a power radial cutoff `η = η₁ ^ q₀` and combining superlevel-set splitting with Hölder
   and Young absorption of the `β ∫ f ^ q₀ η²` energy term gives `Manifold.plaplace_moser_lp_bound`
   at the Sobolev-boosted exponent `γ = Manifold.moserInitExp n p α₀ β C₁ κ R`.
2. **Dyadic Moser iteration and `L^∞` gradient estimate on `B(o, R / 2)`**:
   Iterating across concentric balls `r_k = R / 2 + R / 4 ^ (k + 1)` with geometric exponents
   `β_k = (ν / (ν - 2)) ^ k * γ`, summing the geometric and arithmetico-geometric series,
   and passing to `k → ∞` yields the uniform interior gradient bound
   `Manifold.plaplace_moser_linfty_bound`, together with a concrete non-vacuity witness on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Manifold.plaplace_moser_lp_bound`: local `L^γ(B(o, 3R / 4))` gradient estimate with explicit
  constant `Manifold.moserLpConst`.
* `Manifold.plaplace_moser_linfty_bound`: local `L^∞(B(o, R / 2))` gradient estimate with explicit
  constant `Manifold.moserLinfConst`.
* `Manifold.plaplace_moser_euclideanSpace_fin2_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. Local Analytic, Geometric-Series, Measure, and Cutoff Helpers -/

section Helpers

private lemma hasDerivAt_posPartRpow {ε t s : ℝ} (ht : 1 < t) :
    HasDerivAt (fun y : ℝ ↦ (max (y - ε) 0) ^ t) (t * (max (s - ε) 0) ^ (t - 1)) s := by
  have ht0 : 0 < t := zero_lt_one.trans ht; have ht1 : 0 < t - 1 := sub_pos.mpr ht
  rcases lt_trichotomy s ε with hs | rfl | hs
  · rw [max_eq_right (by linarith : s - ε ≤ 0), Real.zero_rpow ht1.ne', mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Iio.mem_nhds hs] with y hy
      rw [max_eq_right (by linarith [show y < ε from hy] : y - ε ≤ 0), Real.zero_rpow ht0.ne'])
  · rw [sub_self, max_self, Real.zero_rpow ht1.ne', mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (t - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow ht1.ne'] using
        ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto).rpow_const (Or.inr ht1.le)
    filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
    simp only [add_sub_cancel_left, sub_self, max_self, Real.zero_rpow ht0.ne',
      sub_zero, smul_zero, Real.norm_eq_abs]
    have hmax_nn : 0 ≤ max h 0 := le_max_right _ _
    have hmax_le : max h 0 ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)
    rw [abs_of_nonneg (Real.rpow_nonneg hmax_nn _)]
    rcases eq_or_lt_of_le hmax_nn with hm0 | hm_pos
    · rw [← hm0, Real.zero_rpow ht0.ne']; positivity
    · have hmul : (max h 0) ^ t = (max h 0) * (max h 0) ^ (t - 1) := by
        conv_lhs => rw [show t = 1 + (t - 1) by ring]; rw [Real.rpow_add hm_pos, Real.rpow_one]
      calc (max h 0) ^ t = (max h 0) * (max h 0) ^ (t - 1) := hmul
        _ ≤ |h| * |h| ^ (t - 1) := mul_le_mul hmax_le (Real.rpow_le_rpow hmax_nn hmax_le ht1.le)
            (Real.rpow_nonneg hmax_nn _) (abs_nonneg h)
        _ ≤ |h| * c := mul_le_mul_of_nonneg_left hh.le (abs_nonneg h)
        _ = c * |h| := mul_comm _ _
  · have hsε : 0 < s - ε := sub_pos.mpr hs
    have hev : (fun y : ℝ ↦ (max (y - ε) 0) ^ t) =ᶠ[𝓝 s] fun y ↦ (y - ε) ^ t := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy; rw [max_eq_left (sub_pos.mpr hy).le]
    rw [max_eq_left hsε.le]
    have hd : HasDerivAt (fun y : ℝ ↦ (y - ε) ^ t) (t * (s - ε) ^ (t - 1)) s := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_rpow_const (p := t)
        (Or.inl hsε.ne')).comp s ((hasDerivAt_id' s).sub_const ε)
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_posPartRpow (ε : ℝ) {t : ℝ} (ht : 1 < t) :
    ContDiff ℝ 1 (fun y : ℝ ↦ (max (y - ε) 0) ^ t) := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun _ ↦ (hasDerivAt_posPartRpow ht).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ ↦ (max (y - ε) 0) ^ t) = fun s ↦ t * (max (s - ε) 0) ^ (t - 1) from
    funext fun _ ↦ (hasDerivAt_posPartRpow ht).deriv]
  exact continuous_const.mul
    (((continuous_id.sub continuous_const).max continuous_const).rpow_const
      fun _ ↦ Or.inr (sub_pos.mpr ht).le)

private lemma young_rpow_one_sub {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : a ^ θ * b ^ (1 - θ) ≤ a + b := by
  have hy := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_pos.mpr hθ1).le ha hb
    (add_sub_cancel θ 1)
  linarith [mul_le_of_le_one_left ha hθ1.le, mul_le_of_le_one_left hb (by linarith : 1 - θ ≤ 1)]

private lemma rpow_three_div_le_exp_three {x : ℝ} (hx : 1 ≤ x) :
    x ^ ((3 : ℝ) / x) ≤ Real.exp 3 := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [Real.rpow_def_of_pos hx_pos]; apply Real.exp_le_exp.mpr
  calc Real.log x * (3 / x) ≤ x * (3 / x) := mul_le_mul_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos hx_pos]) (by positivity)
    _ = 3 := by field_simp [hx_pos.ne']

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr1), geom_sum_mul_neg]; linarith [pow_nonneg hr0 k]

private lemma weighted_geom_sum_id (r : ℝ) (k : ℕ) :
    (1 - r) ^ 2 * ∑ j ∈ Finset.range k, (j : ℝ) * r ^ j =
      r - (k : ℝ) * r ^ k + ((k : ℝ) - 1) * r ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ]; ring

private lemma weighted_geom_sum_le_inv_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr hr1) 2), mul_comm, weighted_geom_sum_id r k]
  have hpow : 0 ≤ (k : ℝ) * r ^ k * (1 - r) + r ^ (k + 1) := add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr0 k)) (sub_pos.mpr hr1).le)
    (pow_nonneg hr0 (k + 1))
  linarith [show r - (k : ℝ) * r ^ k + ((k : ℝ) - 1) * r ^ (k + 1) =
    r - ((k : ℝ) * r ^ k * (1 - r) + r ^ (k + 1)) by rw [pow_succ]; ring]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_eq_zero_of_notMem_tsupport [IsManifold I 1 M] {f : M → ℝ} {x : M}
    (hx : x ∉ tsupport f) : mgradient I f x = 0 :=
  mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans
    mvfderiv_zero)

private lemma rpow_posPart_mgradient [IsManifold I 1 M] {η₁ : M → ℝ}
    (hη₁ : ContMDiff I 𝓘(ℝ) 1 η₁) (hη₁_nn : ∀ x, 0 ≤ η₁ x) {q : ℝ} (hq : 1 < q) :
    ContMDiff I 𝓘(ℝ) 1 (fun y ↦ η₁ y ^ q) ∧
      ∀ x, mgradient I (fun y ↦ η₁ y ^ q) x = (q * η₁ x ^ (q - 1)) • mgradient I η₁ x := by
  have heq : (fun y ↦ η₁ y ^ q) = fun y ↦ (max (η₁ y - 0) 0) ^ q := by
    ext y; simp [max_eq_left (hη₁_nn y)]
  refine ⟨by rw [heq]; exact (contDiff_posPartRpow 0 hq).contMDiff.comp hη₁, fun x ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (max (s - 0) 0) ^ q) (q * η₁ x ^ (q - 1)) (η₁ x) := by
    simpa [sub_zero, max_eq_left (hη₁_nn x)] using hasDerivAt_posPartRpow (ε := 0) (s := η₁ x) hq
  rw [heq]; exact mgradient_comp_hasDerivAt hd ((hη₁ x).mdifferentiableAt one_ne_zero)

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma continuousOn_norm_sq_mgradient {U : Set M} (hU : IsOpen U) {w : M → ℝ}
    (hw : ContMDiffOn I 𝓘(ℝ) 1 w U) : ContinuousOn (fun y ↦ ‖mgradient I w y‖ ^ 2) U := by
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x hx
  have hw_at : ContMDiffAt I 𝓘(ℝ) ((0 : ℕ∞ω) + 1) w x := by
    simpa only [zero_add] using hw.contMDiffAt (hU.mem_nhds hx)
  have hgw := contMDiffAt_mgradient (n := 0) hw_at
  have hsq : ContMDiffAt I 𝓘(ℝ) 0 (fun y ↦ ‖mgradient I w y‖ ^ 2) x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgw hgw
    simpa only [real_inner_self_eq_norm_sq] using h1
  exact hsq.continuousAt.continuousWithinAt

private lemma memLp_of_continuousOn_compact_support [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hμU : μ U < ⊤) {F : M → ℝ} (hF : ContinuousOn F U) (hF0 : ∀ x ∈ U \ K, F x = 0)
    (p : ℝ≥0∞) : MemLp F p (μ.restrict U) := by
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, |F x| ≤ C := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [hF0 x ⟨hx, notMem_empty x⟩]⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne (hF.norm.mono hKU)
      refine ⟨max ‖F x₀‖ 0, le_max_right _ _, fun x hx ↦ ?_⟩
      by_cases hxK : x ∈ K
      · exact (hx₀ hxK).trans (le_max_left _ _)
      · simp [hF0 x ⟨hx, hxK⟩]
  obtain ⟨C, _, hC⟩ := hbdd
  have : IsFiniteMeasure (μ.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hμU⟩
  exact memLp_of_bounded (a := -C) (b := C)
    (ae_restrict_of_forall_mem hU.measurableSet fun x hx ↦ abs_le.mp (hC x hx))
    (hF.aestronglyMeasurable hU.measurableSet) p

private lemma integrableOn_of_continuousOn_compact_support [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hμU : μ U < ⊤) {F : M → ℝ} (hF : ContinuousOn F U) (hF0 : ∀ x ∈ U \ K, F x = 0) :
    IntegrableOn F U μ := by
  have : IsFiniteMeasure (μ.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hμU⟩
  exact (memLp_of_continuousOn_compact_support hU hK hKU hμU hF hF0 1).integrable le_rfl

private lemma setIntegral_eq_of_subset_open [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {s t : Set M} (hs : IsOpen s) (ht : IsOpen t) (hst : s ⊆ t)
    {F : M → ℝ} (hF_int : IntegrableOn F t μ) (hF0 : ∀ x ∈ t \ s, F x = 0) :
    ∫ x in t, F x ∂μ = ∫ x in s, F x ∂μ := by
  have hdisj : Disjoint s (t \ s) := Set.disjoint_left.mpr fun _ hx hnx ↦ hnx.2 hx
  rw [← Set.union_sdiff_cancel hst, setIntegral_union hdisj
    (ht.measurableSet.diff hs.measurableSet) (hF_int.mono_set hst)
    (hF_int.mono_set Set.sdiff_subset), setIntegral_eq_zero_of_forall_eq_zero hF0, add_zero]

end Helpers

/-! ### 2. Local `L^γ` Gradient Bound on `B(o, 3R / 4)` -/

section LpGradientBound

private lemma moserLpConst_bound_helper {n : ℕ} {p α₀ β R t₀ q₀ : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hβ : 0 < β) (hR : 0 < R)
    (ht₀ : 2 ≤ t₀) (hq₀ : 2 < q₀) :
    let C₆ := 64 * moserSobolevC4 p * (α₀ + p / 2 + 1) ^ 2
    let S := 2 * (moserSobolevC5 n p α₀ + C₆)
    let C₇ := (S / moserSobolevC3 p α₀ + 1) * (S / β + 1)
    let thr := 2 * moserSobolevC5 n p α₀ * t₀ ^ 2 / (β * R ^ 2)
    (t₀ / moserSobolevC3 p α₀) * R ^ 2 *
        ((moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) +
          (C₆ * t₀ / R ^ 2) * (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1)) ≤
      C₇ ^ (q₀ - 1) * t₀ ^ 3 * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) := by
  intro C₆ S C₇ thr; have ht₀_pos : 0 < t₀ := by linarith
  have hC₃_pos := moserSobolevC3_pos hp hα₀; have hC₄_pos := moserSobolevC4_pos hp
  have hC₅_pos := moserSobolevC5_pos hn hp hα₀; have hC₆_pos : 0 < C₆ := by positivity
  have hq₀_sub : 0 < q₀ - 1 := by linarith
  set A₀ := S / moserSobolevC3 p α₀ + 1; set B₀ := S / β + 1
  have hA₀_ge1 : 1 ≤ A₀ := by
    dsimp only [A₀]; linarith [show 0 ≤ S / moserSobolevC3 p α₀ by positivity]
  have hB₀_ge1 : 1 ≤ B₀ := by dsimp only [B₀]; linarith [show 0 ≤ S / β by positivity]
  have hA₀_pow : A₀ ≤ A₀ ^ (q₀ - 1) := by
    conv_lhs => rw [← Real.rpow_one A₀]
    exact Real.rpow_le_rpow_of_exponent_le hA₀_ge1 (by linarith)
  have hthr_le : thr ≤ B₀ * (t₀ ^ 2 / R ^ 2) := by
    have h1 : 2 * moserSobolevC5 n p α₀ / β ≤ B₀ := by
      dsimp only [B₀, S]; have : 0 ≤ 2 * C₆ / β := by positivity
      linarith [show 2 * (moserSobolevC5 n p α₀ + C₆) / β =
        2 * moserSobolevC5 n p α₀ / β + 2 * C₆ / β by ring]
    exact (by dsimp only [thr]; ring : thr = _).trans_le
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hK_le : 2 * C₆ * t₀ / (β * R ^ 2) ≤ B₀ * (t₀ ^ 2 / R ^ 2) := by
    have h1 : 2 * C₆ / β ≤ B₀ := by
      dsimp only [B₀, S]; have : 0 ≤ 2 * moserSobolevC5 n p α₀ / β := by positivity
      linarith [show 2 * (moserSobolevC5 n p α₀ + C₆) / β =
        2 * moserSobolevC5 n p α₀ / β + 2 * C₆ / β by ring]
    exact (by ring : 2 * C₆ * t₀ / (β * R ^ 2) = (2 * C₆ / β) * (t₀ / R ^ 2)).trans_le
      (mul_le_mul h1 (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg R)) (by positivity)
        (zero_le_one.trans hB₀_ge1))
  have hthr_pow : thr ^ (q₀ - 1) ≤ B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) :=
    (Real.rpow_le_rpow (by positivity) hthr_le hq₀_sub.le).trans_eq
      (Real.mul_rpow (zero_le_one.trans hB₀_ge1) (by positivity))
  have hK_pow : (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1) ≤
      B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) :=
    (Real.rpow_le_rpow (by positivity) hK_le hq₀_sub.le).trans_eq
      (Real.mul_rpow (zero_le_one.trans hB₀_ge1) (by positivity))
  have hsum_coeff :
      (t₀ / moserSobolevC3 p α₀) * R ^ 2 * (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) +
        (t₀ / moserSobolevC3 p α₀) * R ^ 2 * (C₆ * t₀ / R ^ 2) ≤ A₀ * t₀ ^ 3 := by
    rw [show (t₀ / moserSobolevC3 p α₀) * R ^ 2 * (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) =
        (moserSobolevC5 n p α₀ / moserSobolevC3 p α₀) * t₀ ^ 3 by
          field_simp [hR.ne', hC₃_pos.ne'],
      show (t₀ / moserSobolevC3 p α₀) * R ^ 2 * (C₆ * t₀ / R ^ 2) =
        (C₆ / moserSobolevC3 p α₀) * t₀ ^ 2 by field_simp [hR.ne', hC₃_pos.ne']]
    have h2 : (C₆ / moserSobolevC3 p α₀) * t₀ ^ 2 ≤ (C₆ / moserSobolevC3 p α₀) * t₀ ^ 3 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : moserSobolevC5 n p α₀ / moserSobolevC3 p α₀ + C₆ / moserSobolevC3 p α₀ ≤ A₀ := by
      dsimp only [A₀, S]; have : 0 ≤ (moserSobolevC5 n p α₀ + C₆) / moserSobolevC3 p α₀ := by
        positivity
      linarith [show 2 * (moserSobolevC5 n p α₀ + C₆) / moserSobolevC3 p α₀ =
        2 * (moserSobolevC5 n p α₀ / moserSobolevC3 p α₀ + C₆ / moserSobolevC3 p α₀) by ring]
    linarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ t₀ ^ 3)]
  have hC₇_eq : C₇ ^ (q₀ - 1) = A₀ ^ (q₀ - 1) * B₀ ^ (q₀ - 1) :=
    Real.mul_rpow (zero_le_one.trans hA₀_ge1) (zero_le_one.trans hB₀_ge1)
  calc (t₀ / moserSobolevC3 p α₀) * R ^ 2 * ((moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
        thr ^ (q₀ - 1) + (C₆ * t₀ / R ^ 2) * (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1))
      ≤ ((t₀ / moserSobolevC3 p α₀) * R ^ 2 * (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) +
          (t₀ / moserSobolevC3 p α₀) * R ^ 2 * (C₆ * t₀ / R ^ 2)) *
          (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) := by
        have h1 : (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) +
            (C₆ * t₀ / R ^ 2) * (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1) ≤
            ((moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) + (C₆ * t₀ / R ^ 2)) *
              (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) := by
          linarith [mul_le_mul_of_nonneg_left hthr_pow
            (by positivity : 0 ≤ moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2),
            mul_le_mul_of_nonneg_left hK_pow (by positivity : 0 ≤ C₆ * t₀ / R ^ 2)]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    _ ≤ (A₀ * t₀ ^ 3) * (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) :=
          mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
    _ ≤ (A₀ ^ (q₀ - 1) * t₀ ^ 3) * (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) := by gcongr
    _ = C₇ ^ (q₀ - 1) * t₀ ^ 3 * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) := by rw [hC₇_eq]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOnePLaplaceMoserLp : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemPLaplaceMoserLp :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **Unified local `L^γ(B(o, 3R / 4))` gradient estimate** at the Sobolev-boosted initial Moser
exponent `γ = moserInitExp n p α₀ β C₁ κ R`. -/
theorem plaplace_moser_lp_bound
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 → ContMDiffAt I 𝓘(ℝ) 3 w x ∧
      β * (‖mgradient I w x‖ ^ 2) ^ 2 -
        ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
        (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
          (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
          linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x) :
    let n := Module.finrank ℝ E; let μ := riemannianVolume I M; let V := μ.real (ball o R)
    let t₀ := moserT0 n p β C₁ κ R; let γ := moserInitExp n p α₀ β C₁ κ R
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    (∫ x in ball o (3 * R / 4), f x ^ γ ∂μ) ^ (1 / γ) ≤
      moserLpConst n p α₀ β * V ^ (1 / γ) * (t₀ ^ 2 / R ^ 2) := by
  intro n μ V t₀ γ f; have : ProperSpace M := properSpace_of_completeSpace I
  set ν : ℝ := (saloffCosteDim n : ℝ)
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have ht₀_ge2 : 2 ≤ t₀ := two_le_moserT0 hR.le; have ht₀_pos : 0 < t₀ := by linarith
  set q₀ := α₀ + p / 2 + t₀; have hq₀_gt2 : 2 < q₀ := by dsimp only [q₀]; linarith
  have hq₀_gt1 : 1 < q₀ := by linarith
  have hq₀_sub : 0 < q₀ - 1 := by linarith
  have hγ_pos : 0 < γ := moserInitExp_pos hn hp hα₀ hR.le
  have hC₃_pos := moserSobolevC3_pos hp hα₀; have hC₄_pos := moserSobolevC4_pos hp
  have hC₅_pos := moserSobolevC5_pos hn hp hα₀
  set C₆ := 64 * moserSobolevC4 p * (α₀ + p / 2 + 1) ^ 2; have hC₆_pos : 0 < C₆ := by positivity
  set C₇ := (2 * (moserSobolevC5 n p α₀ + C₆) / moserSobolevC3 p α₀ + 1) *
    (2 * (moserSobolevC5 n p α₀ + C₆) / β + 1)
  have hC₇_pos : 0 < C₇ := by positivity
  have hf_cont := continuousOn_norm_sq_mgradient isOpen_ball hw₁
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  have hV_pos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos μ o hR).ne' hμ_ball_lt.ne
  obtain ⟨η₁, hη₁_smooth, _, hη₁_01, hη₁_one, hη₁_supp, hη₁_grad⟩ :=
    exists_smooth_radial_bump_ball (I := I) o (r₁ := 3 * R / 4) (r₂ := R) (by linarith)
  set η : M → ℝ := fun y ↦ η₁ y ^ q₀
  obtain ⟨hη_cd, hmgrad_η⟩ := rpow_posPart_mgradient (hη₁_smooth.of_le (by simp))
    (fun y ↦ (hη₁_01 y).1) hq₀_gt1
  have hη_nn : ∀ y, 0 ≤ η y := fun y ↦ Real.rpow_nonneg (hη₁_01 y).1 q₀
  have hη_le1 : ∀ y, η y ≤ 1 := fun y ↦ Real.rpow_le_one (hη₁_01 y).1 (hη₁_01 y).2 (by linarith)
  have hη_one : ∀ y ∈ ball o (3 * R / 4), η y = 1 := fun y hy ↦ by
    simp [η, hη₁_one y (ball_subset_closedBall hy)]
  have hη_supp : tsupport η ⊆ ball o R := (closure_minimal (fun y hy ↦ subset_tsupport η₁
    (Function.mem_support.mpr fun h0 ↦ Function.mem_support.mp hy
      (by simp [η, h0, Real.zero_rpow (by linarith : q₀ ≠ 0)])))
    (isClosed_tsupport (f := η₁))).trans hη₁_supp
  have hKη_compact := (isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport (f := η))
    (hη_supp.trans ball_subset_closedBall)
  have h32 := plaplace_moser_integral_ineq hn hp hα₀ hβ hC₁ hκ hR hRic o hw₁ hpt hη_cd hη_nn
    hη_supp (le_rfl : t₀ ≤ t₀); dsimp only at h32
  set thr := 2 * moserSobolevC5 n p α₀ * t₀ ^ 2 / (β * R ^ 2)
  have hthr_pos : 0 < thr := by positivity
  set Ω₁ : Set M := {x ∈ ball o R | thr < f x}; set Ω₂ : Set M := ball o R \ Ω₁
  have hΩ₁_open : IsOpen Ω₁ := hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hΩ₁_sub : Ω₁ ⊆ ball o R := fun _ hx ↦ hx.1
  have hΩ₂_sub : Ω₂ ⊆ ball o R := Set.sdiff_subset
  have hvanish_η : ∀ x ∉ tsupport η, η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hFq₀_int : IntegrableOn (fun x ↦ f x ^ q₀ * η x ^ 2) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        (hη_cd.continuous.continuousOn.pow 2)) fun x hx ↦ by simp [hvanish_η x hx.2]
  have hFq₀1_int : IntegrableOn (fun x ↦ f x ^ (q₀ - 1) * η x ^ 2) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        (hη_cd.continuous.continuousOn.pow 2)) fun x hx ↦ by simp [hvanish_η x hx.2]
  have hrhs1_split : (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
        ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ 2 ∂μ ≤
      (β / 2) * ∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ +
        (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) * V := by
    have hadd : ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ 2 ∂μ =
        ∫ x in Ω₁, f x ^ (q₀ - 1) * η x ^ 2 ∂μ + ∫ x in Ω₂, f x ^ (q₀ - 1) * η x ^ 2 ∂μ := by
      conv_lhs => rw [(Set.union_sdiff_cancel hΩ₁_sub).symm]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hnx ↦ hnx.2 hx)
        (isOpen_ball.measurableSet.diff hΩ₁_open.measurableSet) (hFq₀1_int.mono_set hΩ₁_sub)
        (hFq₀1_int.mono_set hΩ₂_sub)
    have hΩ₁_le : (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
          ∫ x in Ω₁, f x ^ (q₀ - 1) * η x ^ 2 ∂μ ≤
        (β / 2) * ∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ := by
      rw [← integral_const_mul]
      have h1 := setIntegral_mono_on ((hFq₀1_int.mono_set hΩ₁_sub).const_mul _)
        ((hFq₀_int.mono_set hΩ₁_sub).const_mul (β / 2)) hΩ₁_open.measurableSet fun x hx ↦ by
          have hfx_pos : 0 < f x := hthr_pos.trans hx.2
          have hcoeff : moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2 ≤ (β / 2) * f x := by
            have : thr * β < f x * β := mul_lt_mul_of_pos_right hx.2 hβ
            linarith [show thr * β = 2 * (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) by
              dsimp only [thr]; field_simp [hβ.ne', hR.ne']]
          have hfq : f x ^ (q₀ - 1) * f x = f x ^ q₀ := by
            rw [← Real.rpow_add_one hfx_pos.ne']; congr 1; ring
          exact (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (Real.rpow_nonneg hfx_pos.le _)
            (sq_nonneg _))).trans_eq (by linear_combination (β / 2 * η x ^ 2) * hfq)
      have h2 := setIntegral_mono_set (hFq₀_int.const_mul (β / 2)) (ae_of_all _ fun x ↦
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
        (Eventually.of_forall hΩ₁_sub)
      simp only [integral_const_mul] at h1 h2; rw [integral_const_mul]; exact h1.trans h2
    have hΩ₂_le : ∫ x in Ω₂, f x ^ (q₀ - 1) * η x ^ 2 ∂μ ≤ thr ^ (q₀ - 1) * V := by
      have hC_int : IntegrableOn (fun _ : M ↦ thr ^ (q₀ - 1)) Ω₂ μ :=
        integrableOn_const (hs := ((measure_mono hΩ₂_sub).trans_lt hμ_ball_lt).ne)
      have h1 := setIntegral_mono_on (hFq₀1_int.mono_set hΩ₂_sub) hC_int
        (isOpen_ball.measurableSet.diff hΩ₁_open.measurableSet) fun x hx ↦ by
          have hfx_le : f x ≤ thr := not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩
          have h2 : η x ^ 2 ≤ 1 := by linarith [pow_le_pow_left₀ (hη_nn x) (hη_le1 x) 2]
          exact (mul_le_mul (Real.rpow_le_rpow (sq_nonneg _) hfx_le hq₀_sub.le) h2 (sq_nonneg _)
            (Real.rpow_nonneg hthr_pos.le _)).trans_eq (mul_one _)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (measureReal_mono hΩ₂_sub hμ_ball_lt.ne) (Real.rpow_nonneg hthr_pos.le (q₀ - 1)))
    rw [hadd, mul_add]
    refine add_le_add hΩ₁_le ?_
    linarith [mul_le_mul_of_nonneg_left hΩ₂_le
      (by positivity : 0 ≤ moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2)]
  have hgrad_η_pt : ∀ x, ‖mgradient I η x‖ ^ 2 ≤
      (64 * q₀ ^ 2 / R ^ 2) * η x ^ (2 * (q₀ - 1) / q₀) := fun x ↦ by
    have hgrad1 : ‖mgradient I η₁ x‖ ≤ 8 / R := by
      have h := hη₁_grad x; rwa [show R - 3 * R / 4 = R / 4 by ring,
        show (2 : ℝ) / (R / 4) = 8 / R by ring] at h
    have hnorm : ‖mgradient I η x‖ ≤ (8 * q₀ / R) * η₁ x ^ (q₀ - 1) := by
      rw [hmgrad_η x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (hη₁_01 x).1 _))]
      exact (mul_le_mul_of_nonneg_left hgrad1 (mul_nonneg (by positivity)
        (Real.rpow_nonneg (hη₁_01 x).1 _))).trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hpow : (η₁ x ^ (q₀ - 1)) ^ 2 = η x ^ (2 * (q₀ - 1) / q₀) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hη₁_01 x).1]; dsimp only [η]
      rw [← Real.rpow_mul (hη₁_01 x).1]; congr 1; push_cast; field_simp [hq₀_gt1.ne']
    rw [mul_pow, hpow] at hsq; exact hsq.trans_eq (by ring)
  have hgrad_η_coeff : (moserSobolevC4 p / t₀) * (64 * q₀ ^ 2 / R ^ 2) ≤ C₆ * t₀ / R ^ 2 := by
    have hq₀_sq : q₀ ^ 2 ≤ ((α₀ + p / 2 + 1) * t₀) ^ 2 :=
      sq_le_sq' (by dsimp only [q₀]; nlinarith) (by dsimp only [q₀]; nlinarith)
    exact (by gcongr : (moserSobolevC4 p / t₀) * (64 * q₀ ^ 2 / R ^ 2) ≤
      (moserSobolevC4 p / t₀) * (64 * ((α₀ + p / 2 + 1) * t₀) ^ 2 / R ^ 2)).trans_eq
      (by dsimp only [C₆]; field_simp [ht₀_pos.ne', hR.ne'])
  have hvanish_gη : ∀ x ∉ tsupport η, mgradient I η x = 0 := fun x hx ↦
    mgradient_eq_zero_of_notMem_tsupport hx
  have hFgrad_int : IntegrableOn (fun x ↦ f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        ((continuous_norm_mgradient hη_cd).continuousOn.pow 2)) fun x hx ↦ by
          simp [hvanish_gη x hx.2]
  have hFholder_int : IntegrableOn (fun x ↦ f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀))
      (ball o R) μ := integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact
    hη_supp hμ_ball_lt ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      (hη_cd.continuous.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity))) fun x hx ↦ by
        rw [hvanish_η x hx.2, Real.zero_rpow (by positivity), mul_zero]
  have hholder : ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ ≤
      (∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ) ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by
    set pH := q₀ / (q₀ - 1)
    have hconj : 1 / pH + 1 / q₀ = 1 := by
      rw [show 1 / pH = (q₀ - 1) / q₀ by dsimp only [pH]; rw [one_div_div], ← add_div,
        sub_add_cancel, div_self (by linarith)]
    have hpq : pH.HolderConjugate q₀ :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_div hq₀_sub).mpr (by linarith),
        by simpa only [one_div] using hconj⟩
    have hF₁ : MemLp (fun x ↦ f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀))
        (ENNReal.ofReal pH) (μ.restrict (ball o R)) :=
      memLp_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
        ((hf_cont.rpow_const fun _ _ ↦ Or.inr hq₀_sub.le).mul
          (hη_cd.continuous.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity)))
        (fun x hx ↦ by
          change f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) = 0
          rw [hvanish_η x hx.2, Real.zero_rpow (by positivity), mul_zero])
        (ENNReal.ofReal pH)
    have : IsFiniteMeasure (μ.restrict (ball o R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hμ_ball_lt⟩
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun x ↦
      mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (hη_nn x) _))
      (ae_of_all _ fun _ ↦ zero_le_one) hF₁ (memLp_const (1 : ℝ))
    have hpow_eq : ∀ x, ((‖mgradient I w x‖ ^ 2) ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀)) ^ pH =
        (‖mgradient I w x‖ ^ 2) ^ q₀ * η x ^ 2 := fun x ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (hη_nn x) _),
        ← Real.rpow_mul (sq_nonneg _), ← Real.rpow_mul (hη_nn x), ← Real.rpow_natCast (η x) 2]
      congr 2
      · dsimp only [pH]; exact mul_div_cancel₀ _ hq₀_sub.ne'
      · push_cast; dsimp only [pH]; rw [div_mul_div_comm, mul_comm (2 * (q₀ - 1)) q₀,
          mul_div_mul_left _ _ (by linarith)]; exact mul_div_cancel_right₀ 2 hq₀_sub.ne'
    have hV_eq : ∫ _ in ball o R, (1 : ℝ) ^ q₀ ∂μ = V := by simp [Real.one_rpow, smul_eq_mul, V]
    have h1pH : 1 / pH = (q₀ - 1) / q₀ := by dsimp only [pH]; rw [one_div_div]
    dsimp only [f]; simpa only [mul_one, hpow_eq, hV_eq, h1pH] using hhold
  have hrhs2_bound : (moserSobolevC4 p / t₀) *
        ∫ x in ball o R, f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2 ∂μ ≤
      (β / 2) * ∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ +
        (C₆ * t₀ / R ^ 2) * (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1) * V := by
    have hmono : ∫ x in ball o R, f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2 ∂μ ≤
        (64 * q₀ ^ 2 / R ^ 2) *
          ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ := by
      have h1 := setIntegral_mono_on hFgrad_int
        (hFholder_int.const_mul (64 * q₀ ^ 2 / R ^ 2))
        isOpen_ball.measurableSet fun x _ ↦
          (mul_le_mul_of_nonneg_left (hgrad_η_pt x)
            (Real.rpow_nonneg (sq_nonneg _) _)).trans_eq (by ring)
      rwa [integral_const_mul] at h1
    have hstep1 : (moserSobolevC4 p / t₀) *
          ∫ x in ball o R, f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2 ∂μ ≤
        (C₆ * t₀ / R ^ 2) * (∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ) ^ ((q₀ - 1) / q₀) *
          V ^ (1 / q₀) := by
      have hInt_nn : 0 ≤ ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ :=
        setIntegral_nonneg isOpen_ball.measurableSet fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (hη_nn x) _)
      calc (moserSobolevC4 p / t₀) * ∫ x in ball o R, f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2 ∂μ
          ≤ ((moserSobolevC4 p / t₀) * (64 * q₀ ^ 2 / R ^ 2)) *
              ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ :=
            (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by ring)
        _ ≤ (C₆ * t₀ / R ^ 2) *
              ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ :=
            mul_le_mul_of_nonneg_right hgrad_η_coeff hInt_nn
        _ ≤ _ := (mul_le_mul_of_nonneg_left hholder (by positivity)).trans_eq (by ring)
    set A := ∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ; set K := 2 * C₆ * t₀ / (β * R ^ 2)
    have hA_nn : 0 ≤ A := setIntegral_nonneg isOpen_ball.measurableSet fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (sq_nonneg _)
    have hK_pos : 0 < K := by positivity
    have hy := young_rpow_one_sub (θ := (q₀ - 1) / q₀)
      (mul_nonneg (by positivity : 0 ≤ β / 2) hA_nn)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hK_pos.le q₀) (by positivity : 0 ≤ β / 2))
        hV_pos.le) (div_pos hq₀_sub (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
    rw [show 1 - (q₀ - 1) / q₀ = 1 / q₀ by field_simp [hq₀_gt1.ne']; ring] at hy
    have hβ_pow : (β / 2) ^ ((q₀ - 1) / q₀) * (β / 2) ^ (1 / q₀) = β / 2 := by
      rw [← Real.rpow_add (by positivity : 0 < β / 2),
        show (q₀ - 1) / q₀ + 1 / q₀ = 1 by field_simp [hq₀_gt1.ne']; ring, Real.rpow_one]
    have hprod_id : ((β / 2) * A) ^ ((q₀ - 1) / q₀) * ((K ^ q₀ * (β / 2)) * V) ^ (1 / q₀) =
        (C₆ * t₀ / R ^ 2) * A ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by
      rw [Real.mul_rpow (by positivity) hA_nn, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg
        hK_pos.le _) (by positivity)) hV_pos.le, Real.mul_rpow (Real.rpow_nonneg hK_pos.le _)
        (by positivity), ← Real.rpow_mul hK_pos.le, show q₀ * (1 / q₀) = 1 by
        field_simp [hq₀_gt1.ne'], Real.rpow_one]
      calc (β / 2) ^ ((q₀ - 1) / q₀) * A ^ ((q₀ - 1) / q₀) *
              (K * (β / 2) ^ (1 / q₀) * V ^ (1 / q₀))
          = ((β / 2) ^ ((q₀ - 1) / q₀) * (β / 2) ^ (1 / q₀)) * K * A ^ ((q₀ - 1) / q₀) *
              V ^ (1 / q₀) := by ring
        _ = (C₆ * t₀ / R ^ 2) * A ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by
            rw [hβ_pow]; dsimp only [K]; field_simp [hβ.ne', hR.ne']
    have hrhs_id : (β / 2) * A + K ^ q₀ * (β / 2) * V =
        (β / 2) * A + (C₆ * t₀ / R ^ 2) * K ^ (q₀ - 1) * V := by
      have hKq : K ^ q₀ = K * K ^ (q₀ - 1) := by
        conv_lhs => rw [show q₀ = 1 + (q₀ - 1) by ring]; rw [Real.rpow_add hK_pos, Real.rpow_one]
      rw [hKq]; have hβK : (β / 2) * K = C₆ * t₀ / R ^ 2 := by
        dsimp only [K]; field_simp [hβ.ne', hR.ne']
      linear_combination (K ^ (q₀ - 1) * V) * hβK
    rw [hprod_id, hrhs_id] at hy; exact hstep1.trans hy
  have hsob_bound : (moserSobolevC3 p α₀ / t₀) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
        (∫ x in ball o R, (f x ^ ((α₀ + t₀ - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)) ∂μ) ^
          ((ν - 2) / ν) ≤
      (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) * V +
        (C₆ * t₀ / R ^ 2) * (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1) * V := by
    change β * ∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ + _ ≤
      (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) * ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ 2 ∂μ +
        (moserSobolevC4 p / t₀) *
          ∫ x in ball o R, f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2 ∂μ at h32
    linarith
  have hsob_scaled := mul_le_mul_of_nonneg_left hsob_bound
    (by positivity : 0 ≤ (t₀ / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2)
  have hlhs_cancel : (t₀ / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
      ((moserSobolevC3 p α₀ / t₀) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ)) = 1 := by
    have hV : V ^ (-(2 / ν)) * V ^ (2 / ν) = 1 := by
      rw [← Real.rpow_add hV_pos, neg_add_cancel, Real.rpow_zero]
    have hR2 : R ^ (2 : ℕ) * R ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; norm_num
    have hexp : Real.exp t₀ * Real.exp (-t₀) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (t₀ / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
          ((moserSobolevC3 p α₀ / t₀) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ))
        = ((t₀ / moserSobolevC3 p α₀) * (moserSobolevC3 p α₀ / t₀)) *
            (Real.exp t₀ * Real.exp (-t₀)) * (V ^ (-(2 / ν)) * V ^ (2 / ν)) *
            (R ^ 2 * R ^ (-2 : ℝ)) := by ring
      _ = 1 := by rw [div_mul_div_cancel₀ hC₃_pos.ne', div_self ht₀_pos.ne', hexp, hV, hR2]; ring
  rw [← mul_assoc, hlhs_cancel, one_mul] at hsob_scaled
  have hC₇_bound := moserLpConst_bound_helper hn hp hα₀ hβ hR ht₀_ge2 hq₀_gt2
  dsimp only at hC₇_bound
  have hV_pow : V ^ (-(2 / ν)) * V = V ^ ((ν - 2) / ν) := by
    conv_rhs => rw [show (ν - 2) / ν = -(2 / ν) + 1 by field_simp [hν_pos.ne']; ring]
    rw [Real.rpow_add hV_pos, Real.rpow_one]
  have hsob_rhs : (t₀ / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
        ((moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) * V +
          (C₆ * t₀ / R ^ 2) * (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1) * V) ≤
      C₇ ^ (q₀ - 1) * Real.exp t₀ * t₀ ^ 3 * V ^ ((ν - 2) / ν) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hC₇_bound
      (mul_nonneg (Real.exp_pos t₀).le (Real.rpow_nonneg hV_pos.le ((ν - 2) / ν)))
    calc (t₀ / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
          ((moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) * V +
            (C₆ * t₀ / R ^ 2) * (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1) * V)
        = Real.exp t₀ * (V ^ (-(2 / ν)) * V) * ((t₀ / moserSobolevC3 p α₀) * R ^ 2 *
            ((moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) +
              (C₆ * t₀ / R ^ 2) * (2 * C₆ * t₀ / (β * R ^ 2)) ^ (q₀ - 1))) := by ring
      _ ≤ _ := by rw [hV_pow]; exact hmul.trans_eq (by ring)
  have hsob_int_ge : ∫ x in ball o (3 * R / 4), f x ^ γ ∂μ ≤
      ∫ x in ball o R, (f x ^ ((α₀ + t₀ - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)) ∂μ := by
    have hγ_eq : ∀ x, f x ^ γ = (f x ^ ((α₀ + t₀ - 1) / 2 + p / 4) * 1) ^ (2 * ν / (ν - 2)) :=
      fun x ↦ by
        rw [mul_one, ← Real.rpow_mul (sq_nonneg _)]; congr 1; dsimp only [γ]
        rw [moserInitExp_def]; dsimp only [ν, t₀]; ring
    have hpt_eq : Set.EqOn (fun x ↦ f x ^ γ)
        (fun x ↦ (f x ^ ((α₀ + t₀ - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)))
        (ball o (3 * R / 4)) := fun x hx ↦ by dsimp only; rw [hη_one x hx, hγ_eq]
    rw [setIntegral_congr_fun isOpen_ball.measurableSet hpt_eq]
    refine setIntegral_mono_set (integrableOn_of_continuousOn_compact_support isOpen_ball
      hKη_compact hη_supp hμ_ball_lt (((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        hη_cd.continuous.continuousOn).rpow_const fun _ _ ↦ Or.inr (div_nonneg (by positivity)
        hν2_pos.le)) fun x hx ↦ by rw [hvanish_η x hx.2, mul_zero,
          Real.zero_rpow (div_pos (by positivity) hν2_pos).ne'])
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (hη_nn x)) _) (Eventually.of_forall (ball_subset_ball (by linarith)))
  have hsob_pow_ge := (Real.rpow_le_rpow (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
    Real.rpow_nonneg (sq_nonneg _) _) hsob_int_ge (div_nonneg hν2_pos.le hν_pos.le)).trans
    (hsob_scaled.trans hsob_rhs)
  have hγ_exp : (ν - 2) / ν * (q₀ - 1)⁻¹ = 1 / γ := by
    dsimp only [γ, q₀]; rw [moserInitExp_def]; dsimp only [ν, t₀]
    field_simp [hν_pos.ne', hν2_pos.ne']
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (setIntegral_nonneg isOpen_ball.measurableSet
    fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _) _) hsob_pow_ge (inv_pos.mpr hq₀_sub).le
  rw [← Real.rpow_mul (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
    Real.rpow_nonneg (sq_nonneg _) _), hγ_exp] at hroot
  have hexp_split : (C₇ ^ (q₀ - 1) * Real.exp t₀ * t₀ ^ 3 * V ^ ((ν - 2) / ν) *
        (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) ^ (q₀ - 1)⁻¹ =
      C₇ * Real.exp (t₀ / (q₀ - 1)) * t₀ ^ (3 / (q₀ - 1)) * V ^ (1 / γ) * (t₀ ^ 2 / R ^ 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hC₇_pos.le, ← Real.rpow_mul (by positivity : 0 ≤ t₀ ^ 2 / R ^ 2),
      ← Real.rpow_mul hV_pos.le, mul_inv_cancel₀ hq₀_sub.ne', Real.rpow_one, Real.rpow_one,
      show Real.exp t₀ ^ (q₀ - 1)⁻¹ = Real.exp (t₀ / (q₀ - 1)) by
        rw [← Real.exp_mul, div_eq_mul_inv],
      show (t₀ ^ (3 : ℕ)) ^ (q₀ - 1)⁻¹ = t₀ ^ (3 / (q₀ - 1)) by
        rw [← Real.rpow_natCast t₀ 3, ← Real.rpow_mul ht₀_pos.le, Nat.cast_ofNat, div_eq_mul_inv],
      hγ_exp]
  rw [hexp_split] at hroot
  have hexp_le : Real.exp (t₀ / (q₀ - 1)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one hq₀_sub).mpr (by dsimp only [q₀]; linarith))
  have ht₀_exp : t₀ ^ (3 / (q₀ - 1)) ≤ Real.exp 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (div_le_div_of_nonneg_left (by norm_num)
      ht₀_pos (by dsimp only [q₀]; linarith))).trans (rpow_three_div_le_exp_three (by linarith))
  have hconst_le : C₇ * Real.exp (t₀ / (q₀ - 1)) * t₀ ^ (3 / (q₀ - 1)) ≤
      moserLpConst n p α₀ β := by
    rw [moserLpConst_def]
    calc C₇ * Real.exp (t₀ / (q₀ - 1)) * t₀ ^ (3 / (q₀ - 1))
        ≤ C₇ * Real.exp 1 * Real.exp 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC₇_pos.le) ht₀_exp
            (Real.rpow_nonneg ht₀_pos.le _) (mul_nonneg hC₇_pos.le (Real.exp_pos 1).le)
      _ = C₇ * Real.exp 4 := by rw [mul_assoc, ← Real.exp_add]; norm_num
  exact hroot.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hV_pos.le _)) (by positivity))

end LpGradientBound

/-! ### 3. Moser Iteration and `L^∞` Gradient Estimate on `B(o, R / 2)` -/

section MoserIteration

private lemma moserC9_bound_helper {n k : ℕ} {p α₀ t₀ R tk : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hR : 0 < R) (ht₀_ge2 : 2 ≤ t₀)
    (htk_pos : 0 < tk) (htk_bound : tk ≤ 3 * (α₀ + p / 2 + 1) * t₀ * (4 : ℝ) ^ (2 * k)) :
    let C₉ := max 1 ((3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) +
      256 * moserSobolevC4 p) / moserSobolevC3 p α₀)
    (tk / moserSobolevC3 p α₀) * R ^ 2 * (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) +
        (tk / moserSobolevC3 p α₀) * R ^ 2 *
          ((moserSobolevC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) ≤
      C₉ * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by
  intro C₉; have hC₃_pos := moserSobolevC3_pos hp hα₀; have hC₄_pos := moserSobolevC4_pos hp
  have hC₅_pos := moserSobolevC5_pos hn hp hα₀; have ht₀_pos : 0 < t₀ := by linarith
  rw [show (tk / moserSobolevC3 p α₀) * R ^ 2 * (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) =
      (moserSobolevC5 n p α₀ / moserSobolevC3 p α₀) * t₀ ^ 2 * tk by
        field_simp [hR.ne', hC₃_pos.ne'],
    show (tk / moserSobolevC3 p α₀) * R ^ 2 *
      ((moserSobolevC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) =
      (256 * moserSobolevC4 p / moserSobolevC3 p α₀) * (4 : ℝ) ^ (2 * k) by
        field_simp [hR.ne', hC₃_pos.ne', htk_pos.ne']]
  have h1 : (moserSobolevC5 n p α₀ / moserSobolevC3 p α₀) * t₀ ^ 2 * tk ≤
      (3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) / moserSobolevC3 p α₀) *
        t₀ ^ 3 * (4 : ℝ) ^ (2 * k) :=
    (mul_le_mul_of_nonneg_left htk_bound (by positivity)).trans_eq (by ring)
  have ht3 : (1 : ℝ) ≤ t₀ ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (256 * moserSobolevC4 p / moserSobolevC3 p α₀) * (4 : ℝ) ^ (2 * k) ≤
      (256 * moserSobolevC4 p / moserSobolevC3 p α₀) * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by
    calc (256 * moserSobolevC4 p / moserSobolevC3 p α₀) * (4 : ℝ) ^ (2 * k)
        = (256 * moserSobolevC4 p / moserSobolevC3 p α₀) * 1 * (4 : ℝ) ^ (2 * k) := by ring
      _ ≤ _ := by gcongr
  have h3 : (3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) + 256 * moserSobolevC4 p) /
      moserSobolevC3 p α₀ ≤ C₉ := le_max_right _ _
  have h4 := (add_le_add h1 h2).trans_eq (by ring :
    (3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) / moserSobolevC3 p α₀) * t₀ ^ 3 *
        (4 : ℝ) ^ (2 * k) +
      (256 * moserSobolevC4 p / moserSobolevC3 p α₀) * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) =
    ((3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) + 256 * moserSobolevC4 p) /
      moserSobolevC3 p α₀) * t₀ ^ 3 * (4 : ℝ) ^ (2 * k))
  exact h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (pow_nonneg ht₀_pos.le 3)) (by positivity))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOnePLaplaceMoserIter : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemPLaplaceMoserIter :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

private lemma plaplace_moser_step
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 < α₀)
    (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 → ContMDiffAt I 𝓘(ℝ) 3 w x ∧
      β * (‖mgradient I w x‖ ^ 2) ^ 2 -
        ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
        (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
          (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
          linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x)
    (k : ℕ) :
    let n := Module.finrank ℝ E; let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := riemannianVolume I M; let V := μ.real (ball o R)
    let t₀ := moserT0 n p β C₁ κ R; let γ := moserInitExp n p α₀ β C₁ κ R
    let s : ℝ := ν / (ν - 2); let r : ℕ → ℝ := fun j ↦ R / 2 + R / (4 : ℝ) ^ (j + 1)
    let β_exp : ℕ → ℝ := fun j ↦ s ^ j * γ
    let C₉ : ℝ := max 1 ((3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) +
      256 * moserSobolevC4 p) / moserSobolevC3 p α₀)
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    (∫ x in ball o (r (k + 1)), f x ^ β_exp (k + 1) ∂μ) ^ (1 / β_exp (k + 1)) ≤
      (C₉ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) ^ (1 / β_exp k) *
        (4 : ℝ) ^ ((2 * (k : ℝ)) / β_exp k) *
        (∫ x in ball o (r k), f x ^ β_exp k ∂μ) ^ (1 / β_exp k) := by
  intro n ν μ V t₀ γ s r β_exp C₉ f; have : ProperSpace M := properSpace_of_completeSpace I
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have ht₀_ge2 : 2 ≤ t₀ := two_le_moserT0 hR.le; have ht₀_pos : 0 < t₀ := by linarith
  have hγ_pos : 0 < γ := moserInitExp_pos hn hp hα₀ hR.le
  have hC₃_pos := moserSobolevC3_pos hp hα₀; have hC₄_pos := moserSobolevC4_pos hp
  have hC₅_pos := moserSobolevC5_pos hn hp hα₀
  have hs_gt1 : 1 < s := (one_lt_div hν2_pos).mpr (by linarith)
  have hs_le3 : s ≤ 3 := (div_le_iff₀ hν2_pos).mpr (by linarith)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have hr_lt_R : ∀ j, r j < R := fun j ↦ by
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
    dsimp only [r]; linarith [div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 4) h4]
  have hr_mono : r (k + 1) < r k := by
    dsimp only [r]
    have h4 : (4 : ℝ) ^ (k + 1) < (4 : ℝ) ^ (k + 2) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
    linarith [div_lt_div_of_pos_left hR (pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)) h4]
  have hβ_exp_pos : ∀ j, 0 < β_exp j := fun j ↦ mul_pos (pow_pos hs_pos j) hγ_pos
  have hγ_gt_t₀ : α₀ + p / 2 + t₀ - 1 < γ := by
    dsimp only [γ]; rw [moserInitExp_def]; exact lt_mul_of_one_lt_left (by linarith) hs_gt1
  have hβ_exp_ge_γ : γ ≤ β_exp k := le_mul_of_one_le_left hγ_pos.le (one_le_pow₀ hs_gt1.le)
  have hf_cont := continuousOn_norm_sq_mgradient isOpen_ball hw₁
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  have hV_pos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos μ o hR).ne' hμ_ball_lt.ne
  set tk : ℝ := β_exp k - (α₀ + p / 2 - 1)
  have htk_ge : t₀ ≤ tk := by dsimp only [tk]; linarith
  have htk_pos : 0 < tk := lt_of_lt_of_le ht₀_pos htk_ge
  obtain ⟨ηk, hηk_smooth, _, hηk_01, hηk_one, hηk_supp, hηk_grad⟩ :=
    exists_smooth_radial_bump_ball (I := I) o (r₁ := r (k + 1)) (r₂ := r k) hr_mono
  have hηk_cd : ContMDiff I 𝓘(ℝ) 1 ηk := hηk_smooth.of_le (by simp)
  have hηk_nn : ∀ y, 0 ≤ ηk y := fun y ↦ (hηk_01 y).1
  have hηk_supp_R : tsupport ηk ⊆ ball o R := hηk_supp.trans (ball_subset_ball (hr_lt_R k).le)
  have h32 := plaplace_moser_integral_ineq hn hp hα₀ hβ hC₁ hκ hR hRic o hw₁ hpt hηk_cd hηk_nn
    hηk_supp_R htk_ge; dsimp only at h32
  have hLHS_drop : (moserSobolevC3 p α₀ / tk) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
        (∫ x in ball o R, (f x ^ ((α₀ + tk - 1) / 2 + p / 4) * ηk x) ^ (2 * ν / (ν - 2)) ∂μ) ^
          ((ν - 2) / ν) ≤
      (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 + tk - 1) * ηk x ^ 2 ∂μ +
        (moserSobolevC4 p / tk) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 + tk - 1) * ‖mgradient I ηk x‖ ^ 2 ∂μ := by
    have hβ_nn : 0 ≤ β * ∫ x in ball o R, f x ^ (α₀ + p / 2 + tk) * ηk x ^ 2 ∂μ :=
      mul_nonneg hβ.le (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (sq_nonneg _))
    linarith
  have hscale_nn : 0 ≤ (tk / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 := by
    positivity
  have hscaled := mul_le_mul_of_nonneg_left hLHS_drop hscale_nn
  have hcancel : (tk / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
      ((moserSobolevC3 p α₀ / tk) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ)) = 1 := by
    have hV : V ^ (-(2 / ν)) * V ^ (2 / ν) = 1 := by
      rw [← Real.rpow_add hV_pos, neg_add_cancel, Real.rpow_zero]
    have hR2 : R ^ (2 : ℕ) * R ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; norm_num
    have hexp : Real.exp t₀ * Real.exp (-t₀) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (tk / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
          ((moserSobolevC3 p α₀ / tk) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ))
        = ((tk / moserSobolevC3 p α₀) * (moserSobolevC3 p α₀ / tk)) *
            (Real.exp t₀ * Real.exp (-t₀)) * (V ^ (-(2 / ν)) * V ^ (2 / ν)) *
            (R ^ 2 * R ^ (-2 : ℝ)) := by ring
      _ = 1 := by rw [div_mul_div_cancel₀ hC₃_pos.ne', div_self htk_pos.ne', hexp, hV, hR2]; ring
  rw [← mul_assoc, hcancel, one_mul] at hscaled
  have hexp_k : α₀ + p / 2 + tk - 1 = β_exp k := by dsimp only [tk]; ring
  have hexp_k1 : ∀ x, (f x ^ ((α₀ + tk - 1) / 2 + p / 4) * 1) ^ (2 * ν / (ν - 2)) =
      f x ^ β_exp (k + 1) := fun x ↦ by
    rw [mul_one, ← Real.rpow_mul (sq_nonneg _)]; congr 1
    have hhalf : (α₀ + tk - 1) / 2 + p / 4 = β_exp k / 2 := by dsimp only [tk]; ring
    rw [hhalf]; dsimp only [β_exp, s]; rw [pow_succ']; ring
  have hKη_compact := (isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport (f := ηk))
    (hηk_supp_R.trans ball_subset_closedBall)
  have hvanish_ηk : ∀ x ∉ tsupport ηk, ηk x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hvanish_gηk : ∀ x ∉ tsupport ηk, mgradient I ηk x = 0 := fun x hx ↦
    mgradient_eq_zero_of_notMem_tsupport hx
  have hsob_int_ge : ∫ x in ball o (r (k + 1)), f x ^ β_exp (k + 1) ∂μ ≤
      ∫ x in ball o R, (f x ^ ((α₀ + tk - 1) / 2 + p / 4) * ηk x) ^ (2 * ν / (ν - 2)) ∂μ := by
    have hpt_eq : Set.EqOn (fun x ↦ f x ^ β_exp (k + 1))
        (fun x ↦ (f x ^ ((α₀ + tk - 1) / 2 + p / 4) * ηk x) ^ (2 * ν / (ν - 2)))
        (ball o (r (k + 1))) := fun x hx ↦ by
      dsimp only; rw [hηk_one x (ball_subset_closedBall hx), hexp_k1]
    rw [setIntegral_congr_fun isOpen_ball.measurableSet hpt_eq]
    refine setIntegral_mono_set (integrableOn_of_continuousOn_compact_support isOpen_ball
      hKη_compact hηk_supp_R hμ_ball_lt (((hf_cont.rpow_const fun _ _ ↦
        Or.inr (by linarith [hβ_exp_pos k])).mul hηk_cd.continuous.continuousOn).rpow_const
        fun _ _ ↦ Or.inr (div_nonneg (by positivity) hν2_pos.le)) fun x hx ↦ by
          rw [hvanish_ηk x hx.2, mul_zero, Real.zero_rpow (div_pos (by positivity) hν2_pos).ne'])
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (hηk_nn x)) _) (Eventually.of_forall (ball_subset_ball (hr_lt_R (k + 1)).le))
  have hLHS_ge := (Real.rpow_le_rpow (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
    Real.rpow_nonneg (sq_nonneg _) _) hsob_int_ge (div_nonneg hν2_pos.le hν_pos.le)).trans hscaled
  have hInt_k_rk : IntegrableOn (fun x ↦ f x ^ β_exp k) (ball o (r k)) μ :=
    ((hf_cont.mono (closedBall_subset_ball (hr_lt_R k))).rpow_const fun _ _ ↦
      Or.inr (hβ_exp_pos k).le).integrableOn_compact (isCompact_closedBall o (r k))
      |>.mono_set ball_subset_closedBall
  have hInt_k_ball1 : IntegrableOn (fun x ↦ f x ^ β_exp k * ηk x ^ 2) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hηk_supp_R hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (hβ_exp_pos k).le).mul
        (hηk_cd.continuous.continuousOn.pow 2)) fun x hx ↦ by simp [hvanish_ηk x hx.2]
  have hInt_k_ball2 :
      IntegrableOn (fun x ↦ f x ^ β_exp k * ‖mgradient I ηk x‖ ^ 2) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hηk_supp_R hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (hβ_exp_pos k).le).mul
        ((continuous_norm_mgradient hηk_cd).continuousOn.pow 2)) fun x hx ↦ by
          simp [hvanish_gηk x hx.2]
  have hRHS1_le : ∫ x in ball o R, f x ^ β_exp k * ηk x ^ 2 ∂μ ≤
      ∫ x in ball o (r k), f x ^ β_exp k ∂μ := by
    rw [setIntegral_eq_of_subset_open isOpen_ball isOpen_ball (ball_subset_ball (hr_lt_R k).le)
      hInt_k_ball1 fun x hx ↦ by simp [hvanish_ηk x fun hmem ↦ hx.2 (hηk_supp hmem)]]
    refine setIntegral_mono_on (hInt_k_ball1.mono_set (ball_subset_ball (hr_lt_R k).le))
      hInt_k_rk isOpen_ball.measurableSet fun x _ ↦ ?_
    have hη2_le : ηk x ^ 2 ≤ 1 := by linarith [pow_le_pow_left₀ (hηk_nn x) (hηk_01 x).2 2]
    exact (mul_le_mul_of_nonneg_left hη2_le
      (Real.rpow_nonneg (sq_nonneg _) _)).trans_eq (mul_one _)
  have hgradk_le : ∀ x, ‖mgradient I ηk x‖ ^ 2 ≤ 256 * (4 : ℝ) ^ (2 * k) / R ^ 2 := fun x ↦ by
    have hdiff_r : r k - r (k + 1) = 3 * R / (4 : ℝ) ^ (k + 2) := by
      dsimp only [r]; rw [show (4 : ℝ) ^ (k + 2) = 4 * (4 : ℝ) ^ (k + 1) by rw [pow_succ']]; ring
    have h1 : ‖mgradient I ηk x‖ ≤ 16 * (4 : ℝ) ^ k / R := by
      have h := hηk_grad x; rw [hdiff_r] at h
      have h4k : (4 : ℝ) ^ (k + 2) = 16 * (4 : ℝ) ^ k := by
        rw [show k + 2 = k + 1 + 1 by ring, pow_succ', pow_succ']; ring
      refine h.trans ?_; rw [h4k, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hR]
      linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ k * R by positivity]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [div_pow, mul_pow, show ((4 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ (2 * k) by
      rw [← pow_mul, mul_comm k 2]] at hsq
    linarith [show ((16 : ℝ) ^ 2 * (4 : ℝ) ^ (2 * k)) / R ^ 2 =
      256 * (4 : ℝ) ^ (2 * k) / R ^ 2 by norm_num]
  have hRHS2_le : ∫ x in ball o R, f x ^ β_exp k * ‖mgradient I ηk x‖ ^ 2 ∂μ ≤
      (256 * (4 : ℝ) ^ (2 * k) / R ^ 2) * ∫ x in ball o (r k), f x ^ β_exp k ∂μ := by
    rw [setIntegral_eq_of_subset_open isOpen_ball isOpen_ball (ball_subset_ball (hr_lt_R k).le)
      hInt_k_ball2 fun x hx ↦ by simp [hvanish_gηk x fun hmem ↦ hx.2 (hηk_supp hmem)]]
    have h1 := setIntegral_mono_on (hInt_k_ball2.mono_set (ball_subset_ball (hr_lt_R k).le))
      (hInt_k_rk.const_mul (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) isOpen_ball.measurableSet fun x _ ↦
        (mul_le_mul_of_nonneg_left (hgradk_le x) (Real.rpow_nonneg (sq_nonneg _) _)).trans_eq
          (mul_comm _ _)
    rwa [integral_const_mul] at h1
  have htk_bound : tk ≤ 3 * (α₀ + p / 2 + 1) * t₀ * (4 : ℝ) ^ (2 * k) := by
    have hs_pow : s ^ (k + 1) ≤ 3 * (4 : ℝ) ^ (2 * k) := by
      have h1 : s ^ k ≤ (16 : ℝ) ^ k := pow_le_pow_left₀ hs_pos.le (by linarith) k
      rw [show (16 : ℝ) ^ k = (4 : ℝ) ^ (2 * k) by
        rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul]] at h1
      rw [pow_succ']; exact mul_le_mul hs_le3 h1 (by positivity) zero_le_three
    have hsum_le : α₀ + p / 2 + t₀ - 1 ≤ (α₀ + p / 2 + 1) * t₀ := by
      calc α₀ + p / 2 + t₀ - 1 ≤ (α₀ + p / 2) * 1 + t₀ := by linarith
        _ ≤ (α₀ + p / 2) * t₀ + t₀ := by gcongr; linarith
        _ = (α₀ + p / 2 + 1) * t₀ := by ring
    calc tk ≤ β_exp k := by dsimp only [tk]; linarith
      _ = s ^ (k + 1) * (α₀ + p / 2 + t₀ - 1) := by
          dsimp only [β_exp, γ, s]; rw [moserInitExp_def, pow_succ']; dsimp only [ν, t₀]; ring
      _ ≤ (3 * (4 : ℝ) ^ (2 * k)) * ((α₀ + p / 2 + 1) * t₀) :=
          mul_le_mul hs_pow hsum_le (by linarith) (by positivity)
      _ = 3 * (α₀ + p / 2 + 1) * t₀ * (4 : ℝ) ^ (2 * k) := by ring
  have hC₉_bound := moserC9_bound_helper hn hp hα₀ hR ht₀_ge2 htk_pos htk_bound
  dsimp only at hC₉_bound
  have hInt_rk_nn : 0 ≤ ∫ x in ball o (r k), f x ^ β_exp k ∂μ :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hmain_k : (∫ x in ball o (r (k + 1)), f x ^ β_exp (k + 1) ∂μ) ^ ((ν - 2) / ν) ≤
      (C₉ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) * (4 : ℝ) ^ (2 * k) *
        ∫ x in ball o (r k), f x ^ β_exp k ∂μ := by
    have hcomb_int : (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 + tk - 1) * ηk x ^ 2 ∂μ +
        (moserSobolevC4 p / tk) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 + tk - 1) * ‖mgradient I ηk x‖ ^ 2 ∂μ ≤
        ((moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) +
          (moserSobolevC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) *
          ∫ x in ball o (r k), f x ^ β_exp k ∂μ := by
      rw [hexp_k]; linarith [mul_le_mul_of_nonneg_left hRHS1_le (by positivity :
        0 ≤ moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2), mul_le_mul_of_nonneg_left hRHS2_le
        (by positivity : 0 ≤ moserSobolevC4 p / tk)]
    have hcomb_mul := hLHS_ge.trans (mul_le_mul_of_nonneg_left hcomb_int hscale_nn)
    have hC₉_scaled : Real.exp t₀ * V ^ (-(2 / ν)) *
        ((tk / moserSobolevC3 p α₀) * R ^ 2 * (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) +
          (tk / moserSobolevC3 p α₀) * R ^ 2 *
            ((moserSobolevC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2))) *
        ∫ x in ball o (r k), f x ^ β_exp k ∂μ ≤
        (C₉ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) * (4 : ℝ) ^ (2 * k) *
          ∫ x in ball o (r k), f x ^ β_exp k ∂μ := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₉_bound
        (mul_nonneg (Real.exp_pos t₀).le (Real.rpow_nonneg hV_pos.le (-(2 / ν))))) hInt_rk_nn
      linarith
    calc (∫ x in ball o (r (k + 1)), f x ^ β_exp (k + 1) ∂μ) ^ ((ν - 2) / ν)
        ≤ (tk / moserSobolevC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
            (((moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) +
              (moserSobolevC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) *
              ∫ x in ball o (r k), f x ^ β_exp k ∂μ) := hcomb_mul
      _ = Real.exp t₀ * V ^ (-(2 / ν)) * ((tk / moserSobolevC3 p α₀) * R ^ 2 *
            (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) + (tk / moserSobolevC3 p α₀) * R ^ 2 *
            ((moserSobolevC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2))) *
            ∫ x in ball o (r k), f x ^ β_exp k ∂μ := by ring
      _ ≤ _ := hC₉_scaled
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (setIntegral_nonneg isOpen_ball.measurableSet
    fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _) _) hmain_k (div_pos one_pos (hβ_exp_pos k)).le
  have hlhs_root : ((∫ x in ball o (r (k + 1)), f x ^ β_exp (k + 1) ∂μ) ^ ((ν - 2) / ν)) ^
      (1 / β_exp k) =
      (∫ x in ball o (r (k + 1)), f x ^ β_exp (k + 1) ∂μ) ^ (1 / β_exp (k + 1)) := by
    rw [← Real.rpow_mul (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
      Real.rpow_nonneg (sq_nonneg _) _)]; congr 1; dsimp only [β_exp, s]; rw [pow_succ']
    field_simp [hν_pos.ne', hν2_pos.ne', hγ_pos.ne', hs_pos.ne']
  have hrhs_root : ((C₉ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) * (4 : ℝ) ^ (2 * k) *
      ∫ x in ball o (r k), f x ^ β_exp k ∂μ) ^ (1 / β_exp k) =
      (C₉ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) ^ (1 / β_exp k) *
        (4 : ℝ) ^ ((2 * (k : ℝ)) / β_exp k) *
        (∫ x in ball o (r k), f x ^ β_exp k ∂μ) ^ (1 / β_exp k) := by
    rw [Real.mul_rpow (by positivity) hInt_rk_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (4 : ℝ) (2 * k), ← Real.rpow_mul (by norm_num),
      Nat.cast_mul, Nat.cast_ofNat, mul_one_div]
  rw [hlhs_root, hrhs_root] at hroot; exact hroot

/-- **Unified Moser `L^∞` gradient estimate** on `B(o, R / 2)`. -/
theorem plaplace_moser_linfty_bound
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 → ContMDiffAt I 𝓘(ℝ) 3 w x ∧
      β * (‖mgradient I w x‖ ^ 2) ^ 2 -
        ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
        (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
          (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
          linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x) :
    ∀ x ∈ ball o (R / 2), ‖mgradient I w x‖ ^ 2 ≤
      moserLinfConst (Module.finrank ℝ E) p α₀ β C₁ * ((1 + Real.sqrt κ * R) / R) ^ 2 := by
  intro x₀ hx₀; have : ProperSpace M := properSpace_of_completeSpace I
  set n := Module.finrank ℝ E; set ν : ℝ := (saloffCosteDim n : ℝ)
  set μ := riemannianVolume I M; set V := μ.real (ball o R)
  set t₀ := moserT0 n p β C₁ κ R; set γ := moserInitExp n p α₀ β C₁ κ R
  set f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have ht₀_ge2 : 2 ≤ t₀ := two_le_moserT0 hR.le; have ht₀_pos : 0 < t₀ := by linarith
  have hγ_pos : 0 < γ := moserInitExp_pos hn hp hα₀ hR.le
  set C₉ := max 1 ((3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) +
    256 * moserSobolevC4 p) / moserSobolevC3 p α₀)
  have hC₉_ge1 : 1 ≤ C₉ := le_max_left _ _
  have hf_cont := continuousOn_norm_sq_mgradient isOpen_ball hw₁
  have hV_pos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos μ o hR).ne'
    measure_ball_lt_top.ne
  set s := ν / (ν - 2); set r : ℕ → ℝ := fun k ↦ R / 2 + R / (4 : ℝ) ^ (k + 1)
  set β_exp : ℕ → ℝ := fun k ↦ s ^ k * γ
  have hs_gt1 : 1 < s := (one_lt_div hν2_pos).mpr (by linarith)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have hr_gt_half : ∀ k, R / 2 < r k := fun k ↦ by
    dsimp only [r]; linarith [div_pos hR (pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1))]
  have hr_lt_R : ∀ k, r k < R := fun k ↦ by
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
    dsimp only [r]; linarith [div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 4) h4]
  have hβ_exp_pos : ∀ k, 0 < β_exp k := fun k ↦ mul_pos (pow_pos hs_pos k) hγ_pos
  have hγ_gt_t₀ : α₀ + p / 2 + t₀ - 1 < γ := by
    dsimp only [γ]; rw [moserInitExp_def]; exact lt_mul_of_one_lt_left (by linarith) hs_gt1
  set A_base := C₉ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))
  have hA_base_pos : 0 < A_base := by positivity
  have hind : ∀ k : ℕ, (∫ x in ball o (r k), f x ^ β_exp k ∂μ) ^ (1 / β_exp k) ≤
      A_base ^ (∑ j ∈ Finset.range k, 1 / β_exp j) *
        (4 : ℝ) ^ (∑ j ∈ Finset.range k, (2 * (j : ℝ)) / β_exp j) *
        (∫ x in ball o (r 0), f x ^ β_exp 0 ∂μ) ^ (1 / β_exp 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := (plaplace_moser_step hn hp hα₀ hβ hC₁ hκ hR hRic o hw₁ hpt k).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.rpow_add hA_base_pos,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      exact hk.trans_eq (by ring)
  have hLp := plaplace_moser_lp_bound hn hp hα₀ hβ hC₁ hκ hR hRic o hw₁ hpt; dsimp only at hLp
  have hr0_eq : r 0 = 3 * R / 4 := by dsimp only [r]; ring
  have hβ0_eq : β_exp 0 = γ := by dsimp only [β_exp]; simp
  set M_bd := moserLinfConst n p α₀ β C₁ * ((1 + Real.sqrt κ * R) / R) ^ 2
  have hM_bd_pos : 0 < M_bd :=
    mul_pos (moserLinfConst_pos hn hp hα₀ hβ) (sq_pos_of_pos (div_pos (by positivity) hR))
  have hunif : ∀ k : ℕ, (∫ x in ball o (r k), f x ^ β_exp k ∂μ) ^ (1 / β_exp k) ≤
      M_bd * V ^ (1 / β_exp k) := fun k ↦ by
    set S1 := ∑ j ∈ Finset.range k, 1 / β_exp j
    set S2 := ∑ j ∈ Finset.range k, (2 * (j : ℝ)) / β_exp j
    have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (hβ_exp_pos _).le
    have hS1_eq : S1 = (1 / γ) * ∑ j ∈ Finset.range k, (s⁻¹) ^ j := by
      dsimp only [S1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [β_exp]; rw [inv_pow, div_eq_mul_inv, mul_inv, mul_comm (s ^ j)⁻¹ γ⁻¹]; ring
    have hS2_eq : S2 = (2 / γ) * ∑ j ∈ Finset.range k, (j : ℝ) * (s⁻¹) ^ j := by
      dsimp only [S2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [β_exp]; rw [inv_pow, div_eq_mul_inv, mul_inv]; ring
    have h1s : 1 - s⁻¹ = 2 / ν := by dsimp only [s]; field_simp [hν_pos.ne']; ring
    have hS1_id : 1 / γ - (2 / ν) * S1 = 1 / β_exp k := by
      have hgeom : (1 - s⁻¹) * ∑ j ∈ Finset.range k, (s⁻¹) ^ j = 1 - (s⁻¹) ^ k := by
        rw [mul_comm]; exact geom_sum_mul_neg s⁻¹ k
      rw [hS1_eq, show (2 / ν) * ((1 / γ) * ∑ j ∈ Finset.range k, (s⁻¹) ^ j) =
        (1 / γ) * ((1 - s⁻¹) * ∑ j ∈ Finset.range k, (s⁻¹) ^ j) by rw [h1s]; ring, hgeom]
      dsimp only [β_exp]; rw [inv_pow]; ring
    have hs_inv_lt1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt1
    have hS1_le : S1 ≤ ν / (2 * γ) := by
      have hgeom := geom_sum_le_inv_one_sub (inv_nonneg.mpr hs_pos.le) hs_inv_lt1 k
      rw [show 1 / (1 - s⁻¹) = ν / 2 by
        dsimp only [s]; field_simp [hν_pos.ne', hν2_pos.ne']; ring] at hgeom
      rw [hS1_eq]; exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
    have hS2_le : S2 ≤ ν ^ 2 / (2 * γ) := by
      have hgeom := weighted_geom_sum_le_inv_one_sub_sq (inv_nonneg.mpr hs_pos.le) hs_inv_lt1 k
      rw [show 1 / (1 - s⁻¹) ^ 2 = ν ^ 2 / 4 by
        dsimp only [s]; field_simp [hν_pos.ne', hν2_pos.ne']; ring] at hgeom
      rw [hS2_eq]; exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
    have hA_split : A_base ^ S1 * V ^ (1 / γ) =
        C₉ ^ S1 * Real.exp (t₀ * S1) * (t₀ ^ 3) ^ S1 * V ^ (1 / β_exp k) := by
      have h1 : A_base = (C₉ * Real.exp t₀ * t₀ ^ 3) * V ^ (-(2 / ν)) := rfl
      rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hV_pos.le _),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos t₀).le, ← Real.rpow_mul hV_pos.le,
        show (Real.exp t₀) ^ S1 = Real.exp (t₀ * S1) by rw [← Real.exp_mul]]
      have hV_id : V ^ (-(2 / ν) * S1) * V ^ (1 / γ) = V ^ (1 / β_exp k) := by
        rw [← Real.rpow_add hV_pos, ← hS1_id]; congr 1; ring
      calc C₉ ^ S1 * Real.exp (t₀ * S1) * (t₀ ^ 3) ^ S1 * V ^ (-(2 / ν) * S1) * V ^ (1 / γ)
          = C₉ ^ S1 * Real.exp (t₀ * S1) * (t₀ ^ 3) ^ S1 * (V ^ (-(2 / ν) * S1) * V ^ (1 / γ)) :=
            by ring
        _ = _ := by rw [hV_id]
    have hC9_exp_le : C₉ ^ S1 ≤ C₉ ^ (ν / 4) := Real.rpow_le_rpow_of_exponent_le hC₉_ge1
      (hS1_le.trans (div_le_div_of_nonneg_left hν_pos.le (by positivity) (by linarith)))
    have hexp_t0_le : Real.exp (t₀ * S1) ≤ Real.exp (ν / 2) := Real.exp_le_exp.mpr <| by
      have htγ : t₀ / γ ≤ 1 := (div_le_one hγ_pos).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_left hS1_le ht₀_pos.le).trans (by
        calc t₀ * (ν / (2 * γ)) = (t₀ / γ) * (ν / 2) := by ring
          _ ≤ 1 * (ν / 2) := mul_le_mul_of_nonneg_right htγ (by positivity)
          _ = ν / 2 := one_mul _)
    have ht0_cubed_le : (t₀ ^ 3) ^ S1 ≤ Real.exp (3 * ν / 2) := by
      have h1 : (t₀ ^ (3 : ℕ)) ^ S1 = (t₀ ^ (3 / γ)) ^ (γ * S1) := by
        rw [← Real.rpow_natCast t₀ 3, ← Real.rpow_mul ht₀_pos.le, ← Real.rpow_mul ht₀_pos.le]
        congr 1; push_cast; field_simp [hγ_pos.ne']
      have h2 : t₀ ^ (3 / γ) ≤ Real.exp 3 := (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (div_le_div_of_nonneg_left (by norm_num) ht₀_pos (by linarith))).trans
        (rpow_three_div_le_exp_three (by linarith))
      have h3 : γ * S1 ≤ ν / 2 := by
        have := mul_le_mul_of_nonneg_left hS1_le hγ_pos.le
        rwa [show γ * (ν / (2 * γ)) = ν / 2 by field_simp [hγ_pos.ne']] at this
      have h4 := Real.rpow_le_rpow_of_exponent_le
        (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)) h3
      rw [h1]; exact (Real.rpow_le_rpow (by positivity : 0 ≤ t₀ ^ (3 / γ)) h2
        (mul_nonneg hγ_pos.le hS1_nn)).trans (h4.trans_eq (by rw [← Real.exp_mul]; congr 1; ring))
    have h4_le : (4 : ℝ) ^ S2 ≤ (4 : ℝ) ^ (ν ^ 2 / 4) := Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (hS2_le.trans (div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity)
        (by linarith)))
    have hC10_bound : C₉ ^ S1 * Real.exp (t₀ * S1) * (t₀ ^ 3) ^ S1 * (4 : ℝ) ^ S2 ≤
        C₉ ^ (ν / 4) * Real.exp (2 * ν) * (4 : ℝ) ^ (ν ^ 2 / 4) := by
      have hexp2 : Real.exp (ν / 2) * Real.exp (3 * ν / 2) = Real.exp (2 * ν) := by
        rw [← Real.exp_add]; congr 1; ring
      calc C₉ ^ S1 * Real.exp (t₀ * S1) * (t₀ ^ 3) ^ S1 * (4 : ℝ) ^ S2
          ≤ C₉ ^ (ν / 4) * Real.exp (ν / 2) * Real.exp (3 * ν / 2) * (4 : ℝ) ^ (ν ^ 2 / 4) := by
            gcongr
        _ = _ := by rw [← hexp2]; ring
    have hM_id : C₉ ^ (ν / 4) * Real.exp (2 * ν) * (4 : ℝ) ^ (ν ^ 2 / 4) *
        (moserLpConst n p α₀ β * (t₀ ^ 2 / R ^ 2)) = M_bd := by
      dsimp only [M_bd, t₀]
      rw [moserT0_def, moserLinfConst_def, mul_pow]; dsimp only [ν, C₉]; ring
    have hstep_comb := (hind k).trans (mul_le_mul_of_nonneg_left
      (by simpa only [hr0_eq, hβ0_eq] using hLp) (by positivity))
    calc (∫ x in ball o (r k), f x ^ β_exp k ∂μ) ^ (1 / β_exp k)
        ≤ (C₉ ^ S1 * Real.exp (t₀ * S1) * (t₀ ^ 3) ^ S1 * (4 : ℝ) ^ S2) *
            (moserLpConst n p α₀ β * (t₀ ^ 2 / R ^ 2)) * V ^ (1 / β_exp k) := by
          rw [show (C₉ ^ S1 * Real.exp (t₀ * S1) * (t₀ ^ 3) ^ S1 * (4 : ℝ) ^ S2) *
              (moserLpConst n p α₀ β * (t₀ ^ 2 / R ^ 2)) * V ^ (1 / β_exp k) =
            (C₉ ^ S1 * Real.exp (t₀ * S1) * (t₀ ^ 3) ^ S1 * V ^ (1 / β_exp k)) * (4 : ℝ) ^ S2 *
              (moserLpConst n p α₀ β * (t₀ ^ 2 / R ^ 2)) by ring, ← hA_split]
          exact hstep_comb.trans_eq (by ring)
      _ ≤ M_bd * V ^ (1 / β_exp k) := by
          rw [← hM_id]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC10_bound
            (mul_nonneg (moserLpConst_pos hn hp hα₀ hβ).le (by positivity))) (by positivity)
  by_contra hlt; rw [not_le] at hlt
  set c := (M_bd + f x₀) / 2
  have hc_pos : 0 < c := hM_bd_pos.trans (by dsimp only [c]; linarith)
  have hf_at : ContinuousAt f x₀ :=
    hf_cont.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx₀))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hf_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by dsimp only [c]; linarith : c < f x₀)))
    (isOpen_ball.mem_nhds hx₀))
  set v₀ := μ.real (ball x₀ δ)
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos (Metric.measure_ball_pos μ x₀ hδ).ne'
    measure_ball_lt_top.ne
  have hlower : ∀ k : ℕ, v₀ ^ (1 / β_exp k) * c ≤
      (∫ x in ball o (r k), f x ^ β_exp k ∂μ) ^ (1 / β_exp k) := fun k ↦ by
    have hδ_sub_rk : ball x₀ δ ⊆ ball o (r k) := fun y hy ↦
      ball_subset_ball (hr_gt_half k).le (hδ_sub hy).2
    have hInt_rk : IntegrableOn (fun x ↦ f x ^ β_exp k) (ball o (r k)) μ :=
      ((hf_cont.mono (closedBall_subset_ball (hr_lt_R k))).rpow_const fun _ _ ↦
        Or.inr (hβ_exp_pos k).le).integrableOn_compact (isCompact_closedBall o (r k))
        |>.mono_set ball_subset_closedBall
    have h1 := setIntegral_mono_on (integrableOn_const (hs := (measure_ball_lt_top (x := x₀)
      (r := δ)).ne)) (hInt_rk.mono_set hδ_sub_rk) isOpen_ball.measurableSet fun y hy ↦
        Real.rpow_le_rpow hc_pos.le (hδ_sub hy).1.le (hβ_exp_pos k).le
    have h2 := setIntegral_mono_set hInt_rk (ae_of_all _ fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
      (Eventually.of_forall hδ_sub_rk)
    have h3 : v₀ * c ^ β_exp k ≤ ∫ x in ball o (r k), f x ^ β_exp k ∂μ :=
      (by rw [setIntegral_const, smul_eq_mul] : ∫ _ in ball x₀ δ, c ^ β_exp k ∂μ =
        v₀ * c ^ β_exp k) ▸ h1.trans h2
    have h4 := Real.rpow_le_rpow (mul_nonneg hv₀_pos.le (Real.rpow_nonneg hc_pos.le _)) h3
      (div_pos one_pos (hβ_exp_pos k)).le
    rwa [Real.mul_rpow hv₀_pos.le (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_mul hc_pos.le,
      mul_one_div_cancel (hβ_exp_pos k).ne', Real.rpow_one] at h4
  have hlim_exp : Tendsto (fun k : ℕ ↦ 1 / β_exp k) atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := 1 / γ)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hs_pos.le) (inv_lt_one_of_one_lt₀ hs_gt1))
    rw [mul_zero] at hmul; refine hmul.congr fun k ↦ ?_
    dsimp only [β_exp]; rw [inv_pow, one_div, one_div, mul_inv, mul_comm γ⁻¹]
  have hlim_lhs : Tendsto (fun k : ℕ ↦ v₀ ^ (1 / β_exp k) * c) atTop (𝓝 c) := by
    have h1 := tendsto_const_nhds.rpow hlim_exp (Or.inl hv₀_pos.ne')
    rw [Real.rpow_zero] at h1; simpa only [one_mul] using h1.mul_const c
  have hlim_rhs : Tendsto (fun k : ℕ ↦ M_bd * V ^ (1 / β_exp k)) atTop (𝓝 M_bd) := by
    have h1 := tendsto_const_nhds.rpow hlim_exp (Or.inl hV_pos.ne')
    rw [Real.rpow_zero] at h1; simpa only [mul_one] using tendsto_const_nhds.mul h1
  have hlim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Eventually.of_forall fun k ↦ (hlower k).trans (hunif k))
  linarith [show M_bd < c by dsimp only [c]; linarith]

end MoserIteration

/-! ### 4. Concrete Euclidean Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness for `plaplace_moser_linfty_bound` on
`EuclideanSpace ℝ (Fin 2)` using `w(x) = (1 / 2) * ‖x‖²` with `p = 2`, `α₀ = 2`, `β = 1`,
`C₁ = 0`, `κ = 0`, `o = 0`, and `R = 1`. -/
theorem plaplace_moser_euclideanSpace_fin2_witness :
    let I₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i ↦ if i = 0 then (1 / 4 : ℝ) else 0)
    x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∧
      0 < ‖mgradient I₂ w x₁‖ ^ 2 ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
        ‖mgradient I₂ w x‖ ^ 2 ≤ moserLinfConst 2 2 2 1 0 := by
  intro I₂ w x₁
  have hgrad_norm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖mgradient I₂ w y‖ = ‖y‖ := fun y ↦ by
    rw [show w = (1 / 2 : ℝ) • fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 from rfl,
      mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_mgradient_eq_norm_gradient_of_eq rfl]
    have hg : gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) y = (2 : ℝ) • y := by
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ y) y := by
        simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id y).norm_sq
      rw [gradient, hfd.fderiv]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
      ext v; simp [InnerProductSpace.toDual_apply_apply, two_smul]
    rw [hg, norm_smul, Real.norm_ofNat]; ring
  have hx₁_norm : ‖x₁‖ = 1 / 4 := by
    have hsq : ‖x₁‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by simp [x₁, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg x₁]
  have hx₁_mem : x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rw [mem_ball, dist_zero_right, hx₁_norm]; norm_num
  have hpos_x₁ : 0 < ‖mgradient I₂ w x₁‖ ^ 2 := by rw [hgrad_norm, hx₁_norm]; norm_num
  have hw_smooth : ContMDiff I₂ 𝓘(ℝ) ∞ w :=
    ((contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_norm_sq ℝ)).contMDiff
  have hRic : ∀ (x : EuclideanSpace ℝ (Fin 2)) (V : TangentSpace I₂ x),
      -(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (0 : ℝ)) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I₂ (EuclideanSpace ℝ (Fin 2))).ricciTensor x V V := fun x V ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x]; simp
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < ‖mgradient I₂ w x‖ ^ 2 →
      ContMDiffAt I₂ 𝓘(ℝ) 3 w x ∧
        (1 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (0 : ℝ) *
            (‖mgradient I₂ w x‖ ^ 2) -
          ((0 : ℝ) / 2) * ‖mgradient I₂ (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x‖ *
            (‖mgradient I₂ w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I₂ w x‖ ^ 2) ^ (2 - (2 : ℝ) - (2 : ℝ) / 2) / (2 * (2 : ℝ)) *
            linearizedPLaplaceDiv I₂ 2 w (fun y ↦ (‖mgradient I₂ w y‖ ^ 2) ^ (2 : ℝ)) x := by
    intro x hx hfx_pos
    refine ⟨(hw_smooth.of_le (by simp)).contMDiffAt, ?_⟩
    have hgw_ne : mgradient I₂ w x ≠ 0 := by intro h0; simp [h0] at hfx_pos
    have hnorm_cd2 : ContMDiff I₂ 𝓘(ℝ) 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) :=
      (contDiff_norm_sq ℝ).contMDiff
    have hΔp : pLaplaceBeltrami I₂ 2 w = fun _ ↦ (2 : ℝ) := by
      ext y
      rw [pLaplaceBeltrami_two, show w = (1 / 2 : ℝ) • fun z ↦ ‖z‖ ^ 2 from rfl,
        laplaceBeltrami_smul I₂ (1 / 2 : ℝ) hnorm_cd2 y,
        laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]; norm_num
    have hdiv_ge := div_two_mul_alpha_linearizedPLaplaceDiv_ge (I := I₂) (p := 2) (α := 2)
      (by simp) (by norm_num) (by norm_num)
      (fun h ↦ Set.notMem_empty x
        (ModelWithCorners.Boundaryless.boundary_eq_empty
          (I := I₂) (M := EuclideanSpace ℝ (Fin 2)) ▸ h))
      ((hw_smooth.of_le (by simp)).contMDiffAt) hgw_ne
    dsimp only at hdiv_ge
    rw [hΔp, mgradient_const, Pi.zero_apply, inner_zero_left, mul_zero, add_zero,
      ricciTensor_leviCivitaConnection_model_space x,
      show (0 : TangentSpace I₂ x →ₗ[ℝ] TangentSpace I₂ x →ₗ[ℝ] ℝ) = 0 from rfl] at hdiv_ge
    simp only [LinearMap.zero_apply, add_zero, finrank_euclideanSpace_fin] at hdiv_ge
    norm_num at hdiv_ge ⊢
    set A := normalizedHessianGrad I₂ w x
    have h3 : 3 ≤ 3 * A ^ 2 + (2 - A) ^ 2 := by nlinarith [sq_nonneg (2 * A - 1)]
    have hnorm_lt : ‖mgradient I₂ w x‖ ^ 2 ≤ 1 := by
      rw [hgrad_norm]; nlinarith [norm_nonneg x, mem_ball.mp hx, dist_zero_right x]
    nlinarith [sq_nonneg (‖mgradient I₂ w x‖ ^ 2)]
  have hbd := plaplace_moser_linfty_bound (I := I₂) (by simp) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (3 / 2 : ℝ) < 2) zero_lt_one le_rfl le_rfl zero_lt_one hRic 0
    ((hw_smooth.of_le (by simp)).contMDiffOn) hpt
  simp only [finrank_euclideanSpace_fin, Real.sqrt_zero, add_zero, div_one, one_pow,
    mul_one] at hbd
  exact ⟨hx₁_mem, hpos_x₁, hbd⟩

end Witness

end Manifold

end
