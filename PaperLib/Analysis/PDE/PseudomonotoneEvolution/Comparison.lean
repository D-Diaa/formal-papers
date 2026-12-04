/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.C11Sobolev
public import PaperLib.Analysis.PDE.PseudomonotoneEvolution.Basic
public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import PaperLib.Analysis.Sobolev.Stampacchia.Kato
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.Sobolev.LipschitzMorrey
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.PDE.EnergyForm.Measurability
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weak Parabolic Stampacchia Comparison Principles

Order comparison in `W^{1,p}_0(Ω)`, the `L²` negative-part energy chain rule on
`W^{1,2}(0, T; L²(Ω))`, Sobolev `H¹ ↪ L⁶` absorption estimates for `c ∈ L²(Ω)` (`1 ≤ d ≤ 3`),
and weak parabolic Stampacchia minimum and maximum principles for divergence-form inequalities on
Euclidean domains.

## Main declarations

* `TauCeti.W1p.mem_w1p0Submodule_of_nonneg_le`, `TauCeti.W1p.negPart_mem_w1p0Submodule_of_le`,
  `TauCeti.W1p.posPart_mem_w1p0Submodule_of_le`: order heredity of `W^{1,p}_0(Ω)`.
* `TauCeti.PDE.hasFDerivAt_norm_Lp_negPart_sq`,
  `TauCeti.PDE.norm_Lp_negPart_sq_sub_eq_integral`: Fréchet differentiability of `h ↦ ‖h⁻‖_{L²}²`
  and the `W^{1,2}(0, T; L²)` negative-part energy identity.
* `TauCeti.PDE.weak_parabolic_minimum_principle_of_memLp_top`,
  `TauCeti.PDE.weak_parabolic_maximum_principle_of_memLp_top`: weak parabolic Stampacchia minimum
  and maximum principles for `c ∈ L^∞(Ω)` on arbitrary open `Ω ⊆ ℝ^d`.
* `TauCeti.PDE.weak_parabolic_minimum_principle_of_memLp_two`,
  `TauCeti.PDE.weak_parabolic_maximum_principle_of_memLp_two`: weak parabolic Stampacchia minimum
  and maximum principles for `c ∈ L²(Ω)` on bounded `C^{1,1}` domains in dimensions `1 ≤ d ≤ 3`.
* `TauCeti.PDE.weak_parabolic_comparison_ball_witness`: active `[Nontrivial]` witness on
  `B₁(0) ⊂ ℝ³` with `c ∈ L² \ L^∞`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.W1p

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### Part 1: Order comparison in `W^{1,p}_0(Ω)` -/

section W1p0Order

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

private theorem value_posPart_ae (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ⇑(W1p.value (W1p.posPart hp u)) =ᵐ[mu.restrict Omega] fun x ↦ max (W1p.value u x) 0 :=
  W1p.value_posPart hp u ▸ Lp.coeFn_posPart (W1p.value u)

/-- If `0 ≤ u ≤ v` a.e. on `Ω` in `W^{1,p}(Ω, μ)` (`p ≠ ∞`) and `v ∈ W^{1,p}_0(Ω, μ)`, then
`u ∈ W^{1,p}_0(Ω, μ)`. -/
theorem mem_w1p0Submodule_of_nonneg_le (hp : p ≠ ∞) {u v : W1p mu Omega p}
    (hu0 : 0 ≤ᵐ[mu.restrict Omega] W1p.value u)
    (huv : W1p.value u ≤ᵐ[mu.restrict Omega] W1p.value v)
    (hv : v ∈ w1p0Submodule mu Omega p) : u ∈ w1p0Submodule mu Omega p := by
  have hv_cls : v ∈ closure (Set.range (W1p.ofTestFunctionₗ mu Omega p)) := by
    rwa [← coe_w1p0Submodule]
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.1 hv_cls
  choose φ hφ using hseq_mem
  let w : ℕ → W1p mu Omega p := fun n ↦
    W1p.inf hp u (W1p.posPart hp (W1p.ofTestFunctionₗ mu Omega p (φ n)))
  have hw_mem : ∀ n : ℕ, w n ∈ w1p0Submodule mu Omega p := fun n ↦ by
    refine W1p.mem_w1p0Submodule_of_isCompact hp (φ n).hasCompactSupport (φ n).tsupport_subset ?_
    filter_upwards [W1p.value_inf_ae hp u (W1p.posPart hp (W1p.ofTestFunctionₗ mu Omega p (φ n))),
      value_posPart_ae hp (W1p.ofTestFunctionₗ mu Omega p (φ n)),
      testFunctionLp_apply_ae (mu := mu) (Omega := Omega) p (φ n), hu0]
      with x hinf hpos hφae hx0 hxK
    rw [Pi.zero_apply] at hx0
    rw [hinf, hpos, W1p.value_ofTestFunctionₗ, hφae, image_eq_zero_of_notMem_tsupport hxK,
      max_self, min_eq_right hx0]
  have hw_tend : Tendsto w atTop (𝓝 (W1p.inf hp u (W1p.posPart hp v))) := by
    have htest : Tendsto (fun n ↦ W1p.ofTestFunctionₗ mu Omega p (φ n)) atTop (𝓝 v) := by
      simpa only [hφ] using hseq_tend
    have hcont : Continuous (fun q : W1p mu Omega p ↦ W1p.inf hp u (W1p.posPart hp q)) :=
      (W1p.continuous_inf hp).comp (continuous_const.prodMk (W1p.continuous_posPart hp))
    exact (hcont.tendsto v).comp htest
  have hu_eq : W1p.inf hp u (W1p.posPart hp v) = u := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_inf_ae hp u (W1p.posPart hp v),
      value_posPart_ae hp v, hu0, huv] with x hinf hpos hx0 hxy
    rw [hinf, hpos, min_eq_left (le_max_of_le_left hxy)]
  rw [← hu_eq]
  exact (w1p0Submodule mu Omega p).isClosed.mem_of_tendsto hw_tend (Eventually.of_forall hw_mem)

/-- If `v ≤ u` a.e. on `Ω` in `W^{1,p}(Ω, μ)` (`p ≠ ∞`) and `v⁻ ∈ W^{1,p}_0(Ω, μ)`, then
`u⁻ ∈ W^{1,p}_0(Ω, μ)`. -/
theorem negPart_mem_w1p0Submodule_of_le (hp : p ≠ ∞) {u v : W1p mu Omega p}
    (hvu : W1p.value v ≤ᵐ[mu.restrict Omega] W1p.value u)
    (hv : W1p.negPart hp v ∈ w1p0Submodule mu Omega p) :
    W1p.negPart hp u ∈ w1p0Submodule mu Omega p := by
  refine mem_w1p0Submodule_of_nonneg_le hp ?_ ?_ hv
  · filter_upwards [W1p.value_negPart_ae hp u] with x hx
    rw [hx]; exact le_max_right _ _
  · filter_upwards [W1p.value_negPart_ae hp u, W1p.value_negPart_ae hp v, hvu] with x hu hvx hle
    rw [hu, hvx]; exact max_le_max (neg_le_neg hle) le_rfl

/-- If `u ≤ v` a.e. on `Ω` in `W^{1,p}(Ω, μ)` (`p ≠ ∞`) and `v⁺ ∈ W^{1,p}_0(Ω, μ)`, then
`u⁺ ∈ W^{1,p}_0(Ω, μ)`. -/
theorem posPart_mem_w1p0Submodule_of_le (hp : p ≠ ∞) {u v : W1p mu Omega p}
    (huv : W1p.value u ≤ᵐ[mu.restrict Omega] W1p.value v)
    (hv : W1p.posPart hp v ∈ w1p0Submodule mu Omega p) :
    W1p.posPart hp u ∈ w1p0Submodule mu Omega p := by
  refine mem_w1p0Submodule_of_nonneg_le hp ?_ ?_ hv
  · filter_upwards [value_posPart_ae hp u] with x hx
    rw [hx]; exact le_max_right _ _
  · filter_upwards [value_posPart_ae hp u, value_posPart_ae hp v, huv] with x hx hy hle
    rw [hx, hy]; exact max_le_max hle le_rfl

end W1p0Order

end TauCeti.W1p

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### Part 2: `L²` negative-part Fréchet differentiability and chain rule -/

section NegPartChainRule

private lemma posPart_neg_sq_sub_le (s δ : ℝ) :
    0 ≤ (max (-(s + δ)) 0) ^ 2 - (max (-s) 0) ^ 2 + 2 * max (-s) 0 * δ ∧
      (max (-(s + δ)) 0) ^ 2 - (max (-s) 0) ^ 2 + 2 * max (-s) 0 * δ ≤ δ ^ 2 := by
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt (s + δ) 0 with hsd | hsd
  · rw [max_eq_left (neg_nonneg.2 hs), max_eq_left (neg_nonneg.2 hsd)]
    have hEq : (-(s + δ)) ^ 2 - (-s) ^ 2 + 2 * -s * δ = δ ^ 2 := by ring
    rw [hEq]; exact ⟨sq_nonneg δ, le_rfl⟩
  · rw [max_eq_left (neg_nonneg.2 hs), max_eq_right (neg_nonpos.2 hsd.le)]
    constructor <;> nlinarith
  · rw [max_eq_right (neg_nonpos.2 hs.le), max_eq_left (neg_nonneg.2 hsd)]
    constructor <;> nlinarith [sq_nonneg (s + δ), sq_nonneg δ]
  · rw [max_eq_right (neg_nonpos.2 hs.le), max_eq_right (neg_nonpos.2 hsd.le)]
    constructor <;> nlinarith [sq_nonneg δ]

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [sq]

private lemma lp_negPart_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖Lp.negPart f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_negPart_eq_max f] with x hx
  rw [hx, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (neg_le_abs _) (abs_nonneg _)

private lemma lp_negPart_sub_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : ‖Lp.negPart f - Lp.negPart g‖ ≤ ‖f - g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (Lp.negPart f) (Lp.negPart g), Lp.coeFn_sub f g,
    Lp.coeFn_negPart_eq_max f, Lp.coeFn_negPart_eq_max g] with x hsub1 hsub2 hnf hng
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hnf, hng, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt (f x) 0 with hf | hf <;> rcases le_or_gt (g x) 0 with hg | hg
  · rw [max_eq_left (neg_nonneg.2 hf), max_eq_left (neg_nonneg.2 hg), neg_sub_neg, abs_sub_comm]
  · rw [max_eq_left (neg_nonneg.2 hf), max_eq_right (neg_nonpos.2 hg.le), sub_zero,
      abs_of_nonneg (neg_nonneg.2 hf), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right (neg_nonpos.2 hf.le), max_eq_left (neg_nonneg.2 hg), zero_sub, abs_neg,
      abs_of_nonneg (neg_nonneg.2 hg), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right (neg_nonpos.2 hf.le), max_eq_right (neg_nonpos.2 hg.le), sub_zero, abs_zero]
    exact abs_nonneg _

/-- The `L²` negative-part squared norm `h ↦ ‖Lp.negPart h‖²` is everywhere Fréchet
differentiable on `Lp ℝ 2 μ` with derivative `(-2 : ℝ) • innerSL ℝ (Lp.negPart h)`. -/
theorem hasFDerivAt_norm_Lp_negPart_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : Lp ℝ 2 μ) :
    HasFDerivAt (fun f : Lp ℝ 2 μ ↦ ‖Lp.negPart f‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ (Lp.negPart h)) h := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ k : Lp ℝ 2 μ,
      ‖‖Lp.negPart (h + k)‖ ^ 2 - ‖Lp.negPart h‖ ^ 2 -
        ((-2 : ℝ) • innerSL ℝ (Lp.negPart h)) k‖ ≤ ‖k‖ ^ 2 := fun k ↦ by
    have h1 : ‖Lp.negPart (h + k)‖ ^ 2 = ∫ x, (Lp.negPart (h + k) x) ^ 2 ∂μ :=
      lp_norm_sq_eq_integral _
    have h2 : ‖Lp.negPart h‖ ^ 2 = ∫ x, (Lp.negPart h x) ^ 2 ∂μ :=
      lp_norm_sq_eq_integral _
    have h3 : ((-2 : ℝ) • innerSL ℝ (Lp.negPart h)) k =
        ∫ x, (-2 * Lp.negPart h x * k x) ∂μ := by
      rw [smul_apply, smul_eq_mul, innerSL_apply_apply, L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hi1 : Integrable (fun x ↦ (Lp.negPart (h + k) x) ^ 2) μ :=
      (Lp.memLp (Lp.negPart (h + k))).integrable_sq
    have hi2 : Integrable (fun x ↦ (Lp.negPart h x) ^ 2) μ :=
      (Lp.memLp (Lp.negPart h)).integrable_sq
    have hi3 : Integrable (fun x ↦ -2 * Lp.negPart h x * k x) μ :=
      (((Lp.memLp (Lp.negPart h)).integrable_mul (Lp.memLp k)).const_mul (-2)).congr
        (Eventually.of_forall fun x ↦ by dsimp [Pi.mul_apply]; ring)
    have hi12 : Integrable (fun x ↦ (Lp.negPart (h + k) x) ^ 2 - (Lp.negPart h x) ^ 2) μ :=
      hi1.sub hi2
    have hid : ‖Lp.negPart (h + k)‖ ^ 2 - ‖Lp.negPart h‖ ^ 2 -
          ((-2 : ℝ) • innerSL ℝ (Lp.negPart h)) k =
        ∫ x, ((Lp.negPart (h + k) x) ^ 2 - (Lp.negPart h x) ^ 2 +
          2 * Lp.negPart h x * k x) ∂μ := by
      rw [h1, h2, h3, ← integral_sub hi1 hi2]
      change (∫ x, (Lp.negPart (h + k) x) ^ 2 - (Lp.negPart h x) ^ 2 ∂μ) -
        ∫ x, -2 * Lp.negPart h x * k x ∂μ = _
      rw [← integral_sub hi12 hi3]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      ring
    have hpt : ∀ᵐ x ∂μ,
        0 ≤ (Lp.negPart (h + k) x) ^ 2 - (Lp.negPart h x) ^ 2 + 2 * Lp.negPart h x * k x ∧
        (Lp.negPart (h + k) x) ^ 2 - (Lp.negPart h x) ^ 2 + 2 * Lp.negPart h x * k x ≤
          k x ^ 2 := by
      filter_upwards [Lp.coeFn_negPart_eq_max (h + k), Lp.coeFn_negPart_eq_max h,
        Lp.coeFn_add h k] with x hnk hnh hadd
      rw [hnk, hnh, hadd, Pi.add_apply]
      exact posPart_neg_sq_sub_le (h x) (k x)
    have hnn : 0 ≤ ∫ x, ((Lp.negPart (h + k) x) ^ 2 - (Lp.negPart h x) ^ 2 +
        2 * Lp.negPart h x * k x) ∂μ :=
      integral_nonneg_of_ae (hpt.mono fun _ hx ↦ hx.1)
    have hle : ∫ x, ((Lp.negPart (h + k) x) ^ 2 - (Lp.negPart h x) ^ 2 +
        2 * Lp.negPart h x * k x) ∂μ ≤ ‖k‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral k]
      exact integral_mono_ae ((hi12.sub hi3).congr
          (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring))
        (Lp.memLp k).integrable_sq (hpt.mono fun _ hx ↦ hx.2)
    rw [hid, Real.norm_of_nonneg hnn]
    exact hle
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 μ) hc] with k hk
  rw [Metric.mem_ball, dist_zero_right] at hk
  exact (hrem k).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hk.le (norm_nonneg k))

/-- Local Lipschitz continuity of `h ↦ ‖Lp.negPart h‖²` on `Lp ℝ 2 μ`. -/
theorem locallyLipschitzOn_norm_Lp_negPart_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    LocallyLipschitzOn Set.univ (fun f : Lp ℝ 2 μ ↦ ‖Lp.negPart f‖ ^ 2) := by
  intro f _
  let K : NNReal := ⟨2 * (‖f‖ + 1), by positivity⟩
  refine ⟨K, Metric.ball f 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds f zero_lt_one),
    fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg1_le : ‖g₁‖ ≤ ‖f‖ + 1 := by
    calc ‖g₁‖ = ‖(g₁ - f) + f‖ := by congr 1; abel
      _ ≤ ‖g₁ - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ ‖f‖ + 1 := by rw [← dist_eq_norm]; linarith [Metric.mem_ball.1 hg₁]
  have hg2_le : ‖g₂‖ ≤ ‖f‖ + 1 := by
    calc ‖g₂‖ = ‖(g₂ - f) + f‖ := by congr 1; abel
      _ ≤ ‖g₂ - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ ‖f‖ + 1 := by rw [← dist_eq_norm]; linarith [Metric.mem_ball.1 hg₂]
  have hdiff : |‖Lp.negPart g₁‖ - ‖Lp.negPart g₂‖| ≤ ‖g₁ - g₂‖ :=
    (abs_norm_sub_norm_le _ _).trans (lp_negPart_sub_norm_le g₁ g₂)
  have hsum : ‖Lp.negPart g₁‖ + ‖Lp.negPart g₂‖ ≤ 2 * (‖f‖ + 1) := by
    linarith [lp_negPart_norm_le g₁, lp_negPart_norm_le g₂]
  rw [show ‖Lp.negPart g₁‖ ^ 2 - ‖Lp.negPart g₂‖ ^ 2 =
      (‖Lp.negPart g₁‖ + ‖Lp.negPart g₂‖) * (‖Lp.negPart g₁‖ - ‖Lp.negPart g₂‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)

/-- **The `W^{1,2}(0, T; L²)` negative-part energy identity**: if `u` has weak time derivative
`u' ∈ L²(0, T; L²)` and continuous representative `w ∈ C([0, T]; L²)`, then for every
`t ∈ [0, T]`, `‖(w t)⁻‖² - ‖(w 0)⁻‖² = -2 ∫₀ᵗ ⟪(w s)⁻, u' s⟫ ds`. -/
theorem norm_Lp_negPart_sq_sub_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : ℝ} (hT : 0 ≤ T) {u u' w : ℝ → Lp ℝ 2 μ}
    (hwd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo 0 T))
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_ae : u =ᵐ[volume.restrict (Ioo 0 T)] w)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Lp.negPart (w t)‖ ^ 2 - ‖Lp.negPart (w 0)‖ ^ 2 =
      -2 * ∫ s in 0..t, ⟪Lp.negPart (w s), u' s⟫_ℝ := by
  have hw_ac : AbsolutelyContinuousOnInterval w 0 T :=
    hwd.absolutelyContinuousOnInterval hu' hw_cont hw_ae hT
  have hφ_ac : AbsolutelyContinuousOnInterval (fun s ↦ ‖Lp.negPart (w s)‖ ^ 2) 0 T :=
    locallyLipschitzOn_norm_Lp_negPart_sq.comp_absolutelyContinuousOnInterval
      (mapsTo_univ _ _) hw_ac
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have hderiv : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun r ↦ ‖Lp.negPart (w r)‖ ^ 2) (-2 * ⟪Lp.negPart (w s), u' s⟫_ℝ) s := by
    have hae := hwd.ae_hasDerivAt (hw_cont.mono Ioo_subset_Icc_self) hw_ae hT
    filter_upwards [hae] with s hs hmem
    have hsT : s ∈ uIoc 0 T := uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub hmem
    have hcomp := (hasFDerivAt_norm_Lp_negPart_sq (w s)).comp_hasDerivAt s (hs hsT)
    dsimp only [Function.comp_def] at hcomp
    simpa [smul_apply, smul_eq_mul, innerSL_apply_apply] using hcomp
  rw [← intervalIntegral.integral_const_mul]
  exact ((hφ_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hderiv).symm

end NegPartChainRule

/-! ### Part 3: Sobolev and elliptic `L²` absorption bounds -/

section AbsorptionBounds

private lemma integral_c_mul_sq_le_of_memLp_top {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-c x) * (W1p.value v x) ^ 2 ≤
      (eLpNorm c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
        ‖W1p.value v‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  set C : ℝ := (eLpNorm c ⊤ μ).toReal
  have hc_ae : ∀ᵐ x ∂μ, |c x| ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := c) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hc.aestronglyMeasurable, ← ofReal_norm] at hx
    simpa [C, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] using
      ENNReal.toReal_mono hc.eLpNorm_lt_top.ne hx
  have hv_sq : Integrable (fun x ↦ (W1p.value v x) ^ 2) μ := (Lp.memLp (W1p.value v)).integrable_sq
  have hcv_int : Integrable (fun x ↦ (-c x) * (W1p.value v x) ^ 2) μ := by
    refine (hv_sq.const_mul C).mono'
      (hc.aestronglyMeasurable.neg.mul ((Lp.aestronglyMeasurable _).pow 2)) ?_
    filter_upwards [hc_ae] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_sq]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  calc ∫ x in (Ω : Set _), (-c x) * (W1p.value v x) ^ 2
      ≤ ∫ x in (Ω : Set _), C * (W1p.value v x) ^ 2 := by
        refine integral_mono_ae hcv_int (hv_sq.const_mul C) ?_
        filter_upwards [hc_ae] with x hx
        exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hx) (sq_nonneg _)
    _ = C * ‖W1p.value v‖ ^ 2 := by
        rw [integral_const_mul, ← W1p.integral_value_sq_eq_norm_value_sq]

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨(ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp)).1
    (by simp [ENNReal.toReal_add]; norm_num)⟩

private lemma eLpNorm_four_le_of_memLp_two_six {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf2 : MemLp f 2 μ) (hf6 : MemLp f 6 μ) :
    MemLp f 4 μ ∧
      (eLpNorm f 4 μ).toReal ^ 2 ≤
        Real.sqrt (eLpNorm f 2 μ).toReal * (eLpNorm f 6 μ).toReal ^ (3 / 2 : ℝ) := by
  have hexp : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - 3 / 4) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (3 / 4) * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num,
      show ENNReal.ofReal (1 / 4 : ℝ) = (4 : ℝ≥0∞)⁻¹ by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      show ENNReal.ofReal (3 / 4 : ℝ) = 3 * (4 : ℝ≥0∞)⁻¹ by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul zero_le_three, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have hmul : 3 * (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹) =
        (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      calc 3 * (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹)
          = (3 * (3 : ℝ≥0∞)⁻¹) * ((4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by ring
        _ = 1 * ((4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        _ = (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := one_mul _
    rw [hmul, ← add_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← two_mul, show 2 * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ =
        (2 * (2 : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hle := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ)
    (show (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) hexp
  have hne : (eLpNorm f 2 μ) ^ (1 - 3 / 4 : ℝ) * (eLpNorm f 6 μ) ^ (3 / 4 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.eLpNorm_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf6.eLpNorm_ne_top)
  refine ⟨hle.trans_lt hne, ?_⟩
  have hreal := ENNReal.toReal_mono hne.ne hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num] at hreal
  have hsq : (eLpNorm f 4 μ).toReal ^ 2 ≤
      ((eLpNorm f 2 μ).toReal ^ (1 / 4 : ℝ) * (eLpNorm f 6 μ).toReal ^ (3 / 4 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((eLpNorm f 2 μ).toReal ^ (1 / 4 : ℝ)) 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg,
    ← Real.rpow_natCast ((eLpNorm f 6 μ).toReal ^ (3 / 4 : ℝ)) 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg, Real.sqrt_eq_rpow]
  norm_num

private lemma polynomial_young_four_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * a * b ^ 3 ≤ a ^ 4 + 3 * b ^ 4 := by
  have h : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
  linarith

private lemma inv_two_le_inv_six_add_inv_nat {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3) :
    (2 : ℝ≥0∞)⁻¹ ≤ (6 : ℝ≥0∞)⁻¹ + (d : ℝ≥0∞)⁻¹ := by
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact (ENNReal.inv_le_one.2 (by norm_num)).trans (by simp)
  · simp
  · rw [show (6 : ℝ≥0∞) = ((6 : NNReal) : ℝ≥0∞) by norm_num,
      show ((3 : ℕ) : ℝ≥0∞) = ((3 : NNReal) : ℝ≥0∞) by norm_num,
      show (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) by norm_num,
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    exact le_of_eq (by congr 1; ext; norm_num)

private lemma integral_c_mul_sq_le_of_memLp_two_of_isC11Domain {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : W1p volume Ω 2,
      Integrable (fun x ↦ (-c x) * (W1p.value v x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-c x) * (W1p.value v x) ^ 2 ≤
        (lam / 2) * ‖W1p.gradient v‖ ^ 2 + K * ‖W1p.value v‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨C6, hC6, hL6⟩ := PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_eLpNorm_le_w1p hΩ
    (p := 2) (q := 6) (by norm_num) (inv_two_le_inv_six_add_inv_nat hd hd3)
  let cLp : Lp ℝ 2 μ := hc.toLp c
  let K₀ : ℝ := ‖cLp‖ * C6 ^ (3 / 2 : ℝ)
  have hK₀ : 0 ≤ K₀ := by positivity
  let ε : ℝ := (lam / 6) ^ (1 / 4 : ℝ)
  have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  let M : ℝ := K₀ / (4 * ε ^ 3)
  have hM : 0 ≤ M := by positivity
  refine ⟨M ^ 4 + lam / 2, by positivity, fun v ↦ ?_⟩
  obtain ⟨hmem6, hnorm6⟩ := hL6 v
  have hmem2 : MemLp (W1p.value v : _ → ℝ) 2 μ := Lp.memLp (W1p.value v)
  obtain ⟨hmem4, h4_bound⟩ := eLpNorm_four_le_of_memLp_two_six hmem2 hmem6
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hv_sq_eq : (fun x ↦ (W1p.value v x) ^ 2) = fun x ↦ W1p.value v x • W1p.value v x := by
    ext x; simp [sq, smul_eq_mul]
  have hv_sq : MemLp (fun x ↦ (W1p.value v x) ^ 2) 2 μ := by
    rw [hv_sq_eq]; exact hmem4.smul hmem4
  have hc_int : Integrable (fun x ↦ (-c x) * (W1p.value v x) ^ 2) μ :=
    (hc.neg.integrable_mul hv_sq).congr (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hc_int, ?_⟩
  have heLp4 : (eLpNorm (fun x ↦ (W1p.value v x) ^ 2) 2 μ).toReal ≤
      (eLpNorm (W1p.value v : _ → ℝ) 4 μ).toReal ^ 2 := by
    rw [hv_sq_eq]
    have hsm := eLpNorm_smul_le_mul_eLpNorm (p := (4 : ℝ≥0∞)) (q := (4 : ℝ≥0∞)) (r := (2 : ℝ≥0∞))
      hmem4.aestronglyMeasurable hmem4.aestronglyMeasurable
    have hfin : eLpNorm (W1p.value v : _ → ℝ) 4 μ * eLpNorm (W1p.value v : _ → ℝ) 4 μ ≠ ⊤ :=
      ENNReal.mul_ne_top hmem4.eLpNorm_ne_top hmem4.eLpNorm_ne_top
    have hr := ENNReal.toReal_mono hfin hsm
    rwa [ENNReal.toReal_mul, ← sq] at hr
  have hc2 : MemLp (-c) (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hc.neg
  have hv2 : MemLp (fun x ↦ (W1p.value v x) ^ 2) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hv_sq
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hc2 hv2
  have hc_norm_eq : (∫ x, ‖(-c x)‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖cLp‖ := by
    have hint_eq : ∫ x, ‖(-c x)‖ ^ (2 : ℝ) ∂μ = ‖cLp‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hc.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, abs_neg, Real.rpow_two, sq_abs]
    rw [hint_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have hv_sq_norm_eq :
      (∫ x, ‖(W1p.value v x) ^ 2‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        (eLpNorm (fun x ↦ (W1p.value v x) ^ 2) 2 μ).toReal := by
    rw [hv_sq.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _)]
    norm_num
  have h6_real : (eLpNorm (W1p.value v : _ → ℝ) 6 μ).toReal ≤ C6 * ‖v‖ := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm6
    rwa [ENNReal.toReal_ofReal (mul_nonneg hC6.le (norm_nonneg v))] at hr
  have h2_eq : (eLpNorm (W1p.value v : _ → ℝ) 2 μ).toReal = ‖W1p.value v‖ := by
    rw [← Lp.norm_def]
  have h6_rpow : (eLpNorm (W1p.value v : _ → ℝ) 6 μ).toReal ^ (3 / 2 : ℝ) ≤
      C6 ^ (3 / 2 : ℝ) * ‖v‖ ^ (3 / 2 : ℝ) := by
    calc (eLpNorm (W1p.value v : _ → ℝ) 6 μ).toReal ^ (3 / 2 : ℝ)
        ≤ (C6 * ‖v‖) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg h6_real (by norm_num)
      _ = C6 ^ (3 / 2 : ℝ) * ‖v‖ ^ (3 / 2 : ℝ) :=
          Real.mul_rpow hC6.le (norm_nonneg v)
  have hprod : ∫ x, (-c x) * (W1p.value v x) ^ 2 ∂μ ≤
      K₀ * Real.sqrt ‖W1p.value v‖ * ‖v‖ ^ (3 / 2 : ℝ) := by
    calc ∫ x, (-c x) * (W1p.value v x) ^ 2 ∂μ
        ≤ ∫ x, ‖(-c x) * (W1p.value v x) ^ 2‖ ∂μ :=
          integral_mono_ae hc_int hc_int.norm (Eventually.of_forall fun _ ↦ Real.le_norm_self _)
      _ = ∫ x, ‖-c x‖ * ‖(W1p.value v x) ^ 2‖ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun _ ↦ norm_mul _ _)
      _ ≤ (∫ x, ‖-c x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫ x, ‖(W1p.value v x) ^ 2‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hholder
      _ = ‖cLp‖ * (eLpNorm (fun x ↦ (W1p.value v x) ^ 2) 2 μ).toReal := by
          rw [hc_norm_eq, hv_sq_norm_eq]
      _ ≤ ‖cLp‖ * (eLpNorm (W1p.value v : _ → ℝ) 4 μ).toReal ^ 2 :=
          mul_le_mul_of_nonneg_left heLp4 (norm_nonneg _)
      _ ≤ ‖cLp‖ * (Real.sqrt ‖W1p.value v‖ * (eLpNorm (W1p.value v : _ → ℝ) 6 μ).toReal ^
            (3 / 2 : ℝ)) := by
          gcongr; rwa [← h2_eq]
      _ ≤ ‖cLp‖ * (Real.sqrt ‖W1p.value v‖ * (C6 ^ (3 / 2 : ℝ) * ‖v‖ ^ (3 / 2 : ℝ))) := by
          gcongr
      _ = K₀ * Real.sqrt ‖W1p.value v‖ * ‖v‖ ^ (3 / 2 : ℝ) := by dsimp [K₀]; ring
  let aY : ℝ := M * Real.sqrt ‖W1p.value v‖
  let bY : ℝ := ε * Real.sqrt ‖v‖
  have haY : 0 ≤ aY := by positivity
  have hbY : 0 ≤ bY := by positivity
  have hyoung := polynomial_young_four_three haY hbY
  have haY4 : aY ^ 4 = M ^ 4 * ‖W1p.value v‖ ^ 2 := by
    have hsq : Real.sqrt ‖W1p.value v‖ ^ 4 = ‖W1p.value v‖ ^ 2 := by
      calc Real.sqrt ‖W1p.value v‖ ^ 4 = (Real.sqrt ‖W1p.value v‖ ^ 2) ^ 2 := by ring
        _ = ‖W1p.value v‖ ^ 2 := by rw [Real.sq_sqrt (norm_nonneg _)]
    rw [show aY ^ 4 = M ^ 4 * Real.sqrt ‖W1p.value v‖ ^ 4 by dsimp [aY]; ring, hsq]
  have hbY4 : 3 * bY ^ 4 = (lam / 2) * ‖v‖ ^ 2 := by
    have hε4 : ε ^ 4 = lam / 6 := by
      dsimp [ε]
      rw [← Real.rpow_natCast ((lam / 6) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    have hsq : Real.sqrt ‖v‖ ^ 4 = ‖v‖ ^ 2 := by
      calc Real.sqrt ‖v‖ ^ 4 = (Real.sqrt ‖v‖ ^ 2) ^ 2 := by ring
        _ = ‖v‖ ^ 2 := by rw [Real.sq_sqrt (norm_nonneg _)]
    rw [show 3 * bY ^ 4 = 3 * ε ^ 4 * Real.sqrt ‖v‖ ^ 4 by dsimp [bY]; ring, hε4, hsq]
    ring
  have h4ab3 : 4 * aY * bY ^ 3 = K₀ * Real.sqrt ‖W1p.value v‖ * ‖v‖ ^ (3 / 2 : ℝ) := by
    have hb3 : Real.sqrt ‖v‖ ^ 3 = ‖v‖ ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (‖v‖ ^ (1 / 2 : ℝ)) 3,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have hK₀_eq : 4 * M * ε ^ 3 = K₀ := by
      dsimp [M]
      field_simp [hε.ne']
    calc 4 * aY * bY ^ 3 = (4 * M * ε ^ 3) * Real.sqrt ‖W1p.value v‖ * Real.sqrt ‖v‖ ^ 3 := by
          dsimp [aY, bY]; ring
      _ = K₀ * Real.sqrt ‖W1p.value v‖ * ‖v‖ ^ (3 / 2 : ℝ) := by rw [hK₀_eq, hb3]
  have hv_norm : ‖v‖ ^ 2 = ‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v
  calc ∫ x in (Ω : Set _), (-c x) * (W1p.value v x) ^ 2
      ≤ K₀ * Real.sqrt ‖W1p.value v‖ * ‖v‖ ^ (3 / 2 : ℝ) := hprod
    _ = 4 * aY * bY ^ 3 := h4ab3.symm
    _ ≤ aY ^ 4 + 3 * bY ^ 4 := hyoung
    _ = M ^ 4 * ‖W1p.value v‖ ^ 2 + (lam / 2) * ‖v‖ ^ 2 := by rw [haY4, hbY4]
    _ = (lam / 2) * ‖W1p.gradient v‖ ^ 2 + (M ^ 4 + lam / 2) * ‖W1p.value v‖ ^ 2 := by
        rw [hv_norm]; ring

end AbsorptionBounds

/-! ### Part 4: Weak parabolic Stampacchia minimum and maximum principles -/

section ParabolicComparison

private lemma weak_parabolic_minimum_principle_core {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T lam Lam K : ℝ} (hT : 0 < T)
    (hK : 0 ≤ K)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → W1p volume Ω 2}
    {u' w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : IsW1pqOn (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T 2 2 u u')
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_ae : (fun t ↦ W1p.value (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w)
    (hw0 : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w 0)
    (hbdy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      W1p.negPart ENNReal.ofNat_ne_top (u t) ∈ w1p0Submodule volume Ω 2)
    (ha_ell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_abs : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      let v := W1p.negPart ENNReal.ofNat_ne_top (u t)
      Integrable (fun x ↦ c x * W1p.value (u t) x * W1p.value v x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-c x) * (W1p.value v x) ^ 2 ≤
        (lam / 2) * ‖W1p.gradient v‖ ^ 2 + K * ‖W1p.value v‖ ^ 2)
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ ∈ w1p0Submodule volume Ω 2,
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value φ →
        0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u' t x * W1p.value φ x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            matrixBilinearForm (a x) (W1p.gradient φ x) (W1p.gradient (u t) x)) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * W1p.value (u t) x * W1p.value φ x)) :
    ∀ t ∈ Icc 0 T, 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w t := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hwd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ W1p.value (u t)) u' 1 := by
    simpa only [W1p.valueL_apply] using hu.hasWeakLineDerivOn
  have hu'_int : IntegrableOn u' (Ioo 0 T) := hu.integrableOn_deriv one_le_two
  have hneg_eq : ∀ t : ℝ,
      W1p.value (W1p.negPart ENNReal.ofNat_ne_top (u t)) = Lp.negPart (W1p.value (u t)) :=
    fun t ↦ Lp.ext <| by
      filter_upwards [W1p.value_negPart_ae ENNReal.ofNat_ne_top (u t),
        Lp.coeFn_negPart_eq_max (W1p.value (u t))] with x h1 h2
      rw [h1, h2]
  have hpt_gron : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      -2 * ⟪Lp.negPart (w t), u' t⟫_ℝ ≤ (2 * K) * ‖Lp.negPart (w t)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_ae, hbdy, hc_abs, hsup]
      with t _ hwt hbt ⟨_, hca⟩ hsupt
    let v : W1p volume Ω 2 := W1p.negPart ENNReal.ofNat_ne_top (u t)
    have hv_nn : 0 ≤ᵐ[μ] W1p.value v := by
      filter_upwards [W1p.value_negPart_ae ENNReal.ofNat_ne_top (u t)] with x hx
      rw [hx]
      exact le_max_right _ _
    have hineq := hsupt v hbt hv_nn
    have h1 : ∫ x in (Ω : Set _), u' t x * W1p.value v x = ⟪Lp.negPart (w t), u' t⟫_ℝ := by
      rw [← hwt, ← hneg_eq t, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have ha_int_v : Integrable (fun x ↦ matrixBilinearForm (a x) (W1p.gradient v x)
        (W1p.gradient (u t) x)) μ := by
      have hlam_bound : ∀ᵐ x ∂μ,
          ‖matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient (u t) x)‖ ≤
            Lam * (‖W1p.gradient v x‖ * ‖W1p.gradient (u t) x‖) := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [matrixBilinearForm_apply, Real.norm_eq_abs, ← mul_assoc]
        exact ha_ell.upper_bound hx _ _
      have hmeas_a : AEStronglyMeasurable
          (fun x ↦ matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient (u t) x)) μ :=
        aestronglyMeasurable_matrixBilinearForm_apply
          (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha_meas)
          (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      have hint_g : Integrable (fun x ↦ Lam * (‖W1p.gradient v x‖ * ‖W1p.gradient (u t) x‖)) μ :=
        ((Lp.memLp (W1p.gradient v)).norm.integrable_mul
          (Lp.memLp (W1p.gradient (u t))).norm).const_mul Lam
      exact hint_g.mono' hmeas_a hlam_bound
    have h_ell_ae : (fun x ↦ matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient (u t) x))
        =ᵐ[μ] fun x ↦ -(a x).toQuadraticForm' (W1p.gradient v x) := by
      filter_upwards [W1p.gradient_negPart_ae ENNReal.ofNat_ne_top (u t)] with x hgx
      change W1p.gradient v x =
        -({y | W1p.value (u t) y < 0}.indicator (⇑(W1p.gradient (u t))) x) at hgx
      rw [hgx]
      by_cases hneg : W1p.value (u t) x < 0
      · rw [indicator_of_mem hneg]
        simp only [map_neg, neg_apply, matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply,
          WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      · rw [indicator_of_notMem hneg, neg_zero, map_zero, zero_apply, WithLp.ofLp_zero,
          map_zero, neg_zero]
    have h_quad_int : Integrable (fun x ↦ lam * ‖W1p.gradient v x‖ ^ 2) μ :=
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq.const_mul lam
    have h2 : ∫ x in (Ω : Set _), matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient (u t) x)
        ≤ -lam * ‖W1p.gradient v‖ ^ 2 := by
      have hneg_le : ∀ᵐ x ∂μ, -(a x).toQuadraticForm' (W1p.gradient v x) ≤
          -(lam * ‖W1p.gradient v x‖ ^ 2) := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact neg_le_neg (ha_ell.lower_bound hx (W1p.gradient v x))
      calc ∫ x in (Ω : Set _), matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient (u t) x)
          = ∫ x in (Ω : Set _), -(a x).toQuadraticForm' (W1p.gradient v x) :=
            integral_congr_ae h_ell_ae
        _ ≤ ∫ x in (Ω : Set _), -(lam * ‖W1p.gradient v x‖ ^ 2) :=
            integral_mono_ae (ha_int_v.congr h_ell_ae) h_quad_int.neg hneg_le
        _ = -lam * ‖W1p.gradient v‖ ^ 2 := by
            rw [integral_neg, integral_const_mul,
              ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
            ring
    have h3 : ∫ x in (Ω : Set _), c x * W1p.value (u t) x * W1p.value v x =
        ∫ x in (Ω : Set _), (-c x) * (W1p.value v x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_negPart_ae ENNReal.ofNat_ne_top (u t)] with x hvx
      rw [show W1p.value v x = max (-W1p.value (u t) x) 0 from hvx]
      rcases le_or_gt (W1p.value (u t) x) 0 with h | h
      · rw [max_eq_left (neg_nonneg.2 h)]; ring
      · rw [max_eq_right (neg_nonpos.2 h.le)]; ring
    have h_grad_nn : 0 ≤ (lam / 2) * ‖W1p.gradient v‖ ^ 2 :=
      mul_nonneg (half_pos ha_ell.pos).le (sq_nonneg _)
    have hv_norm : ‖W1p.value v‖ ^ 2 = ‖Lp.negPart (w t)‖ ^ 2 := by
      rw [hneg_eq t, hwt]
    have h_step : -⟪Lp.negPart (w t), u' t⟫_ℝ ≤ K * ‖Lp.negPart (w t)‖ ^ 2 := by
      calc -⟪Lp.negPart (w t), u' t⟫_ℝ
          ≤ (∫ x in (Ω : Set _), matrixBilinearForm (a x) (W1p.gradient v x)
              (W1p.gradient (u t) x)) +
            ∫ x in (Ω : Set _), c x * W1p.value (u t) x * W1p.value v x := by linarith [hineq, h1]
        _ ≤ -lam * ‖W1p.gradient v‖ ^ 2 +
            ((lam / 2) * ‖W1p.gradient v‖ ^ 2 + K * ‖W1p.value v‖ ^ 2) :=
            add_le_add h2 (h3 ▸ hca)
        _ = -((lam / 2) * ‖W1p.gradient v‖ ^ 2) + K * ‖Lp.negPart (w t)‖ ^ 2 := by
            rw [hv_norm]; ring
        _ ≤ K * ‖Lp.negPart (w t)‖ ^ 2 := by linarith [h_grad_nn]
    calc -2 * ⟪Lp.negPart (w t), u' t⟫_ℝ
        = 2 * (-⟪Lp.negPart (w t), u' t⟫_ℝ) := by ring
      _ ≤ 2 * (K * ‖Lp.negPart (w t)‖ ^ 2) := mul_le_mul_of_nonneg_left h_step zero_le_two
      _ = (2 * K) * ‖Lp.negPart (w t)‖ ^ 2 := by ring
  have hinner_int : IntegrableOn (fun s ↦ -2 * ⟪Lp.negPart (w s), u' s⟫_ℝ) (Ioo 0 T) := by
    have hmem : MemLp (fun s ↦ Lp.negPart (w s)) 2 (volume.restrict (Ioo 0 T)) := by
      have hwc : MemLp w 2 (volume.restrict (Ioo 0 T)) :=
        (hw_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self).mono_exponent le_top
      exact hwc.mono ((Lp.continuous_negPart.comp_continuousOn hw_cont).mono
          Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo)
        (Eventually.of_forall fun s ↦ lp_negPart_norm_le _)
    have hu'2 : MemLp u' 2 (volume.restrict (Ioo 0 T)) := hu.memLp_deriv
    have hprod : IntegrableOn (fun s ↦ ⟪Lp.negPart (w s), u' s⟫_ℝ) (Ioo 0 T) := by
      let B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ
      exact memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hmem hu'2)
    exact hprod.const_mul (-2)
  have hnw_cont : ContinuousOn (fun t ↦ ‖Lp.negPart (w t)‖ ^ 2) (Icc 0 T) :=
    (Lp.continuous_negPart.comp_continuousOn hw_cont).norm.pow 2
  have hnw_int : IntegrableOn (fun t ↦ ‖Lp.negPart (w t)‖ ^ 2) (Ioo 0 T) :=
    hnw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hw0_neg : Lp.negPart (w 0) = 0 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_negPart_eq_max (w 0), Lp.coeFn_zero ℝ 2 μ, hw0] with x hx hz hwx
    rw [hx, hz, Pi.zero_apply, max_eq_right (neg_nonpos.2 hwx)]
  have hgron_hyp : ∀ t ∈ Icc 0 T,
      ‖Lp.negPart (w t)‖ ^ 2 ≤ 0 + (2 * K) * ∫ s in 0..t, ‖Lp.negPart (w s)‖ ^ 2 := fun t ht ↦ by
    have hid := norm_Lp_negPart_sq_sub_eq_integral hT.le hwd hu'_int hw_cont hw_ae ht
    rw [hw0_neg, norm_zero, zero_pow two_ne_zero, sub_zero] at hid
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hle : -2 * ∫ s in 0..t, ⟪Lp.negPart (w s), u' s⟫_ℝ ≤
        ∫ s in 0..t, (2 * K) * ‖Lp.negPart (w s)‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_ae_restrict (hinner_int.mono_set hsub)
        ((hnw_int.mono_set hsub).const_mul (2 * K))
        (ae_restrict_of_ae_restrict_of_subset hsub hpt_gron)
    rw [intervalIntegral.integral_const_mul] at hle
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hnw_cont (by positivity) hgron_hyp
  intro t ht
  have hle0 : ‖Lp.negPart (w t)‖ ^ 2 ≤ 0 := by simpa using hgron t ht
  have hzero : Lp.negPart (w t) = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle0 (sq_nonneg _)))
  filter_upwards [Lp.coeFn_negPart_eq_max (w t), Lp.coeFn_zero ℝ 2 μ] with x hx hz
  have hmax : max (-w t x) 0 = 0 := by
    rw [← hx, hzero, hz, Pi.zero_apply]
  rw [Pi.zero_apply]
  linarith [le_max_left (-w t x) 0]

private lemma neg_weak_subsolution_hypotheses {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → W1p volume Ω 2}
    {u' w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hw_ae : (fun t ↦ W1p.value (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w)
    (hw0 : w 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0)
    (hbdy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      W1p.posPart ENNReal.ofNat_ne_top (u t) ∈ w1p0Submodule volume Ω 2)
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ ∈ w1p0Submodule volume Ω 2,
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value φ →
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u' t x * W1p.value φ x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            matrixBilinearForm (a x) (W1p.gradient φ x) (W1p.gradient (u t) x)) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * W1p.value (u t) x * W1p.value φ x) ≤ 0) :
    ((fun t ↦ W1p.value ((-u) t)) =ᵐ[volume.restrict (Ioo 0 T)] -w) ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] (-w) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        W1p.negPart ENNReal.ofNat_ne_top ((-u) t) ∈ w1p0Submodule volume Ω 2) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ φ ∈ w1p0Submodule volume Ω 2,
          0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value φ →
          0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-u') t x * W1p.value φ x) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              matrixBilinearForm (a x) (W1p.gradient φ x) (W1p.gradient ((-u) t) x)) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              c x * W1p.value ((-u) t) x * W1p.value φ x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hw_ae] with t ht
    rw [Pi.neg_apply, Pi.neg_apply, ← W1p.valueL_apply, map_neg, W1p.valueL_apply, ht]
  · filter_upwards [hw0, Lp.coeFn_neg (w 0)] with x h0 hn
    simp only [Pi.zero_apply] at h0 ⊢
    rw [Pi.neg_apply, hn, Pi.neg_apply]
    linarith
  · filter_upwards [hbdy] with t ht
    simpa [W1p.negPart_def, neg_neg] using ht
  · filter_upwards [hsub] with t ht φ hφ hφnn
    have h1 : (∫ x in (Ω : Set _), (-u') t x * W1p.value φ x) =
        -(∫ x in (Ω : Set _), u' t x * W1p.value φ x) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (u' t)] with x hnx
      rw [Pi.neg_apply, hnx, Pi.neg_apply, neg_mul]
    have h2 : (∫ x in (Ω : Set _), matrixBilinearForm (a x) (W1p.gradient φ x)
        (W1p.gradient ((-u) t) x)) =
        -(∫ x in (Ω : Set _), matrixBilinearForm (a x) (W1p.gradient φ x)
          (W1p.gradient (u t) x)) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      have hg : W1p.gradient ((-u) t) = -W1p.gradient (u t) := by
        simp only [Pi.neg_apply, ← W1p.gradientL_apply, map_neg]
      filter_upwards [hg ▸ Lp.coeFn_neg (W1p.gradient (u t))] with x hgx
      rw [hgx, Pi.neg_apply, map_neg]
    have h3 : (∫ x in (Ω : Set _), c x * W1p.value ((-u) t) x * W1p.value φ x) =
        -(∫ x in (Ω : Set _), c x * W1p.value (u t) x * W1p.value φ x) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_neg_ae (u t)] with x hvx
      rw [Pi.neg_apply, hvx, Pi.neg_apply]; ring
    rw [h1, h2, h3]
    linarith [ht φ hφ hφnn]

/-- **Weak parabolic Stampacchia minimum principle (`c ∈ L^∞(Ω)`)**: for `c ∈ L^∞(Ω)` on an
arbitrary open set `Ω ⊆ ℝ^d` (`d : ℕ`), a weak parabolic supersolution `u ∈ W^{1,2}(0, T; L²(Ω))
∩ L²(0, T; H¹(Ω))` with `u(0) ≥ 0` a.e. and `u(t)⁻ ∈ H¹₀(Ω)` a.e. satisfies `u(t) ≥ 0` a.e. on
`Ω` for every `t ∈ [0, T]`. -/
theorem weak_parabolic_minimum_principle_of_memLp_top {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T lam Lam : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → W1p volume Ω 2}
    {u' w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : IsW1pqOn (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T 2 2 u u')
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_ae : (fun t ↦ W1p.value (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w)
    (hw0 : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w 0)
    (hbdy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      W1p.negPart ENNReal.ofNat_ne_top (u t) ∈ w1p0Submodule volume Ω 2)
    (ha_ell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ ∈ w1p0Submodule volume Ω 2,
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value φ →
        0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u' t x * W1p.value φ x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            matrixBilinearForm (a x) (W1p.gradient φ x) (W1p.gradient (u t) x)) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * W1p.value (u t) x * W1p.value φ x)) :
    ∀ t ∈ Icc 0 T, 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w t := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  refine weak_parabolic_minimum_principle_core hT (ENNReal.toReal_nonneg (a := eLpNorm c ⊤ μ))
    hu hw_cont hw_ae hw0 hbdy ha_ell ha_meas ?_ hsup
  filter_upwards with t
  let v := W1p.negPart ENNReal.ofNat_ne_top (u t)
  have hprod_mem : MemLp (fun x ↦ W1p.value (u t) x * W1p.value v x) 1 μ := by
    let _ : ENNReal.HolderTriple 2 2 1 :=
      ⟨(ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp)).1
        (by simp [ENNReal.toReal_add]; norm_num)⟩
    exact MemLp.ae_eq (Eventually.of_forall fun _ ↦ rfl)
      ((Lp.memLp (W1p.value (u t))).mul (Lp.memLp (W1p.value v)))
  have hc_int : Integrable (fun x ↦ c x * W1p.value (u t) x * W1p.value v x) μ := by
    let _ : ENNReal.HolderTriple ⊤ 1 1 := ⟨by simp⟩
    have hm : MemLp (fun x ↦ c x * (W1p.value (u t) x * W1p.value v x)) 1 μ :=
      MemLp.ae_eq (Eventually.of_forall fun _ ↦ rfl) (hc.mul hprod_mem)
    exact memLp_one_iff_integrable.1 (MemLp.ae_eq (Eventually.of_forall fun x ↦ by ring) hm)
  refine ⟨hc_int, (integral_c_mul_sq_le_of_memLp_top hc v).trans ?_⟩
  exact le_add_of_nonneg_left (mul_nonneg (half_pos ha_ell.pos).le (sq_nonneg _))

/-- **Weak parabolic Stampacchia maximum principle (`c ∈ L^∞(Ω)`)**: for `c ∈ L^∞(Ω)` on an
arbitrary open set `Ω ⊆ ℝ^d`, a weak parabolic subsolution with `u(0) ≤ 0` a.e. and
`u(t)⁺ ∈ H¹₀(Ω)` a.e. satisfies `u(t) ≤ 0` a.e. on `Ω` for every `t ∈ [0, T]`. -/
theorem weak_parabolic_maximum_principle_of_memLp_top {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T lam Lam : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → W1p volume Ω 2}
    {u' w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : IsW1pqOn (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T 2 2 u u')
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_ae : (fun t ↦ W1p.value (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w)
    (hw0 : w 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0)
    (hbdy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      W1p.posPart ENNReal.ofNat_ne_top (u t) ∈ w1p0Submodule volume Ω 2)
    (ha_ell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ ∈ w1p0Submodule volume Ω 2,
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value φ →
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u' t x * W1p.value φ x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            matrixBilinearForm (a x) (W1p.gradient φ x) (W1p.gradient (u t) x)) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * W1p.value (u t) x * W1p.value φ x) ≤ 0) :
    ∀ t ∈ Icc 0 T, w t ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := neg_weak_subsolution_hypotheses hw_ae hw0 hbdy hsub
  have hmin := weak_parabolic_minimum_principle_of_memLp_top hT hu.neg hw_cont.neg
    h1 h2 h3 ha_ell ha_meas hc h4
  intro t ht
  filter_upwards [hmin t ht, Lp.coeFn_neg (w t)] with x hx hn
  simp only [Pi.zero_apply] at hx ⊢
  rw [Pi.neg_apply, hn, Pi.neg_apply] at hx
  linarith

/-- **Weak parabolic Stampacchia minimum principle (`c ∈ L²(Ω)`, `1 ≤ d ≤ 3`)**: on a bounded
`C^{1,1}` domain `Ω ⊆ ℝ^d` with `1 ≤ d ≤ 3` and `c ∈ L²(Ω)`, any weak parabolic supersolution
`u ∈ W^{1,2}(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω))` with `u(0) ≥ 0` a.e. and `u(t)⁻ ∈ H¹₀(Ω)` a.e.
satisfies `u(t) ≥ 0` a.e. on `Ω` for every `t ∈ [0, T]`. -/
theorem weak_parabolic_minimum_principle_of_memLp_two {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {T lam Lam : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → W1p volume Ω 2}
    {u' w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : IsW1pqOn (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T 2 2 u u')
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_ae : (fun t ↦ W1p.value (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w)
    (hw0 : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w 0)
    (hbdy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      W1p.negPart ENNReal.ofNat_ne_top (u t) ∈ w1p0Submodule volume Ω 2)
    (ha_ell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ ∈ w1p0Submodule volume Ω 2,
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value φ →
        0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u' t x * W1p.value φ x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            matrixBilinearForm (a x) (W1p.gradient φ x) (W1p.gradient (u t) x)) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * W1p.value (u t) x * W1p.value φ x)) :
    ∀ t ∈ Icc 0 T, 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w t := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨K, hK0, hK⟩ := integral_c_mul_sq_le_of_memLp_two_of_isC11Domain hd hd3 hΩ hc ha_ell.pos
  obtain ⟨C6, _, hL6⟩ := PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_eLpNorm_le_w1p hΩ
    (p := 2) (q := 6) (by norm_num) (inv_two_le_inv_six_add_inv_nat hd hd3)
  refine weak_parabolic_minimum_principle_core hT hK0 hu hw_cont hw_ae hw0 hbdy
    ha_ell ha_meas ?_ hsup
  filter_upwards with t
  let v := W1p.negPart ENNReal.ofNat_ne_top (u t)
  obtain ⟨hmem6u, _⟩ := hL6 (u t)
  obtain ⟨hmem6v, _⟩ := hL6 v
  let _ : ENNReal.HolderTriple 6 6 3 :=
    ⟨(ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp)).1
      (by simp [ENNReal.toReal_add]; norm_num)⟩
  let _ : ENNReal.HolderTriple 2 3 (6 / 5 : ℝ≥0∞) :=
    ⟨(ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩)
        (ENNReal.inv_ne_top.2 (by simp))).1
      (by simp [ENNReal.toReal_add, ENNReal.div_eq_inv_mul]; norm_num)⟩
  have huv3 : MemLp (fun x ↦ W1p.value (u t) x * W1p.value v x) 3 μ :=
    MemLp.ae_eq (Eventually.of_forall fun _ ↦ rfl) (hmem6u.mul hmem6v)
  have hc_int : Integrable (fun x ↦ c x * W1p.value (u t) x * W1p.value v x) μ := by
    have hc_prod : MemLp (fun x ↦ c x * (W1p.value (u t) x * W1p.value v x)) (6 / 5) μ :=
      MemLp.ae_eq (Eventually.of_forall fun _ ↦ rfl) (hc.mul huv3)
    let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
    have h65 : (1 : ℝ≥0∞) ≤ 6 / 5 := by
      rw [show (1 : ℝ≥0∞) = 5 / 5 from (ENNReal.div_self (by norm_num) (by simp)).symm]
      exact ENNReal.div_le_div_right (by norm_num) 5
    exact (hc_prod.integrable h65).congr (Eventually.of_forall fun x ↦ by ring)
  exact ⟨hc_int, (hK v).2⟩

/-- **Weak parabolic Stampacchia maximum principle (`c ∈ L²(Ω)`, `1 ≤ d ≤ 3`)**: on a bounded
`C^{1,1}` domain `Ω ⊆ ℝ^d` with `1 ≤ d ≤ 3` and `c ∈ L²(Ω)`, any weak parabolic subsolution with
`u(0) ≤ 0` a.e. and `u(t)⁺ ∈ H¹₀(Ω)` a.e. satisfies `u(t) ≤ 0` a.e. on `Ω` for every
`t ∈ [0, T]`. -/
theorem weak_parabolic_maximum_principle_of_memLp_two {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {T lam Lam : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → W1p volume Ω 2}
    {u' w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : IsW1pqOn (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T 2 2 u u')
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_ae : (fun t ↦ W1p.value (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w)
    (hw0 : w 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0)
    (hbdy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      W1p.posPart ENNReal.ofNat_ne_top (u t) ∈ w1p0Submodule volume Ω 2)
    (ha_ell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ ∈ w1p0Submodule volume Ω 2,
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value φ →
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u' t x * W1p.value φ x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            matrixBilinearForm (a x) (W1p.gradient φ x) (W1p.gradient (u t) x)) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * W1p.value (u t) x * W1p.value φ x) ≤ 0) :
    ∀ t ∈ Icc 0 T, w t ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := neg_weak_subsolution_hypotheses hw_ae hw0 hbdy hsub
  have hmin := weak_parabolic_minimum_principle_of_memLp_two hd hd3 hΩ hT hu.neg hw_cont.neg
    h1 h2 h3 ha_ell ha_meas hc h4
  intro t ht
  filter_upwards [hmin t ht, Lp.coeFn_neg (w t)] with x hx hn
  simp only [Pi.zero_apply] at hx ⊢
  rw [Pi.neg_apply, hn, Pi.neg_apply] at hx
  linarith

end ParabolicComparison

/-! ### Part 5: Active `[Nontrivial]` unit-ball witness in `ℝ³` (`c ∈ L² \ L^∞`) -/

section Witness

/-- Active `[Nontrivial]` witness on `B₁(0) ⊂ ℝ³`: there exist a bounded `C^{1,1}` domain `Ω`,
an unbounded coefficient `c ∈ L²(Ω) \ L^∞(Ω)` (`c ≥ 0`), and a stationary positive `H¹(Ω)`
function `u(t, x) = (1 - ‖x‖²) + 1` satisfying all hypotheses of
`weak_parabolic_minimum_principle_of_memLp_two` with non-vanishing solution `u(t) ≥ 1` a.e. -/
theorem weak_parabolic_comparison_ball_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (hΩ : IsC11Domain (by norm_num : 0 < 3) (Ω : Set (EuclideanSpace ℝ (Fin 3))))
      (c : EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : ℝ → W1p volume Ω 2)
      (u' w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))),
      MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ¬ MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      IsW1pqOn (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 1 2 2 u u' ∧
      ContinuousOn w (Icc 0 1) ∧
      (fun t ↦ W1p.value (u t)) =ᵐ[volume.restrict (Ioo 0 1)] w ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] w 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 1),
        W1p.negPart ENNReal.ofNat_ne_top (u t) ∈ w1p0Submodule volume Ω 2) ∧
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin 3)))
        (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 1),
        ∀ φ ∈ w1p0Submodule volume Ω 2,
          0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] W1p.value φ →
          0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), u' t x * W1p.value φ x) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
              matrixBilinearForm 1 (W1p.gradient φ x) (W1p.gradient (u t) x)) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
              c x * W1p.value (u t) x * W1p.value φ x)) ∧
      (∀ t ∈ Icc 0 1, 1 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] w t) := by
  intro Ω
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  have hd : 0 < (3 : ℕ) := by norm_num
  obtain ⟨hΩ, u_quad, hu_quad_val₀, -, hu_quad_op, -⟩ :=
    calderonZygmund_ball_quadratic_strong_witness hd zero_lt_one (p := 2) (by norm_num)
  have hu_quad_val : (Wkp.value 2 u_quad : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ]
      fun x ↦ 1 - ‖x‖ ^ 2 := by simpa only [one_pow] using hu_quad_val₀
  have hu_quad_lap : (wkpWeakLaplacian u_quad : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ]
      fun _ ↦ -(2 * (3 : ℝ)) :=
    (PaperLib.Analysis.EllipticPDE.wkpWeakLaplacian_ae_eq_strongNonDivergenceOp u_quad).trans
      hu_quad_op
  obtain ⟨f_unbdd, hf_mem2, hf_not_top⟩ :=
    PaperLib.Sobolev.exists_memLp_two_not_memLp_top_unitBall (d := 3) (by norm_num)
  let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ |f_unbdd x|
  have hc_mem2 : MemLp c 2 μ := hf_mem2.norm
  have hc_not_top : ¬ MemLp c ⊤ μ := fun hc_top ↦
    hf_not_top (hc_top.mono hf_mem2.aestronglyMeasurable (Eventually.of_forall fun x ↦ by simp [c]))
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
  let u₀ : W1p volume Ω 2 := Wkp.firstOrder 1 u_quad + W1p.const 1
  have hu₀_val : (W1p.value u₀ : _ → ℝ) =ᵐ[μ] fun x ↦ (1 - ‖x‖ ^ 2) + 1 := by
    have h1 : W1p.value u₀ = W1p.value (Wkp.firstOrder 1 u_quad) + W1p.value (W1p.const 1) := by
      simp only [u₀, ← W1p.valueL_apply, map_add]
    rw [h1]
    filter_upwards [Lp.coeFn_add (W1p.value (Wkp.firstOrder 1 u_quad)) (W1p.value (W1p.const 1)),
      hu_quad_val, Lp.coeFn_const 2 μ (1 : ℝ)] with x hadd hqv hc1
    rw [hadd, Pi.add_apply, Wkp.value_firstOrder, hqv, W1p.value_const, hc1, Function.const_apply]
  have hu₀_ge1 : ∀ᵐ x ∂μ, (1 : ℝ) ≤ W1p.value u₀ x := by
    filter_upwards [hu₀_val, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hmem
    have hx_lt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hmem
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [hx]; linarith
  have hneg0 : W1p.negPart ENNReal.ofNat_ne_top u₀ = 0 := by
    have hv0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
    refine W1p.ext_value (Lp.ext ?_)
    rw [hv0]
    filter_upwards [W1p.value_negPart_ae ENNReal.ofNat_ne_top u₀, Lp.coeFn_zero ℝ 2 μ, hu₀_ge1]
      with x h1 h2 hx
    rw [h1, h2, Pi.zero_apply, max_eq_right (by linarith)]
  let u : ℝ → W1p volume Ω 2 := fun _ ↦ u₀
  let u' : ℝ → Lp ℝ 2 μ := fun _ ↦ 0
  let w : ℝ → Lp ℝ 2 μ := fun _ ↦ W1p.value u₀
  have hw1pq : IsW1pqOn (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 1 2 2 u u' := by
    refine ⟨memLp_const u₀, MemLp.zero, ?_⟩
    simpa [W1p.valueL_apply, u, u'] using hasWeakLineDerivOn_const (W1p.value u₀)
  have hsup : ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      ∀ φ ∈ w1p0Submodule volume Ω 2, 0 ≤ᵐ[μ] W1p.value φ →
      0 ≤ (∫ x in (Ω : Set _), u' t x * W1p.value φ x) +
        (∫ x in (Ω : Set _), matrixBilinearForm 1 (W1p.gradient φ x) (W1p.gradient (u t) x)) +
        (∫ x in (Ω : Set _), c x * W1p.value (u t) x * W1p.value φ x) := by
    refine Eventually.of_forall fun _ φ hφ hφnn ↦ ?_
    have h1 : ∫ x in (Ω : Set _), u' 0 x * W1p.value φ x = 0 := by
      have hz : (fun x ↦ (0 : Lp ℝ 2 μ) x * W1p.value φ x) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hz, integral_zero]
    have h2 : 0 ≤ ∫ x in (Ω : Set _),
        matrixBilinearForm 1 (W1p.gradient φ x) (W1p.gradient u₀ x) := by
      have hgrad_u₀ : W1p.gradient u₀ = W1p.gradient (Wkp.firstOrder 1 u_quad) := by
        simpa [u₀] using W1p.gradient_add_const (Wkp.firstOrder 1 u_quad) 1
      have hid : ∫ x in (Ω : Set _), matrixBilinearForm 1 (W1p.gradient φ x) (W1p.gradient u₀ x) =
          ∫ x in (Ω : Set _), -(wkpWeakLaplacian u_quad : _ → ℝ) x * W1p.value φ x := by
        rw [hgrad_u₀]
        calc ∫ x in (Ω : Set _),
              matrixBilinearForm 1 (W1p.gradient φ x) (W1p.gradient (Wkp.firstOrder 1 u_quad) x)
            = ∫ x in (Ω : Set _),
                ⟪W1p.gradient (Wkp.firstOrder 1 u_quad) x, W1p.gradient φ x⟫_ℝ := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              dsimp only
              rw [matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct,
                star_trivial, dotProduct_comm]
          _ = ∫ x in (Ω : Set _), -(wkpWeakLaplacian u_quad : _ → ℝ) x * W1p.value φ x :=
              (PaperLib.Analysis.EllipticPDE.integral_neg_wkpWeakLaplacian_mul_of_mem_w1p0
                u_quad hφ).symm
      rw [hid]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hu_quad_lap, hφnn] with x hlap hxφ
      rw [Pi.zero_apply] at hxφ ⊢
      rw [hlap]
      nlinarith
    have h3 : 0 ≤ ∫ x in (Ω : Set _), c x * W1p.value u₀ x * W1p.value φ x := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hu₀_ge1, hφnn] with x hxu hxφ
      rw [Pi.zero_apply] at hxφ ⊢
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hxφ
    change 0 ≤ (∫ x in (Ω : Set _), u' 0 x * W1p.value φ x) +
      (∫ x in (Ω : Set _), matrixBilinearForm 1 (W1p.gradient φ x) (W1p.gradient u₀ x)) +
      (∫ x in (Ω : Set _), c x * W1p.value u₀ x * W1p.value φ x)
    linarith
  refine ⟨hΩ, c, u, u', w, hc_mem2, hc_not_top, hw1pq, continuousOn_const, EventuallyEq.rfl,
    hu₀_ge1.mono (fun _ hx ↦ by dsimp [w]; linarith),
    Eventually.of_forall (fun _ ↦ by
      change W1p.negPart ENNReal.ofNat_ne_top u₀ ∈ w1p0Submodule volume Ω 2
      rw [hneg0]; exact (w1p0Submodule volume Ω 2).zero_mem),
    uniformlyEllipticOn_const_one_one _, hsup, fun _ _ ↦ hu₀_ge1⟩

end Witness

end TauCeti.PDE
