/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# $L^r(\partial\Omega)$ Sobolev Boundary Trace Embedding on Bounded Lipschitz Domains

This module establishes the full-range $L^r(\partial\Omega)$ boundary trace embedding for
$H^1(\Omega) = W^{1,2}(\Omega)$ on bounded Lipschitz domains $\Omega \subset \mathbb{R}^d$
($d \ge 2$) for all finite exponents $1 \le r < \infty$ satisfying $(d - 2) r \le 2 (d - 1)$
(Adams--Fournier, Theorem 5.36; Gagliardo; Nečas), i.e., $1 \le r \le \frac{2(d - 1)}{d - 2}$
when $d \ge 3$ and all $1 \le r < \infty$ when $d = 2$.

## Main declarations

* `SobolevTrace.exists_eLpNorm_frontierTrace_le`, `SobolevTrace.memLp_frontierTrace`,
  `SobolevTrace.frontierTraceLpL`, `SobolevTrace.frontierTraceLpL_ae_eq`,
  `SobolevTrace.frontierTraceLpL_ae_eq_of_continuousOn`:
  $L^r(\partial\Omega)$ trace estimate and continuous linear trace operator on bounded Lipschitz
  domains in `WithLp 2 (ℝ × E)` with respect to `PaperLib.frontierSurfaceMeasure`.
* `SobolevTrace.exists_eLpNorm_euclideanFrontierTraceL_le`,
  `SobolevTrace.memLp_euclideanFrontierTraceL`, `SobolevTrace.euclideanFrontierTraceLpL`,
  `SobolevTrace.euclideanFrontierTraceLpL_ae_eq`,
  `SobolevTrace.euclideanFrontierTraceLpL_ae_eq_of_continuousOn`:
  the corresponding $L^r(\partial\Omega)$ trace estimate and continuous linear trace operator on
  bounded Lipschitz domains in `EuclideanSpace ℝ (Fin m)` (`2 ≤ m`) with respect to
  `TauCeti.PDE.euclideanSurfaceMeasure`.
* `SobolevTrace.exists_pos_norm_euclideanFrontierTraceLpL_ball3_critical`:
  non-vacuity witness on the 3D unit ball $B(0, 1) \subset \mathbb{R}^3$ at the critical trace
  exponent $r = 4$ with strictly positive boundary trace norm.
* `SobolevTrace.not_memLp_const_one_frontier_euclideanUpperHalfSpace`,
  `SobolevTrace.not_exists_eLpNorm_euclideanFrontierTraceL_le_of_supercritical`,
  `SobolevTrace.not_exists_eLpNorm_euclideanFrontierTraceL_le_ball_supercritical`:
  sharpness counterexamples demonstrating that boundedness of $\Omega$ cannot be omitted (on
  $\mathbb{R}^m_+$ for $m \ge 2$) and that the critical exponent threshold $(m - 2) r \le 2(m - 1)$
  cannot be exceeded (for $m \ge 3$).
-/

public section

noncomputable section

namespace SobolevTrace

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open PaperLib.Analysis.Sobolev hiding euclideanFrontierTraceLpL
  euclideanFrontierTraceLpL_ae_eq_of_continuousOn
open TauCeti
open TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### Private helpers for the $r > 2$ boundary trace estimate -/

section SupercriticalHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Elementary superadditivity `a^r + b^r ≤ (a + b)^r` for `a, b ≥ 0` and `r ≥ 1`. -/
private lemma rpow_add_rpow_le_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  have hr0 : r ≠ 0 := by linarith
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, hr0]
  · have hta : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha hab_pos.le, (div_le_one hab_pos).2 (by linarith)⟩
    have htb : b / (a + b) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hb hab_pos.le, (div_le_one hab_pos).2 (by linarith)⟩
    have h1 : (a / (a + b)) ^ r ≤ a / (a + b) := by
      rcases eq_or_lt_of_le hta.1 with h0 | hpos
      · rw [← h0, Real.zero_rpow hr0]
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos hta.2 hr).trans_eq (Real.rpow_one _)
    have h2 : (b / (a + b)) ^ r ≤ b / (a + b) := by
      rcases eq_or_lt_of_le htb.1 with h0 | hpos
      · rw [← h0, Real.zero_rpow hr0]
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos htb.2 hr).trans_eq (Real.rpow_one _)
    have hsum : (a / (a + b)) ^ r + (b / (a + b)) ^ r ≤ 1 := by
      calc (a / (a + b)) ^ r + (b / (a + b)) ^ r
          ≤ a / (a + b) + b / (a + b) := add_le_add h1 h2
        _ = (a + b) / (a + b) := (add_div a b (a + b)).symm
        _ = 1 := div_self hab_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab_pos.le r)
    rw [one_mul, add_mul,
      Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos r).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos r).ne'] at hmul
    exact hmul

/-- Smooth regularization `g_ε(x) = ((φ x)^2 + ε^2)^(q/2) - ε^q` as a test function on `⊤`. -/
private def rpowRegTestFun
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) {q ε : ℝ} (hε : 0 < ε) :
    𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) :=
  TestFunction.mk
    (fun x ↦ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) - ε ^ q)
    (by
      have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (φ x) ^ 2 + ε ^ 2) :=
        (φ.contDiff.pow 2).add contDiff_const
      have hpow : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2)) := by
        rw [contDiff_iff_contDiffAt]
        intro x
        have hpos : (φ x) ^ 2 + ε ^ 2 ≠ 0 := by positivity
        exact (Real.contDiffAt_rpow_const_of_ne hpos).comp x hbase.contDiffAt
      exact hpow.sub contDiff_const)
    (by
      refine IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) ?_
      refine closure_minimal (fun x hx ↦ subset_tsupport _ ?_) (isClosed_tsupport _)
      rw [Function.mem_support] at hx ⊢
      intro hφ0
      apply hx
      simp only [hφ0, zero_pow two_ne_zero, zero_add]
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      have hexp : (2 : ℝ) * (q / 2) = q := by ring
      simp [hexp])
    (by intro _ _; trivial)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bounds and gradient norm estimate for `rpowRegTestFun φ hε`. -/
private lemma rpowRegTestFun_props
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) {q ε : ℝ} (hq : 2 < q) (hε : 0 < ε)
    (x : WithLp 2 (ℝ × E)) :
    |φ x| ^ q ≤ rpowRegTestFun φ (q := q) hε x ∧
      0 ≤ rpowRegTestFun φ (q := q) hε x ∧
      rpowRegTestFun φ (q := q) hε x ≤ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) ∧
      ‖∇ (rpowRegTestFun φ (q := q) hε : WithLp 2 (ℝ × E) → ℝ) x‖ ≤
        q * ((φ x) ^ 2 + ε ^ 2) ^ ((q - 1) / 2) *
          ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ := by
  have hbase_pos : 0 < (φ x) ^ 2 + ε ^ 2 := by positivity
  have h1 : |φ x| ^ q ≤ rpowRegTestFun φ (q := q) hε x := by
    change |φ x| ^ q ≤ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) - ε ^ q
    have ha : ((φ x) ^ 2) ^ (q / 2) = |φ x| ^ q := by
      rw [← sq_abs (φ x), ← Real.rpow_natCast |φ x| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    have hb : (ε ^ 2) ^ (q / 2) = ε ^ q := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      congr 1; push_cast; ring
    have hsup := rpow_add_rpow_le_add_rpow (sq_nonneg (φ x)) (sq_nonneg ε) (by linarith : 1 ≤ q / 2)
    rw [ha, hb] at hsup
    linarith
  have h2 : 0 ≤ rpowRegTestFun φ (q := q) hε x := (Real.rpow_nonneg (abs_nonneg _) q).trans h1
  have h3 : rpowRegTestFun φ (q := q) hε x ≤ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) := by
    change ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) - ε ^ q ≤ _
    linarith [Real.rpow_nonneg hε.le q]
  have h4 : ‖∇ (rpowRegTestFun φ (q := q) hε : WithLp 2 (ℝ × E) → ℝ) x‖ ≤
      q * ((φ x) ^ 2 + ε ^ 2) ^ ((q - 1) / 2) *
        ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ := by
    have hφd :
        HasFDerivAt (φ : WithLp 2 (ℝ × E) → ℝ) (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x) x :=
      (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hsq : HasFDerivAt (fun y ↦ (φ y) ^ 2 + ε ^ 2)
        ((2 * φ x) • fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x) x := by
      have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * φ x) (φ x) := by
        simpa using ((hasDerivAt_pow 2 (φ x)).add_const (ε ^ 2))
      exact hpow2.comp_hasFDerivAt x hφd
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (q / 2) - ε ^ q)
        ((q / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1)) ((φ x) ^ 2 + ε ^ 2) := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hbase_pos.ne')).sub_const (ε ^ q)
    have hcomp := hrpow.comp_hasFDerivAt x hsq
    have hfderiv : fderiv ℝ (rpowRegTestFun φ (q := q) hε : WithLp 2 (ℝ × E) → ℝ) x =
        ((q / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * (2 * φ x)) •
          fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x := by
      change fderiv ℝ ((fun t : ℝ ↦ t ^ (q / 2) - ε ^ q) ∘ fun y ↦ (φ y) ^ 2 + ε ^ 2) x = _
      rw [hcomp.fderiv, smul_smul]
    have hgnorm : ∀ f : WithLp 2 (ℝ × E) → ℝ, ‖∇ f x‖ = ‖fderiv ℝ f x‖ := fun f ↦ by
      simp only [gradient, LinearIsometryEquiv.norm_map]
    rw [hgnorm, hgnorm, hfderiv, norm_smul, Real.norm_eq_abs]
    have habs : |(q / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * (2 * φ x)| ≤
        q * ((φ x) ^ 2 + ε ^ 2) ^ ((q - 1) / 2) := by
      have hsimp : (q / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * (2 * φ x) =
          q * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * φ x := by ring
      rw [hsimp, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q),
        abs_of_pos (Real.rpow_pos_of_pos hbase_pos _)]
      have hφ_le : |φ x| ≤ ((φ x) ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      calc q * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * |φ x|
          ≤ q * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * ((φ x) ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by gcongr
        _ = q * (((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * ((φ x) ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ)) := by
            ring
        _ = q * ((φ x) ^ 2 + ε ^ 2) ^ ((q - 1) / 2) := by
            rw [← Real.rpow_add hbase_pos]; congr 2; ring
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  exact ⟨h1, h2, h3, h4⟩

/-- Test-function boundary trace estimate: for `q > 2`,
`∫_∂Ω |φ|^q dσ ≤ ‖T₁‖ * (∫_Ω |φ|^q + q * ∫_Ω |φ|^(q-1) ‖∇φ‖)`. -/
private lemma testFun_frontierTrace_rpow_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq : 2 < q) (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let T₁ := W1p.frontierTrace (p := 1) ENNReal.one_ne_top hΩ hb
    ∫⁻ x, ENNReal.ofReal (|φ x| ^ q)
        ∂PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) ≤
      ENNReal.ofReal (‖T₁‖ * ((∫ x in (Ω : Set _), |φ x| ^ q ∂volume) +
        q * ∫ x in (Ω : Set _),
          |φ x| ^ (q - 1) * ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ∂volume)) := by
  intro T₁
  let X := WithLp 2 (ℝ × E)
  let σ := PaperLib.frontierSurfaceMeasure (Ω : Set X)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_le1 (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂σ ≤
        ENNReal.ofReal (‖T₁‖ *
          ((∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume) +
            q * ∫ x in (Ω : Set X),
              ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume)) := by
    let g := rpowRegTestFun φ (q := q) (hε_pos n)
    let w : W1p volume Ω 1 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 1 g)
    have htr_ae : (T₁ w : X → ℝ) =ᵐ[σ] g :=
      W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.one_ne_top hΩ hb
        g.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top g)
    have hval_ae : (W1p.value w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] g :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top g
    have hgrad_ae : (W1p.gradient w : X → X) =ᵐ[volume.restrict (Ω : Set X)] ∇ (g : X → ℝ) :=
      (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
        (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 1) g))
    have hnorm_T : ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂σ ≤ ENNReal.ofReal ‖T₁ w‖ := by
      have h1 : ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂σ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂σ :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (rpowRegTestFun_props φ hq (hε_pos n) x).1
      have h2 : ∫⁻ x, ENNReal.ofReal (g x) ∂σ = ∫⁻ x, ‖(T₁ w : X → ℝ) x‖ₑ ∂σ := by
        refine lintegral_congr_ae (htr_ae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, Real.eNorm_eq_ofReal (rpowRegTestFun_props φ hq (hε_pos n) x).2.1]
      have h3 : ∫⁻ x, ‖(T₁ w : X → ℝ) x‖ₑ ∂σ = ENNReal.ofReal ‖T₁ w‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (T₁ w)),
          eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (T₁ w))]
      exact h1.trans (h2.trans h3).le
    have hnorm_val : ‖W1p.value w‖ ≤
        ∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume := by
      have hmem :
          IntegrableOn (fun x ↦ ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2)) (Ω : Set X) volume :=
        (((φ.continuous.pow 2).add continuous_const).rpow_const
          (fun _ ↦ Or.inr (by linarith))).continuousOn.integrableOn_compact
          hb.isCompact_closure |>.mono_set subset_closure
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (W1p.value w))]
      have hcongr : ∫⁻ x in (Ω : Set X), ‖(W1p.value w : X → ℝ) x‖ₑ ∂volume =
          ∫⁻ x in (Ω : Set X), ENNReal.ofReal (g x) ∂volume := by
        refine lintegral_congr_ae (hval_ae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, Real.eNorm_eq_ofReal (rpowRegTestFun_props φ hq (hε_pos n) x).2.1]
      rw [hcongr]
      have hle : ∫⁻ x in (Ω : Set X), ENNReal.ofReal (g x) ∂volume ≤
          ENNReal.ofReal (∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hmem
          (Filter.Eventually.of_forall fun _ ↦ by positivity)]
        exact lintegral_mono fun x ↦
          ENNReal.ofReal_le_ofReal (rpowRegTestFun_props φ hq (hε_pos n) x).2.2.1
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity))
    have hnorm_grad : ‖W1p.gradient w‖ ≤
        q * ∫ x in (Ω : Set X),
          ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume := by
      have hcont_rhs : Continuous
          (fun x ↦ ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖) :=
        (((φ.continuous.pow 2).add continuous_const).rpow_const
          (fun _ ↦ Or.inr (by linarith))).mul (φ.contDiff.continuous_gradient (by simp)).norm
      have hmem : IntegrableOn
          (fun x ↦ ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖)
          (Ω : Set X) volume :=
        (hcont_rhs.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (W1p.gradient w))]
      have hcongr : ∫⁻ x in (Ω : Set X), ‖(W1p.gradient w : X → X) x‖ₑ ∂volume =
          ∫⁻ x in (Ω : Set X), ENNReal.ofReal ‖∇ (g : X → ℝ) x‖ ∂volume := by
        refine lintegral_congr_ae (hgrad_ae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, ofReal_norm]
      rw [hcongr]
      have hle : ∫⁻ x in (Ω : Set X), ENNReal.ofReal ‖∇ (g : X → ℝ) x‖ ∂volume ≤
          ENNReal.ofReal (q * ∫ x in (Ω : Set X),
            ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume) := by
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hmem.const_mul q)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)]
        refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
        have := (rpowRegTestFun_props φ hq (hε_pos n) x).2.2.2
        linarith
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (by linarith) (integral_nonneg fun _ ↦ by positivity)))
    have hTw : ‖T₁ w‖ ≤ ‖T₁‖ *
        ((∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume) +
          q * ∫ x in (Ω : Set X),
            ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume) :=
      calc ‖T₁ w‖ ≤ ‖T₁‖ * ‖w‖ := T₁.le_opNorm w
        _ ≤ ‖T₁‖ * (‖W1p.value w‖ + ‖W1p.gradient w‖) :=
            mul_le_mul_of_nonneg_left (W1p.norm_le_norm_value_add_norm_gradient w) (norm_nonneg T₁)
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hnorm_val hnorm_grad) (norm_nonneg T₁)
    exact hnorm_T.trans (ENNReal.ofReal_le_ofReal hTw)
  have hlim1 : Tendsto (fun n ↦ ∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume)
      atTop (𝓝 (∫ x in (Ω : Set X), |φ x| ^ q ∂volume)) := by
    have hdom : IntegrableOn (fun x ↦ ((φ x) ^ 2 + 1) ^ (q / 2)) (Ω : Set X) volume :=
      (((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).continuousOn.integrableOn_compact
        hb.isCompact_closure |>.mono_set subset_closure
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ((φ x) ^ 2 + 1) ^ (q / 2))
      (fun n ↦ (((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).aestronglyMeasurable)
      hdom
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (by positivity)
          (by nlinarith [hε_pos n, hε_le1 n]) (by linarith))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hbase : Tendsto (fun n ↦ (φ x) ^ 2 + (ε n) ^ 2) atTop (𝓝 ((φ x) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε_lim.pow 2)
    have hpow := (Real.continuous_rpow_const (by linarith : 0 ≤ q / 2)).continuousAt.tendsto.comp
      hbase
    have heq : ((φ x) ^ 2) ^ (q / 2) = |φ x| ^ q := by
      rw [← sq_abs (φ x), ← Real.rpow_natCast |φ x| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    simpa only [Function.comp_def, heq] using hpow
  have hlim2 : Tendsto
      (fun n ↦ ∫ x in (Ω : Set X),
        ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume)
      atTop (𝓝 (∫ x in (Ω : Set X), |φ x| ^ (q - 1) * ‖∇ (φ : X → ℝ) x‖ ∂volume)) := by
    have hdom : IntegrableOn
        (fun x ↦ ((φ x) ^ 2 + 1) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖) (Ω : Set X) volume :=
      ((((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).mul
        (φ.contDiff.continuous_gradient (by simp)).norm).continuousOn.integrableOn_compact
        hb.isCompact_closure |>.mono_set subset_closure
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ((φ x) ^ 2 + 1) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖)
      (fun n ↦ ((((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).mul
        (φ.contDiff.continuous_gradient (by simp)).norm).aestronglyMeasurable)
      hdom
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by nlinarith [hε_pos n, hε_le1 n]) (by linarith))
          (norm_nonneg _))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hbase : Tendsto (fun n ↦ (φ x) ^ 2 + (ε n) ^ 2) atTop (𝓝 ((φ x) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε_lim.pow 2)
    have hpow := (Real.continuous_rpow_const
      (by linarith : 0 ≤ (q - 1) / 2)).continuousAt.tendsto.comp hbase
    have heq : ((φ x) ^ 2) ^ ((q - 1) / 2) = |φ x| ^ (q - 1) := by
      rw [← sq_abs (φ x), ← Real.rpow_natCast |φ x| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    simpa only [Function.comp_def, heq] using hpow.mul tendsto_const_nhds
  have hrhs_lim : Tendsto
      (fun n ↦ ENNReal.ofReal (‖T₁‖ *
        ((∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume) +
          q * ∫ x in (Ω : Set X),
            ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume)))
      atTop
      (𝓝 (ENNReal.ofReal (‖T₁‖ * ((∫ x in (Ω : Set X), |φ x| ^ q ∂volume) +
        q * ∫ x in (Ω : Set X), |φ x| ^ (q - 1) * ‖∇ (φ : X → ℝ) x‖ ∂volume)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hlim1.add (tendsto_const_nhds.mul hlim2)))
  exact ge_of_tendsto hrhs_lim (Filter.Eventually.of_forall hstep)

/-- Convert `eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (C * U)` into
`∫ |f|^r ≤ (C * U)^r`. -/
private lemma setIntegral_abs_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {r C U : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hf : AEStronglyMeasurable f μ)
    (hle : eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (C * U)) :
    ∫ x, |f x| ^ r ∂μ ≤ (C * U) ^ r := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have hlint_le : ∫⁻ x, ENNReal.ofReal (|f x| ^ r) ∂μ ≤ ENNReal.ofReal ((C * U) ^ r) := by
    have hpow := ENNReal.rpow_le_rpow hle hr.le
    rw [eLpNorm_eq_eLpNorm' hr_ne0 hr_top hf, htoReal,
      ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC hU) hr.le] at hpow
    refine (lintegral_mono fun x ↦ ?_).trans hpow
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le, Real.eNorm_eq_ofReal_abs]
  have hint : Integrable (fun x ↦ |f x| ^ r) μ := by
    refine ⟨(hf.norm.aemeasurable.pow_const r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (lintegral_mono fun x ↦ ?_).trans_lt (hlint_le.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (mul_nonneg hC hU) r),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  exact hlint_le

/-- Pure real arithmetic combining the `L^q` and `L^{2(q-1)}` interior estimates. -/
private lemma real_supercritical_combine {q Cq Cs T₁N U I₁ I₂ : ℝ}
    (hq : 2 < q) (hCq : 0 ≤ Cq) (hCs : 0 ≤ Cs) (hT : 0 ≤ T₁N) (hU : 0 ≤ U)
    (hI₁ : I₁ ≤ (Cq * U) ^ q) (hI₂ : I₂ ≤ (Cs * U) ^ (q - 1) * U) :
    T₁N * (I₁ + q * I₂) ≤ (1 + T₁N * (Cq ^ q + q * Cs ^ (q - 1))) * U ^ q := by
  have hq_split : (Cq * U) ^ q = Cq ^ q * U ^ q := Real.mul_rpow hCq hU
  have hs_split : (Cs * U) ^ (q - 1) * U = Cs ^ (q - 1) * U ^ q := by
    rw [Real.mul_rpow hCs hU, mul_assoc]
    congr 1
    rcases eq_or_lt_of_le hU with rfl | hpos
    · rw [mul_zero, Real.zero_rpow (by linarith)]
    · calc U ^ (q - 1) * U = U ^ (q - 1) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = U ^ (q - 1 + 1) := (Real.rpow_add hpos _ _).symm
        _ = U ^ q := by ring_nf
  have h1 : T₁N * (I₁ + q * I₂) ≤ T₁N * (Cq ^ q * U ^ q + q * (Cs ^ (q - 1) * U ^ q)) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (hq_split ▸ hI₁) (mul_le_mul_of_nonneg_left (hs_split ▸ hI₂) (by linarith))) hT
  have h2 : T₁N * (Cq ^ q * U ^ q + q * (Cs ^ (q - 1) * U ^ q)) =
      T₁N * (Cq ^ q + q * Cs ^ (q - 1)) * U ^ q := by ring
  nlinarith [Real.rpow_nonneg hU q]

/-- Test-function boundary trace `L^q` bound given interior `L^q` and `L^{2(q-1)}` estimates. -/
private lemma testFun_supercritical_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq_gt2 : 2 < q) {Cq Cs : ℝ≥0}
    (hCq : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict (Ω : Set _)) ≤ Cq * ‖u‖ₑ)
    (hCs : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (ENNReal.ofReal (2 * (q - 1))) (volume.restrict (Ω : Set _)) ≤
        Cs * ‖u‖ₑ)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let T₁ := W1p.frontierTrace (p := 1) ENNReal.one_ne_top hΩ hb
    let K : ℝ := 1 + ‖T₁‖ * ((Cq : ℝ) ^ q + q * (Cs : ℝ) ^ (q - 1))
    let uφ : W1p volume Ω 2 :=
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    ∫⁻ x, ENNReal.ofReal (|φ x| ^ q)
        ∂PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) ≤
      ENNReal.ofReal (K * ‖uφ‖ ^ q) := by
  intro T₁ K uφ
  let X := WithLp 2 (ℝ × E)
  let s : ℝ := 2 * (q - 1)
  have hval_ae : (W1p.value uφ : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] φ :=
    W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have hgrad_ae : (W1p.gradient uφ : X → X) =ᵐ[volume.restrict (Ω : Set X)] ∇ (φ : X → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) φ))
  have hq_int : ∫ x in (Ω : Set X), |φ x| ^ q ∂volume ≤ ((Cq : ℝ) * ‖uφ‖) ^ q := by
    have hle : eLpNorm (φ : X → ℝ) (ENNReal.ofReal q) (volume.restrict (Ω : Set X)) ≤
        ENNReal.ofReal ((Cq : ℝ) * ‖uφ‖) := by
      rw [← eLpNorm_congr_ae hval_ae]
      exact (hCq uφ).trans_eq (by
        rw [ENNReal.ofReal_mul Cq.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm])
    exact setIntegral_abs_rpow_le_of_eLpNorm_le (by linarith) Cq.coe_nonneg (norm_nonneg _)
      φ.continuous.aestronglyMeasurable hle
  have hs_int : ∫ x in (Ω : Set X), |φ x| ^ s ∂volume ≤ ((Cs : ℝ) * ‖uφ‖) ^ s := by
    have hle : eLpNorm (φ : X → ℝ) (ENNReal.ofReal s) (volume.restrict (Ω : Set X)) ≤
        ENNReal.ofReal ((Cs : ℝ) * ‖uφ‖) := by
      rw [← eLpNorm_congr_ae hval_ae]
      exact (hCs uφ).trans_eq (by
        rw [ENNReal.ofReal_mul Cs.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm])
    exact setIntegral_abs_rpow_le_of_eLpNorm_le (by dsimp only [s]; linarith) Cs.coe_nonneg
      (norm_nonneg _) φ.continuous.aestronglyMeasurable hle
  have hgrad_sq : ∫ x in (Ω : Set X), ‖∇ (φ : X → ℝ) x‖ ^ 2 ∂volume ≤ ‖uφ‖ ^ 2 := by
    have heq : ∫ x in (Ω : Set X), ‖∇ (φ : X → ℝ) x‖ ^ 2 ∂volume =
        ∫ x in (Ω : Set X), ‖W1p.gradient uφ x‖ ^ 2 ∂volume :=
      integral_congr_ae (hgrad_ae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [heq, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq uφ]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (W1p.norm_gradient_le uφ)
  have hcs : ∫ x in (Ω : Set X), |φ x| ^ (q - 1) * ‖∇ (φ : X → ℝ) x‖ ∂volume ≤
      ((Cs : ℝ) * ‖uφ‖) ^ (q - 1) * ‖uφ‖ := by
    have hcont : Continuous (fun x ↦ |φ x| ^ (q - 1)) :=
      φ.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hfinΩ : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
      isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    obtain ⟨Mφ, hMφ⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    have hf_mem :
        MemLp (fun x ↦ |φ x| ^ (q - 1)) (ENNReal.ofReal 2) (volume.restrict (Ω : Set X)) :=
      MemLp.of_bound hcont.aestronglyMeasurable Mφ
        (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hMφ x (subset_closure hx))
    have hg_mem :
        MemLp (fun x ↦ ‖∇ (φ : X → ℝ) x‖) (ENNReal.ofReal 2) (volume.restrict (Ω : Set X)) := by
      rw [ENNReal.ofReal_ofNat]
      exact ((Lp.memLp (W1p.gradient uφ)).ae_eq hgrad_ae).norm
    have hpair := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hf_mem hg_mem
    have h1 : (∫ x in (Ω : Set X), (|φ x| ^ (q - 1)) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤
        ((Cs : ℝ) * ‖uφ‖) ^ (q - 1) := by
      have hrew : ∀ x, (|φ x| ^ (q - 1)) ^ (2 : ℝ) = |φ x| ^ s := fun x ↦ by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp only [s]; ring
      simp_rw [hrew]
      calc (∫ x in (Ω : Set X), |φ x| ^ s ∂volume) ^ (1 / 2 : ℝ)
          ≤ (((Cs : ℝ) * ‖uφ‖) ^ s) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hs_int (by norm_num)
        _ = ((Cs : ℝ) * ‖uφ‖) ^ (q - 1) := by
            rw [← Real.rpow_mul (mul_nonneg Cs.coe_nonneg (norm_nonneg _))]
            congr 1; dsimp only [s]; ring
    have h2 : (∫ x in (Ω : Set X), ‖∇ (φ : X → ℝ) x‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤
        ‖uφ‖ := by
      simp_rw [Real.rpow_two]
      calc (∫ x in (Ω : Set X), ‖∇ (φ : X → ℝ) x‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ)
          ≤ (‖uφ‖ ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hgrad_sq (by norm_num)
        _ = ‖uφ‖ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    exact hpair.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  exact (testFun_frontierTrace_rpow_le hΩ hb hq_gt2 φ).trans
    (ENNReal.ofReal_le_ofReal (real_supercritical_combine hq_gt2 Cq.coe_nonneg Cs.coe_nonneg
      (norm_nonneg T₁) (norm_nonneg uφ) hq_int hcs))

/-- Pass the `q > 2` lintegral boundary trace bound from test functions to all of
`W1p volume Ω 2` via density and Fatou's lemma. -/
private lemma exists_lintegral_frontierTrace_le_of_interior
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq_gt2 : 2 < q) {Cq Cs : ℝ≥0}
    (hCq : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict (Ω : Set _)) ≤ Cq * ‖u‖ₑ)
    (hCs : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (ENNReal.ofReal (2 * (q - 1))) (volume.restrict (Ω : Set _)) ≤
        Cs * ‖u‖ₑ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : W1p volume Ω 2,
      ∫⁻ x, ENNReal.ofReal (|(W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
          WithLp 2 (ℝ × E) → ℝ) x| ^ q)
          ∂PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) ≤
        ENNReal.ofReal (K * ‖u‖ ^ q) := by
  let X := WithLp 2 (ℝ × E)
  let T₁ := W1p.frontierTrace (p := 1) ENNReal.one_ne_top hΩ hb
  let T₂ := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let σ := PaperLib.frontierSurfaceMeasure (Ω : Set X)
  let K : ℝ := 1 + ‖T₁‖ * ((Cq : ℝ) ^ q + q * (Cs : ℝ) ^ (q - 1))
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun u ↦ ?_⟩
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp
    ((W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ hb) u)
  choose φ hφ using ha_mem
  have hT_lim : Tendsto (fun n ↦ T₂ (a n)) atTop (𝓝 (T₂ u)) :=
    (T₂.continuous.tendsto u).comp ha_lim
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hT_lim).exists_seq_tendsto_ae
  have htr_ae (i : ℕ) : (T₂ (a (ns i)) : X → ℝ) =ᵐ[σ] φ (ns i) := by
    rw [← hφ (ns i)]
    exact W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      (φ (ns i)).continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top _)
  have hlim_ae : ∀ᵐ x ∂σ,
      Tendsto (fun i ↦ ENNReal.ofReal (|φ (ns i) x| ^ q)) atTop
        (𝓝 (ENNReal.ofReal (|(T₂ u : X → ℝ) x| ^ q))) := by
    have hall : ∀ᵐ x ∂σ, ∀ i, (T₂ (a (ns i)) : X → ℝ) x = φ (ns i) x :=
      ae_all_iff.2 htr_ae
    filter_upwards [hns_ae, hall] with x hx hxeq
    have hcont : Continuous (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ q)) :=
      ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have h1 := (hcont.tendsto _).comp hx
    exact h1.congr fun i ↦ by dsimp only [Function.comp_apply]; rw [hxeq i]
  have hfatou :
      ∫⁻ x, ENNReal.ofReal (|(T₂ u : X → ℝ) x| ^ q) ∂σ ≤
        liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (|φ (ns i) x| ^ q) ∂σ) atTop := by
    have heq : ∫⁻ x, ENNReal.ofReal (|(T₂ u : X → ℝ) x| ^ q) ∂σ =
        ∫⁻ x, liminf (fun i ↦ ENNReal.ofReal (|φ (ns i) x| ^ q)) atTop ∂σ :=
      lintegral_congr_ae (hlim_ae.mono fun x hx ↦ hx.liminf_eq.symm)
    rw [heq]
    exact lintegral_liminf_le' fun i ↦
      (ENNReal.continuous_ofReal.comp
        ((φ (ns i)).continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith))).aemeasurable
  have hrhs_lim : Tendsto (fun i ↦ ENNReal.ofReal (K * ‖a (ns i)‖ ^ q)) atTop
      (𝓝 (ENNReal.ofReal (K * ‖u‖ ^ q))) := by
    have hnorm : Tendsto (fun i ↦ ‖a (ns i)‖) atTop (𝓝 ‖u‖) :=
      (continuous_norm.tendsto u).comp (ha_lim.comp hns.tendsto_atTop)
    have hpow := ((Real.continuous_rpow_const (by linarith : 0 ≤ q)).tendsto ‖u‖).comp hnorm
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hpow)
  have hle_i (i : ℕ) : ∫⁻ x, ENNReal.ofReal (|φ (ns i) x| ^ q) ∂σ ≤
      ENNReal.ofReal (K * ‖a (ns i)‖ ^ q) := by
    rw [← hφ (ns i)]
    exact testFun_supercritical_bound hΩ hb hq_gt2 hCq hCs (φ (ns i))
  exact hfatou.trans ((liminf_le_liminf (Filter.Eventually.of_forall hle_i)).trans_eq
    hrhs_lim.liminf_eq)

private lemma ennreal_ofReal_mul_rpow_inv {K q U : ℝ} (hK : 0 < K) (hq : 0 < q) (hU : 0 ≤ U) :
    (ENNReal.ofReal (K * U ^ q)) ^ (1 / q) =
      (((K ^ (1 / q)).toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal U := by
  have hK0 : 0 ≤ K ^ (1 / q) := Real.rpow_nonneg hK.le (1 / q)
  have hK_eq : ENNReal.ofReal (K ^ (1 / q)) = (((K ^ (1 / q)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hK0]
    congr 1; exact NNReal.eq (Real.coe_toNNReal _ hK0).symm
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hU q))
      (one_div_nonneg.2 hq.le), Real.mul_rpow hK.le (Real.rpow_nonneg hU q), one_div,
    Real.rpow_rpow_inv hU hq.ne', ← one_div, ENNReal.ofReal_mul hK0, hK_eq]

/-- Convert the `q > 2` lintegral boundary trace bound into an `eLpNorm` bound. -/
private lemma exists_eLpNorm_frontierTrace_le_of_interior
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq_gt2 : 2 < q) {Cq Cs : ℝ≥0}
    (hCq : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict (Ω : Set _)) ≤ Cq * ‖u‖ₑ)
    (hCs : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (ENNReal.ofReal (2 * (q - 1))) (volume.restrict (Ω : Set _)) ≤
        Cs * ‖u‖ₑ) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
          WithLp 2 (ℝ × E) → ℝ) (ENNReal.ofReal q)
        (PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  let X := WithLp 2 (ℝ × E)
  let T₂ := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let σ := PaperLib.frontierSurfaceMeasure (Ω : Set X)
  obtain ⟨K, hK_pos, hlint⟩ := exists_lintegral_frontierTrace_le_of_interior hΩ hb hq_gt2 hCq hCs
  have hq_pos : 0 < q := by linarith
  refine ⟨(K ^ (1 / q)).toNNReal, fun u ↦ ?_⟩
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
    ENNReal.toReal_ofReal hq_pos.le]
  have hcongr : ∫⁻ x, ‖(T₂ u : X → ℝ) x‖ₑ ^ q ∂σ =
      ∫⁻ x, ENNReal.ofReal (|(T₂ u : X → ℝ) x| ^ q) ∂σ := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
  rw [hcongr]
  have hpow_le : (∫⁻ x, ENNReal.ofReal (|(T₂ u : X → ℝ) x| ^ q) ∂σ) ^ (1 / q) ≤
      (ENNReal.ofReal (K * ‖u‖ ^ q)) ^ (1 / q) :=
    ENNReal.rpow_le_rpow (hlint u) (one_div_nonneg.2 hq_pos.le)
  have hrhs : (ENNReal.ofReal (K * ‖u‖ ^ q)) ^ (1 / q) =
      (((K ^ (1 / q)).toNNReal : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ := by
    rw [ennreal_ofReal_mul_rpow_inv hK_pos hq_pos (norm_nonneg u), eNorm_eq_nnNorm,
      ← coe_nnNorm u, ENNReal.ofReal_coe_nnreal]
  exact hpow_le.trans_eq hrhs

end SupercriticalHelpers

/-! ### Generic $L^2$-to-$L^r$ continuous linear trace upgrade -/

section TraceLpUpgrade

private lemma memLp_of_eLpNorm_le_enorm {X α : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace α] {σ : Measure α} {r : ℝ} (T₂ : X →L[ℝ] Lp ℝ 2 σ)
    {C : ℝ≥0} (hC : ∀ u : X, eLpNorm (T₂ u : α → ℝ) (ENNReal.ofReal r) σ ≤ C * ‖u‖ₑ)
    (u : X) :
    MemLp (T₂ u : α → ℝ) (ENNReal.ofReal r) σ :=
  (hC u).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

private def traceLpLOfBoundₗ {X α : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace α] {σ : Measure α} {r : ℝ} (T₂ : X →L[ℝ] Lp ℝ 2 σ)
    (hbound : ∃ C : ℝ≥0, ∀ u : X, eLpNorm (T₂ u : α → ℝ) (ENNReal.ofReal r) σ ≤ C * ‖u‖ₑ) :
    X →ₗ[ℝ] Lp ℝ (ENNReal.ofReal r) σ :=
  { toFun := fun u ↦ (memLp_of_eLpNorm_le_enorm T₂ hbound.choose_spec u).toLp (T₂ u : α → ℝ)
    map_add' := fun u v ↦ by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ ?_
      have hadd : T₂ (u + v) = T₂ u + T₂ v := map_add T₂ u v
      rw [hadd]
      exact Lp.coeFn_add (T₂ u) (T₂ v)
    map_smul' := fun c u ↦ by
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ ?_
      have hsm : T₂ (c • u) = c • T₂ u := map_smul T₂ c u
      rw [hsm]
      exact Lp.coeFn_smul c (T₂ u) }

private theorem norm_traceLpLOfBoundₗ_le {X α : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace α] {σ : Measure α} {r : ℝ} (T₂ : X →L[ℝ] Lp ℝ 2 σ)
    (hbound : ∃ C : ℝ≥0, ∀ u : X, eLpNorm (T₂ u : α → ℝ) (ENNReal.ofReal r) σ ≤ C * ‖u‖ₑ)
    (u : X) :
    ‖traceLpLOfBoundₗ T₂ hbound u‖ ≤ (hbound.choose : ℝ) * ‖u‖ := by
  rw [traceLpLOfBoundₗ, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hbound.choose.coe_nonneg (norm_nonneg u)) ?_
  exact (hbound.choose_spec u).trans_eq (by
    rw [ENNReal.ofReal_mul hbound.choose.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm u])

private def traceLpLOfBound {X α : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace α] {σ : Measure α} {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (T₂ : X →L[ℝ] Lp ℝ 2 σ)
    (hbound : ∃ C : ℝ≥0, ∀ u : X, eLpNorm (T₂ u : α → ℝ) (ENNReal.ofReal r) σ ≤ C * ‖u‖ₑ) :
    X →L[ℝ] Lp ℝ (ENNReal.ofReal r) σ :=
  (traceLpLOfBoundₗ T₂ hbound).mkContinuous hbound.choose (norm_traceLpLOfBoundₗ_le T₂ hbound)

private theorem traceLpLOfBound_ae_eq {X α : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace α] {σ : Measure α} {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (T₂ : X →L[ℝ] Lp ℝ 2 σ)
    (hbound : ∃ C : ℝ≥0, ∀ u : X, eLpNorm (T₂ u : α → ℝ) (ENNReal.ofReal r) σ ≤ C * ‖u‖ₑ)
    (u : X) :
    (traceLpLOfBound T₂ hbound u : α → ℝ) =ᵐ[σ] T₂ u := by
  rw [traceLpLOfBound, LinearMap.mkContinuous_apply, traceLpLOfBoundₗ, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

end TraceLpUpgrade

/-! ### $L^r(\partial\Omega)$ Sobolev trace embedding on `WithLp 2 (ℝ × E)` -/

section FrontierTraceEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma two_le_finrank_prod_lp :
    2 ≤ finrank ℝ (WithLp 2 (ℝ × E)) := by
  have hfin : finrank ℝ (WithLp 2 (ℝ × E)) = 1 + finrank ℝ E := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self]
  have hpos : 0 < finrank ℝ E := Module.finrank_pos
  omega

/-- **Global $L^r(\partial\Omega)$ Sobolev trace inequality on bounded Lipschitz domains**:
for any bounded Lipschitz domain $\Omega \subset \mathbb{R} \times E$ ($\dim E \ge 1$, total
dimension $d = \dim(\mathbb{R} \times E) \ge 2$) and any real exponent $r$ satisfying
$(d - 2) r \le 2(d - 1)$, there exists a constant $C \in \mathbb{R}_{\ge 0}$ such that
$\|\gamma_\Omega u\|_{L^r(\partial\Omega)} \le C \|u\|_{H^1(\Omega)}$ for all $u \in H^1(\Omega)$.
-/
theorem exists_eLpNorm_frontierTrace_le
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {r : ℝ}
    (hrm : ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2) * r ≤
      2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 1)) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
          WithLp 2 (ℝ × E) → ℝ) (ENNReal.ofReal r)
        (PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  let σ := PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))
  have hfin : IsFiniteMeasure σ := isFiniteMeasure_restrict_frontier_of_isLipschitzDomainWith hΩ hb
  rcases le_or_gt r 2 with hr₂ | hr₂
  · have hq : ENNReal.ofReal r ≤ (2 : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr₂
    exact exists_eLpNorm_le_mul_enorm_of_ae_eq (measure_ne_top σ Set.univ) hq
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) fun _ ↦ Filter.EventuallyEq.rfl
  · let d : ℕ := finrank ℝ (WithLp 2 (ℝ × E))
    have hd2 : 2 ≤ d := two_le_finrank_prod_lp (E := E)
    have hCqCs :
        (∃ Cq : ℝ≥0, ∀ u : W1p volume Ω 2,
          eLpNorm (W1p.value u) (ENNReal.ofReal r) (volume.restrict (Ω : Set _)) ≤ Cq * ‖u‖ₑ) ∧
        (∃ Cs : ℝ≥0, ∀ u : W1p volume Ω 2,
          eLpNorm (W1p.value u) (ENNReal.ofReal (2 * (r - 1))) (volume.restrict (Ω : Set _)) ≤
            Cs * ‖u‖ₑ) := by
      rcases eq_or_lt_of_le hd2 with hd_eq2 | hd3
      · have hsub : ∀ {t : ℝ}, 0 < t →
            (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal t)⁻¹ + (d : ℝ≥0∞)⁻¹ := fun {t} ht ↦ by
          have ht_ne_top : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
          have ht_inv_pos : 0 < (ENNReal.ofReal t)⁻¹ := ENNReal.inv_pos.2 ht_ne_top
          have hd_inv : (d : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by rw [← hd_eq2]; simp
          rw [hd_inv]
          simpa using ENNReal.add_lt_add_right
            (ENNReal.inv_ne_top.2 two_ne_zero) ht_inv_pos
        exact ⟨W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
            ENNReal.ofReal_ne_top (hsub (by linarith)) hΩ hb,
          W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
            ENNReal.ofReal_ne_top (hsub (by linarith)) hΩ hb⟩
      · have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
          linarith
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        let pstarReal : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
        have hpstar_pos : 0 < pstarReal := div_pos (by positivity) hd_sub_pos
        let pstar : ℝ≥0∞ := ENNReal.ofReal pstarReal
        have hpstar_ne_top : pstar ≠ ⊤ := ENNReal.ofReal_ne_top
        have hexp : pstar⁻¹ + (d : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
          have hp_inv : pstar⁻¹ = ENNReal.ofReal (((d : ℝ) - 2) / (2 * (d : ℝ))) := by
            dsimp only [pstar, pstarReal]
            rw [← ENNReal.ofReal_inv_of_pos hpstar_pos, inv_div]
          have hd_inv : (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (d : ℝ)) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast]
          have h2_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; simp
          rw [hp_inv, hd_inv, h2_inv, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring
        have hr_le : r ≤ pstarReal := by
          dsimp only [pstarReal]
          rw [le_div_iff₀ hd_sub_pos, mul_comm]
          have hrm' : ((d : ℝ) - 2) * r ≤ 2 * ((d : ℝ) - 1) := hrm
          linarith
        have hs_le : 2 * (r - 1) ≤ pstarReal := by
          dsimp only [pstarReal]
          rw [le_div_iff₀ hd_sub_pos]
          have hrm' : ((d : ℝ) - 2) * r ≤ 2 * ((d : ℝ) - 1) := hrm
          nlinarith
        exact ⟨W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith hpstar_ne_top hexp hΩ hb
            (ENNReal.ofReal_le_ofReal hr_le),
          W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith hpstar_ne_top hexp hΩ hb
            (ENNReal.ofReal_le_ofReal hs_le)⟩
    obtain ⟨Cq, hCq⟩ := hCqCs.1
    obtain ⟨Cs, hCs⟩ := hCqCs.2
    exact exists_eLpNorm_frontierTrace_le_of_interior hΩ hb hr₂ hCq hCs

/-- **Boundary trace $L^r(\partial\Omega)$ integrability**: for every $u \in H^1(\Omega)$,
the frontier trace `W1p.frontierTrace` belongs to
$\mathcal{L}^r(\partial\Omega, \sigma_{\partial\Omega})$
for any real $r$ with $(d - 2) r \le 2(d - 1)$. -/
theorem memLp_frontierTrace
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {r : ℝ}
    (hrm : ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2) * r ≤
      2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 1))
    (u : W1p volume Ω 2) :
    MemLp (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
        WithLp 2 (ℝ × E) → ℝ) (ENNReal.ofReal r)
      (PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_frontierTrace_le hΩ hb hrm
  have hfin : (C : ℝ≥0∞) * ‖u‖ₑ < ⊤ := by finiteness
  exact (hC u).trans_lt hfin

/-- **The $L^r(\partial\Omega)$ Sobolev boundary trace operator**
$H^1(\Omega) \to L^r(\partial\Omega, \sigma_{\partial\Omega})$ on a bounded Lipschitz domain
$\Omega \subset \mathbb{R} \times E$ ($\dim E \ge 1$) for $1 \le r < \infty$ satisfying
$(d - 2) r \le 2(d - 1)$. -/
def frontierTraceLpL
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {r : ℝ} (hr₁ : 1 ≤ r)
    (hrm : ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2) * r ≤
      2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 1)) :
    let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
    W1p volume Ω 2 →L[ℝ]
      Lp ℝ (ENNReal.ofReal r) (PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) :=
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
  traceLpLOfBound (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)
    (exists_eLpNorm_frontierTrace_le hΩ hb hrm)

/-- **Almost-everywhere agreement of `frontierTraceLpL` with `W1p.frontierTrace`**: for every
$u \in H^1(\Omega)$, the $L^r(\partial\Omega)$ trace `frontierTraceLpL ... u` agrees
$\sigma_{\partial\Omega}$-a.e. with the $L^2(\partial\Omega)$ trace `W1p.frontierTrace u`. -/
theorem frontierTraceLpL_ae_eq
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {r : ℝ} (hr₁ : 1 ≤ r)
    (hrm : ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2) * r ≤
      2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 1))
    (u : W1p volume Ω 2) :
    (frontierTraceLpL hΩ hb hr₁ hrm u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
        PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))]
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :=
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
  traceLpLOfBound_ae_eq (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)
    (exists_eLpNorm_frontierTrace_le hΩ hb hrm) u

/-- **Continuous-up-to-boundary evaluation of `frontierTraceLpL`**: if $u \in H^1(\Omega)$ agrees
almost everywhere on $\Omega$ with a function $f$ continuous on $\overline{\Omega}$, then
`frontierTraceLpL ... u` agrees $\sigma_{\partial\Omega}$-a.e. with $f$. -/
theorem frontierTraceLpL_ae_eq_of_continuousOn
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {r : ℝ} (hr₁ : 1 ≤ r)
    (hrm : ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2) * r ≤
      2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 1))
    {u : W1p volume Ω 2} {f : WithLp 2 (ℝ × E) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    (frontierTraceLpL hΩ hb hr₁ hrm u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
        PaperLib.frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))] f :=
  (frontierTraceLpL_ae_eq hΩ hb hr₁ hrm u).trans
    (W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb hf hu)

end FrontierTraceEmbedding

/-! ### Euclidean-space bridge on `EuclideanSpace ℝ (Fin m)` ($m \ge 2$) -/

section EuclideanTraceEmbedding

private lemma nontrivial_euclideanSpace_sub_one {m : ℕ} (hm : 2 ≤ m) :
    Nontrivial (EuclideanSpace ℝ (Fin (m - 1))) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (m - 1)) ↦ x ⟨0, by omega⟩) h
  simp at h0

private lemma finrank_withLp_prod_euclidean {m : ℕ} (hm : 2 ≤ m) :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) = m := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (m - 1)))).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  omega

/-- **Euclidean $L^r(\partial\Omega)$ Sobolev trace inequality on bounded Lipschitz domains**: for
any bounded Lipschitz domain $\Omega \subset \mathbb{R}^m$ ($m \ge 2$) and any real exponent
$r$ with $(m - 2) r \le 2(m - 1)$, there exists $C \in \mathbb{R}_{\ge 0}$ such that
$\|\gamma_\Omega u\|_{L^r(\partial\Omega)} \le C \|u\|_{H^1(\Omega)}$ for all $u \in H^1(\Omega)$.
-/
theorem exists_eLpNorm_euclideanFrontierTraceL_le {m : ℕ} (hm : 2 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {r : ℝ}
    (hrm : ((m : ℝ) - 2) * r ≤ 2 * ((m : ℝ) - 1)) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2,
      eLpNorm (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ)
          (ENNReal.ofReal r)
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≤ C * ‖u‖ₑ := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin (m - 1))) := nontrivial_euclideanSpace_sub_one hm
  have hm_pos : 0 < m := by omega
  let Ω' := euclideanSplitOpens hm_pos Ω
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm_pos).choose_spec
  have hrm' :
      ((finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) : ℝ) - 2) * r ≤
        2 * ((finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) : ℝ) - 1) := by
    rwa [finrank_withLp_prod_euclidean hm]
  obtain ⟨C, hC⟩ := exists_eLpNorm_frontierTrace_le (Ω := Ω') hLD.1 hLD.2 hrm'
  refine ⟨C, fun u ↦ ?_⟩
  let e := (euclideanSplitEquiv hm_pos).toAffineIsometryEquiv
  let pullL :=
    W1p.compAffineIsometryEquivL (p := 2) e.symm (euclideanSplitOpens_eq_preimage hm_pos Ω)
  let hmp := measurePreserving_euclideanSplitEquiv_surface hm_pos Ω
  let T' := W1p.frontierTrace (Ω := Ω') (p := 2) ENNReal.ofNat_ne_top hLD.1 hLD.2
  have hcoe : (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ) =
      (Lp.compMeasurePreserving (euclideanSplitEquiv hm_pos) hmp (T' (pullL u)) :
        EuclideanSpace ℝ (Fin m) → ℝ) :=
    congrArg (fun f : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ↦
      (f : EuclideanSpace ℝ (Fin m) → ℝ)) (by rw [euclideanFrontierTraceL_def]; rfl)
  have hae : (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      (T' (pullL u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) → ℝ) ∘
        euclideanSplitEquiv hm_pos :=
    (EventuallyEq.of_eq hcoe).trans (Lp.coeFn_compMeasurePreserving (T' (pullL u)) hmp)
  have heLp_eq :
      eLpNorm (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ)
          (ENNReal.ofReal r)
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) =
        eLpNorm (T' (pullL u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) → ℝ)
          (ENNReal.ofReal r)
          (PaperLib.frontierSurfaceMeasure (Ω' : Set _)) :=
    (eLpNorm_congr_ae hae).trans
      (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (T' (pullL u))) hmp)
  have hpull_le : ‖pullL u‖ₑ ≤ ‖u‖ₑ :=
    eNorm_le_iff_norm_le.2 (W1p.norm_compAffineIsometryEquivL_le _ _ u)
  exact heLp_eq.le.trans ((hC (pullL u)).trans (by gcongr))

/-- **Euclidean boundary trace $L^r(\partial\Omega)$ integrability**: for every $u \in H^1(\Omega)$
on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^m$ ($m \ge 2$), the Euclidean trace
`euclideanFrontierTraceL hΩ u` belongs to $\mathcal{L}^r(\partial\Omega, \sigma_{\partial\Omega})$
for any real $r$ with $(m - 2) r \le 2(m - 1)$. -/
theorem memLp_euclideanFrontierTraceL {m : ℕ} (hm : 2 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {r : ℝ}
    (hrm : ((m : ℝ) - 2) * r ≤ 2 * ((m : ℝ) - 1))
    (u : W1p volume Ω 2) :
    MemLp (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ)
      (ENNReal.ofReal r)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_euclideanFrontierTraceL_le hm hΩ hrm
  have hfin : (C : ℝ≥0∞) * ‖u‖ₑ < ⊤ := by finiteness
  exact (hC u).trans_lt hfin

/-- **The Euclidean $L^r(\partial\Omega)$ Sobolev boundary trace operator**
$H^1(\Omega) \to L^r(\partial\Omega, \sigma_{\partial\Omega})$ on a bounded Lipschitz domain
$\Omega \subset \mathbb{R}^m$ ($m \ge 2$) for $1 \le r < \infty$ with $(m - 2) r \le 2(m - 1)$. -/
def euclideanFrontierTraceLpL {m : ℕ} (hm : 2 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {r : ℝ} (hr₁ : 1 ≤ r)
    (hrm : ((m : ℝ) - 2) * r ≤ 2 * ((m : ℝ) - 1)) :
    let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
    W1p volume Ω 2 →L[ℝ]
      Lp ℝ (ENNReal.ofReal r)
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
  traceLpLOfBound (euclideanFrontierTraceL hΩ)
    (exists_eLpNorm_euclideanFrontierTraceL_le hm hΩ hrm)

/-- **Almost-everywhere agreement of `euclideanFrontierTraceLpL` with `euclideanFrontierTraceL`**:
for every $u \in H^1(\Omega)$, the $L^r(\partial\Omega)$ trace agrees $\sigma_{\partial\Omega}$-a.e.
with the $L^2(\partial\Omega)$ trace `euclideanFrontierTraceL hΩ u`. -/
theorem euclideanFrontierTraceLpL_ae_eq {m : ℕ} (hm : 2 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {r : ℝ} (hr₁ : 1 ≤ r)
    (hrm : ((m : ℝ) - 2) * r ≤ 2 * ((m : ℝ) - 1))
    (u : W1p volume Ω 2) :
    (euclideanFrontierTraceLpL hm hΩ hr₁ hrm u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      euclideanFrontierTraceL hΩ u :=
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
  traceLpLOfBound_ae_eq (euclideanFrontierTraceL hΩ)
    (exists_eLpNorm_euclideanFrontierTraceL_le hm hΩ hrm) u

/-- **Continuous-up-to-boundary evaluation of `euclideanFrontierTraceLpL`**: if $u \in H^1(\Omega)$
agrees almost everywhere on $\Omega$ with a function $f$ continuous on $\overline{\Omega}$, then
`euclideanFrontierTraceLpL hm hΩ hr₁ hrm u` agrees $\sigma_{\partial\Omega}$-a.e. with $f$. -/
theorem euclideanFrontierTraceLpL_ae_eq_of_continuousOn {m : ℕ} (hm : 2 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {r : ℝ} (hr₁ : 1 ≤ r)
    (hrm : ((m : ℝ) - 2) * r ≤ 2 * ((m : ℝ) - 1))
    {u : W1p volume Ω 2} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f) :
    (euclideanFrontierTraceLpL hm hΩ hr₁ hrm u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] f :=
  (euclideanFrontierTraceLpL_ae_eq hm hΩ hr₁ hrm u).trans
    (euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ hf hu)

end EuclideanTraceEmbedding

/-! ### Concrete domain witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

private lemma exists_pos_norm_euclideanFrontierTraceLpL_constOne {m : ℕ} (hm : 2 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    {r : ℝ} (hr₁ : 1 ≤ r) (hrm : ((m : ℝ) - 2) * r ≤ 2 * ((m : ℝ) - 1)) :
    let T := euclideanFrontierTraceLpL hm hΩ hr₁ hrm
    let u := constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)
    0 < ‖T u‖ ∧ T u ≠ 0 ∧
      (T u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun _ ↦ (1 : ℝ) := by
  intro T u
  have hae : (T u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun _ ↦ (1 : ℝ) :=
    (euclideanFrontierTraceLpL_ae_eq hm hΩ hr₁ hrm u).trans
      (euclideanFrontierTraceL_constOneW1p_ae hΩ)
  have hpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) Set.univ := by
    rw [euclideanSurfaceMeasure_univ]
    have h := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
    rwa [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at h
  have hne_zero : T u ≠ 0 := fun h0 ↦ by
    have h0ae : (T u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ (ENNReal.ofReal r) _
    have h10 := hae.symm.trans h0ae
    exact hpos.ne' (le_antisymm ((measure_mono fun _ _ ↦ one_ne_zero).trans_eq (ae_iff.mp h10))
      zero_le)
  have hnorm_pos : 0 < ‖T u‖ := by
    refine lt_of_le_of_ne (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (fun h0 ↦ hne_zero ?_)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr₁
    have he0 : eLpNorm (T u : EuclideanSpace ℝ (Fin m) → ℝ) (ENNReal.ofReal r)
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) = 0 := by
      have hnr : (eLpNorm (T u : EuclideanSpace ℝ (Fin m) → ℝ) (ENNReal.ofReal r)
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))).toReal = 0 := by
        simpa [Lp.norm_def] using h0.symm
      exact (ENNReal.toReal_eq_zero_iff _).1 hnr |>.resolve_right (Lp.eLpNorm_ne_top (T u))
    exact Lp.ext (((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hr_pos).ne').1 he0).trans
        (Lp.coeFn_zero ℝ (ENNReal.ofReal r) _).symm)
  exact ⟨hnorm_pos, hne_zero, hae⟩

/-- **Positive critical-exponent witness on the 3D unit ball ($r = 4$)**: on the bounded
Lipschitz domain $\Omega = B(0, 1) \subset \mathbb{R}^3$, the constant function `constOneW1p`
satisfies all hypotheses of `euclideanFrontierTraceLpL` at the critical trace exponent $r = 4$,
has trace equal to $1$ almost everywhere on $\partial B(0, 1)$, and has strictly positive
$L^4(\partial B(0, 1))$ trace norm. -/
theorem exists_pos_norm_euclideanFrontierTraceLpL_ball3_critical :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
      (isBoundedCkHolderDomain_ball (d := 3) (by omega) le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    let T := euclideanFrontierTraceLpL (Ω := Ω) (r := 4) (by omega) hΩ (by norm_num) (by norm_num)
    let u := constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)
    0 < ‖T u‖ ∧ T u ≠ 0 ∧
      (T u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ (1 : ℝ) := by
  intro Ω hΩ T u
  exact exists_pos_norm_euclideanFrontierTraceLpL_constOne (by omega) hΩ
    ⟨0, mem_ball_self one_pos⟩ (by norm_num) (by norm_num)

/-- **Sharpness counterexample 1 (unboundedness obstruction on $\mathbb{R}^m_+$)**: for every
dimension $m \ge 2$ and every $r \ge 1$, the upper half-space $\mathbb{R}^m_+$ fails
`IsBoundedLipschitzDomain`, and the constant function $1$ neither belongs to
$L^r(\partial\mathbb{R}^m_+, \sigma_{\partial})$ nor lifts to $W^{1,2}(\mathbb{R}^m_+)$. -/
theorem not_memLp_const_one_frontier_euclideanUpperHalfSpace {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : 1 ≤ r) :
    ¬ IsBoundedLipschitzDomain (euclideanUpperHalfSpace m) ∧
      ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) (ENNReal.ofReal r)
        (euclideanSurfaceMeasure (euclideanUpperHalfSpace m)) ∧
      ¬ ∃ u : W1p volume
          (⟨euclideanUpperHalfSpace m, isOpen_euclideanUpperHalfSpace m⟩ :
            Opens (EuclideanSpace ℝ (Fin m))) 2,
          W1p.value u =ᵐ[volume.restrict (euclideanUpperHalfSpace m)] fun _ ↦ (1 : ℝ) := by
  have hm_pos : 0 < m := by omega
  have _ : Nontrivial (EuclideanSpace ℝ (Fin (m - 1))) := nontrivial_euclideanSpace_sub_one hm
  have hbdry_inf : euclideanSurfaceMeasure (euclideanUpperHalfSpace m) Set.univ = ⊤ := by
    rw [euclideanSurfaceMeasure_univ]
    have himg : (fun y' : EuclideanSpace ℝ (Fin (m - 1)) ↦
        @euclideanSplitJoin m y' 0) '' Set.univ = frontier (euclideanUpperHalfSpace m) := by
      rw [frontier_euclideanUpperHalfSpace hm_pos]
      ext x
      exact ⟨fun ⟨y', _, h⟩ ↦ h ▸ verticalCoord_euclideanSplitJoin hm_pos y' 0,
        fun hx0 ↦ ⟨tangentialCoord x, Set.mem_univ _,
          hx0 ▸ euclideanSplitJoin_tangentialCoord_verticalCoord x⟩⟩
    have hme : (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m)))
        ((fun y' : EuclideanSpace ℝ (Fin (m - 1)) ↦ @euclideanSplitJoin m y' 0) '' Set.univ) =
        (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin (m - 1)))) Set.univ :=
      (isometry_euclideanSplitJoin_zero (n := m)).euclideanHausdorffMeasure_image Set.univ
    change (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m)))
      (frontier (euclideanUpperHalfSpace m)) = ⊤
    rw [← himg, hme, EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m - 1),
      measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin (m - 1))))]
  have hvol_inf : volume (euclideanUpperHalfSpace m) = ⊤ := by
    by_contra hne
    have hlt : volume (euclideanUpperHalfSpace m) < ⊤ := lt_top_iff_ne_top.mpr hne
    have hpos : 0 < volume (euclideanUpperHalfSpace m) :=
      (isOpen_euclideanUpperHalfSpace m).measure_pos volume
        ⟨@euclideanSplitJoin m 0 1, by
          rw [mem_euclideanUpperHalfSpace, verticalCoord_euclideanSplitJoin hm_pos]
          exact zero_lt_one⟩
    have hsmul : (2 : ℝ) • euclideanUpperHalfSpace m = euclideanUpperHalfSpace m := by
      ext x
      simp only [mem_smul_set, mem_euclideanUpperHalfSpace]
      refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hx ↦ ⟨(2⁻¹ : ℝ) • x, ?_, by rw [smul_smul]; norm_num⟩⟩
      · rw [← h, verticalCoord_apply_of_pos hm_pos, PiLp.smul_apply, smul_eq_mul,
          ← verticalCoord_apply_of_pos hm_pos]; linarith
      · rw [verticalCoord_apply_of_pos hm_pos, PiLp.smul_apply, smul_eq_mul,
          ← verticalCoord_apply_of_pos hm_pos]; linarith
    have hmul := Measure.addHaar_smul volume (2 : ℝ) (euclideanUpperHalfSpace m)
    rw [hsmul, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)] at hmul
    have hv_eq := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hv_eq
    have hv_pos : 0 < (volume (euclideanUpperHalfSpace m)).toReal :=
      ENNReal.toReal_pos hpos.ne' hlt.ne
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa using (pow_le_pow_right₀ one_le_two (by omega : 1 ≤ m) : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m)
    nlinarith
  refine ⟨not_isBoundedLipschitzDomain_euclideanUpperHalfSpace m, fun hlp ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rcases (memLp_const_iff (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top).mp
        hlp with h1 | hfin
    · exact one_ne_zero h1
    · rw [hbdry_inf] at hfin; exact lt_irrefl ⊤ hfin
  · have hlp : MemLp (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) 2
        (volume.restrict (euclideanUpperHalfSpace m)) := (Lp.memLp (W1p.value u)).ae_eq hu
    rcases (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hlp with h1 | hfin
    · exact one_ne_zero h1
    · rw [Measure.restrict_apply_univ, hvol_inf] at hfin; exact lt_irrefl ⊤ hfin

/-- **Surface-measure scaling lower bound at a Lipschitz boundary point**: on any bounded Lipschitz
domain $\Omega \subset \mathbb{R}^m$ ($m \ge 1$) and $z \in \partial\Omega$, small boundary balls
carry surface measure at least $c \delta^{m - 1}$. -/
private lemma exists_surfaceMeasure_ball_ge_rpow {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain Ω) {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ frontier Ω) :
    ∃ r₀ c : ℝ, 0 < r₀ ∧ 0 < c ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ r₀ →
      ENNReal.ofReal (c * δ ^ (m - 1)) ≤ euclideanSurfaceMeasure Ω (ball z δ) := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hm, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, hC0, hClip, hCmatch⟩ := hcharts z hz
  let ω' : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1) / 2 ^ (m - 1)
  have hω'_pos : 0 < ω' := (EuclideanSpace.volume_ball_div_two_pow_ne_zero (m - 1)).bot_lt
  have hω'_top : ω' < ⊤ := (EuclideanSpace.volume_ball_div_two_pow_ne_top (m - 1)).lt_top
  let c : ℝ :=
    (1 / (2 * (1 + M))) ^ (m - 1) * (volume (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1)).toReal
  have hvol_ball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1) :=
    measure_ball_pos volume 0 one_pos
  have hvol_ball_real_pos :
      0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1)).toReal :=
    ENNReal.toReal_pos hvol_ball_pos.ne' measure_ball_lt_top.ne
  have hc_pos : 0 < c := by positivity
  refine ⟨r₀, c, hr₀, hc_pos, fun {δ} hδ hδr₀ ↦ ?_⟩
  let r : ℝ := δ / (2 * (1 + M))
  have hr_pos : 0 < r := div_pos hδ (by positivity)
  have hr_r₀ : r < r₀ := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  let proj : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m - 1)) :=
    fun x ↦ tangentialCoord (C.toCoord x)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]; ext i; simp [proj]
    rw [hsub]
    exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  have hball_sub :
      ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r ⊆ proj '' (ball z δ ∩ frontier Ω) := by
    intro y' hy'
    rw [mem_ball_zero_iff] at hy'
    let p : EuclideanSpace ℝ (Fin m) := C.fromCoord (@euclideanSplitJoin m y' (C.profile y'))
    have hp_fr : p ∈ frontier Ω :=
      C.graphPoint_mem_frontier hm hr₀ hM.le hC0 hClip hCmatch (hy'.trans hr_r₀)
    have hp_ball : p ∈ ball z δ := by
      rw [mem_ball, ← hcent, dist_eq_norm]
      dsimp only [p]
      rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map]
      have hp_lip : |C.profile y'| ≤ M * ‖y'‖ := by simpa [hC0] using hClip y' 0
      have hsq := norm_sq_euclideanSplitJoin hm y' (C.profile y')
      have hp_sq : (C.profile y') ^ 2 ≤ (M * ‖y'‖) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hp_lip
      have hle : ‖@euclideanSplitJoin m y' (C.profile y')‖ ≤ (1 + M) * ‖y'‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
        nlinarith [norm_nonneg y']
      have hmul := mul_lt_mul_of_pos_left hy' (by positivity : 0 < 1 + M)
      have hhalf : (1 + M) * r = δ / 2 := by dsimp only [r]; field_simp
      linarith
    exact ⟨p, ⟨hp_ball, hp_fr⟩, by simp [proj, p]⟩
  have hhaus_le := (measure_mono (μ := μH[(m - 1 : ℕ)]) hball_sub).trans
    (hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (m - 1)) (ball z δ ∩ frontier Ω))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hhaus_le
  have hsurf_ge : volume (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r) ≤
      euclideanSurfaceMeasure Ω (ball z δ) := by
    have hvol_eq : volume (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r) =
        ω' * μH[(m - 1 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r) := by
      have h := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin (m - 1))) ↦ ν (ball 0 r))
        (EuclideanSpace.volume_eq_smul_hausdorffMeasure (m - 1))
      simpa [ω', smul_apply, smul_eq_mul] using h
    have hsurf_eq : euclideanSurfaceMeasure Ω (ball z δ) =
        ω' * μH[(m - 1 : ℕ)] (ball z δ ∩ frontier Ω) := by
      rw [euclideanSurfaceMeasure_apply Ω isOpen_ball.measurableSet,
        TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (m - 1),
        smul_apply, smul_eq_mul]
    rw [hvol_eq, hsurf_eq]
    gcongr
  have hvol_eval : volume (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r) =
      ENNReal.ofReal (c * δ ^ (m - 1)) := by
    rw [Measure.addHaar_ball_of_pos volume 0 hr_pos, finrank_euclideanSpace_fin]
    have hc_eq : c * δ ^ (m - 1) = r ^ (m - 1) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1)).toReal := by
      dsimp only [c, r]
      rw [div_eq_mul_inv, mul_pow]
      ring
    rw [hc_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr_pos.le,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  exact hvol_eval ▸ hsurf_ge

/-- **Sharpness counterexample 2 (supercritical exponent obstruction for $m \ge 3$)**: on any
nonempty bounded Lipschitz domain $\Omega \subset \mathbb{R}^m$ ($m \ge 3$), if
$2(m - 1) < (m - 2) r$, then no uniform constant $C$ bounds
$\| \gamma_\Omega u \|_{L^r(\partial\Omega)}$ by $C \|u\|_{H^1(\Omega)}$. -/
theorem not_exists_eLpNorm_euclideanFrontierTraceL_le_of_supercritical {m : ℕ} (hm : 3 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    {r : ℝ} (hr : 2 * ((m : ℝ) - 1) < ((m : ℝ) - 2) * r) :
    ¬ ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2,
      eLpNorm (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ)
          (ENNReal.ofReal r)
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≤ C * ‖u‖ₑ := by
  have hm_pos : 0 < m := by omega
  have hr_pos : 0 < r := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hfr_ne : (frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclosed : IsClosed (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset _
    rcases isClopen_iff.mp ⟨hclosed, Ω.isOpen⟩ with h0 | huniv
    · exact hne.ne_empty h0
    · exact not_isBounded_euclideanUpperHalfSpace hm_pos
        ((isBounded_of_isBoundedLipschitzDomain hΩ).subset (huniv ▸ Set.subset_univ _))
  obtain ⟨z, hz⟩ := hfr_ne
  obtain ⟨r₀, c_surf, hr₀_pos, hc_surf_pos, hsurf_ge⟩ :=
    exists_surfaceMeasure_ball_ge_rpow hΩ hz
  let φ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ₀_val_lt : eLpNorm (φ₀ : EuclideanSpace ℝ (Fin m) → ℝ) 2 volume < ⊤ :=
    φ₀.continuous.memLp_of_hasCompactSupport φ₀.hasCompactSupport
  have hφ₀_grad_lt : eLpNorm (fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 volume < ⊤ :=
    ((φ₀.contDiff (n := 1)).continuous_fderiv one_ne_zero |>.memLp_of_hasCompactSupport
      (φ₀.hasCompactSupport.fderiv ℝ)).eLpNorm_lt_top
  let C₁ : ℝ := (eLpNorm (φ₀ : EuclideanSpace ℝ (Fin m) → ℝ) 2 volume).toReal
  let C₂ : ℝ := (eLpNorm (fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 volume).toReal
  let C₀ : ℝ := C₁ + C₂ + 1
  have hC₀_pos : 0 < C₀ := by
    have h12 : 0 ≤ C₁ + C₂ := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    dsimp only [C₀]; linarith
  intro ⟨C, hC⟩
  let δ₀ : ℝ := min 1 r₀
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos hr₀_pos
  let α : ℝ := ((m : ℝ) - 2) / 2 - ((m : ℝ) - 1) / r
  have hα_pos : 0 < α := by
    have hdiv : ((m : ℝ) - 1) / r < ((m : ℝ) - 2) / 2 :=
      (div_lt_div_iff₀ hr_pos zero_lt_two).2 (by linarith)
    dsimp only [α]; linarith
  let c_lhs : ℝ := (c_surf / (2 : ℝ) ^ (m - 1)) ^ (1 / r)
  have hc_lhs_pos : 0 < c_lhs := by positivity
  have hε_tend : Tendsto (fun k : ℕ ↦ (δ₀ / ((k : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ δ₀ / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ δ₀ * ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (δ₀ * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at hmul; exact hmul.congr fun k ↦ by ring
    simpa [Function.comp_def, Real.zero_rpow hα_pos.ne'] using
      (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp h0
  have hmul_tend : Tendsto (fun k : ℕ ↦ ((C : ℝ) * C₀) * (δ₀ / ((k : ℝ) + 1)) ^ α)
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hε_tend
  obtain ⟨k, hk⟩ := (hmul_tend.eventually (gt_mem_nhds hc_lhs_pos)).exists
  let ε : ℝ := δ₀ / ((k : ℝ) + 1)
  have hε_pos : 0 < ε := div_pos hδ₀_pos (by positivity)
  have hε_le_δ₀ : ε ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_le_one : ε ≤ 1 := hε_le_δ₀.trans (min_le_left 1 r₀)
  have hε_le_r₀ : ε ≤ r₀ := hε_le_δ₀.trans (min_le_right 1 r₀)
  let ψfun : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ φ₀ (ε⁻¹ • (x - z))
  have hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψfun :=
    (φ₀.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)
  have hψ_supp : HasCompactSupport ψfun := by
    let f : EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin m) :=
      (Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε_pos.ne'))
    exact φ₀.hasCompactSupport.comp_isClosedEmbedding f.isClosedEmbedding
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) :=
    TestFunction.mk ψfun hψ_diff hψ_supp (fun _ _ ↦ trivial)
  let u : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  have hu_norm : ‖u‖ₑ ≤ ENNReal.ofReal (C₀ * ε ^ (((m : ℝ) - 2) / 2)) := by
    have hval_le : ‖W1p.value u‖ₑ ≤ ENNReal.ofReal (C₁ * ε ^ ((m : ℝ) / 2)) := by
      rw [Lp.eNorm_def]
      calc eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin m) → ℝ) 2
            (volume.restrict (Ω : Set _))
          = eLpNorm (ψ : EuclideanSpace ℝ (Fin m) → ℝ) 2 (volume.restrict (Ω : Set _)) :=
            eLpNorm_congr_ae (W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ)
        _ ≤ eLpNorm (ψ : EuclideanSpace ℝ (Fin m) → ℝ) 2 volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (fun y ↦ φ₀ (ε⁻¹ • y)) 2 volume :=
            eLpNorm_comp_measurePreserving
              ((φ₀.continuous.comp (continuous_id.const_smul ε⁻¹)).aestronglyMeasurable)
              (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin m))) z)
        _ = ENNReal.ofReal (ε ^ ((m : ℝ) / 2)) * eLpNorm (φ₀ : _ → ℝ) 2 volume := by
            rw [Measure.eLpNorm_comp_inv_smul volume (φ₀ : _ → ℝ) hε_pos.ne' 2,
              abs_of_pos hε_pos, finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]
        _ = ENNReal.ofReal (C₁ * ε ^ ((m : ℝ) / 2)) := by
            rw [← ENNReal.ofReal_toReal hφ₀_val_lt.ne, ← ENNReal.ofReal_mul (by positivity),
              mul_comm C₁]
    have hgrad_le : ‖W1p.gradient u‖ₑ ≤ ENNReal.ofReal (C₂ * ε ^ (((m : ℝ) - 2) / 2)) := by
      have hgrad_ae : (W1p.gradient u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =ᵐ[
          volume.restrict (Ω : Set _)] ∇ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :=
        (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
          (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ψ))
      have heLp_grad : eLpNorm (∇ (ψ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 volume =
          eLpNorm (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 volume :=
        eLpNorm_congr_norm_ae
          (ψ.contDiff.continuous_gradient (by simp)).aestronglyMeasurable
          (ψ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            simp only [gradient, LinearIsometryEquiv.norm_map])
      have hfd_shift : ∀ x, fderiv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) x =
          fderiv ℝ (fun y ↦ φ₀ (ε⁻¹ • y)) (x - z) := fun x ↦ by
        have h1 : DifferentiableAt ℝ (fun y ↦ φ₀ (ε⁻¹ • y)) (x - z) :=
          ((φ₀.contDiff (n := 1)).comp
            (contDiff_id.const_smul ε⁻¹)).differentiable_one.differentiableAt
        have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ x - z)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x :=
          (hasFDerivAt_id x).sub_const z
        rw [show (ψ : EuclideanSpace ℝ (Fin m) → ℝ) =
            (fun y ↦ φ₀ (ε⁻¹ • y)) ∘ (fun x ↦ x - z) from rfl,
          (h1.hasFDerivAt.comp x h2).fderiv, ContinuousLinearMap.comp_id]
      rw [Lp.eNorm_def]
      calc eLpNorm (W1p.gradient u : _ → _) 2 (volume.restrict (Ω : Set _))
          = eLpNorm (∇ (ψ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 (volume.restrict (Ω : Set _)) :=
            eLpNorm_congr_ae hgrad_ae
        _ ≤ eLpNorm (∇ (ψ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 volume := heLp_grad
        _ = eLpNorm (fderiv ℝ fun y ↦ φ₀ (ε⁻¹ • y)) 2 volume := by
            have hmeas : AEStronglyMeasurable (fderiv ℝ fun y : EuclideanSpace ℝ (Fin m) ↦
                φ₀ (ε⁻¹ • y)) volume :=
              (((φ₀.contDiff (n := 1)).comp
                (contDiff_id.const_smul ε⁻¹)).continuous_fderiv
                  one_ne_zero).aestronglyMeasurable
            rw [show fderiv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) =
                (fderiv ℝ fun y ↦ φ₀ (ε⁻¹ • y)) ∘ (fun x ↦ x - z) from funext hfd_shift]
            exact eLpNorm_comp_measurePreserving hmeas
              (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin m))) z)
        _ = ENNReal.ofReal (ε ^ ((m : ℝ) / 2 - 1)) * eLpNorm (fderiv ℝ (φ₀ : _ → ℝ)) 2 volume := by
            rw [Measure.eLpNorm_fderiv_comp_inv_smul volume (φ₀ : _ → ℝ) hε_pos.ne' 2,
              abs_of_pos hε_pos, finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]
        _ = ENNReal.ofReal (C₂ * ε ^ (((m : ℝ) - 2) / 2)) := by
            have hexp_eq : (m : ℝ) / 2 - 1 = ((m : ℝ) - 2) / 2 := by ring
            rw [hexp_eq, ← ENNReal.ofReal_toReal hφ₀_grad_lt.ne,
              ← ENNReal.ofReal_mul (by positivity), mul_comm C₂]
    have hε_pow_le : ε ^ ((m : ℝ) / 2) ≤ ε ^ (((m : ℝ) - 2) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le_one (by linarith)
    calc ‖u‖ₑ ≤ ENNReal.ofReal (‖W1p.value u‖ + ‖W1p.gradient u‖) := by
          rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (by positivity), ENNReal.coe_le_coe,
            ← NNReal.coe_le_coe, coe_nnNorm]
          exact W1p.norm_le_norm_value_add_norm_gradient u
      _ = ‖W1p.value u‖ₑ + ‖W1p.gradient u‖ₑ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
      _ ≤ ENNReal.ofReal (C₁ * ε ^ ((m : ℝ) / 2)) +
            ENNReal.ofReal (C₂ * ε ^ (((m : ℝ) - 2) / 2)) := add_le_add hval_le hgrad_le
      _ ≤ ENNReal.ofReal (C₁ * ε ^ (((m : ℝ) - 2) / 2)) +
            ENNReal.ofReal (C₂ * ε ^ (((m : ℝ) - 2) / 2)) := by gcongr
      _ = ENNReal.ofReal ((C₁ + C₂) * ε ^ (((m : ℝ) - 2) / 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      _ ≤ ENNReal.ofReal (C₀ * ε ^ (((m : ℝ) - 2) / 2)) := by gcongr; dsimp only [C₀]; linarith
  have htr_ae : (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :=
    euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ ψ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ)
  have htr_ge :
      ENNReal.ofReal (c_lhs * ε ^ (((m : ℝ) - 1) / r)) ≤
        eLpNorm (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ)
          (ENNReal.ofReal r)
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
    let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
    let S : Set (EuclideanSpace ℝ (Fin m)) := ball z (ε / 2)
    have hS_meas : MeasurableSet S := isOpen_ball.measurableSet
    have hS_ind : ∀ x, (S.indicator (fun _ ↦ (1 : ℝ)) x : ℝ) ≤ |ψfun x| := fun x ↦ by
      by_cases hx : x ∈ S
      · have hx_norm : ‖ε⁻¹ • (x - z)‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε_pos.le)]
          have hdist : ‖x - z‖ < ε / 2 := by simpa [S, mem_ball, dist_eq_norm] using hx
          have := mul_lt_mul_of_pos_left hdist (inv_pos.2 hε_pos)
          have hinv : ε⁻¹ * (ε / 2) = 1 / 2 := by field_simp
          linarith
        have h1 : ψfun x = 1 :=
          φ₀.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right])
        simp [hx, h1]
      · simp [hx, abs_nonneg]
    have heLp_ind : eLpNorm (S.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal r) σ ≤
        eLpNorm (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ)
          (ENNReal.ofReal r) σ := by
      rw [eLpNorm_congr_ae htr_ae]
      refine eLpNorm_mono (aestronglyMeasurable_const.indicator hS_meas) fun x ↦ ?_
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x), Real.norm_eq_abs]
      exact hS_ind x
    have hvol_ind : ENNReal.ofReal ((c_surf / (2 : ℝ) ^ (m - 1)) * ε ^ (m - 1)) ≤ σ S := by
      have heq : (c_surf / (2 : ℝ) ^ (m - 1)) * ε ^ (m - 1) = c_surf * (ε / 2) ^ (m - 1) := by
        rw [div_pow ε 2 (m - 1)]; ring
      rw [heq]; exact hsurf_ge (half_pos hε_pos) (by linarith : ε / 2 ≤ r₀)
    have hε_rpow : ENNReal.ofReal (c_lhs * ε ^ (((m : ℝ) - 1) / r)) ≤
        eLpNorm (S.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal r) σ := by
      rw [eLpNorm_indicator_const hS_meas.nullMeasurableSet (ENNReal.ofReal_pos.2 hr_pos).ne'
          ENNReal.ofReal_ne_top, eNorm_one, one_mul, ENNReal.toReal_ofReal hr_pos.le]
      calc ENNReal.ofReal (c_lhs * ε ^ (((m : ℝ) - 1) / r))
          = (ENNReal.ofReal ((c_surf / (2 : ℝ) ^ (m - 1)) * ε ^ (m - 1))) ^ (1 / r) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ε (m - 1),
              ← Real.rpow_mul hε_pos.le]
            congr 3; rw [Nat.cast_sub (by omega), Nat.cast_one, mul_one_div]
        _ ≤ σ S ^ (1 / r) := ENNReal.rpow_le_rpow hvol_ind (by positivity)
    exact hε_rpow.trans heLp_ind
  have hle_rhs : ENNReal.ofReal (c_lhs * ε ^ (((m : ℝ) - 1) / r)) ≤
      ENNReal.ofReal ((C : ℝ) * (C₀ * ε ^ (((m : ℝ) - 2) / 2))) := by
    calc ENNReal.ofReal (c_lhs * ε ^ (((m : ℝ) - 1) / r))
        ≤ eLpNorm (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ)
            (ENNReal.ofReal r)
            (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) := htr_ge
      _ ≤ (C : ℝ≥0∞) * ‖u‖ₑ := hC u
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (C₀ * ε ^ (((m : ℝ) - 2) / 2)) := by gcongr
      _ = ENNReal.ofReal ((C : ℝ) * (C₀ * ε ^ (((m : ℝ) - 2) / 2))) := by
            rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul C.coe_nonneg]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_rhs
  have hpow_split : ε ^ (((m : ℝ) - 2) / 2) = ε ^ α * ε ^ (((m : ℝ) - 1) / r) := by
    rw [← Real.rpow_add hε_pos]; congr 1; dsimp only [α]; ring
  rw [hpow_split, ← mul_assoc, ← mul_assoc] at hreal
  have hcancel : c_lhs ≤ (C : ℝ) * C₀ * ε ^ α :=
    le_of_mul_le_mul_right hreal (Real.rpow_pos_of_pos hε_pos _)
  linarith [hk]

/-- **Sharpness counterexample 3 (supercritical trace failure on the unit ball)**: for $m \ge 3$
and $2(m - 1) < (m - 2) r$, the $L^r(\partial B(0, 1))$ Sobolev trace inequality fails on the
Euclidean unit ball $B(0, 1) \subset \mathbb{R}^m$. -/
theorem not_exists_eLpNorm_euclideanFrontierTraceL_le_ball_supercritical {m : ℕ} (hm : 3 ≤ m)
    {r : ℝ} (hr : 2 * ((m : ℝ) - 1) < ((m : ℝ) - 2) * r) :
    let Ω : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
      (isBoundedCkHolderDomain_ball (d := m) (by omega) le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    ¬ ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2,
      eLpNorm (euclideanFrontierTraceL hΩ u : EuclideanSpace ℝ (Fin m) → ℝ)
          (ENNReal.ofReal r)
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≤ C * ‖u‖ₑ := by
  intro Ω hΩ
  exact not_exists_eLpNorm_euclideanFrontierTraceL_le_of_supercritical hm hΩ
    ⟨0, mem_ball_self one_pos⟩ hr

end WitnessesAndSharpness

end SobolevTrace

end
