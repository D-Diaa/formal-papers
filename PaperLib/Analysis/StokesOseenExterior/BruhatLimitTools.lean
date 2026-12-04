/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StokesOseenExterior.TorusSpatialBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Summable/Geometric $L^p$ Completeness, Ball Gluing, and Mixed Bochner--Lebesgue Limits

Under standard Lean axioms, this module provides $L^p$ completeness under summable and general
geometric consecutive-difference bounds, product-to-slice almost-everywhere $L^q$ convergence,
local integrability and ball-glued local $L^q$ limits on proper metric spaces, and mixed
Bochner--Lebesgue limit-passage infrastructure on product measure spaces (and in particular on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$).

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.exists_memLp_tendsto_of_summable_diff`: $L^p(\mu; E)$
  ($1 \le p \le \infty$) completeness with tail error bound under summable consecutive differences.
* `PaperLib.Analysis.StokesOseenExterior.exists_memLp_tendsto_of_geometric_diff`: $L^p(\mu; E)$
  ($1 \le p \le \infty$) completeness under geometric consecutive differences with arbitrary ratio
  $0 \le r < 1$.
* `PaperLib.Analysis.StokesOseenExterior.ae_tendsto_slice_lpNorm_of_summable_rpow_err`:
  product-to-slice almost-everywhere $L^q(\nu; E)$ convergence under summable $q$-th power error on
  a general product measure $\mu \otimes \nu$.
* `PaperLib.Analysis.StokesOseenExterior.ae_tendsto_slice_lpNorm_of_geometric_err`:
  product-to-slice almost-everywhere $L^q(\nu; E)$ convergence under geometric error decay with
  arbitrary ratio $0 \le r < 1$ on $\mu \otimes \nu$.
* `PaperLib.Analysis.StokesOseenExterior.memLp_integrable_of_measure_ne_top`: finite-measure
  `MemLp` ($1 \le p \le \infty$) implies `Integrable`.
* `PaperLib.Analysis.StokesOseenExterior.locallyIntegrable_of_memLp_ball`: local integrability on a
  proper metric space from $L^p(B(x_0, m + 1); \mu)$ membership for all $m \in \mathbb{N}$.
* `PaperLib.Analysis.StokesOseenExterior.locallyIntegrable_prod_of_memLp_ball`: local integrability
  on $\alpha \times X$ from cylindrical $L^p(\alpha \times B(x_0, m + 1); \mu \otimes \nu)$
  membership.
* `PaperLib.Analysis.StokesOseenExterior.exists_ball_glued_limit_of_geometric_diff`: ball-glued
  local $L^q$ limit on $\alpha \times X$ under geometric differences of arbitrary ratio
  $0 \le r < 1$.
* `PaperLib.Analysis.StokesOseenExterior.memMixedLp_and_tendsto_of_summable_diff`: general mixed
  Bochner--Lebesgue $L^q(\mu; L^r(\nu; E))$ ($1 \le q \le r < \infty$) limit passage under summable
  mixed-norm differences.
* `PaperLib.Analysis.StokesOseenExterior.memMixedTorusSpaceLp_and_tendsto_of_geometric_diff`:
  mixed Bochner--Lebesgue limit passage on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ under
  geometric mixed-norm differences with arbitrary ratio $0 \le \rho < 1$.
-/

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal NNReal Topology

/-! ### Summable and Geometric $L^p$ Completeness -/

section LpCompleteness

/-- **Summable-difference $L^p$ completeness**: for $1 \le p \le \infty$ and a complete normed
abelian group $E$, a sequence in $L^p(\mu; E)$ whose consecutive differences satisfy
$\|g_{n+1} - g_n\|_{L^p(\mu)} \le u_n$ with $\sum_{n=0}^\infty u_n < \infty$ converges in
$L^p(\mu; E)$ to a limit $g_{\mathrm{lim}} \in L^p(\mu; E)$ with tail error bound
$\|g_n - g_{\mathrm{lim}}\|_{L^p(\mu)} \le \sum_{k=0}^\infty u_{n+k}$ and convergent $L^p$
norms. -/
public theorem exists_memLp_tendsto_of_summable_diff {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [CompleteSpace E] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℕ → α → E} {u : ℕ → ℝ} (hu : Summable u)
    (hg : ∀ n : ℕ, MemLp (g n) p μ)
    (hdiff : ∀ n : ℕ, lpNorm (g (n + 1) - g n) p μ ≤ u n) :
    ∃ g_lim : α → E,
      MemLp g_lim p μ ∧
      (∀ n : ℕ, lpNorm (g n - g_lim) p μ ≤ ∑' k : ℕ, u (n + k)) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (g n - g_lim) p μ) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (g n) p μ) atTop (𝓝 (lpNorm g_lim p μ)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let G : ℕ → Lp E p μ := fun n ↦ (hg n).toLp (g n)
  have hdist_step (n : ℕ) : dist (G n) (G (n + 1)) ≤ u n := by
    rw [dist_comm, Lp.dist_def]
    have hae : (⇑(G (n + 1)) - ⇑(G n)) =ᵐ[μ] (g (n + 1) - g n) :=
      (MemLp.coeFn_toLp (hg (n + 1))).sub (MemLp.coeFn_toLp (hg n))
    rw [eLpNorm_congr_ae hae, toReal_eLpNorm]
    exact hdiff n
  obtain ⟨L, hLim⟩ := CompleteSpace.complete (cauchySeq_of_dist_le_of_summable u hdist_step hu)
  refine ⟨(L : α → E), Lp.memLp L, fun n ↦ ?_, ?_, ?_⟩
  · have hstep_k (k : ℕ) : dist (G n) (G (n + k)) ≤ ∑ j ∈ Finset.range k, u (n + j) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have htri := dist_triangle (G n) (G (n + k)) (G (n + (k + 1)))
        have hidx : n + (k + 1) = (n + k) + 1 := by omega
        rw [hidx] at htri ⊢
        linarith [hdist_step (n + k)]
    have hshift : Tendsto (fun k : ℕ ↦ G (n + k)) atTop (𝓝 L) :=
      Filter.Tendsto.comp hLim ((tendsto_add_atTop_nat n).congr fun k ↦ add_comm k n)
    have hdist_tend : Tendsto (fun k : ℕ ↦ dist (G n) (G (n + k))) atTop (𝓝 (dist (G n) L)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hshift
    have hsum_tend : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, u (n + j)) atTop
        (𝓝 (∑' k : ℕ, u (n + k))) :=
      (hu.comp_injective (add_right_injective n)).hasSum.tendsto_sum_nat
    have hdist_le : dist (G n) L ≤ ∑' k : ℕ, u (n + k) :=
      le_of_tendsto_of_tendsto hdist_tend hsum_tend (Eventually.of_forall hstep_k)
    have heq : lpNorm (g n - (L : α → E)) p μ = dist (G n) L := by
      rw [Lp.dist_def, ← toReal_eLpNorm]
      congr 1
      exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (hg n)).symm.sub EventuallyEq.rfl)
    rwa [heq]
  · refine (tendsto_iff_dist_tendsto_zero.mp hLim).congr fun n ↦ ?_
    rw [Lp.dist_def, ← toReal_eLpNorm]
    congr 1
    exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (hg n)).sub EventuallyEq.rfl)
  · have hnorm := Filter.Tendsto.norm hLim
    have hgn (n : ℕ) : ‖G n‖ = lpNorm (g n) p μ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hg n)), toReal_eLpNorm]
    have hL : ‖L‖ = lpNorm (L : α → E) p μ := by
      rw [Lp.norm_def, toReal_eLpNorm]
    simpa only [hgn, hL] using hnorm

/-- **Geometric $L^p$ completeness**: for $1 \le p \le \infty$, a complete normed abelian group
$E$, and an arbitrary geometric ratio $0 \le r < 1$, a sequence in $L^p(\mu; E)$ satisfying
$\|g_{n+1} - g_n\|_{L^p(\mu)} \le M r^n$ converges in $L^p(\mu; E)$ to a limit
$g_{\mathrm{lim}} \in L^p(\mu; E)$ with error bound
$\|g_n - g_{\mathrm{lim}}\|_{L^p(\mu)} \le \frac{M}{1 - r} r^n$ and convergent $L^p$ norms. -/
public theorem exists_memLp_tendsto_of_geometric_diff {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [CompleteSpace E] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℕ → α → E} {M r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : ∀ n : ℕ, MemLp (g n) p μ)
    (hdiff : ∀ n : ℕ, lpNorm (g (n + 1) - g n) p μ ≤ M * r ^ n) :
    ∃ g_lim : α → E,
      MemLp g_lim p μ ∧
      (∀ n : ℕ, lpNorm (g n - g_lim) p μ ≤ (M / (1 - r)) * r ^ n) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (g n - g_lim) p μ) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (g n) p μ) atTop (𝓝 (lpNorm g_lim p μ)) := by
  have hu : Summable (fun n : ℕ ↦ M * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left M
  obtain ⟨g_lim, hmem, htail, htend, hnorm⟩ :=
    exists_memLp_tendsto_of_summable_diff hp hu hg hdiff
  refine ⟨g_lim, hmem, fun n ↦ (htail n).trans_eq ?_, htend, hnorm⟩
  have hpow : (fun k : ℕ ↦ M * r ^ (n + k)) = fun k : ℕ ↦ (M * r ^ n) * r ^ k := by
    ext k; rw [pow_add]; ring
  rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  ring

end LpCompleteness

/-! ### Product-to-Slice Almost-Everywhere $L^q$ Convergence -/

section ProductToSlice

/-- **Product-to-slice a.e. $L^q$ convergence under summable $q$-th power error**: for any
measure $\mu$ on $\alpha$, any $s$-finite measure $\nu$ on $\beta$, and any $0 < q < \infty$, if
$g_n, g_{\mathrm{lim}} \in L^q(\mu \otimes \nu; E)$ satisfy
$\sum_{n=0}^\infty \|g_n - g_{\mathrm{lim}}\|_{L^q(\mu \otimes \nu)}^q < \infty$, then for
$\mu$-almost every $t \in \alpha$, every slice $g_n(t, \cdot)$ and $g_{\mathrm{lim}}(t, \cdot)$
lies in $L^q(\nu; E)$ and $\|g_n(t, \cdot) - g_{\mathrm{lim}}(t, \cdot)\|_{L^q(\nu)} \to 0$. -/
public theorem ae_tendsto_slice_lpNorm_of_summable_rpow_err {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {q : ℝ} (hq : 0 < q)
    {g : ℕ → α × β → E} {g_lim : α × β → E}
    (hg : ∀ n : ℕ, MemLp (g n) (ENNReal.ofReal q) (μ.prod ν))
    (hlim : MemLp g_lim (ENNReal.ofReal q) (μ.prod ν))
    (hsum : Summable (fun n : ℕ ↦
      lpNorm (g n - g_lim) (ENNReal.ofReal q) (μ.prod ν) ^ q)) :
    ∀ᵐ t : α ∂μ,
      (∀ n : ℕ, MemLp (fun x : β ↦ g n (t, x)) (ENNReal.ofReal q) ν) ∧
      MemLp (fun x : β ↦ g_lim (t, x)) (ENNReal.ofReal q) ν ∧
      Tendsto (fun n : ℕ ↦
        lpNorm (fun x : β ↦ g n (t, x) - g_lim (t, x)) (ENNReal.ofReal q) ν)
        atTop (𝓝 0) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem_slice {f : α × β → E} (hf : MemLp f (ENNReal.ofReal q) (μ.prod ν)) :
      ∀ᵐ t : α ∂μ, MemLp (fun x : β ↦ f (t, x)) (ENNReal.ofReal q) ν := by
    have hlt_prod : ∫⁻ t : α, ∫⁻ x : β, ‖f (t, x)‖ₑ ^ q ∂ν ∂μ < ⊤ := by
      rw [← lintegral_prod _ (hf.aestronglyMeasurable.eNorm.pow_const q)]
      have h1 := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq.le] at h1
      by_contra hnot
      rw [not_lt, top_le_iff] at hnot
      rw [hnot, ENNReal.top_rpow_of_pos (by positivity)] at h1
      exact lt_irrefl ⊤ h1
    have hfin := ae_lt_top'
      ((hf.aestronglyMeasurable.eNorm.pow_const q).lintegral_prod_right') hlt_prod.ne
    filter_upwards [hf.aestronglyMeasurable.prodMk_left, hfin] with t hm ht
    change eLpNorm (fun x : β ↦ f (t, x)) (ENNReal.ofReal q) ν < ⊤
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm, ENNReal.toReal_ofReal hq.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ht.ne
  have hterm_eq (n : ℕ) :
      ∫⁻ t : α, ∫⁻ x : β, ‖g n (t, x) - g_lim (t, x)‖ₑ ^ q ∂ν ∂μ =
      ENNReal.ofReal (lpNorm (g n - g_lim) (ENNReal.ofReal q) (μ.prod ν) ^ q) := by
    have hsub : MemLp (g n - g_lim) (ENNReal.ofReal q) (μ.prod ν) := (hg n).sub hlim
    have hprod : (∫⁻ t : α, ∫⁻ x : β, ‖g n (t, x) - g_lim (t, x)‖ₑ ^ q ∂ν ∂μ) =
        ∫⁻ z : α × β, ‖(g n - g_lim) z‖ₑ ^ q ∂(μ.prod ν) :=
      (lintegral_prod _ (hsub.aestronglyMeasurable.eNorm.pow_const q)).symm
    have heq : (∫⁻ z : α × β, ‖(g n - g_lim) z‖ₑ ^ q ∂(μ.prod ν)) =
        eLpNorm (g n - g_lim) (ENNReal.ofReal q) (μ.prod ν) ^ q := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hsub.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
        ENNReal.rpow_one]
    rw [hprod, heq, ← ENNReal.ofReal_toReal hsub.eLpNorm_lt_top.ne, toReal_eLpNorm,
      ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg hq.le]
  have hmeas_n (n : ℕ) : AEMeasurable
      (fun t : α ↦ ∫⁻ x : β, ‖g n (t, x) - g_lim (t, x)‖ₑ ^ q ∂ν) μ :=
    (((hg n).sub hlim).aestronglyMeasurable.eNorm.pow_const q).lintegral_prod_right'
  have htsum_lt :
      ∫⁻ t : α, ∑' n : ℕ, ∫⁻ x : β, ‖g n (t, x) - g_lim (t, x)‖ₑ ^ q ∂ν ∂μ < ⊤ := by
    rw [lintegral_tsum hmeas_n]
    calc ∑' n : ℕ, ∫⁻ t : α, ∫⁻ x : β, ‖g n (t, x) - g_lim (t, x)‖ₑ ^ q ∂ν ∂μ
        = ∑' n : ℕ, ENNReal.ofReal (lpNorm (g n - g_lim) (ENNReal.ofReal q) (μ.prod ν) ^ q) :=
          tsum_congr hterm_eq
      _ = ENNReal.ofReal (∑' n : ℕ, lpNorm (g n - g_lim) (ENNReal.ofReal q) (μ.prod ν) ^ q) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ Real.rpow_nonneg lpNorm_nonneg q) hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have htsum_ae : ∀ᵐ t : α ∂μ,
      (∑' n : ℕ, ∫⁻ x : β, ‖g n (t, x) - g_lim (t, x)‖ₑ ^ q ∂ν) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_n) htsum_lt.ne
  filter_upwards [ae_all_iff.mpr fun n ↦ hmem_slice (hg n), hmem_slice hlim, htsum_ae] with
    t hgt hlimt hsumt
  refine ⟨hgt, hlimt, ?_⟩
  let a : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x : β, ‖g n (t, x) - g_lim (t, x)‖ₑ ^ q ∂ν
  have ha_zero : Tendsto (fun n : ℕ ↦ (a n).toReal) atTop (𝓝 0) :=
    (ENNReal.summable_toReal hsumt.ne).tendsto_atTop_zero
  have hrpow_zero : Tendsto (fun n : ℕ ↦ ((a n).toReal) ^ (1 / q)) atTop (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ r ^ (1 / q)) :=
      Real.continuous_rpow_const (by positivity)
    have hcomp : Tendsto (fun n : ℕ ↦ ((a n).toReal) ^ (1 / q)) atTop
        (𝓝 ((0 : ℝ) ^ (1 / q))) :=
      (hcont.tendsto 0).comp ha_zero
    rwa [Real.zero_rpow (one_div_ne_zero hq.ne')] at hcomp
  refine hrpow_zero.congr fun n ↦ ?_
  have hsub_m : AEStronglyMeasurable (fun x : β ↦ g n (t, x) - g_lim (t, x)) ν :=
    (hgt n).aestronglyMeasurable.sub hlimt.aestronglyMeasurable
  rw [← toReal_eLpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hsub_m,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_rpow]

/-- **Product-to-slice a.e. $L^q$ convergence under geometric error decay**: for any measure $\mu$
on $\alpha$, any $s$-finite measure $\nu$ on $\beta$, any $0 < q < \infty$, and any geometric
ratio $0 \le r < 1$, geometric error decay
$\|g_n - g_{\mathrm{lim}}\|_{L^q(\mu \otimes \nu)} \le C r^n$ implies slicewise $L^q(\nu)$
membership and convergence for $\mu$-almost every $t \in \alpha$. -/
public theorem ae_tendsto_slice_lpNorm_of_geometric_err {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {q C r : ℝ} (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : ℕ → α × β → E} {g_lim : α × β → E}
    (hg : ∀ n : ℕ, MemLp (g n) (ENNReal.ofReal q) (μ.prod ν))
    (hlim : MemLp g_lim (ENNReal.ofReal q) (μ.prod ν))
    (herr : ∀ n : ℕ, lpNorm (g n - g_lim) (ENNReal.ofReal q) (μ.prod ν) ≤ C * r ^ n) :
    ∀ᵐ t : α ∂μ,
      (∀ n : ℕ, MemLp (fun x : β ↦ g n (t, x)) (ENNReal.ofReal q) ν) ∧
      MemLp (fun x : β ↦ g_lim (t, x)) (ENNReal.ofReal q) ν ∧
      Tendsto (fun n : ℕ ↦
        lpNorm (fun x : β ↦ g n (t, x) - g_lim (t, x)) (ENNReal.ofReal q) ν)
        atTop (𝓝 0) := by
  have hC : 0 ≤ C := by simpa using lpNorm_nonneg.trans (herr 0)
  have hrq_lt : r ^ q < 1 := Real.rpow_lt_one hr0 hr1 hq
  have hsum_geom : Summable (fun n : ℕ ↦ C ^ q * (r ^ q) ^ n) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hr0 q) hrq_lt).mul_left (C ^ q)
  have hsum : Summable (fun n : ℕ ↦
      lpNorm (g n - g_lim) (ENNReal.ofReal q) (μ.prod ν) ^ q) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg lpNorm_nonneg q)
      (fun n ↦ ?_) hsum_geom
    refine (Real.rpow_le_rpow lpNorm_nonneg (herr n) hq.le).trans_eq ?_
    rw [Real.mul_rpow hC (pow_nonneg hr0 n), ← Real.rpow_natCast r n,
      ← Real.rpow_mul hr0, mul_comm (n : ℝ) q, Real.rpow_mul hr0, Real.rpow_natCast]
  exact ae_tendsto_slice_lpNorm_of_summable_rpow_err hq hg hlim hsum

end ProductToSlice

/-! ### Local Integrability and Ball-Glued Local $L^q$ Limits on Proper Metric Spaces -/

section BallGluing

/-- Finite-measure `MemLp` with $1 \le p \le \infty$ implies `Integrable`. -/
public lemma memLp_integrable_of_measure_ne_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → E}
    (hf : MemLp f p μ) (hμ : μ Set.univ ≠ ⊤) :
    Integrable f μ := by
  have : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  exact hf.integrable hp

/-- Membership in $L^p(B(x_0, m + 1); \mu)$ ($1 \le p \le \infty$) for all $m \in \mathbb{N}$
on a proper metric space with a locally finite measure implies local integrability. -/
public theorem locallyIntegrable_of_memLp_ball {X E : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] (x₀ : X)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : X → E}
    (hu : ∀ m : ℕ, MemLp u p (μ.restrict (Metric.ball x₀ (m + 1 : ℝ)))) :
    LocallyIntegrable u μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball x₀
  let m : ℕ := Nat.ceil (max R 0)
  have hsub : K ⊆ Metric.ball x₀ (m + 1 : ℝ) := by
    refine hKR.trans (Metric.ball_subset_ball ?_)
    have h1 : R ≤ (m : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    linarith
  have hfin : (μ.restrict (Metric.ball x₀ (m + 1 : ℝ))) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_ball_lt_top (μ := μ) (x := x₀) (r := (m + 1 : ℝ))).ne
  have hon : IntegrableOn u (Metric.ball x₀ (m + 1 : ℝ)) μ :=
    memLp_integrable_of_measure_ne_top hp (hu m) hfin
  exact hon.mono_set hsub

/-- Membership in $L^p(\alpha \times B(x_0, m + 1); \mu \otimes \nu)$ ($1 \le p \le \infty$)
for all $m \in \mathbb{N}$ implies local integrability on $\alpha \times X$ whenever $\mu$ is a
finite measure on a locally compact space $\alpha$ and $\nu$ is a locally finite measure on a
proper metric space $X$. -/
public theorem locallyIntegrable_prod_of_memLp_ball {α X E : Type*}
    [TopologicalSpace α] [LocallyCompactSpace α] [MeasurableSpace α]
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : Measure X} [IsLocallyFiniteMeasure ν] (x₀ : X)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : α × X → E}
    (hu : ∀ m : ℕ, MemLp u p ((μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ (m + 1 : ℝ)))) :
    LocallyIntegrable u (μ.prod ν) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := (hK.image continuous_snd).isBounded.subset_ball x₀
  let m : ℕ := Nat.ceil (max R 0)
  have hsub : K ⊆ Set.univ ×ˢ Metric.ball x₀ (m + 1 : ℝ) := by
    intro z hz
    refine ⟨Set.mem_univ z.1, ?_⟩
    have h1 : R ≤ (m : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    exact Metric.ball_subset_ball (by linarith) (hKR ⟨z, hz, rfl⟩)
  have hfin : ((μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ (m + 1 : ℝ))) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top μ Set.univ)
      (measure_ball_lt_top (μ := ν) (x := x₀) (r := (m + 1 : ℝ))).ne
  have hon : IntegrableOn u (Set.univ ×ˢ Metric.ball x₀ (m + 1 : ℝ)) (μ.prod ν) :=
    memLp_integrable_of_measure_ne_top hp (hu m) hfin
  exact hon.mono_set hsub

/-- **Ball-glued local $L^q$ limit on product spaces**: on $\alpha \times X$ with a finite
measure $\mu$ on a locally compact space $\alpha$ and a locally finite measure $\nu$ on a proper
metric space $X$, a sequence whose consecutive differences decay geometrically with ratio
$0 \le r < 1$ on every cylinder $\alpha \times B(x_0, m + 1)$ converges to a single globally
a.e.-strongly measurable, locally integrable field $p$ in $L^q(\alpha \times B(x_0, R))$ for
every $R > 0$, and slicewise in $L^q(B(x_0, m + 1); \nu)$ for $\mu$-almost every $t \in \alpha$.
-/
public theorem exists_ball_glued_limit_of_geometric_diff {α X E : Type*}
    [TopologicalSpace α] [LocallyCompactSpace α] [MeasurableSpace α]
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure α} [IsFiniteMeasure μ] {ν : Measure X} [IsLocallyFiniteMeasure ν]
    (x₀ : X) {q r : ℝ} (hq : 1 ≤ q) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {p_seq : ℕ → α × X → E} {M : ℕ → ℝ}
    (hp_mem : ∀ m n : ℕ, MemLp (p_seq n) (ENNReal.ofReal q)
      ((μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ (m + 1 : ℝ))))
    (hp_diff : ∀ m n : ℕ, lpNorm (p_seq (n + 1) - p_seq n) (ENNReal.ofReal q)
      ((μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ (m + 1 : ℝ))) ≤ M m * r ^ n) :
    ∃ p : α × X → E,
      AEStronglyMeasurable p (μ.prod ν) ∧
      LocallyIntegrable p (μ.prod ν) ∧
      (∀ R : ℝ, 0 < R →
        let μR := (μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ R)
        MemLp p (ENNReal.ofReal q) μR ∧
        Tendsto (fun n : ℕ ↦ lpNorm (p_seq n - p) (ENNReal.ofReal q) μR) atTop (𝓝 0)) ∧
      (∀ᵐ t : α ∂μ,
        ∀ m : ℕ,
          MemLp (fun x : X ↦ p (t, x)) (ENNReal.ofReal q)
            (ν.restrict (Metric.ball x₀ (m + 1 : ℝ))) ∧
          Tendsto (fun n : ℕ ↦
            lpNorm (fun x : X ↦ p_seq n (t, x) - p (t, x)) (ENNReal.ofReal q)
              (ν.restrict (Metric.ball x₀ (m + 1 : ℝ)))) atTop (𝓝 0)) := by
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  let Bset : ℕ → Set (α × X) := fun m ↦ Set.univ ×ˢ Metric.ball x₀ (m + 1 : ℝ)
  let μm : ℕ → Measure (α × X) := fun m ↦ (μ.prod ν).restrict (Bset m)
  have hstep (m : ℕ) :=
    exists_memLp_tendsto_of_geometric_diff hp1 hr0 hr1 (hp_mem m) (hp_diff m)
  choose q_lim hq_mem hq_err _ _ using hstep
  have hcompat {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) : q_lim m₁ =ᵐ[μm m₁] q_lim m₂ := by
    have hsub : Bset m₁ ⊆ Bset m₂ := Set.prod_mono_right
      (Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hle 1))
    have hμle : μm m₁ ≤ μm m₂ := Measure.restrict_mono hsub le_rfl
    have hzero : eLpNorm (q_lim m₁ - q_lim m₂) (ENNReal.ofReal q) (μm m₁) = 0 := by
      have hfin_q12 : eLpNorm (q_lim m₁ - q_lim m₂) (ENNReal.ofReal q) (μm m₁) ≠ ⊤ :=
        ((hq_mem m₁).sub ((hq_mem m₂).mono_measure hμle)).eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_toReal hfin_q12, ENNReal.ofReal_eq_zero]
      have hle_n (n : ℕ) :
          (eLpNorm (q_lim m₁ - q_lim m₂) (ENNReal.ofReal q) (μm m₁)).toReal ≤
            ((M m₁ + M m₂) / (1 - r)) * r ^ n := by
        have htri : eLpNorm (q_lim m₁ - q_lim m₂) (ENNReal.ofReal q) (μm m₁) ≤
            eLpNorm (p_seq n - q_lim m₁) (ENNReal.ofReal q) (μm m₁) +
              eLpNorm (p_seq n - q_lim m₂) (ENNReal.ofReal q) (μm m₂) := by
          have heq : q_lim m₁ - q_lim m₂ = (p_seq n - q_lim m₂) - (p_seq n - q_lim m₁) := by
            ext z; simp
          rw [heq]
          refine (eLpNorm_sub_le hp1).trans ?_
          rw [add_comm]
          exact add_le_add le_rfl (eLpNorm_mono_measure (p_seq n - q_lim m₂) hμle)
        have hfin1 : eLpNorm (p_seq n - q_lim m₁) (ENNReal.ofReal q) (μm m₁) ≠ ⊤ :=
          ((hp_mem m₁ n).sub (hq_mem m₁)).eLpNorm_lt_top.ne
        have hfin2 : eLpNorm (p_seq n - q_lim m₂) (ENNReal.ofReal q) (μm m₂) ≠ ⊤ :=
          ((hp_mem m₂ n).sub (hq_mem m₂)).eLpNorm_lt_top.ne
        calc (eLpNorm (q_lim m₁ - q_lim m₂) (ENNReal.ofReal q) (μm m₁)).toReal
            ≤ (eLpNorm (p_seq n - q_lim m₁) (ENNReal.ofReal q) (μm m₁) +
                eLpNorm (p_seq n - q_lim m₂) (ENNReal.ofReal q) (μm m₂)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) htri
          _ = lpNorm (p_seq n - q_lim m₁) (ENNReal.ofReal q) (μm m₁) +
                lpNorm (p_seq n - q_lim m₂) (ENNReal.ofReal q) (μm m₂) := by
              rw [ENNReal.toReal_add hfin1 hfin2, toReal_eLpNorm, toReal_eLpNorm]
          _ ≤ (M m₁ / (1 - r)) * r ^ n + (M m₂ / (1 - r)) * r ^ n :=
              add_le_add (hq_err m₁ n) (hq_err m₂ n)
          _ = ((M m₁ + M m₂) / (1 - r)) * r ^ n := by ring
      have htend0 :
          Tendsto (fun n : ℕ ↦ ((M m₁ + M m₂) / (1 - r)) * r ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
          ((M m₁ + M m₂) / (1 - r))
      exact ge_of_tendsto htend0 (Eventually.of_forall hle_n)
    have hsub0 : q_lim m₁ - q_lim m₂ =ᵐ[μm m₁] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mp hzero
    exact hsub0.mono fun z hz ↦ sub_eq_zero.mp hz
  let p : α × X → E := fun z ↦ q_lim (Nat.floor (dist z.2 x₀)) z
  have hp_eq (m : ℕ) : p =ᵐ[μm m] q_lim m := by
    rw [EventuallyEq, ae_iff]
    let bad := {z : α × X | ¬ p z = q_lim m z}
    have hcov : bad ∩ Bset m ⊆ ⋃ k ∈ Finset.range (m + 1),
        ({z | ¬ q_lim k z = q_lim m z} ∩ Bset k) := by
      intro z ⟨hz_bad, _, hz_ball⟩
      have hdist : dist z.2 x₀ < (m + 1 : ℝ) := Metric.mem_ball.mp hz_ball
      have hk_lt : Nat.floor (dist z.2 x₀) < m + 1 :=
        (Nat.floor_lt dist_nonneg).mpr (by push_cast; exact hdist)
      refine Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨hz_bad, Set.mem_univ z.1, ?_⟩
      exact Metric.mem_ball.mpr (Nat.lt_floor_add_one (dist z.2 x₀))
    have hnull_k (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
        (μ.prod ν) ({z | ¬ q_lim k z = q_lim m z} ∩ Bset k) = 0 := by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h0 : μm k {z | ¬ q_lim k z = q_lim m z} = 0 := ae_iff.mp (hcompat hk_le)
      have hBmeas : MeasurableSet (Bset k) :=
        MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
      rwa [Measure.restrict_apply' hBmeas] at h0
    have hBmeas : MeasurableSet (Bset m) :=
      MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
    rw [Measure.restrict_apply' hBmeas]
    refine measure_mono_null hcov ?_
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hnull_k k hk
  have hp_mem_m (m : ℕ) : MemLp p (ENNReal.ofReal q) (μm m) :=
    (hq_mem m).ae_eq (hp_eq m).symm
  have hp_err_m (m n : ℕ) : lpNorm (p_seq n - p) (ENNReal.ofReal q) (μm m) ≤
      (M m / (1 - r)) * r ^ n := by
    have hae : (p_seq n - p) =ᵐ[μm m] (p_seq n - q_lim m) :=
      EventuallyEq.rfl.sub (hp_eq m)
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hae, toReal_eLpNorm]
    exact hq_err m n
  have hp_meas : AEStronglyMeasurable p (μ.prod ν) := by
    have huniv : (Set.univ : Set (α × X)) = ⋃ m : ℕ, Bset m := by
      ext z
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      exact ⟨Nat.floor (dist z.2 x₀), Set.mem_univ z.1,
        Metric.mem_ball.mpr (Nat.lt_floor_add_one (dist z.2 x₀))⟩
    rw [← Measure.restrict_univ (μ := μ.prod ν), huniv, aestronglyMeasurable_iUnion_iff]
    exact fun m ↦ (hp_mem_m m).aestronglyMeasurable
  have hp_loc : LocallyIntegrable p (μ.prod ν) :=
    locallyIntegrable_prod_of_memLp_ball x₀ hp1 hp_mem_m
  have hp_ball : ∀ R : ℝ, 0 < R →
      let μR := (μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ R)
      MemLp p (ENNReal.ofReal q) μR ∧
      Tendsto (fun n : ℕ ↦ lpNorm (p_seq n - p) (ENNReal.ofReal q) μR) atTop (𝓝 0) := by
    intro R _
    let m : ℕ := Nat.ceil R
    have hRle : R ≤ (m + 1 : ℝ) := by linarith [Nat.le_ceil R]
    have hμle : (μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ R) ≤ μm m :=
      Measure.restrict_mono (Set.prod_mono_right (Metric.ball_subset_ball hRle)) le_rfl
    refine ⟨(hp_mem_m m).mono_measure hμle, ?_⟩
    have hbound (n : ℕ) :
        lpNorm (p_seq n - p) (ENNReal.ofReal q)
          ((μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ R)) ≤
        (M m / (1 - r)) * r ^ n := by
      have hfin : eLpNorm (p_seq n - p) (ENNReal.ofReal q) (μm m) ≠ ⊤ :=
        ((hp_mem m n).sub (hp_mem_m m)).eLpNorm_lt_top.ne
      rw [← toReal_eLpNorm]
      calc (eLpNorm (p_seq n - p) (ENNReal.ofReal q)
              ((μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ R))).toReal
          ≤ (eLpNorm (p_seq n - p) (ENNReal.ofReal q) (μm m)).toReal :=
            ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ hμle)
        _ = lpNorm (p_seq n - p) (ENNReal.ofReal q) (μm m) := toReal_eLpNorm
        _ ≤ (M m / (1 - r)) * r ^ n := hp_err_m m n
    have htend0 : Tendsto (fun n : ℕ ↦ (M m / (1 - r)) * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (M m / (1 - r))
    exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hbound htend0
  have hp_slice : ∀ᵐ t : α ∂μ,
      ∀ m : ℕ,
        MemLp (fun x : X ↦ p (t, x)) (ENNReal.ofReal q)
          (ν.restrict (Metric.ball x₀ (m + 1 : ℝ))) ∧
        Tendsto (fun n : ℕ ↦
          lpNorm (fun x : X ↦ p_seq n (t, x) - p (t, x)) (ENNReal.ofReal q)
            (ν.restrict (Metric.ball x₀ (m + 1 : ℝ)))) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro m
    have hprod_eq : μ.prod (ν.restrict (Metric.ball x₀ (m + 1 : ℝ))) = μm m := by
      change μ.prod (ν.restrict (Metric.ball x₀ (m + 1 : ℝ))) =
        (μ.prod ν).restrict (Set.univ ×ˢ Metric.ball x₀ (m + 1 : ℝ))
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hmem_n (n : ℕ) : MemLp (p_seq n) (ENNReal.ofReal q)
        (μ.prod (ν.restrict (Metric.ball x₀ (m + 1 : ℝ)))) := by
      rw [hprod_eq]; exact hp_mem m n
    have hmem_p : MemLp p (ENNReal.ofReal q)
        (μ.prod (ν.restrict (Metric.ball x₀ (m + 1 : ℝ)))) := by
      rw [hprod_eq]; exact hp_mem_m m
    have herr_m (n : ℕ) : lpNorm (p_seq n - p) (ENNReal.ofReal q)
        (μ.prod (ν.restrict (Metric.ball x₀ (m + 1 : ℝ)))) ≤ (M m / (1 - r)) * r ^ n := by
      rw [hprod_eq]; exact hp_err_m m n
    exact (ae_tendsto_slice_lpNorm_of_geometric_err hq0 hr0 hr1 hmem_n hmem_p herr_m).mono
      fun t ht ↦ ⟨ht.2.1, ht.2.2⟩
  exact ⟨p, hp_meas, hp_loc, hp_ball, hp_slice⟩

end BallGluing

/-! ### Mixed Bochner--Lebesgue Limit Passage -/

section MixedLpLimit

private lemma aestronglyMeasurable_slice_lpNorm_prod {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {r : ℝ} (hr : 0 < r) {w : α × β → E} (hw : AEStronglyMeasurable w (μ.prod ν)) :
    AEStronglyMeasurable (fun t : α ↦ lpNorm (fun x : β ↦ w (t, x)) (ENNReal.ofReal r) ν) μ := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hrtop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : AEMeasurable (fun t : α ↦ ∫⁻ x : β, ‖w (t, x)‖ₑ ^ r ∂ν) μ :=
    (hw.eNorm.pow_const r).lintegral_prod_right'
  have hmeas_rhs : AEStronglyMeasurable
      (fun t : α ↦ ((∫⁻ x : β, ‖w (t, x)‖ₑ ^ r ∂ν) ^ (1 / r)).toReal) μ :=
    ((hm.pow_const (1 / r)).ennreal_toReal).aestronglyMeasurable
  refine hmeas_rhs.congr (hw.prodMk_left.mono fun t ht ↦ ?_)
  dsimp only
  rw [← toReal_eLpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop ht,
    ENNReal.toReal_ofReal hr.le]

private lemma lpNorm_sub_le_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {f g : α → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    lpNorm (f - g) (ENNReal.ofReal q) μ ≤
      lpNorm f (ENNReal.ofReal q) μ + lpNorm g (ENNReal.ofReal q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩) (eLpNorm_sub_le hp1)

private lemma abs_lpNorm_sub_lpNorm_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {f g : α → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    |lpNorm f (ENNReal.ofReal q) μ - lpNorm g (ENNReal.ofReal q) μ| ≤
      lpNorm (f - g) (ENNReal.ofReal q) μ := by
  rw [abs_le]
  have h1 : lpNorm f (ENNReal.ofReal q) μ ≤
      lpNorm (f - g) (ENNReal.ofReal q) μ + lpNorm g (ENNReal.ofReal q) μ := by
    have heq : f = (f - g) - (-g) := by ext x; simp
    have h := lpNorm_sub_le_add hq (hf.sub hg) hg.neg
    rw [← heq] at h
    have hneg : lpNorm (-g) (ENNReal.ofReal q) μ = lpNorm g (ENNReal.ofReal q) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_neg]
    rwa [hneg] at h
  have h2 : lpNorm g (ENNReal.ofReal q) μ ≤
      lpNorm (f - g) (ENNReal.ofReal q) μ + lpNorm f (ENNReal.ofReal q) μ := by
    have heq : g = f - (f - g) := by ext x; simp
    have h := lpNorm_sub_le_add hq hf (hf.sub hg)
    rw [← heq] at h
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma mixedLp_outer_sub {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {q r : ℝ} (hr : 1 ≤ r) {f g : α × β → E}
    (hf_m : AEStronglyMeasurable f (μ.prod ν)) (hg_m : AEStronglyMeasurable g (μ.prod ν))
    (hf_s : ∀ᵐ t : α ∂μ, MemLp (fun x : β ↦ f (t, x)) (ENNReal.ofReal r) ν)
    (hg_s : ∀ᵐ t : α ∂μ, MemLp (fun x : β ↦ g (t, x)) (ENNReal.ofReal r) ν)
    (hf_o : MemLp (fun t : α ↦ lpNorm (fun x : β ↦ f (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ)
    (hg_o : MemLp (fun t : α ↦ lpNorm (fun x : β ↦ g (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ) :
    MemLp (fun t : α ↦ lpNorm (fun x : β ↦ (f - g) (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ := by
  have hnorm_meas := aestronglyMeasurable_slice_lpNorm_prod (by linarith : 0 < r) (hf_m.sub hg_m)
  have hle : ∀ᵐ t : α ∂μ,
      ‖lpNorm (fun x : β ↦ (f - g) (t, x)) (ENNReal.ofReal r) ν‖ ≤
        ‖lpNorm (fun x : β ↦ f (t, x)) (ENNReal.ofReal r) ν +
          lpNorm (fun x : β ↦ g (t, x)) (ENNReal.ofReal r) ν‖ := by
    filter_upwards [hf_s, hg_s] with t hft hgt
    rw [Real.norm_of_nonneg lpNorm_nonneg,
      Real.norm_of_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)]
    exact lpNorm_sub_le_add hr hft hgt
  exact (hf_o.add hg_o).mono hnorm_meas hle

private lemma mixedLp_sub_triangle {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) {a b c : α × β → E}
    (ha_m : AEStronglyMeasurable a (μ.prod ν)) (hb_m : AEStronglyMeasurable b (μ.prod ν))
    (hc_m : AEStronglyMeasurable c (μ.prod ν))
    (ha_s : ∀ᵐ t : α ∂μ, MemLp (fun x : β ↦ a (t, x)) (ENNReal.ofReal r) ν)
    (hb_s : ∀ᵐ t : α ∂μ, MemLp (fun x : β ↦ b (t, x)) (ENNReal.ofReal r) ν)
    (hc_s : ∀ᵐ t : α ∂μ, MemLp (fun x : β ↦ c (t, x)) (ENNReal.ofReal r) ν)
    (ha_o : MemLp (fun t : α ↦ lpNorm (fun x : β ↦ a (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ)
    (hb_o : MemLp (fun t : α ↦ lpNorm (fun x : β ↦ b (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ)
    (hc_o : MemLp (fun t : α ↦ lpNorm (fun x : β ↦ c (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ) :
    lpNorm (fun t : α ↦ lpNorm (fun x : β ↦ (a - c) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ ≤
      lpNorm (fun t : α ↦ lpNorm (fun x : β ↦ (a - b) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ +
      lpNorm (fun t : α ↦ lpNorm (fun x : β ↦ (b - c) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hab := mixedLp_outer_sub hr ha_m hb_m ha_s hb_s ha_o hb_o
  have hbc := mixedLp_outer_sub hr hb_m hc_m hb_s hc_s hb_o hc_o
  have hac := mixedLp_outer_sub hr ha_m hc_m ha_s hc_s ha_o hc_o
  have hle_ae : ∀ᵐ t : α ∂μ,
      ‖lpNorm (fun x : β ↦ (a - c) (t, x)) (ENNReal.ofReal r) ν‖ ≤
        ‖lpNorm (fun x : β ↦ (a - b) (t, x)) (ENNReal.ofReal r) ν +
          lpNorm (fun x : β ↦ (b - c) (t, x)) (ENNReal.ofReal r) ν‖ := by
    filter_upwards [ha_s, hb_s, hc_s] with t hat hbt hct
    rw [Real.norm_of_nonneg lpNorm_nonneg,
      Real.norm_of_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)]
    have heq : ((fun x : β ↦ a (t, x)) - (fun x : β ↦ b (t, x))) -
        ((fun x : β ↦ c (t, x)) - (fun x : β ↦ b (t, x))) =
        fun x : β ↦ (a - c) (t, x) := by ext x; simp
    have hstep := lpNorm_sub_le_add hr (hat.sub hbt) (hct.sub hbt)
    rw [heq] at hstep
    have hneg : lpNorm ((fun x : β ↦ c (t, x)) - (fun x : β ↦ b (t, x))) (ENNReal.ofReal r) ν =
        lpNorm (fun x : β ↦ (b - c) (t, x)) (ENNReal.ofReal r) ν := by
      have heq' : ((fun x : β ↦ c (t, x)) - (fun x : β ↦ b (t, x))) =
          -(fun x : β ↦ (b - c) (t, x)) := by ext x; simp
      rw [heq', ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_neg]
    rwa [hneg] at hstep
  have heLp_le :
      eLpNorm (fun t : α ↦ lpNorm (fun x : β ↦ (a - c) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ ≤
      eLpNorm (fun t : α ↦ lpNorm (fun x : β ↦ (a - b) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ +
      eLpNorm (fun t : α ↦ lpNorm (fun x : β ↦ (b - c) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ :=
    (eLpNorm_mono_ae hac.aestronglyMeasurable hle_ae).trans (eLpNorm_add_le hp1)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hab.eLpNorm_lt_top.ne hbc.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hab.eLpNorm_lt_top.ne, hbc.eLpNorm_lt_top.ne⟩) heLp_le

/-- **Mixed Bochner--Lebesgue limit passage under summable differences**: for a finite measure
$\mu$ on $\alpha$, a locally finite measure $\nu$ on a proper metric space $X$, exponents
$1 \le q \le r < \infty$, a sequence $w_n$ in $L^q(\mu; L^r(\nu; E))$ with summable consecutive
mixed-norm differences $\|w_{n+1} - w_n\|_{L^q(\mu; L^r(\nu))} \le u_n$, and an a.e.-strongly
measurable field $w$ agreeing with the slicewise local $L^q(B(x_0, m + 1); \nu)$ limits of $w_n$
for $\mu$-a.e. $t \in \alpha$, we have $w \in L^q(\mu; L^r(\nu; E))$,
$\|w_n - w\|_{L^q(\mu; L^r(\nu))} \to 0$, and
$\|w_n\|_{L^q(\mu; L^r(\nu))} \to \|w\|_{L^q(\mu; L^r(\nu))}$. -/
public theorem memMixedLp_and_tendsto_of_summable_diff {α X E : Type*}
    [MeasurableSpace α] [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure α} [IsFiniteMeasure μ] {ν : Measure X} [IsLocallyFiniteMeasure ν]
    (x₀ : X) {q r : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r)
    {w_seq : ℕ → α × X → E} {w : α × X → E} {u : ℕ → ℝ} (hu : Summable u)
    (hw_meas_seq : ∀ n : ℕ, AEStronglyMeasurable (w_seq n) (μ.prod ν))
    (hw_slice_seq : ∀ n : ℕ, ∀ᵐ t : α ∂μ,
      MemLp (fun x : X ↦ w_seq n (t, x)) (ENNReal.ofReal r) ν)
    (hw_outer_seq : ∀ n : ℕ, MemLp (fun t : α ↦
      lpNorm (fun x : X ↦ w_seq n (t, x)) (ENNReal.ofReal r) ν) (ENNReal.ofReal q) μ)
    (hdiff : ∀ n : ℕ, lpNorm (fun t : α ↦
      lpNorm (fun x : X ↦ (w_seq (n + 1) - w_seq n) (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ ≤ u n)
    (hw_meas : AEStronglyMeasurable w (μ.prod ν))
    (hball : ∀ᵐ t : α ∂μ,
      ∀ m : ℕ,
        MemLp (fun x : X ↦ w (t, x)) (ENNReal.ofReal q)
          (ν.restrict (Metric.ball x₀ (m + 1 : ℝ))) ∧
        Tendsto (fun n : ℕ ↦
          lpNorm (fun x : X ↦ w_seq n (t, x) - w (t, x)) (ENNReal.ofReal q)
            (ν.restrict (Metric.ball x₀ (m + 1 : ℝ)))) atTop (𝓝 0)) :
    (∀ᵐ t : α ∂μ, MemLp (fun x : X ↦ w (t, x)) (ENNReal.ofReal r) ν) ∧
      MemLp (fun t : α ↦ lpNorm (fun x : X ↦ w (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ ∧
      Tendsto (fun n : ℕ ↦ lpNorm (fun t : α ↦
        lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (fun t : α ↦
        lpNorm (fun x : X ↦ w_seq n (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ) atTop
        (𝓝 (lpNorm (fun t : α ↦ lpNorm (fun x : X ↦ w (t, x)) (ENNReal.ofReal r) ν)
          (ENNReal.ofReal q) μ)) := by
  have hq0 : 0 < q := by linarith
  have hr1 : 1 ≤ r := le_trans hq hqr
  have hr0 : 0 < r := by linarith
  have hp1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hp1r : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr1
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_netop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu_nn (n : ℕ) : 0 ≤ u n := lpNorm_nonneg.trans (hdiff n)
  let d : ℕ → α → ℝ := fun n t ↦
    lpNorm (fun x : X ↦ (w_seq (n + 1) - w_seq n) (t, x)) (ENNReal.ofReal r) ν
  have hd_mem (n : ℕ) : MemLp (d n) (ENNReal.ofReal q) μ :=
    mixedLp_outer_sub hr1 (hw_meas_seq (n + 1)) (hw_meas_seq n)
      (hw_slice_seq (n + 1)) (hw_slice_seq n) (hw_outer_seq (n + 1)) (hw_outer_seq n)
  let Cμ : ℝ≥0∞ := (μ Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal)
  have hCμ_lt : Cμ < ⊤ := by
    have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal := by
      rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hq0.le, div_one]
      exact sub_nonneg.mpr (div_le_one_of_le₀ hq hq0.le)
    exact ENNReal.rpow_lt_top_of_nonneg hexp (measure_ne_top μ Set.univ)
  have hd_lint (n : ℕ) :
      ∫⁻ t : α, ENNReal.ofReal (d n t) ∂μ ≤ ENNReal.ofReal (u n) * Cμ := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1q (hd_mem n).aestronglyMeasurable
    have hlhs : ∫⁻ t : α, ENNReal.ofReal (d n t) ∂μ = eLpNorm (d n) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hd_mem n).aestronglyMeasurable]
      exact lintegral_congr fun t ↦ (Real.eNorm_eq_ofReal lpNorm_nonneg).symm
    calc ∫⁻ t : α, ENNReal.ofReal (d n t) ∂μ
        = eLpNorm (d n) 1 μ := hlhs
      _ ≤ eLpNorm (d n) (ENNReal.ofReal q) μ * Cμ := h1
      _ = ENNReal.ofReal (lpNorm (d n) (ENNReal.ofReal q) μ) * Cμ := by
          rw [← toReal_eLpNorm, ENNReal.ofReal_toReal (hd_mem n).eLpNorm_lt_top.ne]
      _ ≤ ENNReal.ofReal (u n) * Cμ :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdiff n)) zero_le
  have hsum_ae : ∀ᵐ t : α ∂μ, Summable (fun n ↦ d n t) := by
    have hmeas (n : ℕ) : AEMeasurable (fun t : α ↦ ENNReal.ofReal (d n t)) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hd_mem n).aestronglyMeasurable.aemeasurable
    have htsum_lt : ∫⁻ t : α, ∑' n : ℕ, ENNReal.ofReal (d n t) ∂μ < ⊤ := by
      rw [lintegral_tsum hmeas]
      calc ∑' n : ℕ, ∫⁻ t : α, ENNReal.ofReal (d n t) ∂μ
          ≤ ∑' n : ℕ, ENNReal.ofReal (u n) * Cμ := tsum_le_tsum hd_lint
        _ = (∑' n : ℕ, ENNReal.ofReal (u n)) * Cμ := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (∑' n : ℕ, u n) * Cμ := by
            rw [ENNReal.ofReal_tsum_of_nonneg hu_nn hu]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCμ_lt
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) htsum_lt.ne] with t ht
    exact (ENNReal.summable_toReal ht.ne).congr fun n ↦ ENNReal.toReal_ofReal lpNorm_nonneg
  have hslice_conv : ∀ᵐ t : α ∂μ,
      MemLp (fun x : X ↦ w (t, x)) (ENNReal.ofReal r) ν ∧
      Tendsto (fun n : ℕ ↦
        lpNorm (fun x : X ↦ w_seq n (t, x) - w (t, x)) (ENNReal.ofReal r) ν) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hw_slice_seq, hw_meas.prodMk_left, hball, hsum_ae]
      with t hwt_mem _hwt_meas hball_t hsum_t
    obtain ⟨H, hH_mem, _, hH_tend, _⟩ :=
      exists_memLp_tendsto_of_summable_diff hp1r hsum_t hwt_mem (fun _ ↦ le_rfl)
    have hHeq : (fun x : X ↦ w (t, x)) =ᵐ[ν] H := by
      have hball_eq (m : ℕ) : (fun x : X ↦ w (t, x)) =ᵐ[ν.restrict
          (Metric.ball x₀ (m + 1 : ℝ))] H := by
        set B := Metric.ball x₀ (m + 1 : ℝ)
        have hvol_fin : ν B ≠ ⊤ := (measure_ball_lt_top (μ := ν) (x := x₀) (r := (m + 1 : ℝ))).ne
        have hexp_nn : 0 ≤ 1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal r).toReal := by
          rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hr0.le]
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqr)
        have hmem_ball {f : X → E} (hf : MemLp f (ENNReal.ofReal r) ν) :
            MemLp f (ENNReal.ofReal q) (ν.restrict B) := by
          change eLpNorm f (ENNReal.ofReal q) (ν.restrict B) < ⊤
          have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν.restrict B)
            (ENNReal.ofReal_le_ofReal hqr) hf.aestronglyMeasurable.restrict
          rw [Measure.restrict_apply_univ] at h1
          exact (h1.trans (mul_le_mul_of_nonneg_right
            (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le)).trans_lt
            (ENNReal.mul_lt_top hf.eLpNorm_lt_top
              (ENNReal.rpow_lt_top_of_nonneg hexp_nn hvol_fin))
        have hH_ball_tend : Tendsto (fun n : ℕ ↦
            lpNorm (fun x : X ↦ w_seq n (t, x) - H x) (ENNReal.ofReal q)
              (ν.restrict B)) atTop (𝓝 0) := by
          set V : ℝ := (ν B ^
            (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal
          have hbound (n : ℕ) :
              lpNorm (fun x : X ↦ w_seq n (t, x) - H x) (ENNReal.ofReal q) (ν.restrict B) ≤
                V * lpNorm ((fun x : X ↦ w_seq n (t, x)) - H) (ENNReal.ofReal r) ν := by
            have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν.restrict B)
              (ENNReal.ofReal_le_ofReal hqr)
              (((hwt_mem n).sub hH_mem).aestronglyMeasurable.restrict)
            rw [Measure.restrict_apply_univ] at h1
            have h2 := h1.trans (mul_le_mul_of_nonneg_right
              (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le)
            have hfin_r : eLpNorm ((fun x : X ↦ w_seq n (t, x)) - H) (ENNReal.ofReal r) ν ≠ ⊤ :=
              ((hwt_mem n).sub hH_mem).eLpNorm_lt_top.ne
            have hfin_V : ν B ^
                (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal r).toReal) ≠ ⊤ :=
              (ENNReal.rpow_lt_top_of_nonneg hexp_nn hvol_fin).ne
            rw [← toReal_eLpNorm, ← toReal_eLpNorm, mul_comm V]
            calc (eLpNorm (fun x ↦ w_seq n (t, x) - H x) (ENNReal.ofReal q)
                    (ν.restrict B)).toReal
                ≤ (eLpNorm ((fun x ↦ w_seq n (t, x)) - H) (ENNReal.ofReal r) ν *
                    ν B ^ (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal :=
                  ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_r hfin_V) h2
              _ = _ := ENNReal.toReal_mul
          exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hbound
            (by simpa using hH_tend.const_mul V)
        have hzero_lp : lpNorm ((fun x : X ↦ w (t, x)) - H) (ENNReal.ofReal q)
            (ν.restrict B) = 0 := by
          have hle_n (n : ℕ) :
              lpNorm ((fun x : X ↦ w (t, x)) - H) (ENNReal.ofReal q) (ν.restrict B) ≤
                lpNorm (fun x : X ↦ w_seq n (t, x) - w (t, x)) (ENNReal.ofReal q)
                  (ν.restrict B) +
                lpNorm (fun x : X ↦ w_seq n (t, x) - H x) (ENNReal.ofReal q)
                  (ν.restrict B) := by
            have heq : ((fun x : X ↦ w (t, x)) - H) =
                ((fun x : X ↦ w_seq n (t, x)) - H) -
                  ((fun x : X ↦ w_seq n (t, x)) - (fun x : X ↦ w (t, x))) := by
              ext x; simp
            rw [heq, add_comm]
            exact lpNorm_sub_le_add hq ((hmem_ball (hwt_mem n)).sub (hmem_ball hH_mem))
              ((hmem_ball (hwt_mem n)).sub (hball_t m).1)
          have hsum0 : Tendsto (fun n : ℕ ↦
              lpNorm (fun x : X ↦ w_seq n (t, x) - w (t, x)) (ENNReal.ofReal q) (ν.restrict B) +
              lpNorm (fun x : X ↦ w_seq n (t, x) - H x) (ENNReal.ofReal q) (ν.restrict B))
              atTop (𝓝 0) := by
            simpa using (hball_t m).2.add hH_ball_tend
          exact le_antisymm (ge_of_tendsto hsum0 (Eventually.of_forall hle_n)) lpNorm_nonneg
        have hzero_eLp : eLpNorm ((fun x : X ↦ w (t, x)) - H) (ENNReal.ofReal q)
            (ν.restrict B) = 0 := by
          have hfin := ((hball_t m).1.sub (hmem_ball hH_mem)).eLpNorm_lt_top.ne
          rw [← ENNReal.ofReal_toReal hfin, toReal_eLpNorm, hzero_lp, ENNReal.ofReal_zero]
        have hsub0 : ((fun x : X ↦ w (t, x)) - H) =ᵐ[ν.restrict B] 0 :=
          (eLpNorm_eq_zero_iff hq_ne0).mp hzero_eLp
        exact hsub0.mono fun x hx ↦ sub_eq_zero.mp hx
      have hbad_sub : {x : X | ¬ w (t, x) = H x} ⊆
          ⋃ m : ℕ, {x : X | ¬ w (t, x) = H x} ∩ Metric.ball x₀ (m + 1 : ℝ) := by
        intro x hx
        exact Set.mem_iUnion.mpr ⟨Nat.floor (dist x x₀), hx,
          Metric.mem_ball.mpr (Nat.lt_floor_add_one (dist x x₀))⟩
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null hbad_sub (measure_iUnion_null fun m ↦ ?_)
      have h0 := ae_iff.mp (hball_eq m)
      rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h0
    refine ⟨hH_mem.ae_eq hHeq.symm, hH_tend.congr fun n ↦ ?_⟩
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    congr 1
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hHeq.symm)
  let tail : ℕ → ℝ := fun n ↦ ∑' j : ℕ, u (n + j)
  have htail_nn (n : ℕ) : 0 ≤ tail n := tsum_nonneg fun j ↦ hu_nn (n + j)
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (∑' j : ℕ, u j) - ∑ j ∈ Finset.range n, u j)
        atTop (𝓝 ((∑' j : ℕ, u j) - ∑' j : ℕ, u j)) :=
      tendsto_const_nhds.sub hu.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    have hsplit := hu.sum_add_tsum_nat_add n
    have hcomm : tail n = ∑' i : ℕ, u (i + n) := tsum_congr fun i ↦ by rw [add_comm]
    linarith
  have hdiff_tail (n k : ℕ) :
      lpNorm (fun t : α ↦ lpNorm (fun x : X ↦ (w_seq (n + k) - w_seq n) (t, x))
        (ENNReal.ofReal r) ν) (ENNReal.ofReal q) μ ≤ tail n := by
    have hsum : ∀ s : ℕ, lpNorm (fun t : α ↦ lpNorm (fun x : X ↦ (w_seq (n + s) - w_seq n) (t, x))
        (ENNReal.ofReal r) ν) (ENNReal.ofReal q) μ ≤ ∑ j ∈ Finset.range s, u (n + j) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.sum_range_succ]
        have hstep := mixedLp_sub_triangle hq hr1
          (hw_meas_seq (n + (s + 1))) (hw_meas_seq (n + s)) (hw_meas_seq n)
          (hw_slice_seq (n + (s + 1))) (hw_slice_seq (n + s)) (hw_slice_seq n)
          (hw_outer_seq (n + (s + 1))) (hw_outer_seq (n + s)) (hw_outer_seq n)
        have hidx : n + (s + 1) = (n + s) + 1 := by omega
        rw [hidx] at hstep ⊢
        linarith [hdiff (n + s)]
    exact (hsum k).trans (Summable.sum_le_tsum (Finset.range k) (fun j _ ↦ hu_nn (n + j))
      (hu.comp_injective (add_right_injective n)))
  have hfatou (n : ℕ) :
      eLpNorm (fun t : α ↦ lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (tail n) := by
    let g : ℕ → α → ℝ≥0∞ := fun k t ↦
      ENNReal.ofReal (lpNorm (fun x : X ↦ (w_seq (n + k) - w_seq n) (t, x))
        (ENNReal.ofReal r) ν) ^ q
    have hg_meas (k : ℕ) : AEMeasurable (g k) μ :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (aestronglyMeasurable_slice_lpNorm_prod hr0
          ((hw_meas_seq (n + k)).sub (hw_meas_seq n))).aemeasurable).pow_const q
    have hg_int (k : ℕ) : ∫⁻ t : α, g k t ∂μ ≤ ENNReal.ofReal (tail n) ^ q := by
      have hsub := mixedLp_outer_sub hr1 (hw_meas_seq (n + k)) (hw_meas_seq n)
        (hw_slice_seq (n + k)) (hw_slice_seq n) (hw_outer_seq (n + k)) (hw_outer_seq n)
      have heq : ∫⁻ t : α, g k t ∂μ =
          eLpNorm (fun t : α ↦ lpNorm (fun x : X ↦ (w_seq (n + k) - w_seq n) (t, x))
            (ENNReal.ofReal r) ν) (ENNReal.ofReal q) μ ^ q := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hsub.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
          ENNReal.rpow_one]
        refine lintegral_congr fun t ↦ ?_
        dsimp only [g]
        rw [Real.eNorm_eq_ofReal lpNorm_nonneg]
      rw [heq, ← ENNReal.ofReal_toReal hsub.eLpNorm_lt_top.ne, toReal_eLpNorm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hdiff_tail n k)) hq0.le
    have hlim_ae : ∀ᵐ t : α ∂μ,
        ENNReal.ofReal (lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν) ^ q =
          liminf (fun k ↦ g k t) atTop := by
      filter_upwards [ae_all_iff.mpr hw_slice_seq, hslice_conv] with t hmem_t hconv_t
      have hnorm_tend : Tendsto (fun k : ℕ ↦
          lpNorm (fun x : X ↦ (w_seq (n + k) - w_seq n) (t, x)) (ENNReal.ofReal r) ν)
          atTop (𝓝 (lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv_t.2 ε hε
        refine ⟨N, fun k hk ↦ ?_⟩
        have hsym : lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν =
            lpNorm ((fun x : X ↦ w (t, x)) - (fun x : X ↦ w_seq n (t, x)))
              (ENNReal.ofReal r) ν := by
          have heq : (fun x : X ↦ (w_seq n - w) (t, x)) =
              -((fun x : X ↦ w (t, x)) - (fun x : X ↦ w_seq n (t, x))) := by ext x; simp
          rw [heq, ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_neg]
        rw [Real.dist_eq, hsym]
        have htri := abs_lpNorm_sub_lpNorm_le hr1 ((hmem_t (n + k)).sub (hmem_t n))
          (hconv_t.1.sub (hmem_t n))
        have hsub_eq : ((fun x : X ↦ w_seq (n + k) (t, x)) - (fun x : X ↦ w_seq n (t, x))) -
            ((fun x : X ↦ w (t, x)) - (fun x : X ↦ w_seq n (t, x))) =
            fun x : X ↦ w_seq (n + k) (t, x) - w (t, x) := by ext x; simp
        rw [hsub_eq] at htri
        have hkn := hN (n + k) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg] at hkn
        exact lt_of_le_of_lt htri hkn
      have hg_tend : Tendsto (fun k : ℕ ↦ g k t) atTop
          (𝓝 (ENNReal.ofReal (lpNorm (fun x : X ↦ (w_seq n - w) (t, x))
            (ENNReal.ofReal r) ν) ^ q)) :=
        ((ENNReal.continuous_ofReal.tendsto _).comp hnorm_tend).ennrpow_const q
      exact hg_tend.liminf_eq.symm
    have hlint_le :
        ∫⁻ t : α, ENNReal.ofReal (lpNorm (fun x : X ↦ (w_seq n - w) (t, x))
          (ENNReal.ofReal r) ν) ^ q ∂μ ≤ ENNReal.ofReal (tail n) ^ q := by
      calc ∫⁻ t : α, ENNReal.ofReal (lpNorm (fun x : X ↦ (w_seq n - w) (t, x))
              (ENNReal.ofReal r) ν) ^ q ∂μ
          = ∫⁻ t : α, liminf (fun k ↦ g k t) atTop ∂μ := lintegral_congr_ae hlim_ae
        _ ≤ liminf (fun k ↦ ∫⁻ t : α, g k t ∂μ) atTop := lintegral_liminf_le' hg_meas
        _ ≤ ENNReal.ofReal (tail n) ^ q :=
            liminf_le_of_frequently_le' (Eventually.of_forall hg_int).frequently
    have herr_meas := aestronglyMeasurable_slice_lpNorm_prod hr0 ((hw_meas_seq n).sub hw_meas)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop herr_meas,
      ENNReal.toReal_ofReal hq0.le]
    have hlhs_eq :
        ∫⁻ t : α, ‖lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν‖ₑ ^ q ∂μ =
        ∫⁻ t : α, ENNReal.ofReal (lpNorm (fun x : X ↦ (w_seq n - w) (t, x))
          (ENNReal.ofReal r) ν) ^ q ∂μ :=
      lintegral_congr fun t ↦ by rw [Real.eNorm_eq_ofReal lpNorm_nonneg]
    rw [hlhs_eq]
    calc (∫⁻ t : α, ENNReal.ofReal (lpNorm (fun x : X ↦ (w_seq n - w) (t, x))
            (ENNReal.ofReal r) ν) ^ q ∂μ) ^ (1 / q)
        ≤ (ENNReal.ofReal (tail n) ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hlint_le (by positivity)
      _ = ENNReal.ofReal (tail n) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hw_norm_meas := aestronglyMeasurable_slice_lpNorm_prod hr0 hw_meas
  have herr0_mem : MemLp (fun t : α ↦
      lpNorm (fun x : X ↦ (w_seq 0 - w) (t, x)) (ENNReal.ofReal r) ν) (ENNReal.ofReal q) μ :=
    (hfatou 0).trans_lt ENNReal.ofReal_lt_top
  have hw_mem_t : MemLp (fun t : α ↦ lpNorm (fun x : X ↦ w (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ := by
    refine ((hw_outer_seq 0).add herr0_mem).mono hw_norm_meas ?_
    filter_upwards [hw_slice_seq 0, hslice_conv] with t h0 ht
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg lpNorm_nonneg,
      Real.norm_of_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)]
    have heq : (fun x : X ↦ w (t, x)) =
        (fun x : X ↦ w_seq 0 (t, x)) -
          ((fun x : X ↦ w_seq 0 (t, x)) - (fun x : X ↦ w (t, x))) := by ext x; simp
    have hstep := lpNorm_sub_le_add hr1 h0 (h0.sub ht.1)
    rwa [← heq] at hstep
  have herr_le (n : ℕ) :
      lpNorm (fun t : α ↦ lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν)
        (ENNReal.ofReal q) μ ≤ tail n := by
    rw [← toReal_eLpNorm]
    calc (eLpNorm _ (ENNReal.ofReal q) μ).toReal
        ≤ (ENNReal.ofReal (tail n)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfatou n)
      _ = tail n := ENNReal.toReal_ofReal (htail_nn n)
  have herr_tend : Tendsto (fun n : ℕ ↦ lpNorm (fun t : α ↦
      lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν)
      (ENNReal.ofReal q) μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) herr_le htail_tend
  refine ⟨hslice_conv.mono fun _ ht ↦ ht.1, hw_mem_t, herr_tend, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_tend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist_le :
      |lpNorm (fun t : α ↦ lpNorm (fun x : X ↦ w_seq n (t, x)) (ENNReal.ofReal r) ν)
          (ENNReal.ofReal q) μ -
        lpNorm (fun t : α ↦ lpNorm (fun x : X ↦ w (t, x)) (ENNReal.ofReal r) ν)
          (ENNReal.ofReal q) μ| ≤ tail n := by
    have hstep := abs_lpNorm_sub_lpNorm_le hq (hw_outer_seq n) hw_mem_t
    have hdom : lpNorm ((fun t : α ↦ lpNorm (fun x : X ↦ w_seq n (t, x)) (ENNReal.ofReal r) ν) -
        (fun t : α ↦ lpNorm (fun x : X ↦ w (t, x)) (ENNReal.ofReal r) ν))
        (ENNReal.ofReal q) μ ≤ tail n := by
      have hle_ae : ∀ᵐ t : α ∂μ,
          ‖lpNorm (fun x : X ↦ w_seq n (t, x)) (ENNReal.ofReal r) ν -
            lpNorm (fun x : X ↦ w (t, x)) (ENNReal.ofReal r) ν‖ ≤
          ‖lpNorm (fun x : X ↦ (w_seq n - w) (t, x)) (ENNReal.ofReal r) ν‖ := by
        filter_upwards [hw_slice_seq n, hslice_conv] with t hnt ht
        rw [Real.norm_eq_abs, Real.norm_of_nonneg lpNorm_nonneg]
        exact abs_lpNorm_sub_lpNorm_le hr1 hnt ht.1
      have heLp := (eLpNorm_mono_ae ((hw_outer_seq n).aestronglyMeasurable.sub
        hw_mem_t.aestronglyMeasurable) hle_ae).trans (hfatou n)
      rw [← toReal_eLpNorm]
      calc (eLpNorm _ (ENNReal.ofReal q) μ).toReal
          ≤ (ENNReal.ofReal (tail n)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
        _ = tail n := ENNReal.toReal_ofReal (htail_nn n)
    exact hstep.trans hdom
  rw [Real.dist_eq]
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn n)] at hNn
  exact lt_of_le_of_lt hdist_le hNn

/-- **Mixed Bochner--Lebesgue limit passage on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$**:
given $1 \le q \le r$, a geometric ratio $0 \le \rho < 1$, a sequence
$w_n \in L^q(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3); E)$ with geometrically decaying
mixed-norm differences $\|w_{n+1} - w_n\|_{L^q; L^r} \le M \rho^n$, and an a.e.-strongly
measurable field $w$ agreeing with the slicewise $L^q(B_{m+1})$ limits of $w_n$ for a.e.
$t \in \mathbb{T}_{\mathcal{T}}$, we have $w \in L^q(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3);
E)$, $\|w_n - w\|_{L^q; L^r} \to 0$, and $\|w_n\|_{L^q; L^r} \to \|w\|_{L^q; L^r}$. -/
public theorem memMixedTorusSpaceLp_and_tendsto_of_geometric_diff {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] (T : ℝ) [Fact (0 < T)] {q r : ℝ}
    (hq : 1 ≤ q) (hqr : q ≤ r)
    {w_seq : ℕ → AddCircle T × Euclid3 → E} {w : AddCircle T × Euclid3 → E}
    {M ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hw_seq : ∀ n : ℕ, MemMixedTorusSpaceLp T q r (w_seq n))
    (hdiff : ∀ n : ℕ, mixedTorusSpaceLpNorm T q r (w_seq (n + 1) - w_seq n) ≤ M * ρ ^ n)
    (hw_meas : AEStronglyMeasurable w (torusSpaceMeasure T))
    (hball : ∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
      ∀ m : ℕ,
        MemLp (fun x : Euclid3 ↦ w (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
        Tendsto (fun n : ℕ ↦
          lpNorm (fun x : Euclid3 ↦ w_seq n (t, x) - w (t, x)) (ENNReal.ofReal q)
            (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0)) :
    MemMixedTorusSpaceLp T q r w ∧
      Tendsto (fun n : ℕ ↦ mixedTorusSpaceLpNorm T q r (w_seq n - w)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ mixedTorusSpaceLpNorm T q r (w_seq n)) atTop
        (𝓝 (mixedTorusSpaceLpNorm T q r w)) := by
  have hu : Summable (fun n : ℕ ↦ M * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left M
  obtain ⟨hslice, houter, herr, hnorm⟩ :=
    memMixedLp_and_tendsto_of_summable_diff (μ := @AddCircle.haarAddCircle T _)
      (ν := (volume : Measure Euclid3)) (0 : Euclid3) hq hqr hu
      (fun n ↦ (hw_seq n).1) (fun n ↦ (hw_seq n).2.1) (fun n ↦ (hw_seq n).2.2)
      hdiff hw_meas hball
  exact ⟨⟨hw_meas, hslice, houter⟩, herr, hnorm⟩

end MixedLpLimit

end PaperLib.Analysis.StokesOseenExterior
