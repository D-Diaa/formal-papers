module

public import PaperLib.NumberTheory.LSeries.PrimeZeta.MoebiusInversion
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.DiscreteSubset

import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.PNat.Equiv
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Contour.Argument.Principle
import TauCeti.Geometry.Manifold.Connected

/-!
# Natural Boundary of the Prime Zeta Function

This module establishes the analytic continuation and natural-boundary theory of the complex and
real prime zeta functions $P(s)$ and $P_{\mathbb{R}}(s)$ across the right half-plane
$\mathrm{Re}(s) > 0$, proving that the imaginary axis $\mathrm{Re}(s) = 0$ is a natural boundary
of $P(s)$ (Landau--Walfisz):

* **Logarithmic derivative continuation**: defines `PaperLib.Complex.primeZetaContDeriv`,
  $$P'_{\mathrm{cont}}(s) = \sum_{n=1}^{\infty} \mu(n) \frac{\zeta'(ns)}{\zeta(ns)},$$
  proves its summability for $\mathrm{Re}(s) > 0$, holomorphy of $P(s)$ on
  $\mathrm{Re}(s) > 1$ and $P'_{\mathrm{cont}}(s)$ off $\mathcal{S}_{\mathrm{pol}}$, and
  $P'(s) = P'_{\mathrm{cont}}(s)$ for $\mathrm{Re}(s) > 1$.
* **Topology of the polar locus**: proves `PaperLib.Complex.primeZetaPolarSet` is discrete in
  $\mathbb{C}$ and closed in $\{\mathrm{Re}(s) > 0\}$, so deleting it preserves preconnectedness.
* **Real-axis singularities**: proves $P_{\mathrm{cont},\mathbb{R}}(s) \to \pm\infty$ as
  $s \to (1/k)^+$ when $\mu(k) = \pm 1$.
* **Natural boundary along $\mathrm{Re}(s) = 0$**: proves every disk centered on
  $\mathrm{Re}(s) = 0$ contains a pole $s_0 = \rho / q \in \mathcal{S}_{\mathrm{pol}}$ of
  $P'_{\mathrm{cont}}$ with nonzero residue, blocking analytic continuation across $\mathrm{Re}(s) =
  0$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Complex.primeZetaContDeriv`, `PaperLib.Complex.primeZetaContDeriv_def`:
  Möbius-inverted logarithmic derivative series $P'_{\mathrm{cont}}(s)$ and its unfolding.

## Main results

- `PaperLib.Complex.primeZetaContDeriv_conj`, `PaperLib.Complex.summable_primeZetaContDeriv`,
  `PaperLib.Complex.notMem_primeZetaPolarSet_of_one_lt_re`,
  `PaperLib.Complex.analyticOnNhd_primeZeta`, `PaperLib.Complex.analyticOnNhd_primeZetaContDeriv`,
  `PaperLib.Complex.deriv_primeZeta_eq_primeZetaContDeriv`: convergence, holomorphy, and
  $P' = P'_{\mathrm{cont}}$.
- `PaperLib.Complex.isOpen_re_pos_sdiff_primeZetaPolarSet`,
  `PaperLib.Complex.isDiscrete_primeZetaPolarSet`,
  `PaperLib.Complex.isPreconnected_sdiff_primeZetaPolarSet`: polar-locus topology.
- `PaperLib.Real.tendsto_primeZetaCont_atTop_of_moebius_eq_one`,
  `PaperLib.Real.tendsto_primeZetaCont_atBot_of_moebius_eq_neg_one`: real-axis divergence at $1/k$.
- `PaperLib.Complex.exists_pole_primeZetaContDeriv_in_ball`,
  `PaperLib.Complex.not_exists_analyticOnNhd_extension_primeZetaContDeriv`,
  `PaperLib.Complex.not_exists_analyticOnNhd_extension_primeZeta`,
  `PaperLib.Complex.not_exists_analyticOnNhd_strip_extension_primeZeta`:
  dense poles on $\mathrm{Re}(s) = 0$ and non-continuability of $P'_{\mathrm{cont}}$ and $P$.

## References

- C.-E. Fröberg, *On the prime zeta function*, BIT **8** (1968), 187–202,
  doi:10.1007/bf01933420.
- Y. Motohashi, *Spectral Theory of the Riemann Zeta-Function*, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511983399.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, doi:10.1017/cbo9780511618314.
- S. J. Patterson, *An Introduction to the Theory of the Riemann Zeta-Function*, Cambridge
  University Press, 1988, doi:10.1017/cbo9780511623707.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  doi:10.1007/978-1-4757-5579-4.
-/

public section

open Filter Set Metric PaperLib.DirichletEta
open scoped Topology ArithmeticFunction.Moebius ComplexConjugate

/-! ### Section 1: Tail splitting, geometric helpers, and uniform zeta estimates -/

private def pnatShift (N : ℕ+) (m : ℕ) : ℕ+ :=
  ⟨m + (N : ℕ), Nat.add_pos_right m N.pos⟩

private noncomputable def pnatPrefix (N : ℕ+) : Finset ℕ+ :=
  (Finset.range ((N : ℕ) - 1)).map ⟨Nat.succPNat, Nat.succPNat_injective⟩

private lemma mem_pnatPrefix_iff {N n : ℕ+} : n ∈ pnatPrefix N ↔ (n : ℕ) < N := by
  simp only [pnatPrefix, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨k, hk, h⟩ ↦ by subst h; rw [Nat.succPNat_coe]; have := N.pos; omega,
    fun hn ↦ ⟨(n : ℕ) - 1, by have := n.pos; omega,
      PNat.eq (by rw [Nat.succPNat_coe]; have := n.pos; omega)⟩⟩

private lemma summable_pnat_of_tail {α : Type*} [NormedAddCommGroup α] {f : ℕ+ → α} (N : ℕ+)
    (htail : Summable fun m : ℕ ↦ f (pnatShift N m)) : Summable f := by
  refine Equiv.pnatEquivNat.symm.summable_iff.mp ((summable_nat_add_iff ((N : ℕ) - 1)).mp ?_)
  refine htail.congr fun m ↦ congrArg f (PNat.eq ?_)
  simp [Equiv.pnatEquivNat, pnatShift]; have := N.pos; omega

private lemma tsum_pnat_eq_sum_add_tsum_tail {α : Type*} [NormedAddCommGroup α]
    {f : ℕ+ → α} (N : ℕ+) (htail : Summable fun m : ℕ ↦ f (pnatShift N m)) :
    ∑' n : ℕ+, f n = (∑ n ∈ pnatPrefix N, f n) + ∑' m : ℕ, f (pnatShift N m) := by
  let g : ℕ → α := fun k ↦ f k.succPNat
  have hg_tail : Summable fun m : ℕ ↦ g (m + ((N : ℕ) - 1)) := by
    refine htail.congr fun m ↦ congrArg f (PNat.eq ?_)
    simp [pnatShift]; have := N.pos; omega
  have hg : Summable g := (summable_nat_add_iff ((N : ℕ) - 1)).mp hg_tail
  have hsum_nat : ∑' n : ℕ+, f n = ∑' k : ℕ, g k := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    exact tsum_congr fun k ↦ congrArg f (PNat.eq (by simp [Equiv.pnatEquivNat]))
  rw [hsum_nat, ← hg.sum_add_tsum_nat_add ((N : ℕ) - 1)]
  congr 1
  · simp [pnatPrefix, Finset.sum_map, g]
  · refine tsum_congr fun m ↦ congrArg f (PNat.eq ?_)
    simp [pnatShift]; have := N.pos; omega

private lemma re_gt_sub_of_mem_ball {z₀ w : ℂ} {r : ℝ} (hw : w ∈ ball z₀ r) :
    z₀.re - r < w.re := by
  have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ := Complex.abs_re_le_norm (w - z₀)
  have h2 : ‖w - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  linarith [(abs_lt.mp (h1.trans_lt h2)).1]

private lemma ne_one_of_one_lt_re {w : ℂ} (hw : 1 < w.re) : w ≠ 1 :=
  fun h ↦ by linarith [show w.re = 1 by simp [h]]

private lemma analyticAt_logDeriv_riemannZeta {w : ℂ} (hne1 : w ≠ 1)
    (hnz : riemannZeta w ≠ 0) : AnalyticAt ℂ (logDeriv riemannZeta) w := by
  have hζ : AnalyticAt ℂ riemannZeta w := analyticOn_riemannZeta w hne1
  change AnalyticAt ℂ (deriv riemannZeta / riemannZeta) w
  exact hζ.deriv.div hζ hnz

private lemma tendsto_sub_mul_nhdsNE_zero {f : ℂ → ℂ} {c : ℂ} (hf : ContinuousAt f c) :
    Tendsto (fun z : ℂ ↦ (z - c) * f z) (𝓝[≠] c) (𝓝 0) := by
  have h : ContinuousAt (fun z : ℂ ↦ (z - c) * f z) c :=
    (continuousAt_id.sub continuousAt_const).mul hf
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

private lemma norm_riemannZeta_sub_one_le {w : ℂ} (hw : 2 ≤ w.re) :
    ‖riemannZeta w - 1‖ ≤ 4 * (2 : ℝ) ^ (-w.re) := by
  have hw1 : 1 < w.re := by linarith
  have hsum_s : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ w) := by
    refine Summable.of_norm ((Real.summable_nat_rpow_inv.mpr hw1).comp_injective
      Nat.succ_injective |>.congr fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn, Function.comp_apply, Nat.cast_succ]
  have hpeel : riemannZeta w - 1 = ∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ w := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw1, hsum_s.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hzeta2_shift : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 2).mpr hasSum_zeta_two
    rw [show (∑ i ∈ Finset.range 2, (1 / (i : ℝ) ^ 2)) = 1 by simp [Finset.sum_range_succ]] at h1
    exact h1.congr_fun fun n ↦ by push_cast; rfl
  have hterm_le (n : ℕ) :
      ‖1 / ((n : ℂ) + 2) ^ w‖ ≤ 4 * (2 : ℝ) ^ (-w.re) * (1 / ((n : ℝ) + 2) ^ 2) := by
    have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [one_div, norm_inv, show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, ← Real.rpow_neg hn0.le,
      show ((n : ℝ) + 2) ^ (-w.re) = ((n : ℝ) + 2) ^ (-(w.re - 2)) * ((n : ℝ) + 2) ^ (-2 : ℝ) by
        rw [← Real.rpow_add hn0]; congr 1; ring,
      show ((n : ℝ) + 2) ^ (-2 : ℝ) = 1 / ((n : ℝ) + 2) ^ 2 by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le,
          Real.rpow_natCast, one_div]]
    have hpow_le := Real.rpow_le_rpow_of_nonpos zero_lt_two hn2 (by linarith : -(w.re - 2) ≤ 0)
    have h2_eq : (2 : ℝ) ^ (-(w.re - 2)) = 4 * (2 : ℝ) ^ (-w.re) := by
      rw [show -(w.re - 2) = 2 + (-w.re) by ring, Real.rpow_add zero_lt_two]; norm_num
    exact mul_le_mul_of_nonneg_right (hpow_le.trans_eq h2_eq) (by positivity)
  have hsum_dom := hzeta2_shift.summable.mul_left (4 * (2 : ℝ) ^ (-w.re))
  have hsum_norm : Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 2) ^ w‖) :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hpi : Real.pi ^ 2 / 6 - 1 ≤ 1 := by
    have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
  calc ‖riemannZeta w - 1‖
    _ = ‖∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ w‖ := by rw [hpeel]
    _ ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 2) ^ w‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, 4 * (2 : ℝ) ^ (-w.re) * (1 / ((n : ℝ) + 2) ^ 2) :=
        hsum_norm.tsum_le_tsum hterm_le hsum_dom
    _ = 4 * (2 : ℝ) ^ (-w.re) * (Real.pi ^ 2 / 6 - 1) := by
        rw [tsum_mul_left, hzeta2_shift.tsum_eq]
    _ ≤ 4 * (2 : ℝ) ^ (-w.re) * 1 := by gcongr
    _ = 4 * (2 : ℝ) ^ (-w.re) := mul_one _

private lemma norm_riemannZeta_sub_one_le_half {w : ℂ} (hw : 3 ≤ w.re) :
    ‖riemannZeta w - 1‖ ≤ 1 / 2 := by
  calc ‖riemannZeta w - 1‖
    _ ≤ 4 * (2 : ℝ) ^ (-w.re) := norm_riemannZeta_sub_one_le (by linarith)
    _ ≤ 4 * (2 : ℝ) ^ (-(3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
          (by norm_num)
    _ = 1 / 2 := by norm_num

private lemma riemannZeta_slitPlane_of_three_le_re {w : ℂ} (hw : 3 ≤ w.re) :
    riemannZeta w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |(riemannZeta w).re - 1| ≤ 1 / 2 :=
    (by simp : |(riemannZeta w).re - 1| = |(riemannZeta w - 1).re|).trans_le
      ((Complex.abs_re_le_norm _).trans (norm_riemannZeta_sub_one_le_half hw))
  linarith [(abs_le.mp hre).1]

private lemma norm_log_riemannZeta_le {w : ℂ} (hw : 3 ≤ w.re) :
    ‖Complex.log (riemannZeta w)‖ ≤ 6 * (2 : ℝ) ^ (-w.re) := by
  have hbd := norm_riemannZeta_sub_one_le (by linarith : 2 ≤ w.re)
  have hlog := Complex.norm_log_one_add_half_le_self (norm_riemannZeta_sub_one_le_half hw)
  rw [add_sub_cancel] at hlog; linarith

private lemma abs_log_riemannZeta_re_le {w : ℝ} (hw : 3 ≤ w) :
    |Real.log (|(riemannZeta (w : ℂ)).re|)| ≤ 8 * (2 : ℝ) ^ (-w) := by
  have hbd := norm_riemannZeta_sub_one_le (w := (w : ℂ)) (by rw [Complex.ofReal_re]; linarith)
  simp only [Complex.ofReal_re] at hbd
  have hre_sub : |(riemannZeta (w : ℂ)).re - 1| ≤ 4 * (2 : ℝ) ^ (-w) :=
    (by simp : |(riemannZeta (w : ℂ)).re - 1| = |(riemannZeta (w : ℂ) - 1).re|).trans_le
      ((Complex.abs_re_le_norm _).trans hbd)
  have hhalf : |(riemannZeta (w : ℂ)).re - 1| ≤ 1 / 2 :=
    (by simp : |(riemannZeta (w : ℂ)).re - 1| = |(riemannZeta (w : ℂ) - 1).re|).trans_le
      ((Complex.abs_re_le_norm _).trans
        (norm_riemannZeta_sub_one_le_half (by rw [Complex.ofReal_re]; exact hw)))
  set x : ℝ := (riemannZeta (w : ℂ)).re
  have hx_ge : 1 / 2 ≤ x := by linarith [(abs_le.mp hhalf).1]
  have hx_pos : 0 < x := by linarith
  rw [abs_of_pos hx_pos]
  have hlog_le : |Real.log x| ≤ 2 * |x - 1| := by
    rcases le_or_gt 1 x with hx1 | hx1
    · rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (sub_nonneg.mpr hx1)]
      linarith [Real.log_le_sub_one_of_pos hx_pos]
    · rw [abs_of_nonpos ((Real.log_nonpos_iff hx_pos.le).mpr hx1.le),
        abs_of_neg (sub_neg.mpr hx1), ← Real.log_inv]
      have h1 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      have h2 : x⁻¹ - 1 = (1 - x) / x := by field_simp
      have h3 : (1 - x) / x ≤ (1 - x) / (1 / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hx_ge
      linarith
  linarith

private lemma norm_logDeriv_riemannZeta_le {w : ℂ} (hw : 3 ≤ w.re) :
    ‖logDeriv riemannZeta w‖ ≤ 16 * (2 : ℝ) ^ (-w.re) := by
  let U : Set ℂ := ball w (3 / 2)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ riemannZeta z - 1) U := fun z hz ↦
    ((differentiableAt_riemannZeta
      (ne_one_of_one_lt_re (by linarith [re_gt_sub_of_mem_ball hz]))).sub
      (differentiableAt_const 1)).differentiableWithinAt
  have hsub : closedBall w 1 ⊆ U := fun z hz ↦ by
    have h1 : ‖z - w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    change z ∈ ball w (3 / 2); rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hcderiv := Complex.cderiv_eq_deriv (U := U) isOpen_ball hdiff zero_lt_one hsub
  have hderiv_eq : deriv (fun z : ℂ ↦ riemannZeta z - 1) w = deriv riemannZeta w :=
    (differentiableAt_riemannZeta (ne_one_of_one_lt_re (by linarith))).hasDerivAt.sub_const 1
      |>.deriv
  have hsphere : ∀ z ∈ sphere w 1, ‖riemannZeta z - 1‖ ≤ 8 * (2 : ℝ) ^ (-w.re) := fun z hz ↦ by
    have h1 : ‖z - w‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hre_diff : |z.re - w.re| ≤ 1 := (Complex.abs_re_le_norm (z - w)).trans_eq h1
    have hbd := norm_riemannZeta_sub_one_le (by linarith [(abs_le.mp hre_diff).1] : 2 ≤ z.re)
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [(abs_le.mp hre_diff).1] : -z.re ≤ -(w.re - 1))
    have hpow_eq : 4 * (2 : ℝ) ^ (-(w.re - 1)) = 8 * (2 : ℝ) ^ (-w.re) := by
      rw [show -(w.re - 1) = 1 + (-w.re) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
    calc ‖riemannZeta z - 1‖ ≤ 4 * (2 : ℝ) ^ (-z.re) := hbd
      _ ≤ 4 * (2 : ℝ) ^ (-(w.re - 1)) := by gcongr
      _ = 8 * (2 : ℝ) ^ (-w.re) := hpow_eq
  have hderiv_le : ‖deriv riemannZeta w‖ ≤ 8 * (2 : ℝ) ^ (-w.re) := by
    rw [← hderiv_eq, ← hcderiv]; simpa using Complex.norm_cderiv_le zero_lt_one hsphere
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖riemannZeta w‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖riemannZeta w‖ ≤ ‖1 - riemannZeta w‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_sub_rev] at htri; linarith [norm_riemannZeta_sub_one_le_half hw]
  rw [logDeriv_apply, norm_div]
  calc ‖deriv riemannZeta w‖ / ‖riemannZeta w‖
    _ ≤ (8 * (2 : ℝ) ^ (-w.re)) / (1 / 2) :=
        div_le_div₀ (by positivity) hderiv_le (by norm_num) hnorm_ge
    _ = 16 * (2 : ℝ) ^ (-w.re) := by ring

namespace PaperLib.Complex

open _root_.Complex

/-! ### Section 2: Logarithmic derivative continuation and analyticity -/

/-- The Möbius-inverted logarithmic derivative series of the prime zeta function on
$\mathrm{Re}(s) > 0$:
$$P'_{\mathrm{cont}}(s) = \sum_{n=1}^{\infty} \mu(n) \frac{\zeta'(n s)}{\zeta(n s)}.$$ -/
noncomputable def primeZetaContDeriv (s : ℂ) : ℂ :=
  ∑' n : ℕ+, (μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * s)

/-- Definitional unfolding lemma for `PaperLib.Complex.primeZetaContDeriv`. -/
theorem primeZetaContDeriv_def (s : ℂ) :
    primeZetaContDeriv s =
      ∑' n : ℕ+, (μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * s) := by
  rfl

private lemma logDeriv_riemannZeta_conj (z : ℂ) :
    logDeriv riemannZeta (conj z) = conj (logDeriv riemannZeta z) := by
  have hfun : conj ∘ riemannZeta ∘ conj = riemannZeta := by
    ext w; simp [riemannZeta_conj]
  have hderiv : deriv riemannZeta (conj z) = conj (deriv riemannZeta z) := by
    have h := congrArg (fun f : ℂ → ℂ ↦ f (conj z)) (deriv_conj_conj (f := riemannZeta))
    simp only [hfun, Function.comp_apply, _root_.Complex.conj_conj] at h
    exact h
  rw [logDeriv_apply, logDeriv_apply, hderiv, riemannZeta_conj, map_div₀]

/-- Schwarz reflection symmetry of `PaperLib.Complex.primeZetaContDeriv`:
$P'_{\mathrm{cont}}(\overline{s}) = \overline{P'_{\mathrm{cont}}(s)}$ for all $s \in \mathbb{C}$. -/
@[simp]
theorem primeZetaContDeriv_conj (s : ℂ) :
    primeZetaContDeriv (conj s) = conj (primeZetaContDeriv s) := by
  rw [primeZetaContDeriv_def, primeZetaContDeriv_def, conj_tsum]
  refine tsum_congr fun n ↦ ?_
  have hmul : (n : ℂ) * conj s = conj ((n : ℂ) * s) := by simp
  rw [hmul, logDeriv_riemannZeta_conj, map_mul, map_intCast]

private lemma norm_moebius_mul_logDeriv_riemannZeta_le {s : ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hs : σ ≤ s.re) (N : ℕ+) (hN : 3 ≤ (N : ℝ) * σ) (m : ℕ) :
    ‖(μ (pnatShift N m) : ℂ) * logDeriv riemannZeta ((pnatShift N m : ℂ) * s)‖ ≤
      16 * ((2 : ℝ) ^ (-σ)) ^ m := by
  have hmN_re : 3 ≤ ((pnatShift N m : ℂ) * s).re := by
    have hre : ((pnatShift N m : ℂ) * s).re = ((m + (N : ℕ) : ℕ) : ℝ) * s.re := by
      simp [pnatShift]
    rw [hre]
    have h1 : (N : ℝ) ≤ ((m + (N : ℕ) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N m
    calc (3 : ℝ) ≤ (N : ℝ) * σ := hN
      _ ≤ ((m + (N : ℕ) : ℕ) : ℝ) * s.re := mul_le_mul h1 hs hσ.le (Nat.cast_nonneg _)
  have hμ : ‖(μ (pnatShift N m) : ℂ)‖ ≤ 1 := by
    rw [_root_.Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m + N)
  have hld := norm_logDeriv_riemannZeta_le hmN_re
  have hpow : (2 : ℝ) ^ (-((pnatShift N m : ℂ) * s).re) ≤ ((2 : ℝ) ^ (-σ)) ^ m := by
    have hre : -((pnatShift N m : ℂ) * s).re = (-s.re) * ((m + (N : ℕ) : ℕ) : ℝ) := by
      simp [pnatShift, mul_comm]
    rw [hre, _root_.Real.rpow_mul zero_le_two, _root_.Real.rpow_natCast]
    have hbase := _root_.Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -s.re ≤ -σ)
    have hlt1 := (_root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hσ)).le
    calc ((2 : ℝ) ^ (-s.re)) ^ (m + (N : ℕ))
      _ ≤ ((2 : ℝ) ^ (-σ)) ^ (m + (N : ℕ)) :=
          pow_le_pow_left₀ (_root_.Real.rpow_nonneg zero_le_two _) hbase _
      _ ≤ ((2 : ℝ) ^ (-σ)) ^ m :=
          pow_le_pow_of_le_one (_root_.Real.rpow_nonneg zero_le_two _) hlt1 (Nat.le_add_right m N)
  rw [norm_mul]
  calc ‖(μ (pnatShift N m) : ℂ)‖ * ‖logDeriv riemannZeta ((pnatShift N m : ℂ) * s)‖
    _ ≤ 1 * (16 * (2 : ℝ) ^ (-((pnatShift N m : ℂ) * s).re)) :=
        mul_le_mul hμ hld (norm_nonneg _) zero_le_one
    _ ≤ 16 * ((2 : ℝ) ^ (-σ)) ^ m := by linarith

private lemma summable_tail_moebius_mul_logDeriv {s : ℂ} {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ s.re)
    (N : ℕ+) (hN : 3 ≤ (N : ℝ) * σ) :
    Summable fun m : ℕ ↦
      (μ (pnatShift N m) : ℂ) * logDeriv riemannZeta ((pnatShift N m : ℂ) * s) := by
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-σ) := _root_.Real.rpow_nonneg zero_le_two _
  have hr_lt : (2 : ℝ) ^ (-σ) < 1 :=
    _root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hσ)
  exact ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left 16).of_norm_bounded
    (norm_moebius_mul_logDeriv_riemannZeta_le hσ hs N hN)

/-- Every complex point with $\mathrm{Re}(s) > 1$ lies outside the polar locus
`PaperLib.Complex.primeZetaPolarSet`. -/
theorem notMem_primeZetaPolarSet_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    s ∉ primeZetaPolarSet := by
  rw [mem_primeZetaPolarSet_iff]
  rintro ⟨_, n, _, h⟩
  have hns : 1 < ((n : ℂ) * s).re := by
    have : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
    rw [this]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    nlinarith
  rcases h with h1 | h0
  · exact ne_one_of_one_lt_re hns h1
  · exact riemannZeta_ne_zero_of_one_lt_re hns h0

/-- Summability of `PaperLib.Complex.primeZetaContDeriv` everywhere on the right half-plane
$\mathrm{Re}(s) > 0$. -/
theorem summable_primeZetaContDeriv {s : ℂ} (hs : 0 < s.re) :
    Summable fun n : ℕ+ ↦ (μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * s) := by
  let N : ℕ+ := ⟨Nat.ceil (3 / s.re) + 1, Nat.succ_pos _⟩
  have hN3 : 3 ≤ (N : ℝ) * s.re := by
    have h1 : 3 / s.re ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    calc (3 : ℝ) = (3 / s.re) * s.re := by field_simp
      _ ≤ (N : ℝ) * s.re := by gcongr
  exact summable_pnat_of_tail N (summable_tail_moebius_mul_logDeriv hs le_rfl N hN3)

private lemma differentiableOn_tail_moebius_logDeriv {U : Set ℂ} (hUo : IsOpen U) {σ : ℝ}
    (hσ : 0 < σ) (hU : ∀ w ∈ U, σ ≤ w.re) (N : ℕ+) (hN : 3 ≤ (N : ℝ) * σ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' m : ℕ,
        (μ (pnatShift N m) : ℂ) * logDeriv riemannZeta ((pnatShift N m : ℂ) * w)) U := by
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-σ) := _root_.Real.rpow_nonneg zero_le_two _
  have hr_lt : (2 : ℝ) ^ (-σ) < 1 :=
    _root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hσ)
  refine _root_.Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left 16) (fun m w hw ↦ ?_) hUo
    (fun m w hw ↦ norm_moebius_mul_logDeriv_riemannZeta_le hσ (hU w hw) N hN m)
  have hw_re : 3 ≤ ((pnatShift N m : ℂ) * w).re := by
    have hre : ((pnatShift N m : ℂ) * w).re = ((m + (N : ℕ) : ℕ) : ℝ) * w.re := by
      simp [pnatShift]
    rw [hre]
    have h1 : (N : ℝ) ≤ ((m + (N : ℕ) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N m
    calc (3 : ℝ) ≤ (N : ℝ) * σ := hN
      _ ≤ ((m + (N : ℕ) : ℕ) : ℝ) * w.re := mul_le_mul h1 (hU w hw) hσ.le (Nat.cast_nonneg _)
  have han_ld := analyticAt_logDeriv_riemannZeta (ne_one_of_one_lt_re (by linarith))
    (riemannZeta_ne_zero_of_one_lt_re (by linarith))
  exact ((han_ld.differentiableAt.comp w (differentiableAt_id.const_mul _)).const_mul _
    |>.differentiableWithinAt)

/-- The complex prime zeta function $P(s) = \sum_p p^{-s}$ is complex analytic on the open
half-plane $\mathrm{Re}(s) > 1$. -/
theorem analyticOnNhd_primeZeta : AnalyticOnNhd ℂ primeZeta {s : ℂ | 1 < s.re} := by
  intro s₀ hs₀
  have hs₀_re : 1 < s₀.re := hs₀
  let σ : ℝ := (1 + s₀.re) / 2
  have hσ1 : 1 < σ := by dsimp [σ]; linarith
  have hσs₀ : σ < s₀.re := by dsimp [σ]; linarith
  let U : Set ℂ := {s : ℂ | σ < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const _root_.Complex.continuous_re
  have hdiff : DifferentiableOn ℂ primeZeta U := by
    rw [show primeZeta = fun w : ℂ ↦ ∑' p : Nat.Primes, (p : ℂ) ^ (-w) from funext primeZeta_def]
    refine _root_.Complex.differentiableOn_tsum_of_summable_norm
      (PaperLib.Real.summable_prime_rpow_neg_iff.mpr hσ1) (fun p w _ ↦ ?_) hUo (fun p w hw ↦ ?_)
    · exact (differentiableAt_id.neg.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr p.prop.ne_zero))).differentiableWithinAt
    · have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
      have hw_re : σ < w.re := hw
      rw [← _root_.Complex.ofReal_natCast, _root_.Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
        neg_re]
      exact _root_.Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  exact (hdiff.analyticOnNhd hUo) s₀ hσs₀

/-- The logarithmic derivative continuation `PaperLib.Complex.primeZetaContDeriv` is complex
analytic on the open regular domain $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\} \setminus
\mathcal{S}_{\mathrm{pol}}$. -/
theorem analyticOnNhd_primeZetaContDeriv :
    AnalyticOnNhd ℂ primeZetaContDeriv ({s : ℂ | 0 < s.re} \ primeZetaPolarSet) := by
  rintro s₀ ⟨hs₀, hpol⟩
  have hs₀_re : 0 < s₀.re := hs₀
  rw [mem_primeZetaPolarSet_iff] at hpol
  let σ : ℝ := s₀.re / 2
  have hσ : 0 < σ := half_pos hs₀_re
  have hU_re : ∀ w ∈ ball s₀ σ, σ ≤ w.re := fun w hw ↦ by
    have := re_gt_sub_of_mem_ball hw; dsimp [σ] at this ⊢; linarith
  let N : ℕ+ := ⟨Nat.ceil (3 / σ) + 1, Nat.succ_pos _⟩
  have hN3 : 3 ≤ (N : ℝ) * σ := by
    have h1 : 3 / σ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    calc (3 : ℝ) = (3 / σ) * σ := by field_simp
      _ ≤ (N : ℝ) * σ := by gcongr
  let tailFn : ℂ → ℂ := fun w ↦ ∑' m : ℕ,
    (μ (pnatShift N m) : ℂ) * logDeriv riemannZeta ((pnatShift N m : ℂ) * w)
  have htail_an : AnalyticAt ℂ tailFn s₀ :=
    ((differentiableOn_tail_moebius_logDeriv isOpen_ball hσ hU_re N hN3).analyticOnNhd
      isOpen_ball) s₀ (Metric.mem_ball_self hσ)
  have hpref_an : ∀ n ∈ pnatPrefix N,
      AnalyticAt ℂ (fun w : ℂ ↦ (μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * w)) s₀ := by
    intro n _
    by_cases hμ : μ n = 0
    · simp only [hμ, Int.cast_zero, zero_mul]; exact analyticAt_const
    · have han_ld := analyticAt_logDeriv_riemannZeta (fun h ↦ hpol ⟨hs₀_re, n, hμ, Or.inl h⟩)
        (fun h ↦ hpol ⟨hs₀_re, n, hμ, Or.inr h⟩)
      exact analyticAt_const.mul (han_ld.comp (analyticAt_const.mul analyticAt_id))
  have hsum_an : AnalyticAt ℂ
      (fun w : ℂ ↦ (∑ n ∈ pnatPrefix N, (μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * w)) +
        tailFn w) s₀ :=
    (Finset.analyticAt_fun_sum _ hpref_an).add htail_an
  refine hsum_an.congr ?_
  filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hσ)] with w hw
  rw [primeZetaContDeriv_def]
  exact (tsum_pnat_eq_sum_add_tsum_tail N
    (summable_tail_moebius_mul_logDeriv hσ (hU_re w hw) N hN3)).symm

private lemma deriv_primeZeta_eq_of_three_lt_re {s : ℂ} (hs : 3 < s.re) :
    deriv primeZeta s = primeZetaContDeriv s := by
  let U₃ : Set ℂ := {w : ℂ | 3 < w.re}
  have hU₃o : IsOpen U₃ := isOpen_lt continuous_const _root_.Complex.continuous_re
  let F : ℕ+ → ℂ → ℂ :=
    fun n w ↦ (μ n : ℂ) / (n : ℂ) * _root_.Complex.log (riemannZeta ((n : ℂ) * w))
  have hnw_re : ∀ (n : ℕ+) {w : ℂ}, 3 < w.re → 3 < ((n : ℂ) * w).re := by
    intro n w hw
    rw [show ((n : ℂ) * w).re = (n : ℝ) * w.re by simp]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    nlinarith
  have hF_diff : ∀ n : ℕ+, DifferentiableOn ℂ (F n) U₃ := fun n w hw ↦ by
    have hw_re := hnw_re n (show (3 : ℝ) < w.re from hw)
    have hζ_diff : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta ((n : ℂ) * z)) w :=
      (differentiableAt_riemannZeta (ne_one_of_one_lt_re (by linarith))).comp w
        (differentiableAt_id.const_mul _)
    exact ((hζ_diff.clog (riemannZeta_slitPlane_of_three_le_re hw_re.le)).const_mul _
      |>.differentiableWithinAt)
  have hF_le : ∀ (n : ℕ+) (w : ℂ), w ∈ U₃ →
      ‖F n w‖ ≤ 6 * ((2 : ℝ) ^ (-(3 : ℝ))) ^ (n : ℕ) := by
    intro n w hw
    have hw_re : (3 : ℝ) < w.re := hw
    have hμ : ‖(μ n : ℂ) / (n : ℂ)‖ ≤ 1 := by
      rw [norm_div, _root_.Complex.norm_intCast, _root_.Complex.norm_natCast]
      have h1 : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
      exact div_le_one_of_le₀ (h1.trans hn1) (Nat.cast_nonneg _)
    have hlog := norm_log_riemannZeta_le (hnw_re n hw_re).le
    have hpow : (2 : ℝ) ^ (-((n : ℂ) * w).re) ≤ ((2 : ℝ) ^ (-(3 : ℝ))) ^ (n : ℕ) := by
      rw [show -((n : ℂ) * w).re = (-w.re) * (n : ℝ) by simp [mul_comm],
        _root_.Real.rpow_mul zero_le_two, _root_.Real.rpow_natCast]
      exact pow_le_pow_left₀ (_root_.Real.rpow_nonneg zero_le_two _)
        (_root_.Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) _
    dsimp [F]
    rw [norm_mul]
    calc ‖(μ n : ℂ) / (n : ℂ)‖ * ‖_root_.Complex.log (riemannZeta ((n : ℂ) * w))‖
      _ ≤ 1 * (6 * (2 : ℝ) ^ (-((n : ℂ) * w).re)) :=
          mul_le_mul hμ hlog (norm_nonneg _) zero_le_one
      _ ≤ 6 * ((2 : ℝ) ^ (-(3 : ℝ))) ^ (n : ℕ) := by linarith
  have hu_sum : Summable fun n : ℕ+ ↦ 6 * ((2 : ℝ) ^ (-(3 : ℝ))) ^ (n : ℕ) :=
    ((summable_geometric_of_lt_one (_root_.Real.rpow_nonneg zero_le_two _)
      (_root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))).comp_injective
        PNat.coe_injective).mul_left 6
  have hsum_deriv := _root_.Complex.hasSum_deriv_of_summable_norm hu_sum hF_diff hU₃o hF_le hs
  have hderiv_F : ∀ n : ℕ+, deriv (F n) s = (μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * s) := by
    intro n
    have hs_re := hnw_re n hs
    have hζ_has : HasDerivAt (fun w : ℂ ↦ riemannZeta ((n : ℂ) * w))
        (deriv riemannZeta ((n : ℂ) * s) * (n : ℂ)) s :=
      (differentiableAt_riemannZeta (ne_one_of_one_lt_re (by linarith))).hasDerivAt.comp s
        (by simpa using (hasDerivAt_id s).const_mul (n : ℂ))
    have hF_has := (hζ_has.clog (riemannZeta_slitPlane_of_three_le_re hs_re.le)).const_mul
      ((μ n : ℂ) / (n : ℂ))
    rw [hF_has.deriv, logDeriv_apply]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    field_simp [hn0]
  rw [(funext primeZetaCont_def).symm] at hsum_deriv
  have hderiv_cont : deriv primeZetaCont s = primeZetaContDeriv s := by
    rw [← hsum_deriv.tsum_eq, primeZetaContDeriv_def]
    exact tsum_congr hderiv_F
  have hagree : primeZeta =ᶠ[𝓝 s] primeZetaCont := by
    filter_upwards [hU₃o.mem_nhds hs] with w hw
    exact primeZeta_eq_tsum_moebius_log_riemannZeta (by linarith [show (3 : ℝ) < w.re from hw])
  rw [hagree.deriv_eq, hderiv_cont]

/-- On the half-plane $\mathrm{Re}(s) > 1$, the derivative of the prime zeta function agrees with
`PaperLib.Complex.primeZetaContDeriv`: $P'(s) = P'_{\mathrm{cont}}(s)$. -/
theorem deriv_primeZeta_eq_primeZetaContDeriv {s : ℂ} (hs : 1 < s.re) :
    deriv primeZeta s = primeZetaContDeriv s := by
  let W : Set ℂ := {w : ℂ | 1 < w.re}
  have hWp : IsPreconnected W := (convex_halfSpace_re_gt 1).isPreconnected
  have han1 : AnalyticOnNhd ℂ (deriv primeZeta) W := fun w hw ↦ (analyticOnNhd_primeZeta w hw).deriv
  have han2 : AnalyticOnNhd ℂ primeZetaContDeriv W :=
    analyticOnNhd_primeZetaContDeriv.mono fun w hw ↦ by
      have hw_re : 1 < w.re := hw
      exact ⟨zero_lt_one.trans hw_re, notMem_primeZetaPolarSet_of_one_lt_re hw_re⟩
  have hev : deriv primeZeta =ᶠ[𝓝 (4 : ℂ)] primeZetaContDeriv := by
    have hU₃o : IsOpen {w : ℂ | (3 : ℝ) < w.re} :=
      isOpen_lt continuous_const _root_.Complex.continuous_re
    filter_upwards [hU₃o.mem_nhds (by norm_num : (3 : ℝ) < (4 : ℂ).re)] with w hw
    exact deriv_primeZeta_eq_of_three_lt_re hw
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hWp (by simp [W]) hev hs

/-! ### Section 3: Discreteness and topological preservation of the polar locus -/

private lemma isClosed_and_isDiscrete_polarFactor (n : ℕ+) :
    IsClosed {s : ℂ | (n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0} ∧
      IsDiscrete {s : ℂ | (n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0} := by
  let S₀ : Set ℂ := {1} ∪ riemannZetaZeros
  have hS₀_closed : IsClosed S₀ := isClosed_singleton.union isClosed_riemannZetaZeros
  have hS₀_disc : IsDiscrete S₀ :=
    Set.Subsingleton.isDiscrete subsingleton_singleton |>.union
      isDiscrete_riemannZetaZeros isClosed_singleton isClosed_riemannZetaZeros
  have hpre : {s : ℂ | (n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0} =
      (fun s : ℂ ↦ (n : ℂ) * s) ⁻¹' S₀ := by ext s; simp [S₀, mem_riemannZetaZeros]
  rw [hpre]
  have hcont : Continuous (fun s : ℂ ↦ (n : ℂ) * s) := continuous_const.mul continuous_id
  have hinj : Function.Injective (fun s : ℂ ↦ (n : ℂ) * s) :=
    mul_right_injective₀ (Nat.cast_ne_zero.mpr n.ne_zero)
  exact ⟨hS₀_closed.preimage hcont, hS₀_disc.preimage hcont.continuousOn hinj⟩

private lemma finite_polar_factors_in_ball {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    ∃ N : ℕ+,
      ball z₀ (z₀.re / 2) ∩ primeZetaPolarSet =
        ball z₀ (z₀.re / 2) ∩
          ⋃ n ∈ (pnatPrefix N).filter (fun n : ℕ+ ↦ μ n ≠ 0),
            {s : ℂ | (n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0} := by
  let N : ℕ+ := ⟨Nat.floor (2 / z₀.re) + 1, Nat.succ_pos _⟩
  have hN_gt : 1 < (N : ℝ) * (z₀.re / 2) := by
    have hlt : 2 / z₀.re < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
    calc (1 : ℝ) = (2 / z₀.re) * (z₀.re / 2) := by field_simp
      _ < (N : ℝ) * (z₀.re / 2) := by gcongr
  refine ⟨N, ?_⟩
  ext s
  simp only [mem_inter_iff, mem_primeZetaPolarSet_iff, mem_iUnion, Finset.mem_filter,
    mem_pnatPrefix_iff, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsB, _, n, hμ, hn⟩
    refine ⟨hsB, n, ⟨?_, hμ⟩, hn⟩
    by_contra hge
    push Not at hge
    have hs_gt : z₀.re / 2 < s.re := by linarith [re_gt_sub_of_mem_ball hsB]
    have hns : 1 < ((n : ℂ) * s).re := by
      rw [show ((n : ℂ) * s).re = (n : ℝ) * s.re by simp]
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      calc (1 : ℝ) < (N : ℝ) * (z₀.re / 2) := hN_gt
        _ ≤ (n : ℝ) * s.re := by gcongr
    rcases hn with h1 | h0
    · exact ne_one_of_one_lt_re hns h1
    · exact riemannZeta_ne_zero_of_one_lt_re hns h0
  · rintro ⟨hsB, n, ⟨_, hμ⟩, hn⟩
    exact ⟨hsB, by linarith [re_gt_sub_of_mem_ball hsB], n, hμ, hn⟩

/-- The regular locus $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\} \setminus
\mathcal{S}_{\mathrm{pol}}$ is open in $\mathbb{C}$ (equivalently,
`PaperLib.Complex.primeZetaPolarSet` is relatively closed in $\{s : \mathrm{Re}(s) > 0\}$). -/
theorem isOpen_re_pos_sdiff_primeZetaPolarSet :
    IsOpen ({s : ℂ | 0 < s.re} \ primeZetaPolarSet) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z₀ ⟨hz₀, hpol⟩
  have hz₀_re : 0 < z₀.re := hz₀
  obtain ⟨N, hball⟩ := finite_polar_factors_in_ball hz₀_re
  let F : Set ℂ :=
    ⋃ n ∈ (pnatPrefix N).filter (fun n : ℕ+ ↦ μ n ≠ 0),
      {s : ℂ | (n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0}
  have hF_closed : IsClosed F :=
    isClosed_biUnion_finset fun n _ ↦ (isClosed_and_isDiscrete_polarFactor n).1
  refine ⟨ball z₀ (z₀.re / 2) \ F, ?_, isOpen_ball.sdiff hF_closed, ?_⟩
  · rintro s ⟨hsB, hsF⟩
    refine ⟨show 0 < s.re from by linarith [re_gt_sub_of_mem_ball hsB, hz₀_re], fun hsp ↦ hsF ?_⟩
    exact (hball ▸ (show s ∈ ball z₀ (z₀.re / 2) ∩ primeZetaPolarSet from ⟨hsB, hsp⟩)).2
  · refine ⟨Metric.mem_ball_self (half_pos hz₀_re), fun hzF ↦ hpol ?_⟩
    exact (hball.symm ▸ (show z₀ ∈ ball z₀ (z₀.re / 2) ∩ F from
      ⟨Metric.mem_ball_self (half_pos hz₀_re), hzF⟩)).2

/-- The polar locus `PaperLib.Complex.primeZetaPolarSet` is a discrete subset of $\mathbb{C}$. -/
theorem isDiscrete_primeZetaPolarSet : IsDiscrete primeZetaPolarSet := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := (mem_primeZetaPolarSet_iff.mp hz₀).1
  obtain ⟨N, hball⟩ := finite_polar_factors_in_ball hz₀_re
  let F : Set ℂ :=
    ⋃ n ∈ (pnatPrefix N).filter (fun n : ℕ+ ↦ μ n ≠ 0),
      {s : ℂ | (n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0}
  have hF_disc : IsDiscrete F :=
    IsDiscrete.biUnion_finset (fun n _ ↦ (isClosed_and_isDiscrete_polarFactor n).2)
      fun n _ ↦ (isClosed_and_isDiscrete_polarFactor n).1
  have hz₀F : z₀ ∈ F := (hball ▸ (show z₀ ∈ ball z₀ (z₀.re / 2) ∩ primeZetaPolarSet from
    ⟨Metric.mem_ball_self (half_pos hz₀_re), hz₀⟩)).2
  obtain ⟨u, huo, huz⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hF_disc z₀ hz₀F
  refine ⟨u ∩ ball z₀ (z₀.re / 2), huo.inter isOpen_ball, ?_⟩
  ext s
  constructor
  · rintro ⟨⟨hsu, hsB⟩, hsp⟩
    have hsF : s ∈ F := (hball ▸ (show s ∈ ball z₀ (z₀.re / 2) ∩ primeZetaPolarSet from
      ⟨hsB, hsp⟩)).2
    have hmem : s ∈ u ∩ F := ⟨hsu, hsF⟩
    rwa [huz] at hmem
  · intro hs
    rw [mem_singleton_iff.mp hs]
    have hmem : z₀ ∈ u ∩ F := huz.symm ▸ mem_singleton z₀
    exact ⟨⟨hmem.1, Metric.mem_ball_self (half_pos hz₀_re)⟩, hz₀⟩

/-- Deleting `PaperLib.Complex.primeZetaPolarSet` from any preconnected open subset
$V \subseteq \{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$ leaves a preconnected set. -/
theorem isPreconnected_sdiff_primeZetaPolarSet {V : Set ℂ} (hVo : IsOpen V)
    (hVc : IsPreconnected V) (hVre : V ⊆ {s : ℂ | 0 < s.re}) :
    IsPreconnected (V \ primeZetaPolarSet) := by
  let V' : TopologicalSpace.Opens ℂ := ⟨V, hVo⟩
  let : PreconnectedSpace V' := isPreconnected_iff_preconnectedSpace.mp hVc
  have hrank : 1 < Module.rank ℝ ℂ := by rw [_root_.Complex.rank_real_complex]; norm_num
  have hclosed : IsClosed ((Subtype.val : V' → ℂ) ⁻¹' primeZetaPolarSet) := by
    have heq : (Subtype.val : V' → ℂ) ⁻¹' primeZetaPolarSet =
        ((Subtype.val : V' → ℂ) ⁻¹' ({s : ℂ | 0 < s.re} \ primeZetaPolarSet))ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun h _ ↦ h, fun h ↦ h (hVre x.2)⟩
    rw [heq, isClosed_compl_iff]
    exact isOpen_re_pos_sdiff_primeZetaPolarSet.preimage continuous_subtype_val
  have hdisc : IsDiscrete ((Subtype.val : V' → ℂ) ⁻¹' primeZetaPolarSet) :=
    isDiscrete_primeZetaPolarSet.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  have hc := TauCeti.isPreconnected_compl_of_isDiscrete_of_one_lt_rank (E := ℂ) (X := V')
    hrank hclosed hdisc
  have himage : Subtype.val '' ((Subtype.val : V' → ℂ) ⁻¹' primeZetaPolarSet)ᶜ =
      V \ primeZetaPolarSet := by rw [image_compl_preimage, Subtype.range_val]; rfl
  rw [← himage]
  exact hc.image _ continuous_subtype_val.continuousOn

end PaperLib.Complex

namespace PaperLib.Real

/-! ### Section 4: Real-axis singularities at reciprocal squarefree integers -/

private lemma riemannZeta_ofReal_re_ne_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    (riemannZeta (x : ℂ)).re ≠ 0 := by
  rcases lt_or_gt_of_ne hx1 with _ | hgt
  · have hxC : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
    have hη := dirichletEta_ofReal_re_pos hx0
    have h2 : (2 : ℂ) ^ (1 - (x : ℂ)) = ((2 : ℝ) ^ (1 - x) : ℝ) := by
      rw [_root_.Complex.ofReal_cpow zero_le_two, _root_.Complex.ofReal_ofNat,
        _root_.Complex.ofReal_sub,
        _root_.Complex.ofReal_one]
    have hmul : (dirichletEta (x : ℂ)).re =
        (1 - (2 : ℝ) ^ (1 - x)) * (riemannZeta (x : ℂ)).re := by
      rw [dirichletEta_eq_of_ne_one hxC, h2,
        show (1 : ℂ) - (((2 : ℝ) ^ (1 - x) : ℝ) : ℂ) = ((1 - (2 : ℝ) ^ (1 - x) : ℝ) : ℂ) by
          push_cast; rfl,
        _root_.Complex.re_ofReal_mul]
    rw [hmul] at hη
    exact right_ne_zero_of_mul hη.ne'
  · exact (riemannZeta_re_pos_of_one_lt hgt).ne'

private lemma tendsto_log_riemannZeta_ofReal_re_nhdsGT_one :
    Tendsto (fun w : ℝ ↦ _root_.Real.log |(riemannZeta (w : ℂ)).re|) (𝓝[>] 1) atTop := by
  have h1 : Tendsto (fun w : ℝ ↦ riemannZeta (w : ℂ) - 1 / ((w : ℂ) - 1)) (𝓝[>] 1)
      (𝓝 (_root_.Real.eulerMascheroniConstant : ℂ)) := by
    refine tendsto_riemannZeta_sub_one_div.comp
      (tendsto_nhdsWithin_iff.mpr ⟨_root_.Complex.continuous_ofReal.continuousWithinAt, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact _root_.Complex.ofReal_injective.ne (ne_of_gt hw)
  have h2 : Tendsto (fun w : ℝ ↦ (riemannZeta (w : ℂ)).re - 1 / (w - 1)) (𝓝[>] 1)
      (𝓝 _root_.Real.eulerMascheroniConstant) := by
    have hre := _root_.Complex.continuous_re.continuousAt.tendsto.comp h1
    simp only [Function.comp_def, _root_.Complex.sub_re, _root_.Complex.ofReal_re] at hre
    refine hre.congr fun w ↦ ?_
    congr 2
    rw [← _root_.Complex.ofReal_one, ← _root_.Complex.ofReal_sub, ← _root_.Complex.ofReal_div,
      _root_.Complex.ofReal_re]
  have hinv : Tendsto (fun w : ℝ ↦ 1 / (w - 1)) (𝓝[>] 1) atTop := by
    have hc : ContinuousAt (fun w : ℝ ↦ w - 1) 1 := continuousAt_id.sub continuousAt_const
    have hsub : Tendsto (fun w : ℝ ↦ w - 1) (𝓝[>] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with w hw; exact sub_pos.mpr hw⟩
    simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsub
  have hzeta : Tendsto (fun w : ℝ ↦ (riemannZeta (w : ℂ)).re) (𝓝[>] 1) atTop :=
    (hinv.atTop_add h2).congr fun w ↦ by ring
  refine (_root_.Real.tendsto_log_atTop.comp hzeta).congr' ?_
  filter_upwards [hzeta.eventually (eventually_gt_atTop 0)] with w hw
  simp only [Function.comp_def, abs_of_pos hw]

private lemma tendsto_pnat_mul_nhdsGT_inv (k : ℕ+) :
    Tendsto (fun s : ℝ ↦ (k : ℝ) * s) (𝓝[>] ((k : ℝ)⁻¹)) (𝓝[>] 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun s : ℝ ↦ (k : ℝ) * s) ((k : ℝ)⁻¹) :=
      continuousAt_const.mul continuousAt_id
    have hc' : Tendsto (fun s : ℝ ↦ (k : ℝ) * s) (𝓝 ((k : ℝ)⁻¹)) (𝓝 1) := by
      simpa [mul_inv_cancel₀ hk_pos.ne'] using hc.tendsto
    exact hc'.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [mul_inv_cancel₀ hk_pos.ne'] using mul_lt_mul_of_pos_left hs hk_pos

private lemma tendsto_primeZetaCont_atTop_of_abs_bound {k : ℕ+} :
    ∃ M : ℝ, ∀ᶠ s : ℝ in 𝓝[>] ((k : ℝ)⁻¹),
      |PaperLib.Real.primeZetaCont s -
        (μ k : ℝ) / (k : ℝ) * _root_.Real.log (|(riemannZeta ((k : ℝ) * s : ℂ)).re|)| ≤ M := by
  let N : ℕ+ := ⟨6 * (k : ℕ) + 1, Nat.succ_pos _⟩
  have hkN : k ∈ pnatPrefix N := mem_pnatPrefix_iff.mpr (by dsimp [N]; omega)
  let σ : ℝ := (2 * (k : ℝ))⁻¹
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt : σ < (k : ℝ)⁻¹ := by
    dsimp [σ]; rw [inv_lt_inv₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos; linarith
  let r : ℝ := (2 : ℝ) ^ (-σ)
  have hr_nn : 0 ≤ r := _root_.Real.rpow_nonneg zero_le_two _
  have hr_lt : r < 1 := _root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hσ_pos)
  let term : ℕ+ → ℝ → ℝ :=
    fun n s ↦ (μ n : ℝ) / (n : ℝ) * _root_.Real.log |(riemannZeta ((n : ℝ) * s : ℂ)).re|
  have htail_bd : ∀ s : ℝ, σ < s →
      (Summable fun m : ℕ ↦ term (pnatShift N m) s) ∧
      |∑' m : ℕ, term (pnatShift N m) s| ≤ 8 / (1 - r) := by
    intro s hs
    have hterm_le : ∀ m : ℕ, |term (pnatShift N m) s| ≤ 8 * r ^ m := fun m ↦ by
      have hmNs3 : 3 ≤ ((pnatShift N m : ℝ) * s) := by
        have h1 : (6 * (k : ℝ)) ≤ (pnatShift N m : ℝ) := by
          exact_mod_cast (by dsimp [pnatShift, N]; omega : 6 * (k : ℕ) ≤ m + (N : ℕ))
        calc (3 : ℝ) = (6 * (k : ℝ)) * σ := by dsimp [σ]; field_simp; norm_num
          _ ≤ (pnatShift N m : ℝ) * s := by gcongr
      have hlog := abs_log_riemannZeta_re_le hmNs3
      rw [_root_.Complex.ofReal_mul] at hlog
      have hμ : |(μ (pnatShift N m) : ℝ) / (pnatShift N m : ℝ)| ≤ 1 := by
        rw [abs_div]
        have h1 : |(μ (pnatShift N m) : ℝ)| ≤ 1 :=
          by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (pnatShift N m : ℕ))
        have h2 : (1 : ℝ) ≤ |(pnatShift N m : ℝ)| := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (pnatShift N m).pos
        exact div_le_one_of_le₀ (h1.trans h2) (abs_nonneg _)
      have hpow : (2 : ℝ) ^ (-((pnatShift N m : ℝ) * s)) ≤ r ^ m := by
        rw [show -((pnatShift N m : ℝ) * s) = (-s) * ((m + (N : ℕ) : ℕ) : ℝ) by
          simp [pnatShift, mul_comm], _root_.Real.rpow_mul zero_le_two, _root_.Real.rpow_natCast]
        have hbase := _root_.Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -s ≤ -σ)
        calc ((2 : ℝ) ^ (-s)) ^ (m + (N : ℕ))
          _ ≤ r ^ (m + (N : ℕ)) := pow_le_pow_left₀ (_root_.Real.rpow_nonneg zero_le_two _) hbase _
          _ ≤ r ^ m := pow_le_pow_of_le_one hr_nn hr_lt.le (Nat.le_add_right m N)
      dsimp [term]; rw [abs_mul]
      calc |(μ (pnatShift N m) : ℝ) / (pnatShift N m : ℝ)| *
            |_root_.Real.log (|(riemannZeta ((pnatShift N m : ℝ) * (s : ℂ))).re|)|
        _ ≤ 1 * (8 * (2 : ℝ) ^ (-((pnatShift N m : ℝ) * s))) :=
            mul_le_mul hμ hlog (abs_nonneg _) zero_le_one
        _ ≤ 8 * r ^ m := by linarith
    have hgeom : Summable fun m : ℕ ↦ 8 * r ^ m :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left 8
    have hsum : Summable fun m : ℕ ↦ term (pnatShift N m) s :=
      hgeom.of_norm_bounded fun m ↦ by simpa [_root_.Real.norm_eq_abs] using hterm_le m
    refine ⟨hsum, ?_⟩
    calc |∑' m : ℕ, term (pnatShift N m) s|
      _ ≤ ∑' m : ℕ, |term (pnatShift N m) s| := by
          simpa only [_root_.Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' m : ℕ, 8 * r ^ m := hsum.abs.tsum_le_tsum hterm_le hgeom
      _ = 8 / (1 - r) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]
  let prefFn : ℝ → ℝ := fun s ↦ ∑ n ∈ (pnatPrefix N).erase k, term n s
  have hpref_cont : ContinuousAt prefFn ((k : ℝ)⁻¹) := by
    refine tendsto_finsetSum _ fun n hn ↦ ?_
    have hnk_real : (n : ℝ) * (k : ℝ)⁻¹ ≠ 1 := fun h ↦
      (Finset.mem_erase.mp hn).1 (PNat.eq (Nat.cast_injective (eq_of_mul_inv_eq_one h)))
    have hmul_eq : (((n : ℝ) : ℂ) * (((k : ℝ)⁻¹ : ℝ) : ℂ)) =
        (((n : ℝ) * (k : ℝ)⁻¹ : ℝ) : ℂ) := (_root_.Complex.ofReal_mul _ _).symm
    have hnkC : (((n : ℝ) : ℂ) * (((k : ℝ)⁻¹ : ℝ) : ℂ)) ≠ 1 := by
      rw [hmul_eq]; exact _root_.Complex.ofReal_injective.ne hnk_real
    have hmul : ContinuousAt (fun s : ℝ ↦ (((n : ℝ) : ℂ) * (s : ℂ))) ((k : ℝ)⁻¹) :=
      continuousAt_const.mul _root_.Complex.continuous_ofReal.continuousAt
    have hζC : ContinuousAt (fun s : ℝ ↦ riemannZeta (((n : ℝ) : ℂ) * (s : ℂ))) ((k : ℝ)⁻¹) :=
      ContinuousAt.comp (f := fun s : ℝ ↦ (((n : ℝ) : ℂ) * (s : ℂ)))
        (differentiableAt_riemannZeta hnkC).continuousAt hmul
    have hζ_cont : ContinuousAt (fun s : ℝ ↦ (riemannZeta (((n : ℝ) : ℂ) * (s : ℂ))).re)
        ((k : ℝ)⁻¹) :=
      ContinuousAt.comp (f := fun s : ℝ ↦ riemannZeta (((n : ℝ) : ℂ) * (s : ℂ)))
        _root_.Complex.continuous_re.continuousAt hζC
    have hnz : (riemannZeta (((n : ℝ) : ℂ) * (((k : ℝ)⁻¹ : ℝ) : ℂ))).re ≠ 0 := by
      rw [hmul_eq]; exact riemannZeta_ofReal_re_ne_zero (by positivity) hnk_real
    have hlog_cont : ContinuousAt
        (fun s : ℝ ↦ _root_.Real.log |(riemannZeta (((n : ℝ) : ℂ) * (s : ℂ))).re|) ((k : ℝ)⁻¹) :=
      (_root_.Real.continuousAt_log (abs_ne_zero.mpr hnz)).comp
        (f := fun s : ℝ ↦ |(riemannZeta (((n : ℝ) : ℂ) * (s : ℂ))).re|) hζ_cont.abs
    exact continuousAt_const.mul hlog_cont
  refine ⟨|prefFn ((k : ℝ)⁻¹)| + 1 + 8 / (1 - r), ?_⟩
  have hIoi : Ioi σ ∈ 𝓝[>] ((k : ℝ)⁻¹) := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hσ_lt)
  have hpref_ev : ∀ᶠ s : ℝ in 𝓝[>] ((k : ℝ)⁻¹), |prefFn s| ≤ |prefFn ((k : ℝ)⁻¹)| + 1 := by
    have hball : Metric.ball (prefFn ((k : ℝ)⁻¹)) 1 ∈ 𝓝 (prefFn ((k : ℝ)⁻¹)) :=
      Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [nhdsWithin_le_nhds (hpref_cont.preimage_mem_nhds hball)] with s hs
    rw [Set.mem_preimage, Metric.mem_ball, _root_.Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub (prefFn s) (prefFn ((k : ℝ)⁻¹))]
  filter_upwards [hIoi, hpref_ev] with s hsσ hspref
  obtain ⟨htail_sum, htail_le⟩ := htail_bd s hsσ
  have hsplit := tsum_pnat_eq_sum_add_tsum_tail (f := fun n ↦ term n s) N htail_sum
  have heq : PaperLib.Real.primeZetaCont s - term k s =
      prefFn s + ∑' m : ℕ, term (pnatShift N m) s := by
    rw [PaperLib.Real.primeZetaCont_def]
    change (∑' n : ℕ+, term n s) - term k s = _
    rw [hsplit, ← Finset.add_sum_erase _ _ hkN]; dsimp [prefFn]; ring
  rw [show (μ k : ℝ) / (k : ℝ) * _root_.Real.log |(riemannZeta ((k : ℝ) * s : ℂ)).re| =
    term k s from rfl,
    heq]
  exact (abs_add_le _ _).trans (add_le_add hspref htail_le)

/-- At $s = 1 / k$ for any positive integer $k$ with $\mu(k) = 1$, `PaperLib.Real.primeZetaCont s`
diverges to $+\infty$ as $s \to (1/k)^+$. -/
theorem tendsto_primeZetaCont_atTop_of_moebius_eq_one {k : ℕ+} (hk : μ k = 1) :
    Tendsto PaperLib.Real.primeZetaCont (𝓝[>] ((k : ℝ)⁻¹)) atTop := by
  obtain ⟨M, hM⟩ := tendsto_primeZetaCont_atTop_of_abs_bound (k := k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hmain : Tendsto (fun s : ℝ ↦
      (μ k : ℝ) / (k : ℝ) * _root_.Real.log |(riemannZeta ((k : ℝ) * s : ℂ)).re|)
      (𝓝[>] ((k : ℝ)⁻¹)) atTop := by
    have hlog := tendsto_log_riemannZeta_ofReal_re_nhdsGT_one.comp (tendsto_pnat_mul_nhdsGT_inv k)
    simpa [hk, Function.comp_def] using hlog.const_mul_atTop (inv_pos.mpr hk_pos)
  rw [Filter.tendsto_atTop] at hmain ⊢
  intro b
  filter_upwards [hM, hmain (b + M)] with s hsM hsb
  linarith [(abs_le.mp hsM).1]

/-- At $s = 1 / k$ for any positive integer $k$ with $\mu(k) = -1$, `PaperLib.Real.primeZetaCont s`
diverges to $-\infty$ as $s \to (1/k)^+$. -/
theorem tendsto_primeZetaCont_atBot_of_moebius_eq_neg_one {k : ℕ+} (hk : μ k = -1) :
    Tendsto PaperLib.Real.primeZetaCont (𝓝[>] ((k : ℝ)⁻¹)) atBot := by
  obtain ⟨M, hM⟩ := tendsto_primeZetaCont_atTop_of_abs_bound (k := k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hmain : Tendsto (fun s : ℝ ↦
      -(1 / (k : ℝ) * _root_.Real.log |(riemannZeta ((k : ℝ) * s : ℂ)).re|))
      (𝓝[>] ((k : ℝ)⁻¹)) atBot := by
    have hlog := (tendsto_log_riemannZeta_ofReal_re_nhdsGT_one.comp
      (tendsto_pnat_mul_nhdsGT_inv k)).const_mul_atTop (inv_pos.mpr hk_pos)
    simpa [one_div, Function.comp_def] using Filter.tendsto_neg_atTop_atBot.comp hlog
  rw [Filter.tendsto_atBot] at hmain ⊢
  intro b
  filter_upwards [hM, hmain (b - M)] with s hsM hsb
  have hle := (abs_le.mp hsM).2
  have hterm : (μ k : ℝ) / (k : ℝ) * _root_.Real.log |(riemannZeta ((k : ℝ) * s : ℂ)).re| =
      -(1 / (k : ℝ) * _root_.Real.log |(riemannZeta ((k : ℝ) * s : ℂ)).re|) := by
    rw [hk]; push_cast; ring
  rw [hterm] at hle; linarith

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### Section 5: Dense poles along $\mathrm{Re}(s) = 0$ and the natural boundary -/

private lemma exists_real_threshold_log (a b c d ε : ℝ) (hb : 0 < b) (hc : 1 ≤ c)
    (hε : 0 < ε) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ x : ℝ, Q ≤ x → a * _root_.Real.log (b * x + c) + d < ε * x := by
  let K : ℝ := max a 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right a 1)
  let α : ℝ := ε / (2 * K * b)
  have hα : 0 < α := by positivity
  let L : ℝ := d + K * (α * c - 1 - _root_.Real.log α) + 1
  let Q : ℝ := max 1 ((2 / ε) * L)
  refine ⟨Q, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxL : (2 / ε) * L ≤ x := le_trans (le_max_right _ _) hx
  have hy1 : 1 ≤ b * x + c := by nlinarith
  have hy_pos : 0 < b * x + c := lt_of_lt_of_le zero_lt_one hy1
  have hlog_le : _root_.Real.log (b * x + c) ≤ α * (b * x + c) - 1 - _root_.Real.log α := by
    have hmul := _root_.Real.log_mul hα.ne' hy_pos.ne'
    have hsub1 := _root_.Real.log_le_sub_one_of_pos (mul_pos hα hy_pos)
    linarith
  have hK_mul : a * _root_.Real.log (b * x + c) ≤ K * (α * (b * x + c) - 1 - _root_.Real.log α) :=
    calc a * _root_.Real.log (b * x + c) ≤ K * _root_.Real.log (b * x + c) :=
          mul_le_mul_of_nonneg_right (le_max_left a 1) (_root_.Real.log_nonneg hy1)
      _ ≤ K * (α * (b * x + c) - 1 - _root_.Real.log α) :=
          mul_le_mul_of_nonneg_left hlog_le hK.le
  have hKαb : K * α * b = ε / 2 := by dsimp [α]; field_simp [hK.ne', hb.ne']
  have hL_lt : L - 1 < (ε / 2) * x := by
    have h1 : L ≤ (ε / 2) * x := by
      calc L = (ε / 2) * ((2 / ε) * L) := by field_simp [hε.ne']
        _ ≤ (ε / 2) * x := by gcongr
    linarith
  calc a * _root_.Real.log (b * x + c) + d
    _ ≤ K * (α * (b * x + c) - 1 - _root_.Real.log α) + d := by linarith
    _ = (K * α * b) * x + (L - 1) := by dsimp [L]; ring
    _ = (ε / 2) * x + (L - 1) := by rw [hKαb]
    _ < (ε / 2) * x + (ε / 2) * x := by linarith
    _ = ε * x := by ring

private lemma exists_zetaZeroIdx_im_mem_Ico {A B : ℝ}
    (hcnt : zetaZeroCount A < zetaZeroCount B) :
    ∃ i : ZetaZeroIdx, A ≤ (zetaZeroVal i).im ∧ (zetaZeroVal i).im < B := by
  rw [zetaZeroCount_eq_card, zetaZeroCount_eq_card] at hcnt
  have hnot : ¬ (finite_zetaZeroIdx_im_mem_Ioo 0 B).toFinset ⊆
      (finite_zetaZeroIdx_im_mem_Ioo 0 A).toFinset :=
    fun hsub ↦ absurd (Finset.card_le_card hsub) (not_le.mpr hcnt)
  obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.mp hnot
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo] at hiB hiA
  exact ⟨i, by by_contra hlt; exact hiA ⟨hiB.1, lt_of_not_ge hlt⟩, hiB.2⟩

private lemma tendsto_mul_logDeriv_riemannZeta_of_ne_one {w₀ : ℂ} (hw₀ : w₀ ≠ 1) :
    Tendsto (fun w : ℂ ↦ (w - w₀) * logDeriv riemannZeta w) (𝓝[≠] w₀)
      (𝓝 (RiemannZeta.zetaZeroOrder w₀ : ℂ)) := by
  have hm : MeromorphicAt riemannZeta w₀ := (analyticOn_riemannZeta w₀ hw₀).meromorphicAt
  have hord : meromorphicOrderAt riemannZeta w₀ =
      ((RiemannZeta.zetaZeroOrder w₀ : ℤ) : WithTop ℤ) := by
    have hev : riemannZeta =ᶠ[𝓝 w₀] (fun w : ℂ ↦ (w - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [isOpen_ne.mem_nhds hw₀] with w hw
      exact riemannZeta_eq_inv_sub_mul hw
    have han_inv : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1)⁻¹) w₀ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hw₀)
    have hnz_inv : (w₀ - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hw₀)
    rw [meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds),
      meromorphicOrderAt_mul_of_ne_zero han_inv hnz_inv,
      RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hm hord
  have hld_g : ContinuousAt (logDeriv g) w₀ := by
    have han : AnalyticAt ℂ (deriv g / g) w₀ := hg_an.deriv.div hg_an hg_ne
    exact han.continuousAt
  have hlim : Tendsto (fun w : ℂ ↦
      ((RiemannZeta.zetaZeroOrder w₀ : ℤ) : ℂ) + (w - w₀) * logDeriv g w)
      (𝓝[≠] w₀) (𝓝 (RiemannZeta.zetaZeroOrder w₀ : ℂ)) := by
    simpa using tendsto_const_nhds.add (tendsto_sub_mul_nhdsNE_zero hld_g)
  refine hlim.congr' ?_
  filter_upwards [hgerm, self_mem_nhdsWithin] with w hw hne
  have hsub : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
  calc ((RiemannZeta.zetaZeroOrder w₀ : ℤ) : ℂ) + (w - w₀) * logDeriv g w
    _ = (w - w₀) * (((RiemannZeta.zetaZeroOrder w₀ : ℤ) : ℂ) * (w - w₀)⁻¹ + logDeriv g w) := by
        field_simp [hsub]
    _ = (w - w₀) * logDeriv riemannZeta w := by rw [hw]

private lemma exists_pole_location {t₀ r : ℝ} (hr : 0 < r) (C₀ : ℝ) :
    ∃ (q : ℕ) (ρ : ℂ), q.Prime ∧ 2 < q ∧ (2 : ℝ) / r < q ∧
      1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ 0 ∧ riemannZeta ρ = 0 ∧
      |ρ.im - (q : ℝ) * t₀| < (q : ℝ) * (r / 3) ∧
      C₀ * _root_.Real.log (|ρ.im| + 2) < (q : ℝ) := by
  let T₀ : ℝ := |t₀|
  let c₀ : ℝ := 2 * _root_.Real.pi * _root_.Real.exp 1
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨Q₁, _, hQ₁⟩ := exists_real_threshold_log 10 (T₀ + r / 3) 2 45
    (r / (12 * _root_.Real.pi)) (by positivity) (by norm_num) (by positivity)
  obtain ⟨Q₂, _, hQ₂⟩ := exists_real_threshold_log C₀ (T₀ + r / 3) 2 0 1
    (by positivity) (by norm_num) one_pos
  let Q₃ : ℝ := max (3 / r) (max (60 / r) (3 * c₀ * _root_.Real.exp 1 / r))
  let Q_nat : ℕ := Nat.ceil (max 3 (max Q₁ (max Q₂ Q₃))) + 1
  obtain ⟨q, hqQ, hq_prime⟩ := Nat.exists_infinite_primes Q_nat
  have hq_real : max 3 (max Q₁ (max Q₂ Q₃)) < (q : ℝ) := by
    have h1 : max 3 (max Q₁ (max Q₂ Q₃)) ≤ (Q_nat : ℝ) - 1 := by
      have := Nat.le_ceil (max 3 (max Q₁ (max Q₂ Q₃)))
      have hcast : (Q_nat : ℝ) = (Nat.ceil (max 3 (max Q₁ (max Q₂ Q₃))) : ℝ) + 1 := by
        dsimp [Q_nat]; push_cast; rfl
      linarith
    have h2 : (Q_nat : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqQ
    linarith
  have hq_gtQ₁ : Q₁ < (q : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq_real
  have hq_gtQ₂ : Q₂ < (q : ℝ) :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hq_real
  have hq_gtQ₃ : Q₃ < (q : ℝ) :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hq_real
  have hq_gt2 : 2 < q := by
    exact_mod_cast (by linarith [lt_of_le_of_lt (le_max_left _ _) hq_real] : (2 : ℝ) < q)
  have hq_r2 : (2 : ℝ) / r < (q : ℝ) :=
    (div_lt_div_of_pos_right (by norm_num) hr).trans ((le_max_left _ _).trans_lt hq_gtQ₃)
  have hqr60 : 60 < (q : ℝ) * r :=
    (div_lt_iff₀ hr).mp (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq_gtQ₃)
  have hqce : 3 * c₀ * _root_.Real.exp 1 < (q : ℝ) * r :=
    (div_lt_iff₀ hr).mp (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq_gtQ₃)
  let A : ℝ := (q : ℝ) * T₀ + 10
  let B : ℝ := (q : ℝ) * T₀ + (q : ℝ) * (r / 3)
  have hA_ge10 : 10 ≤ A := by
    have : 0 ≤ (q : ℝ) * T₀ := mul_nonneg (Nat.cast_nonneg q) (abs_nonneg t₀); linarith
  have hAB : A < B := by dsimp [A, B]; linarith
  have hB_ge10 : 10 ≤ B := hA_ge10.trans hAB.le
  have hB_sub_A : (q : ℝ) * (r / 6) < B - A := by dsimp [A, B]; linarith
  have hlogB_ge1 : 1 < _root_.Real.log (B / c₀) := by
    rw [_root_.Real.lt_log_iff_exp_lt (div_pos (by linarith) hc₀_pos), lt_div_iff₀ hc₀_pos]
    have : 0 ≤ (q : ℝ) * T₀ := mul_nonneg (Nat.cast_nonneg q) (abs_nonneg t₀)
    dsimp [B]; linarith
  have hmain_diff :
      5 * _root_.Real.log B + 22 + (5 * _root_.Real.log A + 22) <
        riemannVonMangoldtMain B - riemannVonMangoldtMain A := by
    have hlog_mono := _root_.Real.log_le_log (div_pos (by linarith) hc₀_pos)
      (div_le_div_of_nonneg_right hAB.le hc₀_pos.le)
    have hdiff_ge : (B - A) / (2 * _root_.Real.pi) * _root_.Real.log (B / c₀) ≤
        riemannVonMangoldtMain B - riemannVonMangoldtMain A := by
      rw [riemannVonMangoldtMain_eq B, riemannVonMangoldtMain_eq A]
      change (B - A) / (2 * _root_.Real.pi) * _root_.Real.log (B / c₀) ≤
        B / (2 * _root_.Real.pi) * _root_.Real.log (B / c₀) + 7 / 8 -
          (A / (2 * _root_.Real.pi) * _root_.Real.log (A / c₀) + 7 / 8)
      have hterm2 : 0 ≤
        A / (2 * _root_.Real.pi) * (_root_.Real.log (B / c₀) - _root_.Real.log (A / c₀)) :=
        mul_nonneg (div_nonneg (by linarith) (by positivity)) (sub_nonneg.mpr hlog_mono)
      have hsplit : A / (2 * _root_.Real.pi) * (_root_.Real.log (B / c₀) -
        _root_.Real.log (A / c₀)) =
          B / (2 * _root_.Real.pi) * _root_.Real.log (B / c₀) + 7 / 8 -
            (A / (2 * _root_.Real.pi) * _root_.Real.log (A / c₀) + 7 / 8) -
            (B - A) / (2 * _root_.Real.pi) * _root_.Real.log (B / c₀) := by ring
      exact sub_nonneg.mp (hsplit ▸ hterm2)
    have h1 : (q : ℝ) * (r / (12 * _root_.Real.pi)) <
        (B - A) / (2 * _root_.Real.pi) * _root_.Real.log (B / c₀) := by
      have hba : (q : ℝ) * (r / (12 * _root_.Real.pi)) < (B - A) / (2 * _root_.Real.pi) := by
        rw [show (q : ℝ) * (r / (12 * _root_.Real.pi)) =
          ((q : ℝ) * (r / 6)) / (2 * _root_.Real.pi) by ring]
        exact div_lt_div_of_pos_right hB_sub_A (by positivity)
      calc (q : ℝ) * (r / (12 * _root_.Real.pi))
        _ < (B - A) / (2 * _root_.Real.pi) := hba
        _ = (B - A) / (2 * _root_.Real.pi) * 1 := (mul_one _).symm
        _ < (B - A) / (2 * _root_.Real.pi) * _root_.Real.log (B / c₀) :=
            mul_lt_mul_of_pos_left hlogB_ge1 (div_pos (by linarith) (by positivity))
    have hQ₁_bound := hQ₁ (q : ℝ) hq_gtQ₁.le
    have hA_le_B : A ≤ B := hAB.le
    have hlog_A_le := _root_.Real.log_le_log (by linarith : 0 < A)
      (by dsimp [B] at hA_le_B; linarith : A ≤ (T₀ + r / 3) * q + 2)
    have hlog_B_le := _root_.Real.log_le_log (by linarith : 0 < B)
      (by dsimp [B]; linarith : B ≤ (T₀ + r / 3) * q + 2)
    calc 5 * _root_.Real.log B + 22 + (5 * _root_.Real.log A + 22)
      _ ≤ 10 * _root_.Real.log ((T₀ + r / 3) * (q : ℝ) + 2) + 45 := by linarith
      _ < (r / (12 * _root_.Real.pi)) * (q : ℝ) := hQ₁_bound
      _ = (q : ℝ) * (r / (12 * _root_.Real.pi)) := mul_comm _ _
      _ < (B - A) / (2 * _root_.Real.pi) * _root_.Real.log (B / c₀) := h1
      _ ≤ riemannVonMangoldtMain B - riemannVonMangoldtMain A := hdiff_ge
  have hcnt : zetaZeroCount A < zetaZeroCount B := by
    have hA_ub : (zetaZeroCount A : ℝ) ≤
      riemannVonMangoldtMain A + (5 * _root_.Real.log A + 22) := by
      linarith [(abs_le.mp (abs_zetaZeroCount_sub_main_le hA_ge10)).2]
    have hB_lb : riemannVonMangoldtMain B - (5 * _root_.Real.log B + 22) ≤
      (zetaZeroCount B : ℝ) := by
      linarith [(abs_le.mp (abs_zetaZeroCount_sub_main_le hB_ge10)).1]
    exact_mod_cast (by linarith : (zetaZeroCount A : ℝ) < (zetaZeroCount B : ℝ))
  obtain ⟨i, hiA, hiB⟩ := exists_zetaZeroIdx_im_mem_Ico hcnt
  let i₁ : ZetaZeroIdx := if (zetaZeroVal i).re < 1 / 2 then zetaZeroOneSubConj i else i
  have hi₁_re_half : 1 / 2 ≤ (zetaZeroVal i₁).re := by
    dsimp [i₁]; split_ifs with h
    · rw [zetaZeroVal_zetaZeroOneSubConj, sub_re, one_re, conj_re]; linarith
    · exact not_lt.mp h
  have hi₁_im : (zetaZeroVal i₁).im = (zetaZeroVal i).im := by
    dsimp [i₁]; split_ifs with h
    · simp [zetaZeroVal_zetaZeroOneSubConj]
    · rfl
  let j : ZetaZeroIdx := if 0 ≤ t₀ then i₁ else zetaZeroConj i₁
  let ρ : ℂ := zetaZeroVal j
  have hρ_strip := zetaZeroVal_mem_criticalStrip j
  have hρ_re_half : 1 / 2 ≤ ρ.re := by
    dsimp [ρ, j]; split_ifs
    · exact hi₁_re_half
    · rw [zetaZeroVal_zetaZeroConj, conj_re]; exact hi₁_re_half
  have hρ_ne1 : ρ ≠ 1 := fun h ↦ by linarith [hρ_strip.2.1, show ρ.re = 1 by simp [h]]
  have hρ_zeta : riemannZeta ρ = 0 :=
    (zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hρ_strip.1 hρ_ne1).mp
      (zetaEntireCompletion_zetaZeroVal j)
  have hρ_im_dist : |ρ.im - (q : ℝ) * t₀| < (q : ℝ) * (r / 3) := by
    dsimp [ρ, j]; split_ifs with ht₀
    · rw [hi₁_im]; dsimp [A, B, T₀] at hiA hiB; rw [abs_of_nonneg ht₀] at hiA hiB
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [zetaZeroVal_zetaZeroConj, conj_im, hi₁_im]
      dsimp [A, B, T₀] at hiA hiB; rw [abs_of_neg (lt_of_not_ge ht₀)] at hiA hiB
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hρ_im_abs : |ρ.im| = (zetaZeroVal i).im := by
    dsimp [ρ, j]; split_ifs
    · rw [hi₁_im, abs_of_pos (by linarith)]
    · rw [zetaZeroVal_zetaZeroConj, conj_im, hi₁_im, abs_neg, abs_of_pos (by linarith)]
  have hC₀_lt : C₀ * _root_.Real.log (|ρ.im| + 2) < (q : ℝ) := by
    have hlog_le : _root_.Real.log (|ρ.im| + 2) ≤ _root_.Real.log ((T₀ + r / 3) * (q : ℝ) + 2) := by
      rw [hρ_im_abs]; refine _root_.Real.log_le_log (by linarith) ?_; dsimp [B] at hiB; linarith
    have hQ₂_bound := hQ₂ (q : ℝ) hq_gtQ₂.le
    rcases le_or_gt C₀ 0 with hC₀ | hC₀
    · have : C₀ * _root_.Real.log (|ρ.im| + 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC₀ (_root_.Real.log_nonneg (by linarith [abs_nonneg ρ.im]))
      linarith
    · calc C₀ * _root_.Real.log (|ρ.im| + 2)
        _ ≤ C₀ * _root_.Real.log ((T₀ + r / 3) * (q : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hlog_le hC₀.le
        _ < (q : ℝ) := by linarith
  exact ⟨q, ρ, hq_prime, hq_gt2, hq_r2, hρ_re_half, hρ_strip.2.1, hρ_strip.2.2, hρ_zeta,
    hρ_im_dist, hC₀_lt⟩

/-- **Dense poles along the imaginary axis** (Landau--Walfisz): every open disk centered on the
imaginary axis contains a point $s_0 \in \mathcal{S}_{\mathrm{pol}}$ with $\mathrm{Re}(s_0) > 0$
at which $(z - s_0) P'_{\mathrm{cont}}(z)$ converges along $\mathcal{N}_{\ne}(s_0)$ to a
nonzero residue $L \ne 0$. -/
theorem exists_pole_primeZetaContDeriv_in_ball {t₀ r : ℝ} (hr : 0 < r) :
    ∃ s₀ ∈ Metric.ball ((t₀ : ℂ) * I) r, 0 < s₀.re ∧ s₀ ∈ primeZetaPolarSet ∧
      ∃ L : ℂ, L ≠ 0 ∧
        Tendsto (fun z : ℂ ↦ (z - s₀) * primeZetaContDeriv z) (𝓝[≠] s₀) (𝓝 L) := by
  obtain ⟨C₀, _, hball_bound⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  obtain ⟨q, ρ, hq_prime, _, hq_r2, hρ_re_half, hρ_re_lt1, hρ_im_ne0, hρ_zeta,
    hρ_im_dist, hC₀_lt⟩ := exists_pole_location hr C₀
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let s₀ : ℂ := ρ / (q : ℂ)
  have hs₀_re : s₀.re = ρ.re / (q : ℝ) := by
    dsimp [s₀]; rw [← _root_.Complex.ofReal_natCast, _root_.Complex.div_ofReal_re]
  have hs₀_im : s₀.im = ρ.im / (q : ℝ) := by
    dsimp [s₀]; rw [← _root_.Complex.ofReal_natCast, _root_.Complex.div_ofReal_im]
  have hs₀_re_pos : 0 < s₀.re := by rw [hs₀_re]; positivity
  have hs₀_re_lb : 1 / (2 * (q : ℝ)) ≤ s₀.re := by
    rw [hs₀_re, show (1 : ℝ) / (2 * (q : ℝ)) = (1 / 2) / (q : ℝ) by ring]
    exact div_le_div_of_nonneg_right hρ_re_half hq_pos.le
  have hs₀_ball : s₀ ∈ Metric.ball ((t₀ : ℂ) * I) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hre_le : |s₀.re - ((t₀ : ℂ) * I).re| < r / 2 := by
      simp only [_root_.Complex.mul_re, _root_.Complex.ofReal_re, _root_.Complex.I_re, mul_zero,
        _root_.Complex.ofReal_im, _root_.Complex.I_im, mul_one, sub_self, sub_zero]
      rw [hs₀_re, abs_of_pos (div_pos (by linarith) hq_pos)]
      have hqr2' : 2 < (q : ℝ) * r := (div_lt_iff₀ hr).mp hq_r2
      have h1 : (1 : ℝ) / (q : ℝ) < r / 2 := by
        rw [one_div, inv_lt_iff_one_lt_mul₀ hq_pos]; linarith
      exact (div_lt_div_of_pos_right hρ_re_lt1 hq_pos).trans h1
    have him_le : |s₀.im - ((t₀ : ℂ) * I).im| < r / 3 := by
      simp only [_root_.Complex.mul_im, _root_.Complex.ofReal_re, _root_.Complex.I_im, mul_one,
        _root_.Complex.ofReal_im, _root_.Complex.I_re, mul_zero, add_zero]
      rw [hs₀_im, show ρ.im / (q : ℝ) - t₀ = (ρ.im - (q : ℝ) * t₀) / (q : ℝ) by
        field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]
      exact (div_lt_iff₀ hq_pos).mpr (hρ_im_dist.trans_eq (mul_comm _ _))
    calc ‖s₀ - (t₀ : ℂ) * I‖
      _ ≤ |(s₀ - (t₀ : ℂ) * I).re| + |(s₀ - (t₀ : ℂ) * I).im| :=
          _root_.Complex.norm_le_abs_re_add_abs_im _
      _ = |s₀.re - ((t₀ : ℂ) * I).re| + |s₀.im - ((t₀ : ℂ) * I).im| := rfl
      _ < r / 2 + r / 3 := add_lt_add hre_le him_le
      _ < r := by linarith
  have hμq : μ q = -1 := ArithmeticFunction.moebius_apply_prime hq_prime
  have hqs₀ : (q : ℂ) * s₀ = ρ := mul_div_cancel₀ ρ (Nat.cast_ne_zero.mpr hq_prime.ne_zero)
  have hs₀_pol : s₀ ∈ primeZetaPolarSet := by
    rw [mem_primeZetaPolarSet_iff]
    exact ⟨hs₀_re_pos, ⟨q, hq_prime.pos⟩, by simp [hμq], Or.inr (by simpa [hqs₀] using hρ_zeta)⟩
  have hρ_ne1 : ρ ≠ 1 := fun h ↦ by linarith [hρ_re_lt1, show ρ.re = 1 by simp [h]]
  let m₀ : ℕ := RiemannZeta.zetaZeroOrder ρ
  have hm₀_pos : 0 < m₀ := RiemannZeta.zetaZeroOrder_pos_of_eq_zero hρ_zeta hρ_ne1
  have hm₀_lt : m₀ < q := by
    have hρ_mem : ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (ρ.im : ℂ) * I) 4 := by
      rw [RiemannZeta.mem_zetaZerosInClosedBall]
      refine ⟨?_, (RiemannZeta.riemannZeta₁_eq_zero_iff hρ_ne1).mpr hρ_zeta⟩
      rw [Metric.mem_closedBall, dist_eq_norm, show ρ - ((2 : ℂ) + (ρ.im : ℂ) * I) =
        ((ρ.re - 2 : ℝ) : ℂ) by apply _root_.Complex.ext <;> simp, _root_.Complex.norm_real,
          _root_.Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hle_sum := Finset.single_le_sum (f := fun ρ' ↦ RiemannZeta.zetaZeroOrder ρ')
      (fun _ _ ↦ Nat.zero_le _) hρ_mem
    have hlt_real : (m₀ : ℝ) < (q : ℝ) := calc (m₀ : ℝ)
      _ ≤ ((∑ ρ' ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (ρ.im : ℂ) * I) 4,
          RiemannZeta.zetaZeroOrder ρ' : ℕ) : ℝ) := by exact_mod_cast hle_sum
      _ ≤ C₀ * _root_.Real.log (|ρ.im| + 2) := hball_bound ρ.im
      _ < (q : ℝ) := hC₀_lt
    exact_mod_cast hlt_real
  let N : ℕ+ := ⟨12 * q, by positivity⟩
  let σ : ℝ := 1 / (4 * (q : ℝ))
  have hσ_pos : 0 < σ := by positivity
  have hU_re : ∀ w ∈ ball s₀ σ, σ ≤ w.re := fun w hw ↦ by
    have h2σ : 2 * σ ≤ s₀.re := (by dsimp [σ]; ring : 2 * σ = 1 / (2 * (q : ℝ))).symm ▸ hs₀_re_lb
    linarith [re_gt_sub_of_mem_ball hw]
  have hN3 : 3 ≤ (N : ℝ) * σ := by dsimp [N, σ]; push_cast; field_simp [hq_pos.ne']; norm_num
  let tailFn : ℂ → ℂ := fun w ↦ ∑' m : ℕ,
    (μ (pnatShift N m) : ℂ) * logDeriv riemannZeta ((pnatShift N m : ℂ) * w)
  have htail_lim : Tendsto (fun z : ℂ ↦ (z - s₀) * tailFn z) (𝓝[≠] s₀) (𝓝 0) :=
    tendsto_sub_mul_nhdsNE_zero
      ((differentiableOn_tail_moebius_logDeriv isOpen_ball hσ_pos hU_re N hN3).differentiableAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hσ_pos))).continuousAt
  let resTerm : ℕ+ → ℚ := fun n ↦
    ((μ n : ℤ) * (RiemannZeta.zetaZeroOrder ((n : ℂ) * s₀) : ℤ) : ℚ) / (n : ℚ)
  have hs₀_im_ne0 : s₀.im ≠ 0 := by rw [hs₀_im]; exact div_ne_zero hρ_im_ne0 hq_pos.ne'
  have hns_ne1 : ∀ n : ℕ+, (n : ℂ) * s₀ ≠ 1 := fun n h ↦ by
    have him := congrArg _root_.Complex.im h
    simp only [_root_.Complex.mul_im, _root_.Complex.natCast_re, _root_.Complex.natCast_im,
      zero_mul, add_zero,
      _root_.Complex.one_im] at him
    exact (mul_eq_zero.mp him).elim (Nat.cast_ne_zero.mpr n.ne_zero) hs₀_im_ne0
  have hterm_lim : ∀ n : ℕ+,
      Tendsto (fun z : ℂ ↦ (z - s₀) * ((μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * z)))
        (𝓝[≠] s₀) (𝓝 (resTerm n : ℂ)) := fun n ↦ by
    have hn_ne0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hmul_tend : Tendsto (fun z : ℂ ↦ (n : ℂ) * z) (𝓝[≠] s₀) (𝓝[≠] ((n : ℂ) * s₀)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuousAt_const.mul continuousAt_id).continuousWithinAt, by
          filter_upwards [self_mem_nhdsWithin] with z hz h0; exact hz (mul_left_cancel₀ hn_ne0 h0)⟩
    have h2 := ((tendsto_mul_logDeriv_riemannZeta_of_ne_one (hns_ne1 n)).comp hmul_tend).const_mul
      ((μ n : ℂ) / (n : ℂ))
    have hres : (μ n : ℂ) / (n : ℂ) * (RiemannZeta.zetaZeroOrder ((n : ℂ) * s₀) : ℂ) =
        (resTerm n : ℂ) := by
      simp only [resTerm, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
        Int.cast_natCast]; ring
    rw [hres] at h2
    refine h2.congr fun z ↦ by dsimp [Function.comp_def]; field_simp [hn_ne0]
  have hsum_lim : Tendsto (fun z : ℂ ↦ (z - s₀) *
      ∑ n ∈ pnatPrefix N, (μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * z))
      (𝓝[≠] s₀) (𝓝 ((∑ n ∈ pnatPrefix N, resTerm n : ℚ) : ℂ)) := by
    have h1 := tendsto_finsetSum (pnatPrefix N) fun n _ ↦ hterm_lim n
    rw [Rat.cast_sum]
    exact h1.congr fun z ↦ by simp [Finset.mul_sum]
  let L_rat : ℚ := ∑ n ∈ pnatPrefix N, resTerm n
  have hL_tend : Tendsto (fun z : ℂ ↦ (z - s₀) * primeZetaContDeriv z) (𝓝[≠] s₀)
      (𝓝 (L_rat : ℂ)) := by
    have hadd := hsum_lim.add htail_lim
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hσ_pos))] with
      z hz
    rw [primeZetaContDeriv_def, tsum_pnat_eq_sum_add_tsum_tail N
      (summable_tail_moebius_mul_logDeriv hσ_pos (hU_re z hz) N hN3)]
    dsimp [tailFn]; ring
  have hL_rat_ne0 : L_rat ≠ 0 := by
    let q' : ℕ+ := ⟨q, hq_prime.pos⟩
    have hq'_mem : q' ∈ pnatPrefix N := mem_pnatPrefix_iff.mpr (by dsimp [q', N]; omega)
    have hq'_val : resTerm q' = -((m₀ : ℤ) : ℚ) / (q : ℚ) := by
      dsimp [resTerm]
      rw [show (q' : ℂ) * s₀ = ρ from hqs₀, show (q' : ℕ) = q from rfl, hμq]
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul, m₀, Int.cast_natCast]
    have hdiv_zero : ∀ n ∈ (pnatPrefix N).erase q', q ∣ (n : ℕ) → resTerm n = 0 := by
      intro n hn hdvd
      have hnq : (n : ℕ) ≠ q := fun h ↦ (Finset.mem_erase.mp hn).1 (PNat.eq h)
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by
        rcases eq_or_ne k 0 with rfl | _; · have := n.pos; omega
        rcases eq_or_ne k 1 with rfl | _ <;> omega
      have hns_re : 1 ≤ ((n : ℂ) * s₀).re := by
        rw [show ((n : ℂ) * s₀).re = (n : ℝ) * s₀.re by simp, hs₀_re, hk, Nat.cast_mul,
          show ((q : ℝ) * (k : ℝ)) * (ρ.re / (q : ℝ)) = (k : ℝ) * ρ.re by
            field_simp [hq_pos.ne']]
        have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        nlinarith
      have hζ₁_ne0 : riemannZeta₁ ((n : ℂ) * s₀) ≠ 0 :=
        (RiemannZeta.riemannZeta₁_eq_zero_iff (hns_ne1 n)).not.mpr
          (riemannZeta_ne_zero_of_one_le_re hns_re)
      simp [resTerm, RiemannZeta.zetaZeroOrder_eq_zero_iff.mpr hζ₁_ne0]
    let S_ndvd : Finset ℕ+ := ((pnatPrefix N).erase q').filter (fun n : ℕ+ ↦ ¬ q ∣ (n : ℕ))
    have hL_eq : L_rat = -((m₀ : ℤ) : ℚ) / (q : ℚ) + ∑ n ∈ S_ndvd, resTerm n := by
      dsimp [L_rat]
      rw [← Finset.add_sum_erase _ _ hq'_mem, hq'_val]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not ((pnatPrefix N).erase q')
        (fun n : ℕ+ ↦ ¬ q ∣ (n : ℕ))]
      have hzero : (∑ n ∈ ((pnatPrefix N).erase q').filter (fun n : ℕ+ ↦ ¬ ¬ q ∣ (n : ℕ)),
          resTerm n) = 0 :=
        Finset.sum_eq_zero fun n hn ↦
          hdiv_zero n (Finset.mem_filter.mp hn).1 (not_not.mp (Finset.mem_filter.mp hn).2)
      rw [hzero, add_zero]
    intro h0
    rw [h0] at hL_eq
    let D : ℕ := ∏ n ∈ S_ndvd, (n : ℕ)
    have hq_ndvd_D : ¬ q ∣ D := fun hdvd ↦ by
      obtain ⟨n, hnS, hqn⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hq_prime) _).mp hdvd
      exact (Finset.mem_filter.mp hnS).2 hqn
    let K : ℤ := ∑ n ∈ S_ndvd,
      (μ n : ℤ) * (RiemannZeta.zetaZeroOrder ((n : ℂ) * s₀) : ℤ) *
        ((∏ m ∈ S_ndvd.erase n, (m : ℕ) : ℕ) : ℤ)
    have hclear : (0 : ℚ) = ((-(m₀ : ℤ) * (D : ℤ) + (q : ℤ) * K : ℤ) : ℚ) := by
      have hmul := congrArg (fun x : ℚ ↦ ((q : ℚ) * (D : ℚ)) * x) hL_eq.symm
      rw [mul_zero, mul_add] at hmul
      have hterm1 : (q : ℚ) * (D : ℚ) * (-((m₀ : ℤ) : ℚ) / (q : ℚ)) =
          ((-(m₀ : ℤ) * (D : ℤ) : ℤ) : ℚ) := by
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
        push_cast; field_simp [hq0]
      have hterm2 : (q : ℚ) * (D : ℚ) * ∑ n ∈ S_ndvd, resTerm n = (((q : ℤ) * K : ℤ) : ℚ) := by
        rw [Finset.mul_sum]; push_cast [K]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hD_split : (D : ℚ) = (n : ℚ) * ((∏ m ∈ S_ndvd.erase n, (m : ℕ) : ℕ) : ℚ) := by
          dsimp [D]; rw [← Finset.mul_prod_erase S_ndvd (fun m : ℕ+ ↦ (m : ℕ)) hn]; push_cast; rfl
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
        dsimp [resTerm]; rw [hD_split]; field_simp [hn0]; push_cast; ring
      rw [hterm1, hterm2] at hmul
      push_cast at hmul ⊢
      exact hmul.symm
    have hint_eq : (-(m₀ : ℤ) * (D : ℤ) + (q : ℤ) * K) = 0 := by exact_mod_cast hclear.symm
    have hq_dvd_nat : q ∣ m₀ * D := Int.natCast_dvd_natCast.mp ⟨K, by push_cast; linarith⟩
    have hle := Nat.le_of_dvd hm₀_pos ((hq_prime.dvd_mul.mp hq_dvd_nat).resolve_right hq_ndvd_D)
    omega
  exact ⟨s₀, hs₀_ball, hs₀_re_pos, hs₀_pol, (L_rat : ℂ), Rat.cast_ne_zero.mpr hL_rat_ne0, hL_tend⟩

/-- `PaperLib.Complex.primeZetaContDeriv` admits no analytic continuation across any open disk
centered on the imaginary axis $\mathrm{Re}(s) = 0$. -/
theorem not_exists_analyticOnNhd_extension_primeZetaContDeriv {t₀ r : ℝ} (hr : 0 < r) :
    ¬ ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball ((t₀ : ℂ) * I) r) ∧
      EqOn f primeZetaContDeriv
        ((Metric.ball ((t₀ : ℂ) * I) r ∩ {s : ℂ | 0 < s.re}) \ primeZetaPolarSet) := by
  rintro ⟨f, hf_an, hf_eq⟩
  obtain ⟨s₀, hs₀_ball, hs₀_re, hs₀_pol, L, hL_ne0, hL_tend⟩ :=
    exists_pole_primeZetaContDeriv_in_ball hr
  have hnot_pol : ∀ᶠ z in 𝓝[≠] s₀, z ∉ primeZetaPolarSet :=
    Filter.inf_principal_eq_bot.mp
      (isDiscrete_iff_nhdsNE.mp isDiscrete_primeZetaPolarSet s₀ hs₀_pol)
  have hre_nhd : ∀ᶠ z in 𝓝[≠] s₀, 0 < z.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const _root_.Complex.continuous_re).mem_nhds hs₀_re)
  have hball_nhd : ∀ᶠ z in 𝓝[≠] s₀, z ∈ Metric.ball ((t₀ : ℂ) * I) r :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds hs₀_ball)
  have hf_tend : Tendsto (fun z : ℂ ↦ (z - s₀) * f z) (𝓝[≠] s₀) (𝓝 L) := by
    refine hL_tend.congr' ?_
    filter_upwards [hball_nhd, hre_nhd, hnot_pol] with z hzB hzR hzP
    rw [hf_eq ⟨⟨hzB, hzR⟩, hzP⟩]
  exact hL_ne0 (tendsto_nhds_unique hf_tend
    (tendsto_sub_mul_nhdsNE_zero (hf_an s₀ hs₀_ball).continuousAt))

/-- **Natural boundary along $\mathrm{Re}(s) = 0$**: `PaperLib.Complex.primeZeta` admits no analytic
extension to any open set $U$ containing a disk centered on the imaginary axis such that
$U \cap \{\mathrm{Re}(s) > 0\}$ is preconnected and $U \cap \{\mathrm{Re}(s) > 1\}$ is nonempty. -/
theorem not_exists_analyticOnNhd_extension_primeZeta {U : Set ℂ} {t₀ r : ℝ}
    (hUo : IsOpen U) (hr : 0 < r) (hball : Metric.ball ((t₀ : ℂ) * I) r ⊆ U)
    (hV : IsPreconnected (U ∩ {s : ℂ | 0 < s.re}))
    (hW : (U ∩ {s : ℂ | 1 < s.re}).Nonempty) :
    ¬ ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ EqOn f primeZeta (U ∩ {s : ℂ | 1 < s.re}) := by
  rintro ⟨f, hf_an, hf_eq⟩
  obtain ⟨w₀, hw₀U, hw₀_re⟩ := hW
  have hw₀_re' : 1 < w₀.re := hw₀_re
  let V : Set ℂ := U ∩ {s : ℂ | 0 < s.re}
  have hVp' := isPreconnected_sdiff_primeZetaPolarSet
    (hUo.inter (isOpen_lt continuous_const _root_.Complex.continuous_re)) hV Set.inter_subset_right
  have hw₀V : w₀ ∈ V \ primeZetaPolarSet :=
    ⟨⟨hw₀U, zero_lt_one.trans hw₀_re'⟩, notMem_primeZetaPolarSet_of_one_lt_re hw₀_re'⟩
  have hWo : IsOpen (U ∩ {s : ℂ | 1 < s.re}) :=
    hUo.inter (isOpen_lt continuous_const _root_.Complex.continuous_re)
  have hderiv_ev : deriv f =ᶠ[𝓝 w₀] primeZetaContDeriv := by
    filter_upwards [hWo.mem_nhds ⟨hw₀U, hw₀_re'⟩] with w ⟨hwU, hw_re⟩
    have hfw : f =ᶠ[𝓝 w] primeZeta := by
      filter_upwards [hWo.mem_nhds ⟨hwU, hw_re⟩] with z hz using hf_eq hz
    rw [hfw.deriv_eq, deriv_primeZeta_eq_primeZetaContDeriv hw_re]
  have han1 : AnalyticOnNhd ℂ (deriv f) (V \ primeZetaPolarSet) :=
    fun z hz ↦ (hf_an z hz.1.1).deriv
  have hagree : EqOn (deriv f) primeZetaContDeriv (V \ primeZetaPolarSet) :=
    han1.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_primeZetaContDeriv.mono fun z hz ↦ ⟨hz.1.2, hz.2⟩) hVp' hw₀V hderiv_ev
  refine not_exists_analyticOnNhd_extension_primeZetaContDeriv (t₀ := t₀) hr
    ⟨deriv f, fun z hz ↦ (hf_an z (hball hz)).deriv, fun z hz ↦
      hagree ⟨⟨hball hz.1.1, hz.1.2⟩, hz.2⟩⟩

private lemma tendsto_sub_one_mul_primeZetaContDeriv_nhdsNE_one :
    Tendsto (fun z : ℂ ↦ (z - 1) * primeZetaContDeriv z) (𝓝[≠] 1) (𝓝 (-1)) := by
  let σ : ℝ := 3 / 4
  have hσ_pos : 0 < σ := by norm_num [σ]
  have hU_re : ∀ w ∈ ball (1 : ℂ) (1 / 4), σ ≤ w.re := fun w hw ↦ by
    have := re_gt_sub_of_mem_ball hw; simp only [_root_.Complex.one_re] at this; dsimp [σ]; linarith
  let N : ℕ+ := ⟨4, by norm_num⟩
  have hN3 : 3 ≤ (N : ℝ) * σ := by norm_num [N, σ]
  let tailFn : ℂ → ℂ := fun w ↦ ∑' m : ℕ,
    (μ (pnatShift N m) : ℂ) * logDeriv riemannZeta ((pnatShift N m : ℂ) * w)
  have htail_lim : Tendsto (fun z : ℂ ↦ (z - 1) * tailFn z) (𝓝[≠] 1) (𝓝 0) :=
    tendsto_sub_mul_nhdsNE_zero
      ((differentiableOn_tail_moebius_logDeriv isOpen_ball hσ_pos hU_re N hN3).differentiableAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))).continuousAt
  have hreg_lim : ∀ n : ℕ+, n ≠ 1 →
      Tendsto (fun z : ℂ ↦ (z - 1) * ((μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * z)))
        (𝓝[≠] 1) (𝓝 0) := fun n hn1 ↦ by
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
      have hne : (n : ℕ) ≠ 1 := fun h ↦ hn1 (PNat.eq h)
      exact_mod_cast (by have := n.pos; omega : 1 < (n : ℕ))
    have hn_re : 1 < ((n : ℂ) * 1).re := by simpa using hn_gt1
    have han_ld := analyticAt_logDeriv_riemannZeta (ne_one_of_one_lt_re hn_re)
      (riemannZeta_ne_zero_of_one_lt_re hn_re)
    exact tendsto_sub_mul_nhdsNE_zero
      (continuousAt_const.mul (han_ld.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
  have h1_lim : Tendsto (fun z : ℂ ↦
      (z - 1) * ((μ (1 : ℕ+) : ℂ) * logDeriv riemannZeta (((1 : ℕ+) : ℂ) * z)))
      (𝓝[≠] 1) (𝓝 (-1)) := by
    have hc : ContinuousAt (fun z : ℂ ↦ deriv riemannZeta₁ z / riemannZeta₁ z) 1 :=
      (differentiable_riemannZeta₁.analyticAt 1).deriv.continuousAt.div
        differentiable_riemannZeta₁.continuous.continuousAt (by simp)
    have h0 : Tendsto (fun z : ℂ ↦ -1 + (z - 1) * (deriv riemannZeta₁ z / riemannZeta₁ z))
        (𝓝[≠] 1) (𝓝 (-1)) := by simpa using tendsto_const_nhds.add (tendsto_sub_mul_nhdsNE_zero hc)
    refine h0.congr' ?_
    filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add, self_mem_nhdsWithin] with z hz hne
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    simp only [PNat.val_ofNat, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
      Nat.cast_one, logDeriv_apply]
    rw [hz, mul_add, mul_neg, mul_inv_cancel₀ hz1]
  have hsum_lim : Tendsto (fun z : ℂ ↦ (z - 1) *
      ∑ n ∈ pnatPrefix N, (μ n : ℂ) * logDeriv riemannZeta ((n : ℂ) * z))
      (𝓝[≠] 1) (𝓝 (-1)) := by
    have h1 : (1 : ℕ+) ∈ pnatPrefix N := mem_pnatPrefix_iff.mpr (by norm_num [N])
    have hr := h1_lim.add (tendsto_finsetSum ((pnatPrefix N).erase 1) fun n hn ↦
      hreg_lim n (Finset.mem_erase.mp hn).1)
    rw [Finset.sum_const_zero, add_zero] at hr
    exact hr.congr fun z ↦ by rw [← Finset.add_sum_erase _ _ h1, mul_add, Finset.mul_sum]
  have hadd := hsum_lim.add htail_lim
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))] with z hz
  rw [primeZetaContDeriv_def, tsum_pnat_eq_sum_add_tsum_tail N
    (summable_tail_moebius_mul_logDeriv hσ_pos (hU_re z hz) N hN3)]
  dsimp [tailFn]; ring

/-- **No right half-plane extension**: `PaperLib.Complex.primeZeta` admits no analytic continuation
to any half-plane $\{s \in \mathbb{C} : \sigma < \mathrm{Re}(s)\}$ with $\sigma < 1$. -/
theorem not_exists_analyticOnNhd_strip_extension_primeZeta {σ : ℝ} (hσ : σ < 1) :
    ¬ ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {s : ℂ | σ < s.re} ∧
      EqOn f primeZeta {s : ℂ | 1 < s.re} := by
  rcases lt_or_ge σ 0 with hσ_neg | _
  · have hUo : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const _root_.Complex.continuous_re
    have hball : Metric.ball ((0 : ℝ) * I) (-σ) ⊆ {s : ℂ | σ < s.re} := fun z hz ↦ by
      rw [_root_.Complex.ofReal_zero, zero_mul, Metric.mem_ball, dist_zero_right] at hz
      change σ < z.re
      linarith [(abs_lt.mp ((_root_.Complex.abs_re_le_norm z).trans_lt hz)).1]
    have hV_eq : {s : ℂ | σ < s.re} ∩ {s : ℂ | 0 < s.re} = {s : ℂ | 0 < s.re} := by
      ext z; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hσ_neg.trans h, h⟩⟩
    have hV : IsPreconnected ({s : ℂ | σ < s.re} ∩ {s : ℂ | 0 < s.re}) := by
      rw [hV_eq]; exact (convex_halfSpace_re_gt 0).isPreconnected
    rintro ⟨f, hf_an, hf_eq⟩
    exact not_exists_analyticOnNhd_extension_primeZeta hUo (neg_pos.mpr hσ_neg) hball hV
      ⟨2, by simp; linarith, by simp⟩ ⟨f, hf_an, hf_eq.mono Set.inter_subset_right⟩
  · rintro ⟨f, hf_an, hf_eq⟩
    have hderiv_cont : ContinuousAt (deriv f) 1 := (hf_an 1 (by simp [hσ])).deriv.continuousAt
    let seq : ℕ → ℂ := fun k ↦ 1 + ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
        _root_.Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      simpa [seq] using tendsto_const_nhds.add h0
    have hseq_ne : Tendsto seq atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Eventually.of_forall fun k h ↦ ?_⟩
      have hre := congrArg _root_.Complex.re h
      simp only [seq, _root_.Complex.add_re, _root_.Complex.one_re, _root_.Complex.ofReal_re] at hre
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    have hlim0 : Tendsto (fun k : ℕ ↦ (seq k - 1) * deriv f (seq k)) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ ↦ (z - 1) * deriv f z) 1 :=
        (continuousAt_id.sub continuousAt_const).mul hderiv_cont
      simpa [Function.comp_def] using hc.tendsto.comp hseq_tend
    have hlim1 : Tendsto (fun k : ℕ ↦ (seq k - 1) * deriv f (seq k)) atTop (𝓝 (-1)) := by
      refine (tendsto_sub_one_mul_primeZetaContDeriv_nhdsNE_one.comp hseq_ne).congr fun k ↦ ?_
      have hk_re : 1 < (seq k).re := by
        simp only [seq, _root_.Complex.add_re, _root_.Complex.one_re, _root_.Complex.ofReal_re]
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
      have hWo : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
        isOpen_lt continuous_const _root_.Complex.continuous_re
      have hfw : f =ᶠ[𝓝 (seq k)] primeZeta := by
        filter_upwards [hWo.mem_nhds hk_re] with z hz using hf_eq hz
      dsimp [Function.comp_def]
      rw [hfw.deriv_eq, deriv_primeZeta_eq_primeZetaContDeriv hk_re]
    exact (by norm_num : (0 : ℂ) ≠ -1) (tendsto_nhds_unique hlim0 hlim1)

end PaperLib.Complex
