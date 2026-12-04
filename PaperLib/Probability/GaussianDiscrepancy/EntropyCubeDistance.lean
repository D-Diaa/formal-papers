module

public import PaperLib.Probability.GaussianDiscrepancy.LinearPullback

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Inactive-Constraint Convex Minimization, Binary Entropy, and Cube Distance

This module provides the optimization, combinatorial, and sub-Gaussian building blocks for
nearest-cube Gaussian discrepancy minimization:

1. **Inactive-constraint removal (`Convex.isMinOn_of_isMinOn_inter_of_mem_interior`,
   `StrictConvexOn.isMinOn_of_isMinOn_inter_of_mem_interior`)**: if $x_0 \in P \cap \mathrm{int}(Q)$
   minimizes a convex (or strictly convex) objective $g$ on $P \cap Q$, then $x_0$ minimizes $g$ on
   $P$.
2. **Binary entropy subset bounds (`ProbabilityTheory.binEntropy`,
   `ProbabilityTheory.rothvossDelta`,
   `ProbabilityTheory.card_filter_card_le_le_two_rpow_binEntropy`,
   `ProbabilityTheory.two_rpow_binEntropy_le_exp`)**: $|\{I \subseteq [n] : |I| \le \varepsilon n\}|
   \le 2^{h(\varepsilon) n} \le e^{\frac{3}{2}\varepsilon \log_2(1/\varepsilon) n}$ for
   $0 < \varepsilon \le 1 / 2$.
3. **Gaussian distance concentration from $[-1, 1]^n$ (`ProbabilityTheory.stdCube`,
   `ProbabilityTheory.stdGaussian_infDist_stdCube_lt_le`)**:
   $\gamma_n(\{x : \mathrm{dist}(x, [-1, 1]^n) < \frac{1}{5}\sqrt{n}\}) \le e^{-n / 31250}$ for all
   $n \in \mathbb{N}$.

## Main declarations

- `Convex.isMinOn_of_isMinOn_inter_of_mem_interior`,
  `StrictConvexOn.isMinOn_of_isMinOn_inter_of_mem_interior`: inactive-constraint removal for convex
  minimization.
- `ProbabilityTheory.binEntropy`, `ProbabilityTheory.rothvossDelta`,
  `ProbabilityTheory.card_filter_card_le_le_two_rpow_binEntropy`,
  `ProbabilityTheory.two_rpow_binEntropy_le_exp`,
  `ProbabilityTheory.card_filter_card_le_le_exp_rothvossDelta`: binary entropy combinatorial tail
  bounds.
- `ProbabilityTheory.stdCube`, `ProbabilityTheory.stdGaussian_infDist_stdCube_lt_le`: standard
  hypercube $[-1, 1]^n$ and Gaussian distance concentration.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Inactive-Constraint Removal for Convex Minimization -/

section InactiveConstraints

/-- **Inactive-Constraint Removal for Convex Minimization**: if $P$ is convex, $g$ is convex on $P$,
$x_0 \in P \cap \mathrm{int}(Q)$, and $x_0$ minimizes $g$ over $P \cap Q$, then $x_0$ minimizes $g$
over all of $P$. -/
theorem Convex.isMinOn_of_isMinOn_inter_of_mem_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q : Set E} {g : E → ℝ} {x₀ : E}
    (hP : Convex ℝ P) (hg : ConvexOn ℝ P g) (hmin : IsMinOn g (P ∩ Q) x₀)
    (hxP : x₀ ∈ P) (hxQ : x₀ ∈ interior Q) :
    IsMinOn g P x₀ := by
  intro y hyP
  by_contra hlt
  have hgy : g y < g x₀ := not_le.mp hlt
  have hcont : Continuous fun t : ℝ ↦ (1 - t) • x₀ + t • y :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have ht0 : Tendsto (fun t : ℝ ↦ (1 - t) • x₀ + t • y) (𝓝 0) (𝓝 x₀) := by
    simpa using hcont.tendsto 0
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (1 - t) • x₀ + t • y ∈ interior Q :=
    ht0.eventually (isOpen_interior.mem_nhds hxQ)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  set t : ℝ := min (1 / 2) (r / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr_pos)
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_dist : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  set z : E := (1 - t) • x₀ + t • y
  have hzP : z ∈ P := hP hxP hyP (by linarith) ht_pos.le (by ring)
  have hzQ : z ∈ Q := interior_subset (hr ht_dist)
  have hg_z : g z ≤ (1 - t) * g x₀ + t * g y :=
    hg.2 hxP hyP (by linarith) ht_pos.le (by ring)
  have hge_z : g x₀ ≤ g z := hmin ⟨hzP, hzQ⟩
  nlinarith

/-- **Inactive-Constraint Removal for Strictly Convex Minimization**: specialization of
`Convex.isMinOn_of_isMinOn_inter_of_mem_interior` to strictly convex functions. -/
theorem StrictConvexOn.isMinOn_of_isMinOn_inter_of_mem_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q : Set E} {g : E → ℝ} {x₀ : E}
    (hg : StrictConvexOn ℝ P g) (hmin : IsMinOn g (P ∩ Q) x₀)
    (hxP : x₀ ∈ P) (hxQ : x₀ ∈ interior Q) :
    IsMinOn g P x₀ :=
  hg.1.isMinOn_of_isMinOn_inter_of_mem_interior hg.convexOn hmin hxP hxQ

end InactiveConstraints

namespace ProbabilityTheory

/-! ### Section 2: Binary Entropy Bounds and Gaussian Distance to $[-1, 1]^n$ -/

section EntropyAndCubeDistance

/-- Binary entropy function $h(p) = -p \log_2 p - (1 - p)\log_2(1 - p)$. -/
def binEntropy (p : ℝ) : ℝ :=
  (-p) * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-- Definitional unfolding of `binEntropy`. -/
theorem binEntropy_def (p : ℝ) :
    binEntropy p = (-p) * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by rfl

/-- Rothvoss's entropy exponent
$\delta(\varepsilon) = \frac{3}{2}\varepsilon \log_2(1 / \varepsilon)$. -/
def rothvossDelta (ε : ℝ) : ℝ :=
  (3 / 2 : ℝ) * ε * Real.logb 2 (1 / ε)

/-- Definitional unfolding of `rothvossDelta`. -/
theorem rothvossDelta_def (ε : ℝ) :
    rothvossDelta ε = (3 / 2 : ℝ) * ε * Real.logb 2 (1 / ε) := by rfl

/-- **Binary Entropy Subset Counting Bound**: for every $0 < \varepsilon \le 1 / 2$ and
$n \in \mathbb{N}$,
$|\{I \subseteq \mathrm{Fin}\,n : |I| \le \varepsilon n\}| \le 2^{h(\varepsilon) n}$. -/
theorem card_filter_card_le_le_two_rpow_binEntropy {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ((Finset.univ.filter fun I : Finset (Fin n) ↦ (I.card : ℝ) ≤ ε * (n : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ (binEntropy ε * (n : ℝ)) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set w : ℝ := (2 : ℝ) ^ (-binEntropy ε * (n : ℝ))
  have hw_eq : w = ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ)) := by
    dsimp [w, binEntropy]
    rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos hε0, Real.rpow_def_of_pos h1ε,
      ← Real.exp_add]
    congr 1
    simp only [Real.logb]
    field_simp [hlog2.ne']
    ring
  let S := Finset.univ.filter fun I : Finset (Fin n) ↦ (I.card : ℝ) ≤ ε * (n : ℝ)
  have hterm_ge : ∀ I ∈ S, w ≤ ε ^ I.card * (1 - ε) ^ (n - I.card) := fun I hI ↦ by
    have hk_le : (I.card : ℝ) ≤ ε * (n : ℝ) := (Finset.mem_filter.mp hI).2
    have hk_n : I.card ≤ n := (I.card_le_univ).trans_eq (Fintype.card_fin n)
    set q : ℝ := ε / (1 - ε)
    have hq_pos : 0 < q := div_pos hε0 h1ε
    have hq_le1 : q ≤ 1 := (div_le_one h1ε).mpr (by linarith)
    have hrpow_ge : q ^ (ε * (n : ℝ)) ≤ q ^ (I.card : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hk_le
    have hlhs : w = q ^ (ε * (n : ℝ)) * (1 - ε) ^ (n : ℝ) := by
      rw [hw_eq, Real.div_rpow hε0.le h1ε.le, div_mul_eq_mul_div, mul_div_assoc,
        ← Real.rpow_sub h1ε]
      congr 2; ring
    have hrhs : ε ^ I.card * (1 - ε) ^ (n - I.card) = q ^ (I.card : ℝ) * (1 - ε) ^ (n : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, div_pow, div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ h1ε.ne'), mul_assoc, ← pow_add, Nat.sub_add_cancel hk_n]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hrpow_ge (Real.rpow_nonneg h1ε.le _)
  have hbinom : ∑ I : Finset (Fin n), ε ^ I.card * (1 - ε) ^ (n - I.card) = 1 := by
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin n))))
      (g := fun I : Finset (Fin n) ↦ I.card) (t := Finset.range (n + 1))
      (fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((I.card_le_univ).trans_eq
        (Fintype.card_fin n))))
      (fun I ↦ ε ^ I.card * (1 - ε) ^ (n - I.card))
    rw [← hpart]
    calc ∑ k ∈ Finset.range (n + 1),
            ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = k),
              ε ^ I.card * (1 - ε) ^ (n - I.card)
        = ∑ k ∈ Finset.range (n + 1), ε ^ k * (1 - ε) ^ (n - k) * (n.choose k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcongr : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = k),
              ε ^ I.card * (1 - ε) ^ (n - I.card) =
              ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                ε ^ k * (1 - ε) ^ (n - k) := by
            refine Finset.sum_congr ?_ fun I hI ↦ by
              rw [(Finset.mem_powersetCard.mp hI).2]
            ext I; simp [Finset.mem_powersetCard]
          rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul,
            mul_comm]
      _ = (ε + (1 - ε)) ^ n := (add_pow ε (1 - ε) n).symm
      _ = 1 := by ring
  have hprod_le1 : (S.card : ℝ) * w ≤ 1 := by
    calc (S.card : ℝ) * w
        = ∑ _I ∈ S, w := by simp
      _ ≤ ∑ I ∈ S, ε ^ I.card * (1 - ε) ^ (n - I.card) := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ I : Finset (Fin n), ε ^ I.card * (1 - ε) ^ (n - I.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun _ _ _ ↦ by positivity
      _ = 1 := hbinom
  have hmul := mul_le_mul_of_nonneg_right hprod_le1
    (Real.rpow_nonneg zero_le_two (binEntropy ε * (n : ℝ)))
  rwa [one_mul, mul_assoc, ← Real.rpow_add zero_lt_two,
    show -binEntropy ε * (n : ℝ) + binEntropy ε * (n : ℝ) = 0 by ring,
    Real.rpow_zero, mul_one] at hmul

/-- **Exponential Upper Bound on $2^{h(\varepsilon)}$**: for every $0 < \varepsilon \le 1 / 2$,
$2^{h(\varepsilon)} \le \exp(\frac{3}{2}\varepsilon \log_2(1 / \varepsilon))$. -/
theorem two_rpow_binEntropy_le_exp {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (2 : ℝ) ^ binEntropy ε ≤ Real.exp (rothvossDelta ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < (7 : ℝ) / 10 := Real.log_two_lt_d9.trans (by norm_num)
  rw [Real.rpow_def_of_pos zero_lt_two]
  refine Real.exp_le_exp.mpr ?_
  have hlhs_eq : Real.log 2 * binEntropy ε =
      -ε * Real.log ε - (1 - ε) * Real.log (1 - ε) := by
    dsimp [binEntropy, Real.logb]; field_simp [hlog2_pos.ne']
  have hrhs_eq : rothvossDelta ε = -(3 / (2 * Real.log 2)) * ε * Real.log ε := by
    dsimp [rothvossDelta, Real.logb]
    rw [one_div, Real.log_inv]
    field_simp [hlog2_pos.ne']
  rw [hlhs_eq, hrhs_eq]
  set a : ℝ := 3 / (2 * Real.log 2) - 1
  have ha_gt1 : 1 < a := by
    dsimp [a]
    have : 2 < 3 / (2 * Real.log 2) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  let q : ℝ → ℝ := fun x ↦ a * Real.log x - ((1 - x) / x) * Real.log (1 - x)
  have hq_deriv : ∀ x ∈ Icc ε (1 / 2),
      HasDerivAt q ((a + 1) / x + Real.log (1 - x) / x ^ 2) x := by
    intro x hx
    have hx_pos : 0 < x := hε0.trans_le hx.1
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun u ↦ a * Real.log u) (a * x⁻¹) x :=
      (Real.hasDerivAt_log hx_pos.ne').const_mul a
    have hd_rat : HasDerivAt (fun u ↦ (1 - u) / u) (-(1 / x ^ 2)) x := by
      have hnum : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      exact (hnum.div (hasDerivAt_id' x) hx_pos.ne').congr_deriv (by ring)
    have hd_log1 : HasDerivAt (fun u ↦ Real.log (1 - u)) (-(1 - x)⁻¹) x := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      exact ((Real.hasDerivAt_log h1x_pos.ne').comp x hsub).congr_deriv (by ring)
    have hd2 := hd_rat.mul hd_log1
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hx_pos.ne', h1x_pos.ne']; ring
  have hq_mono : MonotoneOn q (Icc ε (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc ε (1 / 2))
      (fun x hx ↦ (hq_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hq_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hq_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
        have hx_pos : 0 < x := hε0.trans_le hx.1.le
        have h1x_pos : 0 < 1 - x := by linarith [hx.2]
        have hlog_ge : -2 * x ≤ Real.log (1 - x) := by
          have hub := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
          rw [Real.log_inv] at hub
          have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x_pos.ne']; ring
          rw [hsub] at hub
          have hle2 : x / (1 - x) ≤ 2 * x := by
            rw [div_le_iff₀ h1x_pos]; nlinarith [hx.2]
          linarith
        have ha1 : 2 ≤ a + 1 := by linarith
        have hnum_nn : 0 ≤ (a + 1) * x + Real.log (1 - x) := by nlinarith
        calc (0 : ℝ) ≤ ((a + 1) * x + Real.log (1 - x)) / x ^ 2 :=
              div_nonneg hnum_nn (sq_nonneg x)
          _ = (a + 1) / x + Real.log (1 - x) / x ^ 2 := by field_simp [hx_pos.ne']
  have hq_le : q ε ≤ q (1 / 2) := hq_mono ⟨le_rfl, hε⟩ ⟨hε, le_rfl⟩ hε
  have hq_half : q (1 / 2) < 0 := by
    dsimp [q, a]
    have hdiv : ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 := by norm_num
    rw [hdiv, one_mul]
    have hl : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hl' : Real.log ((1 : ℝ) - 1 / 2) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hl, hl']
    have hsimp : (3 / (2 * Real.log 2) - 1) * -Real.log 2 - -Real.log 2 =
        2 * Real.log 2 - 3 / 2 := by field_simp [hlog2_pos.ne']; ring
    rw [hsimp]; linarith
  have hq_ε_neg : ε * q ε ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hε0.le (hq_le.trans hq_half.le)
  have hexpand : ε * q ε = (-ε * Real.log ε - (1 - ε) * Real.log (1 - ε)) -
      (-(3 / (2 * Real.log 2)) * ε * Real.log ε) := by
    dsimp [q, a]; field_simp [hε0.ne']; ring
  linarith

/-- Subset count bound directly in terms of $\exp(\delta(\varepsilon) n)$. -/
theorem card_filter_card_le_le_exp_rothvossDelta {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ((Finset.univ.filter fun I : Finset (Fin n) ↦ (I.card : ℝ) ≤ ε * (n : ℝ)).card : ℝ) ≤
      Real.exp (rothvossDelta ε * (n : ℝ)) := by
  calc ((Finset.univ.filter fun I : Finset (Fin n) ↦ (I.card : ℝ) ≤ ε * (n : ℝ)).card : ℝ)
      ≤ (2 : ℝ) ^ (binEntropy ε * (n : ℝ)) := card_filter_card_le_le_two_rpow_binEntropy hε0 hε
    _ = ((2 : ℝ) ^ binEntropy ε) ^ (n : ℝ) := Real.rpow_mul zero_le_two _ _
    _ ≤ (Real.exp (rothvossDelta ε)) ^ (n : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _)
          (two_rpow_binEntropy_le_exp hε0 hε) (Nat.cast_nonneg n)
    _ = Real.exp (rothvossDelta ε * (n : ℝ)) := by
        rw [Real.rpow_natCast, ← Real.exp_nat_mul]; ring_nf

private lemma rothvossDelta_mono_on_small {ε b : ℝ} (hε0 : 0 < ε) (hεb : ε ≤ b)
    (hb : b ≤ 1 / 9000) : rothvossDelta ε ≤ rothvossDelta b := by
  rcases eq_or_lt_of_le hεb with rfl | hlt
  · exact le_rfl
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hderiv : ∀ x ∈ Icc ε b,
        HasDerivAt rothvossDelta (-(3 / (2 * Real.log 2)) * (Real.log x + 1)) x := fun x hx ↦ by
      have hx_pos : 0 < x := hε0.trans_le hx.1
      have hfn : EqOn rothvossDelta (fun u ↦ -(3 / (2 * Real.log 2)) * (u * Real.log u))
          (Ioi 0) := fun u hu ↦ by
        dsimp [rothvossDelta, Real.logb]
        rw [one_div, Real.log_inv]; field_simp [hlog2_pos.ne']
      have hd_u : HasDerivAt (fun u ↦ u * Real.log u) (Real.log x + 1) x := by
        have hm := HasDerivAt.mul (hasDerivAt_id' x) (Real.hasDerivAt_log hx_pos.ne')
        exact hm.congr_deriv (by field_simp [hx_pos.ne'])
      exact (hd_u.const_mul _).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx_pos) hfn)
    refine monotoneOn_of_deriv_nonneg (convex_Icc ε b)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) ⟨le_rfl, hεb⟩ ⟨hεb, le_rfl⟩ hlt.le
    rw [interior_Icc] at hx
    rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hx_pos : 0 < x := hε0.trans_le hx.1.le
    have hx_lt : x < 3⁻¹ := (hx.2.trans_le hb).trans (by norm_num)
    have hlog_lt : Real.log x < -1 := by
      have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hx_exp : x < Real.exp (-1) := by
        rw [Real.exp_neg]
        exact hx_lt.trans ((inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr he_lt3)
      simpa using Real.log_lt_log hx_pos hx_exp
    have hc_neg : -(3 / (2 * Real.log 2)) < 0 := neg_neg_of_pos (by positivity)
    nlinarith

/-- Quantitative bounds on $\delta(\varepsilon)$ for $0 < \varepsilon \le 1 / 9000$. -/
theorem rothvossDelta_bounds_9000 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000) :
    0 < rothvossDelta ε ∧
    ε / 2 ≤ rothvossDelta ε ∧
    3 * √(2 * rothvossDelta ε) < 1 / 5 ∧
    (1 / 500 : ℝ) ≤ rothvossDelta (1 / 9000) := by
  have hinv_gt : (9000 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlogb_gt13 : 13 < Real.logb 2 (1 / ε) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
    exact (by norm_num : (2 : ℝ) ^ (13 : ℝ) < 9000).trans_le hinv_gt
  have hδ_pos : 0 < rothvossDelta ε := by dsimp [rothvossDelta]; nlinarith
  have hhalf_le : ε / 2 ≤ rothvossDelta ε := by dsimp [rothvossDelta]; nlinarith
  have hmono := rothvossDelta_mono_on_small hε0 hε le_rfl
  have hlog9000_hi : Real.logb 2 9000 < 53 / 4 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    have hpow : (9000 : ℝ) ^ (4 : ℕ) < ((2 : ℝ) ^ (53 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
      norm_num
    by_contra hge
    push Not at hge
    exact hpow.not_ge (pow_le_pow_left₀ (by positivity) hge 4)
  have hlog9000_lo : 13 < Real.logb 2 9000 := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]; norm_num
  have h9000_eq : rothvossDelta (1 / 9000) = (3 / 18000 : ℝ) * Real.logb 2 9000 := by
    dsimp [rothvossDelta]; norm_num
  have h9000_ge : (1 / 500 : ℝ) ≤ rothvossDelta (1 / 9000) := by linarith
  have h18_lt : 18 * rothvossDelta ε < 1 / 25 := by linarith
  have hsqrt_lt : 3 * √(2 * rothvossDelta ε) < 1 / 5 := by
    have hsq_eq : (3 * √(2 * rothvossDelta ε)) ^ 2 = 18 * rothvossDelta ε := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [Real.sqrt_nonneg (2 * rothvossDelta ε)]
  exact ⟨hδ_pos, hhalf_le, hsqrt_lt, h9000_ge⟩

/-- Quantitative bounds on $\delta(\varepsilon)$ for $0 < \varepsilon \le 1 / 60000$. -/
theorem rothvossDelta_bounds_60000 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 60000) :
    0 < rothvossDelta ε ∧
    ε / 2 ≤ rothvossDelta ε ∧
    7 * √(2 * rothvossDelta ε) < 1 / 5 ∧
    rothvossDelta ε < 1 / 2000 := by
  have h9 := rothvossDelta_bounds_9000 hε0 (hε.trans (by norm_num))
  have hmono := rothvossDelta_mono_on_small hε0 hε (by norm_num)
  have hlog60000_hi : Real.logb 2 60000 < 16 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]; norm_num
  have h60000_eq : rothvossDelta (1 / 60000) = (3 / 120000 : ℝ) * Real.logb 2 60000 := by
    dsimp [rothvossDelta]; norm_num
  have h98_lt : 98 * rothvossDelta ε < 1 / 25 := by linarith
  have hsqrt_lt : 7 * √(2 * rothvossDelta ε) < 1 / 5 := by
    have hδ0 := h9.1
    have hsq_eq : (7 * √(2 * rothvossDelta ε)) ^ 2 = 98 * rothvossDelta ε := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [Real.sqrt_nonneg (2 * rothvossDelta ε)]
  exact ⟨h9.1, h9.2.1, hsqrt_lt, by linarith⟩

/-- Standard hypercube $[-1, 1]^n$ inside `EuclideanSpace ℝ (Fin n)`. -/
def stdCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i : Fin n, |y.ofLp i| ≤ 1}

/-- Definitional unfolding of `stdCube n`. -/
theorem stdCube_def (n : ℕ) :
    stdCube n = {y | ∀ i : Fin n, |y.ofLp i| ≤ 1} := by rfl

/-- Coordinatewise membership characterization of `stdCube n`. -/
@[simp]
theorem mem_stdCube_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ stdCube n ↔ ∀ i : Fin n, |y.ofLp i| ≤ 1 := Iff.rfl

/-- The origin belongs to the standard hypercube `stdCube n`. -/
theorem zero_mem_stdCube (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ stdCube n := by
  simp [mem_stdCube_iff]

/-- Closedness of the standard hypercube `stdCube n`. -/
theorem isClosed_stdCube (n : ℕ) : IsClosed (stdCube n) := by
  have heq : stdCube n = ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | |y.ofLp i| ≤ 1} := by
    ext y; simp [mem_stdCube_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const

/-- Convexity of the standard hypercube `stdCube n`. -/
theorem convex_stdCube (n : ℕ) : Convex ℝ (stdCube n) := fun x hx y hy a b ha hb hab i ↦ by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x.ofLp i + b * y.ofLp i|
      ≤ a * |x.ofLp i| + b * |y.ofLp i| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 1 := by linarith

private lemma inv_sqrt_two_pi_ge_3988 : (0.3988 : ℝ) ≤ (√(2 * π))⁻¹ := by
  have hpi : 2 * π ≤ 2.507 ^ 2 := by nlinarith [Real.pi_lt_d4]
  have hsq : √(2 * π) ≤ 2.507 := (Real.sqrt_le_iff).mpr ⟨by norm_num, hpi⟩
  have hpos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  rw [le_inv_comm₀ (by norm_num) hpos]
  exact hsq.trans (by norm_num)

private lemma gaussianReal_abs_ge_tail {c : ℝ} (hc : 0 ≤ c) :
    2 * gaussianQ c ≤ (gaussianReal 0 1).real {t : ℝ | c ≤ |t|} := by
  have hsub : Ioi c ∪ Iio (-c) ⊆ {t : ℝ | c ≤ |t|} := fun t ht ↦ by
    rcases ht with h1 | h2
    · exact (Set.mem_Ioi.mp h1).le.trans (le_abs_self t)
    · have : c < -t := by linarith [Set.mem_Iio.mp h2]
      exact this.le.trans (neg_le_abs t)
  have hdisj : Disjoint (Ioi c) (Iio (-c)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [Set.mem_Ioi.mp ht1, Set.mem_Iio.mp ht2]
  have hneg_eq : (gaussianReal 0 1).real (Iio (-c)) = gaussianQ c := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (-c) = Ioi c := by ext x; simp
    rw [gaussianQ_eq_measureReal_Ioi, ← hpre]
    nth_rw 1 [← map_neg_gaussianReal_zero_one]
    simp [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iio]
  have hunion : (gaussianReal 0 1).real (Ioi c ∪ Iio (-c)) = 2 * gaussianQ c := by
    rw [measureReal_union hdisj measurableSet_Iio, hneg_eq, ← gaussianQ_eq_measureReal_Ioi]
    ring
  exact hunion.symm.trans_le (measureReal_mono hsub)

private lemma gaussianReal_abs_ge_two_ge :
    (0.044 : ℝ) ≤ (gaussianReal 0 1).real {t : ℝ | 2 ≤ |t|} := by
  refine le_trans ?_ (gaussianReal_abs_ge_tail (by norm_num : (0 : ℝ) ≤ 2))
  have hkom := (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 2).le
  have hpdf2 : (0.0539 : ℝ) ≤ gaussianPDFReal 0 1 2 := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have hpi := inv_sqrt_two_pi_ge_3988
    have hexp2 : Real.exp 2 ≤ (7.39 : ℝ) := by
      have he1 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hexpm2 : (1 / 7.39 : ℝ) ≤ Real.exp (-(2 : ℝ) ^ 2 / 2) := by
      have h2 : -(2 : ℝ) ^ 2 / 2 = -2 := by norm_num
      rw [h2]
      have hmul : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-2)]
    nlinarith
  have hden : √((2 : ℝ) ^ 2 + 4) + 2 ≤ (4.83 : ℝ) := by
    have h8 : √((2 : ℝ) ^ 2 + 4) ≤ (2.83 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hfrac : (0.022 : ℝ) ≤ 2 * gaussianPDFReal 0 1 2 / (√((2 : ℝ) ^ 2 + 4) + 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma gaussianReal_abs_ge_three_halves_ge :
    (0.128 : ℝ) ≤ (gaussianReal 0 1).real {t : ℝ | (3 / 2 : ℝ) ≤ |t|} := by
  refine le_trans ?_ (gaussianReal_abs_ge_tail (by norm_num : (0 : ℝ) ≤ 3 / 2))
  have hkom := (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (3 / 2)).le
  have hpdf : (0.128 : ℝ) ≤ gaussianPDFReal 0 1 (3 / 2) := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have hpi := inv_sqrt_two_pi_ge_3988
    have hexp1 : Real.exp 1 ≤ 2.719 := by linarith [Real.exp_one_lt_d9]
    have hexp_eig : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have hm : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
      have hprod : Real.exp (1 / 8 : ℝ) * Real.exp (-1 / 8 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 8 : ℝ)]
    have hexp98 : Real.exp (9 / 8 : ℝ) ≤ 3.11 := by
      have hsum : (9 / 8 : ℝ) = 1 + 1 / 8 := by norm_num
      rw [hsum, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 8 : ℝ)]
    have hexpm98 : (1 / 3.11 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) ^ 2 / 2) := by
      have h98 : -(3 / 2 : ℝ) ^ 2 / 2 = -(9 / 8 : ℝ) := by norm_num
      rw [h98]
      have hmul : Real.exp (9 / 8 : ℝ) * Real.exp (-(9 / 8 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-(9 / 8 : ℝ))]
    nlinarith
  have hden : √((3 / 2 : ℝ) ^ 2 + 4) + 3 / 2 = 4 := by
    have hsq : √((3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 := by
      rw [show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  rw [hden] at hkom
  linarith

/-- **Gaussian Distance Concentration Away from $[-1, 1]^n$**:
$\gamma_n(\{x \in \mathbb{R}^n : \mathrm{dist}(x, [-1, 1]^n) < \frac{1}{5}\sqrt{n}\}) \le
\exp(-n / 800)$ for all $n \in \mathbb{N}$. -/
theorem stdGaussian_infDist_stdCube_lt_le (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x | infDist x (stdCube n) < (1 / 5 : ℝ) * √(n : ℝ)} ≤
      Real.exp (-(n : ℝ) / 800) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · let μi : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let πμ : Measure (Fin n → ℝ) := Measure.pi μi
    have hmap_pi : πμ.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      map_pi_eq_stdGaussian
    let A15 : Set ℝ := {s : ℝ | (3 / 2 : ℝ) ≤ |s|}
    let A2 : Set ℝ := {s : ℝ | 2 ≤ |s|}
    have hm_A15 : MeasurableSet A15 := (isClosed_le continuous_const continuous_abs).measurableSet
    have hm_A2 : MeasurableSet A2 := (isClosed_le continuous_const continuous_abs).measurableSet
    let step1D : ℝ → ℝ := fun s ↦
      (1 / 4 : ℝ) * A15.indicator (fun _ ↦ (1 : ℝ)) s +
      (3 / 4 : ℝ) * A2.indicator (fun _ ↦ (1 : ℝ)) s
    have hstep_meas : Measurable step1D :=
      (measurable_const.mul (measurable_const.indicator hm_A15)).add
        (measurable_const.mul (measurable_const.indicator hm_A2))
    have hstep_bounds : ∀ s : ℝ, 0 ≤ step1D s ∧ step1D s ≤ 1 := fun s ↦ by
      dsimp only [step1D]
      by_cases h1 : s ∈ A15 <;> by_cases h2 : s ∈ A2 <;> simp [h1, h2] <;> norm_num
    let score : (Fin n → ℝ) → ℝ := fun w ↦ ∑ i : Fin n, step1D (w i)
    have hscore_meas : Measurable score :=
      Finset.measurable_sum _ fun i _ ↦ hstep_meas.comp (measurable_pi_apply i)
    have hbd : HasBoundedDifferences score (fun _ : Fin n ↦ (1 : ℝ)) := by
      refine hasBoundedDifferences_iff_update.mpr fun i w val ↦ ?_
      dsimp only [score]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hsame : ∑ j ∈ Finset.univ.erase i, step1D (Function.update w i val j) =
          ∑ j ∈ Finset.univ.erase i, step1D (w j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsame, Function.update_self, add_sub_add_right_eq_sub]
      have hb1 := hstep_bounds (w i)
      have hb2 := hstep_bounds val
      rw [abs_le]; constructor <;> linarith
    have hmean_ge : (13 / 200 : ℝ) * (n : ℝ) ≤ ∫ w, score w ∂πμ := by
      have hint_term : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ ↦ step1D (w i)) πμ := fun i ↦ by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (hstep_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
          (.of_forall fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hstep_bounds (w i)).1]
        exact (hstep_bounds (w i)).2
      dsimp only [score]
      rw [(integrable_and_integral_finset_sum πμ Finset.univ (fun i _ ↦ hint_term i)).2]
      have h1D_ge : (13 / 200 : ℝ) ≤ ∫ s, step1D s ∂gaussianReal 0 1 := by
        have hi15 : Integrable (A15.indicator (fun _ ↦ (1 : ℝ))) (gaussianReal 0 1) :=
          (integrable_const (1 : ℝ)).indicator hm_A15
        have hi2 : Integrable (A2.indicator (fun _ ↦ (1 : ℝ))) (gaussianReal 0 1) :=
          (integrable_const (1 : ℝ)).indicator hm_A2
        dsimp only [step1D]
        rw [integral_add (hi15.const_mul _) (hi2.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_indicator hm_A15, integral_indicator hm_A2,
          setIntegral_const, setIntegral_const]
        simp only [smul_eq_mul, mul_one]
        linarith [gaussianReal_abs_ge_three_halves_ge, gaussianReal_abs_ge_two_ge]
      have hmarg : ∀ i : Fin n,
          (∫ w, step1D (w i) ∂πμ) = ∫ s, step1D s ∂gaussianReal 0 1 := fun i ↦ by
        have hmp := MeasureTheory.measurePreserving_eval μi i
        dsimp only [μi] at hmp
        rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
          hstep_meas.aestronglyMeasurable]
      simp_rw [hmarg]
      calc (13 / 200 : ℝ) * (n : ℝ)
          = ∑ _i : Fin n, (13 / 200 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ _i : Fin n, ∫ s, step1D s ∂gaussianReal 0 1 :=
            Finset.sum_le_sum fun _ _ ↦ h1D_ge
    have hdist_ge : ∀ w : Fin n → ℝ,
        √(score w) ≤ infDist (WithLp.toLp 2 w) (stdCube n) := fun w ↦ by
      refine (le_infDist ⟨0, zero_mem_stdCube n⟩).mpr fun y hy ↦ ?_
      rw [dist_eq_norm]
      have hsq : score w ≤ ‖WithLp.toLp 2 w - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        have hy1 : |y.ofLp i| ≤ 1 := hy i
        have htri := abs_sub_abs_le_abs_sub (w i) (y.ofLp i)
        dsimp only [step1D, PiLp.sub_apply]
        by_cases h2 : w i ∈ A2
        · have hw2 : 2 ≤ |w i| := h2
          have h15 : w i ∈ A15 := show (3 / 2 : ℝ) ≤ |w i| by linarith
          rw [Set.indicator_of_mem h15, Set.indicator_of_mem h2]
          have hd : 1 ≤ |w i - y.ofLp i| := by linarith
          nlinarith [sq_abs (w i - y.ofLp i)]
        · by_cases h15 : w i ∈ A15
          · have hw15 : (3 / 2 : ℝ) ≤ |w i| := h15
            rw [Set.indicator_of_mem h15, Set.indicator_of_notMem h2]
            have hd : (1 / 2 : ℝ) ≤ |w i - y.ofLp i| := by linarith
            nlinarith [sq_abs (w i - y.ofLp i)]
          · rw [Set.indicator_of_notMem h15, Set.indicator_of_notMem h2]
            linarith [sq_nonneg (w i - y.ofLp i)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hsub_ev : (WithLp.toLp 2) ⁻¹' {x : EuclideanSpace ℝ (Fin n) |
        infDist x (stdCube n) < (1 / 5 : ℝ) * √(n : ℝ)} ⊆
        {w : Fin n → ℝ | score w - ∫ z, score z ∂πμ ≤ -((n : ℝ) / 40)} := by
      intro w hw
      simp only [mem_preimage, Set.mem_ofPred_eq] at hw ⊢
      have hlt_sq : score w < (n : ℝ) / 25 := by
        have h1 : √(score w) < (1 / 5 : ℝ) * √(n : ℝ) := (hdist_ge w).trans_lt hw
        have hscore_nn : 0 ≤ score w := Finset.sum_nonneg fun i _ ↦ (hstep_bounds (w i)).1
        have hsq_lt : (√(score w)) ^ 2 < ((1 / 5 : ℝ) * √(n : ℝ)) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (by positivity)]; exact h1)
        rw [Real.sq_sqrt hscore_nn, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq_lt
        linarith
      linarith
    have hmeas_ev : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
        infDist x (stdCube n) < (1 / 5 : ℝ) * √(n : ℝ)} :=
      (isOpen_lt (continuous_infDist_pt (stdCube n)) continuous_const).measurableSet
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hexp_eq : -2 * ((n : ℝ) / 40) ^ 2 / (∑ _i : Fin n, (1 : ℝ) ^ 2) = -(n : ℝ) / 800 := by
      simp only [one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hnR.ne']; ring
    calc (stdGaussian (EuclideanSpace ℝ (Fin n))).real
            {x | infDist x (stdCube n) < (1 / 5 : ℝ) * √(n : ℝ)}
        = πμ.real ((WithLp.toLp 2) ⁻¹' {x | infDist x (stdCube n) < (1 / 5 : ℝ) * √(n : ℝ)}) := by
            let toLpCLM : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
              LinearMap.toContinuousLinearMap
                { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
            have hm_tolp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
              toLpCLM.continuous.measurable
            rw [← hmap_pi, measureReal_def, measureReal_def, Measure.map_apply hm_tolp hmeas_ev]
      _ ≤ πμ.real {w | score w - ∫ z, score z ∂πμ ≤ -((n : ℝ) / 40)} :=
            measureReal_mono hsub_ev
      _ ≤ Real.exp (-2 * ((n : ℝ) / 40) ^ 2 / ∑ _i : Fin n, (1 : ℝ) ^ 2) :=
            hbd.measureReal_sub_integral_le_neg_le μi hscore_meas (by positivity)
      _ = Real.exp (-(n : ℝ) / 800) := by rw [hexp_eq]

end EntropyAndCubeDistance

end ProbabilityTheory

end
