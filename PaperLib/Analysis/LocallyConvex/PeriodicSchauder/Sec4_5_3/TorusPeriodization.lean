/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.TorusStage
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Twisted Monogenic Periodization, Exact Telescoping Primitive, and Cutoff Density on Torus Stages

This module develops monogenic periodization and approximation on the smooth torus-times-line
exponentially decaying Schwartz stages `TorusExpSchwartz d I` and their twisted periodic quotients
`TorusPeriodicSmooth d θ a`:

1. **Smooth periodic partition of unity (`exists_smooth_periodic_partition_of_unity`)**:
   for every $a > 0$, a smooth compactly supported $\chi : \mathbb{R} \to \mathbb{R}$ satisfying
   $\sum_{n \in \mathbb{Z}} \chi(t + n a) = 1$.
2. **Twisted monogenic periodization (`TorusExpSchwartz.periodizeCLM`)**:
   for any $I \subseteq \mathbb{R}$ with $0 \in I$ and $a > 0$, the continuous linear operator
   $$(\Phi_{\theta,a} F)(x, t) = \sum_{k \in \mathbb{Z}} F(x + k\theta, t + ka)$$
   from `TorusExpSchwartz d I` to `TorusPeriodicSmooth d θ a`, vanishing on the range of the
   twisted difference operator $P_{\theta,a}$ (`TorusExpSchwartz.periodizeCLM_diffOpCLM`).
3. **Smooth compactly supported window right inverse (`TorusExpSchwartz.mulWindowCLM`)**:
   multiplying by $\chi(t)$ maps `TorusPeriodicSmooth d θ a` continuously into
   `TorusExpSchwartz d I` for every $I \subseteq \mathbb{R}$ (in particular $I = \mathbb{R}$) and
   satisfies $\Phi_{\theta,a} \circ M_\chi = \mathrm{id}$
   (`TorusExpSchwartz.periodizeCLM_mulWindowCLM_eq_id`).
4. **Exact telescoping primitive on $\ker(\Phi_{\theta,a})$
   (`TorusExpSchwartz.exists_diffOp_eq_of_periodize_eq_zero`)**:
   for any $I \subseteq \mathbb{R}$ with $0 \in I$ (covering open intervals $I \ni 0$,
   $I = \mathbb{R}$, and $I = \{0\}$ uniformly), every $F \in \ker(\Phi_{\theta,a})$ satisfies
   $F = P_{\theta,a}(G)$ for $G \in \text{TorusExpSchwartz } d\;I$ given by
   $G(x, t) = \sum_{k=0}^\infty F(x + k\theta, t + ka) = -\sum_{k=1}^\infty F(x - k\theta, t - ka)$.
5. **Cutoff density (`TorusExpSchwartz.denseRange_inclCLM_univ`)**:
   smooth dilated bump cutoffs prove density of `TorusExpSchwartz d Set.univ` in
   `TorusExpSchwartz d I` for every $I \subseteq \mathbb{R}$.

## Main declarations

* `exists_smooth_periodic_partition_of_unity`
* `TorusExpSchwartz.summable_shift_iteratedFDeriv`, `TorusExpSchwartz.summable_shift`,
  `TorusExpSchwartz.contDiff_periodizeFun`
* `TorusExpSchwartz.periodizeCLM`, `TorusExpSchwartz.periodizeCLM_apply`,
  `TorusExpSchwartz.periodizeCLM_diffOpCLM`
* `TorusExpSchwartz.mulWindowCLM`, `TorusExpSchwartz.mulWindowCLM_apply`,
  `TorusExpSchwartz.periodizeCLM_mulWindowCLM_eq_id`
* `TorusExpSchwartz.exists_diffOp_eq_of_periodize_eq_zero`
* `TorusExpSchwartz.denseRange_inclCLM_univ`

## Source correspondence

* Section 4.5.1, Appendix D.1.7, and Corollary 4.5.3.1 (smooth torus-times-line stages):
  monogenic periodization, continuous linear right inverse, exact kernel-range identification,
  and density of entire exponentially decaying functions.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal Real

namespace PeriodicSchauder

/-! ### 1. Open-set termwise smooth series and smooth periodic partition of unity -/

/-- Open-set `contDiffOn_tsum` with termwise `iteratedFDeriv` identity for an arbitrary index type
`α`: a series of `C^∞` functions with uniform summable bounds on `iteratedFDeriv` over an open
preconnected set `s` is `C^∞` on `s` and differentiates term-by-term on `s`. -/
private theorem contDiffOn_tsum_and_iteratedFDeriv {α E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) (hconn : IsPreconnected s) {x₀ : E} (hx₀ : x₀ ∈ s)
    {f : α → E → F} {v : ℕ → α → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hv : ∀ k : ℕ, Summable (v k))
    (hbound : ∀ k i, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑' i, f i x) s ∧
    ∀ k : ℕ, ∀ x ∈ s,
      iteratedFDeriv ℝ k (fun y ↦ ∑' i, f i y) x = ∑' i, iteratedFDeriv ℝ k (f i) x := by
  have hfd_sum : ∀ (k : ℕ), ∀ x ∈ s,
      HasFDerivAt (fun y ↦ ∑' i, iteratedFDeriv ℝ k (f i) y)
        (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (f i)) x) x := fun k x hx ↦
    hasFDerivAt_tsum_of_isPreconnected (hv (k + 1)) hs hconn
      (fun i y _ ↦ ((hf i).differentiable_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top k)).differentiableAt.hasFDerivAt)
      (fun i y hy ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact hbound (k + 1) i y hy)
      hx₀ (.of_norm_bounded (hv k) fun i ↦ hbound k i x₀ hx₀) hx
  have hiter : ∀ k : ℕ, ∀ x ∈ s,
      iteratedFDeriv ℝ k (fun y ↦ ∑' i, f i y) x = ∑' i, iteratedFDeriv ℝ k (f i) x := by
    intro k
    induction k with
    | zero =>
      intro x _
      simp_rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro x hx
      have hev : (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ ∑' i, f i z) y) =ᶠ[𝓝 x]
          fun y ↦ ∑' i, iteratedFDeriv ℝ k (f i) y := by
        filter_upwards [hs.mem_nhds hx] with y hy using ih y hy
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        ((hfd_sum k x hx).congr_of_eventuallyEq hev).fderiv]
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F)
        |>.symm.toContinuousLinearEquiv.map_tsum
  refine ⟨?_, hiter⟩
  rw [contDiffOn_iff_continuousOn_differentiableOn hs.uniqueDiffOn]
  refine ⟨fun m _ ↦ ?_, fun m _ ↦ ?_⟩
  · refine ((continuousOn_tsum (fun i ↦
        ((hf i).continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn)
      (hv m) (fun i x hx ↦ hbound m i x hx)).congr fun x hx ↦ hiter m x hx).congr
      fun x hx ↦ iteratedFDerivWithin_of_isOpen m hs hx
  · refine DifferentiableOn.congr (fun x hx ↦ ?_) fun x hx ↦ iteratedFDerivWithin_of_isOpen m hs hx
    have hev : (fun y ↦ iteratedFDeriv ℝ m (fun z ↦ ∑' i, f i z) y) =ᶠ[𝓝 x]
        fun y ↦ ∑' i, iteratedFDeriv ℝ m (f i) y := by
      filter_upwards [hs.mem_nhds hx] with y hy using hiter m y hy
    exact ((hfd_sum m x hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

/-- Constructive smooth compactly supported partition of unity for the additive shift
$t \mapsto t + a$ ($a > 0$): there exists $\chi \in C_c^\infty(\mathbb{R}, \mathbb{R})$ such that
$\sum_{n \in \mathbb{Z}} \chi(t + n a) = 1$ for every $t \in \mathbb{R}$. -/
theorem exists_smooth_periodic_partition_of_unity {a : ℝ} (ha : 0 < a) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ t : ℝ, 0 ≤ χ t) ∧
      (∀ t : ℝ, Summable (fun n : ℤ ↦ χ (t + n * a)) ∧
        ∑' n : ℤ, χ (t + n * a) = 1) := by
  let β : ContDiffBump (0 : ℝ) := ⟨a, 2 * a, ha, by linarith⟩
  have hβ_smooth : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  have hβ_supp : HasCompactSupport (β : ℝ → ℝ) := β.hasCompactSupport
  have hβ_nonneg : ∀ t : ℝ, 0 ≤ β t := fun t ↦ β.nonneg
  have hβ_zero : ∀ t : ℝ, 2 * a ≤ |t| → β t = 0 := fun t ht ↦ by
    apply β.zero_of_le_dist
    simpa [Real.dist_eq, β] using ht
  have hβ_one : ∀ t : ℝ, |t| ≤ a → β t = 1 := fun t ht ↦ by
    apply β.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq, β] using ht
  let S : ℝ → ℝ := fun t ↦ ∑' n : ℤ, β (t + n * a)
  have hlocal : ∀ t₀ : ℝ, ∃ F : Finset ℤ, ∀ᶠ t in 𝓝 t₀, ∀ n ∉ F, β (t + n * a) = 0 := by
    intro t₀
    let R : ℝ := |t₀| + 1 + 2 * a
    let N : ℕ := Nat.ceil (R / a) + 1
    refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), ?_⟩
    filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht n hn
    apply hβ_zero
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have hdist : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have := abs_add_le (t - t₀) t₀
      simp only [sub_add_cancel] at this
      linarith
    have hn_gt : (N : ℝ) < |(n : ℝ)| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with hlo | hhi
      · have : (N : ℝ) < -(n : ℝ) := by exact_mod_cast Int.lt_neg_of_lt_neg (by omega)
        have hneg : (n : ℝ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        rw [abs_of_neg hneg]; linarith
      · have : (N : ℝ) < (n : ℝ) := by exact_mod_cast hhi
        have hpos : 0 < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
        rw [abs_of_pos hpos]; exact this
    have hNa : R < (N : ℝ) * a := by
      have hceil : R / a ≤ (Nat.ceil (R / a) : ℝ) := Nat.le_ceil (R / a)
      have hN' : (Nat.ceil (R / a) : ℝ) + 1 = (N : ℝ) := by dsimp only [N]; push_cast; ring
      have hmul := (div_le_iff₀ ha).mp hceil
      nlinarith
    have htri : |(n : ℝ)| * a - |t| ≤ |t + (n : ℝ) * a| := by
      have h1 : |(n : ℝ) * a| - |t| ≤ |(n : ℝ) * a + t| := abs_sub_abs_le_abs_add _ _
      rw [add_comm, abs_mul, abs_of_pos ha] at h1
      exact h1
    nlinarith
  have hS_summable : ∀ t : ℝ, Summable (fun n : ℤ ↦ β (t + n * a)) := fun t ↦ by
    obtain ⟨F, hF⟩ := hlocal t
    exact summable_of_ne_finset_zero hF.self_of_nhds
  have hS_smooth : ContDiff ℝ ∞ S := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    obtain ⟨F, hF⟩ := hlocal t₀
    have hev : S =ᶠ[𝓝 t₀] fun t ↦ ∑ n ∈ F, β (t + n * a) := by
      filter_upwards [hF] with t ht
      exact tsum_eq_sum ht
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact ContDiffAt.sum fun n _ ↦
      (hβ_smooth.comp (contDiff_id.add contDiff_const)).contDiffAt
  have hS_pos : ∀ t : ℝ, 1 ≤ S t := fun t ↦ by
    let k : ℤ := -⌊t / a⌋
    have hk_abs : |t + k * a| ≤ a := by
      have hlo : (⌊t / a⌋ : ℝ) ≤ t / a := Int.floor_le (t / a)
      have hhi : t / a < (⌊t / a⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / a)
      have h1 : 0 ≤ t + k * a := by
        dsimp only [k]; push_cast
        have := (le_div_iff₀ ha).mp hlo; linarith
      have h2 : t + k * a ≤ a := by
        dsimp only [k]; push_cast
        have := (div_lt_iff₀ ha).mp hhi; linarith
      rw [abs_of_nonneg h1]; exact h2
    calc (1 : ℝ) = β (t + k * a) := (hβ_one _ hk_abs).symm
      _ ≤ ∑' n : ℤ, β (t + n * a) :=
        (hS_summable t).le_tsum k fun m _ ↦ hβ_nonneg _
  have hS_per : Function.Periodic S a := fun t ↦ by
    dsimp only [S]
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun n : ℤ ↦ β (t + n * a)]
    congr 1 with n
    change β (t + a + (n : ℝ) * a) = β (t + ((n + 1 : ℤ) : ℝ) * a)
    push_cast
    congr 1; ring
  let χ : ℝ → ℝ := fun t ↦ β t / S t
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    hβ_smooth.div hS_smooth fun t ↦ by linarith [hS_pos t]
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact hβ_supp fun t ht ↦ ?_
    refine subset_tsupport _ ?_
    intro h0
    exact ht (by simp [χ, h0])
  refine ⟨χ, hχ_smooth, hχ_supp, fun t ↦ div_nonneg (hβ_nonneg t) (by linarith [hS_pos t]),
    fun t ↦ ?_⟩
  have hS_eq : ∀ n : ℤ, S (t + n * a) = S t := fun n ↦ by
    simpa [add_comm] using hS_per.int_mul n t
  have hχ_eq : (fun n : ℤ ↦ χ (t + n * a)) = fun n : ℤ ↦ β (t + n * a) / S t := by
    funext n; simp [χ, hS_eq n]
  rw [hχ_eq]
  refine ⟨(hS_summable t).div_const (S t), ?_⟩
  rw [tsum_div_const]
  exact div_self (by linarith [hS_pos t])

/-! ### 2. Twisted monogenic periodization and smooth right inverse -/

namespace TorusExpSchwartz

variable {d : ℕ} {I : Set ℝ} {θ : Fin d → ℝ} {a : ℝ}

/-- Local summability of derivatives along the twisted lattice $\mathbb{Z} \cdot (\theta, a)$ for
any $F \in \text{TorusExpSchwartz } d\;I$ when $0 \in I$ and $a > 0$. -/
theorem summable_shift_iteratedFDeriv (h0 : (0 : ℝ) ∈ I) (ha : 0 < a)
    (F : TorusExpSchwartz d I) (n : ℕ) (p : (Fin d → ℝ) × ℝ) :
    Summable (fun k : ℤ ↦ iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a)) := by
  obtain ⟨B, _, hB⟩ := exists_uniform_bound_tsum_inv_sq_shift ha
  refine Summable.of_norm_bounded (g := fun k : ℤ ↦
      seminorm ⟨0, h0⟩ 2 n F * ((1 + |p.2 + k * a|) ^ 2)⁻¹)
    ((hB p.2).1.mul_left _) fun k ↦ ?_
  have hle := le_seminorm ⟨0, h0⟩ 2 n F (p.1 + (k : ℝ) • θ, p.2 + k * a)
  simp only [zero_mul, Real.exp_zero, one_mul] at hle
  have hpos : 0 < (1 + |p.2 + k * a|) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith [mul_comm ((1 + |p.2 + k * a|) ^ 2)
    ‖iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a)‖]

/-- Pointwise summability of $k \mapsto F(x + k\theta, t + k a)$ when $0 \in I$ and $a > 0$. -/
theorem summable_shift (h0 : (0 : ℝ) ∈ I) (ha : 0 < a)
    (F : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    Summable (fun k : ℤ ↦ F (p.1 + (k : ℝ) • θ, p.2 + k * a)) := by
  obtain ⟨B, _, hB⟩ := exists_uniform_bound_tsum_inv_sq_shift ha
  refine Summable.of_norm_bounded (g := fun k : ℤ ↦
      seminorm ⟨0, h0⟩ 2 0 F * ((1 + |p.2 + k * a|) ^ 2)⁻¹)
    ((hB p.2).1.mul_left _) fun k ↦ ?_
  have hle := le_seminorm ⟨0, h0⟩ 2 0 F (p.1 + (k : ℝ) • θ, p.2 + k * a)
  simp only [zero_mul, Real.exp_zero, one_mul, norm_iteratedFDeriv_zero] at hle
  have hpos : 0 < (1 + |p.2 + k * a|) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith [mul_comm ((1 + |p.2 + k * a|) ^ 2) ‖F (p.1 + (k : ℝ) • θ, p.2 + k * a)‖]

/-- Smoothness and derivative-series formula for the twisted periodization
$(x, t) \mapsto \sum_{k \in \mathbb{Z}} F(x + k\theta, t + ka)$ when $0 \in I$ and $a > 0$. -/
theorem contDiff_periodizeFun (h0 : (0 : ℝ) ∈ I) (ha : 0 < a)
    (F : TorusExpSchwartz d I) :
    ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦
      ∑' k : ℤ, F (p.1 + (k : ℝ) • θ, p.2 + k * a)) ∧
    ∀ (n : ℕ) (p : (Fin d → ℝ) × ℝ),
      iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦
        ∑' k : ℤ, F (q.1 + (k : ℝ) • θ, q.2 + k * a)) p =
      ∑' k : ℤ, iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a) := by
  have hloc : ∀ R : ℝ, 0 < R →
      ∀ (m : ℕ), ∃ u : ℤ → ℝ, Summable u ∧
        ∀ (k : ℤ) (q : (Fin d → ℝ) × ℝ), |q.2| < R →
          ‖iteratedFDeriv ℝ m (fun r : (Fin d → ℝ) × ℝ ↦
            F (r.1 + (k : ℝ) • θ, r.2 + k * a)) q‖ ≤ u k := by
    intro R hR m
    let C : ℝ := seminorm ⟨0, h0⟩ 2 m F * (1 + R) ^ 2
    refine ⟨fun k : ℤ ↦ C * ((1 + |(k : ℝ)| * a) ^ 2)⁻¹,
      (summable_inv_one_add_int_mul_sq ha).mul_left C, fun k q hq ↦ ?_⟩
    have hderiv : iteratedFDeriv ℝ m (fun r : (Fin d → ℝ) × ℝ ↦
          F (r + ((k : ℝ) • θ, k * a))) q =
        iteratedFDeriv ℝ m F (q + ((k : ℝ) • θ, k * a)) :=
      iteratedFDeriv_comp_add_right m ((k : ℝ) • θ, k * a) q
    change ‖iteratedFDeriv ℝ m (fun r : (Fin d → ℝ) × ℝ ↦
      F (r + ((k : ℝ) • θ, k * a))) q‖ ≤ _
    rw [hderiv]
    have hpeet : 1 + |(k : ℝ)| * a ≤ (1 + R) * (1 + |q.2 + k * a|) := by
      have h1 := one_add_abs_le_mul_shift ((k : ℝ) * a) q.2
      rw [abs_mul, abs_of_pos ha, add_comm ((k : ℝ) * a) q.2] at h1
      exact h1.trans (by gcongr)
    have hle := le_seminorm ⟨0, h0⟩ 2 m F (q + ((k : ℝ) • θ, k * a))
    simp only [zero_mul, Real.exp_zero, one_mul, Prod.snd_add] at hle
    have hpos1 : 0 < (1 + |q.2 + k * a|) ^ 2 := by positivity
    have hpos2 : 0 < (1 + |(k : ℝ)| * a) ^ 2 := by positivity
    have hsq : (1 + |(k : ℝ)| * a) ^ 2 ≤ (1 + R) ^ 2 * (1 + |q.2 + k * a|) ^ 2 := by
      calc (1 + |(k : ℝ)| * a) ^ 2
          ≤ ((1 + R) * (1 + |q.2 + k * a|)) ^ 2 := by gcongr
        _ = (1 + R) ^ 2 * (1 + |q.2 + k * a|) ^ 2 := by ring
    have hnorm : ‖iteratedFDeriv ℝ m F (q + ((k : ℝ) • θ, k * a))‖ ≤
        seminorm ⟨0, h0⟩ 2 m F * ((1 + |q.2 + k * a|) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos1]
      linarith [mul_comm ((1 + |q.2 + k * a|) ^ 2)
        ‖iteratedFDeriv ℝ m F (q + ((k : ℝ) • θ, k * a))‖]
    have hinv : ((1 + |q.2 + k * a|) ^ 2)⁻¹ ≤
        (1 + R) ^ 2 * ((1 + |(k : ℝ)| * a) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos2]
      have hmul := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr hpos1).le
      have hsimp : ((1 + |q.2 + k * a|) ^ 2)⁻¹ * ((1 + R) ^ 2 * (1 + |q.2 + k * a|) ^ 2) =
          (1 + R) ^ 2 := by field_simp [hpos1.ne']
      linarith
    calc ‖iteratedFDeriv ℝ m F (q + ((k : ℝ) • θ, k * a))‖
        ≤ seminorm ⟨0, h0⟩ 2 m F * ((1 + |q.2 + k * a|) ^ 2)⁻¹ := hnorm
      _ ≤ seminorm ⟨0, h0⟩ 2 m F * ((1 + R) ^ 2 * ((1 + |(k : ℝ)| * a) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (apply_nonneg _ _)
      _ = C * ((1 + |(k : ℝ)| * a) ^ 2)⁻¹ := by dsimp only [C]; ring
  have hstrip : ∀ R : ℝ, 0 < R →
      let U : Set ((Fin d → ℝ) × ℝ) := Set.univ ×ˢ Set.Ioo (-R) R
      ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦
        ∑' k : ℤ, F (p.1 + (k : ℝ) • θ, p.2 + k * a)) U ∧
      ∀ (n : ℕ) (p : (Fin d → ℝ) × ℝ), p ∈ U →
        iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦
          ∑' k : ℤ, F (q.1 + (k : ℝ) • θ, q.2 + k * a)) p =
        ∑' k : ℤ, iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a) := by
    intro R hR U
    have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
    have hU_conn : IsPreconnected U := isPreconnected_univ.prod isPreconnected_Ioo
    have h0U : (0, (0 : ℝ)) ∈ U := ⟨trivial, by linarith, hR⟩
    choose u hu_sum hu_bd using hloc R hR
    obtain ⟨hcd, hifd⟩ := contDiffOn_tsum_and_iteratedFDeriv hU_open hU_conn h0U
      (fun k : ℤ ↦ F.contDiff.comp
        ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))) hu_sum
      (fun m k q hq ↦ hu_bd m k q (abs_lt.mpr hq.2))
    refine ⟨hcd, fun n p hp ↦ ?_⟩
    change iteratedFDeriv ℝ n
      (fun y : (Fin d → ℝ) × ℝ ↦
        ∑' i : ℤ, ((F : (Fin d → ℝ) × ℝ → ℂ) ∘ fun q ↦ (q.1 + (i : ℝ) • θ, q.2 + i * a)) y) p = _
    rw [hifd n p hp]
    refine congrArg tsum (funext fun k : ℤ ↦ ?_)
    have hfun : ((F : (Fin d → ℝ) × ℝ → ℂ) ∘ fun q ↦ (q.1 + (k : ℝ) • θ, q.2 + k * a)) =
        fun q : (Fin d → ℝ) × ℝ ↦ F (q + ((k : ℝ) • θ, k * a)) := rfl
    rw [hfun]
    exact iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := (F : (Fin d → ℝ) × ℝ → ℂ))
      n ((k : ℝ) • θ, k * a) p
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro p
    let R : ℝ := |p.2| + 1
    have hR : 0 < R := by positivity
    have hU_open : IsOpen (Set.univ ×ˢ Set.Ioo (-R) R : Set ((Fin d → ℝ) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hp : p ∈ (Set.univ ×ˢ Set.Ioo (-R) R : Set ((Fin d → ℝ) × ℝ)) :=
      ⟨trivial, abs_lt.mp (by dsimp only [R]; linarith)⟩
    exact (hstrip R hR).1.contDiffAt (hU_open.mem_nhds hp)
  · intro n p
    let R : ℝ := |p.2| + 1
    have hR : 0 < R := by positivity
    have hp : p ∈ (Set.univ ×ˢ Set.Ioo (-R) R : Set ((Fin d → ℝ) × ℝ)) :=
      ⟨trivial, abs_lt.mp (by dsimp only [R]; linarith)⟩
    exact (hstrip R hR).2 n p hp

/-- The twisted monogenic periodization operator
$(\Phi_{\theta,a} F)(x, t) = \sum_{k \in \mathbb{Z}} F(x + k\theta, t + ka)$
as a continuous linear map `TorusExpSchwartz d I →L[ℂ] TorusPeriodicSmooth d θ a`
whenever $0 \in I$ and $a > 0$. -/
def periodizeCLM [Fact (0 < a)] (h0 : (0 : ℝ) ∈ I) :
    TorusExpSchwartz d I →L[ℂ] TorusPeriodicSmooth d θ a :=
  have ha : 0 < a := Fact.out
  let L : TorusExpSchwartz d I →ₗ[ℂ] TorusPeriodicSmooth d θ a :=
    { toFun F :=
        { toFun := fun p ↦ ∑' k : ℤ, F (p.1 + (k : ℝ) • θ, p.2 + k * a)
          smooth' := (contDiff_periodizeFun (θ := θ) h0 ha F).1
          torusPeriodic' := fun x m t ↦ by
            congr 1 with k
            have heq : x + (fun i ↦ (m i : ℝ)) + (k : ℝ) • θ =
                (x + (k : ℝ) • θ) + fun i ↦ (m i : ℝ) := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [heq]
            exact F.torusPeriodic (x + (k : ℝ) • θ) m (t + k * a)
          shiftPeriodic' := fun x t ↦ by
            rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun k : ℤ ↦
              F (x + (k : ℝ) • θ, t + k * a)]
            congr 1 with k
            have h1 : x + θ + (k : ℝ) • θ = x + ((k + 1 : ℤ) : ℝ) • θ := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
            have h2 : t + a + (k : ℝ) * a = t + ((k + 1 : ℤ) : ℝ) * a := by
              push_cast; ring
            change F (x + θ + (k : ℝ) • θ, t + a + (k : ℝ) * a) =
              F (x + ((k + 1 : ℤ) : ℝ) • θ, t + ((k + 1 : ℤ) : ℝ) * a)
            rw [h1, h2] }
      map_add' F G := by
        ext p
        exact (summable_shift (θ := θ) h0 ha F p).tsum_add (summable_shift (θ := θ) h0 ha G p)
      map_smul' c F := by
        ext p
        change (∑' k : ℤ, c * F (p.1 + (k : ℝ) • θ, p.2 + k * a)) =
          c * ∑' k : ℤ, F (p.1 + (k : ℝ) • θ, p.2 + k * a)
        exact tsum_mul_left }
  { toLinearMap := L
    cont := by
      obtain ⟨B, hB_nn, hB⟩ := exists_uniform_bound_tsum_inv_sq_shift ha
      refine WithSeminorms.continuous_of_isBounded (withSeminorms d I)
        (TorusPeriodicSmooth.withSeminorms d θ a) L fun n ↦
          ⟨{(⟨0, h0⟩, 2, n)}, ⟨B, hB_nn⟩, ?_⟩
      rw [Finset.sup_singleton]
      intro F
      change TorusPeriodicSmooth.seminormVal n (L F) ≤ B * seminorm ⟨0, h0⟩ 2 n F
      refine TorusPeriodicSmooth.seminormVal_le_bound n (L F) fun p ↦ ?_
      have hderiv := (contDiff_periodizeFun (θ := θ) h0 ha F).2 n p
      change ‖iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦
        ∑' k : ℤ, F (q.1 + (k : ℝ) • θ, q.2 + k * a)) p‖ ≤ B * seminorm ⟨0, h0⟩ 2 n F
      rw [hderiv]
      have hsum_k : Summable (fun k : ℤ ↦
          seminorm ⟨0, h0⟩ 2 n F * ((1 + |p.2 + k * a|) ^ 2)⁻¹) :=
        (hB p.2).1.mul_left _
      have hpt : ∀ k : ℤ, ‖iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a)‖ ≤
          seminorm ⟨0, h0⟩ 2 n F * ((1 + |p.2 + k * a|) ^ 2)⁻¹ := fun k ↦ by
        have hle := le_seminorm ⟨0, h0⟩ 2 n F (p.1 + (k : ℝ) • θ, p.2 + k * a)
        simp only [zero_mul, Real.exp_zero, one_mul] at hle
        have hpos : 0 < (1 + |p.2 + k * a|) ^ 2 := by positivity
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]
        linarith [mul_comm ((1 + |p.2 + k * a|) ^ 2)
          ‖iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a)‖]
      have hsum_norm : Summable (fun k : ℤ ↦
          ‖iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hsum_k
      calc ‖∑' k : ℤ, iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a)‖
          ≤ ∑' k : ℤ, ‖iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a)‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' k : ℤ, seminorm ⟨0, h0⟩ 2 n F * ((1 + |p.2 + k * a|) ^ 2)⁻¹ :=
            hsum_norm.tsum_le_tsum hpt hsum_k
        _ = seminorm ⟨0, h0⟩ 2 n F * ∑' k : ℤ, ((1 + |p.2 + k * a|) ^ 2)⁻¹ := tsum_mul_left
        _ ≤ seminorm ⟨0, h0⟩ 2 n F * B :=
            mul_le_mul_of_nonneg_left (hB p.2).2 (apply_nonneg _ _)
        _ = B * seminorm ⟨0, h0⟩ 2 n F := mul_comm _ _ }

@[simp]
theorem periodizeCLM_apply [Fact (0 < a)] (h0 : (0 : ℝ) ∈ I)
    (F : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    periodizeCLM (θ := θ) (a := a) h0 F p =
      ∑' k : ℤ, F (p.1 + (k : ℝ) • θ, p.2 + k * a) := rfl

/-- Periodization vanishes on the range of the twisted difference operator $P_{\theta,a}$. -/
theorem periodizeCLM_diffOpCLM [Fact (0 < a)] (h0 : (0 : ℝ) ∈ I)
    (F : TorusExpSchwartz d I) :
    periodizeCLM (θ := θ) (a := a) h0 (diffOpCLM θ a F) = 0 := by
  have ha : 0 < a := Fact.out
  ext p
  simp only [periodizeCLM_apply, diffOpCLM_apply, TorusPeriodicSmooth.zero_apply]
  have h1 := summable_shift (θ := θ) h0 ha F p
  have h2 : Summable (fun k : ℤ ↦ F (p.1 + (k : ℝ) • θ + θ, p.2 + k * a + a)) :=
    summable_shift (θ := θ) h0 ha (translateCLM θ a F) p
  rw [h1.tsum_sub h2]
  have hshift : (∑' k : ℤ, F (p.1 + (k : ℝ) • θ + θ, p.2 + k * a + a)) =
      ∑' k : ℤ, F (p.1 + (k : ℝ) • θ, p.2 + k * a) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun k : ℤ ↦ F (p.1 + (k : ℝ) • θ, p.2 + k * a)]
    congr 1 with k
    have hx : p.1 + (k : ℝ) • θ + θ = p.1 + ((k + 1 : ℤ) : ℝ) • θ := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have ht : p.2 + (k : ℝ) * a + a = p.2 + ((k + 1 : ℤ) : ℝ) * a := by
      push_cast; ring
    change F (p.1 + (k : ℝ) • θ + θ, p.2 + (k : ℝ) * a + a) =
      F (p.1 + ((k + 1 : ℤ) : ℝ) • θ, p.2 + ((k + 1 : ℤ) : ℝ) * a)
    rw [hx, ht]
  change (∑' k : ℤ, F (p.1 + (k : ℝ) • θ, p.2 + k * a)) -
    (∑' k : ℤ, F (p.1 + (k : ℝ) • θ + θ, p.2 + k * a + a)) = 0
  rw [hshift, sub_self]

/-- Multiplication by a smooth compactly supported real window $\chi : \mathbb{R} \to \mathbb{R}$
maps `TorusPeriodicSmooth d θ a` continuously into `TorusExpSchwartz d I` for ANY
$I \subseteq \mathbb{R}$ (in particular for $I = \mathbb{R}$, i.e., $\mathcal{S}_E$). -/
def mulWindowCLM [Fact (0 < a)] {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) :
    TorusPeriodicSmooth d θ a →L[ℂ] TorusExpSchwartz d I :=
  have ha : 0 < a := Fact.out
  let χC : ((Fin d → ℝ) × ℝ) → ℂ := fun p ↦ (χ p.2 : ℂ)
  have hχC_smooth : ContDiff ℝ ∞ χC :=
    Complex.ofRealCLM.contDiff.comp (hχ_smooth.comp contDiff_snd)
  have hχC_supp_bound : ∀ (σ : ℝ) (k j : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : (Fin d → ℝ) × ℝ,
        Real.exp (σ * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ j χC p‖ ≤ C := by
    intro σ k j
    let χ1 : ℝ → ℂ := fun t ↦ (χ t : ℂ)
    have hχ1_smooth : ContDiff ℝ ∞ χ1 := Complex.ofRealCLM.contDiff.comp hχ_smooth
    have hχ1_supp : HasCompactSupport χ1 := hχ_supp.comp_left Complex.ofReal_zero
    have hcont : Continuous (fun t : ℝ ↦
        Real.exp (σ * t) * (1 + |t|) ^ k * ‖iteratedFDeriv ℝ j χ1 t‖) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.add continuous_abs).pow k)).mul
        ((hχ1_smooth.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).norm)
    have hsupp : HasCompactSupport (fun t : ℝ ↦
        Real.exp (σ * t) * (1 + |t|) ^ k * ‖iteratedFDeriv ℝ j χ1 t‖) := by
      refine HasCompactSupport.of_support_subset_isCompact hχ1_supp fun t ht ↦ ?_
      by_contra hnt
      have hev : χ1 =ᶠ[𝓝 t] (0 : ℝ → ℂ) := notMem_tsupport_iff_eventuallyEq.mp hnt
      have h0 : iteratedFDeriv ℝ j χ1 t = 0 := by
        rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]; simp
      exact ht (by simp [h0])
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
    refine ⟨max C 0, le_max_right C 0, fun p ↦ ?_⟩
    have hle : ‖iteratedFDeriv ℝ j χC p‖ ≤ ‖iteratedFDeriv ℝ j χ1 p.2‖ :=
      TauCeti.norm_iteratedFDeriv_comp_snd_le (f := χ1) p (i := j)
    calc Real.exp (σ * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ j χC p‖
        ≤ Real.exp (σ * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ j χ1 p.2‖ := by
          gcongr
      _ ≤ ‖Real.exp (σ * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ j χ1 p.2‖‖ :=
          le_abs_self _
      _ ≤ C := hC p.2
      _ ≤ max C 0 := le_max_left C 0
  let L : TorusPeriodicSmooth d θ a →ₗ[ℂ] TorusExpSchwartz d I :=
    { toFun H :=
        { toFun := fun p ↦ χC p * H p
          smooth' := hχC_smooth.mul H.contDiff
          torusPeriodic' := fun x m t ↦ by
            change (χ t : ℂ) * H (x + fun i ↦ (m i : ℝ), t) = (χ t : ℂ) * H (x, t)
            rw [H.torusPeriodic x m t]
          decay' := fun σ k n ↦ by
            choose C hC_nn hC using fun j : ℕ ↦ hχC_supp_bound (σ : ℝ) k j
            refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C j *
                TorusPeriodicSmooth.seminormVal (n - j) H, fun p ↦ ?_⟩
            have hleib := norm_iteratedFDeriv_mul_le hχC_smooth H.contDiff p
              (n := n) (mod_cast le_top)
            calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                  ‖iteratedFDeriv ℝ n (fun q ↦ χC q * H q) p‖
                ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
                    ‖iteratedFDeriv ℝ j χC p‖ * ‖iteratedFDeriv ℝ (n - j) H p‖ := by
                  gcongr
              _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
                    (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ j χC p‖) *
                    ‖iteratedFDeriv ℝ (n - j) H p‖ := by
                  rw [Finset.mul_sum]
                  congr 1 with j; ring
              _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C j *
                    TorusPeriodicSmooth.seminormVal (n - j) H := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  have h1 := hC j p
                  have h2 := TorusPeriodicSmooth.le_seminormVal ha (n - j) H p
                  have hchoose : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
                  calc (n.choose j : ℝ) * (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                        ‖iteratedFDeriv ℝ j χC p‖) * ‖iteratedFDeriv ℝ (n - j) H p‖
                      ≤ (n.choose j : ℝ) * C j * ‖iteratedFDeriv ℝ (n - j) H p‖ := by gcongr
                    _ ≤ (n.choose j : ℝ) * C j *
                        TorusPeriodicSmooth.seminormVal (n - j) H := by
                        gcongr; exact mul_nonneg hchoose (hC_nn j) }
      map_add' H₁ H₂ := by ext p; change χC p * (H₁ p + H₂ p) = χC p * H₁ p + χC p * H₂ p; ring
      map_smul' c H := by ext p; change χC p * (c * H p) = c * (χC p * H p); ring }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (TorusPeriodicSmooth.withSeminorms d θ a)
        (withSeminorms d I) L fun ⟨σ, k, n⟩ ↦ ?_
      choose C hC_nn hC using fun j : ℕ ↦ hχC_supp_bound (σ : ℝ) k j
      let M : ℝ≥0 := ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C j,
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC_nn j)⟩
      refine ⟨Finset.range (n + 1), M, ?_⟩
      intro H
      refine seminorm_le_bound σ k n (L H) fun p ↦ ?_
      have hleib := norm_iteratedFDeriv_mul_le hχC_smooth H.contDiff p (n := n) (mod_cast le_top)
      have hsup_le : ∀ j ∈ Finset.range (n + 1),
          TorusPeriodicSmooth.seminormVal (n - j) H ≤
            ((Finset.range (n + 1)).sup (TorusPeriodicSmooth.seminormFamily d θ a)) H := by
        intro j _
        have hmem : n - j ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n j))
        exact Seminorm.le_def.mp
          (Finset.le_sup (f := TorusPeriodicSmooth.seminormFamily d θ a) hmem) H
      calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ‖iteratedFDeriv ℝ n (fun q ↦ χC q * H q) p‖
          ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j χC p‖ * ‖iteratedFDeriv ℝ (n - j) H p‖ := by gcongr
        _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
              (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ j χC p‖) *
              ‖iteratedFDeriv ℝ (n - j) H p‖ := by
            rw [Finset.mul_sum]; congr 1 with j; ring
        _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C j *
              ((Finset.range (n + 1)).sup (TorusPeriodicSmooth.seminormFamily d θ a)) H := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have h1 := hC j p
            have h2 := (TorusPeriodicSmooth.le_seminormVal ha (n - j) H p).trans (hsup_le j hj)
            have hchoose : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
            calc (n.choose j : ℝ) * (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                  ‖iteratedFDeriv ℝ j χC p‖) * ‖iteratedFDeriv ℝ (n - j) H p‖
                ≤ (n.choose j : ℝ) * C j * ‖iteratedFDeriv ℝ (n - j) H p‖ := by gcongr
              _ ≤ (n.choose j : ℝ) * C j *
                  ((Finset.range (n + 1)).sup (TorusPeriodicSmooth.seminormFamily d θ a)) H := by
                  gcongr; exact mul_nonneg hchoose (hC_nn j)
        _ = (M : ℝ) *
              ((Finset.range (n + 1)).sup (TorusPeriodicSmooth.seminormFamily d θ a)) H := by
            change _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C j) * _
            rw [Finset.sum_mul] }

@[simp]
theorem mulWindowCLM_apply [Fact (0 < a)] {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (H : TorusPeriodicSmooth d θ a) (p : (Fin d → ℝ) × ℝ) :
    mulWindowCLM (I := I) hχ_smooth hχ_supp H p = (χ p.2 : ℂ) * H p := rfl

/-- When $\chi$ is an $a$-periodic partition of unity, `mulWindowCLM` is an exact continuous linear
right inverse to `periodizeCLM`. -/
theorem periodizeCLM_mulWindowCLM_eq_id [Fact (0 < a)] (h0 : (0 : ℝ) ∈ I)
    {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sum : ∀ t : ℝ, Summable (fun k : ℤ ↦ χ (t + k * a)) ∧
      ∑' k : ℤ, χ (t + k * a) = 1)
    (H : TorusPeriodicSmooth d θ a) :
    periodizeCLM (θ := θ) (a := a) h0 (mulWindowCLM (I := I) hχ_smooth hχ_supp H) = H := by
  ext ⟨x, t⟩
  simp only [periodizeCLM_apply, mulWindowCLM_apply]
  have hper : ∀ k : ℤ, (χ (t + k * a) : ℂ) * H (x + (k : ℝ) • θ, t + k * a) =
      (χ (t + k * a) : ℂ) * H (x, t) := fun k ↦ by
    rw [H.shiftPeriodic_zsmul x t k]
  simp_rw [hper]
  rw [tsum_mul_right]
  have hcoe : (∑' k : ℤ, (χ (t + k * a) : ℂ)) = ((∑' k : ℤ, χ (t + k * a) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum (hχ_sum t).1).symm
  rw [hcoe, (hχ_sum t).2]
  simp

/-! ### 3. Exact telescoping primitive on $\ker(\Phi_{\theta,a})$ for arbitrary $I \ni 0$ -/

/-- Shared smoothness and positive/negative half-sum derivative identities for the telescoping
primitive $G(x, t) = \sum_{k=0}^\infty F(x + k\theta, t + ka)$ of any $F \in \ker(\Phi_{\theta,a})$
when $0 \in I$ and $a > 0$. -/
private theorem telescopingPrimitive_smooth_and_deriv [Fact (0 < a)] (h0 : (0 : ℝ) ∈ I)
    {F : TorusExpSchwartz d I}
    (hF : periodizeCLM (θ := θ) (a := a) h0 F = 0) :
    let Gfun : (Fin d → ℝ) × ℝ → ℂ :=
      fun p ↦ ∑' k : ℕ, F (p.1 + (k : ℝ) • θ, p.2 + (k : ℝ) * a)
    ContDiff ℝ ∞ Gfun ∧
    (∀ (n : ℕ) (p : (Fin d → ℝ) × ℝ),
      iteratedFDeriv ℝ n Gfun p =
        ∑' k : ℕ, iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + (k : ℝ) * a)) ∧
    (∀ (n : ℕ) (p : (Fin d → ℝ) × ℝ),
      iteratedFDeriv ℝ n Gfun p =
        -∑' k : ℕ, iteratedFDeriv ℝ n F
          (p.1 + (-(k + 1 : ℕ) : ℝ) • θ, p.2 + (-(k + 1 : ℕ) : ℝ) * a)) ∧
    (∀ p : (Fin d → ℝ) × ℝ,
      Gfun p - Gfun (p.1 + θ, p.2 + a) = F p) := by
  have ha : 0 < a := Fact.out
  intro Gfun
  have hsum_pos : ∀ p : (Fin d → ℝ) × ℝ,
      Summable (fun k : ℕ ↦ F (p.1 + (k : ℝ) • θ, p.2 + (k : ℝ) * a)) := fun p ↦
    (summable_shift (θ := θ) h0 ha F p).comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
  have hloc_pos : ∀ R : ℝ, 0 < R → ∀ m : ℕ, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ (k : ℕ) (q : (Fin d → ℝ) × ℝ), |q.2| < R →
        ‖iteratedFDeriv ℝ m (fun r : (Fin d → ℝ) × ℝ ↦
          F (r.1 + (k : ℝ) • θ, r.2 + (k : ℝ) * a)) q‖ ≤ u k := by
    intro R hR m
    let C : ℝ := seminorm ⟨0, h0⟩ 2 m F * (1 + R) ^ 2
    refine ⟨fun k : ℕ ↦ C * ((1 + (k : ℝ) * a) ^ 2)⁻¹,
      (summable_inv_one_add_nat_mul_sq ha).mul_left C, fun k q hq ↦ ?_⟩
    have hderiv : iteratedFDeriv ℝ m (fun r : (Fin d → ℝ) × ℝ ↦
          F (r + ((k : ℝ) • θ, (k : ℝ) * a))) q =
        iteratedFDeriv ℝ m F (q + ((k : ℝ) • θ, (k : ℝ) * a)) :=
      iteratedFDeriv_comp_add_right m ((k : ℝ) • θ, (k : ℝ) * a) q
    change ‖iteratedFDeriv ℝ m (fun r : (Fin d → ℝ) × ℝ ↦
      F (r + ((k : ℝ) • θ, (k : ℝ) * a))) q‖ ≤ _
    rw [hderiv]
    have hpeet : 1 + (k : ℝ) * a ≤ (1 + R) * (1 + |q.2 + (k : ℝ) * a|) := by
      have h1 := one_add_abs_le_mul_shift ((k : ℝ) * a) q.2
      rw [abs_of_nonneg (by positivity), add_comm ((k : ℝ) * a) q.2] at h1
      exact h1.trans (by gcongr)
    have hle := le_seminorm ⟨0, h0⟩ 2 m F (q + ((k : ℝ) • θ, (k : ℝ) * a))
    simp only [zero_mul, Real.exp_zero, one_mul, Prod.snd_add] at hle
    have hpos1 : 0 < (1 + |q.2 + (k : ℝ) * a|) ^ 2 := by positivity
    have hpos2 : 0 < (1 + (k : ℝ) * a) ^ 2 := by positivity
    have hsq : (1 + (k : ℝ) * a) ^ 2 ≤ (1 + R) ^ 2 * (1 + |q.2 + (k : ℝ) * a|) ^ 2 := by
      calc (1 + (k : ℝ) * a) ^ 2
          ≤ ((1 + R) * (1 + |q.2 + (k : ℝ) * a|)) ^ 2 := by gcongr
        _ = (1 + R) ^ 2 * (1 + |q.2 + (k : ℝ) * a|) ^ 2 := by ring
    have hnorm : ‖iteratedFDeriv ℝ m F (q + ((k : ℝ) • θ, (k : ℝ) * a))‖ ≤
        seminorm ⟨0, h0⟩ 2 m F * ((1 + |q.2 + (k : ℝ) * a|) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos1]
      linarith [mul_comm ((1 + |q.2 + (k : ℝ) * a|) ^ 2)
        ‖iteratedFDeriv ℝ m F (q + ((k : ℝ) • θ, (k : ℝ) * a))‖]
    have hinv : ((1 + |q.2 + (k : ℝ) * a|) ^ 2)⁻¹ ≤
        (1 + R) ^ 2 * ((1 + (k : ℝ) * a) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos2]
      have hmul := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr hpos1).le
      have hsimp : ((1 + |q.2 + (k : ℝ) * a|) ^ 2)⁻¹ *
          ((1 + R) ^ 2 * (1 + |q.2 + (k : ℝ) * a|) ^ 2) = (1 + R) ^ 2 := by
        field_simp [hpos1.ne']
      linarith
    calc ‖iteratedFDeriv ℝ m F (q + ((k : ℝ) • θ, (k : ℝ) * a))‖
        ≤ seminorm ⟨0, h0⟩ 2 m F * ((1 + |q.2 + (k : ℝ) * a|) ^ 2)⁻¹ := hnorm
      _ ≤ seminorm ⟨0, h0⟩ 2 m F * ((1 + R) ^ 2 * ((1 + (k : ℝ) * a) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (apply_nonneg _ _)
      _ = C * ((1 + (k : ℝ) * a) ^ 2)⁻¹ := by dsimp only [C]; ring
  have hstrip : ∀ R : ℝ, 0 < R →
      let U : Set ((Fin d → ℝ) × ℝ) := Set.univ ×ˢ Set.Ioo (-R) R
      ContDiffOn ℝ ∞ Gfun U ∧
      ∀ (n : ℕ) (p : (Fin d → ℝ) × ℝ), p ∈ U →
        iteratedFDeriv ℝ n Gfun p =
        ∑' k : ℕ, iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + (k : ℝ) * a) := by
    intro R hR U
    have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
    have hU_conn : IsPreconnected U := isPreconnected_univ.prod isPreconnected_Ioo
    have h0U : (0, (0 : ℝ)) ∈ U := ⟨trivial, by linarith, hR⟩
    choose u hu_sum hu_bd using hloc_pos R hR
    obtain ⟨hcd, hifd⟩ := contDiffOn_tsum_and_iteratedFDeriv hU_open hU_conn h0U
      (fun k : ℕ ↦ F.contDiff.comp
        ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))) hu_sum
      (fun m k q hq ↦ hu_bd m k q (abs_lt.mpr hq.2))
    refine ⟨hcd, fun n p hp ↦ ?_⟩
    change iteratedFDeriv ℝ n
      (fun y : (Fin d → ℝ) × ℝ ↦
        ∑' i : ℕ, ((F : (Fin d → ℝ) × ℝ → ℂ) ∘ fun q ↦ (q.1 + (i : ℝ) • θ, q.2 + (i : ℝ) * a)) y)
      p = _
    rw [hifd n p hp]
    refine congrArg tsum (funext fun k : ℕ ↦ ?_)
    have hfun : ((F : (Fin d → ℝ) × ℝ → ℂ) ∘ fun q ↦ (q.1 + (k : ℝ) • θ, q.2 + (k : ℝ) * a)) =
        fun q : (Fin d → ℝ) × ℝ ↦ F (q + ((k : ℝ) • θ, (k : ℝ) * a)) := rfl
    rw [hfun]
    exact iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := (F : (Fin d → ℝ) × ℝ → ℂ))
      n ((k : ℝ) • θ, (k : ℝ) * a) p
  have hG_smooth : ContDiff ℝ ∞ Gfun := by
    rw [contDiff_iff_contDiffAt]
    intro p
    let R : ℝ := |p.2| + 1
    have hU_open : IsOpen (Set.univ ×ˢ Set.Ioo (-R) R : Set ((Fin d → ℝ) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hp : p ∈ (Set.univ ×ˢ Set.Ioo (-R) R : Set ((Fin d → ℝ) × ℝ)) :=
      ⟨trivial, abs_lt.mp (by dsimp only [R]; linarith)⟩
    exact (hstrip R (by positivity)).1.contDiffAt (hU_open.mem_nhds hp)
  have hG_deriv_pos : ∀ (n : ℕ) (p : (Fin d → ℝ) × ℝ),
      iteratedFDeriv ℝ n Gfun p =
        ∑' k : ℕ, iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + (k : ℝ) * a) := fun n p ↦ by
    let R : ℝ := |p.2| + 1
    have hp : p ∈ (Set.univ ×ˢ Set.Ioo (-R) R : Set ((Fin d → ℝ) × ℝ)) :=
      ⟨trivial, abs_lt.mp (by dsimp only [R]; linarith)⟩
    exact (hstrip R (by positivity)).2 n p hp
  have hG_deriv_neg : ∀ (n : ℕ) (p : (Fin d → ℝ) × ℝ),
      iteratedFDeriv ℝ n Gfun p =
        -∑' k : ℕ, iteratedFDeriv ℝ n F
          (p.1 + (-(k + 1 : ℕ) : ℝ) • θ, p.2 + (-(k + 1 : ℕ) : ℝ) * a) := by
    intro n p
    have hzero : iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦
        ∑' k : ℤ, F (q.1 + (k : ℝ) • θ, q.2 + k * a)) p = 0 := by
      have hfun : (fun q : (Fin d → ℝ) × ℝ ↦
          ∑' k : ℤ, F (q.1 + (k : ℝ) • θ, q.2 + k * a)) = 0 := by
        ext q
        have := congrArg (fun H : TorusPeriodicSmooth d θ a ↦ H q) hF
        simpa [periodizeCLM_apply] using this
      rw [hfun]; simp
    rw [(contDiff_periodizeFun h0 ha F).2 n p] at hzero
    have hs_all := summable_shift_iteratedFDeriv (θ := θ) h0 ha F n p
    have hs_pos : Summable (fun k : ℕ ↦
        iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + (k : ℝ) * a)) :=
      hs_all.comp_injective fun _ _ h ↦ Int.ofNat.inj h
    have hs_neg : Summable (fun k : ℕ ↦
        iteratedFDeriv ℝ n F (p.1 + ((-((k : ℤ) + 1) : ℤ) : ℝ) • θ,
          p.2 + ((-((k : ℤ) + 1) : ℤ) : ℝ) * a)) :=
      hs_all.comp_injective fun i j h ↦ by omega
    have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ ↦
      iteratedFDeriv ℝ n F (p.1 + (k : ℝ) • θ, p.2 + k * a)) hs_pos hs_neg
    rw [hzero] at hsplit
    rw [hG_deriv_pos n p]
    have hneg_eq : (∑' k : ℕ, iteratedFDeriv ℝ n F
        (p.1 + ((-((k : ℤ) + 1) : ℤ) : ℝ) • θ, p.2 + ((-((k : ℤ) + 1) : ℤ) : ℝ) * a)) =
        ∑' k : ℕ, iteratedFDeriv ℝ n F
          (p.1 + (-(k + 1 : ℕ) : ℝ) • θ, p.2 + (-(k + 1 : ℕ) : ℝ) * a) := by
      congr 1 with k
      have h1 : ((-((k : ℤ) + 1) : ℤ) : ℝ) = (-(k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1]
    rw [hneg_eq] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit.symm
  refine ⟨hG_smooth, hG_deriv_pos, hG_deriv_neg, fun ⟨x, t⟩ ↦ ?_⟩
  dsimp only [Gfun]
  rw [(hsum_pos (x, t)).tsum_eq_zero_add]
  have hshift : (∑' k : ℕ, F (x + ((k + 1 : ℕ) : ℝ) • θ, t + ((k + 1 : ℕ) : ℝ) * a)) =
      ∑' k : ℕ, F (x + θ + (k : ℝ) • θ, t + a + (k : ℝ) * a) := by
    congr 1 with k
    have h1 : x + ((k + 1 : ℕ) : ℝ) • θ = x + θ + (k : ℝ) • θ := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have h2 : t + ((k + 1 : ℕ) : ℝ) * a = t + a + (k : ℝ) * a := by
      push_cast; ring
    rw [h1, h2]
  simp only [Nat.cast_zero, zero_smul, add_zero, zero_mul]
  rw [hshift, add_sub_cancel_right]

/-- Helper bounding a positive-weight multiple of a normed `tsum` by the `tsum` of termwise upper
bounds. -/
private theorem weight_mul_norm_tsum_le {E : Type*} [NormedAddCommGroup E]
    {w : ℝ} (hw : 0 < w) {f : ℕ → E} {g : ℕ → ℝ} (hg : Summable g)
    (hterm : ∀ j : ℕ, w * ‖f j‖ ≤ g j) :
    w * ‖∑' j : ℕ, f j‖ ≤ ∑' j : ℕ, g j := by
  have hs_norm : Summable (fun j : ℕ ↦ ‖f j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hg.mul_left w⁻¹)
    have hinv := mul_le_mul_of_nonneg_left (hterm j) (inv_pos.mpr hw).le
    rwa [inv_mul_cancel_left₀ hw.ne'] at hinv
  calc w * ‖∑' j : ℕ, f j‖
      ≤ w * ∑' j : ℕ, ‖f j‖ := by gcongr; exact norm_tsum_le_tsum_norm hs_norm
    _ = ∑' j : ℕ, w * ‖f j‖ := by rw [← tsum_mul_left]
    _ ≤ ∑' j : ℕ, g j := (hs_norm.mul_left w).tsum_le_tsum hterm hg

/-- Exact telescoping inverse of $P_{\theta,a}$ on $\ker(\Phi_{\theta,a})$ for any subset
$I \subseteq \mathbb{R}$ containing $0$ (in particular, any open interval $I \ni 0$,
$I = \mathbb{R}$, or $I = \{0\}$): every $F \in \ker(\Phi_{\theta,a})$ satisfies
$F = P_{\theta,a}(G)$ for $G \in \text{TorusExpSchwartz } d\;I$ given by
$G(x, t) = \sum_{k=0}^\infty F(x + k\theta, t + ka) = -\sum_{k=1}^\infty F(x - k\theta, t - ka)$. -/
theorem exists_diffOp_eq_of_periodize_eq_zero [Fact (0 < a)] (h0 : (0 : ℝ) ∈ I)
    {F : TorusExpSchwartz d I}
    (hF : periodizeCLM (θ := θ) (a := a) h0 F = 0) :
    ∃ G : TorusExpSchwartz d I, diffOpCLM θ a G = F := by
  have ha : 0 < a := Fact.out
  let Gfun : (Fin d → ℝ) × ℝ → ℂ :=
    fun p ↦ ∑' k : ℕ, F (p.1 + (k : ℝ) • θ, p.2 + (k : ℝ) * a)
  obtain ⟨hG_smooth, hG_deriv_pos, hG_deriv_neg, hG_diff⟩ :=
    telescopingPrimitive_smooth_and_deriv h0 hF
  have hsum_nat : Summable (fun j : ℕ ↦ ((1 + (j : ℝ) * a) ^ 2)⁻¹) :=
    summable_inv_one_add_nat_mul_sq ha
  have hG_decay : ∀ (σ : I) (k n : ℕ), ∃ C : ℝ,
      ∀ p : (Fin d → ℝ) × ℝ,
        Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n Gfun p‖ ≤ C := by
    intro σ k n
    let S0 : ℝ := seminorm ⟨0, h0⟩ (k + 2) n F
    let Sσ : ℝ := seminorm σ k n F
    let B0 : ℝ := S0 * ∑' j : ℕ, ((1 + (j : ℝ) * a) ^ 2)⁻¹
    let Bexp : ℝ := if (σ : ℝ) = 0 then 0 else Sσ * ∑' j : ℕ, Real.exp (-(|(σ : ℝ)| * a * j))
    refine ⟨max B0 Bexp, fun p ↦ ?_⟩
    have hw_pos : 0 < Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k := by positivity
    by_cases hp : 0 ≤ p.2
    · rw [hG_deriv_pos n p]
      by_cases hσ_pos : 0 < (σ : ℝ)
      · have hsum_e : Summable (fun j : ℕ ↦ Real.exp (-((σ : ℝ) * a * j))) :=
          summable_exp_neg_nat_mul (mul_pos hσ_pos ha)
        have hterm : ∀ j : ℕ,
            Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖ ≤
            Sσ * Real.exp (-((σ : ℝ) * a * j)) := fun j ↦ by
          have hle_j := le_seminorm σ k n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)
          have h1 : |p.2| ≤ |p.2 + (j : ℝ) * a| := by
            rw [abs_of_nonneg hp, abs_of_nonneg (by positivity)]
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha.le]
          have hexp : Real.exp ((σ : ℝ) * p.2) =
              Real.exp (-((σ : ℝ) * a * j)) * Real.exp ((σ : ℝ) * (p.2 + (j : ℝ) * a)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖
              ≤ (Real.exp (-((σ : ℝ) * a * j)) * Real.exp ((σ : ℝ) * (p.2 + (j : ℝ) * a))) *
                (1 + |p.2 + (j : ℝ) * a|) ^ k *
                ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖ := by
                rw [hexp]; gcongr
            _ = Real.exp (-((σ : ℝ) * a * j)) *
                (Real.exp ((σ : ℝ) * (p.2 + (j : ℝ) * a)) * (1 + |p.2 + (j : ℝ) * a|) ^ k *
                  ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖) := by ring
            _ ≤ Real.exp (-((σ : ℝ) * a * j)) * Sσ := by gcongr
            _ = Sσ * Real.exp (-((σ : ℝ) * a * j)) := mul_comm _ _
        calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖∑' j : ℕ, iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖
            ≤ ∑' j : ℕ, Sσ * Real.exp (-((σ : ℝ) * a * j)) :=
              weight_mul_norm_tsum_le hw_pos (hsum_e.mul_left Sσ) hterm
          _ = Sσ * ∑' j : ℕ, Real.exp (-((σ : ℝ) * a * j)) := tsum_mul_left
          _ = Bexp := by simp [Bexp, hσ_pos.ne', abs_of_pos hσ_pos]
          _ ≤ max B0 Bexp := le_max_right _ _
      · have hσ_le : (σ : ℝ) ≤ 0 := le_of_not_gt hσ_pos
        have hexp_le : Real.exp ((σ : ℝ) * p.2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hσ_le hp)
        have hterm : ∀ j : ℕ,
            Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖ ≤
            S0 * ((1 + (j : ℝ) * a) ^ 2)⁻¹ := fun j ↦ by
          have hle_j := le_seminorm ⟨0, h0⟩ (k + 2) n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)
          simp only [zero_mul, Real.exp_zero, one_mul] at hle_j
          have h1 : 1 + |p.2| ≤ 1 + |p.2 + (j : ℝ) * a| := by
            rw [abs_of_nonneg hp, abs_of_nonneg (by positivity)]
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha.le]
          have h2 : 1 + (j : ℝ) * a ≤ 1 + |p.2 + (j : ℝ) * a| := by
            rw [abs_of_nonneg (by positivity)]; linarith
          have hpos : 0 < (1 + (j : ℝ) * a) ^ 2 := by positivity
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖ *
                (1 + (j : ℝ) * a) ^ 2
              ≤ 1 * (1 + |p.2|) ^ k *
                ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖ *
                (1 + (j : ℝ) * a) ^ 2 := by gcongr
            _ = (1 + |p.2|) ^ k * (1 + (j : ℝ) * a) ^ 2 *
                ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖ := by ring
            _ ≤ (1 + |p.2 + (j : ℝ) * a|) ^ k * (1 + |p.2 + (j : ℝ) * a|) ^ 2 *
                ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖ := by gcongr
            _ = (1 + |p.2 + (j : ℝ) * a|) ^ (k + 2) *
                ‖iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖ := by rw [pow_add]
            _ ≤ S0 := hle_j
        calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖∑' j : ℕ, iteratedFDeriv ℝ n F (p.1 + (j : ℝ) • θ, p.2 + (j : ℝ) * a)‖
            ≤ ∑' j : ℕ, S0 * ((1 + (j : ℝ) * a) ^ 2)⁻¹ :=
              weight_mul_norm_tsum_le hw_pos (hsum_nat.mul_left S0) hterm
          _ = B0 := tsum_mul_left
          _ ≤ max B0 Bexp := le_max_left _ _
    · have hp_le : p.2 ≤ 0 := le_of_not_ge hp
      rw [hG_deriv_neg n p, norm_neg]
      by_cases hσ_neg : (σ : ℝ) < 0
      · have hsum_e : Summable (fun j : ℕ ↦ Real.exp (-((-(σ : ℝ)) * a * j))) :=
          summable_exp_neg_nat_mul (mul_pos (neg_pos.mpr hσ_neg) ha)
        have hterm : ∀ j : ℕ,
            Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n F
                (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖ ≤
            Sσ * Real.exp (-((-(σ : ℝ)) * a * j)) := fun j ↦ by
          have hle_j := le_seminorm σ k n F
            (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)
          have ht_neg : p.2 + (-(j + 1 : ℕ) : ℝ) * a ≤ 0 := by
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * a := by positivity
            linarith
          have h1 : |p.2| ≤ |p.2 + (-(j + 1 : ℕ) : ℝ) * a| := by
            rw [abs_of_nonpos hp_le, abs_of_nonpos ht_neg]
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * a := by positivity
            linarith
          have hexp : Real.exp ((σ : ℝ) * p.2) ≤
              Real.exp (-((-(σ : ℝ)) * a * j)) *
                Real.exp ((σ : ℝ) * (p.2 + (-(j + 1 : ℕ) : ℝ) * a)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hcalc : -((-(σ : ℝ)) * a * j) + (σ : ℝ) * (p.2 + (-(j + 1 : ℕ) : ℝ) * a) =
                (σ : ℝ) * p.2 + (-(σ : ℝ)) * a := by push_cast; ring
            rw [hcalc]
            have hpos_term : 0 ≤ (-(σ : ℝ)) * a := mul_nonneg (by linarith) ha.le
            linarith
          calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                ‖iteratedFDeriv ℝ n F
                  (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖
              ≤ (Real.exp (-((-(σ : ℝ)) * a * j)) *
                  Real.exp ((σ : ℝ) * (p.2 + (-(j + 1 : ℕ) : ℝ) * a))) *
                (1 + |p.2 + (-(j + 1 : ℕ) : ℝ) * a|) ^ k *
                ‖iteratedFDeriv ℝ n F
                  (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖ := by gcongr
            _ = Real.exp (-((-(σ : ℝ)) * a * j)) *
                (Real.exp ((σ : ℝ) * (p.2 + (-(j + 1 : ℕ) : ℝ) * a)) *
                  (1 + |p.2 + (-(j + 1 : ℕ) : ℝ) * a|) ^ k *
                  ‖iteratedFDeriv ℝ n F
                    (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖) := by ring
            _ ≤ Real.exp (-((-(σ : ℝ)) * a * j)) * Sσ := by gcongr
            _ = Sσ * Real.exp (-((-(σ : ℝ)) * a * j)) := mul_comm _ _
        calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖∑' j : ℕ, iteratedFDeriv ℝ n F
                (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖
            ≤ ∑' j : ℕ, Sσ * Real.exp (-((-(σ : ℝ)) * a * j)) :=
              weight_mul_norm_tsum_le hw_pos (hsum_e.mul_left Sσ) hterm
          _ = Sσ * ∑' j : ℕ, Real.exp (-((-(σ : ℝ)) * a * j)) := tsum_mul_left
          _ = Bexp := by simp [Bexp, hσ_neg.ne, abs_of_neg hσ_neg]
          _ ≤ max B0 Bexp := le_max_right _ _
      · have hσ_ge : 0 ≤ (σ : ℝ) := le_of_not_gt hσ_neg
        have hexp_le : Real.exp ((σ : ℝ) * p.2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hσ_ge hp_le)
        have hterm : ∀ j : ℕ,
            Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n F
                (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖ ≤
            S0 * ((1 + (j : ℝ) * a) ^ 2)⁻¹ := fun j ↦ by
          have hle_j := le_seminorm ⟨0, h0⟩ (k + 2) n F
            (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)
          simp only [zero_mul, Real.exp_zero, one_mul] at hle_j
          have ht_neg : p.2 + (-(j + 1 : ℕ) : ℝ) * a ≤ 0 := by
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * a := by positivity
            linarith
          have h1 : 1 + |p.2| ≤ 1 + |p.2 + (-(j + 1 : ℕ) : ℝ) * a| := by
            rw [abs_of_nonpos hp_le, abs_of_nonpos ht_neg]
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * a := by positivity
            linarith
          have h2 : 1 + (j : ℝ) * a ≤ 1 + |p.2 + (-(j + 1 : ℕ) : ℝ) * a| := by
            rw [abs_of_nonpos ht_neg]
            push_cast; linarith
          have hpos : 0 < (1 + (j : ℝ) * a) ^ 2 := by positivity
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                ‖iteratedFDeriv ℝ n F
                  (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖ *
                (1 + (j : ℝ) * a) ^ 2
              ≤ 1 * (1 + |p.2|) ^ k *
                ‖iteratedFDeriv ℝ n F
                  (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖ *
                (1 + (j : ℝ) * a) ^ 2 := by gcongr
            _ = (1 + |p.2|) ^ k * (1 + (j : ℝ) * a) ^ 2 *
                ‖iteratedFDeriv ℝ n F
                  (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖ := by ring
            _ ≤ (1 + |p.2 + (-(j + 1 : ℕ) : ℝ) * a|) ^ k *
                (1 + |p.2 + (-(j + 1 : ℕ) : ℝ) * a|) ^ 2 *
                ‖iteratedFDeriv ℝ n F
                  (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖ := by gcongr
            _ = (1 + |p.2 + (-(j + 1 : ℕ) : ℝ) * a|) ^ (k + 2) *
                ‖iteratedFDeriv ℝ n F
                  (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖ := by rw [pow_add]
            _ ≤ S0 := hle_j
        calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖∑' j : ℕ, iteratedFDeriv ℝ n F
                (p.1 + (-(j + 1 : ℕ) : ℝ) • θ, p.2 + (-(j + 1 : ℕ) : ℝ) * a)‖
            ≤ ∑' j : ℕ, S0 * ((1 + (j : ℝ) * a) ^ 2)⁻¹ :=
              weight_mul_norm_tsum_le hw_pos (hsum_nat.mul_left S0) hterm
          _ = B0 := tsum_mul_left
          _ ≤ max B0 Bexp := le_max_left _ _
  let G : TorusExpSchwartz d I :=
    { toFun := Gfun
      smooth' := hG_smooth
      torusPeriodic' := fun x m t ↦ by
        dsimp only [Gfun]
        congr 1 with j
        have heq : x + (fun i ↦ (m i : ℝ)) + (j : ℝ) • θ =
            (x + (j : ℝ) • θ) + fun i ↦ (m i : ℝ) := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]
        exact F.torusPeriodic (x + (j : ℝ) • θ) m (t + (j : ℝ) * a)
      decay' := hG_decay }
  exact ⟨G, ext hG_diff⟩

/-! ### 4. Smooth cutoff density of $\mathcal{S}_E(\mathbb{T}^d \times \mathbb{R})$ in
$\mathcal{S}_I(\mathbb{T}^d \times \mathbb{R})$ -/

/-- Smooth cutoff approximation: multiplying $F \in \mathcal{S}_I(\mathbb{T}^d \times \mathbb{R})$
by the dilated bump $\psi_R(t) = \psi(t / R)$ produces elements of
$\mathcal{S}_E(\mathbb{T}^d \times \mathbb{R})$ converging to $F$ in
$\mathcal{S}_I(\mathbb{T}^d \times \mathbb{R})$ as $R \to \infty$. -/
theorem denseRange_inclCLM_univ (I : Set ℝ) :
    DenseRange (inclCLM (d := d) (Set.subset_univ I)) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψ_smooth : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
  have hψ_supp : HasCompactSupport (ψ : ℝ → ℝ) := ψ.hasCompactSupport
  have hψ_one : ∀ t : ℝ, |t| ≤ 1 → ψ t = 1 := fun t ht ↦
    ψ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, ψ] using ht)
  have hψ_deriv_bd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t : ℝ, ‖iteratedFDeriv ℝ j (fun s : ℝ ↦ (ψ s : ℂ)) t‖ ≤ M := fun j ↦ by
    let ψC : ℝ → ℂ := fun s ↦ (ψ s : ℂ)
    have hψC_smooth : ContDiff ℝ ∞ ψC := Complex.ofRealCLM.contDiff.comp hψ_smooth
    have hψC_supp : HasCompactSupport ψC := hψ_supp.comp_left Complex.ofReal_zero
    have hcont : Continuous (fun s : ℝ ↦ ‖iteratedFDeriv ℝ j ψC s‖) :=
      (hψC_smooth.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).norm
    have hsupp : HasCompactSupport (fun s : ℝ ↦ ‖iteratedFDeriv ℝ j ψC s‖) := by
      refine HasCompactSupport.of_support_subset_isCompact hψC_supp fun t ht ↦ ?_
      by_contra hnt
      have hev : ψC =ᶠ[𝓝 t] (0 : ℝ → ℂ) := notMem_tsupport_iff_eventuallyEq.mp hnt
      have h0 : iteratedFDeriv ℝ j ψC t = 0 := by
        rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]; simp
      exact ht (by simp [h0])
    obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp
    exact ⟨max M 0, le_max_right M 0, fun t ↦
      ((le_abs_self _).trans (hM t)).trans (le_max_left M 0)⟩
  let cutoff (F : TorusExpSchwartz d I) (R : ℝ) (_hR : 1 ≤ R) :
      TorusExpSchwartz d Set.univ :=
    let gR : ((Fin d → ℝ) × ℝ) → ℂ := fun p ↦ (ψ (p.2 / R) : ℂ)
    have hgR_smooth : ContDiff ℝ ∞ gR :=
      Complex.ofRealCLM.contDiff.comp (hψ_smooth.comp (contDiff_snd.div_const R))
    { toFun := fun p ↦ gR p * F p
      smooth' := hgR_smooth.mul F.contDiff
      torusPeriodic' := fun x m t ↦ by
        change (ψ (t / R) : ℂ) * F (x + fun i ↦ (m i : ℝ), t) = (ψ (t / R) : ℂ) * F (x, t)
        rw [F.torusPeriodic x m t]
      decay' := fun σ k n ↦ by
        let K : Set ((Fin d → ℝ) × ℝ) :=
          (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (-(2 * R)) (2 * R)
        have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
        let H : ((Fin d → ℝ) × ℝ) → ℂ := fun p ↦ gR p * F p
        have hH_smooth : ContDiff ℝ ∞ H := hgR_smooth.mul F.contDiff
        have hH_per : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ),
            H (x + fun i ↦ (m i : ℝ), t) = H (x, t) := fun x m t ↦ by
          change (ψ (t / R) : ℂ) * F (x + fun i ↦ (m i : ℝ), t) = (ψ (t / R) : ℂ) * F (x, t)
          rw [F.torusPeriodic x m t]
        have hcont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦
            Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n H p‖) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
            ((continuous_const.add (continuous_abs.comp continuous_snd)).pow k)).mul
            ((hH_smooth.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm)
        obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
        refine ⟨max M 0, fun ⟨x, t⟩ ↦ ?_⟩
        by_cases ht : |t| ≤ 2 * R
        · let m : Fin d → ℤ := fun i ↦ -⌊x i⌋
          let x' : Fin d → ℝ := x + fun i ↦ (m i : ℝ)
          have hmem : (x', t) ∈ K := by
            refine ⟨fun i _ ↦ ?_, ?_⟩
            · change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
              push_cast
              exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
            · exact abs_le.mp ht
          have hper_d : iteratedFDeriv ℝ n H (x', t) = iteratedFDeriv ℝ n H (x, t) := by
            have heq : (fun q : (Fin d → ℝ) × ℝ ↦ H (q + (fun i ↦ (m i : ℝ), 0))) = H := by
              ext ⟨y, s⟩; simpa using hH_per y m s
            have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := H)
              n (fun i ↦ (m i : ℝ), (0 : ℝ)) (x, t)
            rw [heq] at h
            simpa [x'] using h.symm
          have hbd := hM (x', t) hmem
          rw [Real.norm_of_nonneg (by positivity), hper_d] at hbd
          exact hbd.trans (le_max_left M 0)
        · have hgt : 2 * R < |t| := lt_of_not_ge ht
          have hev : H =ᶠ[𝓝 (x, t)] (0 : ((Fin d → ℝ) × ℝ) → ℂ) := by
            have hopen : IsOpen {q : (Fin d → ℝ) × ℝ | 2 * R < |q.2|} :=
              isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
            filter_upwards [hopen.mem_nhds hgt] with q hq
            have hdiv : 2 ≤ |q.2 / R| := by
              rw [abs_div, abs_of_pos (by linarith : 0 < R)]
              exact (le_div_iff₀ (by linarith : 0 < R)).mpr hq.le
            have hψ0 : ψ (q.2 / R) = 0 := ψ.zero_of_le_dist (by
              rw [Real.dist_eq, sub_zero]
              exact hdiv)
            simp [H, gR, hψ0]
          have h0 : iteratedFDeriv ℝ n H (x, t) = 0 := by
            rw [(hev.iteratedFDeriv ℝ n).self_of_nhds]; simp
          change Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k * ‖iteratedFDeriv ℝ n H (x, t)‖ ≤ max M 0
          rw [h0, norm_zero, mul_zero]
          exact le_max_right M 0 }
  intro F
  rw [mem_closure_iff_nhds_basis ((withSeminorms d I).hasBasis_ball (x := F))]
  rintro ⟨s, r⟩ hr
  have hconv : ∀ (idx : I × ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (R : ℝ) (hR : 1 ≤ R),
        seminorm idx.1 idx.2.1 idx.2.2 (inclCLM (Set.subset_univ I) (cutoff F R hR) - F) ≤
          C / R := by
    rintro ⟨σ, k, n⟩
    choose M hM_nn hM using hψ_deriv_bd
    let C : ℝ :=
      (1 + M 0) * seminorm σ (k + 1) n F +
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * M j * seminorm σ (k + 1) (n - j) F
    refine ⟨C, by
      have h1 : 0 ≤ (1 + M 0) * seminorm σ (k + 1) n F :=
        mul_nonneg (by linarith [hM_nn 0]) (apply_nonneg _ _)
      have h2 : 0 ≤ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * M j * seminorm σ (k + 1) (n - j) F :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM_nn j)) (apply_nonneg _ _)
      linarith, fun R hR ↦ ?_⟩
    have hR_pos : 0 < R := by linarith
    let gR : ((Fin d → ℝ) × ℝ) → ℂ := fun p ↦ (ψ (p.2 / R) : ℂ) - 1
    have hgR_smooth : ContDiff ℝ ∞ gR :=
      (Complex.ofRealCLM.contDiff.comp (hψ_smooth.comp (contDiff_snd.div_const R))).sub
        contDiff_const
    have hdiff_eq : (⇑(inclCLM (Set.subset_univ I) (cutoff F R hR) - F) :
        (Fin d → ℝ) × ℝ → ℂ) = fun p ↦ gR p * F p := by
      ext p; change (ψ (p.2 / R) : ℂ) * F p - F p = ((ψ (p.2 / R) : ℂ) - 1) * F p; ring
    refine seminorm_le_bound σ k n _ fun ⟨x, t⟩ ↦ ?_
    rw [hdiff_eq]
    by_cases ht : |t| < R
    · have hev : (fun q : (Fin d → ℝ) × ℝ ↦ gR q * F q) =ᶠ[𝓝 (x, t)]
          (0 : ((Fin d → ℝ) × ℝ) → ℂ) := by
        have hopen : IsOpen {q : (Fin d → ℝ) × ℝ | |q.2| < R} :=
          isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
        filter_upwards [hopen.mem_nhds ht] with q hq
        have hdiv : |q.2 / R| ≤ 1 := by
          rw [abs_div, abs_of_pos hR_pos]
          exact (div_le_one hR_pos).mpr hq.le
        simp [gR, hψ_one _ hdiv]
      have h0 : iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦ gR q * F q) (x, t) = 0 := by
        rw [(hev.iteratedFDeriv ℝ n).self_of_nhds]; simp
      rw [h0, norm_zero, mul_zero]
      exact div_nonneg (by
        have h1 : 0 ≤ (1 + M 0) * seminorm σ (k + 1) n F :=
          mul_nonneg (by linarith [hM_nn 0]) (apply_nonneg _ _)
        have h2 : 0 ≤ ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * M j * seminorm σ (k + 1) (n - j) F :=
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM_nn j)) (apply_nonneg _ _)
        linarith) hR_pos.le
    · have ht_ge : R ≤ |t| := le_of_not_gt ht
      have hR_le : R ≤ 1 + |t| := by linarith
      have hgR_bd : ∀ j : ℕ, ‖iteratedFDeriv ℝ j gR (x, t)‖ ≤
          (if j = 0 then 1 + M 0 else M j) := fun j ↦ by
        cases j with
        | zero =>
          simp only [↓reduceIte, norm_iteratedFDeriv_zero, gR]
          have h0_bd := hM 0 (t / R)
          rw [norm_iteratedFDeriv_zero] at h0_bd
          calc ‖(ψ (t / R) : ℂ) - 1‖ ≤ ‖(ψ (t / R) : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ M 0 + 1 := by simpa using h0_bd
            _ = 1 + M 0 := add_comm _ _
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hsub : iteratedFDeriv ℝ (m + 1) gR (x, t) =
              iteratedFDeriv ℝ (m + 1) (fun q : (Fin d → ℝ) × ℝ ↦ (ψ (q.2 / R) : ℂ)) (x, t) := by
            have hf_cd : ContDiff ℝ ∞ (fun q : (Fin d → ℝ) × ℝ ↦ (ψ (q.2 / R) : ℂ)) :=
              Complex.ofRealCLM.contDiff.comp (hψ_smooth.comp (contDiff_snd.div_const R))
            have hsub_eq : gR = (fun q : (Fin d → ℝ) × ℝ ↦ (ψ (q.2 / R) : ℂ)) -
                fun _ ↦ (1 : ℂ) := rfl
            rw [hsub_eq, iteratedFDeriv_sub_apply
              (hf_cd.of_le (mod_cast le_top)).contDiffAt contDiffAt_const,
              iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
            simp
          rw [hsub]
          let L : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ :=
            (R⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ
          have hL_norm : ‖L‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
            have hLq : L q = R⁻¹ * q.2 := rfl
            rw [hLq, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), one_mul]
            calc R⁻¹ * ‖q.2‖ ≤ 1 * ‖q.2‖ := by
                  gcongr; exact inv_le_one_of_one_le₀ hR
              _ = ‖q.2‖ := one_mul _
              _ ≤ ‖q‖ := norm_snd_le q
          have hcomp : (fun q : (Fin d → ℝ) × ℝ ↦ (ψ (q.2 / R) : ℂ)) =
              (fun s : ℝ ↦ (ψ s : ℂ)) ∘ L := by
            ext q; simp [L, div_eq_inv_mul]
          rw [hcomp]
          have hle := L.norm_iteratedFDeriv_comp_right_le
            (Complex.ofRealCLM.contDiff.comp hψ_smooth) (x, t) (i := m + 1) (mod_cast le_top)
          calc ‖iteratedFDeriv ℝ (m + 1) ((fun s : ℝ ↦ (ψ s : ℂ)) ∘ L) (x, t)‖
              ≤ ‖iteratedFDeriv ℝ (m + 1) (fun s : ℝ ↦ (ψ s : ℂ)) (L (x, t))‖ * ‖L‖ ^ (m + 1) :=
                hle
            _ ≤ M (m + 1) * 1 ^ (m + 1) := by
                have h1 := hM (m + 1) (L (x, t))
                have h2 := hM_nn (m + 1)
                gcongr
            _ = M (m + 1) := by simp
      have hleib := norm_iteratedFDeriv_mul_le hgR_smooth F.contDiff (x, t)
        (n := n) (mod_cast le_top)
      have hweight : ∀ j : ℕ,
          Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k * ‖iteratedFDeriv ℝ (n - j) F (x, t)‖ ≤
            seminorm σ (k + 1) (n - j) F / R := fun j ↦ by
        rw [le_div_iff₀ hR_pos]
        calc Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
              ‖iteratedFDeriv ℝ (n - j) F (x, t)‖ * R
            ≤ Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
              ‖iteratedFDeriv ℝ (n - j) F (x, t)‖ * (1 + |t|) := by gcongr
          _ = Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ (k + 1) *
              ‖iteratedFDeriv ℝ (n - j) F (x, t)‖ := by rw [pow_succ]; ring
          _ ≤ seminorm σ (k + 1) (n - j) F := le_seminorm σ (k + 1) (n - j) F (x, t)
      calc Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
            ‖iteratedFDeriv ℝ n (fun q ↦ gR q * F q) (x, t)‖
          ≤ Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j gR (x, t)‖ * ‖iteratedFDeriv ℝ (n - j) F (x, t)‖ := by gcongr
        _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j gR (x, t)‖ *
              (Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
                ‖iteratedFDeriv ℝ (n - j) F (x, t)‖) := by
            rw [Finset.mul_sum]; congr 1 with j; ring
        _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
              (if j = 0 then 1 + M 0 else M j) * (seminorm σ (k + 1) (n - j) F / R) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 := hgR_bd j
            have h2 := hweight j
            have hchoose : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
            have hif_nn : (0 : ℝ) ≤ (if j = 0 then 1 + M 0 else M j) := by
              split_ifs <;> linarith [hM_nn 0, hM_nn j]
            calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j gR (x, t)‖ *
                  (Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
                    ‖iteratedFDeriv ℝ (n - j) F (x, t)‖)
                ≤ (n.choose j : ℝ) * (if j = 0 then 1 + M 0 else M j) *
                  (Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
                    ‖iteratedFDeriv ℝ (n - j) F (x, t)‖) := by gcongr
              _ ≤ (n.choose j : ℝ) * (if j = 0 then 1 + M 0 else M j) *
                  (seminorm σ (k + 1) (n - j) F / R) := by gcongr
        _ ≤ C / R := by
            have hsplit : ∀ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * (if j = 0 then 1 + M 0 else M j) *
                  (seminorm σ (k + 1) (n - j) F / R) ≤
                ((if j = 0 then (1 + M 0) * seminorm σ (k + 1) n F else 0) +
                  (n.choose j : ℝ) * M j * seminorm σ (k + 1) (n - j) F) / R := by
              intro j _
              split_ifs with hj
              · subst hj
                simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
                rw [add_div]
                have hnn : 0 ≤ M 0 * seminorm σ (k + 1) n F / R := by
                  have := hM_nn 0
                  have := apply_nonneg (seminorm (d := d) σ (k + 1) n) F
                  positivity
                linarith [mul_div_assoc (1 + M 0) (seminorm (d := d) σ (k + 1) n F) R]
              · simp only [zero_add]
                rw [mul_div_assoc]
            refine (Finset.sum_le_sum hsplit).trans ?_
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            have hzero_term : (∑ j ∈ Finset.range (n + 1),
                if j = 0 then (1 + M 0) * seminorm σ (k + 1) n F else 0) =
                (1 + M 0) * seminorm σ (k + 1) n F := by
              rw [Finset.sum_ite_eq']
              simp
            rw [hzero_term]
  choose C hC_nn hC using hconv
  let Ctot : ℝ := ∑ idx ∈ s, C idx
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun idx _ ↦ hC_nn idx
  let R : ℝ := max 1 (Ctot / r + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  refine ⟨inclCLM (Set.subset_univ I) (cutoff F R hR1), ⟨cutoff F R hR1, rfl⟩, ?_⟩
  change inclCLM (Set.subset_univ I) (cutoff F R hR1) ∈
    (s.sup (seminormFamily d I)).ball F r
  rw [Seminorm.mem_ball, Seminorm.finset_sup_apply]
  have hR_gt : Ctot / r < R := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
  have hlt : Ctot / R < r := (div_lt_iff₀ hR_pos).mpr
    (by have := (div_lt_iff₀ hr).mp hR_gt; linarith)
  have hle_nn : (s.sup fun i ↦ (⟨seminormFamily d I i
      (inclCLM (Set.subset_univ I) (cutoff F R hR1) - F), apply_nonneg _ _⟩ : ℝ≥0)) ≤
      ⟨Ctot / R, div_nonneg hCtot_nn hR_pos.le⟩ := by
    refine Finset.sup_le fun idx hidx ↦ ?_
    change seminormFamily d I idx (inclCLM (Set.subset_univ I) (cutoff F R hR1) - F) ≤ Ctot / R
    have h1 := hC idx R hR1
    have hC_le : C idx ≤ Ctot := Finset.single_le_sum (fun j _ ↦ hC_nn j) hidx
    exact h1.trans (div_le_div_of_nonneg_right hC_le hR_pos.le)
  exact (NNReal.coe_le_coe.mpr hle_nn).trans_lt hlt

end TorusExpSchwartz

end PeriodicSchauder
