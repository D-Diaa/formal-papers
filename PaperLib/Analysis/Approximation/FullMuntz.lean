module

public import PaperLib.Analysis.Approximation.MuntzSzasz

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Full Müntz–Szász Completeness Theorem on $C([0, 1], \mathbb{R})$

This module proves the Borwein–Erdélyi full Müntz–Szász theorem on $C([0, 1], \mathbb{R})$
without any positive lower bound on the exponents: for an arbitrary set $S \subseteq (0, \infty)$
(or pairwise distinct sequence $(\lambda_k)_{k \in \mathbb{N}}$ in $(0, \infty)$), the linear
span of $\{1\} \cup \{t^\lambda : \lambda \in S\}$ is uniformly dense in $C([0, 1], \mathbb{R})$
if and only if $\sum_{\lambda \in S} \lambda / (1 + \lambda^2) = \infty$.

## Main declarations

* `ContinuousMap.topologicalClosure_span_insert_one_muntzPower_eq_top_iff_summable_div_one_add_sq`:
  sequence-level full Müntz–Szász theorem on $C([0, 1], \mathbb{R})$ for injective positive
  exponents.
* `ContinuousMap.topologicalClosure_span_muntzPower_eq_ker_eval_zero_iff_summable_div_one_add_sq`:
  sequence-level characterization of uniform density in $C_0((0, 1], \mathbb{R})$.
* `ContinuousMap.topologicalClosure_span_insert_one_muntzPower_set_eq_top_iff`:
  set-level full Müntz–Szász theorem for arbitrary $S \subseteq (0, \infty)$.
* `ContinuousMap.topologicalClosure_span_insert_one_muntzPower_set_eq_top_iff_not_bddAbove`:
  equivalent finite-subset-sum supremum characterization $\sup_{F \subset S \text{ finite}}
  \sum_{\lambda \in F} \lambda / (1 + \lambda^2) = \infty$.
* `ContinuousMap.topologicalClosure_span_muntzPower_set_eq_ker_eval_zero_iff`:
  set-level characterization of uniform density of $\{t^\lambda : \lambda \in S\}$ in the
  hyperplane $\{f \in C([0, 1], \mathbb{R}) : f(0) = 0\}$.
* `ContinuousMap.mem_topologicalClosure_span_muntzPower_set_iff_eval_zero_eq_zero`:
  pointwise membership characterization in the closed span without $1$ under divergence.
* `ContinuousMap.topologicalClosure_span_inv_succ_muntzPower_eq_top`,
  `ContinuousMap.topologicalClosure_span_inv_two_pow_muntzPower_ne_top`:
  sharp zero-accumulating positive ($\lambda_k = (k + 1)^{-1}$) and negative ($\lambda_k = 2^{-k}$)
  examples on $C([0, 1], \mathbb{R})$.
-/

public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ComplexOrder ENNReal FourierTransform

namespace ContinuousMap

/-! ### Section 1: Sufficiency via Signed Riesz–Markov Duality and Half-Plane Blaschke Division -/

private theorem topologicalClosure_span_nat_muntzPower_full :
    (Submodule.span ℝ (Set.range fun r : ℕ ↦
      muntzPower (r : ℝ) (Nat.cast_nonneg r))).topologicalClosure = ⊤ := by
  rw [Submodule.eq_top_iff']; intro f
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
  refine ⟨P.toContinuousMapOn (Set.Icc 0 1), ?_, by rwa [dist_comm, dist_eq_norm]⟩
  have hsum : P.toContinuousMapOn (Set.Icc (0 : ℝ) 1) =
      ∑ i ∈ P.support, P.coeff i • muntzPower (i : ℝ) (Nat.cast_nonneg i) := by
    ext t; rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, P.eval_eq_sum,
      Polynomial.sum_def, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.rpow_natCast]
  rw [SetLike.mem_coe, hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem exists_strongDual_annihilating_of_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Submodule ℝ E} (hW : IsClosed (W : Set E)) (hne : W ≠ ⊤) :
    ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ ∀ x ∈ W, φ x = 0 := by
  have ⟨x, hx⟩ : ∃ x : E, x ∉ (W : Set E) := by
    by_contra! hall; exact hne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨φ, u, hφx, hφW⟩ := geometric_hahn_banach_point_closed W.convex hW hx
  refine ⟨φ, fun h0 ↦ ?_, fun y hy ↦ ?_⟩
  · linarith [show u < 0 by simpa [h0] using hφW 0 W.zero_mem,
      show 0 < u by simpa [h0] using hφx]
  · by_contra hne0
    have hlt := hφW _ (W.smul_mem ((u - 1) / φ y) hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne0] at hlt; linarith

private theorem abs_log_mul_rpow_le_inv {t r : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hr : 0 < r) :
    |Real.log t| * t ^ r ≤ r⁻¹ := by
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1)]
  have hlog : r * (-Real.log t) ≤ t ^ (-r) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (-r))
    rw [Real.log_rpow ht0] at h1; linarith
  have hmul : r * (-Real.log t * t ^ r) ≤ 1 := by
    calc r * (-Real.log t * t ^ r) = r * (-Real.log t) * t ^ r := by ring
      _ ≤ t ^ (-r) * t ^ r := mul_le_mul_of_nonneg_right hlog (Real.rpow_pos_of_pos ht0 r).le
      _ = 1 := by rw [← Real.rpow_add ht0]; simp
  calc -Real.log t * t ^ r = r⁻¹ * (r * (-Real.log t * t ^ r)) := by field_simp [hr.ne']
    _ ≤ r⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hr.le)
    _ = r⁻¹ := mul_one _

private theorem norm_mul_dslope_le_of_rightHalfPlane {G : ℂ → ℂ} {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : G (c : ℂ) = 0) :
    let G' : ℂ → ℂ := fun z ↦ (z + (c : ℂ)) * dslope G (c : ℂ) z
    DifferentiableOn ℂ G' {z : ℂ | 0 < z.re} ∧ ContinuousOn G' {z : ℂ | 0 ≤ z.re} ∧
    (∀ z : ℂ, 0 ≤ z.re → ‖G' z‖ ≤ M) ∧
    (∀ z : ℂ, z ≠ (c : ℂ) → G' z = (z + (c : ℂ)) / (z - (c : ℂ)) * G z) := by
  intro G'
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff' : DifferentiableOn ℂ G' {z : ℂ | 0 < z.re} :=
    (differentiableOn_id.add (differentiableOn_const _)).mul
      ((Complex.differentiableOn_dslope (hopen.mem_nhds (by simpa using hc))).mpr hdiff)
  have hform : ∀ z : ℂ, z ≠ (c : ℂ) → G' z = (z + (c : ℂ)) / (z - (c : ℂ)) * G z := fun z hz ↦ by
    dsimp only [G']; rw [dslope_of_ne G hz, slope_def_field, hzero, sub_zero]; ring
  have hcont' : ContinuousOn G' {z : ℂ | 0 ≤ z.re} := fun z hz ↦ by
    by_cases hzpos : 0 < z.re
    · exact (hdiff'.differentiableAt (hopen.mem_nhds hzpos)).continuousAt.continuousWithinAt
    · have hzne : z ≠ (c : ℂ) := fun h ↦ by rw [h] at hzpos; simp at hzpos; linarith
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (((continuousWithinAt_id.add continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hzne)).mul
          (hcont z hz)) ?_ (hform z hzne)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzne)] with w hw using hform w hw
  have him (w : ℂ) (hw : w.re = 0) : ‖(w + (c : ℂ)) / (w - (c : ℂ))‖ = 1 := by
    have hsq : ‖w + (c : ℂ)‖ ^ 2 = ‖w - (c : ℂ)‖ ^ 2 := by
      simp [Complex.sq_norm, Complex.normSq_apply, hw]
    have hne : ‖w - (c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := congrArg Complex.re h; simp [hw] at this; linarith)
    rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, div_self hne]
  have hbd' : ∀ z : ℂ, 0 ≤ z.re → ‖G' z‖ ≤ M := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with hre0 | hzpos
    · have hzne : z ≠ (c : ℂ) := fun h ↦ by
        have := congrArg Complex.re h; simp [← hre0] at this; linarith
      rw [hform z hzne, norm_mul, him z hre0.symm, one_mul]; exact hbd z hz
    · have htend : Tendsto (fun R : ℝ ↦ (R + c) / (R - c) * M) atTop (𝓝 M) := by
        have h1 : Tendsto (fun R : ℝ ↦ (1 + c / R) / (1 - c / R)) atTop (𝓝 ((1 + 0) / (1 - 0))) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).div
            (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
        rw [add_zero, sub_zero, div_one] at h1
        simpa [one_mul] using (h1.congr' (by
          filter_upwards [eventually_gt_atTop (max c 1)] with R hR
          have hRc : c < R := (le_max_left c 1).trans_lt hR
          field_simp [(hc.trans hRc).ne', (sub_pos.mpr hRc).ne'])).mul tendsto_const_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_gt_atTop (max ‖z‖ c)] with R hR
      have hRz : ‖z‖ < R := (le_max_left _ _).trans_lt hR
      have hRc : c < R := (le_max_right _ _).trans_lt hR
      let U : Set ℂ := {w : ℂ | 0 < w.re ∧ ‖w‖ < R}
      have hU_open : IsOpen U := hopen.inter (isOpen_lt continuous_norm continuous_const)
      have hU_bdd : Bornology.IsBounded U := (isBounded_ball (x := (0 : ℂ)) (r := R)).subset
        fun w hw ↦ by simpa [Metric.mem_ball, dist_zero_right] using hw.2
      have hU_re : closure U ⊆ {w : ℂ | 0 ≤ w.re} :=
        closure_minimal (fun w hw ↦ hw.1.le) (isClosed_le continuous_const Complex.continuous_re)
      have hU_norm : closure U ⊆ {w : ℂ | ‖w‖ ≤ R} :=
        closure_minimal (fun w hw ↦ hw.2.le) (isClosed_le continuous_norm continuous_const)
      refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd
        ⟨hdiff'.mono fun w hw ↦ hw.1, hcont'.mono hU_re⟩ (fun w hw ↦ ?_)
        (subset_closure ⟨hzpos, hRz⟩)
      have hw_re : 0 ≤ w.re := hU_re hw.1
      have hw_norm : ‖w‖ ≤ R := hU_norm hw.1
      have hw_notU : w ∉ U := by have h := hw.2; rwa [hU_open.interior_eq] at h
      by_cases hre0 : w.re = 0
      · have hwne : w ≠ (c : ℂ) := fun h ↦ by
          have := congrArg Complex.re h; simp [hre0] at this; linarith
        rw [hform w hwne, norm_mul, him w hre0, one_mul]
        exact (hbd w hw_re).trans (le_mul_of_one_le_left hM
          (by rw [one_le_div (sub_pos.mpr hRc)]; linarith))
      · have hwR : ‖w‖ = R := by
          by_contra hneR
          exact hw_notU ⟨lt_of_le_of_ne hw_re (Ne.symm hre0), lt_of_le_of_ne hw_norm hneR⟩
        have hc_norm : ‖(c : ℂ)‖ = c := by simp [abs_of_pos hc]
        have hwne : w ≠ (c : ℂ) := fun h ↦ by rw [h, hc_norm] at hwR; linarith
        rw [hform w hwne, norm_mul, norm_div]
        have hnum : ‖w + (c : ℂ)‖ ≤ R + c := (norm_add_le _ _).trans_eq (by rw [hwR, hc_norm])
        have hden : R - c ≤ ‖w - (c : ℂ)‖ := by
          have := norm_sub_norm_le w (c : ℂ); rwa [hwR, hc_norm] at this
        exact mul_le_mul (div_le_div₀ (by linarith) hnum (sub_pos.mpr hRc) hden)
          (hbd w hw_re) (norm_nonneg _) (div_nonneg (by linarith) (sub_pos.mpr hRc).le)
  exact ⟨hdiff', hcont', hbd', hform⟩

private theorem norm_le_mul_prod_blaschke_of_rightHalfPlane {G : ℂ → ℂ} {M : ℝ}
    {lam : ℕ → ℝ} (hM : 0 ≤ M) (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k)
    (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : ∀ k, G (lam k : ℂ) = 0) :
    ∀ N : ℕ, ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H {z : ℂ | 0 < z.re} ∧ ContinuousOn H {z : ℂ | 0 ≤ z.re} ∧
      (∀ z : ℂ, 0 ≤ z.re → ‖H z‖ ≤ M) ∧ (∀ k, N ≤ k → H (lam k : ℂ) = 0) ∧
      (∀ x : ℝ, 0 < x →
        ‖G (x : ℂ)‖ = (∏ k ∈ Finset.range N, |x - lam k| / (x + lam k)) * ‖H (x : ℂ)‖) := by
  intro N; induction N with
  | zero => exact ⟨G, hdiff, hcont, hbd, fun k _ ↦ hzero k, fun _ _ ↦ by simp⟩
  | succ N ih =>
    obtain ⟨H, hHd, hHc, hHb, hHz, hHp⟩ := ih
    obtain ⟨hd', hc', hb', hf⟩ :=
      norm_mul_dslope_le_of_rightHalfPlane hM (hpos N) hHd hHc hHb (hHz N le_rfl)
    refine ⟨fun z ↦ (z + (lam N : ℂ)) * dslope H (lam N : ℂ) z, hd', hc', hb',
      fun k hk ↦ ?_, fun x hx ↦ ?_⟩
    · have hne : (lam k : ℂ) ≠ (lam N : ℂ) := by exact_mod_cast hinj.ne (by omega : k ≠ N)
      rw [hf _ hne, hHz k (Nat.le_of_succ_le hk), mul_zero]
    · rw [hHp x hx, Finset.prod_range_succ, mul_assoc]; congr 1
      by_cases hxN : x = lam N
      · subst hxN; simp [hHz N le_rfl]
      · have hne : (x : ℂ) ≠ (lam N : ℂ) := by exact_mod_cast hxN
        have hsum : 0 < x + lam N := by linarith [hpos N]
        rw [hf (x : ℂ) hne, norm_mul, norm_div, ← Complex.ofReal_add, ← Complex.ofReal_sub,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hsum]
        field_simp [hsum.ne', abs_ne_zero.mpr (sub_ne_zero.mpr hxN)]

private theorem eq_zero_of_rightHalfPlane_of_not_summable {G : ℂ → ℂ} {M : ℝ}
    {lam : ℕ → ℝ} (hM : 0 ≤ M) (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k)
    (hdiv : ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)))
    (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : ∀ k, G (lam k : ℂ) = 0) {x : ℝ} (hx : 0 < x) : G (x : ℂ) = 0 := by
  let cx : ℝ := 2 * x / (x ^ 2 + 1)
  have hcx : 0 < cx := by positivity
  have hfac (k : ℕ) : (|x - lam k| / (x + lam k)) ^ 2 ≤
      Real.exp (-cx * (lam k / (1 + (lam k) ^ 2))) := by
    have hden : 0 < x + lam k := by linarith [hpos k]
    have h1 : (|x - lam k| / (x + lam k)) ^ 2 = 1 - 4 * x * lam k / (x + lam k) ^ 2 := by
      rw [div_pow, sq_abs]; field_simp [hden.ne']; ring
    have h2 : cx * (lam k / (1 + (lam k) ^ 2)) ≤ 4 * x * lam k / (x + lam k) ^ 2 := by
      dsimp only [cx]; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (x + lam k) ^ 2 ≤ 2 * (x ^ 2 + 1) * (1 + (lam k) ^ 2) := by
        nlinarith [sq_nonneg (x - lam k), sq_nonneg (x * lam k)]
      nlinarith [mul_pos hx (hpos k)]
    rw [h1]; linarith [Real.add_one_le_exp (-cx * (lam k / (1 + (lam k) ^ 2)))]
  have hsq_le (N : ℕ) : ‖G (x : ℂ)‖ ^ 2 ≤
      M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, lam k / (1 + (lam k) ^ 2)) := by
    obtain ⟨H, _, _, hHb, _, hHp⟩ :=
      norm_le_mul_prod_blaschke_of_rightHalfPlane hM hinj hpos hdiff hcont hbd hzero N
    have hbdN : ‖G (x : ℂ)‖ ≤ M * ∏ k ∈ Finset.range N, |x - lam k| / (x + lam k) := by
      rw [hHp x hx, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hHb (x : ℂ) (by simpa using hx.le))
        (Finset.prod_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (by linarith [hpos k]))
    calc ‖G (x : ℂ)‖ ^ 2 ≤ (M * ∏ k ∈ Finset.range N, |x - lam k| / (x + lam k)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbdN 2
      _ = M ^ 2 * ∏ k ∈ Finset.range N, (|x - lam k| / (x + lam k)) ^ 2 := by
          rw [mul_pow, Finset.prod_pow]
      _ ≤ M ^ 2 * ∏ k ∈ Finset.range N, Real.exp (-cx * (lam k / (1 + (lam k) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun k _ ↦ hfac k) (sq_nonneg M)
      _ = M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, lam k / (1 + (lam k) ^ 2)) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
  have htend_sum := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦
    div_nonneg (hpos k).le (by positivity)).mp hdiv
  have htend : Tendsto (fun N : ℕ ↦
      M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, lam k / (1 + (lam k) ^ 2))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hcx htend_sum)).const_mul (M ^ 2)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hsq_le)) (sq_nonneg _)))

private theorem continuousOn_and_differentiableOn_cpow_integral
    (ρ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure ρ] :
    let Iρ : ℂ → ℂ := fun z ↦
      ∫ t : Set.Icc (0 : ℝ) 1, (if (t : ℝ) = 0 then (0 : ℂ) else ((t : ℝ) : ℂ) ^ z) ∂ρ
    DifferentiableOn ℂ Iρ {z : ℂ | 0 < z.re} ∧ ContinuousOn Iρ {z : ℂ | 0 ≤ z.re} ∧
    (∀ z : ℂ, 0 ≤ z.re → ‖Iρ z‖ ≤ ρ.real Set.univ) := by
  intro Iρ
  let K : ℂ → Set.Icc (0 : ℝ) 1 → ℂ :=
    fun z t ↦ if (t : ℝ) = 0 then (0 : ℂ) else ((t : ℝ) : ℂ) ^ z
  have h0m : MeasurableSet {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) = 0} :=
    (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  have hcoe : Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ ((t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_subtype_coe
  have hKm (z : ℂ) : AEStronglyMeasurable (K z) ρ :=
    (Measurable.ite h0m measurable_const (hcoe.pow_const z)).aestronglyMeasurable
  have hKn (z : ℂ) (hz : 0 ≤ z.re) (t : Set.Icc (0 : ℝ) 1) : ‖K z t‖ ≤ 1 := by
    dsimp only [K]; split_ifs with ht
    · simp
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht))]
      exact Real.rpow_le_one t.2.1 t.2.2 hz
  refine ⟨fun z₀ hz₀ ↦ ?_, continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun z _ ↦ hKm z) (fun z hz ↦ Eventually.of_forall (hKn z hz)) (integrable_const 1)
    (Eventually.of_forall fun t ↦ by
      split_ifs with ht
      · exact continuousOn_const
      · exact (continuous_const.cpow continuous_id fun _ ↦
          Or.inl (by simpa using lt_of_le_of_ne t.2.1 (Ne.symm ht))).continuousOn),
    fun z hz ↦ by simpa [one_mul] using
      norm_integral_le_of_norm_le_const (Eventually.of_forall (hKn z hz))⟩
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hz₀
  let K' : ℂ → Set.Icc (0 : ℝ) 1 → ℂ := fun z t ↦
    if (t : ℝ) = 0 then (0 : ℂ) else Complex.log ((t : ℝ) : ℂ) * ((t : ℝ) : ℂ) ^ z
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K')
    (bound := fun _ ↦ r⁻¹) (Metric.ball_mem_nhds z₀ hr) (Eventually.of_forall hKm)
    (Integrable.of_bound (hKm z₀) 1 (Eventually.of_forall (hKn z₀ hz₀.le)))
    (Measurable.ite h0m measurable_const ((Complex.measurable_log.comp hcoe).mul
      (hcoe.pow_const z₀))).aestronglyMeasurable (Eventually.of_forall fun t z hz ↦ by
      dsimp only [K']; split_ifs with ht
      · simp [hr.le]
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
        have h1 : |z.re - z₀.re| < r := (Complex.abs_re_le_norm (z - z₀)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
        have hzre : r ≤ z.re := by dsimp only [r] at h1 ⊢; linarith [(abs_lt.mp h1).1]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
          ← Complex.ofReal_log htpos.le, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge htpos t.2.2 hzre)
          (abs_nonneg _)).trans (abs_log_mul_rpow_le_inv htpos t.2.2 hr))
    (integrable_const r⁻¹) (Eventually.of_forall fun t z _ ↦ by
      dsimp only [K, K']; split_ifs with ht
      · exact hasDerivAt_const z 0
      · have hne : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lt_of_le_of_ne t.2.1 (Ne.symm ht)).ne'
        simpa [mul_comm] using (hasDerivAt_id z).const_cpow (Or.inl hne))).2).differentiableAt
    |>.differentiableWithinAt

private theorem topologicalClosure_span_insert_one_muntzPower_eq_top_of_not_summable
    {lam : ℕ → ℝ} (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k)
    (hdiv : ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2))) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))).topologicalClosure = ⊤ := by
  by_contra hne
  let U := Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
    (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))
  obtain ⟨φ, hφ_ne, hφ_zero⟩ :=
    exists_strongDual_annihilating_of_ne_top U.isClosed_topologicalClosure hne
  have hφ1 : φ 1 = 0 := hφ_zero 1 (Submodule.le_topologicalClosure U
    (Submodule.subset_span (Set.mem_insert _ _)))
  have hφ_lam (k : ℕ) : φ (muntzPower (lam k) (hpos k).le) = 0 :=
    hφ_zero _ (Submodule.le_topologicalClosure U
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)))
  let Λ : CompactlySupportedContinuousMap (Set.Icc (0 : ℝ) 1) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ φ g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ map_add φ g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun c g ↦ map_smul φ c g.toContinuousMap }
  have hΛ_bdd : ∀ f : CompactlySupportedContinuousMap (Set.Icc (0 : ℝ) 1) ℝ,
      BddAbove (Λ '' Set.Icc 0 f) := fun f ↦ ⟨‖φ‖ * ‖f.toContinuousMap‖, by
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    refine (le_abs_self _).trans ((φ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg φ)))
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro t
    change |g t| ≤ _; rw [abs_of_nonneg (hg0 t)]
    exact (hgf t).trans ((le_abs_self _).trans (f.toContinuousMap.norm_coe_le_norm t))⟩
  obtain ⟨μp, μn, _, _, hΛ_rep⟩ :=
    (TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular Λ).mp hΛ_bdd
  have : IsFiniteMeasure μp := ⟨isCompact_univ.measure_lt_top⟩
  have : IsFiniteMeasure μn := ⟨isCompact_univ.measure_lt_top⟩
  have hrep (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : φ g = ∫ t, g t ∂μp - ∫ t, g t ∂μn :=
    hΛ_rep (CompactlySupportedContinuousMap.continuousMapEquiv g)
  let F : ℂ → ℂ := fun z ↦
    (∫ t : Set.Icc (0 : ℝ) 1, (if (t : ℝ) = 0 then (0 : ℂ) else ((t : ℝ) : ℂ) ^ z) ∂μp) -
    (∫ t : Set.Icc (0 : ℝ) 1, (if (t : ℝ) = 0 then (0 : ℂ) else ((t : ℝ) : ℂ) ^ z) ∂μn)
  obtain ⟨hdp, hcp, hbp⟩ := continuousOn_and_differentiableOn_cpow_integral μp
  obtain ⟨hdn, hcn, hbn⟩ := continuousOn_and_differentiableOn_cpow_integral μn
  have hF_eval (α : ℝ) (hα : 0 < α) : F (α : ℂ) = (φ (muntzPower α hα.le) : ℂ) := by
    have hpt (t : Set.Icc (0 : ℝ) 1) :
        (if (t : ℝ) = 0 then (0 : ℂ) else ((t : ℝ) : ℂ) ^ (α : ℂ)) =
          ((muntzPower α hα.le t : ℝ) : ℂ) := by
      split_ifs with ht
      · simp [ht, Real.zero_rpow hα.ne']
      · exact (Complex.ofReal_cpow t.2.1 α).symm
    dsimp only [F]
    have hI (ρ : Measure (Set.Icc (0 : ℝ) 1)) : (∫ t : Set.Icc (0 : ℝ) 1,
        (if (t : ℝ) = 0 then (0 : ℂ) else ((t : ℝ) : ℂ) ^ (α : ℂ)) ∂ρ) =
        ((∫ t, muntzPower α hα.le t ∂ρ : ℝ) : ℂ) := by simp_rw [hpt]; exact integral_ofReal
    rw [hI μp, hI μn, ← Complex.ofReal_sub, hrep]
  have hF_zero (x : ℝ) (hx : 0 < x) : F (x : ℂ) = 0 :=
    eq_zero_of_rightHalfPlane_of_not_summable (G := F) (M := μp.real Set.univ + μn.real Set.univ)
      (by positivity) hinj hpos hdiv (hdp.sub hdn) (hcp.sub hcn)
      (fun z hz ↦ (norm_sub_le _ _).trans (add_le_add (hbp z hz) (hbn z hz)))
      (fun k ↦ by rw [hF_eval (lam k) (hpos k), hφ_lam k, Complex.ofReal_zero]) hx
  have hker : (Submodule.span ℝ (Set.range fun r : ℕ ↦
      muntzPower (r : ℝ) (Nat.cast_nonneg r))).topologicalClosure ≤
      LinearMap.ker φ.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_eq φ.continuous continuous_const)
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
    cases r with
    | zero => simpa using hφ1
    | succ m =>
      have hm : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have h0 := hF_zero _ hm; rw [hF_eval _ hm] at h0; exact Complex.ofReal_eq_zero.mp h0
  rw [topologicalClosure_span_nat_muntzPower_full, top_le_iff] at hker
  exact hφ_ne (ContinuousLinearMap.ext fun f ↦
    show f ∈ LinearMap.ker φ.toLinearMap by rw [hker]; trivial)

/-! ### Section 2: Necessity via Half-Plane Blaschke Products, Plancherel, and Cauchy Integral -/

private noncomputable def halfPlaneBlaschkeFactor (c : ℝ) (z : ℂ) : ℂ :=
  if c ≤ 1 then (z - (c : ℂ)) / (z + (c : ℂ)) else ((c : ℂ) - z) / ((c : ℂ) + z)

private theorem norm_halfPlaneBlaschkeFactor_le_one {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖halfPlaneBlaschkeFactor c z‖ ≤ 1 := by
  have hden : 0 < ‖z + (c : ℂ)‖ := norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hle : ‖z - (c : ℂ)‖ ≤ ‖z + (c : ℂ)‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, Complex.add_re, Complex.add_im]; nlinarith)
  unfold halfPlaneBlaschkeFactor; split_ifs
  · rw [norm_div, div_le_one hden]; exact hle
  · rw [norm_div, norm_sub_rev, add_comm (c : ℂ) z, div_le_one hden]; exact hle

private theorem norm_halfPlaneBlaschkeFactor_im {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ‖halfPlaneBlaschkeFactor c (Complex.I * (y : ℂ))‖ = 1 := by
  have hden : ‖Complex.I * (y : ℂ) + (c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have heq : ‖Complex.I * (y : ℂ) - (c : ℂ)‖ = ‖Complex.I * (y : ℂ) + (c : ℂ)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [Complex.sq_norm, Complex.normSq_apply])
  unfold halfPlaneBlaschkeFactor; split_ifs
  · rw [norm_div, heq, div_self hden]
  · rw [norm_div, norm_sub_rev, add_comm (c : ℂ), heq, div_self hden]

private theorem hasDerivAt_halfPlaneBlaschkeFactor {c : ℝ} {z : ℂ} (hne : z + (c : ℂ) ≠ 0) :
    HasDerivAt (halfPlaneBlaschkeFactor c)
      (if c ≤ 1 then 2 * (c : ℂ) / (z + (c : ℂ)) ^ 2 else -(2 * (c : ℂ) / (z + (c : ℂ)) ^ 2))
      z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (w - (c : ℂ)) / (w + (c : ℂ)))
      (2 * (c : ℂ) / (z + (c : ℂ)) ^ 2) z := by
    have hd := ((hasDerivAt_id z).sub_const (c : ℂ)).div ((hasDerivAt_id z).add_const (c : ℂ)) hne
    have heq : (1 * (id z + (c : ℂ)) - (id z - (c : ℂ)) * 1) / (id z + (c : ℂ)) ^ 2 =
        2 * (c : ℂ) / (z + (c : ℂ)) ^ 2 := by dsimp [id]; ring
    exact heq ▸ hd
  by_cases hc : c ≤ 1
  · have : halfPlaneBlaschkeFactor c = fun w ↦ (w - (c : ℂ)) / (w + (c : ℂ)) := by
      ext w; simp [halfPlaneBlaschkeFactor, hc]
    simpa [hc, this] using h1
  · have : halfPlaneBlaschkeFactor c = fun w ↦ -((w - (c : ℂ)) / (w + (c : ℂ))) := by
      ext w; simp only [halfPlaneBlaschkeFactor, hc, ↓reduceIte]; rw [← neg_div, neg_sub, add_comm]
    simpa [hc, this] using h1.fun_neg

private theorem summable_two_mul_div_sq_add {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (hsum : Summable (fun k ↦ lam k / (1 + (lam k) ^ 2))) {y : ℝ} (hy : y ≠ 0) :
    Summable (fun k ↦ 2 * lam k / ((lam k) ^ 2 + y ^ 2)) := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (by linarith [hpos k]) (by positivity))
    (fun k ↦ ?_) (hsum.mul_left (2 * (1 + y ^ 2) / y ^ 2))
  have hl : 0 < lam k := hpos k
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (y ^ 2), sq_nonneg (lam k),
    show (1 + (lam k) ^ 2) * y ^ 2 ≤ (1 + y ^ 2) * ((lam k) ^ 2 + y ^ 2) by
      nlinarith [sq_nonneg (y ^ 2), sq_nonneg (lam k)]]

private theorem exists_closedBall_blaschkeFactor_bound {z₀ : ℂ} (hz₀ : 0 < z₀.re ∨ z₀.im ≠ 0) :
    ∃ r > 0, ∃ C > 0, ∀ z ∈ Metric.closedBall z₀ r, ∀ c : ℝ, 0 < c →
      z + (c : ℂ) ≠ 0 ∧ ‖halfPlaneBlaschkeFactor c z - 1‖ ≤ C * (c / (1 + c ^ 2)) := by
  let r : ℝ := if 0 < z₀.re then z₀.re / 2 else |z₀.im| / 2
  have hr : 0 < r := by
    dsimp only [r]; split_ifs with h
    · exact half_pos h
    · exact half_pos (abs_pos.mpr (hz₀.resolve_left h))
  let R : ℝ := ‖z₀‖ + r + 1
  have hR : 0 < R := by positivity
  let C : ℝ := max (4 / r) (8 * R ^ 2 / r)
  refine ⟨r, hr, C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z hz c hc ↦ ?_⟩
  have hz_dist : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hz_norm : ‖z‖ ≤ R := by
    have := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at this; dsimp only [R]; linarith
  have hden_r : r ≤ ‖z + (c : ℂ)‖ := by
    by_cases hre : 0 < z₀.re
    · have hr_eq : r = z₀.re / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hre h
      have h1 : |z.re - z₀.re| ≤ z₀.re / 2 :=
        (Complex.abs_re_le_norm (z - z₀)).trans (hz_dist.trans_eq hr_eq)
      have h2 : z₀.re / 2 ≤ (z + (c : ℂ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]; linarith [(abs_le.mp h1).1]
      exact (hr_eq ▸ h2).trans (Complex.re_le_norm _)
    · have hr_eq : r = |z₀.im| / 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hre
      have h1 : |z.im - z₀.im| ≤ |z₀.im| / 2 :=
        (Complex.abs_im_le_norm (z - z₀)).trans (hz_dist.trans_eq hr_eq)
      have h2 : |z₀.im| / 2 ≤ |(z + (c : ℂ)).im| := by
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]
        have htri := abs_sub_abs_le_abs_sub z₀.im z.im
        rw [abs_sub_comm] at htri; linarith
      exact (hr_eq ▸ h2).trans (Complex.abs_im_le_norm _)
  have hne : z + (c : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hden_r)
  have hden_c : r / (2 * R) * c ≤ ‖z + (c : ℂ)‖ := by
    by_cases hcR : c ≤ 2 * R
    · exact (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith :
        r / (2 * R) * c ≤ r).trans hden_r
    · push Not at hcR
      have hre : c / 2 ≤ (z + (c : ℂ)).re := by
        have := (Complex.abs_re_le_norm z).trans hz_norm
        simp only [Complex.add_re, Complex.ofReal_re]; linarith [neg_abs_le z.re]
      have hrR : r / (2 * R) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        dsimp only [R]; linarith [norm_nonneg z₀]
      exact ((mul_le_mul_of_nonneg_right hrR hc.le).trans_eq (by ring)).trans
        (hre.trans (Complex.re_le_norm _))
  refine ⟨hne, ?_⟩
  unfold halfPlaneBlaschkeFactor; split_ifs with hc1
  · have hsub : (z - (c : ℂ)) / (z + (c : ℂ)) - 1 = -(2 * (c : ℂ)) / (z + (c : ℂ)) := by
      field_simp [hne]; ring
    rw [hsub, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc]
    refine (div_le_div_of_nonneg_left (by positivity) hr hden_r).trans ?_
    refine (show 2 * c / r ≤ (4 / r) * (c / (1 + c ^ 2)) by
      rw [div_mul_div_comm, div_le_div_iff₀ hr (by positivity)]
      nlinarith [mul_pos hc hr, show c ^ 2 ≤ 1 by nlinarith]).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hc1
    have hne' : (c : ℂ) + z ≠ 0 := by rwa [add_comm]
    have hsub : ((c : ℂ) - z) / ((c : ℂ) + z) - 1 = -(2 * z) / ((c : ℂ) + z) := by
      field_simp [hne']; ring
    rw [hsub, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, add_comm (c : ℂ) z]
    have h2 : 2 * ‖z‖ / ‖z + (c : ℂ)‖ ≤ 4 * R ^ 2 / (r * c) :=
      (show 2 * ‖z‖ / ‖z + (c : ℂ)‖ ≤ 2 * R / (r / (2 * R) * c) from
        div_le_div₀ (by positivity) (by linarith) (by positivity) hden_c).trans_eq
        (by field_simp [hr.ne', hR.ne', hc.ne']; ring)
    refine (h2.trans ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 1 + c ^ 2 ≤ 2 * c ^ 2 by nlinarith, show 0 ≤ 4 * R ^ 2 * r by positivity]

private noncomputable def halfPlaneBlaschkeProd (lam : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' k, halfPlaneBlaschkeFactor (lam k) z

private theorem hasProdUniformlyOn_halfPlaneBlaschkeProd {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (hsum : Summable (fun k ↦ lam k / (1 + (lam k) ^ 2))) {z₀ : ℂ} (hz₀ : 0 < z₀.re ∨ z₀.im ≠ 0) :
    ∃ r > 0, HasProdUniformlyOn (fun k z ↦ halfPlaneBlaschkeFactor (lam k) z)
      (halfPlaneBlaschkeProd lam) (Metric.closedBall z₀ r) ∧
      ∀ z ∈ Metric.closedBall z₀ r, ∀ k, z + (lam k : ℂ) ≠ 0 := by
  obtain ⟨r, hr, C, _, hbd⟩ := exists_closedBall_blaschkeFactor_bound hz₀
  refine ⟨r, hr, ?_, fun z hz k ↦ (hbd z hz (lam k) (hpos k)).1⟩
  have hprod := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun k z ↦ halfPlaneBlaschkeFactor (lam k) z - 1)
    (isCompact_closedBall z₀ r) (hsum.mul_left C)
    (Eventually.of_forall fun k z hz ↦ (hbd z hz (lam k) (hpos k)).2) (fun k ↦ by
      refine ContinuousOn.sub ?_ continuousOn_const
      unfold halfPlaneBlaschkeFactor; split_ifs
      · exact (continuousOn_id.sub continuousOn_const).div
          (continuousOn_id.add continuousOn_const) fun z hz ↦ (hbd z hz (lam k) (hpos k)).1
      · exact (continuousOn_const.sub continuousOn_id).div
          (continuousOn_const.add continuousOn_id) fun z hz ↦ by
            rw [add_comm]; exact (hbd z hz (lam k) (hpos k)).1)
  have hfun : (fun n x ↦ 1 + (halfPlaneBlaschkeFactor (lam n) x - 1)) =
      fun k z ↦ halfPlaneBlaschkeFactor (lam k) z := by ext k z; ring
  have hlim : (fun x ↦ ∏' i, (1 + (halfPlaneBlaschkeFactor (lam i) x - 1))) =
      halfPlaneBlaschkeProd lam := by ext z; simp [halfPlaneBlaschkeProd]
  rwa [hfun, hlim] at hprod

private theorem halfPlaneBlaschkeProd_props {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (hsum : Summable (fun k ↦ lam k / (1 + (lam k) ^ 2))) :
    DifferentiableOn ℂ (halfPlaneBlaschkeProd lam) {z : ℂ | 0 < z.re ∨ z.im ≠ 0} ∧
    (∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ‖halfPlaneBlaschkeProd lam z‖ ≤ 1) ∧
    (∀ k, halfPlaneBlaschkeProd lam (lam k : ℂ) = 0) ∧
    (∀ x : ℝ, 0 < x → (∀ k, x ≠ lam k) → halfPlaneBlaschkeProd lam (x : ℂ) ≠ 0) ∧
    (∀ x : ℝ, 0 < x → (halfPlaneBlaschkeProd lam (x : ℂ)).im = 0) ∧
    (∀ y : ℝ, y ≠ 0 → ‖deriv (halfPlaneBlaschkeProd lam) (Complex.I * (y : ℂ))‖ ≤
        ∑' k, 2 * lam k / ((lam k) ^ 2 + y ^ 2)) := by
  let Ω : Set ℂ := {z : ℂ | 0 < z.re ∨ z.im ≠ 0}
  have hloc (z₀ : ℂ) (hz₀ : z₀ ∈ Ω) :
      ∃ r > 0, TendstoUniformlyOn
        (fun N z ↦ ∏ k ∈ Finset.range N, halfPlaneBlaschkeFactor (lam k) z)
        (halfPlaneBlaschkeProd lam) atTop (Metric.closedBall z₀ r) ∧
        ∀ z ∈ Metric.closedBall z₀ r, ∀ k, z + (lam k : ℂ) ≠ 0 := by
    obtain ⟨r, hr, hprod, hne⟩ := hasProdUniformlyOn_halfPlaneBlaschkeProd hpos hsum hz₀
    exact ⟨r, hr, hprod.tendstoUniformlyOn_finsetRange, hne⟩
  have hdiff_fin (z₀ : ℂ) (r : ℝ) (hne : ∀ z ∈ Metric.closedBall z₀ r, ∀ k, z + (lam k : ℂ) ≠ 0)
      (N : ℕ) : DifferentiableOn ℂ
        (fun z ↦ ∏ k ∈ Finset.range N, halfPlaneBlaschkeFactor (lam k) z) (Metric.ball z₀ r) :=
    fun z hz ↦ (HasDerivAt.fun_finsetProd fun k _ ↦
      hasDerivAt_halfPlaneBlaschkeFactor
        (hne z (Metric.ball_subset_closedBall hz) k)).differentiableAt.differentiableWithinAt
  refine ⟨fun z₀ hz₀ ↦ ?_, fun z hz hzne ↦ ?_, fun k ↦ ?_, fun x hx hne ↦ ?_, fun x hx ↦ ?_,
    fun y hy ↦ ?_⟩
  · obtain ⟨r, hr, htend, hne⟩ := hloc z₀ hz₀
    exact (((htend.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall (hdiff_fin z₀ r hne)) Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds z₀ hr)).differentiableWithinAt
  · have hzΩ : z ∈ Ω := (eq_or_lt_of_le hz).elim
      (fun hre ↦ Or.inr fun him ↦ hzne (Complex.ext hre.symm him)) Or.inl
    obtain ⟨r, hr, htend, _⟩ := hloc z hzΩ
    refine le_of_tendsto (htend.tendsto_at (Metric.mem_closedBall_self hr.le)).norm
      (Eventually.of_forall fun N ↦ ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun k _ ↦ norm_halfPlaneBlaschkeFactor_le_one (hpos k) hz
  · obtain ⟨r, hr, htend, _⟩ := hloc (lam k : ℂ) (Or.inl (by simpa using hpos k))
    refine tendsto_nhds_unique (htend.tendsto_at (Metric.mem_closedBall_self hr.le))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop k] with N hN
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by
      unfold halfPlaneBlaschkeFactor; split_ifs <;> simp)).symm
  · obtain ⟨r, hr, C, _, hbd⟩ :=
      exists_closedBall_blaschkeFactor_bound (z₀ := (x : ℂ)) (Or.inl (by simpa using hx))
    have h1 : Summable (fun k ↦ ‖halfPlaneBlaschkeFactor (lam k) (x : ℂ) - 1‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hbd _ (Metric.mem_closedBall_self hr.le) (lam k) (hpos k)).2) (hsum.mul_left C)
    have hfac (k : ℕ) : 1 + (halfPlaneBlaschkeFactor (lam k) (x : ℂ) - 1) ≠ 0 := by
      rw [add_sub_cancel]; unfold halfPlaneBlaschkeFactor
      have hden := (hbd _ (Metric.mem_closedBall_self hr.le) (lam k) (hpos k)).1
      split_ifs
      · exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne k)) hden
      · exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (hne k).symm)) (by rwa [add_comm])
    simpa only [halfPlaneBlaschkeProd, add_sub_cancel] using
      tprod_one_add_ne_zero_of_summable hfac h1
  · obtain ⟨r, hr, htend, _⟩ := hloc (x : ℂ) (Or.inl (by simpa using hx))
    have hreal (N : ℕ) :
        (∏ k ∈ Finset.range N, halfPlaneBlaschkeFactor (lam k) (x : ℂ)).im = 0 := by
      have hval : (∏ k ∈ Finset.range N, halfPlaneBlaschkeFactor (lam k) (x : ℂ)) =
          ((∏ k ∈ Finset.range N, if lam k ≤ 1 then (x - lam k) / (x + lam k)
            else (lam k - x) / (lam k + x) : ℝ) : ℂ) := by
        push_cast; refine Finset.prod_congr rfl fun k _ ↦ ?_
        unfold halfPlaneBlaschkeFactor; split_ifs <;> push_cast <;> rfl
      rw [hval, Complex.ofReal_im]
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
      (htend.tendsto_at (Metric.mem_closedBall_self hr.le)))
      (by simp [Function.comp_def, hreal])
  · obtain ⟨r, hr, htend, hne⟩ := hloc (Complex.I * (y : ℂ)) (Or.inr (by simpa using hy))
    have hpt := ((htend.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.deriv
      (Eventually.of_forall (hdiff_fin (Complex.I * (y : ℂ)) r hne)) Metric.isOpen_ball).tendsto_at
      (Metric.mem_ball_self hr)
    have hsum_y := summable_two_mul_div_sq_add hpos hsum hy
    refine le_of_tendsto hpt.norm (Eventually.of_forall fun N ↦ ?_)
    have hdN := HasDerivAt.fun_finsetProd (u := Finset.range N)
      (f := fun k z ↦ halfPlaneBlaschkeFactor (lam k) z) fun k _ ↦
        hasDerivAt_halfPlaneBlaschkeFactor (hne _ (Metric.mem_closedBall_self hr.le) k)
    change ‖deriv (fun z ↦ ∏ k ∈ Finset.range N, halfPlaneBlaschkeFactor (lam k) z)
        (Complex.I * (y : ℂ))‖ ≤ _
    rw [hdN.deriv]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
      (hsum_y.sum_le_tsum (Finset.range N) fun k _ ↦
        div_nonneg (by linarith [hpos k]) (by positivity)))
    rw [norm_smul, norm_prod, Finset.prod_eq_one fun j _ ↦
      norm_halfPlaneBlaschkeFactor_im (hpos j) y, one_mul]
    have hden_sq : ‖Complex.I * (y : ℂ) + (lam k : ℂ)‖ ^ 2 = (lam k) ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    split_ifs <;> simp [abs_of_pos (hpos k), hden_sq]

private noncomputable def muntzWitnessFun (lam : ℕ → ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ 2 * halfPlaneBlaschkeProd lam z / (z + 1) ^ 4

private theorem norm_add_one_sq_ge {z : ℂ} (hz : 0 ≤ z.re) : 1 + ‖z‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im]; nlinarith

private theorem muntzWitnessFun_props {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (hsum : Summable (fun k ↦ lam k / (1 + (lam k) ^ 2))) :
    let F := muntzWitnessFun lam
    DifferentiableOn ℂ F {z : ℂ | 0 < z.re} ∧ ContinuousOn F {z : ℂ | 0 ≤ z.re} ∧
    (∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ 1 / (1 + ‖z‖ ^ 2)) ∧
    Differentiable ℝ (fun y : ℝ ↦ F (Complex.I * (y : ℂ))) ∧
    (∀ y : ℝ, ‖deriv (fun y : ℝ ↦ F (Complex.I * (y : ℂ))) y‖ ≤
      (1 + 2 * ∑' k, lam k / (1 + (lam k) ^ 2)) / (1 + y ^ 2)) := by
  intro F
  obtain ⟨hBdiff, hBle1, _, _, _, hBderiv⟩ := halfPlaneBlaschkeProd_props hpos hsum
  have hΩ : IsOpen {z : ℂ | 0 < z.re ∨ z.im ≠ 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).union
      (isOpen_ne.preimage Complex.continuous_im)
  have hadd1_ne : ∀ z : ℂ, 0 ≤ z.re → z + 1 ≠ 0 := fun z hz h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hda_nz (z : ℂ) (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
      DifferentiableAt ℂ (fun w ↦ w ^ 2 * halfPlaneBlaschkeProd lam w / (w + 1) ^ 4) z := by
    have hzΩ : z ∈ {w : ℂ | 0 < w.re ∨ w.im ≠ 0} := (eq_or_lt_of_le hz).elim
      (fun hre ↦ Or.inr fun him ↦ hz0 (Complex.ext hre.symm him)) Or.inl
    exact ((differentiableAt_id.pow 2).mul (hBdiff.differentiableAt (hΩ.mem_nhds hzΩ))).div
      ((differentiableAt_id.add (differentiableAt_const 1)).pow 4)
      (pow_ne_zero 4 (hadd1_ne z hz))
  have hnorm_le : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ 1 / (1 + ‖z‖ ^ 2) := fun z hz ↦ by
    dsimp only [F, muntzWitnessFun]; split_ifs with hz0
    · simp only [norm_zero, one_div, inv_nonneg]; positivity
    · have hden4 : (1 + ‖z‖ ^ 2) ^ 2 ≤ ‖z + 1‖ ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (norm_add_one_sq_ge hz) 2
      rw [norm_div, norm_mul, norm_pow, norm_pow]
      calc ‖z‖ ^ 2 * ‖halfPlaneBlaschkeProd lam z‖ / ‖z + 1‖ ^ 4
          ≤ ‖z‖ ^ 2 * 1 / (1 + ‖z‖ ^ 2) ^ 2 := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hBle1 z hz hz0) (sq_nonneg _)) (by positivity) hden4
        _ ≤ 1 / (1 + ‖z‖ ^ 2) := by
            rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg ‖z‖]
  have hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := fun z hz ↦ by
    have hzne : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
    refine ((hda_nz z hz.le hzne).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hzne] with w hw; simp [F, muntzWitnessFun, hw]
  have hden1 (w : ℂ) (hw : 0 ≤ w.re) : 1 ≤ ‖w + 1‖ ^ 4 := by
    have := norm_add_one_sq_ge hw; nlinarith [sq_nonneg ‖w‖, sq_nonneg (‖w + 1‖ ^ 2 - 1)]
  have hcont : ContinuousOn F {z : ℂ | 0 ≤ z.re} := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [Metric.continuousWithinAt_iff]; intro ε hε
      refine ⟨min 1 (Real.sqrt ε), lt_min zero_lt_one (Real.sqrt_pos.mpr hε), fun w hw hwd ↦ ?_⟩
      simp only [dist_zero_right, F, muntzWitnessFun, ↓reduceIte] at hwd ⊢
      split_ifs with hw0
      · simpa using hε
      · rw [norm_div, norm_mul, norm_pow, norm_pow]
        calc ‖w‖ ^ 2 * ‖halfPlaneBlaschkeProd lam w‖ / ‖w + 1‖ ^ 4
            ≤ ‖w‖ ^ 2 * 1 / 1 := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hBle1 w hw hw0) (sq_nonneg _)) zero_lt_one (hden1 w hw)
          _ = ‖w‖ ^ 2 := by ring
          _ < (Real.sqrt ε) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, Real.sqrt_pos.mpr hε])
              (lt_of_lt_of_le hwd (min_le_right _ _))
          _ = ε := Real.sq_sqrt hε.le
    · refine ((hda_nz z hz hz0).continuousAt.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw; simp [F, muntzWitnessFun, hw]
  let g : ℝ → ℂ := fun y ↦ F (Complex.I * (y : ℂ))
  have hg0 : HasDerivAt g 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun y ↦ ?_)
      (by simpa [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    by_cases hy : y = 0
    · simp [hy]
    · simp only [g, F, muntzWitnessFun, Complex.ofReal_zero, mul_zero, ↓reduceIte, sub_zero,
        zero_add]
      have hne : Complex.I * (y : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, norm_smul, norm_inv, Real.norm_eq_abs,
        norm_div, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      calc |y|⁻¹ * (|y| ^ 2 * ‖halfPlaneBlaschkeProd lam (Complex.I * (y : ℂ))‖ /
              ‖Complex.I * (y : ℂ) + 1‖ ^ 4)
          ≤ |y|⁻¹ * (|y| ^ 2 * 1 / 1) := mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hBle1 _ (by simp) hne) (sq_nonneg _)) zero_lt_one
            (hden1 _ (by simp))) (by positivity)
        _ = |y| := by field_simp [abs_ne_zero.mpr hy]
  have hg_ne (y : ℝ) (hy : y ≠ 0) :
      HasDerivAt g (Complex.I * (((2 * (Complex.I * (y : ℂ)) * (1 - Complex.I * (y : ℂ)) /
          (Complex.I * (y : ℂ) + 1) ^ 5) * halfPlaneBlaschkeProd lam (Complex.I * (y : ℂ)) +
        ((Complex.I * (y : ℂ)) ^ 2 / (Complex.I * (y : ℂ) + 1) ^ 4) *
          deriv (halfPlaneBlaschkeProd lam) (Complex.I * (y : ℂ))))) y := by
    let z : ℂ := Complex.I * (y : ℂ)
    have hz1 : z + 1 ≠ 0 := hadd1_ne z (by simp [z])
    have hBda : HasDerivAt (halfPlaneBlaschkeProd lam) (deriv (halfPlaneBlaschkeProd lam) z) z :=
      (hBdiff.differentiableAt (hΩ.mem_nhds (Or.inr (by simp [z, hy])))).hasDerivAt
    have hrat : HasDerivAt (fun w : ℂ ↦ w ^ 2 / (w + 1) ^ 4)
        (2 * z * (1 - z) / (z + 1) ^ 5) z := by
      have hd := (hasDerivAt_pow 2 z).div (((hasDerivAt_id z).add_const 1).pow 4)
        (pow_ne_zero 4 hz1)
      have heq : (↑2 * z ^ (2 - 1) * ((fun x : ℂ ↦ id x + 1) ^ 4) z -
          z ^ 2 * (↑4 * (id z + 1) ^ (4 - 1) * 1)) / ((fun x : ℂ ↦ id x + 1) ^ 4) z ^ 2 =
          2 * z * (1 - z) / (z + 1) ^ 5 := by
        simp only [Pi.pow_apply, id_eq]; norm_num; field_simp [hz1]; ring
      exact heq ▸ hd
    have hcomp := HasDerivAt.scomp y (hrat.mul hBda)
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I)
    rw [smul_eq_mul] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with t ht
    have htne : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht)
    simp only [g, F, muntzWitnessFun, htne, ↓reduceIte, Function.comp_def, Pi.mul_apply]; ring
  refine ⟨hdiff, hcont, hnorm_le, fun y ↦
    if hy : y = 0 then hy ▸ hg0.differentiableAt else (hg_ne y hy).differentiableAt, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy; rw [hg0.deriv, norm_zero]
    have hS : 0 ≤ ∑' k, lam k / (1 + (lam k) ^ 2) :=
      tsum_nonneg fun k ↦ div_nonneg (hpos k).le (by positivity)
    positivity
  · rw [(hg_ne y hy).deriv, norm_mul, Complex.norm_I, one_mul]
    let z : ℂ := Complex.I * (y : ℂ)
    have hzne : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy)
    have hz1_sq : ‖z + 1‖ ^ 2 = 1 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
    have hz1m_sq : ‖1 - z‖ ^ 2 = 1 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
    have hsqrt : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hterm1 : ‖(2 * z * (1 - z) / (z + 1) ^ 5) * halfPlaneBlaschkeProd lam z‖ ≤
        1 / (1 + y ^ 2) := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
        show ‖z‖ = |y| by simp [z],
        show ‖z + 1‖ = Real.sqrt (1 + y ^ 2) by rw [← Real.sqrt_sq (norm_nonneg _), hz1_sq],
        show ‖1 - z‖ = Real.sqrt (1 + y ^ 2) by rw [← Real.sqrt_sq (norm_nonneg _), hz1m_sq],
        show Real.sqrt (1 + y ^ 2) ^ 5 = Real.sqrt (1 + y ^ 2) * (1 + y ^ 2) ^ 2 by
          rw [show (5 : ℕ) = 1 + 2 * 2 from rfl, pow_add, pow_one, pow_mul,
            Real.sq_sqrt (by positivity)],
        show 2 * |y| * Real.sqrt (1 + y ^ 2) / (Real.sqrt (1 + y ^ 2) * (1 + y ^ 2) ^ 2) =
          2 * |y| / (1 + y ^ 2) ^ 2 by field_simp [hsqrt.ne']]
      calc 2 * |y| / (1 + y ^ 2) ^ 2 * ‖halfPlaneBlaschkeProd lam z‖
          ≤ 2 * |y| / (1 + y ^ 2) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hBle1 z (by simp [z]) hzne) (by positivity)
        _ ≤ 1 / (1 + y ^ 2) := by
            rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    have hterm2 : ‖(z ^ 2 / (z + 1) ^ 4) * deriv (halfPlaneBlaschkeProd lam) z‖ ≤
        (2 * ∑' k, lam k / (1 + (lam k) ^ 2)) / (1 + y ^ 2) := by
      rw [norm_mul, norm_div, norm_pow, norm_pow, show ‖z‖ = |y| by simp [z], sq_abs,
        show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hz1_sq]
      have hbd_tsum : y ^ 2 / (1 + y ^ 2) * (∑' k, 2 * lam k / ((lam k) ^ 2 + y ^ 2)) ≤
          2 * ∑' k, lam k / (1 + (lam k) ^ 2) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine ((summable_two_mul_div_sq_add hpos hsum hy).mul_left _).tsum_le_tsum
          (fun k ↦ ?_) (hsum.mul_left 2)
        have hl : 0 < lam k := hpos k
        rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (y ^ 2), sq_nonneg (lam k)]
      calc y ^ 2 / (1 + y ^ 2) ^ 2 * ‖deriv (halfPlaneBlaschkeProd lam) z‖
          ≤ y ^ 2 / (1 + y ^ 2) ^ 2 * (∑' k, 2 * lam k / ((lam k) ^ 2 + y ^ 2)) :=
            mul_le_mul_of_nonneg_left (hBderiv y hy) (by positivity)
        _ = (y ^ 2 / (1 + y ^ 2) * (∑' k, 2 * lam k / ((lam k) ^ 2 + y ^ 2))) / (1 + y ^ 2) := by
            field_simp [(show 1 + y ^ 2 ≠ 0 by positivity)]
        _ ≤ (2 * ∑' k, lam k / (1 + (lam k) ^ 2)) / (1 + y ^ 2) :=
            div_le_div_of_nonneg_right hbd_tsum (by positivity)
    exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

private theorem integrable_invFourier_muntzWitnessFun {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (hsum : Summable (fun k ↦ lam k / (1 + (lam k) ^ 2))) :
    Integrable (fun t : ℝ ↦ (2 * Real.pi)⁻¹ • ∫ y : ℝ,
      Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * muntzWitnessFun lam (Complex.I * (y : ℂ))) := by
  let g : ℝ → ℂ := fun y ↦ muntzWitnessFun lam (Complex.I * (y : ℂ))
  let φ : ℝ → ℂ := fun t ↦ (2 * Real.pi)⁻¹ • 𝓕 g (-(2 * Real.pi)⁻¹ * t)
  obtain ⟨_, _, hnorm_le, hg_diff, hg'_bd⟩ := muntzWitnessFun_props hpos hsum
  have hg_norm (y : ℝ) : ‖g y‖ ≤ (1 + y ^ 2)⁻¹ := by
    simpa [g, one_div] using hnorm_le (Complex.I * (y : ℂ)) (by simp)
  have hL2 {h : ℝ → ℂ} {D : ℝ} (hm : AEStronglyMeasurable h volume)
      (hb : ∀ y, ‖h y‖ ≤ D * (1 + y ^ 2)⁻¹) : MemLp h 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hm).mpr
      ((integrable_inv_one_add_sq.const_mul (D ^ 2)).mono' (hm.norm.pow 2)
        (Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hinv : ((1 + y ^ 2)⁻¹) ^ 2 ≤ (1 + y ^ 2)⁻¹ := by
      rw [sq, mul_le_iff_le_one_right (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
    exact ((pow_le_pow_left₀ (norm_nonneg _) (hb y) 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_left hinv (sq_nonneg D))
  have hg_int : Integrable g :=
    integrable_inv_one_add_sq.mono' hg_diff.continuous.aestronglyMeasurable
      (Eventually.of_forall hg_norm)
  have hg_L2 : MemLp g 2 volume :=
    hL2 (D := 1) hg_diff.continuous.aestronglyMeasurable fun y ↦ by simpa using hg_norm y
  let C' : ℝ := 1 + 2 * ∑' k, lam k / (1 + (lam k) ^ 2)
  have hg'_meas : AEStronglyMeasurable (deriv g) volume := aestronglyMeasurable_deriv g volume
  have hg'_le (y : ℝ) : ‖deriv g y‖ ≤ C' * (1 + y ^ 2)⁻¹ := by
    have h := hg'_bd y; rwa [div_eq_mul_inv] at h
  have hg'_int : Integrable (deriv g) :=
    (integrable_inv_one_add_sq.const_mul C').mono' hg'_meas (Eventually.of_forall hg'_le)
  have hg'_L2 : MemLp (deriv g) 2 volume := hL2 hg'_meas hg'_le
  have hFg_L2 := hg_int.memLp_fourier_two hg_L2
  have hFg'_L2 := hg'_int.memLp_fourier_two hg'_L2
  have hscale_ne : -(2 * Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hpi_c : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hφ_sq : Integrable (fun t : ℝ ↦ ‖φ t‖ ^ 2) :=
    (((memLp_two_iff_integrable_sq_norm hFg_L2.aestronglyMeasurable).mp hFg_L2).comp_mul_left'
      hscale_ne).const_mul ((2 * Real.pi)⁻¹ ^ 2) |>.congr (Eventually.of_forall fun t ↦ by
        dsimp only [φ]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), mul_pow])
  have htφ_sq : Integrable (fun t : ℝ ↦ ‖(t : ℂ) * φ t‖ ^ 2) := by
    have hfd := Real.fourier_deriv hg_int hg_diff hg'_int
    refine (((memLp_two_iff_integrable_sq_norm hFg'_L2.aestronglyMeasurable).mp
      hFg'_L2).comp_mul_left' hscale_ne).const_mul ((2 * Real.pi)⁻¹ ^ 2) |>.congr
      (Eventually.of_forall fun t ↦ ?_)
    have hrel : 𝓕 (deriv g) (-(2 * Real.pi)⁻¹ * t) =
        -(2 * (Real.pi : ℂ) * Complex.I) * ((t : ℂ) * φ t) := by
      rw [hfd]; dsimp only [φ]; rw [smul_eq_mul, Complex.real_smul]; push_cast; field_simp [hpi_c]
    dsimp only; rw [hrel, norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi by simp [abs_of_pos Real.pi_pos], mul_pow]
    field_simp [(show (2 * Real.pi : ℝ) ≠ 0 by positivity)]
  have hφ_cont : Continuous φ :=
    (hg_int.continuous_fourier.comp (continuous_const.mul continuous_id : Continuous fun t : ℝ ↦
      -(2 * Real.pi)⁻¹ * t)).const_smul (2 * Real.pi)⁻¹
  have hφ_int : Integrable φ := by
    refine ((integrable_inv_one_add_sq.add hφ_sq).add htφ_sq).const_mul (1 / 2) |>.mono'
      hφ_cont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have ht1 : 0 < 1 + t ^ 2 := by positivity
    change ‖φ t‖ ≤ (1 / 2) * ((1 + t ^ 2)⁻¹ + ‖φ t‖ ^ 2 + ‖(t : ℂ) * φ t‖ ^ 2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_le_mul_iff_right₀ ht1]
    have hmul : (1 + t ^ 2) * ((1 / 2) * ((1 + t ^ 2)⁻¹ + ‖φ t‖ ^ 2 + t ^ 2 * ‖φ t‖ ^ 2)) =
        (1 + (1 + t ^ 2) ^ 2 * ‖φ t‖ ^ 2) / 2 := by field_simp [ht1.ne']; ring
    rw [hmul]; nlinarith [sq_nonneg (1 - (1 + t ^ 2) * ‖φ t‖)]
  exact hφ_int.congr (Eventually.of_forall fun t ↦ by
    dsimp only [φ]; rw [Real.fourier_eq']; congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g]; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; field_simp [hpi_c])

private theorem integral_inv_sub_im_eq_pi {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Y : ℝ ↦ ∫ y in (-Y)..Y, (1 : ℂ) / ((a : ℂ) - (y : ℂ) * Complex.I))
      atTop (𝓝 (Real.pi : ℂ)) := by
  have hrew (Y : ℝ) : (∫ y in (-Y)..Y, (1 : ℂ) / ((a : ℂ) - (y : ℂ) * Complex.I)) =
      Complex.ofReal (∫ y in (-Y)..Y, a / (a ^ 2 + y ^ 2)) := by
    have hpt (y : ℝ) : (1 : ℂ) / ((a : ℂ) - (y : ℂ) * Complex.I) =
        ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) + Complex.I * ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      have hden : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show a ^ 2 + y ^ 2 ≠ 0 by positivity)
      have hne : (a : ℂ) - (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      push_cast; field_simp [hne, hden]; ring_nf; simp [Complex.I_sq]
    simp_rw [hpt]
    have hden_ne (y : ℝ) : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-Y) Y :=
      (Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.add (continuous_id.pow 2)) hden_ne)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun y : ℝ ↦ Complex.I * ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-Y) Y :=
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div
        (continuous_const.add (continuous_id.pow 2)) hden_ne))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hodd : (∫ y in (-Y)..Y, y / (a ^ 2 + y ^ 2)) = 0 := by
      have h1 := intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ y / (a ^ 2 + y ^ 2))
        (a := -Y) (b := Y)
      simp only [neg_neg, neg_div, neg_sq, intervalIntegral.integral_neg] at h1; linarith
    simp [hodd]
  have hlim : Tendsto (fun Y : ℝ ↦ ∫ y in (-Y)..Y, a / (a ^ 2 + y ^ 2)) atTop (𝓝 Real.pi) := by
    have heval (Y : ℝ) : (∫ y in (-Y)..Y, a / (a ^ 2 + y ^ 2)) =
        Real.arctan (Y / a) - Real.arctan (-Y / a) := by
      have hcomp := intervalIntegral.integral_comp_div
        (f := fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (a := -Y) (b := Y) ha.ne'
      rw [integral_inv_one_add_sq] at hcomp
      have hpt (y : ℝ) : a / (a ^ 2 + y ^ 2) = a⁻¹ * (1 + (y / a) ^ 2)⁻¹ := by field_simp [ha.ne']
      simp_rw [hpt, intervalIntegral.integral_const_mul]
      rw [hcomp, smul_eq_mul, inv_mul_cancel_left₀ ha.ne']
    simp_rw [heval]
    simpa [sub_neg_eq_add, add_halves] using
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (tendsto_id.atTop_div_const ha)).sub
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        (tendsto_neg_atTop_atBot.atBot_div_const ha))
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).congr (fun Y ↦ (hrew Y).symm)

private theorem cauchy_rightHalfPlane_of_decay {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ 1 / (1 + ‖z‖ ^ 2)) {x : ℝ} (hx : 0 < x) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ)) =
      F (x : ℂ) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let H : ℂ → ℂ := dslope F (x : ℂ)
  have hHdiff : DifferentiableOn ℂ H {z : ℂ | 0 < z.re} :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds (by simpa using hx))).mpr hdiff
  have hH_ne (w : ℂ) (hw : w ≠ (x : ℂ)) : H w = (F w - F (x : ℂ)) / (w - (x : ℂ)) := by
    dsimp only [H]; rw [dslope_of_ne F hw, slope_def_field]
  have hHcont : ContinuousOn H {z : ℂ | 0 ≤ z.re} := fun z hz ↦ by
    by_cases hzpos : 0 < z.re
    · exact (hHdiff.differentiableAt (hopen.mem_nhds hzpos)).continuousAt.continuousWithinAt
    · have hzne : z ≠ (x : ℂ) := fun h ↦ by rw [h] at hzpos; simp at hzpos; linarith
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (((hcont z hz).sub continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hzne))
        ?_ (hH_ne z hzne)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzne)] with w hw using hH_ne w hw
  have hbound_R (R : ℝ) (hR : x < R) (y : ℝ) :
      ‖F ((R : ℂ) + (y : ℂ) * Complex.I) / (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (R - x)⁻¹ * (1 + y ^ 2)⁻¹ := by
    have hRx : 0 < R - x := sub_pos.mpr hR
    rw [norm_div]
    have hsq : y ^ 2 ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [sq_nonneg R]
    have hnum : ‖F ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (1 + y ^ 2)⁻¹ :=
      (hbd _ (by simp [(hx.trans hR).le])).trans
        (by rw [one_div]; exact inv_anti₀ (by positivity) (by linarith))
    have hden : R - x ≤ ‖(((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
      simpa using Complex.re_le_norm (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    exact (div_le_div₀ (by positivity) hnum hRx hden).trans_eq (by ring)
  have hstepR (R : ℝ) (hR : x < R) :
      Complex.I * (∫ y : ℝ, F ((R : ℂ) + (y : ℂ) * Complex.I) /
          (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ, F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ))) =
        2 * (Real.pi : ℂ) * Complex.I * F (x : ℂ) := by
    have hR0 : 0 < R := hx.trans hR
    have hRx : 0 < R - x := sub_pos.mpr hR
    have hrect (Y : ℝ) :
        (∫ u in (0 : ℝ)..R, H ((u : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (0 : ℝ)..R, H ((u : ℂ) + (Y : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-Y)..Y, H ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-Y)..Y, H ((0 : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      let z₁ : ℂ := ((0 : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I
      let w₁ : ℂ := (R : ℂ) + (Y : ℂ) * Complex.I
      have hsub1 : (Set.uIcc z₁.re w₁.re ×ℂ Set.uIcc z₁.im w₁.im) ⊆ {z : ℂ | 0 ≤ z.re} :=
        fun z hz ↦ (show z.re ∈ Set.Icc 0 R by simpa [z₁, w₁, Set.uIcc_of_le hR0.le] using hz.1).1
      have hsub2 : (Set.Ioo (min z₁.re w₁.re) (max z₁.re w₁.re) ×ℂ
          Set.Ioo (min z₁.im w₁.im) (max z₁.im w₁.im)) ⊆ {z : ℂ | 0 < z.re} :=
        fun z hz ↦ (show z.re ∈ Set.Ioo 0 R by
          simpa [z₁, w₁, min_eq_left hR0.le, max_eq_right hR0.le] using hz.1).1
      simpa [z₁, w₁, smul_eq_mul] using
        Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
          H z₁ w₁ (hHcont.mono hsub1) (hHdiff.mono hsub2)
    have hhoriz (s : ℝ) (hs : s = 1 ∨ s = -1) :
        Tendsto (fun Y : ℝ ↦ ∫ u in (0 : ℝ)..R, H ((u : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun Y : ℝ ↦ R * ((1 + ‖F (x : ℂ)‖) / Y)) ?_
        (by simpa [mul_zero] using (tendsto_const_nhds.div_atTop tendsto_id).const_mul R)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      have hYabs : |s * Y| = Y := by rcases hs with rfl | rfl <;> simp [abs_of_pos hY]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_).trans (by
        rw [sub_zero, abs_of_pos hR0, mul_comm])
      have hu0 : 0 ≤ u := (Set.uIoc_of_le hR0.le ▸ hu).1.le
      let w : ℂ := (u : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I
      have hwne : w ≠ (x : ℂ) := fun h ↦ by
        have := congrArg Complex.im h; simp [w] at this
        rcases hs with rfl | rfl <;> simp [hY.ne'] at this
      rw [show H ((u : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I) = H w from rfl, hH_ne w hwne, norm_div]
      have hFw : ‖F w‖ ≤ 1 := (hbd w (by simp [w, hu0])).trans
        (div_le_one_of_le₀ (by linarith [sq_nonneg ‖w‖]) (by positivity))
      have hden : Y ≤ ‖w - (x : ℂ)‖ :=
        hYabs.symm.trans_le ((show |s * Y| = |(w - (x : ℂ)).im| by simp [w]).trans_le
          (Complex.abs_im_le_norm _))
      exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (by linarith)) hY hden
    have hint_R : Integrable (fun y : ℝ ↦
        F ((R : ℂ) + (y : ℂ) * Complex.I) / (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
      (integrable_inv_one_add_sq.const_mul (R - x)⁻¹).mono'
        ((hcont.comp_continuous (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))
          fun _ ↦ by simp [hR0.le]).div (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)) fun _ h ↦ by
            have := congrArg Complex.re h; simp at this; linarith).aestronglyMeasurable
        (Eventually.of_forall (hbound_R R hR))
    have hint_L : Integrable (fun y : ℝ ↦
        F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ))) :=
      (integrable_inv_one_add_sq.const_mul x⁻¹).mono'
        ((hcont.comp_continuous (continuous_const.mul Complex.continuous_ofReal)
          fun _ ↦ by simp).div (continuous_const.sub
          (continuous_const.mul Complex.continuous_ofReal))
          fun _ h ↦ by have := congrArg Complex.re h; simp at this; linarith).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          rw [norm_div]
          have hnum : ‖F (Complex.I * (y : ℂ))‖ ≤ (1 + y ^ 2)⁻¹ := by
            simpa [one_div] using hbd (Complex.I * (y : ℂ)) (by simp)
          have hden : x ≤ ‖(x : ℂ) - Complex.I * (y : ℂ)‖ := by
            simpa using Complex.re_le_norm ((x : ℂ) - Complex.I * (y : ℂ))
          exact (div_le_div₀ (by positivity) hnum hx hden).trans_eq (by ring))
    have hright : Tendsto (fun Y : ℝ ↦ ∫ y in (-Y)..Y, H ((R : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 ((∫ y : ℝ, F ((R : ℂ) + (y : ℂ) * Complex.I) /
            (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)) - F (x : ℂ) * (Real.pi : ℂ))) := by
      have hsplit (Y : ℝ) : (∫ y in (-Y)..Y, H ((R : ℂ) + (y : ℂ) * Complex.I)) =
          (∫ y in (-Y)..Y, F ((R : ℂ) + (y : ℂ) * Complex.I) /
            (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          F (x : ℂ) * (∫ y in (-Y)..Y, (1 : ℂ) / (((R - x : ℝ) : ℂ) - (y : ℂ) * Complex.I)) := by
        have hpt (y : ℝ) : H ((R : ℂ) + (y : ℂ) * Complex.I) =
            F ((R : ℂ) + (y : ℂ) * Complex.I) / (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
            F (x : ℂ) * ((1 : ℂ) / (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
          rw [hH_ne _ fun h ↦ by have := congrArg Complex.re h; simp at this; linarith]
          push_cast; ring
        have hi2 : IntervalIntegrable (fun y : ℝ ↦
            F (x : ℂ) * ((1 : ℂ) / (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I))) volume (-Y) Y :=
          (continuous_const.mul (continuous_const.div
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ h ↦ by
              have := congrArg Complex.re h; simp at this; linarith)).intervalIntegrable _ _
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub hint_R.intervalIntegrable hi2,
          intervalIntegral.integral_const_mul]
        congr 2
        simpa [sub_eq_add_neg, neg_mul] using (intervalIntegral.integral_comp_neg
          (f := fun y : ℝ ↦ (1 : ℂ) / (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          (a := -Y) (b := Y)).symm
      simp_rw [hsplit]
      exact (intervalIntegral_tendsto_integral hint_R tendsto_neg_atTop_atBot tendsto_id).sub
        ((integral_inv_sub_im_eq_pi hRx).const_mul (F (x : ℂ)))
    have hleft : Tendsto (fun Y : ℝ ↦ -(∫ y in (-Y)..Y, H ((0 : ℂ) + (y : ℂ) * Complex.I))) atTop
        (𝓝 ((∫ y : ℝ, F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ))) -
          F (x : ℂ) * (Real.pi : ℂ))) := by
      have hsplit (Y : ℝ) : -(∫ y in (-Y)..Y, H ((0 : ℂ) + (y : ℂ) * Complex.I)) =
          (∫ y in (-Y)..Y, F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ))) -
          F (x : ℂ) * (∫ y in (-Y)..Y, (1 : ℂ) / ((x : ℂ) - (y : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_neg]
        have hpt (y : ℝ) : -H ((0 : ℂ) + (y : ℂ) * Complex.I) =
            F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ)) -
            F (x : ℂ) * ((1 : ℂ) / ((x : ℂ) - (y : ℂ) * Complex.I)) := by
          rw [hH_ne _ fun h ↦ by have := congrArg Complex.re h; simp at this; linarith]
          rw [zero_add, mul_comm (y : ℂ) Complex.I, ← div_neg, neg_sub]; ring
        have hi2 : IntervalIntegrable (fun y : ℝ ↦
            F (x : ℂ) * ((1 : ℂ) / ((x : ℂ) - (y : ℂ) * Complex.I))) volume (-Y) Y :=
          (continuous_const.mul (continuous_const.div
            (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) fun _ h ↦ by
              have := congrArg Complex.re h; simp at this; linarith)).intervalIntegrable _ _
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub hint_L.intervalIntegrable hi2,
          intervalIntegral.integral_const_mul]
      simp_rw [hsplit]
      exact (intervalIntegral_tendsto_integral hint_L tendsto_neg_atTop_atBot tendsto_id).sub
        ((integral_inv_sub_im_eq_pi hx).const_mul (F (x : ℂ)))
    have hcomb := (((hhoriz (-1) (Or.inr rfl)).sub (hhoriz 1 (Or.inl rfl))).add
      (hright.const_mul Complex.I)).add (hleft.const_mul Complex.I)
    have hcomb0 : Tendsto (fun Y : ℝ ↦
        (∫ u in (0 : ℝ)..R, H ((u : ℂ) + ((-1 * Y : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (0 : ℝ)..R, H ((u : ℂ) + ((1 * Y : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-Y)..Y, H ((R : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * -(∫ y in (-Y)..Y, H ((0 : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun Y ↦ by
        simpa [neg_one_mul, one_mul, mul_neg, sub_eq_add_neg] using (hrect Y).symm
    linear_combination tendsto_nhds_unique hcomb hcomb0
  have htail : Tendsto (fun R : ℝ ↦
      Complex.I * ∫ y : ℝ, F ((R : ℂ) + (y : ℂ) * Complex.I) /
        (((R - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ Real.pi / (R - x)) ?_
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
    filter_upwards [eventually_gt_atTop x] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_inv_one_add_sq.const_mul _)
      (Eventually.of_forall (hbound_R R hR))).trans_eq ?_)
    rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_eq_div]
  have hfinal : Complex.I * (∫ y : ℝ, F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ))) =
      2 * (Real.pi : ℂ) * Complex.I * F (x : ℂ) := by
    have h1 := htail.add (tendsto_const_nhds (x :=
      Complex.I * ∫ y : ℝ, F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ))))
    rw [zero_add] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop x] with R hR using (hstepR R hR).symm))
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hcancel : ∫ y : ℝ, F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ)) =
      2 * (Real.pi : ℂ) * F (x : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero (hfinal.trans (by ring))
  rw [hcancel]; field_simp [hpi]

private theorem topologicalClosure_span_insert_one_muntzPower_ne_top_of_summable
    {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (hsum : Summable (fun k ↦ lam k / (1 + (lam k) ^ 2))) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))).topologicalClosure ≠ ⊤ := by
  let F := muntzWitnessFun lam
  obtain ⟨hFdiff, hFcont, hFbd, _, _⟩ := muntzWitnessFun_props hpos hsum
  obtain ⟨_, _, hBzero, hBne0, hBim0, _⟩ := halfPlaneBlaschkeProd_props hpos hsum
  let φ : ℝ → ℂ := fun t ↦ (2 * Real.pi)⁻¹ •
    ∫ y : ℝ, Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * F (Complex.I * (y : ℂ))
  have hφ_int : Integrable φ := integrable_invFourier_muntzWitnessFun hpos hsum
  let ψ : ℝ → ℝ := fun t ↦ (φ t).re
  have hψ_int : IntegrableOn ψ (Set.Ioi 0) volume := hφ_int.re.integrableOn
  have hlaplace (x : ℝ) (hx : 0 < x) :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * ψ t = (F (x : ℂ)).re := by
    have hcomplex : ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-x * t) : ℝ) : ℂ) * φ t = F (x : ℂ) := by
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦
          Complex.exp (-((x : ℂ) - Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)) *
            F (Complex.I * (p.2 : ℂ))) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
        refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).mul_prod
          integrable_inv_one_add_sq).mono'
          (((Complex.continuous_exp.comp (((continuous_const.sub
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg).mul
            (Complex.continuous_ofReal.comp continuous_fst))).mul
            (hFcont.comp_continuous (continuous_const.mul (Complex.continuous_ofReal.comp
              continuous_snd)) fun _ ↦ by simp)).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ ?_)
        rw [norm_mul, Complex.norm_exp,
          show (-((x : ℂ) - Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)).re = -x * p.1 by
            simp [Complex.mul_re]]
        exact mul_le_mul_of_nonneg_left
          (by simpa [one_div] using hFbd (Complex.I * (p.2 : ℂ)) (by simp)) (Real.exp_pos _).le
      have hlhs : ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-x * t) : ℝ) : ℂ) * φ t =
          (2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ∫ y : ℝ,
            Complex.exp (-((x : ℂ) - Complex.I * (y : ℂ)) * (t : ℂ)) *
              F (Complex.I * (y : ℂ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [φ]
        rw [Complex.real_smul, ← mul_assoc, mul_comm ((Real.exp (-x * t) : ℝ) : ℂ), mul_assoc,
          ← integral_const_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hlhs, MeasureTheory.integral_integral_swap (f := fun t y : ℝ ↦
        Complex.exp (-((x : ℂ) - Complex.I * (y : ℂ)) * (t : ℂ)) * F (Complex.I * (y : ℂ)))
        hprod_int]
      have hinner (y : ℝ) : (∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((x : ℂ) - Complex.I * (y : ℂ)) * (t : ℂ)) * F (Complex.I * (y : ℂ))) =
          F (Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ)) := by
        rw [integral_mul_const]
        have he := integral_exp_mul_complex_Ioi
          (by simp [hx] : (-((x : ℂ) - Complex.I * (y : ℂ))).re < 0) 0
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at he
        rw [he, div_neg, neg_div, neg_neg, one_div]; ring
      simp_rw [hinner]
      exact cauchy_rightHalfPlane_of_decay hFdiff hFcont hFbd hx
    have hint : IntegrableOn (fun t : ℝ ↦ ((Real.exp (-x * t) : ℝ) : ℂ) * φ t)
        (Set.Ioi (0 : ℝ)) volume :=
      hφ_int.integrableOn.norm.mono' (((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
        hφ_int.aestronglyMeasurable).restrict) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])))
    have hre := congrArg Complex.re hcomplex
    rw [← RCLike.re_to_complex, ← integral_re hint] at hre; rw [← hre]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (Complex.re_ofReal_mul _ _).symm
  let e : ℝ → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨Real.exp (-max t 0), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0])⟩
  have he_cont : Continuous e :=
    (Real.continuous_exp.comp (continuous_id.max continuous_const).neg).subtype_mk _
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hbd_f (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
      ‖(f (e t) - f x0) * ψ t‖ ≤ (2 * ‖f‖) * ‖ψ t‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by linarith [f.norm_coe_le_norm (e t), f.norm_coe_le_norm x0])) (norm_nonneg _)
  have hint_f (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
      IntegrableOn (fun t : ℝ ↦ (f (e t) - f x0) * ψ t) (Set.Ioi (0 : ℝ)) volume :=
    (hψ_int.norm.const_mul (2 * ‖f‖)).mono'
      (((f.continuous.comp he_cont).sub continuous_const).aestronglyMeasurable.mul
        hψ_int.aestronglyMeasurable) (Eventually.of_forall (hbd_f f))
  let Λ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t in Set.Ioi (0 : ℝ), (f (e t) - f x0) * ψ t
      map_add' := fun f g ↦ by
        simp_rw [show ∀ t : ℝ, ((f + g) (e t) - (f + g) x0) * ψ t =
          (f (e t) - f x0) * ψ t + (g (e t) - g x0) * ψ t from fun t ↦ by simp; ring]
        exact integral_add (hint_f f) (hint_f g)
      map_smul' := fun c f ↦ by
        simp_rw [show ∀ t : ℝ, ((c • f) (e t) - (c • f) x0) * ψ t =
          c * ((f (e t) - f x0) * ψ t) from fun t ↦ by simp; ring, integral_const_mul]; rfl }
    (2 * ∫ t in Set.Ioi (0 : ℝ), ‖ψ t‖) fun f ↦
      (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hψ_int.norm.const_mul _)
        (Eventually.of_forall (hbd_f f))).trans_eq (by rw [integral_const_mul]; ring))
  have hΛ_pow (α : ℝ) (hα : 0 < α) : Λ (muntzPower α hα.le) = (F (α : ℂ)).re := by
    change ∫ t in Set.Ioi (0 : ℝ), (muntzPower α hα.le (e t) - muntzPower α hα.le x0) * ψ t = _
    rw [← hlaplace α hα]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [muntzPower_apply, e, x0, max_eq_left (Set.mem_Ioi.mp ht).le,
      Real.zero_rpow hα.ne', sub_zero, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  have ⟨μ, hμ_pos, hμ_ne⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ k, μ ≠ lam k := by
    have hnot : ¬ Set.Ioi (0 : ℝ) ⊆ Set.range lam := fun hsub ↦ by
      have h0 := ((Set.countable_range lam).mono hsub).measure_zero volume
      rw [Real.volume_Ioi] at h0; exact ENNReal.top_ne_zero h0
    obtain ⟨μ, hμ, hnotm⟩ := Set.not_subset.mp hnot
    exact ⟨μ, hμ, fun k hk ↦ hnotm ⟨k, hk.symm⟩⟩
  have hΛ_μ : Λ (muntzPower μ hμ_pos.le) ≠ 0 := by
    rw [hΛ_pow μ hμ_pos]; intro hre0
    have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ_pos.ne'
    have hFne : F (μ : ℂ) ≠ 0 := by
      dsimp only [F, muntzWitnessFun]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμne]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hμne) (hBne0 μ hμ_pos hμ_ne))
        (pow_ne_zero 4 (by exact_mod_cast (show μ + 1 ≠ 0 by linarith)))
    have hFim : (F (μ : ℂ)).im = 0 := by
      dsimp only [F, muntzWitnessFun]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμne,
        show halfPlaneBlaschkeProd lam (μ : ℂ) = ((halfPlaneBlaschkeProd lam (μ : ℂ)).re : ℂ) from
          Complex.ext rfl (by simp [hBim0 μ hμ_pos]),
        show (μ : ℂ) ^ 2 * ((halfPlaneBlaschkeProd lam (μ : ℂ)).re : ℂ) / ((μ : ℂ) + 1) ^ 4 =
          ((μ ^ 2 * (halfPlaneBlaschkeProd lam (μ : ℂ)).re / (μ + 1) ^ 4 : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_im]
    exact hFne (Complex.ext hre0 hFim)
  intro htop
  have hker : (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))).topologicalClosure ≤
      LinearMap.ker Λ.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_eq Λ.continuous continuous_const)
    rw [Submodule.span_le]; rintro _ (rfl | ⟨k, rfl⟩)
    · change ∫ t in Set.Ioi (0 : ℝ), ((1 : ℝ) - 1) * ψ t = 0; simp
    · change Λ (muntzPower (lam k) (hpos k).le) = 0
      rw [hΛ_pow (lam k) (hpos k)]; simp [F, muntzWitnessFun, hBzero k]
  rw [htop, top_le_iff] at hker
  exact hΛ_μ (show muntzPower μ hμ_pos.le ∈ LinearMap.ker Λ.toLinearMap by rw [hker]; trivial)

/-! ### Section 3: Full Müntz–Szász Theorems and Zero-Accumulating Witnesses -/

/-- **Full Müntz–Szász theorem on $C([0, 1], \mathbb{R})$ (Borwein–Erdélyi, sequence form)**:
for any injective sequence $(\lambda_k)_{k \in \mathbb{N}}$ of strictly positive real exponents
(with no positive lower bound assumed), the linear span of $\{1\} \cup \{t^{\lambda_k}\}$ is
uniformly dense in $C([0, 1], \mathbb{R})$ if and only if
$\sum_{k=0}^\infty \lambda_k / (1 + \lambda_k^2) = \infty$. -/
theorem topologicalClosure_span_insert_one_muntzPower_eq_top_iff_summable_div_one_add_sq
    {lam : ℕ → ℝ} (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ muntzPower (lam k) (hpos k).le))).topologicalClosure = ⊤ ↔
      ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)) :=
  ⟨fun htop hsum ↦ topologicalClosure_span_insert_one_muntzPower_ne_top_of_summable hpos hsum htop,
    topologicalClosure_span_insert_one_muntzPower_eq_top_of_not_summable hinj hpos⟩

/-- **Full Müntz–Szász theorem on $C([0, 1], \mathbb{R})$ (set form)**:
for any subset $S \subseteq (0, \infty)$, the linear span of
$\{1\} \cup \{t^\lambda : \lambda \in S\}$ is uniformly dense in $C([0, 1], \mathbb{R})$ if and
only if $\sum_{\lambda \in S} \lambda / (1 + \lambda^2)$ diverges. -/
theorem topologicalClosure_span_insert_one_muntzPower_set_eq_top_iff
    {S : Set ℝ} (hS : S ⊆ Set.Ioi (0 : ℝ)) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      {f | ∃ (lam : ℝ) (hlam : lam ∈ S),
        f = muntzPower lam (le_of_lt (hS hlam))})).topologicalClosure
      = ⊤ ↔ ¬ Summable (fun x : S ↦ (x : ℝ) / (1 + (x : ℝ) ^ 2)) := by
  let G : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
    {f | ∃ (lam : ℝ) (hlam : lam ∈ S), f = muntzPower lam (le_of_lt (hS hlam))}
  let w : S → ℝ := fun x ↦ (x : ℝ) / (1 + (x : ℝ) ^ 2)
  have hw_pos (x : S) : 0 < w x := div_pos (hS x.2) (by positivity)
  by_cases hcnt : S.Countable
  · by_cases hfin : S.Finite
    · have : Fintype S := hfin.fintype
      refine ⟨fun htop _ ↦ ?_, fun hdiv ↦ absurd (hasSum_fintype w).summable hdiv⟩
      let n : ℕ := Fintype.card S
      let e : S ≃ Fin n := Fintype.equivFin S
      let lam : ℕ → ℝ := fun k ↦ if h : k < n then (e.symm ⟨k, h⟩ : ℝ) else (1 : ℝ) / 2 ^ k
      have hpos : ∀ k, 0 < lam k := fun k ↦ by
        dsimp only [lam]; split_ifs with h
        · exact hS (e.symm ⟨k, h⟩).2
        · positivity
      have hsum_lam : Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)) := by
        rw [← summable_nat_add_iff n]
        refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (hpos _).le (by positivity))
          (fun k ↦ ?_) ((summable_nat_add_iff n).mpr summable_geometric_two)
        have hge : ¬ k + n < n := by omega
        dsimp only [lam]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hge]
        simpa only [one_div, inv_pow] using
          div_le_self (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2 ^ (k + n))
            (by nlinarith : (1 : ℝ) ≤ 1 + ((1 : ℝ) / 2 ^ (k + n)) ^ 2)
      have hsub : Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) G) ≤
          Submodule.span ℝ (insert 1 (Set.range fun k ↦ muntzPower (lam k) (hpos k).le)) := by
        refine Submodule.span_mono ?_; rintro _ (rfl | ⟨a, ha, rfl⟩)
        · exact Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ ⟨(e ⟨a, ha⟩).1, ?_⟩
          have hlam_eq : lam (e ⟨a, ha⟩).1 = a := by
            simp only [lam, (e ⟨a, ha⟩).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
          ext t; simp [hlam_eq]
      exact topologicalClosure_span_insert_one_muntzPower_ne_top_of_summable hpos hsum_lam
        (top_unique (htop ▸ Submodule.topologicalClosure_mono hsub))
    · have : Infinite S := (show S.Infinite from hfin).to_subtype
      have : Encodable S := Countable.toEncodable hcnt
      let e : ℕ ≃ S := (Denumerable.ofEncodableOfInfinite S).eqv S |>.symm
      let lam : ℕ → ℝ := fun k ↦ (e k : ℝ)
      have hinj : Function.Injective lam := fun i j hij ↦ e.injective (Subtype.ext hij)
      have hpos : ∀ k, 0 < lam k := fun k ↦ hS (e k).2
      have hG_eq : G = Set.range (fun k ↦ muntzPower (lam k) (hpos k).le) := by
        ext f; constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨e.symm ⟨a, ha⟩, by simp [lam]⟩
        · rintro ⟨k, rfl⟩; exact ⟨lam k, (e k).2, rfl⟩
      change (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) G)).topologicalClosure = ⊤ ↔ _
      rw [hG_eq, topologicalClosure_span_insert_one_muntzPower_eq_top_iff_summable_div_one_add_sq
        hinj hpos, ← Equiv.summable_iff e]; rfl
  · have hdiv : ¬ Summable w := fun hsum ↦ by
      have := hsum.countable_support
      rw [show Function.support w = Set.univ by ext x; simp [(hw_pos x).ne'],
        Set.countable_univ_iff] at this
      exact hcnt (Set.countable_coe_iff.mp this)
    refine ⟨fun _ ↦ hdiv, fun _ ↦ ?_⟩
    have hunion : S = ⋃ n : ℕ, {x ∈ S | (1 : ℝ) / (n + 1) ≤ x / (1 + x ^ 2)} := by
      ext x; constructor
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hw_pos ⟨x, hx⟩)
        exact Set.mem_iUnion.mpr ⟨n, hx, hn.le⟩
      · intro hx; exact (Set.mem_iUnion.mp hx).choose_spec.1
    have ⟨n, hn_unc⟩ : ∃ n : ℕ, ¬ ({x ∈ S | (1 : ℝ) / (n + 1) ≤ x / (1 + x ^ 2)}).Countable := by
      by_contra! hall; exact hcnt (hunion ▸ Set.countable_iUnion hall)
    let T := {x ∈ S | (1 : ℝ) / (n + 1) ≤ x / (1 + x ^ 2)}
    have : Infinite T := (show T.Infinite from fun hfin ↦ hn_unc hfin.countable).to_subtype
    let f : ℕ ↪ T := Infinite.natEmbedding T
    let lam : ℕ → ℝ := fun k ↦ (f k : ℝ)
    have hpos : ∀ k, 0 < lam k := fun k ↦ hS (f k).2.1
    have hdiv_lam : ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)) := fun hs ↦ by
      have hge : (1 : ℝ) / (n + 1) ≤ 0 := ge_of_tendsto' hs.tendsto_atTop_zero fun k ↦ (f k).2.2
      linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]
    rw [← top_le_iff,
      ← (topologicalClosure_span_insert_one_muntzPower_eq_top_iff_summable_div_one_add_sq
        (fun i j hij ↦ f.injective (Subtype.ext hij)) hpos).mpr hdiv_lam]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ (rfl | ⟨k, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨lam k, (f k).2.1, rfl⟩

/-- Equivalent finite-subset-sum supremum characterization of the full Müntz–Szász theorem on
$C([0, 1], \mathbb{R})$: uniform density holds if and only if the finite sums
$\sum_{\lambda \in F} \lambda / (1 + \lambda^2)$ ($F \subseteq S$ finite) are unbounded. -/
theorem topologicalClosure_span_insert_one_muntzPower_set_eq_top_iff_not_bddAbove
    {S : Set ℝ} (hS : S ⊆ Set.Ioi (0 : ℝ)) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      {f | ∃ (lam : ℝ) (hlam : lam ∈ S),
        f = muntzPower lam (le_of_lt (hS hlam))})).topologicalClosure = ⊤ ↔
      ¬ BddAbove (Set.range fun F : Finset S ↦ ∑ x ∈ F, (x : ℝ) / (1 + (x : ℝ) ^ 2)) := by
  rw [topologicalClosure_span_insert_one_muntzPower_set_eq_top_iff hS]
  refine not_congr ⟨fun hs ↦ ⟨∑' x : S, (x : ℝ) / (1 + (x : ℝ) ^ 2), ?_⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  · rintro _ ⟨F, rfl⟩; exact hs.sum_le_tsum F fun x _ ↦ div_nonneg (hS x.2).le (by positivity)
  · exact summable_of_sum_le (fun x ↦ div_nonneg (hS x.2).le (by positivity)) fun F ↦ hC ⟨F, rfl⟩

/-- **Full Müntz–Szász hyperplane theorem on $C_0((0, 1], \mathbb{R})$ (set form)**:
for any subset $S \subseteq (0, \infty)$, the closed uniform span of $\{t^\lambda : \lambda \in S\}$
equals the hyperplane $\{f \in C([0, 1], \mathbb{R}) : f(0) = 0\}$ if and only if
$\sum_{\lambda \in S} \lambda / (1 + \lambda^2)$ diverges. -/
theorem topologicalClosure_span_muntzPower_set_eq_ker_eval_zero_iff
    {S : Set ℝ} (hS : S ⊆ Set.Ioi (0 : ℝ)) :
    (Submodule.span ℝ
      {f : C(Set.Icc (0 : ℝ) 1, ℝ) |
        ∃ (lam : ℝ) (hlam : lam ∈ S), f = muntzPower lam (le_of_lt (hS hlam))}).topologicalClosure
      = LinearMap.ker (evalCLM (R := ℝ) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).toLinearMap ↔
      ¬ Summable (fun x : S ↦ (x : ℝ) / (1 + (x : ℝ) ^ 2)) := by
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let G : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
    {f | ∃ (lam : ℝ) (hlam : lam ∈ S), f = muntzPower lam (le_of_lt (hS hlam))}
  rw [← topologicalClosure_span_insert_one_muntzPower_set_eq_top_iff hS]; constructor
  · intro hker; rw [Submodule.eq_top_iff']; intro f
    have hsub : f - f x0 • (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈
        (Submodule.span ℝ G).topologicalClosure := by
      rw [hker]; change (f - f x0 • 1) x0 = 0; simp
    simpa using Submodule.add_mem _
      (Submodule.topologicalClosure_mono
        (Submodule.span_mono (Set.subset_insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) G)) hsub)
      (Submodule.le_topologicalClosure _ (Submodule.smul_mem _ (f x0)
        (Submodule.subset_span (Set.mem_insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) G))))
  · intro htop; refine le_antisymm ?_ ?_
    · refine Submodule.topologicalClosure_minimal _ ?_
        (isClosed_eq (evalCLM (R := ℝ) x0).continuous continuous_const)
      rw [Submodule.span_le]; rintro _ ⟨lam, hlam, rfl⟩
      change muntzPower lam (le_of_lt (hS hlam)) x0 = 0; simp [x0, Real.zero_rpow (hS hlam).ne']
    · intro f hf
      let proj0 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
        ContinuousLinearMap.id ℝ _ - (evalCLM (R := ℝ) x0).smulRight 1
      have himg := Submodule.topologicalClosure_map proj0 _
        (Submodule.mem_map_of_mem (by rw [htop]; trivial :
          f ∈ (Submodule.span ℝ (insert 1 G)).topologicalClosure))
      rw [show (proj0 : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] _) f = f by
        ext t; change f t - f x0 * 1 = f t; change f x0 = 0 at hf; rw [hf]; ring] at himg
      refine Submodule.topologicalClosure_mono ?_ himg
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨g, hg, rfl⟩; change proj0 g ∈ _
      rcases Set.mem_insert_iff.mp hg with rfl | ⟨lam, hlam, rfl⟩
      · simp [proj0]
      · rw [show proj0 (muntzPower lam (le_of_lt (hS hlam))) =
            muntzPower lam (le_of_lt (hS hlam)) by
          ext t; simp [proj0, x0, Real.zero_rpow (hS hlam).ne']]
        exact Submodule.subset_span ⟨lam, hlam, rfl⟩

/-- **Full Müntz–Szász hyperplane theorem on $C_0((0, 1], \mathbb{R})$ (sequence form)**:
for any injective sequence $(\lambda_k)_{k \in \mathbb{N}}$ of positive exponents, the closed
uniform span of $\{t^{\lambda_k}\}$ equals $\{f \in C([0, 1], \mathbb{R}) : f(0) = 0\}$ iff
$\sum_{k=0}^\infty \lambda_k / (1 + \lambda_k^2)$ diverges. -/
theorem topologicalClosure_span_muntzPower_eq_ker_eval_zero_iff_summable_div_one_add_sq
    {lam : ℕ → ℝ} (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k) :
    (Submodule.span ℝ (Set.range fun k ↦ muntzPower (lam k) (hpos k).le)).topologicalClosure =
      LinearMap.ker (evalCLM (R := ℝ) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).toLinearMap ↔
      ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)) := by
  have hS : Set.range lam ⊆ Set.Ioi (0 : ℝ) := by rintro _ ⟨k, rfl⟩; exact hpos k
  have hG : (Set.range fun k ↦ muntzPower (lam k) (hpos k).le) =
      {f | ∃ (a : ℝ) (ha : a ∈ Set.range lam), f = muntzPower a (le_of_lt (hS ha))} := by
    ext f; exact ⟨fun ⟨k, hk⟩ ↦ ⟨lam k, ⟨k, rfl⟩, hk.symm⟩, fun ⟨_, ⟨k, rfl⟩, hf⟩ ↦ ⟨k, hf.symm⟩⟩
  rw [hG, topologicalClosure_span_muntzPower_set_eq_ker_eval_zero_iff hS]
  let e : ℕ ≃ Set.range lam := Equiv.ofBijective (fun k ↦ ⟨lam k, ⟨k, rfl⟩⟩)
    ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
  rw [← Equiv.summable_iff e]; rfl

/-- Pointwise membership characterization for the closed uniform span without $1$ under divergence
of $\sum_{\lambda \in S} \lambda / (1 + \lambda^2)$. -/
theorem mem_topologicalClosure_span_muntzPower_set_iff_eval_zero_eq_zero
    {S : Set ℝ} (hS : S ⊆ Set.Ioi (0 : ℝ))
    (hdiv : ¬ Summable (fun x : S ↦ (x : ℝ) / (1 + (x : ℝ) ^ 2)))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    f ∈ (Submodule.span ℝ
      {g : C(Set.Icc (0 : ℝ) 1, ℝ) |
        ∃ (lam : ℝ) (hlam : lam ∈ S), g = muntzPower lam (le_of_lt (hS hlam))}).topologicalClosure ↔
      f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  rw [(topologicalClosure_span_muntzPower_set_eq_ker_eval_zero_iff hS).mpr hdiv]; rfl

/-- Positive zero-accumulating Müntz–Szász witness: the exponents $\lambda_k = (k + 1)^{-1}$
accumulate at $0$, yet $\sum_k \lambda_k / (1 + \lambda_k^2) = \infty$, so
$\{1\} \cup \{t^{1 / (k + 1)}\}$ spans a uniformly dense subspace of $C([0, 1], \mathbb{R})$. -/
theorem topologicalClosure_span_inv_succ_muntzPower_eq_top :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦ muntzPower (1 / ((k : ℝ) + 1)) (by positivity)))).topologicalClosure
      = ⊤ := by
  have hinj : Function.Injective (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := fun i j hij ↦ by
    dsimp only at hij; rw [one_div, one_div, inv_inj] at hij
    exact Nat.cast_injective (add_right_cancel hij)
  have hdiv : ¬ Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) / (1 + (1 / ((k : ℝ) + 1)) ^ 2)) :=
    fun hs ↦ Real.not_summable_one_div_natCast <| (summable_nat_add_iff 1).mp <| by
      simpa using Summable.of_nonneg_of_le (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
        (fun _ ↦ by positivity) (fun k ↦ by
          have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hle1 : (1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 := by
            rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
          have hmul1 : (1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 1 := one_div_mul_cancel (by positivity)
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show 2 * (1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 2 by linarith]) (hs.mul_left 2)
  exact (topologicalClosure_span_insert_one_muntzPower_eq_top_iff_summable_div_one_add_sq
    hinj fun _ ↦ by positivity).mpr hdiv

/-- Negative zero-accumulating sharpness witness: for $\lambda_k = 2^{-k}$, the classical series
$\sum_k \lambda_k^{-1} = \sum_k 2^k$ diverges, yet $\sum_k \lambda_k / (1 + \lambda_k^2) < \infty$,
so $\{1\} \cup \{t^{2^{-k}}\}$ is not uniformly dense in $C([0, 1], \mathbb{R})$. -/
theorem topologicalClosure_span_inv_two_pow_muntzPower_ne_top :
    ¬ Summable (fun k : ℕ ↦ 1 / ((1 : ℝ) / 2 ^ k)) ∧
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦ muntzPower ((1 : ℝ) / 2 ^ k) (by positivity)))).topologicalClosure
      ≠ ⊤ := by
  have hinj : Function.Injective (fun k : ℕ ↦ (1 : ℝ) / 2 ^ k) := fun i j hij ↦ by
    dsimp only at hij; rw [one_div, one_div, inv_inj] at hij
    exact (pow_right_strictMono₀ one_lt_two).injective hij
  have hsum : Summable (fun k : ℕ ↦ ((1 : ℝ) / 2 ^ k) / (1 + ((1 : ℝ) / 2 ^ k) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      simpa only [one_div, inv_pow] using
        div_le_self (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2 ^ k)
          (by nlinarith : (1 : ℝ) ≤ 1 + ((1 : ℝ) / 2 ^ k) ^ 2)) summable_geometric_two
  refine ⟨fun hdiv ↦ ?_, fun htop ↦
    ((topologicalClosure_span_insert_one_muntzPower_eq_top_iff_summable_div_one_add_sq
      hinj fun _ ↦ by positivity).mp htop) hsum⟩
  have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto' hdiv.tendsto_atTop_zero fun k ↦ by
    rw [one_div_one_div]; exact one_le_pow₀ one_le_two
  linarith

end ContinuousMap

end
