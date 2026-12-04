/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.MeasureTheory.Constructions.FilippovSelection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Filippov Trajectory Compactness and Nonlinear Closure

This module establishes the Filippov trajectory compactness and closure theorem for Carathéodory
controlled differential equations $\dot{x}(t) = f(x(t), u(t))$ with measurable controls taking
values in a Suslin space $U$:

1. `OptimalControl.exists_subseq_tendstoUniformlyOn_caratheodory`: Arzelà–Ascoli uniform subsequence
   extraction on $[a, b]$ for equicontinuous sequences of Carathéodory trajectories in a
   finite-dimensional normed space.
2. `OptimalControl.filippov_limit_realizable`: nonlinear Filippov closure / realizability theorem
   requiring compact convexity of the velocity set $f(x, A)$ only along the limit trajectory
   $r_{\lim}(t)$, proved via Rademacher's differentiability theorem, Hahn–Banach hyperplane
   separation, and Filippov's measurable implicit function theorem.
3. `OptimalControl.filippov_trajectory_compactness` and
   `OptimalControl.filippov_trajectory_compactness_univ`: full nonlinear Filippov trajectory
   compactness on closed state domains $K$ and globally on $E$.
4. `OptimalControl.witness_filippov_chattering_fin1` and
   `OptimalControl.witness_filippov_nonconvex_counterexample_fin1`: concrete 1D chattering and
   non-convex velocity witnesses demonstrating non-vacuity and necessity of velocity convexity.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace OptimalControl

section Helpers

private lemma clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : max a (min t b) ∈ Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_right t b)⟩

private lemma clamp_eq_self {a b t : ℝ} (ht : t ∈ Icc a b) : max a (min t b) = t := by
  rw [min_eq_left ht.2, max_eq_right ht.1]

private lemma continuous_clamp (a b : ℝ) : Continuous (fun t : ℝ ↦ max a (min t b)) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma ae_ne_real (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by
  simp [ae_iff, measure_singleton]

private lemma intervalIntegrable_sub_of_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) (hc : c ∈ Icc a b) :
    IntervalIntegrable g volume a c :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg).mono_set
    (by rw [uIcc_of_le hab, uIcc_of_le hc.1]; exact Icc_subset_Icc_right hc.2)

private lemma measurable_caratheodory_indicator {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : E → U → E} {A : Set U} (hA : MeasurableSet A) {L_f : ℝ}
    (hf_cont : ∀ x, ContinuousOn (f x) A)
    (hf_lip : ∀ x y, ∀ w ∈ A, ‖f x w - f y w‖ ≤ L_f * ‖x - y‖)
    {γ : ℝ → E} (hγ : Continuous γ) :
    Measurable (fun p : ℝ × U ↦ A.indicator (f (γ p.1)) p.2) := by
  have hslice : ∀ x : E, Measurable (A.indicator (f x)) := fun x ↦ by
    have heq : A.indicator (f x) =
        Function.extend Subtype.val (A.domRestrict (f x)) (fun _ ↦ (0 : E)) := by
      ext w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw]
        exact (Subtype.val_injective.extend_apply
          (A.domRestrict (f x)) (fun _ ↦ (0 : E)) ⟨w, hw⟩).symm
      · rw [Set.indicator_of_notMem hw,
          Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hw (ha ▸ a.2)]
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe hA).measurable_extend
      (hf_cont x).domRestrict.measurable measurable_const
  let τ : ℕ → ℝ → ℝ := fun k t ↦ (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k
  let Φ_approx : ℕ → ℕ → ℝ × U → E := fun k N p ↦
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      {q : ℝ × U | ⌊(2 : ℝ) ^ k * q.1⌋ = m}.indicator
        (fun q ↦ A.indicator (f (γ ((m : ℝ) / (2 : ℝ) ^ k))) q.2) p
  have hΦ_approx_meas : ∀ k N, Measurable (Φ_approx k N) := fun k N ↦
    Finset.measurable_fun_sum _ fun m _ ↦ ((hslice _).comp measurable_snd).indicator
      ((Int.measurable_floor.comp (measurable_const.mul measurable_fst))
        (measurableSet_singleton m))
  let Φ_k : ℕ → ℝ × U → E := fun k p ↦ A.indicator (f (γ (τ k p.1))) p.2
  have hΦ_k_meas : ∀ k, Measurable (Φ_k k) := fun k ↦ by
    refine measurable_of_tendsto_metrizable (hΦ_approx_meas k) (tendsto_pi_nhds.mpr fun p ↦ ?_)
    set m₀ : ℤ := ⌊(2 : ℝ) ^ k * p.1⌋
    refine tendsto_atTop_of_eventually_const (i₀ := m₀.natAbs) fun N hN ↦ ?_
    have hm₀_mem : m₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine (Finset.sum_eq_single m₀
      (fun m _ hm ↦ Set.indicator_of_notMem (fun (h : ⌊(2 : ℝ) ^ k * p.1⌋ = m) ↦ hm h.symm) _)
      (fun hnot ↦ absurd hm₀_mem hnot)).trans ?_
    simp [Φ_k, τ, m₀]
  refine measurable_of_tendsto_metrizable hΦ_k_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hτ_tend : Tendsto (fun k ↦ τ k p.1) atTop (𝓝 p.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 : τ k p.1 ≤ p.1 := (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact Int.floor_le _)
    have h2 : p.1 ≤ τ k p.1 + (1 / 2 : ℝ) ^ k := by
      dsimp only [τ]
      rw [one_div, inv_pow, ← one_div, ← add_div, le_div_iff₀ hpos, mul_comm]
      exact (Int.lt_floor_add_one ((2 : ℝ) ^ k * p.1)).le
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
  have hγ_tend : Tendsto (fun k ↦ γ (τ k p.1)) atTop (𝓝 (γ p.1)) :=
    hγ.continuousAt.tendsto.comp hτ_tend
  by_cases hp : p.2 ∈ A
  · rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [Φ_k, Set.indicator_of_mem hp]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ hf_lip (γ (τ k p.1)) (γ p.1) p.2 hp) ?_
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hγ_tend).const_mul L_f
  · simp only [Φ_k, Set.indicator_of_notMem hp]; exact tendsto_const_nhds

private lemma integrableOn_caratheodory_comp {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : E → U → E} {A : Set U} {a b M L_f : ℝ}
    (hab : a ≤ b) (hA_meas : MeasurableSet A) (hf_cont : ∀ x, ContinuousOn (f x) A)
    (hf_bdd : ∀ x, ∀ w ∈ A, ‖f x w‖ ≤ M)
    (hf_lip : ∀ x y, ∀ w ∈ A, ‖f x w - f y w‖ ≤ L_f * ‖x - y‖)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b))
    {u : ℝ → U} (hu_meas : Measurable u) (hu_mem : ∀ t, u t ∈ A) :
    IntegrableOn (fun t ↦ f (γ t) (u t)) (Icc a b) := by
  let γ_tilde : ℝ → E := fun t ↦ γ (max a (min t b))
  have hΦ := measurable_caratheodory_indicator hA_meas hf_cont hf_lip
    (hγ.comp_continuous (continuous_clamp a b) (clamp_mem_Icc hab))
  have hcomp_meas : Measurable (fun t ↦ f (γ_tilde t) (u t)) := by
    have heq : (fun t ↦ f (γ_tilde t) (u t)) = fun t ↦ A.indicator (f (γ_tilde t)) (u t) := by
      ext t; exact (Set.indicator_of_mem (hu_mem t) _).symm
    rw [heq]; exact hΦ.comp (measurable_id.prodMk hu_meas)
  have haesm : AEStronglyMeasurable (fun t ↦ f (γ t) (u t)) (volume.restrict (Icc a b)) := by
    refine hcomp_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [show γ_tilde t = γ t from congrArg γ (clamp_eq_self ht)]
  exact IntegrableOn.of_bound measure_Icc_lt_top haesm M
    (Eventually.of_forall fun t ↦ hf_bdd (γ t) (u t) (hu_mem t))

private lemma lipschitz_of_ode_traj {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {A : Set U} {a b M : ℝ} (hf_bdd : ∀ x, ∀ w ∈ A, ‖f x w‖ ≤ M)
    {r : ℝ → E} {u : ℝ → U} (hu_mem : ∀ t, u t ∈ A)
    (hode : ∀ t ∈ Icc a b, r t = r a + ∫ s in a..t, f (r s) (u s))
    (hint : IntegrableOn (fun s ↦ f (r s) (u s)) (Icc a b)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r t - r s‖ ≤ M * |t - s| := by
  intro s hs t ht
  have hab : a ≤ b := hs.1.trans hs.2
  have hsub : r t - r s = ∫ τ in s..t, f (r τ) (u τ) := by
    rw [hode t ht, hode s hs, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_sub_of_Icc hab hint ht) (intervalIntegrable_sub_of_Icc hab hint hs)
  rw [hsub]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hf_bdd (r τ) (u τ) (hu_mem τ)

private lemma lipschitz_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    {a b M : ℝ} {r : ℕ → ℝ → E} {r_lim : ℝ → E}
    (hlim : TendstoUniformlyOn r r_lim atTop (Icc a b))
    (hlip : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r n t - r n s‖ ≤ M * |t - s|) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r_lim t - r_lim s‖ ≤ M * |t - s| :=
  fun s hs t ht ↦ le_of_tendsto ((hlim.tendsto_at ht).sub (hlim.tendsto_at hs)).norm
    (Eventually.of_forall fun n ↦ hlip n s hs t ht)

end Helpers

/-! ### Arzelà–Ascoli uniform subsequence extraction -/

section SubsequenceExtraction

/-- **Arzelà–Ascoli subsequence extraction for Carathéodory trajectories.**
Any uniformly bounded, equi-Lipschitz sequence of trajectories on `[a, b]` valued in a
finite-dimensional real normed space admits a uniformly convergent subsequence whose limit is
continuous and `M`-Lipschitz on `[a, b]`. -/
theorem exists_subseq_tendstoUniformlyOn_caratheodory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b M R : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) {r : ℕ → ℝ → E} (hinit : ∀ n, ‖r n a‖ ≤ R)
    (hlip : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r n t - r n s‖ ≤ M * |t - s|) :
    ∃ (r_lim : ℝ → E) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn r_lim (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r_lim t - r_lim s‖ ≤ M * |t - s|) ∧
      TendstoUniformlyOn (fun k ↦ r (φ k)) r_lim atTop (Icc a b) := by
  let I := Icc a b
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hlip_nn : ∀ n, LipschitzOnWith M.toNNReal (r n) I := fun n ↦
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal M hM]
      exact hlip n t ht s hs
  let f : ℕ → C(I, E) := fun n ↦ ⟨I.domRestrict (r n), (hlip_nn n).continuousOn.domRestrict⟩
  have hequi : Equicontinuous fun n ↦ ⇑(f n) := by
    intro t₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun t ht n ↦ ?_⟩
    have hlt : |t₀.1 - t.1| < ε / (M + 1) := by
      rw [dist_comm] at ht; simpa only [Subtype.dist_eq, Real.dist_eq] using ht
    rw [dist_eq_norm]
    calc ‖(f n) t₀ - (f n) t‖ = ‖r n t₀.1 - r n t.1‖ := rfl
      _ ≤ M * |t₀.1 - t.1| := hlip n t.1 t.2 t₀.1 t₀.2
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hlt.le hM
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hfpt : ∀ t : I, ∃ Q : Set E, IsCompact Q ∧ ∀ n, f n t ∈ Q := fun t ↦ by
    refine ⟨Metric.closedBall (0 : E) (M * (b - a) + R), isCompact_closedBall 0 _, fun n ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have habs : |t.1 - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]; linarith [t.2.2]
    calc ‖r n t.1‖ = ‖(r n t.1 - r n a) + r n a‖ := by abel_nf
      _ ≤ ‖r n t.1 - r n a‖ + ‖r n a‖ := norm_add_le _ _
      _ ≤ M * |t.1 - a| + R := add_le_add (hlip n a (left_mem_Icc.mpr hab) t.1 t.2) (hinit n)
      _ ≤ M * (b - a) + R := by gcongr
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hfpt).tendsto_subseq
      (fun n ↦ subset_closure (Set.mem_range_self n))
  let r_lim : ℝ → E := fun t ↦ g ⟨max a (min t b), clamp_mem_Icc hab t⟩
  have hr_lim_cont : ContinuousOn r_lim I :=
    (g.continuous.comp ((continuous_clamp a b).subtype_mk _)).continuousOn
  have htend_unif : TendstoUniformlyOn (fun k ↦ r (φ k)) r_lim atTop I := by
    have hunif := (ContinuousMap.tendsto_iff_tendstoUniformly).mp hφ_tend
    rw [Metric.tendstoUniformlyOn_iff]; rw [Metric.tendstoUniformly_iff] at hunif
    intro ε hε
    filter_upwards [hunif ε hε] with k hk t ht
    rw [show r_lim t = g ⟨t, ht⟩ from congrArg g (Subtype.ext (clamp_eq_self ht))]
    exact hk ⟨t, ht⟩
  exact ⟨r_lim, φ, hφ_mono, hr_lim_cont,
    lipschitz_of_tendstoUniformlyOn htend_unif (fun k ↦ hlip (φ k)), htend_unif⟩

end SubsequenceExtraction

/-! ### Nonlinear Filippov closure and realizability -/

section FilippovClosure

private lemma deriv_mem_velocity_of_tendstoUniformlyOn {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → U → E} {A : Set U} {a b M L_f : ℝ}
    {r : ℕ → ℝ → E} {u : ℕ → ℝ → U} {r_lim : ℝ → E} (hM : 0 ≤ M) (hLf : 0 ≤ L_f)
    (hf_lip : ∀ x y, ∀ w ∈ A, ‖f x w - f y w‖ ≤ L_f * ‖x - y‖)
    (hu_mem : ∀ n t, u n t ∈ A)
    (hr_ode : ∀ n, ∀ t ∈ Icc a b, r n t = r n a + ∫ s in a..t, f (r n s) (u n s))
    (hint : ∀ n, IntegrableOn (fun s ↦ f (r n s) (u n s)) (Icc a b))
    (hr_lim_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r_lim t - r_lim s‖ ≤ M * |t - s|)
    (hlim_unif : TendstoUniformlyOn r r_lim atTop (Icc a b))
    {t₀ : ℝ} {v : E} (ht₀ : t₀ ∈ Ioo a b) (hv : HasDerivAt r_lim v t₀)
    (hconv_t₀ : IsCompact ((f (r_lim t₀)) '' A) ∧ Convex ℝ ((f (r_lim t₀)) '' A)) :
    v ∈ (f (r_lim t₀)) '' A := by
  by_contra hv_not_mem
  obtain ⟨ℓ₀, u₀, hℓ₀_lt, hℓ₀_gt⟩ :=
    geometric_hahn_banach_point_closed hconv_t₀.2 hconv_t₀.1.isClosed hv_not_mem
  let ℓ : StrongDual ℝ E := -ℓ₀
  let ε : ℝ := (-ℓ₀ v) - (-u₀)
  have hε : 0 < ε := sub_pos.mpr (neg_lt_neg hℓ₀_lt)
  have hK_sep : ∀ w ∈ (f (r_lim t₀)) '' A, ℓ w ≤ ℓ v - ε := fun w hw ↦ by
    change -ℓ₀ w ≤ -ℓ₀ v - (-ℓ₀ v - -u₀); linarith [hℓ₀_gt w hw]
  have htend_ℓ : Tendsto (fun h : ℝ ↦ ℓ (h⁻¹ • (r_lim (t₀ + h) - r_lim t₀)))
      (𝓝[>] 0) (𝓝 (ℓ v)) :=
    (ℓ.continuous.tendsto v).comp (hv.tendsto_slope_zero.mono_left (@nhdsGT_le_nhdsNE ℝ _ _ 0))
  have hev₁ : ∀ᶠ h in 𝓝[>] (0 : ℝ), ℓ v - ε / 4 < ℓ (h⁻¹ • (r_lim (t₀ + h) - r_lim t₀)) :=
    htend_ℓ.eventually (Ioi_mem_nhds (by linarith))
  have hev₂ : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < b - t₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht₀.2))
  have hev₃ : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖ℓ‖ * L_f * M * h < ε / 4 := by
    have hcont : Continuous (fun h : ℝ ↦ ‖ℓ‖ * L_f * M * h) := continuous_const.mul continuous_id
    have htend_lin : Tendsto (fun h : ℝ ↦ ‖ℓ‖ * L_f * M * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact htend_lin.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨h, h₁, _, h₃, h₄⟩ :=
    (hev₁.and (hev₂.and (hev₃.and (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h)))).exists
  have ht₀_mem : t₀ ∈ Icc a b := Ioo_subset_Icc_self ht₀
  have ht₀h_mem : t₀ + h ∈ Icc a b := ⟨by linarith [ht₀.1], by linarith⟩
  have hsub_Icc : Icc t₀ (t₀ + h) ⊆ Icc a b := Icc_subset_Icc ht₀.1.le (by linarith)
  let δ : ℝ := (ε / 4) / (‖ℓ‖ * L_f + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have htend_slope_n : Tendsto (fun n ↦ ℓ (h⁻¹ • (r n (t₀ + h) - r n t₀)))
      atTop (𝓝 (ℓ (h⁻¹ • (r_lim (t₀ + h) - r_lim t₀)))) :=
    ℓ.continuous.continuousAt.tendsto.comp
      (((hlim_unif.tendsto_at ht₀h_mem).sub (hlim_unif.tendsto_at ht₀_mem)).const_smul h⁻¹)
  have hev_slope : ∀ᶠ n in atTop,
      ℓ (h⁻¹ • (r_lim (t₀ + h) - r_lim t₀)) - ε / 4 < ℓ (h⁻¹ • (r n (t₀ + h) - r n t₀)) :=
    htend_slope_n.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨n, hn_unif, hn_slope⟩ :=
    (((Metric.tendstoUniformlyOn_iff.mp hlim_unif) δ hδ).and hev_slope).exists
  have hlip_ℓ : ∀ x y s, ℓ (f x (u n s) - f y (u n s)) ≤ ‖ℓ‖ * L_f * ‖x - y‖ := fun x y s ↦
    (le_abs_self _).trans ((ℓ.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf_lip x y (u n s) (hu_mem n s)) (norm_nonneg ℓ)))
  have hs_bound : ∀ s ∈ Icc t₀ (t₀ + h), ℓ (f (r n s) (u n s)) ≤ ℓ v - ε / 2 := by
    intro s hs
    have hs_ab : s ∈ Icc a b := hsub_Icc hs
    have hterm1 : ℓ (f (r_lim t₀) (u n s)) ≤ ℓ v - ε := hK_sep _ ⟨u n s, hu_mem n s, rfl⟩
    have hnorm_unif : ‖r n s - r_lim s‖ ≤ δ := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact (hn_unif s hs_ab).le
    have hterm2 : ℓ (f (r n s) (u n s) - f (r_lim s) (u n s)) ≤ ε / 4 := by
      calc ℓ (f (r n s) (u n s) - f (r_lim s) (u n s))
          ≤ ‖ℓ‖ * L_f * ‖r n s - r_lim s‖ := hlip_ℓ _ _ _
        _ ≤ ‖ℓ‖ * L_f * δ := mul_le_mul_of_nonneg_left hnorm_unif (by positivity)
        _ ≤ ε / 4 := by
            dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg (norm_nonneg ℓ) hLf]
    have habs_s : |s - t₀| ≤ h := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    have hterm3 : ℓ (f (r_lim s) (u n s) - f (r_lim t₀) (u n s)) ≤ ε / 4 := by
      calc ℓ (f (r_lim s) (u n s) - f (r_lim t₀) (u n s))
          ≤ ‖ℓ‖ * L_f * ‖r_lim s - r_lim t₀‖ := hlip_ℓ _ _ _
        _ ≤ ‖ℓ‖ * L_f * (M * |s - t₀|) :=
            mul_le_mul_of_nonneg_left (hr_lim_lip t₀ ht₀_mem s hs_ab) (by positivity)
        _ ≤ ‖ℓ‖ * L_f * M * h := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left habs_s (by positivity)
        _ ≤ ε / 4 := h₃.le
    have hdecomp : ℓ (f (r n s) (u n s)) = ℓ (f (r_lim t₀) (u n s)) +
        ℓ (f (r n s) (u n s) - f (r_lim s) (u n s)) +
        ℓ (f (r_lim s) (u n s) - f (r_lim t₀) (u n s)) := by simp only [map_sub]; ring
    linarith
  have hab : a ≤ b := ht₀.1.le.trans ht₀.2.le
  have hint_sub : IntervalIntegrable (fun s ↦ f (r n s) (u n s)) volume t₀ (t₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ ≤ t₀ + h)).mpr
      ((hint n).mono_set hsub_Icc)
  have hdiff_eq : r n (t₀ + h) - r n t₀ = ∫ s in t₀..(t₀ + h), f (r n s) (u n s) := by
    rw [hr_ode n (t₀ + h) ht₀h_mem, hr_ode n t₀ ht₀_mem, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_sub_of_Icc hab (hint n) ht₀h_mem)
      (intervalIntegrable_sub_of_Icc hab (hint n) ht₀_mem)
  have hint_le : ∫ s in t₀..(t₀ + h), ℓ (f (r n s) (u n s)) ≤ h * (ℓ v - ε / 2) := by
    calc ∫ s in t₀..(t₀ + h), ℓ (f (r n s) (u n s))
        ≤ ∫ _ in t₀..(t₀ + h), (ℓ v - ε / 2) :=
          intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + h)
            ⟨ℓ.integrable_comp hint_sub.1, ℓ.integrable_comp hint_sub.2⟩
            intervalIntegrable_const hs_bound
      _ = h * (ℓ v - ε / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  have hslope_le : ℓ (h⁻¹ • (r n (t₀ + h) - r n t₀)) ≤ ℓ v - ε / 2 := by
    rw [map_smul, smul_eq_mul, hdiff_eq, ← ℓ.intervalIntegral_comp_comm hint_sub]
    calc h⁻¹ * ∫ s in t₀..(t₀ + h), ℓ (f (r n s) (u n s))
        ≤ h⁻¹ * (h * (ℓ v - ε / 2)) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h₄.le)
      _ = ℓ v - ε / 2 := by field_simp [h₄.ne']
  linarith

/-- **Nonlinear Filippov closure / realizability theorem.**
If a sequence of Carathéodory trajectories `r n` associated with measurable controls `u n` taking
values in `A` converges uniformly on `[a, b]` to `r_lim`, and the velocity set `f (r_lim t) '' A`
is compact and convex for every `t ∈ [a, b]`, then there exists a measurable control `u_lim`
taking values in `A` such that `r_lim` solves the Carathéodory integral equation driven by
`u_lim` on `[a, b]`. -/
theorem filippov_limit_realizable
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace U] [IsSuslinSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    {f : E → U → E} {A : Set U} {a b M L_f : ℝ}
    {r : ℕ → ℝ → E} {u : ℕ → ℝ → U} {r_lim : ℝ → E}
    (hab : a ≤ b) (hA_ne : A.Nonempty) (hA_meas : MeasurableSet A) (hM : 0 ≤ M) (hLf : 0 ≤ L_f)
    (hf_cont : ∀ x, ContinuousOn (f x) A) (hf_bdd : ∀ x, ∀ w ∈ A, ‖f x w‖ ≤ M)
    (hf_lip : ∀ x y, ∀ w ∈ A, ‖f x w - f y w‖ ≤ L_f * ‖x - y‖)
    (hconv : ∀ t ∈ Icc a b, IsCompact ((f (r_lim t)) '' A) ∧ Convex ℝ ((f (r_lim t)) '' A))
    (hu_meas : ∀ n, Measurable (u n)) (hu_mem : ∀ n t, u n t ∈ A)
    (hr_cont : ∀ n, ContinuousOn (r n) (Icc a b))
    (hr_ode : ∀ n, ∀ t ∈ Icc a b, r n t = r n a + ∫ s in a..t, f (r n s) (u n s))
    (hlim_unif : TendstoUniformlyOn r r_lim atTop (Icc a b)) :
    ∃ u_lim : ℝ → U, Measurable u_lim ∧ (∀ t, u_lim t ∈ A) ∧ ContinuousOn r_lim (Icc a b) ∧
      ∀ t ∈ Icc a b, r_lim t = r_lim a + ∫ s in a..t, f (r_lim s) (u_lim s) := by
  classical
  rcases hab.eq_or_lt with rfl | hab
  · obtain ⟨w₀, hw₀⟩ := hA_ne
    refine ⟨fun _ ↦ w₀, measurable_const, fun _ ↦ hw₀,
      Icc_self a ▸ continuousOn_singleton _ _, fun t ht ↦ ?_⟩
    obtain rfl : t = a := mem_singleton_iff.mp (Icc_self a ▸ ht)
    simp only [intervalIntegral.integral_same, add_zero]
  have hint_n : ∀ n, IntegrableOn (fun s ↦ f (r n s) (u n s)) (Icc a b) := fun n ↦
    integrableOn_caratheodory_comp hab.le hA_meas hf_cont hf_bdd hf_lip
      (hr_cont n) (hu_meas n) (hu_mem n)
  have hr_lim_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r_lim t - r_lim s‖ ≤ M * |t - s| :=
    lipschitz_of_tendstoUniformlyOn hlim_unif
      (fun n ↦ lipschitz_of_ode_traj hf_bdd (hu_mem n) (hr_ode n) (hint_n n))
  have hr_lim_lipWith : LipschitzOnWith M.toNNReal r_lim (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal M hM]
      exact hr_lim_lip t ht s hs
  have hr_lim_cont : ContinuousOn r_lim (Icc a b) := hr_lim_lipWith.continuousOn
  have hae_deriv_Ioo :
      ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b ∧ HasDerivAt r_lim (deriv r_lim t) t := by
    have hrad := (ae_restrict_iff' measurableSet_Ioo).mp
      ((hr_lim_lipWith.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_real measurableSet_Ioo)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hrad, ae_ne_real a, ae_ne_real b] with t hdiff hta htb ht_Icc
    have ht_Ioo : t ∈ Ioo a b := ⟨ht_Icc.1.lt_of_ne' hta, ht_Icc.2.lt_of_ne htb⟩
    exact ⟨ht_Ioo, ((hdiff ht_Ioo).differentiableAt (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2)).hasDerivAt⟩
  let r_tilde : ℝ → E := fun t ↦ r_lim (max a (min t b))
  have hr_tilde_eq : ∀ t ∈ Icc a b, r_tilde t = r_lim t :=
    fun t ht ↦ congrArg r_lim (clamp_eq_self ht)
  let Φ : ℝ × U → E := fun p ↦ A.indicator (f (r_tilde p.1)) p.2
  have hΦ_meas : Measurable Φ := measurable_caratheodory_indicator hA_meas hf_cont hf_lip
    (hr_lim_cont.comp_continuous (continuous_clamp a b) (clamp_mem_Icc hab.le))
  have hU_graph : MeasurableSet (SetValuedMap.graph (fun _ : ℝ ↦ A)) := by
    have heq : SetValuedMap.graph (fun _ : ℝ ↦ A) = Set.univ ×ˢ A := by
      ext ⟨t, w⟩; simp [SetValuedMap.mem_graph_iff]
    rw [heq]; exact MeasurableSet.univ.prod hA_meas
  have hmem_ae : ∀ᵐ t ∂volume.restrict (Icc a b), deriv r_lim t ∈ (fun w ↦ Φ (t, w)) '' A := by
    filter_upwards [hae_deriv_Ioo] with t ⟨ht_Ioo, ht_deriv⟩
    have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht_Ioo
    obtain ⟨w, hwA, hfw⟩ := deriv_mem_velocity_of_tendstoUniformlyOn hM hLf hf_lip hu_mem hr_ode
      hint_n hr_lim_lip hlim_unif ht_Ioo ht_deriv (hconv t ht_Icc)
    refine ⟨w, hwA, ?_⟩
    dsimp only [Φ]; rw [Set.indicator_of_mem hwA, hr_tilde_eq t ht_Icc, hfw]
  obtain ⟨u_raw, hu_raw_meas, hu_raw_ae⟩ :=
    MeasureTheory.exists_measurable_ae_filippov (volume.restrict (Icc a b))
      hU_graph hΦ_meas (measurable_deriv r_lim).aemeasurable hmem_ae
  obtain ⟨w₀, hw₀⟩ := hA_ne
  let u_lim : ℝ → U := fun t ↦ if u_raw t ∈ A then u_raw t else w₀
  have hu_lim_meas : Measurable u_lim :=
    Measurable.ite (hu_raw_meas hA_meas) hu_raw_meas measurable_const
  have hu_lim_mem : ∀ t, u_lim t ∈ A := fun t ↦ by
    dsimp only [u_lim]; split_ifs with h <;> simp [h, hw₀]
  have hae_hasDeriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt r_lim (f (r_lim t) (u_lim t)) t := by
    filter_upwards [hae_deriv_Ioo, hu_raw_ae] with t ⟨ht_Ioo, ht_deriv⟩ ⟨hu_mem_t, hΦ_eq⟩
    have hu_eq : u_lim t = u_raw t := ite_eq_left_iff.mpr fun h ↦ absurd hu_mem_t h
    have hΦ' : Φ (t, u_raw t) = f (r_tilde t) (u_raw t) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hu_mem_t h
    have hval : f (r_lim t) (u_lim t) = deriv r_lim t := by
      rw [hu_eq, ← hr_tilde_eq t (Ioo_subset_Icc_self ht_Ioo)]; exact hΦ'.symm.trans hΦ_eq
    rwa [hval]
  exact ⟨u_lim, hu_lim_meas, hu_lim_mem, hr_lim_cont,
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le (integrableOn_caratheodory_comp hab.le hA_meas hf_cont hf_bdd hf_lip
        hr_lim_cont hu_lim_meas hu_lim_mem)).mp
      ⟨(uIcc_of_le hab.le ▸ hr_lim_lipWith).absolutelyContinuousOnInterval, hae_hasDeriv⟩⟩

end FilippovClosure

/-! ### Full Filippov trajectory compactness theorems -/

section TrajectoryCompactness

/-- **Nonlinear Filippov trajectory compactness theorem on closed state domains.**
Given a sequence of Carathéodory trajectories `r n` on `[a, b]` lying in a closed set `K` with
uniformly bounded initial values and measurable controls `u n` taking values in `A`, if `f x '' A`
is compact and convex for every `x ∈ K`, then a subsequence of `r` converges uniformly on `[a, b]`
to a `K`-valued trajectory `r_lim` driven by a measurable control `u_lim` taking values in `A`. -/
theorem filippov_trajectory_compactness
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace U] [IsSuslinSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    {f : E → U → E} {A : Set U} {K : Set E} {a b M L_f R : ℝ}
    {r : ℕ → ℝ → E} {u : ℕ → ℝ → U}
    (hab : a ≤ b) (hA_ne : A.Nonempty) (hA_meas : MeasurableSet A) (hM : 0 ≤ M) (hLf : 0 ≤ L_f)
    (hf_cont : ∀ x, ContinuousOn (f x) A) (hf_bdd : ∀ x, ∀ w ∈ A, ‖f x w‖ ≤ M)
    (hf_lip : ∀ x y, ∀ w ∈ A, ‖f x w - f y w‖ ≤ L_f * ‖x - y‖)
    (hK_closed : IsClosed K) (hK_mem : ∀ n, ∀ t ∈ Icc a b, r n t ∈ K)
    (hconv : ∀ x ∈ K, IsCompact ((f x) '' A) ∧ Convex ℝ ((f x) '' A))
    (hinit : ∀ n, ‖r n a‖ ≤ R) (hu_meas : ∀ n, Measurable (u n)) (hu_mem : ∀ n t, u n t ∈ A)
    (hr_cont : ∀ n, ContinuousOn (r n) (Icc a b))
    (hr_ode : ∀ n, ∀ t ∈ Icc a b, r n t = r n a + ∫ s in a..t, f (r n s) (u n s)) :
    ∃ (r_lim : ℝ → E) (u_lim : ℝ → U) (φ : ℕ → ℕ),
      StrictMono φ ∧ Measurable u_lim ∧ (∀ t, u_lim t ∈ A) ∧ ContinuousOn r_lim (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r_lim t - r_lim s‖ ≤ M * |t - s|) ∧
      (∀ t ∈ Icc a b, r_lim t ∈ K) ∧
      TendstoUniformlyOn (fun k ↦ r (φ k)) r_lim atTop (Icc a b) ∧
      ∀ t ∈ Icc a b, r_lim t = r_lim a + ∫ s in a..t, f (r_lim s) (u_lim s) := by
  have hint_n : ∀ n, IntegrableOn (fun s ↦ f (r n s) (u n s)) (Icc a b) := fun n ↦
    integrableOn_caratheodory_comp hab hA_meas hf_cont hf_bdd hf_lip
      (hr_cont n) (hu_meas n) (hu_mem n)
  obtain ⟨r_lim, φ, hφ_mono, hr_lim_cont, hr_lim_lip, hlim_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_caratheodory hab hM hinit
      (fun n ↦ lipschitz_of_ode_traj hf_bdd (hu_mem n) (hr_ode n) (hint_n n))
  have hr_lim_K : ∀ t ∈ Icc a b, r_lim t ∈ K := fun t ht ↦
    hK_closed.mem_of_tendsto (hlim_unif.tendsto_at ht)
      (Eventually.of_forall fun k ↦ hK_mem (φ k) t ht)
  obtain ⟨u_lim, hu_lim_meas, hu_lim_mem, _, hlim_ode⟩ :=
    filippov_limit_realizable hab hA_ne hA_meas hM hLf hf_cont hf_bdd hf_lip
      (fun t ht ↦ hconv (r_lim t) (hr_lim_K t ht))
      (fun k ↦ hu_meas (φ k)) (fun k ↦ hu_mem (φ k))
      (fun k ↦ hr_cont (φ k)) (fun k ↦ hr_ode (φ k)) hlim_unif
  exact ⟨r_lim, u_lim, φ, hφ_mono, hu_lim_meas, hu_lim_mem, hr_lim_cont, hr_lim_lip,
    hr_lim_K, hlim_unif, hlim_ode⟩

/-- **Global nonlinear Filippov trajectory compactness theorem.**
Specialization of `OptimalControl.filippov_trajectory_compactness` to `K = Set.univ`, where
`f x '' A` is compact and convex for every state `x : E`. -/
theorem filippov_trajectory_compactness_univ
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace U] [IsSuslinSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    {f : E → U → E} {A : Set U} {a b M L_f R : ℝ}
    {r : ℕ → ℝ → E} {u : ℕ → ℝ → U}
    (hab : a ≤ b) (hA_ne : A.Nonempty) (hA_meas : MeasurableSet A) (hM : 0 ≤ M) (hLf : 0 ≤ L_f)
    (hf_cont : ∀ x, ContinuousOn (f x) A) (hf_bdd : ∀ x, ∀ w ∈ A, ‖f x w‖ ≤ M)
    (hf_lip : ∀ x y, ∀ w ∈ A, ‖f x w - f y w‖ ≤ L_f * ‖x - y‖)
    (hconv : ∀ x, IsCompact ((f x) '' A) ∧ Convex ℝ ((f x) '' A))
    (hinit : ∀ n, ‖r n a‖ ≤ R) (hu_meas : ∀ n, Measurable (u n)) (hu_mem : ∀ n t, u n t ∈ A)
    (hr_cont : ∀ n, ContinuousOn (r n) (Icc a b))
    (hr_ode : ∀ n, ∀ t ∈ Icc a b, r n t = r n a + ∫ s in a..t, f (r n s) (u n s)) :
    ∃ (r_lim : ℝ → E) (u_lim : ℝ → U) (φ : ℕ → ℕ),
      StrictMono φ ∧ Measurable u_lim ∧ (∀ t, u_lim t ∈ A) ∧ ContinuousOn r_lim (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r_lim t - r_lim s‖ ≤ M * |t - s|) ∧
      TendstoUniformlyOn (fun k ↦ r (φ k)) r_lim atTop (Icc a b) ∧
      ∀ t ∈ Icc a b, r_lim t = r_lim a + ∫ s in a..t, f (r_lim s) (u_lim s) := by
  obtain ⟨r_lim, u_lim, φ, hφ_mono, hu_lim_meas, hu_lim_mem, hr_lim_cont, hr_lim_lip, _,
      hlim_unif, hlim_ode⟩ :=
    filippov_trajectory_compactness hab hA_ne hA_meas hM hLf hf_cont hf_bdd hf_lip
      isClosed_univ (fun _ _ _ ↦ mem_univ _) (fun x _ ↦ hconv x)
      hinit hu_meas hu_mem hr_cont hr_ode
  exact ⟨r_lim, u_lim, φ, hφ_mono, hu_lim_meas, hu_lim_mem, hr_lim_cont, hr_lim_lip,
    hlim_unif, hlim_ode⟩

end TrajectoryCompactness

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def chatteringWave (τ : ℝ) : ℝ := (-1 : ℝ) ^ ⌊τ⌋

private lemma measurable_chatteringWave : Measurable chatteringWave :=
  (measurable_from_top : Measurable (fun m : ℤ ↦ (-1 : ℝ) ^ m)).comp Int.measurable_floor

private lemma chatteringWave_mem_pair (τ : ℝ) : chatteringWave τ ∈ ({-1, 1} : Set ℝ) := by
  have hz : ∀ m : ℤ, (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := fun m ↦ by
    induction m using Int.induction_on with
    | zero => left; simp
    | succ k ih =>
      rw [zpow_add_one₀ (by norm_num)]; rcases ih with h | h <;> [right; left] <;> simp [h]
    | pred k ih =>
      rw [zpow_sub_one₀ (by norm_num)]; rcases ih with h | h <;> [right; left] <;> simp [h]
  rcases hz ⌊τ⌋ with h | h <;> [right; left] <;> exact h

private lemma chatteringWave_abs_le_one (τ : ℝ) : |chatteringWave τ| ≤ 1 := by
  rcases chatteringWave_mem_pair τ with h | h
  · rw [h]; norm_num
  · rw [mem_singleton_iff.mp h]; norm_num

private lemma intervalIntegrable_chatteringWave (a b : ℝ) :
    IntervalIntegrable chatteringWave volume a b := by
  have hbound : ∀ c d : ℝ, c ≤ d → IntervalIntegrable chatteringWave volume c d := fun c d hcd ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (IntegrableOn.of_bound measure_Icc_lt_top measurable_chatteringWave.aestronglyMeasurable 1
        (Eventually.of_forall fun τ ↦
          (Real.norm_eq_abs (chatteringWave τ)).symm ▸ chatteringWave_abs_le_one τ))
  rcases le_total a b with hab | hab
  · exact hbound a b hab
  · exact (hbound b a hab).symm

private lemma chatteringWave_eq_on_Ico (m : ℕ) {τ : ℝ} (hτ : τ ∈ Ico (m : ℝ) ((m : ℝ) + 1)) :
    chatteringWave τ = (-1 : ℝ) ^ m := by
  have hfl : ⌊τ⌋ = (m : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hτ.1, by exact_mod_cast hτ.2⟩
  simp only [chatteringWave, hfl, zpow_natCast]

private lemma integral_chatteringWave_nat (k : ℕ) :
    ∫ τ in (0 : ℝ)..(k : ℝ), chatteringWave τ = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hunit : ∫ τ in (k : ℝ)..((k : ℝ) + 1), chatteringWave τ = (-1 : ℝ) ^ k := by
      have hae : ∀ᵐ τ ∂volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1)),
          chatteringWave τ = (-1 : ℝ) ^ k := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_ne_real ((k : ℝ) + 1)] with τ hne hτ
        exact chatteringWave_eq_on_Ico k ⟨hτ.1.le, hτ.2.lt_of_ne hne⟩
      rw [intervalIntegral.integral_congr_ae
        (ae_imp_of_ae_restrict (uIoc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) ▸ hae))]
      simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul]
    have hsplit : (∫ τ in (0 : ℝ)..((k + 1 : ℕ) : ℝ), chatteringWave τ) =
        (∫ τ in (0 : ℝ)..(k : ℝ), chatteringWave τ) +
          ∫ τ in (k : ℝ)..((k : ℝ) + 1), chatteringWave τ := by
      push_cast
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_chatteringWave 0 k)
        (intervalIntegrable_chatteringWave k ((k : ℝ) + 1))).symm
    rw [hsplit, ih, hunit]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      simp [hk, show (2 * j + 1) % 2 = 1 by omega, pow_mul]
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      simp [hk, show (2 * j + 1 + 1) % 2 = 0 by omega, pow_add, pow_mul]

private lemma abs_integral_chatteringWave_le_one {T : ℝ} (hT : 0 ≤ T) :
    |∫ τ in (0 : ℝ)..T, chatteringWave τ| ≤ 1 := by
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, ⌊T⌋₊ = k := ⟨⌊T⌋₊, rfl⟩
  have hk_le : (k : ℝ) ≤ T := hk_def ▸ Nat.floor_le hT
  have hT_lt : T < (k : ℝ) + 1 := hk_def ▸ Nat.lt_floor_add_one T
  have hsplit : (∫ τ in (0 : ℝ)..T, chatteringWave τ) =
      (∫ τ in (0 : ℝ)..(k : ℝ), chatteringWave τ) + ∫ τ in (k : ℝ)..T, chatteringWave τ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chatteringWave 0 k) (intervalIntegrable_chatteringWave k T)).symm
  have hrem : ∫ τ in (k : ℝ)..T, chatteringWave τ = (T - k) * (-1 : ℝ) ^ k := by
    have hae : ∀ᵐ τ ∂volume.restrict (Ioc (k : ℝ) T), chatteringWave τ = (-1 : ℝ) ^ k := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with τ hτ; exact chatteringWave_eq_on_Ico k ⟨hτ.1.le, hτ.2.trans_lt hT_lt⟩
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (uIoc_of_le hk_le ▸ hae))]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [hsplit, integral_chatteringWave_nat k, hrem]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    push_cast at hk_le hT_lt
    simp only [hk, ↓reduceIte, zero_add, pow_mul, neg_one_sq, one_pow, mul_one, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    push_cast at hk_le hT_lt
    simp only [hk, one_ne_zero, ↓reduceIte, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
      mul_neg, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma chattering_common_props :
    let u : ℕ → ℝ → ℝ := fun n t ↦ (-1 : ℝ) ^ ⌊(2 : ℝ) ^ n * t⌋
    let r : ℕ → ℝ → ℝ := fun n t ↦ ∫ s in (0 : ℝ)..t, u n s
    (∀ n, Measurable (u n)) ∧ (∀ n t, u n t ∈ ({-1, 1} : Set ℝ)) ∧
    (∀ n, ContinuousOn (r n) (Icc 0 1)) ∧
    (∀ n, ∀ t ∈ Icc 0 1, r n t = r n 0 + ∫ s in (0 : ℝ)..t, u n s) ∧
    TendstoUniformlyOn r (fun _ ↦ 0) atTop (Icc 0 1) := by
  refine ⟨fun n ↦ measurable_chatteringWave.comp (measurable_const.mul measurable_id),
    fun n t ↦ chatteringWave_mem_pair _, fun n ↦ ?_, fun _ _ _ ↦ by simp, ?_⟩
  · have hint : IntervalIntegrable (fun s ↦ chatteringWave ((2 : ℝ) ^ n * s)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        (IntegrableOn.of_bound measure_Icc_lt_top
          (measurable_chatteringWave.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
          1 (Eventually.of_forall fun s ↦
            (Real.norm_eq_abs (chatteringWave ((2 : ℝ) ^ n * s))).symm ▸
              chatteringWave_abs_le_one _))
    exact uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸
      (hint.absolutelyContinuousOnInterval_intervalIntegral'
        (left_mem_uIcc (a := (0 : ℝ)) (b := 1))).continuousOn
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn t ht
    rw [dist_zero_left, Real.norm_eq_abs]
    change |∫ s in (0 : ℝ)..t, chatteringWave ((2 : ℝ) ^ n * s)| < ε
    rw [intervalIntegral.integral_comp_mul_left chatteringWave (by positivity : (2 : ℝ) ^ n ≠ 0),
      mul_zero, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hle := abs_integral_chatteringWave_le_one
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) ht.1)
    have hinv : ((2 : ℝ) ^ n)⁻¹ * |∫ τ in (0 : ℝ)..((2 : ℝ) ^ n * t), chatteringWave τ| ≤
        (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow]; exact mul_le_of_le_one_right (by positivity) hle
    exact hinv.trans_lt hn

/-- **Non-vacuity chattering witness for Filippov trajectory compactness.**
For the 1D controlled system `f(x, u) = u` with convex compact control set `A = [-1, 1]`, the
rapidly oscillating chattering controls `u_n(t) = (-1)^⌊2^n t⌋` generate trajectories converging
uniformly on `[0, 1]` to `r_lim(t) = 0`, which is realized by the relaxed control
`u_lim(t) = 0 ∈ [-1, 1]`. -/
theorem witness_filippov_chattering_fin1 :
    let f : ℝ → ℝ → ℝ := fun _ w ↦ w
    let A : Set ℝ := Icc (-1) 1
    let u : ℕ → ℝ → ℝ := fun n t ↦ (-1 : ℝ) ^ ⌊(2 : ℝ) ^ n * t⌋
    let r : ℕ → ℝ → ℝ := fun n t ↦ ∫ s in (0 : ℝ)..t, u n s
    let r_lim : ℝ → ℝ := fun _ ↦ 0
    let u_lim : ℝ → ℝ := fun _ ↦ 0
    (0 : ℝ) ≤ 1 ∧ A.Nonempty ∧ MeasurableSet A ∧
    (∀ x, ContinuousOn (f x) A) ∧ (∀ x, ∀ w ∈ A, ‖f x w‖ ≤ 1) ∧
    (∀ x y, ∀ w ∈ A, ‖f x w - f y w‖ ≤ 0 * ‖x - y‖) ∧
    (∀ x, IsCompact ((f x) '' A) ∧ Convex ℝ ((f x) '' A)) ∧
    (∀ n, Measurable (u n)) ∧ (∀ n t, u n t ∈ A) ∧
    (∀ n, ContinuousOn (r n) (Icc 0 1)) ∧
    (∀ n, ∀ t ∈ Icc 0 1, r n t = r n 0 + ∫ s in (0 : ℝ)..t, f (r n s) (u n s)) ∧
    TendstoUniformlyOn r r_lim atTop (Icc 0 1) ∧
    Measurable u_lim ∧ (∀ t, u_lim t ∈ A) ∧ ContinuousOn r_lim (Icc 0 1) ∧
    ∀ t ∈ Icc 0 1, r_lim t = r_lim 0 + ∫ s in (0 : ℝ)..t, f (r_lim s) (u_lim s) := by
  obtain ⟨hu_meas, hu_pair, hr_cont, hr_ode, hr_unif⟩ := chattering_common_props
  refine ⟨by norm_num, ⟨0, by norm_num, by norm_num⟩, measurableSet_Icc,
    fun _ ↦ continuousOn_id, fun _ w hw ↦ (Real.norm_eq_abs w).symm ▸ abs_le.mpr hw,
    fun _ _ _ _ ↦ by norm_num,
    fun _ ↦ by simpa only [image_id'] using ⟨isCompact_Icc, convex_Icc (-1) 1⟩,
    hu_meas, fun n t ↦ ?_, hr_cont, hr_ode, hr_unif, measurable_const,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, continuousOn_const, fun _ _ ↦ by simp⟩
  dsimp only
  rcases hu_pair n t with h | h
  · have hval : (-1 : ℝ) ^ ⌊(2 : ℝ) ^ n * t⌋ = -1 := h
    rw [hval]; norm_num
  · have hval : (-1 : ℝ) ^ ⌊(2 : ℝ) ^ n * t⌋ = 1 := h
    rw [hval]; norm_num

/-- **Sharpness witness demonstrating necessity of velocity-set convexity.**
For the 1D controlled system `f(x, u) = u` with compact, non-convex control set `A = {-1, 1}`,
the chattering trajectories `r_n(t) = ∫_0^t (-1)^⌊2^n s⌋ ds` satisfy every hypothesis of
`OptimalControl.filippov_limit_realizable` except convexity of `f (r_lim t) '' A = {-1, 1}` and
converge uniformly on `[0, 1]` to `r_lim(t) = 0`, yet no measurable control `u_lim : ℝ → ℝ` taking
values in `{-1, 1}` realizes `r_lim` on `[0, 1]`. -/
theorem witness_filippov_nonconvex_counterexample_fin1 :
    let f : ℝ → ℝ → ℝ := fun _ w ↦ w
    let A : Set ℝ := {-1, 1}
    let u : ℕ → ℝ → ℝ := fun n t ↦ (-1 : ℝ) ^ ⌊(2 : ℝ) ^ n * t⌋
    let r : ℕ → ℝ → ℝ := fun n t ↦ ∫ s in (0 : ℝ)..t, u n s
    let r_lim : ℝ → ℝ := fun _ ↦ 0
    IsCompact A ∧ A.Nonempty ∧ MeasurableSet A ∧ ¬ Convex ℝ A ∧
    (∀ x, ContinuousOn (f x) A) ∧ (∀ x, ∀ w ∈ A, ‖f x w‖ ≤ 1) ∧
    (∀ x y, ∀ w ∈ A, ‖f x w - f y w‖ ≤ 0 * ‖x - y‖) ∧
    (∀ n, Measurable (u n)) ∧ (∀ n t, u n t ∈ A) ∧
    (∀ n, ContinuousOn (r n) (Icc 0 1)) ∧
    (∀ n, ∀ t ∈ Icc 0 1, r n t = r n 0 + ∫ s in (0 : ℝ)..t, f (r n s) (u n s)) ∧
    TendstoUniformlyOn r r_lim atTop (Icc 0 1) ∧
    ¬ ∃ u_lim : ℝ → ℝ, Measurable u_lim ∧ (∀ t, u_lim t ∈ A) ∧
        ∀ t ∈ Icc 0 1, r_lim t = r_lim 0 + ∫ s in (0 : ℝ)..t, f (r_lim s) (u_lim s) := by
  obtain ⟨hu_meas, hu_pair, hr_cont, hr_ode, hr_unif⟩ := chattering_common_props
  refine ⟨IsCompact.insert isCompact_singleton (-1), ⟨-1, mem_insert _ _⟩,
    MeasurableSet.insert (MeasurableSet.singleton (1 : ℝ)) (-1), ?_,
    fun _ ↦ continuousOn_id, fun _ w hw ↦ ?_, fun _ _ _ _ ↦ by norm_num,
    hu_meas, hu_pair, hr_cont, hr_ode, hr_unif, ?_⟩
  · intro hconv
    have hmem : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ ({-1, 1} : Set ℝ) :=
      hconv (mem_insert (-1) {1}) (mem_insert_of_mem (-1) rfl) (by norm_num) (by norm_num)
        (by norm_num)
    norm_num at hmem
  · rcases hw with rfl | rfl <;> norm_num
  · rintro ⟨u_lim, hu_meas, hu_mem, hode⟩
    have hint : IntegrableOn u_lim (Icc 0 1) :=
      IntegrableOn.of_bound measure_Icc_lt_top hu_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by
          rcases hu_mem t with ht | ht
          · simp [ht]
          · rw [mem_singleton_iff.mp ht]; norm_num)
    have hae_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 1),
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (u_lim t) t :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (by norm_num : (0 : ℝ) ≤ 1) hint).mpr (fun t ht ↦ by simpa using hode t ht)).2
    have : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot := ae_neBot.mpr (by simp)
    obtain ⟨t, ht⟩ := hae_deriv.exists
    have h0 : u_lim t = 0 := ht.unique (hasDerivAt_const t (0 : ℝ))
    rcases hu_mem t with h1 | h1
    · rw [h1] at h0; norm_num at h0
    · rw [mem_singleton_iff.mp h1] at h0; norm_num at h0

end Witnesses

end OptimalControl
