module

public import PaperLib.Analysis.BoundaryGreen.GreenPotentialDeriv
public import PaperLib.Analysis.BoundaryGreen.SingularPoisson
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Classical Singular Dirichlet Poisson Solvability and Weighted $W_0^{1,p}$ Regularity

This module develops two elliptic regularity theorems on bounded $C^2$ domains
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$) used in the existence, boundary-decay, and extremal
solution analysis of singular elliptic equations:

1. `TauCeti.PDE.IsC2Domain.exists_classical_poisson_of_rpow_bound`: classical
   $C^2(\Omega) \cap C(\overline{\Omega})$ solvability of $-\Delta u = f$ in $\Omega$, $u = 0$ on
   $\partial\Omega$, with $u = \mathcal{G}_\Omega[f]$ and two-sided weight bounds, for any locally
   $\alpha$-Hölder source $f$ with $0 \le f(y) \le C_f\,\mathrm{dist}(y, \partial\Omega)^{\tau - 2}$
   with $\tau \in (0, 2)$.
2. `TauCeti.PDE.IsC2Domain.exists_w1p0_norm_le_integral_neg_laplacian_mul_rpow`: the
   weighted $L^1(\Omega; \rho^{1 - \beta'}\,dx) \to W_0^{1, N/(N-\beta)}(\Omega)$
   regularity and norm estimate
   $$
   \|u\|_{W_0^{1, N/(N-\beta)}(\Omega)} \le
     C_{\beta, \beta'} \int_\Omega (-\Delta u(y))\,\mathrm{dist}(y, \partial\Omega)^{1 - \beta'}\,dy
   $$
   for $0 < \beta < \beta' < 1$ and classical superharmonic functions
   $u \in C^2(\Omega) \cap C(\overline{\Omega})$ vanishing on $\partial\Omega$.

## Main declarations

* `TauCeti.PDE.IsC2Domain.exists_classical_poisson_of_rpow_bound`
* `TauCeti.PDE.IsC2Domain.exists_w1p0_norm_le_integral_neg_laplacian_mul_rpow`
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti.PDE

open PaperLib.PDE

private lemma nontrivial_euclideanSpace_reg {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma continuousOn_of_locallyHolder_reg {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} (hα0 : 0 < α)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfH : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T) :
    ContinuousOn f U := by
  intro x hx
  obtain ⟨T, hT, _, hK⟩ := hfH x hx
  exact ((hK.continuousOn hα0).continuousAt hT).continuousWithinAt

/-! ### 1. Classical Dirichlet Poisson Solvability Under Singular Boundary Growth -/

section SingularPoissonSolvability

/-- **Classical Dirichlet Poisson solvability under singular boundary growth**:
on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), if `f : ℝ^N → ℝ` is locally `α`-Hölder on `Ω`
(`0 < α < 1`) and satisfies `0 ≤ f(y) ≤ C_f * boundaryDist Ω y ^ (τ - 2)` on `Ω` with `τ ∈ (0, 2)`
and `0 ≤ C_f`, then `u := dirichletGreenOp N Ω f` belongs to `C²(Ω) ∩ C(closure Ω)`, vanishes on
`frontier Ω`, solves `-Δ u = f` in `Ω`, and satisfies
`0 ≤ u(x) ≤ C_f * dirichletGreenOp N Ω (ρ ^ (τ - 2)) x` on `Ω`. -/
theorem IsC2Domain.exists_classical_poisson_of_rpow_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {τ C_f : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) (hCf : 0 ≤ C_f)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_nn : ∀ y ∈ Ω, 0 ≤ f y)
    (hf_le : ∀ y ∈ Ω, f y ≤ C_f * Metric.boundaryDist Ω y ^ (τ - 2))
    (hfH : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T) :
    ContDiffOn ℝ 2 (dirichletGreenOp N Ω f) Ω ∧
      ContinuousOn (dirichletGreenOp N Ω f) (closure Ω) ∧
      (∀ z ∈ frontier Ω, dirichletGreenOp N Ω f z = 0) ∧
      (∀ x ∈ Ω, -Δ (dirichletGreenOp N Ω f) x = f x) ∧
      (∀ x ∈ Ω,
        IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f y) Ω volume ∧
        0 ≤ dirichletGreenOp N Ω f x ∧
        dirichletGreenOp N Ω f x ≤
          C_f * dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_reg hN
  obtain ⟨c_τ, hc_τ_gt1, h_sand⟩ := IsC2Domain.exists_dirichletGreenOp_rpow_bounds hΩ hτ0 hτ2
  have hc_τ_pos : 0 < c_τ := zero_lt_one.trans hc_τ_gt1
  have hf_cont : ContinuousOn f Ω := continuousOn_of_locallyHolder_reg hα0 hfH
  have hf_meas : AEStronglyMeasurable f (volume.restrict Ω) :=
    hf_cont.aestronglyMeasurable hΩ.isOpen.measurableSet
  have hGf_int : ∀ x ∈ Ω, IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f y) Ω volume := by
    intro x hx
    have hdom : IntegrableOn
        (fun y ↦ C_f * (boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2)))
        Ω volume := (h_sand x hx).1.const_mul C_f
    refine hdom.mono'
      (((integrableOn_boundaryGreenKernel_one hΩ hx).aestronglyMeasurable).mul hf_meas) ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
    have hG_nn := boundaryGreenKernel_nonneg hΩ x y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG_nn (hf_nn y hy))]
    calc boundaryGreenKernel N Ω x y * f y
        ≤ boundaryGreenKernel N Ω x y * (C_f * Metric.boundaryDist Ω y ^ (τ - 2)) :=
          mul_le_mul_of_nonneg_left (hf_le y hy) hG_nn
      _ = C_f * (boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2)) := by ring
  let f_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k y ↦ min (f y) ((k : ℝ) + 1)
  have hex_uk : ∀ k : ℕ, ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧ (∀ x ∈ Ω, -Δ u x = f_k k x) ∧
      ∀ x ∈ closure Ω, u x = dirichletGreenOp N Ω (f_k k) x := by
    intro k
    refine exists_classical_poisson_of_bounded_holder hΩ hα0 hα1
      ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (k : ℝ) + 1)).subset ?_)
      (fun x hx ↦ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg
        (le_min (hf_nn y hy) (by positivity))]
      exact min_le_right _ _
    · obtain ⟨T, hT, K, hK⟩ := hfH x hx
      exact ⟨T, hT, K, holderOnWith_min_const hK ((k : ℝ) + 1)⟩
  choose u_k hu_k_cd hu_k_cont hu_k_fr hu_k_lap hu_k_rep using hex_uk
  have huk_tendsto : ∀ x ∈ Ω,
      Tendsto (fun k ↦ u_k k x) atTop (𝓝 (dirichletGreenOp N Ω f x)) := by
    intro x hx
    have h_eq : (fun k ↦ u_k k x) =
        fun k ↦ ∫ y in Ω, boundaryGreenKernel N Ω x y * f_k k y := by
      ext k; rw [hu_k_rep k x (subset_closure hx), dirichletGreenOp_apply]
    rw [h_eq, dirichletGreenOp_apply]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ boundaryGreenKernel N Ω x y * f y)
      (fun k ↦ ((integrableOn_boundaryGreenKernel_one hΩ hx).aestronglyMeasurable).mul
        ((hf_cont.inf continuousOn_const).aestronglyMeasurable hΩ.isOpen.measurableSet))
      (hGf_int x hx) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      have hG_nn := boundaryGreenKernel_nonneg hΩ x y
      have hfk_nn : 0 ≤ f_k k y := le_min (hf_nn y hy) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG_nn hfk_nn)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hG_nn
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨K, hK⟩ := exists_nat_ge (f y)
      filter_upwards [eventually_ge_atTop K] with k hk
      have hle : f y ≤ (k : ℝ) + 1 := hK.trans (by exact_mod_cast Nat.le_succ_of_le hk)
      simp [f_k, min_eq_left hle]
  have hGfk_int : ∀ x ∈ Ω, ∀ k : ℕ,
      IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f_k k y) Ω volume := by
    intro x hx k
    refine (hGf_int x hx).mono'
      (((integrableOn_boundaryGreenKernel_one hΩ hx).aestronglyMeasurable).mul
        ((hf_cont.inf continuousOn_const).aestronglyMeasurable hΩ.isOpen.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
    have hG_nn := boundaryGreenKernel_nonneg hΩ x y
    have hfk_nn : 0 ≤ f_k k y := le_min (hf_nn y hy) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG_nn hfk_nn)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hG_nn
  have huk_mono : ∀ {m k : ℕ}, m ≤ k → ∀ x ∈ Ω, u_k m x ≤ u_k k x := by
    intro m k hmk x hx
    rw [hu_k_rep m x (subset_closure hx), hu_k_rep k x (subset_closure hx)]
    refine dirichletGreenOp_mono_of_nonneg hΩ (hGfk_int x hx m) (hGfk_int x hx k) fun y _ ↦ ?_
    dsimp [f_k]
    exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hmk 1)
  have hu_bounds : ∀ x ∈ Ω,
      0 ≤ dirichletGreenOp N Ω f x ∧
      dirichletGreenOp N Ω f x ≤
        C_f * dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [dirichletGreenOp_apply]
      exact setIntegral_nonneg hΩ.isOpen.measurableSet fun y hy ↦
        mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (hf_nn y hy)
    · have hdom_cf : IntegrableOn
          (fun y ↦ boundaryGreenKernel N Ω x y * (C_f * Metric.boundaryDist Ω y ^ (τ - 2)))
          Ω volume :=
        IntegrableOn.congr_fun ((h_sand x hx).1.const_mul C_f) (fun _ _ ↦ by ring)
          hΩ.isOpen.measurableSet
      have hmono := dirichletGreenOp_mono_of_nonneg hΩ (hGf_int x hx) hdom_cf fun y hy ↦ hf_le y hy
      rwa [dirichletGreenOp_const_mul] at hmono
  have hu_cd : ContDiffOn ℝ 2 (dirichletGreenOp N Ω f) Ω ∧
      ∀ x ∈ Ω, -Δ (dirichletGreenOp N Ω f) x = f x := by
    suffices h_loc : ∀ x₀ ∈ Ω,
        ContDiffAt ℝ 2 (dirichletGreenOp N Ω f) x₀ ∧ -Δ (dirichletGreenOp N Ω f) x₀ = f x₀ from
      ⟨fun x hx ↦ (h_loc x hx).1.contDiffWithinAt, fun x hx ↦ (h_loc x hx).2⟩
    intro x₀ hx₀
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
    let r : ℝ := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hcb_sub : Metric.closedBall x₀ r ⊆ Ω :=
      (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball₀
    obtain ⟨y_min, hy_min_cb, hy_min_le⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
      ⟨x₀, mem_closedBall_self hr.le⟩ (Metric.continuous_boundaryDist Ω).continuousOn
    let d_min : ℝ := Metric.boundaryDist Ω y_min
    have hd_min_pos : 0 < d_min :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty (hcb_sub hy_min_cb)
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (C_f * d_min ^ (τ - 2))
    have hfk_eq : ∀ k ≥ K₀, ∀ y ∈ Metric.ball x₀ r, f_k k y = f y := by
      intro k hk y hy
      have hy_cb : y ∈ Metric.closedBall x₀ r := ball_subset_closedBall hy
      have hyΩ : y ∈ Ω := hcb_sub hy_cb
      have hd_ge : d_min ≤ Metric.boundaryDist Ω y := hy_min_le hy_cb
      have hfy_le : f y ≤ (k : ℝ) + 1 := by
        calc f y ≤ C_f * Metric.boundaryDist Ω y ^ (τ - 2) := hf_le y hyΩ
          _ ≤ C_f * d_min ^ (τ - 2) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hd_min_pos hd_ge (by linarith)) hCf
          _ ≤ (K₀ : ℝ) := hK₀
          _ ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
      simp [f_k, min_eq_left hfy_le]
    let h_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k z ↦ u_k k z - u_k K₀ z
    have hh_harm : ∀ k ≥ K₀, HarmonicOnNhd (h_seq k) (Metric.ball x₀ r) := by
      intro k hk z hz
      have hzΩ : z ∈ Ω := hcb_sub (ball_subset_closedBall hz)
      have hcd_k : ContDiffAt ℝ 2 (u_k k) z :=
        (hu_k_cd k).contDiffAt (hΩ.isOpen.mem_nhds hzΩ)
      have hcd_K0 : ContDiffAt ℝ 2 (u_k K₀) z :=
        (hu_k_cd K₀).contDiffAt (hΩ.isOpen.mem_nhds hzΩ)
      refine ⟨hcd_k.sub hcd_K0, ?_⟩
      filter_upwards [Metric.ball_mem_nhds z
        (Metric.isOpen_iff.mp isOpen_ball z hz).choose_spec.1] with w hw
      have hw_ball : w ∈ Metric.ball x₀ r :=
        (Metric.isOpen_iff.mp isOpen_ball z hz).choose_spec.2 hw
      have hwΩ : w ∈ Ω := hcb_sub (ball_subset_closedBall hw_ball)
      have hlap_sub := (hu_k_cd k).contDiffAt (hΩ.isOpen.mem_nhds hwΩ) |>.laplacian_sub
        ((hu_k_cd K₀).contDiffAt (hΩ.isOpen.mem_nhds hwΩ))
      change Δ (h_seq k) w = Δ (u_k k) w - Δ (u_k K₀) w at hlap_sub
      have hlk := hu_k_lap k w hwΩ
      have hl0 := hu_k_lap K₀ w hwΩ
      rw [hfk_eq k hk w hw_ball] at hlk
      rw [hfk_eq K₀ le_rfl w hw_ball] at hl0
      rw [hlap_sub]
      change Δ (u_k k) w - Δ (u_k K₀) w = 0
      linarith
    have hh_nonneg : ∀ k ≥ K₀, ∀ z ∈ Metric.ball x₀ r, 0 ≤ h_seq k z := fun k hk z hz ↦ by
      dsimp [h_seq]; linarith [huk_mono hk z (hcb_sub (ball_subset_closedBall hz))]
    let h_lim : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ dirichletGreenOp N Ω f z - u_k K₀ z
    have hunif : TendstoUniformlyOn h_seq h_lim atTop (Metric.ball x₀ (r / 4)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hε_pos : 0 < ε / (3 ^ N + 1) := by positivity
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (huk_tendsto x₀ hx₀) (ε / (3 ^ N + 1)) hε_pos
      rw [eventually_atTop]
      refine ⟨max K₀ M₀, fun k hk z hz ↦ ?_⟩
      have hk_K0 : K₀ ≤ k := le_of_max_le_left hk
      have hk_M0 : M₀ ≤ k := le_of_max_le_right hk
      have hz_ball : z ∈ Metric.ball x₀ r :=
        Metric.ball_subset_ball (by linarith [hr]) hz
      have hzΩ : z ∈ Ω := hcb_sub (ball_subset_closedBall hz_ball)
      have h_le_lim : h_seq k z ≤ h_lim z := by
        dsimp [h_seq, h_lim]
        have hlim_ge := ge_of_tendsto (huk_tendsto z hzΩ)
          (eventually_atTop.mpr ⟨k, fun m hm ↦ huk_mono hm z hzΩ⟩)
        linarith
      have h_diff_le : h_lim z - h_seq k z ≤ 3 ^ N * (dirichletGreenOp N Ω f x₀ - u_k k x₀) := by
        have h_diff_k : ∀ m ≥ k,
            h_seq m z - h_seq k z ≤ 3 ^ N * (h_seq m x₀ - h_seq k x₀) := by
          intro m hm
          have h_diff_harm : HarmonicOnNhd (fun w ↦ h_seq m w - h_seq k w)
              (Metric.ball x₀ (4 * (r / 4))) := by
            rw [show (4 : ℝ) * (r / 4) = r by ring]
            exact (hh_harm m (hk_K0.trans hm)).sub (hh_harm k hk_K0)
          have h_diff_nn : ∀ w ∈ Metric.ball x₀ (4 * (r / 4)), 0 ≤ h_seq m w - h_seq k w := by
            rw [show (4 : ℝ) * (r / 4) = r by ring]
            exact fun w hw ↦ by
              dsimp [h_seq]; linarith [huk_mono hm w (hcb_sub (ball_subset_closedBall hw))]
          have h_harn := h_diff_harm.le_three_pow_mul_of_nonneg h_diff_nn hz
            (Metric.mem_ball_self (by positivity))
          simpa [finrank_euclideanSpace_fin] using h_harn
        have h_tend : Tendsto (fun m ↦ h_seq m z - h_seq k z) atTop (𝓝 (h_lim z - h_seq k z)) :=
          ((huk_tendsto z hzΩ).sub_const _).sub tendsto_const_nhds
        have h_tend_rhs : Tendsto (fun m ↦ 3 ^ N * (h_seq m x₀ - h_seq k x₀)) atTop
            (𝓝 (3 ^ N * (dirichletGreenOp N Ω f x₀ - u_k k x₀))) := by
          have h1 : Tendsto (fun m ↦ h_seq m x₀ - h_seq k x₀) atTop
              (𝓝 (dirichletGreenOp N Ω f x₀ - u_k k x₀)) := by
            have h2 := ((huk_tendsto x₀ hx₀).sub_const (u_k K₀ x₀)).sub
              (tendsto_const_nhds (x := u_k k x₀ - u_k K₀ x₀))
            convert h2 using 2; ring
          exact h1.const_mul (3 ^ N)
        exact le_of_tendsto_of_tendsto h_tend h_tend_rhs
          (eventually_atTop.mpr ⟨k, h_diff_k⟩)
      have hx₀_close : |u_k k x₀ - dirichletGreenOp N Ω f x₀| < ε / (3 ^ N + 1) := by
        simpa [Real.dist_eq] using hM₀ k hk_M0
      have hx₀_le : dirichletGreenOp N Ω f x₀ - u_k k x₀ ≤ ε / (3 ^ N + 1) := by
        linarith [(abs_lt.mp hx₀_close).1]
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_le_lim)]
      calc h_lim z - h_seq k z
          ≤ 3 ^ N * (dirichletGreenOp N Ω f x₀ - u_k k x₀) := h_diff_le
        _ ≤ 3 ^ N * (ε / (3 ^ N + 1)) :=
            mul_le_mul_of_nonneg_left hx₀_le (by positivity)
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    have hlim_harm : HarmonicOnNhd h_lim (Metric.ball x₀ (r / 4)) :=
      TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
        (eventually_atTop.mpr ⟨K₀, fun k hk ↦ (hh_harm k hk).mono
          (Metric.ball_subset_ball (by linarith))⟩)
        hunif.tendstoLocallyUniformlyOn
    have hx₀_mem : x₀ ∈ Metric.ball x₀ (r / 4) := Metric.mem_ball_self (by positivity)
    have hlim_cd : ContDiffAt ℝ 2 h_lim x₀ := (hlim_harm x₀ hx₀_mem).1
    have hlim_lap : Δ h_lim x₀ = 0 := (hlim_harm x₀ hx₀_mem).2.self_of_nhds
    have huK0_cd : ContDiffAt ℝ 2 (u_k K₀) x₀ := (hu_k_cd K₀).contDiffAt (hΩ.isOpen.mem_nhds hx₀)
    have hu_eq_add : dirichletGreenOp N Ω f = fun z ↦ h_lim z + u_k K₀ z := by
      ext z; dsimp [h_lim]; ring
    refine ⟨?_, ?_⟩
    · rw [hu_eq_add]; exact hlim_cd.add huK0_cd
    · rw [hu_eq_add]
      have hlap_add := hlim_cd.laplacian_add huK0_cd
      change Δ (fun z ↦ h_lim z + u_k K₀ z) x₀ = Δ h_lim x₀ + Δ (u_k K₀) x₀ at hlap_add
      have hl0 := hu_k_lap K₀ x₀ hx₀
      rw [hfk_eq K₀ le_rfl x₀ (Metric.mem_ball_self hr)] at hl0
      linarith
  have hu_fr : ∀ z ∈ frontier Ω, dirichletGreenOp N Ω f z = 0 := fun z hz ↦
    dirichletGreenOp_eq_zero_of_notMem f (hΩ.isOpen.frontier_eq ▸ hz).2
  have hu_cont : ContinuousOn (dirichletGreenOp N Ω f) (closure Ω) := by
    intro x hx_cl
    by_cases hxΩ : x ∈ Ω
    · exact ((hu_cd.1.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).continuousAt).continuousWithinAt
    · have hx_fr : x ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hx_cl, hxΩ⟩
      have h0 : dirichletGreenOp N Ω f x = 0 := hu_fr x hx_fr
      have hprof_cont : Continuous (fun y ↦ (C_f * c_τ) * powerWeightProfile N Ω τ y) :=
        continuous_const.mul (continuous_powerWeightProfile N Ω hτ0)
      have hprof_x : (C_f * c_τ) * powerWeightProfile N Ω τ x = 0 := by
        rw [powerWeightProfile_eq_zero_of_notMem hτ0 hxΩ, mul_zero]
      have hlim_prof : Tendsto (fun y ↦ (C_f * c_τ) * powerWeightProfile N Ω τ y)
          (nhdsWithin x (closure Ω)) (𝓝 0) :=
        hprof_x ▸ hprof_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [ContinuousWithinAt, h0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_prof
        (eventually_nhdsWithin_of_forall fun y hy_cl ↦ ?_)
        (eventually_nhdsWithin_of_forall fun y hy_cl ↦ ?_)
      · by_cases hyΩ : y ∈ Ω
        · exact (hu_bounds y hyΩ).1
        · rw [dirichletGreenOp_eq_zero_of_notMem f hyΩ]
      · by_cases hyΩ : y ∈ Ω
        · calc dirichletGreenOp N Ω f y
              ≤ C_f * dirichletGreenOp N Ω (fun z ↦ Metric.boundaryDist Ω z ^ (τ - 2)) y :=
                (hu_bounds y hyΩ).2
            _ ≤ C_f * (c_τ * powerWeightProfile N Ω τ y) :=
                mul_le_mul_of_nonneg_left (h_sand y hyΩ).2.2 hCf
            _ = (C_f * c_τ) * powerWeightProfile N Ω τ y := by ring
        · rw [dirichletGreenOp_eq_zero_of_notMem f hyΩ]
          exact mul_nonneg (mul_nonneg hCf hc_τ_pos.le) (powerWeightProfile_nonneg N Ω hτ0 y)
  exact ⟨hu_cd.1, hu_cont, hu_fr, hu_cd.2, fun x hx ↦ ⟨hGf_int x hx, hu_bounds x hx⟩⟩

end SingularPoissonSolvability

/-! ### 2. Weighted $L^1(\Omega; \rho^{1 - \beta'}\,dx) \to W_0^{1, N/(N - \beta)}(\Omega)$ -/

section WeightedL1ToW1p0

private def weightedKernelΦ (N : ℕ) (β' : ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if y = x then 0 else ‖x - y‖ ^ (β' - (N : ℝ))

private lemma weightedKernelΦ_nonneg (N : ℕ) (β' : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ weightedKernelΦ N β' x y := by
  dsimp [weightedKernelΦ]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (norm_nonneg _) _

private lemma measurable_weightedKernelΦ (N : ℕ) (β' : ℝ) :
    Measurable (Function.uncurry (weightedKernelΦ N β')) := by
  have hdiag :
      MeasurableSet {q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | q.2 = q.1} :=
    isClosed_eq continuous_snd continuous_fst |>.measurableSet
  refine Measurable.ite hdiag measurable_const ?_
  exact (continuous_fst.sub continuous_snd).norm.measurable.pow_const _

private lemma weighted_pt_bound_of_c2 {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {β' C_ker C_grad : ℝ} (hβ'0 : 0 < β') (hβ'1 : β' < 1)
    (hC_ker_pos : 0 < C_ker) (_hC_grad_pos : 0 < C_grad)
    (h_ker_bd : ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      boundaryGreenKernel N Ω x y ≤
        C_ker * (Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')))
    (h_ker_grad : ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x ∧
        ‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖ ≤
          C_grad * min (‖x - y‖ ^ (1 - (N : ℝ)))
            (Metric.boundaryDist Ω y * ‖x - y‖ ^ (-(N : ℝ))) ∧
        ∀ {β' : ℝ}, 0 < β' → β' < 1 →
          ‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖ ≤
            C_grad * Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β'))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hu_fr : ∀ z ∈ frontier Ω, u z = 0) (hg_nn : ∀ x ∈ Ω, 0 ≤ -Δ u x)
    (hg_int : IntegrableOn (fun y ↦ (-Δ u y) * Metric.boundaryDist Ω y ^ (1 - β')) Ω volume) :
    ∀ x ∈ Ω, |u x| + ‖∇ u x‖ ≤
      (C_ker + C_grad) * ∫ y in Ω, (-Δ u y) * Metric.boundaryDist Ω y ^ (1 - β') /
        ‖x - y‖ ^ ((N : ℝ) - β') := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_reg hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ -Δ u y
  have hg_cont : ContinuousOn g Ω := (continuousOn_laplacian_of_contDiffOn hΩ.isOpen hu_cd).neg
  have hu_rep : ∀ x ∈ Ω, u x = dirichletGreenOp N Ω g x := fun x hx ↦
    (dirichletGreenOp_neg_laplacian_eq hΩ hu_cont hu_cd hu_fr (Or.inl hg_nn)).2 x
      (subset_closure hx)
  have h_ae_ne : ∀ x ∈ Ω, ∀ᵐ y ∂volume.restrict Ω, y ≠ x := fun x _ ↦ by
    rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
    exact (ae_iff.mpr (by
      simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton])).mono fun _ hy _ ↦ hy
  intro x hx
  obtain ⟨_, _, h_deriv_int, hfderiv_G, _⟩ :=
    IsC2Domain.hasFDerivAt_dirichletGreenOp_of_nonneg_continuousOn hΩ
      hβ'0 hβ'1 hg_cont hg_nn hg_int hx
  have h_op_eq_nhds : dirichletGreenOp N Ω g =ᶠ[𝓝 x] u := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with z hz
    exact (hu_rep z hz).symm
  have hfderiv_u : HasFDerivAt u
      (∫ y in Ω, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x) x :=
    hfderiv_G.congr_of_eventuallyEq h_op_eq_nhds.symm
  have hgrad_u_eq : ∇ u x = ∇ (dirichletGreenOp N Ω g) x := by
    rw [gradient, gradient, hfderiv_u.fderiv, hfderiv_G.fderiv]
  have h_dom_ker : IntegrableOn
      (fun y ↦ C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')))
      Ω volume := by
    have h_meas : AEStronglyMeasurable
        (fun y ↦ C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')))
        (volume.restrict Ω) := by
      rw [show (fun y ↦ C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x - y‖ ^ ((N : ℝ) - β'))) = fun y ↦ C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') *
            (‖x - y‖ ^ ((N : ℝ) - β'))⁻¹) by ext y; simp [div_eq_mul_inv]]
      exact ((hg_cont.aestronglyMeasurable hΩ.isOpen.measurableSet).mul
        ((Metric.continuous_boundaryDist Ω).measurable.pow_const _).aestronglyMeasurable |>.mul
        ((continuous_const.sub continuous_id).norm.measurable.pow_const
          _).inv.aestronglyMeasurable)
        |>.const_mul C_ker
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
    let r : ℝ := min (r₀ / 2) (1 / 2)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    have hcb_sub : Metric.closedBall x r ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith [min_le_left (r₀ / 2) (1 / 2)])).trans hball₀
    obtain ⟨M_g₀, hM_g₀⟩ :=
      (isCompact_closedBall x r).exists_bound_of_continuousOn (hg_cont.mono hcb_sub)
    let M_g : ℝ := max M_g₀ 0 + 1
    have hMg_pos : 0 < M_g := by positivity
    let B_far := Ω \ Metric.ball x r
    let B_near := Metric.ball x r
    have h_far : IntegrableOn
        (fun y ↦ C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')))
        B_far volume := by
      refine (IntegrableOn.mono_set (hg_int.const_mul (C_ker / r ^ ((N : ℝ) - β')))
        sdiff_subset).mono' (h_meas.mono_set sdiff_subset) ?_
      filter_upwards [ae_restrict_mem (hΩ.isOpen.measurableSet.diff measurableSet_ball)] with y hy
      have hy_ge : r ≤ ‖x - y‖ := by
        have hnot := mem_ball.not.mp hy.2
        rw [not_lt, dist_comm, dist_eq_norm] at hnot; exact hnot
      have hrpow_ge : r ^ ((N : ℝ) - β') ≤ ‖x - y‖ ^ ((N : ℝ) - β') :=
        Real.rpow_le_rpow hr.le hy_ge (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have := hg_nn y hy.1
        have := Metric.boundaryDist_nonneg Ω y
        have := Real.rpow_nonneg (norm_nonneg (x - y)) ((N : ℝ) - β')
        positivity)]
      calc C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β'))
          ≤ C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') / r ^ ((N : ℝ) - β')) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
              (mul_nonneg (hg_nn y hy.1) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
              (Real.rpow_pos_of_pos hr _) hrpow_ge) hC_ker_pos.le
        _ = (C_ker / r ^ ((N : ℝ) - β')) * (g y * Metric.boundaryDist Ω y ^ (1 - β')) := by ring
    have h_near : IntegrableOn
        (fun y ↦ C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')))
        B_near volume := by
      let D_dom : ℝ := Metric.diam Ω + 1
      have hD_pos : 0 < D_dom := by dsimp [D_dom]; linarith [Metric.diam_nonneg (s := Ω)]
      have h_ball : IntegrableOn
          (fun y ↦ (C_ker * M_g * D_dom ^ (1 - β')) * ‖x - y‖ ^ (β' - (N : ℝ)))
          B_near volume := by
        have hcomp : IntegrableOn (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ (β' - (N : ℝ)))
            ((fun y ↦ x - y) '' B_near) volume :=
          (integrableOn_ball_norm_rpow_of_gt_neg_dim hN (by linarith) hr).mono_set
            (by
              rintro _ ⟨y, hy, rfl⟩
              rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]; exact mem_ball.mp hy)
        have hpre := ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
          (Homeomorph.subLeft x).measurableEmbedding).mpr hcomp
        exact (hpre.mono_set (Set.subset_preimage_image _ _)).const_mul _
      refine h_ball.mono' (h_meas.mono_set (ball_subset_closedBall.trans hcb_sub)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ hy] with y hy _
      have hyΩ : y ∈ Ω := hcb_sub (ball_subset_closedBall hy)
      have hgy_le : g y ≤ M_g := by
        have h := hM_g₀ y (ball_subset_closedBall hy)
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y hyΩ)] at h
        dsimp [M_g]; linarith [le_max_left M_g₀ 0]
      have hdy_le : Metric.boundaryDist Ω y ≤ D_dom :=
        (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hyΩ).trans
          (by dsimp [D_dom]; linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have := hg_nn y hyΩ
        have := Metric.boundaryDist_nonneg Ω y
        have := Real.rpow_nonneg (norm_nonneg (x - y)) ((N : ℝ) - β')
        positivity)]
      rcases eq_or_ne x y with rfl | hxy
      · rw [sub_self, norm_zero, Real.zero_rpow (by linarith), div_zero, mul_zero,
          Real.zero_rpow (by linarith), mul_zero]
      · have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        calc C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β'))
            ≤ C_ker * (M_g * D_dom ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul hgy_le
                  (Real.rpow_le_rpow (Metric.boundaryDist_nonneg Ω y) hdy_le (by linarith))
                  (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _) hMg_pos.le)
                (Real.rpow_pos_of_pos hr_pos _).le) hC_ker_pos.le
          _ = (C_ker * M_g * D_dom ^ (1 - β')) * ‖x - y‖ ^ (β' - (N : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hr_pos.le, neg_sub]; ring
    exact (h_far.union h_near).mono_set fun y hy ↦ by
      by_cases hyB : y ∈ B_near
      · exact Or.inr hyB
      · exact Or.inl ⟨hy, hyB⟩
  have hu_le : |u x| ≤ C_ker * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
      ‖x - y‖ ^ ((N : ℝ) - β') := by
    rw [hu_rep x hx, dirichletGreenOp_apply,
      abs_of_nonneg (setIntegral_nonneg hΩ.isOpen.measurableSet fun y hy ↦
        mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (hg_nn y hy))]
    calc ∫ y in Ω, boundaryGreenKernel N Ω x y * g y
        ≤ ∫ y in Ω, C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
            ‖x - y‖ ^ ((N : ℝ) - β')) := by
          refine integral_mono_ae ?_ h_dom_ker ?_
          · refine h_dom_ker.mono'
              (((integrableOn_boundaryGreenKernel_one hΩ hx).aestronglyMeasurable).mul
                (hg_cont.aestronglyMeasurable hΩ.isOpen.measurableSet)) ?_
            filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, h_ae_ne x hx] with y hy hyx
            rw [Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (hg_nn y hy))]
            calc boundaryGreenKernel N Ω x y * g y
                ≤ (C_ker * (Metric.boundaryDist Ω y ^ (1 - β') /
                    ‖x - y‖ ^ ((N : ℝ) - β'))) * g y :=
                  mul_le_mul_of_nonneg_right (h_ker_bd hx hy (Ne.symm hyx)) (hg_nn y hy)
              _ = C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
                    ‖x - y‖ ^ ((N : ℝ) - β')) := by ring
          · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, h_ae_ne x hx] with y hy hyx
            calc boundaryGreenKernel N Ω x y * g y
                ≤ (C_ker * (Metric.boundaryDist Ω y ^ (1 - β') /
                    ‖x - y‖ ^ ((N : ℝ) - β'))) * g y :=
                  mul_le_mul_of_nonneg_right (h_ker_bd hx hy (Ne.symm hyx)) (hg_nn y hy)
              _ = C_ker * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
                    ‖x - y‖ ^ ((N : ℝ) - β')) := by ring
      _ = C_ker * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
            ‖x - y‖ ^ ((N : ℝ) - β') := integral_const_mul _ _
  have h_dom_grad : IntegrableOn
      (fun y ↦ C_grad * (g y * Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')))
      Ω volume := by
    have hdiv := h_dom_ker.const_mul (C_grad / C_ker)
    refine IntegrableOn.congr_fun hdiv (fun y _ ↦ ?_) hΩ.isOpen.measurableSet
    field_simp [hC_ker_pos.ne']
  have hgrad_G : ‖∇ (dirichletGreenOp N Ω g) x‖ ≤
      C_grad * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
        ‖x - y‖ ^ ((N : ℝ) - β') := by
    rw [gradient, hfderiv_G.fderiv, LinearIsometryEquiv.norm_map]
    calc ‖∫ y in Ω, (g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x‖
        ≤ ∫ y in Ω, ‖(g y) • fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ω, C_grad * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
            ‖x - y‖ ^ ((N : ℝ) - β')) := by
          refine integral_mono_ae h_deriv_int.norm h_dom_grad ?_
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, h_ae_ne x hx] with
            y hyΩ hyx
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nn y hyΩ)]
          calc g y * ‖fderiv ℝ (fun w ↦ boundaryGreenKernel N Ω w y) x‖
              ≤ g y * (C_grad * Metric.boundaryDist Ω y ^ (1 - β') /
                  ‖x - y‖ ^ ((N : ℝ) - β')) :=
                mul_le_mul_of_nonneg_left
                  ((h_ker_grad hx hyΩ (Ne.symm hyx)).2.2 hβ'0 hβ'1) (hg_nn y hyΩ)
            _ = C_grad * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
                  ‖x - y‖ ^ ((N : ℝ) - β')) := by ring
      _ = C_grad * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
            ‖x - y‖ ^ ((N : ℝ) - β') := integral_const_mul _ _
  rw [hgrad_u_eq]
  calc |u x| + ‖∇ (dirichletGreenOp N Ω g) x‖
      ≤ C_ker * (∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x - y‖ ^ ((N : ℝ) - β')) +
        C_grad * (∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x - y‖ ^ ((N : ℝ) - β')) := add_le_add hu_le hgrad_G
    _ = (C_ker + C_grad) * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x - y‖ ^ ((N : ℝ) - β') := by ring

private lemma integrableOn_weightedKernelΦ_rpow {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {β' p α_sup : ℝ} (hβ'1 : β' < 1) (hp_pos : 0 < p)
    (hα_eq : α_sup = (β' - (N : ℝ)) * p) (hα_gt : -(N : ℝ) < α_sup)
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_cont : ContinuousOn g Ω) (hg_nn : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_int : IntegrableOn (fun y ↦ g y * Metric.boundaryDist Ω y ^ (1 - β')) Ω volume)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    IntegrableOn (fun y ↦ (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
      (weightedKernelΦ N β' x y) ^ p) Ω volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_reg hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΦx_meas : Measurable (weightedKernelΦ N β' x) :=
    (measurable_weightedKernelΦ N β').of_uncurry_left
  have h_meas_p : AEStronglyMeasurable
      (fun y ↦ (g y * Metric.boundaryDist Ω y ^ (1 - β')) * (weightedKernelΦ N β' x y) ^ p)
      (volume.restrict Ω) :=
    ((hg_cont.aestronglyMeasurable hΩ.isOpen.measurableSet).mul
      ((Metric.continuous_boundaryDist Ω).measurable.pow_const _).aestronglyMeasurable).mul
      (hΦx_meas.pow_const p).aestronglyMeasurable
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hcb_sub : Metric.closedBall x r ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith [min_le_left (r₀ / 2) (1 / 2)])).trans hball₀
  obtain ⟨M_g₀, hM_g₀⟩ :=
    (isCompact_closedBall x r).exists_bound_of_continuousOn (hg_cont.mono hcb_sub)
  let M_g : ℝ := max M_g₀ 0 + 1
  have hMg_pos : 0 < M_g := by positivity
  let B_far := Ω \ Metric.ball x r
  let B_near := Metric.ball x r
  have h_far : IntegrableOn
      (fun y ↦ (g y * Metric.boundaryDist Ω y ^ (1 - β')) * (weightedKernelΦ N β' x y) ^ p)
      B_far volume := by
    refine (IntegrableOn.mono_set (hg_int.const_mul (r ^ α_sup)) sdiff_subset).mono'
      (h_meas_p.mono_set sdiff_subset) ?_
    filter_upwards [ae_restrict_mem (hΩ.isOpen.measurableSet.diff measurableSet_ball)] with y hy
    have hy_ge : r ≤ ‖x - y‖ := by
      have hnot := mem_ball.not.mp hy.2
      rw [not_lt, dist_comm, dist_eq_norm] at hnot; exact hnot
    have hyx : y ≠ x := fun h ↦ by subst h; simp at hy_ge; linarith
    have hΦp_le : (weightedKernelΦ N β' x y) ^ p ≤ r ^ α_sup := by
      dsimp [weightedKernelΦ]; simp only [hyx, ↓reduceIte]
      rw [← Real.rpow_mul (norm_nonneg _), ← hα_eq]
      exact Real.rpow_le_rpow_of_nonpos hr hy_ge (by
        have hβN : β' - (N : ℝ) ≤ 0 := by linarith
        rw [hα_eq]; exact mul_nonpos_of_nonpos_of_nonneg hβN hp_pos.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (hg_nn y hy.1) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
      (Real.rpow_nonneg (weightedKernelΦ_nonneg N β' x y) _)), mul_comm]
    exact mul_le_mul_of_nonneg_right hΦp_le
      (mul_nonneg (hg_nn y hy.1) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
  have h_near : IntegrableOn
      (fun y ↦ (g y * Metric.boundaryDist Ω y ^ (1 - β')) * (weightedKernelΦ N β' x y) ^ p)
      B_near volume := by
    let D_dom : ℝ := Metric.diam Ω + 1
    have hD_pos : 0 < D_dom := by dsimp [D_dom]; linarith [Metric.diam_nonneg (s := Ω)]
    have h_ball : IntegrableOn
        (fun y ↦ (M_g * D_dom ^ (1 - β')) * ‖x - y‖ ^ α_sup) B_near volume := by
      have hcomp : IntegrableOn (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ α_sup)
          ((fun y ↦ x - y) '' B_near) volume :=
        (integrableOn_ball_norm_rpow_of_gt_neg_dim hN hα_gt hr).mono_set
          (by
            rintro _ ⟨y, hy, rfl⟩
            rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]; exact mem_ball.mp hy)
      have hpre := ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
        (Homeomorph.subLeft x).measurableEmbedding).mpr hcomp
      exact (hpre.mono_set (Set.subset_preimage_image _ _)).const_mul _
    refine h_ball.mono' (h_meas_p.mono_set (ball_subset_closedBall.trans hcb_sub)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ hy] with y hy _
    have hyΩ : y ∈ Ω := hcb_sub (ball_subset_closedBall hy)
    have hgy_le : g y ≤ M_g := by
      have h := hM_g₀ y (ball_subset_closedBall hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y hyΩ)] at h
      dsimp [M_g]; linarith [le_max_left M_g₀ 0]
    have hdy_le : Metric.boundaryDist Ω y ≤ D_dom :=
      (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hyΩ).trans
        (by dsimp [D_dom]; linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (hg_nn y hyΩ) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
      (Real.rpow_nonneg (weightedKernelΦ_nonneg N β' x y) _))]
    have hΦp_le : (weightedKernelΦ N β' x y) ^ p ≤ ‖x - y‖ ^ α_sup := by
      dsimp [weightedKernelΦ]; split_ifs with hyx
      · subst hyx
        have hα_ne : α_sup ≠ 0 := by rw [hα_eq]; exact mul_ne_zero (by linarith) hp_pos.ne'
        rw [Real.zero_rpow hp_pos.ne', sub_self, norm_zero, Real.zero_rpow hα_ne]
      · rw [← Real.rpow_mul (norm_nonneg _), ← hα_eq]
    exact mul_le_mul (mul_le_mul hgy_le
      (Real.rpow_le_rpow (Metric.boundaryDist_nonneg Ω y) hdy_le (by linarith))
      (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _) hMg_pos.le)
      hΦp_le (Real.rpow_nonneg (weightedKernelΦ_nonneg N β' x y) _) (by positivity)
  exact (h_far.union h_near).mono_set fun y hy ↦ by
    by_cases hyB : y ∈ B_near
    · exact Or.inr hyB
    · exact Or.inl ⟨hy, hyB⟩

private lemma weighted_inner_lp_jensen {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {β' p α_sup C_pt I_g : ℝ} (hβ'1 : β' < 1)
    (hp_gt1 : 1 < p) (hα_eq : α_sup = (β' - (N : ℝ)) * p) (hα_gt : -(N : ℝ) < α_sup)
    (hC_pt_pos : 0 < C_pt) (hIg_pos : 0 < I_g)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_cont : ContinuousOn g Ω) (hg_nn : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_int : IntegrableOn (fun y ↦ g y * Metric.boundaryDist Ω y ^ (1 - β')) Ω volume)
    (hIg_eq : I_g = ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β'))
    (h_pt : ∀ x ∈ Ω, |u x| + ‖∇ u x‖ ≤
      C_pt * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
        ‖x - y‖ ^ ((N : ℝ) - β')) :
    ∀ x ∈ Ω, (|u x| + ‖∇ u x‖) ^ p ≤
      (C_pt * I_g) ^ p * I_g⁻¹ *
        ∫ y in Ω, (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
          (weightedKernelΦ N β' x y) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
  have hp_ge1 : 1 ≤ p := hp_gt1.le
  let w_fun : EuclideanSpace ℝ (Fin N) → ℝ :=
    Ω.indicator fun y ↦ I_g⁻¹ * (g y * Metric.boundaryDist Ω y ^ (1 - β'))
  have hw_nn : ∀ y, 0 ≤ w_fun y := fun y ↦ by
    dsimp [w_fun]
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
      exact mul_nonneg (inv_nonneg.mpr hIg_pos.le)
        (mul_nonneg (hg_nn y hy) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
    · rw [Set.indicator_of_notMem hy]
  have hw_int : Integrable w_fun volume := by
    rw [integrable_indicator_iff hΩ.isOpen.measurableSet]
    exact hg_int.const_mul I_g⁻¹
  have hw_tot : ∫ y, w_fun y = 1 := by
    dsimp [w_fun]
    rw [integral_indicator hΩ.isOpen.measurableSet, integral_const_mul, ← hIg_eq,
      inv_mul_cancel₀ hIg_pos.ne']
  let w_nnreal : EuclideanSpace ℝ (Fin N) → ℝ≥0 := fun y ↦ (w_fun y).toNNReal
  have hw_nnreal_aemeas : AEMeasurable w_nnreal volume := hw_int.aemeasurable.real_toNNReal
  have hw_nnreal_coe : ∀ y, (w_nnreal y : ℝ) = w_fun y := fun y ↦
    Real.coe_toNNReal _ (hw_nn y)
  let ν : Measure (EuclideanSpace ℝ (Fin N)) := volume.withDensity fun y ↦ (w_nnreal y : ℝ≥0∞)
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    have hcoe : (fun y ↦ (w_nnreal y : ℝ≥0∞)) = fun y ↦ ENNReal.ofReal (w_fun y) := rfl
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hcoe,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nn), hw_tot,
      ENNReal.ofReal_one]
  intro x hx
  have hΦx_meas : Measurable (weightedKernelΦ N β' x) :=
    (measurable_weightedKernelΦ N β').of_uncurry_left
  have hΦx_pow_int_Ω := integrableOn_weightedKernelΦ_rpow hΩ hβ'1 hp_pos hα_eq hα_gt
    hg_cont hg_nn hg_int hx
  have hΦx_pow_int_ν : Integrable (fun y ↦ (weightedKernelΦ N β' x y) ^ p) ν := by
    rw [integrable_withDensity_iff_integrable_coe_smul₀ hw_nnreal_aemeas]
    have heq : (fun y ↦ (w_nnreal y : ℝ) • (weightedKernelΦ N β' x y) ^ p) =
        Ω.indicator fun y ↦
          I_g⁻¹ * ((g y * Metric.boundaryDist Ω y ^ (1 - β')) *
            (weightedKernelΦ N β' x y) ^ p) := by
      ext y
      rw [smul_eq_mul, hw_nnreal_coe]
      dsimp [w_fun]
      by_cases hy : y ∈ Ω
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
    rw [heq, integrable_indicator_iff hΩ.isOpen.measurableSet]
    exact hΦx_pow_int_Ω.const_mul I_g⁻¹
  have hΦx_int_ν : Integrable (weightedKernelΦ N β' x) ν := by
    have hint1 : Integrable (fun y ↦ ‖weightedKernelΦ N β' x y‖ ^ (1 : ℝ)) ν :=
      MeasureTheory.integrable_norm_rpow_of_le hΦx_meas.aestronglyMeasurable
        zero_le_one hp_pos.le hp_ge1 (hΦx_pow_int_ν.congr (ae_of_all _ fun y ↦ by
          dsimp only; rw [Real.norm_of_nonneg (weightedKernelΦ_nonneg N β' x y)]))
    exact hint1.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.rpow_one, Real.norm_of_nonneg (weightedKernelΦ_nonneg N β' x y)])
  have hNβ' : (N : ℝ) - β' ≠ 0 := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h_int_eq_ν : ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
      ‖x - y‖ ^ ((N : ℝ) - β') = I_g * ∫ y, weightedKernelΦ N β' x y ∂ν := by
    dsimp [ν]
    rw [integral_withDensity_eq_integral_smul₀ hw_nnreal_aemeas]
    have heq : (fun y ↦ w_nnreal y • weightedKernelΦ N β' x y) =
        Ω.indicator fun y ↦ I_g⁻¹ * (g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x - y‖ ^ ((N : ℝ) - β')) := by
      ext y
      rw [NNReal.smul_def, smul_eq_mul, hw_nnreal_coe]
      dsimp [w_fun, weightedKernelΦ]
      by_cases hy : y ∈ Ω
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        split_ifs with hyx
        · subst hyx; simp [hNβ']
        · rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg (x - y)), neg_sub]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
    rw [heq, integral_indicator hΩ.isOpen.measurableSet, integral_const_mul,
      ← mul_assoc, mul_inv_cancel₀ hIg_pos.ne', one_mul]
  have h_jen : (∫ y, weightedKernelΦ N β' x y ∂ν) ^ p ≤
      ∫ y, (weightedKernelΦ N β' x y) ^ p ∂ν :=
    (convexOn_rpow hp_ge1).map_integral_le (Real.continuous_rpow_const hp_pos.le).continuousOn
      isClosed_Ici (ae_of_all _ (weightedKernelΦ_nonneg N β' x)) hΦx_int_ν hΦx_pow_int_ν
  have h_pow_int_eq : ∫ y, (weightedKernelΦ N β' x y) ^ p ∂ν =
      I_g⁻¹ * ∫ y in Ω, (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
        (weightedKernelΦ N β' x y) ^ p := by
    dsimp [ν]
    rw [integral_withDensity_eq_integral_smul₀ hw_nnreal_aemeas]
    have heq : (fun y ↦ w_nnreal y • (weightedKernelΦ N β' x y) ^ p) =
        Ω.indicator fun y ↦
          I_g⁻¹ * ((g y * Metric.boundaryDist Ω y ^ (1 - β')) *
            (weightedKernelΦ N β' x y) ^ p) := by
      ext y
      rw [NNReal.smul_def, smul_eq_mul, hw_nnreal_coe]
      dsimp [w_fun]
      by_cases hy : y ∈ Ω
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
    rw [heq, integral_indicator hΩ.isOpen.measurableSet, integral_const_mul]
  calc (|u x| + ‖∇ u x‖) ^ p
      ≤ (C_pt * (I_g * ∫ y, weightedKernelΦ N β' x y ∂ν)) ^ p := by
        have h1 := h_pt x hx
        rw [h_int_eq_ν] at h1
        exact Real.rpow_le_rpow (by positivity) h1 hp_pos.le
    _ = (C_pt * I_g) ^ p * (∫ y, weightedKernelΦ N β' x y ∂ν) ^ p := by
        rw [← mul_assoc, Real.mul_rpow (by positivity)
          (integral_nonneg (weightedKernelΦ_nonneg N β' x))]
    _ ≤ (C_pt * I_g) ^ p * ∫ y, (weightedKernelΦ N β' x y) ^ p ∂ν :=
        mul_le_mul_of_nonneg_left h_jen (by positivity)
    _ = (C_pt * I_g) ^ p * I_g⁻¹ *
          ∫ y in Ω, (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
            (weightedKernelΦ N β' x y) ^ p := by
        rw [h_pow_int_eq]; ring

private lemma weighted_lp_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {β' p α_sup B_rad I_sup C_pt I_g : ℝ} (hβ'1 : β' < 1)
    (hp_gt1 : 1 < p) (hα_eq : α_sup = (β' - (N : ℝ)) * p) (hα_gt : -(N : ℝ) < α_sup)
    (hBrad_pos : 0 < B_rad) (hBrad_eq : B_rad = 2 * (Metric.diam Ω + 1))
    (hIsup_eq : I_sup = TauCeti.roundSphereVolume (N - 1) *
      (B_rad ^ (α_sup + (N : ℝ)) / (α_sup + (N : ℝ))))
    (hC_pt_pos : 0 < C_pt) (hIg_pos : 0 < I_g)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_cont : ContinuousOn g Ω) (hg_nn : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_int : IntegrableOn (fun y ↦ g y * Metric.boundaryDist Ω y ^ (1 - β')) Ω volume)
    (hIg_eq : I_g = ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β'))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_cont : ContinuousOn u (closure Ω))
    (h_pt : ∀ x ∈ Ω, |u x| + ‖∇ u x‖ ≤
      C_pt * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
        ‖x - y‖ ^ ((N : ℝ) - β')) :
    IntegrableOn (fun x ↦ (|u x| + ‖∇ u x‖) ^ p) Ω volume ∧
      ∫ x in Ω, (|u x| + ‖∇ u x‖) ^ p ≤ (C_pt * I_g) ^ p * I_sup := by
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
  have hIsup_pos : 0 < I_sup := by
    rw [hIsup_eq]
    have := TauCeti.roundSphereVolume_pos (N - 1)
    have : 0 < α_sup + (N : ℝ) := by linarith
    positivity
  have h_inner_bd := weighted_inner_lp_jensen hΩ hβ'1 hp_gt1 hα_eq hα_gt hC_pt_pos hIg_pos
    hg_cont hg_nn hg_int hIg_eq h_pt
  have h_lhs_meas : AEStronglyMeasurable (fun x ↦ (|u x| + ‖∇ u x‖) ^ p)
      (volume.restrict Ω) := by
    have hgrad_cont : ContinuousOn (∇ u) Ω := by
      change ContinuousOn
        (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
          (fderiv ℝ u x)) Ω
      exact (LinearIsometryEquiv.continuous _).comp_continuousOn
        (hu_cd.continuousOn_fderiv_of_isOpen hΩ.isOpen (by norm_num))
    exact (((hu_cont.mono subset_closure).abs.add hgrad_cont.norm).aestronglyMeasurable
      hΩ.isOpen.measurableSet).aemeasurable.pow_const p |>.aestronglyMeasurable
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict Ω
  let μG : Measure (EuclideanSpace ℝ (Fin N)) :=
    μΩ.withDensity fun y ↦ ENNReal.ofReal (g y * Metric.boundaryDist Ω y ^ (1 - β'))
  have hgρ_aemeas : AEMeasurable
      (fun y ↦ ENNReal.ofReal (g y * Metric.boundaryDist Ω y ^ (1 - β'))) μΩ :=
    (((hg_cont.aestronglyMeasurable hΩ.isOpen.measurableSet).mul
      ((Metric.continuous_boundaryDist Ω).measurable.pow_const
        _).aestronglyMeasurable).aemeasurable).ennreal_ofReal
  have h_tonelli : (∫⁻ x in Ω, ENNReal.ofReal
      (∫ y in Ω, (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
        (weightedKernelΦ N β' x y) ^ p)) ≤ ENNReal.ofReal (I_g * I_sup) := by
    have h_inner_lint : ∀ x ∈ Ω,
        ENNReal.ofReal (∫ y in Ω, (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
          (weightedKernelΦ N β' x y) ^ p) =
        ∫⁻ y, ENNReal.ofReal ((weightedKernelΦ N β' x y) ^ p) ∂μG := by
      intro x hx
      have h_m : Measurable (fun y ↦ ENNReal.ofReal ((weightedKernelΦ N β' x y) ^ p)) :=
        ((measurable_weightedKernelΦ N β').of_uncurry_left.pow_const p).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul₀ hgρ_aemeas h_m.aemeasurable]
      have h_ae : (fun y ↦ ((fun z ↦ ENNReal.ofReal (g z * Metric.boundaryDist Ω z ^ (1 - β'))) *
          fun z ↦ ENNReal.ofReal ((weightedKernelΦ N β' x z) ^ p)) y) =ᵐ[μΩ]
          fun y ↦ ENNReal.ofReal ((g y * Metric.boundaryDist Ω y ^ (1 - β')) *
            (weightedKernelΦ N β' x y) ^ p) := by
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg (hg_nn y hy)
          (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))]
      rw [lintegral_congr_ae h_ae]
      have h_int_Ω := integrableOn_weightedKernelΦ_rpow hΩ hβ'1 hp_pos hα_eq hα_gt
        hg_cont hg_nn hg_int hx
      exact ofReal_integral_eq_lintegral_ofReal h_int_Ω (by
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
        exact mul_nonneg (mul_nonneg (hg_nn y hy)
          (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
          (Real.rpow_nonneg (weightedKernelΦ_nonneg N β' x y) _))
    have h_meas2 : Measurable
        (Function.uncurry fun x y ↦ ENNReal.ofReal ((weightedKernelΦ N β' x y) ^ p)) :=
      ((measurable_weightedKernelΦ N β').pow_const p).ennreal_ofReal
    have : SFinite μΩ := inferInstance
    have : SFinite μG := by dsimp [μG]; infer_instance
    have h_inner_y : ∀ y ∈ Ω,
        ∫⁻ x in Ω, ENNReal.ofReal ((weightedKernelΦ N β' x y) ^ p) ≤ ENNReal.ofReal I_sup := by
      intro y hy
      have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_reg hN
      have h_ae_ne_y : ∀ᵐ x ∂volume.restrict Ω, x ≠ y := by
        rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
        exact (ae_iff.mpr (by simp)).mono fun _ hx _ ↦ hx
      have h_int_y : IntegrableOn (fun x ↦ (weightedKernelΦ N β' x y) ^ p) Ω volume := by
        have hcomp : IntegrableOn (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ α_sup)
            ((fun x ↦ x + (-y)) '' Ω) volume :=
          (integrableOn_ball_norm_rpow_of_gt_neg_dim hN hα_gt hBrad_pos).mono_set
            (by
              rintro _ ⟨x, hx, rfl⟩
              dsimp only
              rw [mem_ball_zero_iff, ← sub_eq_add_neg, ← dist_eq_norm]
              have hd : dist x y ≤ Metric.diam Ω :=
                Metric.dist_le_diam_of_mem hΩ.isBounded hx hy
              rw [hBrad_eq]; linarith)
        have hpre :=
          ((MeasureTheory.measurePreserving_add_right volume (-y)).integrableOn_comp_preimage
            (Homeomorph.addRight (-y)).measurableEmbedding).mpr hcomp
        refine (hpre.mono_set (Set.subset_preimage_image _ _)).congr (by
          filter_upwards [h_ae_ne_y] with x hxy
          dsimp only [Function.comp_def]
          rw [weightedKernelΦ]
          split_ifs with h_eq
          · exact absurd h_eq.symm hxy
          · rw [← Real.rpow_mul (norm_nonneg _), ← hα_eq, ← sub_eq_add_neg])
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_y
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (weightedKernelΦ_nonneg N β' x y) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_ae_eq :
          (fun x ↦ (weightedKernelΦ N β' x y) ^ p) =ᵐ[volume.restrict Ω]
            fun x ↦ ‖x - y‖ ^ α_sup := by
        filter_upwards [h_ae_ne_y] with x hxy
        rw [weightedKernelΦ]
        split_ifs with h_eq
        · exact absurd h_eq.symm hxy
        · rw [← Real.rpow_mul (norm_nonneg _), ← hα_eq]
      rw [integral_congr_ae h_ae_eq]
      have h_img_sub : (fun x ↦ x + (-y)) '' Ω ⊆ Metric.ball 0 B_rad := by
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [mem_ball_zero_iff, ← sub_eq_add_neg, ← dist_eq_norm]
        have hd : dist x y ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hΩ.isBounded hx hy
        rw [hBrad_eq]; linarith
      calc ∫ x in Ω, ‖x - y‖ ^ α_sup
          = ∫ x in Ω, ‖x + (-y)‖ ^ α_sup := by
            refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
            rw [← sub_eq_add_neg]
        _ ≤ ∫ x in (fun x ↦ x + (-y)) ⁻¹' Metric.ball 0 B_rad, ‖x + (-y)‖ ^ α_sup :=
            setIntegral_mono_set
              (((measurePreserving_add_right volume (-y)).integrableOn_comp_preimage
                (Homeomorph.addRight (-y)).measurableEmbedding).mpr
                (integrableOn_ball_norm_rpow_of_gt_neg_dim hN hα_gt hBrad_pos))
              (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Filter.Eventually.of_forall (Set.image_subset_iff.mp h_img_sub))
        _ = ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) B_rad, ‖v‖ ^ α_sup :=
            (MeasureTheory.measurePreserving_add_right volume (-y)).setIntegral_preimage_emb
              (Homeomorph.addRight (-y)).measurableEmbedding
              (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ α_sup) (Metric.ball 0 B_rad)
        _ = I_sup := by
            rw [hIsup_eq]; exact setIntegral_ball_norm_rpow_of_gt_neg_dim hN hα_gt hBrad_pos
    have hΦ_inner_meas :
        Measurable (fun y ↦ ∫⁻ x in Ω, ENNReal.ofReal ((weightedKernelΦ N β' x y) ^ p)) :=
      h_meas2.lintegral_prod_left'
    calc ∫⁻ x in Ω, ENNReal.ofReal
            (∫ y in Ω, (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
              (weightedKernelΦ N β' x y) ^ p)
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((weightedKernelΦ N β' x y) ^ p) ∂μG ∂μΩ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
          exact (h_inner_lint x hx).le
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((weightedKernelΦ N β' x y) ^ p) ∂μΩ ∂μG :=
          lintegral_lintegral_swap h_meas2.aemeasurable
      _ = ∫⁻ y in Ω, ENNReal.ofReal (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
            ∫⁻ x in Ω, ENNReal.ofReal ((weightedKernelΦ N β' x y) ^ p) := by
          rw [lintegral_withDensity_eq_lintegral_mul₀ hgρ_aemeas hΦ_inner_meas.aemeasurable]
          rfl
      _ ≤ ∫⁻ y in Ω, ENNReal.ofReal (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
            ENNReal.ofReal I_sup := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
          exact mul_le_mul_of_nonneg_left (h_inner_y y hy) zero_le
      _ = (∫⁻ y in Ω, ENNReal.ofReal (g y * Metric.boundaryDist Ω y ^ (1 - β'))) *
            ENNReal.ofReal I_sup := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal I_g * ENNReal.ofReal I_sup := by
          rw [hIg_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int (by
            filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
            exact mul_nonneg (hg_nn y hy)
              (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))]
      _ = ENNReal.ofReal (I_g * I_sup) := (ENNReal.ofReal_mul hIg_pos.le).symm
  have h_lint_lhs : (∫⁻ x in Ω, ENNReal.ofReal ((|u x| + ‖∇ u x‖) ^ p)) ≤
      ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := by
    have h_scale : (∫⁻ x in Ω, ENNReal.ofReal ((|u x| + ‖∇ u x‖) ^ p)) ≤
        ENNReal.ofReal ((C_pt * I_g) ^ p * I_g⁻¹) *
          ∫⁻ x in Ω, ENNReal.ofReal
            (∫ y in Ω, (g y * Metric.boundaryDist Ω y ^ (1 - β')) *
              (weightedKernelΦ N β' x y) ^ p) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (h_inner_bd x hx)
    calc (∫⁻ x in Ω, ENNReal.ofReal ((|u x| + ‖∇ u x‖) ^ p))
        ≤ ENNReal.ofReal ((C_pt * I_g) ^ p * I_g⁻¹) * ENNReal.ofReal (I_g * I_sup) :=
          h_scale.trans (mul_le_mul_of_nonneg_left h_tonelli zero_le)
      _ = ENNReal.ofReal (((C_pt * I_g) ^ p * I_g⁻¹) * (I_g * I_sup)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := by
          congr 1; field_simp [hIg_pos.ne']
  have h_int_lhs : IntegrableOn (fun x ↦ (|u x| + ‖∇ u x‖) ^ p) Ω volume := by
    refine ⟨h_lhs_meas, ?_⟩
    calc ∫⁻ x in Ω, ‖(|u x| + ‖∇ u x‖) ^ p‖ₑ
        = ∫⁻ x in Ω, ENNReal.ofReal ((|u x| + ‖∇ u x‖) ^ p) := by
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      _ ≤ ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := h_lint_lhs
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨h_int_lhs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal h_int_lhs
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
  exact h_lint_lhs

/-- **Weighted $L^1(\Omega; \rho^{1 - \beta'}\,dx) \to W_0^{1, N/(N-\beta)}(\Omega)$ regularity**
(Bidaut-Véron–Vivier): on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), for any `0 < β < β' < 1`,
there exists a constant `C_reg > 0` depending only on `Ω`, `β`, `β'` such that every function
`u ∈ C²(Ω) ∩ C(closure Ω)` vanishing on `frontier Ω` with `-Δ u ≥ 0` in `Ω` and
`(-Δ u) * boundaryDist Ω ^ (1 - β') ∈ L¹(Ω)` belongs to `W_0^{1, N/(N - β)}(Ω)` and satisfies
`‖w‖ ≤ C_reg * ∫ y in Ω, (-Δ u y) * boundaryDist Ω y ^ (1 - β')`. -/
theorem IsC2Domain.exists_w1p0_norm_le_integral_neg_laplacian_mul_rpow {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {β β' : ℝ} (hβ0 : 0 < β) (hββ' : β < β') (hβ'1 : β' < 1) :
    let p_enn : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - β))
    have : Fact (1 ≤ p_enn) :=
      ⟨by
        rw [← ENNReal.ofReal_one]
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact ENNReal.ofReal_le_ofReal ((one_le_div (by linarith)).mpr (by linarith))⟩
    ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (closure Ω) → (∀ z ∈ frontier Ω, u z = 0) →
        (∀ x ∈ Ω, 0 ≤ -Δ u x) →
        IntegrableOn (fun y ↦ (-Δ u y) * Metric.boundaryDist Ω y ^ (1 - β')) Ω volume →
        ∃ w ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isOpen⟩ p_enn,
          (∀ᵐ x ∂volume.restrict Ω, TauCeti.W1p.value w x = u x) ∧
          ‖w‖ ≤ C_reg * ∫ y in Ω, (-Δ u y) * Metric.boundaryDist Ω y ^ (1 - β') := by
  intro p_enn hp_fact
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_reg hN
  have hβ'0 : 0 < β' := hβ0.trans hββ'
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_sub_pos : 0 < (N : ℝ) - β := by linarith
  let p : ℝ := (N : ℝ) / ((N : ℝ) - β)
  have hp_gt1 : 1 < p := (one_lt_div hN_sub_pos).mpr (by linarith)
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
  have hp_ge1 : 1 ≤ p := hp_gt1.le
  obtain ⟨C_ker, hC_ker_pos, h_ker_bd⟩ :=
    IsC2Domain.exists_boundaryGreenKernel_kelvin_rpow_bound hΩ hβ'0 hβ'1
  obtain ⟨C_grad, hC_grad_pos, h_ker_grad⟩ :=
    IsC2Domain.exists_boundaryGreenKernel_gradient_bound hΩ
  let C_pt : ℝ := C_ker + C_grad
  have hC_pt_pos : 0 < C_pt := by positivity
  let B_rad : ℝ := 2 * (Metric.diam Ω + 1)
  have hBrad_pos : 0 < B_rad := by dsimp [B_rad]; linarith [Metric.diam_nonneg (s := Ω)]
  let α_sup : ℝ := (β' - (N : ℝ)) * p
  have hα_gt : -(N : ℝ) < α_sup := by
    have h1 : (α_sup + (N : ℝ)) * ((N : ℝ) - β) = (β' - β) * (N : ℝ) := by
      dsimp [α_sup, p]; field_simp [hN_sub_pos.ne']; ring
    have h2 : 0 < (β' - β) * (N : ℝ) := mul_pos (sub_pos.mpr hββ') (by linarith)
    have h3 : 0 < α_sup + (N : ℝ) := by nlinarith
    linarith
  let I_sup : ℝ := TauCeti.roundSphereVolume (N - 1) *
    (B_rad ^ (α_sup + (N : ℝ)) / (α_sup + (N : ℝ)))
  have hIsup_pos : 0 < I_sup := by
    have := TauCeti.roundSphereVolume_pos (N - 1)
    have : 0 < α_sup + (N : ℝ) := by linarith
    dsimp [I_sup]; positivity
  let C_reg : ℝ := 2 * C_pt * I_sup ^ (1 / p) + 1
  have hCreg_pos : 0 < C_reg := by positivity
  refine ⟨C_reg, hCreg_pos, fun {u} hu_cd hu_cont hu_fr hg_nn hg_int ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ -Δ u y
  have hg_cont : ContinuousOn g Ω := (continuousOn_laplacian_of_contDiffOn hΩ.isOpen hu_cd).neg
  have h_pt_bound : ∀ x ∈ Ω,
      |u x| + ‖∇ u x‖ ≤
        C_pt * ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x - y‖ ^ ((N : ℝ) - β') :=
    weighted_pt_bound_of_c2 hΩ hβ'0 hβ'1 hC_ker_pos hC_grad_pos h_ker_bd h_ker_grad
      hu_cd hu_cont hu_fr hg_nn hg_int
  let I_g : ℝ := ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β')
  have hIg_nn : 0 ≤ I_g := setIntegral_nonneg hΩ.isOpen.measurableSet fun y hy ↦
    mul_nonneg (hg_nn y hy) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _)
  -- Split into `I_g = 0` (`u = 0` on `Ω`) and `0 < I_g` (`weighted_lp_bound`).
  rcases eq_or_lt_of_le hIg_nn with hIg0 | hIg_pos
  · have hg_ae0 : (fun y ↦ g y * Metric.boundaryDist Ω y ^ (1 - β')) =ᵐ[volume.restrict Ω] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (by
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
          exact mul_nonneg (hg_nn y hy) (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _))
        hg_int).mp hIg0.symm
    have hu_eq0 : ∀ x ∈ Ω, u x = 0 := by
      intro x hx
      have h0 := h_pt_bound x hx
      have hint0 : ∫ y in Ω, g y * Metric.boundaryDist Ω y ^ (1 - β') /
          ‖x - y‖ ^ ((N : ℝ) - β') = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hg_ae0] with y hy
        simp only [Pi.zero_apply] at hy ⊢; simp [hy]
      rw [hint0, mul_zero] at h0
      have habs0 : |u x| = 0 := le_antisymm (by linarith [norm_nonneg (∇ u x)]) (abs_nonneg _)
      exact abs_eq_zero.mp habs0
    refine ⟨0, (TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isOpen⟩ p_enn).zero_mem, ?_, ?_⟩
    · have hval0 :
          (TauCeti.W1p.value (0 : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p_enn)) =ᵐ[volume.restrict Ω]
            0 := by
        have hsmul :=
          TauCeti.W1p.value_smul_ae (0 : ℝ) (0 : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p_enn)
        rw [zero_smul] at hsmul
        filter_upwards [hsmul] with x hx
        simpa only [Pi.smul_apply, smul_eq_mul, zero_mul, Pi.zero_apply] using hx
      filter_upwards [hval0, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx0 hxΩ
      rw [hx0, Pi.zero_apply, hu_eq0 x hxΩ]
    · change ‖(0 : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p_enn)‖ ≤ C_reg * I_g
      rw [norm_zero, ← hIg0, mul_zero]
  · obtain ⟨h_int_lhs, h_lp_bound⟩ :=
      weighted_lp_bound hΩ hβ'1 hp_gt1 rfl hα_gt hBrad_pos rfl rfl hC_pt_pos hIg_pos
        hg_cont hg_nn hg_int rfl hu_cd hu_cont h_pt_bound
    -- Extract `MemLp u p` and `MemLp (∇ u) p` and assemble `w ∈ w1p0Submodule`.
    have hp_enn_ne_top : p_enn ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp_enn_ne_zero : p_enn ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have h_u_aesm : AEStronglyMeasurable u (volume.restrict Ω) :=
      (hu_cont.mono subset_closure).aestronglyMeasurable hΩ.isOpen.measurableSet
    have h_u_memLp : MemLp u p_enn (volume.restrict Ω) := by
      rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_enn_ne_zero hp_enn_ne_top
        h_u_aesm]
      change ∫⁻ x in Ω, ‖u x‖ₑ ^ (ENNReal.ofReal p).toReal < ⊤
      rw [ENNReal.toReal_ofReal hp_pos.le]
      calc ∫⁻ x in Ω, ‖u x‖ₑ ^ p
          ≤ ∫⁻ x in Ω, ENNReal.ofReal ((|u x| + ‖∇ u x‖) ^ p) := by
            refine lintegral_mono fun x ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (abs_nonneg _) (by linarith [norm_nonneg (∇ u x)]) hp_pos.le)
        _ ≤ ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := by
            rw [← ofReal_integral_eq_lintegral_ofReal h_int_lhs
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
            exact ENNReal.ofReal_le_ofReal h_lp_bound
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hgrad_cont : ContinuousOn (∇ u) Ω := by
      change ContinuousOn
        (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ u x)) Ω
      exact (LinearIsometryEquiv.continuous _).comp_continuousOn
        (hu_cd.continuousOn_fderiv_of_isOpen hΩ.isOpen (by norm_num))
    have h_grad_memLp : MemLp (∇ u) p_enn (volume.restrict Ω) := by
      rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_enn_ne_zero hp_enn_ne_top
        (hgrad_cont.aestronglyMeasurable hΩ.isOpen.measurableSet)]
      change ∫⁻ x in Ω, ‖∇ u x‖ₑ ^ (ENNReal.ofReal p).toReal < ⊤
      rw [ENNReal.toReal_ofReal hp_pos.le]
      calc ∫⁻ x in Ω, ‖∇ u x‖ₑ ^ p
          ≤ ∫⁻ x in Ω, ENNReal.ofReal ((|u x| + ‖∇ u x‖) ^ p) := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (norm_nonneg _) (by linarith [abs_nonneg (u x)]) hp_pos.le)
        _ ≤ ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := by
            rw [← ofReal_integral_eq_lintegral_ofReal h_int_lhs
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
            exact ENNReal.ofReal_le_ofReal h_lp_bound
        _ < ⊤ := ENNReal.ofReal_lt_top
    obtain ⟨w, hw_val, hw_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume)
        (Omega := ⟨Ω, hΩ.isOpen⟩) (p := p_enn) (u := u)
        (hu_cd.of_le (by norm_num)) h_u_memLp h_grad_memLp
    have hw_zero : w ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isOpen⟩ p_enn :=
      TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure hp_enn_ne_top hΩ.isBounded
        hu_cont hu_fr hw_val
    have hw_val' : (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] u :=
      hw_val
    have hw_grad' :
        (TauCeti.W1p.gradient w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[
          volume.restrict Ω] ∇ u :=
      hw_grad
    have h_norm_val : ‖TauCeti.W1p.value w‖ ≤ C_pt * I_sup ^ (1 / p) * I_g := by
      have h_eq_u : ‖TauCeti.W1p.value w‖ = ‖h_u_memLp.toLp u‖ := by
        rw [MeasureTheory.Lp.norm_eq_lpNorm_of_ae_eq hw_val',
          MeasureTheory.Lp.norm_eq_lpNorm_of_ae_eq h_u_memLp.coeFn_toLp]
      rw [h_eq_u, Lp.norm_toLp u h_u_memLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne_zero hp_enn_ne_top h_u_aesm,
        ENNReal.toReal_ofReal hp_pos.le, one_div, ← ENNReal.toReal_rpow]
      have h_lint_le : ∫⁻ x in Ω, ‖u x‖ₑ ^ p ≤ ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := by
        calc ∫⁻ x in Ω, ‖u x‖ₑ ^ p
            ≤ ∫⁻ x in Ω, ENNReal.ofReal ((|u x| + ‖∇ u x‖) ^ p) := by
              refine lintegral_mono fun x ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (abs_nonneg _) (by linarith [norm_nonneg (∇ u x)]) hp_pos.le)
          _ ≤ ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := by
              rw [← ofReal_integral_eq_lintegral_ofReal h_int_lhs
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
              exact ENNReal.ofReal_le_ofReal h_lp_bound
      calc (∫⁻ x in Ω, ‖u x‖ₑ ^ p).toReal ^ p⁻¹
          ≤ (ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup)).toReal ^ p⁻¹ :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg
              (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint_le) (inv_nonneg.mpr hp_pos.le)
        _ = ((C_pt * I_g) ^ p * I_sup) ^ p⁻¹ := by
            rw [ENNReal.toReal_ofReal (by positivity)]
        _ = ((C_pt * I_g) ^ p) ^ p⁻¹ * I_sup ^ p⁻¹ :=
            Real.mul_rpow (by positivity) hIsup_pos.le
        _ = C_pt * I_sup ^ p⁻¹ * I_g := by
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
            ring
    have h_norm_grad : ‖TauCeti.W1p.gradient w‖ ≤ C_pt * I_sup ^ (1 / p) * I_g := by
      have h_eq_g : ‖TauCeti.W1p.gradient w‖ = ‖h_grad_memLp.toLp (∇ u)‖ := by
        rw [MeasureTheory.Lp.norm_eq_lpNorm_of_ae_eq hw_grad',
          MeasureTheory.Lp.norm_eq_lpNorm_of_ae_eq h_grad_memLp.coeFn_toLp]
      rw [h_eq_g, Lp.norm_toLp (∇ u) h_grad_memLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne_zero hp_enn_ne_top
          (hgrad_cont.aestronglyMeasurable hΩ.isOpen.measurableSet),
        ENNReal.toReal_ofReal hp_pos.le, one_div, ← ENNReal.toReal_rpow]
      have h_lint_le : ∫⁻ x in Ω, ‖∇ u x‖ₑ ^ p ≤ ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := by
        calc ∫⁻ x in Ω, ‖∇ u x‖ₑ ^ p
            ≤ ∫⁻ x in Ω, ENNReal.ofReal ((|u x| + ‖∇ u x‖) ^ p) := by
              refine lintegral_mono fun x ↦ ?_
              rw [← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (norm_nonneg _) (by linarith [abs_nonneg (u x)]) hp_pos.le)
          _ ≤ ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup) := by
              rw [← ofReal_integral_eq_lintegral_ofReal h_int_lhs
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
              exact ENNReal.ofReal_le_ofReal h_lp_bound
      calc (∫⁻ x in Ω, ‖∇ u x‖ₑ ^ p).toReal ^ p⁻¹
          ≤ (ENNReal.ofReal ((C_pt * I_g) ^ p * I_sup)).toReal ^ p⁻¹ :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg
              (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint_le) (inv_nonneg.mpr hp_pos.le)
        _ = ((C_pt * I_g) ^ p * I_sup) ^ p⁻¹ := by
            rw [ENNReal.toReal_ofReal (by positivity)]
        _ = ((C_pt * I_g) ^ p) ^ p⁻¹ * I_sup ^ p⁻¹ :=
            Real.mul_rpow (by positivity) hIsup_pos.le
        _ = C_pt * I_sup ^ p⁻¹ * I_g := by
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
            ring
    refine ⟨w, hw_zero, hw_val, ?_⟩
    calc ‖w‖
        ≤ ‖TauCeti.W1p.value w‖ + ‖TauCeti.W1p.gradient w‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient w
      _ ≤ C_pt * I_sup ^ (1 / p) * I_g + C_pt * I_sup ^ (1 / p) * I_g :=
          add_le_add h_norm_val h_norm_grad
      _ = (2 * C_pt * I_sup ^ (1 / p)) * I_g := by ring
      _ ≤ C_reg * I_g := mul_le_mul_of_nonneg_right (by dsimp [C_reg]; linarith) hIg_nn

end WeightedL1ToW1p0

end TauCeti.PDE
