module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedDomain
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import PaperLib.Analysis.Harmonic.KelvinTransform
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Removable Singularities and Exterior Harmonic Decay in $\mathbb{R}^3$

This module develops harmonic function theory on three-dimensional exterior domains needed for
Helmholtz–Weyl intersection triviality and exterior Stokes uniqueness:

1. **Removable singularity in $\mathbb{R}^3$**: any function harmonic on
   $B(0, \rho) \setminus \{0\}$ satisfying $\|y\| |v(y)| \to 0$ as $y \to 0$ extends harmonically
   across the origin.
2. **Exterior harmonic decay**: any weakly harmonic function $u$ on an exterior open set
   $\Omega \subset \mathbb{R}^3$ whose weak gradient lies in $L^q(\Omega)$ ($1 < q < \infty$) agrees
   a.e. with a classical harmonic function $u_H$ satisfying $|\nabla u_H(x)| = O(|x|^{-2})$ and
   $u_H(x) - c = a_0 |x|^{-1} + O(|x|^{-2})$ as $|x| \to \infty$, for both real and complex scalars.
3. **Exterior $L^2$ integrability of $O(|x|^{-2})$ fields** via dyadic spherical shells.

## Main declarations

* `TauCeti.PDE.harmonicOnNhd_inv_norm_compl_zero`: $x \mapsto \|x\|^{-1}$ is harmonic on
  $\mathbb{R}^3 \setminus \{0\}$.
* `TauCeti.PDE.exists_harmonicOnNhd_extension_of_tendsto_norm_mul_abs_zero`: removable singularity
  for harmonic functions on punctured 3D balls.
* `TauCeti.PDE.weaklyHarmonicOn_of_integral_inner_grad_eq_zero`: weak divergence-free gradient
  implies weak harmonicity.
* `TauCeti.PDE.memLp_two_compl_ball_of_norm_le_zpow_neg_two`: any measurable $O(|x|^{-2})$ field
  outside a ball lies in $L^2$.
* `TauCeti.PDE.exterior_harmonic_decay_real`, `TauCeti.PDE.exterior_harmonic_decay_complex`:
  classical Weyl representative, $O(|x|^{-2})$ gradient decay, and $c + a_0 |x|^{-1} + O(|x|^{-2})$
  asymptotic expansion at infinity.
-/

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

public section

namespace TauCeti.PDE

/-! ### 1. Removable Singularity for Harmonic Functions in $\mathbb{R}^3$ -/

section RemovableSingularity

/-- On $\mathbb{R}^3 \setminus \{0\}$, the Newtonian potential $x \mapsto \|x\|^{-1}$ is
harmonic. -/
theorem harmonicOnNhd_inv_norm_compl_zero :
    HarmonicOnNhd (fun x : Euclid3 ↦ ‖x‖⁻¹) ({0}ᶜ : Set Euclid3) := by
  have hK :
      HarmonicOnNhd (kelvinTransform (fun _ : Euclid3 ↦ (1 : ℝ))) ({0}ᶜ : Set Euclid3) := by
    rw [harmonicOnNhd_kelvinTransform_iff_image Subset.rfl]
    exact harmonicOnNhd_const 1
  intro x hx
  have heq : kelvinTransform (fun _ : Euclid3 ↦ (1 : ℝ)) =ᶠ[𝓝 x]
      fun y : Euclid3 ↦ ‖y‖⁻¹ := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [kelvinTransform_const_of_ne_zero (1 : ℝ) hy, finrank_euclideanSpace_fin]
    norm_num [Real.rpow_neg_one]
  exact (harmonicAt_congr_nhds heq).1 (hK x hx)

/-- **Removable singularity for harmonic functions in $\mathbb{R}^3$**: if $v$ is harmonic on
$B(0, \rho) \setminus \{0\}$ ($\rho > 0$) and $\|y\| |v(y)| \to 0$ as $y \to 0$, $y \neq 0$, then
$v$ extends to a harmonic function on $B(0, \rho / 2)$. -/
theorem exists_harmonicOnNhd_extension_of_tendsto_norm_mul_abs_zero {ρ : ℝ} (hρ : 0 < ρ)
    {v : Euclid3 → ℝ} (hv : HarmonicOnNhd v (ball (0 : Euclid3) ρ \ {0}))
    (hlim : Tendsto (fun y : Euclid3 ↦ ‖y‖ * |v y|) (𝓝[≠] (0 : Euclid3)) (𝓝 0)) :
    ∃ h : Euclid3 → ℝ,
      HarmonicOnNhd h (ball (0 : Euclid3) (ρ / 2)) ∧
      EqOn v h (ball (0 : Euclid3) (ρ / 2) \ {0}) := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hsphere_sub : sphere (0 : Euclid3) (ρ / 2) ⊆ ball (0 : Euclid3) ρ \ {0} := by
    intro y hy
    rw [mem_sphere_zero_iff_norm] at hy
    refine ⟨by rw [mem_ball_zero_iff, hy]; linarith, ?_⟩
    intro h0
    rw [mem_singleton_iff.1 h0, norm_zero] at hy
    linarith
  have hv_sphere : ContinuousOn v (sphere (0 : Euclid3) (ρ / 2)) :=
    hv.continuousOn.mono hsphere_sub
  obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hv_sphere
  refine ⟨h, hh_harm, fun x hx ↦ ?_⟩
  have hx_lt : ‖x‖ < ρ / 2 := by simpa [mem_ball_zero_iff] using hx.1
  have hx_ne : x ≠ 0 := hx.2
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx_ne
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : Euclid3) (ρ / 2)).exists_bound_of_continuousOn hh_cont
  have hM0 : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0 (mem_closedBall_self hρ2.le))
  -- Show `|v x - h x| ≤ ε * (‖x‖⁻¹ - (ρ / 2)⁻¹)` for every `ε > 0`.
  have hbound : ∀ ε : ℝ, 0 < ε → |v x - h x| ≤ ε * (‖x‖⁻¹ - (ρ / 2)⁻¹) := by
    intro ε hε
    have hev : ∀ᶠ y in 𝓝[≠] (0 : Euclid3), ‖y‖ * |v y| < ε / 4 := by
      have hmem : Iio (ε / 4) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
      exact hlim.eventually hmem
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨δ, hδpos, hδ⟩ := hev
    let r : ℝ := min (min (‖x‖ / 2) (ρ / 4)) (min (δ / 2) (ε / (4 * (M + 1))))
    have hr_pos : 0 < r := by
      dsimp only [r]
      exact lt_min (lt_min (half_pos hx_pos) (by positivity))
        (lt_min (half_pos hδpos) (by positivity))
    have hr_lt_x : r < ‖x‖ :=
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hx_pos))
    have hr_le_ρ4 : r ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hr_lt_δ : r < δ :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδpos))
    have hr_le_M : r ≤ ε / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    let K : Set Euclid3 := closedBall (0 : Euclid3) (ρ / 2) \ ball (0 : Euclid3) r
    have hK_closed : IsClosed K := isClosed_closedBall.sdiff isOpen_ball
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : Euclid3) (ρ / 2)).of_isClosed_subset hK_closed sdiff_subset
    have hK_sub_compl : K ⊆ ({0}ᶜ : Set Euclid3) := by
      intro y hy h0
      rw [mem_singleton_iff.1 h0] at hy
      exact hy.2 (mem_ball_self hr_pos)
    have hK_sub_punc : K ⊆ ball (0 : Euclid3) ρ \ {0} := by
      intro y hy
      refine ⟨?_, hK_sub_compl hy⟩
      have hle : ‖y‖ ≤ ρ / 2 := by simpa [mem_closedBall_zero_iff] using hy.1
      rw [mem_ball_zero_iff]
      linarith
    have hint_sub : interior K ⊆ ball (0 : Euclid3) (ρ / 2) \ {0} := by
      intro y hy
      have hyK : y ∈ K := interior_subset hy
      refine ⟨?_, hK_sub_compl hyK⟩
      have hcb : interior K ⊆ interior (closedBall (0 : Euclid3) (ρ / 2)) :=
        interior_mono sdiff_subset
      have hyi := hcb hy
      rwa [interior_closedBall (0 : Euclid3) hρ2.ne'] at hyi
    have hfront_sub : frontier K ⊆ sphere (0 : Euclid3) (ρ / 2) ∪ sphere (0 : Euclid3) r := by
      intro y hy
      rw [hK_closed.frontier_eq] at hy
      have hy_le : ‖y‖ ≤ ρ / 2 := by simpa [mem_closedBall_zero_iff] using hy.1.1
      have hy_ge : r ≤ ‖y‖ := by
        have hnot : ¬‖y‖ < r := by simpa [mem_ball_zero_iff] using hy.1.2
        exact not_lt.1 hnot
      by_cases h1 : ‖y‖ = ρ / 2
      · exact Or.inl (by simpa [mem_sphere_zero_iff_norm] using h1)
      · by_cases h2 : ‖y‖ = r
        · exact Or.inr (by simpa [mem_sphere_zero_iff_norm] using h2)
        · exfalso
          have hopen : IsOpen (ball (0 : Euclid3) (ρ / 2) \ closedBall (0 : Euclid3) r) :=
            isOpen_ball.sdiff isClosed_closedBall
          have hsub : ball (0 : Euclid3) (ρ / 2) \ closedBall (0 : Euclid3) r ⊆ K := fun z hz ↦
            ⟨ball_subset_closedBall hz.1, fun hb ↦ hz.2 (ball_subset_closedBall hb)⟩
          have hymem : y ∈ ball (0 : Euclid3) (ρ / 2) \ closedBall (0 : Euclid3) r :=
            ⟨by rw [mem_ball_zero_iff]; exact lt_of_le_of_ne hy_le h1,
             by rw [mem_closedBall_zero_iff]; exact not_le.2 (lt_of_le_of_ne hy_ge (Ne.symm h2))⟩
          exact hy.2 (interior_maximal hsub hopen hymem)
    let g : Euclid3 → ℝ := fun y ↦ ε * (‖y‖⁻¹ - (ρ / 2)⁻¹)
    have hg_harm : HarmonicOnNhd g ({0}ᶜ : Set Euclid3) := by
      have h1 : HarmonicOnNhd (fun y : Euclid3 ↦ ‖y‖⁻¹ - (ρ / 2)⁻¹)
          ({0}ᶜ : Set Euclid3) :=
        harmonicOnNhd_inv_norm_compl_zero.sub (harmonicOnNhd_const (ρ / 2)⁻¹)
      simpa [g, Pi.smul_def, smul_eq_mul] using h1.const_smul (c := ε)
    have hg_cont : ContinuousOn g K := hg_harm.continuousOn.mono hK_sub_compl
    have hv_cont : ContinuousOn v K := hv.continuousOn.mono hK_sub_punc
    have hh_contK : ContinuousOn h K := hh_cont.mono sdiff_subset
    have hfront_abs : ∀ y ∈ frontier K, |v y - h y| ≤ g y := by
      intro y hy
      rcases hfront_sub hy with houter | hinner
      · have heqv : h y = v y := hh_eq houter
        have hny : ‖y‖ = ρ / 2 := by simpa [mem_sphere_zero_iff_norm] using houter
        simp [g, heqv, hny]
      · have hny : ‖y‖ = r := by simpa [mem_sphere_zero_iff_norm] using hinner
        have hy_ne : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hny]; exact hr_pos.ne')
        have hvy_mul : ‖y‖ * |v y| < ε / 4 := by
          refine hδ y ?_ hy_ne
          rw [mem_ball_zero_iff, hny]
          exact hr_lt_δ
        have hvy : |v y| ≤ (ε / 4) * r⁻¹ := by
          rw [hny] at hvy_mul
          have h1 : |v y| ≤ (ε / 4) / r := (le_div_iff₀' hr_pos).2 hvy_mul.le
          simpa [div_eq_mul_inv] using h1
        have hhy : |h y| ≤ (ε / 4) * r⁻¹ := by
          have h1 : |h y| ≤ M := by
            have hy_cb : y ∈ closedBall (0 : Euclid3) (ρ / 2) := by
              rw [mem_closedBall_zero_iff, hny]; linarith
            simpa [Real.norm_eq_abs] using hM y hy_cb
          have h2 : M * r ≤ ε / 4 := by
            have h3 : (M + 1) * r ≤ ε / 4 := by
              have h4 := mul_le_mul_of_nonneg_left hr_le_M (by positivity : (0 : ℝ) ≤ M + 1)
              calc (M + 1) * r ≤ (M + 1) * (ε / (4 * (M + 1))) := h4
                _ = ε / 4 := by field_simp
            nlinarith
          have h3 : M ≤ (ε / 4) * r⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hr_pos]; exact h2
          exact h1.trans h3
        have hinv_ge : (1 / 2 : ℝ) * r⁻¹ ≤ r⁻¹ - (ρ / 2)⁻¹ := by
          have hle : (ρ / 2)⁻¹ ≤ (1 / 2 : ℝ) * r⁻¹ := by
            rw [show (1 / 2 : ℝ) * r⁻¹ = (2 * r)⁻¹ by field_simp]
            exact inv_anti₀ (by positivity) (by linarith)
          linarith
        calc |v y - h y| ≤ |v y| + |h y| := abs_sub _ _
          _ ≤ (ε / 4) * r⁻¹ + (ε / 4) * r⁻¹ := add_le_add hvy hhy
          _ = ε * ((1 / 2 : ℝ) * r⁻¹) := by ring
          _ ≤ ε * (r⁻¹ - (ρ / 2)⁻¹) := mul_le_mul_of_nonneg_left hinv_ge hε.le
          _ = g y := by simp [g, hny]
    have hxK : x ∈ K := by
      refine ⟨by rw [mem_closedBall_zero_iff]; exact hx_lt.le, ?_⟩
      rw [mem_ball_zero_iff]
      exact not_lt.2 hr_lt_x.le
    have hlap_vh : ∀ y ∈ interior K, Δ (v - h) y = 0 := fun y hy ↦ by
      have hv_at := hv y (hK_sub_punc (interior_subset hy))
      have hh_at := hh_harm y (hint_sub hy).1
      exact (hv_at.sub hh_at).2.self_of_nhds
    have hlap_hv : ∀ y ∈ interior K, Δ (h - v) y = 0 := fun y hy ↦ by
      have hv_at := hv y (hK_sub_punc (interior_subset hy))
      have hh_at := hh_harm y (hint_sub hy).1
      exact (hh_at.sub hv_at).2.self_of_nhds
    have hlap_g : ∀ y ∈ interior K, Δ g y = 0 := fun y hy ↦
      (hg_harm y (hK_sub_compl (interior_subset hy))).2.self_of_nhds
    have hle1 : v x - h x ≤ g x :=
      TauCeti.le_of_laplacian_le_of_le_frontier hK_compact (hv_cont.sub hh_contK) hg_cont
        (fun y hy ↦ (hv y (hK_sub_punc (interior_subset hy))).1.sub
          (hh_harm y (hint_sub hy).1).1)
        (fun y hy ↦ (hg_harm y (hK_sub_compl (interior_subset hy))).1)
        (fun y hy ↦ by rw [hlap_g y hy, hlap_vh y hy])
        (fun y hy ↦ (le_abs_self _).trans (hfront_abs y hy)) hxK
    have hle2 : h x - v x ≤ g x :=
      TauCeti.le_of_laplacian_le_of_le_frontier hK_compact (hh_contK.sub hv_cont) hg_cont
        (fun y hy ↦ (hh_harm y (hint_sub hy).1).1.sub
          (hv y (hK_sub_punc (interior_subset hy))).1)
        (fun y hy ↦ (hg_harm y (hK_sub_compl (interior_subset hy))).1)
        (fun y hy ↦ by rw [hlap_g y hy, hlap_hv y hy])
        (fun y hy ↦ by
          have := (neg_le_abs (v y - h y)).trans (hfront_abs y hy)
          change h y - v y ≤ g y
          linarith) hxK
    exact abs_le.2 ⟨by linarith, hle1⟩
  have hfac_pos : 0 < ‖x‖⁻¹ - (ρ / 2)⁻¹ := sub_pos.2 (inv_strictAnti₀ hx_pos hx_lt)
  by_contra hne
  have hpos : 0 < |v x - h x| := abs_pos.2 (sub_ne_zero.2 hne)
  let ε : ℝ := |v x - h x| / (2 * (‖x‖⁻¹ - (ρ / 2)⁻¹))
  have hε_pos : 0 < ε := by positivity
  have hle := hbound ε hε_pos
  have heq : ε * (‖x‖⁻¹ - (ρ / 2)⁻¹) = |v x - h x| / 2 := by
    dsimp only [ε]
    field_simp [hfac_pos.ne']
    exact div_self (by linarith)
  linarith

end RemovableSingularity

/-! ### 2. Weak Harmonicity Bridge and Exterior $L^2$ Shell Lemma -/

section ExteriorHelpers

/-- If $u$ has weak gradient $g$ on an open set $\Omega \subseteq \mathbb{R}^3$ and
$\int_\Omega \langle g, \nabla \varphi \rangle = 0$ for every test function
$\varphi \in \mathcal{D}(\Omega, \mathbb{R})$, then $u$ is weakly harmonic on $\Omega$. -/
theorem weaklyHarmonicOn_of_integral_inner_grad_eq_zero {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hdiv : ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      ∫ x, ⟪g x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ = 0) :
    WeaklyHarmonicOn volume ⟨Ω, hΩ⟩ u := by
  rw [weaklyHarmonicOn_iff]
  refine ⟨hu.locallyIntegrableOn, fun φ ↦ ?_⟩
  rw [hu.integral_laplacian_smul_eq_neg_integral_inner φ]
  have hcomm : (fun x ↦ ⟪∇ (φ : Euclid3 → ℝ) x, g x⟫_ℝ) =
      fun x ↦ ⟪g x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ :=
    funext fun x ↦ real_inner_comm _ _
  rw [hcomm, hdiv φ, neg_zero]

/-- Any measurable field on $\{x \in \mathbb{R}^3 : 2 R_0 \le \|x\|\}$ ($R_0 > 0$) decaying like
$O(\|x\|^{-2})$ belongs to $L^2((B(0, 2 R_0))^c)$. -/
theorem memLp_two_compl_ball_of_norm_le_zpow_neg_two {F : Type*} [NormedAddCommGroup F]
    {R₀ C : ℝ} (hR₀ : 0 < R₀) (hC : 0 ≤ C) {f : Euclid3 → F}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball (0 : Euclid3) (2 * R₀))ᶜ))
    (hdecay : ∀ x : Euclid3, 2 * R₀ ≤ ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ (-2 : ℤ)) :
    MemLp f 2 (volume.restrict (ball (0 : Euclid3) (2 * R₀))ᶜ) := by
  have h2R₀ : 0 < 2 * R₀ := by positivity
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_meas]
  simp only [ENNReal.toReal_ofNat]
  have hlt :
      ∫⁻ x in (ball (0 : Euclid3) (2 * R₀))ᶜ, ‖f x‖ₑ ^ (2 : ℝ) <
        (∞ : ℝ≥0∞) := by
    let A : ℕ → Set Euclid3 := fun k ↦
      ball (0 : Euclid3) ((2 : ℝ) ^ (k + 1) * (2 * R₀)) \
        ball (0 : Euclid3) ((2 : ℝ) ^ k * (2 * R₀))
    have hcov : (ball (0 : Euclid3) (2 * R₀))ᶜ ⊆ ⋃ k : ℕ, A k := by
      intro x hx
      have hxge : 2 * R₀ ≤ ‖x‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hx
      obtain ⟨k, hk⟩ := exists_nat_gt (‖x‖ / (2 * R₀))
      have hnat_ex : ∃ m : ℕ, ‖x‖ < (2 : ℝ) ^ (m + 1) * (2 * R₀) := by
        refine ⟨k, ?_⟩
        have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
          have := Nat.lt_two_pow_self (n := k)
          have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast this
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
          linarith
        have hlt1 : ‖x‖ / (2 * R₀) < (2 : ℝ) ^ (k + 1) := hk.trans hpow
        exact (div_lt_iff₀ h2R₀).1 hlt1
      have hm_lt : ‖x‖ < (2 : ℝ) ^ (Nat.find hnat_ex + 1) * (2 * R₀) :=
        Nat.find_spec hnat_ex
      have hm_ge : (2 : ℝ) ^ (Nat.find hnat_ex) * (2 * R₀) ≤ ‖x‖ := by
        rcases Nat.eq_zero_or_pos (Nat.find hnat_ex) with hm0 | hmpos
        · rw [hm0]; simpa using hxge
        · have hprev := Nat.find_min hnat_ex (Nat.sub_lt hmpos one_pos)
          have hsub : Nat.find hnat_ex - 1 + 1 = Nat.find hnat_ex := Nat.sub_add_cancel hmpos
          rw [hsub] at hprev
          exact not_lt.1 hprev
      refine mem_iUnion.2 ⟨Nat.find hnat_ex, ?_⟩
      simp only [A, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
      exact ⟨hm_lt, hm_ge⟩
    have hshell : ∀ k : ℕ,
        ∫⁻ x in A k, ‖f x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (C ^ 2 * 8 * volume.real (ball (0 : Euclid3) 1) / (2 * R₀)) *
            ((1 / 2 : ℝ≥0∞) ^ k) := fun k ↦ by
      have hrad_pos : 0 < (2 : ℝ) ^ k * (2 * R₀) := by positivity
      have hbound_k : ∀ x ∈ A k, ‖f x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (C ^ 2 * ((2 : ℝ) ^ k * (2 * R₀)) ^ (-4 : ℤ)) := fun x hx ↦ by
        have hxge_k : (2 : ℝ) ^ k * (2 * R₀) ≤ ‖x‖ := by
          simpa [A, Set.mem_sdiff, mem_ball_zero_iff] using hx.2
        have hxge_0 : 2 * R₀ ≤ ‖x‖ := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        have hfx := hdecay x hxge_0
        have hinv : ‖x‖ ^ (-2 : ℤ) ≤ ((2 : ℝ) ^ k * (2 * R₀)) ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hrad_pos.le hxge_k 2)
        have hfx2 : ‖f x‖ ^ 2 ≤ C ^ 2 * ((2 : ℝ) ^ k * (2 * R₀)) ^ (-4 : ℤ) := by
          have h1 : ‖f x‖ ≤ C * ((2 : ℝ) ^ k * (2 * R₀)) ^ (-2 : ℤ) :=
            hfx.trans (mul_le_mul_of_nonneg_left hinv hC)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          calc ‖f x‖ ^ 2 ≤ (C * ((2 : ℝ) ^ k * (2 * R₀)) ^ (-2 : ℤ)) ^ 2 := hsq
            _ = C ^ 2 * ((2 : ℝ) ^ k * (2 * R₀)) ^ (-4 : ℤ) := by
                rw [mul_pow, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, inv_pow, ← pow_mul]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hfx2
      have hmeas_Ak : volume (A k) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * (2 * R₀)) ^ 3 *
            volume.real (ball (0 : Euclid3) 1)) := by
        refine (measure_mono sdiff_subset).trans ?_
        rw [Measure.addHaar_ball volume (0 : Euclid3) (by positivity), finrank_euclideanSpace_fin,
          Measure.real_def, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      calc ∫⁻ x in A k, ‖f x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (C ^ 2 * ((2 : ℝ) ^ k * (2 * R₀)) ^ (-4 : ℤ)) :=
              setLIntegral_mono' (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
                hbound_k
        _ = ENNReal.ofReal (C ^ 2 * ((2 : ℝ) ^ k * (2 * R₀)) ^ (-4 : ℤ)) * volume (A k) := by
              rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (C ^ 2 * ((2 : ℝ) ^ k * (2 * R₀)) ^ (-4 : ℤ)) *
              ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * (2 * R₀)) ^ 3 *
                volume.real (ball (0 : Euclid3) 1)) := by
              gcongr
        _ = ENNReal.ofReal (C ^ 2 * 8 * volume.real (ball (0 : Euclid3) 1) / (2 * R₀) *
              (1 / 2 : ℝ) ^ k) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [zpow_neg, zpow_ofNat, mul_pow, mul_pow, pow_succ, mul_pow, one_div, inv_pow]
              field_simp [h2k_ne, h2R₀.ne']
              ring
        _ = ENNReal.ofReal (C ^ 2 * 8 * volume.real (ball (0 : Euclid3) 1) / (2 * R₀)) *
              ((1 / 2 : ℝ≥0∞) ^ k) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
                ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2), ENNReal.ofReal_one,
                ENNReal.ofReal_ofNat]
    have hsum_le : ∫⁻ x in (ball (0 : Euclid3) (2 * R₀))ᶜ, ‖f x‖ₑ ^ (2 : ℝ) ≤
        ∑' k : ℕ, ENNReal.ofReal (C ^ 2 * 8 * volume.real (ball (0 : Euclid3) 1) / (2 * R₀)) *
          ((1 / 2 : ℝ≥0∞) ^ k) :=
      (lintegral_mono_set hcov).trans
        ((lintegral_iUnion_le A _).trans (tsum_le_tsum hshell))
    have hgeom : (∑' k : ℕ, ((1 / 2 : ℝ≥0∞) ^ k)) = 2 := by
      rw [ENNReal.tsum_geometric]
      have h1 : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
        have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
          rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
        calc (1 : ℝ≥0∞) - 1 / 2 = ((1 / 2 : ℝ≥0∞) + 1 / 2) - 1 / 2 := by rw [hhalf]
          _ = 1 / 2 := ENNReal.add_sub_cancel_right (by norm_num)
      rw [h1, one_div, inv_inv]
    refine lt_of_le_of_lt hsum_le ?_
    rw [ENNReal.tsum_mul_left, hgeom]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  have hrpow :
      (∫⁻ x in (ball (0 : Euclid3) (2 * R₀))ᶜ, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) <
      (∞ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
  simpa [one_div] using hrpow

end ExteriorHelpers

/-! ### 3. Exterior Harmonic Gradient Decay and Monopole Asymptotics -/

section ExteriorHarmonicDecay

/-- Helper: if $v : \mathbb{R}^3 \to \mathbb{R}$ is $C^1$ on $B(0, \rho)$ and $v(0) = 0$, then
$|v(y)| \le L \|y\|$ on $\overline{B}(0, \rho/2)$. -/
private lemma exists_abs_le_mul_norm_of_contDiffOn {ρ : ℝ} (hρ : 0 < ρ) {v : Euclid3 → ℝ}
    (hv : ContDiffOn ℝ 2 v (ball (0 : Euclid3) ρ)) (hv0 : v 0 = 0) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ y ∈ closedBall (0 : Euclid3) (ρ / 2), |v y| ≤ L * ‖y‖ := by
  have hcb_sub : closedBall (0 : Euclid3) (ρ / 2) ⊆ ball (0 : Euclid3) ρ :=
    closedBall_subset_ball (half_lt_self hρ)
  have hfd_cont : ContinuousOn (fderiv ℝ v) (closedBall (0 : Euclid3) (ρ / 2)) :=
    (hv.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hcb_sub
  obtain ⟨L, hL⟩ :=
    (isCompact_closedBall (0 : Euclid3) (ρ / 2)).exists_bound_of_continuousOn hfd_cont
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self (half_pos hρ).le))
  refine ⟨L, hL0, fun y hy ↦ ?_⟩
  have hmvt :=
    (convex_closedBall (0 : Euclid3) (ρ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hv.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hcb_sub hz))).hasFDerivAt.hasFDerivWithinAt)
      hL (mem_closedBall_self (half_pos hρ).le) hy
  simpa [hv0, Real.norm_eq_abs] using hmvt

/-- Two-segment geometric connector in the exterior $\{z \in \mathbb{R}^3 : R \le \|z\|\}$:
if $u$ is $C^1$ on $\{z : R < \|z\|\}$ with $\|\nabla u(z)\| \le C \|z\|^{-2}$ for $\|z\| \ge 2 R$,
then for $\|x\| \ge 4 R$ and unit vector $e_0 = e_1$,
$|u(x) - u(\|x\| e_0)| \le 16 C \|x\|^{-1}$. -/
private lemma abs_sub_radial_ray_le_of_norm_grad_le {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {u : Euclid3 → ℝ} (hu : ContDiffOn ℝ 2 u {z : Euclid3 | R < ‖z‖})
    (hgrad : ∀ z : Euclid3, 2 * R ≤ ‖z‖ → ‖∇ u z‖ ≤ C * ‖z‖ ^ (-2 : ℤ))
    {x : Euclid3} (hx : 4 * R ≤ ‖x‖) :
    |u x - u (‖x‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))| ≤
      16 * C * ‖x‖⁻¹ := by
  have hx_pos : 0 < ‖x‖ := by linarith
  -- Segment bound: if `‖a‖ = ‖b‖ = ‖x‖` and `0 ≤ ⟪a, b⟫`, then on the segment `[a, b]`,
  -- `‖z‖ ≥ ‖x‖ / 2 ≥ 2 R`, hence `|u a - u b| ≤ 8 * C * ‖x‖⁻¹`.
  have hseg : ∀ a b : Euclid3, ‖a‖ = ‖x‖ → ‖b‖ = ‖x‖ →
      0 ≤ ⟪a, b⟫_ℝ → |u a - u b| ≤ 8 * C * ‖x‖⁻¹ := by
    intro a b ha hb hab
    let γ : ℝ → Euclid3 := fun t ↦ a + t • (b - a)
    have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖x‖ / 2 ≤ ‖γ t‖ := fun t ht ↦ by
      have h1 : γ t = (1 - t) • a + t • b := by dsimp only [γ]; module
      have hsq : (‖x‖ / 2) ^ 2 ≤ ‖γ t‖ ^ 2 := by
        rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1, ha, hb,
          real_inner_smul_left, real_inner_smul_right]
        have hcross : 0 ≤ 2 * ((1 - t) * (t * ⟪a, b⟫_ℝ)) :=
          mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 ht.2) (mul_nonneg ht.1 hab))
        have hquad : (1 / 4 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 := by nlinarith
        nlinarith [sq_nonneg ‖x‖]
      nlinarith [norm_nonneg (γ t)]
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ u (γ s)) (⟪∇ u (γ t), b - a⟫_ℝ) t := fun t ht ↦ by
      have hmem : γ t ∈ {z : Euclid3 | R < ‖z‖} := by
        have := hγ_norm t ht; simp only [mem_ofPred_eq]; linarith
      have hdu : HasFDerivAt u (fderiv ℝ u (γ t)) (γ t) :=
        ((hu.differentiableOn (by norm_num)).differentiableAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hmem)).hasFDerivAt
      have hdγ : HasDerivAt γ (b - a) t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const (b - a)).const_add a
      have hcomp := hdu.comp_hasDerivAt t hdγ
      change HasDerivAt (u ∘ γ) (⟪∇ u (γ t), b - a⟫_ℝ) t
      rwa [inner_gradient_left]
    have hbound_d : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖⟪∇ u (γ t), b - a⟫_ℝ‖ ≤ 8 * C * ‖x‖⁻¹ := fun t ht ↦ by
      have hge : ‖x‖ / 2 ≤ ‖γ t‖ := hγ_norm t ht
      have hge2 : 2 * R ≤ ‖γ t‖ := by linarith
      have hg := hgrad (γ t) hge2
      have hinv : ‖γ t‖ ^ (-2 : ℤ) ≤ (‖x‖ / 2) ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)
      have hba : ‖b - a‖ ≤ 2 * ‖x‖ := by
        calc ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
          _ = 2 * ‖x‖ := by rw [ha, hb]; ring
      calc ‖⟪∇ u (γ t), b - a⟫_ℝ‖
          ≤ ‖∇ u (γ t)‖ * ‖b - a‖ := norm_inner_le_norm _ _
        _ ≤ (C * (‖x‖ / 2) ^ (-2 : ℤ)) * (2 * ‖x‖) :=
            mul_le_mul (hg.trans (mul_le_mul_of_nonneg_left hinv hC)) hba (norm_nonneg _)
              (by positivity)
        _ = 8 * C * ‖x‖⁻¹ := by
            rw [zpow_neg, zpow_ofNat]; field_simp; ring
    have hcont_d : ContinuousOn (fun t ↦ ⟪∇ u (γ t), b - a⟫_ℝ) (Icc 0 1) := by
      have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hgrad_cont : ContinuousOn (∇ u) {z : Euclid3 | R < ‖z‖} :=
        (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp_continuousOn
          (hu.continuousOn_fderiv_of_isOpen (isOpen_lt continuous_const continuous_norm)
            (by norm_num))
      refine ContinuousOn.inner (hgrad_cont.comp hγ_cont.continuousOn fun t ht ↦ ?_)
        continuousOn_const
      have := hγ_norm t ht; simp only [mem_ofPred_eq]; linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ u (γ s)) (f' := fun t ↦ ⟪∇ u (γ t), b - a⟫_ℝ) (a := 0) (b := 1)
      (fun t ht ↦ hderiv t (by simpa [uIcc_of_le zero_le_one] using ht))
      (hcont_d.intervalIntegrable_of_Icc zero_le_one)
    have hγ0 : γ 0 = a := by simp [γ]
    have hγ1 : γ 1 = b := by simp [γ]
    rw [hγ0, hγ1] at hftc
    calc |u a - u b| = ‖u b - u a‖ := by rw [Real.norm_eq_abs, abs_sub_comm]
      _ = ‖∫ t in (0 : ℝ)..1, ⟪∇ u (γ t), b - a⟫_ℝ‖ := by rw [← hftc]
      _ ≤ (8 * C * ‖x‖⁻¹) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
            hbound_d t (by
              rw [uIoc_of_le zero_le_one] at ht
              exact ⟨ht.1.le, ht.2⟩)
      _ = 8 * C * ‖x‖⁻¹ := by norm_num
  let e0 : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : Euclid3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have he1 : ‖e1‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1
  have h01 : ⟪e1, e0⟫_ℝ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2
      (by decide : (1 : Fin 3) ≠ 0)
  by_cases hpos : 0 ≤ ⟪x, ‖x‖ • e0⟫_ℝ
  · have h1 := hseg x (‖x‖ • e0) rfl
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, he0, mul_one]) hpos
    linarith [mul_nonneg hC (inv_nonneg.2 hx_pos.le)]
  · by_cases hpos1 : 0 ≤ ⟪x, ‖x‖ • e1⟫_ℝ
    · have h1 := hseg x (‖x‖ • e1) rfl
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, he1, mul_one]) hpos1
      have h2 := hseg (‖x‖ • e1) (‖x‖ • e0)
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, he1, mul_one])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, he0, mul_one])
        (by rw [inner_smul_left, inner_smul_right, h01]; simp)
      calc |u x - u (‖x‖ • e0)|
          = |(u x - u (‖x‖ • e1)) + (u (‖x‖ • e1) - u (‖x‖ • e0))| := by ring_nf
        _ ≤ |u x - u (‖x‖ • e1)| + |u (‖x‖ • e1) - u (‖x‖ • e0)| :=
            abs_add_le _ _
        _ ≤ 8 * C * ‖x‖⁻¹ + 8 * C * ‖x‖⁻¹ := add_le_add h1 h2
        _ = 16 * C * ‖x‖⁻¹ := by ring
    · have hneg1 : 0 ≤ ⟪x, -(‖x‖ • e1)⟫_ℝ := by
        rw [inner_neg_right]; linarith
      have h1 := hseg x (-(‖x‖ • e1)) rfl
        (by rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, he1, mul_one]) hneg1
      have h2 := hseg (-(‖x‖ • e1)) (‖x‖ • e0)
        (by rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, he1, mul_one])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, he0, mul_one])
        (by rw [inner_neg_left, inner_smul_left, inner_smul_right, h01]; simp)
      calc |u x - u (‖x‖ • e0)|
          = |(u x - u (-(‖x‖ • e1))) + (u (-(‖x‖ • e1)) - u (‖x‖ • e0))| := by
            ring_nf
        _ ≤ |u x - u (-(‖x‖ • e1))| + |u (-(‖x‖ • e1)) - u (‖x‖ • e0)| :=
            abs_add_le _ _
        _ ≤ 8 * C * ‖x‖⁻¹ + 8 * C * ‖x‖⁻¹ := add_le_add h1 h2
        _ = 16 * C * ‖x‖⁻¹ := by ring

/-- **Real exterior harmonic decay**: if $u$ is weakly harmonic on an exterior open set
$\Omega \subset \mathbb{R}^3$ with weak gradient $g \in L^q(\Omega)$ ($1 < q < \infty$), then $u$
agrees a.e. with a classical harmonic function $\tilde u$ whose gradient agrees a.e. with $g$,
satisfying $\|\nabla \tilde u(x)\| \le C \|x\|^{-2}$ and
$|\tilde u(x) - c - a_0 \|x\|^{-1}| \le C \|x\|^{-2}$ for all $\|x\| \ge 2 R_0$. -/
theorem exterior_harmonic_decay_real {Ω : Set Euclid3} (hΩ : IsExteriorOpenSet Ω)
    {q : ℝ} (hq1 : 1 < q) {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω))
    (hharm : WeaklyHarmonicOn volume ⟨Ω, hΩ.isOpen⟩ u) :
    ∃ (uH : Euclid3 → ℝ) (c a₀ R₀ C : ℝ),
      0 < R₀ ∧ 0 < C ∧ (closedBall (0 : Euclid3) R₀)ᶜ ⊆ Ω ∧
      HarmonicOnNhd uH Ω ∧
      uH =ᵐ[volume.restrict Ω] u ∧
      (∇ uH) =ᵐ[volume.restrict Ω] g ∧
      (∀ x : Euclid3, 2 * R₀ ≤ ‖x‖ → ‖∇ uH x‖ ≤ C * ‖x‖ ^ (-2 : ℤ)) ∧
      (∀ x : Euclid3, 2 * R₀ ≤ ‖x‖ →
        |uH x - c - a₀ * ‖x‖⁻¹| ≤ C * ‖x‖ ^ (-2 : ℤ)) := by
  have hq0 : 0 < q := by linarith
  let pq : ℝ≥0∞ := ENNReal.ofReal q
  have : Fact (1 ≤ pq) := ⟨by simpa [pq] using ENNReal.ofReal_le_ofReal hq1.le⟩
  obtain ⟨R₁, hR₁pos, hR₁compl⟩ := hΩ.exists_closedBall_compl_subset
  -- Step 1: Weyl's lemma gives a classical harmonic representative `uH` with `∇ uH = g` a.e.
  obtain ⟨uH, huH_harm, hu_eq⟩ := hharm.exists_harmonicOnNhd_ae_eq
  have huH_eq : uH =ᵐ[volume.restrict Ω] u := hu_eq.symm
  have huH_wfd :
      HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ uH (fun x ↦ innerSL ℝ (∇ uH x)) :=
    hasWeakFDerivOn_gradient_of_contDiffOn (huH_harm.contDiffOn.of_le (by norm_num))
  have hgrad_ae : (∇ uH) =ᵐ[volume.restrict Ω] g := by
    have hfd_ae := (huH_wfd.congr_ae huH_eq).ae_eq hu
    refine hfd_ae.mono fun x hx ↦ ?_
    exact (InnerProductSpace.toDual ℝ Euclid3).injective (by
      ext v; simpa [innerSL_apply_apply] using congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L v) hx)
  have hgrad_mem : MemLp (∇ uH) pq (volume.restrict Ω) := hg.ae_eq hgrad_ae.symm
  -- Step 2: Coordinate partial derivatives `u_j = ∂_j uH` are harmonic and tend to `0` at `∞`.
  let e : Fin 3 → Euclid3 := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have he_norm : ∀ j : Fin 3, ‖e j‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1
  let uj : Fin 3 → Euclid3 → ℝ := fun j x ↦ fderiv ℝ uH x (e j)
  have huj_harm : ∀ j : Fin 3, HarmonicOnNhd (uj j) Ω := fun j ↦ huH_harm.fderiv_apply (e j)
  have huj_eq_inner : ∀ j x, uj j x = ⟪∇ uH x, e j⟫_ℝ := fun j x ↦ by
    dsimp only [uj]; rw [inner_gradient_left]
  have huj_mem : ∀ j : Fin 3, MemLp (uj j) pq (volume.restrict Ω) := fun j ↦
    ((innerSL ℝ (e j)).comp_memLp' hgrad_mem).ae_eq (ae_of_all _ fun x ↦ by
      simp only [Function.comp_apply, innerSL_apply_apply, huj_eq_inner, real_inner_comm])
  have hωpos : 0 < volume.real (ball (0 : Euclid3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Euclid3) one_pos).ne' measure_ball_lt_top.ne
  have huj_decay_q : ∀ j : Fin 3, ∃ M_q : ℝ, 0 ≤ M_q ∧
      ∀ x : Euclid3, 2 * R₁ < ‖x‖ → |uj j x| ≤ M_q * ‖x‖ ^ (-(3 / q)) := by
    intro j
    let Gq : ℝ := lpNorm (uj j) pq (volume.restrict Ω)
    have hGq0 : 0 ≤ Gq := ENNReal.toReal_nonneg
    refine ⟨(volume.real (ball (0 : Euclid3) 1) / 64) ^ (-(1 / q)) * Gq, by positivity,
      fun x hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := by linarith
    let ρx : ℝ := ‖x‖ / 4
    have hρx : 0 < ρx := by positivity
    have hcb_sub : closedBall x ρx ⊆ Ω := by
      refine (fun z hz ↦ hR₁compl ?_)
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      have hd : ‖z - x‖ ≤ ρx := by simpa [mem_closedBall, dist_eq_norm] using hz
      have h1 : ‖x‖ - ‖z‖ ≤ ‖z - x‖ := by
        have := norm_sub_norm_le x z; rw [norm_sub_rev] at this; exact this
      dsimp only [ρx] at hd
      linarith
    have hball_sub : ball x ρx ⊆ Ω := ball_subset_closedBall.trans hcb_sub
    have hcont_uj : ContinuousOn (uj j) (closedBall x ρx) :=
      (huj_harm j).continuousOn.mono hcb_sub
    have hint_uj : IntegrableOn (uj j) (ball x ρx) volume :=
      (hcont_uj.integrableOn_compact (isCompact_closedBall x ρx)).mono_set ball_subset_closedBall
    have hvol_eq : volume.real (ball (0 : Euclid3) ρx) =
        ρx ^ 3 * volume.real (ball (0 : Euclid3) 1) := by
      rw [Measure.real_def, Measure.addHaar_ball volume (0 : Euclid3) hρx.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← Measure.real_def]
    have hvol_x : volume.real (ball x ρx) = volume.real (ball (0 : Euclid3) ρx) :=
      Measure.addHaar_real_ball_center volume x ρx
    have hvol_pos : 0 < volume.real (ball (0 : Euclid3) ρx) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : Euclid3) hρx).ne' measure_ball_lt_top.ne
    have hmean : ‖uj j x‖ ≤
        (volume.real (ball (0 : Euclid3) ρx))⁻¹ * ∫ z in ball x ρx, ‖uj j z‖ := by
      have hm := ((huj_harm j).mono hcb_sub).setIntegral_ball_eq (μ := volume)
      rw [hvol_x] at hm
      calc ‖uj j x‖
          = (volume.real (ball (0 : Euclid3) ρx))⁻¹ * ‖∫ z in ball x ρx, uj j z‖ := by
              rw [hm, norm_smul, Real.norm_of_nonneg hvol_pos.le, ← mul_assoc,
                inv_mul_cancel₀ hvol_pos.ne', one_mul]
        _ ≤ (volume.real (ball (0 : Euclid3) ρx))⁻¹ * ∫ z in ball x ρx, ‖uj j z‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                (inv_nonneg.2 hvol_pos.le)
    have : IsFiniteMeasure (volume.restrict (ball x ρx)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict (ball x ρx)) (f := uj j) (p := 1) (q := pq) Fact.out
      hint_uj.aestronglyMeasurable
    have hint_le_elp1 : ∫ z in ball x ρx, ‖uj j z‖ ≤
        (eLpNorm (uj j) 1 (volume.restrict (ball x ρx))).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint_uj.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
          hint_uj.norm.aestronglyMeasurable]
      simp_rw [ofReal_norm]
      exact le_rfl
    have hfin_rhs : eLpNorm (uj j) pq (volume.restrict (ball x ρx)) *
        (volume.restrict (ball x ρx) univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / pq.toReal) ≠
        (∞ : ℝ≥0∞) := by
      refine ENNReal.mul_ne_top
        ((huj_mem j).mono_measure (Measure.restrict_mono hball_sub le_rfl)).eLpNorm_lt_top.ne ?_
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (by
        simp only [pq, ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hq0.le]
        have : 1 / q ≤ 1 := (div_le_one hq0).2 hq1.le
        linarith) measure_ball_lt_top.ne
    have hreal_holder := ENNReal.toReal_mono hfin_rhs hholder
    rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow,
      ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hq0.le] at hreal_holder
    have hnorm_le : (eLpNorm (uj j) pq (volume.restrict (ball x ρx))).toReal ≤ Gq := by
      dsimp only [Gq, lpNorm]
      exact ENNReal.toReal_mono (huj_mem j).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono hball_sub le_rfl))
    have hmul_pow : (volume.real (ball (0 : Euclid3) ρx))⁻¹ *
        volume.real (ball (0 : Euclid3) ρx) ^ (1 - 1 / q) =
        (volume.real (ball (0 : Euclid3) ρx)) ^ (-(1 / q)) := by
      conv_lhs => rw [← Real.rpow_neg_one (volume.real (ball (0 : Euclid3) ρx))]
      rw [← Real.rpow_add hvol_pos]
      congr 1; ring
    have hvol_rpow : (volume.real (ball (0 : Euclid3) ρx)) ^ (-(1 / q)) =
        (volume.real (ball (0 : Euclid3) 1) / 64) ^ (-(1 / q)) * ‖x‖ ^ (-(3 / q)) := by
      have h1 : volume.real (ball (0 : Euclid3) ρx) =
          (volume.real (ball (0 : Euclid3) 1) / 64) * ‖x‖ ^ 3 := by
        rw [hvol_eq]; dsimp only [ρx]; ring
      rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ‖x‖ 3,
        ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    have hux_le : |uj j x| ≤ (volume.real (ball (0 : Euclid3) ρx))⁻¹ *
        (Gq * volume.real (ball (0 : Euclid3) ρx) ^ (1 - 1 / q)) := by
      have h1 : |uj j x| ≤ (volume.real (ball (0 : Euclid3) ρx))⁻¹ *
          ∫ z in ball x ρx, ‖uj j z‖ := by simpa [Real.norm_eq_abs] using hmean
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hvol_pos.le))
      refine hint_le_elp1.trans (hreal_holder.trans ?_)
      have hmr : (volume (ball x ρx)).toReal = volume.real (ball (0 : Euclid3) ρx) := by
        rw [← measureReal_def, hvol_x]
      rw [hmr]
      exact mul_le_mul_of_nonneg_right hnorm_le (by positivity)
    calc |uj j x| ≤ (volume.real (ball (0 : Euclid3) ρx))⁻¹ *
            (Gq * volume.real (ball (0 : Euclid3) ρx) ^ (1 - 1 / q)) := hux_le
      _ = ((volume.real (ball (0 : Euclid3) ρx))⁻¹ *
            volume.real (ball (0 : Euclid3) ρx) ^ (1 - 1 / q)) * Gq := by ring
      _ = (volume.real (ball (0 : Euclid3) ρx)) ^ (-(1 / q)) * Gq := by rw [hmul_pow]
      _ = (volume.real (ball (0 : Euclid3) 1) / 64) ^ (-(1 / q)) * Gq * ‖x‖ ^ (-(3 / q)) := by
            rw [hvol_rpow]; ring
  -- Step 3: Apply Kelvin transform + removable singularity to each `uj j`.
  have h2R₁_pos : 0 < 2 * R₁ := by positivity
  have hkelvin_ext : ∀ j : Fin 3, ∃ w : Euclid3 → ℝ,
      HarmonicOnNhd w (ball (0 : Euclid3) ((2 * R₁)⁻¹ / 2)) ∧
      EqOn (kelvinTransform (uj j)) w (ball (0 : Euclid3) ((2 * R₁)⁻¹ / 2) \ {0}) := by
    intro j
    have hharm_ext : HarmonicOnNhd (uj j) {y : Euclid3 | 2 * R₁ < ‖y‖} :=
      (huj_harm j).mono fun y hy ↦ hR₁compl (by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        simp only [mem_ofPred_eq] at hy
        linarith)
    have hK_harm : HarmonicOnNhd (kelvinTransform (uj j))
        (ball (0 : Euclid3) (2 * R₁)⁻¹ \ {0}) :=
      (harmonicOnNhd_exterior_iff_kelvinTransform_punctured_ball h2R₁_pos).1 hharm_ext
    obtain ⟨Mq, hMq0, hMq⟩ := huj_decay_q j
    have hlim : Tendsto (fun y : Euclid3 ↦ ‖y‖ * |kelvinTransform (uj j) y|)
        (𝓝[≠] (0 : Euclid3)) (𝓝 0) := by
      have hbound_ev : ∀ᶠ y in 𝓝[≠] (0 : Euclid3),
          ‖y‖ * |kelvinTransform (uj j) y| ≤ Mq * ‖y‖ ^ (3 / q) := by
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
        refine ⟨(2 * R₁)⁻¹, inv_pos.2 h2R₁_pos, fun y hy hy0 ↦ ?_⟩
        rw [mem_ball_zero_iff] at hy
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
        have hinv_gt : 2 * R₁ < ‖EuclideanGeometry.inversion (0 : Euclid3) 1 y‖ := by
          rw [EuclideanGeometry.norm_inversion_zero_one, ← inv_inv (2 * R₁)]
          exact inv_strictAnti₀ hy_pos hy
        rw [kelvinTransform_of_ne_zero (uj j) hy0, finrank_euclideanSpace_fin,
          show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, smul_eq_mul,
          abs_mul, abs_inv, abs_of_pos hy_pos, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
        have h1 := hMq _ hinv_gt
        rw [EuclideanGeometry.norm_inversion_zero_one, Real.inv_rpow hy_pos.le,
          ← Real.rpow_neg hy_pos.le, neg_neg] at h1
        exact h1
      have hnonneg_ev : ∀ᶠ y in 𝓝[≠] (0 : Euclid3),
          0 ≤ ‖y‖ * |kelvinTransform (uj j) y| :=
        Filter.Eventually.of_forall fun y ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)
      have htop_lim : Tendsto (fun y : Euclid3 ↦ Mq * ‖y‖ ^ (3 / q))
          (𝓝[≠] (0 : Euclid3)) (𝓝 0) := by
        have h0 : Tendsto (fun y : Euclid3 ↦ ‖y‖) (𝓝[≠] (0 : Euclid3)) (𝓝 0) :=
          (continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
        have h1 :
            Tendsto (fun y : Euclid3 ↦ ‖y‖ ^ (3 / q)) (𝓝[≠] (0 : Euclid3)) (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow (by positivity : (3 / q : ℝ) ≠ 0)] using
            ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 3 / q)).tendsto 0).comp h0
        simpa using h1.const_mul Mq
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim hnonneg_ev
        hbound_ev
    exact exists_harmonicOnNhd_extension_of_tendsto_norm_mul_abs_zero (inv_pos.2 h2R₁_pos) hK_harm
      hlim
  choose w hw_harm hw_eq using hkelvin_ext
  -- Explicit formula `uj j x = ‖x‖⁻¹ * w j (‖x‖⁻² • x)` for `‖x‖ > 4 * R₁`.
  have hρw_eq : (2 * R₁)⁻¹ / 2 = (4 * R₁)⁻¹ := by field_simp; ring
  have huj_formula : ∀ j : Fin 3, ∀ x : Euclid3, 4 * R₁ < ‖x‖ →
      uj j x = ‖x‖⁻¹ * w j ((‖x‖ ^ 2)⁻¹ • x) := by
    intro j x hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.1 hx_pos.ne'
    let y : Euclid3 := (‖x‖ ^ 2)⁻¹ • x
    have hy_norm : ‖y‖ = ‖x‖⁻¹ := by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), sq, mul_inv,
        mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy_norm]; exact inv_ne_zero hx_pos.ne')
    have hy_mem : y ∈ ball (0 : Euclid3) ((2 * R₁)⁻¹ / 2) \ {0} := by
      refine ⟨?_, hy_ne⟩
      rw [mem_ball_zero_iff, hy_norm, hρw_eq]
      exact inv_strictAnti₀ (by positivity) hx
    have hEq := hw_eq j hy_mem
    have hinv_y : EuclideanGeometry.inversion (0 : Euclid3) 1 y = x := by
      have h1 : y = EuclideanGeometry.inversion (0 : Euclid3) 1 x := by
        simp [y, EuclideanGeometry.inversion, dist_zero_right, inv_pow]
      rw [h1, EuclideanGeometry.inversion_inversion (0 : Euclid3) one_ne_zero x]
    rw [kelvinTransform_of_ne_zero (uj j) hy_ne, hinv_y, hy_norm, finrank_euclideanSpace_fin,
      show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv,
      smul_eq_mul] at hEq
    calc uj j x = ‖x‖⁻¹ * (‖x‖ * uj j x) := by field_simp
      _ = ‖x‖⁻¹ * w j y := by rw [hEq]
  -- Step 4: Symmetry `∂_k u_j = ∂_j u_k` forces `w j 0 = 0` for every `j`.
  have hw_zero : ∀ j : Fin 3, w j 0 = 0 := by
    intro j
    let k : Fin 3 := if j = 0 then 1 else 0
    have hkj : k ≠ j := by fin_cases j <;> simp [k]
    have hekj : ⟪e k, e j⟫_ℝ = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 hkj
    -- For every `t > 4 * R₁`, compute `∂_k u_j (t e_k) = ∂_j u_k (t e_k)`.
    have hsym_t : ∀ t : ℝ, 4 * R₁ < t →
        -w j (t⁻¹ • e k) - t⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k) =
          t⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j) := by
      intro t ht
      have ht_pos : 0 < t := by linarith
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hte_norm : ‖t • e k‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he_norm k, mul_one]
      have hte_Ω : t • e k ∈ Ω := hR₁compl (by
        rw [mem_compl_iff, mem_closedBall_zero_iff, hte_norm, not_le]; linarith)
      have htinv_mem : t⁻¹ • e k ∈ ball (0 : Euclid3) ((2 * R₁)⁻¹ / 2) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos, he_norm k,
          mul_one, hρw_eq]
        exact inv_strictAnti₀ (by positivity) ht
      -- Mixed partials of `uH` are symmetric at `t • e k`.
      have hsym_u : fderiv ℝ (uj j) (t • e k) (e k) = fderiv ℝ (uj k) (t • e k) (e j) := by
        have huH2 : ContDiffAt ℝ 2 uH (t • e k) := (huH_harm (t • e k) hte_Ω).1
        have hfd : DifferentiableAt ℝ (fderiv ℝ uH) (t • e k) :=
          (huH2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have h1 : ∀ i : Fin 3, fderiv ℝ (uj i) (t • e k) =
            (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
              (fderiv ℝ (fderiv ℝ uH) (t • e k)) :=
          fun i ↦ by
            change fderiv ℝ (fun y ↦ ContinuousLinearMap.apply ℝ ℝ (e i) (fderiv ℝ uH y))
              (t • e k) = _
            exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp (t • e k)
              hfd.hasFDerivAt).fderiv
        rw [h1 j, h1 k, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply]
        exact huH2.isSymmSndFDerivAt (by norm_num) (e k) (e j)
      -- Compute LHS via 1D derivative along `s ↦ s • e k` at `s = t`.
      have hLHS : HasDerivAt (fun s : ℝ ↦ uj j (s • e k))
          (fderiv ℝ (uj j) (t • e k) (e k)) t := by
        have hd_uj : HasFDerivAt (uj j) (fderiv ℝ (uj j) (t • e k)) (t • e k) :=
          (((huj_harm j).contDiffOn.differentiableOn (by norm_num)).differentiableAt
            (hΩ.isOpen.mem_nhds hte_Ω)).hasFDerivAt
        have hd_ray : HasDerivAt (fun s : ℝ ↦ s • e k) (e k) t := by
          simpa using (hasDerivAt_id t).smul_const (e k)
        exact hd_uj.comp_hasDerivAt t hd_ray
      have hLHS_ev : (fun s : ℝ ↦ uj j (s • e k)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ s⁻¹ * w j (s⁻¹ • e k) := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        have hs_pos : 0 < s := by linarith
        have hsn : ‖s • e k‖ = s := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, he_norm k, mul_one]
        rw [huj_formula j (s • e k) (by rwa [hsn]), hsn, smul_smul]
        congr 2
        field_simp
      have hLHS2 : HasDerivAt (fun s : ℝ ↦ s⁻¹ * w j (s⁻¹ • e k))
          (-(t ^ 2)⁻¹ * w j (t⁻¹ • e k) +
            t⁻¹ * (-(t ^ 2)⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k))) t := by
        have hd_inv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_ne
        have hd_arg : HasDerivAt (fun s : ℝ ↦ s⁻¹ • e k) ((-(t ^ 2)⁻¹) • e k) t :=
          hd_inv.smul_const (e k)
        have hd_wj : HasFDerivAt (w j) (fderiv ℝ (w j) (t⁻¹ • e k)) (t⁻¹ • e k) :=
          (((hw_harm j).contDiffOn.differentiableOn (by norm_num)).differentiableAt
            (isOpen_ball.mem_nhds htinv_mem)).hasFDerivAt
        have hd_comp : HasDerivAt (fun s : ℝ ↦ w j (s⁻¹ • e k))
            (-(t ^ 2)⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k)) t := by
          have hc := hd_wj.comp_hasDerivAt t hd_arg
          change HasDerivAt (w j ∘ fun s : ℝ ↦ s⁻¹ • e k) _ t
          simpa [map_smul, smul_eq_mul] using hc
        exact hd_inv.mul hd_comp
      have hLHS_eq : fderiv ℝ (uj j) (t • e k) (e k) =
          -(t ^ 2)⁻¹ * w j (t⁻¹ • e k) +
            t⁻¹ * (-(t ^ 2)⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k)) :=
        hLHS.unique (hLHS2.congr_of_eventuallyEq hLHS_ev)
      -- Compute RHS via 1D derivative along `s ↦ t • e k + s • e j` at `s = 0`.
      have hRHS : HasDerivAt (fun s : ℝ ↦ uj k (t • e k + s • e j))
          (fderiv ℝ (uj k) (t • e k) (e j)) 0 := by
        have h0eq : t • e k + (0 : ℝ) • e j = t • e k := by simp
        have hd_uk : HasFDerivAt (uj k) (fderiv ℝ (uj k) (t • e k))
            (t • e k + (0 : ℝ) • e j) := by
          rw [h0eq]
          exact (((huj_harm k).contDiffOn.differentiableOn (by norm_num)).differentiableAt
            (hΩ.isOpen.mem_nhds hte_Ω)).hasFDerivAt
        have hd_line : HasDerivAt (fun s : ℝ ↦ t • e k + s • e j) (e j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add (t • e k)
        change HasDerivAt (uj k ∘ fun s : ℝ ↦ t • e k + s • e j) _ 0
        simpa using hd_uk.comp_hasDerivAt 0 hd_line
      have hnorm_orth : ∀ s : ℝ, ‖t • e k + s • e j‖ ^ 2 = t ^ 2 + s ^ 2 := fun s ↦ by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he_norm k, he_norm j, mul_one, mul_one, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hekj]
        ring
      have hRHS_ev : (fun s : ℝ ↦ uj k (t • e k + s • e j)) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ ↦ (t ^ 2 + s ^ 2) ^ (-(1 / 2 : ℝ)) *
            w k ((t ^ 2 + s ^ 2)⁻¹ • (t • e k + s • e j)) := by
        refine Filter.Eventually.of_forall fun s : ℝ ↦ ?_
        have hgt : 4 * R₁ < ‖t • e k + s • e j‖ := by
          have hsq : t ^ 2 ≤ ‖t • e k + s • e j‖ ^ 2 := by
            rw [hnorm_orth s]; linarith [sq_nonneg s]
          nlinarith [norm_nonneg (t • e k + s • e j)]
        dsimp only
        rw [huj_formula k _ hgt, hnorm_orth s]
        congr 1
        have hpos_ns : 0 < ‖t • e k + s • e j‖ := by linarith
        rw [← hnorm_orth s, ← Real.rpow_natCast ‖t • e k + s • e j‖ 2,
          ← Real.rpow_mul hpos_ns.le]
        norm_num [Real.rpow_neg_one]
      have hRHS2 : HasDerivAt
          (fun s : ℝ ↦ (t ^ 2 + s ^ 2) ^ (-(1 / 2 : ℝ)) *
            w k ((t ^ 2 + s ^ 2)⁻¹ • (t • e k + s • e j)))
          (t⁻¹ * ((t ^ 2)⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j))) 0 := by
        have hd_sq : HasDerivAt (fun s : ℝ ↦ t ^ 2 + s ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (t ^ 2)
        have hd_pref : HasDerivAt (fun s : ℝ ↦ (t ^ 2 + s ^ 2) ^ (-(1 / 2 : ℝ))) 0 0 := by
          have h1 := hd_sq.rpow_const (p := -(1 / 2 : ℝ))
            (Or.inl (by positivity : t ^ 2 + (0 : ℝ) ^ 2 ≠ 0))
          simpa using h1
        have hd_invsq : HasDerivAt (fun s : ℝ ↦ (t ^ 2 + s ^ 2)⁻¹) 0 0 := by
          have h1 := hd_sq.inv (by positivity : t ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
          convert h1 using 1
          ring
        have hd_vec : HasDerivAt (fun s : ℝ ↦ t • e k + s • e j) (e j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add (t • e k)
        have hd_arg : HasDerivAt (fun s : ℝ ↦ (t ^ 2 + s ^ 2)⁻¹ • (t • e k + s • e j))
            ((t ^ 2)⁻¹ • e j) 0 := by
          have h1 := hd_invsq.smul hd_vec
          convert h1 using 1
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_smul]
        have harg0 :
            (t ^ 2 + (0 : ℝ) ^ 2)⁻¹ • (t • e k + (0 : ℝ) • e j) = t⁻¹ • e k := by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_smul,
            smul_smul]
          congr 1; field_simp
        have hd_wk : HasFDerivAt (w k) (fderiv ℝ (w k) (t⁻¹ • e k))
            ((t ^ 2 + (0 : ℝ) ^ 2)⁻¹ • (t • e k + (0 : ℝ) • e j)) := by
          rw [harg0]
          exact (((hw_harm k).contDiffOn.differentiableOn (by norm_num)).differentiableAt
            (isOpen_ball.mem_nhds htinv_mem)).hasFDerivAt
        have hd_comp :
            HasDerivAt (fun s : ℝ ↦ w k ((t ^ 2 + s ^ 2)⁻¹ • (t • e k + s • e j)))
              ((t ^ 2)⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j)) 0 := by
          have hc := hd_wk.comp_hasDerivAt 0 hd_arg
          change HasDerivAt
            (w k ∘ fun s : ℝ ↦ (t ^ 2 + s ^ 2)⁻¹ • (t • e k + s • e j)) _ 0
          simpa [map_smul, smul_eq_mul] using hc
        have hpref0 : (t ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
          norm_num [Real.rpow_neg_one]
        have hmul_d := hd_pref.mul hd_comp
        convert hmul_d using 1
        rw [hpref0, zero_mul, zero_add]
      have hRHS_eq : fderiv ℝ (uj k) (t • e k) (e j) =
          t⁻¹ * ((t ^ 2)⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j)) :=
        hRHS.unique (hRHS2.congr_of_eventuallyEq hRHS_ev)
      have heq_all : -(t ^ 2)⁻¹ * w j (t⁻¹ • e k) +
          t⁻¹ * (-(t ^ 2)⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k)) =
          t⁻¹ * ((t ^ 2)⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j)) := by
        rw [← hLHS_eq, ← hRHS_eq, hsym_u]
      have hmul : t ^ 2 * (-(t ^ 2)⁻¹ * w j (t⁻¹ • e k) +
          t⁻¹ * (-(t ^ 2)⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k))) =
          t ^ 2 * (t⁻¹ * ((t ^ 2)⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j))) :=
        congrArg (fun z : ℝ ↦ t ^ 2 * z) heq_all
      have h1 : t ^ 2 * (-(t ^ 2)⁻¹ * w j (t⁻¹ • e k) +
          t⁻¹ * (-(t ^ 2)⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k))) =
          -w j (t⁻¹ • e k) - t⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k) := by
        field_simp; ring
      have h2 : t ^ 2 * (t⁻¹ * ((t ^ 2)⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j))) =
          t⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j) := by field_simp
      linarith
    -- Pass to the limit `t → +∞`.
    have htinv : Tendsto (fun t : ℝ ↦ t⁻¹ • e k) atTop (𝓝 (0 : Euclid3)) := by
      have h0 : (0 : ℝ) • e k = 0 := zero_smul ℝ (e k)
      rw [← h0]
      exact tendsto_inv_atTop_zero.smul_const (e k)
    have h0_mem : (0 : Euclid3) ∈ ball (0 : Euclid3) ((2 * R₁)⁻¹ / 2) :=
      mem_ball_self (by positivity)
    have hlim_wj : Tendsto (fun t : ℝ ↦ w j (t⁻¹ • e k)) atTop (𝓝 (w j 0)) :=
      ((hw_harm j).continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)).tendsto.comp htinv
    have hlim_dwj : Tendsto (fun t : ℝ ↦ fderiv ℝ (w j) (t⁻¹ • e k) (e k))
        atTop (𝓝 (fderiv ℝ (w j) 0 (e k))) :=
      (((hw_harm j).contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply
        continuousOn_const |>.continuousAt (isOpen_ball.mem_nhds h0_mem)).tendsto.comp htinv
    have hlim_dwk : Tendsto (fun t : ℝ ↦ fderiv ℝ (w k) (t⁻¹ • e k) (e j))
        atTop (𝓝 (fderiv ℝ (w k) 0 (e j))) :=
      (((hw_harm k).contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply
        continuousOn_const |>.continuousAt (isOpen_ball.mem_nhds h0_mem)).tendsto.comp htinv
    have hlim_L : Tendsto (fun t : ℝ ↦ -w j (t⁻¹ • e k) -
        t⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k)) atTop (𝓝 (-w j 0)) := by
      simpa using hlim_wj.neg.sub (tendsto_inv_atTop_zero.mul hlim_dwj)
    have hlim_R : Tendsto (fun t : ℝ ↦ t⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j))
        atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul hlim_dwk
    have hev_eq : (fun t : ℝ ↦
          -w j (t⁻¹ • e k) - t⁻¹ * fderiv ℝ (w j) (t⁻¹ • e k) (e k)) =ᶠ[atTop]
        fun t : ℝ ↦ t⁻¹ * fderiv ℝ (w k) (t⁻¹ • e k) (e j) :=
      Filter.eventually_atTop.2 ⟨4 * R₁ + 1, fun t ht ↦ hsym_t t (by linarith)⟩
    have hneg0 : -w j 0 = 0 := tendsto_nhds_unique (hlim_L.congr' hev_eq) hlim_R
    linarith
  -- Step 5: `|uj j x| ≤ L_j ‖x‖⁻²` for `‖x‖ ≥ 8 R₁`, hence `‖∇ uH x‖ = O(‖x‖⁻²)`.
  have hLw : ∀ j : Fin 3, ∃ L : ℝ, 0 ≤ L ∧
      ∀ y ∈ closedBall (0 : Euclid3) ((2 * R₁)⁻¹ / 2 / 2),
        |w j y| ≤ L * ‖y‖ := fun j ↦
    exists_abs_le_mul_norm_of_contDiffOn (by positivity) (hw_harm j).contDiffOn (hw_zero j)
  choose Lw hLw0 hLw using hLw
  let C₁ : ℝ := ∑ j : Fin 3, Lw j
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun j _ ↦ hLw0 j
  have hgrad_decay : ∀ x : Euclid3, 8 * R₁ ≤ ‖x‖ →
      ‖∇ uH x‖ ≤ C₁ * ‖x‖ ^ (-2 : ℤ) := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hcoord : ∀ j : Fin 3, |uj j x| ≤ Lw j * ‖x‖ ^ (-2 : ℤ) := fun j ↦ by
      rw [huj_formula j x (by linarith), abs_mul, abs_inv, abs_of_pos hx_pos]
      have hy_norm : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), sq, mul_inv,
          mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
      have hy_cb :
          (‖x‖ ^ 2)⁻¹ • x ∈ closedBall (0 : Euclid3) ((2 * R₁)⁻¹ / 2 / 2) := by
        rw [mem_closedBall_zero_iff, hy_norm,
          show (2 * R₁)⁻¹ / 2 / 2 = (8 * R₁)⁻¹ by field_simp; ring]
        exact inv_anti₀ (by positivity) hx
      calc ‖x‖⁻¹ * |w j ((‖x‖ ^ 2)⁻¹ • x)|
          ≤ ‖x‖⁻¹ * (Lw j * ‖(‖x‖ ^ 2)⁻¹ • x‖) :=
              mul_le_mul_of_nonneg_left (hLw j _ hy_cb) (inv_nonneg.2 hx_pos.le)
        _ = Lw j * ‖x‖ ^ (-2 : ℤ) := by
              rw [hy_norm, zpow_neg, zpow_ofNat, sq, mul_inv]; ring
    have hsum_norm : ‖∇ uH x‖ ≤ ∑ j : Fin 3, |uj j x| := by
      have hrepr : ∇ uH x = ∑ j : Fin 3, uj j x • e j := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' (∇ uH x)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [huj_eq_inner, e, EuclideanSpace.basisFun_apply]
      rw [hrepr]
      refine (norm_sum_le Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, he_norm j, mul_one]
    calc ‖∇ uH x‖ ≤ ∑ j : Fin 3, |uj j x| := hsum_norm
      _ ≤ ∑ j : Fin 3, Lw j * ‖x‖ ^ (-2 : ℤ) := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = C₁ * ‖x‖ ^ (-2 : ℤ) := by rw [← Finset.sum_mul]
  -- Step 6: Limit `c` along ray `t • e 0`, then `|uH x - c| = O(‖x‖⁻¹)`.
  have hray_diff : ∀ r₁ r₂ : ℝ, 8 * R₁ ≤ r₁ → r₁ ≤ r₂ →
      |uH (r₂ • e 0) - uH (r₁ • e 0)| ≤ C₁ * r₁⁻¹ := by
    intro r₁ r₂ hr₁ hr₁₂
    have hr₁_pos : 0 < r₁ := by linarith
    have hr₂_pos : 0 < r₂ := by linarith
    have hderiv : ∀ t ∈ uIcc r₁ r₂,
        HasDerivAt (fun s : ℝ ↦ uH (s • e 0))
          (⟪∇ uH (t • e 0), e 0⟫_ℝ) t := fun t ht ↦ by
      rw [uIcc_of_le hr₁₂] at ht
      have htn : ‖t • e 0‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), he_norm 0, mul_one]
      have htΩ : t • e 0 ∈ Ω := hR₁compl (by
        rw [mem_compl_iff, mem_closedBall_zero_iff, htn, not_le]; linarith [ht.1])
      have hdu := ((huH_harm.contDiffOn.differentiableOn (by norm_num)).differentiableAt
        (hΩ.isOpen.mem_nhds htΩ)).hasFDerivAt
      have hds : HasDerivAt (fun s : ℝ ↦ s • e 0) (e 0) t := by
        simpa using (hasDerivAt_id t).smul_const (e 0)
      change HasDerivAt (uH ∘ fun s : ℝ ↦ s • e 0) _ t
      simpa [inner_gradient_left] using hdu.comp_hasDerivAt t hds
    have hcont_d :
        ContinuousOn (fun t : ℝ ↦ ⟪∇ uH (t • e 0), e 0⟫_ℝ) (Icc r₁ r₂) := by
      have hgc : ContinuousOn (∇ uH) Ω :=
        (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp_continuousOn
          (huH_harm.contDiffOn.continuousOn_fderiv_of_isOpen hΩ.isOpen (by norm_num))
      refine ContinuousOn.inner (hgc.comp (continuous_id.smul continuous_const).continuousOn
        fun t ht ↦ hR₁compl (by
          rw [mem_compl_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith [ht.1]), he_norm 0, mul_one, not_le]
          linarith [ht.1])) continuousOn_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_d.intervalIntegrable_of_Icc hr₁₂)
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ C₁ * t ^ (-2 : ℤ)) (Icc r₁ r₂) := by
      refine continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id (-2) fun t ht ↦ ?_)
      exact Or.inl (by dsimp only [id]; linarith [ht.1])
    have hftc_inv :
        ∫ t in r₁..r₂, C₁ * t ^ (-2 : ℤ) = C₁ * (r₁⁻¹ - r₂⁻¹) := by
      have h1 : ∀ t ∈ uIcc r₁ r₂,
          HasDerivAt (fun s : ℝ ↦ -C₁ * s⁻¹) (C₁ * t ^ (-2 : ℤ)) t := fun t ht ↦ by
        rw [uIcc_of_le hr₁₂] at ht
        have ht_ne : t ≠ 0 := by linarith [ht.1]
        have hd := (hasDerivAt_inv ht_ne).const_mul (-C₁)
        convert hd using 1
        rw [zpow_neg, zpow_ofNat]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
        (hcont_inv.intervalIntegrable_of_Icc hr₁₂)]
      ring
    have hdom : ∀ t ∈ Icc r₁ r₂,
        ‖⟪∇ uH (t • e 0), e 0⟫_ℝ‖ ≤ C₁ * t ^ (-2 : ℤ) := fun t ht ↦ by
      have htn : ‖t • e 0‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), he_norm 0, mul_one]
      calc ‖⟪∇ uH (t • e 0), e 0⟫_ℝ‖
          ≤ ‖∇ uH (t • e 0)‖ * ‖e 0‖ := norm_inner_le_norm _ _
        _ = ‖∇ uH (t • e 0)‖ := by rw [he_norm 0, mul_one]
        _ ≤ C₁ * ‖t • e 0‖ ^ (-2 : ℤ) := hgrad_decay _ (by rw [htn]; linarith [ht.1])
        _ = C₁ * t ^ (-2 : ℤ) := by rw [htn]
    have hmono : ∫ t in r₁..r₂, ‖⟪∇ uH (t • e 0), e 0⟫_ℝ‖ ≤
        ∫ t in r₁..r₂, C₁ * t ^ (-2 : ℤ) :=
      intervalIntegral.integral_mono_on hr₁₂ (hcont_d.norm.intervalIntegrable_of_Icc hr₁₂)
        (hcont_inv.intervalIntegrable_of_Icc hr₁₂) hdom
    calc |uH (r₂ • e 0) - uH (r₁ • e 0)|
        = ‖∫ t in r₁..r₂, ⟪∇ uH (t • e 0), e 0⟫_ℝ‖ := by
          rw [hftc, Real.norm_eq_abs]
      _ ≤ ∫ t in r₁..r₂, ‖⟪∇ uH (t • e 0), e 0⟫_ℝ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr₁₂
      _ ≤ C₁ * (r₁⁻¹ - r₂⁻¹) := by rwa [hftc_inv] at hmono
      _ ≤ C₁ * r₁⁻¹ := by
          have : 0 ≤ C₁ * r₂⁻¹ := by positivity
          linarith
  have hcauchy : CauchySeq (fun n : ℕ ↦ uH ((8 * R₁ + (n : ℝ)) • e 0)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C₁ / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hrm : 8 * R₁ ≤ 8 * R₁ + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hrmn : 8 * R₁ + (m : ℝ) ≤ 8 * R₁ + (n : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hd := hray_diff (8 * R₁ + (m : ℝ)) (8 * R₁ + (n : ℝ)) hrm hrmn
    rw [Real.dist_eq, abs_sub_comm]
    refine hd.trans_lt ?_
    have hlt : C₁ / ε < 8 * R₁ + (m : ℝ) := by
      have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hpos_m : 0 < 8 * R₁ + (m : ℝ) := by linarith
    calc C₁ * (8 * R₁ + (m : ℝ))⁻¹
        = C₁ / (8 * R₁ + (m : ℝ)) := by rw [div_eq_mul_inv]
      _ < ε := (div_lt_iff₀ hpos_m).2 (by rwa [div_lt_iff₀ hε, mul_comm] at hlt)
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hray_c : ∀ r : ℝ, 8 * R₁ ≤ r → |uH (r • e 0) - c| ≤ C₁ * r⁻¹ := by
    intro r hr
    have hle_ev : ∀ᶠ n : ℕ in atTop,
        |uH ((8 * R₁ + (n : ℝ)) • e 0) - uH (r • e 0)| ≤ C₁ * r⁻¹ := by
      obtain ⟨N, hN⟩ := exists_nat_gt r
      refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have hle : r ≤ 8 * R₁ + (n : ℝ) := by
        have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact hray_diff r (8 * R₁ + (n : ℝ)) hr hle
    have hlim_abs : Tendsto (fun n : ℕ ↦ |uH ((8 * R₁ + (n : ℝ)) • e 0) - uH (r • e 0)|)
        atTop (𝓝 |c - uH (r • e 0)|) := (hc_lim.sub tendsto_const_nhds).abs
    simpa [abs_sub_comm] using le_of_tendsto hlim_abs hle_ev
  have huH_sub_c : ∀ x : Euclid3, 16 * R₁ ≤ ‖x‖ →
      |uH x - c| ≤ 17 * C₁ * ‖x‖⁻¹ := by
    intro x hx
    have h1 := abs_sub_radial_ray_le_of_norm_grad_le (R := 4 * R₁) (C := C₁)
      (by positivity) hC₁0
      (huH_harm.contDiffOn.mono fun z hz ↦ hR₁compl (by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        simp only [mem_ofPred_eq] at hz; linarith))
      (fun z hz ↦ hgrad_decay z (by linarith))
      (by linarith)
    have h2 := hray_c ‖x‖ (by linarith)
    calc |uH x - c| = |(uH x - uH (‖x‖ • e 0)) + (uH (‖x‖ • e 0) - c)| := by ring_nf
      _ ≤ |uH x - uH (‖x‖ • e 0)| + |uH (‖x‖ • e 0) - c| := abs_add_le _ _
      _ ≤ 16 * C₁ * ‖x‖⁻¹ + C₁ * ‖x‖⁻¹ := add_le_add h1 h2
      _ = 17 * C₁ * ‖x‖⁻¹ := by ring
  -- Step 7: Kelvin transform + removable singularity on `uH - c` gives `a₀` and `O(‖x‖⁻²)`.
  have h16_pos : 0 < 16 * R₁ := by positivity
  have hKc_harm : HarmonicOnNhd (kelvinTransform (fun x ↦ uH x - c))
      (ball (0 : Euclid3) (16 * R₁)⁻¹ \ {0}) :=
    (harmonicOnNhd_exterior_iff_kelvinTransform_punctured_ball h16_pos).1
      ((huH_harm.sub (harmonicOnNhd_const c)).mono fun y hy ↦ hR₁compl (by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        simp only [mem_ofPred_eq] at hy; linarith))
  have hKc_lim : Tendsto (fun y : Euclid3 ↦ ‖y‖ * |kelvinTransform (fun x ↦ uH x - c) y|)
      (𝓝[≠] (0 : Euclid3)) (𝓝 0) := by
    have hbound_ev : ∀ᶠ y in 𝓝[≠] (0 : Euclid3),
        ‖y‖ * |kelvinTransform (fun x ↦ uH x - c) y| ≤ 17 * C₁ * ‖y‖ := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
      refine ⟨(16 * R₁)⁻¹, inv_pos.2 h16_pos, fun y hy hy0 ↦ ?_⟩
      rw [mem_ball_zero_iff] at hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hinv_ge : 16 * R₁ ≤ ‖EuclideanGeometry.inversion (0 : Euclid3) 1 y‖ := by
        rw [EuclideanGeometry.norm_inversion_zero_one]
        have hlt : 16 * R₁ < ‖y‖⁻¹ := by
          rw [← inv_inv (16 * R₁)]
          exact inv_strictAnti₀ hy_pos hy
        exact hlt.le
      rw [kelvinTransform_of_ne_zero _ hy0, finrank_euclideanSpace_fin,
        show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, smul_eq_mul,
        abs_mul, abs_inv, abs_of_pos hy_pos, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
      simpa [EuclideanGeometry.norm_inversion_zero_one] using huH_sub_c _ hinv_ge
    have h0 : Tendsto (fun y : Euclid3 ↦ 17 * C₁ * ‖y‖)
        (𝓝[≠] (0 : Euclid3)) (𝓝 0) := by
      have hn : Tendsto (fun y : Euclid3 ↦ ‖y‖) (𝓝[≠] (0 : Euclid3)) (𝓝 0) :=
        ((continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by simp)
      simpa using hn.const_mul (17 * C₁)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)) hbound_ev
  obtain ⟨W, hW_harm, hW_eq⟩ :=
    exists_harmonicOnNhd_extension_of_tendsto_norm_mul_abs_zero (inv_pos.2 h16_pos) hKc_harm hKc_lim
  let a₀ : ℝ := W 0
  obtain ⟨LW, hLW0, hLW⟩ := exists_abs_le_mul_norm_of_contDiffOn (by positivity)
    (hW_harm.sub (harmonicOnNhd_const a₀)).contDiffOn (by simp [a₀])
  -- Final assembly with `R₀ := 32 * R₁`, `C := max C₁ LW + 1`.
  let R₀ : ℝ := 32 * R₁
  let C : ℝ := max C₁ LW + 1
  refine ⟨uH, c, a₀, R₀, C, by positivity, by positivity,
    ?_, huH_harm, huH_eq, hgrad_ae, ?_, ?_⟩
  · refine (compl_subset_compl.2
      (closedBall_subset_closedBall (by dsimp only [R₀]; linarith))).trans hR₁compl
  · intro x hx
    have hx_pos : 0 < ‖x‖ := by dsimp only [R₀] at hx; linarith
    refine (hgrad_decay x (by dsimp only [R₀] at hx; linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [le_max_left C₁ LW])
      (by positivity)
  · intro x hx
    have hx_pos : 0 < ‖x‖ := by dsimp only [R₀] at hx; linarith
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.1 hx_pos.ne'
    let y : Euclid3 := (‖x‖ ^ 2)⁻¹ • x
    have hy_norm : ‖y‖ = ‖x‖⁻¹ := by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), sq, mul_inv,
        mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy_norm]; exact inv_ne_zero hx_pos.ne')
    have hy_cb : y ∈ closedBall (0 : Euclid3) ((16 * R₁)⁻¹ / 2 / 2) := by
      rw [mem_closedBall_zero_iff, hy_norm,
        show (16 * R₁)⁻¹ / 2 / 2 = (64 * R₁)⁻¹ by field_simp; ring]
      exact inv_anti₀ (by positivity) (by dsimp only [R₀] at hx; linarith)
    have hy_punc : y ∈ ball (0 : Euclid3) ((16 * R₁)⁻¹ / 2) \ {0} :=
      ⟨closedBall_subset_ball (half_lt_self (by positivity)) hy_cb, hy_ne⟩
    have hEq := hW_eq hy_punc
    have hinv_y : EuclideanGeometry.inversion (0 : Euclid3) 1 y = x := by
      have h1 : y = EuclideanGeometry.inversion (0 : Euclid3) 1 x := by
        simp [y, EuclideanGeometry.inversion, dist_zero_right, inv_pow]
      rw [h1, EuclideanGeometry.inversion_inversion (0 : Euclid3) one_ne_zero x]
    rw [kelvinTransform_of_ne_zero _ hy_ne, hinv_y, hy_norm, finrank_euclideanSpace_fin,
      show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv,
      smul_eq_mul] at hEq
    have hux_eq : uH x - c - a₀ * ‖x‖⁻¹ = ‖x‖⁻¹ * (W y - a₀) := by
      have h1 : uH x - c = ‖x‖⁻¹ * W y := by
        calc uH x - c = ‖x‖⁻¹ * (‖x‖ * (uH x - c)) := by field_simp
          _ = ‖x‖⁻¹ * W y := by rw [hEq]
      rw [h1]; ring
    rw [hux_eq, abs_mul, abs_inv, abs_of_pos hx_pos]
    calc ‖x‖⁻¹ * |W y - a₀|
        ≤ ‖x‖⁻¹ * (LW * ‖y‖) :=
            mul_le_mul_of_nonneg_left (hLW y hy_cb) (inv_nonneg.2 hx_pos.le)
      _ = LW * ‖x‖ ^ (-2 : ℤ) := by
            rw [hy_norm, zpow_neg, zpow_ofNat, sq, mul_inv]; ring
      _ ≤ C * ‖x‖ ^ (-2 : ℤ) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [le_max_right C₁ LW])
              (by positivity)

/-- **Complex exterior harmonic decay**: componentwise real/imaginary version of
`exterior_harmonic_decay_real` for complex scalar pressures $p : \mathbb{R}^3 \to \mathbb{C}$
with weak gradient $Dp \in L^q(\Omega)$ ($1 < q < \infty$). -/
theorem exterior_harmonic_decay_complex {Ω : Set Euclid3} (hΩ : IsExteriorOpenSet Ω)
    {q : ℝ} (hq1 : 1 < q) {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hp : HasWeakGradScalarOn Ω p Dp)
    (hDp : MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω))
    (hharm_re : WeaklyHarmonicOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (p x).re))
    (hharm_im : WeaklyHarmonicOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (p x).im)) :
    ∃ (pH : Euclid3 → ℂ) (DpH : Euclid3 → Vec3C) (c a₀ : ℂ) (R₀ C : ℝ),
      0 < R₀ ∧ 0 < C ∧ (closedBall (0 : Euclid3) R₀)ᶜ ⊆ Ω ∧
      HarmonicOnNhd (fun x ↦ (pH x).re) Ω ∧
      HarmonicOnNhd (fun x ↦ (pH x).im) Ω ∧
      pH =ᵐ[volume.restrict Ω] p ∧
      DpH =ᵐ[volume.restrict Ω] Dp ∧
      (∀ x : Euclid3, 2 * R₀ ≤ ‖x‖ → ‖DpH x‖ ≤ C * ‖x‖ ^ (-2 : ℤ)) ∧
      (∀ x : Euclid3, 2 * R₀ ≤ ‖x‖ →
        ‖pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ ≤ C * ‖x‖ ^ (-2 : ℤ)) := by
  obtain ⟨hre_wfd, him_wfd⟩ := hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn hΩ.isOpen hp
  have hre_mem : MemLp (fun x ↦ reVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    reVecC.comp_memLp' hDp
  have him_mem : MemLp (fun x ↦ imVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    imVecC.comp_memLp' hDp
  obtain ⟨u₁, c₁, a₁, R₁, C₁, hR₁, hC₁, hR₁c,
      hh₁, heq₁, hge₁, hgd₁, hpd₁⟩ :=
    exterior_harmonic_decay_real hΩ hq1 hre_wfd hre_mem hharm_re
  obtain ⟨u₂, c₂, a₂, R₂, C₂, hR₂, hC₂, hR₂c,
      hh₂, heq₂, hge₂, hgd₂, hpd₂⟩ :=
    exterior_harmonic_decay_real hΩ hq1 him_wfd him_mem hharm_im
  let pH : Euclid3 → ℂ := fun x ↦ (u₁ x : ℂ) + Complex.I * (u₂ x : ℂ)
  let DpH : Euclid3 → Vec3C := fun x ↦
    WithLp.toLp 2 fun k : Fin 3 ↦
      ((∇ u₁ x k : ℝ) : ℂ) + Complex.I * ((∇ u₂ x k : ℝ) : ℂ)
  let c : ℂ := (c₁ : ℂ) + Complex.I * (c₂ : ℂ)
  let a₀ : ℂ := (a₁ : ℂ) + Complex.I * (a₂ : ℂ)
  let R₀ : ℝ := max R₁ R₂
  let C : ℝ := C₁ + C₂
  refine ⟨pH, DpH, c, a₀, R₀, C,
    lt_of_lt_of_le hR₁ (le_max_left _ _), add_pos hC₁ hC₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left _ _))).trans hR₁c
  · convert hh₁ using 1; ext x; simp [pH]
  · convert hh₂ using 1; ext x; simp [pH]
  · filter_upwards [heq₁, heq₂] with x h1 h2
    apply Complex.ext <;> simp [pH, h1, h2]
  · filter_upwards [hge₁, hge₂] with x h1 h2
    ext k
    apply Complex.ext
    · have hk := congrArg (fun v : Euclid3 ↦ v k) h1
      simpa [DpH] using hk
    · have hk := congrArg (fun v : Euclid3 ↦ v k) h2
      simpa [DpH] using hk
  · intro x hx
    have hx₁ : 2 * R₁ ≤ ‖x‖ := by linarith [le_max_left R₁ R₂]
    have hx₂ : 2 * R₂ ≤ ‖x‖ := by linarith [le_max_right R₁ R₂]
    have hsplit : ‖DpH x‖ ≤ ‖∇ u₁ x‖ + ‖∇ u₂ x‖ := by
      have hsq : ‖DpH x‖ ^ 2 = ‖∇ u₁ x‖ ^ 2 + ‖∇ u₂ x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hre : (DpH x k).re = ∇ u₁ x k := by simp [DpH]
        have him : (DpH x k).im = ∇ u₂ x k := by simp [DpH]
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, sq, sq]
      nlinarith [norm_nonneg (DpH x), norm_nonneg (∇ u₁ x), norm_nonneg (∇ u₂ x)]
    calc ‖DpH x‖ ≤ ‖∇ u₁ x‖ + ‖∇ u₂ x‖ := hsplit
      _ ≤ C₁ * ‖x‖ ^ (-2 : ℤ) + C₂ * ‖x‖ ^ (-2 : ℤ) :=
          add_le_add (hgd₁ x hx₁) (hgd₂ x hx₂)
      _ = C * ‖x‖ ^ (-2 : ℤ) := by dsimp only [C]; ring
  · intro x hx
    have hx₁ : 2 * R₁ ≤ ‖x‖ := by linarith [le_max_left R₁ R₂]
    have hx₂ : 2 * R₂ ≤ ‖x‖ := by linarith [le_max_right R₁ R₂]
    have hre : (pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)).re =
        u₁ x - c₁ - a₁ * ‖x‖⁻¹ := by
      simp [pH, c, a₀]
    have him : (pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)).im =
        u₂ x - c₂ - a₂ * ‖x‖⁻¹ := by
      simp [pH, c, a₀]
    have hle_ri : ‖pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ ≤
        |u₁ x - c₁ - a₁ * ‖x‖⁻¹| + |u₂ x - c₂ - a₂ * ‖x‖⁻¹| := by
      rw [← hre, ← him]
      exact Complex.norm_le_abs_re_add_abs_im _
    calc ‖pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖
        ≤ |u₁ x - c₁ - a₁ * ‖x‖⁻¹| + |u₂ x - c₂ - a₂ * ‖x‖⁻¹| := hle_ri
      _ ≤ C₁ * ‖x‖ ^ (-2 : ℤ) + C₂ * ‖x‖ ^ (-2 : ℤ) :=
          add_le_add (hpd₁ x hx₁) (hpd₂ x hx₂)
      _ = C * ‖x‖ ^ (-2 : ℤ) := by dsimp only [C]; ring

end ExteriorHarmonicDecay

end TauCeti.PDE

end
