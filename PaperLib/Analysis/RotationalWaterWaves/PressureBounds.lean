module

public import PaperLib.Analysis.RotationalWaterWaves.ModifiedPressure

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Periodic Pressure Extremum Principles and Rayleigh–Taylor Surface Stability

This module establishes global subharmonic maximum principles, strict interior and flat-bed pressure
positivity, geometric outward normal identification for interior touching balls, and Hopf
Rayleigh–Taylor free-surface stability for horizontally periodic steady rotational water waves on
Euclidean $\mathbb{R}^2$.

## Main declarations

- `WaterWave.eq_on_closedEuclidFluidDomain_of_isMaxOn_interior`,
  `WaterWave.exists_max_on_horizontal_boundary`: strong interior maximum constancy and horizontal
  boundary attainment for horizontally periodic subharmonic kinetic-energy fields.
- `WaterWave.pos_on_fluidDomain_and_bed`: strict interior and flat-bed positivity of horizontally
  periodic superharmonic pressure fields vanishing on the free surface with negative vertical bed
  derivative.
- `WaterWave.touching_ball_normal_eq_surfaceNormal`,
  `WaterWave.rayleighTaylor_of_superharmonic_touching_ball`: identification of the outward unit
  touching-ball normal with `surfaceNormal` and strict Hopf Rayleigh–Taylor surface stability.
- `WaterWave.euclidStreamPressure_pos_and_rayleighTaylor`,
  `WaterWave.irrotational_streamPressure_pos_and_rayleighTaylor`: physical stream pressure
  positivity and Rayleigh–Taylor stability for rotational ($\gamma \le 0$, $\gamma' \le 0$) and
  irrotational ($\gamma \equiv 0$) periodic water waves.
- `WaterWave.uniformEuclidStream`, `WaterWave.satisfiesRayleighTaylorAt_uniformEuclidStream`,
  `WaterWave.not_satisfiesRayleighTaylorAt_inverted_gravity`: positive periodic water-wave witness
  and separating negative witness under inverted gravity.
-/

@[expose] public section
noncomputable section

namespace WaterWave

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti intervalIntegral
open scoped ContDiff Gradient Interval RealInnerProductSpace Topology

/-! ### Periodic extremum principles, interior pressure positivity, and Rayleigh-Taylor stability -/

section PeriodicExtremumAndRayleighTaylor
private lemma laplacian_neg_proj_one (z : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w 1) z = 0 := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have h1 : Δ (p1 : EuclideanSpace ℝ (Fin 2) → ℝ) z = 0 := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (p1 : _ → ℝ) b) z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfd : fderiv ℝ (p1 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ p1 := funext fun _ ↦ p1.fderiv
    rw [iteratedFDeriv_two_apply, hfd, fderiv_const_apply]; simp
  have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w 1) = (-1 : ℝ) • (p1 : _ → ℝ) := by
    ext w; simp [p1]
  rw [heq, laplacian_smul (-1 : ℝ) p1.contDiff.contDiffAt, h1, smul_zero]

private lemma hasDerivAt_planarPoint {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ planarPoint (a s) (b s)) (planarPoint a' b') t := by
  have heq : (fun s ↦ planarPoint (a s) (b s)) = fun s ↦
      a s • EuclideanSpace.single (0 : Fin 2) 1 + b s • EuclideanSpace.single (1 : Fin 2) 1 :=
    funext fun s ↦ planarPoint_eq_single_add (a s) (b s)
  rw [heq, planarPoint_eq_single_add a' b']
  exact (ha.smul_const _).add (hb.smul_const _)

private lemma exists_periodic_shift_mem_Icc {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ∃ m : ℤ, x - m * L ∈ Icc 0 L :=
  ⟨⌊x / L⌋, by linarith [(le_div_iff₀ hL).mp (Int.floor_le (x / L))],
    by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))]⟩

private lemma periodic_shift_eq {L : ℝ} {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hper : ∀ x y, K (planarPoint (x + L) y) = K (planarPoint x y)) (x y : ℝ) (m : ℤ) :
    K (planarPoint (x + m * L) y) = K (planarPoint x y) := by
  have hper_x : Function.Periodic (fun t ↦ K (planarPoint t y)) L := fun t ↦ hper t y
  simpa [mul_comm] using hper_x.int_mul m x

private lemma isCompact_periodSlab {d L : ℝ} {η : ℝ → ℝ} (hL : 0 < L) (hη : Continuous η) :
    IsCompact {z ∈ closedEuclidFluidDomain d η | z 0 ∈ Icc 0 L} := by
  obtain ⟨y_max, _, hy_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hL.le) hη.continuousOn
  have hB_closed : IsClosed {z ∈ closedEuclidFluidDomain d η | z 0 ∈ Icc 0 L} :=
    (isClosed_closedEuclidFluidDomain hη).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
  refine (isCompact_closedBall 0 (L + |d| + |η y_max| + 1)).of_isClosed_subset hB_closed ?_
  intro z ⟨⟨hz1, hz2⟩, hz0₁, hz0₂⟩
  rw [mem_closedBall_zero_iff]
  have hy_le : z 1 ≤ η y_max := hz2.trans (isMaxOn_iff.mp hy_max (z 0) ⟨hz0₁, hz0₂⟩)
  have h0_abs : |z 0| ≤ L := abs_le.mpr ⟨by linarith, hz0₂⟩
  have h1_abs : |z 1| ≤ |d| + |η y_max| :=
    abs_le.mpr ⟨by linarith [le_abs_self d, abs_nonneg (η y_max)],
      by linarith [abs_nonneg d, le_abs_self (η y_max)]⟩
  have hsq : ‖z‖ ^ 2 ≤ (L + |d| + |η y_max| + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg d, abs_nonneg (η y_max)]
  nlinarith [norm_nonneg z, abs_nonneg d, abs_nonneg (η y_max)]

private lemma exists_global_max_of_periodic {d L : ℝ} {η : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin 2) → ℝ} (hL : 0 < L) (hη : Continuous η)
    (hη_per : Function.Periodic η L) (hd : ∀ x, -d < η x)
    (hcont : ContinuousOn K (closedEuclidFluidDomain d η))
    (hper : ∀ x y, K (planarPoint (x + L) y) = K (planarPoint x y)) :
    ∃ z₀ ∈ closedEuclidFluidDomain d η, IsMaxOn K (closedEuclidFluidDomain d η) z₀ := by
  let S := {z ∈ closedEuclidFluidDomain d η | z 0 ∈ Icc 0 L}
  obtain ⟨z₀, ⟨hz₀_dom, _⟩, hz₀_max⟩ := (isCompact_periodSlab hL hη).exists_isMaxOn
    ⟨planarPoint 0 (-d), ⟨⟨le_rfl, (hd 0).le⟩, ⟨le_rfl, hL.le⟩⟩⟩ (hcont.mono fun _ hz ↦ hz.1)
  refine ⟨z₀, hz₀_dom, isMaxOn_iff.mpr fun z hz ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_periodic_shift_mem_Icc hL (z 0)
  have hη_eq : η (z 0 - m * L) = η (z 0) := by
    simpa [sub_eq_add_neg, mul_comm] using hη_per.int_mul (-m) (z 0)
  have hz'_S : planarPoint (z 0 - m * L) (z 1) ∈ S := ⟨⟨hz.1, hη_eq.symm ▸ hz.2⟩, hm⟩
  have hshift := periodic_shift_eq hper (z 0 - m * L) (z 1) m
  rw [sub_add_cancel, planarPoint_coords] at hshift
  exact hshift ▸ isMaxOn_iff.mp hz₀_max _ hz'_S

/-- Strong maximum principle up to the boundary on $\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$:
if $K$ is continuous on $\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$ and $C^2$ subharmonic on
$\Omega_{\mathrm{fluid}}(d, \eta)$, and $K$ attains its maximum over
$\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$ at $z_0 \in \Omega_{\mathrm{fluid}}(d, \eta)$, then
$K$ is constant throughout $\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$. -/
theorem eq_on_closedEuclidFluidDomain_of_isMaxOn_interior {d : ℝ} {η : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin 2) → ℝ} {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hη : Continuous η) (hd : ∀ x, -d < η x)
    (hcont : ContinuousOn K (closedEuclidFluidDomain d η))
    (hcd : ∀ z ∈ euclidFluidDomain d η, ContDiffAt ℝ 2 K z)
    (hlap : ∀ z ∈ euclidFluidDomain d η, 0 ≤ Δ K z)
    (hz₀ : z₀ ∈ euclidFluidDomain d η) (hmax : IsMaxOn K (closedEuclidFluidDomain d η) z₀) :
    ∀ z ∈ closedEuclidFluidDomain d η, K z = K z₀ := by
  have hcl := closure_euclidFluidDomain_eq_closedEuclidFluidDomain hη hd
  intro z hz
  exact eqOn_const_closure_of_laplacian_nonneg_of_isMaxOn
    (isOpen_euclidFluidDomain hη) hz₀ (isPreconnected_euclidFluidDomain hη hd)
    (hcl ▸ hcont) hcd hlap (hcl ▸ hmax) (hcl.symm ▸ hz)

/-- Periodic maximum principle for subharmonic functions: a horizontally $L$-periodic continuous
function on $\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$ that is $C^2$ and subharmonic on
$\Omega_{\mathrm{fluid}}(d, \eta)$ attains its global maximum over
$\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$ on either the flat bed $y = -d$ or the free surface
$y = \eta(x)$. -/
theorem exists_max_on_horizontal_boundary {d L : ℝ} {η : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin 2) → ℝ} (hL : 0 < L) (hη : Continuous η)
    (hη_per : Function.Periodic η L) (hd : ∀ x, -d < η x)
    (hcont : ContinuousOn K (closedEuclidFluidDomain d η))
    (hcd : ∀ z ∈ euclidFluidDomain d η, ContDiffAt ℝ 2 K z)
    (hlap : ∀ z ∈ euclidFluidDomain d η, 0 ≤ Δ K z)
    (hper : ∀ x y, K (planarPoint (x + L) y) = K (planarPoint x y)) :
    ∃ x₀ : ℝ,
      (∀ z ∈ closedEuclidFluidDomain d η, K z ≤ K (planarPoint x₀ (-d))) ∨
      (∀ z ∈ closedEuclidFluidDomain d η, K z ≤ K (planarPoint x₀ (η x₀))) := by
  obtain ⟨z₀, hz₀_cl, hz₀_max⟩ := exists_global_max_of_periodic hL hη hη_per hd hcont hper
  rcases eq_or_lt_of_le hz₀_cl.1 with hbed | hy_gt
  · refine ⟨z₀ 0, Or.inl fun z hz ↦ ?_⟩
    rw [hbed, planarPoint_coords]; exact isMaxOn_iff.mp hz₀_max z hz
  · rcases eq_or_lt_of_le hz₀_cl.2 with hsurf | hy_lt
    · refine ⟨z₀ 0, Or.inr fun z hz ↦ ?_⟩
      rw [← hsurf, planarPoint_coords]; exact isMaxOn_iff.mp hz₀_max z hz
    · have hcst := eq_on_closedEuclidFluidDomain_of_isMaxOn_interior hη hd hcont hcd hlap
        ⟨hy_gt, hy_lt⟩ hz₀_max
      exact ⟨0, Or.inl fun z hz ↦ by rw [hcst z hz, hcst (planarPoint 0 (-d)) ⟨le_rfl, (hd 0).le⟩]⟩

/-- Strict interior and flat-bed positivity of periodic superharmonic pressure fields: if
$W \in C^1(\mathbb{R}^2) \cap C^2(\Omega_{\mathrm{fluid}}(d, \eta))$ is horizontally $L$-periodic
and superharmonic ($\Delta W \le 0$) on $\Omega_{\mathrm{fluid}}(d, \eta)$ with $W(x, \eta(x)) = 0$
and $\partial_y W(x, -d) < 0$ for all $x \in \mathbb{R}$, then $W > 0$ throughout both
$\Omega_{\mathrm{fluid}}(d, \eta)$ and the flat bed $y = -d$. -/
theorem pos_on_fluidDomain_and_bed {d L : ℝ} {η : ℝ → ℝ} {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hL : 0 < L) (hη : Continuous η) (hη_per : Function.Periodic η L) (hd : ∀ x, -d < η x)
    (hW1 : ContDiff ℝ 1 W) (hW2 : ∀ z ∈ euclidFluidDomain d η, ContDiffAt ℝ 2 W z)
    (hlap : ∀ z ∈ euclidFluidDomain d η, Δ W z ≤ 0)
    (hper : ∀ x y, W (planarPoint (x + L) y) = W (planarPoint x y))
    (hsurf : ∀ x, W (planarPoint x (η x)) = 0)
    (hbed_deriv : ∀ x, fderiv ℝ W (planarPoint x (-d)) (planarPoint 0 1) < 0) :
    (∀ z ∈ euclidFluidDomain d η, 0 < W z) ∧ (∀ x : ℝ, 0 < W (planarPoint x (-d))) := by
  obtain ⟨z₀, hz₀_cl, hz₀_max_neg⟩ := exists_global_max_of_periodic (K := -W) hL hη hη_per hd
    hW1.continuous.neg.continuousOn (fun x y ↦ by simp [hper x y])
  have hz₀_min : IsMinOn W (closedEuclidFluidDomain d η) z₀ := isMinOn_iff.mpr fun z hz ↦ by
      have h := isMaxOn_iff.mp hz₀_max_neg z hz; simp only [Pi.neg_apply] at h; linarith
  have hnot_bed : ∀ z ∈ closedEuclidFluidDomain d η,
      IsMinOn W (closedEuclidFluidDomain d η) z → z 1 ≠ -d := by
    intro z _ hz_min hzeq
    have hz_pt : planarPoint (z 0) (-d) = z := by rw [← hzeq, planarPoint_coords]
    have hd_at : HasDerivAt (fun t ↦ W (planarPoint (z 0) t))
        (fderiv ℝ W (planarPoint (z 0) (-d)) (planarPoint 0 1)) (-d) :=
      (hW1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (-d)
        (hasDerivAt_planarPoint (hasDerivAt_const (-d) (z 0)) (hasDerivAt_id (-d)))
    have hge : 0 ≤ fderiv ℝ W (planarPoint (z 0) (-d)) (planarPoint 0 1) :=
      ge_of_tendsto hd_at.tendsto_slope_zero_right (by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (hd (z 0)))] with s hs
        have hmem : planarPoint (z 0) (-d + s) ∈ closedEuclidFluidDomain d η := by
          rw [mem_closedEuclidFluidDomain, planarPoint_zero, planarPoint_one]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [hz_pt, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hs.1.le) (sub_nonneg.mpr (isMinOn_iff.mp hz_min _ hmem)))
    linarith [hbed_deriv (z 0)]
  have hnot_int : ∀ z ∈ euclidFluidDomain d η, ¬ IsMinOn W (closedEuclidFluidDomain d η) z := by
    intro z hz_int hz_min
    have hcl := closure_euclidFluidDomain_eq_closedEuclidFluidDomain hη hd
    have hcst := eqOn_const_closure_of_laplacian_nonpos_of_isMinOn
      (isOpen_euclidFluidDomain hη) hz_int (isPreconnected_euclidFluidDomain hη hd)
      (hcl ▸ hW1.continuous.continuousOn) hW2 hlap (hcl ▸ hz_min)
    have hb_mem : planarPoint 0 (-d) ∈ closure (euclidFluidDomain d η) := by
      rw [hcl]; exact ⟨le_rfl, (hd 0).le⟩
    have hconst_bed : IsMinOn W (closedEuclidFluidDomain d η) (planarPoint 0 (-d)) :=
      isMinOn_iff.mpr fun w hw ↦ by
        have hw_mem : w ∈ closure (euclidFluidDomain d η) := by rwa [hcl]
        have hw' := hcst hw_mem; have hb' := hcst hb_mem
        simp only [Function.const_apply] at hw' hb'; linarith
    exact hnot_bed (planarPoint 0 (-d)) ⟨le_rfl, (hd 0).le⟩ hconst_bed rfl
  have hz₀_val : W z₀ = 0 := by
    rcases eq_or_lt_of_le hz₀_cl.1 with hbed | hy_gt
    · exact absurd hbed.symm (hnot_bed z₀ hz₀_cl hz₀_min)
    · rcases eq_or_lt_of_le hz₀_cl.2 with hsurf_eq | hy_lt
      · have hz_pt : planarPoint (z₀ 0) (η (z₀ 0)) = z₀ := by rw [← hsurf_eq, planarPoint_coords]
        rw [← hz_pt, hsurf (z₀ 0)]
      · exact absurd hz₀_min (hnot_int z₀ ⟨hy_gt, hy_lt⟩)
  have hnonneg : ∀ z ∈ closedEuclidFluidDomain d η, 0 ≤ W z :=
    fun z hz ↦ hz₀_val ▸ isMinOn_iff.mp hz₀_min z hz
  exact ⟨fun z hz ↦ lt_of_le_of_ne
      (hnonneg z (euclidFluidDomain_subset_closedEuclidFluidDomain d η hz))
      fun hzero ↦ hnot_int z hz (isMinOn_iff.mpr fun w hw ↦ hzero.symm ▸ hnonneg w hw),
    fun x ↦ lt_of_le_of_ne (hnonneg _ ⟨le_rfl, (hd x).le⟩)
      fun hzero ↦ hnot_bed _ ⟨le_rfl, (hd x).le⟩
        (isMinOn_iff.mpr fun w hw ↦ hzero.symm ▸ hnonneg w hw) rfl⟩

private lemma pos_of_hasDerivAt_pos_Ioo {φ : ℝ → ℝ} {φ' R : ℝ} (hR : 0 < R)
    (h0 : φ 0 = 0) (hd : HasDerivAt φ φ' 0) (hpos : ∀ s ∈ Ioo (0 : ℝ) R, 0 < φ s) : 0 ≤ φ' := by
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  rw [zero_add, h0, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs.1.le) (hpos s hs).le

private lemma hasDerivAt_inward_surface_gap {η : ℝ → ℝ} {x₀ e0 e1 : ℝ}
    (hη : DifferentiableAt ℝ η x₀) :
    HasDerivAt (fun s : ℝ ↦ η (x₀ - s * e0) - (η x₀ - s * e1)) (-deriv η x₀ * e0 + e1) 0 := by
  have hx : HasDerivAt (fun s : ℝ ↦ x₀ - s * e0) (0 - 1 * e0) 0 :=
    HasDerivAt.sub (hasDerivAt_const (0 : ℝ) x₀) ((hasDerivAt_id (0 : ℝ)).mul_const e0)
  have hη0 : HasDerivAt η (deriv η x₀) (x₀ - 0 * e0) := by
    rw [zero_mul, sub_zero]; exact hη.hasDerivAt
  have hy : HasDerivAt (fun s : ℝ ↦ η x₀ - s * e1) (0 - 1 * e1) 0 :=
    HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (η x₀)) ((hasDerivAt_id (0 : ℝ)).mul_const e1)
  have hraw := (hη0.comp (0 : ℝ) hx).sub hy
  have hval : -deriv η x₀ * e0 + e1 = deriv η x₀ * (0 - 1 * e0) - (0 - 1 * e1) := by ring
  rwa [hval]

/-- Geometric identification of the outward unit normal of an interior ball
$B_R(z_c) \subseteq \Omega_{\mathrm{fluid}}(d, \eta)$ touching a differentiable free surface
$y = \eta(x)$ at $z_0 = (x_0, \eta(x_0)) = z_c + R e$: necessarily
$e = \nu_{\mathrm{surf}}(\eta, x_0)$. -/
theorem touching_ball_normal_eq_surfaceNormal {d R x₀ : ℝ} {η : ℝ → ℝ}
    {zc e : EuclideanSpace ℝ (Fin 2)} (hR : 0 < R) (he : ‖e‖ = 1)
    (hη : DifferentiableAt ℝ η x₀) (hball : ball zc R ⊆ euclidFluidDomain d η)
    (hz₀ : planarPoint x₀ (η x₀) = zc + R • e) : e = surfaceNormal η x₀ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarPoint (x₀ + t) (η (x₀ + t))
  have hγ0 : γ 0 = zc + R • e := by simp [γ, hz₀]
  have hmin : IsLocalMin (fun t ↦ ‖γ t - zc‖ ^ 2) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_; dsimp only
    rw [hγ0, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR, he, mul_one]
    by_contra hlt; push Not at hlt
    have hmem : γ t ∈ ball zc R := by
      rw [mem_ball, dist_eq_norm]; nlinarith [norm_nonneg (γ t - zc)]
    have hlt_η := (hball hmem).2; simp [γ] at hlt_η
  have hγ_deriv : HasDerivAt (fun t ↦ γ t - zc) (planarPoint 1 (deriv η x₀)) 0 := by
    have hx : HasDerivAt (fun t : ℝ ↦ x₀ + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add x₀
    have hy : HasDerivAt (fun t : ℝ ↦ η (x₀ + t)) (deriv η x₀ * 1) 0 :=
      (by simpa using hη.hasDerivAt : HasDerivAt η (deriv η x₀) (x₀ + 0)).comp 0 hx
    rw [mul_one] at hy; simpa using (hasDerivAt_planarPoint hx hy).sub_const zc
  have hcrit := IsLocalMin.hasDerivAt_eq_zero hmin hγ_deriv.norm_sq
  have hortho : e 0 + e 1 * deriv η x₀ = 0 := by
    rw [hγ0, add_sub_cancel_left, real_inner_smul_left] at hcrit
    have hinner : ⟪e, planarPoint 1 (deriv η x₀)⟫_ℝ = e 0 + e 1 * deriv η x₀ := by
      rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]
    rw [hinner] at hcrit; nlinarith
  have he_norm : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Fin.sum_univ_two] using h1
  have he1_pos : 0 < e 1 := by
    have hin : ∀ s ∈ Ioo (0 : ℝ) R, 0 < η (x₀ - s * e 0) - (η x₀ - s * e 1) := by
      intro s hs
      have hmem : planarPoint x₀ (η x₀) - s • e ∈ ball zc R := by
        rw [mem_ball, dist_eq_norm, hz₀]
        have hsub : zc + R • e - s • e - zc = (R - s) • e := by rw [sub_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos (by linarith [hs.2])]
        linarith [hs.1]
      have h := (hball hmem).2
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planarPoint_zero,
        planarPoint_one] at h; linarith
    have hnonneg := pos_of_hasDerivAt_pos_Ioo hR (by simp) (hasDerivAt_inward_surface_gap hη) hin
    have he0_eq : e 0 = -deriv η x₀ * e 1 := by linarith
    rw [he0_eq] at hnonneg he_norm
    have he1_nonneg : 0 ≤ e 1 := by nlinarith [sq_nonneg (deriv η x₀)]
    exact lt_of_le_of_ne he1_nonneg (fun h0 ↦ by rw [← h0] at he_norm; norm_num at he_norm)
  have he0_eq : e 0 = -deriv η x₀ * e 1 := by linarith
  have hden_pos : 0 < 1 + deriv η x₀ ^ 2 := by positivity
  have he1_sq : e 1 ^ 2 = 1 / (1 + deriv η x₀ ^ 2) :=
    (eq_div_iff hden_pos.ne').mpr (by rw [he0_eq] at he_norm; linarith)
  have he1_val : e 1 = 1 / Real.sqrt (1 + deriv η x₀ ^ 2) := by
    have hsq2 : (1 / Real.sqrt (1 + deriv η x₀ ^ 2)) ^ 2 = e 1 ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hden_pos.le, he1_sq]
    have hpos_rhs : 0 < 1 / Real.sqrt (1 + deriv η x₀ ^ 2) := by positivity
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq2]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, surfaceNormal_zero, he0_eq, he1_val]; ring
  · simp only [Fin.mk_one, Fin.isValue, surfaceNormal_one, he1_val]

private lemma fderiv_surfaceNormal_eq_sqrt_mul_partialY {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    {η : ℝ → ℝ} {x₀ : ℝ} (hW : DifferentiableAt ℝ W (planarPoint x₀ (η x₀)))
    (hη : DifferentiableAt ℝ η x₀) (hsurf : ∀ x, W (planarPoint x (η x)) = 0) :
    fderiv ℝ W (planarPoint x₀ (η x₀)) (surfaceNormal η x₀) =
      Real.sqrt (1 + deriv η x₀ ^ 2) *
        fderiv ℝ W (planarPoint x₀ (η x₀)) (planarPoint 0 1) := by
  set z₀ := planarPoint x₀ (η x₀)
  have hcomp := hW.hasFDerivAt.comp_hasDerivAt x₀
    (hasDerivAt_planarPoint (hasDerivAt_id x₀) hη.hasDerivAt)
  have hzero : HasDerivAt (fun x ↦ W (planarPoint x (η x))) 0 x₀ := by
    simpa only [funext hsurf] using hasDerivAt_const x₀ (0 : ℝ)
  have htan : fderiv ℝ W z₀ (planarPoint 1 (deriv η x₀)) = 0 := hcomp.unique hzero
  have hsplit_tan : planarPoint 1 (deriv η x₀) =
      planarPoint 1 0 + deriv η x₀ • planarPoint 0 1 := by ext i; fin_cases i <;> simp
  rw [hsplit_tan, map_add, map_smul, smul_eq_mul] at htan
  have hpos : 0 < 1 + deriv η x₀ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + deriv η x₀ ^ 2) := Real.sqrt_pos.mpr hpos
  have hsplit_nu : surfaceNormal η x₀ =
      (-deriv η x₀ / Real.sqrt (1 + deriv η x₀ ^ 2)) • planarPoint 1 0 +
        (1 / Real.sqrt (1 + deriv η x₀ ^ 2)) • planarPoint 0 1 := by ext i; fin_cases i <;> simp
  have hfx : fderiv ℝ W z₀ (planarPoint 1 0) =
      -deriv η x₀ * fderiv ℝ W z₀ (planarPoint 0 1) := by linarith
  rw [hsplit_nu, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfx]
  have hsq : Real.sqrt (1 + deriv η x₀ ^ 2) ^ 2 = 1 + deriv η x₀ ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hsqrt_pos.ne']
  linear_combination -fderiv ℝ W z₀ (planarPoint 0 1) * hsq

/-- Hopf boundary-point negativity and strict Rayleigh-Taylor stability for periodic superharmonic
pressure fields: at any free-surface point $z_0 = (x_0, \eta(x_0))$ admitting an interior touching
ball $B_R(z_c) \subseteq \Omega_{\mathrm{fluid}}(d, \eta)$ with $z_0 = z_c + R e$ ($\|e\| = 1$),
$D W(z_0)(e) < 0$, `SatisfiesRayleighTaylorAt W η x₀`, and $\partial_y W(x_0, \eta(x_0)) < 0$. -/
theorem rayleighTaylor_of_superharmonic_touching_ball {d L R x₀ : ℝ} {η : ℝ → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} {zc e : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hR : 0 < R) (he : ‖e‖ = 1) (hη : ContDiff ℝ 1 η)
    (hη_per : Function.Periodic η L) (hd : ∀ x, -d < η x)
    (hW1 : ContDiff ℝ 1 W) (hW2 : ∀ z ∈ euclidFluidDomain d η, ContDiffAt ℝ 2 W z)
    (hlap : ∀ z ∈ euclidFluidDomain d η, Δ W z ≤ 0)
    (hper : ∀ x y, W (planarPoint (x + L) y) = W (planarPoint x y))
    (hsurf : ∀ x, W (planarPoint x (η x)) = 0)
    (hbed_deriv : ∀ x, fderiv ℝ W (planarPoint x (-d)) (planarPoint 0 1) < 0)
    (hball : ball zc R ⊆ euclidFluidDomain d η)
    (hz₀ : planarPoint x₀ (η x₀) = zc + R • e) :
    fderiv ℝ W (planarPoint x₀ (η x₀)) e < 0 ∧ SatisfiesRayleighTaylorAt W η x₀ ∧
      fderiv ℝ W (planarPoint x₀ (η x₀)) (planarPoint 0 1) < 0 := by
  have hpos := pos_on_fluidDomain_and_bed hL hη.continuous hη_per hd hW1 hW2 hlap hper
    hsurf hbed_deriv
  have hcb_sub : closedBall zc R ⊆ closedEuclidFluidDomain d η := by
    rw [← closure_ball zc hR.ne',
      ← closure_euclidFluidDomain_eq_closedEuclidFluidDomain hη.continuous hd]
    exact closure_mono hball
  have hnonneg_cl : ∀ z ∈ closedEuclidFluidDomain d η, 0 ≤ W z := by
    have hcl_eq := closure_euclidFluidDomain_eq_closedEuclidFluidDomain hη.continuous hd
    have hle : EqOn (fun _ ↦ (0 : ℝ)) (fun z ↦ min 0 (W z)) (euclidFluidDomain d η) :=
      fun z hz ↦ (min_eq_left (hpos.1 z hz).le).symm
    have hcl_le := EqOn.of_subset_closure hle continuousOn_const
      (continuous_const.min hW1.continuous).continuousOn subset_closure Subset.rfl
    exact fun z hz ↦ min_eq_left_iff.mp (hcl_le (hcl_eq.symm ▸ hz)).symm
  have hW_z0 : W (zc + R • e) = 0 := by rw [← hz₀, hsurf x₀]
  have hhopf := fderiv_neg_of_laplacian_nonpos_of_gt_ball_of_ge_sphere hR he
    hW1.continuous.continuousOn (fun z hz ↦ hW2 z (hball hz))
    (hW1.differentiable one_ne_zero (zc + R • e)) (fun z hz ↦ hlap z (hball hz))
    (fun z hz ↦ by rw [hW_z0]; exact hpos.1 z (hball hz))
    (fun z hz ↦ by rw [hW_z0]; exact hnonneg_cl z (hcb_sub (sphere_subset_closedBall hz)))
  rw [← hz₀] at hhopf
  have he_eq := touching_ball_normal_eq_surfaceNormal hR he
    (hη.differentiable one_ne_zero x₀) hball hz₀
  have hrt : SatisfiesRayleighTaylorAt W η x₀ := by
    rw [satisfiesRayleighTaylorAt_iff, ← he_eq]; exact hhopf
  have hrel := fderiv_surfaceNormal_eq_sqrt_mul_partialY
    (hW1.differentiable one_ne_zero (planarPoint x₀ (η x₀)))
    (hη.differentiable one_ne_zero x₀) hsurf
  have hsqrt_pos : 0 < Real.sqrt (1 + deriv η x₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt' : fderiv ℝ W (planarPoint x₀ (η x₀)) (surfaceNormal η x₀) < 0 := hrt
  rw [hrel] at hrt'; exact ⟨hhopf, hrt, by nlinarith⟩

private lemma fderiv_modifiedPressure_bed_neg {d g p₀ Q x : ℝ} {γ η : ℝ → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Continuous η) (hd : ∀ x, -d < η x)
    (hΨ : ContDiff ℝ 3 Ψ) (hγ : ContDiff ℝ 1 γ)
    (hlap : ∀ z ∈ euclidFluidDomain d η, Δ Ψ z = -γ (Ψ z))
    (hΨ_bed : ∀ x, Ψ (planarPoint x (-d)) = -p₀)
    (hbed_cond : γ (-p₀) * fderiv ℝ Ψ (planarPoint x (-d)) (planarPoint 0 1) < g) :
    fderiv ℝ (modifiedPressure Ψ d g Q) (planarPoint x (-d)) (planarPoint 0 1) < 0 := by
  set zb := planarPoint x (-d); let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hfd2_b : ContDiffAt ℝ 2 (fderiv ℝ Ψ) zb :=
    (hΨ.contDiffAt (x := zb)).fderiv_right (m := 2) (by norm_num)
  have hb0 : b 0 = planarPoint 1 0 := by ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = planarPoint 0 1 := by ext i; fin_cases i <;> simp [b]
  have hdx_zero : ∀ x', fderiv ℝ Ψ (planarPoint x' (-d)) (b 0) = 0 := by
    intro x'; rw [hb0]
    have hcomp := (hΨ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt x'
      (hasDerivAt_planarPoint (hasDerivAt_id x') (hasDerivAt_const x' (-d)))
    have hcst : HasDerivAt (fun s ↦ Ψ (planarPoint s (-d))) 0 x' := by
      simpa only [funext hΨ_bed] using hasDerivAt_const x' (-p₀)
    exact hcomp.unique hcst
  have hdxx_zero : fderiv ℝ (fderiv ℝ Ψ) zb (b 0) (b 0) = 0 := by
    let ev0 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b 0)
    have hcomp := (ev0.hasFDerivAt.comp zb
      (hfd2_b.differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt x
      (hasDerivAt_planarPoint (hasDerivAt_id x) (hasDerivAt_const x (-d)))
    have hfn0 : (fun s ↦ ev0 (fderiv ℝ Ψ (planarPoint s (-d)))) = fun _ ↦ 0 := funext hdx_zero
    have hcst : HasDerivAt (fun s ↦ ev0 (fderiv ℝ Ψ (planarPoint s (-d)))) 0 x := by
      rw [hfn0]; exact hasDerivAt_const x 0
    simpa [ev0, zb, ← hb0] using hcomp.unique hcst
  have hlap_b : Δ Ψ zb = -γ (-p₀) := by
    have hcl := closure_euclidFluidDomain_eq_closedEuclidFluidDomain hη hd
    have hlap_open : EqOn (Δ Ψ) (fun z ↦ -γ (Ψ z)) (euclidFluidDomain d η) := hlap
    have heq_cl := EqOn.of_subset_closure hlap_open
      (hΨ.of_le (by norm_num)).continuous_laplacian.continuousOn
      (hγ.continuous.comp hΨ.continuous).neg.continuousOn subset_closure Subset.rfl
    have hzb_cl : zb ∈ closure (euclidFluidDomain d η) := by rw [hcl]; exact ⟨le_rfl, (hd x).le⟩
    simpa [zb, hΨ_bed x] using heq_cl hzb_cl
  have hdyy : fderiv ℝ (fderiv ℝ Ψ) zb (b 1) (b 1) = -γ (-p₀) := by
    have htr := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis Ψ b) zb
    rw [Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at htr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htr
    linarith [hlap_b, hdxx_zero]
  let L : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfd_grad := L.hasFDerivAt.comp zb (hfd2_b.differentiableAt two_ne_zero).hasFDerivAt
  have hkin_deriv : HasFDerivAt (fun w ↦ (2 : ℝ)⁻¹ * ‖∇ Ψ w‖ ^ 2)
      ((2 : ℝ)⁻¹ • ((2 • innerSL ℝ (∇ Ψ zb)).comp (L.comp (fderiv ℝ (fderiv ℝ Ψ) zb)))) zb :=
    ((hasStrictFDerivAt_norm_sq (∇ Ψ zb)).hasFDerivAt.comp zb hfd_grad).const_mul (2 : ℝ)⁻¹
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hgrav_deriv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ g * (p1 w + d))
      (g • p1) zb := (p1.hasFDerivAt.add_const d).const_mul g
  let W_alt : EuclideanSpace ℝ (Fin 2) → ℝ :=
    ((fun _ ↦ Q / 2) - fun w ↦ (2 : ℝ)⁻¹ * ‖∇ Ψ w‖ ^ 2) - fun w ↦ g * (p1 w + d)
  have hW_eq : modifiedPressure Ψ d g Q = W_alt := by
    ext w; simp [W_alt, modifiedPressure_apply, p1, div_eq_inv_mul]
  have hW_fderiv : HasFDerivAt W_alt
      ((0 - (2 : ℝ)⁻¹ • ((2 • innerSL ℝ (∇ Ψ zb)).comp (L.comp (fderiv ℝ (fderiv ℝ Ψ) zb)))) -
        g • p1) zb :=
    HasFDerivAt.sub (HasFDerivAt.sub (hasFDerivAt_const (Q / 2) zb) hkin_deriv) hgrav_deriv
  rw [hW_eq, hW_fderiv.fderiv]
  simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hp1_val : p1 (planarPoint 0 1) = 1 := rfl
  have hinner_val : ⟪∇ Ψ zb, L (fderiv ℝ (fderiv ℝ Ψ) zb (planarPoint 0 1))⟫_ℝ =
      -γ (-p₀) * fderiv ℝ Ψ zb (planarPoint 0 1) := by
    rw [← b.sum_inner_mul_inner (∇ Ψ zb), Fin.sum_univ_two]
    have h0 : ⟪∇ Ψ zb, b 0⟫_ℝ = 0 := by rw [inner_gradient_left]; exact hdx_zero x
    have h1 : ⟪∇ Ψ zb, b 1⟫_ℝ = fderiv ℝ Ψ zb (planarPoint 0 1) := by rw [inner_gradient_left, hb1]
    have hL1 : ⟪b 1, L (fderiv ℝ (fderiv ℝ Ψ) zb (planarPoint 0 1))⟫_ℝ = -γ (-p₀) := by
      rw [real_inner_comm]
      change ⟪(toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (fderiv ℝ (fderiv ℝ Ψ) zb (planarPoint 0 1)), b 1⟫_ℝ = -γ (-p₀)
      rw [← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply, ← hb1, hdyy]
    rw [h0, zero_mul, zero_add, h1, hL1]; ring
  rw [hp1_val, hinner_val]; linarith [hbed_cond]

/-- Physical pressure positivity and strict Rayleigh-Taylor stability for periodic $C^3$ rotational
waves satisfying $\gamma \le 0$, $\gamma' \le 0$, $\Psi \ge 0$ on
$\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$, and $\gamma(-p_0)\,\partial_y \Psi(x, -d) < g$ on
the flat bed. -/
theorem euclidStreamPressure_pos_and_rayleighTaylor {d g p₀ Q L R x₀ : ℝ}
    {γ Γ : ℝ → ℝ} {η : ℝ → ℝ} {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {zc e : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hR : 0 < R) (he : ‖e‖ = 1)
    (hη : ContDiff ℝ 1 η) (hη_per : Function.Periodic η L) (hd : ∀ x, -d < η x)
    (hΨ : ContDiff ℝ 3 Ψ) (hγ : ContDiff ℝ 1 γ) (hΓ : ∀ s, HasDerivAt Γ (γ s) s)
    (hΨ_per : ∀ x y, Ψ (planarPoint (x + L) y) = Ψ (planarPoint x y))
    (hlap : ∀ z ∈ euclidFluidDomain d η, Δ Ψ z = -γ (Ψ z))
    (hΨ_surf : ∀ x, Ψ (planarPoint x (η x)) = 0)
    (hΨ_bed : ∀ x, Ψ (planarPoint x (-d)) = -p₀)
    (hbern : ∀ x, ‖∇ Ψ (planarPoint x (η x))‖ ^ 2 + 2 * g * (η x + d) = Q)
    (hΨ_nonneg : ∀ z ∈ closedEuclidFluidDomain d η, 0 ≤ Ψ z)
    (hγ_nonpos : ∀ s, γ s ≤ 0) (hγ'_nonpos : ∀ s, deriv γ s ≤ 0)
    (hbed_cond : ∀ x, γ (-p₀) * fderiv ℝ Ψ (planarPoint x (-d)) (planarPoint 0 1) < g)
    (hball : ball zc R ⊆ euclidFluidDomain d η)
    (hz₀ : planarPoint x₀ (η x₀) = zc + R • e) :
    (∀ z ∈ euclidFluidDomain d η, 0 < euclidStreamPressure Ψ Γ d g Q z) ∧
      (∀ x : ℝ, 0 < euclidStreamPressure Ψ Γ d g Q (planarPoint x (-d))) ∧
      SatisfiesRayleighTaylorAt (euclidStreamPressure Ψ Γ d g Q) η x₀ := by
  let W := modifiedPressure Ψ d g Q
  have hW1 : ContDiff ℝ 1 W := by
    have hgrad2 : ContDiff ℝ 2 (∇ Ψ) :=
      (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearEquiv.contDiff.comp
        (hΨ.fderiv_right (m := 2) (by norm_num))
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    exact ((contDiff_const.sub ((hgrad2.norm_sq ℝ).div_const 2)).sub
      (contDiff_const.mul (p1.contDiff.add contDiff_const))).of_le (by norm_num)
  have hW2 : ∀ z ∈ euclidFluidDomain d η, ContDiffAt ℝ 2 W z := fun z hz ↦
    ((contDiffOn_modifiedPressure (d := d) (g := g) (Q := Q)
      (isOpen_euclidFluidDomain hη.continuous) hΨ.contDiffOn) z hz).contDiffAt
      ((isOpen_euclidFluidDomain hη.continuous).mem_nhds hz)
  have hW_lap : ∀ z ∈ euclidFluidDomain d η, Δ W z ≤ 0 := fun z hz ↦
    laplacian_modifiedPressure_nonpos d g Q (isOpen_euclidFluidDomain hη.continuous)
      hΨ.contDiffOn hγ hlap hz (hγ'_nonpos (Ψ z))
  have hW_per : ∀ x y, W (planarPoint (x + L) y) = W (planarPoint x y) := by
    intro x y
    let τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z + planarPoint L 0
    have hΨ_shift : Ψ ∘ τ = Ψ := by
      ext z
      have hz : z + planarPoint L 0 = planarPoint (z 0 + L) (z 1) := by ext i; fin_cases i <;> simp
      change Ψ (z + planarPoint L 0) = Ψ z; rw [hz, hΨ_per (z 0) (z 1), planarPoint_coords]
    have hτ : HasFDerivAt τ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (planarPoint x y) :=
      HasFDerivAt.add_const (planarPoint L 0) (hasFDerivAt_id (x := planarPoint x y) (𝕜 := ℝ))
    have hd1 : HasFDerivAt (Ψ ∘ τ) (fderiv ℝ Ψ (planarPoint x y + planarPoint L 0))
        (planarPoint x y) := by
      simpa using (hΨ.differentiable (by norm_num) _).hasFDerivAt.comp (planarPoint x y) hτ
    have hpt : planarPoint x y + planarPoint L 0 = planarPoint (x + L) y := by
      ext i; fin_cases i <;> simp
    rw [hΨ_shift, hpt] at hd1
    have hgrad_eq : ∇ Ψ (planarPoint (x + L) y) = ∇ Ψ (planarPoint x y) :=
      congrArg (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm hd1.fderiv.symm
    simp [W, modifiedPressure_apply, hgrad_eq]
  have hW_surf : ∀ x, W (planarPoint x (η x)) = 0 := by
    intro x; have hb := hbern x; simp only [W, modifiedPressure_apply, planarPoint_one]; linarith
  have hW_bed_deriv : ∀ x, fderiv ℝ W (planarPoint x (-d)) (planarPoint 0 1) < 0 := fun x ↦
    fderiv_modifiedPressure_bed_neg hη.continuous hd hΨ hγ hlap hΨ_bed (hbed_cond x)
  have hW_pos := pos_on_fluidDomain_and_bed hL hη.continuous hη_per hd hW1 hW2 hW_lap
    hW_per hW_surf hW_bed_deriv
  have hW_rt := rayleighTaylor_of_superharmonic_touching_ball hL hR he hη hη_per hd
    hW1 hW2 hW_lap hW_per hW_surf hW_bed_deriv hball hz₀
  have hPW_ge : ∀ z ∈ closedEuclidFluidDomain d η, W z ≤ euclidStreamPressure Ψ Γ d g Q z := by
    intro z hz
    have hftc := integral_eq_sub_of_hasDerivAt (f := Γ) (f' := γ)
      (fun s _ ↦ hΓ s) (hγ.continuous.intervalIntegrable 0 (Ψ z))
    have hnonneg_neg : 0 ≤ ∫ s in (0 : ℝ)..(Ψ z), -γ s :=
      intervalIntegral.integral_nonneg (hΨ_nonneg z hz) (fun s _ ↦ neg_nonneg.mpr (hγ_nonpos s))
    rw [intervalIntegral.integral_neg] at hnonneg_neg
    rw [euclidStreamPressure_apply]; linarith
  refine ⟨fun z hz ↦ (hW_pos.1 z hz).trans_le
      (hPW_ge z (euclidFluidDomain_subset_closedEuclidFluidDomain d η hz)),
    fun x ↦ (hW_pos.2 x).trans_le (hPW_ge _ ⟨le_rfl, (hd x).le⟩), ?_⟩
  rw [satisfiesRayleighTaylorAt_iff]
  set z₀ := planarPoint x₀ (η x₀)
  have he_eq := touching_ball_normal_eq_surfaceNormal hR he
    (hη.differentiable one_ne_zero x₀) hball hz₀
  have hΨ_inward : fderiv ℝ Ψ z₀ (surfaceNormal η x₀) ≤ 0 := by
    rw [← he_eq]
    have hcurve : HasDerivAt (fun s : ℝ ↦ z₀ - s • e) (0 - (1 : ℝ) • e) 0 :=
      HasDerivAt.sub (hasDerivAt_const (0 : ℝ) z₀) ((hasDerivAt_id (0 : ℝ)).smul_const e)
    have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ z₀) (z₀ - (0 : ℝ) • e) := by
      rw [zero_smul, sub_zero]; exact (hΨ.differentiable (by norm_num) z₀).hasFDerivAt
    have hd_comp := hΨ0.comp_hasDerivAt (0 : ℝ) hcurve
    have hd_ray : HasDerivAt (fun s : ℝ ↦ Ψ (z₀ - s • e)) (-fderiv ℝ Ψ z₀ e) 0 := by
      have hval : -fderiv ℝ Ψ z₀ e = fderiv ℝ Ψ z₀ (0 - (1 : ℝ) • e) := by simp
      rw [hval]; exact hd_comp
    have hge : 0 ≤ -fderiv ℝ Ψ z₀ e := ge_of_tendsto hd_ray.tendsto_slope_zero_right (by
        filter_upwards [Ioo_mem_nhdsGT hR] with s hs
        have hmem : z₀ - s • e ∈ ball zc R := by
          rw [mem_ball, dist_eq_norm, hz₀]
          have hsub : zc + R • e - s • e - zc = (R - s) • e := by rw [sub_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos (by linarith [hs.2])]
          linarith [hs.1]
        have hpos_in := hΨ_nonneg _ (euclidFluidDomain_subset_closedEuclidFluidDomain d η
          (hball hmem))
        change 0 ≤ s⁻¹ • (Ψ (z₀ - (0 + s) • e) - Ψ (z₀ - (0 : ℝ) • e))
        rw [zero_add, zero_smul, sub_zero, hΨ_surf x₀, sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hs.1.le) hpos_in)
    linarith
  have hP_fderiv : HasFDerivAt (euclidStreamPressure Ψ Γ d g Q)
      (fderiv ℝ W z₀ - γ (Ψ z₀) • fderiv ℝ Ψ z₀) z₀ :=
    (HasFDerivAt.sub (hW1.differentiable one_ne_zero z₀).hasFDerivAt
      ((hΓ (Ψ z₀)).comp_hasFDerivAt z₀ (hΨ.differentiable (by norm_num) z₀).hasFDerivAt)).add_const
      (Γ 0)
  rw [hP_fderiv.fderiv, sub_apply, smul_apply, smul_eq_mul]
  have hrt_W : fderiv ℝ W z₀ (surfaceNormal η x₀) < 0 := hW_rt.2.1
  linarith [mul_nonneg_of_nonpos_of_nonpos (hγ_nonpos (Ψ z₀)) hΨ_inward]

/-- Irrotational specialization ($\gamma \equiv 0$, $\Gamma \equiv 0$, $0 < g$): every horizontally
$L$-periodic $C^3$ harmonic water wave has strictly positive pressure throughout
$\Omega_{\mathrm{fluid}}(d, \eta) \cup (\mathbb{R} \times \{-d\})$ and satisfies strict
Rayleigh-Taylor stability at every touching-ball free-surface point. -/
theorem irrotational_streamPressure_pos_and_rayleighTaylor {d g p₀ Q L R x₀ : ℝ}
    {η : ℝ → ℝ} {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {zc e : EuclideanSpace ℝ (Fin 2)}
    (hg : 0 < g) (hL : 0 < L) (hR : 0 < R) (he : ‖e‖ = 1)
    (hη : ContDiff ℝ 1 η) (hη_per : Function.Periodic η L) (hd : ∀ x, -d < η x)
    (hΨ : ContDiff ℝ 3 Ψ)
    (hΨ_per : ∀ x y, Ψ (planarPoint (x + L) y) = Ψ (planarPoint x y))
    (hlap : ∀ z ∈ euclidFluidDomain d η, Δ Ψ z = 0)
    (hΨ_surf : ∀ x, Ψ (planarPoint x (η x)) = 0)
    (hΨ_bed : ∀ x, Ψ (planarPoint x (-d)) = -p₀)
    (hbern : ∀ x, ‖∇ Ψ (planarPoint x (η x))‖ ^ 2 + 2 * g * (η x + d) = Q)
    (hΨ_nonneg : ∀ z ∈ closedEuclidFluidDomain d η, 0 ≤ Ψ z)
    (hball : ball zc R ⊆ euclidFluidDomain d η)
    (hz₀ : planarPoint x₀ (η x₀) = zc + R • e) :
    (∀ z ∈ euclidFluidDomain d η, 0 < euclidStreamPressure Ψ (fun _ ↦ 0) d g Q z) ∧
      (∀ x : ℝ, 0 < euclidStreamPressure Ψ (fun _ ↦ 0) d g Q (planarPoint x (-d))) ∧
      SatisfiesRayleighTaylorAt (euclidStreamPressure Ψ (fun _ ↦ 0) d g Q) η x₀ :=
  euclidStreamPressure_pos_and_rayleighTaylor hL hR he hη hη_per hd hΨ contDiff_const
    (fun s ↦ hasDerivAt_const s (0 : ℝ)) hΨ_per (fun z hz ↦ by simp [hlap z hz])
    hΨ_surf hΨ_bed hbern hΨ_nonneg (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by linarith)
    hball hz₀
end PeriodicExtremumAndRayleighTaylor

/-! ### Non-vacuity and separating witnesses -/

section Witnesses
/-- Explicit uniform Euclidean stream function $\Psi_{\mathrm{unif}}(z) = -z_1$ on
`EuclideanSpace ℝ (Fin 2)` for a periodic uniform flow over $d = 1$ with flat surface
$\eta \equiv 0$. -/
def uniformEuclidStream (z : EuclideanSpace ℝ (Fin 2)) : ℝ := -z 1

/-- Definitional function formula for `uniformEuclidStream`. -/
lemma uniformEuclidStream_def :
    uniformEuclidStream = fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 1 := rfl

/-- Pointwise evaluation of `uniformEuclidStream`. -/
@[simp, grind =] lemma uniformEuclidStream_apply (z : EuclideanSpace ℝ (Fin 2)) :
    uniformEuclidStream z = -z 1 := rfl

private lemma hasGradientAt_uniformEuclidStream (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt uniformEuclidStream (planarPoint 0 (-1)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hdual : toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarPoint 0 (-1)) = -p1 := by
    ext w; rw [toDual_apply_apply, neg_apply, PiLp.inner_apply]; simp [p1, Fin.sum_univ_two]
  rw [hdual]; exact p1.hasFDerivAt.neg

/-- Positive non-vacuity witness: the uniform periodic water wave ($d = 1$, $g = 1$, $p_0 = -1$,
$Q = 3$, $L = 1$, $\eta \equiv 0$, $\Psi(z) = -z_1$) has strictly positive interior/bed pressure
and satisfies `SatisfiesRayleighTaylorAt` at $x_0 = 0$. -/
theorem satisfiesRayleighTaylorAt_uniformEuclidStream :
    (∀ z ∈ euclidFluidDomain 1 (fun _ ↦ 0),
        0 < euclidStreamPressure uniformEuclidStream (fun _ ↦ 0) 1 1 3 z) ∧ (∀ x : ℝ,
        0 < euclidStreamPressure uniformEuclidStream (fun _ ↦ 0) 1 1 3 (planarPoint x (-1))) ∧
      SatisfiesRayleighTaylorAt
        (euclidStreamPressure uniformEuclidStream (fun _ ↦ 0) 1 1 3) (fun _ ↦ 0) 0 := by
  have hΨ_smooth : ContDiff ℝ 3 uniformEuclidStream :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.neg
  have hlap0 : ∀ z ∈ euclidFluidDomain 1 (fun _ ↦ 0), Δ uniformEuclidStream z = 0 :=
    fun z _ ↦ laplacian_neg_proj_one z
  have hgrad_norm : ∀ z, ‖∇ uniformEuclidStream z‖ ^ 2 = 1 := fun z ↦ by
    rw [(hasGradientAt_uniformEuclidStream z).gradient, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hball : ball (planarPoint 0 (-1 / 2)) (1 / 2) ⊆ euclidFluidDomain 1 (fun _ ↦ 0) := by
    intro z hz; rw [mem_ball, dist_eq_norm] at hz
    have h1 : ‖z - planarPoint 0 (-1 / 2)‖ ^ 2 < (1 / 2) ^ 2 := by
      nlinarith [norm_nonneg (z - planarPoint 0 (-1 / 2))]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, planarPoint_zero, planarPoint_one,
      Real.norm_eq_abs, sq_abs] at h1
    have h2 : (z 1 - -1 / 2) ^ 2 < (1 / 2) ^ 2 := by nlinarith [sq_nonneg (z 0 - 0)]
    exact ⟨by nlinarith, by nlinarith⟩
  have hz0 : planarPoint 0 0 = planarPoint 0 (-1 / 2) + (1 / 2 : ℝ) • planarPoint 0 1 := by
    ext i; fin_cases i
    · simp
    · simp; norm_num
  have he1 : ‖planarPoint 0 1‖ = 1 := by
    have hsq : ‖planarPoint 0 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (planarPoint 0 1)]
  exact irrotational_streamPressure_pos_and_rayleighTaylor (p₀ := -1)
    one_pos one_pos (by norm_num) he1 contDiff_const (fun _ ↦ rfl) (fun _ ↦ by norm_num)
    hΨ_smooth (fun _ _ ↦ rfl) hlap0 (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by rw [hgrad_norm]; norm_num) (fun z hz ↦ by simp; linarith [hz.2]) hball hz0

/-- Separating negative witness: under inverted gravity ($g = -1$), the hydrostatic pressure field
$P_{\mathrm{inv}}(z) = z_1$ violates `SatisfiesRayleighTaylorAt` at $\eta \equiv 0$. -/
theorem not_satisfiesRayleighTaylorAt_inverted_gravity :
    ¬ SatisfiesRayleighTaylorAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (fun _ ↦ 0) 0 := by
  rw [satisfiesRayleighTaylorAt_iff]
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) = p1 := rfl
  rw [heq, p1.fderiv]; simp [p1, surfaceNormal_one]
end Witnesses
end WaterWave
end
