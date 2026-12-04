/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff

import TauCeti.Analysis.Sobolev.Poincare.Slab

/-!
# Renormalized $p$-Laplace Potential Theory: Capacity Helpers and Pointwise Estimates

Auxiliary capacity-decomposition lemmas, unconditional zero-measure uniqueness, bilateral Wolff
potential bounds for radial torsion, and pointwise regularity counterexamples for quasilinear
renormalized $p$-Laplace equations ($1 < p \le N$) on bounded open domains
$\Omega \subseteq \mathbb{R}^N$.

## Main declarations

* `PaperLib.Analysis.PDE.RenormalizedPotential.isCapacityDecomp_addDensity_left` and
`PaperLib.Analysis.PDE.RenormalizedPotential.abs_setIntegral_fderiv_g_le_of_isSignedCapacityDecomp`
  establish left-addition of nonnegative $L^1(\Omega)$ densities and uniform $C_c^1(\Omega)$
  divergence bounds for capacity decompositions.
* `PaperLib.Analysis.PDE.RenormalizedPotential.ae_eq_zero_of_isRenormalizedPLaplaceSol_zero`:
  unconditional zero-measure uniqueness ($v = 0$ a.e. on $\Omega$) for renormalized $p$-Laplace
  solutions with $\mu = 0$.
* `PaperLib.Analysis.PDE.RenormalizedPotential.kilpelainenMaly_base_radialTorsion`:
  bilateral truncated Wolff potential bound for the radial torsion profile on $B_R(0)$ ($p = 2$,
  $N \ge 2$).
* `PaperLib.Analysis.PDE.RenormalizedPotential.relSobolevCapacity_singleton_zero_unitBallR3`:
  vanishing of the relative Sobolev $2$-capacity of $\{0\}$ in $B_1(0) \subseteq \mathbb{R}^3$.
* `PaperLib.Analysis.PDE.RenormalizedPotential.kilpelainenMaly_sharp_pointwise_without_essLiminf`:
  sharpness of the essential lower semicontinuous representative $\mathrm{ess}\,\liminf_{\Omega} u$
  in the pointwise bilateral Wolff potential estimate.

## References

* L. Boccardo, T. Gallouët & L. Orsina, *Existence and uniqueness of entropy solutions for
  nonlinear elliptic equations with measure data*, Ann. Inst. H. Poincaré C Anal. Non Linéaire 13
  (1996), 539–551.
* G. Dal Maso, F. Murat, L. Orsina & A. Prignet, *Renormalized solutions of elliptic equations
  with general measure data*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 28 (1999), 741–808.
* T. Kilpeläinen & J. Malý, *The Wiener test and potential estimates for quasilinear elliptic
  equations*, Acta Math. 172 (1994), 137–161.
* N. C. Phuc & I. E. Verbitsky, *Quasilinear and Hessian equations of Lane–Emden type*, Ann. of
  Math. (2) 168 (2008), 859–914.
-/

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.PDE.RenormalizedPotential

private lemma norm_gradient_eq_norm_fderiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (u : F → ℝ) (x : F) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-! ### 1. Capacity Decomposition Helpers -/

section CapacityHelpers

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ : Measure (EuclideanSpace ℝ (Fin N))}

/-- Left-adding a nonnegative $L^1(\Omega)$ density preserves a $p$-capacity decomposition on a
bounded measurable set $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $p \ge 1$). -/
public theorem isCapacityDecomp_addDensity_left [NeZero N] (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) {μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hd : IsCapacityDecomp p Ω μ μ₀ μs f g) (hh_int : IntegrableOn h Ω volume)
    (hh_nn : 0 ≤ᵐ[volume.restrict Ω] h) :
    IsCapacityDecomp p Ω ((volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω + μ)
      (μ₀ + (volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω) μs (f + h) g := by
  have hd' := isCapacityDecomp_iff.mp (hd.addDensity hp hΩm hΩb hh_int hh_nn)
  refine isCapacityDecomp_iff.mpr
    ⟨?_, hd'.2.1, hd'.2.2.1, hd'.2.2.2.1, hd'.2.2.2.2.1, hd'.2.2.2.2.2⟩
  rw [Measure.restrict_add, Measure.restrict_restrict hΩm, inter_self, add_comm]
  simpa [Measure.restrict_add, Measure.restrict_restrict hΩm, inter_self] using hd'.1

/-- Uniform distributional divergence bound for the vector-field component $g$ of a signed
$p$-capacity decomposition against $C^1_c(\Omega)$ test functions with $|\varphi| \le 1$. -/
public theorem abs_setIntegral_fderiv_g_le_of_isSignedCapacityDecomp
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hd : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_tsub : tsupport φ ⊆ Ω) (hφ_le : ∀ x, |φ x| ≤ 1) :
    |∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume| ≤
      (μ₀Pos.restrict Ω).real univ + (μ₀Neg.restrict Ω).real univ + ∫ x in Ω, |f x| ∂volume := by
  rcases isSignedCapacityDecomp_iff.mp hd with
    ⟨hfin_p, hfin_n, _, _, _, _, _, _, _, hf_int, _, hdiv⟩
  have hint_fφ : IntegrableOn (fun x ↦ f x * φ x) Ω volume :=
    hf_int.norm.mono'
      (hf_int.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hφ_le x))
  have hle_m : ∀ (η : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasure (η.restrict Ω) →
      |∫ x in Ω, φ x ∂η| ≤ (η.restrict Ω).real univ := fun η hfin ↦ by
    have : IsFiniteMeasure (η.restrict Ω) := hfin
    have hint_φ : IntegrableOn φ Ω η :=
      Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ Real.norm_eq_abs (φ x) ▸ hφ_le x)
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hint_φ.abs (integrable_const 1) hφ_le).trans_eq (by simp [Measure.real]))
  have hle_f : |∫ x in Ω, f x * φ x ∂volume| ≤ ∫ x in Ω, |f x| ∂volume :=
    abs_integral_le_integral_abs.trans (integral_mono hint_fφ.abs hf_int.abs fun x ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφ_le x))
  have hid := hdiv φ hφ_cd hφ_supp hφ_tsub
  rw [show ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume =
      (∫ x in Ω, φ x ∂μ₀Pos) - (∫ x in Ω, φ x ∂μ₀Neg) - ∫ x in Ω, f x * φ x ∂volume by linarith]
  exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
    (add_le_add (add_le_add (hle_m μ₀Pos hfin_p) (hle_m μ₀Neg hfin_n)) hle_f))

end CapacityHelpers

/-! ### 2. Radial Torsion, Capacity Nullity, and Pointwise Regularity -/

section PointwiseWolffAndCapacity

variable {N : ℕ}

private lemma infDist_ball_compl_eq_frontier [NeZero N] {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) :
    Metric.infDist x (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ =
      Metric.infDist x (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) := by
  have hsub : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) ⊆
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ := fun z hz ↦ by
    rw [frontier_ball 0 hR.ne', Metric.mem_sphere, dist_zero_right] at hz
    simp [Metric.mem_ball, hz]
  let e : EuclideanSpace ℝ (Fin N) :=
    if x = 0 then EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1 else ‖x‖⁻¹ • x
  have ⟨he_n, hxe⟩ : ‖e‖ = 1 ∧ ‖x‖ • e = x := by
    dsimp only [e]; split_ifs with hx0
    · simp [hx0]
    · exact ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)],
        by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]⟩
  have hz_fr : R • e ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
    rw [frontier_ball 0 hR.ne', Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, he_n, mul_one]
  refine le_antisymm (Metric.infDist_le_infDist_of_subset hsub ⟨R • e, hz_fr⟩) ?_
  have hle_fr : Metric.infDist x (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) ≤
      R - ‖x‖ := by
    refine (Metric.infDist_le_dist_of_mem hz_fr).trans_eq ?_
    have hx_lt : ‖x‖ < R := by simpa using hx
    have hsub' : x - R • e = (‖x‖ - R) • e := by rw [← hxe, ← sub_smul, hxe]
    rw [dist_eq_norm, hsub', norm_smul, Real.norm_eq_abs, he_n, mul_one, abs_of_neg (by linarith)]
    ring
  refine hle_fr.trans ((Metric.le_infDist ⟨R • e, hsub hz_fr⟩).mpr fun z hz ↦ ?_)
  have hz_ge : R ≤ ‖z‖ := by simpa [Metric.mem_ball, not_lt] using hz
  rw [dist_eq_norm, norm_sub_rev]
  linarith [(by simpa using norm_add_le (z - x) x : ‖z‖ ≤ ‖z - x‖ + ‖x‖)]

/-- The radial torsion profile `radialTorsion R` on $B_R(0) \subseteq \mathbb{R}^N$ ($N \ge 2$,
$p = 2$) agrees a.e. with its essential l.s.c. regularization and satisfies the bilateral
truncated Wolff estimate with radii $\mathrm{dist}(x, B_R(0)^c) / 3$ and
$2\,\mathrm{diam}(B_R(0))$. -/
public theorem kilpelainenMaly_base_radialTorsion (hN : 2 ≤ N) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ R : ℝ, 0 < R →
      radialTorsion (N := N) R =ᵐ[volume.restrict (Metric.ball 0 R)]
        essLiminfOn (Metric.ball 0 R) (radialTorsion R) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ((ENNReal.ofReal K₀⁻¹ * TauCeti.truncatedWolffPotential
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) 1 2 (N : ℝ)
          (Metric.infDist x (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ / 3) x : ℝ≥0∞) :
          EReal) ≤ essLiminfOn (Metric.ball 0 R) (radialTorsion R) x ∧
        essLiminfOn (Metric.ball 0 R) (radialTorsion R) x ≤
          ((ENNReal.ofReal K₀ * TauCeti.truncatedWolffPotential
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) 1 2 (N : ℝ)
            (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) x : ℝ≥0∞) :
            EReal) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨K₀, hK₀, hbil⟩ := radialTorsion_bilateral_truncatedWolffPotential hN
  refine ⟨K₀, hK₀, fun R hR ↦ ?_⟩
  have hlsc := isEssLowerSemicontinuousOn_iff.mp
    (isEssLowerSemicontinuousOn_of_continuousOn
      (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) Metric.isOpen_ball
      (continuous_radialTorsion (N := N) R).continuousOn)
  refine ⟨(ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hlsc), fun x hx ↦ ?_⟩
  rw [← hlsc x hx, infDist_ball_compl_eq_frontier hR hx, radialTorsion_def, radialTorsionReal_def]
  exact hbil R hR x hx

/-- The singleton $\{0\}$ has zero relative Sobolev $2$-capacity inside the open unit ball
$B_1(0) \subseteq \mathbb{R}^3$. -/
public theorem relSobolevCapacity_singleton_zero_unitBallR3 :
    MeasureTheory.relSobolevCapacity (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2
      ({(0 : EuclideanSpace ℝ (Fin 3))} : Set _)
      (Opens.interior (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 0 := by
  set B₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  set U : Opens (EuclideanSpace ℝ (Fin 3)) := Opens.interior B₁
  have hU_eq : (U : Set (EuclideanSpace ℝ (Fin 3))) = B₁ := Metric.isOpen_ball.interior_eq
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ_c : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
  obtain ⟨M, hM⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ_c.continuous_fderiv (by simp))
  set M₀ : ℝ := max M 0 + 1; have hM₀ : 0 < M₀ := by positivity
  set v₁ : ℝ := volume.real B₁
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) one_pos).ne'
    measure_ball_lt_top.ne
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  set r : ℝ := min (1 / 2) ((ε : ℝ) / (M₀ ^ 2 * v₁))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (NNReal.coe_pos.mpr hε) (by positivity))
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_eps : M₀ ^ 2 * v₁ * r ≤ (ε : ℝ) := by
    have h2 := (le_div_iff₀ (by positivity : 0 < M₀ ^ 2 * v₁)).mp
      (min_le_right (1 / 2) ((ε : ℝ) / (M₀ ^ 2 * v₁)))
    linarith
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ χ (r⁻¹ • x)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := hχ_c.comp (contDiff_id.const_smul r⁻¹)
  have hf_tsub : tsupport f ⊆ Metric.closedBall 0 r := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    have hball : r⁻¹ • x ∈ Metric.ball 0 1 := χ.support_eq ▸ hx
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr_pos] at hball
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul := mul_lt_mul_of_pos_left hball hr_pos
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, mul_one] at hmul; exact hmul.le
  have hf_supp : HasCompactSupport f := (isCompact_closedBall 0 r).of_isClosed_subset
    (isClosed_tsupport f) hf_tsub
  have hf_U : tsupport f ⊆ U := by
    rw [hU_eq]; exact hf_tsub.trans (Metric.closedBall_subset_ball (by linarith))
  let φ : 𝓓(U, ℝ) := ⟨f, hf_cd, hf_supp, hf_U⟩
  have hφ_adm : ∀ x ∈ ({(0 : EuclideanSpace ℝ (Fin 3))} : Set _), 1 ≤ φ x := fun x hx ↦ by
    rw [mem_singleton_iff.mp hx]
    change 1 ≤ χ (r⁻¹ • (0 : EuclideanSpace ℝ (Fin 3)))
    rw [smul_zero, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  have hgrad_le : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖gradient (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ₑ ^ (2 : ℝ) ≤
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r).indicator
          (fun _ ↦ ENNReal.ofReal ((M₀ / r) ^ 2)) x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r
    · rw [indicator_of_mem hx, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      rw [norm_gradient_eq_norm_fderiv]
      change ‖fderiv ℝ (fun y ↦ χ (r⁻¹ • y)) x‖ ≤ M₀ / r
      have hfd : fderiv ℝ (fun y ↦ χ (r⁻¹ • y)) x =
          (fderiv ℝ χ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ _) :=
        ((hχ_c.differentiable (by simp) _).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul r⁻¹)).fderiv
      rw [hfd, div_eq_mul_inv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((hM _).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))) ?_
        (norm_nonneg _) hM₀.le)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hr_pos.le) ContinuousLinearMap.norm_id_le
    · rw [indicator_of_notMem hx, ← ofReal_norm, norm_gradient_eq_norm_fderiv]
      have h0 : fderiv ℝ f x = 0 := ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hf_tsub h)))).fderiv
      change ENNReal.ofReal ‖fderiv ℝ f x‖ ^ (2 : ℝ) ≤ 0
      rw [h0, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos two_pos]
  calc MeasureTheory.relSobolevCapacity volume 2 ({(0 : EuclideanSpace ℝ (Fin 3))} : Set _) U
      ≤ ∫⁻ x in U, ‖gradient (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume :=
        MeasureTheory.relSobolevCapacity_le_lintegral volume 2 hφ_adm
    _ ≤ ∫⁻ x in U, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r).indicator
          (fun _ ↦ ENNReal.ofReal ((M₀ / r) ^ 2)) x ∂volume := lintegral_mono hgrad_le
    _ ≤ ∫⁻ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r).indicator
          (fun _ ↦ ENNReal.ofReal ((M₀ / r) ^ 2)) x ∂volume := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((M₀ / r) ^ 2) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, mul_comm]
    _ = ENNReal.ofReal (M₀ ^ 2 * v₁ * r) := by
        have hvol_eq : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) =
            ENNReal.ofReal (v₁ * r ^ 3) := by
          rw [Measure.addHaar_closedBall volume 0 hr_pos.le, finrank_euclideanSpace_fin,
            ← ofReal_measureReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 3)))
              (r := 1)).ne, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le 3), mul_comm]
        rw [hvol_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hr_pos.ne']
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hr_eps
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- On $B_1(0) \subseteq \mathbb{R}^3$ ($p = 2$, $\mu = 0$), the indicator
$u = \mathbf{1}_{\{0\}}$ is a renormalized $2$-Laplace solution (since $\mathrm{cap}_2(\{0\}) = 0$)
whose raw value $u(0) = 1$ violates every pointwise upper Wolff bound $u(0) \le K_1 \cdot 0$. -/
public theorem kilpelainenMaly_sharp_pointwise_without_essLiminf :
    let B₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 3) → EReal := indicator ({0} : Set _) fun _ ↦ (1 : EReal)
    IsRenormalizedPLaplaceSol 2 B₁ 0 u ∧
    ∀ K₁ : ℝ, ¬ (u 0 ≤
      ((ENNReal.ofReal K₁ * TauCeti.truncatedWolffPotential ((0 : Measure _).restrict B₁) 1 2
        ((3 : ℕ) : ℝ) (2 * Metric.diam B₁) 0 : ℝ≥0∞) : EReal)) := by
  intro B₁ u
  refine ⟨?_, fun K₁ hle ↦ ?_⟩
  · refine isRenormalizedPLaplaceSol_congr_qe (by norm_num : (1 : ℝ) ≤ 2) measurableSet_ball
      Metric.isBounded_ball (measurable_const.indicator (measurableSet_singleton 0))
      (fun x hx ↦ indicator_of_notMem (fun h0 ↦ by
        rw [mem_singleton_iff.mp h0] at hx; exact hx (Metric.mem_ball_self one_pos)) _)
      (fun ν _ hν_diff ↦ ?_) (isRenormalizedPLaplaceSol_zero two_pos B₁)
    have hν0 : ν ({0} : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
      isPCapDiffuseOn_iff.mp hν_diff {0} (measurableSet_singleton 0)
        (singleton_subset_iff.mpr (Metric.mem_ball_self one_pos))
        (nonpos_iff_eq_zero.mp <|
          (MeasureTheory.relSobolevOuterCapacity_le_relSobolevCapacity volume 2 _ _).trans_eq
            relSobolevCapacity_singleton_zero_unitBallR3)
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_ball]
    refine measure_mono_null (fun x hx ↦ ?_) hν0
    by_contra hne; exact hx.1 (by dsimp only [u]; rw [indicator_of_notMem hne]; rfl)
  · rw [Measure.restrict_zero, TauCeti.truncatedWolffPotential_zero 1 one_lt_two, mul_zero] at hle
    exact not_le_of_gt (show (0 : EReal) < 1 from zero_lt_one) (by simpa [u] using hle)

end PointwiseWolffAndCapacity

/-! ### 3. Zero-Measure Uniqueness -/

section ZeroMeasureUniqueness

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- On any bounded open $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $p > 1$), every renormalized
$p$-Laplace solution for the zero measure $\mu = 0$ vanishes almost everywhere on $\Omega$. -/
public theorem ae_eq_zero_of_isRenormalizedPLaplaceSol_zero [NeZero N] (hp1 : 1 < p) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {v : EuclideanSpace ℝ (Fin N) → EReal}
    (hv : IsRenormalizedPLaplaceSol p Ω 0 v) : v =ᵐ[volume.restrict Ω] 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases isRenormalizedPLaplaceSol_iff.mp hv with ⟨μ₀, μs, f, g, hd, hv_meas, _, _, _,
    gradU, gradTrunc, lamPos, lamNeg, _, htrunc, _, hlam, hnarPos, hnarNeg, hweak⟩
  have hμ0 : μ₀.restrict Ω = 0 := by simpa using hd.μ0_restrict_eq hp0 (isCapacityDecomp_zero hp0 Ω)
  have hμs : μs.restrict Ω = 0 := by simpa using hd.μs_restrict_eq hp0 (isCapacityDecomp_zero hp0 Ω)
  have htrunc_zero : ∀ m : ℝ, 0 < m →
      (fun x ↦ symmTruncEReal m (v x)) =ᵐ[volume.restrict Ω] 0 := fun m hm ↦ by
    rcases htrunc m hm with ⟨hwdg_m, hgm_eq⟩
    have hgrad_int_zero : ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume = 0 := by
      have hstep : ∀ k : ℝ, m < k →
          ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume =
            m * (lamPos k).real Ω + m * (lamNeg k).real Ω := fun k hmk ↦ by
        have hk : 0 < k := hm.trans hmk
        have hwk := hweak k hk (fun x ↦ symmTruncEReal m (v x)) (gradTrunc m) hwdg_m
          ⟨m, fun x ↦ abs_symmTruncEReal_le hm.le (v x)⟩
        set Ak : Set (EuclideanSpace ℝ (Fin N)) :=
          {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < v y ∧ v y < (k : EReal)}
        have hAk_m : MeasurableSet Ak := hΩ.measurableSet.inter
          ((measurableSet_lt measurable_const hv_meas).inter
            (measurableSet_lt hv_meas measurable_const))
        have hμ0_Ak : μ₀.restrict Ak = 0 := by
          rw [← inter_eq_self_of_subset_left (s := Ak) (t := Ω) (fun _ hy ↦ hy.1),
            ← Measure.restrict_restrict hAk_m, hμ0, Measure.restrict_zero]
        have hrhs : (∫ x in Ak, symmTruncEReal m (v x) ∂μ₀) -
            (∫ x in Ak, symmTruncEReal m (v x) ∂(0 : Measure _)) = 0 := by simp [hμ0_Ak]
        have hpos_eval :
            ∫ x in Ω, symmTruncEReal m (v x) ∂(lamPos k) = m * (lamPos k).real Ω := by
          have hae_k : ∀ᵐ x ∂((lamPos k).restrict Ω), symmTruncEReal m (v x) = m := by
            rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
            refine measure_mono_null (t := {x | x ∈ Ω ∧ v x = (k : EReal)}ᶜ)
              (fun x hx hmem ↦ hx.1 ?_) (hlam k hk).2.2.2.2.1
            rw [hmem.2, symmTruncEReal_coe, symmTrunc_def, min_eq_left hmk.le,
              max_eq_right (by linarith)]
          rw [integral_congr_ae hae_k, setIntegral_const, smul_eq_mul, mul_comm]
        have hneg_eval : ∫ x in Ω, symmTruncEReal m (v x) ∂(lamNeg k) =
            -(m * (lamNeg k).real Ω) := by
          have hae_k : ∀ᵐ x ∂((lamNeg k).restrict Ω), symmTruncEReal m (v x) = -m := by
            rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
            refine measure_mono_null (t := {x | x ∈ Ω ∧ v x = ((-k : ℝ) : EReal)}ᶜ)
              (fun x hx hmem ↦ hx.1 ?_) (hlam k hk).2.2.2.2.2
            rw [hmem.2, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
              max_eq_left (by linarith)]
          rw [integral_congr_ae hae_k, setIntegral_const, smul_eq_mul]; ring
        have hvol_eval : ∫ x in Ak, ⟪pLaplaceVec p (gradU x), gradTrunc m x⟫_ℝ ∂volume =
            ∫ x in Ω, ‖gradTrunc m x‖ ^ p ∂volume := by
          have h1 : ∫ x in Ak, ⟪pLaplaceVec p (gradU x), gradTrunc m x⟫_ℝ ∂volume =
              ∫ x in Ak, ‖gradTrunc m x‖ ^ p ∂volume := by
            refine setIntegral_congr_ae hAk_m ?_
            filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hgm_eq] with x hx hxAk
            rw [hx hxAk.1]; split_ifs
            · exact inner_pLaplaceVec_self hp1 (gradU x)
            · simp [Real.zero_rpow hp0.ne']
          rw [h1, ← integral_indicator hAk_m, ← integral_indicator hΩ.measurableSet]
          refine integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hgm_eq] with x hx
          by_cases hxΩ : x ∈ Ω
          · rw [indicator_of_mem hxΩ]
            by_cases hxAk : x ∈ Ak
            · rw [indicator_of_mem hxAk]
            · rw [indicator_of_notMem hxAk, hx hxΩ]
              have hnot : ¬ (-(m : EReal) ≤ v x ∧ v x ≤ (m : EReal)) := by
                rintro ⟨hlo, hhi⟩
                have hlo' : ((-m : ℝ) : EReal) ≤ v x := by simpa using hlo
                exact hxAk ⟨hxΩ, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hlo',
                  hhi.trans_lt (EReal.coe_lt_coe_iff.mpr hmk)⟩
              rw [EReal.coe_neg]; split_ifs; simp [Real.zero_rpow hp0.ne']
          · rw [indicator_of_notMem hxΩ, indicator_of_notMem (fun (h : x ∈ Ak) ↦ hxΩ h.1)]
        rw [hrhs, hpos_eval, hneg_eval, hvol_eval] at hwk; linarith
      have hpos_t : Tendsto (fun k ↦ (lamPos k).real Ω) atTop (𝓝 0) := by
        simpa [hμs, Measure.real] using
          tendstoNarrowOn_iff.mp hnarPos (fun _ ↦ 1) continuous_const ⟨1, fun _ ↦ by norm_num⟩
      have hneg_t : Tendsto (fun k ↦ (lamNeg k).real Ω) atTop (𝓝 0) := by
        simpa [Measure.real] using
          tendstoNarrowOn_iff.mp hnarNeg (fun _ ↦ 1) continuous_const ⟨1, fun _ ↦ by norm_num⟩
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
        (by simpa using (hpos_t.const_mul m).add (hneg_t.const_mul m))
      filter_upwards [eventually_gt_atTop m] with k hmk using hstep k hmk
    rcases hasWeakDirichletGrad_iff.mp hwdg_m with
      ⟨_, hlp_w, hlp_g, _, φSeq, hSeq, hl_φ, hl_g, _⟩
    have hgm_zero : gradTrunc m =ᵐ[volume.restrict Ω] 0 := by
      have hint : IntegrableOn (fun x ↦ ‖gradTrunc m x‖ ^ p) Ω volume := by
        have h := hlp_g.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hp0.le] at h
      refine ((integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint).mp
          hgrad_int_zero).mono fun x hx ↦ ?_
      by_contra hne; exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p).ne' hx
    have hl_g0 : Tendsto (fun j ↦ eLpNorm (gradient (φSeq j)) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) :=
      hl_g.congr fun j ↦ eLpNorm_congr_ae (hgm_zero.mono fun x hx ↦ by simp [hx])
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
    set R₁ : ℝ := max R 0 + 1
    have hΩ_ball : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₁ :=
      hR.trans (Metric.closedBall_subset_ball (by linarith [le_max_left R 0]))
    have hl_φ0 : Tendsto (fun j ↦ eLpNorm (φSeq j) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) := by
      have hpoin : ∀ j, eLpNorm (φSeq j) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          ENNReal.ofReal (2 * R₁) * eLpNorm (gradient (φSeq j)) (ENNReal.ofReal p)
            (volume.restrict Ω) := fun j ↦ by
        rcases hSeq j with ⟨hcd, _, htsub⟩
        have hsupp_ball : Function.support (φSeq j) ⊆
            Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₁ :=
          subset_closure.trans (htsub.trans hΩ_ball)
        have hnorm_fd : eLpNorm (fderiv ℝ (φSeq j)) (ENNReal.ofReal p) volume =
            eLpNorm (gradient (φSeq j)) (ENNReal.ofReal p) (volume.restrict Ω) := by
          have heq1 : eLpNorm (fderiv ℝ (φSeq j)) (ENNReal.ofReal p) volume =
              eLpNorm (gradient (φSeq j)) (ENNReal.ofReal p) volume :=
            eLpNorm_congr_norm_ae (hcd.continuous_fderiv one_ne_zero).aestronglyMeasurable
              ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
                (hcd.continuous_fderiv one_ne_zero)).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ (norm_gradient_eq_norm_fderiv (φSeq j) x).symm)
          rw [heq1, ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
          refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ Ω
          · rw [indicator_of_mem hx]
          · have h0 : fderiv ℝ (φSeq j) x = 0 :=
              ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
                (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (htsub h)))).fderiv
            rw [indicator_of_notMem hx, ← norm_eq_zero, norm_gradient_eq_norm_fderiv,
              h0, norm_zero]
        refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
        cases N with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ n =>
          rw [← hnorm_fd]
          exact TauCeti.eLpNorm_le_eLpNorm_fderiv_of_support_subset_ball hcd hsupp_ball
            (ENNReal.one_le_ofReal.mpr hp1.le)
      have hmul_t := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * R₁)) hl_g0
        (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at hmul_t
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_t
        (fun _ ↦ zero_le) hpoin
    have hnorm0 : eLpNorm (fun x ↦ symmTruncEReal m (v x)) (ENNReal.ofReal p)
        (volume.restrict Ω) = 0 := by
      refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using hl_φ.add hl_φ0) (Eventually.of_forall fun j ↦ ?_))
      have htri := eLpNorm_add_le
        (f := -(φSeq j - fun x ↦ symmTruncEReal m (v x))) (g := φSeq j)
        (p := ENNReal.ofReal p) (μ := volume.restrict Ω) (ENNReal.one_le_ofReal.mpr hp1.le)
      rw [eLpNorm_neg] at htri
      refine (le_of_eq (eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_))).trans htri
      dsimp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
    exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp hnorm0
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ htrunc_zero ((n : ℝ) + 1) (by positivity)] with x hx
  exact forall_symmTruncEReal_nat_eq_iff.mp fun n ↦ by
    simpa [symmTruncEReal_zero_right (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] using hx n

end ZeroMeasureUniqueness

end PaperLib.Analysis.PDE.RenormalizedPotential

end
