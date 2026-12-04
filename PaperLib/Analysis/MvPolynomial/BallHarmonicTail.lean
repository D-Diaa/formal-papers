module

public import PaperLib.Analysis.MvPolynomial.BallHarmonicProjection
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import PaperLib.Analysis.MvPolynomial.SphericalLayerPotential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Three-Dimensional Harmonic Tail Estimates on Euclidean Balls

Establishes sharp $L^2$ and $L^{3/2}$ harmonic polynomial tail decay estimates on concentric
balls in $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`):

1. **$L^2$ Poisson–Legendre modal expansion & tail decay**: via the ball Poisson representation and
   the Legendre–Poisson Funk–Hecke eigenvalue $\tau^m$, every harmonic function `u` on `B_R` expands
   in spherical harmonic modes, and its $L^2(B_r)$ error against `harmonicBallProjPoly R M` decays
   as `(r / R) ^ (M + 5/2)` (`MvPolynomial.setIntegral_ball_sub_harmonicBallProjPoly_sq_le`,
   `MvPolynomial.eLpNorm_sub_harmonicBallProjPoly_two_le`, plus `WeaklyHarmonicOn` versions via
   Weyl's lemma).
2. **Interior $L^{3/2} \to L^2$ estimate & $L^{3/2}$ harmonic tail decay**: combining interior
   elliptic bounds (`TauCeti.exists_eLpNorm_and_eLpNorm_fderiv_le_integral_norm_of_harmonicOnNhd`)
   with Hölder and the $L^2$ tail estimate gives the nested-ball $L^{3/2}(B_r)$ tail contraction
   (`MvPolynomial.exists_eLpNorm_three_halves_sub_harmonicBallProjPoly_le`,
   `MvPolynomial.exists_rpow_three_halves_ball_sub_harmonicBallProjPoly_le`, plus
   `WeaklyHarmonicOn` versions).

## Main declarations

* `MvPolynomial.setIntegral_ball_sub_harmonicBallProjPoly_sq_le`,
  `MvPolynomial.eLpNorm_sub_harmonicBallProjPoly_two_le`,
  `MvPolynomial.setIntegral_ball_sub_harmonicBallProjPoly_sq_le_of_weaklyHarmonicOn`,
  `MvPolynomial.eLpNorm_sub_harmonicBallProjPoly_two_le_of_weaklyHarmonicOn`
* `MvPolynomial.exists_eLpNorm_two_le_eLpNorm_three_halves_of_harmonicOnNhd`,
  `MvPolynomial.exists_integral_sq_ball_le_rpow_three_halves_of_harmonicOnNhd`,
  `MvPolynomial.memLp_two_ball_of_harmonicOnNhd_of_memLp_three_halves`,
  `MvPolynomial.memLp_two_ball_of_weaklyHarmonicOn_of_memLp_three_halves`
* `MvPolynomial.exists_eLpNorm_three_halves_sub_harmonicBallProjPoly_le`,
  `MvPolynomial.exists_rpow_three_halves_ball_sub_harmonicBallProjPoly_le`,
  `MvPolynomial.exists_eLpNorm_three_halves_sub_harmonicBallProjPoly_le_of_weaklyHarmonicOn`

## References

* S. Axler, P. Bourdon, and W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137
  (2001), Chapter 5.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS GSM 19 (2010), Section 2.2.
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MvPolynomial

/-! ### Section 1: Three-dimensional Poisson–Legendre modal expansion and $L^2$ tail decay -/

section ThreeDimHarmonicTail

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma continuous_eval_euclideanSpace3 (p : MvPolynomial (Fin 3) ℝ) :
    Continuous fun x : ℝ³ ↦ eval (fun i ↦ x i) p := by
  have hpi : Continuous fun x : ℝ³ ↦ (fun i : Fin 3 ↦ x i) :=
    continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous
  exact (MvPolynomial.continuous_eval (σ := Fin 3) (X := ℝ) p).comp hpi

private lemma eval_smul_of_isHomogeneous {p : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (s : ℝ) (x : Fin 3 → ℝ) :
    eval (fun i ↦ s * x i) p = s ^ d * eval x p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i : Fin 3, m i = d := by
    simpa [Finsupp.weight_eq_sum] using hp (mem_support_iff.mp hm)
  have hprod : (∏ i : Fin 3, (s * x i) ^ m i) = s ^ d * ∏ i : Fin 3, x i ^ m i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

private lemma three_mul_volume_real_unitBall_three :
    (3 : ℝ) * volume.real (ball (0 : ℝ³) 1) = 4 * Real.pi := by
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (E := ℝ³) (μ := volume) (R := 1)
  rw [finrank_euclideanSpace_fin, toSphere_volume_fin_three_real_univ] at h
  have hint : ∫ s in Ioo (0 : ℝ) 1, s ^ (3 - 1) = (1 / 3 : ℝ) := by
    rw [show (3 - 1 : ℕ) = 2 by rfl, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  rw [hint] at h
  linarith

private lemma ballPoissonKernel_three_smul_sphere {τ : ℝ} (hτ0 : 0 ≤ τ) (θ η : S²) :
    ballPoissonKernel 3 (τ • (θ : ℝ³)) (η : ℝ³) =
      (4 * Real.pi)⁻¹ *
        ((1 - τ ^ 2) / (1 - 2 * τ * ⟪(θ : ℝ³), (η : ℝ³)⟫ + τ ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hθ : ‖(θ : ℝ³)‖ = 1 := norm_eq_of_mem_sphere θ
  have hη : ‖(η : ℝ³)‖ = 1 := norm_eq_of_mem_sphere η
  have hnorm : ‖τ • (θ : ℝ³)‖ = τ := by
    rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hτ0]
  have hdist_sq : ‖τ • (θ : ℝ³) - (η : ℝ³)‖ ^ 2 =
      1 - 2 * τ * ⟪(θ : ℝ³), (η : ℝ³)⟫ + τ ^ 2 := by
    rw [norm_sub_sq_real, hnorm, hη, inner_smul_left]
    simp [conj_trivial]
    ring
  have hdist_cube : ‖τ • (θ : ℝ³) - (η : ℝ³)‖ ^ 3 =
      (1 - 2 * τ * ⟪(θ : ℝ³), (η : ℝ³)⟫ + τ ^ 2) ^ ((3 : ℝ) / 2) := by
    calc ‖τ • (θ : ℝ³) - (η : ℝ³)‖ ^ 3
        = (‖τ • (θ : ℝ³) - (η : ℝ³)‖ ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
      _ = (1 - 2 * τ * ⟪(θ : ℝ³), (η : ℝ³)⟫ + τ ^ 2) ^ ((3 : ℝ) / 2) := by rw [hdist_sq]
  rw [ballPoissonKernel_def, hnorm, hdist_cube]
  norm_num only
  rw [three_mul_volume_real_unitBall_three]
  ring

private lemma ballPoissonKernel_three_smul_comm {τ : ℝ} (hτ0 : 0 ≤ τ) (η θ : S²) :
    ballPoissonKernel 3 (τ • (η : ℝ³)) (θ : ℝ³) =
      ballPoissonKernel 3 (τ • (θ : ℝ³)) (η : ℝ³) := by
  simp only [ballPoissonKernel_three_smul_sphere hτ0, real_inner_comm]

private lemma integral_ballPoissonKernel_mul_harmonic {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {n : ℕ} (Y : sphericalHarmonicSubmodule (Fin 3) n) (θ : S²) :
    ∫ η : S², ballPoissonKernel 3 (τ • (η : ℝ³)) (θ : ℝ³) * (Y : C(S², ℝ)) η
        ∂volume.toSphere =
      τ ^ n * (Y : C(S², ℝ)) θ := by
  let f : ℝ → ℝ := fun t ↦ (1 - τ ^ 2) / (1 - 2 * τ * t + τ ^ 2) ^ ((3 : ℝ) / 2)
  have hden : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < 1 - 2 * τ * t + τ ^ 2 := fun t ht ↦ by
    have : τ * t ≤ τ := mul_le_of_le_one_right hτ0 ht.2
    nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hτ1.ne')]
  have hf_int : IntervalIntegrable f volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (continuousOn_const.div (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
      Or.inl (hden t ht).ne') fun t ht ↦
        (Real.rpow_pos_of_pos (hden t ht) _).ne').integrableOn_Icc
  have hrewrite :
      (fun η : S² ↦ ballPoissonKernel 3 (τ • (η : ℝ³)) (θ : ℝ³) * (Y : C(S², ℝ)) η) =
        fun η : S² ↦ (4 * Real.pi)⁻¹ * (f ⟪(θ : ℝ³), (η : ℝ³)⟫ * (Y : C(S², ℝ)) η) := by
    funext η
    rw [ballPoissonKernel_three_smul_comm hτ0, ballPoissonKernel_three_smul_sphere hτ0]
    dsimp only [f]
    ring
  rw [hrewrite, integral_const_mul, integral_toSphere_funkHecke_fin_three θ hf_int Y,
    funkHeckeEigenvalue_def]
  have hleg := integral_legendre_poisson_kernel n (abs_lt.mpr ⟨by linarith, hτ1⟩)
  have heq_int :
      ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * f t = 2 * τ ^ n := by
    simpa [f, mul_div_assoc'] using hleg
  rw [heq_int]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private abbrev Idx3 :=
  Σ d : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) d))

private noncomputable def basisSphHarm3 (idx : Idx3) :
    sphericalHarmonicSubmodule (Fin 3) idx.1 :=
  ⟨Classical.choose (mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
      (sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 3) idx)),
    (Classical.choose_spec (mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
      (sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 3) idx))).1⟩

private lemma toLp_basisSphHarm3 (idx : Idx3) :
    ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ (basisSphHarm3 idx : C(S², ℝ)) =
      sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx :=
  (Classical.choose_spec (mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 3) idx))).2

private noncomputable def basisHarmPoly3 (idx : Idx3) : MvPolynomial (Fin 3) ℝ :=
  Classical.choose (mem_sphericalHarmonicSubmodule_iff.mp (basisSphHarm3 idx).2)

private lemma basisHarmPoly3_mem (idx : Idx3) :
    basisHarmPoly3 idx ∈ harmonicSubmodule (Fin 3) ℝ idx.1 :=
  (Classical.choose_spec (mem_sphericalHarmonicSubmodule_iff.mp (basisSphHarm3 idx).2)).1

private lemma sphereEval_basisHarmPoly3 (idx : Idx3) :
    sphereEval (basisHarmPoly3 idx) = (basisSphHarm3 idx : C(S², ℝ)) :=
  (Classical.choose_spec (mem_sphericalHarmonicSubmodule_iff.mp (basisSphHarm3 idx).2)).2

private lemma inner_toSphere_toLp (f g : C(S², ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ f,
      ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ g⟫ =
      ∫ θ : S², f θ * g θ ∂(volume : Measure ℝ³).toSphere := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (volume : Measure ℝ³).toSphere,
    g.coeFn_toAEEqFun (volume : Measure ℝ³).toSphere] with θ h1 h2
  simp [h1, h2, mul_comm]

private lemma harmonicOnNhd_unitBall_rescaled {u : ℝ³ → ℝ} {R s : ℝ}
    (hs0 : 0 < s) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) :
    HarmonicOnNhd (fun y ↦ u (s • y)) (ball (0 : ℝ³) (R / s)) := by
  have h : HarmonicOnNhd (fun y ↦ u (0 + s • y)) (ball (0 : ℝ³) (R / s)) := by
    rw [TauCeti.harmonicOnNhd_comp_const_add_smul_ball_radius_iff (0 : ℝ³) hs0.ne']
    rwa [Real.norm_of_nonneg hs0.le, mul_div_cancel₀ _ hs0.ne']
  simpa only [zero_add] using h

private lemma eqOn_poisson_rescaled {u : ℝ³ → ℝ} {R s : ℝ}
    (hs0 : 0 < s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R))
    {y : ℝ³} (hy : ‖y‖ < 1) :
    u (s • y) =
      ∫ θ : S², ballPoissonKernel 3 y (θ : ℝ³) * u (s • (θ : ℝ³)) ∂volume.toSphere := by
  have hhar := harmonicOnNhd_unitBall_rescaled hs0 hu
  have h1Rs : (1 : ℝ) < R / s := (one_lt_div hs0).mpr hsR
  have hsub : closedBall (0 : ℝ³) 1 ⊆ ball (0 : ℝ³) (R / s) :=
    closedBall_subset_ball h1Rs
  have hcont : ContinuousOn (fun z : ℝ³ ↦ u (s • z)) (closedBall (0 : ℝ³) 1) :=
    hhar.continuousOn.mono hsub
  have heq := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (n := 3) (by decide)
    hcont (hhar.mono (ball_subset_closedBall.trans hsub)) (mem_ball_zero_iff.mpr hy)
  exact heq.trans (TauCeti.ballPoissonIntegral_def _ y)

private noncomputable def sphereSlice {u : ℝ³ → ℝ} {R s : ℝ}
    (hs0 : 0 ≤ s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) : C(S², ℝ) where
  toFun θ := u (s • (θ : ℝ³))
  continuous_toFun :=
    hu.continuousOn.comp_continuous
      ((continuous_const_smul s).comp continuous_subtype_val) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg hs0]
      exact hsR

private noncomputable def sphereModalCoeff (u : ℝ³ → ℝ) (s : ℝ) (idx : Idx3) : ℝ :=
  ∫ θ : S², (basisSphHarm3 idx : C(S², ℝ)) θ * u (s • (θ : ℝ³)) ∂volume.toSphere

private lemma sphereModalCoeff_eq_inner {u : ℝ³ → ℝ} {R s : ℝ}
    (hs0 : 0 ≤ s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) (idx : Idx3) :
    sphereModalCoeff u s idx =
      ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx,
        ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ (sphereSlice hs0 hsR hu)⟫ := by
  rw [← toLp_basisSphHarm3 idx, inner_toSphere_toLp]
  rfl

private lemma sphereModalCoeff_scaling {u : ℝ³ → ℝ} {R ρ s : ℝ}
    (hρ0 : 0 < ρ) (hρs : ρ < s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R))
    (idx : Idx3) :
    sphereModalCoeff u ρ idx =
      (ρ / s) ^ idx.1 * sphereModalCoeff u s idx := by
  have hs0 : 0 < s := hρ0.trans hρs
  have hτ0 : 0 ≤ ρ / s := div_nonneg hρ0.le hs0.le
  have hτ1 : ρ / s < 1 := (div_lt_one hs0).mpr hρs
  have hpoi (η : S²) :
      u (ρ • (η : ℝ³)) =
        ∫ θ : S², ballPoissonKernel 3 ((ρ / s) • (η : ℝ³)) (θ : ℝ³) *
          u (s • (θ : ℝ³)) ∂volume.toSphere := by
    have hnorm : ‖(ρ / s) • (η : ℝ³)‖ < 1 := by
      rw [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hτ0]
      exact hτ1
    have hsc : s • ((ρ / s) • (η : ℝ³)) = ρ • (η : ℝ³) := by
      rw [smul_smul, mul_div_cancel₀ _ hs0.ne']
    simpa only [hsc] using eqOn_poisson_rescaled hs0 hsR hu hnorm
  have hprod_cont : Continuous (Function.uncurry fun η θ : S² ↦
      (basisSphHarm3 idx : C(S², ℝ)) η *
        (ballPoissonKernel 3 ((ρ / s) • (η : ℝ³)) (θ : ℝ³) *
          (sphereSlice hs0.le hsR hu) θ)) := by
    have hker : Continuous (fun p : S² × S² ↦
        ballPoissonKernel 3 ((ρ / s) • (p.1 : ℝ³)) (p.2 : ℝ³)) := by
      refine (TauCeti.contDiffOn_ballPoissonKernel (n := 3) (k := 0)).continuousOn.comp_continuous
        (f := fun p : S² × S² ↦ ((ρ / s) • (p.1 : ℝ³), (p.2 : ℝ³)))
        (((continuous_const_smul (ρ / s)).comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd)) fun p heq ↦ ?_
      have hn1 : ‖(ρ / s) • (p.1 : ℝ³)‖ = ρ / s := by
        rw [norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_of_nonneg hτ0]
      have hn2 : ‖(p.2 : ℝ³)‖ = 1 := norm_eq_of_mem_sphere p.2
      have := congrArg norm heq
      rw [hn1, hn2] at this
      exact hτ1.ne this
    exact ((basisSphHarm3 idx).1.continuous.comp continuous_fst).mul
      (hker.mul ((sphereSlice hs0.le hsR hu).continuous.comp continuous_snd))
  have hprod_int : Integrable (Function.uncurry fun η θ : S² ↦
      (basisSphHarm3 idx : C(S², ℝ)) η *
        (ballPoissonKernel 3 ((ρ / s) • (η : ℝ³)) (θ : ℝ³) * u (s • (θ : ℝ³))))
      (volume.toSphere.prod volume.toSphere) :=
    hprod_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc sphereModalCoeff u ρ idx
      = ∫ η : S², ∫ θ : S²,
          (basisSphHarm3 idx : C(S², ℝ)) η *
            (ballPoissonKernel 3 ((ρ / s) • (η : ℝ³)) (θ : ℝ³) * u (s • (θ : ℝ³)))
          ∂volume.toSphere ∂volume.toSphere := by
        dsimp only [sphereModalCoeff]
        refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
        dsimp only
        rw [hpoi η, ← integral_const_mul]
    _ = ∫ θ : S², ∫ η : S²,
          (basisSphHarm3 idx : C(S², ℝ)) η *
            (ballPoissonKernel 3 ((ρ / s) • (η : ℝ³)) (θ : ℝ³) * u (s • (θ : ℝ³)))
          ∂volume.toSphere ∂volume.toSphere :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ θ : S², u (s • (θ : ℝ³)) *
          ((ρ / s) ^ idx.1 * (basisSphHarm3 idx : C(S², ℝ)) θ) ∂volume.toSphere := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        have hre : (fun η : S² ↦ (basisSphHarm3 idx : C(S², ℝ)) η *
            (ballPoissonKernel 3 ((ρ / s) • (η : ℝ³)) (θ : ℝ³) * u (s • (θ : ℝ³)))) =
            fun η : S² ↦ u (s • (θ : ℝ³)) *
              (ballPoissonKernel 3 ((ρ / s) • (η : ℝ³)) (θ : ℝ³) *
                (basisSphHarm3 idx : C(S², ℝ)) η) := by
          ext η; ring
        dsimp only
        rw [hre, integral_const_mul,
          integral_ballPoissonKernel_mul_harmonic hτ0 hτ1 (basisSphHarm3 idx) θ]
    _ = (ρ / s) ^ idx.1 * sphereModalCoeff u s idx := by
        dsimp only [sphereModalCoeff]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ by ring)

private noncomputable def harmonicRadialCoeff (u : ℝ³ → ℝ) (R : ℝ) (idx : Idx3) : ℝ :=
  sphereModalCoeff u (R / 2) idx / (R / 2) ^ idx.1

private lemma sphereModalCoeff_eq_radialCoeff_mul_pow {u : ℝ³ → ℝ} {R s : ℝ}
    (hR : 0 < R) (hs0 : 0 < s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R))
    (idx : Idx3) :
    sphereModalCoeff u s idx = harmonicRadialCoeff u R idx * s ^ idx.1 := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hR2R : R / 2 < R := half_lt_self hR
  dsimp only [harmonicRadialCoeff]
  rcases lt_trichotomy s (R / 2) with hlt | rfl | hgt
  · have hsc := sphereModalCoeff_scaling hs0 hlt hR2R hu idx
    rw [hsc, div_pow]
    field_simp [hR2.ne', hs0.ne']
  · field_simp [hR2.ne']
  · have hsc := sphereModalCoeff_scaling hR2 hgt hsR hu idx
    rw [hsc, div_pow]
    field_simp [hR2.ne', hs0.ne']

private noncomputable def radialTruncPoly (u : ℝ³ → ℝ) (R : ℝ) (M : ℕ) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ d ∈ Finset.range (M + 1),
    ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) d)),
      harmonicRadialCoeff u R ⟨d, j⟩ • basisHarmPoly3 ⟨d, j⟩

private lemma radialTruncPoly_mem (u : ℝ³ → ℝ) (R : ℝ) (M : ℕ) :
    radialTruncPoly u R M ∈ harmonicPolyLeSubmodule (Fin 3) M := by
  refine Submodule.sum_mem _ fun d hd ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  refine Submodule.smul_mem _ _ ?_
  exact mem_harmonicPolyLeSubmodule_of_mem_harmonicSubmodule
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) (basisHarmPoly3_mem ⟨d, j⟩)

private noncomputable def polySphereSlice (p : MvPolynomial (Fin 3) ℝ) (s : ℝ) : C(S², ℝ) where
  toFun θ := eval (fun i ↦ (s • (θ : ℝ³)) i) p
  continuous_toFun :=
    (continuous_eval_euclideanSpace3 p).comp ((continuous_const_smul s).comp continuous_subtype_val)

private lemma toLp_polySphereSlice_trunc (u : ℝ³ → ℝ) (R s : ℝ) (M : ℕ) :
    ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ
        (polySphereSlice (radialTruncPoly u R M) s) =
      ∑ d ∈ Finset.range (M + 1),
        ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) d)),
          (harmonicRadialCoeff u R ⟨d, j⟩ * s ^ d) •
            sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨d, j⟩ := by
  have hpoly : polySphereSlice (radialTruncPoly u R M) s =
      ∑ d ∈ Finset.range (M + 1),
        ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) d)),
          (harmonicRadialCoeff u R ⟨d, j⟩ * s ^ d) • (basisSphHarm3 ⟨d, j⟩ : C(S², ℝ)) := by
    ext θ
    change eval (fun i ↦ (s • (θ : ℝ³)) i) (radialTruncPoly u R M) =
      (∑ d ∈ Finset.range (M + 1),
        ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) d)),
          (harmonicRadialCoeff u R ⟨d, j⟩ * s ^ d) • (basisSphHarm3 ⟨d, j⟩ : C(S², ℝ))) θ
    dsimp only [radialTruncPoly]
    rw [map_sum]
    simp_rw [map_sum, smul_eq_C_mul, map_mul, eval_C]
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hhom := (mem_harmonicSubmodule_iff.mp (basisHarmPoly3_mem ⟨d, j⟩)).1
    have hev := eval_smul_of_isHomogeneous hhom s (fun i ↦ ((θ : ℝ³) : Fin 3 → ℝ) i)
    have hsp : eval (fun i ↦ ((θ : ℝ³) : Fin 3 → ℝ) i) (basisHarmPoly3 ⟨d, j⟩) =
        (basisSphHarm3 ⟨d, j⟩ : C(S², ℝ)) θ := by
      simpa only [sphereEval_apply] using congrArg (fun f : C(S², ℝ) ↦ f θ)
        (sphereEval_basisHarmPoly3 ⟨d, j⟩)
    rw [show (fun i : Fin 3 ↦ (s • (θ : ℝ³)) i) = fun i ↦ s * (θ : ℝ³) i from rfl, hev, hsp]
    ring
  rw [hpoly]
  simp_rw [map_sum, map_smul, toLp_basisSphHarm3]

private lemma inner_basis_sub_trunc_eq_ite {u : ℝ³ → ℝ} {R s : ℝ} (hR : 0 < R)
    (hs0 : 0 < s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) (M : ℕ) (idx : Idx3) :
    ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx,
      ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ (sphereSlice hs0.le hsR hu) -
        ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ
          (polySphereSlice (radialTruncPoly u R M) s)⟫ =
      if M < idx.1 then harmonicRadialCoeff u R idx * s ^ idx.1 else 0 := by
  let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  rw [inner_sub_right, ← sphereModalCoeff_eq_inner hs0.le hsR hu idx,
    sphereModalCoeff_eq_radialCoeff_mul_pow hR hs0 hsR hu idx, toLp_polySphereSlice_trunc]
  simp_rw [inner_sum, inner_smul_right]
  have horth : ∀ d : ℕ,
      ∀ j : Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) d)),
        ⟪b idx, b ⟨d, j⟩⟫ = if idx = ⟨d, j⟩ then 1 else 0 := fun d j ↦ by
    by_cases h : idx = ⟨d, j⟩
    · subst h; simp [b.orthonormal.1]
    · simp [b.orthonormal.2 h, h]
  have hsum :
      (∑ d ∈ Finset.range (M + 1),
        ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) d)),
          (harmonicRadialCoeff u R ⟨d, j⟩ * s ^ d) * ⟪b idx, b ⟨d, j⟩⟫) =
        if idx.1 ≤ M then harmonicRadialCoeff u R idx * s ^ idx.1 else 0 := by
    by_cases hid : idx.1 ≤ M
    · have hidr : idx.1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hid)
      rw [Finset.sum_eq_single idx.1
        (fun d _ hd ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hne : idx ≠ ⟨d, j⟩ := fun heq ↦ hd (congrArg Sigma.fst heq).symm
          rw [horth d j, ite_eq_right hne, mul_zero])
        (fun h ↦ absurd hidr h)]
      rw [Finset.sum_eq_single idx.2
        (fun j _ hj ↦ by
          have hne : idx ≠ ⟨idx.1, j⟩ := fun heq ↦ hj (by cases idx; simpa using heq.symm)
          rw [horth idx.1 j, ite_eq_right hne, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ idx.2) h)]
      have hself : idx = ⟨idx.1, idx.2⟩ := rfl
      rw [horth idx.1 idx.2, ite_eq_left hself, mul_one, ite_eq_left hid]
    · rw [ite_eq_right hid, Finset.sum_eq_zero]
      intro d hd
      rw [Finset.sum_eq_zero]
      intro j _
      have hdle : d ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hne : idx ≠ ⟨d, j⟩ := fun heq ↦ hid (heq ▸ hdle)
      rw [horth d j, ite_eq_right hne, mul_zero]
  rw [hsum]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

private lemma polySphereSlice_add (p q : MvPolynomial (Fin 3) ℝ) (s : ℝ) :
    polySphereSlice (p + q) s = polySphereSlice p s + polySphereSlice q s := by
  ext θ
  change eval (fun i ↦ (s • (θ : ℝ³)) i) (p + q) =
    eval (fun i ↦ (s • (θ : ℝ³)) i) p + eval (fun i ↦ (s • (θ : ℝ³)) i) q
  rw [map_add]

private lemma polySphereSlice_smul (c : ℝ) (p : MvPolynomial (Fin 3) ℝ) (s : ℝ) :
    polySphereSlice (c • p) s = c • polySphereSlice p s := by
  ext θ
  change eval (fun i ↦ (s • (θ : ℝ³)) i) (c • p) = c * eval (fun i ↦ (s • (θ : ℝ³)) i) p
  rw [smul_eq_C_mul, map_mul, eval_C]

private noncomputable def basisPolySliceFunctional (idx : Idx3) (s : ℝ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ where
  toFun q :=
    ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx,
      ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ (polySphereSlice q s)⟫
  map_add' q₁ q₂ := by rw [polySphereSlice_add, map_add, inner_add_right]
  map_smul' c q₁ := by
    rw [polySphereSlice_smul, map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]

private lemma inner_basis_polySphereSlice_eq_zero {idx : Idx3} {M : ℕ} (hM : M < idx.1) (s : ℝ)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p ∈ harmonicPolyLeSubmodule (Fin 3) M) :
    ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx,
      ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ (polySphereSlice p s)⟫ = 0 := by
  have hle : harmonicPolyLeSubmodule (Fin 3) M ≤
      LinearMap.ker (basisPolySliceFunctional idx s) := by
    rw [harmonicPolyLeSubmodule_def]
    refine iSup₂_le fun m hm r hr ↦ ?_
    rw [LinearMap.mem_ker]
    have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hne : idx.1 ≠ m := Nat.ne_of_gt (lt_of_le_of_lt hmM hM)
    have hslice_eq : polySphereSlice r s = (s ^ m) • sphereEval r := by
      ext θ
      have hhom := (mem_harmonicSubmodule_iff.mp hr).1
      change eval (fun i ↦ s * (θ : ℝ³) i) r = s ^ m * sphereEval r θ
      rw [eval_smul_of_isHomogeneous hhom s (fun i ↦ ((θ : ℝ³) : Fin 3 → ℝ) i), sphereEval_apply]
    change ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx,
      ContinuousMap.toLp 2 volume.toSphere ℝ (polySphereSlice r s)⟫ = 0
    rw [hslice_eq, map_smul, inner_smul_right]
    have hmem_m :
        ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ (sphereEval r) ∈
          sphericalHarmonicToSphereLpSubmodule (Fin 3) m :=
      mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr
        ⟨sphereEval r, sphereEval_mem_sphericalHarmonicSubmodule hr, rfl⟩
    have horth_fam := orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := Fin 3) hne
      ⟨sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx,
        sphericalHarmonicToSphereHilbertBasis_mem idx⟩ ⟨_, hmem_m⟩
    change ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx,
      ContinuousMap.toLp 2 volume.toSphere ℝ (sphereEval r)⟫ = 0 at horth_fam
    rw [horth_fam, mul_zero]
  exact LinearMap.mem_ker.mp (hle hp)

private lemma integral_sphere_sub_trunc_mul_poly_eq_zero {u : ℝ³ → ℝ} {R s : ℝ} (hR : 0 < R)
    (hs0 : 0 < s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) (M : ℕ)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p ∈ harmonicPolyLeSubmodule (Fin 3) M) :
    ∫ θ : S², (u (s • (θ : ℝ³)) - eval (fun i ↦ (s • (θ : ℝ³)) i) (radialTruncPoly u R M)) *
        eval (fun i ↦ (s • (θ : ℝ³)) i) p ∂volume.toSphere = 0 := by
  let us : Lp ℝ 2 (volume : Measure ℝ³).toSphere :=
    ContinuousMap.toLp 2 volume.toSphere ℝ (sphereSlice hs0.le hsR hu)
  let qs : Lp ℝ 2 (volume : Measure ℝ³).toSphere :=
    ContinuousMap.toLp 2 volume.toSphere ℝ (polySphereSlice (radialTruncPoly u R M) s)
  let ps : Lp ℝ 2 (volume : Measure ℝ³).toSphere :=
    ContinuousMap.toLp 2 volume.toSphere ℝ (polySphereSlice p s)
  have hL2 :
      ∫ θ : S²,
          (u (s • (θ : ℝ³)) - eval (fun i ↦ (s • (θ : ℝ³)) i) (radialTruncPoly u R M)) *
            eval (fun i ↦ (s • (θ : ℝ³)) i) p ∂volume.toSphere =
        ⟪us - qs, ps⟫ := by
    rw [← map_sub, inner_toSphere_toLp]
    rfl
  rw [hL2, ← (sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).tsum_inner_mul_inner
    (us - qs) ps]
  have h0 (idx : Idx3) :
      ⟪us - qs, sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx⟫ *
        ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx, ps⟫ = 0 := by
    rw [real_inner_comm]
    change ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx,
      ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ (sphereSlice hs0.le hsR hu) -
        ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ
          (polySphereSlice (radialTruncPoly u R M) s)⟫ *
      ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx, ps⟫ = 0
    rw [inner_basis_sub_trunc_eq_ite hR hs0 hsR hu M idx]
    by_cases hM : M < idx.1
    · rw [ite_eq_left hM, inner_basis_polySphereSlice_eq_zero hM s hp, mul_zero]
    · rw [ite_eq_right hM, zero_mul]
  simp_rw [h0]
  simp

private lemma harmonicBallProjPoly_eq_radialTruncPoly {u : ℝ³ → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball (0 : ℝ³) R))
    (hu_mem : MemLp u 2 (volume.restrict (ball (0 : ℝ³) R))) (M : ℕ) :
    harmonicBallProjPoly R M (hu_mem.toLp u) = radialTruncPoly u R M := by
  refine harmonicBallProjPoly_eq_of_inner_eq_zero hR (radialTruncPoly_mem u R M) fun p hp ↦ ?_
  let μR := (volume : Measure ℝ³).restrict (ball (0 : ℝ³) R)
  let f : ℝ³ → ℝ := fun x ↦
    (u x - eval (fun i ↦ x i) (radialTruncPoly u R M)) * eval (fun i ↦ x i) p
  have hQ_mem := memLp_eval_ball (Fin 3) R (radialTruncPoly u R M)
  have hp_mem := memLp_eval_ball (Fin 3) R p
  have hf_int : IntegrableOn f (ball (0 : ℝ³) R) volume := by
    change Integrable f μR
    exact (hu_mem.sub hQ_mem).integrable_mul hp_mem
  have hinner :
      ⟪hu_mem.toLp u - ballEvalToLp (Fin 3) R (radialTruncPoly u R M),
          ballEvalToLp (Fin 3) R p⟫ =
        ∫ x in ball (0 : ℝ³) R, f x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hu_mem.toLp u) (ballEvalToLp (Fin 3) R (radialTruncPoly u R M)),
      hu_mem.coeFn_toLp, coeFn_ballEvalToLp R (radialTruncPoly u R M),
      coeFn_ballEvalToLp R p] with x hsub hu_ae hQ_ae hp_ae
    rw [hsub, Pi.sub_apply, hu_ae, hQ_ae, hp_ae, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial]
    simp [f, RCLike.re_to_real]
    ring
  rw [hinner]
  let seq (k : ℕ) : ℝ := R * (1 - ((k : ℝ) + 2)⁻¹)
  have hseq_lt (k : ℕ) : seq k < R := by
    have : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
    dsimp only [seq]; nlinarith
  have hseq_ball (k : ℕ) : ∫ x in ball (0 : ℝ³) (seq k), f x = 0 := by
    have hf_sub : IntegrableOn f (ball (0 : ℝ³) (seq k)) volume :=
      hf_int.mono_set (ball_subset_ball (hseq_lt k).le)
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf_sub]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    rw [integral_sphere_sub_trunc_mul_poly_eq_zero hR hs.1 (hs.2.trans (hseq_lt k)) hu M hp,
      smul_zero]
  have hseq_tend : Tendsto seq atTop (𝓝 R) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Tendsto seq atTop (𝓝 (R * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    simpa using ht
  have hlim : Tendsto (fun k : ℕ ↦ ∫ x in ball (0 : ℝ³) R,
      (ball (0 : ℝ³) (seq k)).indicator f x) atTop (𝓝 (∫ x in ball (0 : ℝ³) R, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun k ↦ hf_int.aestronglyMeasurable.indicator measurableSet_ball) hf_int.norm
      (fun k ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self f x) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball_zero_iff] at hx
    have hev : ∀ᶠ k in atTop, x ∈ ball (0 : ℝ³) (seq k) := by
      filter_upwards [hseq_tend.eventually (lt_mem_nhds hx)] with k hk
      exact mem_ball_zero_iff.mpr hk
    exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ (indicator_of_mem hk f).symm)
  have hzero_lim : Tendsto (fun k : ℕ ↦ ∫ x in ball (0 : ℝ³) R,
      (ball (0 : ℝ³) (seq k)).indicator f x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr (fun k ↦ ?_)
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_self_of_subset_right (ball_subset_ball (hseq_lt k).le), hseq_ball k]
  exact tendsto_nhds_unique hlim hzero_lim

private lemma integral_sphere_sq_sub_trunc {u : ℝ³ → ℝ} {R s : ℝ} (hR : 0 < R)
    (hs0 : 0 < s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) (M : ℕ) :
    ∫ θ : S², (u (s • (θ : ℝ³)) - eval (fun i ↦ (s • (θ : ℝ³)) i) (radialTruncPoly u R M)) ^ 2
        ∂volume.toSphere =
      ∑' idx : Idx3,
        if M < idx.1 then harmonicRadialCoeff u R idx ^ 2 * s ^ (2 * idx.1) else 0 := by
  let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  let diff := ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ
    (sphereSlice hs0.le hsR hu - polySphereSlice (radialTruncPoly u R M) s)
  have hL2 : ∫ θ : S²,
      (u (s • (θ : ℝ³)) - eval (fun i ↦ (s • (θ : ℝ³)) i) (radialTruncPoly u R M)) ^ 2
        ∂volume.toSphere = ⟪diff, diff⟫ := by
    rw [inner_toSphere_toLp]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only [ContinuousMap.sub_apply, sphereSlice, polySphereSlice, ContinuousMap.coe_mk]
    ring
  rw [hL2, ← b.tsum_inner_mul_inner diff diff]
  refine tsum_congr fun idx ↦ ?_
  have h1 : ⟪diff, b idx⟫ = ⟪b idx, diff⟫ := real_inner_comm _ _
  have hdiff : diff =
      ContinuousMap.toLp 2 volume.toSphere ℝ (sphereSlice hs0.le hsR hu) -
        ContinuousMap.toLp 2 volume.toSphere ℝ (polySphereSlice (radialTruncPoly u R M) s) := by
    simp only [diff, map_sub]
  rw [h1, hdiff, inner_basis_sub_trunc_eq_ite hR hs0 hsR hu M idx]
  split_ifs <;> ring

private lemma integral_sphere_sq {u : ℝ³ → ℝ} {R s : ℝ} (hR : 0 < R)
    (hs0 : 0 < s) (hsR : s < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) :
    ∫ θ : S², u (s • (θ : ℝ³)) ^ 2 ∂volume.toSphere =
      ∑' idx : Idx3, harmonicRadialCoeff u R idx ^ 2 * s ^ (2 * idx.1) := by
  let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  let us := ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ (sphereSlice hs0.le hsR hu)
  have hL2 : ∫ θ : S², u (s • (θ : ℝ³)) ^ 2 ∂volume.toSphere = ⟪us, us⟫ := by
    rw [inner_toSphere_toLp]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ by simp [sphereSlice, sq])
  rw [hL2, ← b.tsum_inner_mul_inner us us]
  refine tsum_congr fun idx ↦ ?_
  have h1 : ⟪us, b idx⟫ = ⟪b idx, us⟫ := real_inner_comm _ _
  rw [h1, ← sphereModalCoeff_eq_inner hs0.le hsR hu idx,
    sphereModalCoeff_eq_radialCoeff_mul_pow hR hs0 hsR hu idx]
  ring

private lemma ofReal_integral_Ioo_pow_sq {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ k) =
      ENNReal.ofReal (r ^ (k + 1) / ((k : ℝ) + 1)) := by
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ k) (Ioo 0 r) volume :=
    ((continuous_pow k).continuousOn (s := Icc 0 r)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ pow_nonneg hs.1.le k),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hr, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma ofReal_ball_sub_trunc_eq_tsum {u : ℝ³ → ℝ} {R r : ℝ} (hR : 0 < R)
    (hr0 : 0 < r) (hrR : r < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) (M : ℕ) :
    ENNReal.ofReal
        (∫ x in ball (0 : ℝ³) r,
          (u x - eval (fun i ↦ x i) (radialTruncPoly u R M)) ^ 2) =
      ∑' idx : Idx3,
        if M < idx.1 then
          ENNReal.ofReal
            (harmonicRadialCoeff u R idx ^ 2 * r ^ (2 * idx.1 + 3) / (2 * (idx.1 : ℝ) + 3))
        else 0 := by
  let g : ℝ³ → ℝ := fun x ↦ (u x - eval (fun i ↦ x i) (radialTruncPoly u R M)) ^ 2
  have hg_cont : ContinuousOn g (closedBall (0 : ℝ³) r) := by
    have hu_cont := hu.continuousOn.mono (closedBall_subset_ball hrR)
    have hq_cont :=
      (continuous_eval_euclideanSpace3 (radialTruncPoly u R M)).continuousOn (s := closedBall 0 r)
    exact (hu_cont.sub hq_cont).pow 2
  have hg_int : IntegrableOn g (ball (0 : ℝ³) r) volume :=
    (hg_cont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hg_int, finrank_euclideanSpace_fin,
    show (3 - 1 : ℕ) = 2 by rfl]
  simp only [smul_eq_mul]
  have hint_s : IntegrableOn (fun s : ℝ ↦
      s ^ 2 * ∫ θ : S², g (s • (θ : ℝ³)) ∂volume.toSphere) (Ioo 0 r) volume := by
    have hcont_sp : ContinuousOn (fun s : ℝ ↦ ∫ θ : S², g (s • (θ : ℝ³)) ∂volume.toSphere)
        (Icc 0 r) := hg_cont.integral_toSphere_smul
    exact (((continuous_pow 2).continuousOn (s := Icc 0 r)).mul hcont_sp).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hnn_s : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo 0 r)]
      fun s ↦ s ^ 2 * ∫ θ : S², g (s • (θ : ℝ³)) ∂volume.toSphere :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦
      mul_nonneg (sq_nonneg s) (integral_nonneg fun θ ↦ sq_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hint_s hnn_s]
  have hcongr : ∀ s ∈ Ioo (0 : ℝ) r,
      ENNReal.ofReal (s ^ 2 * ∫ θ : S², g (s • (θ : ℝ³)) ∂volume.toSphere) =
        ∑' idx : Idx3,
          if M < idx.1 then
            ENNReal.ofReal (harmonicRadialCoeff u R idx ^ 2) *
              ENNReal.ofReal (s ^ (2 * idx.1 + 2))
          else 0 := by
    intro s hs
    have hsp := integral_sphere_sq_sub_trunc hR hs.1 (hs.2.trans hrR) hu M
    have hsum_term : Summable (fun idx : Idx3 ↦
        if M < idx.1 then harmonicRadialCoeff u R idx ^ 2 * s ^ (2 * idx.1) else 0) := by
      let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
      let diff := ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ
        (sphereSlice hs.1.le (hs.2.trans hrR) hu - polySphereSlice (radialTruncPoly u R M) s)
      refine (b.summable_inner_mul_inner diff diff).congr fun idx ↦ ?_
      have h1 : ⟪diff, b idx⟫ = ⟪b idx, diff⟫ := real_inner_comm _ _
      have hdiff : diff = ContinuousMap.toLp 2 volume.toSphere ℝ
            (sphereSlice hs.1.le (hs.2.trans hrR) hu) -
          ContinuousMap.toLp 2 volume.toSphere ℝ (polySphereSlice (radialTruncPoly u R M) s) := by
        simp only [diff, map_sub]
      rw [h1, hdiff, inner_basis_sub_trunc_eq_ite hR hs.1 (hs.2.trans hrR) hu M idx]
      split_ifs <;> ring
    rw [ENNReal.ofReal_mul (sq_nonneg s), show ∫ θ : S², g (s • (θ : ℝ³)) ∂volume.toSphere =
        ∑' idx : Idx3, if M < idx.1 then
          harmonicRadialCoeff u R idx ^ 2 * s ^ (2 * idx.1) else 0 from hsp,
      ENNReal.ofReal_tsum_of_nonneg (fun idx ↦ by
          split_ifs
          · exact mul_nonneg (sq_nonneg _) (pow_nonneg hs.1.le _)
          · exact le_rfl)
        hsum_term,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun idx ↦ ?_
    split_ifs with hM
    · rw [ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm (ENNReal.ofReal (s ^ 2)),
        ← ENNReal.ofReal_mul (sq_nonneg s), ← pow_add, add_comm 2]
    · simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_tsum fun idx ↦ by
    by_cases hM : M < idx.1
    · simp only [ite_eq_left hM]; exact Measurable.aemeasurable (by fun_prop)
    · simp only [ite_eq_right hM]; exact measurable_const.aemeasurable]
  refine tsum_congr fun idx ↦ ?_
  split_ifs with hM
  · rw [lintegral_const_mul _ (by fun_prop), ofReal_integral_Ioo_pow_sq hr0.le (2 * idx.1 + 2),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    push_cast
    ring_nf
  · simp

private lemma ofReal_ball_sq_eq_tsum {u : ℝ³ → ℝ} {R s₁ : ℝ} (hR : 0 < R)
    (hs0 : 0 < s₁) (hsR : s₁ < R) (hu : HarmonicOnNhd u (ball (0 : ℝ³) R)) :
    ENNReal.ofReal (∫ x in ball (0 : ℝ³) s₁, u x ^ 2) =
      ∑' idx : Idx3,
        ENNReal.ofReal
          (harmonicRadialCoeff u R idx ^ 2 * s₁ ^ (2 * idx.1 + 3) / (2 * (idx.1 : ℝ) + 3)) := by
  have hu_cont : ContinuousOn (fun x : ℝ³ ↦ u x ^ 2) (closedBall (0 : ℝ³) s₁) :=
    (hu.continuousOn.mono (closedBall_subset_ball hsR)).pow 2
  have hu_int : IntegrableOn (fun x : ℝ³ ↦ u x ^ 2) (ball (0 : ℝ³) s₁) volume :=
    (hu_cont.integrableOn_compact (isCompact_closedBall 0 s₁)).mono_set ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hu_int, finrank_euclideanSpace_fin,
    show (3 - 1 : ℕ) = 2 by rfl]
  simp only [smul_eq_mul]
  have hint_s : IntegrableOn (fun s : ℝ ↦
      s ^ 2 * ∫ θ : S², u (s • (θ : ℝ³)) ^ 2 ∂volume.toSphere) (Ioo 0 s₁) volume := by
    have hcont_sp : ContinuousOn (fun s : ℝ ↦ ∫ θ : S², u (s • (θ : ℝ³)) ^ 2 ∂volume.toSphere)
        (Icc 0 s₁) := hu_cont.integral_toSphere_smul
    exact (((continuous_pow 2).continuousOn (s := Icc 0 s₁)).mul hcont_sp).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hnn_s : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo 0 s₁)]
      fun s ↦ s ^ 2 * ∫ θ : S², u (s • (θ : ℝ³)) ^ 2 ∂volume.toSphere :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦
      mul_nonneg (sq_nonneg s) (integral_nonneg fun θ ↦ sq_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hint_s hnn_s]
  have hcongr : ∀ s ∈ Ioo (0 : ℝ) s₁,
      ENNReal.ofReal (s ^ 2 * ∫ θ : S², u (s • (θ : ℝ³)) ^ 2 ∂volume.toSphere) =
        ∑' idx : Idx3,
          ENNReal.ofReal (harmonicRadialCoeff u R idx ^ 2) *
            ENNReal.ofReal (s ^ (2 * idx.1 + 2)) := by
    intro s hs
    have hsp := integral_sphere_sq hR hs.1 (hs.2.trans hsR) hu
    have hsum_term : Summable (fun idx : Idx3 ↦
        harmonicRadialCoeff u R idx ^ 2 * s ^ (2 * idx.1)) := by
      let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
      let us := ContinuousMap.toLp 2 (volume : Measure ℝ³).toSphere ℝ
        (sphereSlice hs.1.le (hs.2.trans hsR) hu)
      refine (b.summable_inner_mul_inner us us).congr fun idx ↦ ?_
      have h1 : ⟪us, b idx⟫ = ⟪b idx, us⟫ := real_inner_comm _ _
      rw [h1, ← sphereModalCoeff_eq_inner hs.1.le (hs.2.trans hsR) hu idx,
        sphereModalCoeff_eq_radialCoeff_mul_pow hR hs.1 (hs.2.trans hsR) hu idx]
      ring
    rw [ENNReal.ofReal_mul (sq_nonneg s), hsp,
      ENNReal.ofReal_tsum_of_nonneg (fun idx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hs.1.le _))
        hsum_term,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun idx ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm (ENNReal.ofReal (s ^ 2)),
      ← ENNReal.ofReal_mul (sq_nonneg s), ← pow_add, add_comm 2]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    lintegral_tsum fun idx ↦ Measurable.aemeasurable (by fun_prop)]
  refine tsum_congr fun idx ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop), ofReal_integral_Ioo_pow_sq hs0.le (2 * idx.1 + 2),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  push_cast
  ring_nf

/-- **3D $L^2$ harmonic polynomial tail estimate**: for any `u` harmonic on `ball (0 : ℝ³) R`
(`0 < R`) belonging to `L²(ball 0 R)` and any `0 ≤ r ≤ R`, the $L^2(B_r)$ error against its
degree-`M` harmonic orthogonal projection decays as `(r / R) ^ (2 * M + 5)`. -/
theorem setIntegral_ball_sub_harmonicBallProjPoly_sq_le
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hu_mem : MemLp u 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R))) (M : ℕ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        (u x - eval (fun i ↦ x i) (harmonicBallProjPoly R M (hu_mem.toLp u))) ^ 2 ≤
      (r / R) ^ (2 * M + 5) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R, u x ^ 2 := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · rw [ball_zero, setIntegral_empty, zero_div, zero_pow (Nat.succ_ne_zero _), zero_mul]
  rcases hrR.eq_or_lt with rfl | hr_lt
  · rw [div_self hR.ne', one_pow, one_mul]
    let U := hu_mem.toLp u
    let Q := harmonicBallProjPoly r M U
    have hL : ∫ x in ball (0 : ℝ³) r, (u x - eval (fun i ↦ x i) Q) ^ 2 =
        ‖U - ballEvalToLp (Fin 3) r Q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub U (ballEvalToLp (Fin 3) r Q), hu_mem.coeFn_toLp,
        coeFn_ballEvalToLp r Q] with x hx hu_ae hq_ae
      rw [hx, Pi.sub_apply, hu_ae, hq_ae, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hR_int : ∫ x in ball (0 : ℝ³) r, u x ^ 2 = ‖U‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_mem.coeFn_toLp] with x hu_ae
      rw [hu_ae, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hproj : ballEvalToLp (Fin 3) r Q =
        (harmonicBallSubmodule (Fin 3) r M).starProjection U := by
      rw [ballEvalToLp_harmonicBallProjPoly, coe_harmonicBallProj_apply]
    have hle_norm : ‖U - (harmonicBallSubmodule (Fin 3) r M).starProjection U‖ ≤ ‖U‖ := by
      let P := (harmonicBallSubmodule (Fin 3) r M).starProjection U
      have horth : ⟪U - P, P⟫ = 0 :=
        (harmonicBallSubmodule (Fin 3) r M).starProjection_inner_eq_zero U P
          (Submodule.starProjection_apply_mem _ U)
      have hcomm : ⟪P, U - P⟫ = 0 := by rw [real_inner_comm]; exact horth
      have hsq : ‖U‖ ^ 2 = ‖U - P‖ ^ 2 + ‖P‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        have heq : U = (U - P) + P := (sub_add_cancel _ _).symm
        conv_lhs => rw [heq, inner_add_left, inner_add_right, inner_add_right, horth, hcomm]
        ring
      have hsq_le : ‖U - P‖ ^ 2 ≤ ‖U‖ ^ 2 := by linarith [sq_nonneg ‖P‖]
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    rw [hL, hR_int, hproj]
    exact pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
  rw [harmonicBallProjPoly_eq_radialTruncPoly hR hu hu_mem M]
  have hu_sq_int : IntegrableOn (fun x : ℝ³ ↦ u x ^ 2) (ball (0 : ℝ³) R) volume := by
    change Integrable (fun x : ℝ³ ↦ u x ^ 2) (volume.restrict (ball (0 : ℝ³) R))
    simpa [Real.norm_eq_abs, sq_abs] using hu_mem.integrable_sq
  have hstep (s₁ : ℝ) (hrs : r < s₁) (hsR : s₁ < R) :
      ∫ x in ball (0 : ℝ³) r, (u x - eval (fun i ↦ x i) (radialTruncPoly u R M)) ^ 2 ≤
        (r / s₁) ^ (2 * M + 5) * ∫ x in ball (0 : ℝ³) R, u x ^ 2 := by
    have hs0 : 0 < s₁ := hr_pos.trans hrs
    have hmono_int : ∫ x in ball (0 : ℝ³) s₁, u x ^ 2 ≤ ∫ x in ball (0 : ℝ³) R, u x ^ 2 :=
      setIntegral_mono_set hu_sq_int
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ ball_subset_ball hsR.le hx)
    have hLHS_enn :
        ENNReal.ofReal
            (∫ x in ball (0 : ℝ³) r,
              (u x - eval (fun i ↦ x i) (radialTruncPoly u R M)) ^ 2) ≤
          ENNReal.ofReal ((r / s₁) ^ (2 * M + 5) * ∫ x in ball (0 : ℝ³) s₁, u x ^ 2) := by
      rw [ofReal_ball_sub_trunc_eq_tsum hR hr_pos hr_lt hu M,
        ENNReal.ofReal_mul (pow_nonneg (div_nonneg hr0 hs0.le) _),
        ofReal_ball_sq_eq_tsum hR hs0 hsR hu, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun idx ↦ ?_
      split_ifs with hM
      · have hexp : 2 * M + 5 ≤ 2 * idx.1 + 3 := by omega
        have hr_le : r / s₁ ≤ 1 := (div_le_one hs0).mpr hrs.le
        have hpow_le : (r / s₁) ^ (2 * idx.1 + 3) ≤ (r / s₁) ^ (2 * M + 5) :=
          pow_le_pow_of_le_one (div_nonneg hr0 hs0.le) hr_le hexp
        have hc : 0 ≤ harmonicRadialCoeff u R idx ^ 2 * s₁ ^ (2 * idx.1 + 3) /
            (2 * (idx.1 : ℝ) + 3) :=
          div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hs0.le _)) (by positivity)
        have hterm : harmonicRadialCoeff u R idx ^ 2 * r ^ (2 * idx.1 + 3) /
              (2 * (idx.1 : ℝ) + 3) ≤
            (r / s₁) ^ (2 * M + 5) *
              (harmonicRadialCoeff u R idx ^ 2 * s₁ ^ (2 * idx.1 + 3) /
                (2 * (idx.1 : ℝ) + 3)) := by
          have hr_eq : r ^ (2 * idx.1 + 3) = (r / s₁) ^ (2 * idx.1 + 3) * s₁ ^ (2 * idx.1 + 3) := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hs0.ne')]
          rw [hr_eq]
          calc harmonicRadialCoeff u R idx ^ 2 *
                ((r / s₁) ^ (2 * idx.1 + 3) * s₁ ^ (2 * idx.1 + 3)) / (2 * (idx.1 : ℝ) + 3)
              = (r / s₁) ^ (2 * idx.1 + 3) *
                  (harmonicRadialCoeff u R idx ^ 2 * s₁ ^ (2 * idx.1 + 3) /
                    (2 * (idx.1 : ℝ) + 3)) := by ring
            _ ≤ (r / s₁) ^ (2 * M + 5) *
                  (harmonicRadialCoeff u R idx ^ 2 * s₁ ^ (2 * idx.1 + 3) /
                    (2 * (idx.1 : ℝ) + 3)) := mul_le_mul_of_nonneg_right hpow_le hc
        rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hr0 hs0.le) _)]
        exact ENNReal.ofReal_le_ofReal hterm
      · simp
    have h1 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (pow_nonneg (div_nonneg hr0 hs0.le) _) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hLHS_enn
    exact h1.trans (mul_le_mul_of_nonneg_left hmono_int (pow_nonneg (div_nonneg hr0 hs0.le) _))
  let s_seq (k : ℕ) : ℝ := R - (R - r) / ((k : ℝ) + 2)
  have hs_tend : Tendsto s_seq atTop (𝓝 R) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (R - r) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [s_seq] using tendsto_const_nhds.sub hdiv
  have hpow_tend : Tendsto (fun k : ℕ ↦
      (r / s_seq k) ^ (2 * M + 5) * ∫ x in ball (0 : ℝ³) R, u x ^ 2) atTop
      (𝓝 ((r / R) ^ (2 * M + 5) * ∫ x in ball (0 : ℝ³) R, u x ^ 2)) :=
    ((tendsto_const_nhds.div hs_tend hR.ne').pow (2 * M + 5)).mul tendsto_const_nhds
  refine ge_of_tendsto hpow_tend (Eventually.of_forall fun k ↦ hstep (s_seq k) ?_ ?_)
  · have hlt : (R - r) / ((k : ℝ) + 2) < R - r :=
      div_lt_self (sub_pos.mpr hr_lt) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp only [s_seq]; linarith
  · have hpos : 0 < (R - r) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hr_lt) (by positivity)
    dsimp only [s_seq]; linarith

private lemma eLpNorm_two_sq_eq_setIntegral_sq (f : ℝ³ → ℝ) (r : ℝ)
    (hf : MemLp f 2 (volume.restrict (ball (0 : ℝ³) r))) :
    (eLpNorm f 2 (volume.restrict (ball (0 : ℝ³) r))).toReal ^ 2 =
      ∫ x in ball (0 : ℝ³) r, f x ^ 2 := by
  have h1 := congrArg ENNReal.toReal (MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)] at h1
  have hnorm_sq : (fun x : ℝ³ ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal) = fun x ↦ f x ^ 2 := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq] at h1
  rw [h1, show (2 : ℝ≥0∞).toReal = 2 by rfl, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

/-- **`eLpNorm` form of the 3D $L^2$ harmonic tail estimate**: for `0 ≤ r ≤ R`, `0 < R`,
`u` harmonic on `ball (0 : ℝ³) R` in `L²(ball 0 R)`,
`‖u - Π^R_{\mathrm{harm},M} u‖_{L^2(B_r)} ≤ (r / R)^{M + 5/2} ‖u‖_{L^2(B_R)}`. -/
theorem eLpNorm_sub_harmonicBallProjPoly_two_le
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hu_mem : MemLp u 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R))) (M : ℕ) :
    eLpNorm (fun x ↦ u x - eval (fun i ↦ x i) (harmonicBallProjPoly R M (hu_mem.toLp u))) 2
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) r)) ≤
      ENNReal.ofReal ((r / R) ^ ((M : ℝ) + 5 / 2)) *
        eLpNorm u 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) := by
  let Q := harmonicBallProjPoly R M (hu_mem.toLp u)
  have hsub_mem :
      MemLp (fun x ↦ u x - eval (fun i ↦ x i) Q) 2 (volume.restrict (ball (0 : ℝ³) r)) :=
    (hu_mem.sub (memLp_eval_ball (Fin 3) R Q)).mono_measure
      (Measure.restrict_mono (ball_subset_ball hrR) le_rfl)
  have hLHS_ne : eLpNorm (fun x ↦ u x - eval (fun i ↦ x i) Q) 2
      (volume.restrict (ball (0 : ℝ³) r)) ≠ ⊤ := hsub_mem.eLpNorm_lt_top.ne
  have hRHS_ne : eLpNorm u 2 (volume.restrict (ball (0 : ℝ³) R)) ≠ ⊤ := hu_mem.eLpNorm_lt_top.ne
  have hsq := setIntegral_ball_sub_harmonicBallProjPoly_sq_le hr0 hrR hR hu hu_mem M
  rw [← eLpNorm_two_sq_eq_setIntegral_sq _ r hsub_mem,
    ← eLpNorm_two_sq_eq_setIntegral_sq u R hu_mem] at hsq
  have hdiv0 : 0 ≤ r / R := div_nonneg hr0 hR.le
  have hexp : ((r / R) ^ ((M : ℝ) + 5 / 2)) ^ 2 = (r / R) ^ (2 * M + 5) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdiv0,
      show ((M : ℝ) + 5 / 2) * ((2 : ℕ) : ℝ) = ((2 * M + 5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [← hexp, ← mul_pow] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq ENNReal.toReal_nonneg,
    Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hdiv0 _) ENNReal.toReal_nonneg)] at hsqrt
  rw [← ENNReal.ofReal_toReal hLHS_ne, ← ENNReal.ofReal_toReal hRHS_ne,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hdiv0 _)]
  exact ENNReal.ofReal_le_ofReal hsqrt

/-- Weakly harmonic form of `setIntegral_ball_sub_harmonicBallProjPoly_sq_le` via Weyl's lemma. -/
theorem setIntegral_ball_sub_harmonicBallProjPoly_sq_le_of_weaklyHarmonicOn
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (hw : WeaklyHarmonicOn volume ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) R, isOpen_ball⟩ w)
    (hw_mem : MemLp w 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R))) (M : ℕ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        (w x - eval (fun i ↦ x i) (harmonicBallProjPoly R M (hw_mem.toLp w))) ^ 2 ≤
      (r / R) ^ (2 * M + 5) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R, w x ^ 2 := by
  obtain ⟨u, hu, hwu⟩ := hw.exists_harmonicOnNhd_ae_eq
  have hu_mem : MemLp u 2 (volume.restrict (ball (0 : ℝ³) R)) := hw_mem.ae_eq hwu
  have hlp : hw_mem.toLp w = hu_mem.toLp u := by
    apply Lp.ext
    exact hw_mem.coeFn_toLp.trans (hwu.trans hu_mem.coeFn_toLp.symm)
  rw [hlp]
  have hwur : w =ᵐ[volume.restrict (ball (0 : ℝ³) r)] u :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) hwu
  have hintL : ∫ x in ball (0 : ℝ³) r,
      (w x - eval (fun i ↦ x i) (harmonicBallProjPoly R M (hu_mem.toLp u))) ^ 2 =
      ∫ x in ball (0 : ℝ³) r,
        (u x - eval (fun i ↦ x i) (harmonicBallProjPoly R M (hu_mem.toLp u))) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hwur] with x hx
    rw [hx]
  have hintR : ∫ x in ball (0 : ℝ³) R, w x ^ 2 = ∫ x in ball (0 : ℝ³) R, u x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hwu] with x hx
    rw [hx]
  rw [hintL, hintR]
  exact setIntegral_ball_sub_harmonicBallProjPoly_sq_le hr0 hrR hR hu hu_mem M

/-- Weakly harmonic `eLpNorm` form of the 3D $L^2$ harmonic tail estimate. -/
theorem eLpNorm_sub_harmonicBallProjPoly_two_le_of_weaklyHarmonicOn
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (hw : WeaklyHarmonicOn volume ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) R, isOpen_ball⟩ w)
    (hw_mem : MemLp w 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R))) (M : ℕ) :
    eLpNorm (fun x ↦ w x - eval (fun i ↦ x i) (harmonicBallProjPoly R M (hw_mem.toLp w))) 2
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) r)) ≤
      ENNReal.ofReal ((r / R) ^ ((M : ℝ) + 5 / 2)) *
        eLpNorm w 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) := by
  obtain ⟨u, hu, hwu⟩ := hw.exists_harmonicOnNhd_ae_eq
  change w =ᵐ[volume.restrict (ball (0 : ℝ³) R)] u at hwu
  have hu_mem : MemLp u 2 (volume.restrict (ball (0 : ℝ³) R)) := hw_mem.ae_eq hwu
  have hlp : hw_mem.toLp w = hu_mem.toLp u := by
    apply Lp.ext
    exact hw_mem.coeFn_toLp.trans (hwu.trans hu_mem.coeFn_toLp.symm)
  rw [hlp, eLpNorm_congr_ae hwu]
  have hwur : w =ᵐ[volume.restrict (ball (0 : ℝ³) r)] u :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) hwu
  have hsub_eq : (fun x ↦ w x - eval (fun i ↦ x i) (harmonicBallProjPoly R M (hu_mem.toLp u))) =ᵐ[
      volume.restrict (ball (0 : ℝ³) r)]
      fun x ↦ u x - eval (fun i ↦ x i) (harmonicBallProjPoly R M (hu_mem.toLp u)) := by
    filter_upwards [hwur] with x hx
    rw [hx]
  rw [eLpNorm_congr_ae hsub_eq]
  exact eLpNorm_sub_harmonicBallProjPoly_two_le hr0 hrR hR hu hu_mem M

end ThreeDimHarmonicTail

/-! ### Section 2: $L^{3/2} \to L^2$ interior bound and $L^{3/2}$ harmonic tail decay -/

section ThreeHalvesHarmonicTail

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Interior $L^{3/2}$-to-$L^2$ `eLpNorm` estimate for harmonic functions**: for `ρ < R`,
there is `C ≥ 0` depending only on `ρ, R` such that every function harmonic on `ball (0 : ℝ³) R`
and in `L^{3/2}(B_R)` satisfies `‖u‖_{L^2(B_ρ)} ≤ C ‖u‖_{L^{3/2}(B_R)}`. -/
theorem exists_eLpNorm_two_le_eLpNorm_three_halves_of_harmonicOnNhd
    {ρ R : ℝ} (hρR : ρ < R) :
    ∃ C : ℝ≥0, ∀ {u : EuclideanSpace ℝ (Fin 3) → ℝ},
      HarmonicOnNhd u (ball (0 : EuclideanSpace ℝ (Fin 3)) R) →
      MemLp u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) →
        eLpNorm u 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) ρ)) ≤
          C * eLpNorm u ((3 : ℝ≥0∞) / 2)
            (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) := by
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_eLpNorm_and_eLpNorm_fderiv_le_integral_norm_of_harmonicOnNhd
      (E := ℝ³) (F := ℝ) (μ := volume) 0 hρR
  have h132 : (1 : ℝ≥0∞) ≤ (3 : ℝ≥0∞) / 2 := by
    rw [show (1 : ℝ≥0∞) = (2 : ℝ≥0∞) / 2 from (ENNReal.div_self two_ne_zero
      ENNReal.ofNat_ne_top).symm]
    exact ENNReal.div_le_div_right (by norm_num) 2
  have hfin : IsFiniteMeasure ((volume : Measure ℝ³).restrict (ball (0 : ℝ³) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let V_R : ℝ≥0∞ := volume (ball (0 : ℝ³) R)
  let V_ρ : ℝ≥0∞ := volume (ball (0 : ℝ³) ρ)
  have hVR_lt : V_R < ⊤ := measure_ball_lt_top
  have hVρ_lt : V_ρ < ⊤ := measure_ball_lt_top
  let K : ℝ≥0 := ((V_ρ ^ (1 / 2 : ℝ)).toNNReal * C₀ * (V_R ^ (1 / 3 : ℝ)).toNNReal)
  refine ⟨K, fun {u} hu hu32 ↦ ?_⟩
  have hu1 : IntegrableOn u (ball (0 : ℝ³) R) volume := by
    rw [IntegrableOn, ← memLp_one_iff_integrable]
    exact hu32.mono_exponent h132
  have h2 := (hC₀ hu hu1 2).1
  have hholder := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := u) (μ := volume.restrict (ball (0 : ℝ³) R)) h132 zero_lt_one
  have hrpow1 : (1 / (1 : ℝ≥0∞).toReal - 1 / ((3 : ℝ≥0∞) / 2).toReal) = (1 / 3 : ℝ) := by
    rw [ENNReal.toReal_one, ENNReal.toReal_div]; norm_num
  have heq_int : ENNReal.ofReal (∫ z in ball (0 : ℝ³) R, ‖u z‖) =
      eLpNorm u 1 (volume.restrict (ball (0 : ℝ³) R)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · simp_rw [← ofReal_norm]
      exact ofReal_integral_eq_lintegral_ofReal hu1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    · exact hu1.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, hrpow1, ← heq_int] at hholder
  have hpow2 : (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [hpow2] at h2
  have hC_nn : ENNReal.ofReal ((C₀ : ℝ) * ∫ z in ball (0 : ℝ³) R, ‖u z‖) =
      (C₀ : ℝ≥0∞) * ENNReal.ofReal (∫ z in ball (0 : ℝ³) R, ‖u z‖) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C₀), ENNReal.ofReal_coe_nnreal]
  rw [hC_nn] at h2
  have hstep : eLpNorm u 2 (volume.restrict (ball (0 : ℝ³) ρ)) ≤
      (V_ρ ^ (1 / 2 : ℝ) * C₀ * V_R ^ (1 / 3 : ℝ)) *
        eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R)) := by
    refine h2.trans ?_
    calc V_ρ ^ (1 / 2 : ℝ) * ((C₀ : ℝ≥0∞) * ENNReal.ofReal (∫ z in ball (0 : ℝ³) R, ‖u z‖))
        ≤ V_ρ ^ (1 / 2 : ℝ) * ((C₀ : ℝ≥0∞) *
            (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R)) *
              V_R ^ (1 / 3 : ℝ))) := by gcongr
      _ = (V_ρ ^ (1 / 2 : ℝ) * C₀ * V_R ^ (1 / 3 : ℝ)) *
            eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R)) := by ring
  have hVρ_rpow : V_ρ ^ (1 / 2 : ℝ) = ((V_ρ ^ (1 / 2 : ℝ)).toNNReal : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hVρ_lt.ne).ne).symm
  have hVR_rpow : V_R ^ (1 / 3 : ℝ) = ((V_R ^ (1 / 3 : ℝ)).toNNReal : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hVR_lt.ne).ne).symm
  refine hstep.trans_eq ?_
  rw [hVρ_rpow, hVR_rpow]
  push_cast [K]
  ring

/-- Helper: every function harmonic on `ball (0 : ℝ³) R` and in `L^{3/2}(B_R)` lies in
`L^2(B_ρ)` for all `ρ < R`. -/
theorem memLp_two_ball_of_harmonicOnNhd_of_memLp_three_halves
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} {ρ R : ℝ} (hρR : ρ < R)
    (hu : HarmonicOnNhd u (ball (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hu32 : MemLp u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R))) :
    MemLp u 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) ρ)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_two_le_eLpNorm_three_halves_of_harmonicOnNhd hρR
  exact (hC hu hu32).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu32.eLpNorm_lt_top)

/-- **Interior $L^{3/2}$-to-$L^2$ integral estimate for harmonic functions**: for `ρ < R`,
there is `C : ℝ≥0` depending only on `ρ, R` such that every `u` harmonic on `ball (0 : ℝ³) R`
with `u ∈ L^{3/2}(B_R)` satisfies
`∫_{B_ρ} u(x)^2 dx ≤ C * (∫_{B_R} |u(z)|^{3/2} dz)^{4/3}`. -/
theorem exists_integral_sq_ball_le_rpow_three_halves_of_harmonicOnNhd
    {ρ R : ℝ} (hρR : ρ < R) :
    ∃ C : ℝ≥0, ∀ {u : EuclideanSpace ℝ (Fin 3) → ℝ},
      HarmonicOnNhd u (ball (0 : EuclideanSpace ℝ (Fin 3)) R) →
      MemLp u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, u x ^ 2 ≤
          (C : ℝ) * (∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
            |u z| ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_two_le_eLpNorm_three_halves_of_harmonicOnNhd hρR
  refine ⟨C₀ ^ 2, fun {u} hu hu32 ↦ ?_⟩
  have hle := hC₀ hu hu32
  have hu2 := memLp_two_ball_of_harmonicOnNhd_of_memLp_three_halves hρR hu hu32
  have hne32 : eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R)) ≠ ⊤ :=
    hu32.eLpNorm_lt_top.ne
  have htoReal : (eLpNorm u 2 (volume.restrict (ball (0 : ℝ³) ρ))).toReal ≤
      (C₀ : ℝ) * (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hne32) hle
    simpa [ENNReal.toReal_mul] using this
  have h32_ne_zero : ((3 : ℝ≥0∞) / 2) ≠ 0 := by norm_num
  have h32_ne_top : ((3 : ℝ≥0∞) / 2) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top two_ne_zero
  have h32_toReal : ((3 : ℝ≥0∞) / 2).toReal = (3 : ℝ) / 2 := by
    rw [ENNReal.toReal_div]; norm_num
  have h32_eq := congrArg ENNReal.toReal (MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
    h32_ne_zero h32_ne_top hu32)
  have h32_norm : (fun z : ℝ³ ↦ ‖u z‖ ^ ((3 : ℝ≥0∞) / 2).toReal) =
      fun z ↦ |u z| ^ ((3 : ℝ) / 2) := by
    ext z; rw [h32_toReal, Real.norm_eq_abs]
  rw [h32_norm, h32_toReal, ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)] at h32_eq
  have h32_clean : (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))).toReal ^ 2 =
      (∫ z in ball (0 : ℝ³) R, |u z| ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3) := by
    rw [h32_eq, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    norm_num
  calc ∫ x in ball (0 : ℝ³) ρ, u x ^ 2
      = (eLpNorm u 2 (volume.restrict (ball (0 : ℝ³) ρ))).toReal ^ 2 :=
        (eLpNorm_two_sq_eq_setIntegral_sq u ρ hu2).symm
    _ ≤ ((C₀ : ℝ) * (eLpNorm u ((3 : ℝ≥0∞) / 2)
          (volume.restrict (ball (0 : ℝ³) R))).toReal) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
    _ = ((C₀ ^ 2 : ℝ≥0) : ℝ) *
          (∫ z in ball (0 : ℝ³) R, |u z| ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3) := by
        rw [mul_pow, h32_clean]; push_cast; rfl

/-- **`L^{3/2}` harmonic polynomial tail estimate (`eLpNorm` form)**: for `0 ≤ r ≤ ρ < R`
with `0 < ρ`, there exists `C : ℝ≥0` depending only on `r, ρ, R` such that for every `M : ℕ`,
every `u` harmonic on `ball (0 : ℝ³) R` with `u ∈ L^{3/2}(B_R)` (and any `hu2 : MemLp u 2 B_ρ`),
`‖u - Π^ρ_{\mathrm{harm},M} u‖_{L^{3/2}(B_r)} ≤ C (r / ρ)^{M + 5/2} ‖u‖_{L^{3/2}(B_R)}`. -/
theorem exists_eLpNorm_three_halves_sub_harmonicBallProjPoly_le
    {r ρ R : ℝ} (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (hρ0 : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) {u : EuclideanSpace ℝ (Fin 3) → ℝ},
      HarmonicOnNhd u (ball (0 : EuclideanSpace ℝ (Fin 3)) R) →
      MemLp u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) →
      ∀ (hu2 : MemLp u 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) ρ))),
        eLpNorm (fun x ↦ u x - eval (fun i ↦ x i) (harmonicBallProjPoly ρ M (hu2.toLp u)))
            ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) r)) ≤
          C * ENNReal.ofReal ((r / ρ) ^ ((M : ℝ) + 5 / 2)) *
            eLpNorm u ((3 : ℝ≥0∞) / 2)
              (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) := by
  obtain ⟨Cint, hCint⟩ := exists_eLpNorm_two_le_eLpNorm_three_halves_of_harmonicOnNhd hρR
  have hfin : IsFiniteMeasure ((volume : Measure ℝ³).restrict (ball (0 : ℝ³) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let V_r : ℝ≥0∞ := volume (ball (0 : ℝ³) r)
  have hVr_lt : V_r < ⊤ := measure_ball_lt_top
  refine ⟨(V_r ^ (1 / 6 : ℝ)).toNNReal * Cint, fun M {u} hu hu32 hu2 ↦ ?_⟩
  let Q := harmonicBallProjPoly ρ M (hu2.toLp u)
  let f : ℝ³ → ℝ := fun x ↦ u x - eval (fun i ↦ x i) Q
  have h32_2 : ((3 : ℝ≥0∞) / 2) ≤ 2 := by
    conv_rhs => rw [show (2 : ℝ≥0∞) = (4 : ℝ≥0∞) / 2 by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right two_ne_zero
        ENNReal.ofNat_ne_top]]
    exact ENNReal.div_le_div_right (by norm_num : (3 : ℝ≥0∞) ≤ 4) 2
  have h32_pos : (0 : ℝ≥0∞) < (3 : ℝ≥0∞) / 2 := ENNReal.div_pos (by norm_num) ENNReal.ofNat_ne_top
  have hhold := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := f) (μ := volume.restrict (ball (0 : ℝ³) r)) h32_2 h32_pos
  have hexp : (1 / ((3 : ℝ≥0∞) / 2).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 6 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  rw [Measure.restrict_apply_univ, hexp] at hhold
  have huρ : HarmonicOnNhd u (ball (0 : ℝ³) ρ) := hu.mono (ball_subset_ball hρR.le)
  have hL2_tail := eLpNorm_sub_harmonicBallProjPoly_two_le hr0 hrρ hρ0 huρ hu2 M
  have hVr_eq : V_r ^ (1 / 6 : ℝ) = ((V_r ^ (1 / 6 : ℝ)).toNNReal : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hVr_lt.ne).ne).symm
  calc eLpNorm f ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) r))
      ≤ eLpNorm f 2 (volume.restrict (ball (0 : ℝ³) r)) * V_r ^ (1 / 6 : ℝ) := hhold
    _ ≤ (ENNReal.ofReal ((r / ρ) ^ ((M : ℝ) + 5 / 2)) *
          eLpNorm u 2 (volume.restrict (ball (0 : ℝ³) ρ))) * V_r ^ (1 / 6 : ℝ) := by gcongr
    _ ≤ (ENNReal.ofReal ((r / ρ) ^ ((M : ℝ) + 5 / 2)) *
          ((Cint : ℝ≥0∞) * eLpNorm u ((3 : ℝ≥0∞) / 2)
            (volume.restrict (ball (0 : ℝ³) R)))) * V_r ^ (1 / 6 : ℝ) := by
        gcongr; exact hCint hu hu32
    _ = (((V_r ^ (1 / 6 : ℝ)).toNNReal * Cint : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal ((r / ρ) ^ ((M : ℝ) + 5 / 2)) *
          eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R)) := by
        conv_lhs => rw [hVr_eq]
        push_cast
        ring

/-- **`L^{3/2}` harmonic polynomial tail estimate (integral form)**: for `0 ≤ r ≤ ρ < R`
with `0 < ρ`, there exists `C : ℝ≥0` depending only on `r, ρ, R` such that for every `M : ℕ`,
every `u` harmonic on `ball (0 : ℝ³) R` with `u ∈ L^{3/2}(B_R)` (and `hu2 : MemLp u 2 B_ρ`),
`∫_{B_r} |u - Π^ρ_{\mathrm{harm},M} u|^{3/2} ≤ C * ((r / ρ)^{M + 5/2})^{3/2} ∫_{B_R} |u|^{3/2}`. -/
theorem exists_rpow_three_halves_ball_sub_harmonicBallProjPoly_le
    {r ρ R : ℝ} (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (hρ0 : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) {u : EuclideanSpace ℝ (Fin 3) → ℝ},
      HarmonicOnNhd u (ball (0 : EuclideanSpace ℝ (Fin 3)) R) →
      MemLp u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) →
      ∀ (hu2 : MemLp u 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) ρ))),
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r,
            |u x - eval (fun i ↦ x i) (harmonicBallProjPoly ρ M (hu2.toLp u))| ^ ((3 : ℝ) / 2) ≤
          (C : ℝ) * ((r / ρ) ^ ((M : ℝ) + 5 / 2)) ^ ((3 : ℝ) / 2) *
            ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) R, |u z| ^ ((3 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_three_halves_sub_harmonicBallProjPoly_le hr0 hrρ hρ0 hρR
  refine ⟨⟨(C₀ : ℝ) ^ ((3 : ℝ) / 2), Real.rpow_nonneg C₀.2 _⟩, fun M {u} hu hu32 hu2 ↦ ?_⟩
  let Q := harmonicBallProjPoly ρ M (hu2.toLp u)
  let f : ℝ³ → ℝ := fun x ↦ u x - eval (fun i ↦ x i) Q
  have hfin_r : IsFiniteMeasure ((volume : Measure ℝ³).restrict (ball (0 : ℝ³) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h32_2 : ((3 : ℝ≥0∞) / 2) ≤ 2 := by
    conv_rhs => rw [show (2 : ℝ≥0∞) = (4 : ℝ≥0∞) / 2 by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right two_ne_zero
        ENNReal.ofNat_ne_top]]
    exact ENNReal.div_le_div_right (by norm_num : (3 : ℝ≥0∞) ≤ 4) 2
  have hf_mem : MemLp f ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) r)) := by
    have hq_mem : MemLp (fun x : ℝ³ ↦ eval (fun i ↦ x i) Q) ((3 : ℝ≥0∞) / 2)
        (volume.restrict (ball (0 : ℝ³) r)) :=
      (memLp_eval_ball (Fin 3) r Q).mono_exponent h32_2
    exact (hu32.mono_measure (Measure.restrict_mono (ball_subset_ball (hrρ.trans hρR.le))
      le_rfl)).sub hq_mem
  have hle := hC₀ M hu hu32 hu2
  have htoReal : (eLpNorm f ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) r))).toReal ≤
      (C₀ : ℝ) * (r / ρ) ^ ((M : ℝ) + 5 / 2) *
        (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))).toReal := by
    have hne : ((C₀ : ℝ≥0∞) * ENNReal.ofReal ((r / ρ) ^ ((M : ℝ) + 5 / 2)) *
        eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        hu32.eLpNorm_lt_top.ne
    have htr := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (div_nonneg hr0 hρ0.le) _)] at htr
  have h32_ne_zero : ((3 : ℝ≥0∞) / 2) ≠ 0 := by norm_num
  have h32_ne_top : ((3 : ℝ≥0∞) / 2) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top two_ne_zero
  have h32_toReal : ((3 : ℝ≥0∞) / 2).toReal = (3 : ℝ) / 2 := by
    rw [ENNReal.toReal_div]; norm_num
  have hpow : (eLpNorm f ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) r))).toReal ^
        ((3 : ℝ) / 2) ≤
      ((C₀ : ℝ) ^ ((3 : ℝ) / 2) * ((r / ρ) ^ ((M : ℝ) + 5 / 2)) ^ ((3 : ℝ) / 2)) *
        (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))).toReal ^
          ((3 : ℝ) / 2) := by
    calc (eLpNorm f ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) r))).toReal ^
          ((3 : ℝ) / 2)
        ≤ ((C₀ : ℝ) * (r / ρ) ^ ((M : ℝ) + 5 / 2) *
            (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))).toReal) ^
              ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (by norm_num)
      _ = ((C₀ : ℝ) * (r / ρ) ^ ((M : ℝ) + 5 / 2)) ^ ((3 : ℝ) / 2) *
            (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))).toReal ^
              ((3 : ℝ) / 2) :=
          Real.mul_rpow
            (mul_nonneg C₀.2 (Real.rpow_nonneg (div_nonneg hr0 hρ0.le) ((M : ℝ) + 5 / 2)))
            ENNReal.toReal_nonneg
      _ = ((C₀ : ℝ) ^ ((3 : ℝ) / 2) * ((r / ρ) ^ ((M : ℝ) + 5 / 2)) ^ ((3 : ℝ) / 2)) *
            (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))).toReal ^
              ((3 : ℝ) / 2) := by
          have hmul := Real.mul_rpow (x := (C₀ : ℝ))
            (y := (r / ρ) ^ ((M : ℝ) + 5 / 2)) (z := (3 : ℝ) / 2)
            C₀.2 (Real.rpow_nonneg (div_nonneg hr0 hρ0.le) ((M : ℝ) + 5 / 2))
          rw [hmul]
  have hf_eq : (eLpNorm f ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) r))).toReal ^
      ((3 : ℝ) / 2) = ∫ x in ball (0 : ℝ³) r, |f x| ^ ((3 : ℝ) / 2) := by
    have he := congrArg ENNReal.toReal (MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
      h32_ne_zero h32_ne_top hf_mem)
    have hfn : (fun x : ℝ³ ↦ ‖f x‖ ^ ((3 : ℝ≥0∞) / 2).toReal) = fun x ↦ |f x| ^ ((3 : ℝ) / 2) := by
      ext x; rw [h32_toReal, Real.norm_eq_abs]
    rw [hfn, h32_toReal, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)] at he
    rw [he, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  have hu_eq : (eLpNorm u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R))).toReal ^
      ((3 : ℝ) / 2) = ∫ z in ball (0 : ℝ³) R, |u z| ^ ((3 : ℝ) / 2) := by
    have he := congrArg ENNReal.toReal (MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
      h32_ne_zero h32_ne_top hu32)
    have hfn : (fun z : ℝ³ ↦ ‖u z‖ ^ ((3 : ℝ≥0∞) / 2).toReal) = fun z ↦ |u z| ^ ((3 : ℝ) / 2) := by
      ext z; rw [h32_toReal, Real.norm_eq_abs]
    rw [hfn, h32_toReal, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)] at he
    rw [he, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  rw [hf_eq, hu_eq] at hpow
  exact hpow

/-- Weakly harmonic `eLpNorm` form of the 3D $L^{3/2}$ harmonic tail estimate. -/
theorem exists_eLpNorm_three_halves_sub_harmonicBallProjPoly_le_of_weaklyHarmonicOn
    {r ρ R : ℝ} (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (hρ0 : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) {w : EuclideanSpace ℝ (Fin 3) → ℝ},
      WeaklyHarmonicOn volume ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) R, isOpen_ball⟩ w →
      MemLp w ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) →
      ∀ (hw2 : MemLp w 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) ρ))),
        eLpNorm (fun x ↦ w x - eval (fun i ↦ x i) (harmonicBallProjPoly ρ M (hw2.toLp w)))
            ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) r)) ≤
          C * ENNReal.ofReal ((r / ρ) ^ ((M : ℝ) + 5 / 2)) *
            eLpNorm w ((3 : ℝ≥0∞) / 2)
              (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_three_halves_sub_harmonicBallProjPoly_le hr0 hrρ hρ0 hρR
  refine ⟨C, fun M {w} hw hw32 hw2 ↦ ?_⟩
  obtain ⟨u, hu, hwu⟩ := hw.exists_harmonicOnNhd_ae_eq
  change w =ᵐ[volume.restrict (ball (0 : ℝ³) R)] u at hwu
  have hu32 : MemLp u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R)) := hw32.ae_eq hwu
  have hwuρ : w =ᵐ[volume.restrict (ball (0 : ℝ³) ρ)] u :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR.le) hwu
  have hu2 : MemLp u 2 (volume.restrict (ball (0 : ℝ³) ρ)) := hw2.ae_eq hwuρ
  have hlp : hw2.toLp w = hu2.toLp u := by
    apply Lp.ext
    exact hw2.coeFn_toLp.trans (hwuρ.trans hu2.coeFn_toLp.symm)
  have hwur : w =ᵐ[volume.restrict (ball (0 : ℝ³) r)] u :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (hrρ.trans hρR.le)) hwu
  have hsub_eq : (fun x ↦ w x - eval (fun i ↦ x i) (harmonicBallProjPoly ρ M (hw2.toLp w))) =ᵐ[
      volume.restrict (ball (0 : ℝ³) r)]
      fun x ↦ u x - eval (fun i ↦ x i) (harmonicBallProjPoly ρ M (hu2.toLp u)) := by
    rw [hlp]
    filter_upwards [hwur] with x hx
    rw [hx]
  rw [eLpNorm_congr_ae hsub_eq, eLpNorm_congr_ae hwu]
  exact hC M hu hu32 hu2

/-- Weakly harmonic helper: every `WeaklyHarmonicOn` function in `L^{3/2}(B_R)` belongs to
`L^2(B_ρ)` for all `ρ < R`. -/
theorem memLp_two_ball_of_weaklyHarmonicOn_of_memLp_three_halves
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} {ρ R : ℝ} (hρR : ρ < R)
    (hw : WeaklyHarmonicOn volume ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) R, isOpen_ball⟩ w)
    (hw32 : MemLp w ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R))) :
    MemLp w 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) ρ)) := by
  obtain ⟨u, hu, hwu⟩ := hw.exists_harmonicOnNhd_ae_eq
  change w =ᵐ[volume.restrict (ball (0 : ℝ³) R)] u at hwu
  have hu32 : MemLp u ((3 : ℝ≥0∞) / 2) (volume.restrict (ball (0 : ℝ³) R)) := hw32.ae_eq hwu
  have hu2 := memLp_two_ball_of_harmonicOnNhd_of_memLp_three_halves hρR hu hu32
  exact hu2.ae_eq
    (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR.le) hwu))

end ThreeHalvesHarmonicTail

end MvPolynomial
