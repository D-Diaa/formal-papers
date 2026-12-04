module

public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma

/-!
# Wolff's Proof of the Two-Generator Carleson Corona Theorem on $B(0, 1)$

This module develops a self-contained, pure-proof under standard Lean axioms of the $n = 2$
Carleson corona theorem on the
unit disc $B(0, 1) \subset \mathbb{C}$ via Wolff's $\bar{\partial}$ method:

1. **Polar Green–Laplacian and Littlewood–Paley identities** for $C^2$ functions on $B(0, R)$
   ($R > 1$) using 1D radial integration by parts.
2. **Conformal Carleson-measure estimate** for $|f'|^2 \log(1/|z|)\, dA$ when $\|f\|_\infty \le 1$.
3. **Carleson $H^2$ embedding on $B(0, 1)$** via Poisson-kernel majorization and
   `PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure`.
4. **Wolff's $H^1$-duality estimate** for $\bar{\partial} b = G$, elementary polynomial
   $H^1 = H^2 \cdot H^2$ factorization, Hahn–Banach / $L^\infty$ correction, and Montel exhaustion.
-/

public section

open Set Metric Filter MeasureTheory Complex TauCeti
open scoped ComplexConjugate Topology Real Interval ENNReal NNReal

namespace Complex

namespace CoronaWolff

/-! ### Section 1: Polar Green–Laplacian and Littlewood–Paley identities -/

/-- Complex Laplacian $4 \partial \bar{\partial} u$ of $u : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def laplacianC (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  4 * wirtingerDeriv (fun y ↦ conjWirtingerDeriv u y 1) z 1

/-- Definitional unfolding of `Complex.CoronaWolff.laplacianC`. -/
theorem laplacianC_def (u : ℂ → ℂ) (z : ℂ) :
    laplacianC u z = 4 * wirtingerDeriv (fun y ↦ conjWirtingerDeriv u y 1) z 1 := by
  rw [laplacianC]

/-- For a $C^2$ function $u : \mathbb{C} \to \mathbb{C}$, $4 \partial \bar{\partial} u(z)$ equals
the sum of real second directional derivatives $D^2 u(z)(1, 1) + D^2 u(z)(i, i)$. -/
theorem laplacianC_eq_fderiv_add {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    laplacianC u z =
      fderiv ℝ (fun y ↦ fderiv ℝ u y 1) z 1 +
        fderiv ℝ (fun y ↦ fderiv ℝ u y I) z I := by
  have hfu : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ u y 1)
      ((fderiv ℝ (fderiv ℝ u) z).flip 1) z := by
    simpa using hfu.clm_apply (hasFDerivAt_const (1 : ℂ) z)
  have hI : HasFDerivAt (fun y ↦ fderiv ℝ u y I)
      ((fderiv ℝ (fderiv ℝ u) z).flip I) z := by
    simpa using hfu.clm_apply (hasFDerivAt_const I z)
  have hsymm : fderiv ℝ (fderiv ℝ u) z 1 I = fderiv ℝ (fderiv ℝ u) z I 1 :=
    hu.isSymmSndFDerivAt (by norm_num) 1 I
  have hbar : HasFDerivAt (fun y ↦ conjWirtingerDeriv u y 1)
      ((2 : ℂ)⁻¹ • (((fderiv ℝ (fderiv ℝ u) z).flip 1) +
        I • ((fderiv ℝ (fderiv ℝ u) z).flip I))) z := by
    have hcomb := ((h1.add (hI.const_smul I)).const_smul (2 : ℂ)⁻¹)
    refine hcomb.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    simp [conjWirtingerDeriv_apply]
  rw [laplacianC, wirtingerDeriv_apply, hbar.fderiv, h1.fderiv, hI.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add,
    Pi.smul_apply, Pi.add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm]
  ring_nf
  simp only [I_sq]
  ring

/-- Rotational invariance of $D^2 u(z)(e, e) + D^2 u(z)(ie, ie)$ for unit $e = e^{i\theta}$. -/
theorem sndFDeriv_rotate_add {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (θ : ℝ) :
    fderiv ℝ (fderiv ℝ u) z (Complex.exp (θ * I)) (Complex.exp (θ * I)) +
        fderiv ℝ (fderiv ℝ u) z (I * Complex.exp (θ * I)) (I * Complex.exp (θ * I)) =
      laplacianC u z := by
  rw [laplacianC_eq_fderiv_add hu]
  have hfu : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ u y 1)
      ((fderiv ℝ (fderiv ℝ u) z).flip 1) z := by
    simpa using hfu.clm_apply (hasFDerivAt_const (1 : ℂ) z)
  have hI : HasFDerivAt (fun y ↦ fderiv ℝ u y I)
      ((fderiv ℝ (fderiv ℝ u) z).flip I) z := by
    simpa using hfu.clm_apply (hasFDerivAt_const I z)
  rw [h1.fderiv, hI.fderiv]
  simp only [ContinuousLinearMap.flip_apply]
  have he : Complex.exp (θ * I) = (Real.cos θ : ℝ) • (1 : ℂ) + (Real.sin θ : ℝ) • I := by
    rw [Complex.exp_mul_I]
    simp [Complex.real_smul]
  have hie : I * Complex.exp (θ * I) = (-Real.sin θ : ℝ) • (1 : ℂ) + (Real.cos θ : ℝ) • I := by
    rw [Complex.exp_mul_I]
    simp only [Complex.real_smul, mul_add, Complex.ofReal_neg]
    ring_nf
    simp [I_sq]
    ring
  have hsymm : fderiv ℝ (fderiv ℝ u) z 1 I = fderiv ℝ (fderiv ℝ u) z I 1 :=
    hu.isSymmSndFDerivAt (by norm_num) 1 I
  rw [hie, he]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, hsymm]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  calc
    _ = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * fderiv ℝ (fderiv ℝ u) z 1 1 +
        ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * fderiv ℝ (fderiv ℝ u) z I I := by ring
    _ = fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I := by rw [hcs, one_mul, one_mul]

/-- Radial second derivative $\frac{\partial}{\partial r}(r \frac{\partial}{\partial r}
u(r e^{i\theta}))$ for $u \in C^2(B(0, R))$ ($1 < R$). -/
theorem hasDerivAt_radial_mul_deriv {u : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    HasDerivAt (fun ρ : ℝ ↦ ρ • fderiv ℝ u (ρ • Complex.exp (θ * I)) (Complex.exp (θ * I)))
      (fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I)) +
        r • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
          (Complex.exp (θ * I)) (Complex.exp (θ * I))) r := by
  set e : ℂ := Complex.exp (θ * I)
  have hz_mem : r • e ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact hr1.trans_lt hR
  have hu2 : ContDiffAt ℝ 2 u (r • e) := hu.contDiffAt (isOpen_ball.mem_nhds hz_mem)
  have hfu : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (r • e)) (r • e) :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hline : HasDerivAt (fun ρ : ℝ ↦ ρ • e) e r := by
    simpa using (hasDerivAt_id r).smul_const e
  have hcomp : HasDerivAt (fun ρ : ℝ ↦ fderiv ℝ u (ρ • e) e)
      (fderiv ℝ (fderiv ℝ u) (r • e) e e) r := by
    simpa using (hfu.comp_hasDerivAt r hline).clm_apply (hasDerivAt_const r e)
  exact ((hasDerivAt_id r).smul hcomp).congr_deriv (by rw [one_smul, add_comm]; rfl)

/-- Angular second derivative $\frac{\partial^2}{\partial \theta^2} u(r e^{i\theta})$ for
$u \in C^2(B(0, R))$ ($1 < R$). -/
theorem hasDerivAt_angular_deriv {u : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ u (r • Complex.exp (t * I)) (I * (r • Complex.exp (t * I))))
      ((r * r) • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
          (I * Complex.exp (θ * I)) (I * Complex.exp (θ * I)) -
        r • fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I))) θ := by
  set e : ℂ := Complex.exp (θ * I)
  have hz_mem : r • e ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact hr1.trans_lt hR
  have hu2 : ContDiffAt ℝ 2 u (r • e) := hu.contDiffAt (isOpen_ball.mem_nhds hz_mem)
  have hfu : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (r • e)) (r • e) :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * I)) (I * e) θ := by
    simpa [e, mul_comm] using ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
  have hpath : HasDerivAt (fun t : ℝ ↦ r • Complex.exp (t * I)) (r • (I * e)) θ :=
    hexp.const_smul r
  have hvel : HasDerivAt (fun t : ℝ ↦ I * (r • Complex.exp (t * I))) (-(r • e)) θ := by
    refine (hpath.const_mul I).congr_deriv ?_
    simp only [Complex.real_smul]
    ring_nf
    simp [I_sq]
  refine ((hfu.comp_hasDerivAt θ hpath).clm_apply hvel).congr_deriv ?_
  have hmap : I * (r • e) = r • (I * e) := by simp only [Complex.real_smul]; ring
  rw [hmap, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, map_neg, map_smul,
    smul_smul, sub_eq_add_neg]

/-- The radial average $M(r) = \int_0^{2\pi} u(r e^{i\theta})\, d\theta$ satisfies
$\frac{d}{dr}(r M'(r)) = r \int_0^{2\pi} \Delta_{\mathbb{C}} u(r e^{i\theta})\, d\theta$ for
$u \in C^2(B(0, R))$ ($1 < R$) and $r \in (0, 1]$. -/
theorem hasDerivAt_radialMean_deriv {u : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) :
    let M : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), u (r • Complex.exp (θ * I))
    let M' : ℝ → ℂ := fun r ↦
      ∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I))
    (∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt M (M' r) r) ∧
    (∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun ρ ↦ ρ • M' ρ)
      (r • ∫ θ in (0 : ℝ)..(2 * π), laplacianC u (r • Complex.exp (θ * I))) r) := by
  intro M M'
  have hball : ∀ p : ℝ × ℝ, p ∈ Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]] →
      p.1 • Complex.exp (p.2 * I) ∈ ball (0 : ℂ) R := fun p hp ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact abs_lt.mpr hp.1
  have hmap_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 • Complex.exp (p.2 * I)) := by
    have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp ((p.2 : ℂ) * I)) :=
      Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    simpa [Complex.real_smul] using h1.mul h2
  have hu_comp : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ u (p.1 • Complex.exp (p.2 * I)))
      (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
    hu.comp hmap_cd.contDiffOn hball
  have hM_deriv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt M (M' r) r := fun r hr ↦ by
    have hr_mem : Ioo (-R) R ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr.2.trans_lt hR⟩
    have hf := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (f := fun x θ : ℝ ↦ u (x • Complex.exp (θ * I))) (μ := volume) hr_mem
      (hu_comp.of_le (m := 1) (by norm_num))
    have hderiv := hf.hasDerivAt
    refine hderiv.congr_deriv ?_
    change (∫ θ in (0 : ℝ)..(2 * π),
      fderiv ℝ (fun x : ℝ ↦ u (x • Complex.exp (θ * I))) r) 1 = M' r
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        fderiv ℝ (fun x : ℝ ↦ u (x • Complex.exp (p.2 * I))) p.1)
        (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) := by
      have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball 0 R) :=
        hu.fderiv_of_isOpen isOpen_ball (by norm_num)
      have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ ↦
          (fderiv ℝ u (p.1 • Complex.exp (p.2 * I)) (Complex.exp (p.2 * I))))
          (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) := by
        refine ((hcd1.continuousOn.comp hmap_cd.continuous.continuousOn hball).clm_apply ?_)
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
      have hclm : ContinuousOn (fun p : ℝ × ℝ ↦
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (fderiv ℝ u (p.1 • Complex.exp (p.2 * I)) (Complex.exp (p.2 * I))))
          (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1).continuous.comp_continuousOn hcomp_cont
      refine hclm.congr fun p hp ↦ ?_
      have hzr : p.1 • Complex.exp (p.2 * I) ∈ ball (0 : ℂ) R := hball p hp
      have hu1 : DifferentiableAt ℝ u (p.1 • Complex.exp (p.2 * I)) :=
        (hu.contDiffAt (isOpen_ball.mem_nhds hzr)).differentiableAt (by norm_num)
      have hline : HasDerivAt (fun x : ℝ ↦ x • Complex.exp (p.2 * I))
          (Complex.exp (p.2 * I)) p.1 := by
        simpa using (hasDerivAt_id p.1).smul_const (Complex.exp (p.2 * I))
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hc := (hu1.hasFDerivAt.comp_hasDerivAt p.1 hline).hasFDerivAt.fderiv
      change (fderiv ℝ (u ∘ fun x : ℝ ↦ x • Complex.exp (p.2 * I)) p.1) v = _
      rw [hc]
      simp
    have hint1 : IntegrableOn (fun θ : ℝ ↦
        fderiv ℝ (fun x : ℝ ↦ u (x • Complex.exp (θ * I))) r) (Ioc 0 (2 * π)) volume := by
      refine ((hcont.comp
        (continuous_const.prodMk continuous_id).continuousOn ?_).intervalIntegrable).1
      intro θ hθ
      exact ⟨⟨by linarith [hr.1], hr.2.trans_lt hR⟩, hθ⟩
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
      ContinuousLinearMap.integral_apply hint1,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hzr : r • Complex.exp (θ * I) ∈ ball (0 : ℂ) R :=
      hball (r, θ) ⟨⟨by linarith [hr.1], hr.2.trans_lt hR⟩, hθ⟩
    have hu1 : DifferentiableAt ℝ u (r • Complex.exp (θ * I)) :=
      (hu.contDiffAt (isOpen_ball.mem_nhds hzr)).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun x : ℝ ↦ x • Complex.exp (θ * I)) (Complex.exp (θ * I)) r := by
      simpa using (hasDerivAt_id r).smul_const (Complex.exp (θ * I))
    have hcomp := hu1.hasFDerivAt.comp_hasDerivAt r hline
    change (fderiv ℝ (u ∘ fun x : ℝ ↦ x • Complex.exp (θ * I)) r) 1 = _
    rw [hcomp.hasFDerivAt.fderiv]
    simp
  refine ⟨hM_deriv, fun r hr ↦ ?_⟩
  have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball 0 R) :=
    hu.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hF_cd : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ p.1 • fderiv ℝ u (p.1 • Complex.exp (p.2 * I)) (Complex.exp (p.2 * I)))
      (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) := by
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1) (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
      contDiff_fst.contDiffOn
    have h2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ u (p.1 • Complex.exp (p.2 * I)))
        (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
      hcd1.comp (hmap_cd.of_le (m := 1) (by norm_num)).contDiffOn hball
    have h3 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Complex.exp (p.2 * I))
        (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
      (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffOn
    exact h1.smul (h2.clm_apply h3)
  have hr_mem : Ioo (-R) R ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr.2.trans_lt hR⟩
  have hf2 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := fun ρ θ : ℝ ↦ ρ • fderiv ℝ u (ρ • Complex.exp (θ * I)) (Complex.exp (θ * I)))
    (μ := volume) hr_mem hF_cd).hasDerivAt
  have heq_fun : (fun ρ : ℝ ↦ ρ • M' ρ) =
      fun ρ : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
        ρ • fderiv ℝ u (ρ • Complex.exp (θ * I)) (Complex.exp (θ * I)) := by
    ext ρ
    simp only [M', ← intervalIntegral.integral_smul]
  rw [heq_fun]
  refine hf2.congr_deriv ?_
  have hF2_cont : ContinuousOn (fun θ : ℝ ↦
      fderiv ℝ (fun ρ : ℝ ↦
        ρ • fderiv ℝ u (ρ • Complex.exp (θ * I)) (Complex.exp (θ * I))) r)
      [[(0 : ℝ), 2 * π]] := by
    have hcd2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (ball 0 R) :=
      (hcd1.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
    have hcont_val : ContinuousOn (fun θ : ℝ ↦
        fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I)) +
          r • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
            (Complex.exp (θ * I)) (Complex.exp (θ * I))) [[(0 : ℝ), 2 * π]] := by
      have hpath : ContinuousOn (fun θ : ℝ ↦ r • Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] := by
        fun_prop
      have hexp : ContinuousOn (fun θ : ℝ ↦ Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] := by
        fun_prop
      have hmaps : MapsTo (fun θ : ℝ ↦ r • Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] (ball 0 R) :=
        fun θ hθ ↦ hball (r, θ) ⟨⟨by linarith [hr.1], hr.2.trans_lt hR⟩, hθ⟩
      exact ((hcd1.continuousOn.comp hpath hmaps).clm_apply hexp).add
        ((((hcd2.comp hpath hmaps).clm_apply hexp).clm_apply hexp).const_smul r)
    refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1).continuous.comp_continuousOn
      hcont_val).congr fun θ _ ↦ ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [(hasDerivAt_radial_mul_deriv hR hu hr.1.le hr.2 θ).hasFDerivAt.fderiv]
    simp
  change (∫ θ in (0 : ℝ)..(2 * π),
    fderiv ℝ (fun ρ : ℝ ↦
      ρ • fderiv ℝ u (ρ • Complex.exp (θ * I)) (Complex.exp (θ * I))) r) 1 = _
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    ContinuousLinearMap.integral_apply hF2_cont.intervalIntegrable.1,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hrhs : ∫ θ in (0 : ℝ)..(2 * π),
      (fderiv ℝ (fun ρ : ℝ ↦
        ρ • fderiv ℝ u (ρ • Complex.exp (θ * I)) (Complex.exp (θ * I))) r) 1 =
      ∫ θ in (0 : ℝ)..(2 * π),
        (fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I)) +
          r • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
            (Complex.exp (θ * I)) (Complex.exp (θ * I))) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [(hasDerivAt_radial_mul_deriv hR hu hr.1.le hr.2 θ).hasFDerivAt.fderiv]
    simp
  rw [hrhs]
  have hang_cont : ContinuousOn (fun θ : ℝ ↦
      (r * r) • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
          (I * Complex.exp (θ * I)) (I * Complex.exp (θ * I)) -
        r • fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I))) [[(0 : ℝ), 2 * π]] := by
    have hcd2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (ball 0 R) :=
      (hcd1.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
    have hpath : ContinuousOn (fun θ : ℝ ↦ r • Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] := by
      fun_prop
    have hexp : ContinuousOn (fun θ : ℝ ↦ Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] := by
      fun_prop
    have hiexp : ContinuousOn (fun θ : ℝ ↦ I * Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] := by
      fun_prop
    have hmaps : MapsTo (fun θ : ℝ ↦ r • Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] (ball 0 R) :=
      fun θ hθ ↦ hball (r, θ) ⟨⟨by linarith [hr.1], hr.2.trans_lt hR⟩, hθ⟩
    exact ((((hcd2.comp hpath hmaps).clm_apply hiexp).clm_apply hiexp).const_smul (r * r)).sub
      (((hcd1.continuousOn.comp hpath hmaps).clm_apply hexp).const_smul r)
  have hang_zero : ∫ θ in (0 : ℝ)..(2 * π),
      ((r * r) • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
          (I * Complex.exp (θ * I)) (I * Complex.exp (θ * I)) -
        r • fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hasDerivAt_angular_deriv hR hu hr.1.le hr.2 θ) hang_cont.intervalIntegrable]
    simp [Complex.exp_two_pi_mul_I]
  have hang_div : ∫ θ in (0 : ℝ)..(2 * π),
      (r • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
          (I * Complex.exp (θ * I)) (I * Complex.exp (θ * I)) -
        fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I))) = 0 := by
    have hsm : r⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
        ((r * r) • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
            (I * Complex.exp (θ * I)) (I * Complex.exp (θ * I)) -
          r • fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I))) = 0 := by
      rw [hang_zero, smul_zero]
    rw [← intervalIntegral.integral_smul] at hsm
    refine Eq.trans ?_ hsm
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel_left₀ hr.1.ne', inv_mul_cancel₀ hr.1.ne',
      one_smul]
  have hrad_int : IntervalIntegrable (fun θ : ℝ ↦
      fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I)) +
        r • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
          (Complex.exp (θ * I)) (Complex.exp (θ * I))) volume 0 (2 * π) := by
    have hcd2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (ball 0 R) :=
      (hcd1.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
    have hpath : ContinuousOn (fun θ : ℝ ↦ r • Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] := by
      fun_prop
    have hexp : ContinuousOn (fun θ : ℝ ↦ Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] := by
      fun_prop
    have hmaps : MapsTo (fun θ : ℝ ↦ r • Complex.exp (θ * I)) [[(0 : ℝ), 2 * π]] (ball 0 R) :=
      fun θ hθ ↦ hball (r, θ) ⟨⟨by linarith [hr.1], hr.2.trans_lt hR⟩, hθ⟩
    exact (((hcd1.continuousOn.comp hpath hmaps).clm_apply hexp).add
      ((((hcd2.comp hpath hmaps).clm_apply hexp).clm_apply hexp).const_smul r)).intervalIntegrable
  have hang_div_int : IntervalIntegrable (fun θ : ℝ ↦
      r • fderiv ℝ (fderiv ℝ u) (r • Complex.exp (θ * I))
          (I * Complex.exp (θ * I)) (I * Complex.exp (θ * I)) -
        fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I))) volume 0 (2 * π) := by
    refine ((hang_cont.const_smul r⁻¹).congr fun θ _ ↦ ?_).intervalIntegrable
    rw [Pi.smul_apply, smul_sub, smul_smul, smul_smul, inv_mul_cancel_left₀ hr.1.ne',
      inv_mul_cancel₀ hr.1.ne', one_smul]
  rw [← add_zero (∫ θ in (0 : ℝ)..(2 * π), _), ← hang_div,
    ← intervalIntegral.integral_add hrad_int hang_div_int, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hzr : r • Complex.exp (θ * I) ∈ ball (0 : ℂ) R :=
    hball (r, θ) ⟨⟨by linarith [hr.1], hr.2.trans_lt hR⟩, hθ⟩
  have hrot := sndFDeriv_rotate_add (hu.contDiffAt (isOpen_ball.mem_nhds hzr)) θ
  rw [← hrot, smul_add]
  abel

/-- **Green–Laplacian polar identity on the unit disc**: for $u \in C^2(B(0, R))$ ($1 < R$),
$\frac{1}{2\pi} \int_0^{2\pi} u(e^{i\theta})\, d\theta - u(0) =
\int_0^1 (r \log \frac{1}{r}) (\frac{1}{2\pi} \int_0^{2\pi} \Delta_{\mathbb{C}} u(r e^{i\theta})\,
d\theta)\, dr$. -/
theorem integral_circle_sub_eq_polar_laplacian {u : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) :
    (∫ θ in (0 : ℝ)..(2 * π), u (Complex.exp (θ * I))) - (2 * π : ℝ) • u 0 =
      ∫ r in (0 : ℝ)..1, (-(r * Real.log r)) •
        ∫ θ in (0 : ℝ)..(2 * π), laplacianC u (r • Complex.exp (θ * I)) := by
  let M : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), u (r • Complex.exp (θ * I))
  let M' : ℝ → ℂ := fun r ↦
    ∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I))
  let L : ℝ → ℂ := fun r ↦
    ∫ θ in (0 : ℝ)..(2 * π), laplacianC u (r • Complex.exp (θ * I))
  obtain ⟨hM_deriv, hM'_deriv⟩ := hasDerivAt_radialMean_deriv hR hu
  have hball : ∀ p : ℝ × ℝ, p ∈ Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]] →
      p.1 • Complex.exp (p.2 * I) ∈ ball (0 : ℂ) R := fun p hp ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact abs_lt.mpr hp.1
  have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball 0 R) :=
    hu.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hcd2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (ball 0 R) :=
    (hcd1.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
  have hL_cont : ContinuousOn L (Icc 0 1) := by
    have hlap_cont : ContinuousOn (laplacianC u) (ball 0 R) := by
      have h1 : ContinuousOn (fun z : ℂ ↦ fderiv ℝ (fderiv ℝ u) z 1 1) (ball 0 R) :=
        (hcd2.clm_apply continuousOn_const).clm_apply continuousOn_const
      have hI : ContinuousOn (fun z : ℂ ↦ fderiv ℝ (fderiv ℝ u) z I I) (ball 0 R) :=
        (hcd2.clm_apply continuousOn_const).clm_apply continuousOn_const
      refine (h1.add hI).congr fun z hz ↦ ?_
      have hu2 := hu.contDiffAt (isOpen_ball.mem_nhds hz)
      have hfu := (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        |>.hasFDerivAt
      have h1' : HasFDerivAt (fun y ↦ fderiv ℝ u y 1) ((fderiv ℝ (fderiv ℝ u) z).flip 1) z := by
        simpa using hfu.clm_apply (hasFDerivAt_const (1 : ℂ) z)
      have hI' : HasFDerivAt (fun y ↦ fderiv ℝ u y I) ((fderiv ℝ (fderiv ℝ u) z).flip I) z := by
        simpa using hfu.clm_apply (hasFDerivAt_const I z)
      rw [laplacianC_eq_fderiv_add hu2, h1'.fderiv, hI'.fderiv]
      simp
    have hcomp : ContinuousOn
        (Function.uncurry fun r θ : ℝ ↦ laplacianC u (r • Complex.exp (θ * I)))
        (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
      hlap_cont.comp (by fun_prop) hball
    have hcd0 : ContDiffOn ℝ 0 L (Ioo (-R) R) :=
      (contDiffOn_zero.mpr hcomp).parametric_intervalIntegral isOpen_Ioo
    exact (contDiffOn_zero.mp hcd0).mono fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans_lt hR⟩
  have hM'_cont : ContinuousOn M' (Icc 0 1) := by
    have hcomp : ContinuousOn
        (Function.uncurry fun r θ : ℝ ↦
          fderiv ℝ u (r • Complex.exp (θ * I)) (Complex.exp (θ * I)))
        (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
      (hcd1.continuousOn.comp (by fun_prop) hball).clm_apply (by fun_prop)
    have hcd0 : ContDiffOn ℝ 0 M' (Ioo (-R) R) :=
      (contDiffOn_zero.mpr hcomp).parametric_intervalIntegral isOpen_Ioo
    exact (contDiffOn_zero.mp hcd0).mono fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans_lt hR⟩
  have hM_cont : ContinuousOn M (Icc 0 1) := by
    have hcomp : ContinuousOn
        (Function.uncurry fun r θ : ℝ ↦ u (r • Complex.exp (θ * I)))
        (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
      hu.continuousOn.comp (by fun_prop) hball
    have hcd0 : ContDiffOn ℝ 0 M (Ioo (-R) R) :=
      (contDiffOn_zero.mpr hcomp).parametric_intervalIntegral isOpen_Ioo
    exact (contDiffOn_zero.mp hcd0).mono fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans_lt hR⟩
  -- For every ε ∈ (0, 1), integration by parts on [ε, 1] gives:
  -- ∫_ε^1 (-r log r) L(r) dr = M(1) - M(ε) + ε log ε • M'(ε).
  have hibp : ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∫ r in ε..1, (-(r * Real.log r)) • L r =
        M 1 - M ε + (ε * Real.log ε) • M' ε := fun ε hε ↦ by
    have hu_cont : ContinuousOn (fun r : ℝ ↦ ((-Real.log r : ℝ) : ℂ)) [[ε, 1]] := by
      rw [uIcc_of_le hε.2.le]
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact (Real.continuousOn_log.mono
        fun r (hr : r ∈ Icc ε 1) ↦ (hε.1.trans_le hr.1).ne').neg
    have hv_cont : ContinuousOn (fun r : ℝ ↦ r • M' r) [[ε, 1]] := by
      rw [uIcc_of_le hε.2.le]
      exact continuousOn_id.smul (hM'_cont.mono fun r hr ↦ ⟨hε.1.le.trans hr.1, hr.2⟩)
    have hu_deriv : ∀ r ∈ Ioo (min ε 1) (max ε 1),
        HasDerivAt (fun x : ℝ ↦ ((-Real.log x : ℝ) : ℂ)) ((-(r⁻¹) : ℝ) : ℂ) r := fun r hr ↦ by
      rw [min_eq_left hε.2.le, max_eq_right hε.2.le] at hr
      have hlog : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-(r⁻¹)) r :=
        (Real.hasDerivAt_log (hε.1.trans hr.1).ne').neg
      exact hlog.ofReal_comp
    have hv_deriv : ∀ r ∈ Ioo (min ε 1) (max ε 1),
        HasDerivAt (fun x : ℝ ↦ x • M' x) (r • L r) r := fun r hr ↦ by
      rw [min_eq_left hε.2.le, max_eq_right hε.2.le] at hr
      exact hM'_deriv r ⟨hε.1.trans hr.1, hr.2.le⟩
    have hu'_int : IntervalIntegrable (fun r : ℝ ↦ ((-(r⁻¹) : ℝ) : ℂ)) volume ε 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hε.2.le]
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact (continuousOn_inv₀.mono
        fun r (hr : r ∈ Icc ε 1) ↦ (hε.1.trans_le hr.1).ne').neg
    have hv'_int : IntervalIntegrable (fun r : ℝ ↦ r • L r) volume ε 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hε.2.le]
      exact continuousOn_id.smul (hL_cont.mono fun r hr ↦ ⟨hε.1.le.trans hr.1, hr.2⟩)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hlhs : ∫ r in ε..1, (-(r * Real.log r)) • L r =
        ∫ r in ε..1, ((-Real.log r : ℝ) : ℂ) * (r • L r) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    have hsecond : ∫ r in ε..1, ((-(r⁻¹) : ℝ) : ℂ) * (r • M' r) = -(M 1 - M ε) := by
      have hcongr : ∫ r in ε..1, ((-(r⁻¹) : ℝ) : ℂ) * (r • M' r) =
          ∫ r in ε..1, -(M' r) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hε.2.le] at hr
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hε.1.trans_le hr.1).ne'
        simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv]
        field_simp [hr0]
      rw [hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r hr ↦ by
            rw [uIcc_of_le hε.2.le] at hr
            exact hM_deriv r ⟨hε.1.le.trans hr.1, hr.2⟩)
          ((hM'_cont.mono fun r hr ↦ by
            rw [uIcc_of_le hε.2.le] at hr
            exact ⟨hε.1.le.trans hr.1, hr.2⟩).intervalIntegrable)]
    rw [hlhs, hparts, hsecond]
    simp only [Real.log_one, neg_zero, Complex.ofReal_zero, zero_mul, zero_sub,
      Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  -- Let ε → 0⁺.
  have h_integrand_cont : ContinuousOn (fun r : ℝ ↦ (-(r * Real.log r)) • L r) (Icc 0 1) :=
    (Real.continuous_mul_log.neg.continuousOn).smul hL_cont
  have h_integrand_intOn :
      IntegrableOn (fun r : ℝ ↦ (-(r * Real.log r)) • L r) [[(0 : ℝ), 1]] volume := by
    rw [uIcc_of_le zero_le_one]
    exact h_integrand_cont.integrableOn_Icc
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦
      ⟨h.1.le, h.2.le⟩)
  have h_lhs_tendsto :
      Tendsto (fun ε : ℝ ↦ ∫ r in ε..1, (-(r * Real.log r)) • L r) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ r in (0 : ℝ)..1, (-(r * Real.log r)) • L r)) := by
    have hcont_left : ContinuousOn (fun ε : ℝ ↦ ∫ r in ε..1, (-(r * Real.log r)) • L r)
        (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval_left h_integrand_intOn
    exact (hcont_left 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hsub
  have h_rhs_tendsto :
      Tendsto (fun ε : ℝ ↦ M 1 - M ε + (ε * Real.log ε) • M' ε) (𝓝[>] (0 : ℝ))
        (𝓝 (M 1 - M 0 + 0)) := by
    have hM0 : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 (M 0)) :=
      (hM_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hsub
    have hM'0 : Tendsto M' (𝓝[>] (0 : ℝ)) (𝓝 (M' 0)) :=
      (hM'_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hsub
    have hlog0 : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := Real.continuous_mul_log.tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    simpa [zero_smul] using (tendsto_const_nhds.sub hM0).add (hlog0.smul hM'0)
  have h_rhs_tendsto' :
      Tendsto (fun ε : ℝ ↦ ∫ r in ε..1, (-(r * Real.log r)) • L r) (𝓝[>] (0 : ℝ))
        (𝓝 (M 1 - M 0)) := by
    rw [add_zero] at h_rhs_tendsto
    refine h_rhs_tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hibp ε hε).symm
  have heq := tendsto_nhds_unique h_rhs_tendsto' h_lhs_tendsto
  have hM1 : M 1 = ∫ θ in (0 : ℝ)..(2 * π), u (Complex.exp (θ * I)) := by
    simp [M]
  have hM0 : M 0 = (2 * π : ℝ) • u 0 := by
    simp [M]
  rwa [hM1, hM0] at heq

/-! ### Section 2: Littlewood–Paley identity and conformal Carleson-measure estimate -/

/-- Leibniz rule for the complex-linear Wirtinger derivative `∂(f * g)`. -/
theorem wirtingerDeriv_fun_mul_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDeriv (fun w ↦ f w * g w) z 1 =
      wirtingerDeriv f z 1 * g z + f z * wirtingerDeriv g z 1 := by
  have h1 : fderiv ℝ (fun w ↦ f w * g w) z =
      f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [wirtingerDeriv_apply, h1, wirtingerDeriv_apply, wirtingerDeriv_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, mul_one]
  ring

/-- For a complex-differentiable function `H`, `∂(conj ∘ H) = 0`. -/
theorem wirtingerDeriv_conj_comp_eq_zero {H : ℂ → ℂ} {z : ℂ} (hH : DifferentiableAt ℂ H z) :
    wirtingerDeriv (fun w ↦ conj (H w)) z 1 = 0 := by
  have hfd : fderiv ℝ (fun w ↦ conj (H w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ H z) :=
    (Complex.conjCLE.hasFDerivAt.comp z (hH.restrictScalars ℝ).hasFDerivAt).fderiv
  rw [wirtingerDeriv_apply, hfd]
  have hH_fd : fderiv ℝ H z = (fderiv ℂ H z).restrictScalars ℝ :=
    (hH.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hH_fd]
  change (2 : ℂ)⁻¹ * (conj (fderiv ℂ H z 1) - I * conj (fderiv ℂ H z (I * 1))) = 0
  have hI : fderiv ℂ H z (I * 1) = I * fderiv ℂ H z 1 := by
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  rw [hI, map_mul, Complex.conj_I]
  ring_nf
  simp [I_sq]

/-- For a complex-differentiable function `H`, `\bar∂(conj ∘ H)(z)(1) = conj (deriv H z)`. -/
theorem conjWirtingerDeriv_conj_comp_one {H : ℂ → ℂ} {z : ℂ} (hH : DifferentiableAt ℂ H z) :
    conjWirtingerDeriv (fun w ↦ conj (H w)) z 1 = conj (deriv H z) := by
  have hfd : fderiv ℝ (fun w ↦ conj (H w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ H z) :=
    (Complex.conjCLE.hasFDerivAt.comp z (hH.restrictScalars ℝ).hasFDerivAt).fderiv
  rw [conjWirtingerDeriv_apply, hfd]
  have hH_fd : fderiv ℝ H z = (fderiv ℂ H z).restrictScalars ℝ :=
    (hH.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hH_fd]
  change (2 : ℂ)⁻¹ * (conj (fderiv ℂ H z 1) + I * conj (fderiv ℂ H z (I * 1))) = conj (deriv H z)
  have hI : fderiv ℂ H z (I * 1) = I * fderiv ℂ H z 1 := by
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  rw [hI, map_mul, Complex.conj_I, fderiv_apply_one_eq_deriv]
  have hII : I * (-I) = 1 := by simp [I_mul_I]
  calc (2 : ℂ)⁻¹ * (conj (deriv H z) + I * (-I * conj (deriv H z)))
      = (2 : ℂ)⁻¹ * (conj (deriv H z) + (I * (-I)) * conj (deriv H z)) := by ring
    _ = conj (deriv H z) := by rw [hII]; ring

/-- Complex Laplacian of `|H|^2` for a holomorphic function `H`: `Δ_ℂ(|H|^2) = 4 |H'|^2`. -/
theorem laplacianC_normSq_of_differentiableOn {H : ℂ → ℂ} {R : ℝ}
    (hH : DifferentiableOn ℂ H (ball 0 R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    laplacianC (fun w ↦ H w * conj (H w)) z = 4 * ((‖deriv H z‖ ^ 2 : ℝ) : ℂ) := by
  have hcongr : ∀ᶠ y in 𝓝 z,
      conjWirtingerDeriv (fun w ↦ H w * conj (H w)) y 1 = H y * conj (deriv H y) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    have hHy : DifferentiableAt ℂ H y := hH.differentiableAt (isOpen_ball.mem_nhds hy)
    have hcHy : DifferentiableAt ℝ (fun w ↦ conj (H w)) y :=
      Complex.conjCLE.differentiableAt.comp y (hHy.restrictScalars ℝ)
    rw [conjWirtingerDeriv_fun_mul (hHy.restrictScalars ℝ) hcHy, hHy.conjWirtingerDeriv_eq_zero]
    simp only [smul_apply, smul_zero, add_zero, smul_eq_mul,
      conjWirtingerDeriv_conj_comp_one hHy]
  rw [laplacianC, wirtingerDeriv_apply, Filter.EventuallyEq.fderiv_eq hcongr,
    ← wirtingerDeriv_apply]
  have hHz : DifferentiableAt ℂ H z := hH.differentiableAt (isOpen_ball.mem_nhds hz)
  have hH'z : DifferentiableAt ℂ (deriv H) z :=
    (hH.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
  have hcH'z : DifferentiableAt ℝ (fun w ↦ conj (deriv H w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hH'z.restrictScalars ℝ)
  rw [wirtingerDeriv_fun_mul_one (hHz.restrictScalars ℝ) hcH'z,
    wirtingerDeriv_conj_comp_eq_zero hH'z, mul_zero, add_zero, hHz.wirtingerDeriv_eq_fderiv,
    fderiv_apply_one_eq_deriv]
  have hsq : deriv H z * conj (deriv H z) = ((‖deriv H z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]

/-- **Littlewood–Paley polar identity** for a holomorphic function `H` on `ball 0 R` (`1 < R`):
`∫_0^{2π} |H(e^{iθ})|^2 dθ - 2π |H(0)|^2 = 4 ∫_0^1 (-r log r) ∫_0^{2π} |H'(r e^{iθ})|^2 dθ dr`. -/
theorem littlewoodPaley_polar {H : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hH : DifferentiableOn ℂ H (ball 0 R)) :
    (∫ θ in (0 : ℝ)..(2 * π), ‖H (Complex.exp (θ * I))‖ ^ 2) - 2 * π * ‖H 0‖ ^ 2 =
      4 * ∫ r in (0 : ℝ)..1, (-(r * Real.log r)) *
        ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2 := by
  have hu : ContDiffOn ℝ 2 (fun w ↦ H w * conj (H w)) (ball 0 R) := by
    have hcd : ContDiffOn ℝ 2 H (ball 0 R) :=
      (((hH.analyticOnNhd isOpen_ball).contDiffOn
        isOpen_ball.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
    exact hcd.mul (Complex.conjCLE.contDiff.comp_contDiffOn hcd)
  have hgreen := integral_circle_sub_eq_polar_laplacian hR hu
  have hmul_eq : ∀ w : ℂ, (H w * conj (H w)).re = ‖H w‖ ^ 2 := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hlhs_int : (∫ θ in (0 : ℝ)..(2 * π), H (Complex.exp (θ * I)) *
      conj (H (Complex.exp (θ * I)))).re =
      ∫ θ in (0 : ℝ)..(2 * π), ‖H (Complex.exp (θ * I))‖ ^ 2 := by
    have hcont : ContinuousOn (fun θ : ℝ ↦
        H (Complex.exp (θ * I)) * conj (H (Complex.exp (θ * I)))) [[(0 : ℝ), 2 * π]] := by
      refine hu.continuousOn.comp (by fun_prop) fun θ _ ↦ ?_
      simp [hR]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hcont.intervalIntegrable]
    exact intervalIntegral.integral_congr fun θ _ ↦ hmul_eq _
  have hrhs_eq : (∫ r in (0 : ℝ)..1, (-(r * Real.log r)) •
      ∫ θ in (0 : ℝ)..(2 * π), laplacianC (fun w ↦ H w * conj (H w))
        (r • Complex.exp (θ * I))) =
      (((4 * ∫ r in (0 : ℝ)..1, (-(r * Real.log r)) *
        ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) : ℝ) : ℂ) := by
    have hcongr_r : ∀ r ∈ [[(0 : ℝ), 1]],
        (-(r * Real.log r)) •
          (∫ θ in (0 : ℝ)..(2 * π), laplacianC (fun w ↦ H w * conj (H w))
            (r • Complex.exp (θ * I))) =
        ((((4 : ℝ) * (-(r * Real.log r)) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) : ℝ) : ℂ) := by
      intro r hr
      rw [uIcc_of_le zero_le_one] at hr
      have hcongr_θ : ∫ θ in (0 : ℝ)..(2 * π), laplacianC (fun w ↦ H w * conj (H w))
          (r • Complex.exp (θ * I)) =
          ((4 * ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2 : ℝ) : ℂ) := by
        calc ∫ θ in (0 : ℝ)..(2 * π), laplacianC (fun w ↦ H w * conj (H w))
              (r • Complex.exp (θ * I))
            = ∫ θ in (0 : ℝ)..(2 * π),
                (((4 : ℝ) * ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2 : ℝ) : ℂ) := by
              refine intervalIntegral.integral_congr fun θ _ ↦ ?_
              have hzr : r • Complex.exp (θ * I) ∈ ball (0 : ℂ) R := by
                rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hr.2.trans_lt hR
              rw [laplacianC_normSq_of_differentiableOn hH hzr]
              push_cast
              ring
          _ = (((∫ θ in (0 : ℝ)..(2 * π),
                (4 : ℝ) * ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) : ℝ) : ℂ) :=
              intervalIntegral.integral_ofReal
          _ = ((4 * ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2 : ℝ) : ℂ) := by
              rw [intervalIntegral.integral_const_mul]
      rw [hcongr_θ, Complex.real_smul]
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr_r, intervalIntegral.integral_ofReal]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [hrhs_eq] at hgreen
  have hre := congrArg Complex.re hgreen
  rw [Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re,
    hlhs_int, hmul_eq] at hre
  exact hre

/-- Area `lintegral` form of Littlewood–Paley on `ball (0 : ℂ) 1`:
`∫⁻ z in ball 0 1, ofReal (‖H' z‖^2 * (-log ‖z‖)) ≤ ofReal ((∫_0^{2π} ‖H(e^{iθ})‖^2 dθ) / 4)`. -/
theorem lintegral_ball_norm_deriv_sq_mul_neg_log_le {H : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hH : DifferentiableOn ℂ H (ball 0 R)) :
    ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv H z‖ ^ 2 * (-Real.log ‖z‖)) ≤
      ENNReal.ofReal ((∫ θ in (0 : ℝ)..(2 * π), ‖H (Complex.exp (θ * I))‖ ^ 2) / 4) := by
  set F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    (fun z ↦ ENNReal.ofReal (‖deriv H z‖ ^ 2 * (-Real.log ‖z‖)))
  have hball_eq : ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv H z‖ ^ 2 * (-Real.log ‖z‖)) = ∫⁻ z, F z :=
    (lintegral_indicator measurableSet_ball _).symm
  rw [hball_eq, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod]
  · have hinner_r : ∀ r : ℝ,
        ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ)) =
        if r ∈ Ioo (0 : ℝ) 1 then
          ENNReal.ofReal ((-(r * Real.log r)) *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2)
        else 0 := fun r ↦ by
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · simp only [hr, ↓reduceIte]
        have hF_eval : ∀ θ : ℝ,
            ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ)) =
              ENNReal.ofReal ((-(r * Real.log r)) *
                ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) := fun θ ↦ by
          have hpol : Complex.polarCoord.symm (r, θ) = r • Complex.exp (θ * I) := by
            rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.real_smul]
            simp
          have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1]
          have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, hnorm]; exact hr.2
          dsimp only [F]
          rw [Set.indicator_of_mem hmem, hnorm, hpol, smul_eq_mul,
            ← ENNReal.ofReal_mul hr.1.le]
          congr 1
          ring
        simp_rw [hF_eval]
        have hcont : ContinuousOn (fun θ : ℝ ↦
            (-(r * Real.log r)) * ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) (Icc (-π) π) := by
          have hH' : ContinuousOn (deriv H) (ball 0 R) := (hH.deriv isOpen_ball).continuousOn
          refine continuousOn_const.mul ((hH'.comp (by fun_prop) fun θ _ ↦ ?_).norm.pow 2)
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr.2.trans hR
        have hnonneg : ∀ θ : ℝ,
            0 ≤ (-(r * Real.log r)) * ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2 := fun θ ↦
          mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1.le
            (Real.log_nonpos hr.1.le hr.2.le))) (sq_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (ae_of_all _ hnonneg)]
        congr 1
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_const_mul]
        congr 1
        have hper : Function.Periodic (fun θ : ℝ ↦ ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2)
            (2 * π) := fun θ ↦ by
          dsimp only
          have : ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I := by push_cast; ring
          rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have hshift := hper.intervalIntegral_add_eq (-π) 0
        have hpi : -π + 2 * π = π := by ring
        rw [hpi, zero_add] at hshift
        exact hshift
      · simp only [hr, ↓reduceIte]
        trans ∫⁻ _ in Ioo (-π) π, (0 : ℝ≥0∞)
        · refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          by_cases hr0 : r ≤ 0
          · simp [ENNReal.ofReal_eq_zero.mpr hr0]
          · push Not at hr0
            have hr1 : 1 ≤ r := by
              by_contra hlt; push Not at hlt; exact hr ⟨hr0, hlt⟩
            have hnot : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr0]
              exact not_lt.mpr hr1
            dsimp only [F]
            rw [Set.indicator_of_notMem hnot, smul_zero]
        · exact lintegral_zero
    have hsplit : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ)) =
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((-(r * Real.log r)) *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) := by
      simp_rw [hinner_r]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · have hr0 : r ∈ Ioi (0 : ℝ) := hr.1
        simp only [Set.indicator_of_mem hr0, Set.indicator_of_mem hr, hr, ↓reduceIte]
      · by_cases hr0 : r ∈ Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem hr0, Set.indicator_of_notMem hr, hr, ↓reduceIte]
        · simp only [Set.indicator_of_notMem hr0, Set.indicator_of_notMem hr]
    rw [hsplit]
    have hcont_r : ContinuousOn (fun r : ℝ ↦
        (-(r * Real.log r)) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) (Icc 0 1) := by
      have hH' : ContinuousOn (deriv H) (ball 0 R) := (hH.deriv isOpen_ball).continuousOn
      have hball : ∀ p ∈ Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]],
          p.1 • Complex.exp (p.2 * I) ∈ ball (0 : ℂ) R := fun p hp ↦ by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
          mul_one]
        exact abs_lt.mpr hp.1
      have hcomp : ContinuousOn (Function.uncurry fun r θ : ℝ ↦
          ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * π]]) :=
        ((hH'.comp (by fun_prop) hball).norm).pow 2
      have hcd0 : ContDiffOn ℝ 0 (fun r : ℝ ↦
          ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2) (Ioo (-R) R) :=
        (contDiffOn_zero.mpr hcomp).parametric_intervalIntegral isOpen_Ioo
      exact Real.continuous_mul_log.neg.continuousOn.mul
        ((contDiffOn_zero.mp hcd0).mono fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans_lt hR⟩)
    have hnonneg_r : ∀ r ∈ Ioo (0 : ℝ) 1,
        0 ≤ (-(r * Real.log r)) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖deriv H (r • Complex.exp (θ * I))‖ ^ 2 := fun r hr ↦
      mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1.le
        (Real.log_nonpos hr.1.le hr.2.le)))
        (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_r.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnonneg_r)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    apply ENNReal.ofReal_le_ofReal
    have hlp := littlewoodPaley_polar hR hH
    have h0 : 0 ≤ 2 * π * ‖H 0‖ ^ 2 := by positivity
    linarith
  · have hF_meas : Measurable F := by
      refine Measurable.indicator ?_ measurableSet_ball
      refine ENNReal.measurable_ofReal.comp ?_
      refine ((measurable_deriv H).norm.pow_const 2).mul ?_
      exact (Real.measurable_log.comp measurable_norm).neg
    have hpol_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      have : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) = fun p ↦
          (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I) := by
        ext p; exact Complex.polarCoord_symm_apply p
      rw [this]; fun_prop
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).smul
      (hF_meas.comp hpol_meas)).aemeasurable

/-- Unit-disc Möbius automorphism `φ_a(z) = (z + a) / (1 + conj a * z)`. -/
noncomputable def mobiusDisc (a z : ℂ) : ℂ :=
  (z + a) / (1 + conj a * z)

@[simp] theorem mobiusDisc_zero (z : ℂ) : mobiusDisc 0 z = z := by
  simp [mobiusDisc]

@[simp] theorem mobiusDisc_apply_zero (a : ℂ) : mobiusDisc a 0 = a := by
  simp [mobiusDisc]

theorem mobiusDisc_denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by
    have : conj a * z = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  have hlt : ‖a‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg z]
  linarith

theorem one_sub_norm_sq_mobiusDisc {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖mobiusDisc a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have hd : 1 + conj a * z ≠ 0 := mobiusDisc_denom_ne_zero ha hz
  have hdn : ‖1 + conj a * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  rw [mobiusDisc, norm_div, div_pow, one_sub_div hdn]
  congr 1
  have hc : (((‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 : ℝ) : ℂ)) =
      (((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
    have hsq : ∀ w : ℂ, ((‖w‖ : ℂ) ^ 2) = w * conj w := fun w ↦ by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    push_cast
    rw [hsq, hsq, hsq, hsq]
    simp only [map_add, map_mul, map_one, Complex.conj_conj]
    ring
  exact Complex.ofReal_injective hc

theorem mobiusDisc_mem_ball {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mobiusDisc a z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  have h1 := one_sub_norm_sq_mobiusDisc ha hz.le
  have hpos : 0 < 1 - ‖mobiusDisc a z‖ ^ 2 := by
    rw [h1]
    have hda : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hdz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hden : 0 < ‖1 + conj a * z‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (mobiusDisc_denom_ne_zero ha hz.le)) 2
    positivity
  nlinarith [norm_nonneg (mobiusDisc a z)]

theorem mobiusDisc_invol {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    mobiusDisc (-a) (mobiusDisc a z) = z := by
  have hd : 1 + conj a * z ≠ 0 := mobiusDisc_denom_ne_zero ha hz
  have h1a : (1 : ℂ) - conj a * a ≠ 0 := by
    have hnorm : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    exact_mod_cast (show (1 : ℝ) - ‖a‖ ^ 2 ≠ 0 by nlinarith [norm_nonneg a])
  have hnum : mobiusDisc a z + (-a) = z * (1 - conj a * a) / (1 + conj a * z) := by
    rw [mobiusDisc, div_add' _ _ _ hd]
    congr 1; ring
  have hden : 1 + conj (-a) * mobiusDisc a z = (1 - conj a * a) / (1 + conj a * z) := by
    rw [mobiusDisc, map_neg, neg_mul, mul_div_assoc', ← sub_eq_add_neg, sub_div' hd]
    congr 1; ring
  rw [mobiusDisc, hnum, hden, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ h1a]

theorem image_mobiusDisc_ball {a : ℂ} (ha : ‖a‖ < 1) :
    mobiusDisc a '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mobiusDisc_mem_ball ha hz
  · intro hw
    have ha' : ‖-a‖ < 1 := by simpa using ha
    refine ⟨mobiusDisc (-a) w, mobiusDisc_mem_ball ha' hw, ?_⟩
    simpa using mobiusDisc_invol ha' (mem_ball_zero_iff.mp hw).le

/-- **Conformal Littlewood–Paley bound with Möbius weight**: if `f` is holomorphic on `ball 0 R`
(`1 < R`) with `‖f z‖ ≤ 1` on `closedBall 0 1`, then for every `a ∈ ball (0 : ℂ) 1`,
`∫⁻ z in ball 0 1, ofReal (‖f' z‖^2 * (-log ‖mobiusDisc (-a) z‖)) ≤ ofReal (π / 2)`. -/
theorem lintegral_ball_norm_deriv_sq_mul_neg_log_mobius_le {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hf1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv f z‖ ^ 2 * (-Real.log ‖mobiusDisc (-a) z‖)) ≤
      ENNReal.ofReal (π / 2) := by
  rw [mem_ball_zero_iff] at ha
  have hphi_cont : ContinuousOn (mobiusDisc a) (closedBall 0 1) :=
    (continuous_id.add continuous_const).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun z hz ↦ mobiusDisc_denom_ne_zero ha (mem_closedBall_zero_iff.mp hz)
  have hphi_maps : MapsTo (mobiusDisc a) (closedBall 0 1) (ball 0 R) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    have h1 := one_sub_norm_sq_mobiusDisc ha hz
    have hnn : 0 ≤ 1 - ‖mobiusDisc a z‖ ^ 2 := by
      rw [h1]
      have hda : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have hdz : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    have hle1 : ‖mobiusDisc a z‖ ≤ 1 := by nlinarith [norm_nonneg (mobiusDisc a z)]
    rw [mem_ball_zero_iff]
    exact hle1.trans_lt hR
  -- Pick `R' > 1` so `mobiusDisc a` has no pole on `ball 0 R'` and maps into `ball 0 R`.
  have hden_open : IsOpen {z : ℂ | 1 + conj a * z ≠ 0 ∧ mobiusDisc a z ∈ ball 0 R} := by
    have h1 : IsOpen {z : ℂ | 1 + conj a * z ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have h2 : ContinuousOn (mobiusDisc a) {z : ℂ | 1 + conj a * z ≠ 0} :=
      (continuous_id.add continuous_const).continuousOn.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun z hz ↦ hz
    exact h2.isOpen_inter_preimage h1 isOpen_ball
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ {z : ℂ | 1 + conj a * z ≠ 0 ∧ mobiusDisc a z ∈ ball 0 R} :=
    fun z hz ↦ ⟨mobiusDisc_denom_ne_zero ha (mem_closedBall_zero_iff.mp hz), hphi_maps hz⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hden_open hcb_sub
  let R' : ℝ := 1 + δ / 2
  have hR' : 1 < R' := by dsimp only [R']; linarith
  have hball_sub : ball (0 : ℂ) R' ⊆ {z : ℂ | 1 + conj a * z ≠ 0 ∧ mobiusDisc a z ∈ ball 0 R} := by
    intro z hz
    apply hδ_sub
    rw [Metric.mem_thickening_iff]
    by_cases hz1 : ‖z‖ ≤ 1
    · exact ⟨z, mem_closedBall_zero_iff.mpr hz1, by simpa using hδ_pos⟩
    · push Not at hz1
      refine ⟨(‖z‖⁻¹ : ℝ) • z, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (by linarith)]
      · rw [dist_eq_norm]
        have hsub : z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z := by
          rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by
          have : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1.le; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have := mem_ball_zero_iff.mp hz
        dsimp only [R'] at this
        linarith
  have hphi_diff : DifferentiableOn ℂ (mobiusDisc a) (ball 0 R') :=
    (differentiable_id.add (differentiable_const a)).differentiableOn.div
      ((differentiable_const 1).add
        ((differentiable_const (conj a)).mul differentiable_id)).differentiableOn
      fun z hz ↦ (hball_sub hz).1
  have hcomp_diff : DifferentiableOn ℂ (fun w ↦ f (mobiusDisc a w)) (ball 0 R') :=
    hf.comp hphi_diff fun z hz ↦ (hball_sub hz).2
  have hlp := lintegral_ball_norm_deriv_sq_mul_neg_log_le hR' hcomp_diff
  -- Change of variables `z = mobiusDisc a w` on `ball 0 1`.
  have hcov : ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv f z‖ ^ 2 * (-Real.log ‖mobiusDisc (-a) z‖)) =
      ∫⁻ w in ball (0 : ℂ) 1,
        ENNReal.ofReal (‖deriv (fun u ↦ f (mobiusDisc a u)) w‖ ^ 2 * (-Real.log ‖w‖)) := by
    have hinj : InjOn (mobiusDisc a) (ball 0 1) := fun w₁ hw₁ w₂ hw₂ h ↦ by
      have h1 := mobiusDisc_invol ha (mem_ball_zero_iff.mp hw₁).le
      have h2 := mobiusDisc_invol ha (mem_ball_zero_iff.mp hw₂).le
      rw [← h1, ← h2, h]
    have hdiff_at : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (mobiusDisc a) w := fun w hw ↦
      hphi_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR'.le hw))
    conv_lhs => rw [← image_mobiusDisc_ball ha]
    rw [TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hdiff_at measurableSet_ball hinj]
    refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    have hfw : DifferentiableAt ℂ f (mobiusDisc a w) :=
      hf.differentiableAt (isOpen_ball.mem_nhds
        (hball_sub (ball_subset_ball hR'.le hw)).2)
    have hderiv_comp : deriv (fun u ↦ f (mobiusDisc a u)) w =
        deriv f (mobiusDisc a w) * deriv (mobiusDisc a) w :=
      deriv_comp w hfw (hdiff_at w hw)
    have hen : ‖deriv (mobiusDisc a) w‖ₑ = ENNReal.ofReal ‖deriv (mobiusDisc a) w‖ := by
      rw [eNorm_eq_nnNorm]
      exact (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm
    rw [mobiusDisc_invol ha (mem_ball_zero_iff.mp hw).le, hderiv_comp, norm_mul, mul_pow,
      hen, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [hcov]
  refine hlp.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcircle : ∫ θ in (0 : ℝ)..(2 * π), ‖f (mobiusDisc a (Complex.exp (θ * I)))‖ ^ 2 ≤
      ∫ _ in (0 : ℝ)..(2 * π), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_
      intervalIntegrable_const fun θ _ ↦ ?_
    · refine ((hcomp_diff.continuousOn.comp (by fun_prop)
        fun θ _ ↦ ?_).norm.pow 2).intervalIntegrable
      simp [hR']
    · have hmem : mobiusDisc a (Complex.exp (θ * I)) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        have hz1 : ‖Complex.exp (θ * I)‖ ≤ 1 := by simp
        have h1 := one_sub_norm_sq_mobiusDisc ha hz1
        have hnn : 0 ≤ 1 - ‖mobiusDisc a (Complex.exp (θ * I))‖ ^ 2 := by
          rw [h1]
          have hda : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
          have hdz : 0 ≤ 1 - ‖Complex.exp (θ * I)‖ ^ 2 := by simp
          positivity
        nlinarith [norm_nonneg (mobiusDisc a (Complex.exp (θ * I)))]
      have hle := hf1 _ hmem
      nlinarith [norm_nonneg (f (mobiusDisc a (Complex.exp (θ * I))))]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hcircle
  linarith

/-- Carleson-coordinate measure on `ℝ × ℝ` associated to a nonnegative weight `w : ℂ → ℝ` on
`ball (0 : ℂ) 1`, pushed into `(θ, t) ∈ [0, 2π) × (0, 1)` via `z = (1 - t) e^{iθ}` with area
Jacobian `(1 - t) dθ dt`. -/
noncomputable def discCarlesonMeasure (w : ℂ → ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦
    if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
      ENNReal.ofReal (w ((1 - p.2) • Complex.exp (p.1 * I)) * (1 - p.2))
    else 0

/-- Definitional unfolding of `Complex.CoronaWolff.discCarlesonMeasure`. -/
theorem discCarlesonMeasure_def (w : ℂ → ℝ) :
    discCarlesonMeasure w =
      volume.withDensity fun p : ℝ × ℝ ↦
        if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
          ENNReal.ofReal (w ((1 - p.2) • Complex.exp (p.1 * I)) * (1 - p.2))
        else 0 := by
  rw [discCarlesonMeasure]

/-- Change of variables from Carleson coordinates `[0, 2π) × (0, 1)` with Jacobian `(1 - t)` to
area measure on `ball (0 : ℂ) 1`. -/
theorem lintegral_discCarleson_eq_setLIntegral_ball {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - p.2) * h ((1 - p.2) • Complex.exp (p.1 * I)) =
    ∫⁻ z in ball (0 : ℂ) 1, h z := by
  have hmap_m : Measurable (fun p : ℝ × ℝ ↦ (1 - p.2) • Complex.exp (p.1 * I)) := by fun_prop
  have hf_m : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (1 - p.2) * h ((1 - p.2) • Complex.exp (p.1 * I))) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_snd)).mul (hh.comp hmap_m)
  have h1 : ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - p.2) * h ((1 - p.2) • Complex.exp (p.1 * I)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ θ in Ico (0 : ℝ) (2 * π),
        ENNReal.ofReal (1 - t) * h ((1 - t) • Complex.exp (θ * I)) := by
    rw [Measure.volume_eq_prod]
    exact setLIntegral_prod_symm _ hf_m.aemeasurable
  rw [h1]
  have hr_sub : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ θ in Ico (0 : ℝ) (2 * π),
        ENNReal.ofReal (1 - t) * h ((1 - t) • Complex.exp (θ * I)) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r * h (Complex.polarCoord.symm (r, θ)) := by
    have hsub_mp := Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hemb : MeasurableEmbedding (fun t : ℝ ↦ 1 - t) :=
      (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
    have hsub_eq := hsub_mp.setLIntegral_comp_preimage_emb hemb
      (fun r : ℝ ↦ ∫⁻ θ in Ico (0 : ℝ) (2 * π),
        ENNReal.ofReal r * h (r • Complex.exp (θ * I))) (Ioo (0 : ℝ) 1)
    rw [hpre] at hsub_eq
    rw [hsub_eq]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hpol : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = r • Complex.exp (θ * I) := fun θ ↦ by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.real_smul]
      simp
    simp_rw [hpol]
    have hsplit1 : Ico (0 : ℝ) (2 * π) = Ico 0 π ∪ Ico π (2 * π) := by
      ext θ; simp only [mem_Ico, mem_union]; constructor
      · intro ⟨h0, h2⟩
        by_cases hlt : θ < π
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr ⟨not_lt.mp hlt, h2⟩
      · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
        · exact ⟨h0, h1.trans (by linarith [Real.pi_pos])⟩
        · exact ⟨(by linarith [Real.pi_pos] : (0 : ℝ) ≤ π).trans h1, h2⟩
    have hsplit2 : Ico (-π) π = Ico (-π) 0 ∪ Ico 0 π := by
      ext θ; simp only [mem_Ico, mem_union]; constructor
      · intro ⟨h1, h2⟩
        by_cases hlt : θ < 0
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨not_lt.mp hlt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans Real.pi_pos⟩
        · exact ⟨(by linarith [Real.pi_pos] : -π ≤ 0).trans h1, h2⟩
    have hIoo_Ico : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * h (r • Complex.exp (θ * I)) =
        ∫⁻ θ in Ico (-π) π, ENNReal.ofReal r * h (r • Complex.exp (θ * I)) :=
      setLIntegral_congr Ioo_ae_eq_Ico
    have hdisj1 : Disjoint (Ico (0 : ℝ) π) (Ico π (2 * π)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx2.1 hx1.2
    have hdisj2 : Disjoint (Ico (-π) 0) (Ico 0 π) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx2.1 hx1.2
    rw [hIoo_Ico, hsplit1, hsplit2,
      lintegral_union measurableSet_Ico hdisj1,
      lintegral_union measurableSet_Ico hdisj2, add_comm]
    congr 1
    have hmp := measurePreserving_add_right volume (2 * π)
    have hpre2 : (fun θ : ℝ ↦ θ + 2 * π) ⁻¹' Ico π (2 * π) = Ico (-π) 0 := by
      ext θ; simp only [mem_preimage, mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hshift_eq := hmp.setLIntegral_comp_preimage_emb
      (Homeomorph.addRight (2 * π)).measurableEmbedding
      (fun θ : ℝ ↦ ENNReal.ofReal r * h (r • Complex.exp (θ * I))) (Ico π (2 * π))
    rw [hpre2] at hshift_eq
    rw [← hshift_eq]
    refine setLIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
    have hexp : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      have : ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  rw [hr_sub]
  have hball_eq : ∫⁻ z in ball (0 : ℂ) 1, h z =
      ∫⁻ z, (ball (0 : ℂ) 1).indicator h z := (lintegral_indicator measurableSet_ball h).symm
  rw [hball_eq, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod]
  · have h0 : ∀ r : ℝ, ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r • (ball (0 : ℂ) 1).indicator h (Complex.polarCoord.symm (r, θ)) =
        if r ∈ Ioo (0 : ℝ) 1 then
          ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * h (Complex.polarCoord.symm (r, θ))
        else 0 := fun r ↦ by
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · simp only [hr, ↓reduceIte]
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]; exact hr.2
        rw [Set.indicator_of_mem hmem, smul_eq_mul]
      · simp only [hr, ↓reduceIte]
        trans ∫⁻ _ in Ioo (-π) π, (0 : ℝ≥0∞)
        · refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          by_cases hr0 : r ≤ 0
          · simp [ENNReal.ofReal_eq_zero.mpr hr0]
          · push Not at hr0
            have hnot : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr0]
              exact fun hlt ↦ hr ⟨hr0, hlt⟩
            rw [Set.indicator_of_notMem hnot, smul_zero]
        · exact lintegral_zero
    simp_rw [h0]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · have hr0 : r ∈ Ioi (0 : ℝ) := hr.1
      simp only [Set.indicator_of_mem hr0, Set.indicator_of_mem hr, hr, ↓reduceIte]
    · by_cases hr0 : r ∈ Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem hr0, Set.indicator_of_notMem hr, hr, ↓reduceIte]
      · simp only [Set.indicator_of_notMem hr0, Set.indicator_of_notMem hr]
  · have hpol_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      have : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) = fun p ↦
          (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I) := by
        ext p; exact Complex.polarCoord_symm_apply p
      rw [this]; fun_prop
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).smul
      ((hh.indicator measurableSet_ball).comp hpol_meas)).aemeasurable

/-- **Carleson-measure estimate for `|f'|^2 log(1/|z|) dA`**: if `f` is holomorphic on `ball 0 R`
(`1 < R`) and `‖f z‖ ≤ 1` on `closedBall 0 1`, then `discCarlesonMeasure (fun z ↦ ‖f' z‖^2 *
(-log ‖z‖))` is a Carleson measure on `(ℝ, volume)` with explicit constant `36 : ℝ≥0`. -/
theorem isCarlesonMeasureWith_norm_deriv_sq_mul_neg_log {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hf1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    IsCarlesonMeasureWith 36 volume
      (discCarlesonMeasure fun z ↦ ‖deriv f z‖ ^ 2 * (-Real.log ‖z‖)) := by
  set w : ℂ → ℝ := fun z ↦ ‖deriv f z‖ ^ 2 * (-Real.log ‖z‖)
  set g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
      ENNReal.ofReal (w ((1 - p.2) • Complex.exp (p.1 * I)) * (1 - p.2))
    else 0
  have hto_ball : ∀ (h : ℂ → ℝ≥0∞), Measurable h →
      ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - p.2) * h ((1 - p.2) • Complex.exp (p.1 * I)) =
      ∫⁻ z in ball (0 : ℂ) 1, h z := fun _ hh ↦
    lintegral_discCarleson_eq_setLIntegral_ball hh
  refine ⟨?_, fun c r hr ↦ ?_⟩
  · rw [discCarlesonMeasure, withDensity_apply _ (MeasurableSet.univ.prod measurableSet_Iic)]
    trans ∫⁻ _ in (univ : Set ℝ) ×ˢ Iic (0 : ℝ), (0 : ℝ≥0∞)
    · refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Iic) fun p hp ↦ ?_
      have hnot : ¬(p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1) :=
        fun h ↦ not_lt.mpr hp.2 h.2.1
      simp only [hnot, ↓reduceIte]
    · exact lintegral_zero
  · rw [discCarlesonMeasure, withDensity_apply _ (measurableSet_carlesonTent c r)]
    have hvol : volume (ball c r) = ENNReal.ofReal (2 * r) := by
      rw [Real.volume_ball]
    rw [hvol]
    by_cases hr_half : (1 / 2 : ℝ) ≤ r
    · -- Large tent: bound by the full disc integral `≤ π / 2 ≤ 36 * (2 * r)`.
      have hle_full : ∫⁻ p in carlesonTent c r, g p ≤
          ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1,
            ENNReal.ofReal (1 - p.2) * ENNReal.ofReal (w ((1 - p.2) • Complex.exp (p.1 * I))) := by
        calc ∫⁻ p in carlesonTent c r, g p
            ≤ ∫⁻ p, g p := setLIntegral_le_lintegral _ _
          _ = ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1, g p := by
              rw [← lintegral_indicator (measurableSet_Ico.prod measurableSet_Ioo)]
              exact lintegral_congr fun p ↦ by
                by_cases hp : p ∈ Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1
                · simp [Set.indicator_of_mem hp]
                · simp only [Set.indicator_of_notMem hp, g, ite_eq_right_iff]
                  intro h; exact False.elim (hp ⟨h.1, h.2⟩)
          _ = ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1,
                ENNReal.ofReal (1 - p.2) *
                  ENNReal.ofReal (w ((1 - p.2) • Complex.exp (p.1 * I))) := by
              refine setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦ ?_
              simp only [g, hp.1, hp.2, and_self, ↓reduceIte, mul_comm (w _) (1 - p.2),
                ENNReal.ofReal_mul (sub_nonneg.mpr hp.2.2.le)]
      have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (w z)) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_deriv f).norm.pow_const 2).mul
            (Real.measurable_log.comp measurable_norm).neg)
      rw [hto_ball _ hw_meas] at hle_full
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hmob0 := lintegral_ball_norm_deriv_sq_mul_neg_log_mobius_le hR hf hf1 h0
      have hmob0' : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (w z) ≤ ENNReal.ofReal (π / 2) := by
        refine le_trans (le_of_eq ?_) hmob0
        refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
        simp [w, mobiusDisc]
      refine (hle_full.trans hmob0').trans ?_
      rw [show ((36 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 36 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_four])
    · -- Small tent `0 < r < 1/2`: use Möbius center `a = (1 - r) e^{i c}`.
      push Not at hr_half
      set a : ℂ := (1 - r) • Complex.exp (c * I)
      have ha_norm : ‖a‖ = 1 - r := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
      have ha_mem : a ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, ha_norm]; linarith
      have hpw : ∀ p ∈ carlesonTent c r, g p ≤
          ENNReal.ofReal (36 * r) *
            (if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
              ENNReal.ofReal (1 - p.2) *
                ENNReal.ofReal (‖deriv f ((1 - p.2) • Complex.exp (p.1 * I))‖ ^ 2 *
                  (-Real.log ‖mobiusDisc (-a) ((1 - p.2) • Complex.exp (p.1 * I))‖))
            else 0) := by
        intro p hp
        by_cases hdom : p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1
        · simp only [g, hdom.1, hdom.2, and_self, ↓reduceIte]
          set z : ℂ := (1 - p.2) • Complex.exp (p.1 * I)
          have hz_norm : ‖z‖ = 1 - p.2 := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [hdom.2.2]),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hpr : p.2 < r := hp.2.2
          have hdist_θ : |p.1 - c| < r := by
            simpa [Real.dist_eq] using mem_ball.mp hp.1
          -- Bound `‖1 - conj a * z‖ ≤ 3 * r`.
          have hden_le : ‖1 + conj (-a) * z‖ ≤ 3 * r := by
            have h1 : 1 + conj (-a) * z =
                (1 - (1 - r) * (1 - p.2) : ℝ) +
                  ((1 - r) * (1 - p.2) : ℝ) • (1 - Complex.exp (((p.1 - c : ℝ) : ℂ) * I)) := by
              have hprod : conj a * z =
                  ((1 - r) * (1 - p.2) : ℝ) • Complex.exp (((p.1 - c : ℝ) : ℂ) * I) := by
                simp only [a, z, Complex.real_smul, Complex.conj_ofReal,
                  ← Complex.exp_conj, map_mul, Complex.conj_I]
                have hexp : Complex.exp ((c : ℂ) * (-I)) * Complex.exp ((p.1 : ℂ) * I) =
                    Complex.exp (((p.1 - c : ℝ) : ℂ) * I) := by
                  rw [← Complex.exp_add]
                  congr 1; push_cast; ring
                calc ((1 - r : ℝ) : ℂ) * Complex.exp ((c : ℂ) * (-I)) *
                      (((1 - p.2 : ℝ) : ℂ) * Complex.exp ((p.1 : ℂ) * I))
                    = (((1 - r) * (1 - p.2) : ℝ) : ℂ) *
                        (Complex.exp ((c : ℂ) * (-I)) * Complex.exp ((p.1 : ℂ) * I)) := by
                      push_cast; ring
                  _ = _ := by rw [hexp]
              simp only [map_neg, neg_mul, hprod, Complex.real_smul]
              push_cast; ring
            rw [h1]
            have hdiff1 : ‖((1 - (1 - r) * (1 - p.2) : ℝ) : ℂ)‖ ≤ 2 * r := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hdom.2.1, hdom.2.2])]
              nlinarith [hdom.2.1, hpr]
            have hdiff2 : ‖1 - Complex.exp (((p.1 - c : ℝ) : ℂ) * I)‖ ≤ |p.1 - c| := by
              have hsq : ‖1 - Complex.exp (((p.1 - c : ℝ) : ℂ) * I)‖ ^ 2 ≤ |p.1 - c| ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
                  Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_sub]
                have hcos := Real.cos_two_mul' ((p.1 - c) / 2)
                rw [show 2 * ((p.1 - c) / 2) = p.1 - c by ring] at hcos
                have hsin_le : |Real.sin ((p.1 - c) / 2)| ≤ |(p.1 - c) / 2| :=
                  Real.abs_sin_le_abs
                have hsin_sq : Real.sin ((p.1 - c) / 2) ^ 2 ≤ ((p.1 - c) / 2) ^ 2 := by
                  rw [← sq_abs, ← sq_abs ((p.1 - c) / 2)]
                  exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
                nlinarith [Real.cos_sq_add_sin_sq (p.1 - c),
                  Real.cos_sq_add_sin_sq ((p.1 - c) / 2), hcos, sq_abs (p.1 - c)]
              nlinarith [norm_nonneg (1 - Complex.exp (((p.1 - c : ℝ) : ℂ) * I)),
                abs_nonneg (p.1 - c)]
            have hprod_le : (1 - r) * (1 - p.2) ≤ 1 := by nlinarith [hdom.2.1, hdom.2.2]
            have hprod_nn : 0 ≤ (1 - r) * (1 - p.2) := by nlinarith [hdom.2.1, hdom.2.2]
            calc ‖((1 - (1 - r) * (1 - p.2) : ℝ) : ℂ) +
                    ((1 - r) * (1 - p.2) : ℝ) • (1 - Complex.exp (((p.1 - c : ℝ) : ℂ) * I))‖
                ≤ ‖((1 - (1 - r) * (1 - p.2) : ℝ) : ℂ)‖ +
                    ‖((1 - r) * (1 - p.2) : ℝ) • (1 - Complex.exp (((p.1 - c : ℝ) : ℂ) * I))‖ :=
                  norm_add_le _ _
              _ ≤ 2 * r + (1 - r) * (1 - p.2) * |p.1 - c| := by
                  rw [norm_smul, Real.norm_of_nonneg hprod_nn]
                  exact add_le_add hdiff1 (mul_le_mul_of_nonneg_left hdiff2 hprod_nn)
              _ ≤ 2 * r + 1 * r := by
                  gcongr
              _ = 3 * r := by ring
          -- Lower bound `-log ‖mobiusDisc (-a) z‖ ≥ p.2 / (18 * r)`.
          have ha'_norm : ‖-a‖ < 1 := by rw [norm_neg, ha_norm]; linarith
          have hz_le1 : ‖z‖ ≤ 1 := by rw [hz_norm]; linarith [hdom.2.1]
          have hmob_sq := one_sub_norm_sq_mobiusDisc ha'_norm hz_le1
          have hmob_lt1 : ‖mobiusDisc (-a) z‖ < 1 :=
            mem_ball_zero_iff.mp (mobiusDisc_mem_ball ha'_norm
              (mem_ball_zero_iff.mpr (by rw [hz_norm]; linarith [hdom.2.1])))
          have hlog_mob : p.2 / (18 * r) ≤ -Real.log ‖mobiusDisc (-a) z‖ := by
            have hnum : r * p.2 ≤ (1 - ‖-a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
              rw [norm_neg, ha_norm, hz_norm]
              have hr2 : r ≤ 1 - (1 - r) ^ 2 := by nlinarith
              have hp2 : p.2 ≤ 1 - (1 - p.2) ^ 2 := by nlinarith [hdom.2.1, hdom.2.2]
              exact mul_le_mul hr2 hp2 hdom.2.1.le (by linarith)
            have hden_pos : 0 < ‖1 + conj (-a) * z‖ ^ 2 :=
              pow_pos (norm_pos_iff.mpr (mobiusDisc_denom_ne_zero ha'_norm hz_le1)) 2
            have hden_sq : ‖1 + conj (-a) * z‖ ^ 2 ≤ (3 * r) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hden_le 2
            have h1sub : p.2 / (9 * r) ≤ 1 - ‖mobiusDisc (-a) z‖ ^ 2 := by
              rw [hmob_sq]
              calc p.2 / (9 * r) = (r * p.2) / (3 * r) ^ 2 := by field_simp [hr.ne']; ring
                _ ≤ (1 - ‖-a‖ ^ 2) * (1 - ‖z‖ ^ 2) / (3 * r) ^ 2 :=
                    div_le_div_of_nonneg_right hnum (by positivity)
                _ ≤ (1 - ‖-a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + conj (-a) * z‖ ^ 2 :=
                    div_le_div_of_nonneg_left (by nlinarith [hdom.2.1, hr]) hden_pos hden_sq
            have hm_pos : 0 < ‖mobiusDisc (-a) z‖ := by
              rw [norm_pos_iff, mobiusDisc]
              refine div_ne_zero ?_ (mobiusDisc_denom_ne_zero ha'_norm hz_le1)
              intro hza
              have hzeq : z = a := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hza)
              have hnorm_eq : ‖z‖ = ‖a‖ := congrArg norm hzeq
              linarith [hz_norm, ha_norm, hpr]
            have hlog_sq : Real.log (‖mobiusDisc (-a) z‖ ^ 2) ≤ ‖mobiusDisc (-a) z‖ ^ 2 - 1 :=
              Real.log_le_sub_one_of_pos (pow_pos hm_pos 2)
            rw [Real.log_pow] at hlog_sq
            push_cast at hlog_sq
            have hhalf : p.2 / (18 * r) = (p.2 / (9 * r)) / 2 := by ring
            linarith
          -- Upper bound `-log (1 - p.2) ≤ 2 * p.2` since `p.2 < r < 1/2`.
          have hlog_z : -Real.log ‖z‖ ≤ 2 * p.2 := by
            rw [hz_norm]
            have h1mp_pos : 0 < 1 - p.2 := by linarith [hdom.2.2]
            have hlog_inv : Real.log ((1 - p.2)⁻¹) ≤ (1 - p.2)⁻¹ - 1 :=
              Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp_pos)
            rw [Real.log_inv] at hlog_inv
            have hinv_le : (1 - p.2)⁻¹ - 1 ≤ 2 * p.2 := by
              rw [inv_eq_one_div, div_sub_one h1mp_pos.ne', div_le_iff₀ h1mp_pos]
              nlinarith [hdom.2.1, hpr, hr_half]
            exact hlog_inv.trans hinv_le
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hdom.2.2.le),
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hkey : -Real.log ‖z‖ ≤ (36 * r) * (-Real.log ‖mobiusDisc (-a) z‖) := by
            have : (36 * r) * (p.2 / (18 * r)) = 2 * p.2 := by field_simp [hr.ne']; ring
            calc -Real.log ‖z‖ ≤ 2 * p.2 := hlog_z
              _ = (36 * r) * (p.2 / (18 * r)) := this.symm
              _ ≤ (36 * r) * (-Real.log ‖mobiusDisc (-a) z‖) :=
                  mul_le_mul_of_nonneg_left hlog_mob (by positivity)
          have hfac : 0 ≤ ‖deriv f z‖ ^ 2 * (1 - p.2) :=
            mul_nonneg (sq_nonneg _) (by linarith [hdom.2.2])
          have := mul_le_mul_of_nonneg_left hkey hfac
          linarith
        · simp only [g, hdom, ↓reduceIte, mul_zero, le_rfl]
      have hmeas_mob : Measurable (fun z : ℂ ↦
          ENNReal.ofReal (‖deriv f z‖ ^ 2 * (-Real.log ‖mobiusDisc (-a) z‖))) := by
        refine ENNReal.measurable_ofReal.comp ?_
        refine ((measurable_deriv f).norm.pow_const 2).mul ?_
        have hmob_m : Measurable (mobiusDisc (-a)) := by
          unfold mobiusDisc; fun_prop
        exact (Real.measurable_log.comp (measurable_norm.comp hmob_m)).neg
      calc ∫⁻ p in carlesonTent c r, g p
          ≤ ∫⁻ p in carlesonTent c r, ENNReal.ofReal (36 * r) *
              (if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
                ENNReal.ofReal (1 - p.2) *
                  ENNReal.ofReal (‖deriv f ((1 - p.2) • Complex.exp (p.1 * I))‖ ^ 2 *
                    (-Real.log ‖mobiusDisc (-a) ((1 - p.2) • Complex.exp (p.1 * I))‖))
              else 0) := setLIntegral_mono_ae' (measurableSet_carlesonTent c r) (ae_of_all _ hpw)
        _ ≤ ENNReal.ofReal (36 * r) *
              ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1,
                ENNReal.ofReal (1 - p.2) *
                  ENNReal.ofReal (‖deriv f ((1 - p.2) • Complex.exp (p.1 * I))‖ ^ 2 *
                    (-Real.log ‖mobiusDisc (-a) ((1 - p.2) • Complex.exp (p.1 * I))‖)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine mul_le_mul_right ?_ _
              calc ∫⁻ p in carlesonTent c r,
                    (if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
                      ENNReal.ofReal (1 - p.2) *
                        ENNReal.ofReal (‖deriv f ((1 - p.2) • Complex.exp (p.1 * I))‖ ^ 2 *
                          (-Real.log ‖mobiusDisc (-a) ((1 - p.2) • Complex.exp (p.1 * I))‖))
                    else 0)
                  ≤ ∫⁻ p : ℝ × ℝ, (if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
                      ENNReal.ofReal (1 - p.2) *
                        ENNReal.ofReal (‖deriv f ((1 - p.2) • Complex.exp (p.1 * I))‖ ^ 2 *
                          (-Real.log ‖mobiusDisc (-a) ((1 - p.2) • Complex.exp (p.1 * I))‖))
                    else 0) := setLIntegral_le_lintegral _ _
                _ = ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1,
                      ENNReal.ofReal (1 - p.2) *
                        ENNReal.ofReal (‖deriv f ((1 - p.2) • Complex.exp (p.1 * I))‖ ^ 2 *
                          (-Real.log ‖mobiusDisc (-a) ((1 - p.2) • Complex.exp (p.1 * I))‖)) := by
                    rw [← lintegral_indicator (measurableSet_Ico.prod measurableSet_Ioo)]
                    exact lintegral_congr fun p ↦ by
                      by_cases hp : p ∈ Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1
                      · simp only [Set.indicator_of_mem hp, hp.1, hp.2, and_self, ↓reduceIte]
                      · simp only [Set.indicator_of_notMem hp, ite_eq_right_iff]
                        intro h; exact False.elim (hp ⟨h.1, h.2⟩)
        _ = ENNReal.ofReal (36 * r) *
              ∫⁻ z in ball (0 : ℂ) 1,
                ENNReal.ofReal (‖deriv f z‖ ^ 2 * (-Real.log ‖mobiusDisc (-a) z‖)) := by
              rw [hto_ball _ hmeas_mob]
        _ ≤ ENNReal.ofReal (36 * r) * ENNReal.ofReal (π / 2) :=
              mul_le_mul_right
                (lintegral_ball_norm_deriv_sq_mul_neg_log_mobius_le hR hf hf1 ha_mem) _
        _ ≤ (36 : ℝ≥0) * ENNReal.ofReal (2 * r) := by
              rw [show ((36 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 36 by norm_num,
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_lt_four])

end CoronaWolff

end Complex
