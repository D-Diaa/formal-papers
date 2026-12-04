/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import PaperLib.Analysis.Complex.BoundaryLimits.Stolz
import PaperLib.Analysis.Complex.Mergelyan
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalArcLength
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalBoundaryAC
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalStolz
import PaperLib.Analysis.Complex.SmirnovDomains.DiscMoebius
import PaperLib.Analysis.Complex.SmirnovDomains.DiscMoebiusPullback
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneBoundary
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneJensen
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneStolz
import PaperLib.Analysis.Complex.SmirnovDomains.PrivalovUniqueness
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Golubev–Privalov–Smirnov Vanishing-Moments Characterization of $H^\infty(\Omega)$

This module proves the Golubev–Privalov–Smirnov vanishing-moments theorem unconditionally under
standard Lean axioms (`PaperLib.SmirnovDomains.memHInfty_of_vanishing_moments`): on any Smirnov
domain $(\Omega, \gamma, a, b)$, if $f : \mathbb{C} \to \mathbb{C}$ is holomorphic on $\Omega$,
agrees with its nontangential boundary trace along $\gamma$, lies in $L^\infty(\Gamma, ds)$, and
has vanishing polynomial contour moments $\int_\gamma z^n f(z)\,dz = 0$ for all $n \in \mathbb{N}$,
then $f \in H^\infty(\Omega)$.

The proof combines:
1. Mergelyan's polynomial approximation theorem on $\overline{\Omega}$ applied to powers of the
   conformal inverse $\varphi^{-1}$, transferring vanishing moments to trigonometric moments of
   $h(\theta) = (\varphi')^*(e^{i\theta}) f(\varphi(e^{i\theta}))$ on $[0, 2\pi]$.
2. The $H^1(\mathbb{D})$ Poisson–Cauchy moment theorem and Privalov's nontangential uniqueness
   theorem, proving $\varphi'(w) f(\varphi(w)) = H(w)$ throughout $\mathbb{D}$.
3. Möbius pullback, Jensen's inequality
   (`PaperLib.SmirnovDomains.jensen_log_norm_le_circle_integral`),
   and outerness of $\varphi'$ to deduce the uniform interior bound
   $\|f(z)\| \le \|f\|_{L^\infty(\Gamma, ds)}$ on $\Omega$.

## Main results

* `PaperLib.SmirnovDomains.memHInfty_of_vanishing_moments`: Golubev–Privalov–Smirnov
  vanishing-moments criterion for membership in $H^\infty(\Omega)$ on Smirnov domains.

## References

* V. V. Golubev, *Single-valued Analytic Functions with a Perfect Set of Singularities* (Russian),
  Moscow (1916).
* V. I. Smirnov, "Sur les formules de Cauchy et de Green et quelques problèmes qui s'y
  rattachent", *Izv. Akad. Nauk SSSR* **1932** (1932), 337–372.
* I. I. Privalov, *Randeigenschaften analytischer Funktionen*, 2nd ed., Berlin (1956).
* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Theorem 10.4.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Polynomial Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

private lemma unitCircleCurve_pow (n : ℕ) (θ : ℝ) :
    unitCircleCurve θ ^ n = unitCircleCurve ((n : ℝ) * θ) := by
  rw [unitCircleCurve_apply, unitCircleCurve_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma unitCircleCurve_add_two_pi_vm (θ : ℝ) :
    unitCircleCurve (θ + 2 * Real.pi) = unitCircleCurve θ := by
  rw [unitCircleCurve_apply, unitCircleCurve_apply]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma periodic_unitDiscRadialLimit_vm (g : ℂ → ℂ) :
    Function.Periodic (unitDiscRadialLimit g) (2 * Real.pi) := fun θ ↦ by
  simp only [unitDiscRadialLimit_def]
  congr 1
  funext r
  rw [scaledCircleCurve_apply, scaledCircleCurve_apply, ← unitCircleCurve_apply,
    ← unitCircleCurve_apply, unitCircleCurve_add_two_pi_vm]

private lemma ae_periodic_restrict_Icc_to_volume_vm {p : ℝ → Prop}
    (hp_per : ∀ θ : ℝ, p (θ + 2 * Real.pi) ↔ p θ)
    (hp : ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))), p θ) :
    ∀ᵐ θ ∂volume, p θ := by
  have hp_int : ∀ k : ℤ, volume ({θ : ℝ | ¬ p θ} ∩ Icc ((k : ℝ) * (2 * Real.pi))
      (((k : ℝ) + 1) * (2 * Real.pi))) = 0 := fun k ↦ by
    have h0 : volume ({θ : ℝ | ¬ p θ} ∩ Icc (0 : ℝ) (2 * Real.pi)) = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hp
      refine measure_mono_null (fun θ hθ ↦ ?_) hp
      simpa only [mem_ofPred_eq, not_imp] using ⟨hθ.2, hθ.1⟩
    have hnat : ∀ (n : ℕ) (θ : ℝ), p (θ + (n : ℝ) * (2 * Real.pi)) ↔ p θ := fun n ↦ by
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
        intro θ
        push_cast
        rw [show θ + ((n : ℝ) + 1) * (2 * Real.pi) =
            (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, hp_per, ih]
    have hneg : ∀ (n : ℕ) (θ : ℝ), p (θ - (n : ℝ) * (2 * Real.pi)) ↔ p θ := fun n ↦ by
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
        intro θ
        push_cast
        rw [← hp_per (θ - ((n : ℝ) + 1) * (2 * Real.pi)),
          show θ - ((n : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi =
            θ - (n : ℝ) * (2 * Real.pi) by ring, ih]
    have hper_k : ∀ θ : ℝ, p (θ + (k : ℝ) * (2 * Real.pi)) ↔ p θ := fun θ ↦ by
      cases k with
      | ofNat n => simpa using hnat n θ
      | negSucc n =>
        have h := hneg (n + 1) θ
        push_cast at h ⊢
        rwa [show θ + -((n : ℝ) + 1) * (2 * Real.pi) =
            θ - ((n : ℝ) + 1) * (2 * Real.pi) by ring]
    have himg : (fun θ : ℝ ↦ θ + (k : ℝ) * (2 * Real.pi)) ''
        ({θ : ℝ | ¬ p θ} ∩ Icc (0 : ℝ) (2 * Real.pi)) =
        {θ : ℝ | ¬ p θ} ∩ Icc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨(hper_k x).not.mpr hx1, by linarith [hx2.1], by linarith [hx2.2]⟩
      · rintro ⟨hy1, hy2⟩
        refine ⟨y - (k : ℝ) * (2 * Real.pi), ⟨?_, by linarith [hy2.1], by linarith [hy2.2]⟩,
          by ring⟩
        have hy1' : ¬ p y := hy1
        exact (hper_k (y - (k : ℝ) * (2 * Real.pi))).not.mp
          (by simpa only [sub_add_cancel] using hy1')
    have hpre : (fun θ : ℝ ↦ θ + (k : ℝ) * (2 * Real.pi)) ''
        ({θ : ℝ | ¬ p θ} ∩ Icc (0 : ℝ) (2 * Real.pi)) =
        (fun y : ℝ ↦ y + (-(k : ℝ) * (2 * Real.pi))) ⁻¹'
          ({θ : ℝ | ¬ p θ} ∩ Icc (0 : ℝ) (2 * Real.pi)) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [mem_preimage, add_assoc, add_neg_cancel, add_zero, neg_mul] using hx
      · intro hy
        exact ⟨y + (-(k : ℝ) * (2 * Real.pi)), hy, by ring⟩
    rw [← himg, hpre, MeasureTheory.measure_preimage_add_right, h0]
  have hcov : {θ : ℝ | ¬ p θ} = ⋃ k : ℤ,
      {θ : ℝ | ¬ p θ} ∩ Icc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
    ext θ
    refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
    · refine mem_iUnion.mpr ⟨Int.floor (θ / (2 * Real.pi)), hθ, ?_, ?_⟩
      · exact (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
      · exact ((div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)).le
    · obtain ⟨_, h, _⟩ := mem_iUnion.mp hθ
      exact h
  rw [ae_iff, hcov]
  exact measure_iUnion_null hp_int

private lemma arcLengthMeasure_restrict_image
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsRectifiableJordanCurve γ a b) :
    (arcLengthMeasure γ a b).restrict (γ '' Icc a b) = arcLengthMeasure γ a b := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs]
  have hae := ae_mem_image_arcLengthMeasure hγ.isRectifiablePath
  have hdiff : arcLengthMeasure γ a b (s \ (γ '' Icc a b)) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp hae)
  have hadd := measure_inter_add_sdiff s hγ.isCompact_image.isClosed.measurableSet
    (μ := arcLengthMeasure γ a b)
  rwa [hdiff, add_zero] at hadd

private lemma contourIntegrable_continuousOn_mul_memLp_top
    {γ : ℝ → ℂ} {a b : ℝ} {f g : ℂ → ℂ}
    (hγ : IsRectifiableJordanCurve γ a b)
    (hLp : MemLp f ⊤ (arcLengthMeasure γ a b))
    (hg : ContinuousOn g (γ '' Icc a b)) :
    ContourIntegrable γ a b (fun z ↦ g z * f z) := by
  set μ := arcLengthMeasure γ a b
  obtain ⟨B, hB⟩ := hγ.isCompact_image.exists_bound_of_continuousOn hg
  have hg_meas : AEStronglyMeasurable g μ := by
    rw [show μ = (arcLengthMeasure γ a b).restrict (γ '' Icc a b) from
      (arcLengthMeasure_restrict_image hγ).symm]
    exact hg.aestronglyMeasurable hγ.isCompact_image.isClosed.measurableSet
  have h_mem : MemLp (fun z ↦ g z * f z) ⊤ μ := by
    refine memLp_top_of_bound (hg_meas.mul hLp.aestronglyMeasurable)
      (B * (eLpNorm f ⊤ μ).toReal) ?_
    filter_upwards [ae_mem_image_arcLengthMeasure hγ.isRectifiablePath,
      ae_le_essSup (f := fun z ↦ ‖f z‖ₑ) (μ := μ)] with z hz_img hz_sup
    rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top hLp.aestronglyMeasurable]
      at hz_sup
    have hf_le : ‖f z‖ ≤ (eLpNorm f ⊤ μ).toReal := by
      simpa using ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne hz_sup
    rw [norm_mul]
    exact mul_le_mul (hB z hz_img) hf_le (norm_nonneg _)
      ((norm_nonneg _).trans (hB z hz_img))
  have : IsFiniteMeasure μ := isFiniteMeasure_arcLengthMeasure hγ.isRectifiablePath
  exact contourIntegrable_of_integrable_arcLengthMeasure hγ.le hγ.continuousOn
    hγ.boundedVariationOn (h_mem.integrable le_top)

private lemma contourIntegral_poly_mul_eq_zero {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hγ : IsRectifiableJordanCurve γ a b)
    (hLp : MemLp f ⊤ (arcLengthMeasure γ a b))
    (hmom : ∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0)
    (P : ℂ[X]) :
    contourIntegral γ a b (fun z ↦ P.eval z * f z) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun z ↦ (p + q).eval z * f z) =
        fun z ↦ p.eval z * f z + q.eval z * f z := by
      ext z; simp [Polynomial.eval_add, add_mul]
    rw [heq, contourIntegral_add
      (contourIntegrable_continuousOn_mul_memLp_top hγ hLp p.continuous.continuousOn)
      (contourIntegrable_continuousOn_mul_memLp_top hγ hLp q.continuous.continuousOn),
      hp, hq, add_zero]
  | monomial n c =>
    have heq : (fun z ↦ (Polynomial.monomial n c).eval z * f z) =
        c • (fun z ↦ z ^ n * f z) := by
      ext z; simp [Polynomial.eval_monomial, smul_eq_mul]; ring
    rw [heq, contourIntegral_const_smul, hmom n, smul_zero]

private lemma integrable_circle_weighted_boundary
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ f : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hLp : MemLp f ⊤ (arcLengthMeasure γ a b)) :
    IntervalIntegrable
      (fun θ ↦ unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ)))
      volume 0 (2 * Real.pi) := by
  have hγ := hφ.isRectifiableJordanCurve
  have : IsFiniteMeasure (arcLengthMeasure γ a b) :=
    isFiniteMeasure_arcLengthMeasure hγ.isRectifiablePath
  have hf_int : Integrable f (arcLengthMeasure γ a b) := hLp.integrable le_top
  have hf_circ : ContourIntegrable γ a b f :=
    contourIntegrable_of_integrable_arcLengthMeasure hγ.le hγ.continuousOn
      hγ.boundedVariationOn hf_int
  have hcont := (contourIntegrable_iff_and_contourIntegral_eq_conformalBoundary hφ f).1.mp hf_circ
  have heq : (fun θ ↦ unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ))) =
      fun θ ↦ (-Complex.I) * (unitCircleCurve θ)⁻¹ *
        ((Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) *
          f (φ (unitCircleCurve θ))) := by
    ext θ
    have huc_ne : unitCircleCurve θ ≠ 0 := by
      rw [← norm_pos_iff, norm_unitCircleCurve]; exact zero_lt_one
    have hI2 : (-Complex.I) * Complex.I = 1 := by simp
    calc unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ))
        = ((-Complex.I) * Complex.I) * ((unitCircleCurve θ)⁻¹ * unitCircleCurve θ) *
            (unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ))) := by
          rw [hI2, inv_mul_cancel₀ huc_ne, one_mul, one_mul]
      _ = (-Complex.I) * (unitCircleCurve θ)⁻¹ *
            ((Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) *
              f (φ (unitCircleCurve θ))) := by ring
  have hwt_cont : Continuous (fun θ : ℝ ↦ (-Complex.I) * (unitCircleCurve θ)⁻¹) := by
    have huc_cont : Continuous unitCircleCurve :=
      LipschitzWith.continuous lipschitzWith_unitCircleCurve
    exact continuous_const.mul (huc_cont.inv₀ fun θ ↦ by
      rw [← norm_pos_iff, norm_unitCircleCurve]; exact zero_lt_one)
  rw [heq]
  exact hcont.continuousOn_mul hwt_cont.continuousOn

private lemma trigonometric_moments_eq_zero_of_vanishing_moments
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ f : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hLp : MemLp f ⊤ (arcLengthMeasure γ a b))
    (hmom : ∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0) :
    ∀ k : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        unitCircleCurve (((k + 1 : ℕ) : ℝ) * θ) *
          (unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ))) = 0 := by
  classical
  have hγ := hφ.isRectifiableJordanCurve
  set μ := arcLengthMeasure γ a b
  have hbdd_disc : Bornology.IsBounded unitDisc := unitDisc_eq_ball ▸ isBounded_ball
  let e := TauCeti.closureHomeomorph hbdd_disc
    (closure_unitDisc.symm ▸ hφ.continuousOn_closedBall)
    (Set.eqOn_refl φ unitDisc) (closure_unitDisc.symm ▸ hφ.injOn_closedBall)
  let ψ : ℂ → ℂ := fun ζ ↦
    if hζ : ζ ∈ closure (φ '' unitDisc) then (e.symm ⟨ζ, hζ⟩ : ℂ) else 0
  have h_cl_eq : closure (φ '' unitDisc) = closure Ω := by rw [hφ.image_eq]
  have hψ_cont : ContinuousOn ψ (closure Ω) := by
    rw [← h_cl_eq, continuousOn_iff_continuous_domRestrict]
    have heq : (closure (φ '' unitDisc)).domRestrict ψ = fun y ↦ (e.symm y : ℂ) := by
      ext y; dsimp only [Set.domRestrict, ψ]; rw [dite_eq_left y.2]
    rw [heq]
    exact continuous_subtype_val.comp e.symm.continuous
  have hψ_eq_inv : EqOn ψ (Function.invFunOn φ unitDisc) Ω := by
    intro w hw
    have hw_cl : w ∈ closure (φ '' unitDisc) := h_cl_eq ▸ subset_closure hw
    rcases (hφ.image_eq ▸ hw) with ⟨z, hz, rfl⟩
    have hz_cl : z ∈ closure unitDisc := subset_closure hz
    have he1 : (e.symm ⟨φ z, hw_cl⟩ : ℂ) = z := by
      have h_eq : e ⟨z, hz_cl⟩ = ⟨φ z, hw_cl⟩ := by
        ext; exact TauCeti.coe_closureHomeomorph_apply hbdd_disc _ _ _ ⟨z, hz_cl⟩
      have := congrArg e.symm h_eq
      rw [e.symm_apply_apply] at this
      exact (congrArg Subtype.val this).symm
    have he2 : Function.invFunOn φ unitDisc (φ z) = z := by
      have h_img : Function.invFunOn φ unitDisc '' (φ '' unitDisc) = unitDisc :=
        hφ.injOn.invFunOn_image (Set.Subset.refl _)
      have h_bij : Function.invFunOn φ unitDisc (φ z) ∈ unitDisc :=
        h_img.subset ⟨φ z, ⟨z, hz, rfl⟩, rfl⟩
      exact hφ.injOn h_bij hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
    dsimp only [ψ]
    simp only [hw_cl, ↓reduceDIte, he1, he2]
  have hψ_diff : DifferentiableOn ℂ ψ Ω :=
    ((DifferentiableOn.invFunOn hφ.differentiableOn isOpen_unitDisc hφ.injOn).congr
      (fun _ hw ↦ hψ_eq_inv (hφ.image_eq ▸ hw))).mono (hφ.image_eq ▸ Subset.rfl)
  have hψ_comp : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z := fun z hz ↦ by
    have hz_cl : z ∈ closure unitDisc := closure_unitDisc ▸ hz
    have hfz_cl : φ z ∈ closure (φ '' unitDisc) := by
      rw [← TauCeti.image_closure_eq_closure_image hbdd_disc
        (closure_unitDisc.symm ▸ hφ.continuousOn_closedBall) (Set.eqOn_refl φ unitDisc)]
      exact ⟨z, hz_cl, rfl⟩
    have h_eq : e ⟨z, hz_cl⟩ = ⟨φ z, hfz_cl⟩ := by
      ext; exact TauCeti.coe_closureHomeomorph_apply hbdd_disc _ _ _ ⟨z, hz_cl⟩
    dsimp only [ψ]
    simp only [hfz_cl, ↓reduceDIte]
    exact congrArg Subtype.val (e.symm_apply_eq.mpr h_eq.symm)
  have hK_cpt : IsCompact (closure Ω) :=
    hφ.eq_boundedComponent ▸ (isBounded_boundedComponent hγ.isCompact_image).isCompact_closure
  have hK_eq_hull : closure Ω = TauCeti.filledHull (γ '' Icc a b) := by
    rw [hφ.eq_boundedComponent, hγ.isJordanCurveParam.closure_boundedComponent]
  have hK_conn : IsConnected (closure Ω)ᶜ := by
    rw [hK_eq_hull]
    exact TauCeti.isConnected_compl_filledHull (by rw [Complex.rank_real_complex]; norm_num)
      hγ.isCompact_image.isBounded
  have hK_int : interior (closure Ω) = Ω := by
    rw [hK_eq_hull, hγ.isJordanCurveParam.isJordanCurve_image.interior_filledHull,
      ← boundedComponent_eq_filledHull_sdiff, ← hφ.eq_boundedComponent]
  intro k
  have h_contour_zero : contourIntegral γ a b (fun z ↦ ψ z ^ k * f z) = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    set M : ℝ := (eLpNorm f ⊤ μ).toReal
    set L : ℝ := pathLength γ a b
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hL_nn : 0 ≤ L := pathLength_nonneg γ a b
    set ε : ℝ := δ / ((M + 1) * (L + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨P, hP⟩ := Complex.mergelyan_polynomial_approx_of_isConnected_compl hK_cpt hK_conn
      (hψ_cont.pow k) (hK_int.symm ▸ (hψ_diff.pow k)) hε
    have hdiff_eq : contourIntegral γ a b (fun z ↦ ψ z ^ k * f z) =
        contourIntegral γ a b (fun z ↦ (ψ z ^ k - P.eval z) * f z) := by
      have hint_ψ : ContourIntegrable γ a b (fun z ↦ ψ z ^ k * f z) :=
        contourIntegrable_continuousOn_mul_memLp_top hγ hLp
          ((hψ_cont.pow k).mono (by rw [← hφ.frontier_eq]; exact frontier_subset_closure))
      have hint_P := contourIntegrable_continuousOn_mul_memLp_top hγ hLp P.continuous.continuousOn
      have hsub := contourIntegral_sub hint_ψ hint_P
      rw [contourIntegral_poly_mul_eq_zero hγ hLp hmom P, sub_zero] at hsub
      rw [← hsub]
      congr 1; ext z; simp [sub_mul]
    rw [hdiff_eq]
    have hrem_mem : MemLp (fun z ↦ (ψ z ^ k - P.eval z) * f z) ⊤ μ := by
      have hrem_cont : ContinuousOn (fun z ↦ ψ z ^ k - P.eval z) (γ '' Icc a b) :=
        ((hψ_cont.pow k).sub P.continuous.continuousOn).mono
          (by rw [← hφ.frontier_eq]; exact frontier_subset_closure)
      have hrem_aesm : AEStronglyMeasurable (fun z ↦ ψ z ^ k - P.eval z) μ := by
        rw [show μ = (arcLengthMeasure γ a b).restrict (γ '' Icc a b) from
          (arcLengthMeasure_restrict_image hγ).symm]
        exact hrem_cont.aestronglyMeasurable hγ.isCompact_image.isClosed.measurableSet
      have hm := hrem_aesm.mul hLp.aestronglyMeasurable
      refine memLp_top_of_bound hm (ε * M) ?_
      filter_upwards [ae_mem_image_arcLengthMeasure hγ.isRectifiablePath,
        ae_le_essSup (f := fun z ↦ ‖f z‖ₑ) (μ := μ)] with z hz hz_sup
      rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top hLp.aestronglyMeasurable]
        at hz_sup
      have hzm_cl : z ∈ closure Ω := frontier_subset_closure (hφ.frontier_eq.symm ▸ hz)
      rw [norm_mul]
      exact mul_le_mul (hP z hzm_cl).le
        (by simpa [M] using ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne hz_sup)
        (norm_nonneg _) hε.le
    have hrem_norm_le : (eLpNorm (fun z ↦ (ψ z ^ k - P.eval z) * f z) ⊤ μ).toReal ≤ ε * M := by
      have h_el : eLpNorm (fun z ↦ (ψ z ^ k - P.eval z) * f z) ⊤ μ ≤ ENNReal.ofReal (ε * M) := by
        rw [eLpNorm_exponent_top hrem_mem.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [ae_mem_image_arcLengthMeasure hγ.isRectifiablePath,
          ae_le_essSup (f := fun z ↦ ‖f z‖ₑ) (μ := μ)] with z hz hz_sup
        rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top hLp.aestronglyMeasurable]
          at hz_sup
        have hzm_cl : z ∈ closure Ω := frontier_subset_closure (hφ.frontier_eq.symm ▸ hz)
        rw [norm_mul]
        exact mul_le_mul (hP z hzm_cl).le
          (by simpa [M] using ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne hz_sup)
          (norm_nonneg _) hε.le
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_el).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hε.le hM_nn))
    have hbound := norm_contourIntegral_le_essSup hγ.isRectifiablePath hrem_mem.eLpNorm_lt_top.ne
    calc ‖contourIntegral γ a b (fun z ↦ (ψ z ^ k - P.eval z) * f z)‖
        ≤ (eLpNorm (fun z ↦ (ψ z ^ k - P.eval z) * f z) ⊤ μ).toReal * L := hbound
      _ ≤ (ε * M) * L := mul_le_mul_of_nonneg_right hrem_norm_le hL_nn
      _ ≤ (ε * (M + 1)) * (L + 1) := by gcongr <;> linarith
      _ = δ := by dsimp [ε]; field_simp [(by positivity : (M + 1) * (L + 1) ≠ 0)]
  have hpull := (contourIntegrable_iff_and_contourIntegral_eq_conformalBoundary hφ
    (fun z ↦ ψ z ^ k * f z)).2
  rw [h_contour_zero] at hpull
  have hint_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) *
          (ψ (φ (unitCircleCurve θ)) ^ k * f (φ (unitCircleCurve θ))) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        unitCircleCurve (((k + 1 : ℕ) : ℝ) * θ) *
          (unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hψ_θ : ψ (φ (unitCircleCurve θ)) = unitCircleCurve θ :=
      hψ_comp (unitCircleCurve θ) (by rw [mem_closedBall_zero_iff, norm_unitCircleCurve])
    rw [hψ_θ]
    have hpow_θ : unitCircleCurve θ * unitCircleCurve θ ^ k =
        unitCircleCurve (((k + 1 : ℕ) : ℝ) * θ) := by
      rw [← pow_succ', unitCircleCurve_pow]
    calc (Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) *
          (unitCircleCurve θ ^ k * f (φ (unitCircleCurve θ)))
        = Complex.I * ((unitCircleCurve θ * unitCircleCurve θ ^ k) *
            (unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ)))) := by ring
      _ = Complex.I * (unitCircleCurve (((k + 1 : ℕ) : ℝ) * θ) *
            (unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ)))) := by rw [hpow_θ]
  simp_rw [smul_eq_mul] at hpull
  rw [hint_eq] at hpull
  exact (mul_eq_zero.mp hpull.symm).resolve_left Complex.I_ne_zero

private lemma tendsto_radial_of_tendsto_diskStolzAngle {H : ℂ → ℂ} {θ : ℝ} {L : ℂ}
    (h : Tendsto H
      (𝓝[diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ)] (unitCircleCurve θ))
      (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ H (scaledCircleCurve r θ)) (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 L) := by
  have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ) * unitCircleCurve θ)
      (nhdsWithin (1 : ℝ) (Iio 1))
      (𝓝[diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ)] (unitCircleCurve θ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul
          tendsto_const_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      refine radialSegment_subset_diskStolzAngle_of_pos (by positivity) (norm_unitCircleCurve θ) ?_
      exact ⟨r, ⟨by norm_num [hr.1], hr.2⟩, rfl⟩
  have heq : (fun r : ℝ ↦ H (scaledCircleCurve r θ)) =
      fun r : ℝ ↦ H ((r : ℂ) * unitCircleCurve θ) := by
    ext r; rw [scaledCircleCurve_apply, unitCircleCurve_apply]
  rw [heq]
  exact h.comp hrad

private lemma pullback_eq_poissonIntegral_of_vanishing_moments
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ f : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hnt : HasBoundaryTrace Ω γ a b f)
    (hLp : MemLp f ⊤ (arcLengthMeasure γ a b))
    (hmom : ∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0) :
    let F : ℂ → ℂ := fun w ↦ deriv φ w * f (φ w)
    DifferentiableOn ℂ F unitDisc ∧
    (∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) ∧
    ∀ᵐ θ ∂volume,
      unitDiscRadialLimit F θ =
        unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ)) := by
  intro F
  let h : ℝ → ℂ := fun θ ↦ unitDiscRadialLimit (deriv φ) θ * f (φ (unitCircleCurve θ))
  let H : ℂ → ℂ := fun w ↦
    ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • h θ
  have hh_int : IntervalIntegrable h volume 0 (2 * Real.pi) :=
    integrable_circle_weighted_boundary hφ hLp
  have hh_mom := trigonometric_moments_eq_zero_of_vanishing_moments hφ hLp hmom
  obtain ⟨hH_eq, hH_diff⟩ := poissonIntegral_eq_cauchy_and_differentiableOn hh_int hh_mom
  have hH_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖H (scaledCircleCurve r t)‖ ≤ C :=
    ⟨_, poissonIntegral_hardyOne_bound hh_int H (fun _ _ ↦ rfl) hH_diff⟩
  have hF_diff : DifferentiableOn ℂ F unitDisc := by
    have hmaps : MapsTo φ unitDisc Ω := fun z hz ↦ hφ.image_eq ▸ ⟨z, hz, rfl⟩
    exact (hφ.differentiableOn.deriv isOpen_unitDisc).mul (hf_diff.comp hφ.differentiableOn hmaps)
  have hφ'_diff : DifferentiableOn ℂ (deriv φ) unitDisc :=
    hφ.differentiableOn.deriv isOpen_unitDisc
  have hφ'_bd : ∃ C' : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C' :=
    ⟨2 * pathLength γ a b, fun _ hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
  have h1 := ae_restrict_of_ae (s := Icc (0 : ℝ) (2 * Real.pi))
    (ae_unitDiscRadialLimit_deriv_ne_zero hφ)
  have h2 := ae_hasAngularLimitAt_unitDiscRadialLimit_of_hardyOne hφ'_diff hφ'_bd
  have h3 : ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))),
      HasNontangentialLimitAt Ω f (φ (unitCircleCurve θ)) (f (φ (unitCircleCurve θ))) :=
    (ae_arcLengthMeasure_iff_ae_circle hφ
      (fun ζ ↦ HasNontangentialLimitAt Ω f ζ (f ζ))).mp ((hasBoundaryTrace_iff Ω γ a b f).mp hnt)
  have h4 := ae_tendsto_poissonIntegral_diskStolzAngle hh_int
  let E : Set ℝ := {θ ∈ Icc (0 : ℝ) (2 * Real.pi) |
    unitDiscRadialLimit (deriv φ) θ ≠ 0 ∧
    (∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto (deriv φ)
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ)] (unitCircleCurve θ))
        (𝓝 (unitDiscRadialLimit (deriv φ) θ))) ∧
    HasNontangentialLimitAt Ω f (φ (unitCircleCurve θ)) (f (φ (unitCircleCurve θ))) ∧
    (∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto H
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ)] (unitCircleCurve θ))
        (𝓝 (h θ)))}
  have hE_full : ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))), θ ∈ E := by
    have hmem : ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))), θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem, h1, h2, h3, h4] with θ hm hne hφ'_ang hf_nt hH_ang
    refine ⟨hm, hne, hφ'_ang, hf_nt, fun α hα ρ hρ ↦ ?_⟩
    have hH_smul : (fun w ↦ (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi),
        poissonKernel w s • h s) = H := by
      ext w; simp [H, Complex.real_smul]
    rw [← hH_smul]
    exact hH_ang α hα ρ hρ
  have hE_diff_null : volume (Icc (0 : ℝ) (2 * Real.pi) \ E) = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hE_full
    refine measure_mono_null (fun θ hθ ↦ ?_) hE_full
    simpa only [mem_ofPred_eq, not_imp] using ⟨hθ.1, hθ.2⟩
  have hE_pos : 0 < volume (E ∩ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hcov : Icc (0 : ℝ) (2 * Real.pi) ⊆
        (E ∩ Icc (0 : ℝ) (2 * Real.pi)) ∪ (Icc (0 : ℝ) (2 * Real.pi) \ E) := fun θ hθ ↦ by
      by_cases hE : θ ∈ E
      · exact Or.inl ⟨hE, hθ⟩
      · exact Or.inr ⟨hθ, hE⟩
    have hIcc_pos : 0 < volume (Icc (0 : ℝ) (2 * Real.pi)) := by
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]
      exact Real.two_pi_pos
    have hle := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    rw [hE_diff_null, add_zero] at hle
    exact hIcc_pos.trans_le hle
  have hFH_lim : ∀ θ ∈ E, ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto (fun w ↦ F w - H w)
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ)] (unitCircleCurve θ)) (𝓝 0) := by
    intro θ hθ α hα ρ hρ
    rcases hθ with ⟨_, hne, hφ'_ang, hf_nt, hH_ang⟩
    have hf_ang := tendsto_diskStolzAngle_comp_of_hasNontangentialLimitAt
      hφ hne hφ'_ang hf_nt α hα ρ hρ
    have hF_ang : Tendsto F
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ)] (unitCircleCurve θ)) (𝓝 (h θ)) :=
      (hφ'_ang α hα ρ hρ).mul hf_ang
    simpa only [sub_self] using hF_ang.sub (hH_ang α hα ρ hρ)
  have hFH_eq := eqOn_zero_unitDisc_of_ae_angularLimit_zero (hF_diff.sub hH_diff) hE_pos hFH_lim
  have hF_eq_H : EqOn F H unitDisc := fun w hw ↦ sub_eq_zero.mp (hFH_eq w hw)
  have hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hH_bd
    refine ⟨C, fun r hr ↦ ?_⟩
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (scaledCircleCurve r θ)‖ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hF_eq_H (scaledCircleCurve_mem_unitDisc hr.1.le hr.2 θ)]
    rw [hcongr]
    exact hC r hr
  have hae_lim_Icc : ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))),
      unitDiscRadialLimit F θ = h θ := by
    filter_upwards [hE_full] with θ hθ
    have hH_rad := tendsto_radial_of_tendsto_diskStolzAngle
      (hθ.2.2.2.2 (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ (1 / 2) (by norm_num))
    have hF_rad : Tendsto (fun r : ℝ ↦ F (scaledCircleCurve r θ))
        (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (h θ)) := by
      refine hH_rad.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (hF_eq_H (scaledCircleCurve_mem_unitDisc hr.1.le hr.2 θ)).symm
    exact unitDiscRadialLimit_eq_of_tendsto hF_rad
  have hae_lim_vol : ∀ᵐ θ ∂volume, unitDiscRadialLimit F θ = h θ := by
    refine ae_periodic_restrict_Icc_to_volume_vm (fun θ ↦ ?_) hae_lim_Icc
    have huc : unitCircleCurve (θ + 2 * Real.pi) = unitCircleCurve θ :=
      unitCircleCurve_add_two_pi_vm θ
    have h1 := periodic_unitDiscRadialLimit_vm F θ
    have h2 : h (θ + 2 * Real.pi) = h θ := by
      dsimp only [h]
      rw [periodic_unitDiscRadialLimit_vm (deriv φ) θ, huc]
    rw [h1, h2]
  exact ⟨hF_diff, hF_bd, hae_lim_vol⟩

private lemma intervalIntegrable_log_norm_comp_moebius {φ : ℂ → ℂ}
    (hφ'_outer : IsOuterFunction (deriv φ)) {w : ℂ} (hw : w ∈ unitDisc) :
    IntervalIntegrable
      (fun t ↦ Real.log ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖)
      volume 0 (2 * Real.pi) := by
  have hlog : IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖)
      volume 0 (2 * Real.pi) :=
    ((isOuterFunction_iff (deriv φ)).mp hφ'_outer).2.2.2.2.1
  let h : ℝ → ℝ := fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖
  let g : ℝ → ℝ := fun θ ↦ poissonKernel w θ * h θ
  have hpk_cont : Continuous (poissonKernel w) := by
    have heq : poissonKernel w =
        fun θ : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 :=
      funext fun θ ↦ poissonKernel_def w θ
    rw [heq]
    exact continuous_const.div (((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((θ : ℂ) * Complex.I) - w).norm).pow 2) fun θ ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h0 ↦ by
        have hn := congrArg norm h0
        rw [Complex.norm_exp_ofReal_mul_I] at hn
        linarith [mem_unitDisc_iff.mp hw]))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g, h]
    have hpk_per : poissonKernel w (θ + 2 * Real.pi) = poissonKernel w θ := by
      simp only [poissonKernel_def, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hpk_per, periodic_unitDiscRadialLimit_vm]
  have hg_int0 : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    simpa only [g, h, mul_comm] using hlog.continuousOn_mul hpk_cont.continuousOn
  have hg_int_shift := hg_per.intervalIntegrable Real.two_pi_pos.ne'
    (show IntervalIntegrable g volume 0 (0 + 2 * Real.pi) by rwa [zero_add])
    (moebiusBoundaryAngle w 0) (moebiusBoundaryAngle w 0 + 2 * Real.pi)
  have hle_shift : moebiusBoundaryAngle w 0 ≤ moebiusBoundaryAngle w 0 + 2 * Real.pi := by
    linarith [Real.two_pi_pos]
  have hg_on : IntegrableOn g
      (Ioc (moebiusBoundaryAngle w 0) (moebiusBoundaryAngle w 0 + 2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_shift).mp hg_int_shift
  let σ : ℝ → ℝ := moebiusBoundaryAngle w
  have hσ_sm : StrictMono σ := strictMono_moebiusBoundaryAngle hw
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    exact fun t ↦ (hasDerivAt_moebiusBoundaryAngle hw t).continuousAt
  have hσ_img : σ '' Ioc (0 : ℝ) (2 * Real.pi) = Ioc (σ 0) (σ 0 + 2 * Real.pi) := by
    have h2pi : σ (2 * Real.pi) = σ 0 + 2 * Real.pi := by
      simpa using moebiusBoundaryAngle_add_two_pi w 0
    ext θ
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hσ_sm ht.1, h2pi ▸ hσ_sm.monotone ht.2⟩
    · intro hθ
      have hmem : θ ∈ Icc (σ 0) (σ (2 * Real.pi)) := ⟨hθ.1.le, h2pi.symm ▸ hθ.2⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le hσ_cont.continuousOn hmem
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      rintro rfl
      exact hθ.1.false
  rw [← hσ_img] at hg_on
  have h_pull := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f := σ) (f' := poissonKernel (-w)) measurableSet_Ioc
    (fun t _ ↦ (hasDerivAt_moebiusBoundaryAngle hw t).hasDerivWithinAt)
    (hσ_sm.monotone.monotoneOn _) g).mp hg_on
  have h_eq : (fun t ↦ poissonKernel (-w) t • g (σ t)) =
      fun t ↦ h (moebiusBoundaryAngle w t) := by
    ext t
    dsimp only [g, σ]
    rw [smul_eq_mul, ← mul_assoc, mul_comm (poissonKernel (-w) t),
      poissonKernel_moebiusBoundaryAngle_mul hw t, one_mul]
  rw [h_eq] at h_pull
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr h_pull

/-- **Golubev–Privalov–Smirnov Vanishing-Moments Criterion** (Golubev 1916; Privalov 1919; Smirnov
1932; Duren 1970, Theorem 10.4): on a Smirnov domain $(\Omega, \gamma, a, b)$, every holomorphic
function $f$ on $\Omega$ with arc-length a.e. nontangential boundary trace in $L^\infty(\Gamma, ds)$
and vanishing polynomial contour moments belongs to $H^\infty(\Omega)$ and satisfies
$\|f(w)\| \le \|f\|_{L^\infty(\Gamma, ds)}$ for every $w \in \Omega$. -/
theorem memHInfty_of_vanishing_moments {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsSmirnovDomain Ω γ a b) (hf_diff : DifferentiableOn ℂ f Ω)
    (hnt : HasBoundaryTrace Ω γ a b f) (hLp : MemLp f ⊤ (arcLengthMeasure γ a b))
    (hmom : ∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0) :
    MemHInfty Ω f ∧
      ∀ w ∈ Ω, ‖f w‖ ≤ (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal := by
  obtain ⟨φ, hφ, hφ'_outer⟩ := hΩ.exists_conformal_outer_deriv
  obtain ⟨hF_diff, hF_bd, hae_F⟩ :=
    pullback_eq_poissonIntegral_of_vanishing_moments hφ hf_diff hnt hLp hmom
  let F : ℂ → ℂ := fun w ↦ deriv φ w * f (φ w)
  set μ := arcLengthMeasure γ a b
  set M : ℝ := (eLpNorm f ⊤ μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hae_f_Icc : ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))),
      ‖f (φ (unitCircleCurve θ))‖ ≤ M := by
    have hLp_circ : MemLp (fun θ ↦ f (φ (unitCircleCurve θ))) ⊤
        (volume.restrict (Icc 0 (2 * Real.pi))) :=
      (memLp_top_arcLengthMeasure_iff_circle hφ f).mp hLp
    have h_en_eq : eLpNorm (fun θ ↦ f (φ (unitCircleCurve θ))) ⊤
        (volume.restrict (Icc 0 (2 * Real.pi))) = eLpNorm f ⊤ μ :=
      (eLpNorm_top_arcLengthMeasure_eq_circle hφ f).symm
    filter_upwards [ae_le_essSup (f := fun θ ↦ ‖f (φ (unitCircleCurve θ))‖ₑ)
      (μ := volume.restrict (Icc 0 (2 * Real.pi)))] with θ hθ
    rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top hLp_circ.aestronglyMeasurable,
      h_en_eq] at hθ
    simpa [M] using ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne hθ
  have hae_f_vol : ∀ᵐ θ ∂volume, ‖f (φ (unitCircleCurve θ))‖ ≤ M := by
    refine ae_periodic_restrict_Icc_to_volume_vm (fun θ ↦ ?_) hae_f_Icc
    rw [unitCircleCurve_add_two_pi_vm]
  have hae_F_le : ∀ᵐ θ ∂volume,
      ‖unitDiscRadialLimit F θ‖ ≤ M * ‖unitDiscRadialLimit (deriv φ) θ‖ := by
    filter_upwards [hae_F, hae_f_vol] with θ hF_eq hf_le
    rw [hF_eq, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hf_le (norm_nonneg _)
  have hbound : ∀ z ∈ Ω, ‖f z‖ ≤ M := fun z hz ↦ by
    rw [← hφ.image_eq] at hz
    rcases hz with ⟨w, hw, rfl⟩
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hae_zero : ∀ᵐ θ ∂volume, unitDiscRadialLimit F θ = 0 := by
        filter_upwards [hae_F_le] with θ hθ
        rw [← hM0, zero_mul] at hθ
        exact norm_eq_zero.mp (le_antisymm hθ (norm_nonneg _))
      have hFw0 : F w = 0 := by
        have hFw_eq : F w = ((2 * Real.pi)⁻¹ : ℂ) •
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              poissonKernel w θ • unitDiscRadialLimit F θ :=
          eq_poissonIntegral_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd hw
        have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel w θ • unitDiscRadialLimit F θ = 0 := by
          rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
            (E := ℂ)]
          refine intervalIntegral.integral_congr_ae (hae_zero.mono fun θ hθ _ ↦ ?_)
          simp [hθ]
        rw [hFw_eq, hcongr, smul_zero]
      have hfw0 : f (φ w) = 0 := (mul_eq_zero.mp hFw0).resolve_left (hφ.deriv_ne_zero hw)
      rw [hfw0, norm_zero, ← hM0]
    · by_cases hfw0 : f (φ w) = 0
      · rw [hfw0, norm_zero]; exact hM_pos.le
      · let g : ℂ → ℂ := fun z ↦ F (unitDiscMoebiusPos w z)
        have hg_diff : DifferentiableOn ℂ g unitDisc :=
          hF_diff.comp (differentiableOn_unitDiscMoebiusPos hw)
            (mapsTo_unitDisc_unitDiscMoebiusPos hw)
        have hg_bd := (moebius_pullback_hardyOne_bound hF_diff hF_bd hw).2
        have hg0 : g 0 ≠ 0 := by
          dsimp only [g]
          rw [unitDiscMoebiusPos_zero_right]
          exact mul_ne_zero (hφ.deriv_ne_zero hw) hfw0
        obtain ⟨hlog_g_int, hlog_g0_le⟩ := jensen_log_norm_le_circle_integral hg_diff hg_bd hg0
        have hlog_φ'_int := intervalIntegrable_log_norm_comp_moebius hφ'_outer hw
        have hae_g_lim := ae_unitDiscRadialLimit_comp_unitDiscMoebiusPos hF_diff hF_bd hw
        have hae_g_nz := ae_unitDiscRadialLimit_ne_zero_of_hardyOne hg_diff hg_bd
          ⟨0, zero_mem_unitDisc, hg0⟩
        have hae_φ'_nz := ae_comp_moebiusBoundaryAngle hw
          (ae_unitDiscRadialLimit_deriv_ne_zero hφ)
        have hae_F_moeb := ae_comp_moebiusBoundaryAngle hw hae_F_le
        have hae_log_le : ∀ᵐ t ∂volume,
            Real.log ‖unitDiscRadialLimit g t‖ ≤
              Real.log M +
                Real.log ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ := by
          filter_upwards [hae_g_lim, hae_g_nz, hae_φ'_nz, hae_F_moeb] with
            t hgt hgnz hφ'nz hFle
          have hg_pos : 0 < ‖unitDiscRadialLimit g t‖ := norm_pos_iff.mpr hgnz
          have hφ'_pos : 0 < ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ :=
            norm_pos_iff.mpr hφ'nz
          rw [← Real.log_mul hM_pos.ne' hφ'_pos.ne']
          refine Real.log_le_log hg_pos ?_
          rw [hgt]
          exact hFle
        have h_int_le :
            (2 * Real.pi)⁻¹ *
                ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖unitDiscRadialLimit g t‖ ≤
              Real.log M + Real.log ‖deriv φ w‖ := by
          have hmono := intervalIntegral.integral_mono_ae Real.two_pi_pos.le hlog_g_int
            (intervalIntegrable_const.add hlog_φ'_int) hae_log_le
          rw [intervalIntegral.integral_add intervalIntegrable_const hlog_φ'_int,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
          have hper_φ' : Function.Periodic
              (fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖) (2 * Real.pi) := fun θ ↦ by
            dsimp only; rw [periodic_unitDiscRadialLimit_vm]
          have hpois := integral_poissonKernel_smul_eq_moebiusBoundaryAngle hw hper_φ'
          simp_rw [smul_eq_mul] at hpois
          have h_eq_outer : (2 * Real.pi)⁻¹ *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                Real.log ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ =
              Real.log ‖deriv φ w‖ := by
            rw [← hpois, ← hφ'_outer.log_norm_eq hw]
          have hscaled := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, h_eq_outer]
            at hscaled
          exact hscaled
        have hlog_Fw : Real.log ‖F w‖ ≤ Real.log (M * ‖deriv φ w‖) := by
          have hderiv_pos : 0 < ‖deriv φ w‖ := norm_pos_iff.mpr (hφ.deriv_ne_zero hw)
          rw [Real.log_mul hM_pos.ne' hderiv_pos.ne']
          have hg0_eq : g 0 = F w := by dsimp [g]; rw [unitDiscMoebiusPos_zero_right]
          exact (hg0_eq ▸ hlog_g0_le).trans h_int_le
        have hFw_le : ‖deriv φ w‖ * ‖f (φ w)‖ ≤ M * ‖deriv φ w‖ := by
          have hF_pos : 0 < ‖F w‖ := norm_pos_iff.mpr (mul_ne_zero (hφ.deriv_ne_zero hw) hfw0)
          have hderiv_pos : 0 < ‖deriv φ w‖ := norm_pos_iff.mpr (hφ.deriv_ne_zero hw)
          have h_exp := Real.exp_le_exp.mpr hlog_Fw
          rw [Real.exp_log hF_pos, Real.exp_log (mul_pos hM_pos hderiv_pos)] at h_exp
          simpa only [F, norm_mul] using h_exp
        have hderiv_pos : 0 < ‖deriv φ w‖ := norm_pos_iff.mpr (hφ.deriv_ne_zero hw)
        exact le_of_mul_le_mul_right (by linarith) hderiv_pos
  exact ⟨memHInfty_of_norm_le M hf_diff hbound, hbound⟩

end PaperLib.SmirnovDomains

end
