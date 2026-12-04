module

public import PaperLib.Dynamics.RationalParameterTeichmuller.BeltramiHomeo

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Stoilow Conjugation and Holomorphy of Small-Distortion Beltrami Homeomorphisms

standard Lean axioms Stoilow conjugation theorems for `Dynamics.beltramiHomeo` proved via exact
Jacobian
cancellation, uniform $L^4$ bounds on $\partial e_k$, $(4, 4, 2)$ Hölder bounds, and Weyl's
lemma (`TauCeti.Analysis.Complex.Wirtinger.Weyl`).

## Main declarations

- `Dynamics.det_fderiv_eq_normSq_wirtinger_sub`: $\det_{\mathbb{R}} Df = |\partial f|^2 -
  |\bar\partial f|^2$.
- `Dynamics.det_mul_conjWirtingerDeriv_conj`: exact Jacobian-cancellation identity for
  $(\det_{\mathbb{R}} D e(z)) \cdot \bar\partial(e \circ f \circ e^{-1})(e(z))$.
- `Dynamics.differentiableOn_beltramiHomeo_of_ae_zero`: `beltramiHomeo` is holomorphic on any open
  set where $\mu = 0$ a.e.
- `Dynamics.differentiableOn_conj_beltramiHomeo`: for any orientation-preserving $C^1$ local
  diffeomorphism $f$ on an open set $U$ pulling $\mu$ back to $\mu$ a.e., $e \circ f \circ e^{-1}$
  is holomorphic on $e(U)$.
- `Dynamics.differentiableOn_conj_beltramiHomeo_of_differentiableOn_of_isolated_crit`: holomorphic
  variant with isolated critical points, using removable singularities.
-/

@[expose] public section

open MeasureTheory Complex Metric Set Filter Function Bornology Topology TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff Distributions

namespace Dynamics

local instance instFactOneLeFourStoilow : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section StoilowHelpers

/-- Real Jacobian determinant formula: $\det_{\mathbb{R}} Df(z) = |\partial f(z)|^2 -
|\bar\partial f(z)|^2$. -/
theorem det_fderiv_eq_normSq_wirtinger_sub (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).toLinearMap.det =
      Complex.normSq (wirtingerDeriv f z 1) - Complex.normSq (conjWirtingerDeriv f z 1) := by
  have h1 := fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) (x := z) 1
  have hI := fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) (x := z) I
  simp only [map_one, Complex.conj_I, smul_eq_mul] at h1 hI
  set a := wirtingerDeriv f z 1
  set b := conjWirtingerDeriv f z 1
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (fderiv ℝ f z).toLinearMap =
      !![(a + b).re, (I * a - I * b).re; (a + b).im, (I * a - I * b).im] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        h1, hI, sub_eq_add_neg]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two_of]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
  ring

/-- Exact Jacobian-cancellation identity for smooth Beltrami conjugation $g = e \circ f \circ
e^{-1}$: multiplying $\bar\partial g(e(z))$ by $\det_{\mathbb{R}} D e(z)$ cancels the
denominator $|a|^2(1 - |\mu|^2)$ identically. -/
theorem det_mul_conjWirtingerDeriv_conj {e : ℂ ≃ₜ ℂ} {f μ_e : ℂ → ℂ} {z : ℂ}
    (he : DifferentiableAt ℝ e z) (hef : DifferentiableAt ℝ e (f z))
    (hinv : DifferentiableAt ℝ e.symm (e z)) (hf : DifferentiableAt ℝ f z)
    (hbar_z : conjWirtingerDeriv e z 1 = μ_e z * wirtingerDeriv e z 1)
    (hbar_fz : conjWirtingerDeriv e (f z) 1 = μ_e (f z) * wirtingerDeriv e (f z) 1) :
    (((fderiv ℝ e z).toLinearMap.det : ℝ) : ℂ) *
        conjWirtingerDeriv (e ∘ f ∘ e.symm) (e z) 1 =
      wirtingerDeriv e z 1 * wirtingerDeriv e (f z) 1 *
        ((conjWirtingerDeriv f z 1 + μ_e (f z) * conj (wirtingerDeriv f z 1)) -
          μ_e z * (wirtingerDeriv f z 1 + μ_e (f z) * conj (conjWirtingerDeriv f z 1))) := by
  set a := wirtingerDeriv e z 1
  set a' := wirtingerDeriv e (f z) 1
  set p := wirtingerDeriv f z 1
  set q := conjWirtingerDeriv f z 1
  set c := wirtingerDeriv e.symm (e z) 1
  set d := conjWirtingerDeriv e.symm (e z) 1
  have hcomp_id : (fderiv ℝ e.symm (e z)).comp (fderiv ℝ e z) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := hinv.hasFDerivAt.comp z he.hasFDerivAt
    have heq : (e.symm ∘ e : ℂ → ℂ) = id := funext e.symm_apply_apply
    rw [heq] at h1
    exact h1.fderiv.symm.trans fderiv_id
  have hid1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hcomp_id
  have hidI := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) hcomp_id
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid1 hidI
  rw [fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv] at hid1 hidI
  have hinv_eq1 : (a + μ_e z * a) * c + conj (a + μ_e z * a) * d = 1 := by
    simpa [a, c, d, hbar_z, smul_eq_mul, map_one] using hid1
  have hinv_eqI : (I * a - I * (μ_e z * a)) * c + conj (I * a - I * (μ_e z * a)) * d = I := by
    have hsub : I • a + conj I • (μ_e z * a) = I * a - I * (μ_e z * a) := by
      simp [smul_eq_mul]; ring
    have hidI' : (I • a + conj I • (μ_e z * a)) • c +
        conj (I • a + conj I • (μ_e z * a)) • d = I := by
      simpa [a, c, d, hbar_z] using hidI
    rw [hsub] at hidI'
    simpa [smul_eq_mul] using hidI'
  have hlin_bar : μ_e z * a * c + conj a * d = 0 := by
    have h2 : 2 * (μ_e z * a * c + conj a * d) = 0 := by
      calc 2 * (μ_e z * a * c + conj a * d)
          = ((a + μ_e z * a) * c + conj (a + μ_e z * a) * d) +
              I * ((I * a - I * (μ_e z * a)) * c + conj (I * a - I * (μ_e z * a)) * d) := by
            simp only [map_add, map_sub, map_mul, Complex.conj_I]
            ring_nf; rw [Complex.I_sq]; ring
        _ = 1 + I * I := by rw [hinv_eq1, hinv_eqI]
        _ = 0 := by simp
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hlin_del : a * c + conj (μ_e z * a) * d = 1 := by
    have h2 : 2 * (a * c + conj (μ_e z * a) * d) = 2 := by
      calc 2 * (a * c + conj (μ_e z * a) * d)
          = ((a + μ_e z * a) * c + conj (a + μ_e z * a) * d) -
              I * ((I * a - I * (μ_e z * a)) * c + conj (I * a - I * (μ_e z * a)) * d) := by
            simp only [map_add, map_sub, map_mul, Complex.conj_I]
            ring_nf; rw [Complex.I_sq]; ring
        _ = 1 - I * I := by rw [hinv_eq1, hinv_eqI]
        _ = 2 := by simp; norm_num
    linear_combination h2 / 2
  have hg_fd : fderiv ℝ (e ∘ f ∘ e.symm) (e z) =
      (fderiv ℝ e (f z)).comp ((fderiv ℝ f z).comp (fderiv ℝ e.symm (e z))) := by
    have h1 : HasFDerivAt (f ∘ e.symm) ((fderiv ℝ f z).comp (fderiv ℝ e.symm (e z))) (e z) := by
      have hfz : HasFDerivAt f (fderiv ℝ f z) (e.symm (e z)) := by
        rw [e.symm_apply_apply]; exact hf.hasFDerivAt
      exact hfz.comp (e z) hinv.hasFDerivAt
    have h2 : HasFDerivAt e (fderiv ℝ e (f z)) ((f ∘ e.symm) (e z)) := by
      simp only [Function.comp_apply, e.symm_apply_apply]; exact hef.hasFDerivAt
    exact (h2.comp (e z) h1).fderiv
  have hbar_g : conjWirtingerDeriv (e ∘ f ∘ e.symm) (e z) 1 =
      a' * (p + μ_e (f z) * conj q) * d + a' * (q + μ_e (f z) * conj p) * conj c := by
    rw [conjWirtingerDeriv_apply, hg_fd]
    simp only [ContinuousLinearMap.comp_apply,
      fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
      a', p, q, c, d, hbar_fz, map_add, map_mul, map_neg, map_one, Complex.conj_conj,
      Complex.conj_I, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hdet : (((fderiv ℝ e z).toLinearMap.det : ℝ) : ℂ) =
      a * conj a * (1 - μ_e z * conj (μ_e z)) := by
    rw [det_fderiv_eq_normSq_wirtinger_sub e z, hbar_z, map_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.mul_conj]
    ring
  have hdet_d : a * conj a * (1 - μ_e z * conj (μ_e z)) * d = -(a * μ_e z) := by
    have hc_mul : a * c = 1 - conj (μ_e z) * conj a * d := by
      simp only [map_mul] at hlin_del; linear_combination hlin_del
    linear_combination a * hlin_bar + (-μ_e z * a) * hc_mul
  have hdet_cc : a * conj a * (1 - μ_e z * conj (μ_e z)) * conj c = a := by
    have h1 := congrArg (starRingEnd ℂ) hlin_del
    have h2 := congrArg (starRingEnd ℂ) hlin_bar
    simp only [map_add, map_mul, map_one, map_zero, Complex.conj_conj] at h1 h2
    have hcd : conj a * conj c = 1 - μ_e z * a * conj d := by linear_combination h1
    linear_combination a * hcd + (-a * μ_e z) * h2
  rw [hdet, hbar_g]
  calc a * conj a * (1 - μ_e z * conj (μ_e z)) *
        (a' * (p + μ_e (f z) * conj q) * d + a' * (q + μ_e (f z) * conj p) * conj c)
      = a' * (p + μ_e (f z) * conj q) * (a * conj a * (1 - μ_e z * conj (μ_e z)) * d) +
          a' * (q + μ_e (f z) * conj p) * (a * conj a * (1 - μ_e z * conj (μ_e z)) * conj c) := by
        ring
    _ = a' * (p + μ_e (f z) * conj q) * (-(a * μ_e z)) +
          a' * (q + μ_e (f z) * conj p) * a := by rw [hdet_d, hdet_cc]
    _ = a * a' * ((q + μ_e (f z) * conj p) - μ_e z * (p + μ_e (f z) * conj q)) := by ring

private lemma real_holderConjugate_two_two : Real.HolderConjugate (2 : ℝ) 2 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- Cauchy–Schwarz bound on a set `S`: $\int_S |f|^2 \le \|f\|_{L^4}^2 \cdot |S|^{1/2}$. -/
private lemma lintegral_enorm_sq_le_eLpNorm_four {f : ℂ → ℂ} {S : Set ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ z in S, ‖f z‖ₑ ^ (2 : ℝ) ∂volume ≤
      eLpNorm f 4 volume ^ (2 : ℝ) * (volume S) ^ (1 / 2 : ℝ) := by
  have hf2 : AEMeasurable (fun z ↦ ‖f z‖ₑ ^ (2 : ℝ)) (volume.restrict S) :=
    hf.restrict.eNorm.pow_const 2
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) real_holderConjugate_two_two
    hf2 aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ] at hcs
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4t : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hpow : ∀ z, (‖f z‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) = ‖f z‖ₑ ^ (4 : ℝ) := fun z ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [hpow] at hcs
  refine hcs.trans ?_
  gcongr
  have hle : ∫⁻ z in S, ‖f z‖ₑ ^ (4 : ℝ) ∂volume ≤ ∫⁻ z, ‖f z‖ₑ ^ (4 : ℝ) ∂volume :=
    setLIntegral_le_lintegral S _
  calc (∫⁻ z in S, ‖f z‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ z, ‖f z‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = ((∫⁻ z, ‖f z‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ = eLpNorm f 4 volume ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h4 h4t hf, ENNReal.toReal_ofNat]

/-- Uniform $L^4(S)$ bound on $\partial e_k$ for any sequence of smooth small-distortion Beltrami
homeomorphisms with uniformly bounded support radius `R'` and any set `S` of finite measure. -/
private lemma exists_beltramiSmooth_del_L4_bound {R' : ℝ}
    {μs : ℕ → ℂ → ℂ} (hsm : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (μs k))
    (hcs : ∀ k, HasCompactSupport (μs k)) (hb : ∀ k z, ‖μs k z‖ ≤ beltramiEps)
    (hsupp : ∀ k, support (μs k) ⊆ closedBall (0 : ℂ) R')
    (S : Set ℂ) (hSfin : volume S < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
      ∫⁻ z in S, ‖wirtingerDeriv (beltramiHomeo (hsm k).continuous.aestronglyMeasurable
        (.of_forall (hb k)) (hsupp k)) z 1‖ₑ ^ (4 : ℝ) ∂volume ≤ ENNReal.ofReal C := by
  set ek : ℕ → (ℂ ≃ₜ ℂ) := fun k ↦
    beltramiHomeo (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k)
  set hk_Lp : ℕ → Lp ℂ (4 : ℝ≥0∞) volume := fun k ↦
    beltramiSourceLp (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k)
  have hek_c2 : ∀ k, ContDiff ℝ 2 (ek k) := fun k ↦
    (contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth (hsm k) (hcs k) (hb k) (hsupp k)).1
  have hek_bar : ∀ k z, conjWirtingerDeriv (ek k) z 1 = μs k z * wirtingerDeriv (ek k) z 1 :=
    fun k ↦ (contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth (hsm k) (hcs k) (hb k) (hsupp k)).2.1
  have hTh_bd : ∀ k, ‖beurlingT4 (hk_Lp k)‖ ≤
      ‖beurlingT4‖ * (2 * beltramiEps * (volume (closedBall (0 : ℂ) R')).toReal ^ (1 / 4 : ℝ)) :=
    fun k ↦ by
      have h1 := beurlingT4.le_opNorm (hk_Lp k)
      have h2 := toReal_eLpNorm_beltramiSource_le
        (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k)
      have h3 : ‖hk_Lp k‖ =
          (eLpNorm (beltramiSource (hsm k).continuous.aestronglyMeasurable
            (.of_forall (hb k)) (hsupp k)) 4 volume).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae (beltramiSource_ae_eq_beltramiSourceLp _ _ _)]
      rw [← h3] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  set B4 : ℝ :=
    ‖beurlingT4‖ * (2 * beltramiEps * (volume (closedBall (0 : ℂ) R')).toReal ^ (1 / 4 : ℝ))
  have hB4_nn : 0 ≤ B4 := by have := beltramiEps_pos; positivity
  refine ⟨8 * (volume S).toReal + 8 * B4 ^ 4, by positivity, fun k ↦ ?_⟩
  have hdel_ae : (fun z ↦ wirtingerDeriv (ek k) z 1) =ᵐ[volume]
      fun z ↦ 1 + (beurlingT4 (hk_Lp k) : ℂ → ℂ) z := by
    have hP_c1 : ContDiff ℝ 1 (fun w ↦ ek k w - w) :=
      ((hek_c2 k).of_le (by norm_num)).sub contDiff_id
    have hP_inf :=
      (contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth (hsm k) (hcs k) (hb k) (hsupp k)).2.2.2
    have hbar_P : ∀ z, conjWirtingerDeriv (fun w ↦ ek k w - w) z 1 =
        conjWirtingerDeriv (ek k) z 1 := fun z ↦ by
      change conjWirtingerDeriv ((ek k : ℂ → ℂ) - id) z 1 = _
      rw [conjWirtingerDeriv_sub (((hek_c2 k).of_le (by norm_num)).differentiable one_ne_zero z)
        differentiableAt_id]
      simp
    have hbar_supp : HasCompactSupport (fun z ↦ conjWirtingerDeriv (fun w ↦ ek k w - w) z 1) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun z hz ↦
        hsupp k fun h0 ↦ hz (by dsimp only; rw [hbar_P z, hek_bar k z, h0, zero_mul])
    have hbar_cont : Continuous (fun z ↦ conjWirtingerDeriv (fun w ↦ ek k w - w) z 1) := by
      have hd := hP_c1.continuous_fderiv one_ne_zero
      simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
    have hbar_mem : MemLp (fun z ↦ conjWirtingerDeriv (fun w ↦ ek k w - w) z 1) 4 volume :=
      hbar_cont.memLp_of_hasCompactSupport hbar_supp
    have hT := (eq_cauchyTransform_of_contDiff_tendsto_zero hP_c1 hbar_supp hbar_mem hP_inf).2
    have hbar_toLp : hbar_mem.toLp _ = hk_Lp k := by
      refine beltramiInvL4_unique (μs k) (hsm k).continuous.aestronglyMeasurable
        (.of_forall (hb k)) ?_
      apply Lp.ext
      filter_upwards [
        Lp.coeFn_sub (hbar_mem.toLp _)
          (beltramiOpL4 (μs k) (hsm k).continuous.aestronglyMeasurable
            beltramiEps_pos.le (.of_forall (hb k)) (hbar_mem.toLp _)),
        hbar_mem.coeFn_toLp,
        coeFn_mulLp4CLM (μs k) (hsm k).continuous.aestronglyMeasurable
          beltramiEps_pos.le (.of_forall (hb k)) (beurlingT4 (hbar_mem.toLp _)),
        hT,
        (memLp4_of_support_subset_closedBall (hsm k).continuous.aestronglyMeasurable
          (.of_forall (hb k)) (hsupp k)).coeFn_toLp] with z a1 a2 a3 a4 a5
      simp only [Pi.sub_apply, beltramiOpL4_apply] at a1 ⊢
      have hdel_P : wirtingerDeriv (fun w ↦ ek k w - w) z 1 = wirtingerDeriv (ek k) z 1 - 1 := by
        change wirtingerDeriv ((ek k : ℂ → ℂ) - id) z 1 = _
        rw [wirtingerDeriv_sub (((hek_c2 k).of_le (by norm_num)).differentiable one_ne_zero z)
          differentiableAt_id]
        simp
      rw [a1, a2, a3, ← a4, hbar_P z, hdel_P, hek_bar k z, a5]; ring
    rw [hbar_toLp] at hT
    filter_upwards [hT] with z hz
    have hdel_P : wirtingerDeriv (fun w ↦ ek k w - w) z 1 = wirtingerDeriv (ek k) z 1 - 1 := by
      change wirtingerDeriv ((ek k : ℂ → ℂ) - id) z 1 = _
      rw [wirtingerDeriv_sub (((hek_c2 k).of_le (by norm_num)).differentiable one_ne_zero z)
        differentiableAt_id]
      simp
    rw [hdel_P] at hz
    linear_combination hz
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4t : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hTh_int : ∫⁻ z, ‖(beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ₑ ^ (4 : ℝ) ∂volume ≤
      ENNReal.ofReal (B4 ^ 4) := by
    have hle : eLpNorm (beurlingT4 (hk_Lp k) : ℂ → ℂ) 4 volume ≤ ENNReal.ofReal B4 := by
      have h1 : ‖beurlingT4 (hk_Lp k)‖ ≤ B4 := hTh_bd k
      rw [Lp.norm_def] at h1
      rw [← ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal h1
    have hrp := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 4)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h4 h4t (Lp.memLp _).aestronglyMeasurable,
      ← ENNReal.rpow_mul, ENNReal.toReal_ofNat] at hrp
    have h14 : (1 / (4 : ℝ)) * 4 = 1 := by norm_num
    have h4eq : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h14, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hB4_nn (by positivity)] at hrp
    rw [h4eq, Real.rpow_natCast] at hrp
    exact hrp
  have hpt_le : ∀ᵐ z ∂volume.restrict S,
      ‖wirtingerDeriv (ek k) z 1‖ₑ ^ (4 : ℝ) ≤
        8 + 8 * ‖(beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ₑ ^ (4 : ℝ) := by
    filter_upwards [ae_restrict_of_ae hdel_ae] with z hz
    rw [hz, ← ofReal_norm, ← ofReal_norm]
    have hreal : ‖(1 : ℂ) + (beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ ^ (4 : ℝ) ≤
        8 + 8 * ‖(beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ ^ (4 : ℝ) := by
      set t := ‖(beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖
      have ht : 0 ≤ t := norm_nonneg _
      have htri : ‖(1 : ℂ) + (beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ ≤ 1 + t := by
        simpa using norm_add_le (1 : ℂ) ((beurlingT4 (hk_Lp k) : ℂ → ℂ) z)
      have hpow : ‖(1 : ℂ) + (beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ ^ (4 : ℝ) ≤ (1 + t) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)
      have h4eq : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      simp only [h4eq, Real.rpow_natCast] at hpow ⊢
      have halg : (1 + t) ^ 4 ≤ 8 + 8 * t ^ 4 := by
        nlinarith [sq_nonneg (t - 1), sq_nonneg (t ^ 2 - 1), sq_nonneg (t ^ 2 + 2 * t - 1)]
      linarith
    calc ENNReal.ofReal ‖(1 : ℂ) + (beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ ^ (4 : ℝ)
        = ENNReal.ofReal (‖(1 : ℂ) + (beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ ^ (4 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)
      _ ≤ ENNReal.ofReal (8 + 8 * ‖(beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ ^ (4 : ℝ)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = 8 + 8 * ENNReal.ofReal ‖(beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ ^ (4 : ℝ) := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity),
            ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
          norm_num
  calc ∫⁻ z in S, ‖wirtingerDeriv (ek k) z 1‖ₑ ^ (4 : ℝ) ∂volume
      ≤ ∫⁻ z in S, (8 + 8 * ‖(beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ₑ ^ (4 : ℝ)) ∂volume :=
        lintegral_mono_ae hpt_le
    _ = 8 * volume S +
          8 * ∫⁻ z in S, ‖(beurlingT4 (hk_Lp k) : ℂ → ℂ) z‖ₑ ^ (4 : ℝ) ∂volume := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 8 * volume S + 8 * ENNReal.ofReal (B4 ^ 4) := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans hTh_int
    _ = ENNReal.ofReal (8 * (volume S).toReal + 8 * B4 ^ 4) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal hSfin.ne]
        norm_num

/-- Weak-derivative LHS convergence: if `gk k → g` uniformly on `K = tsupport φ` and each `gk k`
(for large `k`) and `g` is continuous on `K`, then the test-function pairing integrals converge. -/
private lemma tendsto_weak_wirtinger_lhs {Ω : Opens ℂ} (φ : 𝓓(Ω, ℝ))
    {gk : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (tsupport (φ : ℂ → ℝ)))
    (hgk_cont : ∀ᶠ k in atTop, ContinuousOn (gk k) (tsupport (φ : ℂ → ℝ)))
    (hgk_unif : TendstoUniformlyOn gk g atTop (tsupport (φ : ℂ → ℝ))) :
    Tendsto (fun k ↦
      (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • gk k w ∂volume) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • gk k w ∂volume)) atTop
      (𝓝 ((∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • g w ∂volume) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • g w ∂volume))) := by
  set K : Set ℂ := tsupport (φ : ℂ → ℝ)
  have hK_comp : IsCompact K := φ.hasCompactSupport
  have hlim_dir : ∀ v : ℂ, Tendsto
      (fun k ↦ ∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • gk k w ∂volume) atTop
      (𝓝 (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • g w ∂volume)) := fun v ↦ by
    have hd_cont : Continuous (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v) := by
      have h1 := ((φ.contDiff.fderiv_right (m := 1) (by simp)).clm_apply
        (contDiff_const (c := v))).continuous
      exact h1.congr fun w ↦ ((φ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv).symm
    have hzero_out : ∀ w ∉ K, lineDeriv ℝ (φ : ℂ → ℝ) w v = 0 := fun w hw ↦ by
      have h0 : (φ : ℂ → ℝ) =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ (φ : ℂ → ℝ) w = 0 := by
        rw [h0.fderiv_eq]; exact fderiv_const_apply 0
      rw [(φ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv, hfd]; simp
    obtain ⟨Cφ, hCφ⟩ := hK_comp.exists_bound_of_continuousOn hd_cont.continuousOn
    set Mφ := max Cφ 0
    have hMφ : 0 ≤ Mφ := le_max_right _ _
    have hbound_dir : ∀ w ∈ K, ‖lineDeriv ℝ (φ : ℂ → ℝ) w v‖ ≤ Mφ := fun w hw ↦
      (hCφ w hw).trans (le_max_left _ _)
    rw [Metric.tendsto_nhds]
    intro ε hε
    set V := (volume K).toReal + 1
    have hV : 0 < V := by positivity
    have hδ : 0 < ε / ((Mφ + 1) * V) := by positivity
    filter_upwards [hgk_cont, (Metric.tendstoUniformlyOn_iff.mp hgk_unif)
      (ε / ((Mφ + 1) * V)) hδ] with k hck hk
    have heq_k : ∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • gk k w ∂volume =
        ∫ w in K, lineDeriv ℝ (φ : ℂ → ℝ) w v • gk k w ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        rw [hzero_out w hw, zero_smul]).symm
    have heq_g : ∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • g w ∂volume =
        ∫ w in K, lineDeriv ℝ (φ : ℂ → ℝ) w v • g w ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        rw [hzero_out w hw, zero_smul]).symm
    have hik : IntegrableOn (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v • gk k w) K volume :=
      (hd_cont.continuousOn.smul hck).integrableOn_compact hK_comp
    have hig : IntegrableOn (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v • g w) K volume :=
      (hd_cont.continuousOn.smul hg_cont).integrableOn_compact hK_comp
    rw [dist_eq_norm, heq_k, heq_g, ← integral_sub hik hig]
    have hsub : ∀ w ∈ K, ‖lineDeriv ℝ (φ : ℂ → ℝ) w v • gk k w -
        lineDeriv ℝ (φ : ℂ → ℝ) w v • g w‖ ≤ Mφ * (ε / ((Mφ + 1) * V)) := fun w hw ↦ by
      rw [← smul_sub, norm_smul]
      have hdw : ‖gk k w - g w‖ ≤ ε / ((Mφ + 1) * V) := by
        have h1 := hk w hw
        rw [dist_eq_norm, norm_sub_rev] at h1
        exact h1.le
      exact mul_le_mul (hbound_dir w hw) hdw (norm_nonneg _) hMφ
    have hbd : ‖∫ w in K, (lineDeriv ℝ (φ : ℂ → ℝ) w v • gk k w -
        lineDeriv ℝ (φ : ℂ → ℝ) w v • g w) ∂volume‖ ≤
        Mφ * (ε / ((Mφ + 1) * V)) * (volume K).toReal :=
      norm_setIntegral_le_of_norm_le_const hK_comp.measure_lt_top hsub
    have hlt : Mφ * (ε / ((Mφ + 1) * V)) * (volume K).toReal < ε := by
      have h1 : Mφ * (volume K).toReal < (Mφ + 1) * V := by
        have hvol : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
        dsimp only [V]; nlinarith
      calc Mφ * (ε / ((Mφ + 1) * V)) * (volume K).toReal
          = (Mφ * (volume K).toReal) * ε / ((Mφ + 1) * V) := by ring
        _ < ((Mφ + 1) * V) * ε / ((Mφ + 1) * V) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 hε) (by positivity)
        _ = ε := mul_div_cancel_left₀ ε (by positivity)
    exact hbd.trans_lt hlt
  exact (hlim_dir 1).add ((hlim_dir I).const_smul I)

end StoilowHelpers

section StoilowTheorems

/-- `beltramiHomeo` is holomorphic on any open set `U` where `μ = 0` almost everywhere. -/
theorem differentiableOn_beltramiHomeo_of_ae_zero {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R)
    {U : Set ℂ} (hU : IsOpen U) (hμ0 : ∀ᵐ z ∂volume.restrict U, μ z = 0) :
    DifferentiableOn ℂ (beltramiHomeo hμm hμb hμsupp) U := by
  set e := beltramiHomeo hμm hμb hμsupp
  set R' := max R 0 + 1
  obtain ⟨μs, hsm, hcs, hb, hsupp, hae, hL4_μ⟩ := exists_smooth_approx_beltrami hμm hμb hμsupp
  have hμsupp' : support μ ⊆ closedBall (0 : ℂ) R' :=
    hμsupp.trans (closedBall_subset_closedBall (by dsimp only [R']; linarith [le_max_left R 0]))
  have hconv := tendstoUniformly_beltramiHomeo_and_symm_of_ae
    (fun k ↦ (hsm k).continuous.aestronglyMeasurable) (fun k ↦ .of_forall (hb k)) hsupp
    hμm hμb hμsupp' hae
  have he_eq : beltramiHomeo hμm hμb hμsupp' = e := by ext z; rfl
  rw [he_eq] at hconv
  set ek : ℕ → (ℂ ≃ₜ ℂ) := fun k ↦
    beltramiHomeo (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k)
  let Ω : Opens ℂ := ⟨U, hU⟩
  have hweak : HasWeakConjWirtingerDerivOn volume Ω e 0 := by
    rw [hasWeakConjWirtingerDerivOn_iff]
    refine ⟨inferInstance, e.continuous.continuousOn.locallyIntegrableOn hU.measurableSet,
      locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    simp only [Pi.zero_apply, smul_zero, integral_zero]
    set K : Set ℂ := tsupport (φ : ℂ → ℝ)
    have hK_comp : IsCompact K := φ.hasCompactSupport
    have hK_sub : K ⊆ U := φ.tsupport_subset
    have hLHS := tendsto_weak_wirtinger_lhs φ e.continuous.continuousOn
      (.of_forall fun k ↦ (ek k).continuous.continuousOn) hconv.1.tendstoUniformlyOn
    obtain ⟨Cφ, hCφ⟩ := hK_comp.exists_bound_of_continuousOn φ.contDiff.continuous.continuousOn
    set Mφ := max Cφ 0
    have hMφ : 0 ≤ Mφ := le_max_right _ _
    obtain ⟨C_K, hCK_nn, hCK⟩ := exists_beltramiSmooth_del_L4_bound hsm hcs hb hsupp K
      hK_comp.measure_lt_top
    have hRHS_eq : ∀ k,
        (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • ek k w ∂volume) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • ek k w ∂volume) =
        -(2 : ℂ) • ∫ w, (φ : ℂ → ℝ) w • conjWirtingerDeriv (ek k) w 1 ∂volume := fun k ↦ by
      have hc1 : ContDiffOn ℝ 1 (ek k) Ω :=
        (((contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth (hsm k) (hcs k) (hb k)
          (hsupp k)).1).of_le (by norm_num)).contDiffOn
      exact (hasWeakConjWirtingerDerivOn_iff.mp
        (hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) (Ω := Ω) hc1)).2.2.2 φ
    have hRHS_lim : Tendsto
        (fun k ↦ -(2 : ℂ) • ∫ w, (φ : ℂ → ℝ) w • conjWirtingerDeriv (ek k) w 1 ∂volume)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ∫ w, (φ : ℂ → ℝ) w • conjWirtingerDeriv (ek k) w 1 ∂volume)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have henorm_lim : Tendsto (fun k ↦
            ENNReal.ofReal Mφ *
              ((eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) * (volume K) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
                ((ENNReal.ofReal C_K) ^ (1 / 2 : ℝ) * (volume K) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ)) atTop (𝓝 0) := by
            have := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp hL4_μ
            simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2)]
              using this
          have h2 : Tendsto (fun k ↦
              (eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) * (volume K) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ))
              atTop (𝓝 0) := by
            have hmul := ENNReal.Tendsto.mul_const h1
              (Or.inr (ENNReal.rpow_lt_top_of_nonneg (y := (1 / 2 : ℝ)) (by positivity)
                (hK_comp.measure_lt_top (μ := volume)).ne).ne)
            simp only [zero_mul] at hmul
            have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hmul
            simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
              using this
          have hfinC : ((ENNReal.ofReal C_K) ^ (1 / 2 : ℝ) *
              (volume K) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
            (ENNReal.rpow_lt_top_of_nonneg (by positivity)
              (ENNReal.mul_ne_top
                (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
                (ENNReal.rpow_lt_top_of_nonneg (by positivity)
                  (hK_comp.measure_lt_top (μ := volume)).ne).ne)).ne
          have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hfinC)
          simp only [zero_mul] at h3
          have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Mφ) h3
            (Or.inr ENNReal.ofReal_ne_top)
          rwa [mul_zero] at h4
        have hle : ∀ k, ‖∫ w, (φ : ℂ → ℝ) w • conjWirtingerDeriv (ek k) w 1 ∂volume‖ₑ ≤
            ENNReal.ofReal Mφ *
              ((eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) * (volume K) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
                ((ENNReal.ofReal C_K) ^ (1 / 2 : ℝ) * (volume K) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) :=
          fun k ↦ by
            have heqK : ∫ w, (φ : ℂ → ℝ) w • conjWirtingerDeriv (ek k) w 1 ∂volume =
                ∫ w in K, (φ : ℂ → ℝ) w • conjWirtingerDeriv (ek k) w 1 ∂volume :=
              (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
                rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]).symm
            rw [heqK]
            have hbar : ∀ w, conjWirtingerDeriv (ek k) w 1 =
                μs k w * wirtingerDeriv (ek k) w 1 :=
              (contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth (hsm k) (hcs k) (hb k)
                (hsupp k)).2.1
            have hstep1 : ‖∫ w in K, (φ : ℂ → ℝ) w • conjWirtingerDeriv (ek k) w 1 ∂volume‖ₑ ≤
                ∫⁻ w in K, ENNReal.ofReal Mφ *
                  (‖(μs k - μ) w‖ₑ * ‖wirtingerDeriv (ek k) w 1‖ₑ) ∂volume := by
              refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
              filter_upwards [hμ0.filter_mono (ae_mono (Measure.restrict_mono hK_sub le_rfl)),
                ae_restrict_mem hK_comp.isClosed.measurableSet] with w hw0 hwK
              rw [hbar w, Pi.sub_apply, hw0, sub_zero, eNorm_smul, eNorm_mul]
              have hφw : ‖(φ : ℂ → ℝ) w‖ₑ ≤ ENNReal.ofReal Mφ := by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal ((hCφ w hwK).trans (le_max_left _ _))
              gcongr
            refine hstep1.trans ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            have hdel_c : Continuous (fun w ↦ wirtingerDeriv (ek k) w 1) := by
              have hd := ((contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth (hsm k) (hcs k) (hb k)
                (hsupp k)).1.of_le (by norm_num)).continuous_fderiv one_ne_zero
              simp only [wirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
            have hcs1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K)
              real_holderConjugate_two_two
              (((hsm k).continuous.aestronglyMeasurable.sub hμm).restrict.eNorm)
              hdel_c.aestronglyMeasurable.restrict.eNorm
            have hcs2 : ∫⁻ w in K, ‖wirtingerDeriv (ek k) w 1‖ₑ ^ (2 : ℝ) ∂volume ≤
                (ENNReal.ofReal C_K) ^ (1 / 2 : ℝ) * (volume K) ^ (1 / 2 : ℝ) := by
              have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K)
                real_holderConjugate_two_two
                (hdel_c.aestronglyMeasurable.restrict.eNorm.pow_const (2 : ℝ))
                aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
              simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
                Measure.restrict_apply_univ] at hc
              have hpow : ∀ x : ℝ≥0∞, (x ^ (2 : ℝ)) ^ (2 : ℝ) = x ^ (4 : ℝ) := fun x ↦ by
                rw [← ENNReal.rpow_mul]; norm_num
              simp_rw [hpow] at hc
              refine hc.trans ?_
              gcongr
              exact hCK k
            refine hcs1.trans (mul_le_mul'
              (ENNReal.rpow_le_rpow
                (lintegral_enorm_sq_le_eLpNorm_four
                  ((hsm k).continuous.aestronglyMeasurable.sub hμm))
                (by positivity))
              (ENNReal.rpow_le_rpow hcs2 (by positivity)))
        have hlim_enorm : Tendsto
            (fun k ↦ ‖∫ w, (φ : ℂ → ℝ) w • conjWirtingerDeriv (ek k) w 1 ∂volume‖ₑ) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henorm_lim
            (fun _ ↦ zero_le) hle
        have hlim_real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enorm
        rw [ENNReal.toReal_zero] at hlim_real
        exact hlim_real.congr fun k ↦ by
          rw [Function.comp_apply, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
      simpa using h0.const_smul (-(2 : ℂ))
    have hRHS_lim' : Tendsto (fun k ↦
        (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • ek k w ∂volume) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • ek k w ∂volume)) atTop (𝓝 0) :=
      hRHS_lim.congr fun k ↦ (hRHS_eq k).symm
    exact tendsto_nhds_unique hLHS hRHS_lim'
  exact hweak.differentiableOn e.continuous.continuousOn

/-- **Stoilow Conjugation Theorem (under standard Lean axioms)**: if `e = beltramiHomeo hμm hμb
hμsupp` and `f` is a
$C^1$ orientation-preserving local diffeomorphism on an open set `U` pulling `μ` back to `μ` a.e.
on `U`, then `e ∘ f ∘ e⁻¹` is holomorphic on `e '' U`. -/
theorem differentiableOn_conj_beltramiHomeo {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f U)
    (hdet : ∀ z ∈ U, 0 < (fderiv ℝ f z).toLinearMap.det)
    (hpull : ∀ᵐ z ∂volume.restrict U,
      conjWirtingerDeriv f z 1 + μ (f z) * conj (wirtingerDeriv f z 1) =
        μ z * (wirtingerDeriv f z 1 + μ (f z) * conj (conjWirtingerDeriv f z 1))) :
    let e := beltramiHomeo hμm hμb hμsupp
    DifferentiableOn ℂ (e ∘ f ∘ e.symm) (e '' U) := by
  intro e
  set g : ℂ → ℂ := e ∘ f ∘ e.symm
  refine fun w hw ↦ (?_ : DifferentiableAt ℂ g w).differentiableWithinAt
  rcases hw with ⟨z₀, hz₀, rfl⟩
  have hfd_cont : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hf_at : ContDiffAt ℝ 1 f z₀ := hf.contDiffAt (hU.mem_nhds hz₀)
  let L₀ : ℂ ≃L[ℝ] ℂ :=
    (LinearMap.equivOfIsUnitDet (hdet z₀ hz₀).ne'.isUnit).toContinuousLinearEquiv
  have hL₀_eq : (L₀ : ℂ →L[ℝ] ℂ) = fderiv ℝ f z₀ := by
    ext x; exact LinearMap.equivOfIsUnitDet_apply _ x
  have hL₀ : HasFDerivAt f (L₀ : ℂ →L[ℝ] ℂ) z₀ := by
    rw [hL₀_eq]; exact (hf_at.differentiableAt one_ne_zero).hasFDerivAt
  let loc := hf_at.toOpenPartialHomeomorph f hL₀ one_ne_zero
  have hloc_mem : z₀ ∈ loc.source :=
    hf_at.mem_toOpenPartialHomeomorph_source hL₀ one_ne_zero
  have hdet_cont : ContinuousAt (fun z ↦ (fderiv ℝ f z).toLinearMap.det) z₀ :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hfd_cont).continuousAt (hU.mem_nhds hz₀)
  have hopen_nbhd : U ∩ loc.source ∩ {z | (fderiv ℝ f z₀).toLinearMap.det / 2 <
      (fderiv ℝ f z).toLinearMap.det} ∈ 𝓝 z₀ :=
    inter_mem (inter_mem (hU.mem_nhds hz₀) (loc.open_source.mem_nhds hloc_mem))
      (hdet_cont.eventually (Ioi_mem_nhds (half_lt_self (hdet z₀ hz₀))))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hopen_nbhd
  set B : Set ℂ := ball z₀ r
  have hB_open : IsOpen B := isOpen_ball
  have hB_sub_cl : B ⊆ closedBall z₀ r := ball_subset_closedBall
  have hcl_sub_U : closedBall z₀ r ⊆ U := fun z hz ↦ (hr_sub hz).1.1
  have hB_sub_U : B ⊆ U := hB_sub_cl.trans hcl_sub_U
  have hf_inj : InjOn f B := fun x hx y hy hxy ↦
    loc.injOn (hr_sub (hB_sub_cl hx)).1.2 (hr_sub (hB_sub_cl hy)).1.2 (by
      have h1 : loc x = f x := congrFun (hf_at.toOpenPartialHomeomorph_coe hL₀ one_ne_zero) x
      have h2 : loc y = f y := congrFun (hf_at.toOpenPartialHomeomorph_coe hL₀ one_ne_zero) y
      rw [h1, h2, hxy])
  set c₀ : ℝ := (fderiv ℝ f z₀).toLinearMap.det / 2
  have hc₀_pos : 0 < c₀ := half_pos (hdet z₀ hz₀)
  have hdet_lb : ∀ z ∈ B, c₀ ≤ |(fderiv ℝ f z).toLinearMap.det| := fun z hz ↦ by
    have hgt : c₀ < (fderiv ℝ f z).toLinearMap.det := (hr_sub (hB_sub_cl hz)).2
    rw [abs_of_pos (hc₀_pos.trans hgt)]
    exact hgt.le
  have hpf_cont : ContinuousOn (fun z ↦ wirtingerDeriv f z 1) (closedBall z₀ r) := by
    have h1 := hfd_cont.mono hcl_sub_U
    have heq : (fun z ↦ wirtingerDeriv f z 1) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) := by
      funext z; simp [wirtingerDeriv_apply]
    rw [heq]
    exact continuousOn_const.mul ((h1.clm_apply continuousOn_const).sub
      (continuousOn_const.mul (h1.clm_apply continuousOn_const)))
  have hqf_cont : ContinuousOn (fun z ↦ conjWirtingerDeriv f z 1) (closedBall z₀ r) := by
    have h1 := hfd_cont.mono hcl_sub_U
    have heq : (fun z ↦ conjWirtingerDeriv f z 1) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := by
      funext z; simp [conjWirtingerDeriv_apply]
    rw [heq]
    exact continuousOn_const.mul ((h1.clm_apply continuousOn_const).add
      (continuousOn_const.mul (h1.clm_apply continuousOn_const)))
  obtain ⟨Mp, hMp⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hpf_cont
  obtain ⟨Mq, hMq⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hqf_cont
  set Mf : ℝ := max (max Mp Mq) 1
  have hMf_pos : 0 < Mf := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpf_bd : ∀ z ∈ B, ‖wirtingerDeriv f z 1‖ ≤ Mf := fun z hz ↦
    (hMp z (hB_sub_cl hz)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hqf_bd : ∀ z ∈ B, ‖conjWirtingerDeriv f z 1‖ ≤ Mf := fun z hz ↦
    (hMq z (hB_sub_cl hz)).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Rf, hRf⟩ := ((isCompact_closedBall z₀ r).image_of_continuousOn
    (hf.continuousOn.mono hcl_sub_U)).isBounded.subset_closedBall (0 : ℂ)
  have hfB_sub : f '' B ⊆ closedBall (0 : ℂ) Rf := (image_mono hB_sub_cl).trans hRf
  set R' := max R 0 + 1
  obtain ⟨μs, hsm, hcs, hb, hsupp, hae, hL4_μ⟩ := exists_smooth_approx_beltrami hμm hμb hμsupp
  have hμsupp' : support μ ⊆ closedBall (0 : ℂ) R' :=
    hμsupp.trans (closedBall_subset_closedBall (by dsimp only [R']; linarith [le_max_left R 0]))
  have hconv := tendstoUniformly_beltramiHomeo_and_symm_of_ae
    (fun k ↦ (hsm k).continuous.aestronglyMeasurable) (fun k ↦ .of_forall (hb k)) hsupp
    hμm hμb hμsupp' hae
  have he_eq : beltramiHomeo hμm hμb hμsupp' = e := by ext z; rfl
  rw [he_eq] at hconv
  set ek : ℕ → (ℂ ≃ₜ ℂ) := fun k ↦
    beltramiHomeo (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k)
  have hek_c2 : ∀ k, ContDiff ℝ 2 (ek k) := fun k ↦
    (contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth (hsm k) (hcs k) (hb k) (hsupp k)).1
  have hek_bar : ∀ k z, conjWirtingerDeriv (ek k) z 1 = μs k z * wirtingerDeriv (ek k) z 1 :=
    fun k ↦ (contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth (hsm k) (hcs k) (hb k) (hsupp k)).2.1
  have hek_inv_c1 : ∀ k, ContDiff ℝ 1 (ek k).symm := fun k ↦ by
    obtain ⟨es, hes_eq, hinv_c1, _, _⟩ :=
      exists_beltramiSmoothHomeo (hsm k) (hcs k) (hb k) (hsupp k)
    have hsym : ((ek k).symm : ℂ → ℂ) = es.symm := funext fun w ↦ by
      apply (ek k).injective
      rw [(ek k).apply_symm_apply]
      have h1 : (ek k) (es.symm w) = es (es.symm w) := (hes_eq (es.symm w)).symm
      rw [h1, es.apply_symm_apply]
    rwa [hsym]
  obtain ⟨CB, hCB_nn, hCB⟩ := exists_beltramiSmooth_del_L4_bound hsm hcs hb hsupp B
    measure_ball_lt_top
  obtain ⟨CfB, hCfB_nn, hCfB⟩ := exists_beltramiSmooth_del_L4_bound hsm hcs hb hsupp
    (closedBall (0 : ℂ) Rf) measure_closedBall_lt_top
  have hf_fderivB : ∀ z ∈ B, HasFDerivWithinAt f (fderiv ℝ f z) B z := fun z hz ↦
    ((hf.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hB_sub_U hz))).hasFDerivAt.hasFDerivWithinAt
  have hdel_f_L4 : ∀ k, ∫⁻ z in B, ‖wirtingerDeriv (ek k) (f z) 1‖ₑ ^ (4 : ℝ) ∂volume ≤
      ENNReal.ofReal (CfB / c₀) := fun k ↦ by
    have hmul : ENNReal.ofReal c₀ *
        ∫⁻ z in B, ‖wirtingerDeriv (ek k) (f z) 1‖ₑ ^ (4 : ℝ) ∂volume ≤ ENNReal.ofReal CfB := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ z in B, ENNReal.ofReal c₀ * ‖wirtingerDeriv (ek k) (f z) 1‖ₑ ^ (4 : ℝ) ∂volume
          ≤ ∫⁻ z in B, ENNReal.ofReal |(fderiv ℝ f z).det| *
              ‖wirtingerDeriv (ek k) (f z) 1‖ₑ ^ (4 : ℝ) ∂volume :=
            setLIntegral_mono_ae' hB_open.measurableSet (.of_forall fun z hz ↦ by
              gcongr; exact hdet_lb z hz)
        _ = ∫⁻ w in f '' B, ‖wirtingerDeriv (ek k) w 1‖ₑ ^ (4 : ℝ) ∂volume :=
            (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB_open.measurableSet
              hf_fderivB hf_inj (fun w ↦ ‖wirtingerDeriv (ek k) w 1‖ₑ ^ (4 : ℝ))).symm
        _ ≤ ∫⁻ w in closedBall (0 : ℂ) Rf, ‖wirtingerDeriv (ek k) w 1‖ₑ ^ (4 : ℝ) ∂volume :=
            lintegral_mono_set hfB_sub
        _ ≤ ENNReal.ofReal CfB := hCfB k
    rw [ENNReal.ofReal_div_of_pos hc₀_pos, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hc₀_pos).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmul
  let Ω : Opens ℂ := ⟨e '' B, e.isOpenMap B hB_open⟩
  have hg_cont : ContinuousOn g Ω := by
    have hm1 : MapsTo e.symm Ω U := by
      rintro w ⟨z, hz, rfl⟩; rw [e.symm_apply_apply]; exact hB_sub_U hz
    exact e.continuous.comp_continuousOn (hf.continuousOn.comp e.symm.continuous.continuousOn hm1)
  have hweak : HasWeakConjWirtingerDerivOn volume Ω g 0 := by
    rw [hasWeakConjWirtingerDerivOn_iff]
    refine ⟨inferInstance, hg_cont.locallyIntegrableOn Ω.isOpen.measurableSet,
      locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    simp only [Pi.zero_apply, smul_zero, integral_zero]
    set K : Set ℂ := tsupport (φ : ℂ → ℝ)
    have hK_comp : IsCompact K := φ.hasCompactSupport
    have hK_sub : K ⊆ e '' B := φ.tsupport_subset
    have hK_in_ek : ∀ᶠ k in atTop, K ⊆ ek k '' B := by
      have hpre_sub : e.symm '' K ⊆ B := by
        rintro z ⟨w, hw, rfl⟩
        rcases hK_sub hw with ⟨z', hz', rfl⟩
        rwa [e.symm_apply_apply]
      have hpre_comp : IsCompact (e.symm '' K) := hK_comp.image e.symm.continuous
      by_cases hKne : K.Nonempty
      · obtain ⟨zmin, hzmin_mem, hzmin⟩ :=
          hpre_comp.exists_isMinOn (hKne.image e.symm)
            (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
        set δ : ℝ := r - dist zmin z₀
        have hδ : 0 < δ := sub_pos.mpr (mem_ball.mp (hpre_sub hzmin_mem))
        filter_upwards [(Metric.tendstoUniformly_iff.mp hconv.2) δ hδ] with k hk w hw
        have h1 := hk w
        have h2 : δ ≤ r - dist (e.symm w) z₀ := hzmin ⟨w, hw, rfl⟩
        have hmemB : (ek k).symm w ∈ B := by
          rw [mem_ball]
          have htri := dist_triangle ((ek k).symm w) (e.symm w) z₀
          rw [dist_comm] at h1
          linarith
        exact ⟨(ek k).symm w, hmemB, (ek k).apply_symm_apply w⟩
      · rw [not_nonempty_iff_eq_empty] at hKne
        exact .of_forall fun _ ↦ hKne ▸ empty_subset _
    set gk : ℕ → ℂ → ℂ := fun k ↦ (ek k) ∘ f ∘ (ek k).symm
    have hgk_unif : TendstoUniformlyOn gk g atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hpre_sub : e.symm '' K ⊆ closedBall z₀ r := fun z ⟨w, hw, hz⟩ ↦ by
        rcases hK_sub hw with ⟨z', hz', rfl⟩
        rw [← hz, e.symm_apply_apply]; exact hB_sub_cl hz'
      have hf_uc : UniformContinuousOn f (closedBall z₀ r) :=
        (isCompact_closedBall z₀ r).uniformContinuousOn_of_continuous
          (hf.continuousOn.mono hcl_sub_U)
      have he_uc : UniformContinuousOn e (f '' closedBall z₀ r) :=
        ((isCompact_closedBall z₀ r).image_of_continuousOn
          (hf.continuousOn.mono hcl_sub_U)).uniformContinuousOn_of_continuous
          e.continuous.continuousOn
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp he_uc (ε / 2) (by positivity)
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.uniformContinuousOn_iff.mp hf_uc δ₁ hδ₁
      filter_upwards [hK_in_ek, (Metric.tendstoUniformly_iff.mp hconv.1) (ε / 2) (by positivity),
        (Metric.tendstoUniformly_iff.mp hconv.2) δ₂ hδ₂] with k hk h1 h2 w hw
      have hmem1 : e.symm w ∈ closedBall z₀ r := hpre_sub ⟨w, hw, rfl⟩
      have hmem2 : (ek k).symm w ∈ closedBall z₀ r := by
        rcases hk hw with ⟨z, hz, rfl⟩; rw [(ek k).symm_apply_apply]; exact hB_sub_cl hz
      have hd_f : dist (f (e.symm w)) (f ((ek k).symm w)) < δ₁ :=
        hδ₂_spec _ hmem1 _ hmem2 (h2 w)
      have hd_e : dist (e (f (e.symm w))) (e (f ((ek k).symm w))) < ε / 2 :=
        hδ₁_spec _ ⟨_, hmem1, rfl⟩ _ ⟨_, hmem2, rfl⟩ hd_f
      have hd_ek : dist (e (f ((ek k).symm w))) (ek k (f ((ek k).symm w))) < ε / 2 :=
        h1 (f ((ek k).symm w))
      exact (dist_triangle (g w) (e (f ((ek k).symm w))) (gk k w)).trans_lt (by
        dsimp only [g, gk, Function.comp_apply]; linarith)
    have hgk_cont : ∀ᶠ k in atTop, ContinuousOn (gk k) K := by
      filter_upwards [hK_in_ek] with k hk
      have hmaps : MapsTo (ek k).symm K U := fun w hw ↦ by
        rcases hk hw with ⟨z, hz, rfl⟩; rw [(ek k).symm_apply_apply]; exact hB_sub_U hz
      exact (ek k).continuous.comp_continuousOn
        (hf.continuousOn.comp (ek k).symm.continuous.continuousOn hmaps)
    have hLHS := tendsto_weak_wirtinger_lhs φ (hg_cont.mono hK_sub) hgk_cont hgk_unif
    -- Now prove the RHS converges to 0 by Jacobian cancellation + Hölder (4, 4, 2)!
    obtain ⟨Cφ, hCφ⟩ := hK_comp.exists_bound_of_continuousOn φ.contDiff.continuous.continuousOn
    set Mφ := max Cφ 0
    have hMφ : 0 ≤ Mφ := le_max_right _ _
    have hφ_bd : ∀ w, ‖(φ : ℂ → ℝ) w‖ ≤ Mφ := fun w ↦ by
      by_cases hw : w ∈ K
      · exact (hCφ w hw).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact hMφ
    set Ek : ℕ → ℂ → ℂ := fun k z ↦
      (conjWirtingerDeriv f z 1 + μs k (f z) * conj (wirtingerDeriv f z 1)) -
        μs k z * (wirtingerDeriv f z 1 + μs k (f z) * conj (conjWirtingerDeriv f z 1))
    -- L² error bound on B: ∫⁻_B ‖Ek k‖² → 0 from hL4_μ!
    have hEk_L2 : Tendsto (fun k ↦ ∫⁻ z in B, ‖Ek k z‖ₑ ^ (2 : ℝ) ∂volume) atTop (𝓝 0) := by
      set V1 : ℝ≥0∞ := (volume (closedBall (0 : ℂ) Rf)) ^ (1 / 2 : ℝ) / ENNReal.ofReal c₀ +
        (volume B) ^ (1 / 2 : ℝ)
      have hV1_ne_top : V1 ≠ ⊤ := ENNReal.add_ne_top.mpr
        ⟨ENNReal.div_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
            measure_closedBall_lt_top.ne).ne (ENNReal.ofReal_pos.mpr hc₀_pos).ne',
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne).ne⟩
      have hdom_lim : Tendsto (fun k ↦
          ENNReal.ofReal (8 * Mf ^ 2) * (eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) * V1))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ)) atTop (𝓝 0) := by
          have := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp hL4_μ
          simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2)]
            using this
        have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hV1_ne_top)
        simp only [zero_mul] at h2
        have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (8 * Mf ^ 2))
          h2 (Or.inr ENNReal.ofReal_ne_top)
        rwa [mul_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_lim
        (fun _ ↦ zero_le) fun k ↦ ?_
      have hpt_Ek : ∀ᵐ z ∂volume.restrict B, ‖Ek k z‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (8 * Mf ^ 2) *
            (‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ) + ‖(μs k - μ) z‖ₑ ^ (2 : ℝ)) := by
        filter_upwards [hpull.filter_mono (ae_mono (Measure.restrict_mono hB_sub_U le_rfl)),
          ae_restrict_of_ae hμb, ae_restrict_mem hB_open.measurableSet] with z hzp hμzb hzB
        have heps1 : beltramiEps ≤ 1 := beltramiEps_le_quarter.trans (by norm_num)
        have hfac : Ek k z =
            (μs k (f z) - μ (f z)) * (conj (wirtingerDeriv f z 1) -
              μ z * conj (conjWirtingerDeriv f z 1)) -
            (μs k z - μ z) * (wirtingerDeriv f z 1 +
              μs k (f z) * conj (conjWirtingerDeriv f z 1)) := by
          dsimp only [Ek]; linear_combination hzp
        have hA : ‖conj (wirtingerDeriv f z 1) - μ z * conj (conjWirtingerDeriv f z 1)‖ ≤
            2 * Mf := by
          calc ‖conj (wirtingerDeriv f z 1) - μ z * conj (conjWirtingerDeriv f z 1)‖
              ≤ ‖conj (wirtingerDeriv f z 1)‖ + ‖μ z * conj (conjWirtingerDeriv f z 1)‖ :=
                norm_sub_le _ _
            _ = ‖wirtingerDeriv f z 1‖ + ‖μ z‖ * ‖conjWirtingerDeriv f z 1‖ := by
                rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
            _ ≤ Mf + 1 * Mf := add_le_add (hpf_bd z hzB)
                (mul_le_mul (hμzb.trans heps1) (hqf_bd z hzB) (norm_nonneg _) zero_le_one)
            _ = 2 * Mf := by ring
        have hB' : ‖wirtingerDeriv f z 1 + μs k (f z) * conj (conjWirtingerDeriv f z 1)‖ ≤
            2 * Mf := by
          calc ‖wirtingerDeriv f z 1 + μs k (f z) * conj (conjWirtingerDeriv f z 1)‖
              ≤ ‖wirtingerDeriv f z 1‖ + ‖μs k (f z) * conj (conjWirtingerDeriv f z 1)‖ :=
                norm_add_le _ _
            _ = ‖wirtingerDeriv f z 1‖ + ‖μs k (f z)‖ * ‖conjWirtingerDeriv f z 1‖ := by
                rw [norm_mul, Complex.norm_conj]
            _ ≤ Mf + 1 * Mf := add_le_add (hpf_bd z hzB)
                (mul_le_mul ((hb k (f z)).trans heps1) (hqf_bd z hzB) (norm_nonneg _) zero_le_one)
            _ = 2 * Mf := by ring
        have hnorm : ‖Ek k z‖ ≤
            2 * Mf * (‖(μs k - μ) (f z)‖ + ‖(μs k - μ) z‖) := by
          rw [hfac]
          calc ‖(μs k (f z) - μ (f z)) * _ - (μs k z - μ z) * _‖
              ≤ ‖(μs k (f z) - μ (f z)) * _‖ + ‖(μs k z - μ z) * _‖ := norm_sub_le _ _
            _ = ‖(μs k - μ) (f z)‖ * _ + ‖(μs k - μ) z‖ * _ := by simp
            _ ≤ ‖(μs k - μ) (f z)‖ * (2 * Mf) + ‖(μs k - μ) z‖ * (2 * Mf) :=
                add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left hB' (norm_nonneg _))
            _ = 2 * Mf * (‖(μs k - μ) (f z)‖ + ‖(μs k - μ) z‖) := by ring
        have hsq : ‖Ek k z‖ ^ (2 : ℝ) ≤
            8 * Mf ^ 2 * (‖(μs k - μ) (f z)‖ ^ (2 : ℝ) + ‖(μs k - μ) z‖ ^ (2 : ℝ)) := by
          rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
          set u := ‖(μs k - μ) (f z)‖
          set v := ‖(μs k - μ) z‖
          have h1 : ‖Ek k z‖ ^ 2 ≤ (2 * Mf * (u + v)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          nlinarith [sq_nonneg (u - v), sq_nonneg Mf]
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hsq
      have hterm1 : ∫⁻ z in B, ‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ) ∂volume ≤
          eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) *
            ((volume (closedBall (0 : ℂ) Rf)) ^ (1 / 2 : ℝ) / ENNReal.ofReal c₀) := by
        have hmul : ENNReal.ofReal c₀ * ∫⁻ z in B, ‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ) ∂volume ≤
            eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) *
              (volume (closedBall (0 : ℂ) Rf)) ^ (1 / 2 : ℝ) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          calc ∫⁻ z in B, ENNReal.ofReal c₀ * ‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ) ∂volume
              ≤ ∫⁻ z in B, ENNReal.ofReal |(fderiv ℝ f z).det| *
                  ‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ) ∂volume :=
                setLIntegral_mono_ae' hB_open.measurableSet (.of_forall fun z hz ↦ by
                  gcongr; exact hdet_lb z hz)
            _ = ∫⁻ w in f '' B, ‖(μs k - μ) w‖ₑ ^ (2 : ℝ) ∂volume :=
                (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB_open.measurableSet
                  hf_fderivB hf_inj (fun w ↦ ‖(μs k - μ) w‖ₑ ^ (2 : ℝ))).symm
            _ ≤ ∫⁻ w in closedBall (0 : ℂ) Rf, ‖(μs k - μ) w‖ₑ ^ (2 : ℝ) ∂volume :=
                lintegral_mono_set hfB_sub
            _ ≤ eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) *
                  (volume (closedBall (0 : ℂ) Rf)) ^ (1 / 2 : ℝ) :=
                lintegral_enorm_sq_le_eLpNorm_four ((hsm k).continuous.aestronglyMeasurable.sub hμm)
        rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr hc₀_pos).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hmul
      have hterm2 : ∫⁻ z in B, ‖(μs k - μ) z‖ₑ ^ (2 : ℝ) ∂volume ≤
          eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) * (volume B) ^ (1 / 2 : ℝ) :=
        lintegral_enorm_sq_le_eLpNorm_four ((hsm k).continuous.aestronglyMeasurable.sub hμm)
      have hadd_le : ∫⁻ z in B,
          (‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ) + ‖(μs k - μ) z‖ₑ ^ (2 : ℝ)) ∂volume ≤
          eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) * V1 := by
        have hm2 : AEMeasurable (fun z ↦ ‖(μs k - μ) z‖ₑ ^ (2 : ℝ)) (volume.restrict B) :=
          ((hsm k).continuous.aestronglyMeasurable.sub hμm).restrict.eNorm.pow_const 2
        rw [lintegral_add_right' (fun z ↦ ‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ)) hm2, mul_add]
        exact add_le_add hterm1 hterm2
      calc ∫⁻ z in B, ‖Ek k z‖ₑ ^ (2 : ℝ) ∂volume
          ≤ ∫⁻ z in B, ENNReal.ofReal (8 * Mf ^ 2) *
              (‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ) + ‖(μs k - μ) z‖ₑ ^ (2 : ℝ)) ∂volume :=
            lintegral_mono_ae hpt_Ek
        _ = ENNReal.ofReal (8 * Mf ^ 2) * ∫⁻ z in B,
              (‖(μs k - μ) (f z)‖ₑ ^ (2 : ℝ) + ‖(μs k - μ) z‖ₑ ^ (2 : ℝ)) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (8 * Mf ^ 2) * (eLpNorm (μs k - μ) 4 volume ^ (2 : ℝ) * V1) := by
            gcongr
    -- Bound the weak-derivative LHS sequence eventually by Mφ * C_del * (∫⁻_B ‖Ek k‖²)^(1/2) → 0!
    set Cdel : ℝ≥0∞ :=
      ((ENNReal.ofReal CB) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (CfB / c₀)) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)
    have hCdel_ne_top : Cdel ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne)).ne
    have hLHS_zero : Tendsto (fun k ↦
        (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • gk k w ∂volume) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • gk k w ∂volume)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound_lim : Tendsto (fun k ↦
          (2 : ℝ≥0∞) * (ENNReal.ofReal Mφ *
            (Cdel * (∫⁻ z in B, ‖Ek k z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ (∫⁻ z in B, ‖Ek k z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ))
            atTop (𝓝 0) := by
          have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hEk_L2
          simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
            using this
        have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hCdel_ne_top)
        have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Mφ) h2
          (Or.inr ENNReal.ofReal_ne_top)
        have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        simpa [mul_zero] using h4
      have hev_le : ∀ᶠ k in atTop,
          ‖(∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • gk k w ∂volume) +
            I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • gk k w ∂volume)‖ₑ ≤
          (2 : ℝ≥0∞) * (ENNReal.ofReal Mφ *
            (Cdel * (∫⁻ z in B, ‖Ek k z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ))) := by
        filter_upwards [hK_in_ek] with k hk
        let Ωk : Opens ℂ := ⟨ek k '' B, (ek k).isOpenMap B hB_open⟩
        have hgk_c1 : ContDiffOn ℝ 1 (gk k) Ωk := by
          have hm : MapsTo (ek k).symm Ωk U := by
            rintro w ⟨z, hz, rfl⟩; rw [(ek k).symm_apply_apply]; exact hB_sub_U hz
          exact ((hek_c2 k).of_le (by norm_num)).comp_contDiffOn
            (hf.comp (hek_inv_c1 k).contDiffOn hm)
        let φk : 𝓓(Ωk, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hk⟩
        have hweak_k := (hasWeakConjWirtingerDerivOn_iff.mp
          (hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) (Ω := Ωk) hgk_c1)).2.2.2 φk
        change (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • gk k w ∂volume) +
            I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • gk k w ∂volume) =
          -(2 : ℂ) • ∫ w, (φ : ℂ → ℝ) w • conjWirtingerDeriv (gk k) w 1 ∂volume at hweak_k
        rw [hweak_k, eNorm_smul]
        have h2e : ‖-(2 : ℂ)‖ₑ = 2 := by rw [eNorm_neg, ← ofReal_norm]; norm_num
        rw [h2e]
        gcongr
        have hset_eq : ∫ w, (φ : ℂ → ℝ) w • conjWirtingerDeriv (gk k) w 1 ∂volume =
            ∫ w in ek k '' B, (φ : ℂ → ℝ) w • conjWirtingerDeriv (gk k) w 1 ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
            rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hw (hk hmem)), zero_smul]).symm
        have hek_fd : ∀ z ∈ B, HasFDerivWithinAt (ek k) (fderiv ℝ (ek k) z) B z := fun z _ ↦
          (((hek_c2 k).of_le (by norm_num)).differentiable one_ne_zero
            z).hasFDerivAt.hasFDerivWithinAt
        rw [hset_eq, integral_image_eq_integral_abs_det_fderiv_smul volume hB_open.measurableSet
          hek_fd (ek k).injective.injOn]
        have hstep1 : ‖∫ z in B, |(fderiv ℝ (ek k) z).det| •
            ((φ : ℂ → ℝ) (ek k z) • conjWirtingerDeriv (gk k) (ek k z) 1) ∂volume‖ₑ ≤
            ∫⁻ z in B, ENNReal.ofReal Mφ *
              ((‖wirtingerDeriv (ek k) z 1‖ₑ * ‖wirtingerDeriv (ek k) (f z) 1‖ₑ) *
                ‖Ek k z‖ₑ) ∂volume := by
          refine (eNorm_integral_le_lintegral_eNorm _).trans
            (setLIntegral_mono_ae' hB_open.measurableSet (.of_forall fun z hz ↦ ?_))
          have hek_diff : ∀ w, DifferentiableAt ℝ (ek k) w :=
            ((hek_c2 k).of_le (by norm_num)).differentiable one_ne_zero
          have hdet_nn : 0 ≤ (fderiv ℝ (ek k) z).toLinearMap.det := by
            rw [det_fderiv_eq_normSq_wirtinger_sub (ek k) z, hek_bar k z, map_mul]
            have hlt1 : Complex.normSq (μs k z) ≤ 1 := by
              rw [Complex.normSq_eq_norm_sq]
              have : ‖μs k z‖ ≤ 1 := (hb k z).trans (beltramiEps_le_quarter.trans (by norm_num))
              nlinarith [norm_nonneg (μs k z)]
            nlinarith [Complex.normSq_nonneg (wirtingerDeriv (ek k) z 1)]
          have habs : |(fderiv ℝ (ek k) z).det| = (fderiv ℝ (ek k) z).toLinearMap.det :=
            abs_of_nonneg hdet_nn
          have hrew : |(fderiv ℝ (ek k) z).det| •
              ((φ : ℂ → ℝ) (ek k z) • conjWirtingerDeriv (gk k) (ek k z) 1) =
              ((φ : ℂ → ℝ) (ek k z) : ℂ) *
                (wirtingerDeriv (ek k) z 1 * wirtingerDeriv (ek k) (f z) 1 * Ek k z) := by
            rw [habs, Complex.real_smul, Complex.real_smul, ← mul_assoc,
              mul_comm (((fderiv ℝ (ek k) z).toLinearMap.det : ℝ) : ℂ), mul_assoc]
            congr 1
            exact det_mul_conjWirtingerDeriv_conj (hek_diff z) (hek_diff (f z))
              ((hek_inv_c1 k).differentiable one_ne_zero (ek k z))
              ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hB_sub_U hz)))
              (hek_bar k z) (hek_bar k (f z))
          rw [hrew, eNorm_mul, eNorm_mul, eNorm_mul]
          have hφz : ‖((φ : ℂ → ℝ) (ek k z) : ℂ)‖ₑ ≤ ENNReal.ofReal Mφ := by
            rw [← ofReal_norm, Complex.norm_real]
            exact ENNReal.ofReal_le_ofReal (hφ_bd (ek k z))
          gcongr
        refine hstep1.trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        have hdel_c : Continuous (fun w ↦ wirtingerDeriv (ek k) w 1) := by
          have hd := ((hek_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero
          simp only [wirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
        have hdel_f_m : AEMeasurable (fun z ↦ ‖wirtingerDeriv (ek k) (f z) 1‖ₑ)
            (volume.restrict B) :=
          (hdel_c.comp_continuousOn (hf.continuousOn.mono hB_sub_U)).aestronglyMeasurable
            hB_open.measurableSet |>.eNorm
        have hEk_m : AEMeasurable (fun z ↦ ‖Ek k z‖ₑ) (volume.restrict B) := by
          have h1 : ContinuousOn (fun z ↦ conjWirtingerDeriv f z 1) B := hqf_cont.mono hB_sub_cl
          have h2 : ContinuousOn (fun z ↦ wirtingerDeriv f z 1) B := hpf_cont.mono hB_sub_cl
          have h3 : ContinuousOn (fun z ↦ μs k (f z)) B :=
            (hsm k).continuous.comp_continuousOn (hf.continuousOn.mono hB_sub_U)
          have h4 : ContinuousOn (Ek k) B :=
            (h1.add (h3.mul (Complex.continuous_conj.comp_continuousOn h2))).sub
              ((hsm k).continuous.continuousOn.mul
                (h2.add (h3.mul (Complex.continuous_conj.comp_continuousOn h1))))
          exact (h4.aestronglyMeasurable hB_open.measurableSet).eNorm
        have hcs1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B)
          real_holderConjugate_two_two
          (hdel_c.aestronglyMeasurable.restrict.eNorm.mul hdel_f_m) hEk_m
        have hcs2 : ∫⁻ z in B,
            (‖wirtingerDeriv (ek k) z 1‖ₑ * ‖wirtingerDeriv (ek k) (f z) 1‖ₑ) ^ (2 : ℝ) ∂volume ≤
            (ENNReal.ofReal CB) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (CfB / c₀)) ^ (1 / 2 : ℝ) := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2)]
          have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B)
            real_holderConjugate_two_two
            (hdel_c.aestronglyMeasurable.restrict.eNorm.pow_const (2 : ℝ))
            (hdel_f_m.pow_const (2 : ℝ))
          have hpow : ∀ x : ℝ≥0∞, (x ^ (2 : ℝ)) ^ (2 : ℝ) = x ^ (4 : ℝ) := fun x ↦ by
            rw [← ENNReal.rpow_mul]; norm_num
          simp_rw [hpow] at hc
          exact hc.trans (mul_le_mul'
            (ENNReal.rpow_le_rpow (hCB k) (by positivity))
            (ENNReal.rpow_le_rpow (hdel_f_L4 k) (by positivity)))
        exact hcs1.trans (mul_le_mul' (ENNReal.rpow_le_rpow hcs2 (by positivity)) le_rfl)
      have hlim_enorm : Tendsto (fun k ↦
          ‖(∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • gk k w ∂volume) +
            I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • gk k w ∂volume)‖ₑ) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
          (.of_forall fun _ ↦ zero_le) hev_le
      have hlim_real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enorm
      rw [ENNReal.toReal_zero] at hlim_real
      exact hlim_real.congr fun k ↦ by
        rw [Function.comp_apply, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    exact tendsto_nhds_unique hLHS hLHS_zero
  exact (hweak.differentiableOn hg_cont).differentiableAt
    (Ω.isOpen.mem_nhds ⟨z₀, mem_ball_self hr_pos, rfl⟩)

/-- **Holomorphic Stoilow Conjugation with Isolated Critical Points**: if `f` is holomorphic on an
open set `U` with isolated critical points and satisfies $\mu(f(z)) \overline{f'(z)} =
\mu(z) f'(z)$ a.e. on `U`, then $e \circ f \circ e^{-1}$ is holomorphic on $e(U)$. -/
theorem differentiableOn_conj_beltramiHomeo_of_differentiableOn_of_isolated_crit
    {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hcrit : ∀ z ∈ U, deriv f z = 0 → ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0)
    (hpull : ∀ᵐ z ∂volume.restrict U, μ (f z) * conj (deriv f z) = μ z * deriv f z) :
    let e := beltramiHomeo hμm hμb hμsupp
    DifferentiableOn ℂ (e ∘ f ∘ e.symm) (e '' U) := by
  intro e
  set U' : Set ℂ := {z ∈ U | deriv f z ≠ 0}
  have hf_cinf : ContDiffOn ℂ ⊤ f U := hf.contDiffOn hU
  have hderiv_cont : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
  have hU'_open : IsOpen U' := isOpen_iff_mem_nhds.mpr fun z hz ↦
    inter_mem (hU.mem_nhds hz.1)
      ((hderiv_cont.continuousAt (hU.mem_nhds hz.1)).eventually_ne hz.2)
  have hU'_sub : U' ⊆ U := fun _ hz ↦ hz.1
  have hdiff_U' : DifferentiableOn ℂ (e ∘ f ∘ e.symm) (e '' U') := by
    refine differentiableOn_conj_beltramiHomeo hμm hμb hμsupp hU'_open
      ((hf_cinf.restrict_scalars ℝ).of_le (by simp) |>.mono hU'_sub) ?_ ?_
    · intro z hz
      have hdz : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz.1)
      rw [det_fderiv_eq_normSq_wirtinger_sub f z,
        hdz.wirtingerDeriv_eq_fderiv, hdz.conjWirtingerDeriv_eq_zero]
      simp only [zero_apply, map_zero, sub_zero, fderiv_apply_one_eq_deriv]
      exact Complex.normSq_pos.mpr hz.2
    · filter_upwards [hpull.filter_mono (ae_mono (Measure.restrict_mono hU'_sub le_rfl)),
        ae_restrict_mem hU'_open.measurableSet] with z hz hzU'
      have hdz : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hzU'.1)
      rw [hdz.wirtingerDeriv_eq_fderiv, hdz.conjWirtingerDeriv_eq_zero]
      simpa [fderiv_apply_one_eq_deriv] using hz
  intro w hw
  rcases hw with ⟨z, hzU, rfl⟩
  by_cases hdz : deriv f z = 0
  · have hev : ∀ᶠ y in 𝓝[≠] z, y ∈ U' := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hzU), hcrit z hzU hdz] with y hyU hyd
      exact ⟨hyU, hyd⟩
    obtain ⟨s, hs_sub, hs_open, hzs⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    let V : Set ℂ := s ∩ U
    have hV_open : IsOpen V := hs_open.inter hU
    have hzV : z ∈ V := ⟨hzs, hzU⟩
    have hV_diff : V \ {z} ⊆ U' := fun y ⟨⟨hys, _⟩, hyz⟩ ↦ hs_sub hys hyz
    have heV_open : IsOpen (e '' V) := e.isOpenMap V hV_open
    have hrem : DifferentiableOn ℂ (e ∘ f ∘ e.symm) (e '' V \ {e z}) := by
      refine hdiff_U'.mono fun y ⟨⟨x, hxV, hxy⟩, hyne⟩ ↦ ?_
      refine ⟨x, hV_diff ⟨hxV, fun hxz ↦ hyne ?_⟩, hxy⟩
      rw [← hxy, Set.mem_singleton_iff.mp hxz]
      exact Set.mem_singleton _
    have hcont : ContinuousAt (e ∘ f ∘ e.symm) (e z) := by
      have h1 : ContinuousAt e.symm (e z) := e.symm.continuous.continuousAt
      have h2 : ContinuousAt f (e.symm (e z)) := by
        rw [e.symm_apply_apply]; exact hf.continuousOn.continuousAt (hU.mem_nhds hzU)
      exact (e.continuous.continuousAt.comp h2).comp h1
    have hdiff_V : DifferentiableOn ℂ (e ∘ f ∘ e.symm) (e '' V) :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (heV_open.mem_nhds ⟨z, hzV, rfl⟩)).mp ⟨hrem, hcont⟩
    exact (hdiff_V.differentiableAt (heV_open.mem_nhds ⟨z, hzV, rfl⟩)).differentiableWithinAt
  · exact (hdiff_U'.differentiableAt
      ((e.isOpenMap U' hU'_open).mem_nhds ⟨z, ⟨hzU, hdz⟩, rfl⟩)).differentiableWithinAt

end StoilowTheorems

end Dynamics
