module

public import PaperLib.Analysis.Fourier.PaleyWienerHankel.BoundedSymbol
public import PaperLib.Analysis.Fourier.PaleyWienerHankel.Distributional

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Distributional Symbol Equivalence, Nehari Duality Bound, and Witnesses

On a finite-dimensional real inner product space `E` with Lebesgue measure and a frequency domain
`Ω ⊆ E`, this module proves:

1. `DistFourierEqOn`: distributional Fourier agreement of `L^∞` symbols on an open set `U`.
2. `paleyWienerHankel_eq_of_distFourierEqOn`: symbols agreeing distributionally on
   `interior Ω + interior Ω` induce the same bounded-symbol Hankel operator on `PW(Ω)` for convex
   `Ω`.
3. `norm_integral_fourier_mul_star_le_of_distFourierEqOn`: Nehari duality bound for Schwartz
   functions with `tsupport (𝓕 f) ⊆ interior Ω + interior Ω`.
4. Separating non-vacuity witnesses (`exists_paleyWienerHankel_ball_ne_zero` and
   `exists_not_isPaleyWienerHankel_ball`).

## Main declarations

* `MeasureTheory.Lp.DistFourierEqOn`, `MeasureTheory.Lp.distFourierEqOn_def`
* `MeasureTheory.Lp.paleyWienerHankel_eq_of_distFourierEqOn`
* `MeasureTheory.Lp.norm_integral_fourier_mul_star_le_of_distFourierEqOn`
* `MeasureTheory.Lp.exists_paleyWienerHankel_ball_ne_zero`,
  `MeasureTheory.Lp.exists_not_isPaleyWienerHankel_ball`
-/

public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace
  LineDeriv NNReal Pointwise RealInnerProductSpace SchwartzMap Topology

namespace MeasureTheory
namespace Lp

section NehariDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two `L^∞` symbols `φ, ψ` **agree distributionally on `U`** if `∫ 𝓕 w · φ = ∫ 𝓕 w · ψ` for
every test function `w ∈ 𝓓(U, ℂ)`. -/
@[expose] def DistFourierEqOn (U : Opens E) (φ ψ : Lp ℂ ∞ (volume : Measure E)) : Prop :=
  ∀ w : 𝓓(U, ℂ), ∫ t : E, 𝓕 (w : E → ℂ) t * φ t = ∫ t : E, 𝓕 (w : E → ℂ) t * ψ t

theorem distFourierEqOn_def (U : Opens E) (φ ψ : Lp ℂ ∞ (volume : Measure E)) :
    DistFourierEqOn U φ ψ ↔
      ∀ w : 𝓓(U, ℂ), ∫ t : E, 𝓕 (w : E → ℂ) t * φ t = ∫ t : E, 𝓕 (w : E → ℂ) t * ψ t := Iff.rfl

/-- Symbols agreeing distributionally on `interior Ω + interior Ω` induce the same Hankel
operator on `PW(Ω)` for convex `Ω`. -/
theorem paleyWienerHankel_eq_of_distFourierEqOn {Ω : Set E} (hΩ : Convex ℝ Ω)
    {φ ψ : Lp ℂ ∞ (volume : Measure E)}
    (h : DistFourierEqOn ⟨interior Ω + interior Ω, isOpen_interior.add_left⟩ φ ψ) :
    paleyWienerHankel Ω φ = paleyWienerHankel Ω ψ := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  have hd := denseRange_pwOfTestFunc hΩ
  have heq : ∀ u v : 𝓓(intOpen Ω, ℂ),
      ⟪pwOfTestFunc (U := intOpen Ω) interior_subset v,
          paleyWienerHankel Ω φ (pwOfTestFunc (U := intOpen Ω) interior_subset u)⟫_ℂ =
        ⟪pwOfTestFunc (U := intOpen Ω) interior_subset v,
          paleyWienerHankel Ω ψ (pwOfTestFunc (U := intOpen Ω) interior_subset u)⟫_ℂ :=
    fun u v ↦ by
      rw [inner_paleyWienerHankel_pwOfTestFunc, inner_paleyWienerHankel_pwOfTestFunc]
      exact h (testConv (starTest v) u)
  have h1 (u : 𝓓(intOpen Ω, ℂ)) :
      paleyWienerHankel Ω φ (pwOfTestFunc (U := intOpen Ω) interior_subset u) =
        paleyWienerHankel Ω ψ (pwOfTestFunc (U := intOpen Ω) interior_subset u) :=
    ext_inner_left ℂ fun g' ↦ congrFun (hd.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const) (funext fun v ↦ heq u v)) g'
  exact congrArg (⟪g, ·⟫_ℂ) (congrFun (hd.equalizer (paleyWienerHankel Ω φ).continuous
    (paleyWienerHankel Ω ψ).continuous (funext h1)) f)

/-- **Nehari duality bound:** for any Schwartz function `f : 𝓢(E, ℂ)` with
`tsupport (𝓕 f) ⊆ interior Ω + interior Ω`, any `φ : 𝓢(E, ℂ)`, and any `ψ ∈ L^∞(E, ℂ)`
agreeing distributionally with `φ` on `interior Ω + interior Ω`,
`‖∫ x, 𝓕 f x * star (𝓕 φ x)‖ ≤ (∫ t, ‖f t‖) * ‖ψ‖`. -/
theorem norm_integral_fourier_mul_star_le_of_distFourierEqOn {Ω : Set E}
    (f φ : 𝓢(E, ℂ)) (hsupp : tsupport (𝓕 (f : E → ℂ)) ⊆ interior Ω + interior Ω)
    (ψ : Lp ℂ ∞ (volume : Measure E))
    (h : DistFourierEqOn ⟨interior Ω + interior Ω, isOpen_interior.add_left⟩
      (φ.toLp ∞ volume) ψ) :
    ‖∫ x : E, 𝓕 (f : E → ℂ) x * star (𝓕 (φ : E → ℂ) x)‖ ≤ (∫ t : E, ‖f t‖) * ‖ψ‖ := by
  let U : Opens E := ⟨interior Ω + interior Ω, isOpen_interior.add_left⟩
  let g : 𝓢(E, ℂ) := (𝓕 f).postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hg_supp : tsupport (g : E → ℂ) ⊆ (U : Set E) := by
    have hsu : Function.support (g : E → ℂ) = Function.support (𝓕 (f : E → ℂ)) := by
      ext x; simp [g, SchwartzMap.fourier_coe]
    change tsupport (g : E → ℂ) ⊆ interior Ω + interior Ω; rw [tsupport, hsu]; exact hsupp
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχ : (⇑χ).HasTemperateGrowth := χ.hasCompactSupport.hasTemperateGrowth χ.contDiff
  have hχN (N : ℕ) : (fun ξ ↦ (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (hχ.comp (((2 : ℝ) ^ N)⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
  let wS (N : ℕ) : 𝓢(E, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)) g
  let w (N : ℕ) : 𝓓(U, ℂ) :=
    ⟨wS N, (wS N).smooth',
      HasCompactSupport.of_support_subset_isCompact
        (χ.hasCompactSupport.comp_smul
          (inv_ne_zero (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)))).isCompact
        fun ξ hξ ↦ by
          by_contra hnot; apply hξ
          dsimp only [wS]
          rw [SchwartzMap.smulLeftCLM_apply_apply (hχN N)]
          rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot hm), Complex.ofReal_zero, zero_smul],
      (by
        have hcoe : (wS N : E → ℂ) = fun ξ ↦ (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) • g ξ :=
          funext fun ξ ↦ SchwartzMap.smulLeftCLM_apply_apply (hχN N) g ξ
        rw [hcoe]; exact (tsupport_smul_subset_right _ _).trans hg_supp)⟩
  have htend_L1 : Tendsto (fun N : ℕ ↦ (𝓕 (wS N)).toLp 1 volume) atTop
      (𝓝 ((𝓕 g).toLp 1 volume)) :=
    (SchwartzMap.toLpCLM ℂ ℂ 1 volume).continuous.tendsto _ |>.comp
      ((FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)).continuous.tendsto _ |>.comp
        (SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow χ g))
  have hint_fn (η : Lp ℂ ∞ (volume : Measure E)) (u : Lp ℂ 1 (volume : Measure E)) :
      Integrable (fun t : E ↦ u t * η t) volume :=
    ((L1.integrable_coeFn u).bdd_mul (Lp.aestronglyMeasurable η)
      (Lp.ae_norm_le_norm_top η)).congr (.of_forall fun t ↦ mul_comm _ _)
  have hint_cont (η : Lp ℂ ∞ (volume : Measure E)) :
      Continuous (fun u : Lp ℂ 1 (volume : Measure E) ↦ ∫ t : E, u t * η t) := by
    let T : Lp ℂ 1 (volume : Measure E) →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun u ↦ ∫ t : E, u t * η t
        map_add' := fun u₁ u₂ ↦
          (integral_congr_ae ((Lp.coeFn_add u₁ u₂).mono fun t ht ↦ by
            rw [ht, Pi.add_apply, add_mul])).trans
            (integral_add (hint_fn η u₁) (hint_fn η u₂))
        map_smul' := fun c u ↦
          (integral_congr_ae ((Lp.coeFn_smul c u).mono fun t ht ↦ by
            rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc])).trans
            (integral_const_mul c _) }
      ‖η‖ fun u ↦ by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom : ∀ᵐ t ∂volume, ‖u t * η t‖ ≤ ‖η‖ * ‖u t‖ :=
          (Lp.ae_norm_le_norm_top η).mono fun t ht ↦ by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
        refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((L1.integrable_coeFn u).norm.const_mul ‖η‖) hdom).trans_eq ?_
        rw [integral_const_mul, L1.norm_eq_integral_norm]
    exact T.continuous
  have hlim_eq : ∫ t : E, 𝓕 (g : E → ℂ) t * (φ.toLp ∞ volume) t =
      ∫ t : E, 𝓕 (g : E → ℂ) t * ψ t := by
    have hL' : Tendsto (fun N : ℕ ↦ ∫ t : E, 𝓕 (w N : E → ℂ) t * (φ.toLp ∞ volume) t)
        atTop (𝓝 (∫ t : E, 𝓕 (g : E → ℂ) t * (φ.toLp ∞ volume) t)) :=
      ((hint_cont (φ.toLp ∞ volume)).continuousAt.tendsto.comp htend_L1 |>.congr fun N ↦
        integral_congr_ae (((𝓕 (wS N)).coeFn_toLp 1 volume).mono fun t ht ↦ by
          dsimp only [Function.comp_apply]; rw [ht, SchwartzMap.fourier_coe]; rfl)).trans_eq
        (congrArg 𝓝 <| integral_congr_ae (((𝓕 g).coeFn_toLp 1 volume).mono fun t ht ↦ by
          dsimp only; rw [ht, SchwartzMap.fourier_coe]))
    have hR' : Tendsto (fun N : ℕ ↦ ∫ t : E, 𝓕 (w N : E → ℂ) t * ψ t)
        atTop (𝓝 (∫ t : E, 𝓕 (g : E → ℂ) t * ψ t)) :=
      ((hint_cont ψ).continuousAt.tendsto.comp htend_L1 |>.congr fun N ↦
        integral_congr_ae (((𝓕 (wS N)).coeFn_toLp 1 volume).mono fun t ht ↦ by
          dsimp only [Function.comp_apply]; rw [ht, SchwartzMap.fourier_coe]; rfl)).trans_eq
        (congrArg 𝓝 <| integral_congr_ae (((𝓕 g).coeFn_toLp 1 volume).mono fun t ht ↦ by
          dsimp only; rw [ht, SchwartzMap.fourier_coe]))
    exact tendsto_nhds_unique (hL'.congr fun N ↦ h (w N)) hR'
  have hFg (t : E) : 𝓕 (g : E → ℂ) t = star (f t) := by
    rw [Real.fourier_eq, show (g : E → ℂ) = fun x ↦ star ((𝓕 f : 𝓢(E, ℂ)) x) from rfl]
    calc ∫ x : E, 𝐞 (-inner ℝ x t) • star ((𝓕 f : 𝓢(E, ℂ)) x)
        = star (∫ x : E, star (𝐞 (-inner ℝ x t) • star ((𝓕 f : 𝓢(E, ℂ)) x))) := by
          rw [RCLike.star_def, integral_conj, starRingEnd_self_apply]
      _ = star (𝓕⁻ (𝓕 f : 𝓢(E, ℂ)) t) := by
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; congr 1
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ← Complex.exp_conj,
            Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      _ = star (f t) := by rw [FourierTransform.fourierInv_fourier_eq]
  have hparseval : (∫ t : E, star (f t) * (φ.toLp ∞ volume) t) =
      star (∫ x : E, 𝓕 (f : E → ℂ) x * star (𝓕 (φ : E → ℂ) x)) := by
    have h1 : (∫ t : E, star (f t) * (φ.toLp ∞ volume) t) =
        ⟪f.toLp 2 volume, φ.toLp 2 volume⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [f.coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume, φ.coeFn_toLp ∞ volume]
        with t h1 h2 h3
      rw [RCLike.inner_apply, ← RCLike.star_def, h1, h2, h3, mul_comm]
    have h2 : ⟪f.toLp 2 volume, φ.toLp 2 volume⟫_ℂ =
        ∫ x : E, star (𝓕 (f : E → ℂ) x) * 𝓕 (φ : E → ℂ) x := by
      rw [← Lp.inner_fourier_eq, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
        L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(𝓕 f).coeFn_toLp 2 volume, (𝓕 φ).coeFn_toLp 2 volume] with x hx1 hx2
      rw [RCLike.inner_apply, ← RCLike.star_def, hx1, hx2, SchwartzMap.fourier_coe,
        SchwartzMap.fourier_coe, mul_comm]
    rw [h1, h2, RCLike.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun x ↦ by simp)
  simp_rw [hFg] at hlim_eq; rw [hparseval] at hlim_eq
  calc ‖∫ x : E, 𝓕 (f : E → ℂ) x * star (𝓕 (φ : E → ℂ) x)‖
      = ‖star (∫ x : E, 𝓕 (f : E → ℂ) x * star (𝓕 (φ : E → ℂ) x))‖ := (norm_star _).symm
    _ = ‖∫ t : E, star (f t) * ψ t‖ := congrArg norm hlim_eq
    _ ≤ ∫ t : E, ‖star (f t) * ψ t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : E, ‖f t‖ * ‖ψ‖ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((f.integrable (μ := volume)).norm.mul_const ‖ψ‖) ?_
        filter_upwards [Lp.ae_norm_le_norm_top ψ] with t ht
        rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = (∫ t : E, ‖f t‖) * ‖ψ‖ := integral_mul_const _ _

end NehariDuality

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On the open unit ball `Metric.ball 0 1`, the constant symbol `1` gives a nonzero bounded-symbol
Hankel operator `paleyWienerHankel (Metric.ball 0 1) 1 ≠ 0`. -/
theorem exists_paleyWienerHankel_ball_ne_zero :
    ∃ ψ : Lp ℂ ∞ (volume : Measure E),
      paleyWienerHankel (Metric.ball (0 : E) 1) ψ ≠ 0 := by
  obtain ⟨f, hf_ne, hf_mem⟩ := exists_ne_zero_lp_isPaleyWienerOn_ball (0 : E) one_pos
  let ψ : Lp ℂ ∞ (volume : Measure E) := (memLp_top_const (1 : ℂ)).toLp _
  refine ⟨ψ, fun h0 ↦ hf_ne ?_⟩
  have hF0 := coeFn_fourier_reflectLp f
  have hrefl_mem : reflectLp f ∈ paleyWienerSubmodule (Metric.ball (0 : E) 1) := by
    rw [mem_paleyWienerSubmodule, isPaleyWienerOn_iff]
    filter_upwards [hF0,
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
        (isPaleyWienerOn_iff.mp hf_mem)] with ξ h1 h2 hnot
    exact h1.trans (h2 (by simpa [mem_ball_zero_iff, norm_neg] using hnot))
  have h1 : (paleyWienerHankel (Metric.ball (0 : E) 1) ψ
      ⟨f, mem_paleyWienerSubmodule.mpr hf_mem⟩ : Lp ℂ 2 volume) = reflectLp f := by
    rw [coe_paleyWienerHankel_apply]
    have hmul : Lp.multiplicationOperator ψ (reflectLp f) = reflectLp f := by
      refine Lp.ext ?_
      filter_upwards [Lp.multiplicationOperator_ae ψ (reflectLp f),
        (memLp_top_const (1 : ℂ)).coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2, smul_eq_mul, one_mul]
    rw [paleyWienerProj_def, ← Lp.multiplicationOperator_apply, hmul,
      Submodule.starProjection_eq_self_iff.mpr hrefl_mem]
  have h2 := congrArg (fun (T : paleyWienerSubmodule (Metric.ball (0 : E) 1) →L[ℂ]
      paleyWienerSubmodule (Metric.ball (0 : E) 1)) ↦
    (T ⟨f, mem_paleyWienerSubmodule.mpr hf_mem⟩).1) h0
  rw [h1, zero_apply, ZeroMemClass.coe_zero] at h2
  exact reflectLp.injective (h2.trans (map_zero reflectLp).symm)

private lemma integral_lineDeriv_eq_zero_complex' {U : Opens E} (Φ : 𝓓(U, ℂ)) (e : E) :
    ∫ x : E, lineDeriv ℝ (Φ : E → ℂ) x e ∂volume = 0 := by
  let Φre := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM Φ
  let Φim := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM Φ
  have hsplit (x : E) : lineDeriv ℝ (Φ : E → ℂ) x e =
      Complex.ofRealCLM (lineDeriv ℝ (Φre : E → ℝ) x e) +
        Complex.I * Complex.ofRealCLM (lineDeriv ℝ (Φim : E → ℝ) x e) := by
    have hdiff :=
      ((Φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x).hasFDerivAt
    have h1 := ((Complex.reCLM.hasFDerivAt.comp x hdiff).hasLineDerivAt e).lineDeriv
    have h2 := ((Complex.imCLM.hasFDerivAt.comp x hdiff).hasLineDerivAt e).lineDeriv
    have hre : lineDeriv ℝ (Φre : E → ℝ) x e = Complex.reCLM (lineDeriv ℝ (Φ : E → ℂ) x e) := by
      change lineDeriv ℝ (Complex.reCLM ∘ ⇑Φ) x e = _
      rw [h1, comp_apply, (hdiff.hasLineDerivAt e).lineDeriv]
    have him : lineDeriv ℝ (Φim : E → ℝ) x e = Complex.imCLM (lineDeriv ℝ (Φ : E → ℂ) x e) := by
      change lineDeriv ℝ (Complex.imCLM ∘ ⇑Φ) x e = _
      rw [h2, comp_apply, (hdiff.hasLineDerivAt e).lineDeriv]
    rw [hre, him]; simp only [Complex.ofRealCLM_apply]
    exact ((Complex.re_add_im _).symm).trans (by simp [mul_comm Complex.I])
  have hint (Ψ : 𝓓(U, ℝ)) : Integrable (fun x : E ↦ lineDeriv ℝ (Ψ : E → ℝ) x e) volume :=
    ((TestFunction.lineDerivCLM ℝ e Ψ).continuous.integrable_of_hasCompactSupport
      (TestFunction.lineDerivCLM ℝ e Ψ).hasCompactSupport).congr
      (.of_forall fun x ↦ by
        rw [← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivOp_apply])
  simp_rw [hsplit]
  rw [integral_add (Complex.ofRealCLM.integrable_comp (hint Φre))
    ((Complex.ofRealCLM.integrable_comp (hint Φim)).const_mul Complex.I)]
  simp only [Complex.ofRealCLM_apply, integral_complex_ofReal, integral_const_mul,
    TestFunction.integral_lineDeriv_eq_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- When `Nontrivial E`, the identity operator on `PW(Metric.ball 0 1)` is bounded but NOT a
Hankel operator. -/
theorem exists_not_isPaleyWienerHankel_ball [Nontrivial E] :
    ∃ H : paleyWienerSubmodule (Metric.ball (0 : E) 1) →L[ℂ]
        paleyWienerSubmodule (Metric.ball (0 : E) 1),
      ¬ IsPaleyWienerHankel (Metric.ball (0 : E) 1) H := by
  refine ⟨ContinuousLinearMap.id ℂ _, fun hH ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let Ω : Set E := Metric.ball (0 : E) 1
  have hderiv := (isPaleyWienerHankel_iff_forall_lineDeriv (convex_ball (0 : E) 1) _).mp hH
  have hibp (u v : 𝓓(intOpen Ω, ℂ)) :
      ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} v),
          pwOfTestFunc (U := intOpen Ω) interior_subset u⟫_ℂ =
        -⟪pwOfTestFunc (U := intOpen Ω) interior_subset v,
          pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u)⟫_ℂ := by
    have hL : ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} v),
          pwOfTestFunc (U := intOpen Ω) interior_subset u⟫_ℂ =
        ∫ x : E, star (∂_{e} v x) * u x := by
      rw [Submodule.coe_inner, ← Lp.inner_fourier_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [fourier_pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} v),
        fourier_pwOfTestFunc (U := intOpen Ω) interior_subset u] with x hx1 hx2
      rw [RCLike.inner_apply, ← RCLike.star_def, hx1, hx2, mul_comm]
    have hR : ⟪pwOfTestFunc (U := intOpen Ω) interior_subset v,
          pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u)⟫_ℂ =
        ∫ x : E, star (v x) * ∂_{e} u x := by
      rw [Submodule.coe_inner, ← Lp.inner_fourier_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [fourier_pwOfTestFunc (U := intOpen Ω) interior_subset v,
        fourier_pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u)] with x hx1 hx2
      rw [RCLike.inner_apply, ← RCLike.star_def, hx1, hx2, mul_comm]
    let Φ : 𝓓(intOpen Ω, ℂ) := ⟨fun x ↦ star (v x) * u x,
      (starTest v).contDiff.mul u.contDiff, u.hasCompactSupport.mul_left,
      tsupport_mul_subset_right.trans u.tsupport_subset⟩
    have hderiv_Φ (x : E) :
        lineDeriv ℝ (Φ : E → ℂ) x e = star (∂_{e} v x) * u x + star (v x) * ∂_{e} u x := by
      have h1 := (((starTest v).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero x).hasFDerivAt
      have h2 := ((u.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero x).hasFDerivAt
      have hmul := ((h1.mul h2).hasLineDerivAt e).lineDeriv
      have hv' : (fderiv ℝ (starTest v : E → ℂ) x) e = star (∂_{e} v x) := by
        rw [← (h1.hasLineDerivAt e).lineDeriv, ← TestFunction.lineDerivOp_apply,
          ← starTest_lineDerivOp, starTest_apply]
      have hu' : (fderiv ℝ (u : E → ℂ) x) e = ∂_{e} u x := by
        rw [← (h2.hasLineDerivAt e).lineDeriv, ← TestFunction.lineDerivOp_apply]
      change lineDeriv ℝ (⇑(starTest v) * ⇑u) x e = _
      rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hv', hu',
        starTest_apply]
      ring
    have hint1 : Integrable (fun x : E ↦ star (∂_{e} v x) * u x) volume :=
      ((starTest (∂_{e} v)).continuous.mul u.continuous).integrable_of_hasCompactSupport
        u.hasCompactSupport.mul_left
    have hint2 : Integrable (fun x : E ↦ star (v x) * ∂_{e} u x) volume :=
      ((starTest v).continuous.mul (∂_{e} u).continuous).integrable_of_hasCompactSupport
        (∂_{e} u).hasCompactSupport.mul_left
    have h0 := integral_lineDeriv_eq_zero_complex' Φ e
    simp_rw [hderiv_Φ] at h0; rw [integral_add hint1 hint2] at h0
    rw [hL, hR]; exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨uR, _, _, huR_int⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤)
    (μ := (volume : Measure E)) Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
    (by rw [coe_intOpen, Metric.isOpen_ball.interior_eq])
  let u : 𝓓(intOpen Ω, ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM uR
  have hzero := hderiv u (∂_{e} u) e
  rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hibp u (∂_{e} u)] at hzero
  have hnorm0 : pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u) = 0 := by
    have h_add :
        ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u),
            pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u)⟫_ℂ +
          ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u),
            pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u)⟫_ℂ = 0 :=
      (neg_eq_iff_add_eq_zero).mp hzero
    have h_mul : (2 : ℂ) * ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u),
        pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u)⟫_ℂ = 0 := by
      rw [two_mul]; exact h_add
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp h_mul).resolve_left two_ne_zero)
  have hae0 : ((∂_{e} u : 𝓓(intOpen Ω, ℂ)) : E → ℂ) =ᵐ[volume] 0 := by
    have h0 : TestFunction.ambientToLp 2 (volume : Measure E) (∂_{e} u) = 0 := by
      have h1 : 𝓕⁻ (TestFunction.ambientToLp 2 (volume : Measure E) (∂_{e} u)) = 0 := by
        rw [← coe_pwOfTestFunc (U := intOpen Ω) interior_subset, hnorm0, ZeroMemClass.coe_zero]
      have h2 := congrArg 𝓕 h1
      rwa [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_zero] at h2
    have hc := TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure E)) (∂_{e} u)
    rw [h0] at hc
    exact hc.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  have heq0 : ∀ x : E, ∂_{e} uR x = 0 := fun x ↦ by
    have hpt : ((∂_{e} u : 𝓓(intOpen Ω, ℂ)) : E → ℂ) = 0 :=
      (Continuous.ae_eq_iff_eq volume (∂_{e} u).continuous continuous_zero).mp hae0
    have h1 : TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (∂_{e} uR) = ∂_{e} u := by
      simp only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ]
      exact (TestFunction.lineDerivCLM_postcompCLM Complex.ofRealCLM e uR).symm
    have h2 := congrFun (congrArg (fun f : 𝓓(intOpen Ω, ℂ) ↦ (f : E → ℂ)) h1) x
    rw [hpt] at h2
    exact Complex.ofReal_eq_zero.mp h2
  have huR_zero (x : E) : uR x = 0 := by
    have hderiv_t (t : ℝ) : HasDerivAt (fun s : ℝ ↦ uR (x + s • e)) 0 t := by
      have hfd := (((uR.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero (x + t • e)).hasFDerivAt.comp t
          ((hasFDerivAt_id t).smul_const e |>.const_add x)).hasDerivAt
      have hval : (fderiv ℝ (uR : E → ℝ) (x + t • e)) e = 0 := by
        rw [← (((uR.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
          one_ne_zero (x + t • e)).hasFDerivAt.hasLineDerivAt e).lineDeriv,
          ← TestFunction.lineDerivOp_apply, heq0]
      change HasDerivAt (fun s : ℝ ↦ uR (x + s • e)) _ t at hfd
      simpa [hval] using hfd
    obtain ⟨R, hR⟩ := uR.hasCompactSupport.isBounded.subset_closedBall (0 : E)
    set t : ℝ := (max R 0 + ‖x‖ + 1) / ‖e‖
    have ht_norm : R < ‖x + t • e‖ := by
      have hte : ‖t • e‖ = max R 0 + ‖x‖ + 1 := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (by positivity) (norm_pos_iff.mpr he)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
      linarith [norm_sub_le (x + t • e) x, le_max_left R 0, show ‖x + t • e - x‖ = ‖t • e‖ by
        rw [add_sub_cancel_left]]
    have hconst : uR (x + t • e) = uR (x + (0 : ℝ) • e) :=
      is_const_of_deriv_eq_zero (fun s ↦ (hderiv_t s).differentiableAt)
        (fun s ↦ (hderiv_t s).deriv) t 0
    have hnot : x + t • e ∉ Function.support (uR : E → ℝ) := fun hm ↦
      ht_norm.not_ge (mem_closedBall_zero_iff.mp (hR (subset_tsupport _ hm)))
    rw [zero_smul, add_zero, Function.notMem_support.mp hnot] at hconst
    exact hconst.symm
  simp [huR_zero] at huR_int

end Witnesses

end Lp
end MeasureTheory
