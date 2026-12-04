module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.ThinPlateSpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Planar Thin-Plate Spline Duchon Optimality and Triangle Error Bounds

Connects 2D thin-plate spline (TPS) interpolation (`RadialBasis.polyharmonicInterpolant 2 2 1`)
with `BL_2(E)` (`RadialBasis.isBeppoLevi_tps`) and the 2D Beppo–Levi–Zygmund embedding
(`MeasureTheory.beppoLeviRealRep_triangle_error_bound`) to derive Duchon's minimal-seminorm
property and the Beatson–Bui–Levesley / Powell local triangle error bound:

* **Duchon reproducing identity and minimal seminorm**: `RadialBasis.beppoLeviInner_tps_eq`,
  `RadialBasis.beppoLeviSeminormSq_eq_add_sub_tps`, `RadialBasis.beppoLeviSeminorm_sub_tps_le`.
* **Beatson–Bui–Levesley / Powell triangle error bound and witness**:
  `RadialBasis.tpsTriangleErrorConst`, `RadialBasis.tpsTriangleErrorConst_def`,
  `RadialBasis.tpsTriangleErrorConst_pos`, `RadialBasis.tps_triangle_error_bound`,
  `RadialBasis.tps_triangle_error_bound_of_continuous`,
  `RadialBasis.exists_tps_triangle_error_witness`.
-/

public section

noncomputable section

namespace RadialBasis

open Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Real SchwartzMap

/-! ### 1. Duchon Orthogonality and Minimal Seminorm -/

section DuchonOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma taylor_integral_remainder_Icc {γ : ℝ → ℂ} (hγ : ContDiff ℝ 2 γ) :
    γ 1 - γ 0 - deriv γ 0 = ∫ t in Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * deriv (deriv γ) t := by
  have hγ1 : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (u' := fun _ : ℝ ↦ (-1 : ℂ)) (v := deriv γ)
    (v' := deriv (deriv γ)) (fun t _ ↦ ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      ).ofReal_comp.congr_deriv (by simp))
    (fun t _ ↦ (hγ1.differentiable (by norm_num) t).hasDerivAt)
    intervalIntegrable_const ((hγ1.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
  have hint_d : ∫ t in (0 : ℝ)..1, (-1 : ℂ) * deriv γ t = -(γ 1 - γ 0) := by
    simp_rw [neg_one_mul, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hγ.differentiable (by norm_num) t).hasDerivAt)
      (hγ1.continuous.intervalIntegrable 0 1)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hibp, hint_d]
  simp; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_one_sub_mul_fourierChar_mul_hessian (v ξ : E) :
    (∫ t in Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * (𝐞 ⟪t • v, ξ⟫_ℝ : ℂ)) *
        TauCeti.hessianSymbol v v ξ =
      ((𝐞 ⟪v, ξ⟫_ℝ : ℂ) - 1 - ((2 * Real.pi * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) /
        (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [TauCeti.hessianSymbol_apply]
  by_cases ha : ⟪v, ξ⟫_ℝ = 0
  · simp [ha, show ⟪ξ, v⟫_ℝ = 0 by rwa [real_inner_comm], TauCeti.hessianSymbol_apply]
  let a : ℝ := ⟪v, ξ⟫_ℝ
  let φ : ℝ → ℂ := fun t ↦ Complex.exp ((2 * Real.pi * a : ℂ) * (t : ℂ) * Complex.I)
  have hφ_eq (t : ℝ) : (𝐞 (t * a) : ℂ) = φ t := by
    rw [Real.fourierChar_apply]; congr 1; push_cast; ring
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  have hd1 : deriv φ = fun t : ℝ ↦ (2 * Real.pi * a * Complex.I : ℂ) * φ t := funext fun t ↦
    ((((hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi * a : ℂ)).mul_const
      Complex.I).cexp.deriv).trans (by dsimp [φ]; ring)
  have hd2 : deriv (deriv φ) = fun t : ℝ ↦ -((2 * Real.pi * a : ℂ) ^ 2) * φ t := funext fun t ↦ by
    have hdφ : HasDerivAt φ ((2 * Real.pi * a * Complex.I : ℂ) * φ t) t :=
      congrFun hd1 t ▸ (hφ_cd.differentiable (by norm_num) t).hasDerivAt
    rw [hd1, (hdφ.const_mul _).deriv, ← mul_assoc]
    congr 1; linear_combination (2 * Real.pi * a : ℂ) ^ 2 * Complex.I_sq
  have hid' : φ 1 - φ 0 - deriv φ 0 =
      -((2 * Real.pi * a : ℂ) ^ 2) * ∫ t in Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * φ t := by
    rw [taylor_integral_remainder_Icc hφ_cd, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [congrFun hd2 t]; ring
  have hcoef : -((2 * Real.pi * a : ℂ) ^ 2) ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.2 ha)))
  have hint_val : ∫ t in Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * (𝐞 ⟪t • v, ξ⟫_ℝ : ℂ) =
      ((𝐞 a : ℂ) - 1 - ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) /
        (-((2 * Real.pi * a : ℂ) ^ 2)) := by
    rw [show (∫ t in Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * (𝐞 ⟪t • v, ξ⟫_ℝ : ℂ)) =
        ∫ t in Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * φ t from
      setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [real_inner_smul_left, hφ_eq t]]
    refine eq_div_of_mul_eq hcoef ?_
    rw [mul_comm, ← hid', congrFun hd1 0, ← hφ_eq 1, ← hφ_eq 0]; simp [a]
  rw [hint_val, TauCeti.hessianSymbol_apply, show ⟪ξ, v⟫_ℝ = a by rw [real_inner_comm]]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  have haC : (⟪v, ξ⟫_ℝ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  dsimp only [a]; push_cast; field_simp [hpi, hn, haC]

private lemma integrable_and_eq_beppoLeviLowFreq_sub_affine {u : 𝓢'(E, ℂ)}
    (hu : MeasureTheory.IsBeppoLevi 2 u) (v : E) :
    let W := MeasureTheory.beppoLeviLaplacianLp hu
    let F_lo : E → ℂ := fun ξ ↦ MeasureTheory.beppoLeviLowMultiplier ξ *
      (((𝐞 ⟪v, ξ⟫_ℝ : ℂ) - 1 - ((2 * Real.pi * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) /
        (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) * (𝓕 W : Lp ℂ 2 volume) ξ
    Integrable F_lo volume ∧
      MeasureTheory.beppoLeviLowFreq u v - MeasureTheory.beppoLeviLowFreq u 0 -
        fderiv ℝ (MeasureTheory.beppoLeviLowFreq u) 0 v = ∫ ξ : E, F_lo ξ := by
  intro W F_lo
  let g_lo := MeasureTheory.beppoLeviLowFreq u
  let γ : ℝ → ℂ := fun t ↦ g_lo (t • v)
  have hcd_lo := MeasureTheory.beppoLeviLowFreq_contDiff u
  have hγ_cd : ContDiff ℝ 2 γ := (hcd_lo.of_le (by norm_num)).comp (contDiff_id.smul contDiff_const)
  have hd1 : deriv γ = fun t : ℝ ↦ fderiv ℝ g_lo (t • v) v := funext fun t ↦
    ((hcd_lo.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const v)).deriv
  have hd2 (t : ℝ) : deriv (deriv γ) t = fderiv ℝ (fun y ↦ fderiv ℝ g_lo y v) (t • v) v := by
    have hcd1 : ContDiff ℝ ∞ fun y ↦ fderiv ℝ g_lo y v :=
      (hcd_lo.fderiv_right (by simp)).clm_apply contDiff_const
    rw [hd1]
    exact ((hcd1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const v)).deriv
  let F : ℝ → E → ℂ := fun t ξ ↦ ((1 - t : ℝ) : ℂ) *
    (𝐞 ⟪t • v, ξ⟫_ℝ • (MeasureTheory.beppoLeviLowMultiplier ξ * TauCeti.hessianSymbol v v ξ) •
      (𝓕 W : Lp ℂ 2 volume) ξ)
  let μprod : Measure (ℝ × E) := (volume.restrict (Icc (0 : ℝ) 1)).prod (volume : Measure E)
  have hξ_int : Integrable (fun ξ : E ↦ ‖MeasureTheory.beppoLeviLowMultiplier ξ *
      TauCeti.hessianSymbol v v ξ * (𝓕 W : Lp ℂ 2 volume) ξ‖) volume :=
    (memLp_one_iff_integrable.1 (((MeasureTheory.memLp_beppoLeviLowMultiplier_two.mul
      (TauCeti.memLp_hessianSymbol v v volume) : MemLp _ 2 volume)).smul (Lp.memLp (𝓕 W)))).norm
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) μprod := by
    have hfc : Continuous (fun s : ℝ ↦ (𝐞 s : ℂ)) := by simp_rw [Real.fourierChar_apply]; fun_prop
    refine (((((Complex.continuous_ofReal.comp ((continuous_const (y := (1 : ℝ))).sub
        continuous_id)).comp continuous_fst).aestronglyMeasurable).mul
      ((hfc.comp ((continuous_fst.smul (continuous_const (y := v))).inner
        continuous_snd)).aestronglyMeasurable.mul
        ((MeasureTheory.memLp_beppoLeviLowMultiplier_two.aestronglyMeasurable.mul
          (TauCeti.measurable_hessianSymbol v v).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable (𝓕 W))).comp_snd))).congr (.of_forall fun p ↦ ?_)
    dsimp only [F, Function.uncurry, Pi.mul_apply]; rw [Circle.smul_def]; simp [mul_assoc]
  have hF_int : Integrable (Function.uncurry F) μprod := by
    refine (Integrable.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hξ_int).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp1
    have h1t : ‖((1 - p.1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hp1.2)]; linarith [hp1.1]
    dsimp [Function.uncurry, F]; rw [norm_mul, Circle.norm_smul]
    simpa [one_mul, smul_eq_mul] using mul_le_mul_of_nonneg_right h1t (norm_nonneg
      (MeasureTheory.beppoLeviLowMultiplier p.2 * TauCeti.hessianSymbol v v p.2 *
        (𝓕 W : Lp ℂ 2 volume) p.2))
  have hF_eq : (fun ξ : E ↦ ∫ t in Icc (0 : ℝ) 1, F t ξ) = F_lo := funext fun ξ ↦ by
    have hfac (t : ℝ) : F t ξ = (MeasureTheory.beppoLeviLowMultiplier ξ * (𝓕 W : Lp ℂ 2 volume) ξ) *
        (((1 - t : ℝ) : ℂ) * (𝐞 ⟪t • v, ξ⟫_ℝ : ℂ) * TauCeti.hessianSymbol v v ξ) := by
      dsimp only [F]; rw [Circle.smul_def]; simp only [smul_eq_mul]; ring
    simp_rw [hfac, integral_const_mul, integral_mul_const,
      integral_one_sub_mul_fourierChar_mul_hessian v ξ]
    dsimp only [F_lo]; ring
  refine ⟨hF_eq ▸ hF_int.integral_prod_right, ?_⟩
  have heq_int : ∫ t in Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * deriv (deriv γ) t =
      ∫ t in Icc (0 : ℝ) 1, ∫ ξ : E, F t ξ := setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
    rw [hd2 t, MeasureTheory.beppoLeviLowFreq_lineDerivOp_two hu v v (t • v), integral_const_mul]
  rw [show g_lo v - g_lo 0 - fderiv ℝ g_lo 0 v = γ 1 - γ 0 - deriv γ 0 by simp [γ, hd1],
    taylor_integral_remainder_Icc hγ_cd, heq_int, integral_integral_swap hF_int, hF_eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_real_coeff_linear_eq_zero {ι : Type*} [Fintype ι] {x : ι → E} {c : ι → ℝ}
    (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℂ) : ∑ k, (c k : ℂ) * L (x k) = 0 := by
  rw [show ∑ k, (c k : ℂ) * L (x k) = L (∑ k, c k • x k) from by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [L.map_smul, Complex.real_smul],
    hc1, map_zero]

/-- **Duchon reproducing identity / orthogonality**: for every thin-plate spline `u_s` with
vanishing degree-1 polynomial moments and every `u ∈ BL_2(E)`,
`beppoLeviInner hu_s hu = 8 * Real.pi * ∑ k, c k * beppoLeviRep hdim hu (x k)`. -/
theorem beppoLeviInner_tps_eq (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι]
    (x : ι → E) (c : ι → ℝ) (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0)
    (L : E →L[ℝ] ℝ) (β₀ : ℝ) {u : 𝓢'(E, ℂ)} (hu : MeasureTheory.IsBeppoLevi 2 u) :
    MeasureTheory.beppoLeviInner (isBeppoLevi_tps hdim x c hc0 hc1 L β₀) hu =
      (8 * Real.pi : ℂ) * ∑ k, (c k : ℂ) * MeasureTheory.beppoLeviRep hdim hu (x k) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let hu_s := isBeppoLevi_tps hdim x c hc0 hc1 L β₀
  let W := MeasureTheory.beppoLeviLaplacianLp hu
  have hLHS : MeasureTheory.beppoLeviInner hu_s hu = (8 * Real.pi : ℂ) * ∫ ξ : E,
      ((∑ k, (c k : ℂ) * (𝐞 ⟪x k, ξ⟫_ℝ : ℂ)) / (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) *
        (𝓕 W : Lp ℂ 2 volume) ξ := by
    rw [MeasureTheory.beppoLeviInner_two_eq_inner_laplacian hu_s hu, ← Lp.inner_fourier_eq,
      L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ((fourier_beppoLeviLaplacianLp_tps_ae hdim x c hc0 hc1 L β₀).mono
      fun ξ hξ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply', hξ]
    have hstar (k : ι) : starRingEnd ℂ (𝐞 (-⟪x k, ξ⟫_ℝ) : ℂ) = 𝐞 ⟪x k, ξ⟫_ℝ := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      simp [Complex.conj_I, map_ofNat]
    simp only [map_div₀, map_mul, map_sum, map_neg, Complex.conj_ofReal, map_ofNat, hstar]; ring
  obtain ⟨L_u, c₀, hrep⟩ := MeasureTheory.beppoLeviRep_eq_low_add_high_add_affine hdim hu
  have hc0C : ∑ k, (c k : ℂ) = 0 := by exact_mod_cast hc0
  have h_aff : ∑ k, (c k : ℂ) * (L_u (x k) + c₀) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, sum_real_coeff_linear_eq_zero hc1 L_u,
      ← Finset.sum_mul, hc0C, zero_mul, add_zero]
  let F_lo (k : ι) (ξ : E) : ℂ := MeasureTheory.beppoLeviLowMultiplier ξ *
    (((𝐞 ⟪x k, ξ⟫_ℝ : ℂ) - 1 - ((2 * Real.pi * ⟪x k, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) /
      (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) * (𝓕 W : Lp ℂ 2 volume) ξ
  let F_hi (k : ι) (ξ : E) : ℂ :=
    (𝐞 ⟪x k, ξ⟫_ℝ : ℂ) * MeasureTheory.beppoLeviHighMultiplier ξ * (𝓕 W : Lp ℂ 2 volume) ξ
  have hlo_int (k : ι) : Integrable (fun ξ ↦ (c k : ℂ) * F_lo k ξ) volume :=
    (integrable_and_eq_beppoLeviLowFreq_sub_affine hu (x k)).1.const_mul (c k : ℂ)
  have hhi_int (k : ι) : Integrable (fun ξ ↦ (c k : ℂ) * F_hi k ξ) volume := by
    have hhi0 : Integrable (fun ξ : E ↦ MeasureTheory.beppoLeviHighMultiplier ξ •
        (𝓕 W : Lp ℂ 2 volume) ξ) volume := memLp_one_iff_integrable.1 <|
      (MeasureTheory.memLp_beppoLeviHighMultiplier_of_finrank_two hdim).smul (Lp.memLp (𝓕 W))
    refine (hhi0.norm.const_mul |c k|).mono' (((by simp_rw [Real.fourierChar_apply]; fun_prop :
        Continuous fun ξ : E ↦ (c k : ℂ) * (𝐞 ⟪x k, ξ⟫_ℝ : ℂ)).aestronglyMeasurable.mul
      hhi0.aestronglyMeasurable).congr (.of_forall fun ξ ↦ by
        dsimp only [F_hi, Pi.mul_apply]; simp [smul_eq_mul]; ring))
      (ae_of_all _ fun ξ ↦ by
        dsimp only [F_hi]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Circle.norm_coe,
          one_mul, ← norm_smul])
  have hlo_sum : ∑ k, (c k : ℂ) * MeasureTheory.beppoLeviLowFreq u (x k) =
      ∫ ξ : E, ∑ k, (c k : ℂ) * F_lo k ξ := by
    have h_lin : ∑ k, (c k : ℂ) * (MeasureTheory.beppoLeviLowFreq u 0 +
        fderiv ℝ (MeasureTheory.beppoLeviLowFreq u) 0 (x k)) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc0C, zero_mul, zero_add,
        sum_real_coeff_linear_eq_zero hc1 (fderiv ℝ (MeasureTheory.beppoLeviLowFreq u) 0)]
    have hterm (k : ι) : (c k : ℂ) * MeasureTheory.beppoLeviLowFreq u (x k) -
        (c k : ℂ) * (MeasureTheory.beppoLeviLowFreq u 0 +
          fderiv ℝ (MeasureTheory.beppoLeviLowFreq u) 0 (x k)) =
          ∫ ξ : E, (c k : ℂ) * F_lo k ξ := by
      rw [integral_const_mul, ← (integrable_and_eq_beppoLeviLowFreq_sub_affine hu (x k)).2]; ring
    rw [← sub_zero (∑ k, _), ← h_lin, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun k _ ↦ hterm k, ← integral_finsetSum _ fun k _ ↦ hlo_int k]
  have hhi_sum : ∑ k, (c k : ℂ) * MeasureTheory.beppoLeviHighFreq hu (x k) =
      ∫ ξ : E, ∑ k, (c k : ℂ) * F_hi k ξ := by
    have hterm (k : ι) : (c k : ℂ) * MeasureTheory.beppoLeviHighFreq hu (x k) =
        ∫ ξ : E, (c k : ℂ) * F_hi k ξ := by
      rw [MeasureTheory.beppoLeviHighFreq_eq_fourierInv, Real.fourierInv_eq, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp [F_hi]; rw [Circle.smul_def, smul_eq_mul, real_inner_comm ξ (x k)]; ring)
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← integral_finsetSum _ fun k _ ↦ hhi_int k]
  have hsum_rep : ∑ k, (c k : ℂ) * MeasureTheory.beppoLeviRep hdim hu (x k) = ∫ ξ : E,
      ((∑ k, (c k : ℂ) * (𝐞 ⟪x k, ξ⟫_ℝ : ℂ)) / (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) *
        (𝓕 W : Lp ℂ 2 volume) ξ := by
    have h1 (k) : (c k : ℂ) * MeasureTheory.beppoLeviRep hdim hu (x k) =
        ((c k : ℂ) * MeasureTheory.beppoLeviLowFreq u (x k) +
          (c k : ℂ) * MeasureTheory.beppoLeviHighFreq hu (x k)) +
          (c k : ℂ) * (L_u (x k) + c₀) := by rw [hrep]; ring
    simp_rw [h1, Finset.sum_add_distrib, h_aff, add_zero]
    rw [hlo_sum, hhi_sum, ← integral_add (integrable_finsetSum _ fun k _ ↦ hlo_int k)
      (integrable_finsetSum _ fun k _ ↦ hhi_int k)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    by_cases h0 : ξ = 0
    · subst h0; simp [F_lo, F_hi, MeasureTheory.beppoLeviHighMultiplier_zero]
    · have hc_in : ∑ k, (c k : ℂ) * ((2 * Real.pi * ⟪x k, ξ⟫_ℝ : ℝ) : ℂ) = 0 := by
        have h : ∑ k, c k * (2 * Real.pi * ⟪x k, ξ⟫_ℝ) = 2 * Real.pi * ⟪∑ k, c k • x k, ξ⟫_ℝ := by
          rw [sum_inner, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left]; ring
        rw [show ∑ k, (c k : ℂ) * ((2 * Real.pi * ⟪x k, ξ⟫_ℝ : ℝ) : ℂ) =
            ((∑ k, c k * (2 * Real.pi * ⟪x k, ξ⟫_ℝ) : ℝ) : ℂ) from by push_cast; rfl,
          h, hc1, inner_zero_left, mul_zero, Complex.ofReal_zero]
      have hnum : ∑ k, (c k : ℂ) *
          ((𝐞 ⟪x k, ξ⟫_ℝ : ℂ) - 1 - ((2 * Real.pi * ⟪x k, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) =
          ∑ k, (c k : ℂ) * (𝐞 ⟪x k, ξ⟫_ℝ : ℂ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc0C, zero_mul, sub_zero,
          ← mul_assoc, ← Finset.sum_mul, hc_in, zero_mul, sub_zero]
      have hden : (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast neg_ne_zero.2 (pow_ne_zero 2
          (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (norm_ne_zero_iff.2 h0)))
      have hhi_val : MeasureTheory.beppoLeviHighMultiplier ξ =
          (1 - MeasureTheory.beppoLeviLowMultiplier ξ) / (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) :=
        eq_div_of_mul_eq hden
          (by linear_combination MeasureTheory.beppoLeviLowMultiplier_add_mul_highMultiplier h0)
      calc ∑ k, (c k : ℂ) * F_lo k ξ + ∑ k, (c k : ℂ) * F_hi k ξ
          = MeasureTheory.beppoLeviLowMultiplier ξ *
              ((∑ k, (c k : ℂ) * (𝐞 ⟪x k, ξ⟫_ℝ : ℂ)) / (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) *
                (𝓕 W : Lp ℂ 2 volume) ξ + (1 - MeasureTheory.beppoLeviLowMultiplier ξ) *
              ((∑ k, (c k : ℂ) * (𝐞 ⟪x k, ξ⟫_ℝ : ℂ)) / (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) *
                (𝓕 W : Lp ℂ 2 volume) ξ := by
            congr 1
            · dsimp only [F_lo]; rw [← hnum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            · dsimp only [F_hi]; rw [hhi_val, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by ring
  rw [hLHS, hsum_rep]

private lemma beppoLeviSeminormSq_eq_add_sub_tps_of_rep (hdim : Module.finrank ℝ E = 2)
    {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (hc0 : ∑ k, c k = 0)
    (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℝ) (β₀ : ℝ) {u : 𝓢'(E, ℂ)}
    (hu : MeasureTheory.IsBeppoLevi 2 u)
    (hrep_k : ∀ k, MeasureTheory.beppoLeviRep hdim hu (x k) = (tpsEval x c L β₀ (x k) : ℂ)) :
    MeasureTheory.beppoLeviSeminormSq hu =
      MeasureTheory.beppoLeviSeminormSq (isBeppoLevi_tps hdim x c hc0 hc1 L β₀) +
        MeasureTheory.beppoLeviSeminormSq (hu.sub (isBeppoLevi_tps hdim x c hc0 hc1 L β₀)) := by
  let hu_s := isBeppoLevi_tps hdim x c hc0 hc1 L β₀
  let hu_diff := hu.sub hu_s
  have hvan (k : ι) : MeasureTheory.beppoLeviRep hdim hu_diff (x k) = 0 := by
    rw [MeasureTheory.beppoLeviRep_sub hdim hu hu_s, hrep_k k,
      ← MeasureTheory.ofReal_beppoLeviRealRep hdim hu_s (isRealDistr_tpsTemperedDistr x c L β₀),
      beppoLeviRealRep_tps hdim x c hc0 hc1 L β₀ (x k), sub_self]
  have horth : MeasureTheory.beppoLeviInner hu_s hu_diff = 0 := by
    rw [beppoLeviInner_tps_eq hdim x c hc0 hc1 L β₀ hu_diff]; simp [hvan]
  have hsq : MeasureTheory.beppoLeviSeminormSq hu =
      MeasureTheory.beppoLeviSeminormSq (hu_s.add hu_diff) := by congr 1; abel
  rw [hsq, MeasureTheory.beppoLeviSeminormSq_add hu_s hu_diff, horth]; simp

/-- **Pythagorean energy decomposition for TPS interpolation**: when a thin-plate spline `s`
interpolates `beppoLeviRealRep hdim hu` at every node `x k`, `|u|_{BL_2}² = |u_s|_{BL_2}² +
|u - u_s|_{BL_2}²`. -/
theorem beppoLeviSeminormSq_eq_add_sub_tps (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι]
    (x : ι → E) (c : ι → ℝ) (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℝ)
    (β₀ : ℝ) {u : 𝓢'(E, ℂ)} (hreal : TauCeti.IsRealDistr u) (hu : MeasureTheory.IsBeppoLevi 2 u)
    (hinterp : ∀ k, MeasureTheory.beppoLeviRealRep hdim hu (x k) = tpsEval x c L β₀ (x k)) :
    MeasureTheory.beppoLeviSeminormSq hu =
      MeasureTheory.beppoLeviSeminormSq (isBeppoLevi_tps hdim x c hc0 hc1 L β₀) +
        MeasureTheory.beppoLeviSeminormSq (hu.sub (isBeppoLevi_tps hdim x c hc0 hc1 L β₀)) :=
  beppoLeviSeminormSq_eq_add_sub_tps_of_rep hdim x c hc0 hc1 L β₀ hu fun k ↦ by
    rw [← MeasureTheory.ofReal_beppoLeviRealRep hdim hu hreal, hinterp k]

/-- **Duchon minimal-seminorm theorem**: the residual `u - u_s` of thin-plate spline
interpolation satisfies `|u - u_s|_{BL_2} ≤ |u|_{BL_2}`. -/
theorem beppoLeviSeminorm_sub_tps_le (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι]
    (x : ι → E) (c : ι → ℝ) (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℝ)
    (β₀ : ℝ) {u : 𝓢'(E, ℂ)} (hreal : TauCeti.IsRealDistr u) (hu : MeasureTheory.IsBeppoLevi 2 u)
    (hinterp : ∀ k, MeasureTheory.beppoLeviRealRep hdim hu (x k) = tpsEval x c L β₀ (x k)) :
    MeasureTheory.beppoLeviSeminorm (hu.sub (isBeppoLevi_tps hdim x c hc0 hc1 L β₀)) ≤
      MeasureTheory.beppoLeviSeminorm hu := by
  rw [MeasureTheory.beppoLeviSeminorm_def, MeasureTheory.beppoLeviSeminorm_def]
  exact Real.sqrt_le_sqrt (by
    linarith [beppoLeviSeminormSq_eq_add_sub_tps hdim x c hc0 hc1 L β₀ hreal hu hinterp,
      MeasureTheory.beppoLeviSeminormSq_nonneg (isBeppoLevi_tps hdim x c hc0 hc1 L β₀)])

end DuchonOptimality

/-! ### 2. Beatson–Bui–Levesley / Powell Triangle Error Bound and Witness -/

section TriangleError

/-- The universal positive planar thin-plate spline triangle error constant `√(π + 4 / π³)`. -/
def tpsTriangleErrorConst : ℝ := MeasureTheory.beppoLeviZygmundConst

/-- Definitional formula for `RadialBasis.tpsTriangleErrorConst`. -/
theorem tpsTriangleErrorConst_def :
    tpsTriangleErrorConst = MeasureTheory.beppoLeviZygmundConst := by rfl

/-- `tpsTriangleErrorConst` is strictly positive. -/
theorem tpsTriangleErrorConst_pos : 0 < tpsTriangleErrorConst :=
  MeasureTheory.beppoLeviZygmundConst_pos

private lemma principalLattice_finTwo_one_sum {M : Type*} [AddCommMonoid M]
    (g : MvPolynomial.PrincipalLattice 2 1 → M) :
    ∑ α : MvPolynomial.PrincipalLattice 2 1, g α =
      g ⟨0, by simp⟩ + g ⟨Pi.single 0 1, by simp⟩ + g ⟨Pi.single 1 1, by simp⟩ := by
  have huniv : (Finset.univ : Finset (MvPolynomial.PrincipalLattice 2 1)) =
      {⟨0, by simp⟩, ⟨Pi.single 0 1, by simp⟩, ⟨Pi.single 1 1, by simp⟩} := by
    ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h := α.2; rw [Fin.sum_univ_two] at h
    rcases Nat.eq_zero_or_pos (α.1 0) with h0 | h0 <;>
      rcases Nat.eq_zero_or_pos (α.1 1) with h1 | h1
    · left; ext j; fin_cases j <;> simp [h0, h1]
    · right; right; ext j; fin_cases j <;> simp [h0]; omega
    · right; left; ext j; fin_cases j <;> simp [h1]; omega
    · omega
  rw [huniv, Finset.sum_insert (by simp [Subtype.ext_iff, funext_iff]),
    Finset.sum_insert (by simp [Subtype.ext_iff, funext_iff]), Finset.sum_singleton, add_assoc]

private lemma tps_triangle_error_bound_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    (huni : IsPolyUnisolventOn 2 1 x) {u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hu : MeasureTheory.IsBeppoLevi 2 u) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf_eq : ∀ y, MeasureTheory.beppoLeviRealRep (by simp) hu y = f y)
    (hrep_k : ∀ k, MeasureTheory.beppoLeviRep (by simp) hu (x k) = (f (x k) : ℂ))
    (i₀ i₁ i₂ : ι) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ convexHull ℝ ({x i₀, x i₁, x i₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    |f z - polyharmonicInterpolant 2 2 1 x f z| ≤
      tpsTriangleErrorConst *
        max (dist (x i₀) (x i₁)) (max (dist (x i₁) (x i₂)) (dist (x i₀) (x i₂))) *
        MeasureTheory.beppoLeviSeminorm hu := by
  have hunit : IsUnit (phsSaddleMatrix 2 2 1 x) :=
    (isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (d := 2) (ℓ := 2) (deg := 1)
      (by norm_num) (by norm_num) hx).2 huni
  let c : ι → ℝ := fun i ↦ phsCoeffs 2 2 1 x f (Sum.inl i)
  let a : MvPolynomial.PrincipalLattice 2 1 → ℝ := fun α ↦ phsCoeffs 2 2 1 x f (Sum.inr α)
  let α₀ : MvPolynomial.PrincipalLattice 2 1 := ⟨0, by simp⟩
  let α₁ : MvPolynomial.PrincipalLattice 2 1 := ⟨Pi.single 0 1, by simp⟩
  let α₂ : MvPolynomial.PrincipalLattice 2 1 := ⟨Pi.single 1 1, by simp⟩
  have hc0 : ∑ i, c i = 0 := by
    simpa [c, α₀, euclideanMonomial_zero_index] using sum_phsCoeffs_mul_monomial_eq_zero hunit f α₀
  have hc1 : ∑ i, c i • x i = 0 := by
    ext j
    have hj : ∑ i, c i * x i j = 0 := by
      simpa [c, euclideanMonomial_single_one] using
        sum_phsCoeffs_mul_monomial_eq_zero hunit f ⟨Pi.single j 1, by simp⟩
    simp [Finset.sum_apply, smul_eq_mul, hj]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    a α₁ • EuclideanSpace.proj 0 + a α₂ • EuclideanSpace.proj 1
  let β₀ : ℝ := a α₀
  have hPf (y : EuclideanSpace ℝ (Fin 2)) :
      polyharmonicInterpolant 2 2 1 x f y = tpsEval x c L β₀ y := by
    rw [polyharmonicInterpolant_def, tpsEval_def, principalLattice_finTwo_one_sum]
    simp [β₀, L, α₀, α₁, α₂, thinPlateKernel_def, signedPolyharmonicKernel_def]; ring
  let hu_s := isBeppoLevi_tps (by simp) x c hc0 hc1 L β₀
  have hinterp (k : ι) : f (x k) = tpsEval x c L β₀ (x k) := by
    rw [← hPf (x k), polyharmonicInterpolant_node hunit f k]
  have hdiff_rep (y) : MeasureTheory.beppoLeviRealRep (by simp) (hu.sub hu_s) y =
      f y - polyharmonicInterpolant 2 2 1 x f y := by
    rw [MeasureTheory.beppoLeviRealRep_sub (by simp) hu hu_s y, hf_eq y,
      beppoLeviRealRep_tps (by simp) x c hc0 hc1 L β₀ y, hPf]
  have hbd := MeasureTheory.beppoLeviRealRep_triangle_error_bound (by simp) (hu.sub hu_s)
    (v₀ := x i₀) (v₁ := x i₁) (v₂ := x i₂) (z := z)
    (by rw [hdiff_rep, hPf, ← hinterp i₀, sub_self])
    (by rw [hdiff_rep, hPf, ← hinterp i₁, sub_self])
    (by rw [hdiff_rep, hPf, ← hinterp i₂, sub_self]) hz
  rw [hdiff_rep] at hbd
  have hmin : MeasureTheory.beppoLeviSeminorm (hu.sub hu_s) ≤
      MeasureTheory.beppoLeviSeminorm hu := by
    rw [MeasureTheory.beppoLeviSeminorm_def, MeasureTheory.beppoLeviSeminorm_def]
    exact Real.sqrt_le_sqrt (by
      linarith [beppoLeviSeminormSq_eq_add_sub_tps_of_rep (by simp) x c hc0 hc1 L β₀ hu
        (fun k ↦ by rw [hrep_k k, hinterp k]), MeasureTheory.beppoLeviSeminormSq_nonneg hu_s])
  have hconst_nn : 0 ≤ tpsTriangleErrorConst *
      max (dist (x i₀) (x i₁)) (max (dist (x i₁) (x i₂)) (dist (x i₀) (x i₂))) :=
    mul_nonneg tpsTriangleErrorConst_pos.le (le_max_of_le_left dist_nonneg)
  exact hbd.trans (by
    simpa [tpsTriangleErrorConst_def] using mul_le_mul_of_nonneg_left hmin hconst_nn)

/-- **Beatson–Bui–Levesley / Powell local triangle error bound for 2D thin-plate splines**:
for any injective unisolvent planar node set `x`, real-valued `u ∈ BL_2(ℝ²)` with canonical
representative `f = beppoLeviRealRep u`, and polyharmonic spline interpolant `P_f =
polyharmonicInterpolant 2 2 1 x f`, the pointwise interpolation error on every triangle
`convexHull ℝ {x i₀, x i₁, x i₂}` satisfies
`|f z - P_f z| ≤ tpsTriangleErrorConst * h_tri * |u|_{BL_2}`. -/
theorem tps_triangle_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    (huni : IsPolyUnisolventOn 2 1 x) {u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hreal : TauCeti.IsRealDistr u) (hu : MeasureTheory.IsBeppoLevi 2 u) (i₀ i₁ i₂ : ι)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ convexHull ℝ ({x i₀, x i₁, x i₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    let f := MeasureTheory.beppoLeviRealRep (by simp) hu
    |f z - polyharmonicInterpolant 2 2 1 x f z| ≤
      tpsTriangleErrorConst *
        max (dist (x i₀) (x i₁)) (max (dist (x i₁) (x i₂)) (dist (x i₀) (x i₂))) *
        MeasureTheory.beppoLeviSeminorm hu :=
  tps_triangle_error_bound_aux hx huni hu _ (fun _ ↦ rfl)
    (fun k ↦ (MeasureTheory.ofReal_beppoLeviRealRep (by simp) hu hreal (x k)).symm) i₀ i₁ i₂ hz

/-- Specialization of `RadialBasis.tps_triangle_error_bound` when the distribution `u ∈ BL_2(ℝ²)`
is represented by a continuous real-valued function `g : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
theorem tps_triangle_error_bound_of_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    (huni : IsPolyUnisolventOn 2 1 x) {u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hu : MeasureTheory.IsBeppoLevi 2 u) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g)
    (huf : TemperedDistribution.toDistributionLM u =
      Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (fun y ↦ (g y : ℂ)) volume ⊤)
    (i₀ i₁ i₂ : ι) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ convexHull ℝ ({x i₀, x i₁, x i₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    |g z - polyharmonicInterpolant 2 2 1 x g z| ≤
      tpsTriangleErrorConst *
        max (dist (x i₀) (x i₁)) (max (dist (x i₁) (x i₂)) (dist (x i₀) (x i₂))) *
        MeasureTheory.beppoLeviSeminorm hu :=
  tps_triangle_error_bound_aux hx huni hu g
    (fun y ↦ MeasureTheory.beppoLeviRealRep_eq_of_continuous (by simp) hu hg huf y)
    (fun k ↦ MeasureTheory.beppoLeviRep_eq_of_continuous (by simp) hu
      (Complex.continuous_ofReal.comp hg) huf (x k))
    i₀ i₁ i₂ hz

/-- **Non-vacuous planar thin-plate spline triangle error witness**: on `EuclideanSpace ℝ (Fin 2)`,
the non-collinear triangle `(0, 0), (1, 0), (0, 1)` is injective and `IsPolyUnisolventOn 2 1`, and
for the Gaussian `g(z) = exp(-π ‖z‖²)` in `BL_2` (`0 < |g|_{BL_2}`), the TPS interpolation error
bound holds nontrivially on the convex hull of the three vertices. -/
theorem exists_tps_triangle_error_witness :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))
      (hu : MeasureTheory.IsBeppoLevi 2 u)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      Function.Injective x ∧ IsPolyUnisolventOn 2 1 x ∧
        0 < MeasureTheory.beppoLeviSeminorm hu ∧
        (∀ y, g y = Real.exp (-Real.pi * ‖y‖ ^ 2)) ∧
        ∀ z ∈ convexHull ℝ ({x 0, x 1, x 2} : Set (EuclideanSpace ℝ (Fin 2))),
          |g z - polyharmonicInterpolant 2 2 1 x g z| ≤
            tpsTriangleErrorConst *
              max (dist (x 0) (x 1)) (max (dist (x 1) (x 2)) (dist (x 0) (x 2))) *
              MeasureTheory.beppoLeviSeminorm hu := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![0, EuclideanSpace.single (0 : Fin 2) 1, EuclideanSpace.single (1 : Fin 2) 1]
  have hx : Function.Injective x := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; solve | simp [x] at h0)
      | (exfalso; solve | simp [x] at h1)
  have huni : IsPolyUnisolventOn 2 1 x := by
    intro p hp hvan
    let a := (euclideanPolyBasis 2 1).repr ⟨p, hp⟩
    have hrep (z) : p z =
        ∑ α : MvPolynomial.PrincipalLattice 2 1, a α * euclideanMonomial 2 α.1 z := by
      have hs := congrArg (fun q : euclideanPolySubspace 2 1 ↦
        (q : EuclideanSpace ℝ (Fin 2) → ℝ) z) ((euclideanPolyBasis 2 1).sum_repr ⟨p, hp⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        coe_euclideanPolyBasis, smul_eq_mul] at hs
      exact hs.symm
    have ha₀ : a ⟨0, by simp⟩ = 0 := by
      simpa [x, principalLattice_finTwo_one_sum] using (hrep (x 0)).symm.trans (hvan 0)
    have ha₁ : a ⟨Pi.single 0 1, by simp⟩ = 0 := by
      have h1 := (hrep (x 1)).symm.trans (hvan 1)
      rw [principalLattice_finTwo_one_sum] at h1; simpa [x, ha₀] using h1
    have ha₂ : a ⟨Pi.single 1 1, by simp⟩ = 0 := by
      have h2 := (hrep (x 2)).symm.trans (hvan 2)
      rw [principalLattice_finTwo_one_sum] at h2; simpa [x, ha₀] using h2
    ext z; rw [hrep z, principalLattice_finTwo_one_sum, ha₀, ha₁, ha₂]; simp
  obtain ⟨φ, hreal, hu, hu_pos, hφ_rep⟩ := MeasureTheory.exists_beppoLeviRealRep_pos_finTwo
  refine ⟨x, (φ : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)), hu,
    MeasureTheory.beppoLeviRealRep (by simp) hu, hx, huni, hu_pos, hφ_rep,
    fun z hz ↦ tps_triangle_error_bound hx huni hreal hu 0 1 2 hz⟩

end TriangleError

end RadialBasis

end
