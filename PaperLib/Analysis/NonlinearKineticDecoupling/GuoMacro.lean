module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPhaseTame

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Torus Poincaré Inequality, Macroscopic Moments, and Hypocoercive Energy Estimates

1. Torus Poincaré inequality (`torus_poincare_zero_mean`) for zero-mean smooth functions on
   $\mathbb{T}^d$.
2. Macroscopic coordinates $(a, b, c)$ of `guoMacroProj`, 13-moment dual test functions,
   Gaussian moment identities, and the torus Korn inequality for $d \ge 2$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Torus Poincaré Inequality -/

section TorusPoincare

private lemma mFourier_toUnitAddTorus_single_macro {d : ℕ} (m : Fin d → ℤ) (j : Fin d)
    (s : ℝ) :
    UnitAddTorus.mFourier m (toUnitAddTorus (s • EuclideanSpace.single j 1)) =
      fourier (m j) (s : UnitAddCircle) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  have hprod := Finset.prod_mul_prod_compl ({j} : Finset (Fin d))
    (fun i ↦ fourier (m i) ((toUnitAddTorus (s • EuclideanSpace.single j 1)) i))
  rw [Finset.prod_singleton] at hprod
  have hcompl : ∏ i ∈ ({j} : Finset (Fin d))ᶜ,
      fourier (m i) ((toUnitAddTorus (s • EuclideanSpace.single j 1)) i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ j := by simpa using hi
    have h0 : (toUnitAddTorus (s • EuclideanSpace.single j 1)) i = (0 : UnitAddCircle) := by
      rw [toUnitAddTorus_apply]; simp [hne]
    rw [h0, fourier_eval_zero]
  rw [← hprod, hcompl, mul_one]
  have hj : (toUnitAddTorus (s • EuclideanSpace.single j 1)) j = (s : UnitAddCircle) := by
    rw [toUnitAddTorus_apply]; simp
  rw [hj]

private lemma mFourier_add_eq_macro {d : ℕ} (m : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier m (x + y) =
      UnitAddTorus.mFourier m x * UnitAddTorus.mFourier m y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, _root_.fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma mFourierCoeff_torusOnlyDeriv_macro {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀, ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (j : Fin d) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ (torusOnlyDeriv j φ x : ℂ)) m =
      (2 * π * Complex.I * (m j : ℂ)) *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m := by
  let h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x _ ↦ φ x
  have hh : IsPhaseSmooth d 1 h := fun x₀ ↦ (hφ x₀).comp contDiff_fst
  have hφ_cont : Continuous φ :=
    hh.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
  have hφ'_cont : Continuous (torusOnlyDeriv j φ) :=
    (hh.torusDeriv_smooth j).continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
  let F : ℝ → UnitAddTorus (Fin d) → ℂ := fun s x ↦
    UnitAddTorus.mFourier (-m) x *
      (φ (x + toUnitAddTorus (s • EuclideanSpace.single j 1)) : ℂ)
  let F' : ℝ → UnitAddTorus (Fin d) → ℂ := fun s x ↦
    UnitAddTorus.mFourier (-m) x *
      (torusOnlyDeriv j φ (x + toUnitAddTorus (s • EuclideanSpace.single j 1)) : ℂ)
  have hK_comp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ
      (Set.univ : Set (UnitAddTorus (Fin d)))) :=
    (isCompact_closedBall 0 1).prod isCompact_univ
  have hF'_cont : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦ F' q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-m) q.2) :=
      (UnitAddTorus.mFourier (-m)).continuous.comp continuous_snd
    have h2 : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦
        (torusOnlyDeriv j φ
          (q.2 + toUnitAddTorus (q.1 • EuclideanSpace.single j 1)) : ℂ)) :=
      Complex.continuous_ofReal.comp (hφ'_cont.comp (continuous_snd.add
        (continuous_toUnitAddTorus.comp (continuous_fst.smul continuous_const))))
    exact h1.mul h2
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    .of_forall fun s ↦ by
      have hc : Continuous (F s) := ((UnitAddTorus.mFourier (-m)).continuous).mul
        (Complex.continuous_ofReal.comp (hφ_cont.comp (continuous_id.add continuous_const)))
      exact hc.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    have hc : Continuous (F 0) := ((UnitAddTorus.mFourier (-m)).continuous).mul
      (Complex.continuous_ofReal.comp (hφ_cont.comp (continuous_id.add continuous_const)))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1, ‖F' s x‖ ≤ C :=
    .of_forall fun x s hs ↦ hC (s, x) ⟨hs, Set.mem_univ x⟩
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1,
      HasDerivAt (F · x) (F' s x) s := .of_forall fun x s _ ↦ by
    have hd_real : HasDerivAt
        (fun r : ℝ ↦ φ (x + toUnitAddTorus (r • EuclideanSpace.single j 1)))
        (torusOnlyDeriv j φ (x + toUnitAddTorus (s • EuclideanSpace.single j 1))) s :=
      hh.hasDerivAt_torus j x 0 s
    exact (hd_real.ofReal_comp).const_mul (UnitAddTorus.mFourier (-m) x)
  have hderiv_lhs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds 0 one_pos) hF_meas hF_int hF'_meas hbound
    (integrable_const C) hdiff).2
  have hshift_int : ∀ s : ℝ, (∫ x : UnitAddTorus (Fin d), F s x) =
      fourier (m j) (s : UnitAddCircle) *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m := by
    intro s
    let y₀ : UnitAddTorus (Fin d) := toUnitAddTorus (s • EuclideanSpace.single j 1)
    have htrans := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (fun y : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-m) (y - y₀) * (φ y : ℂ)) y₀
    have heq_f : (fun x : UnitAddTorus (Fin d) ↦ F s x) =
        fun x ↦ UnitAddTorus.mFourier (-m) ((x + y₀) - y₀) * (φ (x + y₀) : ℂ) := by
      ext x; simp [F, y₀, add_sub_cancel_right]
    rw [heq_f, htrans]
    have hfac : ∀ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-m) (y - y₀) * (φ y : ℂ) =
        fourier (m j) (s : UnitAddCircle) • (UnitAddTorus.mFourier (-m) y * (φ y : ℂ)) := by
      intro y
      rw [sub_eq_add_neg, mFourier_add_eq_macro, ← toUnitAddTorus_neg, ← neg_smul,
        mFourier_toUnitAddTorus_single_macro, Pi.neg_apply, fourier_coe_apply, fourier_coe_apply,
        Int.cast_neg, Complex.ofReal_neg, smul_eq_mul]
      have hexp : Complex.exp (2 * ↑π * Complex.I * -↑(m j) * -↑s / ↑(1 : ℝ)) =
          Complex.exp (2 * ↑π * Complex.I * ↑(m j) * ↑s / ↑(1 : ℝ)) := by ring_nf
      rw [hexp]; ring
    simp_rw [hfac, integral_smul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      smul_eq_mul]
  have hderiv_rhs : HasDerivAt
      (fun s : ℝ ↦ fourier (m j) (s : UnitAddCircle) *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m)
      ((2 * π * Complex.I * (m j : ℂ)) *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m) 0 := by
    have hf := hasDerivAt_fourier (1 : ℝ) (m j) 0
    have hsim : (2 * ↑π * Complex.I * ↑(m j) / ((1 : ℝ) : ℂ) *
        fourier (m j) ((0 : ℝ) : AddCircle (1 : ℝ))) = 2 * ↑π * Complex.I * ↑(m j) := by
      rw [AddCircle.coe_zero, fourier_eval_zero, mul_one, Complex.ofReal_one, div_one]
    rw [hsim] at hf
    exact hf.mul_const _
  have heq_fun : (fun s : ℝ ↦ ∫ x : UnitAddTorus (Fin d), F s x) =
      fun s : ℝ ↦ fourier (m j) (s : UnitAddCircle) *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m := funext hshift_int
  rw [heq_fun] at hderiv_lhs
  have huniq := hderiv_lhs.unique hderiv_rhs
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simpa [F', smul_eq_mul] using huniq

/-- Torus Poincaré inequality: every $C^1$ function $\varphi : \mathbb{T}^d \to \mathbb{R}$
with mean zero satisfies
$\int_{\mathbb{T}^d} \varphi^2 \le (4\pi^2)^{-1} \sum_j \int_{\mathbb{T}^d}
(\partial_{x_j}\varphi)^2$. -/
theorem torus_poincare_zero_mean {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀, ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (hmean : (∫ y : UnitAddTorus (Fin d), φ y) = 0) :
    (∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) ≤
      (4 * π ^ 2)⁻¹ *
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), (torusOnlyDeriv j φ y) ^ 2 := by
  have hsm : IsPhaseSmooth d 1 (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ φ y) :=
    fun x₀ ↦ (hφ x₀).comp contDiff_fst
  have hφ_cont : Continuous φ :=
    hsm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
  let φC : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun y ↦ (φ y : ℂ), Complex.continuous_ofReal.comp hφ_cont⟩
  let μH : Measure (UnitAddTorus (Fin d)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let φL2 : Lp ℂ 2 μH := φC.toLp 2 μH ℂ
  have hparseval_0 : HasSum (fun m : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2)
      (∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) := by
    have hp := UnitAddTorus.hasSum_sq_mFourierCoeff φL2
    have hcoeff : (fun m : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (⇑φL2) m‖ ^ 2) =
        fun m ↦ ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2 := by
      ext m
      have hc : UnitAddTorus.mFourierCoeff (⇑φL2) m = UnitAddTorus.mFourierCoeff φC m := by
        simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]
        refine integral_congr_ae ?_
        have hae : (⇑φL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] φC := by
          rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
          exact φC.coeFn_toLp μH
        filter_upwards [hae] with y hy; rw [hy]
      rw [hc]
    have hint_eq : (∫ y : UnitAddTorus (Fin d), ‖φL2 y‖ ^ 2 ∂μH) =
        ∫ y : UnitAddTorus (Fin d), (φ y) ^ 2 := by
      have h1 : (∫ y : UnitAddTorus (Fin d), ‖φL2 y‖ ^ 2 ∂μH) =
          ∫ y : UnitAddTorus (Fin d), (φ y) ^ 2 ∂μH := by
        have hae_μH : (⇑φL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[μH] φC := φC.coeFn_toLp μH
        refine integral_congr_ae ?_
        filter_upwards [hae_μH] with y hy
        rw [hy]
        change ‖(φ y : ℂ)‖ ^ 2 = (φ y) ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      dsimp only [μH]
      rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    rw [hcoeff] at hp
    exact hint_eq ▸ hp
  have hparseval_j : ∀ j : Fin d,
      HasSum (fun m : Fin d → ℤ ↦
          (4 * π ^ 2 * (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2)
        (∫ y : UnitAddTorus (Fin d), (torusOnlyDeriv j φ y) ^ 2) := fun j ↦ by
    have hj_sm : IsPhaseSmooth d 0
        (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ torusOnlyDeriv j φ y) :=
      hsm.torusDeriv_smooth j
    have hj_cont : Continuous (torusOnlyDeriv j φ) :=
      hj_sm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
    let ψC : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨fun y ↦ (torusOnlyDeriv j φ y : ℂ), Complex.continuous_ofReal.comp hj_cont⟩
    let ψL2 : Lp ℂ 2 μH := ψC.toLp 2 μH ℂ
    have hp := UnitAddTorus.hasSum_sq_mFourierCoeff ψL2
    have hcoeff : (fun m : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (⇑ψL2) m‖ ^ 2) =
        fun m ↦ (4 * π ^ 2 * (m j : ℝ) ^ 2) *
          ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2 := by
      ext m
      have hc : UnitAddTorus.mFourierCoeff (⇑ψL2) m = UnitAddTorus.mFourierCoeff ψC m := by
        simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]
        refine integral_congr_ae ?_
        have hae : (⇑ψL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] ψC := by
          rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
          exact ψC.coeFn_toLp μH
        filter_upwards [hae] with y hy; rw [hy]
      rw [hc]
      change ‖UnitAddTorus.mFourierCoeff (fun x ↦ (torusOnlyDeriv j φ x : ℂ)) m‖ ^ 2 = _
      rw [mFourierCoeff_torusOnlyDeriv_macro hφ j m, norm_mul, mul_pow]
      have hnorm_c : ‖(2 : ℂ) * ↑π * Complex.I * ↑(m j)‖ = |2 * π * (m j : ℝ)| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs,
          abs_of_nonneg Real.pi_pos.le, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
      rw [hnorm_c, sq_abs]
      have hφC_eq : UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m =
          UnitAddTorus.mFourierCoeff φC m := rfl
      rw [hφC_eq]
      ring
    have hint_eq : (∫ y : UnitAddTorus (Fin d), ‖ψL2 y‖ ^ 2 ∂μH) =
        ∫ y : UnitAddTorus (Fin d), (torusOnlyDeriv j φ y) ^ 2 := by
      have h1 : (∫ y : UnitAddTorus (Fin d), ‖ψL2 y‖ ^ 2 ∂μH) =
          ∫ y : UnitAddTorus (Fin d), (torusOnlyDeriv j φ y) ^ 2 ∂μH := by
        have hae_μH : (⇑ψL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[μH] ψC := ψC.coeFn_toLp μH
        refine integral_congr_ae ?_
        filter_upwards [hae_μH] with y hy
        rw [hy]
        change ‖(torusOnlyDeriv j φ y : ℂ)‖ ^ 2 = (torusOnlyDeriv j φ y) ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      dsimp only [μH]
      rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    rw [hcoeff] at hp
    exact hint_eq ▸ hp
  have hc0 : UnitAddTorus.mFourierCoeff φC 0 = 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hmf0 : ∀ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-0) y = 1 := fun y ↦ by
      simp [UnitAddTorus.mFourier]
    simp_rw [hmf0, one_smul]
    change (∫ y : UnitAddTorus (Fin d), Complex.ofRealCLM (φ y)) = 0
    rw [Complex.ofRealCLM.integral_comp_comm
      (hφ_cont.integrable_of_hasCompactSupport (.of_compactSpace _)), hmean, map_zero]
  have hsum_rhs : HasSum (fun m : Fin d → ℤ ↦
        (4 * π ^ 2)⁻¹ * ∑ j : Fin d,
          (4 * π ^ 2 * (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2)
      ((4 * π ^ 2)⁻¹ *
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), (torusOnlyDeriv j φ y) ^ 2) :=
    (hasSum_sum fun j _ ↦ hparseval_j j).mul_left _
  rw [← hparseval_0.tsum_eq, ← hsum_rhs.tsum_eq]
  refine hparseval_0.summable.tsum_le_tsum (fun m ↦ ?_) hsum_rhs.summable
  by_cases hm0 : m = 0
  · subst hm0; simp [hc0]
  · obtain ⟨j, hj⟩ : ∃ j : Fin d, m j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm0 (funext hall)
    have h1 : (1 : ℝ) ≤ (m j : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |m j| := Int.one_le_abs hj
      have hr : (1 : ℝ) ≤ |(m j : ℝ)| := by exact_mod_cast habs
      have hsq := pow_le_pow_left₀ zero_le_one hr 2
      simpa [sq_abs] using hsq
    have h4pi : 0 < 4 * π ^ 2 := by positivity
    have hsingle : ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2 ≤
        (4 * π ^ 2)⁻¹ *
          ((4 * π ^ 2 * (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2) := by
      calc ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2
          = ((4 * π ^ 2)⁻¹ * (4 * π ^ 2)) * 1 *
              ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2 := by
            rw [inv_mul_cancel₀ h4pi.ne', one_mul, one_mul]
        _ ≤ ((4 * π ^ 2)⁻¹ * (4 * π ^ 2)) * (m j : ℝ) ^ 2 *
              ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2 := by
            gcongr
        _ = (4 * π ^ 2)⁻¹ *
              ((4 * π ^ 2 * (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2) := by
            ring
    refine hsingle.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h4pi.le))
    exact Finset.single_le_sum
      (f := fun k : Fin d ↦
        (4 * π ^ 2 * (m k : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2)
      (fun k _ ↦ by positivity) (Finset.mem_univ j)

end TorusPoincare

/-! ### Section 2: Macroscopic Coordinates, Moments, and Korn Inequality -/

section MacroscopicMoments

lemma measurePreserving_lie_macro {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving U volume volume := by
  let e :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.toHomeomorph.toMeasurableEquiv
  have hmp₁ : MeasurePreserving e.symm volume volume :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).measurePreserving_repr_symm
  have hmp₂ :=
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).map U).measurePreserving_repr_symm
  have hcomp : ⇑((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).map U).repr.symm =
      U ∘ e.symm := by
    ext x i
    change U (((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.symm) x) i = _
    simp [e]
  have h1' : MeasurePreserving (U ∘ e.symm) volume volume := by
    rw [← hcomp]; exact hmp₂
  simpa [Function.comp_def, e] using h1'.comp hmp₁.symm

/-- Isometric reflection flipping coordinate `i` in $\mathbb{R}^d$. -/
noncomputable def flipCoordEquivMacro {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)
  invFun v := WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)
  left_inv v := by ext k; dsimp; split_ifs <;> simp
  right_inv v := by ext k; dsimp; split_ifs <;> simp
  map_add' u v := by
    ext k
    change (if k = i then -(u k + v k) else u k + v k) =
      (if k = i then -u k else u k) + (if k = i then -v k else v k)
    split_ifs <;> ring
  map_smul' c v := by
    ext k
    change (if k = i then -(c * v k) else c * v k) = c * (if k = i then -v k else v k)
    split_ifs <;> ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |if k = i then -v k else v k| ^ 2 = |v k| ^ 2
    split_ifs <;> simp

/-- Isometric coordinate swap between indices `i` and `j` in $\mathbb{R}^d$. -/
noncomputable def swapCoordEquivMacro {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 (fun k ↦ v (Equiv.swap i j k))
  invFun v := WithLp.toLp 2 (fun k ↦ v (Equiv.swap i j k))
  left_inv v := by ext k; simp
  right_inv v := by ext k; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun _ ↦ rfl

private noncomputable def rot45EquivMacro {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 fun k ↦
    if k = i then (v i + v j) / √2 else if k = j then (v i - v j) / √2 else v k
  invFun v := WithLp.toLp 2 fun k ↦
    if k = i then (v i + v j) / √2 else if k = j then (v i - v j) / √2 else v k
  left_inv v := by
    ext k; dsimp
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij.symm]
      rw [show (v k + v j) / √2 + (v k - v j) / √2 = 2 * v k / √2 by ring,
        div_div, Real.mul_self_sqrt (by norm_num)]
      ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, hki]
        rw [show (v i + v k) / √2 - (v i - v k) / √2 = 2 * v k / √2 by ring,
          div_div, Real.mul_self_sqrt (by norm_num)]
        ring
      · simp [hki, hkj]
  right_inv v := by
    ext k; dsimp
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij.symm]
      rw [show (v k + v j) / √2 + (v k - v j) / √2 = 2 * v k / √2 by ring,
        div_div, Real.mul_self_sqrt (by norm_num)]
      ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, hki]
        rw [show (v i + v k) / √2 - (v i - v k) / √2 = 2 * v k / √2 by ring,
          div_div, Real.mul_self_sqrt (by norm_num)]
        ring
      · simp [hki, hkj]
  map_add' u v := by
    ext k
    change (if k = i then ((u i + v i) + (u j + v j)) / √2
        else if k = j then ((u i + v i) - (u j + v j)) / √2 else u k + v k) =
      (if k = i then (u i + u j) / √2 else if k = j then (u i - u j) / √2 else u k) +
        (if k = i then (v i + v j) / √2 else if k = j then (v i - v j) / √2 else v k)
    split_ifs <;> ring
  map_smul' c v := by
    ext k
    change (if k = i then (c * v i + c * v j) / √2
        else if k = j then (c * v i - c * v j) / √2 else c * v k) =
      c * (if k = i then (v i + v j) / √2 else if k = j then (v i - v j) / √2 else v k)
    split_ifs <;> ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let s : Finset (Fin d) := {i, j}
    rw [← Finset.sum_sdiff (Finset.subset_univ s)]
    symm
    rw [← Finset.sum_sdiff (Finset.subset_univ s)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := fun h ↦ by simp [s, h] at hk
      have hkj : k ≠ j := fun h ↦ by simp [s, h] at hk
      change |v k| ^ 2 = |if k = i then _ else if k = j then _ else v k| ^ 2
      simp [hki, hkj]
    · simp only [s, Finset.sum_pair hij, Real.norm_eq_abs, sq_abs]
      have hUi : (WithLp.toLp 2 (fun k ↦ if k = i then (v i + v j) / √2
          else if k = j then (v i - v j) / √2 else v k)) i = (v i + v j) / √2 := by simp
      have hUj : (WithLp.toLp 2 (fun k ↦ if k = i then (v i + v j) / √2
          else if k = j then (v i - v j) / √2 else v k)) j = (v i - v j) / √2 := by
        simp [hij.symm]
      change v i ^ 2 + v j ^ 2 = ((WithLp.toLp 2 (fun k ↦ if k = i then (v i + v j) / √2
          else if k = j then (v i - v j) / √2 else v k)) i) ^ 2 +
        ((WithLp.toLp 2 (fun k ↦ if k = i then (v i + v j) / √2
          else if k = j then (v i - v j) / √2 else v k)) j) ^ 2
      rw [hUi, hUj, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

lemma integrable_finset_sum_macro {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t' hb ih' =>
    have hb' := hf b (Finset.mem_insert_self b t')
    have ht' := ih' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (hb'.add ht').congr (.of_forall fun x ↦ by simp [Finset.sum_insert hb])

lemma integral_finset_sum_macro {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_macro s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma integral_coord_sq_norm_sq_standardMaxwellian (d : ℕ) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v) =
      (d : ℝ) + 2 := by
  have hsame : ∀ k : Fin d,
      (∫ v : EuclideanSpace ℝ (Fin d), v k ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v) =
        ∫ v : EuclideanSpace ℝ (Fin d),
          v i ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v := fun k ↦ by
    let U := swapCoordEquivMacro k i
    have hmp := measurePreserving_lie_macro U
    have heq : (fun v ↦ (U v) k ^ 2 * ‖U v‖ ^ 2 * standardMaxwellian d (U v)) =
        fun v ↦ v i ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v := funext fun v ↦ by
      have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply, U.norm_map]
      have hUk : (U v) k = v i := by
        change v (Equiv.swap k i k) = v i; rw [Equiv.swap_apply_left]
      rw [hUk, U.norm_map, hM]
    rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun v ↦ v k ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v), heq]
  have hint_k : ∀ k : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v k ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v) volume := fun k ↦
    integrable_poly_mul_standardMaxwellian 2 (C := 1)
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.pow_const 2).mul
        (continuous_norm.measurable.pow_const 2)) fun v ↦ by
      have hle : |v k| ≤ ‖v‖ := PiLp.norm_apply_le v k
      have hsq : v k ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs (v k)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      calc v k ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hsum : (∑ k : Fin d,
        ∫ v : EuclideanSpace ℝ (Fin d), v k ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v) =
      ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 4 * standardMaxwellian d v := by
    rw [← integral_finset_sum_macro Finset.univ fun k _ ↦ hint_k k]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hsq : ∑ k : Fin d, v k ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsq]; ring
  simp_rw [hsame] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_norm_pow_four_standardMaxwellian] at hsum
  have hdi : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  exact mul_left_cancel₀ hdi (by linarith)

lemma integral_coord_sq_mul_coord_sq_standardMaxwellian {d : ℕ} (hd : 2 ≤ d)
    {i j : Fin d} (hij : i ≠ j) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v j ^ 2 * standardMaxwellian d v) = 1 ∧
    (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 4 * standardMaxwellian d v) = 3 := by
  have hsame : ∀ k : Fin d, k ≠ i →
      (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v k ^ 2 * standardMaxwellian d v) =
        ∫ v : EuclideanSpace ℝ (Fin d),
          v i ^ 2 * v j ^ 2 * standardMaxwellian d v := fun k hki ↦ by
    let U := swapCoordEquivMacro j k
    have hmp := measurePreserving_lie_macro U
    have heq : (fun v ↦ (U v) i ^ 2 * (U v) k ^ 2 * standardMaxwellian d (U v)) =
        fun v ↦ v i ^ 2 * v j ^ 2 * standardMaxwellian d v := funext fun v ↦ by
      have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply, U.norm_map]
      have hUi : (U v) i = v i := by
        change v (Equiv.swap j k i) = v i
        rw [Equiv.swap_apply_of_ne_of_ne hij hki.symm]
      have hUk : (U v) k = v j := by
        change v (Equiv.swap j k k) = v j; rw [Equiv.swap_apply_right]
      rw [hUi, hUk, hM]
    rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun v ↦ v i ^ 2 * v k ^ 2 * standardMaxwellian d v), heq]
  have hint_ik : ∀ k : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v i ^ 2 * v k ^ 2 * standardMaxwellian d v) volume := fun k ↦
    integrable_poly_mul_standardMaxwellian 2 (C := 1)
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.pow_const 2).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.pow_const 2)) fun v ↦ by
      have h1 : v i ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v i) 2
      have h2 : v k ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs (v k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v k) 2
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      calc v i ^ 2 * v k ^ 2 ≤ ‖v‖ ^ 2 * ‖v‖ ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hodd_i3j : (∫ v : EuclideanSpace ℝ (Fin d),
      v i ^ 3 * v j * standardMaxwellian d v) = 0 := by
    let U := flipCoordEquivMacro j
    have hmp := measurePreserving_lie_macro U
    have hint := hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun v ↦ v i ^ 3 * v j * standardMaxwellian d v)
    have heq : (fun v ↦ (U v) i ^ 3 * (U v) j * standardMaxwellian d (U v)) =
        fun v ↦ -(v i ^ 3 * v j * standardMaxwellian d v) := funext fun v ↦ by
      have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply, U.norm_map]
      have hUi : (U v) i = v i := by
        change (if i = j then -v i else v i) = v i; simp [hij]
      have hUj : (U v) j = -v j := by
        change (if j = j then -v j else v j) = -v j; simp
      rw [hUi, hUj, hM]; ring
    rw [heq, integral_neg] at hint; linarith
  have hodd_ij3 : (∫ v : EuclideanSpace ℝ (Fin d),
      v i * v j ^ 3 * standardMaxwellian d v) = 0 := by
    let U := flipCoordEquivMacro i
    have hmp := measurePreserving_lie_macro U
    have hint := hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun v ↦ v i * v j ^ 3 * standardMaxwellian d v)
    have heq : (fun v ↦ (U v) i * (U v) j ^ 3 * standardMaxwellian d (U v)) =
        fun v ↦ -(v i * v j ^ 3 * standardMaxwellian d v) := funext fun v ↦ by
      have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply, U.norm_map]
      have hUi : (U v) i = -v i := by
        change (if i = i then -v i else v i) = -v i; simp
      have hUj : (U v) j = v j := by
        change (if j = i then -v j else v j) = v j; simp [hij.symm]
      rw [hUi, hUj, hM]; ring
    rw [heq, integral_neg] at hint; linarith
  have hsame_4 : (∫ v : EuclideanSpace ℝ (Fin d), v j ^ 4 * standardMaxwellian d v) =
      ∫ v : EuclideanSpace ℝ (Fin d), v i ^ 4 * standardMaxwellian d v := by
    let U := swapCoordEquivMacro j i
    have hmp := measurePreserving_lie_macro U
    have heq : (fun v ↦ (U v) j ^ 4 * standardMaxwellian d (U v)) =
        fun v ↦ v i ^ 4 * standardMaxwellian d v := funext fun v ↦ by
      have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply, U.norm_map]
      have hUj : (U v) j = v i := by
        change v (Equiv.swap j i j) = v i; rw [Equiv.swap_apply_left]
      rw [hUj, hM]
    rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun v ↦ v j ^ 4 * standardMaxwellian d v), heq]
  have hint_4i : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v i ^ 4 * standardMaxwellian d v) volume :=
    (hint_ik i).congr (.of_forall fun v ↦ by ring)
  have hint_4j : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v j ^ 4 * standardMaxwellian d v) volume :=
    integrable_poly_mul_standardMaxwellian 2 (C := 1)
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.pow_const 4) fun v ↦ by
      have h : v j ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs (v j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v j) 2
      have h4nn : 0 ≤ v j ^ 4 := by positivity
      rw [abs_of_nonneg h4nn]
      calc v j ^ 4 = v j ^ 2 * v j ^ 2 := by ring
        _ ≤ ‖v‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul h h (sq_nonneg _) (sq_nonneg _)
        _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hint_31 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v i ^ 3 * v j * standardMaxwellian d v) volume :=
    integrable_poly_mul_standardMaxwellian 2 (C := 1)
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.pow_const 3).mul
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable) fun v ↦ by
      have h1 : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
      have h2 : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
      rw [abs_mul, abs_pow]
      calc |v i| ^ 3 * |v j| ≤ ‖v‖ ^ 3 * ‖v‖ :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 3) h2 (abs_nonneg _) (by positivity)
        _ = ‖v‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hint_13 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v i * v j ^ 3 * standardMaxwellian d v) volume :=
    integrable_poly_mul_standardMaxwellian 2 (C := 1)
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.pow_const 3)) fun v ↦ by
      have h1 : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
      have h2 : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
      rw [abs_mul, abs_pow]
      calc |v i| * |v j| ^ 3 ≤ ‖v‖ * ‖v‖ ^ 3 :=
            mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h2 3) (by positivity) (norm_nonneg _)
        _ = ‖v‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hrot : (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 4 * standardMaxwellian d v) =
      3 * ∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v j ^ 2 * standardMaxwellian d v := by
    let U := rot45EquivMacro hij
    have hmp := measurePreserving_lie_macro U
    have hint := hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun v ↦ v i ^ 4 * standardMaxwellian d v)
    have hexp : (fun v ↦ (U v) i ^ 4 * standardMaxwellian d (U v)) = fun v ↦
        (1 / 4 : ℝ) * (v i ^ 4 * standardMaxwellian d v) +
        (1 : ℝ) * (v i ^ 3 * v j * standardMaxwellian d v) +
        (3 / 2 : ℝ) * (v i ^ 2 * v j ^ 2 * standardMaxwellian d v) +
        (1 : ℝ) * (v i * v j ^ 3 * standardMaxwellian d v) +
        (1 / 4 : ℝ) * (v j ^ 4 * standardMaxwellian d v) := funext fun v ↦ by
      have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply, U.norm_map]
      have hUi : (U v) i = (v i + v j) / √2 := by change (if i = i then _ else _) = _; simp
      rw [hUi, hM, div_pow]
      have hs4 : (√2 : ℝ) ^ 4 = 4 := by
        calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
          _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 4 := by norm_num
      rw [hs4]; ring
    rw [hexp] at hint
    have hi1 := hint_4i.const_mul (1 / 4 : ℝ)
    have hi2 := hint_31.const_mul (1 : ℝ)
    have hi3 := (hint_ik j).const_mul (3 / 2 : ℝ)
    have hi4 := hint_13.const_mul (1 : ℝ)
    have hi5 := hint_4j.const_mul (1 / 4 : ℝ)
    have h12 : Integrable (fun v ↦
        (1 / 4 : ℝ) * (v i ^ 4 * standardMaxwellian d v) +
        (1 : ℝ) * (v i ^ 3 * v j * standardMaxwellian d v)) volume :=
      (hi1.add hi2).congr (.of_forall fun _ ↦ rfl)
    have h123 : Integrable (fun v ↦
        (1 / 4 : ℝ) * (v i ^ 4 * standardMaxwellian d v) +
        (1 : ℝ) * (v i ^ 3 * v j * standardMaxwellian d v) +
        (3 / 2 : ℝ) * (v i ^ 2 * v j ^ 2 * standardMaxwellian d v)) volume :=
      (h12.add hi3).congr (.of_forall fun _ ↦ rfl)
    have h1234 : Integrable (fun v ↦
        (1 / 4 : ℝ) * (v i ^ 4 * standardMaxwellian d v) +
        (1 : ℝ) * (v i ^ 3 * v j * standardMaxwellian d v) +
        (3 / 2 : ℝ) * (v i ^ 2 * v j ^ 2 * standardMaxwellian d v) +
        (1 : ℝ) * (v i * v j ^ 3 * standardMaxwellian d v)) volume :=
      (h123.add hi4).congr (.of_forall fun _ ↦ rfl)
    rw [integral_add h1234 hi5, integral_add h123 hi4, integral_add h12 hi3,
      integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hodd_i3j, hodd_ij3, hsame_4] at hint
    linarith
  have hsum_eq : (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 4 * standardMaxwellian d v) +
      ((d : ℝ) - 1) *
        ∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v j ^ 2 * standardMaxwellian d v =
      (d : ℝ) + 2 := by
    have htot := integral_coord_sq_norm_sq_standardMaxwellian d i
    have hsplit :
        (fun v : EuclideanSpace ℝ (Fin d) ↦ v i ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v) =
        fun v ↦ ∑ k : Fin d, v i ^ 2 * v k ^ 2 * standardMaxwellian d v := funext fun v ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsplit, integral_finset_sum_macro Finset.univ fun k _ ↦ hint_ik k] at htot
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at htot
    have hterm_i : (fun v ↦ v i ^ 2 * v i ^ 2 * standardMaxwellian d v) =
        fun v ↦ v i ^ 4 * standardMaxwellian d v := funext fun v ↦ by ring
    have hrest : (∑ k ∈ Finset.univ.erase i,
          ∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v k ^ 2 * standardMaxwellian d v) =
        ((d : ℝ) - 1) *
          ∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v j ^ 2 * standardMaxwellian d v := by
      have hcongr : ∀ k ∈ Finset.univ.erase i,
          (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v k ^ 2 * standardMaxwellian d v) =
            ∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v j ^ 2 * standardMaxwellian d v :=
        fun k hk ↦ hsame k (Finset.ne_of_mem_erase hk)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hterm_i, hrest] at htot
    exact htot
  have hd_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h22 :
      (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v j ^ 2 * standardMaxwellian d v) = 1 := by
    have hmul : ((d : ℝ) + 2) *
        (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * v j ^ 2 * standardMaxwellian d v) =
        (d : ℝ) + 2 := by linarith
    nlinarith
  exact ⟨h22, by linarith⟩

/-- Coordinate-level $4$-th moment identities: $\int v_i v_j v_k v_m \mathcal{M}$. -/
lemma integral_four_coords_standardMaxwellian {d : ℕ} (hd : 2 ≤ d) (i j k m : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i * v j * v k * v m * standardMaxwellian d v) =
      (if i = j ∧ k = m then 1 else 0) +
      (if i = k ∧ j = m then 1 else 0) +
      (if i = m ∧ j = k then 1 else 0) := by
  have hodd_count : ∀ p : Fin d,
      ((if p = i then 1 else 0) + (if p = j then 1 else 0) +
        (if p = k then 1 else 0) + (if p = m then 1 else 0)) % 2 = 1 →
      (∫ v : EuclideanSpace ℝ (Fin d), v i * v j * v k * v m * standardMaxwellian d v) = 0 := by
    intro p hparity
    let U := flipCoordEquivMacro p
    have hmp := measurePreserving_lie_macro U
    have hint := hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun v ↦ v i * v j * v k * v m * standardMaxwellian d v)
    have hneg_pow : ∀ (v : EuclideanSpace ℝ (Fin d)) (a : Fin d),
        (U v : EuclideanSpace ℝ (Fin d)) a =
          (if p = a then -1 else 1) * v a := fun v a ↦ by
      change (if a = p then -v a else v a) = _
      by_cases h : a = p
      · subst h; simp
      · have h' : p ≠ a := Ne.symm h
        simp [h, h']
    have hsign : (if p = i then (-1 : ℝ) else 1) * (if p = j then -1 else 1) *
        (if p = k then -1 else 1) * (if p = m then -1 else 1) = -1 := by
      split_ifs at hparity ⊢ <;> norm_num at hparity ⊢
    have heq : (fun v ↦ (U v) i * (U v) j * (U v) k * (U v) m * standardMaxwellian d (U v)) =
        fun v ↦ -(v i * v j * v k * v m * standardMaxwellian d v) := funext fun v ↦ by
      have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply, U.norm_map]
      rw [hneg_pow v i, hneg_pow v j, hneg_pow v k, hneg_pow v m, hM]
      calc ((if p = i then (-1 : ℝ) else 1) * v i) * ((if p = j then -1 else 1) * v j) *
            ((if p = k then -1 else 1) * v k) * ((if p = m then -1 else 1) * v m) *
            standardMaxwellian d v
          = ((if p = i then (-1 : ℝ) else 1) * (if p = j then -1 else 1) *
              (if p = k then -1 else 1) * (if p = m then -1 else 1)) *
              (v i * v j * v k * v m * standardMaxwellian d v) := by ring
        _ = -(v i * v j * v k * v m * standardMaxwellian d v) := by rw [hsign]; ring
    rw [heq, integral_neg] at hint; linarith
  have hite0 : ∀ {P : Prop} [Decidable P], ¬ P → (if P then (1 : ℝ) else 0) = 0 :=
    fun h ↦ by simp [h]
  by_cases hij : i = j
  · subst hij
    by_cases hkm : k = m
    · subst hkm
      by_cases hik : i = k
      · subst hik
        let j0 : Fin d := if h0 : i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hj0 : i ≠ j0 := fun h ↦ by
          have h1 : i.1 = j0.1 := congrArg Fin.val h
          by_cases h0 : i.1 = 0 <;> simp [j0, h0] at h1
        have h4 := (integral_coord_sq_mul_coord_sq_standardMaxwellian hd hj0).2
        have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
              v i * v i * v i * v i * standardMaxwellian d v) =
            fun v ↦ v i ^ 4 * standardMaxwellian d v := funext fun v ↦ by ring
        rw [heq, h4]
        simp
        norm_num
      · have h22 := (integral_coord_sq_mul_coord_sq_standardMaxwellian hd hik).1
        have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
              v i * v i * v k * v k * standardMaxwellian d v) =
            fun v ↦ v i ^ 2 * v k ^ 2 * standardMaxwellian d v := funext fun v ↦ by ring
        rw [heq, h22]
        simp [hik]
    · have hzero : (∫ v : EuclideanSpace ℝ (Fin d),
          v i * v i * v k * v m * standardMaxwellian d v) = 0 := by
        by_cases hik : i = k
        · subst hik; exact hodd_count m (by simp [Ne.symm hkm])
        · by_cases him : i = m
          · subst him; exact hodd_count k (by simp [hkm])
          · exact hodd_count k (by simp [Ne.symm hik, hkm])
      rw [hzero, hite0 (fun h ↦ hkm h.2),
        hite0 (fun h ↦ hkm (h.1.symm.trans h.2)),
        hite0 (fun h ↦ hkm (h.2.symm.trans h.1))]
      norm_num
  · by_cases hkm : k = m
    · subst hkm
      have hzero : (∫ v : EuclideanSpace ℝ (Fin d),
          v i * v j * v k * v k * standardMaxwellian d v) = 0 := by
        by_cases hik : i = k
        · subst hik; exact hodd_count j (by simp [Ne.symm hij])
        · exact hodd_count i (by simp [hij, hik])
      rw [hzero, hite0 (fun h ↦ hij h.1), hite0 (fun h ↦ hij (h.1.trans h.2.symm))]
      norm_num
    · by_cases hik : i = k
      · subst hik
        by_cases hjm : j = m
        · subst hjm
          have h22 := (integral_coord_sq_mul_coord_sq_standardMaxwellian hd hij).1
          have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
                v i * v j * v i * v j * standardMaxwellian d v) =
              fun v ↦ v i ^ 2 * v j ^ 2 * standardMaxwellian d v := funext fun v ↦ by ring
          rw [heq, h22]
          simp [hij, Ne.symm hij]
        · have hzero : (∫ v : EuclideanSpace ℝ (Fin d),
              v i * v j * v i * v m * standardMaxwellian d v) = 0 := by
            by_cases him : i = m
            · subst him; exact hodd_count j (by simp [Ne.symm hij])
            · exact hodd_count m (by simp [Ne.symm him, Ne.symm hjm])
          rw [hzero, hite0 (fun h ↦ hij h.1), hite0 (fun h ↦ hjm h.2),
            hite0 (fun h ↦ hij h.2.symm)]
          norm_num
      · by_cases him : i = m
        · subst him
          by_cases hjk : j = k
          · subst hjk
            have h22 := (integral_coord_sq_mul_coord_sq_standardMaxwellian hd hij).1
            have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
                  v i * v j * v j * v i * standardMaxwellian d v) =
                fun v ↦ v i ^ 2 * v j ^ 2 * standardMaxwellian d v := funext fun v ↦ by ring
            rw [heq, h22]
            simp [hij, Ne.symm hij]
          · have hzero : (∫ v : EuclideanSpace ℝ (Fin d),
                v i * v j * v k * v i * standardMaxwellian d v) = 0 := by
              by_cases hjm : j = i
              · exact absurd hjm.symm hij
              · exact hodd_count k (by simp [Ne.symm hik, Ne.symm hjk])
            rw [hzero, hite0 (fun h ↦ hij h.1), hite0 (fun h ↦ hik h.1),
              hite0 (fun h ↦ hjk h.2)]
            norm_num
        · have hzero : (∫ v : EuclideanSpace ℝ (Fin d),
              v i * v j * v k * v m * standardMaxwellian d v) = 0 :=
            hodd_count i (by simp [hij, hik, him])
          rw [hzero, hite0 (fun h ↦ hij h.1), hite0 (fun h ↦ hik h.1),
            hite0 (fun h ↦ him h.1)]
          norm_num

end MacroscopicMoments

/-! ### Section 3: Macroscopic Coordinates, Dual Test Functions, and Torus Korn Inequality -/

section MacroscopicStructure

/-- Velocity pairing $\langle H(x, \cdot), \zeta \rangle_v = \int H(x, w)\,\zeta(w)\,dw$. -/
noncomputable def macroPairing (d : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d), H x w * ζ w

@[simp] lemma macroPairing_def (d : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    macroPairing d H ζ x = ∫ w : EuclideanSpace ℝ (Fin d), H x w * ζ w := rfl

/-- $j$-th macroscopic coordinate $\langle H(x, \cdot), \psi_j \rangle_v$. -/
noncomputable def macroCoord (d : ℕ) (j : Fin (d + 2))
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  macroPairing d H (guoBasis d j) x

/-- Hydrodynamic density fluctuation $a(x) = \langle H(x, \cdot), \psi_0 \rangle_v$. -/
noncomputable def macroA (d : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  macroCoord d 0 H x

/-- Hydrodynamic bulk velocity $b_i(x) = \langle H(x, \cdot), \psi_{i+1} \rangle_v$. -/
noncomputable def macroB (d : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (x : UnitAddTorus (Fin d)) : ℝ :=
  macroCoord d ⟨i.1 + 1, by omega⟩ H x

/-- Hydrodynamic temperature fluctuation $c(x) = \langle H(x, \cdot), \psi_{d+1} \rangle_v$. -/
noncomputable def macroC (d : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  macroCoord d ⟨d + 1, by omega⟩ H x

lemma guoMacroProj_eq_abc {d : ℕ}
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoMacroProj d (H x) v =
      macroA d H x * guoBasis d 0 v +
      (∑ i : Fin d, macroB d H i x * guoBasis d ⟨i.1 + 1, by omega⟩ v) +
      macroC d H x * guoBasis d ⟨d + 1, by omega⟩ v := by
  change (∑ j : Fin (d + 2),
      (∫ w : EuclideanSpace ℝ (Fin d), H x w * guoBasis d j w) * guoBasis d j v) = _
  dsimp only [macroA, macroB, macroC, macroCoord, macroPairing]
  rw [Fin.sum_univ_succ]
  have htail : (∑ i : Fin (d + 1),
        (∫ w, H x w * guoBasis d i.succ w) * guoBasis d i.succ v) =
      (∑ i : Fin d,
        (∫ w, H x w * guoBasis d ⟨i.1 + 1, by omega⟩ w) *
          guoBasis d ⟨i.1 + 1, by omega⟩ v) +
      (∫ w, H x w * guoBasis d ⟨d + 1, by omega⟩ w) *
        guoBasis d ⟨d + 1, by omega⟩ v := by
    rw [Fin.sum_univ_castSucc]; rfl
  rw [htail]; ring

lemma abs_le_qM_of_poly_sqrtM {d : ℕ} (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbd : ∀ v, |ζ v| ≤ C * (1 + ‖v‖) ^ p * Real.sqrt (standardMaxwellian d v)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ v, |ζ v| ≤ C' * qM d v := by
  obtain ⟨C2, hC2, hbd2⟩ := exists_poly_mul_qM_le d p
  refine ⟨C * C2, mul_nonneg hC hC2, fun v ↦ ?_⟩
  calc |ζ v| ≤ C * (1 + ‖v‖) ^ p * Real.sqrt (standardMaxwellian d v) := hbd v
    _ = C * (((1 + ‖v‖) ^ p * qM d v) * qM d v) := by rw [← qM_sq v, sq]; ring
    _ ≤ C * (C2 * qM d v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbd2 v) (qM_pos v).le) hC
    _ = (C * C2) * qM d v := by ring

lemma integrable_abs_of_le_qM {d : ℕ} {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v) :
    Integrable (fun v ↦ |ζ v|) volume := by
  have hbase : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ C * qM d v) volume := by
    have h0 := (integrable_rpow_norm_qM d 0).const_mul C
    simpa only [Real.rpow_zero, one_mul] using h0
  refine hbase.mono' (continuous_abs.comp_aestronglyMeasurable hm) (.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact hbd v

lemma integrable_coord_mul_of_le_qM {d : ℕ} {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : AEStronglyMeasurable ζ volume) {C : ℝ}
    (hbd : ∀ v, |ζ v| ≤ C * qM d v) (k : Fin d) :
    Integrable (fun v ↦ |v k * ζ v|) volume := by
  have hbase : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        C * ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * qM d v)) volume :=
    (integrable_rpow_norm_qM d 1).const_mul C
  have hm' : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦ |v k * ζ v|) volume :=
    continuous_abs.comp_aestronglyMeasurable
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul hm)
  refine hbase.mono' hm' (.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_mul]
  have hvk : |v k| ≤ ‖v‖ := PiLp.norm_apply_le v k
  have hn : ‖v‖ ≤ (1 + ‖v‖ ^ 2) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; nlinarith [sq_nonneg (‖v‖ - 1)]
  calc |v k| * |ζ v| ≤ (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * (C * qM d v) :=
        mul_le_mul (hvk.trans hn) (hbd v) (abs_nonneg _) (by positivity)
    _ = C * ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * qM d v) := by ring

lemma integrable_sq_of_le_qM {d : ℕ} {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v) :
    Integrable (fun v ↦ (ζ v) ^ 2) volume := by
  have hbase : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ C ^ 2 * qM d v) volume := by
    have h0 := (integrable_rpow_norm_qM d 0).const_mul (C ^ 2)
    simpa only [Real.rpow_zero, one_mul] using h0
  refine hbase.mono' (hm.pow 2) (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |ζ v| ^ 2 ≤ (C * qM d v) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd v) 2
    _ = C ^ 2 * (qM d v * qM d v) := by ring
    _ ≤ C ^ 2 * (1 * qM d v) := by
        gcongr
        · exact (qM_pos v).le
        · exact qM_le_one v
    _ = C ^ 2 * qM d v := by ring

lemma guoNuMem_of_le_qM {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v) :
    guoNuMem d γ b ζ := by
  obtain ⟨ν₀, ν₁, hν₀, _, hν_bd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν₁ : 0 ≤ ν₁ := by
    have h0 := hν_bd 0
    have hr : (0 : ℝ) ≤ (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ γ := by positivity
    nlinarith
  have hbase : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        (2 * ν₁ * C ^ 2) * ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * qM d v)) volume :=
    (integrable_rpow_norm_qM d 1).const_mul (2 * ν₁ * C ^ 2)
  refine ⟨hm, hbase.mono' (((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
      |>.aestronglyMeasurable).mul (hm.pow 2)) (.of_forall fun v ↦ ?_)⟩
  have hν_nn : 0 ≤ guoCollisionFreq d γ b v :=
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hν_bd v).1
  rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
  have h1 : guoCollisionFreq d γ b v ≤ ν₁ * (1 + ‖v‖) := by
    have hp : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) hγ₁
    rw [Real.rpow_one] at hp
    exact (hν_bd v).2.trans (mul_le_mul_of_nonneg_left hp hν₁)
  have hlin : 1 + ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; nlinarith [sq_nonneg (‖v‖ - 1)]
  have hsq : (ζ v) ^ 2 ≤ C ^ 2 * qM d v := by
    rw [← sq_abs]
    calc |ζ v| ^ 2 ≤ (C * qM d v) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd v) 2
      _ = C ^ 2 * (qM d v * qM d v) := by ring
      _ ≤ C ^ 2 * (1 * qM d v) := by
          gcongr
          · exact (qM_pos v).le
          · exact qM_le_one v
      _ = C ^ 2 * qM d v := by ring
  calc guoCollisionFreq d γ b v * (ζ v) ^ 2
      ≤ (ν₁ * (1 + ‖v‖)) * (C ^ 2 * qM d v) :=
        mul_le_mul h1 hsq (sq_nonneg _) (by positivity)
    _ ≤ (ν₁ * (2 * (1 + ‖v‖ ^ 2) ^ (1 : ℝ))) * (C ^ 2 * qM d v) := by
        gcongr
        exact mul_nonneg (sq_nonneg _) (qM_pos v).le
    _ = (2 * ν₁ * C ^ 2) * ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * qM d v) := by ring

lemma guoBasis_abs_le_qM (d : ℕ) (j : Fin (d + 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : EuclideanSpace ℝ (Fin d), |guoBasis d j v| ≤ C * qM d v := by
  obtain ⟨C0, hC0, hbd0⟩ := guoBasis_abs_le d j
  exact abs_le_qM_of_poly_sqrtM 2 C0 hC0.le hbd0

lemma integral_guoMacroProj_sq_eq {d : ℕ} (hd : 2 ≤ d)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    (∫ v : EuclideanSpace ℝ (Fin d), (guoMacroProj d (H x) v) ^ 2) =
      (macroA d H x) ^ 2 + (∑ i : Fin d, (macroB d H i x) ^ 2) +
        (macroC d H x) ^ 2 := by
  let c : Fin (d + 2) → ℝ := fun j ↦ macroCoord d j H x
  have hsq_int : ∀ j : Fin (d + 2),
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        (guoBasis d j v) ^ 2) volume := fun j ↦ by
    obtain ⟨C, _, hbd⟩ := guoBasis_abs_le_qM d j
    exact integrable_sq_of_le_qM (measurable_guoBasis d j).aestronglyMeasurable hbd
  have hint_jk : ∀ j k : Fin (d + 2),
      Integrable (fun v ↦ (c j * c k) * (guoBasis d j v * guoBasis d k v)) volume := fun j k ↦
    (integrable_mul_of_sq_integrable (measurable_guoBasis d j).aestronglyMeasurable
      (measurable_guoBasis d k).aestronglyMeasurable (hsq_int j) (hsq_int k)).const_mul _
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (guoMacroProj d (H x) v) ^ 2) =
      fun v ↦ ∑ j : Fin (d + 2), ∑ k : Fin (d + 2),
        (c j * c k) * (guoBasis d j v * guoBasis d k v) := by
    ext v
    have hP : guoMacroProj d (H x) v = ∑ j : Fin (d + 2), c j * guoBasis d j v := rfl
    rw [hP, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_finset_sum_macro Finset.univ fun j _ ↦
    integrable_finset_sum_macro Finset.univ fun k _ ↦ hint_jk j k]
  have hdiag : (∑ j : Fin (d + 2), ∫ v : EuclideanSpace ℝ (Fin d),
        ∑ k : Fin (d + 2), (c j * c k) * (guoBasis d j v * guoBasis d k v)) =
      ∑ j : Fin (d + 2), (c j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finset_sum_macro Finset.univ fun k _ ↦ hint_jk j k]
    have hterm : ∀ k : Fin (d + 2),
        (∫ v, (c j * c k) * (guoBasis d j v * guoBasis d k v)) =
          if j = k then (c j) ^ 2 else 0 := fun k ↦ by
      rw [integral_const_mul, integral_guoBasis_mul_eq hd j k]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    simp [hterm]
  rw [hdiag, Fin.sum_univ_succ]
  have htail : (∑ i : Fin (d + 1), (c i.succ) ^ 2) =
      (∑ i : Fin d, (macroB d H i x) ^ 2) + (macroC d H x) ^ 2 := by
    rw [Fin.sum_univ_castSucc]; rfl
  rw [htail]
  change macroA d H x ^ 2 + (∑ i : Fin d, macroB d H i x ^ 2 + macroC d H x ^ 2) =
    macroA d H x ^ 2 + (∑ i : Fin d, macroB d H i x ^ 2) + macroC d H x ^ 2
  ring

lemma macroPairing_contDiff_one {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 1 H)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume)
    (hζ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |ζ w|) volume) :
    (∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ macroPairing d H ζ (x₀ + toUnitAddTorus u))) ∧
    (∀ (k : Fin d) (x : UnitAddTorus (Fin d)),
      torusOnlyDeriv k (macroPairing d H ζ) x = macroPairing d (torusDeriv k H) ζ x) := by
  obtain ⟨C0, hC0_nn, hC0⟩ := hh.2 0 0 (by simp)
  have hCk_ex : ∀ k : Fin d, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ x w, |torusDeriv k H x w| ≤ Ck := fun k ↦ by
    obtain ⟨Ck, hCk_nn, hCk⟩ := hh.2 (Pi.single k 1) 0 (by simp)
    refine ⟨Ck, hCk_nn, fun x w ↦ ?_⟩
    rw [← phasePartialDeriv_single_left k H]
    exact hCk x w
  choose Ck hCk_nn hCk using hCk_ex
  let K0 : ℝ := ∑ k : Fin d,
    Ck k * ‖(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖
  have hK0_nn : 0 ≤ K0 := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCk_nn k) (norm_nonneg _)
  have hbound_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ K0 * |ζ w|) volume :=
    hζ_int.const_mul K0
  have hpair_fderiv : ∀ (x₀ : UnitAddTorus (Fin d)) (u : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ macroPairing d H ζ (x₀ + toUnitAddTorus y))
        (∑ k : Fin d,
          (∫ w, torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) u := by
    intro x₀ u
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun y w ↦
      H (x₀ + toUnitAddTorus y) w * ζ w
    let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun y w ↦
      (ζ w) • ∑ k : Fin d, (torusDeriv k H (x₀ + toUnitAddTorus y) w) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    have hF_meas : ∀ y : EuclideanSpace ℝ (Fin d),
        AEStronglyMeasurable (F y) volume := fun y ↦ by
      have hc : Continuous (fun w ↦ H (x₀ + toUnitAddTorus y) w) :=
        hh.1.continuous.comp (continuous_const.prodMk continuous_id)
      exact hc.aestronglyMeasurable.mul hζ_meas
    have hF_int : Integrable (F u) volume := by
      refine (hζ_int.const_mul C0).mono' (hF_meas u) (.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h0 : |H (x₀ + toUnitAddTorus u) w| ≤ C0 := by
        have := hC0 (x₀ + toUnitAddTorus u) w
        simpa [phasePartialDeriv_zero] using this
      exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
    have hcont_sum : ∀ y : EuclideanSpace ℝ (Fin d), Continuous (fun w ↦ ∑ k : Fin d,
        (torusDeriv k H (x₀ + toUnitAddTorus y) w) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := fun y ↦ by
      have hterm : ∀ k : Fin d, Continuous (fun w ↦
          (torusDeriv k H (x₀ + toUnitAddTorus y) w) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := fun k ↦
        ((hh.1.torusDeriv_smooth k).continuous.comp
          (continuous_const.prodMk continuous_id)).smul continuous_const
      suffices h : ∀ s : Finset (Fin d), Continuous (fun w ↦ ∑ k ∈ s,
          (torusDeriv k H (x₀ + toUnitAddTorus y) w) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) from h Finset.univ
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
    have hF'_meas : AEStronglyMeasurable (F' u) volume :=
      hζ_meas.smul (hcont_sum u).aestronglyMeasurable
    have hF'_int : ∀ y : EuclideanSpace ℝ (Fin d), Integrable (F' y) volume := fun y ↦ by
      have hm : AEStronglyMeasurable (F' y) volume :=
        hζ_meas.smul (hcont_sum y).aestronglyMeasurable
      refine hbound_int.mono' hm (.of_forall fun w ↦ ?_)
      dsimp only [F']
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc ‖∑ k : Fin d, (torusDeriv k H (x₀ + toUnitAddTorus y) w) •
              (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖
          ≤ ∑ k : Fin d, ‖(torusDeriv k H (x₀ + toUnitAddTorus y) w) •
              (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ :=
            norm_sum_le _ _
        _ = ∑ k : Fin d, |torusDeriv k H (x₀ + toUnitAddTorus y) w| *
              ‖(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ K0 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hCk k _ w) (norm_nonneg _)
    have hF'_bound : ∀ᵐ w ∂volume, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        ‖F' y w‖ ≤ K0 * |ζ w| := .of_forall fun w y _ ↦ by
      dsimp only [F']
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc ‖∑ k : Fin d, (torusDeriv k H (x₀ + toUnitAddTorus y) w) •
              (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖
          ≤ ∑ k : Fin d, ‖(torusDeriv k H (x₀ + toUnitAddTorus y) w) •
              (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ :=
            norm_sum_le _ _
        _ = ∑ k : Fin d, |torusDeriv k H (x₀ + toUnitAddTorus y) w| *
              ‖(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ K0 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hCk k _ w) (norm_nonneg _)
    have hdiff : ∀ᵐ w ∂volume, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        HasFDerivAt (F · w) (F' y w) y := .of_forall fun w y _ ↦ by
      have hcd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦
          H (x₀ + toUnitAddTorus z) w) :=
        (hh.1 x₀).comp (contDiff_id.prodMk contDiff_const)
      have hfd := (hcd.differentiable one_ne_zero y).hasFDerivAt
      have hL_eq :
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ H (x₀ + toUnitAddTorus z) w) y =
          ∑ k : Fin d, (torusDeriv k H (x₀ + toUnitAddTorus y) w) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
        ext du
        have hdu : du = ∑ k : Fin d, du k • EuclideanSpace.single k (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hdu]
        rw [map_sum]
        simp only [sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        change du k * (fderiv ℝ (fun z ↦ H (x₀ + toUnitAddTorus z) w) y)
            (EuclideanSpace.single k 1) =
          (torusDeriv k H (x₀ + toUnitAddTorus y) w) * (du k)
        have hcomp_s : HasDerivAt (fun s : ℝ ↦
            H (x₀ + toUnitAddTorus (y + s • EuclideanSpace.single k 1)) w)
            ((fderiv ℝ (fun z ↦ H (x₀ + toUnitAddTorus z) w) y)
              (EuclideanSpace.single k 1)) 0 := by
          have hs0 : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single k (1 : ℝ))
              (EuclideanSpace.single k 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ)))
              |>.const_add y
          have hfd' : HasFDerivAt (fun z ↦ H (x₀ + toUnitAddTorus z) w)
              (fderiv ℝ (fun z ↦ H (x₀ + toUnitAddTorus z) w) y)
              (y + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
            simpa using hfd
          exact hfd'.comp_hasDerivAt 0 hs0
        have heq_s :
            (fun s : ℝ ↦ H (x₀ + toUnitAddTorus (y + s • EuclideanSpace.single k 1)) w) =
            fun s ↦
              H ((x₀ + toUnitAddTorus y) + toUnitAddTorus (s • EuclideanSpace.single k 1))
                w := funext fun s ↦ by rw [toUnitAddTorus_add, add_assoc]
        rw [heq_s] at hcomp_s
        have htd : torusDeriv k H (x₀ + toUnitAddTorus y) w =
            (fderiv ℝ (fun z ↦ H (x₀ + toUnitAddTorus z) w) y)
              (EuclideanSpace.single k 1) := by
          rw [torusDeriv_def]; exact hcomp_s.deriv
        rw [htd, mul_comm]
      have hfm : HasFDerivAt (fun z ↦ H (x₀ + toUnitAddTorus z) w * ζ w)
          ((ζ w) • fderiv ℝ (fun z ↦ H (x₀ + toUnitAddTorus z) w) y) y := by
        simpa only [smul_eq_mul] using hfd.mul_const (ζ w)
      simpa only [F, F', hL_eq] using hfm
    have hint_f := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (.of_forall hF_meas) hF_int hF'_meas hF'_bound hbound_int hdiff
    have hint_eq : (∫ w, F' u w) =
        ∑ k : Fin d, (∫ w, torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
      ext du
      have hint_d : Integrable (fun w ↦ F' u w) volume := hF'_int u
      have hterm_int : ∀ k : Fin d,
          Integrable (fun w ↦ (torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
            volume := fun k ↦ by
        have hm_k : AEStronglyMeasurable (fun w ↦
            (torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
              (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) volume :=
          ((((hh.1.torusDeriv_smooth k).continuous.comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul hζ_meas).smul
            aestronglyMeasurable_const
        refine (hζ_int.const_mul
            (Ck k *
              ‖(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖)).mono'
            hm_k (.of_forall fun w ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc |torusDeriv k H (x₀ + toUnitAddTorus u) w| * |ζ w| *
              ‖(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖
            ≤ Ck k * |ζ w| *
                ‖(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ := by
              gcongr; exact hCk k _ w
          _ = Ck k * ‖(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ *
                |ζ w| := by ring
      have hterm_int2 : ∀ k : Fin d,
          Integrable (fun w ↦ torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w)
            volume := fun k ↦ by
        have hm_k : AEStronglyMeasurable (fun w ↦
            torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) volume :=
          (((hh.1.torusDeriv_smooth k).continuous.comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul hζ_meas
        refine (hζ_int.const_mul (Ck k)).mono' hm_k (.of_forall fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hCk k _ w) (abs_nonneg _)
      have hF'_sum : (fun w ↦ F' u w) = fun w ↦ ∑ k : Fin d,
          (torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
        ext w du'
        simp only [F', smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hF'_sum, integral_finset_sum_macro Finset.univ fun k _ ↦ hterm_int k]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc : (∫ w, (torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) du =
          (∫ w, (torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) *
            (EuclideanSpace.proj k du)) := by
        rw [ContinuousLinearMap.integral_apply (𝕜 := ℝ) (hterm_int k) du]
        simp only [smul_apply, smul_eq_mul]
      rw [hc, integral_mul_const]
    rw [hint_eq] at hint_f
    exact hint_f
  refine ⟨fun x₀ ↦ contDiff_one_iff_fderiv.mpr ⟨?_, ?_⟩, fun k x ↦ ?_⟩
  · exact fun u ↦ (hpair_fderiv x₀ u).differentiableAt
  · have hfd_eq : fderiv ℝ (fun y ↦ macroPairing d H ζ (x₀ + toUnitAddTorus y)) =
        fun u ↦ ∑ k : Fin d,
          (∫ w, torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
      funext u; exact (hpair_fderiv x₀ u).fderiv
    rw [hfd_eq]
    have hcont_k : ∀ k : Fin d, Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
        (∫ w, torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := fun k ↦ by
      have hc_int : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
          ∫ w, torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) := by
        refine continuous_of_dominated
          (F := fun u w ↦ torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w)
          (bound := fun w ↦ Ck k * |ζ w|) ?_ ?_ (hζ_int.const_mul (Ck k)) ?_
        · intro u
          exact (((hh.1.torusDeriv_smooth k).continuous.comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul hζ_meas
        · refine fun u ↦ .of_forall fun w ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hCk k _ w) (abs_nonneg _)
        · refine .of_forall fun w ↦ Continuous.mul ?_ continuous_const
          exact (hh.1.torusDeriv_smooth k).continuous.comp
            ((continuous_const.add continuous_toUnitAddTorus).prodMk continuous_const)
      exact hc_int.smul continuous_const
    clear hpair_fderiv
    suffices hsum_cont : ∀ s : Finset (Fin d), Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
        ∑ k ∈ s, (∫ w, torusDeriv k H (x₀ + toUnitAddTorus u) w * ζ w) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) from
      hsum_cont Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hcont_k a).add ih
  · have hfd0 := hpair_fderiv x 0
    have hs : HasDerivAt (fun s : ℝ ↦
        macroPairing d H ζ (x + toUnitAddTorus (s • EuclideanSpace.single k 1)))
        ((∑ j : Fin d, (∫ w, torusDeriv j H (x + toUnitAddTorus 0) w * ζ w) •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
          (EuclideanSpace.single k 1)) 0 := by
      have hs0 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))
      have hfd0' : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦ macroPairing d H ζ (x + toUnitAddTorus y))
          (∑ j : Fin d, (∫ w, torusDeriv j H (x + toUnitAddTorus 0) w * ζ w) •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
          ((0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
        simpa using hfd0
      exact hfd0'.comp_hasDerivAt 0 hs0
    change deriv (fun s : ℝ ↦
      macroPairing d H ζ (x + toUnitAddTorus (s • EuclideanSpace.single k 1))) 0 = _
    rw [hs.deriv, toUnitAddTorus_zero, add_zero]
    simp only [sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, PiLp.single_apply]
    have hsum : (∑ j : Fin d, (∫ w, torusDeriv j H x w * ζ w) *
        (if j = k then (1 : ℝ) else 0)) = ∫ w, torusDeriv k H x w * ζ w := by
      simp [Finset.sum_ite_eq']
    exact hsum

lemma abs_integral_guoLinearL_mul_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g ζ : EuclideanSpace ℝ (Fin d) → ℝ},
        guoNuMem d γ b g → guoNuMem d γ b ζ →
        Integrable (fun v ↦ guoLinearL d γ b g v * ζ v) volume ∧
        |∫ v, guoLinearL d γ b g v * ζ v| ≤
          C * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ) := by
  obtain ⟨CK, hCK_nn, hK⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
  refine ⟨1 + CK, by linarith, fun {g ζ} hg hζ ↦ ?_⟩
  obtain ⟨hmK, hintK, hleK⟩ := hK hg
  obtain ⟨hKζ_int, hKζ_sq⟩ :=
    integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hmK hintK hζ
  have hνζ_int : Integrable (fun v ↦ guoCollisionFreq d γ b v * g v * ζ v) volume :=
    hg.integrable_mul_nu hd hγ₀ hγ₁ hb hζ
  have hνζ_sq := integral_nu_mul_sq_le hd hγ₀ hγ₁ hb hg hζ
  have heq : (fun v ↦ guoLinearL d γ b g v * ζ v) =
      fun v ↦ guoCollisionFreq d γ b v * g v * ζ v - guoLinearK d γ b g v * ζ v := by
    ext v; rw [guoLinearL_def]; ring
  have hint_L : Integrable (fun v ↦ guoLinearL d γ b g v * ζ v) volume := by
    rw [heq]; exact hνζ_int.sub hKζ_int
  refine ⟨hint_L, ?_⟩
  rw [heq, integral_sub hνζ_int hKζ_int]
  have h1_abs : |∫ v, guoCollisionFreq d γ b v * g v * ζ v| ≤
      Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs,
      ← Real.sqrt_mul (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb g)]
    exact Real.sqrt_le_sqrt hνζ_sq
  have h2_abs : |∫ v, guoLinearK d γ b g v * ζ v| ≤
      CK * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ) := by
    have hsq : (∫ v, guoLinearK d γ b g v * ζ v) ^ 2 ≤
        (CK * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ)) ^ 2 := by
      have hg_nn := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb g
      have hζ_nn := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb ζ
      calc (∫ v, guoLinearK d γ b g v * ζ v) ^ 2
          ≤ (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b g v) ^ 2) *
              guoNuNormSq d γ b ζ := hKζ_sq
        _ ≤ (CK ^ 2 * guoNuNormSq d γ b g) * guoNuNormSq d γ b ζ :=
            mul_le_mul_of_nonneg_right hleK hζ_nn
        _ = (CK * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hg_nn, Real.sq_sqrt hζ_nn]
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    calc Real.sqrt ((∫ v, guoLinearK d γ b g v * ζ v) ^ 2)
        ≤ Real.sqrt ((CK * Real.sqrt (guoNuNormSq d γ b g) *
            Real.sqrt (guoNuNormSq d γ b ζ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = CK * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ) :=
          Real.sqrt_sq (by positivity)
  calc |(∫ v, guoCollisionFreq d γ b v * g v * ζ v) - ∫ v, guoLinearK d γ b g v * ζ v|
      ≤ |∫ v, guoCollisionFreq d γ b v * g v * ζ v| +
          |∫ v, guoLinearK d γ b g v * ζ v| := abs_sub _ _
    _ ≤ Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ) +
          CK * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ) :=
        add_le_add h1_abs h2_abs
    _ = (1 + CK) * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b ζ) := by ring

lemma integral_guoLinearL_mul_guoBasis_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) (j : Fin (d + 2)) :
    (∫ v : EuclideanSpace ℝ (Fin d), guoLinearL d γ b g v * guoBasis d j v) = 0 := by
  rw [integral_guoLinearL_mul_eq hd hγ₀ hγ₁ hb hg (guoNuMem_guoBasis hd hγ₀ hγ₁ hb j)]
  refine integral_eq_zero_of_ae (.of_forall fun v ↦ ?_)
  change g v * guoLinearL d γ b (guoBasis d j) v = 0
  rw [guoLinearL_guoBasis_eq_zero hd hγ₀ hγ₁ hb j v, mul_zero]

lemma integral_eq_zero_of_flipCoord {d : ℕ} (p : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hodd : ∀ v : EuclideanSpace ℝ (Fin d), f (flipCoordEquivMacro p v) = -(f v)) :
    (∫ v : EuclideanSpace ℝ (Fin d), f v) = 0 := by
  let U := flipCoordEquivMacro p
  have hint := (measurePreserving_lie_macro U).integral_comp U.toHomeomorph.measurableEmbedding f
  have heq : (fun v ↦ f (U v)) = fun v ↦ -(f v) := funext hodd
  rw [heq, integral_neg] at hint
  linarith

end MacroscopicStructure

end MeasureTheory
