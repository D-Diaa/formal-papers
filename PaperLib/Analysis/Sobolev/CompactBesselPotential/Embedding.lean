module

public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Norm

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Compact-Support Bessel-Potential Embeddings and 1D Sharpness

Proves compact-support Sobolev embeddings across exponents (`1 ≤ p ≤ q ≤ ∞`, all `β : ℝ`) via
off-diagonal Fourier integration by parts and `ContDiffBump` mollification, together with the 1D
`H^{β, 2}(ℝ) ↪ L^∞(ℝ)` Sobolev embedding for `β > 1 / 2` and a sharpness counterexample sequence
for `β < 1 / 2`.

## Main declarations

* `TemperedDistribution.exists_besselPotentialNorm_le_of_support_subset_Icc`,
  `exists_besselPotentialNorm_two_le_of_support_subset_Icc`.
* `TemperedDistribution.exists_ae_norm_le_mul_besselPotentialNorm_two`,
  `exists_norm_le_mul_besselPotentialNorm_two_schwartz`,
  `not_exists_pointwise_bound_of_lt_half`, `not_exists_pointwise_bound_schwartz_of_lt_half`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Convolution ENNReal NNReal Real SchwartzMap Topology

namespace TemperedDistribution

/-! ### 4. Compact-support Sobolev embeddings across exponents -/

section CompactSupportEmbedding

private lemma hasTemperateGrowth_besselSym (β : ℝ) :
    (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (β / 2))

private lemma iteratedDeriv_ofReal_pow (j k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ j) x = (j.descFactorial k : ℝ) * (x : ℂ) ^ (j - k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ ↦ (t : ℂ) ^ j) = fun t : ℝ ↦ (j : ℂ) * (t : ℂ) ^ (j - 1) := by
      ext t
      have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pow j t)
      simpa [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_mul] using h'.deriv
    rw [hd, iteratedDeriv_const_mul_field, ih (j - 1)]
    cases j with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, Nat.succ_descFactorial_succ, Nat.succ_sub_succ]; push_cast; ring

private lemma integral_mul_iteratedDeriv_eq_of_temperate {P : ℝ → ℂ} (hP : P.HasTemperateGrowth)
    (q : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∫ ξ : ℝ, P ξ * iteratedDeriv k (q : ℝ → ℂ) ξ =
      (-1 : ℂ) ^ k * ∫ ξ : ℝ, iteratedDeriv k P ξ * q ξ := by
  have hderiv_tg : ∀ {R : ℝ → ℂ}, R.HasTemperateGrowth → (deriv R).HasTemperateGrowth := by
    intro R hR
    simpa [show (fun x ↦ fderiv ℝ R x 1) = deriv R from rfl] using hR.fderiv_apply (1 : ℝ)
  have hiter_tg : ∀ {R : ℝ → ℂ}, R.HasTemperateGrowth → ∀ m : ℕ,
      (iteratedDeriv m R).HasTemperateGrowth := by
    intro R hR m; induction m generalizing R with
    | zero => simpa using hR
    | succ m ihm => rw [iteratedDeriv_succ']; exact ihm (hderiv_tg hR)
  have hint : ∀ (R : ℝ → ℂ), R.HasTemperateGrowth → ∀ (r : 𝓢(ℝ, ℂ)),
      Integrable (fun ξ : ℝ ↦ R ξ * r ξ) volume := fun R hR r ↦
    (SchwartzMap.smulLeftCLM ℂ R r).integrable (μ := volume) |>.congr
      (ae_of_all _ fun ξ ↦ by simp [SchwartzMap.smulLeftCLM_apply_apply hR])
  induction k generalizing P q with
  | zero => simp
  | succ k ih =>
    let q' : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ q
    rw [iteratedDeriv_succ', show deriv (q : ℝ → ℂ) = (q' : ℝ → ℂ) from rfl, ih hP q']
    have hPk := hiter_tg hP k; have hPk' := hderiv_tg hPk
    have hibp : ∫ ξ : ℝ, iteratedDeriv k P ξ * q' ξ =
        -∫ ξ : ℝ, deriv (iteratedDeriv k P) ξ * q ξ :=
      MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun x _ ↦ (hPk.1.differentiable (by simp)).differentiableAt.hasDerivAt)
        (fun x _ ↦ ((q.smooth ⊤).differentiable (by simp)).differentiableAt.hasDerivAt)
        (hint _ hPk q') (hint _ hPk' q) (hint _ hPk q)
    rw [hibp, ← iteratedDeriv_succ, pow_succ]; ring

private lemma integrable_iteratedDeriv_bessel_pow (β : ℝ) (j : ℕ) :
    let k : ℕ := max 2 (⌈max β 0⌉₊ + j + 2)
    let g : ℝ → ℂ := fun ξ ↦ (-2 * π * Complex.I * ξ) ^ j * (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)
    g.HasTemperateGrowth ∧ Integrable (fun ξ : ℝ ↦ ‖iteratedDeriv k g ξ‖) volume := by
  intro k g
  have hm_tg := hasTemperateGrowth_besselSym β
  have hp_tg : (fun ξ : ℝ ↦ (-2 * π * Complex.I * (ξ : ℂ)) ^ j).HasTemperateGrowth := by
    rw [show (fun ξ : ℝ ↦ (-2 * π * Complex.I * (ξ : ℂ)) ^ j) =
        fun ξ : ℝ ↦ (-2 * π * Complex.I) ^ j * (ξ : ℂ) ^ j from funext fun _ ↦ mul_pow _ _ _]
    fun_prop
  refine ⟨hp_tg.mul hm_tg, ?_⟩
  have hm_cd : ContDiff ℝ ∞ (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (β / 2)) :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (β / 2)).1
  have hterm : ∀ i ≤ k, ∃ C : ℝ, ∀ ξ : ℝ,
      ‖(k.choose i : ℂ) * iteratedDeriv i (fun ξ : ℝ ↦ (-2 * π * Complex.I * (ξ : ℂ)) ^ j) ξ *
        iteratedDeriv (k - i) (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (-(2 : ℝ) / 2) := fun i hi ↦ by
    obtain ⟨Cm, hCm⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := ℝ)
      (β / 2) (k - i)
    have hpow_d (ξ : ℝ) : iteratedDeriv i (fun t : ℝ ↦ (-2 * π * Complex.I * (t : ℂ)) ^ j) ξ =
        (-2 * π * Complex.I) ^ j * ((j.descFactorial i : ℝ) * (ξ : ℂ) ^ (j - i)) := by
      rw [show (fun t : ℝ ↦ (-2 * π * Complex.I * (t : ℂ)) ^ j) =
          fun t : ℝ ↦ (-2 * π * Complex.I) ^ j * (t : ℂ) ^ j from funext fun _ ↦ mul_pow _ _ _,
        iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow]
    refine ⟨(k.choose i : ℝ) * (2 * π) ^ j * (j.descFactorial i : ℝ) * max Cm 0, fun ξ ↦ ?_⟩
    by_cases hij : j < i
    · rw [hpow_d, Nat.descFactorial_eq_zero_iff_lt.mpr hij]; simp
    · push Not at hij
      rw [norm_mul, norm_mul, Complex.norm_natCast, hpow_d, norm_mul, norm_pow,
        show ‖(-2 : ℂ) * π * Complex.I‖ = 2 * π by simp [abs_of_pos Real.pi_pos, mul_assoc],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow,
        Complex.norm_real, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hCm' : ‖iteratedFDeriv ℝ (k - i)
            (fun t : ℝ ↦ (((1 + ‖t‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) ξ‖ ≤
          max Cm 0 * (1 + ‖ξ‖ ^ 2) ^ (β / 2 - ((k - i : ℕ) : ℝ) / 2) := by
        change ‖iteratedFDeriv ℝ (k - i)
          (Complex.ofRealLI ∘ fun t : ℝ ↦ (1 + ‖t‖ ^ 2) ^ (β / 2)) ξ‖ ≤ _
        rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hm_cd.contDiffAt (by simp)]
        exact (hCm ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have hξpow : ‖ξ‖ ^ (j - i) ≤ (1 + ‖ξ‖ ^ 2) ^ (((j - i : ℕ) : ℝ) / 2) := by
        have h1 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith) (Real.sqrt_nonneg _)
        calc ‖ξ‖ ^ (j - i) ≤ ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (j - i) :=
              pow_le_pow_left₀ (norm_nonneg _) h1 _
          _ = (1 + ‖ξ‖ ^ 2) ^ (((j - i : ℕ) : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hexp : (((j - i : ℕ) : ℝ) / 2) + (β / 2 - ((k - i : ℕ) : ℝ) / 2) ≤ -(2 : ℝ) / 2 := by
        have h1 : β ≤ (⌈max β 0⌉₊ : ℝ) := (le_max_left β 0).trans (Nat.le_ceil _)
        have hk : (⌈max β 0⌉₊ : ℝ) + j + 2 ≤ k := by
          exact_mod_cast le_max_right 2 (⌈max β 0⌉₊ + j + 2)
        rw [Nat.cast_sub hij, Nat.cast_sub hi]; linarith
      have hcomb : (1 + ‖ξ‖ ^ 2) ^ (((j - i : ℕ) : ℝ) / 2) *
          (1 + ‖ξ‖ ^ 2) ^ (β / 2 - ((k - i : ℕ) : ℝ) / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (-(2 : ℝ) / 2) := by
        rw [← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) hexp
      calc (k.choose i : ℝ) * ((2 * π) ^ j * ((j.descFactorial i : ℝ) * ‖ξ‖ ^ (j - i))) *
            ‖iteratedFDeriv ℝ (k - i) (fun t : ℝ ↦ (((1 + ‖t‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) ξ‖
          ≤ (k.choose i : ℝ) * ((2 * π) ^ j * ((j.descFactorial i : ℝ) *
              (1 + ‖ξ‖ ^ 2) ^ (((j - i : ℕ) : ℝ) / 2))) *
              (max Cm 0 * (1 + ‖ξ‖ ^ 2) ^ (β / 2 - ((k - i : ℕ) : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hξpow (Nat.cast_nonneg _)) (by positivity))
              (Nat.cast_nonneg _)) hCm' (norm_nonneg _) (by positivity)
        _ = ((k.choose i : ℝ) * (2 * π) ^ j * (j.descFactorial i : ℝ) * max Cm 0) *
              ((1 + ‖ξ‖ ^ 2) ^ (((j - i : ℕ) : ℝ) / 2) *
                (1 + ‖ξ‖ ^ 2) ^ (β / 2 - ((k - i : ℕ) : ℝ) / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
  choose Cf hCf using hterm
  let Ctot : ℝ := ∑ i ∈ Finset.range (k + 1), if hi : i ≤ k then max (Cf i hi) 0 else 0
  have hdom : Integrable (fun ξ : ℝ ↦ Ctot * (1 + ‖ξ‖ ^ 2) ^ (-(2 : ℝ) / 2)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2) (by norm_num)).const_mul _
  refine hdom.mono'
    ((hp_tg.mul hm_tg).1.continuous_iteratedDeriv k (by simp)).norm.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _),
    iteratedDeriv_fun_mul (hp_tg.1.contDiffAt.of_le (by simp)) (hm_tg.1.contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul]))
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [hik, ↓reduceDIte]
  exact (hCf i hik ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma exists_norm_iteratedDeriv_bessel_apply_le (β M : ℝ) (hM : 1 ≤ M) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : 𝓢(ℝ, ℂ)), HasCompactSupport (θ : ℝ → ℂ) →
      tsupport (θ : ℝ → ℂ) ⊆ {x : ℝ | 2 * M + 2 < |x|} →
      ∀ y ∈ Icc (-(M + 1)) (M + 1),
        ‖iteratedDeriv j ((𝓕 (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) (𝓕⁻ θ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y‖ ≤
          C * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖ := by
  let k : ℕ := max 2 (⌈max β 0⌉₊ + j + 2)
  have hk2 : 2 ≤ k := le_max_left _ _
  let mβ : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun ξ ↦ (-2 * π * Complex.I * ξ) ^ j * mβ ξ
  obtain ⟨hg_tg, hg_int⟩ := integrable_iteratedDeriv_bessel_pow β j
  let C : ℝ := (2 * π)⁻¹ ^ k * 2 ^ k * ∫ ξ : ℝ, ‖iteratedDeriv k g ξ‖
  refine ⟨C, by positivity, fun θ hθc hθ y hy ↦ ?_⟩
  let R : ℝ := 2 * M + 2
  have hmβ_tg : mβ.HasTemperateGrowth := hasTemperateGrowth_besselSym β
  let S : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ mβ (𝓕⁻ θ)
  have hFS_coe : ((𝓕 S : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = 𝓕 (S : ℝ → ℂ) := rfl
  have hS_coe : (S : ℝ → ℂ) = fun ξ ↦ mβ ξ * (𝓕⁻ (θ : ℝ → ℂ)) ξ := funext fun ξ ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply hmβ_tg, smul_eq_mul, SchwartzMap.fourierInv_coe]
  have hder : iteratedDeriv j (𝓕 (S : ℝ → ℂ)) y =
      𝓕 (fun ξ : ℝ ↦ (-2 * π * Complex.I * ξ) ^ j • (S : ℝ → ℂ) ξ) y :=
    congrFun (Real.iteratedDeriv_fourier (N := ⊤) (fun n _ ↦ by
      have := (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (ξ : ℂ) ^ n) S).integrable (μ := volume)
      exact this.congr (ae_of_all _ fun ξ ↦ by
        have htg : (fun t : ℝ ↦ (t : ℂ) ^ n).HasTemperateGrowth := by fun_prop
        simp [SchwartzMap.smulLeftCLM_apply_apply htg])) (by simp)) y
  have hsep (u : ℝ) (hu : y - u ∈ {x : ℝ | R < |x|}) : 2 ≤ |u| ∧ |y - u| / 2 ≤ |u| := by
    have hyb : |y| ≤ M + 1 := abs_le.mpr hy
    have hgt : R < |y - u| := hu
    have htri : |y - u| - |y| ≤ |u| := by
      have := abs_sub_abs_le_abs_sub (y - u) y; simp only [sub_sub_cancel_left, abs_neg] at this
      linarith
    exact ⟨by linarith, by linarith⟩
  let wfun : ℝ → ℂ := fun u ↦ if u = 0 then 0 else ((-2 * π * Complex.I * u) ^ k)⁻¹ * θ (y - u)
  have hne_c (t : ℝ) (ht : t ≠ 0) : (-2 * π * Complex.I * (t : ℂ)) ^ k ≠ 0 :=
    pow_ne_zero k (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast ht))
  have hw_smooth : ContDiff ℝ ∞ wfun := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : u = 0
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hnot : y ∉ tsupport (θ : ℝ → ℂ) := fun h ↦ by
        have hgt : R < |y| := hθ h; have hyb : |y| ≤ M + 1 := abs_le.mpr hy; linarith
      have hsub : Tendsto (fun t : ℝ ↦ y - t) (𝓝 u) (𝓝 y) := by
        simpa [hu] using (tendsto_const_nhds.sub tendsto_id :
          Tendsto (fun t : ℝ ↦ y - t) (𝓝 (0 : ℝ)) (𝓝 (y - 0)))
      filter_upwards [hsub.eventually (notMem_tsupport_iff_eventuallyEq.mp hnot)] with t ht
      change (if t = 0 then 0 else ((-2 * π * Complex.I * t) ^ k)⁻¹ * θ (y - t)) = 0
      split_ifs <;> simp [ht]
    · have hc : ContDiffAt ℝ ∞
          (fun t : ℝ ↦ ((-2 * π * Complex.I * (t : ℂ)) ^ k)⁻¹ * θ (y - t)) u :=
        (((contDiff_const.mul Complex.ofRealCLM.contDiff).pow k).contDiffAt.inv (hne_c u hu)).mul
          ((θ.smooth ⊤).comp (contDiff_const.sub contDiff_id)).contDiffAt
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hu] with t ht
      have ht' : t ≠ 0 := ht
      simp only [wfun, ht', ↓reduceIte]
  have hw_cs : HasCompactSupport wfun := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((Homeomorph.subLeft y).isCompact_preimage.mpr hθc.isCompact) fun u hu ↦ ?_
    change y - u ∈ tsupport (θ : ℝ → ℂ)
    exact subset_tsupport _ fun h0 ↦ hu (by simp [wfun, h0])
  let w : 𝓢(ℝ, ℂ) := hw_cs.toSchwartzMap hw_smooth
  have hθ_eq (u : ℝ) : (-2 * π * Complex.I * (u : ℂ)) ^ k * w u = θ (y - u) := by
    change (-2 * π * Complex.I * (u : ℂ)) ^ k * wfun u = _
    by_cases hu : u = 0
    · subst hu; rw [sub_zero]
      have hnot : y ∉ tsupport (θ : ℝ → ℂ) := fun h ↦ by
        have hgt : R < |y| := hθ h; have hyb : |y| ≤ M + 1 := abs_le.mpr hy; linarith
      have h0 : θ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).self_of_nhds
      simp [wfun, h0, zero_pow (by omega : k ≠ 0)]
    · simp only [wfun, hu, ↓reduceIte, mul_inv_cancel_left₀ (hne_c u hu)]
  have hchar (ξ : ℝ) :
      Real.fourierChar (-(y * ξ)) • 𝓕⁻ (θ : ℝ → ℂ) ξ = iteratedDeriv k (𝓕 (w : ℝ → ℂ)) ξ := by
    rw [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    have hstep1 : ∫ x : ℝ, ((Real.fourierChar (-(y * ξ)) : ℂ) *
          (Real.fourierChar (inner ℝ x ξ) • θ x)) =
        ∫ u : ℝ, Real.fourierChar (-(u * ξ)) • θ (y - u) := by
      have hsub := integral_sub_left_eq_self
        (fun x : ℝ ↦ (Real.fourierChar (-(y * ξ)) : ℂ) * (Real.fourierChar (inner ℝ x ξ) • θ x))
        volume y
      rw [← hsub]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc, Real.inner_apply]
      congr 1; rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 2; ring
    rw [hstep1]
    have hstep2 : iteratedDeriv k (𝓕 (w : ℝ → ℂ)) ξ =
        𝓕 (fun u : ℝ ↦ (-2 * π * Complex.I * u) ^ k • w u) ξ :=
      congrFun (Real.iteratedDeriv_fourier (N := ⊤) (fun n _ ↦ by
        have := (SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ) ^ n) w).integrable (μ := volume)
        exact this.congr (ae_of_all _ fun t ↦ by
          have htg : (fun s : ℝ ↦ (s : ℂ) ^ n).HasTemperateGrowth := by fun_prop
          simp [SchwartzMap.smulLeftCLM_apply_apply htg])) (by simp)) ξ
    rw [hstep2, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Real.inner_apply, smul_eq_mul, hθ_eq u]
  have hid : iteratedDeriv j (𝓕 (S : ℝ → ℂ)) y =
      (-1 : ℂ) ^ k * ∫ ξ : ℝ, iteratedDeriv k g ξ * 𝓕 (w : ℝ → ℂ) ξ := by
    rw [hder, Real.fourier_eq]
    have hrew : (fun ξ : ℝ ↦ Real.fourierChar (-(inner ℝ ξ y)) •
        ((-2 * π * Complex.I * ξ) ^ j • (S : ℝ → ℂ) ξ)) =
        fun ξ : ℝ ↦ g ξ * iteratedDeriv k ((𝓕 w : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ := funext fun ξ ↦ by
      rw [hS_coe, smul_eq_mul, Real.inner_apply, mul_comm ξ y,
        show Real.fourierChar (-(y * ξ)) •
            ((-2 * π * Complex.I * ξ) ^ j * (mβ ξ * 𝓕⁻ (θ : ℝ → ℂ) ξ)) =
          ((-2 * π * Complex.I * ξ) ^ j * mβ ξ) *
            (Real.fourierChar (-(y * ξ)) • 𝓕⁻ (θ : ℝ → ℂ) ξ) by
          simp [Circle.smul_def, smul_eq_mul]; ring,
        hchar ξ]
      rfl
    rw [hrew]; exact integral_mul_iteratedDeriv_eq_of_temperate hg_tg (𝓕 w) k
  have hw_pt (u : ℝ) : ‖w u‖ ≤ (2 * π)⁻¹ ^ k * 2 ^ k * (|y - u|⁻¹ ^ 2 * ‖θ (y - u)‖) := by
    change ‖wfun u‖ ≤ _
    by_cases hmem : y - u ∈ tsupport (θ : ℝ → ℂ)
    · have ⟨hu2, hdiv⟩ := hsep u (hθ hmem)
      have hu0 : u ≠ 0 := by intro h; subst h; simp at hu2; linarith
      have hyu_gt : R < |y - u| := hθ hmem
      have hyu_pos : 0 < |y - u| := by linarith
      have h1 : |u|⁻¹ ≤ 2 * |y - u|⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : |y - u| / 2 * (2 * |y - u|⁻¹) = 1 := by field_simp
        nlinarith [show (0 : ℝ) < 2 * |y - u|⁻¹ by positivity]
      have h2 : |y - u|⁻¹ ^ k ≤ |y - u|⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hk2
      have hwu : wfun u = ((-2 * π * Complex.I * u) ^ k)⁻¹ * θ (y - u) := by
        simp only [wfun, hu0, ↓reduceIte]
      rw [hwu, norm_mul, norm_inv, norm_pow,
        show ‖(-2 : ℂ) * π * Complex.I * u‖ = (2 * π) * |u| by
          simp [abs_of_pos Real.pi_pos, Complex.norm_real, mul_assoc],
        mul_pow, mul_inv, ← inv_pow, ← inv_pow]
      calc (2 * π)⁻¹ ^ k * |u|⁻¹ ^ k * ‖θ (y - u)‖
          ≤ (2 * π)⁻¹ ^ k * (2 * |y - u|⁻¹) ^ k * ‖θ (y - u)‖ := by gcongr
        _ = (2 * π)⁻¹ ^ k * 2 ^ k * (|y - u|⁻¹ ^ k * ‖θ (y - u)‖) := by rw [mul_pow]; ring
        _ ≤ (2 * π)⁻¹ ^ k * 2 ^ k * (|y - u|⁻¹ ^ 2 * ‖θ (y - u)‖) := by gcongr
    · have h0 : θ (y - u) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hmem).self_of_nhds
      simp [wfun, h0]
  have hθ_int_w : Integrable (fun x : ℝ ↦ |x|⁻¹ ^ 2 * ‖θ x‖) volume := by
    have hcont : Continuous (fun x : ℝ ↦ |x|⁻¹ ^ 2 * ‖θ x‖) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x = 0
      · subst hx; refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hnot : (0 : ℝ) ∉ tsupport (θ : ℝ → ℂ) := fun h ↦ by
          have := hθ h; simp at this; linarith
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with t ht; simp [ht]
      · exact ((continuousAt_id.abs.inv₀ (abs_ne_zero.mpr hx)).pow 2).mul
          θ.continuous.norm.continuousAt
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      hθc.isCompact fun x hx ↦ subset_tsupport _ fun h0 ↦ by simp [h0] at hx)
  have hw_int_bd : ∫ u : ℝ, ‖w u‖ ≤ (2 * π)⁻¹ ^ k * 2 ^ k * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖ :=
    calc ∫ u : ℝ, ‖w u‖
        ≤ ∫ u : ℝ, (2 * π)⁻¹ ^ k * 2 ^ k * (|y - u|⁻¹ ^ 2 * ‖θ (y - u)‖) :=
          integral_mono (w.integrable (μ := volume)).norm
            ((hθ_int_w.comp_sub_left y).const_mul _) hw_pt
      _ = (2 * π)⁻¹ ^ k * 2 ^ k * ∫ u : ℝ, |y - u|⁻¹ ^ 2 * ‖θ (y - u)‖ := integral_const_mul _ _
      _ = (2 * π)⁻¹ ^ k * 2 ^ k * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖ := by
          rw [integral_sub_left_eq_self (fun x : ℝ ↦ |x|⁻¹ ^ 2 * ‖θ x‖) volume y]
  have hmain : ‖iteratedDeriv j (𝓕 (S : ℝ → ℂ)) y‖ ≤
      (∫ ξ : ℝ, ‖iteratedDeriv k g ξ‖) * ∫ u : ℝ, ‖w u‖ := by
    rw [hid, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖∫ ξ : ℝ, iteratedDeriv k g ξ * 𝓕 (w : ℝ → ℂ) ξ‖
        ≤ ∫ ξ : ℝ, ‖iteratedDeriv k g ξ * 𝓕 (w : ℝ → ℂ) ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, ‖iteratedDeriv k g ξ‖ * ∫ u : ℝ, ‖w u‖ :=
          integral_mono ((hg_int.mul_const (∫ u : ℝ, ‖w u‖)).mono'
              (((hg_tg.1.continuous_iteratedDeriv k (by simp)).mul
                (w.integrable (μ := volume)).continuous_fourier).norm.aestronglyMeasurable)
              (ae_of_all _ fun ξ ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
                exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _)
                  (norm_nonneg _)))
            (hg_int.mul_const _) fun ξ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)
      _ = (∫ ξ : ℝ, ‖iteratedDeriv k g ξ‖) * ∫ u : ℝ, ‖w u‖ := integral_mul_const _ _
  rw [hFS_coe]
  calc ‖iteratedDeriv j (𝓕 (S : ℝ → ℂ)) y‖
      ≤ (∫ ξ : ℝ, ‖iteratedDeriv k g ξ‖) * ∫ u : ℝ, ‖w u‖ := hmain
    _ ≤ (∫ ξ : ℝ, ‖iteratedDeriv k g ξ‖) *
          ((2 * π)⁻¹ ^ k * 2 ^ k * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖) :=
        mul_le_mul_of_nonneg_left hw_int_bd (integral_nonneg fun _ ↦ norm_nonneg _)
    _ = C * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖ := by simp only [C]; ring

private lemma memLp_inv_one_add_sq {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) p volume := by
  have hc : Continuous (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀
      fun x ↦ (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact memLp_top_of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by nlinarith))
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hpr : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal (by simp) hp_top).mpr hp
    rw [memLp_iff, eLpNorm_eq_eLpNorm' hp0 hp_top hc.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hfin : ∫⁻ x : ℝ, ‖(1 + x ^ 2)⁻¹‖ₑ ^ p.toReal < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_)
        (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2) (by norm_num)).2
      have hle1 : ‖(1 + x ^ 2)⁻¹‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal (by positivity)]
        exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by nlinarith))
      calc ‖(1 + x ^ 2)⁻¹‖ₑ ^ p.toReal ≤ ‖(1 + x ^ 2)⁻¹‖ₑ ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_ge hle1 hpr
        _ = ‖(1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2)‖ₑ := by
            simp [Real.norm_eq_abs, sq_abs, Real.rpow_neg_one]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg) hfin.ne

/-- **Compact-support Sobolev embedding across exponents**: for any interval `[a, b]`,
order `β : ℝ`, and `1 ≤ p ≤ q ≤ ∞`, there exists `C > 0` such that
`besselPotentialNorm p β f ≤ ENNReal.ofReal C * besselPotentialNorm q β f` for every `f : ℝ → ℂ`
supported in `[a, b]`. -/
theorem exists_besselPotentialNorm_le_of_support_subset_Icc (a b β : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, Function.support f ⊆ Icc a b →
      besselPotentialNorm p β f ≤ ENNReal.ofReal C * besselPotentialNorm q β f := by
  rcases eq_or_lt_of_le hpq with rfl | _
  · exact ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩
  have hq : 1 ≤ q := hp.trans hpq
  have hpf : Fact (1 ≤ p) := ⟨hp⟩
  have hqf : Fact (1 ≤ q) := ⟨hq⟩
  let q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have : q'.HolderConjugate q := (ENNReal.HolderConjugate.inv_one_sub_inv' hq).symm
  let M : ℝ := max |a| |b| + 1
  have hM : 1 ≤ M := by linarith [le_max_left |a| |b|, abs_nonneg a]
  let R : ℝ := 2 * M + 2
  have hR4 : 4 ≤ R := by linarith
  let U : Set ℝ := {x : ℝ | R < |x|}
  let φbump : ContDiffBump (0 : ℝ) := ⟨M, M + 1, by linarith, by linarith⟩
  have hφ_one : ∀ y ∈ Icc a b, φbump y = 1 := fun y hy ↦
    φbump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      change -(max |a| |b| + 1) ≤ y ∧ y ≤ max |a| |b| + 1
      exact ⟨by linarith [hy.1, neg_abs_le a, le_max_left |a| |b|],
             by linarith [hy.2, le_abs_self b, le_max_right |a| |b|]⟩)
  have hφ_supp : tsupport (φbump : ℝ → ℝ) ⊆ Icc (-(M + 1)) (M + 1) := fun y hy ↦ by
    have hcb : y ∈ closedBall (0 : ℝ) φbump.rOut := φbump.tsupport_eq ▸ hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hcb; exact hcb
  let mβ : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)
  let mNeg : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-β / 2) : ℝ) : ℂ)
  have hφ_tg : (fun y : ℝ ↦ (φbump y : ℂ)).HasTemperateGrowth :=
    (φbump.hasCompactSupport.comp_left Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp φbump.contDiff)
  let S_op : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    (fourierCLM ℂ 𝓢(ℝ, ℂ)).comp
      ((SchwartzMap.smulLeftCLM ℂ mβ).comp (fourierInvCLM ℂ 𝓢(ℝ, ℂ)))
  let T_op : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    (fourierCLM ℂ 𝓢(ℝ, ℂ)).comp
      ((SchwartzMap.smulLeftCLM ℂ mNeg).comp (fourierInvCLM ℂ 𝓢(ℝ, ℂ)))
  obtain ⟨k0, C1, hC1⟩ := SchwartzMap.eLpNorm_le_seminorm (𝕜 := ℂ) (E := ℝ) (F := ℂ) q' volume
  let qsem : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    ((Finset.Iic (k0, 0)).sup fun p ↦ schwartzSeminormFamily ℂ ℝ ℂ p).comp T_op.toLinearMap
  have hqsem_cont : Continuous qsem :=
    (Seminorm.continuous_finsetSup fun i _ ↦
      (schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm i).comp T_op.continuous
  obtain ⟨s, C2, -, hC2⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) qsem hqsem_cont
  choose Bφ hBφ0 hBφ using fun i ↦ exists_bound_iteratedDeriv_of_compact
    (Complex.ofRealCLM.contDiff.comp φbump.contDiff)
    (φbump.hasCompactSupport.comp_left Complex.ofReal_zero) i
  choose D hD0 hD using fun j ↦ exists_norm_iteratedDeriv_bessel_apply_le β M hM j
  let Dmn (m n : ℕ) : ℝ := (M + 1) ^ m *
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Bφ i * D (n - i)
  have hDmn0 (m n : ℕ) : 0 ≤ Dmn m n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBφ0 i)) (hD0 (n - i)))
  let Dtot : ℝ := ∑ mn ∈ s, Dmn mn.1 mn.2
  have hDtot0 : 0 ≤ Dtot := Finset.sum_nonneg fun mn _ ↦ hDmn0 mn.1 mn.2
  have hsem_bd (θ : 𝓢(ℝ, ℂ)) (hθc : HasCompactSupport (θ : ℝ → ℂ))
      (hθ : tsupport (θ : ℝ → ℂ) ⊆ U) (mn : ℕ × ℕ) :
      schwartzSeminormFamily ℂ ℝ ℂ mn
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (φbump y : ℂ)) (S_op θ)) ≤
        Dmn mn.1 mn.2 * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖ := by
    refine SchwartzMap.seminorm_le_bound ℂ mn.1 mn.2 _ (mul_nonneg (hDmn0 _ _)
      (integral_nonneg fun _ ↦ by positivity)) fun y ↦ ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hcoe : ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (φbump y : ℂ)) (S_op θ)) : ℝ → ℂ) =
        fun t ↦ (Complex.ofRealCLM ∘ φbump) t * (S_op θ : ℝ → ℂ) t := funext fun t ↦ by
      rw [SchwartzMap.smulLeftCLM_apply_apply hφ_tg, smul_eq_mul]; rfl
    rw [hcoe]
    by_cases hy : y ∈ Icc (-(M + 1)) (M + 1)
    · have hy_norm : ‖y‖ ≤ M + 1 := by rw [Real.norm_eq_abs, abs_le]; exact hy
      rw [iteratedDeriv_fun_mul
        (Complex.ofRealCLM.contDiff.comp (φbump.contDiff (n := mn.2))).contDiffAt
        ((S_op θ).smooth mn.2).contDiffAt]
      have hsum : ‖∑ i ∈ Finset.range (mn.2 + 1), (mn.2.choose i : ℂ) *
            iteratedDeriv i (Complex.ofRealCLM ∘ φbump) y *
            iteratedDeriv (mn.2 - i) (S_op θ : ℝ → ℂ) y‖ ≤
          (∑ i ∈ Finset.range (mn.2 + 1), (mn.2.choose i : ℝ) * Bφ i * D (mn.2 - i)) *
            ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖ := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (Finset.sum_mul _ _ _).symm)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hBφ i y) (Nat.cast_nonneg _))
          (hD (mn.2 - i) θ hθc hθ y hy) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hBφ0 i))).trans_eq (by ring)
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy_norm _) hsum (norm_nonneg _)
        (by positivity)).trans_eq (by simp only [Dmn]; ring)
    · have hev : (fun t : ℝ ↦ (Complex.ofRealCLM ∘ φbump) t * (S_op θ : ℝ → ℂ) t) =ᶠ[𝓝 y] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hy (hφ_supp h))] with t ht
        simp [ht]
      rw [hev.iteratedDeriv_eq mn.2, iteratedDeriv_const_zero, norm_zero, mul_zero]
      exact mul_nonneg (hDmn0 _ _) (integral_nonneg fun _ ↦ by positivity)
  let K : ℝ := (C1 : ℝ) * (C2 : ℝ) * Dtot; have hK0 : 0 ≤ K := by positivity
  let W1 : ℝ≥0∞ := volume (Icc (-R) R) ^ (1 / p.toReal - 1 / q.toReal)
  have hW1_ne : W1 ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (by simp)
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp
    · have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq_top hpq
      exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp_top)
        ((ENNReal.toReal_le_toReal hp_top hq_top).mpr hpq))
  let W2 : ℝ≥0∞ := eLpNorm (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) p volume
  have hW2_ne : W2 ≠ ⊤ := (memLp_inv_one_add_sq hp).eLpNorm_ne_top
  let C : ℝ := max 1 (W1.toReal + 2 * K * W2.toReal)
  refine ⟨C, by positivity, fun f hsupp ↦ ?_⟩
  by_cases htop : besselPotentialNorm q β f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  obtain ⟨_, u, g, hloc, hu, hg⟩ := besselPotentialNorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr htop)
  rw [besselPotentialNorm_eq_of_besselPotential_eq (hq := hqf) hloc hu hg]
  have hu_eq : u = besselPotential ℝ ℂ (-β) (g : 𝓢'(ℝ, ℂ)) :=
    ((besselPotential_neg_apply_eq_iff β (g : 𝓢'(ℝ, ℂ)) u).mpr hg).symm
  have hpair_bd (θ : 𝓢(ℝ, ℂ)) (hθc : HasCompactSupport (θ : ℝ → ℂ))
      (hθ : tsupport (θ : ℝ → ℂ) ⊆ U) :
      ‖∫ x : ℝ, θ x * g x‖ ≤ K * (eLpNorm (g : ℝ → ℂ) q volume).toReal *
        ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖ := by
    let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (φbump y : ℂ)) (S_op θ)
    have hge : ∫ x : ℝ, θ x * g x = ∫ x : ℝ, (T_op ψ) x * g x := by
      have h1 : (g : 𝓢'(ℝ, ℂ)) θ = ∫ x : ℝ, θ x * g x := by
        simp [Lp.toTemperedDistribution_apply, smul_eq_mul]
      have h2 : (g : 𝓢'(ℝ, ℂ)) θ = u (S_op θ) := by rw [← hg]; rfl
      have h3 : u (S_op θ) = u ψ := by
        rw [(hu (S_op θ)).2, (hu ψ).2]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [smul_eq_mul, ψ, SchwartzMap.smulLeftCLM_apply_apply hφ_tg]
        by_cases hy : y ∈ Icc a b
        · simp [hφ_one y hy]
        · simp [show f y = 0 from by_contra fun hne ↦ hy (hsupp hne)]
      have h4 : u ψ = (g : 𝓢'(ℝ, ℂ)) (T_op ψ) := by rw [hu_eq]; rfl
      have h5 : (g : 𝓢'(ℝ, ℂ)) (T_op ψ) = ∫ x : ℝ, (T_op ψ) x * g x := by
        simp [Lp.toTemperedDistribution_apply, smul_eq_mul]
      rw [← h1, h2, h3, h4, h5]
    have hsup_le : (s.sup fun mn ↦ schwartzSeminormFamily ℂ ℝ ℂ mn) ψ ≤
        Dtot * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖ :=
      Seminorm.finset_sup_apply_le (mul_nonneg hDtot0 (integral_nonneg fun _ ↦ by positivity))
        fun mn hmn ↦ (hsem_bd θ hθc hθ mn).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun mn' _ ↦ hDmn0 mn'.1 mn'.2) hmn)
          (integral_nonneg fun _ ↦ by positivity))
    have hT_bd : eLpNorm (T_op ψ : ℝ → ℂ) q' volume ≤
        ENNReal.ofReal (K * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖) :=
      calc eLpNorm (T_op ψ : ℝ → ℂ) q' volume
          ≤ C1 * ENNReal.ofReal (qsem ψ) := hC1 (T_op ψ)
        _ ≤ C1 * ENNReal.ofReal ((C2 : ℝ) *
              (s.sup fun mn ↦ schwartzSeminormFamily ℂ ℝ ℂ mn) ψ) := by gcongr; exact hC2 ψ
        _ ≤ C1 * ENNReal.ofReal ((C2 : ℝ) * (Dtot * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖)) := by gcongr
        _ = ENNReal.ofReal (K * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
            congr 1; simp only [K]; ring
    have hg_eq : eLpNorm (g : ℝ → ℂ) q volume =
        ENNReal.ofReal (eLpNorm (g : ℝ → ℂ) q volume).toReal :=
      (ENNReal.ofReal_toReal (Lp.memLp g).eLpNorm_ne_top).symm
    have he := calc ‖∫ x : ℝ, θ x * g x‖ₑ
        = ‖∫ x : ℝ, (T_op ψ) x * g x‖ₑ := by rw [hge]
      _ ≤ eLpNorm (T_op ψ : ℝ → ℂ) q' volume * eLpNorm (g : ℝ → ℂ) q volume :=
          TauCeti.enorm_integral_mul_le
      _ ≤ ENNReal.ofReal (K * ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖) * eLpNorm (g : ℝ → ℂ) q volume := by
          gcongr
      _ = ENNReal.ofReal (K * (eLpNorm (g : ℝ → ℂ) q volume).toReal *
            ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θ x‖) := by
          conv_lhs => rw [hg_eq]
          rw [← ENNReal.ofReal_mul (mul_nonneg hK0 (integral_nonneg fun _ ↦ by positivity))]
          congr 1; ring
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK0 ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ by positivity))] at hto
  let b_n : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
    ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity,
      inv_strictAnti₀ (by positivity) (by linarith)⟩
  have hbn_lim : Tendsto (fun n : ℕ ↦ (b_n n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbn_rat : ∀ᶠ n : ℕ in atTop, (b_n n).rOut ≤ 2 * (b_n n).rIn :=
    Eventually.of_forall fun n ↦ by
      change ((n : ℝ) + 1)⁻¹ ≤ 2 * (2 * ((n : ℝ) + 1))⁻¹; field_simp; rfl
  have hae_pt : ∀ᵐ x₀ : ℝ ∂volume,
      x₀ ∈ U → ‖g x₀‖ ≤ K * (eLpNorm (g : ℝ → ℂ) q volume).toReal * |x₀|⁻¹ ^ 2 := by
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hbn_lim hbn_rat ((Lp.memLp g).locallyIntegrable hq)] with x₀ hconv hx₀
    have hx₀' : R < |x₀| := hx₀
    have hev : ∀ᶠ n : ℕ in atTop,
        ‖((b_n n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : ℝ → ℂ)) x₀‖ ≤
          K * (eLpNorm (g : ℝ → ℂ) q volume).toReal * (|x₀| - (b_n n).rOut)⁻¹ ^ 2 := by
      filter_upwards [hbn_lim.eventually (Iio_mem_nhds (half_pos (sub_pos.mpr hx₀')))] with n hn
      let θfun : ℝ → ℂ := fun x ↦ ((b_n n).normed volume (x₀ - x) : ℂ)
      have hθ_cd : ContDiff ℝ ∞ θfun :=
        Complex.ofRealCLM.contDiff.comp (((b_n n).contDiff_normed).comp
          (contDiff_const.sub contDiff_id))
      have hθ_sub : Function.support θfun ⊆ closedBall x₀ (b_n n).rOut := fun x hx ↦ by
        have hne : (b_n n).normed volume (x₀ - x) ≠ 0 := fun h ↦ hx (by simp [θfun, h])
        have hm : x₀ - x ∈ ball (0 : ℝ) (b_n n).rOut := by
          rw [← (b_n n).support_normed_eq (μ := volume)]; exact Function.mem_support.mpr hne
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hm
        rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]; exact hm.le
      have hθ_cs : HasCompactSupport θfun :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hθ_sub
      let θS : 𝓢(ℝ, ℂ) := hθ_cs.toSchwartzMap hθ_cd
      have hθ_U : tsupport (θS : ℝ → ℂ) ⊆ U := by
        refine (closure_minimal hθ_sub isClosed_closedBall).trans fun x hx ↦ ?_
        rw [Metric.mem_closedBall, Real.dist_eq] at hx
        have := abs_sub_abs_le_abs_sub x₀ x; rw [abs_sub_comm] at this
        change R < |x|; linarith [show (b_n n).rOut < (|x₀| - R) / 2 from hn]
      have hconv_eq : ((b_n n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (g : ℝ → ℂ)) x₀ = ∫ x : ℝ, θS x * g x := by
        rw [convolution_eq_swap]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [θS, θfun])
      have hint_w : ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θS x‖ ≤ (|x₀| - (b_n n).rOut)⁻¹ ^ 2 := by
        have hpt (x : ℝ) : |x|⁻¹ ^ 2 * ‖θS x‖ ≤
            (|x₀| - (b_n n).rOut)⁻¹ ^ 2 * (b_n n).normed volume (x₀ - x) := by
          have hnn : 0 ≤ (b_n n).normed volume (x₀ - x) := (b_n n).nonneg_normed _
          have hnorm : ‖θS x‖ = (b_n n).normed volume (x₀ - x) := by
            change ‖((b_n n).normed volume (x₀ - x) : ℂ)‖ = _
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
          rw [hnorm]
          by_cases hx : x ∈ closedBall x₀ (b_n n).rOut
          · rw [Metric.mem_closedBall, Real.dist_eq] at hx
            have := abs_sub_abs_le_abs_sub x₀ x; rw [abs_sub_comm] at this
            have hpos_r : 0 < |x₀| - (b_n n).rOut := by
              have : (b_n n).rOut < (|x₀| - R) / 2 := hn; linarith
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
              (inv_anti₀ hpos_r (by linarith)) 2) hnn
          · have h0 : (b_n n).normed volume (x₀ - x) = 0 := by
              simpa [θfun] using (by_contra fun hne ↦ hx (hθ_sub hne) : θfun x = 0)
            simp [h0]
        have hint1 : Integrable (fun x : ℝ ↦ (b_n n).normed volume (x₀ - x)) volume :=
          ((b_n n).integrable_normed).comp_sub_left x₀
        have hint0 : Integrable (fun x : ℝ ↦ |x|⁻¹ ^ 2 * ‖θS x‖) volume :=
          (hint1.const_mul ((|x₀| - (b_n n).rOut)⁻¹ ^ 2)).mono'
            ((continuous_abs.measurable.inv.pow_const 2).mul
              θS.continuous.norm.measurable).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
        calc ∫ x : ℝ, |x|⁻¹ ^ 2 * ‖θS x‖
            ≤ ∫ x : ℝ, (|x₀| - (b_n n).rOut)⁻¹ ^ 2 * (b_n n).normed volume (x₀ - x) :=
              integral_mono hint0 (hint1.const_mul _) hpt
          _ = (|x₀| - (b_n n).rOut)⁻¹ ^ 2 * ∫ x : ℝ, (b_n n).normed volume (x₀ - x) :=
              integral_const_mul _ _
          _ = (|x₀| - (b_n n).rOut)⁻¹ ^ 2 := by
              rw [integral_sub_left_eq_self, (b_n n).integral_normed, mul_one]
      rw [hconv_eq]
      exact (hpair_bd θS hθ_cs hθ_U).trans (mul_le_mul_of_nonneg_left hint_w
        (mul_nonneg hK0 ENNReal.toReal_nonneg))
    have hlim_r : Tendsto (fun n : ℕ ↦ K * (eLpNorm (g : ℝ → ℂ) q volume).toReal *
        (|x₀| - (b_n n).rOut)⁻¹ ^ 2) atTop
        (𝓝 (K * (eLpNorm (g : ℝ → ℂ) q volume).toReal * |x₀|⁻¹ ^ 2)) :=
      (((by simpa using tendsto_const_nhds.sub hbn_lim :
        Tendsto (fun n : ℕ ↦ |x₀| - (b_n n).rOut) atTop (𝓝 |x₀|)).inv₀
        (by linarith [show R < |x₀| from hx₀])).pow 2).const_mul _
    exact le_of_tendsto_of_tendsto hconv.norm hlim_r hev
  have hU_meas : MeasurableSet U := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hsplit_eq : (g : ℝ → ℂ) = (Icc (-R) R).indicator g + U.indicator g := funext fun x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · have hnot : x ∉ U := by change ¬ (R < |x|); rw [not_lt, abs_le]; exact hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hnot]
    · have hmem : x ∈ U := by change R < |x|; by_contra hle; exact hx (abs_le.mp (not_lt.mp hle))
      simp [Set.indicator_of_notMem hx, Set.indicator_of_mem hmem]
  have hbd_in : eLpNorm ((Icc (-R) R).indicator (g : ℝ → ℂ)) p volume ≤
      W1 * eLpNorm (g : ℝ → ℂ) q volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
      (Lp.aestronglyMeasurable g).restrict).trans ?_
    rw [mul_comm, Measure.restrict_apply_univ]
    gcongr; exact Measure.restrict_le_self
  have hbd_out : eLpNorm (U.indicator (g : ℝ → ℂ)) p volume ≤
      ENNReal.ofReal (2 * K) * W2 * eLpNorm (g : ℝ → ℂ) q volume := by
    have hpt_ae : ∀ᵐ x ∂volume, ‖U.indicator (g : ℝ → ℂ) x‖ ≤
        (2 * K * (eLpNorm (g : ℝ → ℂ) q volume).toReal) * (1 + x ^ 2)⁻¹ := by
      filter_upwards [hae_pt] with x hx
      by_cases hmem : x ∈ U
      · rw [Set.indicator_of_mem hmem]
        have hxgt : R < |x| := hmem
        have hxsq : 0 < x ^ 2 := by nlinarith [sq_abs x]
        have hinv : |x|⁻¹ ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
          rw [inv_pow, sq_abs, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hxsq (by positivity)]
          nlinarith [sq_abs x]
        calc ‖g x‖ ≤ K * (eLpNorm (g : ℝ → ℂ) q volume).toReal * |x|⁻¹ ^ 2 := hx hmem
          _ ≤ K * (eLpNorm (g : ℝ → ℂ) q volume).toReal * (2 * (1 + x ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv (mul_nonneg hK0 ENNReal.toReal_nonneg)
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
    refine (eLpNorm_mono_ae_real ((Lp.aestronglyMeasurable g).indicator hU_meas) hpt_ae).trans ?_
    rw [show (fun x : ℝ ↦ 2 * K * (eLpNorm (g : ℝ → ℂ) q volume).toReal * (1 + x ^ 2)⁻¹) =
        (2 * K * (eLpNorm (g : ℝ → ℂ) q volume).toReal) • fun x : ℝ ↦ (1 + x ^ 2)⁻¹ from rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (Lp.memLp g).eLpNorm_ne_top]
    exact le_of_eq (by ring)
  have hgp_le : eLpNorm (g : ℝ → ℂ) p volume ≤
      ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) q volume := by
    calc eLpNorm (g : ℝ → ℂ) p volume
        = eLpNorm ((Icc (-R) R).indicator (g : ℝ → ℂ) + U.indicator (g : ℝ → ℂ)) p volume := by
          rw [← hsplit_eq]
      _ ≤ eLpNorm ((Icc (-R) R).indicator (g : ℝ → ℂ)) p volume +
            eLpNorm (U.indicator (g : ℝ → ℂ)) p volume := eLpNorm_add_le hp
      _ ≤ W1 * eLpNorm (g : ℝ → ℂ) q volume +
            ENNReal.ofReal (2 * K) * W2 * eLpNorm (g : ℝ → ℂ) q volume := add_le_add hbd_in hbd_out
      _ = (W1 + ENNReal.ofReal (2 * K) * W2) * eLpNorm (g : ℝ → ℂ) q volume := by ring
      _ ≤ ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) q volume := by
          gcongr
          rw [← ENNReal.ofReal_toReal hW1_ne, ← ENNReal.ofReal_toReal hW2_ne,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hmemp : MemLp (g : ℝ → ℂ) p volume :=
    lt_of_le_of_lt hgp_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp g).eLpNorm_lt_top)
  let gp : Lp ℂ p volume := hmemp.toLp (g : ℝ → ℂ)
  have hgp_eq : besselPotential ℝ ℂ β u = (gp : 𝓢'(ℝ, ℂ)) := by
    rw [hg]; ext φ
    rw [Lp.toTemperedDistribution_apply g φ, Lp.toTemperedDistribution_apply gp φ]
    exact integral_congr_ae (hmemp.coeFn_toLp.symm.mono fun x hx ↦ by simp [gp, hx])
  rw [besselPotentialNorm_eq_of_besselPotential_eq (hq := hpf) hloc hu hgp_eq,
    eLpNorm_congr_ae hmemp.coeFn_toLp]
  exact hgp_le

/-- Specialization of `exists_besselPotentialNorm_le_of_support_subset_Icc` to `p = 2 ≤ q ≤ ∞`. -/
theorem exists_besselPotentialNorm_two_le_of_support_subset_Icc (a b β : ℝ) {q : ℝ≥0∞}
    (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, Function.support f ⊆ Icc a b →
      besselPotentialNorm 2 β f ≤ ENNReal.ofReal C * besselPotentialNorm q β f :=
  exists_besselPotentialNorm_le_of_support_subset_Icc a b β one_le_two hq

end CompactSupportEmbedding


/-! ### 7. One-dimensional Sobolev embedding and sharpness witness -/

section OneDimSobolevEmbedding

/-- **1D Sobolev embedding `H^{β, 2}(ℝ) ↪ L^∞(ℝ)` for `β > 1 / 2`** (general a.e. form): if
`besselPotentialNorm 2 β f < ⊤`, then `‖f x‖ ≤ C * (besselPotentialNorm 2 β f).toReal` a.e. -/
theorem exists_ae_norm_le_mul_besselPotentialNorm_two {β : ℝ} (hβ : 1 / 2 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, besselPotentialNorm 2 β f < ⊤ →
      ∀ᵐ x ∂(volume : Measure ℝ), ‖f x‖ ≤ C * (besselPotentialNorm 2 β f).toReal := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace (E := ℝ) (F := ℂ) (s := β)
      (by simp; linarith)
  refine ⟨max C 1, by positivity, fun f hf ↦ ?_⟩
  obtain ⟨_, u, g, hloc, hu, hg⟩ := besselPotentialNorm_lt_top_iff.mp hf
  have hmem : MemSobolev β 2 u := ⟨g, hg⟩
  have hmem0 : MemSobolev 0 2 u := hmem.mono (by linarith)
  obtain ⟨v, hv⟩ := memSobolev_zero_iff.mp hmem0
  have hvf : (v : ℝ → ℂ) =ᵐ[volume] f :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq v hloc fun φ ↦ by rw [← hv, (hu φ).2]
  have hv_mem : MemSobolev β 2 (v : 𝓢'(ℝ, ℂ)) := hv ▸ hmem
  have hnorm_eq : (besselPotentialNorm 2 β f).toReal = ‖hv_mem.toBesselPotentialSpace‖ := by
    rw [← besselPotentialNorm_congr_ae hvf, besselPotentialNorm_lp_eq_enorm v hv_mem,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [hnorm_eq]
  filter_upwards [hC hv_mem, hvf] with x hx1 hx2
  rw [← hx2]; exact hx1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))

/-- **1D Sobolev embedding `H^{β, 2}(ℝ) ↪ L^∞(ℝ)` for `β > 1 / 2`** (Schwartz form):
pointwise evaluation is bounded by `C * (besselPotentialNorm 2 β f).toReal`. -/
theorem exists_norm_le_mul_besselPotentialNorm_two_schwartz {β : ℝ} (hβ : 1 / 2 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : 𝓢(ℝ, ℂ)) (x : ℝ),
      ‖f x‖ ≤ C * (besselPotentialNorm 2 β (f : ℝ → ℂ)).toReal := by
  obtain ⟨C, hC0, hC⟩ := exists_ae_norm_le_mul_besselPotentialNorm_two hβ
  refine ⟨C, hC0, fun f x ↦ ?_⟩
  have hfin : besselPotentialNorm 2 β (f : ℝ → ℂ) < ⊤ := by
    rw [besselPotentialNorm_schwartzMap_eq]; exact eNorm_lt_top
  have hae := hC (f : ℝ → ℂ) hfin
  by_contra hlt; push Not at hlt
  have hopen : IsOpen {y : ℝ | C * (besselPotentialNorm 2 β (f : ℝ → ℂ)).toReal < ‖f y‖} :=
    isOpen_lt continuous_const f.continuous.norm
  exact (hopen.measure_pos volume ⟨x, hlt⟩).ne'
    (measure_mono_null (fun y hy ↦ show ¬ ‖f y‖ ≤ _ from not_le_of_gt hy) hae)

private lemma eLpNorm_fourier_dilate_le {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {β' : ℝ} (hβ' : 0 ≤ β') {R : ℝ} (hR : 1 ≤ R) :
    besselPotentialNorm 2 β' (fun x : ℝ ↦ φ (R * x)) ≤
      ENNReal.ofReal (R ^ (β' - 1 / 2)) * besselPotentialNorm 2 β' φ := by
  have hRpos : 0 < R := by linarith
  have hint : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hc
  have hintR : Integrable (fun x : ℝ ↦ φ (R * x)) volume :=
    (hφ.continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hRpos.ne')
  rw [besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable β' hintR,
    besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable β' hint]
  have hFR (ξ : ℝ) : 𝓕 (fun x : ℝ ↦ φ (R * x)) ξ = R⁻¹ • 𝓕 φ (R⁻¹ * ξ) := by
    simpa [smul_eq_mul, abs_of_pos hRpos] using TauCeti.fourier_comp_smul φ R ξ
  have hcont {g : ℝ → ℂ} (hg : Continuous g) :
      Continuous (fun ξ : ℝ ↦ ((1 + ‖ξ‖ ^ 2) ^ (β' / 2) : ℝ) • g ξ) :=
    ((by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖ ^ 2).ne').smul hg
  let g0 : ℝ → ℂ := fun u ↦ ((1 + ‖u‖ ^ 2) ^ (β' / 2) : ℝ) • 𝓕 φ u
  have hg0 : Continuous g0 := hcont hint.continuous_fourier
  have hpt (ξ : ℝ) : ‖((1 + ‖ξ‖ ^ 2) ^ (β' / 2) : ℝ) • 𝓕 (fun x : ℝ ↦ φ (R * x)) ξ‖ ≤
      ‖(R ^ (β' - 1) : ℝ) • g0 (R⁻¹ * ξ)‖ := by
    have h1x (u : ℝ) : 0 ≤ (1 + ‖u‖ ^ 2) ^ (β' / 2) := Real.rpow_nonneg (by positivity) _
    simp only [g0]
    rw [hFR ξ, norm_smul, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (h1x ξ), Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _), Real.norm_of_nonneg (h1x (R⁻¹ * ξ))]
    have h1 : 1 + ‖ξ‖ ^ 2 ≤ R ^ 2 * (1 + ‖R⁻¹ * ξ‖ ^ 2) := by
      simp only [Real.norm_eq_abs, sq_abs]
      have : R ^ 2 * (R⁻¹ * ξ) ^ 2 = ξ ^ 2 := by field_simp
      nlinarith [one_le_pow₀ hR (n := 2)]
    have h2 : (1 + ‖ξ‖ ^ 2) ^ (β' / 2) ≤ R ^ β' * (1 + ‖R⁻¹ * ξ‖ ^ 2) ^ (β' / 2) :=
      (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hRpos.le, show ((2 : ℕ) : ℝ) * (β' / 2) = β' by push_cast; ring])
    calc (1 + ‖ξ‖ ^ 2) ^ (β' / 2) * (R⁻¹ * ‖𝓕 φ (R⁻¹ * ξ)‖)
        ≤ (R ^ β' * (1 + ‖R⁻¹ * ξ‖ ^ 2) ^ (β' / 2)) * (R⁻¹ * ‖𝓕 φ (R⁻¹ * ξ)‖) := by gcongr
      _ = R ^ (β' - 1) * ((1 + ‖R⁻¹ * ξ‖ ^ 2) ^ (β' / 2) * ‖𝓕 φ (R⁻¹ * ξ)‖) := by
          rw [Real.rpow_sub hRpos, Real.rpow_one]; ring
  have hg0R : AEStronglyMeasurable (fun ξ : ℝ ↦ g0 (R⁻¹ * ξ)) volume :=
    (hg0.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  calc eLpNorm _ 2 volume
      ≤ eLpNorm ((R ^ (β' - 1) : ℝ) • fun ξ : ℝ ↦ g0 (R⁻¹ * ξ)) 2 volume :=
        eLpNorm_mono_ae (hcont hintR.continuous_fourier).aestronglyMeasurable (ae_of_all _ hpt)
    _ = ENNReal.ofReal (R ^ (β' - 1)) * eLpNorm (fun ξ : ℝ ↦ g0 (R⁻¹ * ξ)) 2 volume := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hRpos.le _)]
    _ = ENNReal.ofReal (R ^ (β' - 1)) *
          (ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * eLpNorm g0 2 volume) := by
        congr 1
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg0R,
          eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg0.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
        simp only [ENNReal.toReal_ofNat, one_div]
        have hmap : ∫⁻ ξ : ℝ, ‖g0 (R⁻¹ * ξ)‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal R * ∫⁻ u : ℝ, ‖g0 u‖ₑ ^ (2 : ℝ) := by
          rw [← lintegral_map (hg0.measurable.eNorm.pow_const _) (measurable_const_mul R⁻¹),
            Real.map_volume_mul_left (inv_ne_zero hRpos.ne'), lintegral_smul_measure,
            inv_inv, abs_of_pos hRpos]; rfl
        rw [hmap, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.ofReal_rpow_of_nonneg hRpos.le (by norm_num)]
    _ = ENNReal.ofReal (R ^ (β' - 1 / 2)) * eLpNorm g0 2 volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hRpos.le _),
          ← Real.rpow_add hRpos]; ring_nf

private def zeroBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma exists_dilated_bump_schwartz {R : ℝ} (hR : 1 ≤ R) :
    ∃ f : 𝓢(ℝ, ℂ), (∀ x : ℝ, f x = (zeroBump (R * x) : ℂ)) ∧
      Function.support (f : ℝ → ℂ) ⊆ Ioo (-1 : ℝ) 1 ∧ f 0 = 1 := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsupp : Function.support (fun x : ℝ ↦ (zeroBump (R * x) : ℂ)) ⊆ Ioo (-1 : ℝ) 1 := by
    intro x hx
    have hb : R * x ∈ Metric.ball (0 : ℝ) zeroBump.rOut :=
      zeroBump.support_eq ▸ Function.mem_support.mpr fun h ↦ hx (by simp [h])
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hRpos] at hb
    change R * |x| < 1 / 2 at hb
    exact abs_lt.mp (by linarith [mul_le_mul_of_nonneg_right hR (abs_nonneg x)])
  have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ (zeroBump (R * x) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp zeroBump.contDiff).comp (contDiff_const.mul contDiff_id)
  refine ⟨(HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (hsupp.trans Ioo_subset_Icc_self)).toSchwartzMap hcd, fun _ ↦ rfl, hsupp, ?_⟩
  have h0 : zeroBump 0 = 1 := zeroBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]; change (0 : ℝ) ≤ 1 / 4; norm_num)
  change (zeroBump (R * 0) : ℂ) = 1; simp [mul_zero, h0]

/-- **Sharpness witness for `β < 1 / 2`**: no constant `C` bounds `‖f 0‖` by
`C * (besselPotentialNorm 2 β f).toReal` even over smooth functions supported in `(-1, 1)`. -/
theorem not_exists_pointwise_bound_of_lt_half {β : ℝ} (hβ : β < 1 / 2) :
    ¬ ∃ C : ℝ, ∀ f : 𝓢(ℝ, ℂ), Function.support (f : ℝ → ℂ) ⊆ Ioo (-1 : ℝ) 1 →
      ‖f 0‖ ≤ C * (besselPotentialNorm 2 β (f : ℝ → ℂ)).toReal := by
  rintro ⟨C, hC⟩
  let β' : ℝ := max β 0
  obtain ⟨f₁, hf₁, -, -⟩ := exists_dilated_bump_schwartz (R := 1) le_rfl
  have hφ_fin : besselPotentialNorm 2 β' (fun x : ℝ ↦ (zeroBump x : ℂ)) ≠ ⊤ := by
    rw [show (fun x : ℝ ↦ (zeroBump x : ℂ)) = (f₁ : ℝ → ℂ) from funext fun x ↦ by
      simpa [one_mul] using (hf₁ x).symm, besselPotentialNorm_schwartzMap_eq]; exact eNorm_ne_top
  let M : ℝ := (besselPotentialNorm 2 β' (fun x : ℝ ↦ (zeroBump x : ℂ))).toReal
  have hlim : Tendsto (fun R : ℝ ↦ max C 0 * (R ^ (β' - 1 / 2) * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ R ^ (β' - 1 / 2)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < -(β' - 1 / 2) by
        have : β' < 1 / 2 := max_lt hβ (by norm_num); linarith)).congr fun _ ↦ by rw [neg_neg]
    simpa using (h1.mul_const M).const_mul (max C 0)
  obtain ⟨R, hRlt, hR1⟩ :=
    ((hlim.eventually (Iio_mem_nhds zero_lt_one)).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨fR, hfR, hfR_supp, hfR0⟩ := exists_dilated_bump_schwartz hR1
  have hfinR : besselPotentialNorm 2 β' (fR : ℝ → ℂ) ≠ ⊤ := by
    rw [besselPotentialNorm_schwartzMap_eq]; exact eNorm_ne_top
  have hR_bd : (besselPotentialNorm 2 β' (fR : ℝ → ℂ)).toReal ≤ R ^ (β' - 1 / 2) * M := by
    rw [show (fR : ℝ → ℂ) = fun x : ℝ ↦ (zeroBump (R * x) : ℂ) from funext hfR]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_fin)
      (eLpNorm_fourier_dilate_le (Complex.ofRealCLM.contDiff.comp zeroBump.contDiff)
        (zeroBump.hasCompactSupport.comp_left Complex.ofReal_zero) (le_max_right β 0) hR1)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)] at h
  have hcontr : (1 : ℝ) ≤ max C 0 * (R ^ (β' - 1 / 2) * M) :=
    calc (1 : ℝ) ≤ C * (besselPotentialNorm 2 β (fR : ℝ → ℂ)).toReal := by
          have h := hC fR hfR_supp; rwa [hfR0, norm_one] at h
      _ ≤ max C 0 * (besselPotentialNorm 2 β (fR : ℝ → ℂ)).toReal :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) ENNReal.toReal_nonneg
      _ ≤ max C 0 * (besselPotentialNorm 2 β' (fR : ℝ → ℂ)).toReal :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono hfinR (besselPotentialNorm_two_mono (le_max_left β 0) _))
            (le_max_right C 0)
      _ ≤ max C 0 * (R ^ (β' - 1 / 2) * M) := mul_le_mul_of_nonneg_left hR_bd (le_max_right C 0)
  exact not_le_of_gt hRlt hcontr

/-- Specialization of `not_exists_pointwise_bound_of_lt_half` without support restriction. -/
theorem not_exists_pointwise_bound_schwartz_of_lt_half {β : ℝ} (hβ : β < 1 / 2) :
    ¬ ∃ C : ℝ, ∀ f : 𝓢(ℝ, ℂ),
      ‖f 0‖ ≤ C * (besselPotentialNorm 2 β (f : ℝ → ℂ)).toReal := fun ⟨C, hC⟩ ↦
  not_exists_pointwise_bound_of_lt_half hβ ⟨C, fun f _ ↦ hC f⟩

end OneDimSobolevEmbedding

end TemperedDistribution
