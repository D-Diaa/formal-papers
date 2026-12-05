module

public import PaperLib.NumericalAnalysis.TimeIntegration.SchrodingerStrang
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Sharpness of `C_b⁴` Regularity for Schrödinger Strang Splitting

Establishes a quantitative sharpness counterexample on `E = ℝ` showing that `V ∈ C_b²(ℝ, ℝ; 1)`
alone is strictly insufficient for an `O(h³)` local (or `O(t_n h²)` global) Strang splitting error
bound on `H²`-bounded exact solutions of `i ∂_t ψ = -Δ ψ + V ψ`.

## Main declarations

* `SchrodingerSplitting.hasBoundedDerivs_oscillatoryCos`: uniform `C_b²(ℝ, ℝ; 1)` bound for the
  oscillatory cosine family `V_ω(x) = ω⁻² cos(ω x)` (`ω ≥ 1`).
* `SchrodingerSplitting.exists_cb2_strangStep_quadratic_lower_bound`: universal `Ω(h²)` one-step
  Strang error lower bound at `h = 2π / ω²` on uniformly `H²`-bounded solutions.
* `SchrodingerSplitting.exists_cb2_strangStep_sub_exact_lower_bound`: failure of any uniform
  `C h³ C₀` one-step (and `C (n h) h² C₀` global) bound under `V ∈ C_b²(ℝ, ℝ; 1)`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform TemperedDistribution InnerProductSpace
open PaperLib.Analysis.PDE.SchrodingerSobolev
open TauCeti (schrodingerPropagator phaseSymbol laplacianSymbol)
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace

namespace SchrodingerSplitting

section Cb2Sharpness

private lemma h02' : (0 : ℝ) ≤ 2 := by norm_num

private theorem norm_sp' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    ‖schrodingerPropagator ℂ t u‖ = ‖u‖ := TauCeti.norm_phasePropagator_apply laplacianSymbol t u

private theorem sp_add' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t₁ t₂ : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    schrodingerPropagator ℂ (t₁ + t₂) u =
      schrodingerPropagator ℂ t₁ (schrodingerPropagator ℂ t₂ u) :=
  TauCeti.phasePropagator_add_apply laplacianSymbol t₁ t₂ u

private theorem sp_zero' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : Lp ℂ 2 (volume : Measure E)) : schrodingerPropagator ℂ 0 u = u := by simp

private theorem mulPotentialOp_congr' {V : ℝ → ℝ} {M₁ M₂ : ℝ} (h1 : HasBoundedDerivs 0 V M₁)
    (h2 : HasBoundedDerivs 0 V M₂) : mulPotentialOp h1 = mulPotentialOp h2 := by
  ext1 u; apply Lp.ext
  filter_upwards [coeFn_mulPotentialOp h1 u, coeFn_mulPotentialOp h2 u] with x h₁ h₂; rw [h₁, h₂]

private theorem potentialPropagator_congr' {V : ℝ → ℝ} {M₁ M₂ : ℝ} (h1 : HasBoundedDerivs 0 V M₁)
    (h2 : HasBoundedDerivs 0 V M₂) (t : ℝ) :
    potentialPropagator h1 t = potentialPropagator h2 t := by
  ext1 u; apply Lp.ext
  filter_upwards [coeFn_potentialPropagator h1 t u, coeFn_potentialPropagator h2 t u] with x h₁ h₂
  rw [h₁, h₂]

private theorem isSchrodingerH2Solution_congr' {V : ℝ → ℝ} {M₁ M₂ : ℝ}
    (h1 : HasBoundedDerivs 0 V M₁) (h2 : HasBoundedDerivs 0 V M₂) {ψ : ℝ → H^{2}(ℝ, ℂ)}
    {a b : ℝ} : IsSchrodingerH2Solution h1 ψ a b ↔ IsSchrodingerH2Solution h2 ψ a b := by
  rw [isSchrodingerH2Solution_iff, isSchrodingerH2Solution_iff, mulPotentialOp_congr' h1 h2]

private theorem isSchrodingerH2Solution_mono' {V : ℝ → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    {ψ : ℝ → H^{2}(ℝ, ℂ)} {a b a' b' : ℝ} (hsub : Set.Icc a' b' ⊆ Set.Icc a b)
    (hψ : IsSchrodingerH2Solution hV ψ a b) : IsSchrodingerH2Solution hV ψ a' b' := by
  rw [isSchrodingerH2Solution_iff] at hψ ⊢
  exact ⟨hψ.1.mono hsub, fun t ht ↦ (hψ.2 t (hsub ht)).mono hsub⟩

private theorem continuous_sp_uncurry' :
    Continuous fun p : ℝ × Lp ℂ 2 (volume : Measure ℝ) ↦ schrodingerPropagator ℂ p.1 p.2 := by
  let e := BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2
  have hfun : (fun p : ℝ × Lp ℂ 2 (volume : Measure ℝ) ↦ schrodingerPropagator ℂ p.1 p.2) =
      fun p ↦ e (schrodingerPropagatorH ℂ 0 p.1 (e.symm p.2)) := by
    ext1 p; rw [BesselPotentialSpace.toLpₗᵢ_apply, toLp_schrodingerPropagatorH,
      ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hfun]
  exact e.continuous.comp <| (continuous_schrodingerPropagatorH_uncurry (E := ℝ) (F := ℂ)
    0).comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))

private theorem intervalIntegrable_sp_mul_sp' {V : ℝ → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (t a b : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    IntervalIntegrable (fun σ ↦ schrodingerPropagator ℂ (t - σ)
      (mulPotentialOp hV (schrodingerPropagator ℂ σ v))) volume a b :=
  (continuous_sp_uncurry'.comp <| (continuous_const.sub continuous_id).prodMk
    ((mulPotentialOp hV).continuous.comp
      (TauCeti.continuous_phasePropagator_apply laplacianSymbol v))).intervalIntegrable a b

private theorem norm_integral_zero_le_mul_pow_div' {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : ℝ → X} {h C : ℝ} {n : ℕ} (hh : 0 ≤ h)
    (hbd : ∀ s ∈ Set.Ioc 0 h, ‖f s‖ ≤ C * s ^ n) :
    ‖∫ s in (0 : ℝ)..h, f s‖ ≤ C * h ^ (n + 1) / (n + 1 : ℝ) := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hprim (s : ℝ) : HasDerivAt (fun r : ℝ ↦ C * r ^ (n + 1) / (n + 1 : ℝ)) (C * s ^ n) s :=
    (((hasDerivAt_id s).pow (n + 1)).const_mul C).div_const (n + 1 : ℝ)
      |>.congr_deriv (by simp only [id_eq, Nat.add_sub_cancel]; push_cast; field_simp [hn])
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hh
    (Eventually.of_forall hbd) ((by fun_prop : Continuous _).intervalIntegrable 0 h)
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
    ((by fun_prop : Continuous _).intervalIntegrable 0 h),
    zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, sub_zero] at hint

private theorem norm_sp_sobolevToLp2_sub_le' (t₁ t₂ : ℝ) (u : H^{2}(ℝ, ℂ)) :
    ‖schrodingerPropagator ℂ t₁ (sobolevToLp2 h02' u) -
      schrodingerPropagator ℂ t₂ (sobolevToLp2 h02' u)‖ ≤ 4 * Real.pi ^ 2 * |t₁ - t₂| * ‖u‖ := by
  have hcont : Continuous fun s : ℝ ↦ Complex.I • laplacianOp (schrodingerPropagatorH ℂ 2 s u) :=
    (laplacianOp.continuous.comp
      (continuous_schrodingerPropagatorH_apply 2 u)).const_smul Complex.I
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₂) (b := t₁)
    (fun s _ ↦ hasDerivAt_sobolevToLp2_schrodingerPropagatorH s u) (hcont.intervalIntegrable t₂ t₁)
  rw [schrodingerPropagator_comp_sobolevToLp2, schrodingerPropagator_comp_sobolevToLp2, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * Real.pi ^ 2 * ‖u‖)
    fun s _ ↦ ?_).trans_eq (by ring)
  rw [norm_smul, Complex.norm_I, one_mul]
  exact (norm_laplacianOp_apply_le _).trans_eq (by rw [norm_schrodingerPropagatorH_apply])

private theorem norm_strangStep_taylor_two_le' {V : ℝ → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    {h : ℝ} (hh : 0 ≤ h) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖strangStep hV h u - (schrodingerPropagator ℂ h u +
        (-Complex.I) • (h • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV (schrodingerPropagator ℂ (h / 2) u))) -
        (h ^ 2 / 2 : ℝ) • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV (mulPotentialOp hV (schrodingerPropagator ℂ (h / 2) u))))‖ ≤
      (M ^ 3 / 6) * h ^ 3 * ‖u‖ := by
  let S := schrodingerPropagator (E := ℝ) ℂ
  let MV := mulPotentialOp hV; set w := S (h / 2) u
  have hrew : strangStep hV h u - (S h u + (-Complex.I) • (h • S (h / 2) (MV w)) -
      (h ^ 2 / 2 : ℝ) • S (h / 2) (MV (MV w))) =
      S (h / 2) (potentialPropagator hV h w - (w + (-Complex.I * (h : ℂ)) • MV w +
        (-((h : ℂ) ^ 2) / 2) • MV (MV w))) := by
    simp only [strangStep_apply, map_sub, map_add, map_smul, w, S, MV, ← sp_add', add_halves]
    rw [show (-Complex.I * (h : ℂ)) • schrodingerPropagator ℂ (h / 2) (mulPotentialOp hV w) =
        (-Complex.I) • (h • schrodingerPropagator ℂ (h / 2) (mulPotentialOp hV w)) by
      rw [← algebraMap_smul ℂ h, smul_smul, Complex.coe_algebraMap],
      show (-((h : ℂ) ^ 2) / 2) • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV (mulPotentialOp hV w)) =
        -((h ^ 2 / 2 : ℝ) • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV (mulPotentialOp hV w))) by
      rw [← algebraMap_smul ℂ (h ^ 2 / 2), ← neg_smul, Complex.coe_algebraMap]
      congr 1; push_cast; ring]
    abel
  rw [hrew, norm_sp']
  exact (norm_potentialPropagator_taylor_two_le hV h w).trans_eq <| by
    rw [abs_of_nonneg hh, norm_sp']; ring

private def stdGauss : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (by simpa using Real.pi_pos : 0 < (Real.pi : ℂ).re)

private def stdGaussLp : Lp ℂ 2 (volume : Measure ℝ) := stdGauss.toLp 2 volume

private def g2pi (η : ℝ) : ℝ := Real.exp (-(2 * Real.pi) * η ^ 2)

private def oscI0 : ℝ := ∫ η : ℝ, g2pi η

private def oscKerr : ℝ :=
  8 * Real.pi ^ 3 * (∫ η : ℝ, η ^ 2 * g2pi η) +
    8 * Real.pi ^ 2 * (∫ η : ℝ, |η| * g2pi η) + 2 * Real.pi * oscI0

private def cRem : ℝ := 1 / (4 * Real.pi ^ 2) + 1 / (48 * Real.pi ^ 3) + 2 * Real.pi

private def modGauss (a x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2 + Complex.I * (a : ℂ) * (x : ℂ))

private theorem ofReal_norm_sq_eq (x : ℝ) : ((‖x‖ : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
  rw [Real.norm_eq_abs]; norm_cast; exact sq_abs x

private theorem norm_stdGaussLp_pos : 0 < ‖stdGaussLp‖ :=
  norm_pos_iff.2 fun h0 ↦ by
    have hg0 : stdGauss 0 = 0 := congrFun ((stdGauss.continuous.ae_eq_iff_eq volume
      continuous_const).1 ((stdGauss.coeFn_toLp 2).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 volume))) 0
    simp [stdGauss, SchwartzMap.gaussian_apply] at hg0

private theorem gaussian2pi_moments_integrable :
    Integrable g2pi volume ∧ Integrable (fun η : ℝ ↦ |η| * g2pi η) volume ∧
      Integrable (fun η : ℝ ↦ η ^ 2 * g2pi η) volume := by
  set g₂ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian
    (by simpa using Real.two_pi_pos : 0 < ((2 * Real.pi : ℝ) : ℂ).re)
  have hg₂ (η : ℝ) : ‖g₂ η‖ = g2pi η := by
    simp only [g₂, g2pi, SchwartzMap.gaussian_apply, ofReal_norm_sq_eq,
      show -((2 * Real.pi : ℝ) : ℂ) * (η : ℂ) ^ 2 = ((-(2 * Real.pi) * η ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ⟨by simpa [hg₂] using g₂.integrable_pow_mul (μ := volume) 0,
    by simpa [hg₂, Real.norm_eq_abs] using g₂.integrable_pow_mul (μ := volume) 1,
    by simpa [hg₂, Real.norm_eq_abs, sq_abs] using g₂.integrable_pow_mul (μ := volume) 2⟩

/-- For every `ω ≥ 1`, the oscillatory potential `V_ω(x) = ω⁻² cos(ω x)` lies uniformly in
`C_b²(ℝ, ℝ; 1)`. -/
theorem hasBoundedDerivs_oscillatoryCos {ω : ℝ} (hω : 1 ≤ ω) :
    HasBoundedDerivs 2 (fun x : ℝ ↦ ω⁻¹ ^ 2 * Real.cos (ω * x)) 1 := by
  have hω_pos : 0 < ω := by linarith
  let L : ℝ →L[ℝ] ℝ := ω • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ = ω := by
    rw [norm_smul, Real.norm_of_nonneg hω_pos.le, ContinuousLinearMap.norm_id, mul_one]
  refine hasBoundedDerivs_iff.2 ⟨contDiff_const.mul (Real.contDiff_cos.comp L.contDiff),
    fun j hj x ↦ ?_⟩
  have hcd : ContDiffAt ℝ j (Real.cos ∘ L) x :=
    (((Real.contDiff_cos (n := (2 : ℕ))).comp L.contDiff).of_le
      (by exact_mod_cast hj)).contDiffAt
  rw [show (fun y : ℝ ↦ ω⁻¹ ^ 2 * Real.cos (ω * y)) = (ω⁻¹ ^ 2) • (Real.cos ∘ L) by ext; simp [L],
    iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ω⁻¹ ^ 2 * ‖iteratedFDeriv ℝ j (Real.cos ∘ L) x‖
      ≤ ω⁻¹ ^ 2 * (‖iteratedFDeriv ℝ j Real.cos (L x)‖ * ‖L‖ ^ j) :=
        mul_le_mul_of_nonneg_left (L.norm_iteratedFDeriv_comp_right_le
          (Real.contDiff_cos (n := (2 : ℕ))) x (by exact_mod_cast hj)) (by positivity)
    _ ≤ ω⁻¹ ^ 2 * (1 * ω ^ 2) := by
        rw [hL, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.abs_iteratedDeriv_cos_le_one j (L x))
          (pow_le_pow_right₀ hω hj) (by positivity) zero_le_one) (by positivity)
    _ = 1 := by field_simp [hω_pos.ne']

private theorem hasBoundedDerivs_oscillatoryCos_zero {ω : ℝ} (hω : 1 ≤ ω) :
    HasBoundedDerivs 0 (fun x : ℝ ↦ ω⁻¹ ^ 2 * Real.cos (ω * x)) (ω⁻¹ ^ 2) := by
  refine hasBoundedDerivs_iff.2 ⟨(hasBoundedDerivs_oscillatoryCos hω).of_le_zero.contDiff,
    fun j hj x ↦ ?_⟩
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private def frozenErr {ω : ℝ} (hω : 1 ≤ ω) : Lp ℂ 2 (volume : Measure ℝ) :=
  (2 * Real.pi / ω ^ 2) • schrodingerPropagator ℂ (-(2 * Real.pi / ω ^ 2 / 2))
      (mulPotentialOp (hasBoundedDerivs_oscillatoryCos hω).of_le_zero stdGaussLp) -
    ∫ s in (0 : ℝ)..(2 * Real.pi / ω ^ 2), schrodingerPropagator ℂ (-s)
      (mulPotentialOp (hasBoundedDerivs_oscillatoryCos hω).of_le_zero stdGaussLp)

private theorem norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((r : ℂ) * Complex.I)) r := by
    simpa [mul_comm] using
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).mul_const Complex.I).cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun r _ ↦ hd r) ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc; rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun r : ℝ ↦ Complex.I * Complex.exp ((r : ℂ) * Complex.I)) (a := 0) (b := θ)
    fun r _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]

private theorem modGauss_fourier (a : ℝ) :
    𝓕 (modGauss a) =
      fun ξ : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * ((ξ - a / (2 * Real.pi) : ℝ) : ℂ) ^ 2) := by
  have hfg := fourier_gaussian_pi' (by norm_num : (0 : ℝ) < (1 : ℂ).re)
    (Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ)))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (1 : ℂ) * (x : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * (Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ))) * (x : ℂ))) = modGauss a by
    ext x; dsimp only [modGauss]; congr 1; field_simp [hpi]] at hfg
  rw [hfg]; ext ξ; simp only [div_one, Complex.one_cpow, one_mul]; congr 1; push_cast
  rw [show Complex.I * (Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ))) =
    -(a : ℂ) / (2 * (Real.pi : ℂ)) by rw [mul_div_assoc', ← mul_assoc, Complex.I_mul_I]; ring]
  ring

private theorem norm_modGauss_eq (a x : ℝ) : ‖modGauss a x‖ = ‖stdGauss x‖ := by
  rw [modGauss, Complex.exp_add, norm_mul,
    show Complex.I * (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [stdGauss, SchwartzMap.gaussian_apply, ofReal_norm_sq_eq]

private theorem modGauss_int_memLp (a : ℝ) :
    Integrable (modGauss a) (volume : Measure ℝ) ∧ MemLp (modGauss a) 2 (volume : Measure ℝ) := by
  have hc : Continuous (modGauss a) := by unfold modGauss; fun_prop
  exact ⟨stdGauss.integrable.mono hc.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_modGauss_eq a x).le),
    (stdGauss.memLp 2 volume).mono hc.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_modGauss_eq a x).le)⟩

private theorem inner_modGauss_sp (a b τ : ℝ) :
    ⟪(modGauss_int_memLp a).2.toLp _,
      schrodingerPropagator ℂ (-τ) ((modGauss_int_memLp b).2.toLp _)⟫_ℂ =
    ∫ ξ : ℝ, ((Real.exp (-(Real.pi * ((ξ - a / (2 * Real.pi)) ^ 2 +
        (ξ - b / (2 * Real.pi)) ^ 2))) : ℝ) : ℂ) * phaseSymbol laplacianSymbol (-τ) ξ := by
  have ha := modGauss_int_memLp a; have hb := modGauss_int_memLp b
  let fa := ha.2.toLp _; let fb := hb.2.toLp _
  have hF (v : Lp ℂ 2 (volume : Measure ℝ)) : (Lp.fourierTransformₗᵢ ℝ ℂ) v = 𝓕 v := rfl
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map fa (schrodingerPropagator ℂ (-τ) fb),
    hF, hF, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.1.coeFn_fourier_toLp ha.2, hb.1.coeFn_fourier_toLp hb.2,
    TauCeti.coeFn_fourier_phasePropagator laplacianSymbol (-τ) fb] with ξ h1 h2 h3
  change ⟪((𝓕 fa : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ,
    ((𝓕 (TauCeti.phasePropagator ℂ laplacianSymbol (-τ) fb) : Lp ℂ 2 (volume : Measure ℝ)) :
      ℝ → ℂ) ξ⟫_ℂ = _
  rw [h3, h1, h2, modGauss_fourier a, modGauss_fourier b, smul_eq_mul, RCLike.inner_apply']
  dsimp only
  rw [show -(Real.pi : ℂ) * ((ξ - a / (2 * Real.pi) : ℝ) : ℂ) ^ 2 =
      ((-(Real.pi * (ξ - a / (2 * Real.pi)) ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.conj_ofReal, Complex.ofReal_exp, mul_left_comm,
    mul_comm (phaseSymbol laplacianSymbol (-τ) ξ), ← Complex.exp_add, Complex.ofReal_exp]
  congr 2; push_cast; ring

private theorem norm_oscillatory_frozen_sub_strang_le {ω : ℝ} (hω : 1 ≤ ω)
    (hh_le1 : 2 * Real.pi / ω ^ 2 ≤ 1) {ψ : ℝ → H^{2}(ℝ, ℂ)}
    (hψ0 : ψ 0 = SchwartzMap.toBesselPotentialSpaceCLM 2 2 stdGauss)
    (hψsol : IsSchrodingerH2Solution (hasBoundedDerivs_oscillatoryCos hω).of_le_zero ψ 0
      (2 * Real.pi / ω ^ 2)) :
    ‖frozenErr hω‖ - cRem * ‖ψ 0‖ * (2 * Real.pi / ω ^ 2) ^ 3 ≤
      ‖strangStep (hasBoundedDerivs_oscillatoryCos hω).of_le_zero (2 * Real.pi / ω ^ 2)
          (sobolevToLp2 h02' (ψ 0)) - sobolevToLp2 h02' (ψ (2 * Real.pi / ω ^ 2))‖ := by
  let S := schrodingerPropagator (E := ℝ) ℂ; let ι := sobolevToLp2 (E := ℝ) h02'
  set h : ℝ := 2 * Real.pi / ω ^ 2; have hω_pos : 0 < ω := by linarith
  have hh_pos : 0 < h := by positivity
  have hV := hasBoundedDerivs_oscillatoryCos hω; have hVs := hasBoundedDerivs_oscillatoryCos_zero hω
  let MV := mulPotentialOp hV.of_le_zero
  have hιu₀ : sobolevToLp2 h02' (ψ 0) = stdGaussLp := by
    rw [hψ0, stdGaussLp, sobolevToLp2_def,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  have hinv : ω⁻¹ ^ 2 = h / (2 * Real.pi) := by dsimp only [h]; field_simp [Real.pi_ne_zero]
  have hMV (v : Lp ℂ 2 (volume : Measure ℝ)) : ‖MV v‖ ≤ (h / (2 * Real.pi)) * ‖v‖ := by
    dsimp only [MV]; rw [mulPotentialOp_congr' hV.of_le_zero hVs, ← hinv]
    exact norm_mulPotentialOp_apply_le hVs v
  let A₀ := S h stdGaussLp; let M₁ := h • S (h / 2) (MV (S (h / 2) stdGaussLp))
  let Q₂ := (h ^ 2 / 2 : ℝ) • S (h / 2) (MV (MV (S (h / 2) stdGaussLp)))
  let J₁ := ∫ s in (0 : ℝ)..h, S (h - s) (MV (S s stdGaussLp)); let E_lin := M₁ - J₁
  have hP_rem : ‖strangStep hV.of_le_zero h stdGaussLp - (A₀ + (-Complex.I) • M₁)‖ ≤
      (h ^ 4 / (8 * Real.pi ^ 2) + h ^ 6 / (48 * Real.pi ^ 3)) * ‖stdGaussLp‖ := by
    have hP1 := norm_strangStep_taylor_two_le' hVs hh_pos.le stdGaussLp
    rw [show strangStep hVs h = strangStep hV.of_le_zero h by
        rw [strangStep_def, strangStep_def, potentialPropagator_congr' hVs hV.of_le_zero],
      mulPotentialOp_congr' hVs hV.of_le_zero] at hP1
    have hP2 : ‖Q₂‖ ≤ (h ^ 4 / (8 * Real.pi ^ 2)) * ‖stdGaussLp‖ := by
      dsimp only [Q₂]; rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sp']
      exact (mul_le_mul_of_nonneg_left ((hMV _).trans (mul_le_mul_of_nonneg_left
        ((hMV _).trans_eq (by rw [norm_sp'])) (by positivity))) (by positivity)).trans_eq (by ring)
    rw [show strangStep hV.of_le_zero h stdGaussLp - (A₀ + (-Complex.I) • M₁) =
      (strangStep hV.of_le_zero h stdGaussLp - (A₀ + (-Complex.I) • M₁ - Q₂)) - Q₂ by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hP1 hP2).trans_eq (by rw [hinv]; ring))
  have hD_rem : ‖ι (ψ h) - (A₀ + (-Complex.I) • J₁)‖ ≤
      (h ^ 4 / (8 * Real.pi ^ 2)) * ‖stdGaussLp‖ := by
    have hduh := duhamel_isSchrodingerH2Solution hV.of_le_zero hψsol ⟨le_rfl, hh_pos.le⟩
      ⟨hh_pos.le, le_rfl⟩
    have hduh' : ι (ψ h) = A₀ + (-Complex.I) • ∫ s in (0 : ℝ)..h, S (h - s) (MV (ι (ψ s))) := by
      dsimp only [A₀, S, MV, ι]
      rw [hduh, sub_zero, hιu₀]
      congr 1
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [map_smul]
    have hint_psi : IntervalIntegrable (fun s ↦ S (h - s) (MV (ι (ψ s)))) volume 0 h :=
      (continuous_sp_uncurry'.comp_continuousOn <| (continuous_const.sub continuous_id)
        |>.continuousOn.prodMk (((mulPotentialOp hV.of_le_zero).continuous.comp
          (sobolevToLp2 h02').continuous).comp_continuousOn
          (by rw [Set.uIcc_of_le hh_pos.le]
              exact ((isSchrodingerH2Solution_iff _).1 hψsol).1))).intervalIntegrable
    rw [show ι (ψ h) - (A₀ + (-Complex.I) • J₁) =
        (-Complex.I) • ∫ s in (0 : ℝ)..h, S (h - s) (MV (ι (ψ s) - S s stdGaussLp)) by
      rw [hduh', add_sub_add_left_eq_sub, ← smul_sub]
      dsimp only [J₁]
      rw [← intervalIntegral.integral_sub hint_psi
        (intervalIntegrable_sp_mul_sp' hV.of_le_zero h 0 h stdGaussLp)]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by rw [map_sub, map_sub],
      norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_integral_zero_le_mul_pow_div' (C := (h / (2 * Real.pi)) ^ 2 * ‖stdGaussLp‖) (n := 1)
      hh_pos.le fun s hs ↦ by
        rw [norm_sp', pow_one]
        have hdev := norm_sobolevToLp2_sub_schrodingerPropagator_le hVs
          ((isSchrodingerH2Solution_congr' hV.of_le_zero hVs).1 hψsol)
          ⟨le_rfl, hh_pos.le⟩ ⟨hs.1.le, hs.2⟩
        rw [sub_zero, abs_of_nonneg hs.1.le, hιu₀, hinv] at hdev
        exact (hMV _).trans <| (mul_le_mul_of_nonneg_left hdev (by positivity)).trans_eq
          (by ring)).trans_eq (by norm_num; ring)
  have hrem : ‖(strangStep hV.of_le_zero h (ι (ψ 0)) - ι (ψ h)) - (-Complex.I) • E_lin‖ ≤
      (1 / (4 * Real.pi ^ 2) + 1 / (48 * Real.pi ^ 3)) * h ^ 3 * ‖ψ 0‖ := by
    have hh4 : h ^ 4 ≤ h ^ 3 := by nlinarith [pow_nonneg hh_pos.le 3]
    have hh6 : h ^ 6 ≤ h ^ 3 := by
      have : h ^ 3 ≤ 1 := by nlinarith [sq_nonneg h]
      nlinarith [pow_nonneg hh_pos.le 3]
    have hcoeff : h ^ 4 / (8 * Real.pi ^ 2) + h ^ 6 / (48 * Real.pi ^ 3) +
        h ^ 4 / (8 * Real.pi ^ 2) ≤ (1 / (4 * Real.pi ^ 2) + 1 / (48 * Real.pi ^ 3)) * h ^ 3 :=
      (by gcongr : _ ≤ h ^ 3 / (8 * Real.pi ^ 2) + h ^ 3 / (48 * Real.pi ^ 3) +
        h ^ 3 / (8 * Real.pi ^ 2)).trans_eq (by ring)
    dsimp only [ι]
    rw [hιu₀, show (strangStep hV.of_le_zero h stdGaussLp - sobolevToLp2 h02' (ψ h)) -
        (-Complex.I) • E_lin = (strangStep hV.of_le_zero h stdGaussLp - (A₀ + (-Complex.I) • M₁)) -
          (sobolevToLp2 h02' (ψ h) - (A₀ + (-Complex.I) • J₁)) by
      dsimp only [E_lin]; rw [smul_sub]; abel]
    exact (((norm_sub_le _ _).trans ((add_le_add hP_rem hD_rem).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hιu₀ ▸ norm_sobolevToLp2_le _ (ψ 0)) (by positivity))
  have hfreeze : ‖S (-h) E_lin - frozenErr hω‖ ≤ 2 * Real.pi * h ^ 3 * ‖ψ 0‖ := by
    let d (s : ℝ) := S (-s) (MV (S s stdGaussLp - stdGaussLp))
    have hpull : S (-h) E_lin = h • S (-(h / 2)) (MV (S (h / 2) stdGaussLp)) -
        ∫ s in (0 : ℝ)..h, S (-s) (MV (S s stdGaussLp)) := by
      dsimp only [E_lin, M₁, J₁, S, MV]
      rw [map_sub, ContinuousLinearMap.map_smul_of_tower,
        ← (schrodingerPropagator ℂ (-h)).intervalIntegral_comp_comm
          (intervalIntegrable_sp_mul_sp' hV.of_le_zero h 0 h _)]
      congr 1
      · rw [← sp_add', show -h + h / 2 = -(h / 2) by ring]
      · exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [← sp_add', show -h + (h - s) = -s by ring]
    have hd_bd (s : ℝ) (hs : 0 ≤ s) : ‖d s‖ ≤ 2 * Real.pi * h * ‖ψ 0‖ * s := by
      have hlip : ‖S s stdGaussLp - stdGaussLp‖ ≤ 4 * Real.pi ^ 2 * s * ‖ψ 0‖ := by
        rw [← hιu₀]; simpa [S, sp_zero', sub_zero, abs_of_nonneg hs] using
          norm_sp_sobolevToLp2_sub_le' s 0 (ψ 0)
      dsimp only [d]; rw [norm_sp']
      exact ((hMV _).trans (mul_le_mul_of_nonneg_left hlip (by positivity))).trans_eq
        (by field_simp [Real.pi_ne_zero]; ring)
    have hint1 : IntervalIntegrable (fun s ↦ S (-s) (MV (S s stdGaussLp))) volume 0 h := by
      simpa only [zero_sub] using intervalIntegrable_sp_mul_sp' hV.of_le_zero 0 0 h stdGaussLp
    have hint2 : IntervalIntegrable (fun s ↦ S (-s) (MV stdGaussLp)) volume 0 h :=
      ((TauCeti.continuous_phasePropagator_apply laplacianSymbol _).comp continuous_neg)
        |>.intervalIntegrable 0 h
    have hsub_int : ∫ s in (0 : ℝ)..h, d s =
        (∫ s in (0 : ℝ)..h, S (-s) (MV (S s stdGaussLp))) -
          ∫ s in (0 : ℝ)..h, S (-s) (MV stdGaussLp) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [d]; rw [map_sub, map_sub]
    rw [hpull, show (h • S (-(h / 2)) (MV (S (h / 2) stdGaussLp)) -
          ∫ s in (0 : ℝ)..h, S (-s) (MV (S s stdGaussLp))) - frozenErr hω =
        h • d (h / 2) - ∫ s in (0 : ℝ)..h, d s by
      change (h • S (-(h / 2)) (MV (S (h / 2) stdGaussLp)) -
          ∫ s in (0 : ℝ)..h, S (-s) (MV (S s stdGaussLp))) -
        (h • S (-(h / 2)) (MV stdGaussLp) - ∫ s in (0 : ℝ)..h, S (-s) (MV stdGaussLp)) = _
      rw [hsub_int]; dsimp only [d]; simp only [map_sub, smul_sub]; abel]
    have hterm1 : ‖h • d (h / 2)‖ ≤ Real.pi * h ^ 3 * ‖ψ 0‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
      exact (mul_le_mul_of_nonneg_left (hd_bd (h / 2) (by linarith)) hh_pos.le).trans_eq (by ring)
    have hterm2 : ‖∫ s in (0 : ℝ)..h, d s‖ ≤ Real.pi * h ^ 3 * ‖ψ 0‖ :=
      (norm_integral_zero_le_mul_pow_div' (C := 2 * Real.pi * h * ‖ψ 0‖) (n := 1) hh_pos.le
        fun s hs ↦ by rw [pow_one]; exact hd_bd s hs.1.le).trans_eq (by norm_num; ring)
    exact (norm_sub_le _ _).trans (by linarith)
  have ht1 := (norm_sub_norm_le (frozenErr hω) (S (-h) E_lin)).trans_eq (norm_sub_rev _ _)
  have ht2 := (norm_sub_norm_le ((-Complex.I) • E_lin)
    (strangStep hV.of_le_zero h (ι (ψ 0)) - ι (ψ h))).trans_eq (norm_sub_rev _ _)
  have hEn : ‖(-Complex.I) • E_lin‖ = ‖S (-h) E_lin‖ := by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_sp']
  dsimp only [cRem]; linarith

private theorem norm_oscillatory_diag_sub_le {ω τ : ℝ} (hω : 1 ≤ ω)
    (hτ : τ ∈ Set.Icc 0 (2 * Real.pi / ω ^ 2)) :
    let fp := (modGauss_int_memLp ω).2.toLp _
    ‖⟪fp, schrodingerPropagator ℂ (-τ) fp⟫_ℂ -
        Complex.exp (((τ * ω ^ 2 : ℝ) : ℂ) * Complex.I) * (oscI0 : ℂ)‖ ≤
      (8 * Real.pi ^ 3 * (∫ η : ℝ, η ^ 2 * g2pi η) +
        8 * Real.pi ^ 2 * (∫ η : ℝ, |η| * g2pi η)) / ω := by
  intro fp; have hω_pos : 0 < ω := by linarith
  obtain ⟨hint0, hint1, hint2⟩ := gaussian2pi_moments_integrable
  let c : ℝ := ω / (2 * Real.pi)
  let φ (η : ℝ) : ℂ :=
    Complex.exp (((τ * (4 * Real.pi ^ 2 * η ^ 2 + 4 * Real.pi * ω * η) : ℝ) : ℂ) * Complex.I)
  rw [inner_modGauss_sp ω ω τ,
    show (fun ξ : ℝ ↦ ((Real.exp (-(Real.pi * ((ξ - c) ^ 2 + (ξ - c) ^ 2))) : ℝ) : ℂ) *
        phaseSymbol laplacianSymbol (-τ) ξ) =
      fun ξ : ℝ ↦ ((g2pi (ξ - c) : ℝ) : ℂ) *
        Complex.exp (((4 * Real.pi ^ 2 * τ * ξ ^ 2 : ℝ) : ℂ) * Complex.I) by
      ext ξ; rw [TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply, g2pi, Real.norm_eq_abs,
        sq_abs]; congr 1 <;> [congr 2; congr 2] <;> [ring; (push_cast; ring)],
    ← integral_add_right_eq_self (μ := (volume : Measure ℝ)) _ c]
  simp_rw [show ∀ η : ℝ, ((g2pi (η + c - c) : ℝ) : ℂ) *
        Complex.exp (((4 * Real.pi ^ 2 * τ * (η + c) ^ 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((τ * ω ^ 2 : ℝ) : ℂ) * Complex.I) * (((g2pi η : ℝ) : ℂ) * φ η) from fun η ↦ by
      dsimp only [c, φ]; rw [add_sub_cancel_right, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; field_simp [Real.pi_ne_zero]; ring]
  rw [integral_const_mul, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, oscI0,
    ← integral_complex_ofReal]
  have hint_a : Integrable (fun η : ℝ ↦ ((g2pi η : ℝ) : ℂ) * φ η) volume :=
    hint0.mono' (by unfold g2pi φ; fun_prop) (Eventually.of_forall fun η ↦ by
      rw [norm_mul, Complex.norm_real, g2pi, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one])
  have hint_b : Integrable (fun η : ℝ ↦ ((g2pi η : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hint0
  rw [← integral_sub hint_a hint_b]
  have hbound : ‖∫ η : ℝ, (((g2pi η : ℝ) : ℂ) * φ η - ((g2pi η : ℝ) : ℂ))‖ ≤
      ∫ η : ℝ, ((8 * Real.pi ^ 3 / ω) * (η ^ 2 * g2pi η) +
        (8 * Real.pi ^ 2 / ω) * (|η| * g2pi η)) :=
    norm_integral_le_of_norm_le
      ((hint2.const_mul (8 * Real.pi ^ 3 / ω)).add (hint1.const_mul (8 * Real.pi ^ 2 / ω)))
      (Eventually.of_forall fun η ↦ by
        rw [← mul_sub_one, norm_mul, Complex.norm_real, g2pi,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have habs : |τ * (4 * Real.pi ^ 2 * η ^ 2 + 4 * Real.pi * ω * η)| ≤
            (8 * Real.pi ^ 3 / ω) * η ^ 2 + (8 * Real.pi ^ 2 / ω) * |η| := by
          rw [abs_mul, abs_of_nonneg hτ.1]
          have htri : |4 * Real.pi ^ 2 * η ^ 2 + 4 * Real.pi * ω * η| ≤
              4 * Real.pi ^ 2 * η ^ 2 + 4 * Real.pi * ω * |η| :=
            (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (by positivity)])
              (by rw [abs_mul, abs_of_nonneg (by positivity)]))
          have h1 : τ * (4 * Real.pi ^ 2 * η ^ 2) ≤ (8 * Real.pi ^ 3 / ω) * η ^ 2 := by
            have : ω ≤ ω ^ 2 := by nlinarith
            exact ((by gcongr; exact hτ.2 : _ ≤ (2 * Real.pi / ω ^ 2) * _).trans
              (by gcongr : _ ≤ (2 * Real.pi / ω) * _)).trans_eq (by ring)
          have h2 : τ * (4 * Real.pi * ω * |η|) ≤ (8 * Real.pi ^ 2 / ω) * |η| :=
            (by gcongr; exact hτ.2 : _ ≤ (2 * Real.pi / ω ^ 2) * _).trans_eq
              (by field_simp [hω_pos.ne']; ring)
          nlinarith [hτ.1]
        exact (mul_le_mul_of_nonneg_left ((norm_cexp_ofReal_mul_I_sub_one_le _).trans habs)
          (Real.exp_pos _).le).trans_eq (by ring))
  rw [integral_add (hint2.const_mul _) (hint1.const_mul _), integral_const_mul,
    integral_const_mul] at hbound
  exact hbound.trans_eq (by ring)

private theorem norm_oscillatory_cross_le {ω : ℝ} (hω : 1 ≤ ω) (τ : ℝ) :
    let fp := (modGauss_int_memLp ω).2.toLp _
    let fm := (modGauss_int_memLp (-ω)).2.toLp _
    ‖⟪fp, schrodingerPropagator ℂ (-τ) fm⟫_ℂ‖ ≤ (2 * Real.pi * oscI0) / ω := by
  intro fp fm; have hω_pos : 0 < ω := by linarith
  rw [inner_modGauss_sp ω (-ω) τ,
    show (fun ξ : ℝ ↦ ((Real.exp (-(Real.pi * ((ξ - ω / (2 * Real.pi)) ^ 2 +
        (ξ - (-ω) / (2 * Real.pi)) ^ 2))) : ℝ) : ℂ) * phaseSymbol laplacianSymbol (-τ) ξ) =
      fun ξ : ℝ ↦ ((Real.exp (-(ω ^ 2 / (2 * Real.pi))) * g2pi ξ : ℝ) : ℂ) *
        phaseSymbol laplacianSymbol (-τ) ξ by
      ext ξ; rw [g2pi, ← Real.exp_add]; congr 3; field_simp [Real.pi_ne_zero]; ring]
  have hbound : ‖∫ ξ : ℝ, ((Real.exp (-(ω ^ 2 / (2 * Real.pi))) * g2pi ξ : ℝ) : ℂ) *
      phaseSymbol laplacianSymbol (-τ) ξ‖ ≤
      ∫ ξ : ℝ, Real.exp (-(ω ^ 2 / (2 * Real.pi))) * g2pi ξ :=
    norm_integral_le_of_norm_le
      (gaussian2pi_moments_integrable.1.const_mul (Real.exp (-(ω ^ 2 / (2 * Real.pi)))))
      (Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, TauCeti.norm_phaseSymbol, mul_one, Complex.norm_real, g2pi,
          Real.norm_of_nonneg (by positivity)])
  rw [integral_const_mul] at hbound; change _ ≤ _ * oscI0 at hbound
  have hexp_le : Real.exp (-(ω ^ 2 / (2 * Real.pi))) ≤ 2 * Real.pi / ω := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    have h1 := Real.add_one_le_exp (ω ^ 2 / (2 * Real.pi))
    have h2 : ω / (2 * Real.pi) ≤ ω ^ 2 / (2 * Real.pi) := by gcongr; nlinarith
    linarith
  have hI₀_nn : 0 ≤ oscI0 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  exact hbound.trans <| (mul_le_mul_of_nonneg_right hexp_le hI₀_nn).trans_eq (by ring)

private theorem norm_oscillatory_frozen_lower_bound {ω : ℝ} (hω : 1 ≤ ω)
    (hω_big : 2 * (oscKerr / ω) ≤ oscI0 / 2) :
    (oscI0 / (8 * Real.pi * ‖stdGaussLp‖)) * (2 * Real.pi / ω ^ 2) ^ 2 ≤ ‖frozenErr hω‖ := by
  let S := schrodingerPropagator (E := ℝ) ℂ; set h : ℝ := 2 * Real.pi / ω ^ 2
  have hV := hasBoundedDerivs_oscillatoryCos hω; let MV := mulPotentialOp hV.of_le_zero
  have hω_pos : 0 < ω := by linarith
  have hh_pos : 0 < h := by positivity
  have hI₀_nn : 0 ≤ oscI0 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hfp := modGauss_int_memLp ω; have hfm := modGauss_int_memLp (-ω)
  let fp : Lp ℂ 2 (volume : Measure ℝ) := hfp.2.toLp _
  let fm : Lp ℂ 2 (volume : Measure ℝ) := hfm.2.toLp _
  let eω (τ : ℝ) : ℂ := Complex.exp (((τ * ω ^ 2 : ℝ) : ℂ) * Complex.I)
  have hfp_norm : ‖fp‖ = ‖stdGaussLp‖ := by
    have hdom : ∀ᵐ x ∂(volume : Measure ℝ), ‖(fp : ℝ → ℂ) x‖ = ‖(stdGaussLp : ℝ → ℂ) x‖ := by
      filter_upwards [hfp.2.coeFn_toLp, stdGauss.coeFn_toLp 2] with x hx1 hx2
      dsimp only [stdGaussLp]; rw [hx1, hx2, norm_modGauss_eq]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hdom.mono fun _ hx ↦ hx.le))
      (Lp.norm_le_norm_of_ae_le (hdom.mono fun _ hx ↦ hx.symm.le))
  have hMVg : MV stdGaussLp = ((1 / (2 * ω ^ 2) : ℝ) : ℂ) • (fp + fm) := by
    apply Lp.ext
    filter_upwards [coeFn_mulPotentialOp hV.of_le_zero stdGaussLp, stdGauss.coeFn_toLp 2,
      Lp.coeFn_smul ((1 / (2 * ω ^ 2) : ℝ) : ℂ) (fp + fm), Lp.coeFn_add fp fm,
      hfp.2.coeFn_toLp, hfm.2.coeFn_toLp] with x hmv hg hsm hadd hp hm
    dsimp only [MV, stdGaussLp] at hmv ⊢
    rw [hmv, hg, hsm, Pi.smul_apply, hadd, Pi.add_apply, hp, hm, smul_eq_mul]
    simp only [stdGauss, modGauss, SchwartzMap.gaussian_apply, ofReal_norm_sq_eq,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_cos, Complex.cos,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
    rw [Complex.exp_add, Complex.exp_add,
      show Complex.I * (ω : ℂ) * (x : ℂ) = (ω : ℂ) * (x : ℂ) * Complex.I by ring,
      show Complex.I * (-(ω : ℂ)) * (x : ℂ) = -((ω : ℂ) * (x : ℂ) * Complex.I) by ring]
    field_simp [Complex.ofReal_ne_zero.2 hω_pos.ne']
  let err (τ : ℝ) : ℂ := (⟪fp, S (-τ) fp⟫_ℂ - eω τ * (oscI0 : ℂ)) + ⟪fp, S (-τ) fm⟫_ℂ
  have herr_bd (τ : ℝ) (hτ : τ ∈ Set.Icc 0 h) : ‖err τ‖ ≤ oscKerr / ω :=
    ((norm_add_le _ _).trans (add_le_add (norm_oscillatory_diag_sub_le hω hτ)
      (norm_oscillatory_cross_le hω τ))).trans_eq (by dsimp only [oscKerr]; ring)
  have herr_cont : Continuous err :=
    ((continuous_const.inner ((TauCeti.continuous_phasePropagator_apply laplacianSymbol fp).comp
      continuous_neg)).sub (by unfold eω; fun_prop)).add
    (continuous_const.inner ((TauCeti.continuous_phasePropagator_apply laplacianSymbol fm).comp
      continuous_neg))
  have hosc_int : ∫ s in (0 : ℝ)..h, eω s = 0 := by
    have hω2c : ((ω ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hprim (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (((ω ^ 2 : ℝ) : ℂ) * Complex.I)⁻¹ * eω r)
        (eω s) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * ω ^ 2) (ω ^ 2) s := by
        simpa using (hasDerivAt_id s).mul_const (ω ^ 2)
      have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const Complex.I).cexp
        |>.const_mul (((ω ^ 2 : ℝ) : ℂ) * Complex.I)⁻¹
      refine h2.congr_deriv ?_
      dsimp only [eω, Function.comp_apply]
      simp only [Complex.ofRealCLM_apply]
      field_simp [hω2c, Complex.I_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      ((by unfold eω; fun_prop : Continuous _).intervalIntegrable 0 h)]
    dsimp only [eω]
    rw [show h * ω ^ 2 = 2 * Real.pi by dsimp only [h]; field_simp [hω_pos.ne'], zero_mul,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, sub_self]
  have hinner_eval : ⟪fp, frozenErr hω⟫_ℂ = ((1 / (2 * ω ^ 2) : ℝ) : ℂ) *
      (-((h * oscI0 : ℝ) : ℂ) + ((h : ℂ) * err (h / 2) - ∫ s in (0 : ℝ)..h, err s)) := by
    have hτ (τ : ℝ) : ⟪fp, S (-τ) (MV stdGaussLp)⟫_ℂ =
        ((1 / (2 * ω ^ 2) : ℝ) : ℂ) * (eω τ * (oscI0 : ℂ) + err τ) := by
      rw [hMVg, map_smul, map_add, inner_smul_right, inner_add_right]; simp only [err]; ring
    have heq : ⟪fp, frozenErr hω⟫_ℂ = (h : ℂ) * ⟪fp, S (-(h / 2)) (MV stdGaussLp)⟫_ℂ -
        ∫ s in (0 : ℝ)..h, ⟪fp, S (-s) (MV stdGaussLp)⟫_ℂ := by
      change ⟪fp, h • S (-(h / 2)) (MV stdGaussLp) -
        ∫ s in (0 : ℝ)..h, S (-s) (MV stdGaussLp)⟫_ℂ = _
      rw [inner_sub_right, ← algebraMap_smul ℂ h, inner_smul_right, Complex.coe_algebraMap]
      exact congrArg (fun z ↦ (h : ℂ) * ⟪fp, S (-(h / 2)) (MV stdGaussLp)⟫_ℂ - z)
        ((innerSL ℂ fp).intervalIntegral_comp_comm
          (((TauCeti.continuous_phasePropagator_apply laplacianSymbol _).comp continuous_neg)
            |>.intervalIntegrable 0 h)).symm
    rw [heq]; simp_rw [hτ, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add
        ((by unfold eω; fun_prop : Continuous fun s : ℝ ↦ eω s * (oscI0 : ℂ)).intervalIntegrable
          0 h) (herr_cont.intervalIntegrable 0 h),
      intervalIntegral.integral_mul_const, hosc_int, zero_mul, zero_add]
    dsimp only [eω]
    rw [show (h / 2) * ω ^ 2 = Real.pi by dsimp only [h]; field_simp [hω_pos.ne'],
      Complex.exp_pi_mul_I]
    push_cast; ring
  have herr_comb : ‖(h : ℂ) * err (h / 2) - ∫ s in (0 : ℝ)..h, err s‖ ≤ 2 * h * (oscKerr / ω) := by
    have ht1 : ‖(h : ℂ) * err (h / 2)‖ ≤ h * (oscKerr / ω) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
      exact mul_le_mul_of_nonneg_left (herr_bd (h / 2) ⟨by linarith, by linarith⟩) hh_pos.le
    have ht2 : ‖∫ s in (0 : ℝ)..h, err s‖ ≤ h * (oscKerr / ω) :=
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := oscKerr / ω) fun s hs ↦
        herr_bd s (by rw [Set.uIoc_of_le hh_pos.le] at hs; exact ⟨hs.1.le, hs.2⟩)).trans_eq
        (by rw [sub_zero, abs_of_nonneg hh_pos.le, mul_comm])
    exact (norm_sub_le _ _).trans (by linarith)
  have hinner_lb : (oscI0 / (8 * Real.pi)) * h ^ 2 ≤ ‖⟪fp, frozenErr hω⟫_ℂ‖ := by
    rw [hinner_eval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show 1 / (2 * ω ^ 2) = h / (4 * Real.pi) by
        dsimp only [h]; field_simp [Real.pi_ne_zero, hω_pos.ne']; norm_num]
    have htri := norm_sub_norm_le (-((h * oscI0 : ℝ) : ℂ))
      (-((h : ℂ) * err (h / 2) - ∫ s in (0 : ℝ)..h, err s))
    rw [sub_neg_eq_add, norm_neg, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at htri
    exact (by ring : (oscI0 / (8 * Real.pi)) * h ^ 2 = (h / (4 * Real.pi)) * (h * (oscI0 / 2)))
      ▸ mul_le_mul_of_nonneg_left (by nlinarith [hh_pos, hω_big, herr_comb, htri]) (by positivity)
  rw [show oscI0 / (8 * Real.pi * ‖stdGaussLp‖) * h ^ 2 =
    ((oscI0 / (8 * Real.pi)) * h ^ 2) / ‖stdGaussLp‖ by ring]
  exact (div_le_iff₀' norm_stdGaussLp_pos).2
    (hinner_lb.trans (by rw [← hfp_norm]; exact norm_inner_le_norm _ _))

private theorem div_sq_lt_of_sqrt_lt {a b ω : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hω : Real.sqrt (a / b) < ω) : a / ω ^ 2 < b := by
  have hsq : a / b < ω ^ 2 := by
    have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (a / b)]) hω
    rwa [Real.sq_sqrt (div_nonneg ha hb.le)] at this
  exact (div_lt_iff₀ (sq_pos_of_pos (lt_of_le_of_lt (Real.sqrt_nonneg _) hω))).2
    (by linarith [(div_lt_iff₀ hb).1 hsq])

/-- **Quantitative `Ω(h²)` lower bound for `V ∈ C_b²`**: on `E = ℝ`, there exist universal
positive constants `C₀, c₀ > 0` and `Ω₀ ≥ 1` such that for every `ω ≥ Ω₀`, the oscillatory
potential `V_ω(x) = ω⁻² cos(ω x) ∈ C_b²(ℝ, ℝ; 1)` and time step `h = 2π / ω² ∈ (0, 1]` admit an
exact `H²` solution `ψ` on `[0, h]` with `‖ψ t‖_{H²} ≤ C₀` whose one-step Strang splitting error
is bounded below by `c₀ h²`. -/
theorem exists_cb2_strangStep_quadratic_lower_bound :
    ∃ (C₀ c₀ Ω₀ : ℝ), 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ Ω₀ ∧
      ∀ ω ≥ Ω₀, ∃ (V : ℝ → ℝ) (hV : HasBoundedDerivs 2 V 1) (ψ : ℝ → H^{2}(ℝ, ℂ)),
        let h := 2 * Real.pi / ω ^ 2
        V = (fun x : ℝ ↦ ω⁻¹ ^ 2 * Real.cos (ω * x)) ∧
        ψ 0 = SchwartzMap.toBesselPotentialSpaceCLM 2 2
          (SchwartzMap.gaussian (by simpa using Real.pi_pos : 0 < (Real.pi : ℂ).re)) ∧
        0 < h ∧ h ≤ 1 ∧ IsSchrodingerH2Solution hV.of_le_zero ψ 0 h ∧
          (∀ t ∈ Set.Icc 0 h, ‖ψ t‖ ≤ C₀) ∧
          c₀ * h ^ 2 ≤
            ‖strangStep hV.of_le_zero h (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ 0)) -
              sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ h)‖ := by
  set u₀ : H^{2}(ℝ, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM 2 2 stdGauss
  have hu₀_pos : 0 < ‖u₀‖ := lt_of_lt_of_le norm_stdGaussLp_pos <| by
    have hιg : sobolevToLp2 h02' u₀ = stdGaussLp := by
      rw [stdGaussLp, sobolevToLp2_def,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    rw [← hιg]; exact norm_sobolevToLp2_le _ u₀
  have hI₀_pos : 0 < oscI0 := integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    (by unfold g2pi; fun_prop) gaussian2pi_moments_integrable.1
    (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'
  set C₂_1 : ℝ := 2 + (Module.finrank ℝ ℝ : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)
  set C₀ : ℝ := Real.exp C₂_1 * ‖u₀‖
  set c_raw : ℝ := oscI0 / (8 * Real.pi * ‖stdGaussLp‖); set c₀ : ℝ := c_raw / 2
  have hc₀_pos : 0 < c₀ := by have := norm_stdGaussLp_pos; positivity
  have hcRem : 0 < cRem := by unfold cRem; positivity
  set Ω₀ : ℝ := max (max (2 * Real.pi + 1) (4 * oscKerr / oscI0 + 1))
    (Real.sqrt (2 * Real.pi * (cRem * ‖u₀‖) / c₀) + 1)
  have hΩ₀_ge1 : 1 ≤ Ω₀ := le_trans (by linarith [Real.pi_pos])
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C₀, c₀, Ω₀, by positivity, hc₀_pos, hΩ₀_ge1, fun ω hω ↦ ?_⟩
  have hω1 : 1 ≤ ω := hΩ₀_ge1.trans hω
  have hω_pi : 2 * Real.pi + 1 ≤ ω := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hω)
  set h : ℝ := 2 * Real.pi / ω ^ 2; have hh_pos : 0 < h := by positivity
  have hh_le1 : h ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [Real.pi_pos]
  have hV := hasBoundedDerivs_oscillatoryCos hω1
  obtain ⟨ψ, hψ0, hψsol1, hψbd1⟩ :=
    exists_isSchrodingerH2Solution hV (a := 0) (b := 1) (t₀ := 0) ⟨le_rfl, zero_le_one⟩ u₀
  have hsub0h : Set.Icc 0 h ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hh_le1
  have hψsol := isSchrodingerH2Solution_mono' hV.of_le_zero hsub0h hψsol1
  refine ⟨_, hV, ψ, rfl, hψ0, hh_pos, hh_le1, hψsol, fun t ht ↦ (hψbd1 t (hsub0h ht)).trans <|
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by
      rw [sub_zero, abs_of_nonneg ht.1]
      nlinarith [(hsub0h ht).2, show (0 : ℝ) ≤ C₂_1 by positivity])) (norm_nonneg u₀), ?_⟩
  have hω_big : 2 * (oscKerr / ω) ≤ oscI0 / 2 := by
    have hgt : 4 * oscKerr / oscI0 < ω :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hω))
    rw [show 2 * (oscKerr / ω) = (2 * oscKerr) / ω by ring,
      div_le_div_iff₀ (by linarith) zero_lt_two]
    linarith [(div_lt_iff₀ hI₀_pos).1 hgt]
  have hh_small : cRem * ‖u₀‖ * h ≤ c₀ := by
    rw [show cRem * ‖u₀‖ * h = 2 * Real.pi * (cRem * ‖u₀‖) / ω ^ 2 by dsimp only [h]; ring]
    exact (div_sq_lt_of_sqrt_lt (by positivity) hc₀_pos
      (lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hω))).le
  have hsub : cRem * ‖u₀‖ * h ^ 3 ≤ c₀ * h ^ 2 :=
    (mul_le_mul_of_nonneg_right hh_small (sq_nonneg h)).trans_eq' (by ring)
  have hcomb := (sub_le_sub_right (norm_oscillatory_frozen_lower_bound hω1 hω_big) _).trans
    (norm_oscillatory_frozen_sub_strang_le hω1 hh_le1 hψ0 hψsol)
  change c₀ * h ^ 2 ≤
    ‖strangStep hV.of_le_zero h (sobolevToLp2 h02' (ψ 0)) - sobolevToLp2 h02' (ψ h)‖
  dsimp only [c₀, c_raw, h] at hsub ⊢; rw [hψ0] at hcomb ⊢; linarith

/-- **Failure of universal `O(h³)` local and `O(t_n h²)` global bounds under `V ∈ C_b²` alone**:
on `E = ℝ`, there is a universal constant `C₀ > 0` such that for every `C > 0`, there exist
`ω ≥ 1`, `h = 2π / ω² ∈ (0, 1]`, a potential `V ∈ C_b²(ℝ, ℝ; 1)`, and an exact `H²` solution `ψ`
on `[0, h]` with `‖ψ t‖_{H²} ≤ C₀` violating both `C h³ C₀` (one step) and `C (1 · h) h² C₀`
(discrete global bound at `n = 1`). -/
theorem exists_cb2_strangStep_sub_exact_lower_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C > 0,
      ∃ (ω h : ℝ) (V : ℝ → ℝ) (hV : HasBoundedDerivs 2 V 1) (ψ : ℝ → H^{2}(ℝ, ℂ)),
        1 ≤ ω ∧ 0 < h ∧ h ≤ 1 ∧ h = 2 * Real.pi / ω ^ 2 ∧
        IsSchrodingerH2Solution hV.of_le_zero ψ 0 h ∧
        (∀ t ∈ Set.Icc 0 h, ‖ψ t‖ ≤ C₀) ∧
        C * h ^ 3 * C₀ <
          ‖strangStep hV.of_le_zero h (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ 0)) -
            sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ h)‖ ∧
        C * ((1 : ℕ) * h) * h ^ 2 * C₀ <
          ‖(strangStep hV.of_le_zero h)^[1] (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ 0)) -
            sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ (0 + (1 : ℕ) * h))‖ := by
  obtain ⟨C₀, c₀, Ω₀, hC₀, hc₀, hΩ₀, hquad⟩ := exists_cb2_strangStep_quadratic_lower_bound
  refine ⟨C₀, hC₀, fun C hC ↦ ?_⟩
  set ω : ℝ := max Ω₀ (Real.sqrt (2 * Real.pi * C * C₀ / c₀) + 1)
  obtain ⟨V, hV, ψ, -, -, hh_pos, hh_le1, hsol, hbd, hlb⟩ := hquad ω (le_max_left _ _)
  set h : ℝ := 2 * Real.pi / ω ^ 2
  have hCh : C * h * C₀ < c₀ := by
    rw [show C * h * C₀ = 2 * Real.pi * C * C₀ / ω ^ 2 by dsimp only [h]; ring]
    exact div_sq_lt_of_sqrt_lt (by positivity) hc₀ (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hstrict : C * h ^ 3 * C₀ <
      ‖strangStep hV.of_le_zero h (sobolevToLp2 h02' (ψ 0)) - sobolevToLp2 h02' (ψ h)‖ :=
    ((mul_lt_mul_of_pos_right hCh (sq_pos_of_pos hh_pos)).trans_eq' (by ring)).trans_le hlb
  refine ⟨ω, h, V, hV, ψ, hΩ₀.trans (le_max_left _ _), hh_pos, hh_le1, rfl, hsol, hbd, hstrict, ?_⟩
  simpa only [Function.iterate_one, Nat.cast_one, one_mul, zero_add,
    show C * h * h ^ 2 * C₀ = C * h ^ 3 * C₀ by ring] using hstrict

end Cb2Sharpness

end SchrodingerSplitting
