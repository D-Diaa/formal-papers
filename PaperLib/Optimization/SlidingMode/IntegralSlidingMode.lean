module

public import PaperLib.Analysis.ODE.HurwitzISS
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Continuous-Time Integral Sliding Mode Control and Matched Disturbance Rejection

This module develops continuous-time Integral Sliding Mode Control (ISMC / PI-SMC) for
finite-dimensional linear / feedback-linearized systems with single-channel control input:

1. **Integral sliding variable, PI-SMC inner control, and oblique disturbance projection**
   (`SlidingMode.integralSlidingVar`, `SlidingMode.piSMCInnerControl`,
   `SlidingMode.obliqueDisturbanceProj`): defines
   $s(t) = M \cdot z(t) - \int_0^t M \cdot (A + B K) z(\tau)\,d\tau$,
   $u(z, s) = K z - m_3^{-1}(k_0 |s|^\alpha \mathrm{sgn}(s) + k_4 s + k_5 \mathrm{sgn}(s))
   \mathbf{1}$ ($m_3 = M \cdot (B \mathbf{1})$), and the oblique projection $P_B$ annihilating
   matched perturbations $B \delta$.
2. **Sliding-variable differentiation and quadratic Lyapunov decay**
   (`SlidingMode.hasDerivAt_integralSlidingVar`,
   `SlidingMode.hasDerivAt_quadraticLyapunov_integralSliding`,
   `SlidingMode.deriv_quadraticLyapunov_integralSliding_le`): differentiates $s(t)$ via FTC and
   proves $\dot{V}(t) \le -k_4 s(t)^2 - k_0 |s(t)|^{\alpha + 1} - \eta |s(t)|
   \le -\eta |s(t)| \le 0$.
3. **Finite-time reaching and positive invariance**
   (`SlidingMode.finite_time_reaching_of_lyapunov_decay`,
   `SlidingMode.eq_zero_of_eq_zero_of_lyapunov_decay`, `SlidingMode.finite_time_reaching_piSMC`):
   proves $|s(t)| \le \max(|s(0)| - \eta t, 0)$ for $t \ge 0$ and $s(t) = 0$ for
   $t \ge |s(0)| / \eta$.
4. **Reduced-order sliding-mode ODE, matched disturbance rejection, and ISS / UUB**
   (`SlidingMode.integralSliding_reduced_ode`,
   `SlidingMode.tendsto_zero_of_isHurwitzStable_integralSliding`,
   `SlidingMode.iss_bound_of_isHurwitzStable_integralSliding`,
   `SlidingMode.ultimately_bounded_of_isHurwitzStable_integralSliding`): derives
   $\dot{z} = (A + B K) z + P_B d$ on $(T_r, \infty)$ when $s \equiv 0$ on $[T_r, \infty)$, and
   deduces CICS convergence, exponential ISS, and uniform ultimate boundedness.
5. **Concrete `Fin 2` witnesses**
   (`SlidingMode.exists_fin_two_ismc_witness_and_mismatched_sharpness`): explicit `Fin 2`
   reaching-and-sliding witness under non-vanishing matched disturbance and
   mismatched-disturbance non-zero steady-state sharpness witness.

## Main declarations

- `SlidingMode.integralSlidingVar`, `_def`, `_apply`, `_zero`.
- `SlidingMode.piSMCInnerControl`, `_def`, `_apply`,
  `SlidingMode.dotProduct_mulVec_piSMCInnerControl`.
- `SlidingMode.obliqueDisturbanceProj`, `_def`, `_apply`, `_mulVec_eq_zero`, `_add_mulVec`.
- `SlidingMode.continuousOn_integralSlidingVar`, `SlidingMode.hasDerivAt_integralSlidingVar`,
  `SlidingMode.hasDerivAt_integralSlidingVar_of_continuousOn`,
  `SlidingMode.hasDerivAt_quadraticLyapunov_integralSliding`,
  `SlidingMode.deriv_quadraticLyapunov_integralSliding_le`,
  `SlidingMode.deriv_quadraticLyapunov_integralSliding_le_neg_eta`,
  `SlidingMode.deriv_quadraticLyapunov_integralSliding_nonpos`,
  `SlidingMode.mul_deriv_integralSlidingVar_le`.
- `SlidingMode.finite_time_reaching_of_lyapunov_decay`,
  `SlidingMode.eq_zero_of_eq_zero_of_lyapunov_decay`, `SlidingMode.finite_time_reaching_piSMC`.
- `SlidingMode.integralSliding_reduced_ode`,
  `SlidingMode.integralSliding_reduced_ode_of_continuousOn`,
  `SlidingMode.tendsto_zero_of_isHurwitzStable_integralSliding`,
  `SlidingMode.tendsto_zero_of_isHurwitzStable_integralSliding_matched`,
  `SlidingMode.iss_bound_of_isHurwitzStable_integralSliding`,
  `SlidingMode.ultimately_bounded_of_isHurwitzStable_integralSliding`,
  `SlidingMode.exists_ultimate_bound_of_isHurwitzStable_integralSliding`.
- `SlidingMode.exists_fin_two_ismc_witness_and_mismatched_sharpness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace SlidingMode

/-! ### 1. Integral Sliding Variable and PI-SMC Inner Control -/

section Definitions

variable {n : Type*} [Fintype n]

/-- Continuous-time integral sliding variable
$s(t) = M \cdot z(t) - \int_0^t M \cdot (A + B K) z(\tau)\,d\tau$. -/
noncomputable def integralSlidingVar (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) (z : ℝ → n → ℝ) (t : ℝ) : ℝ :=
  M ⬝ᵥ z t - ∫ τ in (0 : ℝ)..t, M ⬝ᵥ ((A + B * K) *ᵥ z τ)

/-- Definitional unfolding of `SlidingMode.integralSlidingVar`. -/
theorem integralSlidingVar_def (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) (z : ℝ → n → ℝ) :
    integralSlidingVar M A B K z =
      fun t ↦ M ⬝ᵥ z t - ∫ τ in (0 : ℝ)..t, M ⬝ᵥ ((A + B * K) *ᵥ z τ) := rfl

/-- Evaluation formula for `SlidingMode.integralSlidingVar`. -/
@[simp, grind =]
theorem integralSlidingVar_apply (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) (z : ℝ → n → ℝ) (t : ℝ) :
    integralSlidingVar M A B K z t =
      M ⬝ᵥ z t - ∫ τ in (0 : ℝ)..t, M ⬝ᵥ ((A + B * K) *ᵥ z τ) := rfl

/-- At `t = 0`, the integral sliding variable evaluates to `M ⬝ᵥ z 0`. -/
theorem integralSlidingVar_zero (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) (z : ℝ → n → ℝ) :
    integralSlidingVar M A B K z 0 = M ⬝ᵥ z 0 := by simp

/-- Continuous-time PI-SMC inner control law
$u(z, s) = K z - m_3^{-1}(k_0 |s|^\alpha \mathrm{sgn}(s) + k_4 s + k_5 \mathrm{sgn}(s)) \mathbf{1}$
where $m_3 = M \cdot (B \mathbf{1})$. -/
noncomputable def piSMCInnerControl (M : n → ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) (k₀ k₄ k₅ α : ℝ) (z : n → ℝ) (s : ℝ) : Fin 1 → ℝ :=
  K *ᵥ z - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ *
    (k₀ * |s| ^ α * Real.sign s + k₄ * s + k₅ * Real.sign s)) • fun _ ↦ 1

/-- Definitional unfolding of `SlidingMode.piSMCInnerControl`. -/
theorem piSMCInnerControl_def (M : n → ℝ) (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ)
    (k₀ k₄ k₅ α : ℝ) (z : n → ℝ) (s : ℝ) :
    piSMCInnerControl M B K k₀ k₄ k₅ α z s =
      K *ᵥ z - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ *
        (k₀ * |s| ^ α * Real.sign s + k₄ * s + k₅ * Real.sign s)) • fun _ ↦ 1 := rfl

/-- Componentwise evaluation formula for `SlidingMode.piSMCInnerControl`. -/
@[simp, grind =]
theorem piSMCInnerControl_apply (M : n → ℝ) (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ)
    (k₀ k₄ k₅ α : ℝ) (z : n → ℝ) (s : ℝ) (i : Fin 1) :
    piSMCInnerControl M B K k₀ k₄ k₅ α z s i =
      (K *ᵥ z) i - (M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ *
        (k₀ * |s| ^ α * Real.sign s + k₄ * s + k₅ * Real.sign s) := by
  simp [piSMCInnerControl_def]

/-- Scalar sliding-channel projection of `B *ᵥ piSMCInnerControl`: whenever
`M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0`, `m₃⁻¹` cancels `M ⬝ᵥ (B *ᵥ fun _ ↦ 1)`. -/
theorem dotProduct_mulVec_piSMCInnerControl (M : n → ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) (k₀ k₄ k₅ α : ℝ) (z : n → ℝ) (s : ℝ)
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) :
    M ⬝ᵥ (B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α z s) =
      M ⬝ᵥ ((B * K) *ᵥ z) - (k₀ * |s| ^ α * Real.sign s + k₄ * s + k₅ * Real.sign s) := by
  rw [piSMCInnerControl_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hm₃, one_mul]

/-- Oblique disturbance projection along `B *ᵥ fun _ ↦ 1` onto `ker M`:
$P_B(v) = v - m_3^{-1} (M \cdot v) (B \mathbf{1})$. -/
noncomputable def obliqueDisturbanceProj (M : n → ℝ) (B : Matrix n (Fin 1) ℝ)
    (v : n → ℝ) : n → ℝ :=
  v - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ v)) • (B *ᵥ fun _ ↦ 1)

/-- Definitional unfolding of `SlidingMode.obliqueDisturbanceProj`. -/
theorem obliqueDisturbanceProj_def (M : n → ℝ) (B : Matrix n (Fin 1) ℝ) (v : n → ℝ) :
    obliqueDisturbanceProj M B v =
      v - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ v)) • (B *ᵥ fun _ ↦ 1) := rfl

/-- Evaluation formula for `SlidingMode.obliqueDisturbanceProj`. -/
@[simp, grind =]
theorem obliqueDisturbanceProj_apply (M : n → ℝ) (B : Matrix n (Fin 1) ℝ) (v : n → ℝ) (i : n) :
    obliqueDisturbanceProj M B v i =
      v i - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ v)) * (B *ᵥ fun _ ↦ 1) i := rfl

private lemma fin_one_eq_smul_ones (u : Fin 1 → ℝ) : u = (u 0) • fun _ : Fin 1 ↦ (1 : ℝ) := by
  ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp

/-- Matched disturbance annihilation: whenever `M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0`, every matched
disturbance `B *ᵥ δ` lies in the kernel of `obliqueDisturbanceProj M B`. -/
theorem obliqueDisturbanceProj_mulVec_eq_zero (M : n → ℝ) (B : Matrix n (Fin 1) ℝ)
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) (δ : Fin 1 → ℝ) :
    obliqueDisturbanceProj M B (B *ᵥ δ) = 0 := by
  rw [obliqueDisturbanceProj_def, fin_one_eq_smul_ones δ, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hm₃, mul_one, sub_self]

/-- Invariance of `obliqueDisturbanceProj M B` under arbitrary matched perturbations `B *ᵥ δ`. -/
theorem obliqueDisturbanceProj_add_mulVec (M : n → ℝ) (B : Matrix n (Fin 1) ℝ)
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) (δ : Fin 1 → ℝ) (v : n → ℝ) :
    obliqueDisturbanceProj M B (B *ᵥ δ + v) = obliqueDisturbanceProj M B v := by
  ext i
  have h0 := congrFun (obliqueDisturbanceProj_mulVec_eq_zero M B hm₃ δ) i
  simp only [obliqueDisturbanceProj_apply, Pi.zero_apply, sub_eq_zero] at h0
  simp only [obliqueDisturbanceProj_apply, Pi.add_apply, dotProduct_add, mul_add]; linarith

end Definitions

/-! ### 2. Sliding Variable Differentiation and Quadratic Lyapunov Decay -/

section LyapunovCalculus

variable {n : Type*} [Fintype n]

private noncomputable def dotCLM (M : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ M ⬝ᵥ v, map_add' := dotProduct_add M
      map_smul' := fun c v ↦ by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply] }

private noncomputable def slidingIntegrandCLM (M : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ M ⬝ᵥ ((A + B * K) *ᵥ v)
      map_add' := fun u v ↦ by rw [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c v ↦ by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply] }

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_of_continuousOn_Ici {E : Type*} [NormedAddCommGroup E]
    {z : ℝ → E} {t : ℝ} (hz_cont : ContinuousOn z (Ici 0)) (ht : 0 ≤ t) :
    IntervalIntegrable z volume 0 t :=
  (hz_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht

private lemma stronglyMeasurableAtFilter_of_continuousOn_Ici {E : Type*} [NormedAddCommGroup E]
    {z : ℝ → E} {t : ℝ} (hz_cont : ContinuousOn z (Ici 0)) (ht : 0 < t) :
    StronglyMeasurableAtFilter z (𝓝 t) volume :=
  ⟨Ioi 0, Ioi_mem_nhds ht,
    (hz_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩

/-- Continuity of `integralSlidingVar M A B K z` on `[0, ∞)` when `z` is continuous on
`[0, ∞)`. -/
theorem continuousOn_integralSlidingVar (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) {z : ℝ → n → ℝ} (hz_cont : ContinuousOn z (Ici 0)) :
    ContinuousOn (integralSlidingVar M A B K z) (Ici 0) := by
  let φ := slidingIntegrandCLM M A B K
  have hφ_cont : ContinuousOn (fun τ ↦ φ (z τ)) (Ici 0) := φ.continuous.comp_continuousOn hz_cont
  have hint_cont : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, φ (z τ)) (Ici 0) := by
    intro t ht
    have hintT : IntegrableOn (fun τ ↦ φ (z τ)) (Icc 0 (t + 1)) volume :=
      (hφ_cont.mono Icc_subset_Ici_self).integrableOn_Icc
    have hprim : ContinuousOn (fun x ↦ ∫ τ in (0 : ℝ)..x, φ (z τ)) (Icc 0 (t + 1)) :=
      (intervalIntegral.continuousOn_primitive hintT).congr fun x hx ↦
        intervalIntegral.integral_of_le hx.1
    have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := mem_nhdsWithin.mpr
      ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
        fun x hx ↦ ⟨mem_Ici.mp hx.2, (mem_Iio.mp hx.1).le⟩⟩
    exact (hprim.continuousWithinAt ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  exact ((dotCLM M).continuous.comp_continuousOn hz_cont).sub hint_cont

/-- Derivative of `integralSlidingVar M A B K z` at `t` via
`intervalIntegral.integral_hasDerivAt_right`. -/
theorem hasDerivAt_integralSlidingVar (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) {z : ℝ → n → ℝ} {z' : n → ℝ} {t : ℝ}
    (hz_int : IntervalIntegrable z volume 0 t) (hz_meas : StronglyMeasurableAtFilter z (𝓝 t))
    (hz : HasDerivAt z z' t) :
    HasDerivAt (integralSlidingVar M A B K z) (M ⬝ᵥ (z' - (A + B * K) *ᵥ z t)) t := by
  let φ := slidingIntegrandCLM M A B K
  have hdot := (dotCLM M).hasFDerivAt.comp_hasDerivAt t hz
  obtain ⟨u, hu_nhds, hu_meas⟩ := hz_meas
  have hint_deriv : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, φ (z u)) (φ (z t)) t :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_clm_comp φ hz_int)
      ⟨u, hu_nhds, φ.continuous.comp_aestronglyMeasurable hu_meas⟩
      (φ.continuous.continuousAt.comp hz.continuousAt)
  refine (hdot.sub hint_deriv).congr_deriv ?_
  simp only [dotCLM, φ, slidingIntegrandCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sub]

/-- Derivative of `integralSlidingVar M A B K z` at `t > 0` when `z` is continuous on `[0, ∞)`
and differentiable at `t`. -/
theorem hasDerivAt_integralSlidingVar_of_continuousOn (M : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ) {z : ℝ → n → ℝ} {z' : n → ℝ} {t : ℝ}
    (hz_cont : ContinuousOn z (Ici 0)) (ht : 0 < t) (hz : HasDerivAt z z' t) :
    HasDerivAt (integralSlidingVar M A B K z) (M ⬝ᵥ (z' - (A + B * K) *ᵥ z t)) t :=
  hasDerivAt_integralSlidingVar M A B K (intervalIntegrable_of_continuousOn_Ici hz_cont ht.le)
    (stronglyMeasurableAtFilter_of_continuousOn_Ici hz_cont ht) hz

private lemma mul_sign_eq_abs (r : ℝ) : r * Real.sign r = |r| := by
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

private lemma abs_rpow_mul_abs (r α : ℝ) (hα : 0 < α) : |r| ^ α * |r| = |r| ^ (α + 1) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Real.zero_rpow (by positivity : α + 1 ≠ 0)]
  · rw [← Real.rpow_add_one (abs_pos.mpr hr).ne']

/-- Exact closed-loop quadratic Lyapunov derivative identity for `V(t) = s(t)^2 / 2` under
`piSMCInnerControl`. -/
theorem hasDerivAt_quadraticLyapunov_integralSliding (M : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ) {k₀ k₄ k₅ α : ℝ} {z d : ℝ → n → ℝ}
    {t : ℝ} (hz_int : IntervalIntegrable z volume 0 t)
    (hz_meas : StronglyMeasurableAtFilter z (𝓝 t))
    (hz : HasDerivAt z (A *ᵥ z t + B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α (z t)
      (integralSlidingVar M A B K z t) + d t) t) (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0)
    (hα : 0 < α) :
    HasDerivAt (fun τ ↦ (integralSlidingVar M A B K z τ) ^ 2 / 2)
      (-k₄ * (integralSlidingVar M A B K z t) ^ 2 -
        k₀ * |integralSlidingVar M A B K z t| ^ (α + 1) -
        k₅ * |integralSlidingVar M A B K z t| + integralSlidingVar M A B K z t * (M ⬝ᵥ d t)) t := by
  set s := integralSlidingVar M A B K z
  have hs : HasDerivAt s
      (-(k₀ * |s t| ^ α * Real.sign (s t) + k₄ * s t + k₅ * Real.sign (s t)) + M ⬝ᵥ d t) t := by
    refine (hasDerivAt_integralSlidingVar M A B K hz_int hz_meas hz).congr_deriv ?_
    rw [Matrix.add_mulVec, show A *ᵥ z t + B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α (z t) (s t) +
        d t - (A *ᵥ z t + (B * K) *ᵥ z t) =
      (B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α (z t) (s t) - (B * K) *ᵥ z t) + d t from by abel,
      dotProduct_add, dotProduct_sub,
      dotProduct_mulVec_piSMCInnerControl M B K k₀ k₄ k₅ α (z t) (s t) hm₃]; ring
  have h1 : s t * (k₀ * |s t| ^ α * Real.sign (s t)) = k₀ * |s t| ^ (α + 1) := by
    calc s t * (k₀ * |s t| ^ α * Real.sign (s t))
      _ = k₀ * (|s t| ^ α * (s t * Real.sign (s t))) := by ring
      _ = k₀ * (|s t| ^ α * |s t|) := by rw [mul_sign_eq_abs]
      _ = k₀ * |s t| ^ (α + 1) := by rw [abs_rpow_mul_abs (s t) α hα]
  have h2 : s t * (k₅ * Real.sign (s t)) = k₅ * |s t| := by
    calc s t * (k₅ * Real.sign (s t)) = k₅ * (s t * Real.sign (s t)) := by ring
      _ = k₅ * |s t| := by rw [mul_sign_eq_abs]
  have h_eq : s t * (-(k₀ * |s t| ^ α * Real.sign (s t) + k₄ * s t + k₅ * Real.sign (s t)) +
      M ⬝ᵥ d t) = -k₄ * (s t) ^ 2 - k₀ * |s t| ^ (α + 1) - k₅ * |s t| + s t * (M ⬝ᵥ d t) := by
    linear_combination -h1 - h2
  exact (((hs.pow 2).div_const 2).congr_deriv (by ring)).congr_deriv h_eq

/-- Closed-loop quadratic Lyapunov derivative inequality: under $k_5 \ge \sum_i |M_i| D_i + \eta$,
$\dot{V}(t) \le -k_4 s(t)^2 - k_0 |s(t)|^{\alpha + 1} - \eta |s(t)|$. -/
theorem deriv_quadraticLyapunov_integralSliding_le (M : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ) {k₀ k₄ k₅ α η : ℝ}
    {z d : ℝ → n → ℝ} {D : n → ℝ} {t : ℝ} (hz_int : IntervalIntegrable z volume 0 t)
    (hz_meas : StronglyMeasurableAtFilter z (𝓝 t))
    (hz : HasDerivAt z (A *ᵥ z t + B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α (z t)
      (integralSlidingVar M A B K z t) + d t) t) (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0)
    (hd : ∀ i, |d t i| ≤ D i) (hk₅ : ∑ i, |M i| * D i + η ≤ k₅) (hα : 0 < α) :
    deriv (fun τ ↦ (integralSlidingVar M A B K z τ) ^ 2 / 2) t ≤
      -k₄ * (integralSlidingVar M A B K z t) ^ 2 -
        k₀ * |integralSlidingVar M A B K z t| ^ (α + 1) - η * |integralSlidingVar M A B K z t| := by
  set s := integralSlidingVar M A B K z
  rw [(hasDerivAt_quadraticLyapunov_integralSliding M A B K hz_int hz_meas hz hm₃ hα).deriv]
  have hdot_abs : |M ⬝ᵥ d t| ≤ ∑ i, |M i| * D i :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _))
  have hcross : s t * (M ⬝ᵥ d t) ≤ |s t| * ∑ i, |M i| * D i := by
    calc s t * (M ⬝ᵥ d t) ≤ |s t * (M ⬝ᵥ d t)| := le_abs_self _
      _ = |s t| * |M ⬝ᵥ d t| := abs_mul _ _
      _ ≤ |s t| * ∑ i, |M i| * D i := mul_le_mul_of_nonneg_left hdot_abs (abs_nonneg _)
  have hk₅_mul : (∑ i, |M i| * D i + η) * |s t| ≤ k₅ * |s t| :=
    mul_le_mul_of_nonneg_right hk₅ (abs_nonneg _)
  nlinarith

/-- Linear-in-`|s|` upper bound on the quadratic Lyapunov derivative:
$\dot{V}(t) \le -\eta |s(t)|$. -/
theorem deriv_quadraticLyapunov_integralSliding_le_neg_eta (M : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ) {k₀ k₄ k₅ α η : ℝ}
    {z d : ℝ → n → ℝ} {D : n → ℝ} {t : ℝ} (hz_int : IntervalIntegrable z volume 0 t)
    (hz_meas : StronglyMeasurableAtFilter z (𝓝 t))
    (hz : HasDerivAt z (A *ᵥ z t + B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α (z t)
      (integralSlidingVar M A B K z t) + d t) t) (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0)
    (hd : ∀ i, |d t i| ≤ D i) (hk₅ : ∑ i, |M i| * D i + η ≤ k₅)
    (hk₄ : 0 < k₄) (hk₀ : 0 < k₀) (hα : 0 < α) :
    deriv (fun τ ↦ (integralSlidingVar M A B K z τ) ^ 2 / 2) t ≤
      -η * |integralSlidingVar M A B K z t| := by
  have hle := deriv_quadraticLyapunov_integralSliding_le M A B K hz_int hz_meas hz hm₃ hd hk₅ hα
  have hk₄_nn : 0 ≤ k₄ * (integralSlidingVar M A B K z t) ^ 2 := mul_nonneg hk₄.le (sq_nonneg _)
  have hk₀_nn : 0 ≤ k₀ * |integralSlidingVar M A B K z t| ^ (α + 1) :=
    mul_nonneg hk₀.le (Real.rpow_nonneg (abs_nonneg _) _)
  linarith

/-- Nonpositivity of the closed-loop quadratic Lyapunov derivative: $\dot{V}(t) \le 0$. -/
theorem deriv_quadraticLyapunov_integralSliding_nonpos (M : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ) {k₀ k₄ k₅ α η : ℝ}
    {z d : ℝ → n → ℝ} {D : n → ℝ} {t : ℝ} (hz_int : IntervalIntegrable z volume 0 t)
    (hz_meas : StronglyMeasurableAtFilter z (𝓝 t))
    (hz : HasDerivAt z (A *ᵥ z t + B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α (z t)
      (integralSlidingVar M A B K z t) + d t) t) (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0)
    (hd : ∀ i, |d t i| ≤ D i) (hk₅ : ∑ i, |M i| * D i + η ≤ k₅)
    (hη : 0 < η) (hk₄ : 0 < k₄) (hk₀ : 0 < k₀) (hα : 0 < α) :
    deriv (fun τ ↦ (integralSlidingVar M A B K z τ) ^ 2 / 2) t ≤ 0 := by
  have hle := deriv_quadraticLyapunov_integralSliding_le_neg_eta M A B K hz_int hz_meas hz hm₃
    hd hk₅ hk₄ hk₀ hα
  have hη_nn : 0 ≤ η * |integralSlidingVar M A B K z t| := mul_nonneg hη.le (abs_nonneg _)
  linarith

/-- Sliding reaching inequality $s(t) \dot{s}(t) \le -\eta |s(t)|$ for the closed-loop PI-SMC
system. -/
theorem mul_deriv_integralSlidingVar_le (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) {k₀ k₄ k₅ α η : ℝ} {z d : ℝ → n → ℝ} {D : n → ℝ} {t : ℝ}
    (hz_int : IntervalIntegrable z volume 0 t) (hz_meas : StronglyMeasurableAtFilter z (𝓝 t))
    (hz : HasDerivAt z (A *ᵥ z t + B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α (z t)
      (integralSlidingVar M A B K z t) + d t) t) (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0)
    (hd : ∀ i, |d t i| ≤ D i) (hk₅ : ∑ i, |M i| * D i + η ≤ k₅)
    (hk₄ : 0 < k₄) (hk₀ : 0 < k₀) (hα : 0 < α) :
    integralSlidingVar M A B K z t * deriv (integralSlidingVar M A B K z) t ≤
      -η * |integralSlidingVar M A B K z t| := by
  set s := integralSlidingVar M A B K z
  have hs_deriv := hasDerivAt_integralSlidingVar M A B K hz_int hz_meas hz
  have hV_deriv : HasDerivAt (fun τ ↦ (s τ) ^ 2 / 2) (s t * deriv s t) t := by
    rw [hs_deriv.deriv]; exact ((hs_deriv.pow 2).div_const 2).congr_deriv (by ring)
  rw [← hV_deriv.deriv]
  exact deriv_quadraticLyapunov_integralSliding_le_neg_eta M A B K hz_int hz_meas hz hm₃ hd hk₅
    hk₄ hk₀ hα

end LyapunovCalculus

/-! ### 3. Finite-Time Reaching and Positive Invariance -/

section FiniteTimeReaching

private lemma pos_on_Ioc_of_pos_right {s : ℝ → ℝ} {a b : ℝ}
    (hs_cont : ContinuousOn s (Icc a b)) (hne : ∀ τ ∈ Ioc a b, s τ ≠ 0) (hb : 0 < s b) :
    ∀ τ ∈ Ioc a b, 0 < s τ := by
  intro τ hτ; by_contra hle; push Not at hle
  obtain ⟨c, hc, hsc⟩ := intermediate_value_Icc hτ.2 (hs_cont.mono (Icc_subset_Icc_left hτ.1.le))
    ⟨(lt_of_le_of_ne hle (hne τ hτ)).le, hb.le⟩
  exact hne c ⟨hτ.1.trans_le hc.1, hc.2⟩ hsc

private lemma neg_on_Ioc_of_neg_right {s : ℝ → ℝ} {a b : ℝ}
    (hs_cont : ContinuousOn s (Icc a b)) (hne : ∀ τ ∈ Ioc a b, s τ ≠ 0) (hb : s b < 0) :
    ∀ τ ∈ Ioc a b, s τ < 0 := by
  intro τ hτ; by_contra hge; push Not at hge
  obtain ⟨c, hc, hsc⟩ := intermediate_value_Icc' hτ.2 (hs_cont.mono (Icc_subset_Icc_left hτ.1.le))
    ⟨hb.le, (lt_of_le_of_ne hge (hne τ hτ).symm).le⟩
  exact hne c ⟨hτ.1.trans_le hc.1, hc.2⟩ hsc

private lemma segment_decay_of_ne_zero_Ioc {s : ℝ → ℝ} {η a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hs_cont : ContinuousOn s (Icc a b)) (hne : ∀ τ ∈ Ioc a b, s τ ≠ 0)
    (hs_decay : ∀ τ > 0, s τ ≠ 0 → DifferentiableAt ℝ s τ ∧ s τ * deriv s τ ≤ -η * |s τ|) :
    (0 < s b → s b - s a ≤ -η * (b - a)) ∧ (s b < 0 → s a - s b ≤ -η * (b - a)) := by
  have hdiff : DifferentiableOn ℝ s (Ioo a b) := fun τ hτ ↦
    (hs_decay τ (ha.trans_lt hτ.1) (hne τ ⟨hτ.1, hτ.2.le⟩)).1.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope s hab hs_cont hdiff
  have hc_mem : c ∈ Ioc a b := ⟨hc.1, hc.2.le⟩
  have hdec := (hs_decay c (ha.trans_lt hc.1) (hne c hc_mem)).2
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun hsb ↦ ?_, fun hsb ↦ ?_⟩
  · have hsc_pos := pos_on_Ioc_of_pos_right hs_cont hne hsb c hc_mem
    rw [abs_of_pos hsc_pos] at hdec
    have hderiv_le : deriv s c ≤ -η := by nlinarith
    rw [hslope, div_le_iff₀ hba] at hderiv_le; linarith
  · have hsc_neg := neg_on_Ioc_of_neg_right hs_cont hne hsb c hc_mem
    rw [abs_of_neg hsc_neg] at hdec
    have hderiv_ge : η ≤ deriv s c := by nlinarith
    rw [hslope, le_div_iff₀ hba] at hderiv_ge; linarith

/-- **Continuous-time finite-time reaching and positive invariance theorem.**
For any `s : ℝ → ℝ` continuous on `[0, ∞)` satisfying `s t * deriv s t ≤ -η * |s t|` (`η > 0`)
at every `t > 0` with `s t ≠ 0`:
1. `|s t| ≤ max (|s 0| - η * t) 0` for all `t ≥ 0`;
2. `s t = 0` for all `t ≥ |s 0| / η`. -/
theorem finite_time_reaching_of_lyapunov_decay {s : ℝ → ℝ} {η : ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hη : 0 < η)
    (hs_decay : ∀ t > 0, s t ≠ 0 → DifferentiableAt ℝ s t ∧ s t * deriv s t ≤ -η * |s t|) :
    (∀ t ≥ 0, |s t| ≤ max (|s 0| - η * t) 0) ∧ (∀ t ≥ |s 0| / η, s t = 0) := by
  have hbound : ∀ t ≥ 0, |s t| ≤ max (|s 0| - η * t) 0 := by
    intro t ht
    rcases eq_or_ne (s t) 0 with hst0 | hst_ne
    · rw [hst0, abs_zero]; exact le_max_right _ _
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    let Z : Set ℝ := Icc 0 t ∩ s ⁻¹' {0}
    by_cases hZ : Z.Nonempty
    · exfalso
      have hZ_closed : IsClosed Z :=
        (hs_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hZ_bdd : BddAbove Z := ⟨t, fun _ hτ ↦ hτ.1.2⟩
      obtain ⟨⟨hτ0, hτt⟩, hτ_zero⟩ := hZ_closed.csSup_mem hZ hZ_bdd
      change s (sSup Z) = 0 at hτ_zero
      have hlt : sSup Z < t := lt_of_le_of_ne hτt (fun h ↦ hst_ne (h ▸ hτ_zero))
      have hne : ∀ τ ∈ Ioc (sSup Z) t, s τ ≠ 0 := fun τ hτ hτ0' ↦
        absurd (le_csSup hZ_bdd ⟨⟨hτ0.trans hτ.1.le, hτ.2⟩, hτ0'⟩) (not_le.mpr hτ.1)
      have hseg := segment_decay_of_ne_zero_Ioc hτ0 hlt
        ((hs_cont.mono Icc_subset_Ici_self).mono (Icc_subset_Icc_left hτ0)) hne hs_decay
      have hpos : 0 < η * (t - sSup Z) := mul_pos hη (sub_pos.mpr hlt)
      rcases lt_trichotomy (s t) 0 with hst_neg | hst0' | hst_pos
      · have hle := hseg.2 hst_neg; rw [hτ_zero, zero_sub] at hle; linarith
      · exact absurd hst0' hst_ne
      · have hle := hseg.1 hst_pos; rw [hτ_zero, sub_zero] at hle; linarith
    · rw [not_nonempty_iff_eq_empty] at hZ
      have hne_Icc : ∀ τ ∈ Icc 0 t, s τ ≠ 0 := fun τ hτ hτ0 ↦ by
        have hmem : τ ∈ Z := ⟨hτ, hτ0⟩; rw [hZ] at hmem; exact hmem
      have hseg := segment_decay_of_ne_zero_Ioc le_rfl ht_pos (hs_cont.mono Icc_subset_Ici_self)
        (fun τ hτ ↦ hne_Icc τ ⟨hτ.1.le, hτ.2⟩) hs_decay
      rcases lt_trichotomy (s t) 0 with hst_neg | hst0' | hst_pos
      · have hs0_neg : s 0 < 0 := by
          by_contra hge; push Not at hge
          obtain ⟨c, hc, hsc⟩ := intermediate_value_Icc' ht_pos.le
            (hs_cont.mono Icc_subset_Ici_self)
            ⟨hst_neg.le, (lt_of_le_of_ne hge (hne_Icc 0 ⟨le_rfl, ht_pos.le⟩).symm).le⟩
          exact hne_Icc c hc hsc
        have hle := hseg.2 hst_neg; rw [abs_of_neg hst_neg, abs_of_neg hs0_neg]
        exact le_max_of_le_left (by linarith)
      · exact absurd hst0' hst_ne
      · have hs0_pos : 0 < s 0 := by
          by_contra hle; push Not at hle
          obtain ⟨c, hc, hsc⟩ := intermediate_value_Icc ht_pos.le
            (hs_cont.mono Icc_subset_Ici_self)
            ⟨(lt_of_le_of_ne hle (hne_Icc 0 ⟨le_rfl, ht_pos.le⟩)).le, hst_pos.le⟩
          exact hne_Icc c hc hsc
        have hle := hseg.1 hst_pos; rw [abs_of_pos hst_pos, abs_of_pos hs0_pos]
        exact le_max_of_le_left (by linarith)
  refine ⟨hbound, fun t ht ↦ ?_⟩
  have hle := hbound t (le_trans (div_nonneg (abs_nonneg _) hη.le) ht)
  have hmul : |s 0| ≤ η * t := by rw [mul_comm]; exact (div_le_iff₀ hη).mp ht
  rw [max_eq_right (sub_nonpos.mpr hmul)] at hle; exact abs_nonpos_iff.mp hle

/-- **Positive invariance of the sliding manifold**: if `s t₀ = 0` at `t₀ ≥ 0`, then `s t = 0`
for all `t ≥ t₀`. -/
theorem eq_zero_of_eq_zero_of_lyapunov_decay {s : ℝ → ℝ} {η t₀ : ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hη : 0 < η)
    (hs_decay : ∀ t > 0, s t ≠ 0 → DifferentiableAt ℝ s t ∧ s t * deriv s t ≤ -η * |s t|)
    (ht₀ : 0 ≤ t₀) (hst₀ : s t₀ = 0) : ∀ t ≥ t₀, s t = 0 := by
  let s_shift : ℝ → ℝ := fun τ ↦ s (t₀ + τ)
  have hs_shift_cont : ContinuousOn s_shift (Ici 0) :=
    hs_cont.comp (continuous_const.add continuous_id).continuousOn fun τ hτ ↦ by
      change 0 ≤ t₀ + τ; linarith [mem_Ici.mp hτ]
  have hs_shift_decay : ∀ τ > 0, s_shift τ ≠ 0 →
      DifferentiableAt ℝ s_shift τ ∧ s_shift τ * deriv s_shift τ ≤ -η * |s_shift τ| := by
    intro τ hτ hne; obtain ⟨hd, hdec⟩ := hs_decay (t₀ + τ) (by linarith) hne
    have hcomp : HasDerivAt s_shift (deriv s (t₀ + τ)) τ := by
      simpa only [Function.comp_def, zero_add, mul_one] using
        hd.hasDerivAt.comp τ ((hasDerivAt_const τ t₀).add (hasDerivAt_id τ))
    exact ⟨hcomp.differentiableAt, by rw [hcomp.deriv]; exact hdec⟩
  have hreach := (finite_time_reaching_of_lyapunov_decay hs_shift_cont hη hs_shift_decay).2
  intro t ht
  have hτ : |s_shift 0| / η ≤ t - t₀ := by
    simp only [s_shift, add_zero, hst₀, abs_zero, zero_div, sub_nonneg, ht]
  simpa only [s_shift, add_sub_cancel] using hreach (t - t₀) hτ

/-- End-to-end closed-loop finite-time reaching and positive invariance for continuous-time
PI-SMC. -/
theorem finite_time_reaching_piSMC {n : Type*} [Fintype n] (M : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ) {k₀ k₄ k₅ α η : ℝ}
    {z d : ℝ → n → ℝ} {D : n → ℝ} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) (hd : ∀ t > 0, ∀ i, |d t i| ≤ D i)
    (hk₅ : ∑ i, |M i| * D i + η ≤ k₅) (hη : 0 < η) (hk₄ : 0 < k₄) (hk₀ : 0 < k₀) (hα : 0 < α)
    (hz_ode : ∀ t > 0, integralSlidingVar M A B K z t ≠ 0 →
      HasDerivAt z (A *ᵥ z t + B *ᵥ piSMCInnerControl M B K k₀ k₄ k₅ α (z t)
        (integralSlidingVar M A B K z t) + d t) t) :
    (∀ t ≥ 0, |integralSlidingVar M A B K z t| ≤
      max (|integralSlidingVar M A B K z 0| - η * t) 0) ∧
    (∀ t ≥ |integralSlidingVar M A B K z 0| / η, integralSlidingVar M A B K z t = 0) := by
  refine finite_time_reaching_of_lyapunov_decay
    (continuousOn_integralSlidingVar M A B K hz_cont) hη fun t ht hne ↦ ?_
  have hz_int := intervalIntegrable_of_continuousOn_Ici hz_cont ht.le
  have hz_meas := stronglyMeasurableAtFilter_of_continuousOn_Ici hz_cont ht
  have hz := hz_ode t ht hne
  exact ⟨(hasDerivAt_integralSlidingVar M A B K hz_int hz_meas hz).differentiableAt,
    mul_deriv_integralSlidingVar_le M A B K hz_int hz_meas hz hm₃ (hd t ht) hk₅ hk₄ hk₀ hα⟩

end FiniteTimeReaching

/-! ### 4. Reduced-Order Sliding-Mode ODE and Matched Disturbance Rejection -/

section ReducedOrderAndISS

variable {n : Type*} [Fintype n]

/-- **Reduced-order sliding-mode ODE.**
When `integralSlidingVar M A B K z = 0` on `[T_r, ∞)` and `z` solves
`z'(t) = A z(t) + B w_eq(t) + d(t)` on `(T_r, ∞)`, equivalent control yields
`z'(t) = (A + B * K) z(t) + (d(t) - m₃⁻¹ (M ⬝ᵥ d(t)) (B 1))` on `(T_r, ∞)`. -/
theorem integralSliding_reduced_ode (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (K : Matrix (Fin 1) n ℝ) {z : ℝ → n → ℝ} {w_eq : ℝ → Fin 1 → ℝ} {d : ℝ → n → ℝ} {T_r : ℝ}
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0)
    (hs_zero : ∀ t ∈ Set.Ici T_r, integralSlidingVar M A B K z t = 0)
    (hz_int : ∀ t ∈ Set.Ioi T_r, IntervalIntegrable z volume 0 t)
    (hz_meas : ∀ t ∈ Set.Ioi T_r, StronglyMeasurableAtFilter z (𝓝 t))
    (hz_deriv : ∀ t ∈ Set.Ioi T_r, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + d t) t) :
    ∀ t ∈ Set.Ioi T_r, HasDerivAt z ((A + B * K) *ᵥ z t +
      (d t - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ d t)) • (B *ᵥ fun _ ↦ 1))) t := by
  intro t ht
  have hs_ev : integralSlidingVar M A B K z =ᶠ[𝓝 t] 0 :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦ hs_zero τ (Ioi_subset_Ici_self hτ)
  have hdot_zero : M ⬝ᵥ (A *ᵥ z t + B *ᵥ w_eq t + d t - (A + B * K) *ᵥ z t) = 0 :=
    (hasDerivAt_integralSlidingVar M A B K (hz_int t ht) (hz_meas t ht)
      (hz_deriv t ht)).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hs_ev)
  let u_diff : Fin 1 → ℝ := w_eq t - K *ᵥ z t
  have hu_smul : u_diff = (u_diff 0) • fun _ : Fin 1 ↦ (1 : ℝ) := fin_one_eq_smul_ones u_diff
  have hsub_eq : A *ᵥ z t + B *ᵥ w_eq t + d t - (A + B * K) *ᵥ z t =
      (u_diff 0) • (B *ᵥ fun _ ↦ 1) + d t := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← hu_smul]
    simp only [u_diff, Matrix.mulVec_sub]; abel
  rw [hsub_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot_zero
  have hu0 : u_diff 0 = -((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ d t)) := by
    have hmul : (M ⬝ᵥ (B *ᵥ fun _ ↦ 1)) * u_diff 0 = -(M ⬝ᵥ d t) := by linarith
    simpa only [← mul_assoc, inv_mul_cancel₀ hm₃, one_mul, mul_neg] using
      congrArg (fun x ↦ (M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * x) hmul
  refine (hz_deriv t ht).congr_deriv ?_
  have hB_diff : B *ᵥ w_eq t - (B * K) *ᵥ z t = (u_diff 0) • (B *ᵥ fun _ ↦ 1) := by
    rw [← Matrix.mulVec_smul, ← hu_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hu0, neg_smul] at hB_diff
  rw [Matrix.add_mulVec, show A *ᵥ z t + B *ᵥ w_eq t + d t =
    A *ᵥ z t + (B * K) *ᵥ z t + (d t + (B *ᵥ w_eq t - (B * K) *ᵥ z t)) from by abel,
    hB_diff, ← sub_eq_add_neg]

/-- Reduced-order sliding-mode ODE when `z` is continuous on `[0, ∞)` and `0 ≤ T_r`. -/
theorem integralSliding_reduced_ode_of_continuousOn (M : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ) {z : ℝ → n → ℝ} {w_eq : ℝ → Fin 1 → ℝ}
    {d : ℝ → n → ℝ} {T_r : ℝ} (hT_r : 0 ≤ T_r) (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0)
    (hz_cont : ContinuousOn z (Set.Ici 0))
    (hs_zero : ∀ t ∈ Set.Ici T_r, integralSlidingVar M A B K z t = 0)
    (hz_deriv : ∀ t ∈ Set.Ioi T_r, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + d t) t) :
    ∀ t ∈ Set.Ioi T_r, HasDerivAt z ((A + B * K) *ᵥ z t +
      (d t - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ d t)) • (B *ᵥ fun _ ↦ 1))) t :=
  integralSliding_reduced_ode M A B K hm₃ hs_zero
    (fun _ ht ↦ intervalIntegrable_of_continuousOn_Ici hz_cont (hT_r.trans_lt ht).le)
    (fun _ ht ↦ stronglyMeasurableAtFilter_of_continuousOn_Ici hz_cont (hT_r.trans_lt ht))
    hz_deriv

private noncomputable def obliqueProjCLM (M : n → ℝ) (B : Matrix n (Fin 1) ℝ) :
    (n → ℝ) →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := obliqueDisturbanceProj M B
      map_add' := fun u v ↦ by
        ext i; simp only [obliqueDisturbanceProj_apply, Pi.add_apply, dotProduct_add, mul_add]; ring
      map_smul' := fun c v ↦ by
        ext i; simp only [obliqueDisturbanceProj_apply, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply]; ring }

private lemma norm_le_norm_symm_equiv (v : n → ℝ) : ‖v‖ ≤ ‖(EuclideanSpace.equiv n ℝ).symm v‖ := by
  have h0 : ((EuclideanSpace.equiv n ℝ).symm v).ofLp = v := rfl
  simpa only [dist_zero_right, WithLp.ofLp_zero, h0] using
    PiLp.dist_ofLp_le ((EuclideanSpace.equiv n ℝ).symm v) 0

private lemma norm_symm_equiv_le (v : n → ℝ) :
    ‖(EuclideanSpace.equiv n ℝ).symm v‖ ≤ Real.sqrt (Fintype.card n) * ‖v‖ := by
  have h0 : ((EuclideanSpace.equiv n ℝ).symm v).ofLp = v := rfl
  simpa only [dist_zero_right, WithLp.ofLp_zero, h0] using
    PiLp.dist_le_sqrt_card_mul_dist_ofLp ((EuclideanSpace.equiv n ℝ).symm v) 0

private lemma toEuclideanCLM_symm_equiv_mulVec [DecidableEq n] (A : Matrix n n ℝ) (v : n → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A ((EuclideanSpace.equiv n ℝ).symm v) =
      (EuclideanSpace.equiv n ℝ).symm (A *ᵥ v) := by ext i; simp

private lemma isLinearCaratheodorySolFrom_euclidean_of_reduced_ode [DecidableEq n]
    (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ)
    {z : ℝ → n → ℝ} {w_eq : ℝ → Fin 1 → ℝ} {d : ℝ → n → ℝ} {T_r : ℝ}
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0)
    (hs_zero : ∀ t ∈ Set.Ici T_r, integralSlidingVar M A B K z t = 0)
    (hz_int : ∀ t ∈ Set.Ioi T_r, IntervalIntegrable z volume 0 t)
    (hz_meas : ∀ t ∈ Set.Ioi T_r, StronglyMeasurableAtFilter z (𝓝 t))
    (hz_deriv : ∀ t ∈ Set.Ioi T_r, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + d t) t)
    (hd_int : ∀ a b, T_r < a → a ≤ b → IntervalIntegrable d volume a b) :
    let e := (EuclideanSpace.equiv n ℝ).symm
    let A_E := Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K)
    let g_E : ℝ → EuclideanSpace ℝ n := fun t ↦ e (obliqueDisturbanceProj M B (d t))
    let z_E : ℝ → EuclideanSpace ℝ n := fun t ↦ e (z t)
    ODE.IsLinearCaratheodorySolFrom A_E g_E (T_r + 1) z_E := by
  intro e A_E g_E z_E
  have hred := integralSliding_reduced_ode M A B K hm₃ hs_zero hz_int hz_meas hz_deriv
  refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t ht ↦ ?_) (fun T hT ↦ ?_)
  · have hdz := e.hasFDerivAt.comp_hasDerivAt t (hred t (mem_Ioi.mpr (by linarith)))
    refine hdz.congr_deriv ?_
    change e ((A + B * K) *ᵥ z t + obliqueDisturbanceProj M B (d t)) = A_E (z_E t) + g_E t
    rw [map_add, ← toEuclideanCLM_symm_equiv_mulVec]
  · exact intervalIntegrable_clm_comp (e : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n)
      (intervalIntegrable_clm_comp (obliqueProjCLM M B) (hd_int (T_r + 1) T (by linarith) hT.le))

/-- **Asymptotic convergence on the integral sliding manifold via CICS.** -/
theorem tendsto_zero_of_isHurwitzStable_integralSliding [DecidableEq n]
    (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ)
    {z : ℝ → n → ℝ} {w_eq : ℝ → Fin 1 → ℝ} {d : ℝ → n → ℝ} {T_r : ℝ}
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) (hHurwitz : (A + B * K).IsHurwitzStable)
    (hs_zero : ∀ t ∈ Set.Ici T_r, integralSlidingVar M A B K z t = 0)
    (hz_int : ∀ t ∈ Set.Ioi T_r, IntervalIntegrable z volume 0 t)
    (hz_meas : ∀ t ∈ Set.Ioi T_r, StronglyMeasurableAtFilter z (𝓝 t))
    (hz_deriv : ∀ t ∈ Set.Ioi T_r, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + d t) t)
    (hd_int : ∀ a b, T_r < a → a ≤ b → IntervalIntegrable d volume a b)
    (hd_proj : Tendsto (fun t ↦ d t - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ d t)) •
      (B *ᵥ fun _ ↦ 1)) atTop (𝓝 0)) : Tendsto z atTop (𝓝 0) := by
  let e := (EuclideanSpace.equiv n ℝ).symm
  let A_E := Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K)
  let g_E : ℝ → EuclideanSpace ℝ n := fun t ↦ e (obliqueDisturbanceProj M B (d t))
  let z_E : ℝ → EuclideanSpace ℝ n := fun t ↦ e (z t)
  have hA_E : A_E.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr hHurwitz
  have hsol := isLinearCaratheodorySolFrom_euclidean_of_reduced_ode M A B K hm₃ hs_zero hz_int
    hz_meas hz_deriv hd_int
  have hg_E : Tendsto g_E atTop (𝓝 0) := by
    simpa only [g_E, obliqueDisturbanceProj_def, Function.comp_def, map_zero] using
      (e.continuous.tendsto 0).comp hd_proj
  have hz_E : Tendsto z_E atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero hA_E hsol hg_E
  have hback : (fun t ↦ (EuclideanSpace.equiv n ℝ) (z_E t)) = z := by ext t i; simp [z_E, e]
  rw [← hback]
  simpa only [Function.comp_def, map_zero] using
    ((EuclideanSpace.equiv n ℝ).continuous.tendsto 0).comp hz_E

/-- **Matched disturbance rejection under arbitrary locally integrable matched perturbations.** -/
theorem tendsto_zero_of_isHurwitzStable_integralSliding_matched [DecidableEq n]
    (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ)
    {z : ℝ → n → ℝ} {w_eq δ : ℝ → Fin 1 → ℝ} {d_mis : ℝ → n → ℝ} {T_r : ℝ}
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) (hHurwitz : (A + B * K).IsHurwitzStable)
    (hs_zero : ∀ t ∈ Set.Ici T_r, integralSlidingVar M A B K z t = 0)
    (hz_int : ∀ t ∈ Set.Ioi T_r, IntervalIntegrable z volume 0 t)
    (hz_meas : ∀ t ∈ Set.Ioi T_r, StronglyMeasurableAtFilter z (𝓝 t))
    (hz_deriv : ∀ t ∈ Set.Ioi T_r, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + (B *ᵥ δ t + d_mis t)) t)
    (hδ_int : ∀ a b, T_r < a → a ≤ b → IntervalIntegrable δ volume a b)
    (hmis_int : ∀ a b, T_r < a → a ≤ b → IntervalIntegrable d_mis volume a b)
    (hmis_lim : Tendsto d_mis atTop (𝓝 0)) : Tendsto z atTop (𝓝 0) := by
  let B_clm : (Fin 1 → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ B *ᵥ u, map_add' := fun u v ↦ Matrix.mulVec_add B u v
      map_smul' := fun c u ↦ Matrix.mulVec_smul B c u }
  have hd_int : ∀ a b, T_r < a → a ≤ b →
      IntervalIntegrable (fun t ↦ B *ᵥ δ t + d_mis t) volume a b := fun a b ha hab ↦
    (intervalIntegrable_clm_comp B_clm (hδ_int a b ha hab)).add (hmis_int a b ha hab)
  have hd_proj : Tendsto (fun t ↦ (B *ᵥ δ t + d_mis t) - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ *
      (M ⬝ᵥ (B *ᵥ δ t + d_mis t))) • (B *ᵥ fun _ ↦ 1)) atTop (𝓝 0) := by
    rw [show (fun t ↦ (B *ᵥ δ t + d_mis t) - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ *
        (M ⬝ᵥ (B *ᵥ δ t + d_mis t))) • (B *ᵥ fun _ ↦ 1)) =
      fun t ↦ obliqueProjCLM M B (d_mis t) from
      funext fun t ↦ obliqueDisturbanceProj_add_mulVec M B hm₃ (δ t) (d_mis t)]
    simpa only [Function.comp_def, map_zero] using
      ((obliqueProjCLM M B).continuous.tendsto 0).comp hmis_lim
  exact tendsto_zero_of_isHurwitzStable_integralSliding M A B K hm₃ hHurwitz hs_zero
    hz_int hz_meas hz_deriv hd_int hd_proj

/-- **Exponential Input-to-State Stability (ISS) on the integral sliding manifold.** -/
theorem iss_bound_of_isHurwitzStable_integralSliding [DecidableEq n]
    (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ)
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) (hHurwitz : (A + B * K).IsHurwitzStable) :
    ∃ K_iss > 0, ∃ α_iss > 0,
      ∀ (z : ℝ → n → ℝ) (w_eq : ℝ → Fin 1 → ℝ) (d : ℝ → n → ℝ) (T_r C : ℝ),
        (∀ t ∈ Set.Ici T_r, integralSlidingVar M A B K z t = 0) →
        (∀ t ∈ Set.Ioi T_r, IntervalIntegrable z volume 0 t) →
        (∀ t ∈ Set.Ioi T_r, StronglyMeasurableAtFilter z (𝓝 t)) →
        (∀ t ∈ Set.Ioi T_r, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + d t) t) →
        (∀ a b, T_r < a → a ≤ b → IntervalIntegrable d volume a b) → 0 ≤ C →
        (∀ t ∈ Set.Ioi T_r,
          ‖d t - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ d t)) • (B *ᵥ fun _ ↦ 1)‖ ≤ C) →
        ∀ t ≥ T_r + 1, ‖z t‖ ≤ K_iss * Real.exp (-α_iss * (t - (T_r + 1))) *
          (Real.sqrt (Fintype.card n) * ‖z (T_r + 1)‖) +
          (K_iss / α_iss) * (Real.sqrt (Fintype.card n) * C) := by
  let e := (EuclideanSpace.equiv n ℝ).symm
  let A_E := Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K)
  have hA_E : A_E.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr hHurwitz
  obtain ⟨K_iss, α_iss, hK_pos, hα_pos, hiss⟩ := ODE.exists_iss_bound_Ici_of_isHurwitzStable hA_E
  refine ⟨K_iss, hK_pos, α_iss, hα_pos,
    fun z w_eq d T_r C hs_zero hz_int hz_meas hz_deriv hd_int hC hd_bound t ht ↦ ?_⟩
  let g_E : ℝ → EuclideanSpace ℝ n := fun τ ↦ e (obliqueDisturbanceProj M B (d τ))
  let z_E : ℝ → EuclideanSpace ℝ n := fun τ ↦ e (z τ)
  have hsol := isLinearCaratheodorySolFrom_euclidean_of_reduced_ode M A B K hm₃ hs_zero hz_int
    hz_meas hz_deriv hd_int
  have hM_nn : 0 ≤ Real.sqrt (Fintype.card n) * C := mul_nonneg (Real.sqrt_nonneg _) hC
  have hg_ae : ∀ᵐ s ∂volume.restrict (Ici (T_r + 1)), ‖g_E s‖ ≤ Real.sqrt (Fintype.card n) * C :=
    ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦
      (norm_symm_equiv_le (obliqueDisturbanceProj M B (d s))).trans
        (mul_le_mul_of_nonneg_left (hd_bound s (mem_Ioi.mpr (by linarith [mem_Ici.mp hs])))
          (Real.sqrt_nonneg _))
  have hiss_E := hiss z_E g_E (T_r + 1) (Real.sqrt (Fintype.card n) * C) hsol hM_nn hg_ae t ht
  have hz_t : ‖z t‖ ≤ ‖z_E t‖ := norm_le_norm_symm_equiv (z t)
  have hscale : K_iss * Real.exp (-α_iss * (t - (T_r + 1))) * ‖z_E (T_r + 1)‖ ≤
      K_iss * Real.exp (-α_iss * (t - (T_r + 1))) * (Real.sqrt (Fintype.card n) * ‖z (T_r + 1)‖) :=
    mul_le_mul_of_nonneg_left (norm_symm_equiv_le (z (T_r + 1))) (by positivity)
  linarith

/-- **Uniform ultimate boundedness (UUB) on the integral sliding manifold.** -/
theorem ultimately_bounded_of_isHurwitzStable_integralSliding [DecidableEq n]
    (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ)
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) (hHurwitz : (A + B * K).IsHurwitzStable)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ B_u ≥ 0, ∀ R ≥ 0, ∃ ΔT ≥ 0,
      ∀ (z : ℝ → n → ℝ) (w_eq : ℝ → Fin 1 → ℝ) (d : ℝ → n → ℝ) (T_r : ℝ),
        (∀ t ∈ Set.Ici T_r, integralSlidingVar M A B K z t = 0) →
        (∀ t ∈ Set.Ioi T_r, IntervalIntegrable z volume 0 t) →
        (∀ t ∈ Set.Ioi T_r, StronglyMeasurableAtFilter z (𝓝 t)) →
        (∀ t ∈ Set.Ioi T_r, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + d t) t) →
        (∀ a b, T_r < a → a ≤ b → IntervalIntegrable d volume a b) →
        (∀ t ∈ Set.Ioi T_r,
          ‖d t - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ d t)) • (B *ᵥ fun _ ↦ 1)‖ ≤ C) →
        ‖z (T_r + 1)‖ ≤ R → ∀ t ≥ T_r + 1 + ΔT, ‖z t‖ ≤ B_u := by
  obtain ⟨K_iss, hK_pos, α_iss, hα_pos, hiss⟩ :=
    iss_bound_of_isHurwitzStable_integralSliding M A B K hm₃ hHurwitz
  let B_u : ℝ := (K_iss / α_iss) * (Real.sqrt (Fintype.card n) * C) + 1
  refine ⟨B_u, by positivity, fun R _ ↦ ?_⟩
  let M₀ : ℝ := K_iss * (Real.sqrt (Fintype.card n) * R) + 1
  have hM₀ : 0 < M₀ := by positivity
  have hexp_lim : Tendsto (fun Δ : ℝ ↦ Real.exp (-α_iss * Δ)) atTop (𝓝 0) := by
    have harg : Tendsto (fun Δ : ℝ ↦ -(α_iss * Δ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα_pos)
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
  obtain ⟨ΔT₀, hΔT₀⟩ := Metric.tendsto_atTop.mp hexp_lim (1 / M₀) (one_div_pos.mpr hM₀)
  refine ⟨max ΔT₀ 0, le_max_right _ _,
    fun z w_eq d T_r hs_zero hz_int hz_meas hz_deriv hd_int hd_bound hzR t ht ↦ ?_⟩
  have ht1 : T_r + 1 ≤ t := by linarith [le_max_right ΔT₀ 0]
  have hexp_lt : Real.exp (-α_iss * (t - (T_r + 1))) < 1 / M₀ := by
    have hpos : 0 ≤ Real.exp (-α_iss * (t - (T_r + 1))) := Real.exp_nonneg _
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hpos] using
      hΔT₀ (t - (T_r + 1)) (by linarith [le_max_left ΔT₀ 0])
  have hR_le : K_iss * (Real.sqrt (Fintype.card n) * ‖z (T_r + 1)‖) ≤ M₀ := by
    have hmul := mul_le_mul_of_nonneg_left hzR (Real.sqrt_nonneg (Fintype.card n))
    linarith [mul_le_mul_of_nonneg_left hmul hK_pos.le]
  have htrans : K_iss * Real.exp (-α_iss * (t - (T_r + 1))) *
      (Real.sqrt (Fintype.card n) * ‖z (T_r + 1)‖) ≤ 1 := by
    calc K_iss * Real.exp (-α_iss * (t - (T_r + 1))) *
          (Real.sqrt (Fintype.card n) * ‖z (T_r + 1)‖)
      _ = (K_iss * (Real.sqrt (Fintype.card n) * ‖z (T_r + 1)‖)) *
            Real.exp (-α_iss * (t - (T_r + 1))) := by ring
      _ ≤ M₀ * Real.exp (-α_iss * (t - (T_r + 1))) :=
          mul_le_mul_of_nonneg_right hR_le (Real.exp_nonneg _)
      _ ≤ M₀ * (1 / M₀) := mul_le_mul_of_nonneg_left hexp_lt.le hM₀.le
      _ = 1 := mul_one_div_cancel hM₀.ne'
  have hiss_t := hiss z w_eq d T_r C hs_zero hz_int hz_meas hz_deriv hd_int hC hd_bound t ht1
  dsimp only [B_u]; linarith

/-- Per-trajectory ultimate boundedness corollary on the integral sliding manifold. -/
theorem exists_ultimate_bound_of_isHurwitzStable_integralSliding [DecidableEq n]
    (M : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) (K : Matrix (Fin 1) n ℝ)
    {z : ℝ → n → ℝ} {w_eq : ℝ → Fin 1 → ℝ} {d : ℝ → n → ℝ} {T_r C : ℝ}
    (hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0) (hHurwitz : (A + B * K).IsHurwitzStable)
    (hs_zero : ∀ t ∈ Set.Ici T_r, integralSlidingVar M A B K z t = 0)
    (hz_int : ∀ t ∈ Set.Ioi T_r, IntervalIntegrable z volume 0 t)
    (hz_meas : ∀ t ∈ Set.Ioi T_r, StronglyMeasurableAtFilter z (𝓝 t))
    (hz_deriv : ∀ t ∈ Set.Ioi T_r, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + d t) t)
    (hd_int : ∀ a b, T_r < a → a ≤ b → IntervalIntegrable d volume a b) (hC : 0 ≤ C)
    (hd_bound : ∀ t ∈ Set.Ioi T_r,
      ‖d t - ((M ⬝ᵥ (B *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ d t)) • (B *ᵥ fun _ ↦ 1)‖ ≤ C) :
    ∃ B_u ≥ 0, ∃ T_u ≥ T_r, ∀ t ≥ T_u, ‖z t‖ ≤ B_u := by
  obtain ⟨B_u, hB_u, hUUB⟩ :=
    ultimately_bounded_of_isHurwitzStable_integralSliding M A B K hm₃ hHurwitz hC
  obtain ⟨ΔT, _, hbound⟩ := hUUB ‖z (T_r + 1)‖ (norm_nonneg _)
  exact ⟨B_u, hB_u, T_r + 1 + ΔT, by linarith,
    hbound z w_eq d T_r hs_zero hz_int hz_meas hz_deriv hd_int hd_bound le_rfl⟩

end ReducedOrderAndISS

/-! ### 5. Concrete Fin 2 Positive ISMC and Mismatched-Disturbance Sharpness Witnesses -/

section Witnesses

private noncomputable def witnessZ (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 1 then ![-2 + (4 * t + 2) * Real.exp (-t), (2 - 4 * t) * Real.exp (-t)]
  else ![(-2 + 6 * Real.exp (-1) + (-2 + 4 * Real.exp (-1)) * (t - 1)) * Real.exp (-(t - 1)),
    (-2 * Real.exp (-1) - (-2 + 4 * Real.exp (-1)) * (t - 1)) * Real.exp (-(t - 1))]

private noncomputable def witnessD (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 1 then ![0, (1 / 4 : ℝ) * Real.sqrt (2 * (1 - t)) + (1 / 2 : ℝ) * (1 - t)]
  else ![0, 1]

private lemma witnessZ_continuous : Continuous witnessZ := by
  have hu0 : Continuous fun t : ℝ ↦ -2 + (4 * t + 2) * Real.exp (-t) := by fun_prop
  have hv0 : Continuous fun t : ℝ ↦
      (-2 + 6 * Real.exp (-1) + (-2 + 4 * Real.exp (-1)) * (t - 1)) * Real.exp (-(t - 1)) := by
    fun_prop
  have hu1 : Continuous fun t : ℝ ↦ (2 - 4 * t) * Real.exp (-t) := by fun_prop
  have hv1 : Continuous fun t : ℝ ↦
      (-2 * Real.exp (-1) - (-2 + 4 * Real.exp (-1)) * (t - 1)) * Real.exp (-(t - 1)) := by
    fun_prop
  rw [continuous_pi_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · rw [show (fun t ↦ witnessZ t 0) = fun t : ℝ ↦ if t ≤ 1 then -2 + (4 * t + 2) * Real.exp (-t)
        else (-2 + 6 * Real.exp (-1) + (-2 + 4 * Real.exp (-1)) * (t - 1)) * Real.exp (-(t - 1))
      from funext fun t ↦ by dsimp only [witnessZ]; split_ifs <;> rfl]
    refine continuous_if_le (f := fun x : ℝ ↦ x) (g := fun _ ↦ (1 : ℝ)) continuous_id
      continuous_const hu0.continuousOn hv0.continuousOn fun t ht ↦ ?_
    rw [ht, sub_self, neg_zero, Real.exp_zero]; ring
  · rw [show (fun t ↦ witnessZ t 1) = fun t : ℝ ↦ if t ≤ 1 then (2 - 4 * t) * Real.exp (-t)
        else (-2 * Real.exp (-1) - (-2 + 4 * Real.exp (-1)) * (t - 1)) * Real.exp (-(t - 1))
      from funext fun t ↦ by dsimp only [witnessZ]; split_ifs <;> rfl]
    refine continuous_if_le (f := fun x : ℝ ↦ x) (g := fun _ ↦ (1 : ℝ)) continuous_id
      continuous_const hu1.continuousOn hv1.continuousOn fun t ht ↦ ?_
    rw [ht, sub_self, neg_zero, Real.exp_zero]; ring

private lemma hasDerivAt_fin_two {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun τ ↦ ![f₀ τ, f₁ τ]) ![d₀, d₁] t := by
  have hsmul : (fun τ ↦ ![f₀ τ, f₁ τ]) =
      fun τ ↦ f₀ τ • (![1, 0] : Fin 2 → ℝ) + f₁ τ • (![0, 1] : Fin 2 → ℝ) := by
    ext τ i; fin_cases i <;> simp
  rw [hsmul]
  refine ((h₀.smul_const (![1, 0] : Fin 2 → ℝ)).add
    (h₁.smul_const (![0, 1] : Fin 2 → ℝ))).congr_deriv ?_
  rw [funext_iff, Fin.forall_fin_two]; simp

private lemma witnessZ_deriv_lt {t : ℝ} (ht : t < 1) :
    HasDerivAt witnessZ ![(2 - 4 * t) * Real.exp (-t), (4 * t - 6) * Real.exp (-t)] t := by
  let zL : ℝ → Fin 2 → ℝ := fun τ ↦
    ![-2 + (4 * τ + 2) * Real.exp (-τ), (-4 * τ + 2) * Real.exp (-τ)]
  have hev : witnessZ =ᶠ[𝓝 t] zL := Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun τ hτ ↦ by
    ext i; (fin_cases i <;> simp [witnessZ, zL, (mem_Iio.mp hτ).le]); ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  exact hasDerivAt_fin_two
    ((((hasDerivAt_id t).const_mul 4).add_const 2 |>.mul hexp).const_add (-2 : ℝ) |>.congr_deriv
      (by simp only [id_eq]; ring))
    ((((hasDerivAt_id t).const_mul (-4)).add_const 2 |>.mul hexp).congr_deriv
      (by simp only [id_eq]; ring))

private lemma witnessZ_deriv_gt {t : ℝ} (ht : 1 < t) :
    HasDerivAt witnessZ
      ![(-2 * Real.exp (-1) - (-2 + 4 * Real.exp (-1)) * (t - 1)) * Real.exp (-(t - 1)),
        (2 - 2 * Real.exp (-1) + (-2 + 4 * Real.exp (-1)) * (t - 1)) * Real.exp (-(t - 1))] t := by
  let c₁ : ℝ := -2 + 6 * Real.exp (-1); let c₂ : ℝ := -2 + 4 * Real.exp (-1)
  let zR : ℝ → Fin 2 → ℝ := fun τ ↦ ![(c₂ * (τ - 1) + c₁) * Real.exp (-(τ - 1)),
    ((-c₂) * (τ - 1) + (-2 * Real.exp (-1))) * Real.exp (-(τ - 1))]
  have hev : witnessZ =ᶠ[𝓝 t] zR := Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦ by
    ext i; fin_cases i <;> simp [witnessZ, zR, c₁, c₂, not_le.mpr (mem_Ioi.mp hτ)] <;> ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(τ - 1))) (-Real.exp (-(t - 1))) t := by
    simpa using ((hasDerivAt_id t).sub_const 1).neg.exp
  exact hasDerivAt_fin_two
    (((((hasDerivAt_id t).sub_const 1).const_mul c₂).add_const c₁ |>.mul hexp).congr_deriv
      (by dsimp only [c₁, c₂]; simp only [id_eq]; ring))
    (((((hasDerivAt_id t).sub_const 1).const_mul (-c₂)).add_const
      (-2 * Real.exp (-1)) |>.mul hexp).congr_deriv (by dsimp only [c₂]; simp only [id_eq]; ring))

private lemma exp_one_sub_tendsto_zero (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ (a + b * (t - 1)) * Real.exp (-(t - 1))) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(t - 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsub)
  have h2 : Tendsto (fun t : ℝ ↦ (t - 1) * Real.exp (-(t - 1))) atTop (𝓝 0) :=
    (by simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
      Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0)).comp hsub
  rw [show (fun t : ℝ ↦ (a + b * (t - 1)) * Real.exp (-(t - 1))) =
      fun t : ℝ ↦ a * Real.exp (-(t - 1)) + b * ((t - 1) * Real.exp (-(t - 1))) from
    funext fun t ↦ by ring]
  simpa only [mul_zero, add_zero] using (h1.const_mul a).add (h2.const_mul b)

private lemma witnessZ_tendsto_zero : Tendsto witnessZ atTop (𝓝 0) := by
  rw [tendsto_pi_nhds, Fin.forall_fin_two]
  let c₁ : ℝ := -2 + 6 * Real.exp (-1); let c₂ : ℝ := -2 + 4 * Real.exp (-1)
  refine ⟨(exp_one_sub_tendsto_zero c₁ c₂).congr' (eventually_atTop.mpr ⟨2, fun t ht ↦ by
      simp [witnessZ, show ¬ t ≤ 1 by linarith, c₁, c₂]⟩),
    (exp_one_sub_tendsto_zero (-2 * Real.exp (-1)) (-c₂)).congr' (eventually_atTop.mpr
      ⟨2, fun t ht ↦ by simp [witnessZ, show ¬ t ≤ 1 by linarith, c₂]; ring⟩)⟩

private lemma witness_slidingVar_eq {M : Fin 2 → ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin 2) ℝ}
    (hM : M = ![1, 1]) (hA : A = Matrix.of ![![0, 1], ![0, 0]])
    (hB : B = Matrix.of ![![0], ![1]]) (hK : K = Matrix.of ![![-1, -2]]) {t : ℝ} (ht : 0 ≤ t) :
    integralSlidingVar M A B K witnessZ t = if t ≤ 1 then 2 * (1 - t) else 0 := by
  subst hM hA hB hK; rw [integralSlidingVar_apply]
  have hABK : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] +
      Matrix.of ![![(0 : ℝ)], ![1]] * Matrix.of ![![(-1 : ℝ), -2]]) =
      Matrix.of ![![0, 1], ![-1, -2]] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hABK]
  let f : ℝ → ℝ := fun τ ↦
    if τ ≤ 1 then 2 - 4 * Real.exp (-τ) else (2 - 4 * Real.exp (-1)) * Real.exp (-(τ - 1))
  have hint_eq : ∀ τ : ℝ,
      ![(1 : ℝ), 1] ⬝ᵥ (Matrix.of ![![0, 1], ![-1, -2]] *ᵥ witnessZ τ) = f τ := fun τ ↦ by
    by_cases hτ : τ ≤ 1 <;>
    · simp only [f, hτ, ↓reduceIte, witnessZ, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  simp_rw [hint_eq]
  have hseg1 : ∀ r ∈ Icc (0 : ℝ) 1,
      (∫ τ in (0 : ℝ)..r, f τ) = 2 * r - 4 * (1 - Real.exp (-r)) := by
    intro r hr
    have hcon : EqOn f (fun τ ↦ 2 - 4 * Real.exp (-τ)) (uIcc 0 r) := fun τ hτ ↦ by
      rw [uIcc_of_le hr.1] at hτ; simp [f, hτ.2.trans hr.2]
    rw [intervalIntegral.integral_congr hcon]
    have hd : ∀ τ ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun u : ℝ ↦ 2 * u - 4 * (1 - Real.exp (-u))) (2 - 4 * Real.exp (-τ)) τ :=
      fun τ _ ↦ (((hasDerivAt_id τ).const_mul 2).sub
        (((hasDerivAt_const τ (1 : ℝ)).sub (by simpa using (hasDerivAt_neg τ).exp)).const_mul
          4)).congr_deriv (by ring)
    have hcont1 : Continuous fun τ : ℝ ↦ 2 - 4 * Real.exp (-τ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont1.intervalIntegrable 0 r)]; simp
  split_ifs with ht1
  · rw [hseg1 t ⟨ht, ht1⟩]
    simp only [ht1, ↓reduceIte, dotProduct, Fin.sum_univ_two, witnessZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · have h1lt : 1 < t := not_le.mp ht1
    have hL : Continuous fun τ : ℝ ↦ 2 - 4 * Real.exp (-τ) := by fun_prop
    have hR : Continuous fun τ : ℝ ↦ (2 - 4 * Real.exp (-1)) * Real.exp (-(τ - 1)) := by fun_prop
    have hcont_f : Continuous f := by
      refine continuous_if_le (f := fun x : ℝ ↦ x) (g := fun _ ↦ (1 : ℝ))
        continuous_id continuous_const hL.continuousOn hR.continuousOn fun τ hτ ↦ ?_
      rw [hτ, sub_self, neg_zero, Real.exp_zero]; ring
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
      (b := 1) (c := t) (hcont_f.intervalIntegrable 0 1) (hcont_f.intervalIntegrable 1 t)).symm
    have hseg2 : (∫ τ in (1 : ℝ)..t, f τ) =
        (2 - 4 * Real.exp (-1)) * (1 - Real.exp (-(t - 1))) := by
      rw [intervalIntegral.integral_of_le h1lt.le,
        MeasureTheory.setIntegral_congr_fun (g := fun τ : ℝ ↦ (2 - 4 * Real.exp (-1)) *
          Real.exp (-(τ - 1))) measurableSet_Ioc (fun τ hτ ↦ by simp [f, not_le.mpr hτ.1]),
        ← intervalIntegral.integral_of_le h1lt.le]
      have hd : ∀ τ ∈ uIcc (1 : ℝ) t,
          HasDerivAt (fun u : ℝ ↦ (2 - 4 * Real.exp (-1)) * (1 - Real.exp (-(u - 1))))
            ((2 - 4 * Real.exp (-1)) * Real.exp (-(τ - 1))) τ := fun τ _ ↦
        (((hasDerivAt_const τ (1 : ℝ)).sub
          (by simpa using ((hasDerivAt_id τ).sub_const 1).neg.exp)).const_mul
          (2 - 4 * Real.exp (-1))).congr_deriv (by rw [neg_sub]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hR.intervalIntegrable 1 t)]; simp
    rw [hsplit, hseg1 1 ⟨zero_le_one, le_rfl⟩, hseg2]
    simp only [ht1, ↓reduceIte, dotProduct, Fin.sum_univ_two, witnessZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- **Concrete `Fin 2` positive ISMC witness and mismatched-disturbance sharpness witness.** -/
theorem exists_fin_two_ismc_witness_and_mismatched_sharpness :
    let M : Fin 2 → ℝ := ![1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, -2]]
    let D : Fin 2 → ℝ := ![0, 1]
    (M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0 ∧ (A + B * K).IsHurwitzStable) ∧
    (∃ (z d : ℝ → Fin 2 → ℝ) (w_eq : ℝ → Fin 1 → ℝ),
      ContinuousOn z (Set.Ici 0) ∧ integralSlidingVar M A B K z 0 ≠ 0 ∧
      (∀ t ≥ 0, ∀ i, |d t i| ≤ D i) ∧ ∑ i, |M i| * D i + 1 ≤ 2 ∧
      (∀ t ∈ Set.Ioo 0 1, HasDerivAt z (A *ᵥ z t +
        B *ᵥ piSMCInnerControl M B K (1 / 4) (1 / 4) 2 (1 / 2) (z t)
          (integralSlidingVar M A B K z t) + d t) t) ∧
      (∀ t ≥ 1, integralSlidingVar M A B K z t = 0) ∧
      (∀ t ∈ Set.Ioi 1, HasDerivAt z (A *ᵥ z t + B *ᵥ w_eq t + d t) t) ∧
      ¬ Tendsto d atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0)) ∧
    (∃ (z_mis d_mis : ℝ → Fin 2 → ℝ) (w_mis : ℝ → Fin 1 → ℝ),
      ContinuousOn z_mis (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici 0, integralSlidingVar M A B K z_mis t = 0) ∧
      (∀ t ∈ Set.Ioi 0, HasDerivAt z_mis (A *ᵥ z_mis t + B *ᵥ w_mis t + d_mis t) t) ∧
      (∀ t ≥ 0, ‖obliqueDisturbanceProj M B (d_mis t)‖ ≤ 1) ∧
      ¬ Tendsto z_mis atTop (𝓝 0)) := by
  intro M A B K D
  have hm₃ : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) = 1 := by
    simp [M, B, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hm₃_ne : M ⬝ᵥ (B *ᵥ fun _ ↦ 1) ≠ 0 := by rw [hm₃]; exact one_ne_zero
  have hHurwitz : (A + B * K).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]; intro z hz
    have hcp : (A + B * K).charpoly = (Polynomial.X + 1) ^ 2 := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp only [A, B, K, Matrix.charmatrix_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; simp [Matrix.diagonal, map_ofNat]; ring
    rw [hcp, map_pow, map_add, Polynomial.aeval_X, map_one, sq_eq_zero_iff] at hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith
  refine ⟨⟨hm₃_ne, hHurwitz⟩, ?_, ?_⟩
  · let w_eq : ℝ → Fin 1 → ℝ := fun t ↦ K *ᵥ witnessZ t - (fun _ ↦ 1)
    refine ⟨witnessZ, witnessD, w_eq, witnessZ_continuous.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, witnessZ_tendsto_zero⟩
    · rw [witness_slidingVar_eq rfl rfl rfl rfl le_rfl]; norm_num
    · intro t _; rw [Fin.forall_fin_two]
      by_cases ht1 : t ≤ 1
      · have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hsqrt_le : Real.sqrt (2 * (1 - t)) ≤ 2 := by
          rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
        have hd_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (2 * (1 - t)) + (1 / 2 : ℝ) * (1 - t) := by
          positivity
        simp only [witnessD, ht1, ↓reduceIte, D, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_zero, abs_of_nonneg hd_nn]
        exact ⟨by norm_num, by linarith⟩
      · simp [witnessD, D, ht1]
    · norm_num [M, D, Fin.sum_univ_two]
    · intro t ht
      have hs_val : integralSlidingVar M A B K witnessZ t = 2 * (1 - t) := by
        rw [witness_slidingVar_eq rfl rfl rfl rfl ht.1.le]; split_ifs <;> linarith [ht.2]
      refine (witnessZ_deriv_lt ht.2).congr_deriv ?_; rw [hs_val]
      have hpos : 0 < 2 * (1 - t) := by linarith [ht.2]
      have hrpow : |2 * (1 - t)| ^ (1 / 2 : ℝ) = Real.sqrt (2 * (1 - t)) := by
        rw [abs_of_pos hpos, ← Real.sqrt_eq_rpow]
      rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;>
      · simp only [M, A, B, K, witnessZ, witnessD, ht.2.le, ↓reduceIte, Pi.add_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          piSMCInnerControl_apply, hrpow, Real.sign_of_pos hpos]; ring
    · intro t ht
      rw [witness_slidingVar_eq rfl rfl rfl rfl (by linarith)]
      split_ifs with ht1 <;> [linarith; rfl]
    · intro t ht
      have hnot : ¬ t ≤ 1 := not_le.mpr (mem_Ioi.mp ht)
      refine (witnessZ_deriv_gt (mem_Ioi.mp ht)).congr_deriv ?_
      rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;>
      · simp only [A, B, K, w_eq, witnessZ, witnessD, hnot, ↓reduceIte, Pi.add_apply,
          Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
    · intro hd_lim
      have h1 : Tendsto (fun t ↦ witnessD t 1) atTop (𝓝 0) :=
        (continuous_apply 1).continuousAt.tendsto.comp hd_lim
      have hev : (fun t ↦ witnessD t 1) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
        eventually_atTop.mpr ⟨2, fun t ht ↦ by simp [witnessD, show ¬ t ≤ 1 by linarith]⟩
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (h1.congr' hev))
  · let z_mis : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, -1]
    let d_mis : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let w_mis : ℝ → Fin 1 → ℝ := fun _ ↦ ![0]
    refine ⟨z_mis, d_mis, w_mis, continuousOn_const, ?_, ?_, ?_, ?_⟩
    · intro t _
      have hint0 : (fun τ : ℝ ↦ M ⬝ᵥ ((A + B * K) *ᵥ z_mis τ)) = fun _ ↦ (0 : ℝ) := by
        ext τ; simp only [M, A, B, K, z_mis, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Fin.sum_univ_one, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      rw [integralSlidingVar_apply, hint0, intervalIntegral.integral_zero, sub_zero]
      simp only [M, z_mis, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    · intro t _
      refine (hasDerivAt_const t (![1, -1] : Fin 2 → ℝ)).congr_deriv ?_
      rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;>
      · simp only [A, B, w_mis, d_mis, z_mis, Pi.zero_apply, Pi.add_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    · intro t _
      have hproj : obliqueDisturbanceProj M B (d_mis t) = ![1, -1] := by
        rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;>
        · simp only [obliqueDisturbanceProj_apply, M, B, d_mis, dotProduct, Matrix.mulVec,
            Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      rw [hproj, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> norm_num
    · intro hz_lim
      have h0 : Tendsto (fun t ↦ z_mis t 0) atTop (𝓝 0) :=
        (continuous_apply 0).continuousAt.tendsto.comp hz_lim
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

end Witnesses

end SlidingMode
