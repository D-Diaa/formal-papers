module

public import PaperLib.Analysis.FractionalSobolev.OneDimRegularity
public import PaperLib.Analysis.PDE.CamassaHolm.HelmholtzKernel

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Strong Sobolev Solution Carrier, Symmetries, and Sharp Profiles for Generalized Camassa–Holm

Strong Sobolev solution carrier `IsSolution n s T u` on `[0, T)` in `H^s(ℝ)` (`s > 3 / 2`, `n ≥ 1`)
for `∂_t u + u^n ∂_x u + ∂_x Λ⁻² f_n[u] = 0`, regularity, compact-interval bounds, joint uniform
continuity, symmetries, `C¹` gluing, peakon `s = 3 / 2` sharpness, and exponential-tail data.

## Main declarations
* `CamassaHolm.nonlinearSource`, `CamassaHolm.nonlocalForcing`: source and forcing `∂_x Λ⁻² f_n[u]`.
* `CamassaHolm.IsSolution`, `CamassaHolm.IsSolution.sobolevCurve`,
  `CamassaHolm.IsSolution.sobolevDerivCurve`: strong `H^s`/`H^{s-1}` solution carrier and calculus.
* `CamassaHolm.isSolution_zero`, `CamassaHolm.IsSolution.restrict`,
  `CamassaHolm.IsSolution.timeShift`, `CamassaHolm.IsSolution.reflectNeg`,
  `CamassaHolm.IsSolution.glueReverseNeg`: symmetries and `C¹` focusing-time gluing.
* `CamassaHolm.mem_realSobolevFunctions_exp_neg_abs_iff`, `CamassaHolm.smoothExpTailProfile`,
  `CamassaHolm.smoothExpTailSobolev`: exact `s < 3 / 2` peakon threshold and exponential-tail datum.
-/

public section
noncomputable section

open Filter FractionalSobolev MeasureTheory Metric Set TauCeti
  TemperedDistribution
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff ENNReal FourierTransform Real SchwartzMap Topology ZeroAtInfty

namespace CamassaHolm

/-! ### 1. Nonlinear Source and Nonlocal Forcing -/

/-- Nonlinear Camassa–Holm source
`(n / 2) * u x ^ (n - 1) * ux x ^ 2 + (n * (n + 3) / (2 * (n + 1))) * u x ^ (n + 1)`. -/
def nonlinearSource (n : ℕ) (u ux : ℝ → ℝ) (x : ℝ) : ℝ :=
  (n : ℝ) / 2 * u x ^ (n - 1) * ux x ^ 2 +
    (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * u x ^ (n + 1)

/-- Definitional expansion of `nonlinearSource`. -/
theorem nonlinearSource_def (n : ℕ) (u ux : ℝ → ℝ) (x : ℝ) :
    nonlinearSource n u ux x = (n : ℝ) / 2 * u x ^ (n - 1) * ux x ^ 2 +
      (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * u x ^ (n + 1) := by rfl

@[simp] theorem nonlinearSource_zero (n : ℕ) (x : ℝ) :
    nonlinearSource n (fun _ ↦ 0) (fun _ ↦ 0) x = 0 := by simp [nonlinearSource_def]

private lemma even_pred_succ_of_odd {n : ℕ} (h : Odd n) : Even (n - 1) ∧ Even (n + 1) := by
  obtain ⟨k, rfl⟩ := h; exact ⟨by simp, ⟨k + 1, by ring⟩⟩

private lemma nonlinearSource_neg_of_odd {n : ℕ} (hn : Odd n) (u ux : ℝ → ℝ) (x : ℝ) :
    nonlinearSource n (fun y ↦ -u y) (fun y ↦ -ux y) x = nonlinearSource n u ux x := by
  obtain ⟨he1, he2⟩ := even_pred_succ_of_odd hn
  rw [nonlinearSource_def, nonlinearSource_def, he1.neg_pow, he2.neg_pow, neg_sq]

private lemma nonlinearSource_comp_neg_of_odd {n : ℕ} (hn : Odd n) (u ux : ℝ → ℝ) (x : ℝ) :
    nonlinearSource n (fun y ↦ -u (-y)) (fun y ↦ ux (-y)) x = nonlinearSource n u ux (-x) := by
  obtain ⟨he1, he2⟩ := even_pred_succ_of_odd hn
  rw [nonlinearSource_def, nonlinearSource_def, he1.neg_pow, he2.neg_pow]

/-- For odd `n`, `nonlinearSource n u ux x ≥ 0` pointwise everywhere. -/
theorem nonlinearSource_nonneg_of_odd {n : ℕ} (hodd : Odd n) (u ux : ℝ → ℝ) (x : ℝ) :
    0 ≤ nonlinearSource n u ux x := by
  obtain ⟨he1, he2⟩ := even_pred_succ_of_odd hodd; rw [nonlinearSource_def]
  exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (he1.pow_nonneg _)) (sq_nonneg _))
    (mul_nonneg (by positivity) (he2.pow_nonneg _))

/-- Pointwise vanishing of `nonlinearSource` at odd `n` forces `u x = 0`. -/
theorem eq_zero_of_nonlinearSource_eq_zero_of_odd {n : ℕ} (hodd : Odd n) {u ux : ℝ → ℝ} {x : ℝ}
    (h0 : nonlinearSource n u ux x = 0) : u x = 0 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by obtain ⟨k, rfl⟩ := hodd; omega)
  obtain ⟨he1, he2⟩ := even_pred_succ_of_odd hodd; rw [nonlinearSource_def] at h0
  have ht1 : 0 ≤ (n : ℝ) / 2 * u x ^ (n - 1) * ux x ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (he1.pow_nonneg _)) (sq_nonneg _)
  have ht2 : 0 ≤ (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * u x ^ (n + 1) :=
    mul_nonneg (by positivity) (he2.pow_nonneg _)
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (by linarith :
    (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * u x ^ (n + 1) = 0)).resolve_left
    (by positivity : (0 : ℝ) < _).ne')

/-- At `n = 1`, `nonlinearSource 1 u ux x = 0` holds iff `u x = 0 ∧ ux x = 0`. -/
theorem nonlinearSource_one_eq_zero_iff (u ux : ℝ → ℝ) (x : ℝ) :
    nonlinearSource 1 u ux x = 0 ↔ u x = 0 ∧ ux x = 0 := by
  rw [nonlinearSource_def]; norm_num
  exact ⟨fun h ↦ ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u x), sq_nonneg (ux x)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u x), sq_nonneg (ux x)])⟩,
    fun ⟨hu, hux⟩ ↦ by simp [hu, hux]⟩

/-- For odd `n`, `nonlinearSource n u (deriv u)` vanishes on `ℝ` iff `u` vanishes on `ℝ`. -/
theorem forall_nonlinearSource_deriv_eq_zero_iff_of_odd {n : ℕ} (hodd : Odd n) (u : ℝ → ℝ) :
    (∀ x : ℝ, nonlinearSource n u (deriv u) x = 0) ↔ ∀ x : ℝ, u x = 0 :=
  ⟨fun h x ↦ eq_zero_of_nonlinearSource_eq_zero_of_odd hodd (h x),
    fun h x ↦ by rw [funext h, deriv_const']; exact nonlinearSource_zero n x⟩

/-- For odd `n`, `nonlinearSource n u (deriv u)` vanishes on `(a, b)` iff `u` does. -/
theorem eqOn_nonlinearSource_deriv_zero_Ioo_iff_of_odd {n : ℕ} (hodd : Odd n) (u : ℝ → ℝ)
    (a b : ℝ) :
    (∀ x ∈ Ioo a b, nonlinearSource n u (deriv u) x = 0) ↔ ∀ x ∈ Ioo a b, u x = 0 := by
  refine ⟨fun h x hx ↦ eq_zero_of_nonlinearSource_eq_zero_of_odd hodd (h x hx), fun h x hx ↦ ?_⟩
  have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) h
  rw [nonlinearSource_def, h x hx, hev.deriv_eq, deriv_const']; simp

/-- Nonlocal Camassa–Holm forcing `∂ₓ Λ⁻² (nonlinearSource n u ux)`. -/
def nonlocalForcing (n : ℕ) (u ux : ℝ → ℝ) (x : ℝ) : ℝ :=
  helmholtzDerivInv (nonlinearSource n u ux) x

/-- Definitional expansion of `nonlocalForcing`. -/
theorem nonlocalForcing_def (n : ℕ) (u ux : ℝ → ℝ) (x : ℝ) :
    nonlocalForcing n u ux x = helmholtzDerivInv (nonlinearSource n u ux) x := by rfl

@[simp] theorem nonlocalForcing_zero (n : ℕ) (x : ℝ) :
    nonlocalForcing n (fun _ ↦ 0) (fun _ ↦ 0) x = 0 := by
  rw [nonlocalForcing_def, funext (nonlinearSource_zero n), helmholtzDerivInv_zero]

private lemma nonlocalForcing_neg_of_odd {n : ℕ} (hn : Odd n) (u ux : ℝ → ℝ) (x : ℝ) :
    nonlocalForcing n (fun y ↦ -u y) (fun y ↦ -ux y) x = nonlocalForcing n u ux x := by
  rw [nonlocalForcing_def, nonlocalForcing_def, funext (nonlinearSource_neg_of_odd hn u ux)]

private lemma nonlocalForcing_comp_neg_of_odd {n : ℕ} (hn : Odd n) (u ux : ℝ → ℝ) (x : ℝ) :
    nonlocalForcing n (fun y ↦ -u (-y)) (fun y ↦ ux (-y)) x = -nonlocalForcing n u ux (-x) := by
  rw [nonlocalForcing_def, nonlocalForcing_def, funext (nonlinearSource_comp_neg_of_odd hn u ux),
    helmholtzDerivInv_comp_neg]

/-! ### 2. Strong Sobolev Solution Carrier and Regularity API -/

/-- Strong Sobolev solution of the generalized Camassa–Holm equation on `[0, T)` in `H^s(ℝ)`
(`n ≥ 1`, `s > 3 / 2`, `T > 0`) solving `∂_t^+ u + u^n ∂_x u + ∂_x Λ⁻² f_n[u] = 0`. -/
def IsSolution (n : ℕ) (s T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  1 ≤ n ∧ 0 < T ∧ ∃ (hs : 3 / 2 < s) (U : ℝ → RealFracSobolev ℝ s)
    (U' : ℝ → RealFracSobolev ℝ (s - 1)), ContinuousOn U (Ico 0 T) ∧ ContinuousOn U' (Ico 0 T) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ))
      (U' t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, ∀ x : ℝ,
      u t x = toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) (U t) x) ∧
    (∀ t ∈ Ico 0 T, ∀ x : ℝ, toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) (U' t) x =
      -(u t x ^ n * deriv (u t) x + nonlocalForcing n (u t) (deriv (u t)) x))

/-- Explicit iff characterization of `IsSolution`. -/
theorem isSolution_iff {n : ℕ} {s T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsSolution n s T u ↔ 1 ≤ n ∧ 0 < T ∧ ∃ (hs : 3 / 2 < s) (U : ℝ → RealFracSobolev ℝ s)
      (U' : ℝ → RealFracSobolev ℝ (s - 1)), ContinuousOn U (Ico 0 T) ∧ ContinuousOn U' (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ))
        (U' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ,
        u t x = toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) (U t) x) ∧
      (∀ t ∈ Ico 0 T, ∀ x : ℝ, toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) (U' t) x =
        -(u t x ^ n * deriv (u t) x + nonlocalForcing n (u t) (deriv (u t)) x)) := Iff.rfl

namespace IsSolution
variable {n : ℕ} {s T : ℝ} {u : ℝ → ℝ → ℝ}

/-- Order bound `1 ≤ n` extracted from `IsSolution n s T u`. -/
theorem one_le (h : IsSolution n s T u) : 1 ≤ n := h.1

/-- Positivity of the existence horizon `0 < T` extracted from `IsSolution n s T u`. -/
theorem pos_horizon (h : IsSolution n s T u) : 0 < T := h.2.1

/-- Sobolev regularity bound `3 / 2 < s` extracted from `IsSolution n s T u`. -/
theorem three_halves_lt (h : IsSolution n s T u) : 3 / 2 < s := h.2.2.choose

/-- Canonical `H^s(ℝ)`-valued trajectory underlying `IsSolution n s T u`. -/
def sobolevCurve (h : IsSolution n s T u) : ℝ → RealFracSobolev ℝ s := h.2.2.choose_spec.choose

/-- Canonical `H^{s-1}(ℝ)`-valued time-derivative trajectory underlying `IsSolution n s T u`. -/
def sobolevDerivCurve (h : IsSolution n s T u) : ℝ → RealFracSobolev ℝ (s - 1) :=
  h.2.2.choose_spec.choose_spec.choose

/-- Continuity of `h.sobolevCurve` on `[0, T)`. -/
theorem continuousOn_sobolevCurve (h : IsSolution n s T u) :
    ContinuousOn h.sobolevCurve (Ico 0 T) := h.2.2.choose_spec.choose_spec.choose_spec.1

/-- Continuity of `h.sobolevDerivCurve` on `[0, T)`. -/
theorem continuousOn_sobolevDerivCurve (h : IsSolution n s T u) :
    ContinuousOn h.sobolevDerivCurve (Ico 0 T) := h.2.2.choose_spec.choose_spec.choose_spec.2.1

/-- Within-`[0, T)` differentiability of `inclusion _ ∘ h.sobolevCurve`. -/
theorem hasDerivWithinAt_sobolevCurve (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (h.sobolevCurve τ))
      (h.sobolevDerivCurve t) (Ico 0 T) t := h.2.2.choose_spec.choose_spec.choose_spec.2.2.1 t ht

/-- Pointwise identification of `u t x` with `toZeroAtInfty _ (h.sobolevCurve t) x`. -/
theorem slice_eq_toZeroAtInfty (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    u t x = toZeroAtInfty (finrank_real_lt_two_mul (by linarith [h.three_halves_lt]))
      (h.sobolevCurve t) x := h.2.2.choose_spec.choose_spec.choose_spec.2.2.2.1 t ht x

/-- Pointwise PDE representation of `toZeroAtInfty _ (h.sobolevDerivCurve t) x`. -/
theorem toZeroAtInfty_sobolevDerivCurve_eq (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T)
    (x : ℝ) : toZeroAtInfty (finrank_real_lt_two_mul (by linarith [h.three_halves_lt]))
      (h.sobolevDerivCurve t) x =
      -(u t x ^ n * deriv (u t) x + nonlocalForcing n (u t) (deriv (u t)) x) :=
  h.2.2.choose_spec.choose_spec.choose_spec.2.2.2.2 t ht x

/-- Uniqueness of the Sobolev slice `h.sobolevCurve t` from pointwise agreement. -/
theorem sobolevCurve_eq_of_eq (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T)
    {v : RealFracSobolev ℝ s} (hv : ∀ x : ℝ, u t x =
      toZeroAtInfty (finrank_real_lt_two_mul (by linarith [h.three_halves_lt])) v x) :
    h.sobolevCurve t = v :=
  toZeroAtInfty_injective (finrank_real_lt_two_mul (by linarith [h.three_halves_lt])) <|
    ZeroAtInftyContinuousMap.ext fun x ↦ (h.slice_eq_toZeroAtInfty ht x).symm.trans (hv x)

/-- For `t ∈ [0, T)`, `u t ∈ TemperedDistribution.realSobolevFunctions ℝ s 2`. -/
theorem mem_realSobolevFunctions_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    u t ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 := by
  rw [funext (h.slice_eq_toZeroAtInfty ht)]
  exact mem_realSobolevFunctions_of_ae_eq_coe (coe_ae_eq_toZeroAtInfty _ (h.sobolevCurve t))

/-- Every spatial slice `u t` (`t ∈ [0, T)`) is `C¹` on `ℝ`. -/
theorem contDiff_one_space (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ 1 (u t) := by
  rw [funext (h.slice_eq_toZeroAtInfty ht)]
  exact contDiff_one_toZeroAtInfty h.three_halves_lt (h.sobolevCurve t)

/-- `deriv (u t) ∈ TemperedDistribution.realSobolevFunctions ℝ (s - 1) 2` for `t ∈ [0, T)`. -/
theorem deriv_mem_realSobolevFunctions_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    deriv (u t) ∈ TemperedDistribution.realSobolevFunctions ℝ (s - 1) 2 :=
  deriv_mem_realSobolevFunctions (by linarith [h.three_halves_lt])
    (h.contDiff_one_space ht) (h.mem_realSobolevFunctions_slice ht)

/-- Square integrability `MemLp (u t) 2 volume` for `t ∈ [0, T)`. -/
theorem memLp_two_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    MemLp (u t) 2 volume :=
  TemperedDistribution.memLp_of_mem_realSobolevFunctions (h.mem_realSobolevFunctions_slice ht)

/-- Square integrability `MemLp (deriv (u t)) 2 volume` for `t ∈ [0, T)`. -/
theorem memLp_two_deriv_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    MemLp (deriv (u t)) 2 volume := memLp_deriv_of_mem_realSobolevFunctions h.three_halves_lt
  (h.mem_realSobolevFunctions_slice ht) (h.contDiff_one_space ht).continuous

/-- Vanishing at `+∞` of `u t` for `t ∈ [0, T)`. -/
theorem tendsto_slice_atTop (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (u t) atTop (𝓝 0) := tendsto_atTop_of_mem_realSobolevFunctions
  (by linarith [h.three_halves_lt]) (h.mem_realSobolevFunctions_slice ht)
  (h.contDiff_one_space ht).continuous

/-- Vanishing at `-∞` of `u t` for `t ∈ [0, T)`. -/
theorem tendsto_slice_atBot (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (u t) atBot (𝓝 0) := tendsto_atBot_of_mem_realSobolevFunctions
  (by linarith [h.three_halves_lt]) (h.mem_realSobolevFunctions_slice ht)
  (h.contDiff_one_space ht).continuous

/-- Vanishing at `+∞` of `deriv (u t)` for `t ∈ [0, T)`. -/
theorem tendsto_deriv_slice_atTop (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (deriv (u t)) atTop (𝓝 0) := tendsto_deriv_atTop_of_mem_realSobolevFunctions
  h.three_halves_lt (h.mem_realSobolevFunctions_slice ht) (h.contDiff_one_space ht).continuous

/-- Vanishing at `-∞` of `deriv (u t)` for `t ∈ [0, T)`. -/
theorem tendsto_deriv_slice_atBot (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (deriv (u t)) atBot (𝓝 0) := tendsto_deriv_atBot_of_mem_realSobolevFunctions
  h.three_halves_lt (h.mem_realSobolevFunctions_slice ht) (h.contDiff_one_space ht).continuous

/-- Identification of `deriv (u t) x` with `toZeroAtInfty _ (derivCLM _ (h.sobolevCurve t)) x`. -/
theorem deriv_slice_eq_toZeroAtInfty (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    deriv (u t) x = toZeroAtInfty (finrank_real_lt_two_mul (by linarith [h.three_halves_lt]))
      (derivCLM (by linarith [h.three_halves_lt]) (h.sobolevCurve t)) x := by
  rw [funext (h.slice_eq_toZeroAtInfty ht), toZeroAtInfty_derivCLM_apply h.three_halves_lt]

/-- Pointwise within-`[0, T)` time derivative of `u · x` satisfying the PDE. -/
theorem hasDerivWithinAt_time (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ u τ x)
      (-(u t x ^ n * deriv (u t) x + nonlocalForcing n (u t) (deriv (u t)) x)) (Ico 0 T) t := by
  have hd := hasDerivWithinAt_toZeroAtInfty_eval h.three_halves_lt
    (h.hasDerivWithinAt_sobolevCurve ht) x
  rw [h.toZeroAtInfty_sobolevDerivCurve_eq ht x] at hd
  exact hd.congr (fun τ hτ ↦ h.slice_eq_toZeroAtInfty hτ x) (h.slice_eq_toZeroAtInfty ht x)

/-- Pointwise interior time derivative of `u · x` on `(0, T)` satisfying the PDE. -/
theorem hasDerivAt_time (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun τ ↦ u τ x)
      (-(u t x ^ n * deriv (u t) x + nonlocalForcing n (u t) (deriv (u t)) x)) t :=
  (h.hasDerivWithinAt_time (Ioo_subset_Ico_self ht) x).hasDerivAt (Ico_mem_nhds ht.1 ht.2)

/-- Interior time derivative formula on `(0, T)`. -/
theorem deriv_time_eq (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    deriv (fun τ ↦ u τ x) t =
      -(u t x ^ n * deriv (u t) x + nonlocalForcing n (u t) (deriv (u t)) x) :=
  (h.hasDerivAt_time ht x).deriv

/-- Spatial continuity of `nonlinearSource n (u t) (deriv (u t))` for `t ∈ [0, T)`. -/
theorem continuous_nonlinearSource_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Continuous (nonlinearSource n (u t) (deriv (u t))) := by
  rw [funext (nonlinearSource_def n (u t) (deriv (u t)))]
  have := (h.contDiff_one_space ht).continuous
  have := (h.contDiff_one_space ht).continuous_deriv le_rfl; fun_prop

/-- Spatial `L¹(ℝ)` integrability of `nonlinearSource n (u t) (deriv (u t))` for `t ∈ [0, T)`. -/
theorem integrable_nonlinearSource_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Integrable (nonlinearSource n (u t) (deriv (u t))) volume := by
  have hn := h.one_le
  have hs' := finrank_real_lt_two_mul (s := s) (by linarith [h.three_halves_lt])
  set C := ‖toZeroAtInfty hs'‖ * ‖h.sobolevCurve t‖
  have hbpow : ∀ x : ℝ, ‖u t x ^ (n - 1)‖ ≤ C ^ (n - 1) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_pow, h.slice_eq_toZeroAtInfty ht x]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_toZeroAtInfty_apply_le_opNorm_mul_norm hs' (h.sobolevCurve t) x) _
  have hu_c : Continuous (fun x ↦ u t x ^ (n - 1)) := (h.contDiff_one_space ht).continuous.pow _
  have ht1 := ((h.memLp_two_deriv_slice ht).integrable_sq.bdd_mul hu_c.aestronglyMeasurable
    (.of_forall hbpow)).const_mul ((n : ℝ) / 2)
  have ht2 := ((h.memLp_two_slice ht).integrable_sq.bdd_mul hu_c.aestronglyMeasurable
    (.of_forall hbpow)).const_mul ((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)))
  refine (ht1.add ht2).congr (.of_forall fun x ↦ ?_)
  change (n : ℝ) / 2 * (u t x ^ (n - 1) * deriv (u t) x ^ 2) +
    (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * (u t x ^ (n - 1) * u t x ^ 2) = _
  rw [← pow_add, show n - 1 + 2 = n + 1 by omega, ← mul_assoc, nonlinearSource_def]

/-- Spatial `C¹` regularity of `nonlocalForcing n (u t) (deriv (u t))` for `t ∈ [0, T)`. -/
theorem contDiff_one_nonlocalForcing_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ 1 (nonlocalForcing n (u t) (deriv (u t))) := by
  rw [funext (nonlocalForcing_def n (u t) (deriv (u t)))]
  exact contDiff_one_helmholtzDerivInv
    (h.continuous_nonlinearSource_slice ht) (h.integrable_nonlinearSource_slice ht)

/-- Spatial `L¹(ℝ)` integrability of `nonlocalForcing n (u t) (deriv (u t))` for `t ∈ [0, T)`. -/
theorem integrable_nonlocalForcing_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Integrable (nonlocalForcing n (u t) (deriv (u t))) volume := by
  rw [funext (nonlocalForcing_def n (u t) (deriv (u t)))]
  exact integrable_helmholtzDerivInv (h.integrable_nonlinearSource_slice ht)

/-- Vanishing spatial integral of `nonlocalForcing n (u t) (deriv (u t))` for `t ∈ [0, T)`. -/
theorem integral_nonlocalForcing_slice_eq_zero (h : IsSolution n s T u) {t : ℝ}
    (ht : t ∈ Ico 0 T) : ∫ x : ℝ, nonlocalForcing n (u t) (deriv (u t)) x = 0 := by
  simp_rw [nonlocalForcing_def]
  exact integral_helmholtzDerivInv_eq_zero (h.integrable_nonlinearSource_slice ht)

/-- Spatial `HasDerivAt` identity `∂_x (∂_x Λ⁻² f_n[u]) = Λ⁻² f_n[u] - f_n[u]`. -/
theorem hasDerivAt_nonlocalForcing_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T)
    (x : ℝ) : HasDerivAt (nonlocalForcing n (u t) (deriv (u t)))
      (helmholtzInv (nonlinearSource n (u t) (deriv (u t))) x -
        nonlinearSource n (u t) (deriv (u t)) x) x := by
  rw [funext (nonlocalForcing_def n (u t) (deriv (u t)))]
  exact hasDerivAt_helmholtzDerivInv
    (h.continuous_nonlinearSource_slice ht) (h.integrable_nonlinearSource_slice ht) x

/-- Explicit spatial derivative of `nonlocalForcing n (u t) (deriv (u t))` for `t ∈ [0, T)`. -/
theorem deriv_nonlocalForcing_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    deriv (nonlocalForcing n (u t) (deriv (u t))) x =
      helmholtzInv (nonlinearSource n (u t) (deriv (u t))) x -
        nonlinearSource n (u t) (deriv (u t)) x := (h.hasDerivAt_nonlocalForcing_slice ht x).deriv

private lemma Icc_sub_Ico {T₀ T : ℝ} (hT₀ : T₀ < T) : Icc 0 T₀ ⊆ Ico 0 T :=
  fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hT₀⟩

/-- Joint spacetime continuity of `(t, x) ↦ u t x` on `[0, T₀] × ℝ` for `T₀ < T`. -/
theorem continuousOn_uncurry_slice {T₀ : ℝ} (h : IsSolution n s T u) (hT₀ : T₀ < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T₀ ×ˢ univ) :=
  (continuousOn_uncurry_toZeroAtInfty
    (finrank_real_lt_two_mul (s := s) (by linarith [h.three_halves_lt]))
    (h.continuousOn_sobolevCurve.mono (Icc_sub_Ico hT₀))).congr fun p hp ↦
      h.slice_eq_toZeroAtInfty (Icc_sub_Ico hT₀ hp.1) p.2

/-- Joint spacetime continuity of `(t, x) ↦ deriv (u t) x` on `[0, T₀] × ℝ` for `T₀ < T`. -/
theorem continuousOn_uncurry_deriv_slice {T₀ : ℝ} (h : IsSolution n s T u) (hT₀ : T₀ < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Icc 0 T₀ ×ˢ univ) :=
  (continuousOn_uncurry_deriv_toZeroAtInfty h.three_halves_lt
    (h.continuousOn_sobolevCurve.mono (Icc_sub_Ico hT₀))).congr fun p hp ↦ by
      dsimp only; rw [funext (h.slice_eq_toZeroAtInfty (Icc_sub_Ico hT₀ hp.1))]

/-- Joint spacetime continuity of the PDE right-hand side on `[0, T₀] × ℝ` for `T₀ < T`. -/
theorem continuousOn_uncurry_timeDeriv {T₀ : ℝ} (h : IsSolution n s T u) (hT₀ : T₀ < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      -(u p.1 p.2 ^ n * deriv (u p.1) p.2 + nonlocalForcing n (u p.1) (deriv (u p.1)) p.2))
      (Icc 0 T₀ ×ˢ univ) :=
  (continuousOn_uncurry_toZeroAtInfty
    (finrank_real_lt_two_mul (s := s - 1) (by linarith [h.three_halves_lt]))
    (h.continuousOn_sobolevDerivCurve.mono (Icc_sub_Ico hT₀))).congr fun p hp ↦
      (h.toZeroAtInfty_sobolevDerivCurve_eq (Icc_sub_Ico hT₀ hp.1) p.2).symm

/-- Uniform spacetime bound on `u` and `∂ₓ u` across `[0, T₀] × ℝ` for `T₀ < T`. -/
theorem exists_sup_bound_on_Icc {T₀ : ℝ} (h : IsSolution n s T u) (hT₀ : T₀ < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |u t x| ≤ M ∧ |deriv (u t) x| ≤ M := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn
    (h.continuousOn_sobolevCurve.mono (Icc_sub_Ico hT₀))).isBounded.exists_norm_le
  set R' := max R 0; have hR' : 0 ≤ R' := le_max_right _ _
  have hs0 := finrank_real_lt_two_mul (s := s) (by linarith [h.three_halves_lt])
  have hs1 := finrank_real_lt_two_mul (s := s - 1) (by linarith [h.three_halves_lt])
  set D := derivCLM (s := s) (by linarith [h.three_halves_lt])
  refine ⟨max (‖toZeroAtInfty hs0‖ * R') (‖toZeroAtInfty hs1‖ * (‖D‖ * R')),
    le_max_of_le_left (by positivity), fun t ht x ↦ ?_⟩
  have hUt : ‖h.sobolevCurve t‖ ≤ R' := (hR _ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hDt : ‖D (h.sobolevCurve t)‖ ≤ ‖D‖ * R' :=
    (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hUt (ContinuousLinearMap.opNorm_nonneg D))
  exact ⟨by rw [h.slice_eq_toZeroAtInfty (Icc_sub_Ico hT₀ ht) x]; exact
      ((abs_toZeroAtInfty_apply_le_opNorm_mul_norm hs0 _ x).trans
        (mul_le_mul_of_nonneg_left hUt (norm_toZeroAtInfty_pos hs0).le)).trans (le_max_left _ _),
    by rw [h.deriv_slice_eq_toZeroAtInfty (Icc_sub_Ico hT₀ ht) x]; exact
      ((abs_toZeroAtInfty_apply_le_opNorm_mul_norm hs1 _ x).trans
        (mul_le_mul_of_nonneg_left hDt (norm_toZeroAtInfty_pos hs1).le)).trans (le_max_right _ _)⟩

/-- Uniform spacetime bounds on `nonlinearSource`, `nonlocalForcing`, and its spatial derivative
across `[0, T₀] × ℝ` for `T₀ < T`. -/
theorem exists_nonlocalForcing_bound_on_Icc {T₀ : ℝ} (h : IsSolution n s T u) (hT₀ : T₀ < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |nonlinearSource n (u t) (deriv (u t)) x| ≤ M ∧
      |nonlocalForcing n (u t) (deriv (u t)) x| ≤ M ∧
      |deriv (nonlocalForcing n (u t) (deriv (u t))) x| ≤ 2 * M := by
  obtain ⟨M₀, hM₀, hbd⟩ := h.exists_sup_bound_on_Icc hT₀
  set Ms := (n : ℝ) / 2 * M₀ ^ (n - 1) * M₀ ^ 2 +
    (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * M₀ ^ (n + 1)
  have hsrc : ∀ t ∈ Icc 0 T₀, ∀ y : ℝ, |nonlinearSource n (u t) (deriv (u t)) y| ≤ Ms := by
    intro t ht y; obtain ⟨hy0, hy1⟩ := hbd t ht y; rw [nonlinearSource_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_pow]; gcongr
    · rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]; gcongr
  refine ⟨Ms, by positivity, fun t ht x ↦ ⟨hsrc t ht x, ?_, ?_⟩⟩
  · rw [nonlocalForcing_def]; exact abs_helmholtzDerivInv_le_of_bdd (hsrc t ht) x
  · rw [h.deriv_nonlocalForcing_slice (Icc_sub_Ico hT₀ ht) x]
    exact (abs_sub _ _).trans (by linarith [abs_helmholtzInv_le_of_bdd (hsrc t ht) x, hsrc t ht x])

/-- Global spatial `L^∞` boundedness of `nonlinearSource n (u t) (deriv (u t))` for `t ∈ [0, T)`. -/
theorem bdd_nonlinearSource_slice (h : IsSolution n s T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |nonlinearSource n (u t) (deriv (u t)) x| ≤ C := by
  obtain ⟨M, hM, hb⟩ := h.exists_nonlocalForcing_bound_on_Icc ht.2
  exact ⟨M, hM, fun x ↦ (hb t ⟨ht.1, le_rfl⟩ x).1⟩

private lemma uniformContinuousOn_uncurry_zeroAtInfty {K : Set ℝ} (hK : IsCompact K)
    {G : ℝ → C₀(ℝ, ℝ)} (hG : ContinuousOn G K) :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (K ×ˢ univ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [UniformContinuousOn]
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  have hpt (f g : C₀(ℝ, ℝ)) (x : ℝ) : dist (f x) (g x) ≤ dist f g := by
    simpa only [ZeroAtInftyContinuousMap.dist_toBCF_eq_dist,
      ZeroAtInftyContinuousMap.toBCF_apply] using
      BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x
  obtain ⟨δ₀, hδ₀, hGuc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG) (ε / 4) (by positivity)
  obtain ⟨s_fin, hs_fin⟩ := hK.elim_finite_subcover (fun t : K ↦ ball t.1 δ₀)
    (fun _ ↦ isOpen_ball) fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self hδ₀⟩
  have hs_ne : s_fin.Nonempty :=
    let ⟨t₀, ht₀⟩ := hKne; let ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs_fin ht₀); ⟨i, hi⟩
  choose d hd_pos hd_spec using fun t : K ↦ Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous (G t.1)) (ε / 4) (by positivity)
  refine ⟨min δ₀ (s_fin.inf' hs_ne d),
    lt_min hδ₀ ((Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ hd_pos i), fun p hp q hq hpq ↦ ?_⟩
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hs_fin hp.1)
  have hdt : dist p.1 q.1 < δ₀ :=
    (le_max_left _ (dist p.2 q.2)).trans_lt (hpq.trans_le (min_le_left _ _))
  have hdx : dist p.2 q.2 < d i := (le_max_right (dist p.1 q.1) _).trans_lt
    (hpq.trans_le ((min_le_right _ _).trans (Finset.inf'_le d hi)))
  have h1 := (hpt (G p.1) (G i.1) p.2).trans_lt (hGuc p.1 hp.1 i.1 i.2 (mem_ball.mp hpi))
  have h3 : dist (G i.1 q.2) (G p.1 q.2) < ε / 4 := by
    rw [dist_comm]; exact (hpt _ _ _).trans_lt (hGuc p.1 hp.1 i.1 i.2 (mem_ball.mp hpi))
  have h4 := (hpt (G p.1) (G q.1) q.2).trans_lt (hGuc p.1 hp.1 q.1 hq.1 hdt)
  linarith [hd_spec i hdx, dist_triangle4 (G p.1 p.2) (G i.1 p.2) (G i.1 q.2) (G q.1 q.2),
    dist_triangle (G i.1 q.2) (G p.1 q.2) (G q.1 q.2)]

/-- Joint spacetime uniform continuity of `(t, x) ↦ u t x` on `[0, T₀] × ℝ` for `T₀ < T`. -/
theorem uniformContinuousOn_uncurry_slice {T₀ : ℝ} (h : IsSolution n s T u) (hT₀ : T₀ < T) :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T₀ ×ˢ univ) := by
  have hs0 := finrank_real_lt_two_mul (s := s) (by linarith [h.three_halves_lt])
  exact (uniformContinuousOn_uncurry_zeroAtInfty isCompact_Icc
    ((toZeroAtInfty hs0).continuous.comp_continuousOn
      (h.continuousOn_sobolevCurve.mono (Icc_sub_Ico hT₀)))).congr
    fun p hp ↦ (h.slice_eq_toZeroAtInfty (Icc_sub_Ico hT₀ hp.1) p.2).symm

/-- Joint spacetime uniform continuity of `(t, x) ↦ deriv (u t) x` on `[0, T₀] × ℝ` for `T₀ < T`. -/
theorem uniformContinuousOn_uncurry_deriv_slice {T₀ : ℝ} (h : IsSolution n s T u) (hT₀ : T₀ < T) :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Icc 0 T₀ ×ˢ univ) := by
  have hs1 := finrank_real_lt_two_mul (s := s - 1) (by linarith [h.three_halves_lt])
  exact (uniformContinuousOn_uncurry_zeroAtInfty isCompact_Icc
    ((toZeroAtInfty hs1).continuous.comp_continuousOn
      ((derivCLM (s := s) (by linarith [h.three_halves_lt])).continuous.comp_continuousOn
        (h.continuousOn_sobolevCurve.mono (Icc_sub_Ico hT₀))))).congr
    fun p hp ↦ (h.deriv_slice_eq_toZeroAtInfty (Icc_sub_Ico hT₀ hp.1) p.2).symm

end IsSolution

/-! ### 3. Symmetries, Gluing, and Zero Solution -/

/-- The identically zero function is a global strong Sobolev solution on `[0, T)`. -/
theorem isSolution_zero {n : ℕ} (hn : 1 ≤ n) {s T : ℝ} (hs : 3 / 2 < s) (hT : 0 < T) :
    IsSolution n s T (fun _ _ ↦ 0) :=
  ⟨hn, hT, hs, fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, continuousOn_const,
    fun t _ ↦ by simpa only [map_zero] using
      hasDerivWithinAt_const t (Ico 0 T) (0 : RealFracSobolev ℝ (s - 1)),
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp [deriv_const']⟩

namespace IsSolution
/-- Time-interval restriction of a strong Sobolev solution from `[0, T)` to `[0, T')`. -/
theorem restrict {n : ℕ} {s T T' : ℝ} {u : ℝ → ℝ → ℝ} (h : IsSolution n s T u)
    (hT' : 0 < T') (hTT : T' ≤ T) : IsSolution n s T' u :=
  let hsub : Ico 0 T' ⊆ Ico 0 T := fun _ ht ↦ ⟨ht.1, ht.2.trans_le hTT⟩
  ⟨h.one_le, hT', h.three_halves_lt, h.sobolevCurve, h.sobolevDerivCurve,
    h.continuousOn_sobolevCurve.mono hsub, h.continuousOn_sobolevDerivCurve.mono hsub,
    fun _ ht ↦ (h.hasDerivWithinAt_sobolevCurve (hsub ht)).mono hsub,
    fun _ ht x ↦ h.slice_eq_toZeroAtInfty (hsub ht) x,
    fun _ ht x ↦ h.toZeroAtInfty_sobolevDerivCurve_eq (hsub ht) x⟩

/-- Time-shift invariance: `(t, x) ↦ u (t + t₀) x` solves the equation on `[0, T')`. -/
theorem timeShift {n : ℕ} {s T t₀ T' : ℝ} {u : ℝ → ℝ → ℝ} (h : IsSolution n s T u)
    (ht₀ : 0 ≤ t₀) (hT' : 0 < T') (hsum : t₀ + T' ≤ T) :
    IsSolution n s T' (fun t x ↦ u (t + t₀) x) := by
  have hm : MapsTo (fun t : ℝ ↦ t + t₀) (Ico 0 T') (Ico 0 T) :=
    fun t ht ↦ ⟨add_nonneg ht.1 ht₀, by linarith [ht.2]⟩
  refine ⟨h.one_le, hT', h.three_halves_lt, fun t ↦ h.sobolevCurve (t + t₀),
    fun t ↦ h.sobolevDerivCurve (t + t₀),
    h.continuousOn_sobolevCurve.comp (continuous_id.add continuous_const).continuousOn hm,
    h.continuousOn_sobolevDerivCurve.comp (continuous_id.add continuous_const).continuousOn hm,
    fun t ht ↦ ?_, fun _ ht x ↦ h.slice_eq_toZeroAtInfty (hm ht) x,
    fun _ ht x ↦ h.toZeroAtInfty_sobolevDerivCurve_eq (hm ht) x⟩
  have hshift : HasDerivWithinAt (fun τ : ℝ ↦ τ + t₀) 1 (Ico 0 T') t :=
    ((hasDerivAt_id' t).add_const t₀).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using
    HasDerivWithinAt.scomp t (h.hasDerivWithinAt_sobolevCurve (hm ht)) hshift hm

/-- Odd-`n` spatial reflection-negation symmetry: `(t, x) ↦ -u t (-x)` is a strong solution. -/
theorem reflectNeg {n : ℕ} (hodd : Odd n) {s T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsSolution n s T u) : IsSolution n s T (fun t x ↦ -u t (-x)) := by
  let R₀ : RealFracSobolev ℝ s →L[ℝ] RealFracSobolev ℝ s := -(reflectCLM s).toContinuousLinearMap
  let R₁ : RealFracSobolev ℝ (s - 1) →L[ℝ] RealFracSobolev ℝ (s - 1) :=
    -(reflectCLM (s - 1)).toContinuousLinearMap
  refine ⟨h.one_le, h.pos_horizon, h.three_halves_lt, fun t ↦ R₀ (h.sobolevCurve t),
    fun t ↦ R₁ (h.sobolevDerivCurve t), R₀.continuous.comp_continuousOn h.continuousOn_sobolevCurve,
    R₁.continuous.comp_continuousOn h.continuousOn_sobolevDerivCurve,
    fun t ht ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · refine (R₁.hasFDerivAt.comp_hasDerivWithinAt t
      (h.hasDerivWithinAt_sobolevCurve ht)).congr (fun τ _ ↦ ?_) ?_ <;>
      simp only [Function.comp_def, R₀, R₁, neg_apply, ContinuousLinearEquiv.coe_coe, map_neg,
        inclusion_reflectCLM]
  · simp only [R₀, neg_apply, ContinuousLinearEquiv.coe_coe, map_neg,
      toZeroAtInfty_reflectCLM_apply, h.slice_eq_toZeroAtInfty ht (-x)]
  · have hd_refl : deriv (fun y ↦ -u t (-y)) = fun y ↦ deriv (u t) (-y) := funext fun y ↦
      ((((h.contDiff_one_space ht).differentiable one_ne_zero (-y)).hasDerivAt.comp y
        (hasDerivAt_neg y)).neg.congr_deriv (by ring)).deriv
    simp only [R₁, neg_apply, ContinuousLinearEquiv.coe_coe, map_neg,
      toZeroAtInfty_reflectCLM_apply, h.toZeroAtInfty_sobolevDerivCurve_eq ht (-x), hd_refl,
      hodd.neg_pow, nonlocalForcing_comp_neg_of_odd hodd]; ring

private lemma union_glue_Ico {t₀ T₂ : ℝ} (ht_pos : 0 < t₀) (hT₂ : 0 < T₂) :
    Ico 0 (t₀ + T₂) = Icc 0 t₀ ∪ Ico t₀ (t₀ + T₂) := by
  ext t; simp only [mem_Ico, mem_union, mem_Icc]
  exact ⟨fun ⟨h0, hlt⟩ ↦ (le_or_gt t t₀).elim (fun h ↦ Or.inl ⟨h0, h⟩) (fun h ↦ Or.inr ⟨h.le, hlt⟩),
    fun h ↦ h.elim (fun ⟨h0, hle⟩ ↦ ⟨h0, hle.trans_lt (by linarith)⟩)
      (fun ⟨hle, hlt⟩ ↦ ⟨ht_pos.le.trans hle, hlt⟩)⟩

private def glueCurve {α : Type*} (f₁ f₂ : ℝ → α) (t₀ t : ℝ) : α :=
  if t ≤ t₀ then f₁ (t₀ - t) else f₂ (t - t₀)

private lemma glueCurve_eqOn_l {α : Type*} (f₁ f₂ : ℝ → α) (t₀ : ℝ) :
    EqOn (glueCurve f₁ f₂ t₀) (fun t ↦ f₁ (t₀ - t)) (Icc 0 t₀) :=
  fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h

private lemma glueCurve_eqOn_r {α : Type*} {f₁ f₂ : ℝ → α} (t₀ T₂ : ℝ) (h0 : f₁ 0 = f₂ 0) :
    EqOn (glueCurve f₁ f₂ t₀) (fun t ↦ f₂ (t - t₀)) (Ico t₀ (t₀ + T₂)) := fun t ht ↦ by
  dsimp only [glueCurve]; split_ifs with hle
  · obtain rfl : t = t₀ := le_antisymm hle ht.1; rw [sub_self, h0]
  · rfl

private lemma continuousOn_glueCurve {α : Type*} [TopologicalSpace α] {t₀ T₁ T₂ : ℝ}
    (ht_pos : 0 < t₀) (ht_lt : t₀ < T₁) (hT₂ : 0 < T₂) {f₁ f₂ : ℝ → α} (h0 : f₁ 0 = f₂ 0)
    (hf₁ : ContinuousOn f₁ (Ico 0 T₁)) (hf₂ : ContinuousOn f₂ (Ico 0 T₂)) :
    ContinuousOn (glueCurve f₁ f₂ t₀) (Ico 0 (t₀ + T₂)) := fun t ht ↦ by
  have hm₁ : MapsTo (fun τ : ℝ ↦ t₀ - τ) (Icc 0 t₀) (Ico 0 T₁) :=
    fun _ h ↦ ⟨sub_nonneg.mpr h.2, by linarith [h.1]⟩
  have hm₂ : MapsTo (fun τ : ℝ ↦ τ - t₀) (Ico t₀ (t₀ + T₂)) (Ico 0 T₂) :=
    fun _ h ↦ ⟨sub_nonneg.mpr h.1, by linarith [h.2]⟩
  have hc₁ := hf₁.comp (continuous_const.sub continuous_id).continuousOn hm₁
  have hc₂ := hf₂.comp (continuous_id.sub continuous_const).continuousOn hm₂
  have hl := glueCurve_eqOn_l f₁ f₂ t₀; have hr := glueCurve_eqOn_r t₀ T₂ h0
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact (((hc₁ t ⟨ht.1, hlt.le⟩).congr hl (hl ⟨ht.1, hlt.le⟩)).mono
      fun τ (hτ : τ ∈ Ico 0 (t₀ + T₂) ∩ Iio t₀) ↦ ⟨hτ.1.1, hτ.2.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
  · rw [union_glue_Ico ht_pos hT₂]
    exact ((hc₁ t ⟨ht_pos.le, le_rfl⟩).congr hl (hl ⟨ht_pos.le, le_rfl⟩)).union
      ((hc₂ t ⟨le_rfl, by linarith⟩).congr hr (hr ⟨le_rfl, by linarith⟩))
  · exact (((hc₂ t ⟨hgt.le, ht.2⟩).congr hr (hr ⟨hgt.le, ht.2⟩)).mono
      fun τ (hτ : τ ∈ Ico 0 (t₀ + T₂) ∩ Ioi t₀) ↦ ⟨hτ.2.le, hτ.1.2⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)))

/-- Exact `C¹` gluing at a focusing instant `t₀ > 0`: for odd `n`, reversing and negating a
solution `w₁` on `[0, t₀]` and pasting a solution `w₂` on `[0, T₂)` with `w₂ 0 = -w₁ 0` yields
a strong Sobolev solution on `[0, t₀ + T₂)`. -/
theorem glueReverseNeg {n : ℕ} (hodd : Odd n) {s T₁ T₂ t₀ : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (ht_pos : 0 < t₀) (ht_lt : t₀ < T₁) (hw₁ : IsSolution n s T₁ w₁)
    (hw₂ : IsSolution n s T₂ w₂) (hmatch : ∀ x : ℝ, w₂ 0 x = -w₁ 0 x) :
    IsSolution n s (t₀ + T₂) (fun t x ↦ if t ≤ t₀ then -w₁ (t₀ - t) x else w₂ (t - t₀) x) := by
  have hs0 := finrank_real_lt_two_mul (s := s) (by linarith [hw₁.three_halves_lt])
  have hs1 := finrank_real_lt_two_mul (s := s - 1) (by linarith [hw₁.three_halves_lt])
  have h0₁ : (0 : ℝ) ∈ Ico 0 T₁ := ⟨le_rfl, hw₁.pos_horizon⟩
  have h0₂ : (0 : ℝ) ∈ Ico 0 T₂ := ⟨le_rfl, hw₂.pos_horizon⟩
  have hW₀ : (-hw₁.sobolevCurve) 0 = hw₂.sobolevCurve 0 := toZeroAtInfty_injective hs0 <|
    ZeroAtInftyContinuousMap.ext fun x ↦ by rw [Pi.neg_apply, map_neg, neg_apply,
      ← hw₁.slice_eq_toZeroAtInfty h0₁ x, ← hw₂.slice_eq_toZeroAtInfty h0₂ x, hmatch x]
  have hW'₀ : hw₁.sobolevDerivCurve 0 = hw₂.sobolevDerivCurve 0 := toZeroAtInfty_injective hs1 <|
    ZeroAtInftyContinuousMap.ext fun x ↦ by
      have hfun : w₂ 0 = fun y ↦ -w₁ 0 y := funext hmatch
      have hd₀ : deriv (w₂ 0) = fun y ↦ -deriv (w₁ 0) y := by rw [hfun]; exact funext fun y ↦
        (((hw₁.contDiff_one_space h0₁).differentiable one_ne_zero y).hasDerivAt.neg).deriv
      rw [hw₁.toZeroAtInfty_sobolevDerivCurve_eq h0₁ x,
        hw₂.toZeroAtInfty_sobolevDerivCurve_eq h0₂ x, hd₀, hfun, hodd.neg_pow,
        nonlocalForcing_neg_of_odd hodd]; ring
  let U := glueCurve (-hw₁.sobolevCurve) hw₂.sobolevCurve t₀
  let U' := glueCurve hw₁.sobolevDerivCurve hw₂.sobolevDerivCurve t₀
  have hU_l : EqOn U (fun t ↦ (-hw₁.sobolevCurve) (t₀ - t)) (Icc 0 t₀) :=
    glueCurve_eqOn_l (-hw₁.sobolevCurve) hw₂.sobolevCurve t₀
  have hU_r : EqOn U (fun t ↦ hw₂.sobolevCurve (t - t₀)) (Ico t₀ (t₀ + T₂)) :=
    glueCurve_eqOn_r t₀ T₂ hW₀
  have hU'_l : EqOn U' (fun t ↦ hw₁.sobolevDerivCurve (t₀ - t)) (Icc 0 t₀) :=
    glueCurve_eqOn_l hw₁.sobolevDerivCurve hw₂.sobolevDerivCurve t₀
  have hU'_r : EqOn U' (fun t ↦ hw₂.sobolevDerivCurve (t - t₀)) (Ico t₀ (t₀ + T₂)) :=
    glueCurve_eqOn_r t₀ T₂ hW'₀
  have hm₁ : MapsTo (fun τ : ℝ ↦ t₀ - τ) (Icc 0 t₀) (Ico 0 T₁) :=
    fun _ h ↦ ⟨sub_nonneg.mpr h.2, by linarith [h.1]⟩
  have hm₂ : MapsTo (fun τ : ℝ ↦ τ - t₀) (Ico t₀ (t₀ + T₂)) (Ico 0 T₂) :=
    fun _ h ↦ ⟨sub_nonneg.mpr h.1, by linarith [h.2]⟩
  have hd_l : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ)) (U' t) (Icc 0 t₀) t := fun t ht ↦ by
    have hc := (HasDerivWithinAt.scomp t (hw₁.hasDerivWithinAt_sobolevCurve (hm₁ ht))
      (((hasDerivAt_id' t).const_sub t₀).hasDerivWithinAt) hm₁).neg
    rw [neg_one_smul, neg_neg,
      show hw₁.sobolevDerivCurve (t₀ - t) = U' t from (hU'_l ht).symm] at hc
    exact hc.congr
      (fun τ hτ ↦ by rw [hU_l hτ]; simp only [Function.comp_def, Pi.neg_apply, map_neg])
      (by rw [hU_l ht]; simp only [Function.comp_def, Pi.neg_apply, map_neg])
  have hd_r : ∀ t ∈ Ico t₀ (t₀ + T₂), HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ)) (U' t) (Ico t₀ (t₀ + T₂)) t :=
    fun t ht ↦ by
    have hc := HasDerivWithinAt.scomp t (hw₂.hasDerivWithinAt_sobolevCurve (hm₂ ht))
      (((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt) hm₂
    rw [one_smul, show hw₂.sobolevDerivCurve (t - t₀) = U' t from (hU'_r ht).symm] at hc
    exact hc.congr (fun τ hτ ↦ by dsimp only [Function.comp_def]; rw [hU_r hτ])
      (by dsimp only [Function.comp_def]; rw [hU_r ht])
  refine ⟨hw₁.one_le, by linarith [hw₂.pos_horizon], hw₁.three_halves_lt, U, U',
    continuousOn_glueCurve ht_pos ht_lt hw₂.pos_horizon hW₀
      hw₁.continuousOn_sobolevCurve.neg hw₂.continuousOn_sobolevCurve,
    continuousOn_glueCurve ht_pos ht_lt hw₂.pos_horizon hW'₀
      hw₁.continuousOn_sobolevDerivCurve hw₂.continuousOn_sobolevDerivCurve,
    fun t ht ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact ((hd_l t ⟨ht.1, hlt.le⟩).mono fun τ (hτ : τ ∈ Ico 0 (t₀ + T₂) ∩ Iio t₀) ↦
        ⟨hτ.1.1, hτ.2.le⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
    · rw [union_glue_Ico ht_pos hw₂.pos_horizon]
      exact (hd_l t ⟨ht_pos.le, le_rfl⟩).union (hd_r t ⟨le_rfl, by linarith [hw₂.pos_horizon]⟩)
    · exact ((hd_r t ⟨hgt.le, ht.2⟩).mono fun τ (hτ : τ ∈ Ico 0 (t₀ + T₂) ∩ Ioi t₀) ↦
        ⟨hτ.2.le, hτ.1.2⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)))
  · dsimp only [U, glueCurve, Pi.neg_apply]; split_ifs with hle
    · rw [map_neg, neg_apply, hw₁.slice_eq_toZeroAtInfty ⟨sub_nonneg.mpr hle, by linarith [ht.1]⟩ x]
    · rw [hw₂.slice_eq_toZeroAtInfty ⟨sub_nonneg.mpr (le_of_not_ge hle), by linarith [ht.2]⟩ x]
  · dsimp only; split_ifs with hle
    · have ht₁ : t₀ - t ∈ Ico 0 T₁ := ⟨sub_nonneg.mpr hle, by linarith [ht.1]⟩
      have hd₁ : deriv (fun y ↦ -w₁ (t₀ - t) y) = fun y ↦ -deriv (w₁ (t₀ - t)) y := funext fun y ↦
        (((hw₁.contDiff_one_space ht₁).differentiable one_ne_zero y).hasDerivAt.neg).deriv
      rw [hU'_l ⟨ht.1, hle⟩, hw₁.toZeroAtInfty_sobolevDerivCurve_eq ht₁ x, hd₁, hodd.neg_pow,
        nonlocalForcing_neg_of_odd hodd]; ring
    · have ht₂ : t - t₀ ∈ Ico 0 T₂ := ⟨sub_nonneg.mpr (le_of_not_ge hle), by linarith [ht.2]⟩
      rw [hU'_r ⟨le_of_not_ge hle, ht.2⟩, hw₂.toZeroAtInfty_sobolevDerivCurve_eq ht₂ x]
end IsSolution

/-! ### 4. Peakon Threshold Sharpness and Smooth Positive-Tail Datum -/

/-- The peakon profile `x ↦ exp (-|x|)` is not differentiable at `x = 0`. -/
theorem not_differentiableAt_exp_neg_abs_zero :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (-|x|)) 0 := by
  intro hd
  have hpos : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-|x|)) (-1) (Ici 0) 0 :=
    ((by simpa using (hasDerivAt_id (0 : ℝ)).neg.exp :
      HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0).hasDerivWithinAt).congr
      (fun x (hx : 0 ≤ x) ↦ by simp [abs_of_nonneg hx]) (by simp)
  have hneg : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-|x|)) 1 (Iic 0) 0 :=
    ((by simpa using Real.hasDerivAt_exp (0 : ℝ) :
      HasDerivAt (fun x : ℝ ↦ Real.exp x) 1 0).hasDerivWithinAt).congr
      (fun x (hx : x ≤ 0) ↦ by simp [abs_of_nonpos hx]) (by simp)
  linarith [hpos.derivWithin (uniqueDiffWithinAt_Ici 0),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
    hneg.derivWithin (uniqueDiffWithinAt_Iic 0),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]

/-- The peakon profile `x ↦ exp (-|x|)` is not `C¹` on `ℝ`. -/
theorem not_contDiff_one_exp_neg_abs : ¬ ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (-|x|)) :=
  fun hc ↦ not_differentiableAt_exp_neg_abs_zero (hc.differentiable one_ne_zero 0)

/-- Exact Sobolev regularity threshold for the peakon profile:
`(fun x : ℝ ↦ Real.exp (-|x|)) ∈ realSobolevFunctions ℝ s 2 ↔ s < 3 / 2`. -/
theorem mem_realSobolevFunctions_exp_neg_abs_iff {s : ℝ} :
    (fun x : ℝ ↦ Real.exp (-|x|)) ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 ↔
      s < 3 / 2 := by
  let p : ℝ → ℝ := fun x ↦ Real.exp (-|x|)
  let pC : ℝ → ℂ := fun x ↦ (p x : ℂ)
  have hp1 : Integrable p volume := by
    simpa only [p, one_mul, neg_mul] using TauCeti.integrable_exp_neg_mul_abs one_pos
  have hp_cont : Continuous p := Real.continuous_exp.comp continuous_abs.neg
  have hp2 : MemLp p 2 volume :=
    (memLp_two_iff_integrable_sq_norm hp_cont.aestronglyMeasurable).mpr <|
    (TauCeti.integrable_exp_neg_mul_abs two_pos).congr <| .of_forall fun x ↦ by
      dsimp only [p]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]; ring_nf
  have hp_iff : p ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 ↔
      MemSobolev s 2 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hp2.toLp p))) := by
    rw [TemperedDistribution.mem_realSobolevFunctions]
    exact ⟨fun ⟨u, hup, hu⟩ ↦ Lp.ext (hup.trans hp2.coeFn_toLp.symm) ▸ hu,
      fun h ↦ ⟨hp2.toLp p, hp2.coeFn_toLp, h⟩⟩
  have hp1C : Integrable pC volume := Complex.ofRealCLM.integrable_comp hp1
  have hp2C : MemLp pC 2 volume := Complex.ofRealCLM.comp_memLp' hp2
  have hcomp : Complex.ofRealCLM.compLp (hp2.toLp p) = hp2C.toLp pC := Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hp2.toLp p), hp2.coeFn_toLp,
      hp2C.coeFn_toLp] with x h1 h2 h3; rw [h1, Complex.ofRealCLM_apply, h2, h3]
  let g : ℝ → ℝ := fun ξ ↦ (1 + ξ ^ 2) ^ (s / 2) * (2 / (1 + (2 * π * ξ) ^ 2))
  have hg_cont : Continuous g := ((continuous_const.add (continuous_pow 2)).rpow_const fun x ↦
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)).ne').mul
      (continuous_const.div (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
        fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (2 * π * x))).ne')
  have hfourier_ae : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      (𝓕 (Complex.ofRealCLM.compLp (hp2.toLp p)) ξ)) =ᵐ[volume] fun ξ : ℝ ↦ ((g ξ : ℝ) : ℂ) := by
    rw [hcomp]; filter_upwards [hp1C.coeFn_fourier_toLp hp2C] with ξ hξ
    have hfour := TauCeti.fourier_exp_neg_mul_abs one_pos ξ
    simp only [one_mul, mul_one, one_pow] at hfour
    rw [hξ, show 𝓕 pC ξ = ((2 / (1 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) from hfour,
      smul_eq_mul, ← Complex.ofReal_mul, Real.norm_eq_abs, sq_abs]
  have hmem_iff : p ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 ↔
      Integrable (fun ξ : ℝ ↦ g ξ ^ 2) volume := by
    rw [hp_iff, memSobolev_iff_memLp_japaneseBracket_smul_fourier, memLp_congr_ae hfourier_ae]
    exact Iff.trans ⟨fun h ↦ by simpa [Function.comp_def] using Complex.reCLM.comp_memLp' h,
      fun (h : MemLp g 2 volume) ↦ Complex.ofRealCLM.comp_memLp' h⟩
      (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable)
  rw [hmem_iff]; have hpi : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  have hbound : ∀ ξ : ℝ, (4 / (2 * π) ^ 4) * (1 + ‖ξ‖ ^ 2) ^ (-(2 * (2 - s)) / 2) ≤ g ξ ^ 2 ∧
      g ξ ^ 2 ≤ 4 * (1 + ‖ξ‖ ^ 2) ^ (-(2 * (2 - s)) / 2) := fun ξ ↦ by
    have hpos1 : 0 < 1 + ξ ^ 2 := by positivity
    have hpos2 : 0 < 1 + (2 * π * ξ) ^ 2 := by positivity
    have h2pi_sq : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ hpi
    have hlo : 1 + ξ ^ 2 ≤ 1 + (2 * π * ξ) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg ξ]
    have hhi : 1 + (2 * π * ξ) ^ 2 ≤ (2 * π) ^ 2 * (1 + ξ ^ 2) := by
      rw [mul_pow]; nlinarith [sq_nonneg ξ]
    rw [show g ξ ^ 2 = 4 * (1 + ξ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2 by
        dsimp only [g]; rw [mul_pow, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos1.le]
        norm_num; ring,
      show (1 + ‖ξ‖ ^ 2) ^ (-(2 * (2 - s)) / 2) = (1 + ξ ^ 2) ^ s / (1 + ξ ^ 2) ^ 2 by
        rw [Real.norm_eq_abs, sq_abs, show -(2 * (2 - s)) / 2 = s - 2 by ring,
          Real.rpow_sub hpos1, Real.rpow_two]]
    constructor
    · rw [div_mul_div_comm]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((pow_le_pow_left₀ hpos2.le hhi 2).trans_eq (by ring))
    · rw [mul_div_assoc']; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hpos1.le hlo 2)
  refine ⟨fun hint ↦ ?_, fun hs_lt ↦ ?_⟩
  · by_contra hle; have hs_ge : 3 / 2 ≤ s := not_lt.mp hle
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-(2 * (2 - s)) / 2)) volume :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)).ne').aestronglyMeasurable
    refine TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq (volume : Measure ℝ)
      (r := 2 * (2 - s)) (by rw [Module.finrank_self]; norm_num; linarith) isOpen_univ
      (fun _ _ _ _ ↦ trivial) (mem_univ (1 : ℝ)) one_ne_zero ?_
    rw [integrableOn_univ]
    refine (hint.const_mul ((2 * π) ^ 4 / 4)).mono' hmeas (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (1 + ‖ξ‖ ^ 2) ^ (-(2 * (2 - s)) / 2)
        = (2 * π) ^ 4 / 4 *
            (4 / (2 * π) ^ 4 * (1 + ‖ξ‖ ^ 2) ^ (-(2 * (2 - s)) / 2)) := by field_simp
      _ ≤ (2 * π) ^ 4 / 4 * g ξ ^ 2 := mul_le_mul_of_nonneg_left (hbound ξ).1 (by positivity)
  · exact ((integrable_rpow_neg_one_add_norm_sq
      (by rw [Module.finrank_self]; norm_num; linarith) :
        Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (-(2 * (2 - s)) / 2)) volume).const_mul 4).mono'
      (hg_cont.pow 2).aestronglyMeasurable (.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hbound ξ).2)

private def smoothExpTailBump : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩

private def smoothExpTailCutoff (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1 - smoothExpTailBump x

private lemma smoothExpTailCutoff_of_le_one {x : ℝ} (hx : x ≤ 1) : smoothExpTailCutoff x = 0 := by
  dsimp only [smoothExpTailCutoff]; split_ifs with h0
  · rfl
  · rw [smoothExpTailBump.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (not_le.mp h0)]; exact hx),
      sub_self]

private lemma smoothExpTailCutoff_of_three_halves_le {x : ℝ} (hx : 3 / 2 ≤ x) :
    smoothExpTailCutoff x = 1 := by
  dsimp only [smoothExpTailCutoff]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by linarith)]
  have hnot : x ∉ Function.support smoothExpTailBump := by
    rw [smoothExpTailBump.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]; change ¬ x < 3 / 2; linarith
  rw [Function.notMem_support.mp hnot, sub_zero]

private lemma contDiff_smoothExpTailCutoff : ContDiff ℝ (⊤ : ℕ∞) smoothExpTailCutoff := by
  rw [contDiff_iff_contDiffAt]; intro x; rcases lt_or_ge x 1 with hx | hx
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun _ hy ↦ smoothExpTailCutoff_of_le_one hy.le)
  · exact ((contDiffAt_const (c := (1 : ℝ))).sub
      smoothExpTailBump.contDiff.contDiffAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (0 : ℝ) < x))
        fun _ hy ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hy))

/-- Smooth positive-tail profile vanishing on `(-∞, 1]` and equal to `exp (-θ * x)` on `[2, ∞)`. -/
def smoothExpTailProfile (θ x : ℝ) : ℝ := smoothExpTailCutoff x * Real.exp (-θ * x)

/-- Vanishing of `smoothExpTailProfile θ x` for `x ≤ 1`. -/
theorem smoothExpTailProfile_of_le_one {θ x : ℝ} (hx : x ≤ 1) : smoothExpTailProfile θ x = 0 := by
  rw [smoothExpTailProfile, smoothExpTailCutoff_of_le_one hx, zero_mul]

/-- Exact exponential tail `smoothExpTailProfile θ x = exp (-θ * x)` for `2 ≤ x`. -/
theorem smoothExpTailProfile_of_two_le {θ x : ℝ} (hx : 2 ≤ x) :
    smoothExpTailProfile θ x = Real.exp (-θ * x) := by
  rw [smoothExpTailProfile, smoothExpTailCutoff_of_three_halves_le (by linarith), one_mul]

/-- Smoothness `ContDiff ℝ (⊤ : ℕ∞) (smoothExpTailProfile θ)` for every `θ : ℝ`. -/
theorem contDiff_smoothExpTailProfile (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothExpTailProfile θ) :=
  contDiff_smoothExpTailCutoff.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_exp_const_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (a * y)) (a * Real.exp (a * x)) x :=
  (((hasDerivAt_id' x).const_mul a).exp).congr_deriv (by ring)

/-- Exact spatial derivative `deriv (smoothExpTailProfile θ) x = -θ * exp (-θ * x)` for `2 ≤ x`. -/
theorem deriv_smoothExpTailProfile_of_two_le {θ x : ℝ} (hx : 2 ≤ x) :
    deriv (smoothExpTailProfile θ) x = -θ * Real.exp (-θ * x) := by
  have hev : smoothExpTailProfile θ =ᶠ[𝓝 x] fun y ↦ Real.exp (-θ * y) :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (3 / 2 : ℝ) < x))
      fun _ hy ↦ by rw [smoothExpTailProfile, smoothExpTailCutoff_of_three_halves_le hy.le, one_mul]
  rw [hev.deriv_eq, (hasDerivAt_exp_const_mul (-θ) x).deriv]

private lemma iteratedDeriv_exp_const_mul (a : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (a * y)) x = a ^ n * Real.exp (a * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, ((hasDerivAt_exp_const_mul a x).const_mul (a ^ n)).deriv]
    ring

private def smoothExpTailSchwartz (θ : ℝ) (hθ : 0 < θ) : 𝓢(ℝ, ℝ) where
  toFun := smoothExpTailProfile θ
  smooth' := contDiff_smoothExpTailProfile θ
  decay' k n := by
    let g : ℝ → ℝ := fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (smoothExpTailProfile θ) x‖
    have hg_c : Continuous g := (continuous_norm.pow k).mul
      ((contDiff_smoothExpTailProfile θ).continuous_iteratedFDeriv (m := n)
        (by exact_mod_cast le_top)).norm
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hg_c.continuousOn
    refine ⟨max C₁ (θ ^ n * ((k.factorial : ℝ) / θ ^ k)), fun x ↦ ?_⟩
    rcases lt_or_ge x 1 with hx1 | hx1
    · have hev : smoothExpTailProfile θ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx1) fun _ hy ↦ smoothExpTailProfile_of_le_one hy.le
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq n]
      simp only [iteratedDeriv_const, ite_self, norm_zero, mul_zero]
      exact le_max_of_le_right (by positivity)
    · rcases le_or_gt x 2 with hx2 | hx2
      · exact ((le_abs_self (g x)).trans
          (by simpa only [Real.norm_eq_abs] using hC₁ x ⟨hx1, hx2⟩)).trans (le_max_left _ _)
      · have hev : smoothExpTailProfile θ =ᶠ[𝓝 x] fun y ↦ Real.exp (-θ * y) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx2)
            fun _ hy ↦ smoothExpTailProfile_of_two_le hy.le
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq n,
          iteratedDeriv_exp_const_mul (-θ) n x]
        simp_rw [Real.norm_eq_abs]
        rw [abs_mul, abs_pow, abs_neg, abs_of_pos hθ, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by linarith : 0 < x)]
        have hfac : x ^ k * Real.exp (-θ * x) ≤ (k.factorial : ℝ) / θ ^ k := by
          have hex := Real.pow_div_factorial_le_exp (θ * x)
            (mul_nonneg hθ.le (by linarith : 0 ≤ x)) k
          rw [mul_pow, div_le_iff₀ (by positivity)] at hex
          rw [le_div_iff₀ (pow_pos hθ k), show -θ * x = -(θ * x) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
          linarith [hex]
        exact ((by ring : x ^ k * (θ ^ n * Real.exp (-θ * x)) =
            θ ^ n * (x ^ k * Real.exp (-θ * x))).trans_le
          (mul_le_mul_of_nonneg_left hfac (by positivity))).trans (le_max_right _ _)

/-- For `0 < θ`, `smoothExpTailProfile θ ∈ realSobolevFunctions ℝ s 2` for every `s : ℝ`. -/
theorem smoothExpTailProfile_mem_realSobolevFunctions {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    smoothExpTailProfile θ ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 := by
  let φC : 𝓢(ℝ, ℂ) := (smoothExpTailSchwartz θ hθ).postcompCLM Complex.ofRealCLM
  have hsob : MemSobolev s 2 (Lp.toTemperedDistribution (φC.toLp 2 volume)) := by
    rw [Lp.toTemperedDistribution_toLp_eq]; exact φC.memSobolev
  exact TemperedDistribution.mem_realSobolevFunctions_of_ae_eq_ofReal hsob (φC.coeFn_toLp 2 volume)

/-- Smooth positive-tail initial datum `smoothExpTailSobolev θ s hθ : RealFracSobolev ℝ s`. -/
def smoothExpTailSobolev (θ s : ℝ) (hθ : 0 < θ) : RealFracSobolev ℝ s :=
  ofRealSobolevFunction (smoothExpTailProfile_mem_realSobolevFunctions hθ s)

/-- Definitional expansion of `smoothExpTailSobolev`. -/
theorem smoothExpTailSobolev_def (θ s : ℝ) (hθ : 0 < θ) :
    smoothExpTailSobolev θ s hθ =
      ofRealSobolevFunction (smoothExpTailProfile_mem_realSobolevFunctions hθ s) := by rfl

/-- Pointwise evaluation of `toZeroAtInfty _ (smoothExpTailSobolev θ s hθ)` for `1 / 2 < s`. -/
theorem toZeroAtInfty_smoothExpTailSobolev_apply {θ s : ℝ} (hθ : 0 < θ) (hs : 1 / 2 < s)
    (x : ℝ) : toZeroAtInfty (finrank_real_lt_two_mul hs) (smoothExpTailSobolev θ s hθ) x =
      smoothExpTailProfile θ x :=
  toZeroAtInfty_ofRealSobolevFunction (finrank_real_lt_two_mul hs)
    (smoothExpTailProfile_mem_realSobolevFunctions hθ s)
    (contDiff_smoothExpTailProfile θ).continuous x

/-- For `2 ≤ x`, `toZeroAtInfty _ (smoothExpTailSobolev θ s hθ) x = exp (-θ * x)`. -/
theorem toZeroAtInfty_smoothExpTailSobolev_of_two_le {θ s : ℝ} (hθ : 0 < θ) (hs : 1 / 2 < s)
    {x : ℝ} (hx : 2 ≤ x) :
    toZeroAtInfty (finrank_real_lt_two_mul hs) (smoothExpTailSobolev θ s hθ) x =
      Real.exp (-θ * x) := by
  rw [toZeroAtInfty_smoothExpTailSobolev_apply hθ hs x, smoothExpTailProfile_of_two_le hx]

/-- For `x ≤ 0`, `toZeroAtInfty _ (smoothExpTailSobolev θ s hθ) x = 0`. -/
theorem toZeroAtInfty_smoothExpTailSobolev_of_nonpos {θ s : ℝ} (hθ : 0 < θ) (hs : 1 / 2 < s)
    {x : ℝ} (hx : x ≤ 0) :
    toZeroAtInfty (finrank_real_lt_two_mul hs) (smoothExpTailSobolev θ s hθ) x = 0 := by
  rw [toZeroAtInfty_smoothExpTailSobolev_apply hθ hs x,
    smoothExpTailProfile_of_le_one (hx.trans zero_le_one)]

end CamassaHolm
