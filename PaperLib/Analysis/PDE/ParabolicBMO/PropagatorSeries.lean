module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volterra Dyson Series for Linear Parabolic Potential Propagators

For diffusivity `ν > 0` and a jointly measurable potential `a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ`,
this module constructs the Volterra Dyson iterates `propagatorTerm ν a k` and full evolution kernel
`dampedHeatPropagator ν a` (`Γ(t, x; s, y)`) for the whole-space linear damped heat equation
`∂ₜ w - ν Δ w + a(t, x) w = 0`, establishes the Gaussian bridge completion-of-squares identity,
proves joint measurability and factorial Gaussian bounds, evaluates the constant-potential
benchmark, and derives the Duhamel Volterra integral equation.

## Main declarations

* `PaperLib.ParabolicBMO.heatKernel_mul_heatKernel_eq_bridge`: Gaussian bridge factorization
  identity.
* `PaperLib.ParabolicBMO.integrable_heatKernel_mul_heatKernel`,
  `PaperLib.ParabolicBMO.integral_heatKernel_mul_heatKernel`: two-time Gaussian convolution
  identity.
* `PaperLib.ParabolicBMO.propagatorTerm`: `k`-th Volterra Dyson iterate.
* `PaperLib.ParabolicBMO.dampedHeatPropagator`: the evolution kernel `Γ(t, x; s, y)`.
* `PaperLib.ParabolicBMO.measurable_propagatorTerm`,
  `PaperLib.ParabolicBMO.measurable_dampedHeatPropagator`: joint measurability in `(t, x, s, y)`.
* `PaperLib.ParabolicBMO.abs_propagatorTerm_le`,
  `PaperLib.ParabolicBMO.abs_dampedHeatPropagator_le`: factorial and exponential Gaussian bounds.
* `PaperLib.ParabolicBMO.dampedHeatPropagator_const`: closed-form benchmark for constant damping
  potential.
* `PaperLib.ParabolicBMO.dampedHeatPropagator_duhamel_sub`: Duhamel Volterra integral equation.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBMO

open Filter MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Gaussian bridge identity and scalar calculus helpers -/

section Bridge

/-- **Gaussian bridge identity** for the Euclidean heat kernel: for `0 < ν` and `s < r < t`, the
product `G_ν(t - r, x - z) * G_ν(r - s, z - y)` factors into the endpoint transition kernel
`G_ν(t - s, x - y)` times the bridge Gaussian centered at the linear interpolant
`m = x + ((t - r) / (t - s)) • (y - x)` with variance parameter
`σ = ν * (t - r) * (r - s) / (t - s)`. -/
theorem heatKernel_mul_heatKernel_eq_bridge {d : ℕ} {ν s r t : ℝ}
    (hν : 0 < ν) (hsr : s < r) (hrt : r < t)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.heatKernel (ν * (t - r)) (x - z) * TauCeti.heatKernel (ν * (r - s)) (z - y) =
      TauCeti.heatKernel (ν * (t - s)) (x - y) *
        TauCeti.heatKernel (ν * (t - r) * (r - s) / (t - s))
          (z - (x + ((t - r) / (t - s)) • (y - x))) := by
  have htr : 0 < t - r := sub_pos.mpr hrt
  have hrs : 0 < r - s := sub_pos.mpr hsr
  have hts : 0 < t - s := sub_pos.mpr (hsr.trans hrt)
  set a : ℝ := ν * (t - r)
  set b : ℝ := ν * (r - s)
  have ha : 0 < a := mul_pos hν htr
  have hb : 0 < b := mul_pos hν hrs
  have hab_eq : a + b = ν * (t - s) := by simp only [a, b]; ring
  have hab : 0 < a + b := hab_eq ▸ mul_pos hν hts
  have hσ_eq : a * b / (a + b) = ν * (t - r) * (r - s) / (t - s) := by
    rw [hab_eq]; simp only [a, b]; field_simp [hν.ne', hts.ne']
  set u : EuclideanSpace ℝ (Fin d) := z - x
  set w : EuclideanSpace ℝ (Fin d) := y - x
  have hxz : x - z = -u := by simp [u]
  have hzy : z - y = -(w - u) := by simp [u, w]
  have hxy : x - y = -w := by simp [w]
  have hzm : z - (x + ((t - r) / (t - s)) • (y - x)) = u - (a / (a + b)) • w := by
    have hfrac : (t - r) / (t - s) = a / (a + b) := by
      rw [hab_eq]; simp only [a]; field_simp [hν.ne', hts.ne']
    rw [hfrac]
    simp only [u, w]
    abel
  rw [hxz, TauCeti.heatKernel_neg, hzy, TauCeti.heatKernel_neg, ← hab_eq, hxy,
    TauCeti.heatKernel_neg, ← hσ_eq, hzm]
  rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply,
    TauCeti.heatKernel_apply]
  set p : ℝ := -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2
  have hpre : (4 * π * a) ^ p * (4 * π * b) ^ p =
      (4 * π * (a + b)) ^ p * (4 * π * (a * b / (a + b))) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [hab.ne']
  have hexp : -‖u‖ ^ 2 / (4 * a) + -‖w - u‖ ^ 2 / (4 * b) =
      -‖w‖ ^ 2 / (4 * (a + b)) +
        -‖u - (a / (a + b)) • w‖ ^ 2 / (4 * (a * b / (a + b))) := by
    rw [norm_sub_sq_real w u, norm_sub_sq_real u ((a / (a + b)) • w),
      norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hab.le),
      inner_smul_right, real_inner_comm w u]
    field_simp [ha.ne', hb.ne', hab.ne']
    ring
  calc (4 * π * a) ^ p * Real.exp (-‖u‖ ^ 2 / (4 * a)) *
          ((4 * π * b) ^ p * Real.exp (-‖w - u‖ ^ 2 / (4 * b)))
      = ((4 * π * a) ^ p * (4 * π * b) ^ p) *
          Real.exp (-‖u‖ ^ 2 / (4 * a) + -‖w - u‖ ^ 2 / (4 * b)) := by
        rw [Real.exp_add]; ring
    _ = ((4 * π * (a + b)) ^ p * (4 * π * (a * b / (a + b))) ^ p) *
          Real.exp (-‖w‖ ^ 2 / (4 * (a + b)) +
            -‖u - (a / (a + b)) • w‖ ^ 2 / (4 * (a * b / (a + b)))) := by
        rw [hpre, hexp]
    _ = _ := by rw [Real.exp_add]; ring

/-- The spatial product of two Euclidean heat kernels across an intermediate time `r ∈ (s, t)` is
integrable. -/
theorem integrable_heatKernel_mul_heatKernel {d : ℕ} {ν s r t : ℝ}
    (hν : 0 < ν) (hsr : s < r) (hrt : r < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable fun z ↦
      TauCeti.heatKernel (ν * (t - r)) (x - z) * TauCeti.heatKernel (ν * (r - s)) (z - y) := by
  have htr : 0 < t - r := sub_pos.mpr hrt
  have hrs : 0 < r - s := sub_pos.mpr hsr
  have hts : 0 < t - s := sub_pos.mpr (hsr.trans hrt)
  have hσ : 0 < ν * (t - r) * (r - s) / (t - s) := by positivity
  simp_rw [heatKernel_mul_heatKernel_eq_bridge hν hsr hrt x y]
  exact ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hσ).comp_sub_right
    (x + ((t - r) / (t - s)) • (y - x))).const_mul _

/-- Two-time Chapman–Kolmogorov integral identity for the free diffusivity-`ν` heat kernel:
`∫ z, G_ν(t - r, x - z) * G_ν(r - s, z - y) = G_ν(t - s, x - y)` for `s < r < t`. -/
theorem integral_heatKernel_mul_heatKernel {d : ℕ} {ν s r t : ℝ}
    (hν : 0 < ν) (hsr : s < r) (hrt : r < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ z, TauCeti.heatKernel (ν * (t - r)) (x - z) *
        TauCeti.heatKernel (ν * (r - s)) (z - y)) =
      TauCeti.heatKernel (ν * (t - s)) (x - y) := by
  have htr : 0 < t - r := sub_pos.mpr hrt
  have hrs : 0 < r - s := sub_pos.mpr hsr
  have hts : 0 < t - s := sub_pos.mpr (hsr.trans hrt)
  have hσ : 0 < ν * (t - r) * (r - s) / (t - s) := by positivity
  simp_rw [heatKernel_mul_heatKernel_eq_bridge hν hsr hrt x y]
  rw [integral_const_mul, integral_sub_right_eq_self, TauCeti.integral_heatKernel hσ, mul_one]


private lemma continuous_integrableOn_Ioo {f : ℝ → ℝ} (hf : Continuous f) (s t : ℝ) :
    IntegrableOn f (Set.Ioo s t) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self


private lemma hasDerivAt_pow_div_factorial (M s : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (fun r ↦ (M * (r - s)) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) r := by
  have hd : HasDerivAt (fun r ↦ M * (r - s)) M r := by
    simpa using ((hasDerivAt_id r).sub_const s).const_mul M
  refine ((hd.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]

private lemma integral_Ioo_pow_div_factorial (M : ℝ) {s t : ℝ} (hst : s ≤ t) (k : ℕ) :
    (∫ r in Set.Ioo s t, M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) =
      (M * (t - s)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_pow_div_factorial M s k r)
      ((continuous_const.mul
        (((continuous_const.mul (continuous_id.sub continuous_const)).pow k).div_const
          _)).intervalIntegrable s t)]
  simp


private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma nonneg_of_abs_le_on_Ioo {d : ℕ} {M s t : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M) :
    0 ≤ M :=
  (abs_nonneg _).trans (haM ((s + t) / 2) ⟨by linarith, by linarith⟩ 0)


end Bridge
/-! ### Volterra Dyson iterates and the damped heat propagator -/

section Defs

/-- The `k`-th Volterra Dyson iterate in the perturbation expansion of the evolution kernel for
`∂ₜ w - ν Δ w + a(t, x) w = 0` on `EuclideanSpace ℝ (Fin d)`. -/
def propagatorTerm {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, t, x, s, y =>
      if s < t then TauCeti.heatKernel (ν * (t - s)) (x - y) else 0
  | k + 1, t, x, s, y =>
      if s < t then
        -∫ r in Set.Ioo s t, ∫ z,
          TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z *
            propagatorTerm ν a k r z s y
      else 0

/-- Whole-space linear parabolic potential propagator `Γ(t, x; s, y)` for the damped heat equation
`∂ₜ w - ν Δ w + a(t, x) w = 0` on `EuclideanSpace ℝ (Fin d)`, defined as the Volterra Dyson series
`∑' k, propagatorTerm ν a k t x s y`. -/
def dampedHeatPropagator {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' k : ℕ, propagatorTerm ν a k t x s y

@[simp, grind =]
theorem propagatorTerm_zero {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    propagatorTerm ν a 0 t x s y =
      if s < t then TauCeti.heatKernel (ν * (t - s)) (x - y) else 0 :=
  (rfl)

theorem propagatorTerm_zero_of_lt {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {t s : ℝ} (hst : s < t) (x y : EuclideanSpace ℝ (Fin d)) :
    propagatorTerm ν a 0 t x s y = TauCeti.heatKernel (ν * (t - s)) (x - y) := by
  rw [propagatorTerm_zero, ite_eq_left hst]

theorem propagatorTerm_succ {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    propagatorTerm ν a (k + 1) t x s y =
      if s < t then
        -∫ r in Set.Ioo s t, ∫ z,
          TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z *
            propagatorTerm ν a k r z s y
      else 0 :=
  (rfl)

theorem propagatorTerm_succ_of_lt {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) {t s : ℝ} (hst : s < t) (x y : EuclideanSpace ℝ (Fin d)) :
    propagatorTerm ν a (k + 1) t x s y =
      -∫ r in Set.Ioo s t, ∫ z,
        TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z *
          propagatorTerm ν a k r z s y := by
  rw [propagatorTerm_succ, ite_eq_left hst]

theorem propagatorTerm_eq_zero_of_le {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) {t s : ℝ} (hts : t ≤ s) (x y : EuclideanSpace ℝ (Fin d)) :
    propagatorTerm ν a k t x s y = 0 := by
  cases k <;> simp [propagatorTerm, not_lt.mpr hts]

@[simp]
theorem propagatorTerm_self {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    propagatorTerm ν a k t x t y = 0 :=
  propagatorTerm_eq_zero_of_le ν a k le_rfl x y

/-- Unfolding identity for `dampedHeatPropagator`. -/
theorem dampedHeatPropagator_def {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    dampedHeatPropagator ν a t x s y = ∑' k : ℕ, propagatorTerm ν a k t x s y :=
  (rfl)

theorem dampedHeatPropagator_eq_zero_of_le {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {t s : ℝ} (hts : t ≤ s) (x y : EuclideanSpace ℝ (Fin d)) :
    dampedHeatPropagator ν a t x s y = 0 := by
  simp [dampedHeatPropagator_def, propagatorTerm_eq_zero_of_le ν a _ hts]

@[simp]
theorem dampedHeatPropagator_self {d : ℕ} (ν : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    dampedHeatPropagator ν a t x t y = 0 :=
  dampedHeatPropagator_eq_zero_of_le ν a le_rfl x y

@[simp]
theorem dampedHeatPropagator_zero_potential {d : ℕ} (ν : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    dampedHeatPropagator ν 0 t x s y =
      if s < t then TauCeti.heatKernel (ν * (t - s)) (x - y) else 0 := by
  rw [dampedHeatPropagator_def, tsum_eq_single 0]
  · rfl
  · intro k hk
    cases k with
    | zero => contradiction
    | succ m => simp [propagatorTerm_succ]

end Defs

/-! ### Joint measurability and factorial Gaussian bounds -/

section MeasurabilityAndBounds

private lemma measurable_heatKernel_uncurry {d : ℕ} :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 p.2 := by
  have h : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 p.2) =
      fun p ↦ (4 * π * p.1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) :=
    funext fun p ↦ TauCeti.heatKernel_apply p.1 p.2
  rw [h]
  fun_prop

private lemma measurable_heatKernel_sub {d : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} {u v : α → EuclideanSpace ℝ (Fin d)} (ν : ℝ)
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a ↦ TauCeti.heatKernel (ν * (f a - g a)) (u a - v a) :=
  measurable_heatKernel_uncurry.comp ((measurable_const.mul (hf.sub hg)).prodMk (hu.sub hv))

/-- Each Volterra Dyson iterate `propagatorTerm ν a k` is jointly measurable in `(t, x, s, y)`
whenever `a` is jointly measurable. -/
theorem measurable_propagatorTerm {d : ℕ} {ν : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (ha : Measurable (Function.uncurry a)) (k : ℕ) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      propagatorTerm ν a k p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let P := ℝ × E × ℝ × E
  have hp_t : Measurable fun p : P ↦ p.1 := measurable_fst
  have hp_x : Measurable fun p : P ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hp_s : Measurable fun p : P ↦ p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hp_y : Measurable fun p : P ↦ p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  induction k with
  | zero =>
    simp_rw [propagatorTerm_zero]
    exact Measurable.ite (measurableSet_lt hp_s hp_t)
      (measurable_heatKernel_sub ν hp_t hp_s hp_x hp_y) measurable_const
  | succ k ih =>
    let Q := (P × ℝ) × E
    have hq_p : Measurable fun q : Q ↦ q.1.1 := measurable_fst.comp measurable_fst
    have hq_r : Measurable fun q : Q ↦ q.1.2 := measurable_snd.comp measurable_fst
    have hq_z : Measurable fun q : Q ↦ q.2 := measurable_snd
    have h₁ : Measurable fun q : Q ↦
        TauCeti.heatKernel (ν * (q.1.1.1 - q.1.2)) (q.1.1.2.1 - q.2) :=
      measurable_heatKernel_sub ν (hp_t.comp hq_p) hq_r (hp_x.comp hq_p) hq_z
    have h₂ : Measurable fun q : Q ↦ a q.1.2 q.2 :=
      ha.comp (hq_r.prodMk hq_z)
    have h₃ : Measurable fun q : Q ↦
        propagatorTerm ν a k q.1.2 q.2 q.1.1.2.2.1 q.1.1.2.2.2 :=
      ih.comp (hq_r.prodMk (hq_z.prodMk ((hp_s.comp hq_p).prodMk (hp_y.comp hq_p))))
    let Ψ : Q → ℝ := fun q ↦
      TauCeti.heatKernel (ν * (q.1.1.1 - q.1.2)) (q.1.1.2.1 - q.2) *
        a q.1.2 q.2 * propagatorTerm ν a k q.1.2 q.2 q.1.1.2.2.1 q.1.1.2.2.2
    have hΨ : Measurable Ψ := (h₁.fun_mul h₂).fun_mul h₃
    have hΦ : Measurable fun qr : P × ℝ ↦ ∫ z : E, Ψ (qr, z) :=
      (hΨ.stronglyMeasurable.integral_prod_right').measurable
    let S : Set (P × ℝ) := {qr | qr.1.2.2.1 < qr.2} ∩ {qr | qr.2 < qr.1.1}
    have hS : MeasurableSet S :=
      (measurableSet_lt (hp_s.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hp_t.comp measurable_fst))
    have hΦS : Measurable fun qr : P × ℝ ↦ S.indicator (fun qr' ↦ ∫ z : E, Ψ (qr', z)) qr :=
      hΦ.indicator hS
    have hInt : Measurable fun p : P ↦
        ∫ r : ℝ, S.indicator (fun qr' ↦ ∫ z : E, Ψ (qr', z)) (p, r) :=
      (hΦS.stronglyMeasurable.integral_prod_right').measurable
    have heq : (fun p : P ↦ propagatorTerm ν a (k + 1) p.1 p.2.1 p.2.2.1 p.2.2.2) =
        fun p : P ↦ if p.2.2.1 < p.1 then
          -(∫ r : ℝ, S.indicator (fun qr' ↦ ∫ z : E, Ψ (qr', z)) (p, r))
        else 0 := by
      ext p
      rw [propagatorTerm_succ]
      split_ifs with hlt
      · congr 1
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        by_cases hr : r ∈ Set.Ioo p.2.2.1 p.1
        · have hrS : (p, r) ∈ S := hr
          simp only [Set.indicator_of_mem hr, Set.indicator_of_mem hrS, Ψ]
          rfl
        · have hrS : (p, r) ∉ S := hr
          simp [hr, hrS]
      · rfl
    rw [heq]
    exact Measurable.ite (measurableSet_lt hp_s hp_t) hInt.neg measurable_const

/-- The damped heat propagator `dampedHeatPropagator ν a` is jointly measurable in `(t, x, s, y)`
whenever `a` is jointly measurable. -/
theorem measurable_dampedHeatPropagator {d : ℕ} {ν : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (ha : Measurable (Function.uncurry a)) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      dampedHeatPropagator ν a p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (StronglyMeasurable.tsum fun k ↦
    (measurable_propagatorTerm ha k).stronglyMeasurable).measurable

/-- **Factorial Gaussian bound on Volterra iterates**: if `|a(r, z)| ≤ M` on `(s, t) × ℝᵈ` with
`0 < ν` and `s < t`, then the `k`-th iterate is bounded in absolute value by
`((M * (t - s)) ^ k / k!) * G_ν(t - s, x - y)`. -/
theorem abs_propagatorTerm_le {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν) (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    |propagatorTerm ν a k t x s y| ≤
      ((M * (t - s)) ^ k / (k.factorial : ℝ)) *
        TauCeti.heatKernel (ν * (t - s)) (x - y) := by
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  induction k generalizing t x with
  | zero =>
    rw [propagatorTerm_zero_of_lt ν a hst,
      abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hst)) _)]
    simp
  | succ k ih =>
    rw [propagatorTerm_succ_of_lt ν a k hst, abs_neg, ← Real.norm_eq_abs]
    set K : ℝ := TauCeti.heatKernel (ν * (t - s)) (x - y)
    have hg_cont : Continuous fun r : ℝ ↦
        (M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) * K := by fun_prop
    refine (norm_integral_le_of_norm_le (continuous_integrableOn_Ioo hg_cont s t) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hsr : s < r := hr.1
      have hrt : r < t := hr.2
      have htr : 0 < t - r := sub_pos.mpr hrt
      set c : ℝ := M * ((M * (r - s)) ^ k / (k.factorial : ℝ))
      have hint_z : Integrable fun z ↦
          c * (TauCeti.heatKernel (ν * (t - r)) (x - z) *
            TauCeti.heatKernel (ν * (r - s)) (z - y)) :=
        (integrable_heatKernel_mul_heatKernel hν hsr hrt x y).const_mul c
      refine (norm_integral_le_of_norm_le hint_z (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
      · have hKpos := TauCeti.heatKernel_pos (mul_pos hν htr) (x - z)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
        have hih := ih hsr (fun σ hσ w ↦ haM σ ⟨hσ.1, hσ.2.trans hrt⟩ w) z
        have h1 : TauCeti.heatKernel (ν * (t - r)) (x - z) * |a r z| ≤
            TauCeti.heatKernel (ν * (t - r)) (x - z) * M :=
          mul_le_mul_of_nonneg_left (haM r hr z) hKpos.le
        calc TauCeti.heatKernel (ν * (t - r)) (x - z) * |a r z| *
                |propagatorTerm ν a k r z s y|
            ≤ (TauCeti.heatKernel (ν * (t - r)) (x - z) * M) *
                (((M * (r - s)) ^ k / (k.factorial : ℝ)) *
                  TauCeti.heatKernel (ν * (r - s)) (z - y)) :=
              mul_le_mul h1 hih (abs_nonneg _) (mul_nonneg hKpos.le hM)
          _ = c * (TauCeti.heatKernel (ν * (t - r)) (x - z) *
                TauCeti.heatKernel (ν * (r - s)) (z - y)) := by
              simp only [c]; ring
      · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hsr hrt x y]
    · rw [integral_mul_const, integral_Ioo_pow_div_factorial M hst.le k]

/-- Absolute summability of the Volterra Dyson series for a potential bounded on `(s, t)`. -/
theorem summable_abs_propagatorTerm {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : ℕ ↦ |propagatorTerm ν a k t x s y| := by
  by_cases hst : s < t
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ abs_propagatorTerm_le hν hst haM k x y) ?_
    exact (Real.summable_pow_div_factorial (M * (t - s))).mul_right _
  · simp [propagatorTerm_eq_zero_of_le ν a _ (not_lt.mp hst)]

/-- Summability of the Volterra Dyson series for a potential bounded on `(s, t)`. -/
theorem summable_propagatorTerm {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : ℕ ↦ propagatorTerm ν a k t x s y :=
  (summable_abs_propagatorTerm hν haM x y).of_abs

/-- Exponential-Gaussian bound `|Γ(t, x; s, y)| ≤ exp(M * (t - s)) * G_ν(t - s, x - y)` for any
potential satisfying `|a(r, z)| ≤ M` on `(s, t) × ℝᵈ`. -/
theorem abs_dampedHeatPropagator_le {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν) (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |dampedHeatPropagator ν a t x s y| ≤
      Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (t - s)) (x - y) := by
  rw [dampedHeatPropagator_def, ← Real.norm_eq_abs]
  have hsum_maj : Summable fun k : ℕ ↦
      ((M * (t - s)) ^ k / (k.factorial : ℝ)) *
        TauCeti.heatKernel (ν * (t - s)) (x - y) :=
    (Real.summable_pow_div_factorial (M * (t - s))).mul_right _
  calc ‖∑' k : ℕ, propagatorTerm ν a k t x s y‖
      ≤ ∑' k : ℕ, ‖propagatorTerm ν a k t x s y‖ :=
        norm_tsum_le_tsum_norm (by simpa using summable_abs_propagatorTerm hν haM x y)
    _ ≤ ∑' k : ℕ, ((M * (t - s)) ^ k / (k.factorial : ℝ)) *
          TauCeti.heatKernel (ν * (t - s)) (x - y) :=
        (summable_abs_propagatorTerm hν haM x y).tsum_le_tsum
          (fun k ↦ by simpa using abs_propagatorTerm_le hν hst haM k x y) hsum_maj
    _ = Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (t - s)) (x - y) := by
        rw [tsum_mul_right, tsum_pow_div_factorial_eq_exp]

end MeasurabilityAndBounds

/-! ### Constant-potential benchmark -/

section ConstantPotential

/-- Exact evaluation of the `k`-th Volterra Dyson iterate for a constant potential `a ≡ γ` when
`s < t`. -/
theorem propagatorTerm_const {d : ℕ} {ν t s : ℝ} (γ : ℝ)
    (hν : 0 < ν) (hst : s < t) (k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    propagatorTerm ν (fun _ _ ↦ γ) k t x s y =
      ((-γ * (t - s)) ^ k / (k.factorial : ℝ)) *
        TauCeti.heatKernel (ν * (t - s)) (x - y) := by
  induction k generalizing t x with
  | zero =>
    rw [propagatorTerm_zero_of_lt _ _ hst]
    simp
  | succ k ih =>
    rw [propagatorTerm_succ_of_lt _ _ k hst]
    have hinner : ∀ r ∈ Set.Ioo s t,
        (∫ z, TauCeti.heatKernel (ν * (t - r)) (x - z) * γ *
            propagatorTerm ν (fun _ _ ↦ γ) k r z s y) =
          (γ * ((-γ * (r - s)) ^ k / (k.factorial : ℝ))) *
            TauCeti.heatKernel (ν * (t - s)) (x - y) := by
      intro r hr
      have heq : (fun z ↦ TauCeti.heatKernel (ν * (t - r)) (x - z) * γ *
            propagatorTerm ν (fun _ _ ↦ γ) k r z s y) =
          fun z ↦ (γ * ((-γ * (r - s)) ^ k / (k.factorial : ℝ))) *
            (TauCeti.heatKernel (ν * (t - r)) (x - z) *
              TauCeti.heatKernel (ν * (r - s)) (z - y)) := by
        ext z
        rw [ih hr.1 z]
        ring
      rw [heq, integral_const_mul, integral_heatKernel_mul_heatKernel hν hr.1 hr.2 x y]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_neg]
    have hneg : (fun r ↦ -((γ * ((-γ * (r - s)) ^ k / (k.factorial : ℝ))) *
          TauCeti.heatKernel (ν * (t - s)) (x - y))) =
        fun r ↦ (-γ * ((-γ * (r - s)) ^ k / (k.factorial : ℝ))) *
          TauCeti.heatKernel (ν * (t - s)) (x - y) := by
      ext r; ring
    rw [hneg, integral_mul_const, integral_Ioo_pow_div_factorial (-γ) hst.le k]

/-- **Constant-potential benchmark**: for any constant rate `γ : ℝ` and `s < t`, the damped heat
propagator equals `exp(-γ * (t - s)) * G_ν(t - s, x - y)`. -/
theorem dampedHeatPropagator_const {d : ℕ} {ν t s : ℝ} (γ : ℝ)
    (hν : 0 < ν) (hst : s < t) (x y : EuclideanSpace ℝ (Fin d)) :
    dampedHeatPropagator ν (fun _ _ ↦ γ) t x s y =
      Real.exp (-γ * (t - s)) * TauCeti.heatKernel (ν * (t - s)) (x - y) := by
  rw [dampedHeatPropagator_def]
  simp_rw [propagatorTerm_const γ hν hst _ x y]
  rw [tsum_mul_right, tsum_pow_div_factorial_eq_exp]

end ConstantPotential

/-! ### Duhamel Volterra integral equation -/

section Duhamel

/-- **Duhamel Volterra equation** for the damped heat propagator: for `0 < ν`, jointly measurable
`a` bounded by `|a(r, z)| ≤ M` on `(s, t) × ℝᵈ`, and `s < t`,
`G_ν(t - s, x - y) - Γ(t, x; s, y) = ∫ r in Ioo s t, ∫ z, G_ν(t - r, x - z) a(r, z) Γ(r, z; s, y)`.
-/
theorem dampedHeatPropagator_duhamel_sub {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.heatKernel (ν * (t - s)) (x - y) - dampedHeatPropagator ν a t x s y =
      ∫ r in Set.Ioo s t, ∫ z,
        TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z *
          dampedHeatPropagator ν a r z s y := by
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  have hsum := summable_propagatorTerm hν haM x y
  have hsplit : dampedHeatPropagator ν a t x s y =
      TauCeti.heatKernel (ν * (t - s)) (x - y) +
        ∑' k : ℕ, propagatorTerm ν a (k + 1) t x s y := by
    rw [dampedHeatPropagator_def, hsum.tsum_eq_zero_add, propagatorTerm_zero_of_lt ν a hst]
  have hlhs : TauCeti.heatKernel (ν * (t - s)) (x - y) - dampedHeatPropagator ν a t x s y =
      ∑' k : ℕ, ∫ r in Set.Ioo s t, ∫ z,
        TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z *
          propagatorTerm ν a k r z s y := by
    rw [hsplit, sub_add_cancel_left, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [propagatorTerm_succ_of_lt ν a k hst, neg_neg]
  rw [hlhs]
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℕ → ℝ → E → ℝ := fun k r z ↦
    TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z * propagatorTerm ν a k r z s y
  let H : ℕ → ℝ → ℝ := fun k r ↦ ∫ z : E, F k r z
  have hF_meas : ∀ k, Measurable (Function.uncurry (F k)) := fun k ↦ by
    have h₁ : Measurable fun p : ℝ × E ↦ TauCeti.heatKernel (ν * (t - p.1)) (x - p.2) :=
      measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const measurable_snd
    have h₃ : Measurable fun p : ℝ × E ↦ propagatorTerm ν a k p.1 p.2 s y :=
      (measurable_propagatorTerm ha k).comp
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const)))
    exact (h₁.fun_mul ha).fun_mul h₃
  have hH_meas : ∀ k, Measurable (H k) := fun k ↦
    ((hF_meas k).stronglyMeasurable.integral_prod_right).measurable
  have hF_int : ∀ k, ∀ r ∈ Set.Ioo s t, Integrable (F k r) ∧
      (∫ z : E, ‖F k r z‖) ≤
        (M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) *
          TauCeti.heatKernel (ν * (t - s)) (x - y) := by
    intro k r hr
    set c : ℝ := M * ((M * (r - s)) ^ k / (k.factorial : ℝ))
    have hmaj_int : Integrable fun z : E ↦
        c * (TauCeti.heatKernel (ν * (t - r)) (x - z) *
          TauCeti.heatKernel (ν * (r - s)) (z - y)) :=
      (integrable_heatKernel_mul_heatKernel hν hr.1 hr.2 x y).const_mul c
    have hpt : ∀ z : E, ‖F k r z‖ ≤
        c * (TauCeti.heatKernel (ν * (t - r)) (x - z) *
          TauCeti.heatKernel (ν * (r - s)) (z - y)) := by
      intro z
      have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - z)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
      have hih := abs_propagatorTerm_le hν hr.1
        (fun σ hσ w ↦ haM σ ⟨hσ.1, hσ.2.trans hr.2⟩ w) k z y
      have h1 : TauCeti.heatKernel (ν * (t - r)) (x - z) * |a r z| ≤
          TauCeti.heatKernel (ν * (t - r)) (x - z) * M :=
        mul_le_mul_of_nonneg_left (haM r hr z) hKpos.le
      calc TauCeti.heatKernel (ν * (t - r)) (x - z) * |a r z| *
              |propagatorTerm ν a k r z s y|
          ≤ (TauCeti.heatKernel (ν * (t - r)) (x - z) * M) *
              (((M * (r - s)) ^ k / (k.factorial : ℝ)) *
                TauCeti.heatKernel (ν * (r - s)) (z - y)) :=
            mul_le_mul h1 hih (abs_nonneg _) (mul_nonneg hKpos.le hM)
        _ = c * (TauCeti.heatKernel (ν * (t - r)) (x - z) *
              TauCeti.heatKernel (ν * (r - s)) (z - y)) := by
            simp only [c]; ring
    have hint : Integrable (F k r) :=
      hmaj_int.mono' ((hF_meas k).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ hpt)
    refine ⟨hint, (integral_mono hint.norm hmaj_int hpt).trans_eq ?_⟩
    rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hr.1 hr.2 x y]
  have hH_int : ∀ k, IntegrableOn (H k) (Set.Ioo s t) := by
    intro k
    have hg_cont : Continuous fun r : ℝ ↦
        (M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) *
          TauCeti.heatKernel (ν * (t - s)) (x - y) := by fun_prop
    refine (continuous_integrableOn_Ioo hg_cont s t).mono' (hH_meas k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (norm_integral_le_integral_norm _).trans (hF_int k r hr).2
  have hH_sum : Summable fun k : ℕ ↦ ∫ r in Set.Ioo s t, ‖H k r‖ := by
    have hshift : Summable fun k : ℕ ↦
        ((M * (t - s)) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          TauCeti.heatKernel (ν * (t - s)) (x - y) :=
      (_root_.summable_nat_add_iff 1).mpr
        ((Real.summable_pow_div_factorial (M * (t - s))).mul_right _)
    refine Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hshift
    have hg_cont : Continuous fun r : ℝ ↦
        (M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) *
          TauCeti.heatKernel (ν * (t - s)) (x - y) := by fun_prop
    refine (setIntegral_mono_on (hH_int k).norm (continuous_integrableOn_Ioo hg_cont s t)
      measurableSet_Ioo
      fun r hr ↦ (norm_integral_le_integral_norm _).trans (hF_int k r hr).2).trans_eq ?_
    rw [integral_mul_const, integral_Ioo_pow_div_factorial M hst.le k]
  rw [show (∑' k : ℕ, ∫ r in Set.Ioo s t, H k r) = ∫ r in Set.Ioo s t, ∑' k : ℕ, H k r from
    integral_tsum_of_summable_integral_norm hH_int hH_sum]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hF_sum : Summable fun k : ℕ ↦ ∫ z : E, ‖F k r z‖ := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (hF_int k r hr).2) ?_
    have hsub := ((Real.summable_pow_div_factorial (M * (r - s))).mul_left M).mul_right
      (TauCeti.heatKernel (ν * (t - s)) (x - y))
    simpa only [mul_assoc] using hsub
  rw [show (∑' k : ℕ, H k r) = ∫ z : E, ∑' k : ℕ, F k r z from
    integral_tsum_of_summable_integral_norm (fun k ↦ (hF_int k r hr).1) hF_sum]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [F, mul_assoc, tsum_mul_left, dampedHeatPropagator_def]

end Duhamel

end PaperLib.ParabolicBMO
