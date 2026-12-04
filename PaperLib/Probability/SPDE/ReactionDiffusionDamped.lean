module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.SPDE.DirichletHeatMaximum

/-!
# Damped Variation-of-Constants and `lamD`-Cancellation Grönwall for Reaction–Diffusion Mild Paths

This module establishes the deterministic PDE and real-analysis ingredients for reducing Cerrai's
uniform $L^p(C([0,1]; \mathbb{R}^r))$ supremum-moment bound to the spatial BDG inequality, proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `PaperLib.ProbabilityTheory.abs_rdNemytskii_add_damping_le`: coordinate-perturbation
   dissipative/local-Lipschitz damping bound with arbitrary damping rate `lamD ≥ L`.
2. `PaperLib.ProbabilityTheory.damped_gronwall_cancel`: exact `lamD`-cancellation Grönwall
   inequality.
3. `PaperLib.ProbabilityTheory.continuousOn_duhamelDriftIntegral`: positive-time continuity of the
   1D Dirichlet Duhamel drift integral for bounded measurable forcing.
4. `PaperLib.ProbabilityTheory.damped_mild_variation_of_constants`: exact exponentially damped
   variation-of-constants identity via `dirichletHeatKernel_semigroup` and Fubini's theorem.

## References
* S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probab. Theory Relat. Fields* 125(2), 271–304, 2003, Lem. 5.4,
  DOI `10.1007/s00440-002-0230-6`.
* S. Cerrai, *Second Order PDE's in Finite and Infinite Dimension: A Probabilistic Approach*,
  Lecture Notes in Mathematics 1762, Springer, 2001, DOI `10.1007/b80743`.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

public section

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pointwise Dissipative Perturbation, Grönwall Cancellation & Progressivity -/

theorem norm_rdState_slice_le {r : ℕ} (x : RDStateSpace r) (ξ : unitInterval) :
    ‖(WithLp.toLp 2 fun j : Fin r ↦ x.ofLp j ξ : EuclideanSpace ℝ (Fin r))‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (x.ofLp j) ξ) 2

/-- Coordinate-perturbation dissipative + local-Lipschitz damping bound: for every `lamD ≥ L`,
`|f_i(s, ξ, x(ξ)) + lamD (x - γ)_i(ξ)|` is controlled with leading rate `lamD + C₅`. -/
theorem abs_rdNemytskii_add_damping_le {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    {N : ℕ} {L lamD : ℝ} (hL_le : L ≤ lamD)
    (hlipN : ∀ (i : Fin r) (t : ℝ) (ξ : unitInterval) (σ σ' : EuclideanSpace ℝ (Fin r)),
      0 < t → ‖σ‖ ≤ (N : ℝ) → ‖σ'‖ ≤ (N : ℝ) → |f i t ξ σ - f i t ξ σ'| ≤ L * ‖σ - σ'‖)
    {s : ℝ} (hs : 0 < s) {x γ : RDStateSpace r}
    (hxN : ‖x‖ ≤ (N : ℝ)) (hxyN : ‖x - γ‖ + ‖γ‖ ≤ (N : ℝ))
    (i : Fin r) (ξ : unitInterval) :
    |rdNemytskiiEval f s x i ξ + lamD * (x - γ).ofLp i ξ| ≤
      (lamD + C₅) * |(x - γ).ofLp i ξ| +
        3 * C₃ * (1 + ‖x - γ‖ + ‖γ‖) + C₄ * (1 + ‖γ‖ ^ m) := by
  have hdiss' := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hC₃ : 0 < C₃ := hdiss'.2.2.1
  have hC₄ : 0 < C₄ := hdiss'.2.2.2.1
  have hf_eq := hdiss'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh_bd := hdiss'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk_bd := hdiss'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk_diss := hdiss'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let σ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ x.ofLp j ξ
  let γξ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ γ.ofLp j ξ
  let σi : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Function.update σ.ofLp i (γξ.ofLp i))
  set yi : ℝ := (x - γ).ofLp i ξ
  have hyi_eq : yi = σ.ofLp i - γξ.ofLp i := rfl
  have hσ_le : ‖σ‖ ≤ ‖x‖ := norm_rdState_slice_le x ξ
  have hγξ_le : ‖γξ‖ ≤ ‖γ‖ := norm_rdState_slice_le γ ξ
  have hdiff_norm : ‖σ - σi‖ = |yi| := by
    rw [← Real.sqrt_sq_eq_abs, PiLp.norm_eq_of_L2]; congr 1
    rw [Finset.sum_eq_single i]
    · simp [σi, hyi_eq, Real.norm_eq_abs]
    · intro j _ hji; simp [σi, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hσi_sub_γ : ‖σi - γξ‖ ≤ ‖x - γ‖ := by
    have h1 : ‖σi - γξ‖ ≤ ‖σ - γξ‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp only [σi, PiLp.sub_apply, Function.update_self,
          sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · simp [σi, hji]
    have h2 : ‖σ - γξ‖ ≤ ‖x - γ‖ := by
      have heq : σ - γξ = WithLp.toLp 2 fun j ↦ (x - γ).ofLp j ξ := by ext j; rfl
      rw [heq]; exact norm_rdState_slice_le (x - γ) ξ
    exact h1.trans h2
  have hσi_norm : ‖σi‖ ≤ ‖x - γ‖ + ‖γ‖ := by
    calc ‖σi‖ = ‖(σi - γξ) + γξ‖ := by abel_nf
      _ ≤ ‖σi - γξ‖ + ‖γξ‖ := norm_add_le _ _
      _ ≤ ‖x - γ‖ + ‖γ‖ := add_le_add hσi_sub_γ hγξ_le
  have hσ_norm2 : ‖σ‖ ≤ ‖x - γ‖ + ‖γ‖ := by
    calc ‖σ‖ ≤ ‖x‖ := hσ_le
      _ = ‖(x - γ) + γ‖ := by abel_nf
      _ ≤ ‖x - γ‖ + ‖γ‖ := norm_add_le _ _
  have hlip_Δ : |f i s ξ σ - f i s ξ σi| ≤ L * |yi| := by
    simpa [hdiff_norm] using hlipN i s ξ σ σi hs (hσ_le.trans hxN) (hσi_norm.trans hxyN)
  obtain ⟨lam, hlam_lt, hlam_eq⟩ := hk_diss i s ξ (σ.ofLp i) (γξ.ofLp i) hs
  have hΔ_eq : f i s ξ σ - f i s ξ σi = (h i s ξ σ - h i s ξ σi) + lam * yi := by
    rw [hf_eq i s ξ σ, hf_eq i s ξ σi]; simp only [σi, Function.update_self]
    rw [← hyi_eq] at hlam_eq; linarith
  have hΔ_damp : |(f i s ξ σ - f i s ξ σi) + lamD * yi| ≤
      |h i s ξ σ - h i s ξ σi| + (lamD + C₅) * |yi| := by
    have hH_le : h i s ξ σ - h i s ξ σi ≤ |h i s ξ σ - h i s ξ σi| := le_abs_self _
    have hH_ge : -|h i s ξ σ - h i s ξ σi| ≤ h i s ξ σ - h i s ξ σi := neg_abs_le _
    rcases le_total 0 yi with hyi_nn | hyi_np
    · rw [abs_of_nonneg hyi_nn]
      rw [abs_of_nonneg hyi_nn] at hlip_Δ
      have hlow : 0 ≤ (f i s ξ σ - f i s ξ σi) + lamD * yi := by
        have := (abs_le.mp hlip_Δ).1; nlinarith
      have hhigh : (f i s ξ σ - f i s ξ σi) + lamD * yi ≤
          |h i s ξ σ - h i s ξ σi| + (lamD + C₅) * yi := by
        rw [hΔ_eq]; nlinarith
      rw [abs_of_nonneg hlow]; exact hhigh
    · rw [abs_of_nonpos hyi_np]
      rw [abs_of_nonpos hyi_np] at hlip_Δ
      have hhigh : (f i s ξ σ - f i s ξ σi) + lamD * yi ≤ 0 := by
        have := (abs_le.mp hlip_Δ).2; nlinarith
      have hlow : -(|h i s ξ σ - h i s ξ σi| + (lamD + C₅) * (-yi)) ≤
          (f i s ξ σ - f i s ξ σi) + lamD * yi := by
        rw [hΔ_eq]; nlinarith
      rw [abs_of_nonpos hhigh]; linarith
  have hdecomp : rdNemytskiiEval f s x i ξ + lamD * yi =
      ((f i s ξ σ - f i s ξ σi) + lamD * yi) + (h i s ξ σi + k i s ξ (γξ.ofLp i)) := by
    rw [rdNemytskiiEval_apply, hf_eq i s ξ σi]; simp only [σi, Function.update_self]; ring
  have hh1 : |h i s ξ σ| ≤ C₃ * (1 + ‖x - γ‖ + ‖γ‖) := by
    refine (hh_bd i s ξ σ hs).trans ?_
    nlinarith [hσ_norm2]
  have hh2 : |h i s ξ σi| ≤ C₃ * (1 + ‖x - γ‖ + ‖γ‖) := by
    refine (hh_bd i s ξ σi hs).trans ?_
    nlinarith [hσi_norm]
  have hk1 : |k i s ξ (γξ.ofLp i)| ≤ C₄ * (1 + ‖γ‖ ^ m) := by
    refine (hk_bd i s ξ γξ hs).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hγξ_le m) 1) hC₄.le
  rw [hdecomp]
  calc |((f i s ξ σ - f i s ξ σi) + lamD * yi) + (h i s ξ σi + k i s ξ (γξ.ofLp i))|
      ≤ |(f i s ξ σ - f i s ξ σi) + lamD * yi| + |h i s ξ σi| + |k i s ξ (γξ.ofLp i)| := by
        linarith [abs_add_le ((f i s ξ σ - f i s ξ σi) + lamD * yi)
          (h i s ξ σi + k i s ξ (γξ.ofLp i)), abs_add_le (h i s ξ σi) (k i s ξ (γξ.ofLp i))]
    _ ≤ (|h i s ξ σ - h i s ξ σi| + (lamD + C₅) * |yi|) + |h i s ξ σi| + |k i s ξ (γξ.ofLp i)| := by
        linarith [hΔ_damp]
    _ ≤ (|h i s ξ σ| + |h i s ξ σi| + (lamD + C₅) * |yi|) +
          |h i s ξ σi| + |k i s ξ (γξ.ofLp i)| := by
        linarith [abs_sub (h i s ξ σ) (h i s ξ σi)]
    _ ≤ (lamD + C₅) * |yi| + 3 * C₃ * (1 + ‖x - γ‖ + ‖γ‖) + C₄ * (1 + ‖γ‖ ^ m) := by
        linarith [hh1, hh2, hk1]

/-- Exact `lamD`-cancellation Grönwall inequality: if a bounded measurable function `M` on `(0, T]`
satisfies the damped integral inequality with damping rate `lamD > 0` and feedback rate `lamD + K₀`,
then `lamD` cancels completely and `M(t) ≤ e^{K₀ t} A₀ + ((e^{K₀ t} - 1) / K₀) A₁`. -/
theorem damped_gronwall_cancel {T lamD K₀ A₀ A₁ B : ℝ}
    (_hT : 0 < T) (hlamD : 0 < lamD) (hK₀ : 0 < K₀) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hB : 0 ≤ B)
    {M : ℝ → ℝ} (hM_meas : AEStronglyMeasurable M (volume.restrict (Ioc 0 T)))
    (hM_bd : ∀ t ∈ Ioc 0 T, 0 ≤ M t ∧ M t ≤ B)
    (hineq : ∀ t ∈ Ioc 0 T, M t ≤ Real.exp (-lamD * t) * A₀ +
      ∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * ((lamD + K₀) * M s + A₁)) :
    ∀ t ∈ Ioc 0 T, M t ≤ Real.exp (K₀ * t) * A₀ + ((Real.exp (K₀ * t) - 1) / K₀) * A₁ := by
  let y : ℝ → ℝ := fun t ↦ Real.exp (K₀ * t) * A₀ + ((Real.exp (K₀ * t) - 1) / K₀) * A₁
  have hy_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ y t := by
    have h1 : 1 ≤ Real.exp (K₀ * t) := Real.one_le_exp (mul_nonneg hK₀.le ht)
    dsimp [y]; positivity
  have hy_eq (t : ℝ) (ht : 0 < t) :
      Real.exp (lamD * t) * y t = A₀ +
        ∫ s in Ioo 0 t, Real.exp (lamD * s) * ((lamD + K₀) * y s + A₁) := by
    let φ : ℝ → ℝ := fun s ↦
      Real.exp ((lamD + K₀) * s) * A₀ +
        ((Real.exp ((lamD + K₀) * s) - Real.exp (lamD * s)) / K₀) * A₁
    have hφ_eq (s : ℝ) : φ s = Real.exp (lamD * s) * y s := by
      have hexp : Real.exp ((lamD + K₀) * s) = Real.exp (lamD * s) * Real.exp (K₀ * s) := by
        rw [add_mul, Real.exp_add]
      dsimp [φ, y]; rw [hexp]; field_simp [hK₀.ne']
    have hφ_deriv (s : ℝ) : HasDerivAt φ (Real.exp (lamD * s) * ((lamD + K₀) * y s + A₁)) s := by
      have h1 : HasDerivAt (fun s ↦ Real.exp ((lamD + K₀) * s))
          (Real.exp ((lamD + K₀) * s) * (lamD + K₀)) s := by
        simpa using ((hasDerivAt_id' s).const_mul (lamD + K₀)).exp
      have h2 : HasDerivAt (fun s ↦ Real.exp (lamD * s)) (Real.exp (lamD * s) * lamD) s := by
        simpa using ((hasDerivAt_id' s).const_mul lamD).exp
      have h3 := (h1.mul_const A₀).add (((h1.sub h2).div_const K₀).mul_const A₁)
      refine h3.congr_deriv ?_
      have hexp : Real.exp ((lamD + K₀) * s) = Real.exp (lamD * s) * Real.exp (K₀ * s) := by
        rw [add_mul, Real.exp_add]
      dsimp [y]; rw [hexp]; field_simp [hK₀.ne']; ring
    have hint : IntervalIntegrable (fun s ↦ Real.exp (lamD * s) * ((lamD + K₀) * y s + A₁))
        volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s) hint
    rw [intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo] at hftc
    have hφ0 : φ 0 = A₀ := by simp [φ]
    rw [hφ_eq t, hφ0] at hftc
    linarith
  let v : ℝ → ℝ := fun t ↦ max (Real.exp (lamD * t) * (M t - y t)) 0
  set B' : ℝ := Real.exp (lamD * T) * B
  have hB'_nn : 0 ≤ B' := mul_nonneg (Real.exp_nonneg _) hB
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Ioc 0 T)) := by
    have hy_cont : Continuous y := by fun_prop
    exact (((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hM_meas.sub hy_cont.aestronglyMeasurable)).sup aestronglyMeasurable_const)
  have hv_bd (t : ℝ) (ht : t ∈ Ioc 0 T) : 0 ≤ v t ∧ v t ≤ B' := by
    refine ⟨le_max_right _ _, max_le ?_ hB'_nn⟩
    have hMy : M t - y t ≤ B := by linarith [(hM_bd t ht).2, hy_nn t ht.1.le]
    have hexp : Real.exp (lamD * t) ≤ Real.exp (lamD * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlamD.le)
    calc Real.exp (lamD * t) * (M t - y t)
        ≤ Real.exp (lamD * t) * B := mul_le_mul_of_nonneg_left hMy (Real.exp_nonneg _)
      _ ≤ Real.exp (lamD * T) * B := mul_le_mul_of_nonneg_right hexp hB
  have hv_int (t : ℝ) (ht : t ∈ Ioc 0 T) : IntegrableOn v (Ioo 0 t) := by
    have : Fact (volume (Ioo (0 : ℝ) t) < ⊤) := ⟨by simp⟩
    refine Integrable.mono' (integrable_const B')
      (hv_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioc_self.trans
        (Ioc_subset_Ioc_right ht.2)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hv_bd s ⟨hs.1, hs.2.le.trans ht.2⟩).1]
    exact (hv_bd s ⟨hs.1, hs.2.le.trans ht.2⟩).2
  have hv_rec (t : ℝ) (ht : t ∈ Ioc 0 T) : v t ≤ (lamD + K₀) * ∫ s in Ioo 0 t, v s := by
    have hM_int :
        IntegrableOn (fun s ↦ Real.exp (lamD * s) * ((lamD + K₀) * M s + A₁)) (Ioo 0 t) := by
      have : Fact (volume (Ioo (0 : ℝ) t) < ⊤) := ⟨by simp⟩
      refine Integrable.mono' (integrable_const (Real.exp (lamD * T) * ((lamD + K₀) * B + A₁)))
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (((hM_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioc_self.trans
            (Ioc_subset_Ioc_right ht.2)) le_rfl)).const_mul _).add
            aestronglyMeasurable_const)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hnn : 0 ≤ Real.exp (lamD * s) * ((lamD + K₀) * M s + A₁) :=
        mul_nonneg (Real.exp_nonneg _) (by nlinarith [(hM_bd s hs').1])
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs'.2 hlamD.le))
        (by nlinarith [(hM_bd s hs').2]) (by nlinarith [(hM_bd s hs').1]) (Real.exp_nonneg _)
    have hy_int : IntegrableOn (fun s ↦ Real.exp (lamD * s) * ((lamD + K₀) * y s + A₁)) (Ioo 0 t) :=
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc (a := (0 : ℝ)) (b := t)).mono_set
        Ioo_subset_Icc_self
    have hmul : Real.exp (lamD * t) * M t ≤
        A₀ + ∫ s in Ioo 0 t, Real.exp (lamD * s) * ((lamD + K₀) * M s + A₁) := by
      have h1 := mul_le_mul_of_nonneg_left (hineq t ht) (Real.exp_nonneg (lamD * t))
      rw [mul_add, ← mul_assoc, ← Real.exp_add,
        show lamD * t + -lamD * t = 0 by ring, Real.exp_zero,
        one_mul, ← integral_const_mul] at h1
      have heq_int : (∫ s in Ioo 0 t, Real.exp (lamD * t) *
          (Real.exp (-lamD * (t - s)) * ((lamD + K₀) * M s + A₁))) =
          ∫ s in Ioo 0 t, Real.exp (lamD * s) * ((lamD + K₀) * M s + A₁) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rwa [heq_int] at h1
    have hsub : Real.exp (lamD * t) * (M t - y t) ≤ (lamD + K₀) * ∫ s in Ioo 0 t, v s := by
      have h1 : Real.exp (lamD * t) * (M t - y t) ≤
          ∫ s in Ioo 0 t, (lamD + K₀) * (Real.exp (lamD * s) * (M s - y s)) := by
        have hdiff : Real.exp (lamD * t) * (M t - y t) ≤
            (∫ s in Ioo 0 t, Real.exp (lamD * s) * ((lamD + K₀) * M s + A₁)) -
              (∫ s in Ioo 0 t, Real.exp (lamD * s) * ((lamD + K₀) * y s + A₁)) := by
          linarith [hmul, hy_eq t ht.1]
        rw [← integral_sub hM_int hy_int] at hdiff
        refine hdiff.trans_eq (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring)
      refine h1.trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ((hv_int t ht).const_mul (lamD + K₀)) measurableSet_Ioo
        fun s _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have hrew : (fun s ↦ (lamD + K₀) * (Real.exp (lamD * s) * (M s - y s))) =
          fun s ↦ Real.exp (lamD * s) * ((lamD + K₀) * M s + A₁) -
            Real.exp (lamD * s) * ((lamD + K₀) * y s + A₁) := by ext s; ring
      rw [hrew]; exact hM_int.sub hy_int
    have hrhs_nn : 0 ≤ (lamD + K₀) * ∫ s in Ioo 0 t, v s :=
      mul_nonneg (by linarith) (setIntegral_nonneg measurableSet_Ioo
        fun s hs ↦ (hv_bd s ⟨hs.1, hs.2.le.trans ht.2⟩).1)
    exact max_le hsub hrhs_nn
  have hiter (n : ℕ) : ∀ t ∈ Ioc 0 T, v t ≤ B' * ((lamD + K₀) * t) ^ n / (n.factorial : ℝ) := by
    induction n with
    | zero =>
      intro t ht; simpa using (hv_bd t ht).2
    | succ n ih =>
      intro t ht
      have hmono : ∫ s in Ioo 0 t, v s ≤
          ∫ s in Ioo 0 t, B' * ((lamD + K₀) * s) ^ n / (n.factorial : ℝ) :=
        setIntegral_mono_on (hv_int t ht)
          (((Continuous.continuousOn (by fun_prop)).integrableOn_Icc (a := (0 : ℝ))
            (b := t)).mono_set Ioo_subset_Icc_self)
          measurableSet_Ioo fun s hs ↦ ih s ⟨hs.1, hs.2.le.trans ht.2⟩
      have hpow : ∫ s in Ioo 0 t, B' * ((lamD + K₀) * s) ^ n / (n.factorial : ℝ) =
          B' * (lamD + K₀) ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / ((n : ℝ) + 1)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
        have hrew : (fun s : ℝ ↦ B' * ((lamD + K₀) * s) ^ n / (n.factorial : ℝ)) =
            fun s ↦ (B' * (lamD + K₀) ^ n / (n.factorial : ℝ)) * s ^ n := by
          ext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero]
      have hstep := (hv_rec t ht).trans (mul_le_mul_of_nonneg_left (hmono.trans_eq hpow)
        (by linarith))
      refine hstep.trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, pow_succ, pow_succ]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
        (by positivity : (n : ℝ) + 1 ≠ 0)]
  intro t ht
  have htend :
      Tendsto (fun n : ℕ ↦ B' * ((lamD + K₀) * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.summable_pow_div_factorial ((lamD + K₀) * t)).tendsto_atTop_zero.const_mul B'
    simpa [mul_div_assoc] using h1
  have hv_le0 : v t ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend (fun n ↦ hiter n t ht)
  have hdiff_le0 : Real.exp (lamD * t) * (M t - y t) ≤ 0 := (le_max_left _ _).trans hv_le0
  have hMy : M t - y t ≤ 0 := nonpos_of_mul_nonpos_right hdiff_le0 (Real.exp_pos _)
  linarith

/-! ### 2. Heat Kernel Time Continuity, Drift Integral Continuity & Simultaneous Mild Identity -/

private lemma dirichletHeatKernel_bound_of_ge {a t : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (ξ η : unitInterval) :
    |dirichletHeatKernel t ξ η| ≤ ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * a))) ^ k := by
  have ht : 0 < t := ha.trans_le hat
  have hm_sum : Summable (fun k : ℕ ↦ 2 * (Real.exp (-(Real.pi ^ 2 * a))) ^ k) :=
    Summable.mul_left 2 (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith [mul_pos (sq_pos_of_pos Real.pi_pos) ha])))
  have hterm (k : ℕ) :
      ‖Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k ξ * dirichletSineMode k η‖ ≤
        2 * (Real.exp (-(Real.pi ^ 2 * a))) ^ k := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmode : |dirichletSineMode k ξ| * |dirichletSineMode k η| ≤ 2 :=
      (mul_le_mul (abs_dirichletSineMode_le k ξ) (abs_dirichletSineMode_le k η)
        (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
    have hexp : Real.exp (-dirichletEigenvalue k * t) ≤ (Real.exp (-(Real.pi ^ 2 * a))) ^ k := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
      have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : Real.pi ^ 2 * a * (k : ℝ) ≤ Real.pi ^ 2 * t * ((k : ℝ) + 1) ^ 2 := by
        have hpa : 0 ≤ Real.pi ^ 2 * a := mul_nonneg (sq_nonneg Real.pi) ha.le
        have hpt : Real.pi ^ 2 * a ≤ Real.pi ^ 2 * t :=
          mul_le_mul_of_nonneg_left hat (sq_nonneg Real.pi)
        exact (mul_le_mul_of_nonneg_left hk hpa).trans
          (mul_le_mul_of_nonneg_right hpt (by positivity))
      linarith
    calc Real.exp (-dirichletEigenvalue k * t) * |dirichletSineMode k ξ| * |dirichletSineMode k η|
        = Real.exp (-dirichletEigenvalue k * t) *
            (|dirichletSineMode k ξ| * |dirichletSineMode k η|) := by ring
      _ ≤ (Real.exp (-(Real.pi ^ 2 * a))) ^ k * 2 :=
          mul_le_mul hexp hmode (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = 2 * (Real.exp (-(Real.pi ^ 2 * a))) ^ k := by ring
  rw [dirichletHeatKernel_def, ← Real.norm_eq_abs]
  exact norm_tsum_le_tsum_norm (hm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) |>.trans
    (Summable.tsum_le_tsum hterm (hm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hm_sum)

private lemma continuousOn_dirichletHeatKernel_time (ξ η : unitInterval) :
    ContinuousOn (fun t : ℝ ↦ dirichletHeatKernel t ξ η) (Ioi 0) := by
  intro t₀ ht₀
  obtain ⟨a, ha0, hat₀⟩ : ∃ a : ℝ, 0 < a ∧ a < t₀ := ⟨t₀ / 2, half_pos ht₀, half_lt_self ht₀⟩
  have hm_sum : Summable (fun k : ℕ ↦ 2 * (Real.exp (-(Real.pi ^ 2 * a))) ^ k) :=
    Summable.mul_left 2 (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith [mul_pos (sq_pos_of_pos Real.pi_pos) ha0])))
  have hcont : ContinuousOn (fun t : ℝ ↦ dirichletHeatKernel t ξ η) (Ici a) := by
    simp_rw [dirichletHeatKernel_def]
    refine continuousOn_tsum (fun k ↦ by fun_prop) hm_sum fun k t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmode : |dirichletSineMode k ξ| * |dirichletSineMode k η| ≤ 2 :=
      (mul_le_mul (abs_dirichletSineMode_le k ξ) (abs_dirichletSineMode_le k η)
        (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
    have hexp : Real.exp (-dirichletEigenvalue k * t) ≤ (Real.exp (-(Real.pi ^ 2 * a))) ^ k := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
      have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hpa : 0 ≤ Real.pi ^ 2 * a := mul_nonneg (sq_nonneg Real.pi) ha0.le
      have hpt : Real.pi ^ 2 * a ≤ Real.pi ^ 2 * t :=
        mul_le_mul_of_nonneg_left ht (sq_nonneg Real.pi)
      have := (mul_le_mul_of_nonneg_left hk hpa).trans
        (mul_le_mul_of_nonneg_right hpt (by positivity))
      linarith
    calc Real.exp (-dirichletEigenvalue k * t) * |dirichletSineMode k ξ| * |dirichletSineMode k η|
        = Real.exp (-dirichletEigenvalue k * t) *
            (|dirichletSineMode k ξ| * |dirichletSineMode k η|) := by ring
      _ ≤ (Real.exp (-(Real.pi ^ 2 * a))) ^ k * 2 :=
          mul_le_mul hexp hmode (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = 2 * (Real.exp (-(Real.pi ^ 2 * a))) ^ k := by ring
  exact (hcont.continuousAt (Ici_mem_nhds hat₀)).continuousWithinAt

private lemma measurable_dirichletHeatKernel :
    Measurable (fun q : ℝ × unitInterval × unitInterval ↦ dirichletHeatKernel q.1 q.2.1 q.2.2) := by
  simp_rw [dirichletHeatKernel_def]
  refine Measurable.tsum fun k ↦ ?_
  exact ((Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_fst)).mul
    ((continuous_dirichletSineMode k).measurable.comp
      (measurable_fst.comp measurable_snd))).mul
    ((continuous_dirichletSineMode k).measurable.comp (measurable_snd.comp measurable_snd))

/-- Continuity of the Duhamel drift integral `t ↦ ∫_0^t ∫_0^1 G_D(t - s, ξ, η) F(s, η) dη ds` on
`(0, T]` for any jointly measurable, bounded forcing `F : ℝ → ℝ → ℝ`. -/
theorem continuousOn_duhamelDriftIntegral {T M : ℝ} (_hT : 0 < T) (hM : 0 ≤ M)
    (ξ : unitInterval) {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Ioo 0 T, ∀ η ∈ Ioo (0 : ℝ) 1, |F s η| ≤ M) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel (t - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η) (Ioc 0 T) := by
  let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hcont_p : Continuous p := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  let I : ℝ → ℝ → ℝ := fun t s ↦
    ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (p η) * F s η
  have hI_bd (t s : ℝ) (hts : s < t) (hs0 : 0 < s) (hsT : s < T) : |I t s| ≤ M := by
    have hK_cont : Continuous fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) :=
      (continuous_dirichletHeatKernel_of_pos (sub_pos.mpr hts)).comp
        (continuous_const.prodMk hcont_p)
    have hK_int : IntegrableOn (fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) * M)
        (Ioo (0 : ℝ) 1) :=
      ((hK_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
        Ioo_subset_Icc_self).mul_const M
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hK_int ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (rdDirichletHeatKernel_nonneg (sub_pos.mpr hts) ξ (p η))]
      exact mul_le_mul_of_nonneg_left (hF_bd s ⟨hs0, hsT⟩ η hη)
        (rdDirichletHeatKernel_nonneg (sub_pos.mpr hts) ξ (p η))
    · rw [integral_mul_const]
      exact mul_le_of_le_one_left hM (integral_rdDirichletHeatKernel_le_one (sub_pos.mpr hts) ξ)
  have hI_meas (t : ℝ) (ht0 : 0 < t) : Measurable (fun s : ℝ ↦ I t s) := by
    have hK_all : Measurable (fun q : ℝ × ℝ ↦ dirichletHeatKernel (t - q.1) ξ (p q.2)) :=
      measurable_dirichletHeatKernel.comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.prodMk (hcont_p.measurable.comp measurable_snd)))
    exact ((hK_all.mul hF_meas).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable
  have hI_intOn (t : ℝ) (ht : t ∈ Ioc 0 T) : IntegrableOn (I t) (Ioo 0 t) := by
    have : Fact (volume (Ioo (0 : ℝ) t) < ⊤) := ⟨by simp⟩
    refine Integrable.mono' (integrable_const M) (hI_meas t ht.1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]; exact hI_bd t s hs.2 hs.1 (hs.2.trans_le ht.2)
  intro t₀ ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let δ : ℝ := min (t₀ / 2) (ε / (12 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos ht₀.1) (by positivity)
  have hδ_lt : δ < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀.1)
  have hMδ : M * δ ≤ ε / 12 := by
    have h1 : δ ≤ ε / (12 * (M + 1)) := min_le_right _ _
    have h2 : M * δ ≤ M * (ε / (12 * (M + 1))) := mul_le_mul_of_nonneg_left h1 hM
    have h3 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc M * δ ≤ M * (ε / (12 * (M + 1))) := h2
      _ = (M / (M + 1)) * (ε / 12) := by field_simp
      _ ≤ 1 * (ε / 12) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ε / 12 := one_mul _
  -- Continuity of the truncated integral `t ↦ ∫ s in Ioo 0 (t₀ - δ), I t s` at `t₀`.
  have htrunc_cont : ContinuousAt (fun t : ℝ ↦ ∫ s in Ioo 0 (t₀ - δ), I t s) t₀ := by
    have : Fact (volume (Ioo (0 : ℝ) (t₀ - δ)) < ⊤) := ⟨by simp⟩
    let a : ℝ := δ / 2
    have ha_pos : 0 < a := half_pos hδ_pos
    let K_bd : ℝ := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * a))) ^ k
    have hinner_cont (s : ℝ) (hs : s ∈ Ioo 0 (t₀ - δ)) : ContinuousAt (fun t ↦ I t s) t₀ := by
      have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
      refine continuousAt_of_dominated (bound := fun _ ↦ K_bd * M)
        (Eventually.of_forall fun t ↦ ?_) ?_ (integrable_const _) ?_
      · have hKη : Measurable fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) :=
          measurable_dirichletHeatKernel.comp
            (measurable_const.prodMk (measurable_const.prodMk hcont_p.measurable))
        exact (hKη.mul
          (hF_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ_pos)] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
        have hts : a ≤ t - s := by
          rw [Metric.mem_ball, Real.dist_eq] at ht; dsimp [a]; linarith [(abs_lt.mp ht).1, hs.2]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (dirichletHeatKernel_bound_of_ge ha_pos hts ξ (p η))
          (hF_bd s ⟨hs.1, hs.2.trans (by linarith [ht₀.2])⟩ η hη) (abs_nonneg _)
          (tsum_nonneg fun _ ↦ by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with η _
        have hts₀ : 0 < t₀ - s := by linarith [hs.2]
        exact (((continuousOn_dirichletHeatKernel_time ξ (p η)).continuousAt
          (Ioi_mem_nhds hts₀)).comp (f := fun r : ℝ ↦ r - s)
          (continuousAt_id.sub continuousAt_const)).mul_const _
    refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ_pos)] with t ht
      have ht_pos : 0 < t := by
        rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [(abs_lt.mp ht).1, hδ_lt]
      exact (hI_meas t ht_pos).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ_pos)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : s < t := by
        rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [(abs_lt.mp ht).1, hs.2]
      rw [Real.norm_eq_abs]
      exact hI_bd t s hts hs.1 (hs.2.trans (by linarith [ht₀.2]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hinner_cont s hs
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp htrunc_cont (ε / 3) (by positivity)
  refine ⟨min δ₁ (δ / 2), lt_min hδ₁_pos (half_pos hδ_pos), fun t ht_mem ht_dist ↦ ?_⟩
  have ht_d1 : dist t t₀ < δ₁ := ht_dist.trans_le (min_le_left _ _)
  have ht_d2 : |t - t₀| < δ / 2 := by
    simpa [Real.dist_eq] using ht_dist.trans_le (min_le_right _ _)
  have hsplit (u : ℝ) (hu : u ∈ Ioc 0 T) (hu_gt : t₀ - δ < u) :
      ∫ s in Ioo 0 u, I u s =
        (∫ s in Ioo 0 (t₀ - δ), I u s) + ∫ s in Ioo (t₀ - δ) u, I u s := by
    have hsub1 : Ioo 0 (t₀ - δ) ⊆ Ioo 0 u := Ioo_subset_Ioo_right hu_gt.le
    have hsub2 : Ico (t₀ - δ) u ⊆ Ioo 0 u := fun s hs ↦ ⟨by linarith [hδ_lt, hs.1], hs.2⟩
    have hunion : Ioo 0 (t₀ - δ) ∪ Ico (t₀ - δ) u = Ioo 0 u :=
      Ioo_union_Ico_eq_Ioo (sub_pos.mpr hδ_lt) hu_gt.le
    have hdisj : Disjoint (Ioo 0 (t₀ - δ)) (Ico (t₀ - δ) u) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico
      ((hI_intOn u hu).mono_set hsub1) ((hI_intOn u hu).mono_set hsub2),
      setIntegral_congr_set Ioo_ae_eq_Ico.symm]
  have htail (u : ℝ) (hu : u ∈ Ioc 0 T) (hu_gt : t₀ - δ < u) :
      |∫ s in Ioo (t₀ - δ) u, I u s| ≤ M * (u - (t₀ - δ)) := by
    have : Fact (volume (Ioo (t₀ - δ) u) < ⊤) := ⟨by simp⟩
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const M) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]
      exact hI_bd u s hs.2 (by linarith [hδ_lt, hs.1]) (hs.2.trans_le hu.2)
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hu_gt.le), mul_comm]
  have ht_gt : t₀ - δ < t := by linarith [(abs_lt.mp ht_d2).1]
  have ht₀_gt : t₀ - δ < t₀ := by linarith
  rw [Real.dist_eq, hsplit t ht_mem ht_gt, hsplit t₀ ht₀ ht₀_gt]
  have h1 : |(∫ s in Ioo 0 (t₀ - δ), I t s) - ∫ s in Ioo 0 (t₀ - δ), I t₀ s| < ε / 3 := by
    simpa [Real.dist_eq] using hδ₁ ht_d1
  have h2 : |∫ s in Ioo (t₀ - δ) t, I t s| ≤ 3 / 2 * (M * δ) := by
    refine (htail t ht_mem ht_gt).trans ?_
    have : t - (t₀ - δ) ≤ 3 / 2 * δ := by linarith [(abs_lt.mp ht_d2).2]
    nlinarith
  have h3 : |∫ s in Ioo (t₀ - δ) t₀, I t₀ s| ≤ M * δ := by
    simpa using htail t₀ ht₀ ht₀_gt
  have htri : |((∫ s in Ioo 0 (t₀ - δ), I t s) + ∫ s in Ioo (t₀ - δ) t, I t s) -
      ((∫ s in Ioo 0 (t₀ - δ), I t₀ s) + ∫ s in Ioo (t₀ - δ) t₀, I t₀ s)| ≤
      |(∫ s in Ioo 0 (t₀ - δ), I t s) - ∫ s in Ioo 0 (t₀ - δ), I t₀ s| +
        |∫ s in Ioo (t₀ - δ) t, I t s| + |∫ s in Ioo (t₀ - δ) t₀, I t₀ s| := by
    have heq : ((∫ s in Ioo 0 (t₀ - δ), I t s) + ∫ s in Ioo (t₀ - δ) t, I t s) -
        ((∫ s in Ioo 0 (t₀ - δ), I t₀ s) + ∫ s in Ioo (t₀ - δ) t₀, I t₀ s) =
        ((∫ s in Ioo 0 (t₀ - δ), I t s) - ∫ s in Ioo 0 (t₀ - δ), I t₀ s) +
        ((∫ s in Ioo (t₀ - δ) t, I t s) - ∫ s in Ioo (t₀ - δ) t₀, I t₀ s) := by ring
    rw [heq]
    linarith [abs_add_le ((∫ s in Ioo 0 (t₀ - δ), I t s) - ∫ s in Ioo 0 (t₀ - δ), I t₀ s)
        ((∫ s in Ioo (t₀ - δ) t, I t s) - ∫ s in Ioo (t₀ - δ) t₀, I t₀ s),
      abs_sub (∫ s in Ioo (t₀ - δ) t, I t s) (∫ s in Ioo (t₀ - δ) t₀, I t₀ s)]
  linarith

/-! ### 3. Damped Variation-of-Constants Identity -/

/-- Exact exponentially damped variation-of-constants identity for any bounded mild solution path
`Y(t, ξ) = (S_D(t) x₀)(ξ) + ∫_0^t ∫_0^1 G_D(t - s, ξ, η) F(s, η) dη ds` on `(0, T]`. -/
theorem damped_mild_variation_of_constants {T lamD M : ℝ}
    (_hT : 0 < T) (hlamD : 0 < lamD) (hM : 0 ≤ M)
    {x₀_i : C(unitInterval, ℝ)} {F Y : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Ioo 0 T, ∀ η ∈ Ioo (0 : ℝ) 1, |F s η| ≤ M)
    (hY_eq : ∀ t ∈ Ioc 0 T, ∀ ξ : unitInterval,
      Y t (ξ : ℝ) = (∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            x₀_i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) +
        ∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η)
    (t : ℝ) (ht : t ∈ Ioc 0 T) (ξ : unitInterval) :
    Y t (ξ : ℝ) = Real.exp (-lamD * t) * (∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          x₀_i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) +
      ∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          (F s η + lamD * Y s η) := by
  let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hcont_p : Continuous p := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have : Fact (volume (Ioo (0 : ℝ) t) < ⊤) := ⟨by simp⟩
  let S : ℝ → unitInterval → ℝ := fun r ζ ↦
    ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel r ζ (p η) * x₀_i (p η)
  let J : ℝ → unitInterval → ℝ := fun r ζ ↦
    ∫ u in Ioo 0 r, ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (r - u) ζ (p η) * F u η
  have hK_meas_all (a : ℝ) :
      Measurable (fun q : ℝ × ℝ ↦ dirichletHeatKernel a (p q.1) (p q.2)) :=
    measurable_dirichletHeatKernel.comp
      (measurable_const.prodMk
        ((hcont_p.measurable.comp measurable_fst).prodMk
          (hcont_p.measurable.comp measurable_snd)))
  -- Step 1: Semigroup action on the initial datum `S`.
  have hS_semi (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (p η) * S s (p η) = S t ξ := by
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hcont2 : Continuous (fun q : ℝ × ℝ ↦
        dirichletHeatKernel (t - s) ξ (p q.1) *
          (dirichletHeatKernel s (p q.1) (p q.2) * x₀_i (p q.2))) :=
      ((continuous_dirichletHeatKernel_of_pos hts).comp
        (continuous_const.prodMk (hcont_p.comp continuous_fst))).mul
        (((continuous_dirichletHeatKernel_of_pos hs.1).comp
          ((hcont_p.comp continuous_fst).prodMk (hcont_p.comp continuous_snd))).mul
          (x₀_i.continuous.comp (hcont_p.comp continuous_snd)))
    have hint_prod : Integrable (fun q : ℝ × ℝ ↦
        dirichletHeatKernel (t - s) ξ (p q.1) *
          (dirichletHeatKernel s (p q.1) (p q.2) * x₀_i (p q.2)))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have hrect := hcont2.continuousOn.integrableOn_compact (μ := volume.prod volume)
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      rw [IntegrableOn, ← Measure.prod_restrict] at hrect
      exact hrect.mono_measure (Measure.prod_mono
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
    calc ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (p η) * S s (p η)
        = ∫ η in Ioo (0 : ℝ) 1, ∫ ζ in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (t - s) ξ (p η) *
              (dirichletHeatKernel s (p η) (p ζ) * x₀_i (p ζ)) :=
          setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by
            dsimp [S]; rw [integral_const_mul]
      _ = ∫ ζ in Ioo (0 : ℝ) 1, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (t - s) ξ (p η) *
              (dirichletHeatKernel s (p η) (p ζ) * x₀_i (p ζ)) :=
          integral_integral_swap hint_prod
      _ = S t ξ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ ?_
          have hrew : (fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) *
              (dirichletHeatKernel s (p η) (p ζ) * x₀_i (p ζ))) =
              fun η ↦ (dirichletHeatKernel (t - s) ξ (p η) *
                dirichletHeatKernel s (p η) (p ζ)) * x₀_i (p ζ) := by ext η; ring
          rw [hrew, integral_mul_const, dirichletHeatKernel_semigroup hts hs.1 ξ (p ζ)]
          simp [sub_add_cancel]
  -- Step 2: Semigroup action on the Duhamel drift integral `J`.
  have hJ_semi (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (p η) * J s (p η) =
        ∫ u in Ioo 0 s, ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - u) ξ (p ζ) * F u ζ := by
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have : Fact (volume (Ioo (0 : ℝ) s) < ⊤) := ⟨by simp⟩
    let K_s : ℝ := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * (t - s)))) ^ k
    have hKs_nn : 0 ≤ K_s := tsum_nonneg fun _ ↦ by positivity
    have hKts_bd (η : ℝ) : dirichletHeatKernel (t - s) ξ (p η) ≤ K_s :=
      (le_abs_self _).trans (dirichletHeatKernel_bound_of_ge hts le_rfl ξ (p η))
    have hKts_nn (η : ℝ) : 0 ≤ dirichletHeatKernel (t - s) ξ (p η) :=
      rdDirichletHeatKernel_nonneg hts ξ (p η)
    -- Inner Fubini for fixed `u ∈ Ioo 0 s`: swap `η` and `ζ`.
    have hinner_swap (u : ℝ) (hu : u ∈ Ioo 0 s) :
        ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (p η) *
          (∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (s - u) (p η) (p ζ) * F u ζ) =
        ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - u) ξ (p ζ) * F u ζ := by
      have hsu : 0 < s - u := sub_pos.mpr hu.2
      let K_su : ℝ := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * (s - u)))) ^ k
      have hint_ηζ : Integrable (fun q : ℝ × ℝ ↦
          dirichletHeatKernel (t - s) ξ (p q.1) *
            (dirichletHeatKernel (s - u) (p q.1) (p q.2) * F u q.2))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
        have hmeas : Measurable (fun q : ℝ × ℝ ↦
            dirichletHeatKernel (t - s) ξ (p q.1) *
              (dirichletHeatKernel (s - u) (p q.1) (p q.2) * F u q.2)) :=
          (((continuous_dirichletHeatKernel_of_pos hts).comp
            (continuous_const.prodMk (hcont_p.comp continuous_fst))).measurable).mul
            ((hK_meas_all (s - u)).mul (hF_meas.comp (measurable_const.prodMk measurable_snd)))
        refine Integrable.mono' (integrable_const (K_s * (K_su * M))) hmeas.aestronglyMeasurable ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
          with ⟨η, ζ⟩ ⟨_, hζ⟩
        have hKsu_nn : 0 ≤ K_su := tsum_nonneg fun _ ↦ by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hKts_nn η),
          abs_of_nonneg (rdDirichletHeatKernel_nonneg hsu (p η) (p ζ))]
        refine mul_le_mul (hKts_bd η) (mul_le_mul
          ((le_abs_self _).trans (dirichletHeatKernel_bound_of_ge hsu le_rfl (p η) (p ζ)))
          (hF_bd u ⟨hu.1, hu.2.trans (hs.2.trans_le ht.2)⟩ ζ hζ) (abs_nonneg _) hKsu_nn)
          (mul_nonneg (rdDirichletHeatKernel_nonneg hsu (p η) (p ζ)) (abs_nonneg _)) hKs_nn
      calc ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (p η) *
              (∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (s - u) (p η) (p ζ) * F u ζ)
          = ∫ η in Ioo (0 : ℝ) 1, ∫ ζ in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (t - s) ξ (p η) *
                (dirichletHeatKernel (s - u) (p η) (p ζ) * F u ζ) :=
            setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by rw [integral_const_mul]
        _ = ∫ ζ in Ioo (0 : ℝ) 1, ∫ η in Ioo (0 : ℝ) 1,
              dirichletHeatKernel (t - s) ξ (p η) *
                (dirichletHeatKernel (s - u) (p η) (p ζ) * F u ζ) :=
            integral_integral_swap hint_ηζ
        _ = ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - u) ξ (p ζ) * F u ζ := by
            refine setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ ?_
            have hrew : (fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) *
                (dirichletHeatKernel (s - u) (p η) (p ζ) * F u ζ)) =
                fun η ↦ (dirichletHeatKernel (t - s) ξ (p η) *
                  dirichletHeatKernel (s - u) (p η) (p ζ)) * F u ζ := by ext η; ring
            rw [hrew, integral_mul_const, dirichletHeatKernel_semigroup hts hsu ξ (p ζ)]
            congr 2; ring
    -- Outer Fubini: swap `η ∈ Ioo 0 1` and `u ∈ Ioo 0 s`.
    let g : ℝ × ℝ → ℝ := fun q ↦ dirichletHeatKernel (t - s) ξ (p q.1) *
      ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (s - q.2) (p q.1) (p ζ) * F q.2 ζ
    have hg_meas : Measurable g := by
      have hK3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
          dirichletHeatKernel (s - q.1.2) (p q.1.1) (p q.2)) :=
        measurable_dirichletHeatKernel.comp
          ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
            ((hcont_p.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
              (hcont_p.measurable.comp measurable_snd)))
      have hF3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.2 q.2) :=
        hF_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (((continuous_dirichletHeatKernel_of_pos hts).comp
        (continuous_const.prodMk (hcont_p.comp continuous_fst))).measurable).mul
        (((hK3.mul hF3).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable)
    have hg_int : Integrable g
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) s))) := by
      refine Integrable.mono' (integrable_const (K_s * M)) hg_meas.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
        with ⟨η, u⟩ ⟨_, hu⟩
      have hsu : 0 < s - u := sub_pos.mpr hu.2
      have hinner_le :
          |∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (s - u) (p η) (p ζ) * F u ζ| ≤ M := by
        have hK_int : IntegrableOn (fun ζ : ℝ ↦ dirichletHeatKernel (s - u) (p η) (p ζ) * M)
            (Ioo (0 : ℝ) 1) :=
          ((((continuous_dirichletHeatKernel_of_pos hsu).comp
            (continuous_const.prodMk hcont_p)).continuousOn.integrableOn_Icc (a := (0 : ℝ))
            (b := 1)).mono_set Ioo_subset_Icc_self).mul_const M
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le hK_int ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (rdDirichletHeatKernel_nonneg hsu (p η) (p ζ))]
          exact mul_le_mul_of_nonneg_left (hF_bd u ⟨hu.1, hu.2.trans (hs.2.trans_le ht.2)⟩ ζ hζ)
            (rdDirichletHeatKernel_nonneg hsu (p η) (p ζ))
        · rw [integral_mul_const]
          exact mul_le_of_le_one_left hM (integral_rdDirichletHeatKernel_le_one hsu (p η))
      dsimp [g]; rw [abs_mul, abs_of_nonneg (hKts_nn η)]
      exact mul_le_mul (hKts_bd η) hinner_le (abs_nonneg _) hKs_nn
    calc ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (p η) * J s (p η)
        = ∫ η in Ioo (0 : ℝ) 1, ∫ u in Ioo 0 s, g (η, u) :=
          setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by dsimp [J, g]; rw [integral_const_mul]
      _ = ∫ u in Ioo 0 s, ∫ η in Ioo (0 : ℝ) 1, g (η, u) := integral_integral_swap hg_int
      _ = ∫ u in Ioo 0 s, ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - u) ξ (p ζ) * F u ζ :=
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hinner_swap u hu
  -- Step 3: Evaluate the inner `η`-integral using `hY_eq`, `hS_semi`, `hJ_semi`.
  let G_inner : ℝ → ℝ := fun u ↦ ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - u) ξ (p ζ) * F u ζ
  have hG_meas : Measurable G_inner := by
    have hK_all : Measurable (fun q : ℝ × ℝ ↦ dirichletHeatKernel (t - q.1) ξ (p q.2)) :=
      measurable_dirichletHeatKernel.comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.prodMk (hcont_p.measurable.comp measurable_snd)))
    exact ((hK_all.mul hF_meas).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable
  have hG_bd (u : ℝ) (hu : u ∈ Ioo 0 t) : |G_inner u| ≤ M := by
    have htu : 0 < t - u := sub_pos.mpr hu.2
    have hK_int : IntegrableOn (fun ζ : ℝ ↦ dirichletHeatKernel (t - u) ξ (p ζ) * M)
        (Ioo (0 : ℝ) 1) :=
      ((((continuous_dirichletHeatKernel_of_pos htu).comp
        (continuous_const.prodMk hcont_p)).continuousOn.integrableOn_Icc (a := (0 : ℝ))
        (b := 1)).mono_set Ioo_subset_Icc_self).mul_const M
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hK_int ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rdDirichletHeatKernel_nonneg htu ξ (p ζ))]
      exact mul_le_mul_of_nonneg_left (hF_bd u ⟨hu.1, hu.2.trans_le ht.2⟩ ζ hζ)
        (rdDirichletHeatKernel_nonneg htu ξ (p ζ))
    · rw [integral_mul_const]
      exact mul_le_of_le_one_left hM (integral_rdDirichletHeatKernel_le_one htu ξ)
  have hG_int : IntegrableOn G_inner (Ioo 0 t) := by
    refine Integrable.mono' (integrable_const M) hG_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs]; exact hG_bd u hu
  have hinner_split (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (p η) * (F s η + lamD * Y s η) =
        G_inner s + lamD * S t ξ + lamD * ∫ u in Ioo 0 s, G_inner u := by
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hK_cont : Continuous fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) :=
      (continuous_dirichletHeatKernel_of_pos hts).comp (continuous_const.prodMk hcont_p)
    have hF_int : IntegrableOn (fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) * F s η)
        (Ioo (0 : ℝ) 1) := by
      refine Integrable.mono'
        (((hK_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
          Ioo_subset_Icc_self).mul_const M)
        (hK_cont.measurable.mul
          (hF_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rdDirichletHeatKernel_nonneg hts ξ (p η))]
      exact mul_le_mul_of_nonneg_left (hF_bd s ⟨hs.1, hs.2.trans_le ht.2⟩ η hη)
        (rdDirichletHeatKernel_nonneg hts ξ (p η))
    have hS_int : IntegrableOn (fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) * S s (p η))
        (Ioo (0 : ℝ) 1) := by
      have hS_cont : Continuous (fun η : ℝ ↦ S s (p η)) := by
        have h2 : Continuous (fun ζ : unitInterval ↦ S s ζ) := by
          have : Continuous (rdHeatSemigroup 1 s (WithLp.toLp 2 fun _ ↦ x₀_i) 0) :=
            continuous_rdHeatSemigroup 1 s _ 0
          exact this.congr fun ζ ↦ by simp [rdHeatSemigroup_def, hs.1, S, p]
        exact h2.comp hcont_p
      exact ((hK_cont.mul hS_cont).continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
        Ioo_subset_Icc_self
    have hJ_int : IntegrableOn (fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p η) * J s (p η))
        (Ioo (0 : ℝ) 1) := by
      have hJ_meas : Measurable (fun η : ℝ ↦ J s (p η)) := by
        have hK3' : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
            dirichletHeatKernel (s - q.1.2) (p q.1.1) (p q.2)) :=
          measurable_dirichletHeatKernel.comp
            ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
              ((hcont_p.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
                (hcont_p.measurable.comp measurable_snd)))
        have hF3' : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.2 q.2) :=
          hF_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        exact ((((hK3'.mul hF3').stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Ioo (0 : ℝ) 1))).integral_prod_right'
          (ν := volume.restrict (Ioo (0 : ℝ) s)))).measurable
      refine Integrable.mono'
        (((hK_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
          Ioo_subset_Icc_self).mul_const (M * s))
        (hK_cont.measurable.mul hJ_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with η _
      have hJ_bd : |J s (p η)| ≤ M * s := by
        have : Fact (volume (Ioo (0 : ℝ) s) < ⊤) := ⟨by simp⟩
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le (integrable_const M) ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hsu : 0 < s - u := sub_pos.mpr hu.2
          have hK_int2 : IntegrableOn (fun ζ : ℝ ↦ dirichletHeatKernel (s - u) (p η) (p ζ) * M)
              (Ioo (0 : ℝ) 1) :=
            ((((continuous_dirichletHeatKernel_of_pos hsu).comp
              (continuous_const.prodMk hcont_p)).continuousOn.integrableOn_Icc (a := (0 : ℝ))
              (b := 1)).mono_set Ioo_subset_Icc_self).mul_const M
          refine (norm_integral_le_of_norm_le hK_int2 ?_).trans ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (rdDirichletHeatKernel_nonneg hsu (p η) (p ζ))]
            exact mul_le_mul_of_nonneg_left
              (hF_bd u ⟨hu.1, hu.2.trans (hs.2.trans_le ht.2)⟩ ζ hζ)
              (rdDirichletHeatKernel_nonneg hsu (p η) (p ζ))
          · rw [integral_mul_const]
            exact mul_le_of_le_one_left hM (integral_rdDirichletHeatKernel_le_one hsu (p η))
        · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hs.1.le, mul_comm]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rdDirichletHeatKernel_nonneg hts ξ (p η))]
      exact mul_le_mul_of_nonneg_left hJ_bd (rdDirichletHeatKernel_nonneg hts ξ (p η))
    have hcongr : ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) ξ (p η) * (F s η + lamD * Y s η) =
        ∫ η in Ioo (0 : ℝ) 1,
          (dirichletHeatKernel (t - s) ξ (p η) * F s η +
            lamD * (dirichletHeatKernel (t - s) ξ (p η) * S s (p η)) +
            lamD * (dirichletHeatKernel (t - s) ξ (p η) * J s (p η))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ ?_
      have hp_eq : (p η : ℝ) = η :=
        congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hη.1.le, hη.2.le⟩)
      have hYs : Y s η = S s (p η) + J s (p η) := by
        simpa [hp_eq, S, J] using hY_eq s ⟨hs.1, hs.2.le.trans ht.2⟩ (p η)
      rw [hYs]; ring
    have hFS : IntegrableOn (fun η ↦ dirichletHeatKernel (t - s) ξ (p η) * F s η +
        lamD * (dirichletHeatKernel (t - s) ξ (p η) * S s (p η))) (Ioo (0 : ℝ) 1) :=
      hF_int.add (hS_int.const_mul lamD)
    rw [hcongr, integral_add hFS (hJ_int.const_mul lamD),
      integral_add hF_int (hS_int.const_mul lamD), integral_const_mul, integral_const_mul,
      hS_semi s hs, hJ_semi s hs]
  -- Step 4: Integrate `s` over `Ioo 0 t`, swap `(s, u)` on the triangle `{0 < u < s < t}`, cancel!
  have hexp_int (u : ℝ) (hu : u ∈ Icc 0 t) :
      ∫ s in Ioo u t, Real.exp (-lamD * (t - s)) * lamD = 1 - Real.exp (-lamD * (t - u)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2]
    have hderiv (s : ℝ) : HasDerivAt (fun r ↦ Real.exp (-lamD * (t - r)))
        (Real.exp (-lamD * (t - s)) * lamD) s := by
      have h1 : HasDerivAt (fun r ↦ -lamD * (t - r)) lamD s := by
        have := ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul (-lamD)
        exact this.congr_deriv (by ring)
      exact h1.exp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (Continuous.intervalIntegrable (by fun_prop) u t)
    simpa using hftc
  have htri_swap :
      ∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * (lamD * ∫ u in Ioo 0 s, G_inner u) =
      ∫ u in Ioo 0 t, (1 - Real.exp (-lamD * (t - u))) * G_inner u := by
    let φ : ℝ × ℝ → ℝ := fun q ↦
      if q.2 < q.1 then Real.exp (-lamD * (t - q.1)) * lamD * G_inner q.2 else 0
    have hφ_meas : Measurable φ :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        ((Continuous.measurable (by fun_prop)).mul (hG_meas.comp measurable_snd)) measurable_const
    have hφ_int : Integrable φ
        ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioo (0 : ℝ) t))) := by
      refine Integrable.mono' (integrable_const (lamD * M)) hφ_meas.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
        with ⟨s, u⟩ ⟨hs, hu⟩
      dsimp [φ]; split_ifs
      · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hlamD]
        have hexp : Real.exp (-lamD * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        calc Real.exp (-lamD * (t - s)) * lamD * |G_inner u|
            ≤ 1 * lamD * M := mul_le_mul (mul_le_mul_of_nonneg_right hexp hlamD.le)
              (hG_bd u hu) (abs_nonneg _) (by positivity)
          _ = lamD * M := by ring
      · rw [abs_zero]; exact mul_nonneg hlamD.le hM
    have hlhs : ∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * (lamD * ∫ u in Ioo 0 s, G_inner u) =
        ∫ s in Ioo 0 t, ∫ u in Ioo 0 t, φ (s, u) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [← mul_assoc, ← integral_const_mul]
      have hset : ∫ u in Ioo 0 t, φ (s, u) = ∫ u in Ioo 0 s, φ (s, u) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Ioo 0 s
        · have hu' : u ∈ Ioo 0 t := ⟨hu.1, hu.2.trans hs.2⟩
          simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        · by_cases hu' : u ∈ Ioo 0 t
          · have hge : ¬ u < s := fun hlt ↦ hu ⟨hu'.1, hlt⟩
            simp [Set.indicator_of_mem hu', φ, hge]
          · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
      rw [hset]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      simp [φ, hu.2]
    have hrhs : ∫ u in Ioo 0 t, ∫ s in Ioo 0 t, φ (s, u) =
        ∫ u in Ioo 0 t, (1 - Real.exp (-lamD * (t - u))) * G_inner u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hset : ∫ s in Ioo 0 t, φ (s, u) = ∫ s in Ioo u t, φ (s, u) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo u t
        · have hs' : s ∈ Ioo 0 t := ⟨hu.1.trans hs.1, hs.2⟩
          simp [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
        · by_cases hs' : s ∈ Ioo 0 t
          · have hle : ¬ u < s := fun hlt ↦ hs ⟨hlt, hs'.2⟩
            simp [Set.indicator_of_mem hs', φ, hle]
          · simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
      rw [hset]
      calc ∫ s in Ioo u t, φ (s, u)
          = ∫ s in Ioo u t, (Real.exp (-lamD * (t - s)) * lamD) * G_inner u :=
            setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [φ, hs.1]
        _ = (∫ s in Ioo u t, Real.exp (-lamD * (t - s)) * lamD) * G_inner u :=
            integral_mul_const _ _
        _ = (1 - Real.exp (-lamD * (t - u))) * G_inner u := by rw [hexp_int u ⟨hu.1.le, hu.2.le⟩]
    rw [hlhs, integral_integral_swap hφ_int, hrhs]
  have h1_int : IntegrableOn (fun s ↦ Real.exp (-lamD * (t - s)) * G_inner s) (Ioo 0 t) := by
    refine Integrable.mono' (integrable_const M)
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hG_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (hG_bd s hs) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul M)
  have h2_int : IntegrableOn (fun s ↦ Real.exp (-lamD * (t - s)) * (lamD * S t ξ)) (Ioo 0 t) :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc (a := (0 : ℝ)) (b := t)).mono_set
      Ioo_subset_Icc_self
  have h3_int : IntegrableOn
      (fun s ↦ Real.exp (-lamD * (t - s)) * (lamD * ∫ u in Ioo 0 s, G_inner u)) (Ioo 0 t) := by
    have hcont_int : Measurable (fun s : ℝ ↦ ∫ u in Ioo 0 s, G_inner u) := by
      let ψ : ℝ × ℝ → ℝ := fun q ↦ if q.2 ∈ Ioo 0 q.1 then G_inner q.2 else 0
      have hψ_meas : Measurable ψ :=
        Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)) (hG_meas.comp measurable_snd)
          measurable_const
      have heq : (fun s : ℝ ↦ ∫ u in Ioo 0 s, G_inner u) =
          fun s ↦ ∫ u, ψ (s, u) := by
        ext s; rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp [ψ]; split_ifs with hu
        · exact Set.indicator_of_mem hu G_inner
        · exact Set.indicator_of_notMem hu G_inner
      rw [heq]; exact (hψ_meas.stronglyMeasurable.integral_prod_right').measurable
    refine Integrable.mono' (integrable_const (lamD * (M * t)))
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hcont_int.aestronglyMeasurable.const_mul lamD)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have : Fact (volume (Ioo (0 : ℝ) s) < ⊤) := ⟨by simp⟩
    have hbd_s : |∫ u in Ioo 0 s, G_inner u| ≤ M * t := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_const M) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs]; exact hG_bd u ⟨hu.1, hu.2.trans hs.2⟩
      · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hs.1.le, mul_comm]
        exact mul_le_mul_of_nonneg_left hs.2.le hM
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hlamD]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
      (mul_le_mul_of_nonneg_left hbd_s hlamD.le) (by positivity) zero_le_one).trans_eq (one_mul _)
  have hRHS_congr :
      ∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - s) ξ (p η) * (F s η + lamD * Y s η) =
      (∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * G_inner s) +
        (∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * (lamD * S t ξ)) +
        (∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * (lamD * ∫ u in Ioo 0 s, G_inner u)) := by
    have hpt : ∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - s) ξ (p η) * (F s η + lamD * Y s η) =
        ∫ s in Ioo 0 t, (Real.exp (-lamD * (t - s)) * G_inner s +
          Real.exp (-lamD * (t - s)) * (lamD * S t ξ) +
          Real.exp (-lamD * (t - s)) * (lamD * ∫ u in Ioo 0 s, G_inner u)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hinner_split s hs]; ring
    have h12_int : IntegrableOn (fun s ↦ Real.exp (-lamD * (t - s)) * G_inner s +
        Real.exp (-lamD * (t - s)) * (lamD * S t ξ)) (Ioo 0 t) := h1_int.add h2_int
    rw [hpt, integral_add h12_int h3_int, integral_add h1_int h2_int]
  have hS_term : ∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * (lamD * S t ξ) =
      (1 - Real.exp (-lamD * t)) * S t ξ := by
    have hrew : (fun s ↦ Real.exp (-lamD * (t - s)) * (lamD * S t ξ)) =
        fun s ↦ (Real.exp (-lamD * (t - s)) * lamD) * S t ξ := by ext s; ring
    rw [hrew, integral_mul_const, hexp_int 0 ⟨le_rfl, ht.1.le⟩, sub_zero]
  have hG_comb : (∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * G_inner s) +
      (∫ u in Ioo 0 t, (1 - Real.exp (-lamD * (t - u))) * G_inner u) =
      ∫ u in Ioo 0 t, G_inner u := by
    have h4_int :
        IntegrableOn (fun u ↦ (1 - Real.exp (-lamD * (t - u))) * G_inner u) (Ioo 0 t) := by
      have hrew : (fun u ↦ (1 - Real.exp (-lamD * (t - u))) * G_inner u) =
          fun u ↦ G_inner u - Real.exp (-lamD * (t - u)) * G_inner u := by ext u; ring
      rw [hrew]; exact hG_int.sub h1_int
    rw [← integral_add h1_int h4_int]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by ring
  rw [hY_eq t ht ξ, hRHS_congr, hS_term, htri_swap]
  change S t ξ + ∫ u in Ioo 0 t, G_inner u =
    Real.exp (-lamD * t) * S t ξ +
      ((∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * G_inner s) +
        (1 - Real.exp (-lamD * t)) * S t ξ +
        ∫ u in Ioo 0 t, (1 - Real.exp (-lamD * (t - u))) * G_inner u)
  linarith [hG_comb]

end PaperLib.ProbabilityTheory
