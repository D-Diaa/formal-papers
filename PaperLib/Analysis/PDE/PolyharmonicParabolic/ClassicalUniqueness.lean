/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PolyharmonicParabolic.Kernel
public import PaperLib.Analysis.PDE.PolyharmonicParabolic.SchwartzConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Integral Grönwall Inequality, Duhamel Formula, and Classical Uniqueness

Develops the standard integral Grönwall inequality, the unconditional shifted Duhamel
representation for bounded classical solutions of inhomogeneous polyharmonic parabolic Cauchy
problems $\partial_t u = -(-\Delta)^m u + g$ on a finite-dimensional real inner product space $E$,
and classical uniqueness on $[0, \tau]$ for semilinear polyharmonic parabolic equations
$\partial_t u = -(-\Delta)^m u + f(u)$ with locally Lipschitz nonlinearity $f : \mathbb{R} \to
\mathbb{R}$, under standard Lean axioms.

## Main results

* `PaperLib.PolyharmonicParabolic.integral_gronwall_le`: standard integral Grönwall inequality for
  continuous functions with monotone nondecreasing forcing.
* `PaperLib.PolyharmonicParabolic.intervalIntegrable_polyharmonicDuhamelForcing`: interval
  integrability of the polyharmonic Duhamel forcing integral.
* `PaperLib.PolyharmonicParabolic.duhamel_of_classicalPolyharmonic`: unconditional shifted Duhamel
  formula on $(t_0, t_1]$ for bounded classical solutions of $\partial_t u = -(-\Delta)^m u + g$.
* `PaperLib.PolyharmonicParabolic.classicalPolyharmonic_unique_on_Icc`: unconditional uniqueness on
  $E \times [0, \tau]$ for bounded classical solutions of $\partial_t u = -(-\Delta)^m u + f(u)$.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory
  and Fourier Analysis*][hormander2003], Classics in Mathematics, Springer, Berlin, 2003,
  Chapter 7.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicParabolic

open Filter MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Laplacian SchwartzMap Topology

/-! ### 1. Standard Integral Grönwall Inequality -/

section IntegralGronwall

private lemma continuousOn_intervalIntegral_right {f : ℝ → ℝ} {τ τ₁ : ℝ}
    (hf : ContinuousOn f (Set.Icc τ τ₁)) :
    ContinuousOn (fun s ↦ ∫ s' in τ..s, f s') (Set.Icc τ τ₁) := fun s hs ↦ by
  have hτ₁ : τ ≤ τ₁ := hs.1.trans hs.2
  have hint : IntegrableOn f (Set.uIcc τ τ₁) volume := Set.uIcc_of_le hτ₁ ▸ hf.integrableOn_Icc
  exact (Set.uIcc_of_le hτ₁ ▸ intervalIntegral.continuousOn_primitive_interval hint) s hs

private lemma hasDerivAt_intervalIntegral_right {f : ℝ → ℝ} {τ τ₁ s : ℝ}
    (hf : ContinuousOn f (Set.Icc τ τ₁)) (hs : s ∈ Set.Ioo τ τ₁) :
    HasDerivAt (fun t ↦ ∫ s' in τ..t, f s') (f s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hf.continuousAt (Icc_mem_nhds hs.1 hs.2))

private lemma le_of_hasDerivAt_nonpos_on_Icc {Φ : ℝ → ℝ} (Φ' : ℝ → ℝ) {τ τ₁ s : ℝ}
    (hs : s ∈ Set.Icc τ τ₁) (hcont : ContinuousOn Φ (Set.Icc τ τ₁))
    (hderiv : ∀ t ∈ Set.Ioo τ τ₁, HasDerivAt Φ (Φ' t) t)
    (hnonpos : ∀ t ∈ Set.Ioo τ τ₁, Φ' t ≤ 0) : Φ s ≤ Φ τ :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc τ τ₁) hcont
    (fun t ht ↦ (hderiv t (by rwa [interior_Icc] at ht)).hasDerivWithinAt)
    (fun t ht ↦ hnonpos t (by rwa [interior_Icc] at ht)) ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1

/-- Standard integral Grönwall inequality: if `u` is continuous on `[τ, τ₁]`, `a` is monotone
nondecreasing on `[τ, τ₁]`, `0 ≤ b`, and `u s ≤ a s + b * ∫ s' in τ..s, u s'` for every
`s ∈ [τ, τ₁]`, then `u s ≤ a s * Real.exp (b * (s - τ))` on `[τ, τ₁]`. -/
theorem integral_gronwall_le {u a : ℝ → ℝ} {b τ τ₁ : ℝ}
    (hb : 0 ≤ b) (hu : ContinuousOn u (Set.Icc τ τ₁)) (ha : MonotoneOn a (Set.Icc τ τ₁))
    (hle : ∀ s ∈ Set.Icc τ τ₁, u s ≤ a s + b * ∫ s' in τ..s, u s')
    {s : ℝ} (hs : s ∈ Set.Icc τ τ₁) :
    u s ≤ a s * Real.exp (b * (s - τ)) := by
  have hu_sub : ContinuousOn u (Set.Icc τ s) := hu.mono (Set.Icc_subset_Icc_right hs.2)
  let W : ℝ → ℝ := fun t ↦ ∫ s' in τ..t, u s'
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-b * (t - τ)) * (a s + b * W t)
  have hΦ_le : Φ s ≤ Φ τ :=
    le_of_hasDerivAt_nonpos_on_Icc
      (fun t ↦ b * Real.exp (-b * (t - τ)) * (u t - (a s + b * W t)))
      ⟨hs.1, le_rfl⟩
      ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_intervalIntegral_right hu_sub))))
      (fun t ht ↦ by
        have hexp :
            HasDerivAt (fun x ↦ Real.exp (-b * (x - τ))) (-b * Real.exp (-b * (t - τ))) t :=
          ((((hasDerivAt_id t).sub_const τ).const_mul (-b)).exp).congr_deriv
            (by simp only [id_eq]; ring)
        exact (hexp.mul
            (((hasDerivAt_intervalIntegral_right hu_sub ht).const_mul b).const_add _))
          |>.congr_deriv (by ring))
      (fun t ht ↦ by
        have ht_mem : t ∈ Set.Icc τ τ₁ := ⟨ht.1.le, ht.2.le.trans hs.2⟩
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb (Real.exp_pos _).le)
          (sub_nonpos.mpr ((hle t ht_mem).trans (by linarith [ha ht_mem hs ht.2.le]))))
  simp only [Φ, W, sub_self, mul_zero, Real.exp_zero, intervalIntegral.integral_same, add_zero,
    one_mul] at hΦ_le
  have hmul : a s + b * W s ≤ a s * Real.exp (b * (s - τ)) := by
    have hc : Real.exp (b * (s - τ)) * Real.exp (-b * (s - τ)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      a s + b * W s = Real.exp (b * (s - τ)) * (Real.exp (-b * (s - τ)) * (a s + b * W s)) := by
            rw [← mul_assoc, hc, one_mul]
      _ ≤ Real.exp (b * (s - τ)) * a s := mul_le_mul_of_nonneg_left hΦ_le (Real.exp_pos _).le
      _ = a s * Real.exp (b * (s - τ)) := mul_comm _ _
  exact (hle s hs).trans hmul

end IntegralGronwall

/-! ### 2. Shifted Duhamel Representation for Classical Solutions -/

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma continuous_slice_right {h : E → ℝ → ℝ} {t₀ t₁ s : ℝ}
    (hh : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hs : s ∈ Set.Icc t₀ t₁) :
    Continuous (fun y : E ↦ h y s) := by
  rw [← continuousOn_univ]
  exact hh.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hs⟩

private lemma norm_traceL_le :
    ‖(TauCeti.traceL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)‖ ≤ (Module.finrank ℝ E : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun H ↦ ?_
  rw [TauCeti.traceL_apply]
  calc
    ‖∑ i : Fin (Module.finrank ℝ E),
        H (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)‖
        ≤ ∑ i : Fin (Module.finrank ℝ E),
            ‖H (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℝ E), ‖H‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbi := (stdOrthonormalBasis ℝ E).norm_eq_one i
          calc
            ‖H (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)‖
                ≤ ‖H (stdOrthonormalBasis ℝ E i)‖ * ‖stdOrthonormalBasis ℝ E i‖ :=
                  (H _).le_opNorm _
            _ ≤ (‖H‖ * ‖stdOrthonormalBasis ℝ E i‖) * ‖stdOrthonormalBasis ℝ E i‖ :=
                  mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
            _ = ‖H‖ := by rw [hbi, mul_one, mul_one]
    _ = (Module.finrank ℝ E : ℝ) * ‖H‖ := by simp

omit [FiniteDimensional ℝ E] in
private lemma rpow_inv_two_mul_pow_eq {m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 0 < τ) :
    (τ ^ (1 / (2 * m : ℝ))) ^ (2 * m) = τ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
  rw [show (1 / (2 * m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one]

private lemma norm_iteratedFDeriv_iteratedLaplacian_le {g : E → ℝ} {k m : ℕ} {M : ℝ}
    (_hM : 0 ≤ M) (hg : ContDiff ℝ (k + 2 * m) g)
    (hbd : ∀ i ≤ k + 2 * m, ∀ x : E, ‖iteratedFDeriv ℝ i g x‖ ≤ M) :
    ∀ j ≤ k, ∀ x : E,
      ‖iteratedFDeriv ℝ j (InnerProductSpace.iteratedLaplacian m g) x‖ ≤
        (Module.finrank ℝ E : ℝ) ^ m * M := by
  induction m generalizing k with
  | zero =>
    intro j hj x
    simpa [InnerProductSpace.iteratedLaplacian_zero] using hbd j (by omega) x
  | succ m ih =>
    have hg' : ContDiff ℝ ((k + 2 : ℕ) + 2 * m) g := by
      refine hg.of_le ?_
      exact_mod_cast (show (k + 2) + 2 * m ≤ k + 2 * (m + 1) by omega)
    have hbd' : ∀ i ≤ (k + 2) + 2 * m, ∀ x : E, ‖iteratedFDeriv ℝ i g x‖ ≤ M :=
      fun i hi x ↦ hbd i (by omega) x
    have hm_bd := ih hg' hbd'
    have hm_cd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (InnerProductSpace.iteratedLaplacian m g) :=
      hg'.iteratedLaplacian (by exact_mod_cast le_rfl)
    intro j hj x
    rw [InnerProductSpace.iteratedLaplacian_succ]
    have hΔ : Δ (InnerProductSpace.iteratedLaplacian m g) =
        (TauCeti.traceL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) ∘
          fderiv ℝ (fderiv ℝ (InnerProductSpace.iteratedLaplacian m g)) :=
      funext (TauCeti.laplacian_eq_traceL _)
    have hj1 : ((j + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((k + 2 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show j + 1 + 1 ≤ k + 2 by omega)
    have hD2 : ContDiff ℝ j (fderiv ℝ (fderiv ℝ (InnerProductSpace.iteratedLaplacian m g))) :=
      (hm_cd.fderiv_right hj1).fderiv_right le_rfl
    rw [hΔ]
    refine (TauCeti.traceL.norm_iteratedFDeriv_comp_left hD2.contDiffAt le_rfl).trans ?_
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    have h1 := hm_bd (j + 2) (by omega) x
    have htr := norm_traceL_le (E := E)
    calc
      ‖(TauCeti.traceL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)‖ *
          ‖iteratedFDeriv ℝ (j + 2) (InnerProductSpace.iteratedLaplacian m g) x‖
          ≤ (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) ^ m * M) :=
            mul_le_mul htr h1 (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (Module.finrank ℝ E : ℝ) ^ (m + 1) * M := by rw [pow_succ']; ring

private lemma abs_iteratedLaplacian_le {g : E → ℝ} {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ContDiff ℝ (2 * m) g) (hbd : ∀ j ≤ 2 * m, ∀ x : E, ‖iteratedFDeriv ℝ j g x‖ ≤ M)
    (x : E) :
    |InnerProductSpace.iteratedLaplacian m g x| ≤ (Module.finrank ℝ E : ℝ) ^ m * M := by
  have hg' : ContDiff ℝ ((0 : ℕ) + 2 * m) g := by simpa using hg
  have hbd' : ∀ i ≤ (0 : ℕ) + 2 * m, ∀ y : E, ‖iteratedFDeriv ℝ i g y‖ ≤ M := by
    simpa using hbd
  simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    norm_iteratedFDeriv_iteratedLaplacian_le hM hg' hbd' 0 le_rfl x

variable [MeasurableSpace E] [BorelSpace E]

private lemma schwartz_dilated_abs_le (ψ : 𝓢(E, ℝ)) (a_hi : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ a_hi → ∀ w : E,
      |ψ (a⁻¹ • w)| ≤ C * (1 + ‖w‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by
  set p : ℕ := (volume : Measure E).integrablePower
  set S : ℝ := (Finset.Iic (p, 0)).sup (fun n ↦ SchwartzMap.seminorm ℝ n.1 n.2) ψ
  refine ⟨(max 1 a_hi) ^ p * (2 ^ p * S), by positivity, fun a ha0 ha_hi w ↦ ?_⟩
  have hnorm : ‖a⁻¹ • w‖ = a⁻¹ * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha0.le)]
  have hmax1 : (1 : ℝ) ≤ max 1 a_hi := le_max_left 1 a_hi
  have hmaxa : a ≤ max 1 a_hi := ha_hi.trans (le_max_right 1 a_hi)
  have h1w : 1 + ‖w‖ ≤ max 1 a_hi * (1 + ‖a⁻¹ • w‖) := by
    rw [hnorm]
    have hmul : ‖w‖ ≤ max 1 a_hi * (a⁻¹ * ‖w‖) := by
      calc
        ‖w‖ = a * (a⁻¹ * ‖w‖) := by field_simp [ha0.ne']
        _ ≤ max 1 a_hi * (a⁻¹ * ‖w‖) := mul_le_mul_of_nonneg_right hmaxa (by positivity)
    nlinarith
  have hdecay := ψ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 0)) le_rfl le_rfl (a⁻¹ • w)
  have hw_pos : 0 < 1 + ‖w‖ := by positivity
  have hnorm_decay :
      ‖ψ (a⁻¹ • w)‖ * (1 + ‖w‖) ^ p ≤ (max 1 a_hi) ^ p * (2 ^ p * S) := by
    calc
      ‖ψ (a⁻¹ • w)‖ * (1 + ‖w‖) ^ p
          ≤ ‖ψ (a⁻¹ • w)‖ * (max 1 a_hi * (1 + ‖a⁻¹ • w‖)) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_pos.le h1w p) (norm_nonneg _)
      _ = (max 1 a_hi) ^ p * ((1 + ‖a⁻¹ • w‖) ^ p * ‖ψ (a⁻¹ • w)‖) := by
            rw [mul_pow]
            ring
      _ ≤ (max 1 a_hi) ^ p * (2 ^ p * S) :=
            mul_le_mul_of_nonneg_left (by simpa [S, p] using hdecay) (by positivity)
  rw [← Real.norm_eq_abs, Real.rpow_neg hw_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact hnorm_decay

private lemma abs_polyharmonicKernel_le_of_mem_Icc {m : ℕ} (hm : 1 ≤ m) {δ T₀ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, (hτ : 0 < τ) → δ ≤ τ → τ ≤ T₀ → ∀ w : E,
      |polyharmonicKernel E hm hτ w| ≤
        C * (1 + ‖w‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by
  set e : ℝ := 1 / (2 * m : ℝ)
  have he : 0 ≤ e := by positivity
  set a_lo : ℝ := δ ^ e
  set a_hi : ℝ := T₀ ^ e
  have ha_lo_pos : 0 < a_lo := Real.rpow_pos_of_pos hδ e
  obtain ⟨C₀, hC₀, hψ⟩ :=
    schwartz_dilated_abs_le (polyharmonicKernel E hm zero_lt_one) a_hi
  refine ⟨a_lo ^ (-(Module.finrank ℝ E : ℝ)) * C₀, by positivity,
    fun τ hτ hτ_lo hτ_hi w ↦ ?_⟩
  set a : ℝ := τ ^ e
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hτ e
  have ha_lo_le : a_lo ≤ a := Real.rpow_le_rpow hδ.le hτ_lo he
  have ha_le_hi : a ≤ a_hi := Real.rpow_le_rpow hτ.le hτ_hi he
  have hc_le : a ^ (-(Module.finrank ℝ E : ℝ)) ≤ a_lo ^ (-(Module.finrank ℝ E : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha_lo_pos ha_lo_le (by simp)
  rw [polyharmonicKernel_scaling hm hτ w, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ha_pos _)]
  calc
    a ^ (-(Module.finrank ℝ E : ℝ)) * |polyharmonicKernel E hm zero_lt_one (a⁻¹ • w)|
        ≤ a_lo ^ (-(Module.finrank ℝ E : ℝ)) *
            (C₀ * (1 + ‖w‖) ^ (-((volume : Measure E).integrablePower : ℝ))) :=
          mul_le_mul hc_le (hψ a ha_pos ha_le_hi w) (abs_nonneg _) (by positivity)
    _ = (a_lo ^ (-(Module.finrank ℝ E : ℝ)) * C₀) *
          (1 + ‖w‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by ring

private lemma abs_iteratedLaplacian_polyharmonicKernel_le_of_mem_Icc {m : ℕ} (hm : 1 ≤ m)
    {δ T₀ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, (hτ : 0 < τ) → δ ≤ τ → τ ≤ T₀ → ∀ w : E,
      |(-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm hτ) w| ≤
        C * (1 + ‖w‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by
  set e : ℝ := 1 / (2 * m : ℝ)
  have he : 0 ≤ e := by positivity
  set a_lo : ℝ := δ ^ e
  set a_hi : ℝ := T₀ ^ e
  have ha_lo_pos : 0 < a_lo := Real.rpow_pos_of_pos hδ e
  let ψm : 𝓢(E, ℝ) := Laplacian.laplacian^[m] (polyharmonicKernel E hm zero_lt_one)
  obtain ⟨Cm, hCm, hψm⟩ := schwartz_dilated_abs_le ψm a_hi
  refine ⟨a_lo ^ (-(Module.finrank ℝ E : ℝ)) * δ⁻¹ * Cm, by positivity,
    fun τ hτ hτ_lo hτ_hi w ↦ ?_⟩
  set a : ℝ := τ ^ e
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hτ e
  have ha_lo_le : a_lo ≤ a := Real.rpow_le_rpow hδ.le hτ_lo he
  have ha_le_hi : a ≤ a_hi := Real.rpow_le_rpow hτ.le hτ_hi he
  have hc_le : a ^ (-(Module.finrank ℝ E : ℝ)) ≤ a_lo ^ (-(Module.finrank ℝ E : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha_lo_pos ha_lo_le (by simp)
  have hτ_inv_le : τ⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hτ_lo
  have hfun : (polyharmonicKernel E hm hτ : E → ℝ) =
      (a ^ (-(Module.finrank ℝ E : ℝ))) •
        fun z : E ↦ polyharmonicKernel E hm zero_lt_one (a⁻¹ • z) := by
    funext z
    exact polyharmonicKernel_scaling hm hτ z
  have hcd : ContDiffAt ℝ (2 * m : ℕ)
      (fun z : E ↦ polyharmonicKernel E hm zero_lt_one (a⁻¹ • z)) w := by
    have hK1 := ((polyharmonicKernel E hm zero_lt_one).smooth ⊤).comp
      (contDiff_const.smul contDiff_id : ContDiff ℝ ∞ fun z : E ↦ a⁻¹ • z)
    exact (hK1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hlap :
      InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm hτ) w =
        a ^ (-(Module.finrank ℝ E : ℝ)) * τ⁻¹ * ψm (a⁻¹ • w) := by
    rw [hfun,
      (InnerProductSpace.iteratedLaplacian_smul_nhds (a ^ (-(Module.finrank ℝ E : ℝ)))
        hcd).eq_of_nhds,
      Pi.smul_apply, InnerProductSpace.iteratedLaplacian_comp_smul_right m a⁻¹
        (polyharmonicKernel E hm zero_lt_one)]
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, inv_pow, rpow_inv_two_mul_pow_eq hm hτ,
      ← iterate_laplacian_schwartz_apply m (polyharmonicKernel E hm zero_lt_one) (a⁻¹ • w)]
    change a ^ (-(Module.finrank ℝ E : ℝ)) * (τ⁻¹ * ψm (a⁻¹ • w)) = _
    ring
  rw [hlap, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos ha_pos _) (inv_pos.mpr hτ))]
  have hpref : a ^ (-(Module.finrank ℝ E : ℝ)) * τ⁻¹ ≤
      a_lo ^ (-(Module.finrank ℝ E : ℝ)) * δ⁻¹ :=
    mul_le_mul hc_le hτ_inv_le (inv_nonneg.mpr hτ.le) (by positivity)
  calc
    a ^ (-(Module.finrank ℝ E : ℝ)) * τ⁻¹ * |ψm (a⁻¹ • w)|
        ≤ (a_lo ^ (-(Module.finrank ℝ E : ℝ)) * δ⁻¹) *
            (Cm * (1 + ‖w‖) ^ (-((volume : Measure E).integrablePower : ℝ))) :=
          mul_le_mul hpref (hψm a ha_pos ha_le_hi w) (abs_nonneg _) (by positivity)
    _ = (a_lo ^ (-(Module.finrank ℝ E : ℝ)) * δ⁻¹ * Cm) *
          (1 + ‖w‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by ring

private lemma continuousOn_polyharmonicKernel_sub {m : ℕ} (hm : 1 ≤ m) {t₀ t ε : ℝ}
    (hε : 0 < ε) (x y : E) :
    ContinuousOn
      (fun s : ℝ ↦ if hs : s < t then polyharmonicKernel E hm (sub_pos.mpr hs) (x - y) else 0)
      (Set.Icc t₀ (t - ε)) := by
  let H : ℝ → ℝ := fun s ↦
    ((t - s) ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) *
      polyharmonicKernel E hm zero_lt_one (((t - s) ^ (1 / (2 * m : ℝ)))⁻¹ • (x - y))
  have hH_cont : ContinuousOn H (Set.Icc t₀ (t - ε)) := by
    have hts : ContinuousOn (fun s : ℝ ↦ t - s) (Set.Icc t₀ (t - ε)) :=
      (continuous_const.sub continuous_id).continuousOn
    have hpos : ∀ s ∈ Set.Icc t₀ (t - ε), 0 < t - s := fun s hs ↦ by linarith [hs.2, hε]
    have hr : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (1 / (2 * m : ℝ))) (Set.Icc t₀ (t - ε)) :=
      hts.rpow_const fun s hs ↦ Or.inl (hpos s hs).ne'
    have hrc : ContinuousOn
        (fun s : ℝ ↦ ((t - s) ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)))
        (Set.Icc t₀ (t - ε)) :=
      hr.rpow_const fun s hs ↦ Or.inl (Real.rpow_pos_of_pos (hpos s hs) _).ne'
    have hrinv : ContinuousOn
        (fun s : ℝ ↦ ((t - s) ^ (1 / (2 * m : ℝ)))⁻¹) (Set.Icc t₀ (t - ε)) :=
      hr.inv₀ fun s hs ↦ (Real.rpow_pos_of_pos (hpos s hs) _).ne'
    exact hrc.mul ((polyharmonicKernel E hm zero_lt_one).continuous.comp_continuousOn
      (hrinv.smul continuousOn_const))
  refine hH_cont.congr fun s hs ↦ ?_
  have hst : s < t := by linarith [hs.2, hε]
  dsimp only [H]
  rw [dite_eq_left hst, polyharmonicKernel_scaling hm (sub_pos.mpr hst) (x - y)]

private lemma continuousOn_polyharmonicConv {m : ℕ} (hm : 1 ≤ m) {t₀ t₁ t ε : ℝ}
    (hε : 0 < ε) (ht₁ : t ≤ t₁) (x : E) {h : E → ℝ → ℝ}
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ Set.Icc t₀ t₁))
    {M : ℝ} (hh_bdd : ∀ s ∈ Set.Icc t₀ t₁, ∀ y : E, |h y s| ≤ M) :
    ContinuousOn
      (fun s : ℝ ↦
        if hs : s < t then
          schwartzConv (polyharmonicKernel E hm (sub_pos.mpr hs)) (fun y ↦ h y s) x
        else 0)
      (Set.Icc t₀ (t - ε)) := by
  obtain ⟨C, hC, hK_bound⟩ := abs_polyharmonicKernel_le_of_mem_Icc (E := E) (T₀ := t - t₀) hm hε
  set p : ℕ := (volume : Measure E).integrablePower
  let F : ℝ → E → ℝ := fun s y ↦
    (if hs : s < t then polyharmonicKernel E hm (sub_pos.mpr hs) (x - y) else 0) * h y s
  let bound : E → ℝ := fun y ↦ (C * M) * (1 + ‖x - y‖) ^ (-(p : ℝ))
  have hbound_int : Integrable bound volume :=
    ((Measure.integrable_pow_neg_integrablePower (volume : Measure E)).comp_sub_left x).const_mul
      (C * M)
  have hF_cont_on : ContinuousOn
      (fun s ↦ ∫ y : E, F s y) (Set.Icc t₀ (t - ε)) := by
    refine continuousOn_of_dominated (F := F) (bound := bound) ?_ ?_ hbound_int ?_
    · intro s hs
      have hst : s < t := by linarith [hs.2, hε]
      have hs_icc : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, by linarith [hs.2, ht₁, hε]⟩
      dsimp only [F]
      simp only [dite_eq_left hst]
      exact (((polyharmonicKernel E hm (sub_pos.mpr hst)).continuous.comp
        (continuous_const.sub continuous_id)).mul
        (continuous_slice_right hh_cont hs_icc)).aestronglyMeasurable
    · intro s hs
      refine .of_forall fun y ↦ ?_
      have hst : s < t := by linarith [hs.2, hε]
      have hs_icc : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, by linarith [hs.2, ht₁, hε]⟩
      dsimp only [F, bound]
      rw [dite_eq_left hst, Real.norm_eq_abs, abs_mul]
      have hK := hK_bound (t - s) (sub_pos.mpr hst) (by linarith [hs.2]) (by linarith [hs.1])
        (x - y)
      have hh := hh_bdd s hs_icc y
      calc
        |polyharmonicKernel E hm (sub_pos.mpr hst) (x - y)| * |h y s|
            ≤ (C * (1 + ‖x - y‖) ^ (-(p : ℝ))) * M :=
              mul_le_mul hK hh (abs_nonneg _) (by positivity)
        _ = (C * M) * (1 + ‖x - y‖) ^ (-(p : ℝ)) := by ring
    · refine .of_forall fun y ↦ ?_
      exact (continuousOn_polyharmonicKernel_sub hm hε x y).mul
        (hh_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨trivial, hs.1, by dsimp only [id_eq]; linarith [hs.2, ht₁, hε]⟩)
  refine hF_cont_on.congr fun s hs ↦ ?_
  have hst : s < t := by linarith [hs.2, hε]
  simp only [F, dite_eq_left hst, schwartzConv_apply]

/-- Interval integrability of the polyharmonic Duhamel forcing integrand
`s ↦ (K_{m,t-s} ⋆ g(·,s))(x)` over `[t₀, t]` for bounded continuous forcing `g : E → ℝ → ℝ`
and `t ∈ (t₀, t₁]`. -/
theorem intervalIntegrable_polyharmonicDuhamelForcing {m : ℕ} (hm : 1 ≤ m) {t₀ t₁ : ℝ}
    {g : E → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hg_bdd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ s ∈ Set.Icc t₀ t₁, ∀ y : E, |g y s| ≤ M_g)
    {t : ℝ} (ht : t ∈ Set.Ioc t₀ t₁) (x : E) :
    IntervalIntegrable
      (fun s ↦
        if hs : s < t then
          schwartzConv (polyharmonicKernel E hm (sub_pos.mpr hs)) (fun y ↦ g y s) x
        else 0)
      volume t₀ t := by
  rcases hg_bdd with ⟨M_g, _, hg_bdd⟩
  let Ψ : ℝ → ℝ := fun s ↦
    if hs : s < t then
      schwartzConv (polyharmonicKernel E hm (sub_pos.mpr hs)) (fun y ↦ g y s) x
    else 0
  have hΨ_cont : ContinuousOn Ψ (Set.Ico t₀ t) := fun s hs ↦ by
    let ε : ℝ := (t - s) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hs.2)
    have hsub := continuousOn_polyharmonicConv hm hε ht.2 x hg_cont hg_bdd
    exact (hsub s ⟨hs.1, by dsimp only [ε]; linarith [hs.2]⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (t - ε), isOpen_Iio,
        Set.mem_Iio.mpr (by dsimp only [ε]; linarith [hs.2]),
        fun r hr ↦ ⟨hr.2.1, hr.1.le⟩⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
  have hmeas : AEStronglyMeasurable Ψ (volume.restrict (Set.Ioc t₀ t)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hΨ_cont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  let C₁ : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  refine (integrableOn_const (C := C₁ * M_g) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ t)), s ∈ Set.Ioo t₀ t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae] with s hs
  rw [dite_eq_left hs.2, Real.norm_eq_abs]
  have hle := abs_schwartzConv_le (polyharmonicKernel E hm (sub_pos.mpr hs.2))
    (hg_bdd s ⟨hs.1.le, hs.2.le.trans ht.2⟩) x
  rwa [integral_abs_polyharmonicKernel hm (sub_pos.mpr hs.2)] at hle

private lemma hasDerivAt_polyharmonicConv {m : ℕ} (hm : 1 ≤ m) {t₀ t₁ t s : ℝ}
    (hs : s ∈ Set.Ioo t₀ t) (ht₁ : t ≤ t₁) (x : E) {u g : E → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Icc t₀ t₁))
    {M M_g : ℝ} (hM : 0 ≤ M)
    (hu_bdd : ∀ τ ∈ Set.Icc t₀ t₁, ∀ j ≤ 2 * m, ∀ y : E,
      ‖iteratedFDeriv ℝ j (fun z ↦ u z τ) y‖ ≤ M)
    (hg_bdd : ∀ τ ∈ Set.Icc t₀ t₁, ∀ y : E, |g y τ| ≤ M_g)
    (hu_cd : ∀ τ ∈ Set.Ioo t₀ t₁, ContDiff ℝ (2 * m) (fun z ↦ u z τ))
    (hu_diff : ∀ y : E, ∀ τ ∈ Set.Ioo t₀ t₁, DifferentiableAt ℝ (fun r ↦ u y r) τ)
    (hu_pde : ∀ y : E, ∀ τ ∈ Set.Ioo t₀ t₁,
      deriv (fun r ↦ u y r) τ =
        -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z τ) y) + g y τ) :
    HasDerivAt
      (fun r ↦
        if hr : r < t then
          schwartzConv (polyharmonicKernel E hm (sub_pos.mpr hr)) (fun y ↦ u y r) x
        else 0)
      (schwartzConv (polyharmonicKernel E hm (sub_pos.mpr hs.2)) (fun y ↦ g y s) x)
      s := by
  let δ : ℝ := min (s - t₀) (t - s) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
  obtain ⟨C₀, hC₀, hK0⟩ := abs_polyharmonicKernel_le_of_mem_Icc (E := E) (T₀ := t - t₀) hm hδ
  obtain ⟨Cm, hCm, hKm⟩ :=
    abs_iteratedLaplacian_polyharmonicKernel_le_of_mem_Icc (E := E) (T₀ := t - t₀) hm hδ
  have hsub_ball : Metric.ball s δ ⊆ Set.Ioo t₀ t := fun r hr ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    dsimp only [δ] at hr
    exact ⟨by linarith [min_le_left (s - t₀) (t - s)], by linarith [min_le_right (s - t₀) (t - s)]⟩
  have hs_ioo1 : s ∈ Set.Ioo t₀ t₁ := ⟨hs.1, hs.2.trans_le ht₁⟩
  have hs_icc : s ∈ Set.Icc t₀ t₁ := ⟨hs.1.le, hs.2.le.trans ht₁⟩
  have hts : 0 < t - s := sub_pos.mpr hs.2
  let k : ℝ → E → ℝ := fun τ w ↦ if hτ : 0 < τ then polyharmonicKernel E hm hτ w else 0
  let kLap : ℝ → E → ℝ := fun τ w ↦
    if hτ : 0 < τ then
      (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm hτ) w
    else 0
  let F : ℝ → E → ℝ := fun r y ↦ k (t - r) (x - y) * u y r
  let F' : ℝ → E → ℝ := fun r y ↦
    kLap (t - r) (x - y) * u y r +
      k (t - r) (x - y) *
        (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z r) y) + g y r)
  have hu0 : ∀ τ ∈ Set.Icc t₀ t₁, ∀ y : E, |u y τ| ≤ M := fun τ hτ y ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_bdd τ hτ 0 (Nat.zero_le _) y
  have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) volume := by
    filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
    have hr_ioo := hsub_ball hr
    have htr : 0 < t - r := sub_pos.mpr hr_ioo.2
    have hr_icc : r ∈ Set.Icc t₀ t₁ := ⟨hr_ioo.1.le, hr_ioo.2.le.trans ht₁⟩
    have hk_cont : Continuous (fun y : E ↦ k (t - r) (x - y)) := by
      have heq : (fun y : E ↦ k (t - r) (x - y)) =
          fun y ↦ polyharmonicKernel E hm htr (x - y) := funext fun y ↦ dite_eq_left htr
      rw [heq]
      exact (polyharmonicKernel E hm htr).continuous.comp (continuous_const.sub continuous_id)
    exact (hk_cont.mul (continuous_slice_right hu_cont hr_icc)).aestronglyMeasurable
  have hF_int : Integrable (F s) volume := by
    have heq : F s = fun y : E ↦ polyharmonicKernel E hm hts (x - y) * u y s :=
      funext fun y ↦ by dsimp only [F, k]; rw [dite_eq_left hts]
    rw [heq]
    exact integrable_schwartzConv_integrand
      (continuous_slice_right hu_cont hs_icc).aestronglyMeasurable (hu0 s hs_icc) x
  have hF'_meas : AEStronglyMeasurable (F' s) volume := by
    have hkLap_cont : Continuous (fun y : E ↦ kLap (t - s) (x - y)) := by
      let ψm : 𝓢(E, ℝ) := Laplacian.laplacian^[m] (polyharmonicKernel E hm hts)
      have heq : (fun y : E ↦ kLap (t - s) (x - y)) = fun y ↦ (-1 : ℝ) ^ m * ψm (x - y) := by
        ext y
        simp only [kLap, dite_eq_left hts, ψm, iterate_laplacian_schwartz_apply]
      rw [heq]
      exact continuous_const.mul (ψm.continuous.comp (continuous_const.sub continuous_id))
    have hk_cont : Continuous (fun y : E ↦ k (t - s) (x - y)) := by
      have heq : (fun y : E ↦ k (t - s) (x - y)) =
          fun y ↦ polyharmonicKernel E hm hts (x - y) := funext fun y ↦ dite_eq_left hts
      rw [heq]
      exact (polyharmonicKernel E hm hts).continuous.comp (continuous_const.sub continuous_id)
    have hΔu_cont : Continuous (InnerProductSpace.iteratedLaplacian m (fun z ↦ u z s)) := by
      have hcd0 : ContDiff ℝ (0 : ℕ) (InnerProductSpace.iteratedLaplacian m (fun z ↦ u z s)) :=
        (hu_cd s hs_ioo1).iteratedLaplacian (by rw [Nat.cast_zero, zero_add, Nat.cast_mul]; rfl)
      exact hcd0.continuous
    exact ((hkLap_cont.mul (continuous_slice_right hu_cont hs_icc)).add
      (hk_cont.mul ((continuous_const.mul hΔu_cont).neg.add
        (continuous_slice_right hg_cont hs_icc)))).aestronglyMeasurable
  set p : ℕ := (volume : Measure E).integrablePower
  set C_tot : ℝ := Cm * M + C₀ * ((Module.finrank ℝ E : ℝ) ^ m * M + M_g)
  let bound : E → ℝ := fun y ↦ C_tot * (1 + ‖x - y‖) ^ (-(p : ℝ))
  have hbound_int : Integrable bound volume :=
    ((Measure.integrable_pow_neg_integrablePower (volume : Measure E)).comp_sub_left x).const_mul
      C_tot
  have hF'_bound : ∀ᵐ y ∂volume, ∀ r ∈ Metric.ball s δ, ‖F' r y‖ ≤ bound y := by
    refine .of_forall fun y r hr ↦ ?_
    have hr_ioo := hsub_ball hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have htr_lo : δ ≤ t - r := by
      dsimp only [δ] at hr ⊢
      linarith [min_le_right (s - t₀) (t - s)]
    have htr_hi : t - r ≤ t - t₀ := by linarith [hr_ioo.1]
    have htr : 0 < t - r := sub_pos.mpr hr_ioo.2
    have hr_ioo1 : r ∈ Set.Ioo t₀ t₁ := ⟨hr_ioo.1, hr_ioo.2.trans_le ht₁⟩
    have hr_icc : r ∈ Set.Icc t₀ t₁ := ⟨hr_ioo.1.le, hr_ioo.2.le.trans ht₁⟩
    have hkLap_le : |kLap (t - r) (x - y)| ≤ Cm * (1 + ‖x - y‖) ^ (-(p : ℝ)) := by
      dsimp only [kLap]
      rw [dite_eq_left htr]
      exact hKm (t - r) htr htr_lo htr_hi (x - y)
    have hk_le : |k (t - r) (x - y)| ≤ C₀ * (1 + ‖x - y‖) ^ (-(p : ℝ)) := by
      dsimp only [k]
      rw [dite_eq_left htr]
      exact hK0 (t - r) htr htr_lo htr_hi (x - y)
    have hΔu_le : |InnerProductSpace.iteratedLaplacian m (fun z ↦ u z r) y| ≤
        (Module.finrank ℝ E : ℝ) ^ m * M :=
      abs_iteratedLaplacian_le hM (hu_cd r hr_ioo1) (hu_bdd r hr_icc) y
    have hpde_le :
        |-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z r) y) + g y r| ≤
          (Module.finrank ℝ E : ℝ) ^ m * M + M_g := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (hg_bdd r hr_icc y))
      simpa [abs_mul, abs_pow] using hΔu_le
    dsimp only [F', bound, C_tot]
    rw [Real.norm_eq_abs]
    have h1 := mul_le_mul hkLap_le (hu0 r hr_icc y) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hk_le hpde_le (abs_nonneg _) (by positivity)
    calc
      |kLap (t - r) (x - y) * u y r +
          k (t - r) (x - y) *
            (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z r) y) +
              g y r)|
          ≤ |kLap (t - r) (x - y) * u y r| +
              |k (t - r) (x - y) *
                (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z r) y) +
                  g y r)| := abs_add_le _ _
      _ = |kLap (t - r) (x - y)| * |u y r| +
              |k (t - r) (x - y)| *
                |-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z r) y) +
                  g y r| := by rw [abs_mul, abs_mul]
      _ ≤ (Cm * (1 + ‖x - y‖) ^ (-(p : ℝ))) * M +
              (C₀ * (1 + ‖x - y‖) ^ (-(p : ℝ))) *
                ((Module.finrank ℝ E : ℝ) ^ m * M + M_g) := add_le_add h1 h2
      _ = (Cm * M + C₀ * ((Module.finrank ℝ E : ℝ) ^ m * M + M_g)) *
              (1 + ‖x - y‖) ^ (-(p : ℝ)) := by ring
  have hF_deriv : ∀ᵐ y ∂volume, ∀ r ∈ Metric.ball s δ, HasDerivAt (F · y) (F' r y) r := by
    refine .of_forall fun y r hr ↦ ?_
    have hr_ioo := hsub_ball hr
    have hr_ioo1 : r ∈ Set.Ioo t₀ t₁ := ⟨hr_ioo.1, hr_ioo.2.trans_le ht₁⟩
    have htr : 0 < t - r := sub_pos.mpr hr_ioo.2
    have hKd : HasDerivAt (fun r' ↦ k (t - r') (x - y)) (kLap (t - r) (x - y)) r := by
      have hsub : HasDerivAt (fun r' : ℝ ↦ t - r') (-1) r := by
        simpa using (hasDerivAt_id r).const_sub t
      have hkt := (hasDerivAt_polyharmonicKernel_time (E := E) hm htr (x - y)).comp r hsub
      refine hkt.congr_deriv ?_
      dsimp only [kLap]
      rw [dite_eq_left htr]
      ring
    have hud : HasDerivAt (fun r' ↦ u y r')
        (-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z r) y) + g y r)
        r := by
      rw [← hu_pde y r hr_ioo1]
      exact (hu_diff y r hr_ioo1).hasDerivAt
    exact hKd.mul hud
  have hG := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hδ)
    hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2
  have hG_eq : ∫ y : E, F' s y =
      schwartzConv (polyharmonicKernel E hm hts) (fun y ↦ g y s) x := by
    let ψ : 𝓢(E, ℝ) := polyharmonicKernel E hm hts
    let ψm : 𝓢(E, ℝ) := Laplacian.laplacian^[m] ψ
    have h1_int : Integrable (fun y : E ↦
        (-1 : ℝ) ^ m * (InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) (x - y) * u y s))
        volume := by
      have hi := integrable_schwartzConv_integrand (ψ := ψm)
        (continuous_slice_right hu_cont hs_icc).aestronglyMeasurable (hu0 s hs_icc) x
      refine (hi.const_mul ((-1 : ℝ) ^ m)).congr (.of_forall fun y ↦ ?_)
      dsimp only [ψm]
      rw [iterate_laplacian_schwartz_apply]
    have h2_int : Integrable (fun y : E ↦
        (-1 : ℝ) ^ m * (ψ (x - y) *
          InnerProductSpace.iteratedLaplacian m (fun z ↦ u z s) y)) volume := by
      have hΔu_cont : Continuous (InnerProductSpace.iteratedLaplacian m (fun z ↦ u z s)) :=
        ((hu_cd s hs_ioo1).iteratedLaplacian (by rw [zero_add, Nat.cast_mul]; rfl)).continuous
      have hΔu_bd : ∀ y : E, |InnerProductSpace.iteratedLaplacian m (fun z ↦ u z s) y| ≤
          (Module.finrank ℝ E : ℝ) ^ m * M :=
        abs_iteratedLaplacian_le hM (hu_cd s hs_ioo1) (hu_bdd s hs_icc)
      exact (integrable_schwartzConv_integrand (ψ := ψ) hΔu_cont.aestronglyMeasurable hΔu_bd x
        |>.const_mul ((-1 : ℝ) ^ m))
    have h3_int : Integrable (fun y : E ↦ ψ (x - y) * g y s) volume :=
      integrable_schwartzConv_integrand (continuous_slice_right hg_cont hs_icc).aestronglyMeasurable
        (hg_bdd s hs_icc) x
    have hibp := integral_iteratedLaplacian_schwartz_sub_mul_eq ψ (hu_cd s hs_ioo1)
      (fun j hj ↦ ⟨M, hu_bdd s hs_icc j hj⟩) x
    let f₁ : E → ℝ := fun y ↦
      (-1 : ℝ) ^ m * (InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) (x - y) * u y s)
    let f₂ : E → ℝ := fun y ↦
      (-1 : ℝ) ^ m * (ψ (x - y) * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z s) y)
    let f₃ : E → ℝ := fun y ↦ ψ (x - y) * g y s
    have hF's_eq : F' s = (f₁ - f₂) + f₃ := by
      ext y
      dsimp only [F', k, kLap, ψ, f₁, f₂, f₃, Pi.add_apply, Pi.sub_apply]
      simp only [dite_eq_left hts]
      ring
    have hint12 : Integrable (f₁ - f₂) volume := h1_int.sub h2_int
    rw [hF's_eq]
    change ∫ y : E, (f₁ - f₂) y + f₃ y = _
    rw [integral_add hint12 h3_int]
    change (∫ y : E, f₁ y - f₂ y) + ∫ y : E, f₃ y = _
    rw [integral_sub h1_int h2_int]
    dsimp only [f₁, f₂, f₃]
    rw [integral_const_mul, integral_const_mul, hibp, sub_self, zero_add, schwartzConv_apply]
  refine (hG.congr_deriv hG_eq).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
  have hr_ioo := hsub_ball hr
  dsimp only [F, k]
  rw [dite_eq_left hr_ioo.2, schwartzConv_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [dite_eq_left (sub_pos.mpr hr_ioo.2)]

private lemma tendsto_polyharmonicConv_approx_id {m : ℕ} (hm : 1 ≤ m) {t₀ t₁ t : ℝ}
    (ht : t ∈ Set.Ioc t₀ t₁) (x : E) {u : E → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc t₀ t₁))
    {M : ℝ} (hu_bdd : ∀ s ∈ Set.Icc t₀ t₁, ∀ y : E, |u y s| ≤ M) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          schwartzConv (polyharmonicKernel E hm hε) (fun y ↦ u y (t - ε)) x
        else 0)
      (𝓝[>] 0) (𝓝 (u x t)) := by
  have ht₀t : 0 < t - t₀ := sub_pos.mpr ht.1
  have hrew :
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          schwartzConv (polyharmonicKernel E hm hε) (fun y ↦ u y (t - ε)) x
        else 0) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∫ z : E,
        polyharmonicKernel E hm zero_lt_one z * u (x - ε ^ (1 / (2 * m : ℝ)) • z) (t - ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    set a : ℝ := ε ^ (1 / (2 * m : ℝ))
    have ha : 0 < a := Real.rpow_pos_of_pos hε0 _
    rw [dite_eq_left hε0, schwartzConv_apply]
    have hscale :
        (fun y : E ↦ polyharmonicKernel E hm hε0 (x - y) * u y (t - ε)) =
        fun y : E ↦
          a ^ (-(Module.finrank ℝ E : ℝ)) *
            (polyharmonicKernel E hm zero_lt_one (a⁻¹ • (x - y)) * u y (t - ε)) := by
      ext y
      rw [polyharmonicKernel_scaling hm hε0 (x - y), mul_assoc]
    rw [hscale, integral_const_mul]
    let H : E → ℝ := fun z ↦ polyharmonicKernel E hm zero_lt_one z * u (x - a • z) (t - ε)
    have hshift :
        (∫ y : E, polyharmonicKernel E hm zero_lt_one (a⁻¹ • (x - y)) * u y (t - ε)) =
        ∫ w : E, H (a⁻¹ • w) := by
      rw [← integral_sub_left_eq_self (fun w : E ↦ H (a⁻¹ • w)) volume x]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [H]
      rw [smul_inv_smul₀ ha.ne', sub_sub_cancel]
    have hrescaled := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) H ha.le
    rw [hshift, hrescaled, smul_eq_mul, Real.rpow_neg ha.le, Real.rpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  refine Tendsto.congr' hrew.symm ?_
  rw [show u x t = ∫ z : E, polyharmonicKernel E hm zero_lt_one z * u x t by
    rw [integral_mul_const, integral_polyharmonicKernel hm zero_lt_one, one_mul]]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : E ↦ |polyharmonicKernel E hm zero_lt_one z| * M) ?_ ?_
    ((polyharmonicKernel E hm zero_lt_one).integrable.norm.mul_const M) ?_
  · filter_upwards [Ioo_mem_nhdsGT ht₀t] with ε hε
    have hε_icc : t - ε ∈ Set.Icc t₀ t₁ := ⟨by linarith [hε.2], by linarith [hε.1, ht.2]⟩
    have hcomp : Continuous (fun z : E ↦ u (x - ε ^ (1 / (2 * m : ℝ)) • z) (t - ε)) :=
      (continuous_slice_right hu_cont hε_icc).comp
        (continuous_const.sub (continuous_const_smul _))
    exact ((polyharmonicKernel E hm zero_lt_one).continuous.mul hcomp).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT ht₀t] with ε hε
    refine .of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hu_bdd (t - ε) ⟨by linarith [hε.2], by linarith [hε.1, ht.2]⟩ _) (abs_nonneg _)
  · refine .of_forall fun z ↦ ?_
    have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hpow0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / (2 * m : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (2 * m : ℝ))).continuousAt
        (x := 0)
      exact ((Real.zero_rpow (by positivity) : (0 : ℝ) ^ (1 / (2 * m : ℝ)) = 0) ▸
        hc.tendsto).comp h0
    have hpair : Tendsto (fun ε : ℝ ↦ (x - ε ^ (1 / (2 * m : ℝ)) • z, t - ε))
        (𝓝[>] 0) (𝓝[Set.univ ×ˢ Set.Icc t₀ t₁] (x, t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀t)
        fun ε hε ↦ ⟨trivial, by linarith [hε.2], by linarith [hε.1, ht.2]⟩⟩
      have hx : Tendsto (fun ε : ℝ ↦ x - ε ^ (1 / (2 * m : ℝ)) • z) (𝓝[>] 0) (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub (hpow0.smul_const z)
      exact hx.prodMk_nhds (by simpa using (tendsto_const_nhds (x := t)).sub h0)
    exact tendsto_const_nhds.mul ((hu_cont (x, t) ⟨trivial, ht.1.le, ht.2⟩).tendsto.comp hpair)

private lemma polyharmonicKernel_eq_of_eq {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a = b) :
    polyharmonicKernel E hm ha = polyharmonicKernel E hm hb := by
  subst hab
  rfl

/-- **Unconditional $N$-dimensional shifted Duhamel representation** for bounded classical
solutions of the inhomogeneous polyharmonic parabolic equation
`∂_t u = -(-1)^m Δ^m u + g` on `E × [t₀, t₁]`. -/
theorem duhamel_of_classicalPolyharmonic {m : ℕ} (hm : 1 ≤ m) {t₀ t₁ : ℝ} {u g : E → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc t₀ t₁, ∀ j ≤ 2 * m, ∀ y : E,
      ‖iteratedFDeriv ℝ j (fun z ↦ u z s) y‖ ≤ M)
    (hg_bdd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ s ∈ Set.Icc t₀ t₁, ∀ y : E, |g y s| ≤ M_g)
    (hu_cd : ∀ s ∈ Set.Ioo t₀ t₁, ContDiff ℝ (2 * m) (fun z ↦ u z s))
    (hu_diff : ∀ y : E, ∀ s ∈ Set.Ioo t₀ t₁, DifferentiableAt ℝ (fun r ↦ u y r) s)
    (hu_pde : ∀ y : E, ∀ s ∈ Set.Ioo t₀ t₁,
      deriv (fun r ↦ u y r) s =
        -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z s) y) + g y s)
    {t : ℝ} (ht : t ∈ Set.Ioc t₀ t₁) (x : E) :
    u x t = schwartzConv (polyharmonicKernel E hm (sub_pos.mpr ht.1)) (fun y ↦ u y t₀) x +
      ∫ s in t₀..t,
        if hs : s < t then
          schwartzConv (polyharmonicKernel E hm (sub_pos.mpr hs)) (fun y ↦ g y s) x
        else 0 := by
  rcases hu_bdd with ⟨M, hM, hu_bdd⟩
  rcases hg_bdd with ⟨M_g, hMg, hg_bdd⟩
  have ht₀t : 0 < t - t₀ := sub_pos.mpr ht.1
  let Φ : ℝ → ℝ := fun s ↦
    if hs : s < t then
      schwartzConv (polyharmonicKernel E hm (sub_pos.mpr hs)) (fun y ↦ u y s) x
    else 0
  let Ψ : ℝ → ℝ := fun s ↦
    if hs : s < t then
      schwartzConv (polyharmonicKernel E hm (sub_pos.mpr hs)) (fun y ↦ g y s) x
    else 0
  have hΨ_int : IntervalIntegrable Ψ volume t₀ t :=
    intervalIntegrable_polyharmonicDuhamelForcing hm hg_cont ⟨M_g, hMg, hg_bdd⟩ ht x
  have hu0 : ∀ s ∈ Set.Icc t₀ t₁, ∀ y : E, |u y s| ≤ M := fun s hs y ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_bdd s hs 0 (Nat.zero_le _) y
  have hftc : ∀ ε ∈ Set.Ioo 0 (t - t₀), Φ (t - ε) = Φ t₀ + ∫ s in t₀..(t - ε), Ψ s :=
    fun ε hε ↦ by
      have hderiv : ∀ s ∈ Set.Ioo t₀ (t - ε), HasDerivAt Φ (Ψ s) s := fun s hs ↦ by
        have hst : s < t := by linarith [hs.2, hε.1]
        have h := hasDerivAt_polyharmonicConv hm ⟨hs.1, hst⟩ ht.2 x hu_cont hg_cont hM
          hu_bdd hg_bdd hu_cd hu_diff hu_pde
        simpa only [Ψ, dite_eq_left hst] using h
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hε.2])
        (continuousOn_polyharmonicConv hm hε.1 ht.2 x hu_cont hu0)
        hderiv
        (hΨ_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc_of_le (by linarith [hε.2]) (by linarith [hε.1]))))
      linarith
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ Φ (t - ε)) (𝓝[>] 0) (𝓝 (u x t)) := by
    refine (tendsto_polyharmonicConv_approx_id hm ht x hu_cont hu0).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_)
    have hε0 : 0 < ε := hε
    have hlt : t - ε < t := sub_lt_self t hε0
    have hk_eq : polyharmonicKernel E hm hε0 = polyharmonicKernel E hm (sub_pos.mpr hlt) :=
      polyharmonicKernel_eq_of_eq hm hε0 (sub_pos.mpr hlt) (sub_sub_cancel t ε).symm
    dsimp only [Φ]
    rw [dite_eq_left hε0, dite_eq_left hlt, hk_eq]
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ Φ t₀ + ∫ s in t₀..(t - ε), Ψ s)
      (𝓝[>] 0) (𝓝 (Φ t₀ + ∫ s in t₀..t, Ψ s)) := by
    have hprim : ContinuousOn (fun r ↦ ∫ s in t₀..r, Ψ s) (Set.Icc t₀ t) := by
      simpa [Set.uIcc_of_le ht.1.le] using intervalIntegral.continuousOn_primitive_interval
        (show IntegrableOn Ψ (Set.uIcc t₀ t) volume by
          rw [Set.uIcc_of_le ht.1.le, integrableOn_Icc_iff_integrableOn_Ioc]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hΨ_int)
    have hsub : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[>] 0) (𝓝[Set.Icc t₀ t] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀t)
        fun ε hε ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
      simpa using (tendsto_const_nhds (x := t)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    exact tendsto_const_nhds.add ((hprim t ⟨ht.1.le, le_rfl⟩).tendsto.comp hsub)
  have hres := tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀t) fun ε hε ↦ (hftc ε hε).symm))
  simpa only [Φ, dite_eq_left ht.1] using hres

end Duhamel

/-! ### 3. Classical Uniqueness on `[0, τ]` -/

section ClassicalUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma continuous_of_locallyLipschitz {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨L, hL, hlip⟩ := hf (|a| + 1) (by positivity)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (L + 1)), by positivity, fun {b} hb ↦ ?_⟩
  rw [Real.dist_eq] at hb ⊢
  have hb1 : |b - a| < 1 := hb.trans_le (min_le_left _ _)
  have hb_le : |b| ≤ |a| + 1 := by
    have htri : |b| ≤ |a| + |b - a| := by simpa [add_sub_cancel] using abs_add_le a (b - a)
    linarith
  have ha_le : |a| ≤ |a| + 1 := le_add_of_nonneg_right zero_le_one
  have hdiff := hlip b a hb_le ha_le
  have hbd : |b - a| < ε / (L + 1) := hb.trans_le (min_le_right _ _)
  have hL1 : 0 < L + 1 := by linarith
  calc
    |f b - f a| ≤ L * |b - a| := hdiff
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hbd.le hL
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε hL1)
    _ = ε := mul_div_cancel₀ ε hL1.ne'

private lemma abs_sub_le_of_deriv_le_on_Icc {f : ℝ → ℝ} {a b K : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : ∀ r ∈ Set.Ioo a b, DifferentiableAt ℝ f r)
    (hbound : ∀ r ∈ Set.Ioo a b, |deriv f r| ≤ K)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |f t - f s| ≤ K * |t - s| := by
  have hord : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v → |f v - f u| ≤ K * (v - u) := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
        (hcont.mono (Set.Icc_subset_Icc hu.1 hv.2))
        (fun r hr ↦ (hdiff r ⟨hu.1.trans_lt hr.1, hr.2.trans_le hv.2⟩).hasDerivAt)
      have hvu : 0 < v - u := sub_pos.mpr hlt
      exact (div_le_iff₀ hvu).mp (by
        rw [← abs_of_pos hvu, ← abs_div, ← hslope]
        exact hbound c ⟨hu.1.trans_lt hc.1, hc.2.trans_le hv.2⟩)
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hord s t hs ht hst
  · rw [abs_sub_comm (f t) (f s), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hord t s ht hs hts

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma bddAbove_abs_sub_of_bdd {f₁ f₂ : E → ℝ} {M₁ M₂ : ℝ}
    (hf₁ : ∀ x : E, |f₁ x| ≤ M₁) (hf₂ : ∀ x : E, |f₂ x| ≤ M₂) :
    BddAbove (Set.range fun x : E ↦ |f₁ x - f₂ x|) :=
  ⟨M₁ + M₂, by rintro _ ⟨x, rfl⟩; exact (abs_sub _ _).trans (add_le_add (hf₁ x) (hf₂ x))⟩

private lemma continuousOn_iSup_diff_of_classicalPolyharmonic {m : ℕ} {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|)
    {τ : ℝ} {u₁ u₂ : E → ℝ → ℝ}
    (h1_cont : ContinuousOn (Function.uncurry u₁) (Set.univ ×ˢ Set.Icc 0 τ))
    (h2_cont : ContinuousOn (Function.uncurry u₂) (Set.univ ×ˢ Set.Icc 0 τ))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h1_bdd : ∀ t ∈ Set.Icc 0 τ, ∀ j ≤ 2 * m, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun z ↦ u₁ z t) x‖ ≤ M₁)
    (h2_bdd : ∀ t ∈ Set.Icc 0 τ, ∀ j ≤ 2 * m, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun z ↦ u₂ z t) x‖ ≤ M₂)
    (h1_cd : ∀ t ∈ Set.Icc 0 τ, ContDiff ℝ (2 * m) (fun z ↦ u₁ z t))
    (h2_cd : ∀ t ∈ Set.Icc 0 τ, ContDiff ℝ (2 * m) (fun z ↦ u₂ z t))
    (h1_pde : ∀ x : E, ∀ t ∈ Set.Ioo 0 τ,
      DifferentiableAt ℝ (u₁ x) t ∧
        deriv (u₁ x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u₁ z t) x) +
            f (u₁ x t))
    (h2_pde : ∀ x : E, ∀ t ∈ Set.Ioo 0 τ,
      DifferentiableAt ℝ (u₂ x) t ∧
        deriv (u₂ x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u₂ z t) x) +
            f (u₂ x t)) :
    ContinuousOn (fun t ↦ ⨆ x : E, |u₁ x t - u₂ x t|) (Set.Icc 0 τ) := by
  set R : ℝ := max M₁ M₂
  have hR : 0 ≤ R := le_max_of_le_left hM₁
  obtain ⟨L, hL, hlip_f⟩ := hf R hR
  set d : ℝ := (Module.finrank ℝ E : ℝ) ^ m
  let K : ℝ := (d * M₁ + (|f 0| + L * R)) + (d * M₂ + (|f 0| + L * R))
  have hK : 0 ≤ K := by positivity
  have hf_le : ∀ r : ℝ, |r| ≤ R → |f r| ≤ |f 0| + L * R := fun r hr ↦ by
    have h0 : |(0 : ℝ)| ≤ R := by simpa using hR
    have hdiff := hlip_f r 0 hr h0
    have htri : |f r| ≤ |f 0| + |f r - f 0| := by
      simpa [add_sub_cancel] using abs_add_le (f 0) (f r - f 0)
    have hLr : L * |r - 0| ≤ L * R := mul_le_mul_of_nonneg_left (by simpa using hr) hL
    linarith
  have h1_0 : ∀ t ∈ Set.Icc 0 τ, ∀ x : E, |u₁ x t| ≤ M₁ := fun t ht x ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1_bdd t ht 0 (Nat.zero_le _) x
  have h2_0 : ∀ t ∈ Set.Icc 0 τ, ∀ x : E, |u₂ x t| ≤ M₂ := fun t ht x ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h2_bdd t ht 0 (Nat.zero_le _) x
  have hlip_pt : ∀ x : E, ∀ s ∈ Set.Icc 0 τ, ∀ t ∈ Set.Icc 0 τ,
      |(u₁ x t - u₂ x t) - (u₁ x s - u₂ x s)| ≤ K * |t - s| := fun x s hs t ht ↦ by
    have hcont_x : ContinuousOn (fun r ↦ u₁ x r - u₂ x r) (Set.Icc 0 τ) :=
      (h1_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hr ↦ ⟨trivial, hr⟩).sub
      (h2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hr ↦ ⟨trivial, hr⟩)
    refine abs_sub_le_of_deriv_le_on_Icc hcont_x
      (fun r hr ↦ (h1_pde x r hr).1.sub (h2_pde x r hr).1) (fun r hr ↦ ?_) hs ht
    have hr_icc : r ∈ Set.Icc 0 τ := ⟨hr.1.le, hr.2.le⟩
    rw [deriv_fun_sub (h1_pde x r hr).1 (h2_pde x r hr).1, (h1_pde x r hr).2,
      (h2_pde x r hr).2]
    have hΔ1 : |InnerProductSpace.iteratedLaplacian m (fun z ↦ u₁ z r) x| ≤ d * M₁ :=
      abs_iteratedLaplacian_le hM₁ (h1_cd r hr_icc) (h1_bdd r hr_icc) x
    have hΔ2 : |InnerProductSpace.iteratedLaplacian m (fun z ↦ u₂ z r) x| ≤ d * M₂ :=
      abs_iteratedLaplacian_le hM₂ (h2_cd r hr_icc) (h2_bdd r hr_icc) x
    have hf1 := hf_le (u₁ x r) ((h1_0 r hr_icc x).trans (le_max_left _ _))
    have hf2 := hf_le (u₂ x r) ((h2_0 r hr_icc x).trans (le_max_right _ _))
    have hb1 :
        |-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u₁ z r) x) +
            f (u₁ x r)| ≤ d * M₁ + (|f 0| + L * R) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hf1)
      simpa [abs_mul, abs_pow] using hΔ1
    have hb2 :
        |-((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u₂ z r) x) +
            f (u₂ x r)| ≤ d * M₂ + (|f 0| + L * R) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hf2)
      simpa [abs_mul, abs_pow] using hΔ2
    exact (abs_sub _ _).trans (by dsimp only [K]; linarith)
  have hbdd_at : ∀ t ∈ Set.Icc 0 τ, BddAbove (Set.range fun x : E ↦ |u₁ x t - u₂ x t|) :=
    fun t ht ↦ bddAbove_abs_sub_of_bdd (h1_0 t ht) (h2_0 t ht)
  let Knn : NNReal := ⟨K, hK⟩
  have hlip_sup : LipschitzOnWith Knn (fun t ↦ ⨆ x : E, |u₁ x t - u₂ x t|) (Set.Icc 0 τ) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht s hs
    rw [Real.dist_eq, Real.dist_eq]
    have hdir : ∀ a b, a ∈ Set.Icc 0 τ → b ∈ Set.Icc 0 τ →
        (⨆ x : E, |u₁ x a - u₂ x a|) ≤ (⨆ x : E, |u₁ x b - u₂ x b|) + K * |a - b| :=
      fun a b ha hb ↦ ciSup_le fun x ↦ by
        have hx1 : |u₁ x a - u₂ x a| ≤
            |u₁ x b - u₂ x b| + |(u₁ x a - u₂ x a) - (u₁ x b - u₂ x b)| := by
          simpa [sub_add_cancel] using
            abs_add_le (u₁ x b - u₂ x b) ((u₁ x a - u₂ x a) - (u₁ x b - u₂ x b))
        linarith [le_ciSup (hbdd_at b hb) x, hlip_pt x b hb a ha]
    have h1 := hdir t s ht hs
    have h2 := hdir s t hs ht
    rw [abs_sub_comm s t] at h2
    have hKnn : (Knn : ℝ) = K := rfl
    rw [hKnn]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hlip_sup.continuousOn

/-- **Unconditional $N$-dimensional classical uniqueness on `[0, τ]`** for semilinear
polyharmonic parabolic equations `∂_t u = -(-1)^m Δ^m u + f(u)` with locally Lipschitz
nonlinearity `f : ℝ → ℝ`: two bounded classical solutions agreeing at `t = 0` coincide
everywhere on `E × [0, τ]`. -/
theorem classicalPolyharmonic_unique_on_Icc {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|)
    {u₀ : E → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {u₁ u₂ : E → ℝ → ℝ}
    (h1_init : ∀ x, u₁ x 0 = u₀ x)
    (h2_init : ∀ x, u₂ x 0 = u₀ x)
    (h1_cont : ContinuousOn (Function.uncurry u₁) (Set.univ ×ˢ Set.Icc 0 τ))
    (h2_cont : ContinuousOn (Function.uncurry u₂) (Set.univ ×ˢ Set.Icc 0 τ))
    (h1_bdd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ t ∈ Set.Icc 0 τ, ∀ j ≤ 2 * m, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun z ↦ u₁ z t) x‖ ≤ M₁)
    (h2_bdd : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ t ∈ Set.Icc 0 τ, ∀ j ≤ 2 * m, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun z ↦ u₂ z t) x‖ ≤ M₂)
    (h1_cd : ∀ t ∈ Set.Icc 0 τ, ContDiff ℝ (2 * m) (fun z ↦ u₁ z t))
    (h2_cd : ∀ t ∈ Set.Icc 0 τ, ContDiff ℝ (2 * m) (fun z ↦ u₂ z t))
    (h1_pde : ∀ x : E, ∀ t ∈ Set.Ioo 0 τ,
      DifferentiableAt ℝ (u₁ x) t ∧
        deriv (u₁ x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u₁ z t) x) +
            f (u₁ x t))
    (h2_pde : ∀ x : E, ∀ t ∈ Set.Ioo 0 τ,
      DifferentiableAt ℝ (u₂ x) t ∧
        deriv (u₂ x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u₂ z t) x) +
            f (u₂ x t)) :
    ∀ t ∈ Set.Icc 0 τ, ∀ x : E, u₁ x t = u₂ x t := by
  rcases hτ.eq_or_lt with rfl | _
  · intro t ht x
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [h1_init x, h2_init x]
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  rcases h1_bdd with ⟨M₁, hM₁, h1_bdd⟩
  rcases h2_bdd with ⟨M₂, hM₂, h2_bdd⟩
  set R : ℝ := max M₁ M₂
  have hR : 0 ≤ R := le_max_of_le_left hM₁
  obtain ⟨L, hL, hlip_f⟩ := hf R hR
  have hf_cont : Continuous f := continuous_of_locallyLipschitz hf
  have h1_0 : ∀ t ∈ Set.Icc 0 τ, ∀ x : E, |u₁ x t| ≤ M₁ := fun t ht x ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1_bdd t ht 0 (Nat.zero_le _) x
  have h2_0 : ∀ t ∈ Set.Icc 0 τ, ∀ x : E, |u₂ x t| ≤ M₂ := fun t ht x ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h2_bdd t ht 0 (Nat.zero_le _) x
  let φ : ℝ → ℝ := fun t ↦ ⨆ x : E, |u₁ x t - u₂ x t|
  have hφ_cont : ContinuousOn φ (Set.Icc 0 τ) :=
    continuousOn_iSup_diff_of_classicalPolyharmonic hf h1_cont h2_cont hM₁ hM₂ h1_bdd h2_bdd
      h1_cd h2_cd h1_pde h2_pde
  have hbdd_w : ∀ t ∈ Set.Icc 0 τ, BddAbove (Set.range fun x : E ↦ |u₁ x t - u₂ x t|) :=
    fun t ht ↦ bddAbove_abs_sub_of_bdd (h1_0 t ht) (h2_0 t ht)
  let C₁ : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ ↦ abs_nonneg _
  let w : E → ℝ → ℝ := fun y s ↦ u₁ y s - u₂ y s
  let g : E → ℝ → ℝ := fun y s ↦ f (u₁ y s) - f (u₂ y s)
  have hgron_ineq : ∀ t ∈ Set.Icc 0 τ, φ t ≤ 0 + (C₁ * L) * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [intervalIntegral.integral_same, mul_zero, add_zero]
      exact ciSup_le fun x ↦ by simp [h1_init x, h2_init x]
    · have hw_cont : ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 τ) :=
        h1_cont.sub h2_cont
      have hg_cont : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Icc 0 τ) :=
        (hf_cont.comp_continuousOn h1_cont).sub (hf_cont.comp_continuousOn h2_cont)
      have hw_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc 0 τ, ∀ j ≤ 2 * m, ∀ y : E,
          ‖iteratedFDeriv ℝ j (fun z ↦ w z s) y‖ ≤ M := by
        refine ⟨M₁ + M₂, by linarith, fun s hs j hj y ↦ ?_⟩
        change ‖iteratedFDeriv ℝ j ((fun z ↦ u₁ z s) - (fun z ↦ u₂ z s)) y‖ ≤ M₁ + M₂
        rw [iteratedFDeriv_sub_apply
          ((h1_cd s hs).of_le (by exact_mod_cast hj)).contDiffAt
          ((h2_cd s hs).of_le (by exact_mod_cast hj)).contDiffAt]
        exact (norm_sub_le _ _).trans (add_le_add (h1_bdd s hs j hj y) (h2_bdd s hs j hj y))
      have hg_lip : ∀ s ∈ Set.Icc 0 τ, ∀ y : E, |g y s| ≤ L * φ s := fun s hs y ↦ by
        have hdiff := hlip_f (u₁ y s) (u₂ y s) ((h1_0 s hs y).trans (le_max_left _ _))
          ((h2_0 s hs y).trans (le_max_right _ _))
        exact hdiff.trans (mul_le_mul_of_nonneg_left (le_ciSup (hbdd_w s hs) y) hL)
      have hg_bdd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ s ∈ Set.Icc 0 τ, ∀ y : E, |g y s| ≤ M_g := by
        refine ⟨L * (M₁ + M₂), by positivity, fun s hs y ↦ ?_⟩
        refine (hlip_f (u₁ y s) (u₂ y s) ((h1_0 s hs y).trans (le_max_left _ _))
          ((h2_0 s hs y).trans (le_max_right _ _))).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (h1_0 s hs y) (h2_0 s hs y))) hL
      have hw_cd : ∀ s ∈ Set.Ioo 0 τ, ContDiff ℝ (2 * m) (fun z ↦ w z s) :=
        fun s hs ↦ (h1_cd s ⟨hs.1.le, hs.2.le⟩).sub (h2_cd s ⟨hs.1.le, hs.2.le⟩)
      have hw_diff : ∀ y : E, ∀ s ∈ Set.Ioo 0 τ, DifferentiableAt ℝ (fun r ↦ w y r) s :=
        fun y s hs ↦ (h1_pde y s hs).1.sub (h2_pde y s hs).1
      have hw_pde : ∀ y : E, ∀ s ∈ Set.Ioo 0 τ,
          deriv (fun r ↦ w y r) s =
            -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ w z s) y) +
              g y s := fun y s hs ↦ by
        have hΔsub :
            InnerProductSpace.iteratedLaplacian m (fun z ↦ w z s) y =
              InnerProductSpace.iteratedLaplacian m (fun z ↦ u₁ z s) y -
                InnerProductSpace.iteratedLaplacian m (fun z ↦ u₂ z s) y :=
          (InnerProductSpace.iteratedLaplacian_sub_nhds
            (h1_cd s ⟨hs.1.le, hs.2.le⟩).contDiffAt
            (h2_cd s ⟨hs.1.le, hs.2.le⟩).contDiffAt).eq_of_nhds
        change deriv (fun r ↦ u₁ y r - u₂ y r) s = _
        rw [deriv_fun_sub (h1_pde y s hs).1 (h2_pde y s hs).1, (h1_pde y s hs).2,
          (h2_pde y s hs).2, hΔsub]
        dsimp only [g]
        ring
      refine ciSup_le fun x ↦ ?_
      have hduh := duhamel_of_classicalPolyharmonic hm hw_cont hg_cont hw_bdd hg_bdd hw_cd
        hw_diff hw_pde ⟨ht_pos, ht.2⟩ x
      have hw0 : (fun y : E ↦ w y 0) = 0 := funext fun y ↦ by simp [w, h1_init y, h2_init y]
      rw [hw0, schwartzConv_zero_right, zero_add] at hduh
      have hnorm_le :
          |w x t| ≤ (C₁ * L) * ∫ s in (0 : ℝ)..t, φ s := by
        rw [hduh, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Filter.Eventually.of_forall fun s hs ↦ ?_)
          (((hφ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1).const_mul
            (C₁ * L))
        rw [Real.norm_eq_abs]
        by_cases hst : s < t
        · rw [dite_eq_left hst]
          have hsc := abs_schwartzConv_le (polyharmonicKernel E hm (sub_pos.mpr hst))
            (hg_lip s ⟨hs.1.le, hs.2.trans ht.2⟩) x
          rw [integral_abs_polyharmonicKernel hm (sub_pos.mpr hst)] at hsc
          exact hsc.trans_eq (by ring)
        · rw [dite_eq_right hst, abs_zero]
          exact mul_nonneg (mul_nonneg hC₁ hL) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      exact hnorm_le.trans_eq (by ring)
  intro t ht x
  have hφ_le := integral_gronwall_le (mul_nonneg hC₁ hL) hφ_cont monotoneOn_const hgron_ineq ht
  rw [zero_mul] at hφ_le
  have h0 : |u₁ x t - u₂ x t| ≤ 0 := (le_ciSup (hbdd_w t ht) x).trans hφ_le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end ClassicalUniqueness

/-! ### 4. Non-Vacuity Witness on `ℝ¹` -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` exercising `integral_gronwall_le`,
`duhamel_of_classicalPolyharmonic`, and `classicalPolyharmonic_unique_on_Icc` for the
semilinear heat equation `∂_t u = Δ u + 2 u` with solution `u(x, t) = exp(t) sin(x₀)`. -/
example :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      Real.exp t * Real.sin (x 0) = Real.exp t * Real.sin (x 0)) ∧
    (Real.exp 1 * Real.sin ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) =
      schwartzConv (polyharmonicKernel (EuclideanSpace ℝ (Fin 1)) (le_refl 1)
        (sub_pos.mpr (zero_lt_one : (0 : ℝ) < 1)))
        (fun y ↦ Real.sin (y 0)) (EuclideanSpace.single (0 : Fin 1) 1) +
      ∫ s in (0 : ℝ)..1,
        if hs : s < 1 then
          schwartzConv (polyharmonicKernel (EuclideanSpace ℝ (Fin 1)) (le_refl 1)
            (sub_pos.mpr hs))
            (fun y ↦ 2 * (Real.exp s * Real.sin (y 0))) (EuclideanSpace.single (0 : Fin 1) 1)
        else 0) ∧
    ((1 : ℝ) ≤ (1 : ℝ) * Real.exp (1 * (1 - 0))) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let p : E →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
  have hp_norm : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound p zero_le_one fun v ↦ by
    rw [one_mul]
    exact PiLp.norm_apply_le v 0
  let u : E → ℝ → ℝ := fun x t ↦ Real.exp t * Real.sin (p x)
  let u₀ : E → ℝ := fun x ↦ Real.sin (p x)
  let f : ℝ → ℝ := fun r ↦ 2 * r
  have hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b| := fun _ _ ↦
    ⟨2, zero_le_two, fun a b _ _ ↦ by
      dsimp only [f]
      rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]⟩
  have hinit : ∀ x : E, u x 0 = u₀ x := fun x ↦ by simp [u, u₀]
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((Real.continuous_exp.comp continuous_snd).mul
      (Real.continuous_sin.comp (p.continuous.comp continuous_fst))).continuousOn
  have hsin_cd : ContDiff ℝ ∞ (fun z : E ↦ Real.sin (p z)) := Real.contDiff_sin.comp p.contDiff
  have hsin_cd2 : ContDiff ℝ 2 (fun z : E ↦ Real.sin (p z)) :=
    hsin_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu_cd : ∀ t : ℝ, ContDiff ℝ (2 * 1) (fun z : E ↦ u z t) := fun t ↦
    contDiff_const.mul hsin_cd2
  have hfderiv_sin : ∀ x : E, fderiv ℝ (fun z ↦ Real.sin (p z)) x = Real.cos (p x) • p :=
    fun x ↦ (HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (p x)) p.hasFDerivAt).fderiv
  have hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≤ 2 * 1, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M := by
    refine ⟨Real.exp 1, (Real.exp_pos 1).le, fun t ht j hj x ↦ ?_⟩
    have hexp_le : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
    have hfun : (fun z : E ↦ u z t) = Real.exp t • (fun z : E ↦ Real.sin (p z)) := rfl
    have hsin_cdj : ContDiffAt ℝ j (fun z ↦ Real.sin (p z)) x :=
      (hsin_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [hfun, iteratedFDeriv_const_smul_apply hsin_cdj, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos t).le]
    have hsin_bd : ‖iteratedFDeriv ℝ j (fun z : E ↦ Real.sin (p z)) x‖ ≤ 1 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simpa [norm_iteratedFDeriv_zero] using Real.abs_sin_le_one (p x)
      · rw [norm_iteratedFDeriv_one, hfderiv_sin, norm_smul, Real.norm_eq_abs]
        calc
          |Real.cos (p x)| * ‖p‖ ≤ 1 * 1 :=
            mul_le_mul (Real.abs_cos_le_one _) hp_norm (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · have hfd2 : HasFDerivAt (fderiv ℝ (fun z : E ↦ Real.sin (p z)))
            ((-Real.sin (p x) • p).smulRight p) x := by
          have hfn : fderiv ℝ (fun z : E ↦ Real.sin (p z)) = fun z ↦ Real.cos (p z) • p :=
            funext hfderiv_sin
          rw [hfn]
          exact (HasDerivAt.comp_hasFDerivAt x
            (Real.hasDerivAt_cos (p x)) p.hasFDerivAt).smul_const p
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hfd2.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, smul_apply,
          norm_smul, norm_neg, Real.norm_eq_abs, one_mul]
        calc
          |Real.sin (p x)| * ‖p v‖ * ‖p‖
              ≤ (1 * (‖p‖ * ‖v‖)) * 1 :=
                mul_le_mul (mul_le_mul (Real.abs_sin_le_one _) (p.le_opNorm v) (norm_nonneg _)
                  zero_le_one) hp_norm (norm_nonneg _) (by positivity)
          _ ≤ (1 * (1 * ‖v‖)) * 1 := by gcongr
          _ = ‖v‖ := by ring
    exact (mul_le_mul_of_nonneg_left hsin_bd (Real.exp_pos t).le).trans (by simpa using hexp_le)
  have hlap_sin : ∀ x : E, Δ (fun z : E ↦ Real.sin (p z)) x = -Real.sin (p x) := fun x ↦ by
    set b := stdOrthonormalBasis ℝ E
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun z : E ↦ Real.sin (p z))) x :=
      (hsin_cd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
    have hterm : ∀ i : Fin (Module.finrank ℝ E),
        fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z : E ↦ Real.sin (p z)) y (b i)) x (b i) =
          -Real.sin (p x) * p (b i) ^ 2 := fun i ↦ by
      have hfn : (fun y : E ↦ fderiv ℝ (fun z ↦ Real.sin (p z)) y (b i)) =
          fun y ↦ (Real.cos ∘ p) y * p (b i) := by
        ext y
        rw [hfderiv_sin, smul_apply, smul_eq_mul, Function.comp_apply]
      have hfd :=
        ((Real.hasDerivAt_cos (p x)).comp_hasFDerivAt x p.hasFDerivAt).mul_const (p (b i))
      rw [hfn, hfd.fderiv]
      simp only [smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_sq : ∑ i : Fin (Module.finrank ℝ E), p (b i) ^ 2 = 1 := by
      let e₀ : E := EuclideanSpace.single (0 : Fin 1) 1
      have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [e₀]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hinner : ∀ i : Fin (Module.finrank ℝ E), p (b i) = ⟪e₀, b i⟫_ℝ := fun i ↦ by
        dsimp only [e₀]
        rw [EuclideanSpace.inner_single_left]
        simp
        rfl
      simp_rw [hinner]
      rw [b.sum_sq_inner_left e₀, he₀_sq]
    rw [hsum_sq, mul_one]
  have hpde : ∀ x : E, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (u x) t ∧
        deriv (u x) t =
          -((-1 : ℝ) ^ 1 * InnerProductSpace.iteratedLaplacian 1 (fun z ↦ u z t) x) +
            f (u x t) := fun x t _ ↦ by
    have hd : HasDerivAt (u x) (Real.exp t * Real.sin (p x)) t := by
      simpa [u] using (Real.hasDerivAt_exp t).mul_const (Real.sin (p x))
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, InnerProductSpace.iteratedLaplacian_one]
    have hΔu : Δ (fun z : E ↦ u z t) x = -(Real.exp t * Real.sin (p x)) := by
      have hfn : (fun z : E ↦ u z t) = Real.exp t • (fun z : E ↦ Real.sin (p z)) := rfl
      rw [hfn, (InnerProductSpace.laplacian_smul_nhds (Real.exp t)
        hsin_cd2.contDiffAt).eq_of_nhds, Pi.smul_apply, smul_eq_mul, hlap_sin]
      ring
    rw [hΔu]
    dsimp only [f]
    ring
  have huniq := classicalPolyharmonic_unique_on_Icc (E := E) (le_refl 1) hf zero_le_one
    hinit hinit hu_cont hu_cont hu_bdd hu_bdd (fun t _ ↦ hu_cd t) (fun t _ ↦ hu_cd t) hpde hpde
  have hg_cont : ContinuousOn (Function.uncurry fun x s ↦ f (u x s))
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuous_const.mul continuous_id).comp_continuousOn hu_cont
  have hg_bdd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : E, |f (u y s)| ≤ M_g := by
    refine ⟨2 * Real.exp 1, by positivity, fun s hs y ↦ ?_⟩
    dsimp only [f, u]
    rw [abs_mul, abs_of_nonneg zero_le_two, abs_mul, abs_of_pos (Real.exp_pos s)]
    have h1 := mul_le_mul (Real.exp_le_exp.mpr hs.2) (Real.abs_sin_le_one (p y))
      (abs_nonneg _) (Real.exp_pos 1).le
    linarith
  have hduh := duhamel_of_classicalPolyharmonic (E := E) (le_refl 1) hu_cont hg_cont hu_bdd hg_bdd
    (fun s _ ↦ hu_cd s) (fun y s hs ↦ (hpde y s hs).1) (fun y s hs ↦ (hpde y s hs).2)
    ⟨zero_lt_one, le_rfl⟩ (EuclideanSpace.single (0 : Fin 1) 1)
  have hgron := integral_gronwall_le (u := fun _ : ℝ ↦ (1 : ℝ)) (a := fun _ : ℝ ↦ (1 : ℝ))
    (b := 1) (τ := 0) (τ₁ := 1) zero_le_one continuousOn_const monotoneOn_const
    (fun s hs ↦ by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul]
      linarith [hs.1])
    (Set.right_mem_Icc.mpr zero_le_one)
  have hp_apply : ∀ y : E, p y = y 0 := fun _ ↦ rfl
  refine ⟨fun t ht x ↦ huniq t ht x, ?_, hgron⟩
  simpa [u, f, hp_apply] using hduh

end PaperLib.PolyharmonicParabolic
