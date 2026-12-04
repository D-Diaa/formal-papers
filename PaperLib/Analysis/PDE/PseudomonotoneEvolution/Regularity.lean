module

public import PaperLib.Analysis.PDE.PseudomonotoneEvolution.Basic

import PaperLib.Analysis.PDE.PseudomonotoneEvolution.Galerkin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Regularity Theory for Autonomous Semi-Coercive Evolutions

Existence, `W^{1,∞,∞}(0, T; H, H) ∩ W^{1,∞,2}(0, T; V, V)` temporal regularity, and uniqueness
for the autonomous Cauchy problem `D_t u(t) + A(u(t)) = g(t)`, `u(0) = u₀` on an evolution
triple `V ↪ H ↪ V*` under demicontinuity, boundedness, semi-coercivity, shifted
difference-monotonicity, `g ∈ W^{1,∞,2}(0, T; V*, V*)`, and initial compatibility
`g̃(0) - A(u₀) ∈ H`.

## Main declarations

* `TauCeti.PDE.evolution_ae_eq_of_semiCoercive`: uniqueness and continuous-representative
  agreement of `W^{1,∞,2}` solutions under shifted monotonicity and semi-coercivity norm control.
* `TauCeti.PDE.existsUnique_w1infty2_evolution_of_semiCoercive`: global Galerkin existence,
  `W^{1,∞,∞}(H) ∩ W^{1,∞,2}(V)` regularity, and uniqueness for autonomous semi-coercive
  evolutions.
* `TauCeti.PDE.existsUnique_w1infty2_evolution_innerSL_witness`: concrete positive witness on any
  nontrivial separable real Hilbert space verifying joint satisfiability of all hypotheses.
-/

@[expose] public section
noncomputable section

namespace TauCeti.PDE

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Part 1: Shifted monotonicity and uniqueness -/

section Uniqueness

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne

/-- From semi-coercivity norm control `‖v‖ ≤ cNorm * (p_V v + ‖ι v‖)` and shifted seminorm
monotonicity, deduce shifted norm monotonicity with constants `μ_V > 0` and `ω_H > 0`. -/
private lemma shifted_norm_monotonicity {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {p_V : Seminorm ℝ V} {cNorm C₀ C₂ : ℝ} (hcNorm : 0 < cNorm)
    (hnorm : ∀ v : V, ‖v‖ ≤ cNorm * (p_V v + ‖ι v‖)) (hC₀ : 0 < C₀)
    (hA_mon : ∀ u v : V, C₀ * p_V (u - v) ^ 2 - C₂ * ‖ι (u - v)‖ ^ 2 ≤ (A u - A v) (u - v)) :
    ∃ μ_V ω_H : ℝ, 0 < μ_V ∧ 0 < ω_H ∧
      ∀ u v : V, μ_V * ‖u - v‖ ^ 2 - ω_H * ‖ι (u - v)‖ ^ 2 ≤ (A u - A v) (u - v) := by
  refine ⟨C₀ / (2 * cNorm ^ 2), C₀ + max C₂ 0, by positivity, by positivity, fun u v ↦ ?_⟩
  set w : V := u - v
  have hw1 : ‖w‖ ^ 2 ≤ cNorm ^ 2 * (p_V w + ‖ι w‖) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg w) (hnorm w) 2
  have hw2 : (p_V w + ‖ι w‖) ^ 2 ≤ 2 * (p_V w ^ 2 + ‖ι w‖ ^ 2) := by
    nlinarith [sq_nonneg (p_V w - ‖ι w‖)]
  have hw_sq : ‖w‖ ^ 2 ≤ 2 * cNorm ^ 2 * (p_V w ^ 2 + ‖ι w‖ ^ 2) :=
    hw1.trans ((mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)).trans_eq (by ring))
  have hμ : C₀ / (2 * cNorm ^ 2) * ‖w‖ ^ 2 ≤ C₀ * p_V w ^ 2 + C₀ * ‖ι w‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hw_sq (by positivity)).trans_eq (by field_simp)
  have hC₂ : C₂ * ‖ι w‖ ^ 2 ≤ max C₂ 0 * ‖ι w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (sq_nonneg _)
  linarith [hA_mon u v]

/-- **Uniqueness for autonomous semi-coercive evolutions.** Any two `W^{1,∞,2}(0, T; V, V)`
solutions of `ι.gelfandDual (ι (u' t)) + A (u t) = g t` with continuous pivot representatives
agreeing at `t = 0` coincide on `[0, T]` in `H` and almost everywhere on `(0, T)` in `V`. -/
theorem evolution_ae_eq_of_semiCoercive {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T) {A : V → StrongDual ℝ V}
    {p_V : Seminorm ℝ V} {c₀ c₁ c₂ : ℝ} (hA_coe : IsSemiCoercive ι A p_V c₀ c₁ c₂)
    {C₀ C₂ : ℝ} (hC₀ : 0 < C₀)
    (hA_mon : ∀ u v : V, C₀ * p_V (u - v) ^ 2 - C₂ * ‖ι (u - v)‖ ^ 2 ≤ (A u - A v) (u - v))
    {g : ℝ → StrongDual ℝ V} {u u' v v' : ℝ → V} {u_cont v_cont : ℝ → H}
    (hu : IsW1pqOn (ContinuousLinearMap.id ℝ V) 0 T ⊤ 2 u u')
    (hv : IsW1pqOn (ContinuousLinearMap.id ℝ V) 0 T ⊤ 2 v v')
    (hu_cont : ContinuousOn u_cont (Icc 0 T)) (hv_cont : ContinuousOn v_cont (Icc 0 T))
    (hu_ae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo 0 T)] u_cont)
    (hv_ae : (fun t ↦ ι (v t)) =ᵐ[volume.restrict (Ioo 0 T)] v_cont)
    (h0 : u_cont 0 = v_cont 0)
    (heq_u : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ι.gelfandDual (ι (u' t)) + A (u t) = g t)
    (heq_v : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ι.gelfandDual (ι (v' t)) + A (v t) = g t) :
    v =ᵐ[volume.restrict (Ioo 0 T)] u ∧ EqOn v_cont u_cont (Icc 0 T) := by
  let _ := isFiniteMeasure_Ioo 0 T
  obtain ⟨cNorm, hcNorm, hnorm⟩ := hA_coe.exists_norm_le
  obtain ⟨μ_V, ω_H, hμ_V, hω_H, hmon⟩ :=
    shifted_norm_monotonicity hcNorm hnorm hC₀ hA_mon
  set w := v - u; set w' := v' - u'; set w_cont := v_cont - u_cont
  have hw := hv.sub hu
  have hw2 : MemLp w 2 (volume.restrict (Ioo 0 T)) := hw.memLp.mono_exponent le_top
  have hw'2 : MemLp w' 2 (volume.restrict (Ioo 0 T)) := hw.memLp_deriv
  have hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (w t))) (fun t ↦ ι.gelfandDual (ι (w' t))) 1 := by
    simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] using
      hw.hasWeakLineDerivOn.clm_comp (ι.gelfandDual.comp ι)
  have hw_cont : ContinuousOn w_cont (Icc 0 T) := hv_cont.sub hu_cont
  have hw_ae : (fun t ↦ ι (w t)) =ᵐ[volume.restrict (Ioo 0 T)] w_cont := by
    filter_upwards [hv_ae, hu_ae] with t hvt hut
    simp only [w, w_cont, Pi.sub_apply, map_sub, hvt, hut]
  have hw_deriv2 : MemLp (fun t ↦ ι.gelfandDual (ι (w' t))) 2 (volume.restrict (Ioo 0 T)) :=
    (ι.gelfandDual.comp ι).comp_memLp' hw'2
  have hw_sq_int : IntegrableOn (fun t ↦ ‖w t‖ ^ 2) (Ioo 0 T) :=
    (memLp_two_iff_integrable_sq_norm hw2.aestronglyMeasurable).1 hw2
  have hwc_sq_int : IntegrableOn (fun t ↦ ‖w_cont t‖ ^ 2) (Ioo 0 T) :=
    (hw_cont.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpair_int : IntegrableOn (fun t ↦ 2 * ι.gelfandDual (ι (w' t)) (w t)) (Ioo 0 T) :=
    (memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hw_deriv2 hw2)).const_mul 2
  have hpt : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      2 * ι.gelfandDual (ι (w' r)) (w r) ≤
        -(2 * μ_V) * ‖w r‖ ^ 2 + (2 * ω_H) * ‖w_cont r‖ ^ 2 := by
    filter_upwards [heq_v, heq_u, hw_ae] with r hvr hur hwr
    have heq_diff : ι.gelfandDual (ι (w' r)) = -(A (v r) - A (u r)) := by
      have h1 : ι.gelfandDual (ι (w' r)) =
          ι.gelfandDual (ι (v' r)) - ι.gelfandDual (ι (u' r)) := by
        simp only [w', Pi.sub_apply, map_sub]
      rw [h1, eq_sub_of_add_eq hvr, eq_sub_of_add_eq hur]; abel
    rw [heq_diff, neg_apply, ← hwr]
    have hm := hmon (v r) (u r)
    change μ_V * ‖w r‖ ^ 2 - ω_H * ‖ι (w r)‖ ^ 2 ≤ (A (v r) - A (u r)) (w r) at hm
    linarith
  have hineq : ∀ t ∈ Icc 0 T,
      ‖w_cont t‖ ^ 2 + (2 * μ_V) * ∫ r in 0..t, ‖w r‖ ^ 2 ≤
        (2 * ω_H) * ∫ r in 0..t, ‖w_cont r‖ ^ 2 := fun t ht ↦ by
    have hid := hwd.norm_sq_sub_norm_sq_eq_of_gelfandDual hw2 hw_deriv2 hw_cont hw_ae
      (left_mem_Icc.2 hT.le) ht
    have hw0 : w_cont 0 = 0 := by simp [w_cont, h0]
    simp only [hw0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hid
    rw [← intervalIntegral.integral_const_mul] at hid
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have h0mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
    have h1 : ∫ r in 0..t, 2 * ι.gelfandDual (ι (w' r)) (w r) ≤
        ∫ r in 0..t, (-(2 * μ_V) * ‖w r‖ ^ 2 + (2 * ω_H) * ‖w_cont r‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_ae_restrict (hpair_int.mono_set hsub)
        (((hw_sq_int.mono_set hsub).const_mul (-(2 * μ_V))).add
          ((hwc_sq_int.mono_set hsub).const_mul (2 * ω_H)))
        (ae_restrict_of_ae_restrict_of_subset hsub hpt)
    rw [intervalIntegral.integral_add
        ((hw_sq_int.intervalIntegrable_of_mem_Icc h0mem ht).const_mul (-(2 * μ_V)))
        ((hwc_sq_int.intervalIntegrable_of_mem_Icc h0mem ht).const_mul (2 * ω_H)),
      intervalIntegral.integral_const_mul (-(2 * μ_V)),
      intervalIntegral.integral_const_mul (2 * ω_H)] at h1
    linarith
  have hgron : ∀ t ∈ Icc 0 T, ‖w_cont t‖ ^ 2 ≤ 0 * Real.exp ((2 * ω_H) * (t - 0)) :=
    TauCeti.le_mul_exp_of_le_add_mul_integral (hw_cont.norm.pow 2) (by positivity) fun t ht ↦ by
      have hint_nn : 0 ≤ (2 * μ_V) * ∫ r in 0..t, ‖w r‖ ^ 2 :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
      linarith [hineq t ht]
  have hEqOn : EqOn v_cont u_cont (Icc 0 T) := fun t ht ↦
    sub_eq_zero.1 (show w_cont t = 0 from norm_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (by simpa using hgron t ht) (sq_nonneg _))))
  refine ⟨?_, hEqOn⟩
  have hT_ineq := hineq T (right_mem_Icc.2 hT.le)
  have hwc_zero : ∫ r in 0..T, ‖w_cont r‖ ^ 2 = 0 :=
    (intervalIntegral.integral_congr fun r hr ↦ by
      simp [w_cont, hEqOn ((uIcc_of_le hT.le) ▸ hr)]).trans intervalIntegral.integral_zero
  rw [hwc_zero, mul_zero] at hT_ineq
  have hw_int_zero : ∫ r in Ioo 0 T, ‖w r‖ ^ 2 = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    have hnn1 : 0 ≤ ‖w_cont T‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ∫ r in 0..T, ‖w r‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
    nlinarith
  filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hw_sq_int).1 hw_int_zero] with t ht
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ht))

end Uniqueness

/-! ### Part 2: Weak derivative, endpoints, limit equation, and Minty identification -/

section LimitIdentification

private lemma memLp_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (c : E) :
    MemLp (fun t ↦ f t • c) p μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ c).comp_memLp' hf

private lemma memLp_smul_integrable_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} {f : ℝ → ℝ} {Φ : ℝ → StrongDual ℝ V} {u : ℝ → V}
    (hf : MemLp f ⊤ μ) (hΦ : MemLp Φ 2 μ) (hu : MemLp u 2 μ) :
    Integrable (fun t ↦ f t * Φ t (u t)) μ :=
  (show MemLp (fun t ↦ f t • Φ t) 2 μ from hf.smul hΦ).integrable_apply hu

private lemma integral_minty_split {μ : Measure ℝ}
    {ηU ηv Av ιU ιUv ιv : ℝ → ℝ} {ω_H : ℝ}
    (hηU : Integrable ηU μ) (hηv : Integrable ηv μ) (hAv : Integrable Av μ)
    (hιU : Integrable ιU μ) (hιUv : Integrable ιUv μ) (hιv : Integrable ιv μ) :
    ∫ t, (ηU t - ηv t - Av t + (ω_H * ιU t - 2 * ω_H * ιUv t + ω_H * ιv t)) ∂μ =
      (∫ t, ηU t ∂μ) + ω_H * (∫ t, ιU t ∂μ) - 2 * ω_H * (∫ t, ιUv t ∂μ) +
        ω_H * (∫ t, ιv t ∂μ) - (∫ t, ηv t ∂μ) - ∫ t, Av t ∂μ := by
  have h1a : Integrable (fun t ↦ ηU t - ηv t) μ := hηU.sub hηv
  have h1 : Integrable (fun t ↦ ηU t - ηv t - Av t) μ := h1a.sub hAv
  have h2a : Integrable (fun t ↦ ω_H * ιU t - 2 * ω_H * ιUv t) μ :=
    (hιU.const_mul ω_H).sub (hιUv.const_mul (2 * ω_H))
  have h2 : Integrable (fun t ↦ ω_H * ιU t - 2 * ω_H * ιUv t + ω_H * ιv t) μ :=
    h2a.add (hιv.const_mul ω_H)
  rw [integral_add h1 h2, integral_sub h1a hAv, integral_sub hηU hηv,
    integral_add h2a (hιv.const_mul ω_H),
    integral_sub (hιU.const_mul ω_H) (hιUv.const_mul (2 * ω_H)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma galerkin_weak_deriv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {T : ℝ} (_hT : 0 < T) (y y' : ℕ → ℝ → V)
    (U_seq U'_seq : ℕ → Lp V 2 (volume.restrict (Ioo 0 T)))
    (U U' : Lp V 2 (volume.restrict (Ioo 0 T))) (φ : ℕ → ℕ)
    (hy_cont : ∀ n, Continuous (y n)) (hy'_cont : ∀ n, Continuous (y' n))
    (hy_deriv : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (y n) (y' n t) (Icc 0 T) t)
    (hae_U : ∀ k, (U_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y (φ k))
    (hae_U' : ∀ k, (U'_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y' (φ k))
    (hU_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (U_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U)))
    (hU'_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (U'_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U'))) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (U : ℝ → V) U' 1 := by
  let μ := volume.restrict (Ioo 0 T)
  let _ := isFiniteMeasure_Ioo 0 T
  have hu_int : IntegrableOn (U : ℝ → V) (Ioo 0 T) volume := (Lp.memLp U).integrable one_le_two
  have hu'_int : IntegrableOn (U' : ℝ → V) (Ioo 0 T) volume := (Lp.memLp U').integrable one_le_two
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    hu_int.locallyIntegrableOn, hu'_int.locallyIntegrableOn, fun ψ ↦ ext_inner_left ℝ fun w ↦ ?_⟩
  have hint_lhs : Integrable (fun t ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • U t) μ :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      hu_int.locallyIntegrableOn ψ 1).restrict
  have hint_rhs : Integrable (fun t ↦ (ψ : ℝ → ℝ) t • U' t) μ :=
    (ψ.integrable_smul hu'_int.locallyIntegrableOn).restrict
  have hΦ₁ : MemLp (fun t ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • innerSL ℝ w) 2 μ := by
    have hc : Continuous fun t ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 := by
      simpa [lineDeriv_one] using ψ.contDiff.continuous_deriv (by simp)
    exact memLp_smul_const (ContinuousOn.memLp_top_restrict_of_subset_isCompact hc.continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self |>.mono_exponent le_top) (innerSL ℝ w)
  have hΦ₂ : MemLp (fun t ↦ (ψ : ℝ → ℝ) t • innerSL ℝ w) 2 μ :=
    memLp_smul_const (ContinuousOn.memLp_top_restrict_of_subset_isCompact
      ψ.continuous.continuousOn isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self |>.mono_exponent le_top) (innerSL ℝ w)
  have heq_k : ∀ k, ∫ t in Ioo 0 T, (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • innerSL ℝ w) (U_seq k t) =
      -(∫ t in Ioo 0 T, ((ψ : ℝ → ℝ) t • innerSL ℝ w) (U'_seq k t)) := fun k ↦ by
    have hy_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (y (φ k)) (y' (φ k)) 1 :=
      hasWeakLineDerivOn_of_hasLineDerivAt
        ((hy_cont (φ k)).continuousOn.locallyIntegrableOn measurableSet_Ioo)
        ((hy'_cont (φ k)).continuousOn.locallyIntegrableOn measurableSet_Ioo)
        fun t ht ↦ by
          have hd := (hy_deriv (φ k) t (Ioo_subset_Icc_self ht)).hasDerivAt
            (Icc_mem_nhds ht.1 ht.2)
          simpa using hd.hasFDerivAt.hasLineDerivAt 1
    have happly := congrArg (innerSL ℝ w) (hy_wd.integral_lineDeriv_smul_eq_neg_integral_smul ψ)
    have hl_k : Integrable (fun t ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • y (φ k) t) μ :=
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hy_cont (φ k)).continuousOn.locallyIntegrableOn measurableSet_Ioo) ψ 1).restrict
    have hr_k : Integrable (fun t ↦ (ψ : ℝ → ℝ) t • y' (φ k) t) μ :=
      (ψ.integrable_smul
        ((hy'_cont (φ k)).continuousOn.locallyIntegrableOn measurableSet_Ioo)).restrict
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← setIntegral_smul_eq_integral_smul] at happly
    simp only [TopologicalSpace.Opens.coe_mk] at happly
    rw [ContinuousLinearMap.map_neg, ← (innerSL ℝ w).integral_comp_comm hl_k,
      ← (innerSL ℝ w).integral_comp_comm hr_k] at happly
    have hc1 : ∫ t in Ioo 0 T, (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • innerSL ℝ w) (U_seq k t) =
        ∫ t in Ioo 0 T, (innerSL ℝ w) (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • y (φ k) t) :=
      integral_congr_ae ((hae_U k).mono fun t ht ↦ by
        dsimp only; rw [ht, smul_apply, map_smul])
    have hc2 : ∫ t in Ioo 0 T, ((ψ : ℝ → ℝ) t • innerSL ℝ w) (U'_seq k t) =
        ∫ t in Ioo 0 T, (innerSL ℝ w) ((ψ : ℝ → ℝ) t • y' (φ k) t) :=
      integral_congr_ae ((hae_U' k).mono fun t ht ↦ by
        dsimp only; rw [ht, smul_apply, map_smul])
    rw [hc1, hc2]
    exact happly
  have hlim_eq := tendsto_nhds_unique (tendsto_integral_apply_of_tendsto_toWeakSpace hU_lim hΦ₁)
    (((tendsto_integral_apply_of_tendsto_toWeakSpace hU'_lim hΦ₂).neg).congr
      fun k ↦ (heq_k k).symm)
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul, ← setIntegral_smul_eq_integral_smul]
  change innerSL ℝ w (∫ t in Ioo 0 T, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • U t) =
    innerSL ℝ w (-(∫ t in Ioo 0 T, (ψ : ℝ → ℝ) t • U' t))
  rw [ContinuousLinearMap.map_neg, ← (innerSL ℝ w).integral_comp_comm hint_lhs,
    ← (innerSL ℝ w).integral_comp_comm hint_rhs]
  simpa [smul_apply] using hlim_eq

private lemma galerkin_endpoints {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T) {u₀ : V} {w_T : H} (y y' : ℕ → ℝ → V)
    (U_seq U'_seq : ℕ → Lp V 2 (volume.restrict (Ioo 0 T)))
    (U U' : Lp V 2 (volume.restrict (Ioo 0 T))) (φ : ℕ → ℕ)
    (hy_cont : ∀ n, Continuous (y n)) (hy'_cont : ∀ n, Continuous (y' n))
    (hy0 : ∀ n, y n 0 = u₀)
    (hy_deriv : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (y n) (y' n t) (Icc 0 T) t)
    (hae_U : ∀ k, (U_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y (φ k))
    (hae_U' : ∀ k, (U'_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y' (φ k))
    (hU_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (U_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U)))
    (hU'_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (U'_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U')))
    (hwT_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (ι (y (φ k) T))) atTop
      (𝓝 (toWeakSpace ℝ H w_T)))
    (hιU'_top : MemLp (fun t ↦ ι (U' t)) ⊤ (volume.restrict (Ioo 0 T)))
    (hwdι : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι (U t)) (fun t ↦ ι (U' t)) 1)
    {u_cont : ℝ → H} (hu_cont : ContinuousOn u_cont (Icc 0 T))
    (hu_ae : (fun t ↦ ι (U t)) =ᵐ[volume.restrict (Ioo 0 T)] u_cont) :
    u_cont 0 = ι u₀ ∧ u_cont T = w_T := by
  let μ := volume.restrict (Ioo 0 T)
  let _ := isFiniteMeasure_Ioo 0 T
  have hibp : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → ∀ h : H,
      ⟪h, ψ T • u_cont T - ψ 0 • u_cont 0⟫_ℝ = ⟪h, ψ T • w_T - ψ 0 • ι u₀⟫_ℝ := fun ψ hψ h ↦ by
    have h_lim_ibp := hwdι.integral_deriv_smul_eq_sub
      ((hιU'_top.mono_exponent le_top).integrable one_le_two) hu_cont hu_ae hT.le hψ
    have hψd : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
    have h_ibp_eq : ⟪h, ψ T • u_cont T - ψ 0 • u_cont 0⟫_ℝ =
        (∫ t in Ioo 0 T, deriv ψ t * ⟪h, ι (U t)⟫_ℝ) +
          ∫ t in Ioo 0 T, ψ t * ⟪h, ι (U' t)⟫_ℝ := by
      have hl : ⟪h, ψ T • u_cont T - ψ 0 • u_cont 0⟫_ℝ =
          innerSL ℝ h ((∫ t in 0..T, deriv ψ t • u_cont t) + ∫ t in 0..T, ψ t • ι (U' t)) := by
        rw [eq_add_of_sub_eq h_lim_ibp.symm]; rfl
      have hI1 : IntervalIntegrable (fun t ↦ deriv ψ t • u_cont t) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
        exact (hψd.continuousOn.smul hu_cont).integrableOn_Icc
      have hI2 : IntervalIntegrable (fun t ↦ ψ t • ι (U' t)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
          ((ContinuousOn.memLp_top_restrict_of_subset_isCompact hψ.continuous.continuousOn
            isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self |>.smul hιU'_top |>.mono_exponent
            le_top).integrable one_le_two)
      rw [hl, map_add, ← (innerSL ℝ h).intervalIntegral_comp_comm hI1,
        ← (innerSL ℝ h).intervalIntegral_comp_comm hI2,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      congr 1
      · exact integral_congr_ae (hu_ae.mono fun t ht ↦ by simp [ht, smul_eq_mul])
      · exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [smul_eq_mul])
    have hΦ₁ : MemLp (fun t ↦ deriv ψ t • ι.gelfandDual h) 2 μ :=
      memLp_smul_const (ContinuousOn.memLp_top_restrict_of_subset_isCompact hψd.continuousOn
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self |>.mono_exponent le_top)
        (ι.gelfandDual h)
    have hΦ₂ : MemLp (fun t ↦ ψ t • ι.gelfandDual h) 2 μ :=
      memLp_smul_const (ContinuousOn.memLp_top_restrict_of_subset_isCompact
        hψ.continuous.continuousOn isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self |>.mono_exponent le_top) (ι.gelfandDual h)
    have ht_rhs : Tendsto (fun k ↦
        (∫ t in Ioo 0 T, (deriv ψ t • ι.gelfandDual h) (U_seq k t)) +
          ∫ t in Ioo 0 T, (ψ t • ι.gelfandDual h) (U'_seq k t)) atTop
        (𝓝 ((∫ t in Ioo 0 T, deriv ψ t * ⟪h, ι (U t)⟫_ℝ) +
          ∫ t in Ioo 0 T, ψ t * ⟪h, ι (U' t)⟫_ℝ)) := by
      simpa only [smul_apply, ContinuousLinearMap.gelfandDual_apply, smul_eq_mul] using
        (tendsto_integral_apply_of_tendsto_toWeakSpace hU_lim hΦ₁).add
          (tendsto_integral_apply_of_tendsto_toWeakSpace hU'_lim hΦ₂)
    have ht_lhs : Tendsto (fun k ↦ ⟪h, ψ T • ι (y (φ k) T) - ψ 0 • ι u₀⟫_ℝ) atTop
        (𝓝 ⟪h, ψ T • w_T - ψ 0 • ι u₀⟫_ℝ) := by
      have hℓ := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hwT_lim (innerSL ℝ h)
      have hconv : ∀ x : H, ⟪h, ψ T • x - ψ 0 • ι u₀⟫_ℝ =
          ψ T * (innerSL ℝ h x) - ψ 0 * ⟪h, ι u₀⟫_ℝ := fun x ↦ by
        rw [inner_sub_right, inner_smul_right, inner_smul_right]; rfl
      simp_rw [hconv]
      exact (tendsto_const_nhds.mul hℓ).sub tendsto_const_nhds
    have heq_k : ∀ k, ⟪h, ψ T • ι (y (φ k) T) - ψ 0 • ι u₀⟫_ℝ =
        (∫ t in Ioo 0 T, (deriv ψ t • ι.gelfandDual h) (U_seq k t)) +
          ∫ t in Ioo 0 T, (ψ t • ι.gelfandDual h) (U'_seq k t) := fun k ↦ by
      have hder : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ ψ s • ι (y (φ k) s))
          (deriv ψ t • ι (y (φ k) t) + ψ t • ι (y' (φ k) t)) (Icc 0 T) t := fun t ht ↦ by
        convert ((hψ.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt).smul
          (ι.hasFDerivAt.comp_hasDerivWithinAt t (hy_deriv (φ k) t ht)) using 1
        · rfl
        · rw [add_comm]; rfl
      have hcont_d : ContinuousOn (fun t ↦ deriv ψ t • ι (y (φ k) t) + ψ t • ι (y' (φ k) t))
          (Icc 0 T) :=
        ((hψd.continuousOn.smul (ι.continuous.comp (hy_cont (φ k))).continuousOn).add
          (hψ.continuous.continuousOn.smul (ι.continuous.comp (hy'_cont (φ k))).continuousOn))
      have hint_d := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        ((HasDerivWithinAt.continuousOn hder).mono (uIcc_subset_Icc (left_mem_Icc.2 hT.le)
          (right_mem_Icc.2 hT.le)))
        (fun r hr ↦ by
          have hrI := (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hr : r ∈ Icc 0 T)
          have hr' : r ∈ Ioo 0 T := by simpa [min_eq_left hT.le, max_eq_right hT.le] using hr
          exact ((hder r hrI).hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)).hasDerivWithinAt)
        ((hcont_d.mono (uIcc_subset_Icc (left_mem_Icc.2 hT.le)
          (right_mem_Icc.2 hT.le))).intervalIntegrable)
      rw [hy0 (φ k)] at hint_d
      have hI1 : Integrable (fun t ↦ deriv ψ t • ι (y (φ k) t)) μ :=
        ((hψd.continuousOn.smul (ι.continuous.comp
          (hy_cont (φ k))).continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      have hI2 : Integrable (fun t ↦ ψ t • ι (y' (φ k) t)) μ :=
        ((hψ.continuous.continuousOn.smul (ι.continuous.comp
          (hy'_cont (φ k))).continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      have happ := congrArg (innerSL ℝ h) hint_d.symm
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
        integral_add hI1 hI2, ContinuousLinearMap.map_add,
        ← (innerSL ℝ h).integral_comp_comm hI1, ← (innerSL ℝ h).integral_comp_comm hI2] at happ
      have hl_ae : ∫ t in Ioo 0 T, (deriv ψ t • ι.gelfandDual h) (U_seq k t) =
          ∫ t in Ioo 0 T, (innerSL ℝ h) (deriv ψ t • ι (y (φ k) t)) :=
        integral_congr_ae ((hae_U k).mono fun t ht ↦ by
          dsimp only; rw [ht, smul_apply, smul_eq_mul, innerSL_apply_apply,
            ContinuousLinearMap.gelfandDual_apply, inner_smul_right])
      have hr_ae : ∫ t in Ioo 0 T, (ψ t • ι.gelfandDual h) (U'_seq k t) =
          ∫ t in Ioo 0 T, (innerSL ℝ h) (ψ t • ι (y' (φ k) t)) :=
        integral_congr_ae ((hae_U' k).mono fun t ht ↦ by
          dsimp only; rw [ht, smul_apply, smul_eq_mul, innerSL_apply_apply,
            ContinuousLinearMap.gelfandDual_apply, inner_smul_right])
      rw [hl_ae, hr_ae]
      exact happ
    rw [h_ibp_eq]
    exact tendsto_nhds_unique ht_rhs (ht_lhs.congr heq_k)
  refine ⟨ext_inner_left ℝ fun h ↦ ?_, ext_inner_left ℝ fun h ↦ ?_⟩
  · let ψ₀ : ℝ → ℝ := fun t ↦ (T - t) / T
    have hi := hibp ψ₀ ((contDiff_const.sub contDiff_id).div_const T) h
    have h0 : ψ₀ 0 = 1 := by simp [ψ₀, hT.ne']
    have hT0 : ψ₀ T = 0 := by simp [ψ₀]
    simpa only [h0, hT0, zero_smul, one_smul, zero_sub, inner_neg_right, neg_inj] using hi
  · let ψT : ℝ → ℝ := fun t ↦ t / T
    have hi := hibp ψT (contDiff_id.div_const T) h
    have h0 : ψT 0 = 0 := by simp [ψT]
    have hT1 : ψT T = 1 := by simp [ψT, hT.ne']
    simpa only [h0, hT1, zero_smul, one_smul, sub_zero] using hi

private lemma galerkin_limit_equation {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
    {T : ℝ} (_hT : 0 < T) {A : V → StrongDual ℝ V} (hA_demi : IsDemicontinuous A)
    {g₀ : ℝ → StrongDual ℝ V} {u₀ : V} (y y' : ℕ → ℝ → V)
    (U'_seq G_seq : ℕ → Lp V 2 (volume.restrict (Ioo 0 T)))
    (U' G : Lp V 2 (volume.restrict (Ioo 0 T))) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hy_cont : ∀ n, Continuous (y n)) (hy'_cont : ∀ n, Continuous (y' n))
    (hgal : let d := TopologicalSpace.denseSeq V
      let V_n := fun n : ℕ ↦ Submodule.span ℝ (insert u₀ (d '' ↑(Finset.range n)))
      ∀ n, ∀ t ∈ Icc 0 T, ∀ v ∈ V_n n, ⟪ι (y' n t), ι v⟫_ℝ + A (y n t) v = g₀ t v)
    (hae_U' : ∀ k, (U'_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y' (φ k))
    (hae_G : ∀ k, (G_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ (InnerProductSpace.toDual ℝ V).symm (A (y (φ k) t)))
    (hU'_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (U'_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U')))
    (hG_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (G_seq k)) atTop (𝓝 (toWeakSpace ℝ _ G)))
    (hιU'2 : MemLp (fun t ↦ ι.gelfandDual (ι (U' t))) 2 (volume.restrict (Ioo 0 T)))
    (hη_memLp : MemLp (fun t ↦ InnerProductSpace.toDual ℝ V (G t)) 2 (volume.restrict (Ioo 0 T)))
    (hg₀_memLp : MemLp g₀ 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ι.gelfandDual (ι (U' t)) + InnerProductSpace.toDual ℝ V (G t) = g₀ t := by
  let μ := volume.restrict (Ioo 0 T)
  let _ := isFiniteMeasure_Ioo 0 T
  let d := TopologicalSpace.denseSeq V
  let V_n := fun n : ℕ ↦ Submodule.span ℝ (insert u₀ (d '' ↑(Finset.range n)))
  let η : ℝ → StrongDual ℝ V := fun t ↦ InnerProductSpace.toDual ℝ V (G t)
  have h_dense : ∀ j : ℕ, ∀ᵐ t ∂μ, (ι.gelfandDual (ι (U' t)) + η t) (d j) = g₀ t (d j) := by
    intro j
    have hdiff_mem : MemLp (fun t ↦ (ι.gelfandDual (ι (U' t)) + η t - g₀ t) (d j)) 2 μ :=
      (ContinuousLinearMap.apply ℝ ℝ (d j)).comp_memLp' ((hιU'2.add hη_memLp).sub hg₀_memLp)
    change (fun t ↦ (ι.gelfandDual (ι (U' t)) + η t) (d j)) =ᵐ[μ] fun t ↦ g₀ t (d j)
    rw [← sub_ae_eq_zero]
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ (hdiff_mem.integrable one_le_two).integrableOn) fun s hs _ ↦ ?_
    let ind : ℝ → ℝ := s.indicator (fun _ ↦ 1)
    have hind_top : MemLp ind ⊤ μ := memLp_top_of_bound (aestronglyMeasurable_const.indicator hs)
      1 (ae_of_all _ fun t ↦ by by_cases ht : t ∈ s <;> simp [ind, ht])
    have hΦ₁ : MemLp (fun t ↦ ind t • ι.gelfandDual (ι (d j))) 2 μ :=
      memLp_smul_const (hind_top.mono_exponent le_top) _
    have hΦ₂ : MemLp (fun t ↦ ind t • InnerProductSpace.toDual ℝ V (d j)) 2 μ :=
      memLp_smul_const (hind_top.mono_exponent le_top) _
    have hev_k : ∀ᶠ k in atTop,
        (∫ t in Ioo 0 T, (ind t • ι.gelfandDual (ι (d j))) (U'_seq k t)) +
          (∫ t in Ioo 0 T, (ind t • InnerProductSpace.toDual ℝ V (d j)) (G_seq k t)) =
          ∫ t in Ioo 0 T, ind t * g₀ t (d j) := by
      filter_upwards [eventually_ge_atTop (j + 1)] with k hk
      have hdj_mem : d j ∈ V_n (φ k) := Submodule.subset_span
        (mem_insert_of_mem _ ⟨j, Finset.mem_coe.2 (Finset.mem_range.2
          (Nat.lt_of_succ_le (hk.trans (hφ.id_le k)))), rfl⟩)
      have h1 : ∫ t in Ioo 0 T, (ind t • ι.gelfandDual (ι (d j))) (U'_seq k t) =
          ∫ t in Ioo 0 T, ind t * ⟪ι (y' (φ k) t), ι (d j)⟫_ℝ :=
        integral_congr_ae ((hae_U' k).mono fun t ht ↦ by
          dsimp only; rw [ht, smul_apply, ContinuousLinearMap.gelfandDual_apply, smul_eq_mul,
            real_inner_comm])
      have h2 : ∫ t in Ioo 0 T, (ind t • InnerProductSpace.toDual ℝ V (d j)) (G_seq k t) =
          ∫ t in Ioo 0 T, ind t * A (y (φ k) t) (d j) :=
        integral_congr_ae ((hae_G k).mono fun t ht ↦ by
          dsimp only; rw [ht, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
            real_inner_comm, InnerProductSpace.toDual_symm_apply])
      have hI1 : Integrable (fun t ↦ ind t * ⟪ι (y' (φ k) t), ι (d j)⟫_ℝ) μ :=
        (hind_top.smul (ContinuousOn.memLp_top_restrict_of_subset_isCompact
          ((ι.continuous.comp (hy'_cont (φ k))).inner continuous_const).continuousOn
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)).integrable le_top
      have hI2 : Integrable (fun t ↦ ind t * A (y (φ k) t) (d j)) μ :=
        (hind_top.smul (ContinuousOn.memLp_top_restrict_of_subset_isCompact
          ((hA_demi (d j)).comp (hy_cont (φ k))).continuousOn
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)).integrable le_top
      rw [h1, h2, ← integral_add hI1 hI2]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hgal_t := hgal (φ k) t (Ioo_subset_Icc_self ht) (d j) hdj_mem
      rw [← mul_add, hgal_t]
    have hlim_int := tendsto_nhds_unique
      ((tendsto_integral_apply_of_tendsto_toWeakSpace hU'_lim hΦ₁).add
        (tendsto_integral_apply_of_tendsto_toWeakSpace hG_lim hΦ₂))
      (tendsto_const_nhds.congr' (hev_k.mono fun _ hk ↦ hk.symm))
    have hI1 := hΦ₁.integrable_apply (Lp.memLp U')
    have hI2 := hΦ₂.integrable_apply (Lp.memLp G)
    have hI3 : Integrable (fun t ↦ ind t * g₀ t (d j)) μ :=
      (hind_top.smul ((ContinuousLinearMap.apply ℝ ℝ (d j)).comp_memLp' hg₀_memLp)).integrable
        one_le_two
    have hsub_zero :
        ∫ t in Ioo 0 T, ind t * ((ι.gelfandDual (ι (U' t)) + η t - g₀ t) (d j)) = 0 := by
      have hrew : (fun t ↦ ind t * ((ι.gelfandDual (ι (U' t)) + η t - g₀ t) (d j))) =
          fun t ↦ ((ind t • ι.gelfandDual (ι (d j))) (U' t) +
            (ind t • InnerProductSpace.toDual ℝ V (d j)) (G t)) - ind t * g₀ t (d j) := by
        ext t
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
          ContinuousLinearMap.gelfandDual_apply, InnerProductSpace.toDual_apply_apply, η]
        rw [real_inner_comm (ι (U' t)) (ι (d j)), real_inner_comm (G t) (d j)]
        ring
      have hadd_int : Integrable (fun t ↦ (ind t • ι.gelfandDual (ι (d j))) (U' t) +
          (ind t • InnerProductSpace.toDual ℝ V (d j)) (G t)) μ := hI1.add hI2
      change ∫ t, ind t * ((ι.gelfandDual (ι (U' t)) + η t - g₀ t) (d j)) ∂μ = 0
      rw [hrew, integral_sub hadd_int hI3, integral_add hI1 hI2]
      change (∫ t in Ioo 0 T, (ind t • ι.gelfandDual (ι (d j))) (U' t)) +
        (∫ t in Ioo 0 T, (ind t • InnerProductSpace.toDual ℝ V (d j)) (G t)) -
        ∫ t in Ioo 0 T, ind t * g₀ t (d j) = 0
      rw [hlim_int, sub_self]
    rw [← integral_indicator hs]
    exact (integral_congr_ae (ae_of_all _ fun t ↦ by
      by_cases ht : t ∈ s <;> simp [ind, ht])).symm.trans hsub_zero
  filter_upwards [ae_all_iff.2 h_dense] with t ht
  exact ContinuousLinearMap.ext (congrFun ((TopologicalSpace.denseRange_denseSeq V).equalizer
    (ι.gelfandDual (ι (U' t)) + η t).continuous (g₀ t).continuous (funext ht)))

private lemma galerkin_minty_test {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T)
    {A : V → StrongDual ℝ V} (hA_demi : IsDemicontinuous A) (hA_bdd : IsBoundedOperator A)
    {ω_H C_V : ℝ} (_hω_H : 0 < ω_H)
    (hmon : ∀ u v : V, -ω_H * ‖ι (u - v)‖ ^ 2 ≤ (A u - A v) (u - v))
    {g₀ : ℝ → StrongDual ℝ V} (hg₀_memLp : MemLp g₀ 2 (volume.restrict (Ioo 0 T))) {u₀ : V}
    (y y' : ℕ → ℝ → V) (U_seq G_seq : ℕ → Lp V 2 (volume.restrict (Ioo 0 T)))
    (U U' G : Lp V 2 (volume.restrict (Ioo 0 T))) (w_T : H) (φ : ℕ → ℕ)
    (hy_cont : ∀ n, Continuous (y n)) (hy'_cont : ∀ n, Continuous (y' n))
    (hy0 : ∀ n, y n 0 = u₀)
    (hy_deriv : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (y n) (y' n t) (Icc 0 T) t)
    (hy_self : ∀ n, ∀ t ∈ Icc 0 T, ⟪ι (y' n t), ι (y n t)⟫_ℝ + A (y n t) (y n t) = g₀ t (y n t))
    (hy_bd : ∀ n, ∀ t ∈ Icc 0 T, ‖y n t‖ ≤ C_V)
    (hae_U : ∀ k, (U_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y (φ k))
    (hae_G : ∀ k, (G_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ (InnerProductSpace.toDual ℝ V).symm (A (y (φ k) t)))
    (hU_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (U_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U)))
    (hG_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (G_seq k)) atTop (𝓝 (toWeakSpace ℝ _ G)))
    (hwT_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (ι (y (φ k) T))) atTop
      (𝓝 (toWeakSpace ℝ H w_T)))
    (hιU'2 : MemLp (fun t ↦ ι.gelfandDual (ι (U' t))) 2 (volume.restrict (Ioo 0 T)))
    (hη_memLp : MemLp (fun t ↦ InnerProductSpace.toDual ℝ V (G t)) 2 (volume.restrict (Ioo 0 T)))
    (hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (U : ℝ → V) U' 1)
    {u_cont : ℝ → H} (hu_cont : ContinuousOn u_cont (Icc 0 T))
    (hu_ae : (fun t ↦ ι (U t)) =ᵐ[volume.restrict (Ioo 0 T)] u_cont)
    (hu0_eq : u_cont 0 = ι u₀) (huT_eq : u_cont T = w_T)
    (hlim_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ι.gelfandDual (ι (U' t)) + InnerProductSpace.toDual ℝ V (G t) = g₀ t)
    {v : ℝ → V} (hv_top : MemLp v ⊤ (volume.restrict (Ioo 0 T))) :
    0 ≤ ∫ t in Ioo 0 T, Real.exp (-(2 * ω_H) * t) *
      ((InnerProductSpace.toDual ℝ V (G t) - A (v t)) (U t - v t) + ω_H * ‖ι (U t - v t)‖ ^ 2) := by
  let μ := volume.restrict (Ioo 0 T)
  let _ := isFiniteMeasure_Ioo 0 T
  let η : ℝ → StrongDual ℝ V := fun t ↦ InnerProductSpace.toDual ℝ V (G t)
  let e : ℝ → ℝ := fun t ↦ Real.exp (-(2 * ω_H) * t)
  have he_cd : ContDiff ℝ 1 e := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have he_deriv : ∀ t, deriv e t = -(2 * ω_H) * e t := fun t ↦ by
    have h := (((hasDerivAt_id t).const_mul (-(2 * ω_H))).exp).deriv
    simp [e, mul_comm] at h ⊢
  have he_top : MemLp e ⊤ μ :=
    ContinuousOn.memLp_top_restrict_of_subset_isCompact he_cd.continuous.continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hwdG : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (U t))) (fun t ↦ ι.gelfandDual (ι (U' t))) 1 := by
    simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] using
      hwd.clm_comp (ι.gelfandDual.comp ι)
  have hnorm_deriv_int : IntegrableOn (fun t ↦ 2 * ι.gelfandDual (ι (U' t)) (U t)) (Ioo 0 T) :=
    (memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hιU'2 (Lp.memLp U))).const_mul 2
  have hibp_lim : (∫ t in Ioo 0 T, e t * g₀ t (U t)) + ‖ι u₀‖ ^ 2 / 2 - e T * ‖w_T‖ ^ 2 / 2 =
      (∫ t in Ioo 0 T, e t * η t (U t)) + ω_H * ∫ t in Ioo 0 T, e t * ‖ι (U t)‖ ^ 2 := by
    have hibp_norm := (hwdG.norm_sq_of_gelfandDual (Lp.memLp U) hιU'2).integral_deriv_smul_eq_sub
      hnorm_deriv_int (hu_cont.norm.pow 2) (hu_ae.fun_comp (fun x ↦ ‖x‖ ^ 2)) hT.le he_cd
    dsimp only [Pi.pow_apply] at hibp_norm
    rw [hu0_eq, huT_eq, show e 0 = 1 by simp [e], one_smul] at hibp_norm
    have hl_int : ∫ t in 0..T, deriv e t • ‖u_cont t‖ ^ 2 =
        -(2 * ω_H) * ∫ t in Ioo 0 T, e t * ‖ι (U t)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine integral_congr_ae (hu_ae.mono fun t ht ↦ ?_)
      dsimp only at ht ⊢; rw [he_deriv t, smul_eq_mul, ← ht]; ring
    have hr_int : ∫ t in 0..T, e t • (2 * ι.gelfandDual (ι (U' t)) (U t)) =
        2 * ((∫ t in Ioo 0 T, e t * g₀ t (U t)) - ∫ t in Ioo 0 T, e t * η t (U t)) := by
      have hI_g := memLp_smul_integrable_apply he_top hg₀_memLp (Lp.memLp U)
      have hI_η := memLp_smul_integrable_apply he_top hη_memLp (Lp.memLp U)
      have hpt_lim : (fun t ↦ e t • (2 * ι.gelfandDual (ι (U' t)) (U t))) =ᵐ[μ]
          fun t ↦ 2 * (e t * g₀ t (U t) - e t * η t (U t)) := hlim_eq.mono fun t ht ↦ by
        dsimp only; rw [eq_sub_of_add_eq ht, sub_apply, smul_eq_mul]; ring
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      change (∫ t, e t • (2 * ι.gelfandDual (ι (U' t)) (U t)) ∂μ) = _
      rw [integral_congr_ae hpt_lim, integral_const_mul, integral_sub hI_g hI_η]
    rw [hl_int, hr_int] at hibp_norm
    simp only [smul_eq_mul] at hibp_norm
    linarith
  have hRv : ∃ R : ℝ, ∀ᵐ t ∂μ, ‖v t‖ ≤ R := ⟨‖hv_top.toLp v‖, by
    filter_upwards [hv_top.coeFn_toLp, Lp.ae_norm_le_norm_top (hv_top.toLp v)] with t h1 h2
    rwa [← h1]⟩
  obtain ⟨Rv, hRv⟩ := hRv
  have hAv_memLp := (memLp_demicontinuous_comp hA_demi hA_bdd hv_top.aestronglyMeasurable hRv).2
  have hv2 : MemLp v 2 μ := hv_top.mono_exponent le_top
  have hιv2 : MemLp (fun t ↦ ι (v t)) 2 μ := ι.comp_memLp' hv2
  have hιU2 : MemLp (fun t ↦ ι (U t)) 2 μ := ι.comp_memLp' (Lp.memLp U)
  have h_ineq_k : ∀ k : ℕ, 0 ≤ (∫ t in Ioo 0 T, e t * g₀ t (y (φ k) t)) +
      ‖ι u₀‖ ^ 2 / 2 - e T * ‖ι (y (φ k) T)‖ ^ 2 / 2 -
      2 * ω_H * (∫ t in Ioo 0 T, e t * ⟪ι (y (φ k) t), ι (v t)⟫_ℝ) +
      ω_H * (∫ t in Ioo 0 T, e t * ‖ι (v t)‖ ^ 2) -
      (∫ t in Ioo 0 T, e t * A (y (φ k) t) (v t)) -
      (∫ t in Ioo 0 T, e t * A (v t) (y (φ k) t - v t)) := fun k ↦ by
    have hyk_memLp : MemLp (y (φ k)) 2 μ :=
      (ContinuousOn.memLp_top_restrict_of_subset_isCompact (hy_cont (φ k)).continuousOn
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top
    have hιyk2 : MemLp (fun t ↦ ι (y (φ k) t)) 2 μ := ι.comp_memLp' hyk_memLp
    have hAy_memLp := (memLp_demicontinuous_comp (μ := μ) hA_demi hA_bdd
      (hy_cont (φ k)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t ht ↦ hy_bd (φ k) t (Ioo_subset_Icc_self ht)))).2
    have hder_e : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ e s * ‖ι (y (φ k) s)‖ ^ 2)
        (-(2 * ω_H) * e t * ‖ι (y (φ k) t)‖ ^ 2 +
          2 * e t * ⟪ι (y' (φ k) t), ι (y (φ k) t)⟫_ℝ) (Icc 0 T) t := fun t ht ↦ by
      have hd1 : HasDerivWithinAt e (-(2 * ω_H) * e t) (Icc 0 T) t := by
        rw [← he_deriv t]; exact (he_cd.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun s ↦ ‖ι (y (φ k) s)‖ ^ 2)
          (2 * ⟪ι (y (φ k) t), ι (y' (φ k) t)⟫_ℝ) (Icc 0 T) t :=
        (ι.hasFDerivAt.comp_hasDerivWithinAt t (hy_deriv (φ k) t ht)).norm_sq
      convert hd1.mul hd2 using 1
      rw [real_inner_comm (ι (y (φ k) t))]; ring
    have hcont_e : ContinuousOn (fun t ↦ -(2 * ω_H) * e t * ‖ι (y (φ k) t)‖ ^ 2 +
        2 * e t * ⟪ι (y' (φ k) t), ι (y (φ k) t)⟫_ℝ) (Icc 0 T) :=
      ((continuous_const.mul he_cd.continuous).mul
        ((ι.continuous.comp (hy_cont (φ k))).norm.pow 2)).add
        ((continuous_const.mul he_cd.continuous).mul
          ((ι.continuous.comp (hy'_cont (φ k))).inner (ι.continuous.comp (hy_cont (φ k)))))
        |>.continuousOn
    have hftc_e := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((HasDerivWithinAt.continuousOn hder_e).mono (uIcc_subset_Icc (left_mem_Icc.2 hT.le)
        (right_mem_Icc.2 hT.le)))
      (fun r hr ↦ by
        have hrI := (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hr : r ∈ Icc 0 T)
        have hr' : r ∈ Ioo 0 T := by simpa [min_eq_left hT.le, max_eq_right hT.le] using hr
        exact ((hder_e r hrI).hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)).hasDerivWithinAt)
      ((hcont_e.mono (uIcc_subset_Icc (left_mem_Icc.2 hT.le)
        (right_mem_Icc.2 hT.le))).intervalIntegrable)
    rw [hy0 (φ k), show e 0 = 1 by simp [e], one_mul] at hftc_e
    have hmon_int : 0 ≤ ∫ t in Ioo 0 T, e t *
        ((A (y (φ k) t) - A (v t)) (y (φ k) t - v t) + ω_H * ‖ι (y (φ k) t - v t)‖ ^ 2) :=
      setIntegral_nonneg measurableSet_Ioo fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (by linarith [hmon (y (φ k) t) (v t)])
    have hI_g := memLp_smul_integrable_apply he_top hg₀_memLp hyk_memLp
    have hI_Ay_y := memLp_smul_integrable_apply he_top hAy_memLp hyk_memLp
    have hI_Ay_v := memLp_smul_integrable_apply he_top hAy_memLp hv2
    have hI_Av := memLp_smul_integrable_apply he_top hAv_memLp (hyk_memLp.sub hv2)
    have hI_ιy : Integrable (fun t ↦ e t * ‖ι (y (φ k) t)‖ ^ 2) μ := by
      simpa [ContinuousLinearMap.gelfandDual_apply, real_inner_self_eq_norm_sq] using
        memLp_smul_integrable_apply he_top (ι.gelfandDual.comp_memLp' hιyk2) hyk_memLp
    have hI_ιyv : Integrable (fun t ↦ e t * ⟪ι (y (φ k) t), ι (v t)⟫_ℝ) μ := by
      simpa [ContinuousLinearMap.gelfandDual_apply, real_inner_comm] using
        memLp_smul_integrable_apply he_top (ι.gelfandDual.comp_memLp' hιv2) hyk_memLp
    have hI_ιv : Integrable (fun t ↦ e t * ‖ι (v t)‖ ^ 2) μ := by
      simpa [ContinuousLinearMap.gelfandDual_apply, real_inner_self_eq_norm_sq] using
        memLp_smul_integrable_apply he_top (ι.gelfandDual.comp_memLp' hιv2) hv2
    have hI_in : Integrable (fun t ↦ e t * ⟪ι (y' (φ k) t), ι (y (φ k) t)⟫_ℝ) μ :=
      ((he_cd.continuous.mul ((ι.continuous.comp (hy'_cont (φ k))).inner
        (ι.continuous.comp (hy_cont (φ k))))).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hgal_int : ∫ t in Ioo 0 T, e t * A (y (φ k) t) (y (φ k) t) =
        (∫ t in Ioo 0 T, e t * g₀ t (y (φ k) t)) -
          ∫ t in Ioo 0 T, e t * ⟪ι (y' (φ k) t), ι (y (φ k) t)⟫_ℝ := by
      rw [← integral_sub hI_g hI_in]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [← mul_sub, eq_sub_of_add_eq' (hy_self (φ k) t (Ioo_subset_Icc_self ht))]
    have he_id : ∫ t in Ioo 0 T, e t * ⟪ι (y' (φ k) t), ι (y (φ k) t)⟫_ℝ =
        e T * ‖ι (y (φ k) T)‖ ^ 2 / 2 - ‖ι u₀‖ ^ 2 / 2 +
          ω_H * ∫ t in Ioo 0 T, e t * ‖ι (y (φ k) t)‖ ^ 2 := by
      have hrew_f : (fun t ↦ -(2 * ω_H) * e t * ‖ι (y (φ k) t)‖ ^ 2 +
            2 * e t * ⟪ι (y' (φ k) t), ι (y (φ k) t)⟫_ℝ) =
          fun t ↦ -(2 * ω_H) * (e t * ‖ι (y (φ k) t)‖ ^ 2) +
            2 * (e t * ⟪ι (y' (φ k) t), ι (y (φ k) t)⟫_ℝ) := by ext t; ring
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hftc_e
      change (∫ t, -(2 * ω_H) * e t * ‖ι (y (φ k) t)‖ ^ 2 +
        2 * e t * ⟪ι (y' (φ k) t), ι (y (φ k) t)⟫_ℝ ∂μ) = _ at hftc_e
      rw [hrew_f, integral_add (hI_ιy.const_mul (-(2 * ω_H))) (hI_in.const_mul 2),
        integral_const_mul, integral_const_mul] at hftc_e
      linarith
    have hsplit : ∫ t in Ioo 0 T, e t *
        ((A (y (φ k) t) - A (v t)) (y (φ k) t - v t) + ω_H * ‖ι (y (φ k) t - v t)‖ ^ 2) =
        (∫ t in Ioo 0 T, e t * A (y (φ k) t) (y (φ k) t)) -
          (∫ t in Ioo 0 T, e t * A (y (φ k) t) (v t)) -
          (∫ t in Ioo 0 T, e t * A (v t) (y (φ k) t - v t)) +
          ω_H * (∫ t in Ioo 0 T, e t * ‖ι (y (φ k) t)‖ ^ 2) -
          2 * ω_H * (∫ t in Ioo 0 T, e t * ⟪ι (y (φ k) t), ι (v t)⟫_ℝ) +
          ω_H * (∫ t in Ioo 0 T, e t * ‖ι (v t)‖ ^ 2) := by
      have h1 : (fun t ↦ e t * ((A (y (φ k) t) - A (v t)) (y (φ k) t - v t) +
          ω_H * ‖ι (y (φ k) t - v t)‖ ^ 2)) =
          fun t ↦ e t * A (y (φ k) t) (y (φ k) t) - e t * A (y (φ k) t) (v t) -
            e t * A (v t) (y (φ k) t - v t) + (ω_H * (e t * ‖ι (y (φ k) t)‖ ^ 2) -
            2 * ω_H * (e t * ⟪ι (y (φ k) t), ι (v t)⟫_ℝ) + ω_H * (e t * ‖ι (v t)‖ ^ 2)) := by
        ext t; simp only [sub_apply, map_sub, norm_sub_sq_real]; ring
      have hI_Av' : Integrable (fun t ↦ e t * A (v t) (y (φ k) t - v t)) μ := hI_Av
      have h_id := integral_minty_split (ω_H := ω_H) hI_Ay_y hI_Ay_v hI_Av' hI_ιy hI_ιyv hI_ιv
      change ∫ t, e t * ((A (y (φ k) t) - A (v t)) (y (φ k) t - v t) +
          ω_H * ‖ι (y (φ k) t - v t)‖ ^ 2) ∂μ = _
      rw [h1]
      linarith [h_id]
    linarith
  have h_upper : ∀ k : ℕ, 0 ≤ (∫ t in Ioo 0 T, e t * g₀ t (y (φ k) t)) +
      ‖ι u₀‖ ^ 2 / 2 - (e T * ‖w_T‖ ^ 2 / 2 + e T * ⟪ι (y (φ k) T) - w_T, w_T⟫_ℝ) -
      2 * ω_H * (∫ t in Ioo 0 T, e t * ⟪ι (y (φ k) t), ι (v t)⟫_ℝ) +
      ω_H * (∫ t in Ioo 0 T, e t * ‖ι (v t)‖ ^ 2) -
      (∫ t in Ioo 0 T, e t * A (y (φ k) t) (v t)) -
      (∫ t in Ioo 0 T, e t * A (v t) (y (φ k) t - v t)) := fun k ↦ by
    have hsq : ‖w_T‖ ^ 2 + 2 * ⟪ι (y (φ k) T) - w_T, w_T⟫_ℝ ≤ ‖ι (y (φ k) T)‖ ^ 2 := by
      have hid : ‖ι (y (φ k) T)‖ ^ 2 =
          ‖w_T‖ ^ 2 + 2 * ⟪ι (y (φ k) T) - w_T, w_T⟫_ℝ + ‖ι (y (φ k) T) - w_T‖ ^ 2 := by
        conv_lhs => rw [show ι (y (φ k) T) = (ι (y (φ k) T) - w_T) + w_T by abel, norm_add_sq_real]
        ring
      nlinarith [sq_nonneg ‖ι (y (φ k) T) - w_T‖]
    have hdiv : e T * ‖w_T‖ ^ 2 / 2 + e T * ⟪ι (y (φ k) T) - w_T, w_T⟫_ℝ ≤
        e T * ‖ι (y (φ k) T)‖ ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-(2 * ω_H) * T)).le
      linarith
    linarith [h_ineq_k k]
  have ht_g : Tendsto (fun k ↦ ∫ t in Ioo 0 T, e t * g₀ t (y (φ k) t)) atTop
      (𝓝 (∫ t in Ioo 0 T, e t * g₀ t (U t))) :=
    (tendsto_integral_apply_of_tendsto_toWeakSpace hU_lim (he_top.smul hg₀_memLp)).congr'
      (Eventually.of_forall fun k ↦ integral_congr_ae
        ((hae_U k).mono fun t htk ↦ by simp [htk, smul_apply, smul_eq_mul]))
  have ht_ι : Tendsto (fun k ↦ ∫ t in Ioo 0 T, e t * ⟪ι (y (φ k) t), ι (v t)⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, e t * ⟪ι (U t), ι (v t)⟫_ℝ)) := by
    have ht := tendsto_integral_apply_of_tendsto_toWeakSpace hU_lim
      (he_top.smul (ι.gelfandDual.comp_memLp' hιv2))
    have hL : (fun k ↦ ∫ t in Ioo 0 T, ((e • (ι.gelfandDual ∘ fun t ↦ ι (v t))) t) (U_seq k t)) =
        fun k ↦ ∫ t in Ioo 0 T, e t * ⟪ι (y (φ k) t), ι (v t)⟫_ℝ := funext fun k ↦
      integral_congr_ae ((hae_U k).mono fun t htk ↦ by
        change (e t • ι.gelfandDual (ι (v t))) (U_seq k t) = e t * ⟪ι (y (φ k) t), ι (v t)⟫_ℝ
        rw [htk, smul_apply, ContinuousLinearMap.gelfandDual_apply, smul_eq_mul, real_inner_comm])
    have hR : ∫ t in Ioo 0 T, ((e • (ι.gelfandDual ∘ fun t ↦ ι (v t))) t) (U t) =
        ∫ t in Ioo 0 T, e t * ⟪ι (U t), ι (v t)⟫_ℝ :=
      integral_congr_ae (ae_of_all _ fun t ↦ by
        change (e t • ι.gelfandDual (ι (v t))) (U t) = e t * ⟪ι (U t), ι (v t)⟫_ℝ
        rw [smul_apply, ContinuousLinearMap.gelfandDual_apply, smul_eq_mul, real_inner_comm])
    rwa [hL, hR] at ht
  have ht_Ay : Tendsto (fun k ↦ ∫ t in Ioo 0 T, e t * A (y (φ k) t) (v t)) atTop
      (𝓝 (∫ t in Ioo 0 T, e t * η t (v t))) := by
    let toDualL := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
    have ht := tendsto_integral_apply_of_tendsto_toWeakSpace hG_lim
      (he_top.smul (toDualL.comp_memLp' hv2))
    have hL : (fun k ↦ ∫ t in Ioo 0 T, ((e • (toDualL ∘ v)) t) (G_seq k t)) =
        fun k ↦ ∫ t in Ioo 0 T, e t * A (y (φ k) t) (v t) := funext fun k ↦
      integral_congr_ae ((hae_G k).mono fun t htk ↦ by
        change (e t • toDualL (v t)) (G_seq k t) = e t * A (y (φ k) t) (v t)
        rw [htk, smul_apply, smul_eq_mul]
        change e t * (InnerProductSpace.toDual ℝ V (v t))
          ((InnerProductSpace.toDual ℝ V).symm (A (y (φ k) t))) = e t * A (y (φ k) t) (v t)
        rw [InnerProductSpace.toDual_apply_apply,
          real_inner_comm ((InnerProductSpace.toDual ℝ V).symm (A (y (φ k) t))) (v t),
          InnerProductSpace.toDual_symm_apply])
    have hR : ∫ t in Ioo 0 T, ((e • (toDualL ∘ v)) t) (G t) =
        ∫ t in Ioo 0 T, e t * η t (v t) :=
      integral_congr_ae (ae_of_all _ fun t ↦ by
        change (e t • toDualL (v t)) (G t) = e t * η t (v t)
        rw [smul_apply, smul_eq_mul]
        change e t * (InnerProductSpace.toDual ℝ V (v t)) (G t) =
          e t * (InnerProductSpace.toDual ℝ V (G t)) (v t)
        rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
          real_inner_comm])
    rwa [hL, hR] at ht
  have ht_Av : Tendsto (fun k ↦ ∫ t in Ioo 0 T, e t * A (v t) (y (φ k) t - v t)) atTop
      (𝓝 (∫ t in Ioo 0 T, e t * A (v t) (U t - v t))) := by
    have h_lim := (tendsto_integral_apply_of_tendsto_toWeakSpace hU_lim
      (he_top.smul hAv_memLp)).sub
      (tendsto_const_nhds (x := ∫ t in Ioo 0 T, e t * A (v t) (v t)))
    have hI1 := memLp_smul_integrable_apply he_top hAv_memLp (Lp.memLp U)
    have hI2 := memLp_smul_integrable_apply he_top hAv_memLp hv2
    have hL : (fun k ↦ (∫ t in Ioo 0 T, ((e • fun t ↦ A (v t)) t) (U_seq k t)) -
        ∫ t in Ioo 0 T, e t * A (v t) (v t)) =
        fun k ↦ ∫ t in Ioo 0 T, e t * A (v t) (y (φ k) t - v t) := funext fun k ↦ by
      have hyk2 : MemLp (y (φ k)) 2 μ :=
        (ContinuousOn.memLp_top_restrict_of_subset_isCompact (hy_cont (φ k)).continuousOn
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top
      have hIk := memLp_smul_integrable_apply he_top hAv_memLp hyk2
      have hc : ∫ t in Ioo 0 T, ((e • fun t ↦ A (v t)) t) (U_seq k t) =
          ∫ t in Ioo 0 T, e t * A (v t) (y (φ k) t) :=
        integral_congr_ae ((hae_U k).mono fun t htk ↦ by
          change (e t • A (v t)) (U_seq k t) = _; rw [htk, smul_apply, smul_eq_mul])
      rw [hc, ← integral_sub hIk hI2]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [map_sub, mul_sub]
    have hR : (∫ t in Ioo 0 T, ((e • fun t ↦ A (v t)) t) (U t)) -
        ∫ t in Ioo 0 T, e t * A (v t) (v t) =
        ∫ t in Ioo 0 T, e t * A (v t) (U t - v t) := by
      have hc : ∫ t in Ioo 0 T, ((e • fun t ↦ A (v t)) t) (U t) =
          ∫ t in Ioo 0 T, e t * A (v t) (U t) :=
        integral_congr_ae (ae_of_all _ fun t ↦ by
          change (e t • A (v t)) (U t) = _; rw [smul_apply, smul_eq_mul])
      rw [hc, ← integral_sub hI1 hI2]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [map_sub, mul_sub]
    rwa [hL, hR] at h_lim
  have ht_wT : Tendsto (fun k ↦ ⟪ι (y (φ k) T) - w_T, w_T⟫_ℝ) atTop (𝓝 0) := by
    simpa [innerSL_apply_apply, real_inner_comm, inner_sub_left,
      real_inner_self_eq_norm_sq] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hwT_lim (innerSL ℝ w_T)).sub_const
        (⟪w_T, w_T⟫_ℝ)
  have ht_all := ge_of_tendsto (((((ht_g.add tendsto_const_nhds).sub
    (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_wT))).sub
    (tendsto_const_nhds.mul ht_ι)).add tendsto_const_nhds).sub ht_Ay |>.sub ht_Av)
    (Eventually.of_forall h_upper)
  simp only [mul_zero, add_zero] at ht_all
  have hI_ηU := memLp_smul_integrable_apply he_top hη_memLp (Lp.memLp U)
  have hI_ηv := memLp_smul_integrable_apply he_top hη_memLp hv2
  have hI_Av_sub := memLp_smul_integrable_apply he_top hAv_memLp ((Lp.memLp U).sub hv2)
  have hI_ιU : Integrable (fun t ↦ e t * ‖ι (U t)‖ ^ 2) μ := by
    simpa [ContinuousLinearMap.gelfandDual_apply, real_inner_self_eq_norm_sq] using
      memLp_smul_integrable_apply he_top (ι.gelfandDual.comp_memLp' hιU2) (Lp.memLp U)
  have hI_ιUv : Integrable (fun t ↦ e t * ⟪ι (U t), ι (v t)⟫_ℝ) μ := by
    simpa [ContinuousLinearMap.gelfandDual_apply, real_inner_comm] using
      memLp_smul_integrable_apply he_top (ι.gelfandDual.comp_memLp' hιv2) (Lp.memLp U)
  have hI_ιv : Integrable (fun t ↦ e t * ‖ι (v t)‖ ^ 2) μ := by
    simpa [ContinuousLinearMap.gelfandDual_apply, real_inner_self_eq_norm_sq] using
      memLp_smul_integrable_apply he_top (ι.gelfandDual.comp_memLp' hιv2) hv2
  have hrew : ∫ t in Ioo 0 T, e t * ((η t - A (v t)) (U t - v t) + ω_H * ‖ι (U t - v t)‖ ^ 2) =
      (∫ t in Ioo 0 T, e t * η t (U t)) + ω_H * (∫ t in Ioo 0 T, e t * ‖ι (U t)‖ ^ 2) -
      2 * ω_H * (∫ t in Ioo 0 T, e t * ⟪ι (U t), ι (v t)⟫_ℝ) +
      ω_H * (∫ t in Ioo 0 T, e t * ‖ι (v t)‖ ^ 2) -
      (∫ t in Ioo 0 T, e t * η t (v t)) -
      (∫ t in Ioo 0 T, e t * A (v t) (U t - v t)) := by
    have heq : (fun t ↦ e t * ((η t - A (v t)) (U t - v t) + ω_H * ‖ι (U t - v t)‖ ^ 2)) =
        fun t ↦ e t * η t (U t) - e t * η t (v t) - e t * A (v t) (U t - v t) +
          (ω_H * (e t * ‖ι (U t)‖ ^ 2) - 2 * ω_H * (e t * ⟪ι (U t), ι (v t)⟫_ℝ) +
            ω_H * (e t * ‖ι (v t)‖ ^ 2)) := by
      ext t; simp only [sub_apply, map_sub, norm_sub_sq_real]; ring
    have hI_Av_sub' : Integrable (fun t ↦ e t * A (v t) (U t - v t)) μ := hI_Av_sub
    have h_id := integral_minty_split (ω_H := ω_H) hI_ηU hI_ηv hI_Av_sub' hI_ιU hI_ιUv hI_ιv
    change ∫ t, e t * ((η t - A (v t)) (U t - v t) + ω_H * ‖ι (U t - v t)‖ ^ 2) ∂μ = _
    rw [heq]
    linarith [h_id]
  change 0 ≤ ∫ t in Ioo 0 T, e t * ((η t - A (v t)) (U t - v t) + ω_H * ‖ι (U t - v t)‖ ^ 2)
  rw [hrew]
  linarith

private lemma galerkin_minty_identification {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T)
    {A : V → StrongDual ℝ V} (hA_demi : IsDemicontinuous A) (hA_bdd : IsBoundedOperator A)
    {ω_H C_V : ℝ} (hω_H : 0 < ω_H)
    (hmon : ∀ u v : V, -ω_H * ‖ι (u - v)‖ ^ 2 ≤ (A u - A v) (u - v))
    {g₀ : ℝ → StrongDual ℝ V} (hg₀_memLp : MemLp g₀ 2 (volume.restrict (Ioo 0 T))) {u₀ : V}
    (y y' : ℕ → ℝ → V) (U_seq G_seq : ℕ → Lp V 2 (volume.restrict (Ioo 0 T)))
    (U U' G : Lp V 2 (volume.restrict (Ioo 0 T))) (w_T : H) (φ : ℕ → ℕ)
    (hy_cont : ∀ n, Continuous (y n)) (hy'_cont : ∀ n, Continuous (y' n))
    (hy0 : ∀ n, y n 0 = u₀)
    (hy_deriv : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (y n) (y' n t) (Icc 0 T) t)
    (hy_self : ∀ n, ∀ t ∈ Icc 0 T, ⟪ι (y' n t), ι (y n t)⟫_ℝ + A (y n t) (y n t) = g₀ t (y n t))
    (hy_bd : ∀ n, ∀ t ∈ Icc 0 T, ‖y n t‖ ≤ C_V)
    (hae_U : ∀ k, (U_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y (φ k))
    (hae_G : ∀ k, (G_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ (InnerProductSpace.toDual ℝ V).symm (A (y (φ k) t)))
    (hU_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (U_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U)))
    (hG_lim : Tendsto (fun k ↦ toWeakSpace ℝ _ (G_seq k)) atTop (𝓝 (toWeakSpace ℝ _ G)))
    (hwT_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (ι (y (φ k) T))) atTop
      (𝓝 (toWeakSpace ℝ H w_T)))
    (hU_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖U t‖ ≤ C_V)
    (hU_top : MemLp (U : ℝ → V) ⊤ (volume.restrict (Ioo 0 T)))
    (hιU'2 : MemLp (fun t ↦ ι.gelfandDual (ι (U' t))) 2 (volume.restrict (Ioo 0 T)))
    (hη_memLp : MemLp (fun t ↦ InnerProductSpace.toDual ℝ V (G t)) 2 (volume.restrict (Ioo 0 T)))
    (hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (U : ℝ → V) U' 1)
    {u_cont : ℝ → H} (hu_cont : ContinuousOn u_cont (Icc 0 T))
    (hu_ae : (fun t ↦ ι (U t)) =ᵐ[volume.restrict (Ioo 0 T)] u_cont)
    (hu0_eq : u_cont 0 = ι u₀) (huT_eq : u_cont T = w_T)
    (hlim_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ι.gelfandDual (ι (U' t)) + InnerProductSpace.toDual ℝ V (G t) = g₀ t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), InnerProductSpace.toDual ℝ V (G t) = A (U t) := by
  let μ := volume.restrict (Ioo 0 T)
  let _ := isFiniteMeasure_Ioo 0 T
  let d := TopologicalSpace.denseSeq V
  let η : ℝ → StrongDual ℝ V := fun t ↦ InnerProductSpace.toDual ℝ V (G t)
  let e : ℝ → ℝ := fun t ↦ Real.exp (-(2 * ω_H) * t)
  have he_top : MemLp e ⊤ μ := ContinuousOn.memLp_top_restrict_of_subset_isCompact
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have he_le_one : ∀ t ∈ Icc 0 T, e t ≤ 1 := fun t ht ↦
    Real.exp_le_one_iff.mpr (by nlinarith [hω_H.le, ht.1])
  have h_dense : ∀ j : ℕ, ∀ᵐ t ∂μ, η t (d j) = A (U t) (d j) := fun j ↦ by
    have hAU_memLp := (memLp_demicontinuous_comp hA_demi hA_bdd (Lp.aestronglyMeasurable U) hU_bd).2
    have hint_diff : Integrable (fun t ↦ e t * (η t - A (U t)) (d j)) μ :=
      (he_top.smul ((ContinuousLinearMap.apply ℝ ℝ (d j)).comp_memLp'
        (hη_memLp.sub hAU_memLp))).integrable one_le_two
    have hpos_ge : ∀ (z : V) (s : Set ℝ), MeasurableSet s →
        0 ≤ ∫ t in s, e t * (η t - A (U t)) z ∂μ := fun z s hs ↦ by
      let w : ℝ → V := s.indicator (fun _ ↦ z)
      have hw_top : MemLp w ⊤ μ := memLp_top_of_bound (aestronglyMeasurable_const.indicator hs)
        ‖z‖ (ae_of_all _ fun t ↦ by by_cases ht : t ∈ s <;> simp [w, ht])
      let θ : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)
      have hθ_pos : ∀ m, 0 < θ m := fun m ↦ by positivity
      have hθ_le : ∀ m, θ m ≤ 1 := fun m ↦
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      have hθ_tend : Tendsto θ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      obtain ⟨M_1', hM1'⟩ := hA_bdd.exists_norm_le (C_V + ‖z‖)
      let M_1 : ℝ := max M_1' 0
      let F : ℕ → ℝ → ℝ := fun m t ↦ e t * (η t - A (U t - θ m • w t)) (w t)
      have hF_meas : ∀ m, AEStronglyMeasurable (F m) μ := fun m ↦ by
        have hvm : MemLp (fun t ↦ U t - θ m • w t) ⊤ μ := hU_top.sub (hw_top.const_smul (θ m))
        have hvm_bd : ∀ᵐ t ∂μ, ‖U t - θ m • w t‖ ≤ C_V + ‖z‖ := hU_bd.mono fun t ht ↦ by
          have hw_bd : ‖w t‖ ≤ ‖z‖ := by by_cases hts : t ∈ s <;> simp [w, hts]
          calc ‖U t - θ m • w t‖ ≤ ‖U t‖ + ‖θ m • w t‖ := norm_sub_le _ _
            _ = ‖U t‖ + θ m * ‖w t‖ := by rw [norm_smul, Real.norm_of_nonneg (hθ_pos m).le]
            _ ≤ C_V + 1 * ‖z‖ :=
                add_le_add ht (mul_le_mul (hθ_le m) hw_bd (norm_nonneg _) zero_le_one)
            _ = C_V + ‖z‖ := by ring
        have hAv : MemLp (fun t ↦ A (U t - θ m • w t)) 2 μ :=
          (memLp_demicontinuous_comp hA_demi hA_bdd hvm.aestronglyMeasurable
            (R := C_V + ‖z‖) hvm_bd).2
        have hprod : MemLp (fun t ↦ e t • (η t - A (U t - θ m • w t))) 2 μ :=
          he_top.smul (hη_memLp.sub hAv)
        have hw2 : MemLp w 2 μ := hw_top.mono_exponent le_top
        exact (hprod.integrable_apply hw2).aestronglyMeasurable
      have hF_bound : ∀ m, ∀ᵐ t ∂μ, ‖F m t‖ ≤ (‖η t‖ + M_1) * ‖z‖ := fun m ↦ by
        filter_upwards [hU_bd, ae_restrict_mem measurableSet_Ioo] with t ht htI
        have hw_bd : ‖w t‖ ≤ ‖z‖ := by by_cases hts : t ∈ s <;> simp [w, hts]
        have hvm_bd : ‖U t - θ m • w t‖ ≤ C_V + ‖z‖ :=
          calc ‖U t - θ m • w t‖ ≤ ‖U t‖ + ‖θ m • w t‖ := norm_sub_le _ _
            _ = ‖U t‖ + θ m * ‖w t‖ := by rw [norm_smul, Real.norm_of_nonneg (hθ_pos m).le]
            _ ≤ C_V + 1 * ‖z‖ :=
                add_le_add ht (mul_le_mul (hθ_le m) hw_bd (norm_nonneg _) zero_le_one)
            _ = C_V + ‖z‖ := by ring
        have he_bd : ‖e t‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact he_le_one t (Ioo_subset_Icc_self htI)
        have hpair_bd : ‖(η t - A (U t - θ m • w t)) (w t)‖ ≤ (‖η t‖ + M_1) * ‖z‖ :=
          ((η t - A _).le_opNorm _).trans (mul_le_mul ((norm_sub_le _ _).trans
            (add_le_add le_rfl ((hM1' _ hvm_bd).trans (le_max_left _ _))))
            hw_bd (norm_nonneg _) (add_nonneg (norm_nonneg _) (le_max_right _ _)))
        rw [Real.norm_eq_abs, abs_mul]
        calc |e t| * |(η t - A (U t - θ m • w t)) (w t)| ≤ 1 * ((‖η t‖ + M_1) * ‖z‖) :=
              mul_le_mul he_bd hpair_bd (abs_nonneg _) zero_le_one
          _ = (‖η t‖ + M_1) * ‖z‖ := one_mul _
      have hbound_int : Integrable (fun t ↦ (‖η t‖ + M_1) * ‖z‖) μ :=
        ((hη_memLp.integrable one_le_two).norm.add (integrable_const M_1)).mul_const ‖z‖
      have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun m ↦ F m t) atTop
          (𝓝 (e t * (η t - A (U t)) (w t))) := ae_of_all _ fun t ↦ by
        have hv_lim : Tendsto (fun m ↦ U t - θ m • w t) atTop (𝓝 (U t)) := by
          simpa only [zero_smul, sub_zero] using
            tendsto_const_nhds.sub (hθ_tend.smul_const (w t))
        exact tendsto_const_nhds.mul
          (tendsto_const_nhds.sub ((hA_demi (w t)).continuousAt.tendsto.comp hv_lim))
      have hdct := tendsto_integral_of_dominated_convergence (μ := μ)
        (fun t ↦ (‖η t‖ + M_1) * ‖z‖) hF_meas hbound_int hF_bound hF_lim
      have h_err : Tendsto (fun m ↦ θ m * ω_H * ∫ t in Ioo 0 T, e t * ‖ι (w t)‖ ^ 2) atTop
          (𝓝 0) := by
        simpa using (hθ_tend.mul_const ω_H).mul_const (∫ t in Ioo 0 T, e t * ‖ι (w t)‖ ^ 2)
      have h_nonneg_m : ∀ m : ℕ, 0 ≤ (∫ t in Ioo 0 T, F m t) +
          θ m * ω_H * ∫ t in Ioo 0 T, e t * ‖ι (w t)‖ ^ 2 := fun m ↦ by
        have hm : 0 ≤ ∫ t in Ioo 0 T, e t *
            ((η t - A (U t - θ m • w t)) (U t - (U t - θ m • w t)) +
              ω_H * ‖ι (U t - (U t - θ m • w t))‖ ^ 2) :=
          galerkin_minty_test hT hA_demi hA_bdd hω_H hmon hg₀_memLp y y' U_seq G_seq
            U U' G w_T φ hy_cont hy'_cont hy0 hy_deriv hy_self hy_bd hae_U hae_G hU_lim hG_lim
            hwT_lim hιU'2 hη_memLp hwd hu_cont hu_ae hu0_eq huT_eq hlim_eq
            (hU_top.sub (hw_top.const_smul (θ m)))
        have hI1 : Integrable (F m) μ := hbound_int.mono' (hF_meas m) (hF_bound m)
        have hI2 : Integrable (fun t ↦ e t * ‖ι (w t)‖ ^ 2) μ := by
          have hw2 : MemLp w 2 μ := hw_top.mono_exponent le_top
          have hιw2 : MemLp (fun t ↦ ι (w t)) 2 μ := ι.comp_memLp' hw2
          have h22 : MemLp (fun t ↦ e t • ι.gelfandDual (ι (w t))) 2 μ :=
            he_top.smul (ι.gelfandDual.comp_memLp' hιw2)
          simpa [ContinuousLinearMap.gelfandDual_apply, real_inner_self_eq_norm_sq] using
            h22.integrable_apply hw2
        have hpt_eq : (fun t ↦ e t * ((η t - A (U t - θ m • w t)) (U t - (U t - θ m • w t)) +
            ω_H * ‖ι (U t - (U t - θ m • w t))‖ ^ 2)) =
            fun t ↦ θ m * F m t + (θ m) ^ 2 * ω_H * (e t * ‖ι (w t)‖ ^ 2) := by
          ext t
          have hsub_eq : U t - (U t - θ m • w t) = θ m • w t := by abel
          rw [hsub_eq, map_smul, map_smul, smul_eq_mul, norm_smul,
            Real.norm_of_nonneg (hθ_pos m).le, mul_pow]
          dsimp [F]; ring
        have hm_eq : ∫ t in Ioo 0 T, e t * ((η t - A (U t - θ m • w t)) (U t - (U t - θ m • w t)) +
            ω_H * ‖ι (U t - (U t - θ m • w t))‖ ^ 2) =
            θ m * (∫ t in Ioo 0 T, F m t) +
              (θ m) ^ 2 * ω_H * ∫ t in Ioo 0 T, e t * ‖ι (w t)‖ ^ 2 := by
          change ∫ t, e t * ((η t - A (U t - θ m • w t)) (U t - (U t - θ m • w t)) +
              ω_H * ‖ι (U t - (U t - θ m • w t))‖ ^ 2) ∂μ =
            θ m * (∫ t, F m t ∂μ) + (θ m) ^ 2 * ω_H * ∫ t, e t * ‖ι (w t)‖ ^ 2 ∂μ
          rw [hpt_eq, integral_add (hI1.const_mul (θ m)) (hI2.const_mul _),
            integral_const_mul, integral_const_mul]
        rw [hm_eq] at hm
        have hpos_rhs : 0 ≤ θ m * ((∫ t in Ioo 0 T, F m t) +
            θ m * ω_H * ∫ t in Ioo 0 T, e t * ‖ι (w t)‖ ^ 2) := by linarith
        exact le_of_mul_le_mul_left (by linarith) (hθ_pos m)
      have h0_le : 0 ≤ ∫ t, e t * (η t - A (U t)) (w t) ∂μ := by
        simpa only [add_zero] using ge_of_tendsto (hdct.add h_err) (Eventually.of_forall h_nonneg_m)
      rw [← integral_indicator hs]
      refine h0_le.trans_eq (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
      by_cases ht : t ∈ s <;> simp [w, ht]
    have hzero : ∀ s : Set ℝ, MeasurableSet s →
        ∫ t in s, e t * (η t - A (U t)) (d j) ∂μ = 0 := fun s hs ↦ by
      have hpos1 := hpos_ge (d j) s hs
      have hpos2 := hpos_ge (-d j) s hs
      simp only [map_neg, mul_neg, integral_neg, neg_nonneg] at hpos2
      linarith
    have hae_e := ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ hint_diff.integrableOn) fun s hs _ ↦ hzero s hs
    filter_upwards [hae_e] with t ht
    exact sub_eq_zero.1 ((mul_eq_zero.1 ht).resolve_left (Real.exp_pos _).ne')
  filter_upwards [ae_all_iff.2 h_dense] with t ht
  exact ContinuousLinearMap.ext (congrFun ((TopologicalSpace.denseRange_denseSeq V).equalizer
    (η t).continuous (A (U t)).continuous (funext ht)))

end LimitIdentification

/-! ### Part 3: Main regularity theorem and concrete witness -/

section MainTheorem

/-- **Existence, temporal regularity, and uniqueness for autonomous semi-coercive evolutions.**
Under demicontinuity, boundedness, semi-coercivity, shifted difference-monotonicity,
`g ∈ W^{1,∞,2}(0, T; V*, V*)`, and initial compatibility `g̃(0) - A(u₀) ∈ H`, the Cauchy problem
`ι.gelfandDual (ι (u' t)) + A (u t) = g t`, `u(0) = u₀` admits a unique solution
`(u, u') ∈ W^{1,∞,2}(0, T; V, V)` with `ι ∘ u ∈ W^{1,∞,∞}(0, T; H, H)` and continuous
representative `u_cont ∈ C([0, T]; H)` satisfying `u_cont 0 = ι u₀`. -/
theorem existsUnique_w1infty2_evolution_of_semiCoercive
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} (hι : Function.Injective ι) {T : ℝ} (hT : 0 < T)
    {A : V → StrongDual ℝ V} (hA_demi : IsDemicontinuous A) (hA_bdd : IsBoundedOperator A)
    {p_V : Seminorm ℝ V} {c₀ c₁ c₂ : ℝ} (hA_coe : IsSemiCoercive ι A p_V c₀ c₁ c₂)
    {C₀ C₂ : ℝ} (hC₀ : 0 < C₀)
    (hA_mon : ∀ u v : V, C₀ * p_V (u - v) ^ 2 - C₂ * ‖ι (u - v)‖ ^ 2 ≤ (A u - A v) (u - v))
    {g g' : ℝ → StrongDual ℝ V}
    (hg : IsW1pqOn (ContinuousLinearMap.id ℝ (StrongDual ℝ V)) 0 T ⊤ 2 g g') {u₀ : V}
    (hw₀ : ∃ g₀ : ℝ → StrongDual ℝ V, ContinuousOn g₀ (Icc 0 T) ∧
      g =ᵐ[volume.restrict (Ioo 0 T)] g₀ ∧ ∃ w₀ : H, ι.gelfandDual w₀ = g₀ 0 - A u₀) :
    ∃ u u' : ℝ → V, ∃ u_cont : ℝ → H,
      IsW1pqOn (ContinuousLinearMap.id ℝ V) 0 T ⊤ 2 u u' ∧
      IsW1pqOn (ContinuousLinearMap.id ℝ H) 0 T ⊤ ⊤ (fun t ↦ ι (u t)) (fun t ↦ ι (u' t)) ∧
      ContinuousOn u_cont (Icc 0 T) ∧
      (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo 0 T)] u_cont ∧
      u_cont 0 = ι u₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ι.gelfandDual (ι (u' t)) + A (u t) = g t) ∧
      (∀ v v' : ℝ → V, ∀ v_cont : ℝ → H,
        IsW1pqOn (ContinuousLinearMap.id ℝ V) 0 T ⊤ 2 v v' →
        ContinuousOn v_cont (Icc 0 T) →
        (fun t ↦ ι (v t)) =ᵐ[volume.restrict (Ioo 0 T)] v_cont →
        v_cont 0 = ι u₀ →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ι.gelfandDual (ι (v' t)) + A (v t) = g t) →
        v =ᵐ[volume.restrict (Ioo 0 T)] u ∧ EqOn v_cont u_cont (Icc 0 T)) := by
  let μ_I := volume.restrict (Ioo 0 T)
  let _ := isFiniteMeasure_Ioo 0 T
  obtain ⟨g₀, hg₀_cont, hg₀_ae, w₀, hw₀_eq⟩ := hw₀
  obtain ⟨μ, ω, κ, hμ, hω, hκ, hcoe⟩ := hA_coe.mul_norm_sq_sub_le
  obtain ⟨cNorm, hcNorm, hnorm⟩ := hA_coe.exists_norm_le
  obtain ⟨μ_V, ω_H, hμ_V, hω_H, hmon⟩ := shifted_norm_monotonicity hcNorm hnorm hC₀ hA_mon
  obtain ⟨M_g', hMg'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₀_cont
  have hshift := continuousOn_rep_shift_norm_sq_le hT hg hg₀_cont hg₀_ae
  obtain ⟨y, y', U_seq, U'_seq, G_seq, U, U', G, w_T, C_V, B_1, φ, _, _, hφ, hgal_prop,
    hae_seq, hU_lim, hU'_lim, hG_lim, hwT_lim⟩ :=
    nonlinearGalerkin_weak_extract hι hT hA_demi hA_bdd hμ hω hκ hμ_V hω_H hcoe hmon hg₀_cont
      (fun t ht ↦ (hMg' t ht).trans (le_max_left M_g' 0)) hshift hw₀_eq
  have hU_bd : ∀ᵐ t ∂μ_I, ‖U t‖ ≤ C_V := ae_norm_le_of_tendsto_toWeakSpace_Lp hU_lim fun k ↦ by
    filter_upwards [(hae_seq k).1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]; exact (hgal_prop (φ k)).2.2.2.2.2.2.2.1 t (Ioo_subset_Icc_self htI)
  have hU_top : MemLp (U : ℝ → V) ⊤ μ_I := memLp_top_of_bound (Lp.aestronglyMeasurable U) C_V hU_bd
  have hιU'_lim : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ_I) (ι.compLpL 2 μ_I (U'_seq k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 μ_I) (ι.compLpL 2 μ_I U'))) :=
    ((WeakSpace.map (ι.compLpL 2 μ_I)).continuous.tendsto _).comp hU'_lim
  have hιU'_bd : ∀ᵐ t ∂μ_I, ‖ι (U' t)‖ ≤ √B_1 := by
    have hbd := ae_norm_le_of_tendsto_toWeakSpace_Lp hιU'_lim fun k ↦ by
      filter_upwards [ι.coeFn_compLpL (U'_seq k), (hae_seq k).2.1,
        ae_restrict_mem measurableSet_Ioo] with t h1 h2 htI
      rw [h1, h2]
      exact Real.le_sqrt_of_sq_le ((hgal_prop (φ k)).2.2.2.2.2.2.2.2 t (Ioo_subset_Icc_self htI))
    filter_upwards [hbd, ι.coeFn_compLpL U'] with t ht1 ht2; rwa [← ht2]
  have hιU'_top : MemLp (fun t ↦ ι (U' t)) ⊤ μ_I :=
    memLp_top_of_bound (ι.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U'))
      (√B_1) hιU'_bd
  have hwd := galerkin_weak_deriv hT y y' U_seq U'_seq U U' φ
    (fun n ↦ (hgal_prop n).1) (fun n ↦ (hgal_prop n).2.1)
    (fun n ↦ (hgal_prop n).2.2.2.2.2.1) (fun k ↦ (hae_seq k).1) (fun k ↦ (hae_seq k).2.1)
    hU_lim hU'_lim
  have hwdι : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι (U t)) (fun t ↦ ι (U' t)) 1 := by
    simpa only [ContinuousLinearMap.id_apply] using hwd.clm_comp ι
  obtain ⟨u_cont, hu_cont, hu_ae⟩ :=
    hwdι.exists_continuousOn_ae_eq ((hιU'_top.mono_exponent le_top).integrable one_le_two)
  obtain ⟨hu0, huT⟩ := galerkin_endpoints hT y y' U_seq U'_seq U U' φ
    (fun n ↦ (hgal_prop n).1) (fun n ↦ (hgal_prop n).2.1) (fun n ↦ (hgal_prop n).2.2.2.2.1)
    (fun n ↦ (hgal_prop n).2.2.2.2.2.1) (fun k ↦ (hae_seq k).1) (fun k ↦ (hae_seq k).2.1)
    hU_lim hU'_lim hwT_lim hιU'_top hwdι hu_cont hu_ae
  have hη_memLp : MemLp (fun t ↦ InnerProductSpace.toDual ℝ V (G t)) 2 μ_I :=
    ((InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp'
      (Lp.memLp G)
  have hg₀_memLp : MemLp g₀ 2 μ_I := (ContinuousOn.memLp_top_restrict_of_subset_isCompact
    hg₀_cont isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top
  have hιU'2 : MemLp (fun t ↦ ι.gelfandDual (ι (U' t))) 2 μ_I :=
    ι.gelfandDual.comp_memLp' (hιU'_top.mono_exponent le_top)
  have hlim_eq := galerkin_limit_equation hT hA_demi y y' U'_seq G_seq U' G φ hφ
    (fun n ↦ (hgal_prop n).1) (fun n ↦ (hgal_prop n).2.1) (fun n ↦ (hgal_prop n).2.2.2.2.2.2.1)
    (fun k ↦ (hae_seq k).2.1) (fun k ↦ (hae_seq k).2.2) hU'_lim hG_lim hιU'2 hη_memLp hg₀_memLp
  have hminty := galerkin_minty_identification hT hA_demi hA_bdd hω_H
    (fun u v ↦ by linarith [hmon u v, mul_nonneg hμ_V.le (sq_nonneg ‖u - v‖)]) hg₀_memLp y y'
    U_seq G_seq U U' G w_T φ (fun n ↦ (hgal_prop n).1) (fun n ↦ (hgal_prop n).2.1)
    (fun n ↦ (hgal_prop n).2.2.2.2.1) (fun n ↦ (hgal_prop n).2.2.2.2.2.1)
    (fun n t ht ↦ (hgal_prop n).2.2.2.2.2.2.1 t ht (y n t) ((hgal_prop n).2.2.1 t))
    (fun n ↦ (hgal_prop n).2.2.2.2.2.2.2.1) (fun k ↦ (hae_seq k).1) (fun k ↦ (hae_seq k).2.2)
    hU_lim hG_lim hwT_lim hU_bd hU_top hιU'2 hη_memLp hwd hu_cont hu_ae hu0 huT hlim_eq
  have heq_g : ∀ᵐ t ∂μ_I, ι.gelfandDual (ι (U' t)) + A (U t) = g t := by
    filter_upwards [hlim_eq, hminty, hg₀_ae] with t ht1 ht2 ht3
    rw [← ht2, ht1, ht3]
  have hW1 : IsW1pqOn (ContinuousLinearMap.id ℝ V) 0 T ⊤ 2 U U' := ⟨hU_top, Lp.memLp U', hwd⟩
  refine ⟨U, U', u_cont, hW1, ⟨ι.comp_memLp' hU_top, hιU'_top, hwdι⟩, hu_cont, hu_ae, hu0,
    heq_g, fun v v' v_cont hv hv_cont hv_ae hv0 hveq ↦ evolution_ae_eq_of_semiCoercive hT hA_coe
      hC₀ hA_mon hW1 hv hu_cont hv_cont hu_ae hv_ae (hu0.trans hv0.symm) heq_g hveq⟩

/-- Concrete `[Nontrivial]` witness on any nontrivial separable real Hilbert space `H`
(`V = H`, `ι = id`, `A = innerSL ℝ`, `g t = (t + 1) • innerSL ℝ x₀`, `u₀ = x₀ ≠ 0`) verifying
joint satisfiability of all hypotheses of `existsUnique_w1infty2_evolution_of_semiCoercive`. -/
theorem existsUnique_w1infty2_evolution_innerSL_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Nontrivial H] :
    ∃ (u u' u_cont : ℝ → H) (x₀ : H), x₀ ≠ 0 ∧
      IsW1pqOn (ContinuousLinearMap.id ℝ H) 0 1 ⊤ 2 u u' ∧
      IsW1pqOn (ContinuousLinearMap.id ℝ H) 0 1 ⊤ ⊤ u u' ∧
      ContinuousOn u_cont (Icc 0 1) ∧ u =ᵐ[volume.restrict (Ioo 0 1)] u_cont ∧
      u_cont 0 = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 1),
        (ContinuousLinearMap.id ℝ H).gelfandDual (u' t) + innerSL ℝ (u t) =
          (t + 1) • (innerSL ℝ x₀ : StrongDual ℝ H) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let _ := isFiniteMeasure_Ioo 0 1
  let ℓ : StrongDual ℝ H := innerSL ℝ x₀
  let g : ℝ → StrongDual ℝ H := fun t ↦ (t + 1) • ℓ
  let g' : ℝ → StrongDual ℝ H := fun _ ↦ ℓ
  have hg_cont : Continuous g := (continuous_id.add continuous_const).smul continuous_const
  have hg : IsW1pqOn (ContinuousLinearMap.id ℝ (StrongDual ℝ H)) 0 1 ⊤ 2 g g' := by
    refine ⟨memLp_top_of_bound hg_cont.aestronglyMeasurable
      (2 * ‖ℓ‖) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)),
      memLp_const ℓ, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg _)
    · simpa only [ContinuousLinearMap.id_apply] using hasWeakLineDerivOn_of_hasLineDerivAt
        (Ω := ⟨Ioo 0 1, isOpen_Ioo⟩)
        (hg_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
        ((continuous_const : Continuous g').continuousOn.locallyIntegrableOn measurableSet_Ioo)
        fun t _ ↦ by
          have hd : HasDerivAt g (g' t) t := by
            simpa only [g, g', id_eq, one_smul] using
              ((hasDerivAt_id t).add_const (1 : ℝ)).smul_const ℓ
          simpa only [g', ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
            hd.hasFDerivAt.hasLineDerivAt 1
  have hw₀ : ∃ g₀ : ℝ → StrongDual ℝ H, ContinuousOn g₀ (Icc 0 1) ∧
      g =ᵐ[volume.restrict (Ioo 0 1)] g₀ ∧
      ∃ w₀ : H, (ContinuousLinearMap.id ℝ H).gelfandDual w₀ = g₀ 0 - innerSL ℝ x₀ :=
    ⟨g, ((continuous_id.add continuous_const).smul continuous_const).continuousOn,
      EventuallyEq.rfl, 0, by simp [g, ℓ]⟩
  obtain ⟨u, u', u_cont, hW1, hW1ι, hu_cont, hu_ae, hu0, heq, -⟩ :=
    existsUnique_w1infty2_evolution_of_semiCoercive (C₂ := 0) Function.injective_id zero_lt_one
      isDemicontinuous_innerSL isBoundedOperator_innerSL isSemiCoercive_innerSL zero_lt_one
      (fun u v ↦ by
        simp only [coe_normSeminorm, one_mul, ContinuousLinearMap.id_apply]
        exact le_of_eq (by
          rw [zero_mul, sub_zero, sub_apply, innerSL_apply_apply, innerSL_apply_apply,
            ← inner_sub_left, real_inner_self_eq_norm_sq]))
      hg hw₀
  exact ⟨u, u', u_cont, x₀, hx₀, hW1, hW1ι, hu_cont, hu_ae, hu0, heq⟩

end MainTheorem

end TauCeti.PDE
