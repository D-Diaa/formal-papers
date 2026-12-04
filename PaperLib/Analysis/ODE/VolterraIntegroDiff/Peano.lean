module

public import PaperLib.Analysis.ODE.VolterraIntegroDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Cauchy–Peano Local Existence for Nonlinear Volterra Integro-Differential Equations

This module establishes the Cauchy–Peano local existence theorem for nonlinear Volterra
integro-differential equations (VIDEs)
$$y'(t) = f(t, y(t)) + \int_{t_0}^t K(t, s, y(s))\,ds, \qquad y(t_0) = y_0$$
on a proper real normed vector space `E` (in particular every finite-dimensional real normed
space), without any Lipschitz hypothesis on `f` or `K`.

Using `TauCeti.centeredRadialRetraction` onto `closedBall y₀ b`, the Arzelà–Ascoli compactness
criterion `ArzelaAscoli.isCompact_closure_range_of_equicontinuous`, and Schauder's fixed-point
theorem `TauCeti.schauderFixedPoint_closedConvex_continuousOn` on `C(Icc tmin tmax, E)`, we prove:
1. **Integral-bound Cauchy–Peano theorem**
   (`PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_Icc_of_integral_bound`): existence of
   a continuous solution staying in `closedBall y₀ b` on `Icc tmin tmax` whenever `‖f t y‖ ≤ M_f`,
   `‖∫ s in t₀..t, K t s (φ s)‖ ≤ N`, and `(M_f + N) * max (tmax - t₀) (t₀ - tmin) ≤ b`.
2. **Pointwise-bound Cauchy–Peano theorem**
   (`PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_Icc_of_continuousOn`): the standard
   corollary with `N = M_K * (tmax - tmin)` when `‖K t s y‖ ≤ M_K` on
   `(Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ closedBall y₀ b`, together with symmetric and local
   neighborhood existence corollaries.
3. **Peano non-uniqueness and finite-time blowup sharpness witnesses**:
   * `y' = 3 |y|^{2/3}`, `y(0) = 0` on `[0, 1 / 3]` satisfies every hypothesis of Cauchy–Peano
     existence (`b = 1`, `M_f = 3`, `M_K = 0`) while admitting multiple solutions (`0` and
     `t ↦ t ^ 3`).
   * `y' = y ^ 2`, `y(0) = 1` admits the explicit local solution `(1 - t)⁻¹` on `[0, 1 / 2]` but
     admits no solution on `[0, 2]`, proving sharpness of the interval-size condition.

## Main results

- `PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_Icc_of_integral_bound`
- `PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_Icc_of_continuousOn`
- `PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_Icc_symmetric_of_continuousOn`
- `PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_nhds_of_continuousOn`
- `PaperLib.MeasureTheory.isVolterraIntegroDiffSolOn_sq_Icc_half`
- `PaperLib.MeasureTheory.not_exists_isVolterraIntegroDiffSolOn_sq_Icc_two`

## References

- G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press, 1990, DOI `10.1017/cbo9780511662805`.
- H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, DOI `10.1017/cbo9780511543234`.
- J. A. Nohel, *Some problems in nonlinear Volterra integral equations*, Bull. Amer. Math. Soc.
  **68** (1962), 323–329, DOI `10.1090/s0002-9904-1962-10790-3`.
- S.-O. Londen, *On a nonlinear Volterra integral equation*, J. Differential Equations **14**
  (1973), 106–120, DOI `10.1016/0022-0396(73)90080-6`.
- W. J. Hrusa, *A nonlinear functional differential equation in Banach space with applications to
  materials with fading memory*, Arch. Rational Mech. Anal. **84** (1983), 99–137,
  DOI `10.1007/bf00252129`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace PaperLib.MeasureTheory

section PeanoProper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Cauchy–Peano local existence theorem for nonlinear VIDEs (integral-bound form)** on a proper
real normed space `E`: if `t₀ ∈ Icc tmin tmax`, `0 ≤ b`, `0 ≤ M_f`, `0 ≤ N`,
`(M_f + N) * max (tmax - t₀) (t₀ - tmin) ≤ b`, `f` is continuous and bounded by `M_f` on
`Icc tmin tmax ×ˢ closedBall y₀ b`, `K` is continuous on
`(Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ closedBall y₀ b`, and `‖∫ s in t₀..t, K t s (φ s)‖ ≤ N` for
every continuous curve `φ` in `closedBall y₀ b`, then there exists a continuous curve `y : ℝ → E`
taking values in `closedBall y₀ b` on `Icc tmin tmax` that satisfies
`IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y`. -/
theorem exists_isVolterraIntegroDiffSolOn_Icc_of_integral_bound
    {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {tmin tmax t₀ b M_f N : ℝ} {y₀ : E}
    (ht₀ : t₀ ∈ Icc tmin tmax) (hb : 0 ≤ b) (hMf : 0 ≤ M_f) (hN : 0 ≤ N)
    (hmul : (M_f + N) * max (tmax - t₀) (t₀ - tmin) ≤ b)
    (hf_cont : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ closedBall y₀ b))
    (hf_bound : ∀ t ∈ Icc tmin tmax, ∀ y ∈ closedBall y₀ b, ‖f t y‖ ≤ M_f)
    (hK_cont : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ closedBall y₀ b))
    (hK_int_bound : ∀ φ : ℝ → E, ContinuousOn φ (Icc tmin tmax) →
      (∀ t ∈ Icc tmin tmax, φ t ∈ closedBall y₀ b) →
      ∀ t ∈ Icc tmin tmax, ‖∫ s in t₀..t, K t s (φ s)‖ ≤ N) :
    ∃ y : ℝ → E, Continuous y ∧ (∀ t ∈ Icc tmin tmax, y t ∈ closedBall y₀ b) ∧
      IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y := by
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  let t₀' : Icc tmin tmax := ⟨t₀, ht₀⟩
  let ret : E → E := TauCeti.centeredRadialRetraction y₀ b
  have hret_lip : LipschitzWith 2 ret := TauCeti.lipschitzWith_centeredRadialRetraction hb
  have hret_cont : Continuous ret := hret_lip.continuous
  have hret_mem : ∀ x, ret x ∈ closedBall y₀ b :=
    TauCeti.centeredRadialRetraction_mem_closedBall hb
  let extCurve (γ : C(Icc tmin tmax, E)) (t : ℝ) : E := ret (γ (projIcc tmin tmax hle t))
  have hext_cont (γ : C(Icc tmin tmax, E)) : Continuous (extCurve γ) :=
    hret_cont.comp (γ.continuous.comp continuous_projIcc)
  have hext_mem (γ : C(Icc tmin tmax, E)) (t : ℝ) : extCurve γ t ∈ closedBall y₀ b :=
    hret_mem _
  let rhs (γ : C(Icc tmin tmax, E)) (τ : ℝ) : E :=
    f τ (extCurve γ τ) + ∫ s in t₀..τ, K τ s (extCurve γ s)
  have hrhs_cont (γ : C(Icc tmin tmax, E)) : ContinuousOn (rhs γ) (Icc tmin tmax) :=
    continuousOn_volterraIntegroDiffRHS_Icc ht₀ hf_cont hK_cont (hext_cont γ).continuousOn
      fun τ _ ↦ hext_mem γ τ
  have hrhs_bound (γ : C(Icc tmin tmax, E)) {τ : ℝ} (hτ : τ ∈ Icc tmin tmax) :
      ‖rhs γ τ‖ ≤ M_f + N := by
    have hf_bd := hf_bound τ hτ (extCurve γ τ) (hext_mem γ τ)
    have hK_bd := hK_int_bound (extCurve γ) (hext_cont γ).continuousOn
      (fun s _ ↦ hext_mem γ s) τ hτ
    exact (norm_add_le _ _).trans (add_le_add hf_bd hK_bd)
  have hint_rhs (γ : C(Icc tmin tmax, E)) (t : Icc tmin tmax) :
      IntervalIntegrable (rhs γ) volume t₀ t.1 :=
    ((hrhs_cont γ).mono (uIcc_subset_Icc ht₀ t.2)).intervalIntegrable
  let Lnn : ℝ≥0 := ⟨M_f + N, add_nonneg hMf hN⟩
  have hlip_P (γ : C(Icc tmin tmax, E)) :
      LipschitzWith Lnn (fun t : Icc tmin tmax ↦ y₀ + ∫ τ in t₀..t.1, rhs γ τ) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, add_sub_add_left_eq_sub,
      integral_interval_sub_left (hint_rhs γ t₁) (hint_rhs γ t₂), Subtype.dist_eq, Real.dist_eq]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc tmin tmax := uIoc_subset_uIcc.trans (uIcc_subset_Icc t₂.2 t₁.2) hτ
    exact hrhs_bound γ hτ'
  let P (γ : C(Icc tmin tmax, E)) : C(Icc tmin tmax, E) :=
    ⟨fun t ↦ y₀ + ∫ τ in t₀..t.1, rhs γ τ, (hlip_P γ).continuous⟩
  have hP_t₀ (γ : C(Icc tmin tmax, E)) : P γ t₀' = y₀ := by simp [P, t₀']
  have hP_ball (γ : C(Icc tmin tmax, E)) (t : Icc tmin tmax) : P γ t ∈ closedBall y₀ b := by
    rw [mem_closedBall, ← hP_t₀ γ]
    calc dist (P γ t) (P γ t₀')
        ≤ Lnn * dist t t₀' := (hlip_P γ).dist_le_mul t t₀'
      _ = (M_f + N) * |t.1 - t₀| := by
          change (M_f + N) * dist t t₀' = (M_f + N) * |t.1 - t₀|
          rw [Subtype.dist_eq, Real.dist_eq]
      _ ≤ (M_f + N) * max (tmax - t₀) (t₀ - tmin) := by
          gcongr
          exact abs_sub_le_max_sub t.2.1 t.2.2 t₀
      _ ≤ b := hmul
  let Cset : Set C(Icc tmin tmax, E) :=
    {γ | γ t₀' = y₀ ∧ ∀ t : Icc tmin tmax, γ t ∈ closedBall y₀ b}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {γ : C(Icc tmin tmax, E) | γ t₀' = y₀} :=
      isClosed_eq (continuous_eval_const t₀') continuous_const
    have h2 : IsClosed {γ : C(Icc tmin tmax, E) | ∀ t, γ t ∈ closedBall y₀ b} := by
      have heq : {γ : C(Icc tmin tmax, E) | ∀ t, γ t ∈ closedBall y₀ b} =
          ⋂ t : Icc tmin tmax, (fun γ : C(Icc tmin tmax, E) ↦ γ t) ⁻¹' closedBall y₀ b := by
        ext γ; simp
      rw [heq]
      exact isClosed_iInter fun t ↦ isClosed_closedBall.preimage (continuous_eval_const t)
    exact h1.inter h2
  have hC_conv : Convex ℝ Cset := by
    intro γ₁ hγ₁ γ₂ hγ₂ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨?_, fun t ↦ ?_⟩
    · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, hγ₁.1, hγ₂.1, ← add_smul,
        hsum, one_smul]
    · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]
      exact convex_closedBall y₀ b (hγ₁.2 t) (hγ₂.2 t) hc₁ hc₂ hsum
  have hC_ne : Cset.Nonempty :=
    ⟨ContinuousMap.const _ y₀, rfl, fun _ ↦ mem_closedBall_self hb⟩
  have hP_maps : MapsTo P Cset Cset := fun γ _ ↦ ⟨hP_t₀ γ, hP_ball γ⟩
  have hP_cont : Continuous P := by
    rw [Metric.continuous_iff]
    intro γ ε hε
    have hK_f : IsCompact (Icc tmin tmax ×ˢ closedBall y₀ b) :=
      isCompact_Icc.prod (isCompact_closedBall y₀ b)
    have hK_K : IsCompact ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ closedBall y₀ b) :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall y₀ b)
    have huc_f := Metric.uniformContinuousOn_iff.mp (hK_f.uniformContinuousOn_of_continuous hf_cont)
    have huc_K := Metric.uniformContinuousOn_iff.mp (hK_K.uniformContinuousOn_of_continuous hK_cont)
    let Tlen : ℝ := tmax - tmin
    have hTlen : 0 ≤ Tlen := sub_nonneg.mpr hle
    let ε' : ℝ := ε / (Tlen + Tlen ^ 2 + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith [hTlen, sq_nonneg Tlen])
    obtain ⟨δ₁, hδ₁, huc_f_δ⟩ := huc_f ε' hε'
    obtain ⟨δ₂, hδ₂, huc_K_δ⟩ := huc_K ε' hε'
    refine ⟨min δ₁ δ₂ / 2, half_pos (lt_min hδ₁ hδ₂), fun γ' hdist ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro t
    rw [dist_eq_norm]
    have hsub : P γ' t - P γ t = ∫ τ in t₀..t.1, (rhs γ' τ - rhs γ τ) := by
      simp only [P, ContinuousMap.coe_mk, add_sub_add_left_eq_sub]
      exact (intervalIntegral.integral_sub (hint_rhs γ' t) (hint_rhs γ t)).symm
    rw [hsub]
    have hdist_ext : ∀ s, dist (extCurve γ' s) (extCurve γ s) < min δ₁ δ₂ := fun s ↦ by
      have hd1 : dist (γ' (projIcc tmin tmax hle s)) (γ (projIcc tmin tmax hle s)) <
          min δ₁ δ₂ / 2 := (ContinuousMap.dist_apply_le_dist _).trans_lt hdist
      calc dist (extCurve γ' s) (extCurve γ s)
          ≤ (2 : ℝ≥0) * dist (γ' (projIcc tmin tmax hle s)) (γ (projIcc tmin tmax hle s)) :=
            hret_lip.dist_le_mul _ _
        _ < 2 * (min δ₁ δ₂ / 2) := by rw [NNReal.coe_ofNat]; linarith
        _ = min δ₁ δ₂ := by ring
    have hrhs_diff : ∀ τ ∈ Icc tmin tmax, ‖rhs γ' τ - rhs γ τ‖ ≤ ε' * (1 + Tlen) := fun τ hτ ↦ by
      have hf_diff : ‖f τ (extCurve γ' τ) - f τ (extCurve γ τ)‖ ≤ ε' := by
        have hdist_f : dist (τ, extCurve γ' τ) (τ, extCurve γ τ) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact (hdist_ext τ).trans_le (min_le_left _ _)
        rw [← dist_eq_norm]
        exact (huc_f_δ (τ, extCurve γ' τ) ⟨hτ, hext_mem γ' τ⟩
          (τ, extCurve γ τ) ⟨hτ, hext_mem γ τ⟩ hdist_f).le
      have hK_slice : ∀ (η : C(Icc tmin tmax, E)),
          IntervalIntegrable (fun s ↦ K τ s (extCurve η s)) volume t₀ τ := fun η ↦ by
        have hcont : ContinuousOn (fun s ↦ K τ s (extCurve η s)) (Icc tmin tmax) :=
          hK_cont.comp ((continuousOn_const.prodMk continuousOn_id).prodMk
            (hext_cont η).continuousOn) fun s hs ↦ ⟨⟨hτ, hs⟩, hext_mem η s⟩
        exact (hcont.mono (uIcc_subset_Icc ht₀ hτ)).intervalIntegrable
      have hK_int_diff :
          ‖(∫ s in t₀..τ, K τ s (extCurve γ' s)) - (∫ s in t₀..τ, K τ s (extCurve γ s))‖ ≤
            ε' * Tlen := by
        rw [← intervalIntegral.integral_sub (hK_slice γ') (hK_slice γ)]
        have hbd : ‖∫ s in t₀..τ, (K τ s (extCurve γ' s) - K τ s (extCurve γ s))‖ ≤
            ε' * |τ - t₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          have hsI : s ∈ Icc tmin tmax := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ hτ) hs
          have hdist_K : dist ((τ, s), extCurve γ' s) ((τ, s), extCurve γ s) < δ₂ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            exact (hdist_ext s).trans_le (min_le_right _ _)
          rw [← dist_eq_norm]
          exact (huc_K_δ ((τ, s), extCurve γ' s) ⟨⟨hτ, hsI⟩, hext_mem γ' s⟩
            ((τ, s), extCurve γ s) ⟨⟨hτ, hsI⟩, hext_mem γ s⟩ hdist_K).le
        have habs : |τ - t₀| ≤ Tlen :=
          abs_sub_le_iff.mpr ⟨by linarith [hτ.2, ht₀.1], by linarith [hτ.1, ht₀.2]⟩
        exact hbd.trans (mul_le_mul_of_nonneg_left habs hε'.le)
      have hsplit : rhs γ' τ - rhs γ τ =
          (f τ (extCurve γ' τ) - f τ (extCurve γ τ)) +
            ((∫ s in t₀..τ, K τ s (extCurve γ' s)) - (∫ s in t₀..τ, K τ s (extCurve γ s))) := by
        simp only [rhs]; abel
      calc ‖rhs γ' τ - rhs γ τ‖
          ≤ ‖f τ (extCurve γ' τ) - f τ (extCurve γ τ)‖ +
              ‖(∫ s in t₀..τ, K τ s (extCurve γ' s)) -
                (∫ s in t₀..τ, K τ s (extCurve γ s))‖ :=
            hsplit ▸ norm_add_le _ _
        _ ≤ ε' + ε' * Tlen := add_le_add hf_diff hK_int_diff
        _ = ε' * (1 + Tlen) := by ring
    have hbound_int : ‖∫ τ in t₀..t.1, (rhs γ' τ - rhs γ τ)‖ ≤ ε' * (1 + Tlen) * |t.1 - t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      exact hrhs_diff τ (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ t.2) hτ)
    have habs_le : |t.1 - t₀| ≤ Tlen :=
      abs_sub_le_iff.mpr ⟨by linarith [t.2.2, ht₀.1], by linarith [t.2.1, ht₀.2]⟩
    calc ‖∫ τ in t₀..t.1, (rhs γ' τ - rhs γ τ)‖
        ≤ ε' * (1 + Tlen) * |t.1 - t₀| := hbound_int
      _ ≤ ε' * (1 + Tlen) * Tlen := mul_le_mul_of_nonneg_left habs_le (by positivity)
      _ = ε' * (Tlen + Tlen ^ 2) := by ring
      _ < ε' * (Tlen + Tlen ^ 2 + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε'
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hP_compact : IsCompact (closure (P '' Cset)) := by
    have hequi : Equicontinuous (fun γ : Cset ↦ ⇑(P γ.1)) :=
      (LipschitzWith.uniformEquicontinuous (fun γ : Cset ↦ ⇑(P γ.1)) Lnn
        fun γ ↦ hlip_P γ.1).equicontinuous
    have hrange := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (f := fun γ : Cset ↦ P γ.1) hequi
      (fun t ↦ ⟨closedBall y₀ b, isCompact_closedBall y₀ b, fun γ ↦ hP_ball γ.1 t⟩)
    have himg : P '' Cset = range (fun γ : Cset ↦ P γ.1) := image_eq_range P Cset
    rwa [himg]
  obtain ⟨γ, hγC, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hC_closed hC_conv hC_ne hP_cont.continuousOn hP_maps hP_compact
  let y : ℝ → E := fun t ↦ γ (projIcc tmin tmax hle t)
  have hy_cont : Continuous y := γ.continuous.comp continuous_projIcc
  have hy_ball (t : ℝ) : y t ∈ closedBall y₀ b := hγC.2 _
  have hext_eq : extCurve γ = y :=
    funext fun t ↦ TauCeti.centeredRadialRetraction_of_mem_closedBall (hy_ball t)
  have hy_int : ∀ t ∈ Icc tmin tmax,
      y t = y₀ + ∫ τ in t₀..t, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)) := fun t ht ↦ by
    have ht' : P γ ⟨t, ht⟩ = γ ⟨t, ht⟩ := congrArg (· ⟨t, ht⟩) hfix.eq
    simpa only [P, ContinuousMap.coe_mk, rhs, hext_eq, y, projIcc_of_mem hle ht] using ht'.symm
  refine ⟨y, hy_cont, fun t _ ↦ hy_ball t, ?_⟩
  exact (isVolterraIntegroDiffSolOn_iff_integral ht₀ hf_cont hK_cont
    fun t _ ↦ hy_ball t).mpr ⟨hy_cont.continuousOn, hy_int⟩

/-- **Cauchy–Peano local existence theorem for nonlinear VIDEs** on a proper real normed space `E`:
if `f` is continuous and bounded by `M_f` on `Icc tmin tmax ×ˢ closedBall y₀ b`, `K` is continuous
and bounded by `M_K` on `(Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ closedBall y₀ b`, `t₀ ∈ Icc tmin tmax`,
and `(M_f + M_K * (tmax - tmin)) * max (tmax - t₀) (t₀ - tmin) ≤ b`, then there exists a
continuous curve `y : ℝ → E` staying in `closedBall y₀ b` on `Icc tmin tmax` that satisfies
`IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y`. -/
theorem exists_isVolterraIntegroDiffSolOn_Icc_of_continuousOn
    {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {tmin tmax t₀ b M_f M_K : ℝ} {y₀ : E}
    (ht₀ : t₀ ∈ Icc tmin tmax) (hb : 0 ≤ b) (hMf : 0 ≤ M_f) (hMK : 0 ≤ M_K)
    (hmul : (M_f + M_K * (tmax - tmin)) * max (tmax - t₀) (t₀ - tmin) ≤ b)
    (hf_cont : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ closedBall y₀ b))
    (hf_bound : ∀ t ∈ Icc tmin tmax, ∀ y ∈ closedBall y₀ b, ‖f t y‖ ≤ M_f)
    (hK_cont : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ closedBall y₀ b))
    (hK_bound : ∀ t ∈ Icc tmin tmax, ∀ s ∈ Icc tmin tmax, ∀ y ∈ closedBall y₀ b,
      ‖K t s y‖ ≤ M_K) :
    ∃ y : ℝ → E, Continuous y ∧ (∀ t ∈ Icc tmin tmax, y t ∈ closedBall y₀ b) ∧
      IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y := by
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  have hN : 0 ≤ M_K * (tmax - tmin) := mul_nonneg hMK (sub_nonneg.mpr hle)
  refine exists_isVolterraIntegroDiffSolOn_Icc_of_integral_bound ht₀ hb hMf hN hmul hf_cont
    hf_bound hK_cont (fun φ _ hφ_ball t ht ↦ ?_)
  have hbd : ‖∫ s in t₀..t, K t s (φ s)‖ ≤ M_K * |t - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hsI : s ∈ Icc tmin tmax := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ ht) hs
    exact hK_bound t ht s hsI (φ s) (hφ_ball s hsI)
  have habs : |t - t₀| ≤ tmax - tmin :=
    abs_sub_le_iff.mpr ⟨by linarith [ht.2, ht₀.1], by linarith [ht.1, ht₀.2]⟩
  exact hbd.trans (mul_le_mul_of_nonneg_left habs hMK)

/-- Symmetric two-sided interval `Icc (t₀ - a) (t₀ + a)` (`0 ≤ a`) specialization of
`PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_Icc_of_continuousOn`. -/
theorem exists_isVolterraIntegroDiffSolOn_Icc_symmetric_of_continuousOn
    {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ a b M_f M_K : ℝ} {y₀ : E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hMf : 0 ≤ M_f) (hMK : 0 ≤ M_K)
    (hmul : (M_f + M_K * (2 * a)) * a ≤ b)
    (hf_cont : ContinuousOn (uncurry f) (Icc (t₀ - a) (t₀ + a) ×ˢ closedBall y₀ b))
    (hf_bound : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ y ∈ closedBall y₀ b, ‖f t y‖ ≤ M_f)
    (hK_cont : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc (t₀ - a) (t₀ + a) ×ˢ Icc (t₀ - a) (t₀ + a)) ×ˢ closedBall y₀ b))
    (hK_bound : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ s ∈ Icc (t₀ - a) (t₀ + a), ∀ y ∈ closedBall y₀ b,
      ‖K t s y‖ ≤ M_K) :
    ∃ y : ℝ → E, Continuous y ∧ (∀ t ∈ Icc (t₀ - a) (t₀ + a), y t ∈ closedBall y₀ b) ∧
      IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc (t₀ - a) (t₀ + a)) y := by
  have ht₀ : t₀ ∈ Icc (t₀ - a) (t₀ + a) := ⟨by linarith, by linarith⟩
  have hmul' : (M_f + M_K * (t₀ + a - (t₀ - a))) * max (t₀ + a - t₀) (t₀ - (t₀ - a)) ≤ b := by
    have h1 : t₀ + a - (t₀ - a) = 2 * a := by ring
    have h2 : max (t₀ + a - t₀) (t₀ - (t₀ - a)) = a := by
      rw [show t₀ + a - t₀ = a by ring, show t₀ - (t₀ - a) = a by ring, max_self]
    rwa [h1, h2]
  exact exists_isVolterraIntegroDiffSolOn_Icc_of_continuousOn ht₀ hb hMf hMK hmul' hf_cont
    hf_bound hK_cont hK_bound

/-- Local neighborhood Cauchy–Peano existence for nonlinear VIDEs: if `f` and `K` are jointly
continuous on neighborhoods of `(t₀, y₀)` and `((t₀, t₀), y₀)`, then there exists `ε > 0` and a
continuous curve `y : ℝ → E` solving
`IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc (t₀ - ε) (t₀ + ε)) y` (with two-sided ordinary
derivative on `Ioo (t₀ - ε) (t₀ + ε)`). -/
theorem exists_isVolterraIntegroDiffSolOn_nhds_of_continuousOn
    {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ : ℝ} {y₀ : E}
    {s₁ : Set (ℝ × E)} {s₂ : Set ((ℝ × ℝ) × E)}
    (hs₁ : s₁ ∈ 𝓝 (t₀, y₀)) (hs₂ : s₂ ∈ 𝓝 ((t₀, t₀), y₀))
    (hf : ContinuousOn (uncurry f) s₁)
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2) s₂) :
    ∃ ε > (0 : ℝ), ∃ y : ℝ → E, Continuous y ∧
      IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc (t₀ - ε) (t₀ + ε)) y := by
  have hbdd₁ : {p : ℝ × E | ‖uncurry f p‖ ≤ ‖f t₀ y₀‖ + 1} ∈ 𝓝 (t₀, y₀) :=
    (hf.continuousAt hs₁).norm.eventually (ge_mem_nhds (by dsimp [uncurry]; linarith))
  have hbdd₂ : {p : (ℝ × ℝ) × E | ‖K p.1.1 p.1.2 p.2‖ ≤ ‖K t₀ t₀ y₀‖ + 1} ∈ 𝓝 ((t₀, t₀), y₀) :=
    (hK.continuousAt hs₂).norm.eventually (ge_mem_nhds (by dsimp; linarith))
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp (inter_mem hs₁ hbdd₁)
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (inter_mem hs₂ hbdd₂)
  let r : ℝ := min δ₁ δ₂ / 2
  have hr : 0 < r := half_pos (lt_min hδ₁ hδ₂)
  let Mf : ℝ := ‖f t₀ y₀‖ + 1
  let MK : ℝ := ‖K t₀ t₀ y₀‖ + 1
  have hMf : 0 < Mf := by positivity
  have hMK : 0 < MK := by positivity
  let ε : ℝ := min r (r / (Mf + MK * (2 * r)))
  have hε : 0 < ε := lt_min hr (div_pos hr (by positivity))
  have hε_le_r : ε ≤ r := min_le_left _ _
  have hbox₁ : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ y ∈ closedBall y₀ r,
      (t, y) ∈ ball (t₀, y₀) δ₁ := fun t ht y hy ↦ by
    rw [mem_ball, Prod.dist_eq]
    have htd : dist t t₀ ≤ r := by
      rw [Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hyd : dist y y₀ ≤ r := mem_closedBall.mp hy
    exact (max_le htd hyd).trans_lt
      ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left δ₁ δ₂))
  have hbox₂ : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ y ∈ closedBall y₀ r,
      ((t, s), y) ∈ ball ((t₀, t₀), y₀) δ₂ := fun t ht s hs y hy ↦ by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    have htd : dist t t₀ ≤ r := by
      rw [Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsd : dist s t₀ ≤ r := by
      rw [Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hyd : dist y y₀ ≤ r := mem_closedBall.mp hy
    exact (max_le (max_le htd hsd) hyd).trans_lt
      ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right δ₁ δ₂))
  have hmul : (Mf + MK * (2 * ε)) * ε ≤ r := by
    calc (Mf + MK * (2 * ε)) * ε
        ≤ (Mf + MK * (2 * r)) * ε := by gcongr
      _ ≤ (Mf + MK * (2 * r)) * (r / (Mf + MK * (2 * r))) := by
          gcongr; exact min_le_right _ _
      _ = r := mul_div_cancel₀ r (by positivity)
  obtain ⟨y, hy_cont, -, hy_sol⟩ :=
    exists_isVolterraIntegroDiffSolOn_Icc_symmetric_of_continuousOn hε.le hr.le hMf.le hMK.le hmul
      (hf.mono fun p hp ↦ (hsub₁ (hbox₁ p.1 hp.1 p.2 hp.2)).1)
      (fun t ht y hy ↦ (hsub₁ (hbox₁ t ht y hy)).2)
      (hK.mono fun q hq ↦ (hsub₂ (hbox₂ q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2)).1)
      (fun t ht s hs y hy ↦ (hsub₂ (hbox₂ t ht s hs y hy)).2)
  exact ⟨ε, hε, y, hy_cont, hy_sol⟩

end PeanoProper

/-! ## Peano Non-Uniqueness and Finite-Time Blowup Sharpness Witnesses -/

section Witnesses

/-- Concrete Peano non-uniqueness example: the VIDE `y'(t) = 3 |y(t)|^{2/3}` with `K = 0` and
`y(0) = 0` satisfies every hypothesis of
`PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_Icc_of_continuousOn` on `[0, 1 / 3]` with
`b = 1`, `M_f = 3`, `M_K = 0` (including `(M_f + M_K * (1 / 3 - 0)) * max (1 / 3 - 0) (0 - 0) ≤ 1`),
yet admits two distinct solutions `y₁(t) = 0` and `y₂(t) = t ^ 3`. -/
example :
    ((3 : ℝ) + 0 * (1 / 3 - 0)) * max (1 / 3 - 0) (0 - 0) ≤ (1 : ℝ) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 3), ∀ y ∈ closedBall (0 : ℝ) 1,
        ‖(3 : ℝ) * |y| ^ (2 / 3 : ℝ)‖ ≤ 3) ∧
      ContinuousOn (uncurry fun (_ : ℝ) (y : ℝ) ↦ (3 : ℝ) * |y| ^ (2 / 3 : ℝ))
        (Icc 0 (1 / 3) ×ˢ closedBall 0 1) ∧
      ∃ y₁ y₂ : ℝ → ℝ,
        IsVolterraIntegroDiffSolOn (fun _ y ↦ 3 * |y| ^ (2 / 3 : ℝ)) (fun _ _ _ ↦ 0)
          0 0 (Icc 0 (1 / 3)) y₁ ∧
        IsVolterraIntegroDiffSolOn (fun _ y ↦ 3 * |y| ^ (2 / 3 : ℝ)) (fun _ _ _ ↦ 0)
          0 0 (Icc 0 (1 / 3)) y₂ ∧
        ¬ EqOn y₁ y₂ (Icc 0 (1 / 3)) := by
  refine ⟨by norm_num, fun _ _ y hy ↦ ?_, (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (3 : ℝ) * |p.2| ^ (2 / 3 : ℝ)).continuousOn, fun _ ↦ 0, fun t ↦ t ^ 3, ?_, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hrpow : |y| ^ (2 / 3 : ℝ) ≤ 1 := by
      calc |y| ^ (2 / 3 : ℝ) ≤ (1 : ℝ) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) hy (by norm_num)
        _ = 1 := Real.one_rpow _
    linarith
  · rw [isVolterraIntegroDiffSolOn_iff]
    refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_⟩
    simp [hasDerivWithinAt_const]
  · rw [isVolterraIntegroDiffSolOn_iff]
    refine ⟨(continuous_pow 3).continuousOn, by norm_num, fun t _ ↦ ?_⟩
    have hpow : 3 * |t ^ 3| ^ (2 / 3 : ℝ) + ∫ _ in (0 : ℝ)..t, (0 : ℝ) = 3 * t ^ 2 := by
      rw [intervalIntegral.integral_zero, add_zero, abs_pow, ← Real.rpow_natCast |t| 3,
        ← Real.rpow_mul (abs_nonneg t)]
      norm_num [sq_abs]
    rw [hpow]
    simpa using ((hasDerivAt_pow 3 t).hasDerivWithinAt (s := Icc 0 (3⁻¹ : ℝ)))
  · intro heq
    have h1 := heq ⟨by norm_num, le_rfl⟩
    norm_num at h1

/-- **Local existence side of the Riccati blowup witness**: `y(t) = (1 - t)⁻¹` is a solution of
`y'(t) = y(t)^2`, `y(0) = 1` on `[0, 1 / 2]`. -/
theorem isVolterraIntegroDiffSolOn_sq_Icc_half :
    IsVolterraIntegroDiffSolOn (fun (_ : ℝ) (y : ℝ) ↦ y ^ 2) (fun _ _ _ ↦ 0)
      0 1 (Icc 0 (1 / 2)) (fun t ↦ (1 - t)⁻¹) := by
  have hne : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 1 - t ≠ 0 := fun t ht ↦ by linarith [ht.2]
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Icc 0 (1 / 2)) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀ hne
  rw [isVolterraIntegroDiffSolOn_iff]
  refine ⟨hcont, by norm_num, fun t ht ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hinv := hd1.inv (hne t ht)
    have heq : -(-1 : ℝ) / (1 - t) ^ 2 = (1 - t)⁻¹ ^ 2 := by
      rw [neg_neg, inv_pow, one_div]
    rwa [heq] at hinv
  simpa only [intervalIntegral.integral_zero, add_zero] using hd.hasDerivWithinAt

/-- **Finite-time blowup sharpness witness**: the Riccati VIDE `y'(t) = y(t)^2`, `y(0) = 1`
(with `K = 0`) admits **no** solution on `[0, 2]`, demonstrating that the local interval-size
condition `(M_f + M_K * (tmax - tmin)) * max (tmax - t₀) (t₀ - tmin) ≤ b` in
`PaperLib.MeasureTheory.exists_isVolterraIntegroDiffSolOn_Icc_of_continuousOn`
cannot be dropped for superlinear nonlinearities. -/
theorem not_exists_isVolterraIntegroDiffSolOn_sq_Icc_two :
    ¬ ∃ y : ℝ → ℝ, IsVolterraIntegroDiffSolOn (fun (_ : ℝ) (y : ℝ) ↦ y ^ 2)
      (fun _ _ _ ↦ 0) 0 1 (Icc 0 2) y := by
  rintro ⟨y, hy⟩
  have hmono : MonotoneOn y (Icc (0 : ℝ) 2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ y t ^ 2)
      (convex_Icc 0 2) hy.continuousOn (fun t ht ↦ ?_) (fun t _ ↦ ?_)
    · have htI : t ∈ Icc (0 : ℝ) 2 := interior_subset ht
      have hd := (hy.hasDerivWithinAt htI).mono interior_subset
      simpa only [intervalIntegral.integral_zero, add_zero] using hd
    · exact sq_nonneg _
  have hy_ge_one : ∀ t ∈ Icc (0 : ℝ) 2, 1 ≤ y t := fun t ht ↦ by
    have h0 : (0 : ℝ) ∈ Icc 0 2 := ⟨le_rfl, by norm_num⟩
    calc (1 : ℝ) = y 0 := hy.apply_initial.symm
      _ ≤ y t := hmono h0 ht ht.1
  have hy_ne : ∀ t ∈ Icc (0 : ℝ) 2, y t ≠ 0 := fun t ht ↦ by linarith [hy_ge_one t ht]
  let g : ℝ → ℝ := fun t ↦ (y t)⁻¹ + t
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt g 0 (Icc 0 2) t := fun t ht ↦ by
    have hd_y : HasDerivWithinAt y (y t ^ 2) (Icc 0 2) t := by
      simpa only [intervalIntegral.integral_zero, add_zero] using hy.hasDerivWithinAt ht
    have hd_inv : HasDerivWithinAt (fun s ↦ (y s)⁻¹) (-1) (Icc 0 2) t := by
      have h1 := hd_y.inv (hy_ne t ht)
      have heq : -(y t ^ 2) / y t ^ 2 = -1 := by
        rw [neg_div, div_self (pow_ne_zero 2 (hy_ne t ht))]
      rwa [heq] at h1
    have hd_id : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Icc 0 2) t :=
      (hasDerivAt_id t).hasDerivWithinAt
    simpa only [neg_add_cancel] using hd_inv.fun_add hd_id
  have hg_const := (convex_Icc (0 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hg_deriv (fun _ _ ↦ by simp) ⟨le_rfl, by norm_num⟩ ⟨zero_le_one, by norm_num⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, g] at hg_const
  rw [hy.apply_initial, inv_one, add_zero] at hg_const
  have hy1_inv : (y 1)⁻¹ = 0 := by linarith
  have hy1_pos : 0 < (y 1)⁻¹ := inv_pos.mpr (by linarith [hy_ge_one 1 ⟨zero_le_one, by norm_num⟩])
  linarith [hy1_inv, hy1_pos]

end Witnesses

end PaperLib.MeasureTheory
