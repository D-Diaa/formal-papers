module

public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Integration by Parts, Convex-Flux Identities, and `L¹`-BV Decay in 1D

This module develops integration-by-parts identities on the one-dimensional whole-line Sobolev
spaces `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k`, the convex-flux (Bregman divergence) identity for
scalar conservation laws with smooth background profiles, and an `L¹`-BV Barbalat decay lemma on
`[0, ∞)`:

1. **Integration by parts on `W^{k,2}(ℝ)`**:
   - `TauCeti.integral_wkpEval1D_mul_wkpIterDeriv1D_eq_neg`: for `u, v ∈ W^{1,2}(ℝ)`,
     `∫ u(x) v'(x) dx = - ∫ u'(x) v(x) dx`.
   - `TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg`: `L²`-representative form
     `∫ u v' = - ∫ u' v`.
   - `TauCeti.integral_wkpIterDeriv1D_mul_succ_eq_neg`: general higher-order step
     `∫ (∂_x^j u)(∂_x^{m+1} v) = - ∫ (∂_x^{j+1} u)(∂_x^m v)`.
   - Explicit higher-order and dispersive-cancellation corollaries:
     `TauCeti.integral_wkpIterDeriv1D_one_mul_two_eq_neg`,
     `TauCeti.integral_wkpIterDeriv1D_one_mul_three_eq_neg`,
     `TauCeti.integral_wkpIterDeriv1D_two_mul_two_eq_zero_mul_four`,
     `TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_self_eq_zero`,
     `TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_three_eq_zero`,
     `TauCeti.integral_wkpIterDeriv1D_two_mul_three_eq_zero`,
     `TauCeti.integral_wkpIterDeriv1D_four_mul_three_eq_zero`.

2. **Relative flux potential (Bregman divergence) and convex-flux identity**:
   - `TauCeti.relativeFluxPotential`: `Φ(f, u, v) = ∫ η in 0..v, (f'(η + u) - f'(u))`.
   - `TauCeti.relativeFluxPotential_eq_sub`, `TauCeti.relativeFluxPotential_nonneg`,
     `TauCeti.quadratic_le_relativeFluxPotential`.
   - `TauCeti.integral_convex_flux_identity`: for `f ∈ C²`, `φ ∈ W^{1,2}(ℝ)`, and bounded `C¹`
     background `U` with bounded `U'`,
     `∫ φ (f'(φ + U) φ' + (f'(φ + U) - f'(U)) U') = ∫ Φ(f, U, φ) U'`.

3. **`L¹`-BV Barbalat decay lemma**:
   - `TauCeti.tendsto_zero_of_integrableOn_of_abs_sub_le_integral`: if `E : ℝ → ℝ` is nonnegative
     and integrable on `[0, ∞)`, and `|E t - E s| ≤ ∫ τ in s..t, g τ` for an integrable `g` on
     `[0, ∞)`, then `E t → 0` as `t → ∞`.

## Main declarations

* `TauCeti.integral_wkpEval1D_mul_wkpIterDeriv1D_eq_neg`,
  `TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg`,
  `TauCeti.integral_wkpIterDeriv1D_mul_succ_eq_neg`
* `TauCeti.integral_wkpIterDeriv1D_one_mul_two_eq_neg`,
  `TauCeti.integral_wkpIterDeriv1D_one_mul_three_eq_neg`,
  `TauCeti.integral_wkpIterDeriv1D_two_mul_two_eq_zero_mul_four`,
  `TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_self_eq_zero`,
  `TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_three_eq_zero`,
  `TauCeti.integral_wkpIterDeriv1D_two_mul_three_eq_zero`,
  `TauCeti.integral_wkpIterDeriv1D_four_mul_three_eq_zero`
* `TauCeti.relativeFluxPotential`, `TauCeti.relativeFluxPotential_eq_sub`,
  `TauCeti.relativeFluxPotential_nonneg`, `TauCeti.quadratic_le_relativeFluxPotential`,
  `TauCeti.integral_convex_flux_identity`
* `TauCeti.tendsto_zero_of_integrableOn_of_abs_sub_le_integral`
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Topology ZeroAtInfty

private lemma abs_c0_le_norm (g : C₀(ℝ, ℝ)) (x : ℝ) : |g x| ≤ ‖g‖ := by
  simpa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    g.toBCF.norm_coe_le_norm x

private lemma exists_nonneg_bound_on_Icc {g : ℝ → ℝ} (hg : Continuous g) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (-R) R, |g s| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hg.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun s hs ↦
    ((Real.norm_eq_abs (g s)) ▸ hK s hs).trans (le_max_left _ _)⟩

private lemma abs_sub_le_of_bound_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {R K : ℝ}
    (hK : ∀ s ∈ Set.Icc (-R) R, |deriv g s| ≤ K) {a b : ℝ}
    (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) :
    |g b - g a| ≤ K * |b - a| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (-R) R)
    (f := g) (C := K) (fun s _ ↦ hg.differentiable one_ne_zero s)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hK s hs) (convex_Icc (-R) R) ha hb

/-- Any `C¹` function `g : ℝ → ℝ` is absolutely continuous on every compact interval `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_contDiff_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (a b : ℝ) : AbsolutelyContinuousOnInterval g a b := by
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (s := Set.uIcc a b) (hg.continuous_deriv le_rfl).continuousOn
  have hlip : LipschitzOnWith (Real.toNNReal (max K 0)) g (Set.uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun s _ ↦ hg.differentiable one_ne_zero s)
      (fun s hs ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right _ _), coe_nnNorm]
        exact (hK s hs).trans (le_max_left _ _)) (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

/-- The continuous `C₀(ℝ, ℝ)` representative of `u ∈ W^{1,2}(ℝ)` is absolutely continuous on every
compact interval `[a, b]` (`a ≤ b`) with classical derivative equal a.e. to `∂_x u`. -/
theorem wkpEval1D_ac_and_ae_deriv (u : Wkp (volume : Measure ℝ) ⊤ 2 1) {a b : ℝ}
    (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (wkpEval1D 1 le_rfl u) a b ∧
      ∀ᵐ t, t ∈ Set.uIoc a b →
        HasDerivAt (wkpEval1D 1 le_rfl u) (wkpIterDeriv1D 1 1 le_rfl u t) t := by
  have hline : HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo (a - 1) (b + 1), isOpen_Ioo⟩
      (wkpValue1D 1 u) (wkpIterDeriv1D 1 1 le_rfl u) 1 := by
    rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
    exact (hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 0 u).mono
      (Ω' := ⟨Set.Ioo (a - 1) (b + 1), isOpen_Ioo⟩) le_top
  have hgi : IntegrableOn (wkpIterDeriv1D 1 1 le_rfl u : ℝ → ℝ) (Set.Ioo (a - 1) (b + 1)) volume :=
    (((Lp.memLp _).locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hsub : Set.uIcc a b ⊆ Set.uIcc (a - 1) (b + 1) := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsub_oc : Set.uIoc a b ⊆ Set.uIoc (a - 1) (b + 1) := by
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le (by linarith)]
    exact Set.Ioc_subset_Ioc (by linarith) (by linarith)
  exact ⟨(hline.absolutelyContinuousOnInterval hgi (wkpEval1D 1 le_rfl u).continuous.continuousOn
      (ae_restrict_of_ae (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u)) (by linarith)).mono hsub,
    (hline.ae_hasDerivAt (wkpEval1D 1 le_rfl u).continuous.continuousOn
      (ae_restrict_of_ae (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u)) (by linarith)).mono
      fun t ht hm ↦ ht (hsub_oc hm)⟩

/-- Integration by parts characterization of 1D weak derivatives: if `G, G' ∈ L²(ℝ)` and `G` is
absolutely continuous on every symmetric interval `[-T, T]` with a.e. classical derivative `G'`,
then `G'` is the weak line derivative of `G` on `ℝ` in direction `1`. -/
theorem hasWeakLineDerivOn_of_ac_ae_deriv {G G' : ℝ → ℝ}
    (hG : MemLp G 2 volume) (hG' : MemLp G' 2 volume)
    (hac : ∀ T : ℝ, 0 < T →
      AbsolutelyContinuousOnInterval G (-T) T ∧
        ∀ᵐ x, x ∈ Set.uIoc (-T) T → HasDerivAt G (G' x) x) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ G G' 1 := by
  rw [hasWeakLineDerivOn_iff (hG.locallyIntegrable (by norm_num) |>.locallyIntegrableOn _)
    (hG'.locallyIntegrable (by norm_num) |>.locallyIntegrableOn _)]
  intro ψ hψ hψc _
  obtain ⟨T, hT_pos, hT_sub⟩ : ∃ T : ℝ, 0 < T ∧ tsupport ψ ⊆ Set.Ioo (-T) T := by
    obtain ⟨r, hr⟩ := hψc.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max r 0 + 1, by positivity, fun x hx ↦ ?_⟩
    have hxr := hr hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxr
    exact ⟨by linarith [abs_le.mp hxr, le_max_left r 0],
      by linarith [abs_le.mp hxr, le_max_left r 0]⟩
  have hGac := hac T hT_pos
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψ_ac := absolutelyContinuousOnInterval_of_contDiff_one hψ1 (-T) T
  have hψ_d : ∀ᵐ x, x ∈ Set.uIoc (-T) T → HasDerivAt ψ (deriv ψ x) x :=
    .of_forall fun x _ ↦ (hψ1.differentiable one_ne_zero x).hasDerivAt
  have hibp := hψ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hGac.1 hψ_d hGac.2
  have he1 : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hT_sub h).2]
  have he2 : ψ (-T) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hT_sub h).1]
  rw [he1, he2] at hibp
  have hL : ∫ x : ℝ, lineDeriv ℝ ψ x 1 • G x = ∫ x in (-T)..T, deriv ψ x * G x := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -T) (b := T) (by
      intro x hx
      exact Set.Ioo_subset_Ioc_self (by_contra fun h ↦ hx (by
        have h0 : deriv ψ x = 0 := Function.notMem_support.mp fun h' ↦
          h (hT_sub (support_deriv_subset h'))
        simp [h0])))]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp
  have hR : ∫ x : ℝ, ψ x • G' x = ∫ x in (-T)..T, ψ x * G' x := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -T) (b := T) (by
      intro x hx
      exact Set.Ioo_subset_Ioc_self (by_contra fun h ↦ hx (by
        have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ h (hT_sub h')
        simp [h0])))]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp
  rw [hL, hR]; linarith

/-! ### 1. Integration by Parts on `W^{k,2}(ℝ)` -/

/-- **Integration by parts on `W^{1,2}(ℝ)`**: for `u, v ∈ W^{1,2}(ℝ)`,
`∫ u(x) v'(x) dx = - ∫ u'(x) v(x) dx`. -/
theorem integral_wkpEval1D_mul_wkpIterDeriv1D_eq_neg
    (u v : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ∫ x : ℝ, (wkpEval1D 1 le_rfl u x) * (wkpIterDeriv1D 1 1 le_rfl v x) =
      - ∫ x : ℝ, (wkpIterDeriv1D 1 1 le_rfl u x) * (wkpEval1D 1 le_rfl v x) := by
  have hint1 : Integrable (fun x ↦ (wkpEval1D 1 le_rfl u x) *
      (wkpIterDeriv1D 1 1 le_rfl v x)) volume :=
    ((Lp.memLp (wkpValue1D 1 u)).ae_eq (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u)).integrable_mul
      (Lp.memLp (wkpIterDeriv1D 1 1 le_rfl v))
  have hint2 : Integrable (fun x ↦ (wkpIterDeriv1D 1 1 le_rfl u x) *
      (wkpEval1D 1 le_rfl v x)) volume :=
    (Lp.memLp (wkpIterDeriv1D 1 1 le_rfl u)).integrable_mul
      ((Lp.memLp (wkpValue1D 1 v)).ae_eq (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl v))
  have h0 (w : Wkp (volume : Measure ℝ) ⊤ 2 1) :
      Tendsto (fun R : ℝ ↦ wkpEval1D 1 le_rfl w R) atTop (𝓝 0) ∧
        Tendsto (fun R : ℝ ↦ wkpEval1D 1 le_rfl w (-R)) atTop (𝓝 0) :=
    ⟨(wkpEval1D 1 le_rfl w).zero_at_infty'.comp
        (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right),
      (wkpEval1D 1 le_rfl w).zero_at_infty'.comp
        (by rw [cocompact_eq_atBot_atTop]; exact tendsto_neg_atTop_atBot.mono_right le_sup_left)⟩
  have hL :=
    MeasureTheory.intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id
  have hI2 :=
    MeasureTheory.intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hR : Tendsto (fun R : ℝ ↦
      wkpEval1D 1 le_rfl u R * wkpEval1D 1 le_rfl v R -
        wkpEval1D 1 le_rfl u (-R) * wkpEval1D 1 le_rfl v (-R) -
        ∫ x in (-R)..R, (wkpIterDeriv1D 1 1 le_rfl u x) * (wkpEval1D 1 le_rfl v x)) atTop
      (𝓝 (- ∫ x : ℝ, (wkpIterDeriv1D 1 1 le_rfl u x) * (wkpEval1D 1 le_rfl v x))) := by
    simpa using (((h0 u).1.mul (h0 v).1).sub ((h0 u).2.mul (h0 v).2)).sub hI2
  refine tendsto_nhds_unique (hL.congr' ?_) hR
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  have hu := wkpEval1D_ac_and_ae_deriv u (by linarith : -R ≤ R)
  have hv := wkpEval1D_ac_and_ae_deriv v (by linarith : -R ≤ R)
  exact hu.1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv.1 hu.2 hv.2

/-- `L²`-representative form of integration by parts on `W^{1,2}(ℝ)`:
`∫ u(x) v'(x) dx = - ∫ u'(x) v(x) dx`. -/
theorem integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg
    (u v : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ∫ x : ℝ, (wkpValue1D 1 u x) * (wkpIterDeriv1D 1 1 le_rfl v x) =
      - ∫ x : ℝ, (wkpIterDeriv1D 1 1 le_rfl u x) * (wkpValue1D 1 v x) := by
  have hL : ∫ x : ℝ, (wkpValue1D 1 u x) * (wkpIterDeriv1D 1 1 le_rfl v x) =
      ∫ x : ℝ, (wkpEval1D 1 le_rfl u x) * (wkpIterDeriv1D 1 1 le_rfl v x) :=
    integral_congr_ae
      ((wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u).mono fun x hx ↦ by dsimp only; rw [hx])
  have hR : ∫ x : ℝ, (wkpIterDeriv1D 1 1 le_rfl u x) * (wkpValue1D 1 v x) =
      ∫ x : ℝ, (wkpIterDeriv1D 1 1 le_rfl u x) * (wkpEval1D 1 le_rfl v x) :=
    integral_congr_ae
      ((wkpValue1D_ae_eq_wkpEval1D 1 le_rfl v).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hL, hR, integral_wkpEval1D_mul_wkpIterDeriv1D_eq_neg]

/-- Auxiliary `W^{k,2}(ℝ)`-to-`W^{1,2}(ℝ)` extraction of the `j`-th spatial derivative
for `j + 1 ≤ k`. -/
private def wkpIterDeriv1DToWkp1 :
    (j k : ℕ) → j + 1 ≤ k → Wkp (volume : Measure ℝ) ⊤ 2 k → Wkp (volume : Measure ℝ) ⊤ 2 1
  | 0, 1, _, u => u
  | 0, k + 2, _, u => wkpIterDeriv1DToWkp1 0 (k + 1) (by omega) (Wkp.lowerOrder (k + 1) u)
  | j + 1, k + 1, hjk, u => wkpIterDeriv1DToWkp1 j k (by omega) (wkpDeriv1D k u)

private lemma wkpValue1D_wkpIterDeriv1DToWkp1 :
    ∀ (j k : ℕ) (hjk : j + 1 ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 k),
      wkpValue1D 1 (wkpIterDeriv1DToWkp1 j k hjk u) = wkpIterDeriv1D j k (by omega) u
  | 0, 1, _, u => by simp [wkpIterDeriv1DToWkp1]
  | 0, k + 2, _, u => by
      simp only [wkpIterDeriv1DToWkp1]
      rw [wkpValue1D_wkpIterDeriv1DToWkp1 0 (k + 1) (by omega), wkpIterDeriv1D_zero,
        wkpIterDeriv1D_zero, wkpValue1D_lowerOrder]
  | j + 1, k + 1, hjk, u => by
      simp only [wkpIterDeriv1DToWkp1]
      rw [wkpValue1D_wkpIterDeriv1DToWkp1 j k (by omega), wkpIterDeriv1D_succ_apply]

private lemma wkpIterDeriv1D_one_wkpIterDeriv1DToWkp1 :
    ∀ (j k : ℕ) (hjk : j + 1 ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 k),
      wkpIterDeriv1D 1 1 le_rfl (wkpIterDeriv1DToWkp1 j k hjk u) = wkpIterDeriv1D (j + 1) k hjk u
  | 0, 1, _, u => by simp [wkpIterDeriv1DToWkp1]
  | 0, k + 2, _, u => by
      simp only [wkpIterDeriv1DToWkp1]
      rw [wkpIterDeriv1D_one_wkpIterDeriv1DToWkp1 0 (k + 1) (by omega),
        wkpIterDeriv1D_lowerOrder 1 (k + 1) (by omega) u]
  | j + 1, k + 1, hjk, u => by
      simp only [wkpIterDeriv1DToWkp1]
      rw [wkpIterDeriv1D_one_wkpIterDeriv1DToWkp1 j k (by omega), wkpIterDeriv1D_succ_apply]

/-- **General higher-order integration by parts step on `W^{k,2}(ℝ)`**: for `u ∈ W^{k₁,2}(ℝ)` with
`j + 1 ≤ k₁` and `v ∈ W^{k₂,2}(ℝ)` with `m + 1 ≤ k₂`,
`∫ (∂_x^j u)(∂_x^{m+1} v) = - ∫ (∂_x^{j+1} u)(∂_x^m v)`. -/
theorem integral_wkpIterDeriv1D_mul_succ_eq_neg {j k₁ m k₂ : ℕ} (hjk : j + 1 ≤ k₁)
    (hmk : m + 1 ≤ k₂) (u : Wkp (volume : Measure ℝ) ⊤ 2 k₁)
    (v : Wkp (volume : Measure ℝ) ⊤ 2 k₂) :
    ∫ x : ℝ, (wkpIterDeriv1D j k₁ (by omega) u x) * (wkpIterDeriv1D (m + 1) k₂ hmk v x) =
      - ∫ x : ℝ, (wkpIterDeriv1D (j + 1) k₁ hjk u x) * (wkpIterDeriv1D m k₂ (by omega) v x) := by
  have h := integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg
    (wkpIterDeriv1DToWkp1 j k₁ hjk u) (wkpIterDeriv1DToWkp1 m k₂ hmk v)
  rwa [wkpValue1D_wkpIterDeriv1DToWkp1, wkpValue1D_wkpIterDeriv1DToWkp1,
    wkpIterDeriv1D_one_wkpIterDeriv1DToWkp1, wkpIterDeriv1D_one_wkpIterDeriv1DToWkp1] at h

/-- Higher-order integration by parts: `∫ u' v'' = - ∫ u'' v'` for `u, v ∈ W^{2,2}(ℝ)`. -/
theorem integral_wkpIterDeriv1D_one_mul_two_eq_neg (u v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ∫ x : ℝ, (wkpIterDeriv1D 1 2 (by omega) u x) * (wkpIterDeriv1D 2 2 le_rfl v x) =
      - ∫ x : ℝ, (wkpIterDeriv1D 2 2 le_rfl u x) * (wkpIterDeriv1D 1 2 (by omega) v x) :=
  integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 1) (k₁ := 2) (m := 1) (k₂ := 2) le_rfl le_rfl u v

/-- Higher-order integration by parts: `∫ u' v''' = - ∫ u'' v''` for `u ∈ W^{2,2}(ℝ)`,
`v ∈ W^{3,2}(ℝ)`. -/
theorem integral_wkpIterDeriv1D_one_mul_three_eq_neg (u : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ∫ x : ℝ, (wkpIterDeriv1D 1 2 (by omega) u x) * (wkpIterDeriv1D 3 3 le_rfl v x) =
      - ∫ x : ℝ, (wkpIterDeriv1D 2 2 le_rfl u x) * (wkpIterDeriv1D 2 3 (by omega) v x) :=
  integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 1) (k₁ := 2) (m := 2) (k₂ := 3) le_rfl le_rfl u v

/-- Higher-order integration by parts: `∫ u'' v'' = ∫ u v''''` for `u ∈ W^{2,2}(ℝ)`,
`v ∈ W^{4,2}(ℝ)`. -/
theorem integral_wkpIterDeriv1D_two_mul_two_eq_zero_mul_four (u : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ∫ x : ℝ, (wkpIterDeriv1D 2 2 le_rfl u x) * (wkpIterDeriv1D 2 4 (by omega) v x) =
      ∫ x : ℝ, (wkpValue1D 2 u x) * (wkpIterDeriv1D 4 4 le_rfl v x) := by
  have h1 := integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 0) (k₁ := 2) (m := 3) (k₂ := 4)
    (by omega) le_rfl u v
  have h2 := integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 1) (k₁ := 2) (m := 2) (k₂ := 4)
    le_rfl (by omega) u v
  rw [wkpIterDeriv1D_zero] at h1
  linarith

/-- Self-skew-symmetry on `W^{1,2}(ℝ)`: `∫ u u' = 0`. -/
theorem integral_wkpValue1D_mul_wkpIterDeriv1D_self_eq_zero
    (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ∫ x : ℝ, (wkpValue1D 1 u x) * (wkpIterDeriv1D 1 1 le_rfl u x) = 0 := by
  have h := integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg u u
  have hcomm : ∫ x : ℝ, (wkpIterDeriv1D 1 1 le_rfl u x) * (wkpValue1D 1 u x) =
      ∫ x : ℝ, (wkpValue1D 1 u x) * (wkpIterDeriv1D 1 1 le_rfl u x) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  linarith

/-- Self-skew-symmetry for adjacent derivatives: `∫ (∂_x^j u)(∂_x^{j+1} u) = 0` for `j + 1 ≤ k`. -/
theorem integral_wkpIterDeriv1D_mul_succ_self_eq_zero {j k : ℕ} (hjk : j + 1 ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ∫ x : ℝ, (wkpIterDeriv1D j k (by omega) u x) * (wkpIterDeriv1D (j + 1) k hjk u x) = 0 := by
  have h := integral_wkpIterDeriv1D_mul_succ_eq_neg hjk hjk u u
  have hcomm : ∫ x : ℝ, (wkpIterDeriv1D (j + 1) k hjk u x) * (wkpIterDeriv1D j k (by omega) u x) =
      ∫ x : ℝ, (wkpIterDeriv1D j k (by omega) u x) * (wkpIterDeriv1D (j + 1) k hjk u x) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  linarith

/-- **Dispersive third-order cancellation on `W^{3,2}(ℝ)`**: `∫ u (∂_x³ u) = 0`. -/
theorem integral_wkpValue1D_mul_wkpIterDeriv1D_three_eq_zero
    (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ∫ x : ℝ, (wkpValue1D 3 u x) * (wkpIterDeriv1D 3 3 le_rfl u x) = 0 := by
  have h1 := integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 0) (k₁ := 3) (m := 2) (k₂ := 3)
    (by omega) le_rfl u u
  have h2 := integral_wkpIterDeriv1D_mul_succ_self_eq_zero (j := 1) (k := 3) (by omega) u
  rw [wkpIterDeriv1D_zero] at h1
  linarith

/-- **Dispersive `(2, 3)` cancellation on `W^{3,2}(ℝ)`**: `∫ (∂_x² u)(∂_x³ u) = 0`. -/
theorem integral_wkpIterDeriv1D_two_mul_three_eq_zero (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ∫ x : ℝ, (wkpIterDeriv1D 2 3 (by omega) u x) * (wkpIterDeriv1D 3 3 le_rfl u x) = 0 :=
  integral_wkpIterDeriv1D_mul_succ_self_eq_zero (j := 2) (k := 3) le_rfl u

/-- **Dispersive `(4, 3)` cancellation on `W^{4,2}(ℝ)`**: `∫ (∂_x⁴ u)(∂_x³ u) = 0`. -/
theorem integral_wkpIterDeriv1D_four_mul_three_eq_zero (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ∫ x : ℝ, (wkpIterDeriv1D 4 4 le_rfl u x) * (wkpIterDeriv1D 3 4 (by omega) u x) = 0 := by
  have h := integral_wkpIterDeriv1D_mul_succ_self_eq_zero (j := 3) (k := 4) le_rfl u
  have hcomm : ∫ x : ℝ, (wkpIterDeriv1D 4 4 le_rfl u x) * (wkpIterDeriv1D 3 4 (by omega) u x) =
      ∫ x : ℝ, (wkpIterDeriv1D 3 4 (by omega) u x) * (wkpIterDeriv1D 4 4 le_rfl u x) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  linarith

/-! ### 2. Relative Flux Potential (Bregman Divergence) and Convex-Flux Identity -/

/-- The **relative flux potential** (Bregman divergence of `f` at `u` evaluated at `u + v`):
`Φ(f, u, v) = ∫ η in 0..v, (f'(η + u) - f'(u))`. -/
def relativeFluxPotential (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..v, (deriv f (η + u) - deriv f u)

theorem relativeFluxPotential_def (f : ℝ → ℝ) (u v : ℝ) :
    relativeFluxPotential f u v = ∫ η in (0 : ℝ)..v, (deriv f (η + u) - deriv f u) := by
  simp only [relativeFluxPotential]

@[simp]
theorem relativeFluxPotential_zero (f : ℝ → ℝ) (u : ℝ) :
    relativeFluxPotential f u 0 = 0 := by
  simp [relativeFluxPotential]

/-- For `f ∈ C¹`, `relativeFluxPotential f u v = f (u + v) - f u - deriv f u * v`. -/
theorem relativeFluxPotential_eq_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (u v : ℝ) :
    relativeFluxPotential f u v = f (u + v) - f u - deriv f u * v := by
  rw [relativeFluxPotential_def]
  have hcont : Continuous (fun η : ℝ ↦ deriv f (η + u)) :=
    (hf.continuous_deriv le_rfl).comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 v) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  have hftc : ∫ η in (0 : ℝ)..v, deriv f (η + u) = f (v + u) - f (0 + u) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun η ↦ f (η + u)) (fun η _ ↦ by
      simpa [Function.comp_def] using
        ((hf.differentiable one_ne_zero (η + u)).hasDerivAt).comp η
          ((hasDerivAt_id η).add_const u))
      (hcont.intervalIntegrable 0 v)
  rw [hftc, zero_add, add_comm v u]; ring

/-- **Convexity nonnegativity**: if `f ∈ C²` and `f'' ≥ 0` on `uIcc u (u + v)`, then
`0 ≤ relativeFluxPotential f u v`. -/
theorem relativeFluxPotential_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {u v : ℝ}
    (hconv : ∀ s ∈ Set.uIcc u (u + v), 0 ≤ deriv (deriv f) s) :
    0 ≤ relativeFluxPotential f u v := by
  rw [relativeFluxPotential_def]
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hmono : MonotoneOn (deriv f) (Set.uIcc u (u + v)) :=
    monotoneOn_of_deriv_nonneg (convex_uIcc u (u + v)) hdf.continuous.continuousOn
      (fun x _ ↦ (hdf.differentiable one_ne_zero x).differentiableWithinAt)
      (fun x hx ↦ hconv x (interior_subset hx))
  rcases le_or_gt 0 v with hv | hv
  · refine intervalIntegral.integral_nonneg hv fun η hη ↦ sub_nonneg.mpr (hmono Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hη.1], by linarith [hη.2]⟩)
      (by linarith [hη.1]))
  · rw [intervalIntegral.integral_symm v 0, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hv.le fun η hη ↦ ?_
    have hmem : η + u ∈ Set.uIcc u (u + v) := by
      rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith [hη.1], by linarith [hη.2]⟩
    linarith [hmono hmem Set.left_mem_uIcc (by linarith [hη.2])]

/-- **Strict-convexity quadratic lower bound**: if `f ∈ C²` and `c ≤ f''(s)` for all
`s ∈ uIcc u (u + v)`, then `(c / 2) * v ^ 2 ≤ relativeFluxPotential f u v`. -/
theorem quadratic_le_relativeFluxPotential {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {u v c : ℝ}
    (hconv : ∀ s ∈ Set.uIcc u (u + v), c ≤ deriv (deriv f) s) :
    (c / 2) * v ^ 2 ≤ relativeFluxPotential f u v := by
  let g : ℝ → ℝ := fun s ↦ f s - (c / 2) * s ^ 2
  have hg : ContDiff ℝ 2 g := hf.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hdg : deriv g = fun s ↦ deriv f s - c * s := by
    ext s
    have h2 : HasDerivAt (fun x : ℝ ↦ (c / 2) * x ^ 2) (c * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (c / 2) using 1; ring
    exact ((hf.differentiable (by norm_num) s).hasDerivAt.sub h2).deriv
  have hddg : ∀ s, deriv (deriv g) s = deriv (deriv f) s - c := fun s ↦ by
    rw [hdg]
    exact (((hf.deriv').differentiable one_ne_zero s).hasDerivAt.sub
      (by simpa using (hasDerivAt_id s).const_mul c)).deriv
  have hnn := relativeFluxPotential_nonneg hg fun s hs ↦ by rw [hddg s]; linarith [hconv s hs]
  rw [relativeFluxPotential_eq_sub (hg.of_le (by norm_num))] at hnn
  rw [relativeFluxPotential_eq_sub (hf.of_le (by norm_num))]
  have hrel : g (u + v) - g u - deriv g u * v =
      (f (u + v) - f u - deriv f u * v) - (c / 2) * v ^ 2 := by simp only [g, hdg]; ring
  linarith

/-- **Exact nonlinear convex-flux identity**: for `f ∈ C²`, `φ ∈ W^{1,2}(ℝ)`, and `U ∈ C¹` with
bounded `U` and `U'`,
`∫ φ (f'(φ + U) φ' + (f'(φ + U) - f'(U)) U') = ∫ Φ(f, U, φ) U'`. -/
theorem integral_convex_flux_identity {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ∫ x : ℝ, wkpEval1D 1 le_rfl φ x *
        (deriv f (wkpEval1D 1 le_rfl φ x + U x) * wkpIterDeriv1D 1 1 le_rfl φ x +
          (deriv f (wkpEval1D 1 le_rfl φ x + U x) - deriv f (U x)) * deriv U x) =
      ∫ x : ℝ, relativeFluxPotential f (U x) (wkpEval1D 1 le_rfl φ x) * deriv U x := by
  set φc : ℝ → ℝ := fun x ↦ wkpEval1D 1 le_rfl φ x
  set φ' : ℝ → ℝ := fun x ↦ wkpIterDeriv1D 1 1 le_rfl φ x
  let F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, f t
  let H : ℝ → ℝ → ℝ := fun u v ↦ v * f (u + v) - (F (u + v) - F u)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf'1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hF_d : ∀ s, HasDerivAt F (f s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 s)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun s ↦ (hF_d s).differentiableAt,
      by convert hf.continuous using 1; ext s; exact (hF_d s).deriv⟩
  have hH_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ H q.1 q.2) :=
    (contDiff_snd.mul (hf1.comp (contDiff_fst.add contDiff_snd))).sub
      ((hF_cd.comp (contDiff_fst.add contDiff_snd)).sub (hF_cd.comp contDiff_fst))
  have hH_fderiv : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ ↦ H q.1 q.2)
      ((p.2 * (deriv f (p.1 + p.2) - deriv f p.1) - relativeFluxPotential f p.1 p.2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.2 * deriv f (p.1 + p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p ↦ by
    have hadd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_fst.add hasFDerivAt_snd
    have htot := (hasFDerivAt_snd.mul
        (((hf1.differentiable one_ne_zero (p.1 + p.2)).hasDerivAt.hasFDerivAt).comp p hadd)).sub
      (((hF_d (p.1 + p.2)).hasFDerivAt.comp p hadd).sub
        ((hF_d p.1).hasFDerivAt.comp p hasFDerivAt_fst))
    refine htot.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    simp [relativeFluxPotential_eq_sub hf1]; ring
  set R : ℝ := ‖wkpEval1D 1 le_rfl φ‖ + max M_U 0 + 1
  have hφ_bd : ∀ x, |φc x| ≤ ‖wkpEval1D 1 le_rfl φ‖ := fun x ↦ abs_c0_le_norm _ x
  have hU_mem : ∀ x, U x ∈ Set.Icc (-R) R := fun x ↦
    ⟨by linarith [(abs_le.mp (hMU x)).1, le_max_left M_U 0, norm_nonneg (wkpEval1D 1 le_rfl φ)],
     by linarith [(abs_le.mp (hMU x)).2, le_max_left M_U 0, norm_nonneg (wkpEval1D 1 le_rfl φ)]⟩
  have hsum_mem : ∀ x, φc x + U x ∈ Set.Icc (-R) R := fun x ↦
    ⟨by linarith [(abs_le.mp (hφ_bd x)).1, (abs_le.mp (hMU x)).1, le_max_left M_U 0],
     by linarith [(abs_le.mp (hφ_bd x)).2, (abs_le.mp (hMU x)).2, le_max_left M_U 0]⟩
  obtain ⟨K1', hK1'_nn, hK1'_b⟩ := exists_nonneg_bound_on_Icc hf'1.continuous R
  obtain ⟨K2', hK2'_nn, hK2'_b⟩ := exists_nonneg_bound_on_Icc (hf'1.continuous_deriv le_rfl) R
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' 0)
  have hφc_L2 : MemLp φc 2 volume :=
    (Lp.memLp (wkpValue1D 1 φ)).ae_eq (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl φ)
  have hφ_sq : Integrable (fun x ↦ |φc x| ^ 2) volume := by
    simpa [Real.norm_eq_abs] using
      (memLp_two_iff_integrable_sq_norm hφc_L2.aestronglyMeasurable).mp hφc_L2
  have hL_int : Integrable (fun x ↦
      φc x * (deriv f (φc x + U x) * φ' x + (deriv f (φc x + U x) - deriv f (U x)) * deriv U x))
      volume := by
    have ht1 : Integrable (fun x ↦ φc x * (deriv f (φc x + U x) * φ' x)) volume := by
      have hm : AEStronglyMeasurable (fun x ↦ φc x * (deriv f (φc x + U x) * φ' x)) volume :=
        ((wkpEval1D 1 le_rfl φ).continuous.mul
          (hf'1.continuous.comp ((wkpEval1D 1 le_rfl φ).continuous.add hU.continuous))
          ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _) |>.congr
          (.of_forall fun x ↦ by dsimp [φc, φ']; ring)
      refine ((hφc_L2.integrable_mul (Lp.memLp (wkpIterDeriv1D 1 1 le_rfl φ))).abs.const_mul K1'
        ).mono' hm (.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, φ']
      calc |φc x| * (|deriv f (φc x + U x)| * |wkpIterDeriv1D 1 1 le_rfl φ x|)
          ≤ |φc x| * (K1' * |wkpIterDeriv1D 1 1 le_rfl φ x|) := by
            gcongr; exact hK1'_b _ (hsum_mem x)
        _ = K1' * (|φc x| * |wkpIterDeriv1D 1 1 le_rfl φ x|) := by ring
    have ht2 : Integrable (fun x ↦ φc x * ((deriv f (φc x + U x) - deriv f (U x)) * deriv U x))
        volume := by
      have hc : Continuous (fun x ↦ φc x * ((deriv f (φc x + U x) - deriv f (U x)) * deriv U x)) :=
        (wkpEval1D 1 le_rfl φ).continuous.mul
          (((hf'1.continuous.comp ((wkpEval1D 1 le_rfl φ).continuous.add hU.continuous)).sub
            (hf'1.continuous.comp hU.continuous)).mul (hU.continuous_deriv le_rfl))
      refine (hφ_sq.const_mul (K2' * M_U')).mono' hc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      have hm := abs_sub_le_of_bound_deriv hf'1 hK2'_b (hU_mem x) (hsum_mem x)
      rw [show φc x + U x - U x = φc x by ring] at hm
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |φc x| * (|deriv f (φc x + U x) - deriv f (U x)| * |deriv U x|)
          ≤ |φc x| * (K2' * |φc x| * M_U') := by gcongr; exact hMU' x
        _ = K2' * M_U' * |φc x| ^ 2 := by ring
    exact (ht1.add ht2).congr (.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)
  have hrhs_int : Integrable (fun x ↦ relativeFluxPotential f (U x) (φc x) * deriv U x) volume := by
    have hc : Continuous (fun x ↦ relativeFluxPotential f (U x) (φc x) * deriv U x) := by
      have heq : (fun x ↦ relativeFluxPotential f (U x) (φc x) * deriv U x) =
          fun x ↦ (f (U x + φc x) - f (U x) - deriv f (U x) * φc x) * deriv U x := by
        ext x; rw [relativeFluxPotential_eq_sub hf1 (U x) (φc x)]
      rw [heq]
      exact (((hf.continuous.comp (hU.continuous.add (wkpEval1D 1 le_rfl φ).continuous)).sub
        (hf.continuous.comp hU.continuous)).sub
        ((hf'1.continuous.comp hU.continuous).mul (wkpEval1D 1 le_rfl φ).continuous)).mul
        (hU.continuous_deriv le_rfl)
    refine (hφ_sq.const_mul (K2' * M_U')).mono' hc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hΦ : |relativeFluxPotential f (U x) (φc x)| ≤ K2' * |φc x| ^ 2 := by
      rw [relativeFluxPotential_def]
      have hbd : ∀ η ∈ Set.uIoc (0 : ℝ) (φc x), ‖deriv f (η + U x) - deriv f (U x)‖ ≤
          K2' * |φc x| := fun η hη ↦ by
        have hη_le : |η| ≤ |φc x| := by
          have hm := Set.uIoc_subset_uIcc hη
          rcases le_or_gt 0 (φc x) with h0 | h0
          · rw [Set.uIcc_of_le h0] at hm; rw [abs_of_nonneg hm.1, abs_of_nonneg h0]; exact hm.2
          · rw [Set.uIcc_of_ge h0.le] at hm; rw [abs_of_nonpos hm.2, abs_of_neg h0]; linarith [hm.1]
        have hηm : η + U x ∈ Set.Icc (-R) R := by
          have ha := abs_le.mp (hη_le.trans (hφ_bd x))
          have hb := abs_le.mp (hMU x)
          exact ⟨by linarith [ha.1, hb.1, le_max_left M_U 0],
            by linarith [ha.2, hb.2, le_max_left M_U 0]⟩
        have hm := abs_sub_le_of_bound_deriv hf'1 hK2'_b (hU_mem x) hηm
        rw [show η + U x - U x = η by ring] at hm
        rw [Real.norm_eq_abs]; exact hm.trans (mul_le_mul_of_nonneg_left hη_le hK2'_nn)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := K2' * |φc x|) hbd
      rw [Real.norm_eq_abs, sub_zero] at hint; nlinarith
    rw [Real.norm_eq_abs, abs_mul]
    calc |relativeFluxPotential f (U x) (φc x)| * |deriv U x|
        ≤ (K2' * |φc x| ^ 2) * M_U' := by gcongr; exact hMU' x
      _ = K2' * M_U' * |φc x| ^ 2 := by ring
  have hH_bd : ∀ x, |H (U x) (φc x)| ≤ K1' * |φc x| ^ 2 := fun x ↦ by
    have hrew : H (U x) (φc x) = ∫ η in (0 : ℝ)..φc x, (f (U x + φc x) - f (η + U x)) := by
      have hfint : IntervalIntegrable (fun η : ℝ ↦ f (η + U x)) volume 0 (φc x) :=
        (hf.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
      have hftc : ∫ η in (0 : ℝ)..φc x, f (η + U x) = F (φc x + U x) - F (0 + U x) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun η ↦ F (η + U x))
          (fun η _ ↦ by simpa [Function.comp_def] using
            (hF_d (η + U x)).comp η ((hasDerivAt_id η).add_const (U x))) hfint
      rw [intervalIntegral.integral_sub intervalIntegrable_const hfint,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, hftc, zero_add, add_comm (φc x)]
    rw [hrew]
    have hbd : ∀ η ∈ Set.uIoc (0 : ℝ) (φc x), ‖f (U x + φc x) - f (η + U x)‖ ≤ K1' * |φc x| :=
      fun η hη ↦ by
        have hm := Set.uIoc_subset_uIcc hη
        have hη_le : |η| ≤ |φc x| ∧ |φc x - η| ≤ |φc x| := by
          rcases le_or_gt 0 (φc x) with h0 | h0
          · rw [Set.uIcc_of_le h0] at hm
            exact ⟨by rw [abs_of_nonneg hm.1, abs_of_nonneg h0]; exact hm.2,
              by rw [abs_of_nonneg (by linarith [hm.2]), abs_of_nonneg h0]; linarith [hm.1]⟩
          · rw [Set.uIcc_of_ge h0.le] at hm
            exact ⟨by rw [abs_of_nonpos hm.2, abs_of_neg h0]; linarith [hm.1],
              by rw [abs_of_nonpos (by linarith [hm.1]), abs_of_neg h0]; linarith [hm.2]⟩
        have hηm : η + U x ∈ Set.Icc (-R) R := by
          have ha := abs_le.mp (hη_le.1.trans (hφ_bd x))
          have hb := abs_le.mp (hMU x)
          exact ⟨by linarith [ha.1, hb.1, le_max_left M_U 0],
            by linarith [ha.2, hb.2, le_max_left M_U 0]⟩
        have hmvt := abs_sub_le_of_bound_deriv hf1 hK1'_b hηm (by simpa [add_comm] using hsum_mem x)
        rw [show U x + φc x - (η + U x) = φc x - η by ring] at hmvt
        rw [Real.norm_eq_abs]; exact hmvt.trans (mul_le_mul_of_nonneg_left hη_le.2 hK1'_nn)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := K1' * |φc x|) hbd
    rw [Real.norm_eq_abs, sub_zero] at hint; nlinarith
  have hH_top : Tendsto (fun T : ℝ ↦ H (U T) (φc T)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T ↦ by simpa [Real.norm_eq_abs] using hH_bd T)
      (by simpa using (((wkpEval1D 1 le_rfl φ).zero_at_infty'.comp
        (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)).abs.pow 2).const_mul K1')
  have hH_bot : Tendsto (fun T : ℝ ↦ H (U (-T)) (φc (-T))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T ↦ by simpa [Real.norm_eq_abs] using hH_bd (-T))
      (by simpa using (((wkpEval1D 1 le_rfl φ).zero_at_infty'.comp
        (by rw [cocompact_eq_atBot_atTop]; exact tendsto_neg_atTop_atBot.mono_right le_sup_left)
        ).abs.pow 2).const_mul K1')
  have hzero : ∫ x : ℝ, (φc x * (deriv f (φc x + U x) * φ' x +
      (deriv f (φc x + U x) - deriv f (U x)) * deriv U x) -
      relativeFluxPotential f (U x) (φc x) * deriv U x) = 0 := by
    refine tendsto_nhds_unique
      ((MeasureTheory.intervalIntegral_tendsto_integral (hL_int.sub hrhs_int)
        tendsto_neg_atTop_atBot tendsto_id).congr' ?_) (by simpa using hH_top.sub hH_bot)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    have hφ_ac := wkpEval1D_ac_and_ae_deriv φ (by linarith : -T ≤ T)
    have hpair_ac : AbsolutelyContinuousOnInterval (fun x ↦ (U x, φc x)) (-T) T :=
      (absolutelyContinuousOnInterval_of_contDiff_one hU (-T) T).prodMk hφ_ac.1
    refine (hpair_ac.comp_of_contDiffAt (φ := fun q : ℝ × ℝ ↦ H q.1 q.2)
      (fun _ _ ↦ hH_cd.contDiffAt)).integral_eq_sub_of_ae_hasDerivAt ?_
    filter_upwards [hφ_ac.2] with x hx hmem
    have hpair := ((hU.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt).prodMk
      (hx hmem).hasFDerivAt
    convert ((hH_fderiv (U x, φc x)).comp x hpair).hasDerivAt using 1
    simp [add_comm (U x)]; ring
  rw [integral_sub hL_int hrhs_int] at hzero; linarith

/-! ### 3. `L¹`-BV Barbalat Decay Lemma on `[0, ∞)` -/

/-- **`L¹`-BV decay lemma**: if `E : ℝ → ℝ` is nonnegative and integrable on `[0, ∞)`, and its
variation is controlled by an integrable `g` on `[0, ∞)` via `|E t - E s| ≤ ∫ τ in s..t, g τ` for
all `0 ≤ s ≤ t`, then `E t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_integrableOn_of_abs_sub_le_integral {E g : ℝ → ℝ}
    (hE_nn : ∀ t, 0 ≤ t → 0 ≤ E t) (hE_int : IntegrableOn E (Set.Ici (0 : ℝ)) volume)
    (hg_int : IntegrableOn g (Set.Ici (0 : ℝ)) volume)
    (hvar : ∀ s t, 0 ≤ s → s ≤ t → |E t - E s| ≤ ∫ τ in s..t, g τ) :
    Tendsto E atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp
    (MeasureTheory.tendsto_integral_Ioi_zero (f := E) (μ := volume) tendsto_id))
    (ε / 2) (by linarith)
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp
    (MeasureTheory.tendsto_integral_Ioi_zero (f := fun τ ↦ ‖g τ‖) (μ := volume) tendsto_id))
    (ε / 2) (by linarith)
  refine ⟨max 0 (max T₁ T₂), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht1 : T₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht2 : T₂ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn t ht0)]
  by_contra hge
  push Not at hge
  have hg_lt : ∫ τ in Set.Ioi t, ‖g τ‖ < ε / 2 := by
    have h := hT₂ t ht2
    dsimp only [id] at h
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
      fun _ _ ↦ norm_nonneg _)] at h
  have hE_lt : ∫ τ in Set.Ioi t, E τ < ε / 2 := by
    have h := hT₁ t ht1
    dsimp only [id] at h
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
      fun x hx ↦ hE_nn x (ht0.trans hx.le))] at h
  have hg_norm : IntegrableOn (fun τ ↦ ‖g τ‖) (Set.Ici (0 : ℝ)) volume := hg_int.norm
  have hpt : ∀ s ∈ Set.Ioc t (t + 1), ε / 2 ≤ E s := fun s hs ↦ by
    have hvs := hvar t s ht0 hs.1.le
    have hle1 : ∫ τ in t..s, g τ ≤ ∫ τ in Set.Ioc t s, ‖g τ‖ := by
      rw [intervalIntegral.integral_of_le hs.1.le]
      exact (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := g) (μ := volume.restrict (Set.Ioc t s)))
    have hle2 : ∫ τ in Set.Ioc t s, ‖g τ‖ ≤ ∫ τ in Set.Ioi t, ‖g τ‖ :=
      setIntegral_mono_set (hg_norm.mono_set fun x hx ↦ ht0.trans hx.le)
        (.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.1)
    linarith [(abs_le.mp hvs).1]
  have hlow : ε / 2 ≤ ∫ s in Set.Ioc t (t + 1), E s := by
    have hconst : ∫ _s in Set.Ioc t (t + 1), (ε / 2 : ℝ) = ε / 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp))
      (hE_int.mono_set fun x hx ↦ ht0.trans hx.1.le) measurableSet_Ioc hpt
  have hup : ∫ s in Set.Ioc t (t + 1), E s ≤ ∫ s in Set.Ioi t, E s :=
    setIntegral_mono_set (hE_int.mono_set fun x hx ↦ ht0.trans hx.le)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hE_nn x (ht0.trans hx.le))
      (Eventually.of_forall fun _ hx ↦ hx.1)
  linarith

end TauCeti
