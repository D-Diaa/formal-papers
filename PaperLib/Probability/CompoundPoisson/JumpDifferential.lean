module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Piecewise Carathéodory Linear Jump-ODEs, Metzler Positivity, and Jump-Grönwall Stability

This module develops deterministic piecewise-continuous Carathéodory linear differential equations
with finitely many jump times $a < \tau_0 < \tau_1 < \dots < \tau_{m-1} \le b$:

1. **Piecewise Carathéodory linear jump-ODE well-posedness (`ODE.piecewiseJumpLinearSol`)**: given
   measurable essentially integrable coefficients $A \in L^1([a, b], \mathcal{L}(E))$,
   sorted jump times $\tau : \mathrm{Fin}\, m \to (a, b]$, and operators $B_k \in \mathcal{L}(E)$,
   constructs recursively the unique right-continuous path solving
   $$x(t) = x_0 + \int_a^t A(s)(x(s))\,ds + \sum_{\tau_k \le t} B_k\bigl(x(\tau_k-)\bigr),$$
   establishes its left limits $x(\tau_k-)$, piecewise integrability, and uniqueness among all
   jump-integral solutions.
2. **Metzler positivity preservation (`ODE.piecewiseJumpLinearSol_mem_nonnegOrthant`)**: proves
   orthant invariance $x_0 \ge 0 \implies x(t) \ge 0$ on `EuclideanSpace ℝ ι` for measurable
   Metzler drift operators ($A_{ij}(t) \ge 0$ a.e. for $i \ne j$) and orthant-preserving jump
   maps $I + B_k$, using the negative-part energy $\sum_i (\min(x_i(t), 0))^2$ and $L^1$ Grönwall.
3. **Piecewise Grönwall and jump stability (`ODE.norm_sub_le_of_jump_integral_eq`)**:
   establishes a sharp pathwise stability estimate across continuous segments and jump instants for
   arbitrary jump-integral evolutions on a Banach space, yielding a priori jump-product bounds and
   perturbation bounds for jump-ODEs and numerical discretizations.
4. **Non-vacuity and sharpness witnesses**: concrete $2$-dimensional Metzler jump-ODE preserving
   the nonnegative orthant alongside a negative-off-diagonal counterexample leaving the orthant.

## Main declarations

* `ODE.isCaratheodoryLipschitzOn_linear_sub`.
* `ODE.piecewiseJumpLinearSol`, `ODE.piecewiseJumpLinearSol_initial`,
  `ODE.piecewiseJumpLinearLeftVal`, `ODE.piecewiseJumpLinearSol_eq_add_intervalIntegral`,
  `ODE.tendsto_nhdsLT_piecewiseJumpLinearSol`, `ODE.eqOn_piecewiseJumpLinearSol_of_eq`.
* `ODE.mem_nonnegOrthant_of_caratheodory_metzler`,
  `ODE.piecewiseJumpLinearSol_mem_nonnegOrthant`.
* `ODE.norm_sub_le_of_jump_integral_eq`, `ODE.norm_piecewiseJumpLinearSol_le`.
* `ODE.metzlerTwoDimPositiveWitness`, `ODE.nonMetzlerLeavesOrthantWitness`.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Real Set
open scoped RealInnerProductSpace Topology

namespace ODE

section SubintervalCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction of an $L^1$ Carathéodory linear operator `A : ℝ → E →L[ℝ] E` on `Icc a b` to any
subinterval `Icc c d ⊆ Icc a b` satisfies `ODE.IsCaratheodoryLipschitzOn`. -/
theorem isCaratheodoryLipschitzOn_linear_sub {A : ℝ → E →L[ℝ] E} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    IsCaratheodoryLipschitzOn (fun t x ↦ A t x) c d (fun t ↦ ‖A t‖) := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  simpa only [add_zero] using isCaratheodoryLipschitzOn_linear hcd
    (hA.mono_measure (Measure.restrict_mono hsub le_rfl)) (hAnorm.mono_set hsub)
    (integrableOn_zero (μ := volume))

end SubintervalCaratheodory

section MetzlerPositivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma min_zero_sq_lipschitzOnWith (M : ℝ) (hM : 0 ≤ M) :
    LipschitzOnWith (2 * M).toNNReal (fun r : ℝ ↦ (min r 0) ^ 2) (Icc (-M) M) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have hu_le : |min u 0| ≤ M := by
    rcases le_total u 0 with hu0 | hu0
    · rw [min_eq_left hu0, abs_of_nonpos hu0]; linarith [hu.1]
    · rw [min_eq_right hu0, abs_zero]; exact hM
  have hv_le : |min v 0| ≤ M := by
    rcases le_total v 0 with hv0 | hv0
    · rw [min_eq_left hv0, abs_of_nonpos hv0]; linarith [hv.1]
    · rw [min_eq_right hv0, abs_zero]; exact hM
  have hmin_lip : |min u 0 - min v 0| ≤ |u - v| := by
    rcases le_total u 0 with hu0 | hu0 <;> rcases le_total v 0 with hv0 | hv0
    · rw [min_eq_left hu0, min_eq_left hv0]
    · rw [min_eq_left hu0, min_eq_right hv0, sub_zero, abs_of_nonpos hu0,
        abs_of_nonpos (by linarith : u - v ≤ 0)]; linarith
    · rw [min_eq_right hu0, min_eq_left hv0, zero_sub, abs_neg, abs_of_nonpos hv0,
        abs_of_nonneg (by linarith : 0 ≤ u - v)]; linarith
    · simp [min_eq_right hu0, min_eq_right hv0]
  calc |(min u 0) ^ 2 - (min v 0) ^ 2|
      = |min u 0 + min v 0| * |min u 0 - min v 0| := by rw [sq_sub_sq, abs_mul]
    _ ≤ (|min u 0| + |min v 0|) * |u - v| :=
        mul_le_mul (abs_add_le _ _) hmin_lip (abs_nonneg _) (by positivity)
    _ ≤ (2 * M) * |u - v| := by gcongr; linarith

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

/-- **Carathéodory Metzler positivity preservation on `[c, d]`**: if `A : ℝ → E →L[ℝ] E` (with
`E = EuclideanSpace ℝ ι`) has `‖A t‖` integrable on `[c, d]` and nonnegative off-diagonal matrix
entries a.e. (`0 ≤ (A t (EuclideanSpace.single j 1)) i` for `i ≠ j`), then any continuous solution
`x` of `x t = x c + ∫ s in c..t, A s (x s)` on `Icc c d` with `∀ i, 0 ≤ x c i` satisfies
`∀ t ∈ Icc c d, ∀ i, 0 ≤ x t i`. -/
theorem mem_nonnegOrthant_of_caratheodory_metzler
    {A : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {c d : ℝ}
    {x : ℝ → EuclideanSpace ℝ ι} (hcd : c ≤ d)
    (hA_int : IntegrableOn (fun t ↦ A t (x t)) (Icc c d))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc c d))
    (hMetz : ∀ᵐ t ∂volume.restrict (Icc c d),
      ∀ i j : ι, i ≠ j → 0 ≤ (A t (EuclideanSpace.single j (1 : ℝ))) i)
    (hx_sol : ∀ t ∈ Icc c d, x t = x c + ∫ s in c..t, A s (x s))
    (hxc : ∀ i, 0 ≤ x c i) :
    ∀ t ∈ Icc c d, ∀ i, 0 ≤ x t i := by
  have hx_ac_d := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hcd hA_int).mpr hx_sol
  have hx_ac : AbsolutelyContinuousOnInterval x c d := hx_ac_d.1
  have hx_cont : ContinuousOn x (Icc c d) := by
    simpa only [uIcc_of_le hcd] using hx_ac.continuousOn'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  let E : ℝ → ℝ := fun t ↦ ∑ i : ι, (min (x t i) 0) ^ 2
  have hcoord_ac (i : ι) : AbsolutelyContinuousOnInterval (fun t ↦ x t i) c d :=
    let p : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    p.lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hterm_ac (i : ι) : AbsolutelyContinuousOnInterval (fun t ↦ (min (x t i) 0) ^ 2) c d := by
    refine (min_zero_sq_lipschitzOnWith M hM).comp_absolutelyContinuousOnInterval (fun t ht ↦ ?_)
      (hcoord_ac i)
    rw [uIcc_of_le hcd] at ht
    have hxi : |x t i| ≤ M := by
      have hp := PiLp.norm_apply_le (x t) i
      rw [Real.norm_eq_abs] at hp
      exact hp.trans ((hM₀ t ht).trans (le_max_left _ _))
    exact abs_le.mp hxi
  have hE_ac : AbsolutelyContinuousOnInterval E c d := by
    classical
    change AbsolutelyContinuousOnInterval
      (fun t ↦ ∑ i ∈ (Finset.univ : Finset ι), (min (x t i) 0) ^ 2) c d
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hterm_ac a).add ih
  have hE_deriv : ∀ᵐ t ∂volume.restrict (Icc c d),
      HasDerivAt E (2 * ∑ i : ι, min (x t i) 0 * (A t (x t)) i) t := by
    filter_upwards [hx_ac_d.2] with t hxt
    have hsum : HasDerivAt E (∑ i : ι, 2 * min (x t i) 0 * (A t (x t)) i) t :=
      HasDerivAt.fun_sum fun i _ ↦ by
        let p : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
        have hxi : HasDerivAt (fun s ↦ x s i) ((A t (x t)) i) t := by
          change HasDerivAt (p ∘ x) (p (A t (x t))) t
          exact HasFDerivAt.comp_hasDerivAt t p.hasFDerivAt hxt
        exact (hasDerivAt_sq_min_zero (x t i)).comp t hxi
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_int : IntegrableOn (fun t ↦ 2 * ∑ i : ι, min (x t i) 0 * (A t (x t)) i) (Icc c d) := by
    refine (hAnorm.const_mul (2 * M ^ 2 * Fintype.card ι)).mono' ?_ ?_
    · have hmeas_x : AEStronglyMeasurable x (volume.restrict (Icc c d)) :=
        hx_cont.aestronglyMeasurable measurableSet_Icc
      have hmeas_E' : AEStronglyMeasurable
          (fun t ↦ ∑ i : ι, 2 * min (x t i) 0 * (A t (x t)) i) (volume.restrict (Icc c d)) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ by
          let p : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
          have hp_min : AEStronglyMeasurable (fun t ↦ 2 * min (x t i) 0)
              (volume.restrict (Icc c d)) :=
            ((continuous_min.comp
              (p.continuous.prodMk (continuous_const (y := (0 : ℝ))))).comp_aestronglyMeasurable
              hmeas_x).const_mul 2
          have hp_A : AEStronglyMeasurable (fun t ↦ (A t (x t)) i)
              (volume.restrict (Icc c d)) :=
            p.continuous.comp_aestronglyMeasurable hA_int.aestronglyMeasurable
          exact hp_min.mul hp_A
      simpa only [Finset.mul_sum, mul_assoc] using hmeas_E'
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
      have hsum_le : |∑ i : ι, min (x t i) 0 * (A t (x t)) i| ≤
          (Fintype.card ι : ℝ) * (M * (‖A t‖ * M)) := by
        calc |∑ i : ι, min (x t i) 0 * (A t (x t)) i|
            ≤ ∑ i : ι, |min (x t i) 0 * (A t (x t)) i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : ι, M * (‖A t‖ * M) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have h1 : |min (x t i) 0| ≤ M := by
                have hp := PiLp.norm_apply_le (x t) i
                rw [Real.norm_eq_abs] at hp
                have hxM : |x t i| ≤ M := hp.trans ((hM₀ t ht).trans (le_max_left _ _))
                rcases le_total (x t i) 0 with h0 | h0
                · rw [min_eq_left h0]; exact hxM
                · rw [min_eq_right h0, abs_zero]; exact hM
              have h2 : |(A t (x t)) i| ≤ ‖A t‖ * M := by
                have hp := PiLp.norm_apply_le (A t (x t)) i
                rw [Real.norm_eq_abs] at hp
                exact hp.trans (((A t).le_opNorm (x t)).trans
                  (mul_le_mul_of_nonneg_left ((hM₀ t ht).trans (le_max_left _ _)) (norm_nonneg _)))
              exact mul_le_mul h1 h2 (abs_nonneg _) hM
          _ = (Fintype.card ι : ℝ) * (M * (‖A t‖ * M)) := by simp
      calc 2 * |∑ i : ι, min (x t i) 0 * (A t (x t)) i|
          ≤ 2 * ((Fintype.card ι : ℝ) * (M * (‖A t‖ * M))) := by gcongr
        _ = 2 * M ^ 2 * (Fintype.card ι : ℝ) * ‖A t‖ := by ring
  have hE_eq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hcd hE_int).mp ⟨hE_ac, hE_deriv⟩
  have hEc : E c = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [min_eq_right (hxc i), zero_pow two_ne_zero]
  have hE_cont : ContinuousOn E (Icc c d) := by
    simpa only [uIcc_of_le hcd] using hE_ac.continuousOn'
  have hE_gr : ∀ t ∈ Icc c d, E t ≤ 0 + ∫ s in c..t, (2 * ‖A s‖) * E s := by
    intro t ht
    rw [hE_eq t ht, hEc, zero_add]
    have hsub_Icc : Icc c t ⊆ Icc c d := Icc_subset_Icc_right ht.2
    have hAe : ∀ᵐ s ∂volume.restrict (Icc c t),
        2 * ∑ i : ι, min (x s i) 0 * (A s (x s)) i ≤ (2 * ‖A s‖) * E s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hMetz] with s hs_m hst
      have hs : s ∈ Icc c d := hsub_Icc hst
      have hmet := hs_m hs
      let yPos : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ max (x s i) 0)
      have hyPos_eq : yPos = ∑ j : ι, max (x s j) 0 • EuclideanSpace.single j (1 : ℝ) := by
        ext i
        simp [yPos, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
      have hdiff_apply (i : ι) : (x s - yPos) i = min (x s i) 0 := by
        change x s i - max (x s i) 0 = min (x s i) 0
        rcases le_total (x s i) 0 with hle | hge
        · rw [max_eq_right hle, min_eq_left hle, sub_zero]
        · rw [max_eq_left hge, min_eq_right hge, sub_self]
      have hnorm_sq : ‖x s - yPos‖ ^ 2 = E s := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff_apply]
      have hAy_nn : ∀ i : ι, x s i < 0 → 0 ≤ (A s yPos) i := by
        intro i hxi
        rw [hyPos_eq, map_sum]
        have hsum_apply : (∑ j : ι, (A s) (max (x s j) 0 • EuclideanSpace.single j (1 : ℝ))) i =
            ∑ j : ι, max (x s j) 0 * (A s (EuclideanSpace.single j (1 : ℝ))) i := by
          simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul]
        rw [hsum_apply]
        refine Finset.sum_nonneg fun j _ ↦ ?_
        rcases eq_or_ne i j with rfl | hij
        · rw [max_eq_right hxi.le, zero_mul]
        · exact mul_nonneg (le_max_right _ _) (hmet i j hij)
      have hsum_le : ∑ i : ι, min (x s i) 0 * (A s (x s)) i ≤
          ⟪x s - yPos, A s (x s - yPos)⟫ := by
        calc ∑ i : ι, min (x s i) 0 * (A s (x s)) i
            ≤ ∑ i : ι, min (x s i) 0 * (A s (x s) i - A s yPos i) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hterm : min (x s i) 0 * (A s yPos) i ≤ 0 := by
                rcases lt_or_ge (x s i) 0 with hlt | hge
                · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hAy_nn i hlt)
                · rw [min_eq_right hge, zero_mul]
              linarith
          _ = ⟪x s - yPos, A s (x s - yPos)⟫ := by
              rw [PiLp.inner_apply, map_sub]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [RCLike.inner_apply, conj_trivial, hdiff_apply i, PiLp.sub_apply, mul_comm]
      have hcs : ⟪x s - yPos, A s (x s - yPos)⟫ ≤ ‖A s‖ * E s := calc
        ⟪x s - yPos, A s (x s - yPos)⟫ ≤ ‖x s - yPos‖ * ‖A s (x s - yPos)‖ :=
          real_inner_le_norm _ _
        _ ≤ ‖x s - yPos‖ * (‖A s‖ * ‖x s - yPos‖) :=
          mul_le_mul_of_nonneg_left ((A s).le_opNorm _) (norm_nonneg _)
        _ = ‖A s‖ * E s := by rw [← hnorm_sq]; ring
      linarith
    have hke_int : IntervalIntegrable (fun s ↦ (2 * ‖A s‖) * E s) volume c t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      obtain ⟨KE, hKE⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
      refine ((hAnorm.mono_set hsub_Icc).const_mul (2 * max KE 0)).mono' ?_ ?_
      · exact ((hAnorm.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub_Icc le_rfl)).const_mul 2).mul
          ((hE_cont.mono hsub_Icc).aestronglyMeasurable measurableSet_Icc)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs, abs_norm]
        have hEs : ‖E s‖ ≤ max KE 0 := (hKE s (hsub_Icc hs)).trans (le_max_left _ _)
        calc 2 * ‖A s‖ * ‖E s‖ ≤ 2 * ‖A s‖ * max KE 0 := by gcongr
          _ = 2 * max KE 0 * ‖A s‖ := by ring
    rw [zero_add]
    exact intervalIntegral.integral_mono_ae_restrict ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr hE_int |>.mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le hcd ▸ ht)))
      hke_int hAe
  have hGr := le_mul_exp_integral_of_le_add_integral_mul_l1 hE_cont (hAnorm.const_mul 2)
    (Eventually.of_forall fun s ↦ by positivity) hE_gr
  intro t ht i
  have hle0 : E t ≤ 0 := by simpa only [zero_mul] using hGr t ht
  have hnn : 0 ≤ E t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE0 : E t = 0 := le_antisymm hle0 hnn
  have hsq0 : (min (x t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hE0 i (Finset.mem_univ i)
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0)

end MetzlerPositivity

section JumpIntegralStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Unified jump-integral Grönwall stability bound**: if two evolutions `x, y : ℝ → E` on
`Icc a b` satisfy integral equations with drifts `f_x, f_y` and common sorted jump times
`τ : Fin m → (a, b]` with jumps `J_x, J_y`, drift comparison
`‖f_x s - f_y s‖ ≤ k s * ‖x s - y s‖ + δ_drift s` a.e. on `Icc a b`, and jump comparison
`‖J_x j - J_y j‖ ≤ β j * ‖x(τ_j-) - y(τ_j-)‖ + γ j`, then on the entire interval `Icc a b`,
`‖x t - y t‖ ≤ (‖x a - y a‖ + ∫ a..t, δ_drift + ∑_{τ_j ≤ t} γ_j) * exp (∫ a..t, k) *
  ∏_{τ_j ≤ t} (1 + β_j)`. -/
theorem norm_sub_le_of_jump_integral_eq {a b : ℝ} {x y f_x f_y : ℝ → E}
    {k δ_drift : ℝ → ℝ} (hab : a ≤ b)
    (hx_int : IntegrableOn f_x (Icc a b)) (hy_int : IntegrableOn f_y (Icc a b))
    (hk_int : IntegrableOn k (Icc a b)) (hk_nn : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ k s)
    (hδ_int : IntegrableOn δ_drift (Icc a b)) (hδ_nn : ∀ s ∈ Icc a b, 0 ≤ δ_drift s)
    (hdrift : ∀ᵐ s ∂volume.restrict (Icc a b), ‖f_x s - f_y s‖ ≤ k s * ‖x s - y s‖ + δ_drift s) :
    ∀ {m : ℕ} (τ : Fin m → ℝ), StrictMono τ → (∀ j, τ j ∈ Ioc a b) →
      ∀ (J_x J_y : Fin m → E) (β γ : Fin m → ℝ),
      (∀ j, 0 ≤ β j) → (∀ j, 0 ≤ γ j) →
      (∀ t ∈ Icc a b,
        x t = x a + (∫ s in a..t, f_x s) + ∑ j : Fin m, if τ j ≤ t then J_x j else 0) →
      (∀ t ∈ Icc a b,
        y t = y a + (∫ s in a..t, f_y s) + ∑ j : Fin m, if τ j ≤ t then J_y j else 0) →
      (∀ j : Fin m,
        ‖J_x j - J_y j‖ ≤
          β j * ‖(x a + (∫ s in a..(τ j), f_x s) +
            ∑ l : Fin m, if l < j then J_x l else 0) -
            (y a + (∫ s in a..(τ j), f_y s) +
            ∑ l : Fin m, if l < j then J_y l else 0)‖ + γ j) →
      ∀ t ∈ Icc a b, ‖x t - y t‖ ≤
        (‖x a - y a‖ + (∫ s in a..t, δ_drift s) + ∑ j : Fin m, if τ j ≤ t then γ j else 0) *
          Real.exp (∫ s in a..t, k s) * ∏ j : Fin m, if τ j ≤ t then (1 + β j) else 1
  | 0, _, _, _, J_x, J_y, β, γ, _, _, hx_eq, hy_eq, _, t, ht => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.prod_empty, mul_one]
      let u : ℝ → ℝ := fun s ↦ ‖x s - y s‖
      have hcont_diff : ContinuousOn (fun s ↦ x s - y s) (Icc a b) := by
        have h1 : ContinuousOn (fun s ↦ x a + ∫ r in a..s, f_x r) (Icc a b) := by
          refine continuousOn_const.add ?_
          have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hx_int)
          rwa [uIcc_of_le hab] at hp
        have h2 : ContinuousOn (fun s ↦ y a + ∫ r in a..s, f_y r) (Icc a b) := by
          refine continuousOn_const.add ?_
          have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hy_int)
          rwa [uIcc_of_le hab] at hp
        exact (h1.sub h2).congr fun s hs ↦ by
          rw [hx_eq s hs, hy_eq s hs]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
          rfl
      have hu_cont : ContinuousOn u (Icc a b) := hcont_diff.norm
      have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      let C : ℝ := ‖x a - y a‖ + ∫ s in a..t, δ_drift s
      have hgr : ∀ r ∈ Icc a t, u r ≤ C + ∫ s in a..r, k s * u s := by
        intro r hr
        have hrb : r ∈ Icc a b := hsub_Icc hr
        have hfx_i : IntervalIntegrable f_x volume a r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hx_int.mono_set (Icc_subset_Icc_right hrb.2))
        have hfy_i : IntervalIntegrable f_y volume a r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hy_int.mono_set (Icc_subset_Icc_right hrb.2))
        have hdiff_eq : x r - y r = (x a - y a) + ∫ s in a..r, (f_x s - f_y s) := by
          rw [hx_eq r hrb, hy_eq r hrb, intervalIntegral.integral_sub hfx_i hfy_i]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
          abel
        have hku_i : IntervalIntegrable (fun s ↦ k s * u s) volume a r := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr ?_
          obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
          refine ((hk_int.mono_set (Icc_subset_Icc_right hrb.2)).norm.const_mul
            (max Mu 0)).mono' ?_ ?_
          · exact (hk_int.aestronglyMeasurable.mono_measure
              (Measure.restrict_mono (Icc_subset_Icc_right hrb.2) le_rfl)).mul
              ((hu_cont.mono (Icc_subset_Icc_right hrb.2)).aestronglyMeasurable measurableSet_Icc)
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
            have hus : ‖x s - y s‖ ≤ max Mu 0 :=
              ((Real.norm_of_nonneg (norm_nonneg (x s - y s))).symm.trans_le
                (hMu s (Icc_subset_Icc_right hrb.2 hs))).trans (le_max_left _ _)
            calc ‖k s‖ * ‖x s - y s‖ ≤ ‖k s‖ * max Mu 0 :=
                  mul_le_mul_of_nonneg_left hus (norm_nonneg _)
              _ = max Mu 0 * ‖k s‖ := mul_comm _ _
        have hδ_i : IntervalIntegrable δ_drift volume a r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hδ_int.mono_set (Icc_subset_Icc_right hrb.2))
        have hδ_it : IntervalIntegrable δ_drift volume a t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hδ_int.mono_set hsub_Icc)
        have hpt : ∀ᵐ s, s ∈ Ioc a r → ‖f_x s - f_y s‖ ≤ k s * u s + δ_drift s := by
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdrift] with s hs hsr
          exact hs (Icc_subset_Icc_right hrb.2 ⟨hsr.1.le, hsr.2⟩)
        have hδ_le : (∫ s in a..r, δ_drift s) ≤ ∫ s in a..t, δ_drift s :=
          intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
              hδ_nn s (hsub_Icc ⟨hs.1.le, hs.2⟩)) hδ_it
        calc u r ≤ ‖x a - y a‖ + ‖∫ s in a..r, (f_x s - f_y s)‖ := by
              dsimp only [u]; rw [hdiff_eq]; exact norm_add_le _ _
          _ ≤ ‖x a - y a‖ + ∫ s in a..r, (k s * u s + δ_drift s) := by
              gcongr
              exact intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt (hku_i.add hδ_i)
          _ = ‖x a - y a‖ + (∫ s in a..r, δ_drift s) + ∫ s in a..r, k s * u s := by
              rw [intervalIntegral.integral_add hku_i hδ_i]; ring
          _ ≤ C + ∫ s in a..r, k s * u s := by linarith
      exact le_mul_exp_integral_of_le_add_integral_mul_l1 (hu_cont.mono hsub_Icc)
        (hk_int.mono_set hsub_Icc) (ae_restrict_of_ae_restrict_of_subset hsub_Icc hk_nn)
        hgr t ⟨ht.1, le_rfl⟩
  | m + 1, τ, hτ_mono, hτ_mem, J_x, J_y, β, γ, hβ_nn, hγ_nn, hx_eq, hy_eq, hJ_bd, t, ht => by
      classical
      let t₀ : ℝ := τ (Fin.last m)
      have ht₀ : t₀ ∈ Ioc a b := hτ_mem (Fin.last m)
      let τ' : Fin m → ℝ := fun j ↦ τ j.castSucc
      let J_x' : Fin m → E := fun j ↦ J_x j.castSucc
      let J_y' : Fin m → E := fun j ↦ J_y j.castSucc
      let β' : Fin m → ℝ := fun j ↦ β j.castSucc
      let γ' : Fin m → ℝ := fun j ↦ γ j.castSucc
      have hτ'_mono : StrictMono τ' := fun _ _ hij ↦ hτ_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hτ'_mem_b : ∀ j : Fin m, τ' j ∈ Ioc a b := fun j ↦ hτ_mem j.castSucc
      have hτ'_lt_t₀ : ∀ j : Fin m, τ' j < t₀ := fun j ↦ hτ_mono (Fin.castSucc_lt_last j)
      have hτ'_mem_t₀ : ∀ j : Fin m, τ' j ∈ Ioc a t₀ :=
        fun j ↦ ⟨(hτ'_mem_b j).1, (hτ'_lt_t₀ j).le⟩
      let x' : ℝ → E := fun s ↦ if s < t₀ then x s else
        x a + (∫ r in a..s, f_x r) + ∑ j : Fin m, if τ' j ≤ s then J_x' j else 0
      let y' : ℝ → E := fun s ↦ if s < t₀ then y s else
        y a + (∫ r in a..s, f_y r) + ∑ j : Fin m, if τ' j ≤ s then J_y' j else 0
      have hx'_eq : ∀ s ∈ Icc a t₀,
          x' s = x' a + (∫ r in a..s, f_x r) + ∑ j : Fin m, if τ' j ≤ s then J_x' j else 0 := by
        intro s hs
        have hxa : x' a = x a := by simp [x', ht₀.1]
        rw [hxa]
        by_cases hlt : s < t₀
        · have hs_b : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht₀.2⟩
          simp only [x', ite_eq_left hlt, hx_eq s hs_b]
          rw [Fin.sum_univ_castSucc, ite_eq_right (not_le.mpr hlt), add_zero]
        · simp [x', hlt]
      have hy'_eq : ∀ s ∈ Icc a t₀,
          y' s = y' a + (∫ r in a..s, f_y r) + ∑ j : Fin m, if τ' j ≤ s then J_y' j else 0 := by
        intro s hs
        have hya : y' a = y a := by simp [y', ht₀.1]
        rw [hya]
        by_cases hlt : s < t₀
        · have hs_b : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht₀.2⟩
          simp only [y', ite_eq_left hlt, hy_eq s hs_b]
          rw [Fin.sum_univ_castSucc, ite_eq_right (not_le.mpr hlt), add_zero]
        · simp [y', hlt]
      have hx'_int : IntegrableOn f_x (Icc a t₀) := hx_int.mono_set (Icc_subset_Icc_right ht₀.2)
      have hy'_int : IntegrableOn f_y (Icc a t₀) := hy_int.mono_set (Icc_subset_Icc_right ht₀.2)
      have hk'_int : IntegrableOn k (Icc a t₀) := hk_int.mono_set (Icc_subset_Icc_right ht₀.2)
      have hk'_nn : ∀ᵐ s ∂volume.restrict (Icc a t₀), 0 ≤ k s :=
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht₀.2) hk_nn
      have hδ'_int : IntegrableOn δ_drift (Icc a t₀) := hδ_int.mono_set (Icc_subset_Icc_right ht₀.2)
      have hδ'_nn : ∀ s ∈ Icc a t₀, 0 ≤ δ_drift s :=
        fun s hs ↦ hδ_nn s ⟨hs.1, hs.2.trans ht₀.2⟩
      have hdrift' : ∀ᵐ s ∂volume.restrict (Icc a t₀),
          ‖f_x s - f_y s‖ ≤ k s * ‖x' s - y' s‖ + δ_drift s := by
        have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
        have hae_ne : ∀ᵐ s ∂volume.restrict (Icc a t₀), s ≠ t₀ := by
          rw [ae_iff]
          exact measure_mono_null (fun s hs ↦ by simpa using hs) (measure_singleton t₀)
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hdrift, hae_ne,
          ae_restrict_mem measurableSet_Icc] with s hs hne hsIcc
        have hlt : s < t₀ := lt_of_le_of_ne hsIcc.2 hne
        simpa only [x', y', ite_eq_left hlt] using hs
      have hJ'_bd : ∀ j : Fin m, ‖J_x' j - J_y' j‖ ≤
          β' j * ‖(x' a + (∫ s in a..(τ' j), f_x s) + ∑ l : Fin m, if l < j then J_x' l else 0) -
            (y' a + (∫ s in a..(τ' j), f_y s) + ∑ l : Fin m, if l < j then J_y' l else 0)‖ +
            γ' j := by
        intro j
        have hxa : x' a = x a := by simp [x', ht₀.1]
        have hya : y' a = y a := by simp [y', ht₀.1]
        rw [hxa, hya]
        have hj := hJ_bd j.castSucc
        have hsum_x : (∑ l : Fin (m + 1), if l < j.castSucc then J_x l else 0) =
            ∑ l : Fin m, if l < j then J_x' l else 0 := by
          rw [Fin.sum_univ_castSucc, ite_eq_right (not_lt.mpr (Fin.le_last j.castSucc)), add_zero]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [Fin.castSucc_lt_castSucc_iff, J_x']
        have hsum_y : (∑ l : Fin (m + 1), if l < j.castSucc then J_y l else 0) =
            ∑ l : Fin m, if l < j then J_y' l else 0 := by
          rw [Fin.sum_univ_castSucc, ite_eq_right (not_lt.mpr (Fin.le_last j.castSucc)), add_zero]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [Fin.castSucc_lt_castSucc_iff, J_y']
        simpa only [hsum_x, hsum_y] using hj
      have ih_bound := norm_sub_le_of_jump_integral_eq ht₀.1.le hx'_int hy'_int hk'_int hk'_nn
        hδ'_int hδ'_nn hdrift' τ' hτ'_mono hτ'_mem_t₀ J_x' J_y' β' γ'
        (fun j ↦ hβ_nn j.castSucc) (fun j ↦ hγ_nn j.castSucc) hx'_eq hy'_eq hJ'_bd
      have hxa_eq : x' a = x a := by simp [x', ht₀.1]
      have hya_eq : y' a = y a := by simp [y', ht₀.1]
      by_cases hlt : t < t₀
      · have hres := ih_bound t ⟨ht.1, hlt.le⟩
        have hx't : x' t = x t := by simp [x', hlt]
        have hy't : y' t = y t := by simp [y', hlt]
        rw [hx't, hy't, hxa_eq, hya_eq] at hres
        rw [Fin.sum_univ_castSucc, ite_eq_right (not_le.mpr hlt), add_zero,
          Fin.prod_univ_castSucc, ite_eq_right (not_le.mpr hlt), mul_one]
        exact hres
      · have ht₀_le : t₀ ≤ t := not_lt.mp hlt
        have ht₀_mem : t₀ ∈ Icc a t₀ := ⟨ht₀.1.le, le_rfl⟩
        have hpre := ih_bound t₀ ht₀_mem
        rw [hxa_eq, hya_eq] at hpre
        have h_lt_sum_x : (∑ j : Fin m, if τ' j ≤ t₀ then J_x' j else 0) =
            ∑ l : Fin (m + 1), if l < Fin.last m then J_x l else 0 := by
          rw [Fin.sum_univ_castSucc, ite_eq_right (lt_irrefl _), add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.castSucc_lt_last, ↓reduceIte, (hτ'_lt_t₀ j).le, J_x']
        have h_lt_sum_y : (∑ j : Fin m, if τ' j ≤ t₀ then J_y' j else 0) =
            ∑ l : Fin (m + 1), if l < Fin.last m then J_y l else 0 := by
          rw [Fin.sum_univ_castSucc, ite_eq_right (lt_irrefl _), add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.castSucc_lt_last, ↓reduceIte, (hτ'_lt_t₀ j).le, J_y']
        have hx'_t₀ : x' t₀ = x a + (∫ s in a..t₀, f_x s) +
            ∑ l : Fin (m + 1), if l < Fin.last m then J_x l else 0 := by
          simp only [x', lt_irrefl, ↓reduceIte, h_lt_sum_x]
        have hy'_t₀ : y' t₀ = y a + (∫ s in a..t₀, f_y s) +
            ∑ l : Fin (m + 1), if l < Fin.last m then J_y l else 0 := by
          simp only [y', lt_irrefl, ↓reduceIte, h_lt_sum_y]
        have h_eq_t₀_x : x t₀ = (x' t₀) + J_x (Fin.last m) := by
          rw [hx_eq t₀ ⟨ht₀.1.le, ht₀.2⟩, hx'_t₀, Fin.sum_univ_castSucc, ite_eq_left le_rfl]
          have hsm : (∑ j : Fin m, if τ j.castSucc ≤ t₀ then J_x j.castSucc else 0) =
              ∑ l : Fin m, J_x l.castSucc :=
            Finset.sum_congr rfl fun j _ ↦ ite_eq_left (hτ'_lt_t₀ j).le
          have hsm2 : (∑ l : Fin (m + 1), if l < Fin.last m then J_x l else 0) =
              ∑ l : Fin m, J_x l.castSucc := by
            rw [Fin.sum_univ_castSucc, ite_eq_right (lt_irrefl _), add_zero]
            exact Finset.sum_congr rfl fun l _ ↦ ite_eq_left (Fin.castSucc_lt_last l)
          rw [hsm, hsm2]; abel
        have h_eq_t₀_y : y t₀ = (y' t₀) + J_y (Fin.last m) := by
          rw [hy_eq t₀ ⟨ht₀.1.le, ht₀.2⟩, hy'_t₀, Fin.sum_univ_castSucc, ite_eq_left le_rfl]
          have hsm : (∑ j : Fin m, if τ j.castSucc ≤ t₀ then J_y j.castSucc else 0) =
              ∑ l : Fin m, J_y l.castSucc :=
            Finset.sum_congr rfl fun j _ ↦ ite_eq_left (hτ'_lt_t₀ j).le
          have hsm2 : (∑ l : Fin (m + 1), if l < Fin.last m then J_y l else 0) =
              ∑ l : Fin m, J_y l.castSucc := by
            rw [Fin.sum_univ_castSucc, ite_eq_right (lt_irrefl _), add_zero]
            exact Finset.sum_congr rfl fun l _ ↦ ite_eq_left (Fin.castSucc_lt_last l)
          rw [hsm, hsm2]; abel
        have h_sum_γ_t₀ : (∑ j : Fin m, if τ' j ≤ t₀ then γ' j else 0) = ∑ j : Fin m, γ' j :=
          Finset.sum_congr rfl fun j _ ↦ ite_eq_left (hτ'_lt_t₀ j).le
        have h_prod_β_t₀ : (∏ j : Fin m, if τ' j ≤ t₀ then (1 + β' j) else 1) =
            ∏ j : Fin m, (1 + β' j) :=
          Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hτ'_lt_t₀ j).le
        rw [h_sum_γ_t₀, h_prod_β_t₀] at hpre
        have h_k_nonneg_t₀ : 0 ≤ ∫ s in a..t₀, k s := by
          rw [intervalIntegral.integral_of_le ht₀.1.le]
          refine setIntegral_nonneg_ae measurableSet_Ioc ?_
          exact (ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht₀.2)) hk_nn)
        have h_exp_ge1 : 1 ≤ Real.exp (∫ s in a..t₀, k s) := Real.one_le_exp h_k_nonneg_t₀
        have h_t₀_bd : ‖x t₀ - y t₀‖ ≤
            (‖x a - y a‖ + (∫ s in a..t₀, δ_drift s) + ∑ j : Fin (m + 1), γ j) *
              Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) := by
          have hsub : x t₀ - y t₀ = (x' t₀ - y' t₀) + (J_x (Fin.last m) - J_y (Fin.last m)) := by
            rw [h_eq_t₀_x, h_eq_t₀_y]; abel
          have hJ_last := hJ_bd (Fin.last m)
          rw [← hx'_t₀, ← hy'_t₀] at hJ_last
          have h1 : ‖x t₀ - y t₀‖ ≤
              (1 + β (Fin.last m)) * ‖x' t₀ - y' t₀‖ + γ (Fin.last m) := by
            calc ‖x t₀ - y t₀‖ ≤ ‖x' t₀ - y' t₀‖ + ‖J_x (Fin.last m) - J_y (Fin.last m)‖ := by
                  rw [hsub]; exact norm_add_le _ _
              _ ≤ ‖x' t₀ - y' t₀‖ + (β (Fin.last m) * ‖x' t₀ - y' t₀‖ + γ (Fin.last m)) := by
                  gcongr
              _ = (1 + β (Fin.last m)) * ‖x' t₀ - y' t₀‖ + γ (Fin.last m) := by ring
          have hprod_mul : (1 + β (Fin.last m)) * (∏ j : Fin m, (1 + β' j)) =
              ∏ j : Fin (m + 1), (1 + β j) := by
            rw [Fin.prod_univ_castSucc, mul_comm]
          have hsum_add : (∑ j : Fin m, γ' j) + γ (Fin.last m) = ∑ j : Fin (m + 1), γ j := by
            rw [Fin.sum_univ_castSucc]
          have hγ_le : γ (Fin.last m) ≤
              γ (Fin.last m) * Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) := by
            have h12 : 1 ≤ Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) :=
              one_le_mul_of_one_le_of_one_le h_exp_ge1
                (Finset.one_le_prod₀ fun j _ ↦ le_add_of_nonneg_right (hβ_nn j))
            calc γ (Fin.last m) = γ (Fin.last m) * 1 := (mul_one _).symm
              _ ≤ γ (Fin.last m) * (Real.exp (∫ s in a..t₀, k s) *
                    ∏ j : Fin (m + 1), (1 + β j)) :=
                  mul_le_mul_of_nonneg_left h12 (hγ_nn (Fin.last m))
              _ = _ := by ring
          calc ‖x t₀ - y t₀‖
              ≤ (1 + β (Fin.last m)) * ‖x' t₀ - y' t₀‖ + γ (Fin.last m) := h1
            _ ≤ (1 + β (Fin.last m)) *
                  ((‖x a - y a‖ + (∫ s in a..t₀, δ_drift s) + ∑ j : Fin m, γ' j) *
                    Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin m, (1 + β' j)) +
                  γ (Fin.last m) := by gcongr; linarith [hβ_nn (Fin.last m)]
            _ = (‖x a - y a‖ + (∫ s in a..t₀, δ_drift s) + ∑ j : Fin m, γ' j) *
                  Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) +
                  γ (Fin.last m) := by rw [← hprod_mul]; ring
            _ ≤ (‖x a - y a‖ + (∫ s in a..t₀, δ_drift s) + ∑ j : Fin m, γ' j) *
                  Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) +
                  γ (Fin.last m) * Real.exp (∫ s in a..t₀, k s) *
                    ∏ j : Fin (m + 1), (1 + β j) := by
                  gcongr
            _ = (‖x a - y a‖ + (∫ s in a..t₀, δ_drift s) + ∑ j : Fin (m + 1), γ j) *
                  Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) := by
                  rw [← hsum_add]; ring
        have hsub_t₀b : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1.le
        have hx_post : ∀ s ∈ Icc t₀ b,
            x s = x t₀ + (∫ r in t₀..s, f_x r) + ∑ _j : Fin 0, if False then (0 : E) else 0 := by
          intro s hs
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
          have hs_ab : s ∈ Icc a b := hsub_t₀b hs
          have h_all_x : ∀ r ∈ Icc t₀ b,
              (∑ j : Fin (m + 1), if τ j ≤ r then J_x j else 0) = ∑ j : Fin (m + 1), J_x j := by
            intro r hr
            refine Finset.sum_congr rfl fun j _ ↦ ite_eq_left ?_
            exact (hτ_mono.monotone (Fin.le_last j)).trans hr.1
          have hfx_i : IntervalIntegrable f_x volume a t₀ :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1.le).mpr hx'_int
          have hfx_i2 : IntervalIntegrable f_x volume t₀ s :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
              (hx_int.mono_set (Icc_subset_Icc ht₀.1.le hs.2))
          rw [hx_eq s hs_ab, hx_eq t₀ ⟨ht₀.1.le, ht₀.2⟩,
            h_all_x s hs, h_all_x t₀ ⟨le_rfl, ht₀.2⟩,
            ← intervalIntegral.integral_add_adjacent_intervals hfx_i hfx_i2]
          abel
        have hy_post : ∀ s ∈ Icc t₀ b,
            y s = y t₀ + (∫ r in t₀..s, f_y r) + ∑ _j : Fin 0, if False then (0 : E) else 0 := by
          intro s hs
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
          have hs_ab : s ∈ Icc a b := hsub_t₀b hs
          have h_all_y : ∀ r ∈ Icc t₀ b,
              (∑ j : Fin (m + 1), if τ j ≤ r then J_y j else 0) = ∑ j : Fin (m + 1), J_y j := by
            intro r hr
            refine Finset.sum_congr rfl fun j _ ↦ ite_eq_left ?_
            exact (hτ_mono.monotone (Fin.le_last j)).trans hr.1
          have hfy_i : IntervalIntegrable f_y volume a t₀ :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1.le).mpr hy'_int
          have hfy_i2 : IntervalIntegrable f_y volume t₀ s :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
              (hy_int.mono_set (Icc_subset_Icc ht₀.1.le hs.2))
          rw [hy_eq s hs_ab, hy_eq t₀ ⟨ht₀.1.le, ht₀.2⟩,
            h_all_y s hs, h_all_y t₀ ⟨le_rfl, ht₀.2⟩,
            ← intervalIntegral.integral_add_adjacent_intervals hfy_i hfy_i2]
          abel
        have hpost := norm_sub_le_of_jump_integral_eq ht₀.2 (hx_int.mono_set hsub_t₀b)
          (hy_int.mono_set hsub_t₀b) (hk_int.mono_set hsub_t₀b)
          (ae_restrict_of_ae_restrict_of_subset hsub_t₀b hk_nn)
          (hδ_int.mono_set hsub_t₀b) (fun s hs ↦ hδ_nn s (hsub_t₀b hs))
          (ae_restrict_of_ae_restrict_of_subset hsub_t₀b hdrift)
          Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
          (fun i ↦ i.elim0) (fun i ↦ i.elim0) hx_post hy_post (fun i ↦ i.elim0)
          t ⟨ht₀_le, ht.2⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.prod_empty, mul_one]
          at hpost
        have h_all_sum_γ : (∑ j : Fin (m + 1), if τ j ≤ t then γ j else 0) =
            ∑ j : Fin (m + 1), γ j :=
          Finset.sum_congr rfl fun j _ ↦
            ite_eq_left ((hτ_mono.monotone (Fin.le_last j)).trans ht₀_le)
        have h_all_prod_β : (∏ j : Fin (m + 1), if τ j ≤ t then (1 + β j) else 1) =
            ∏ j : Fin (m + 1), (1 + β j) :=
          Finset.prod_congr rfl fun j _ ↦
            ite_eq_left ((hτ_mono.monotone (Fin.le_last j)).trans ht₀_le)
        rw [h_all_sum_γ, h_all_prod_β]
        have hδ_add : (∫ s in a..t₀, δ_drift s) + ∫ s in t₀..t, δ_drift s =
            ∫ s in a..t, δ_drift s :=
          intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1.le).mpr hδ'_int)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_le).mpr
              (hδ_int.mono_set (Icc_subset_Icc ht₀.1.le ht.2)))
        have hk_add : (∫ s in a..t₀, k s) + ∫ s in t₀..t, k s = ∫ s in a..t, k s :=
          intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1.le).mpr hk'_int)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_le).mpr
              (hk_int.mono_set (Icc_subset_Icc ht₀.1.le ht.2)))
        have hδ_t₀t_nn : 0 ≤ ∫ s in t₀..t, δ_drift s :=
          intervalIntegral.integral_nonneg ht₀_le fun s hs ↦
            hδ_nn s ⟨ht₀.1.le.trans hs.1, hs.2.trans ht.2⟩
        have h_mul_ge1 : 1 ≤ Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) :=
          one_le_mul_of_one_le_of_one_le h_exp_ge1
            (Finset.one_le_prod₀ fun j _ ↦ le_add_of_nonneg_right (hβ_nn j))
        have hδ_le_mul : ∫ s in t₀..t, δ_drift s ≤
            (∫ s in t₀..t, δ_drift s) *
              Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) := by
          calc ∫ s in t₀..t, δ_drift s = (∫ s in t₀..t, δ_drift s) * 1 := (mul_one _).symm
            _ ≤ (∫ s in t₀..t, δ_drift s) *
                  (Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j)) :=
                mul_le_mul_of_nonneg_left h_mul_ge1 hδ_t₀t_nn
            _ = _ := by ring
        calc ‖x t - y t‖
            ≤ (‖x t₀ - y t₀‖ + ∫ s in t₀..t, δ_drift s) * Real.exp (∫ s in t₀..t, k s) := hpost
          _ ≤ ((‖x a - y a‖ + (∫ s in a..t₀, δ_drift s) + ∑ j : Fin (m + 1), γ j) *
                  Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j) +
                (∫ s in t₀..t, δ_drift s) *
                  Real.exp (∫ s in a..t₀, k s) * ∏ j : Fin (m + 1), (1 + β j)) *
                Real.exp (∫ s in t₀..t, k s) := by gcongr
          _ = (‖x a - y a‖ + ((∫ s in a..t₀, δ_drift s) + ∫ s in t₀..t, δ_drift s) +
                  ∑ j : Fin (m + 1), γ j) *
                (Real.exp (∫ s in a..t₀, k s) * Real.exp (∫ s in t₀..t, k s)) *
                ∏ j : Fin (m + 1), (1 + β j) := by ring
          _ = (‖x a - y a‖ + (∫ s in a..t, δ_drift s) + ∑ j : Fin (m + 1), γ j) *
                Real.exp (∫ s in a..t, k s) * ∏ j : Fin (m + 1), (1 + β j) := by
                rw [hδ_add, ← Real.exp_add, hk_add]

end JumpIntegralStability

section PiecewiseJumpLinearODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Recursive Carathéodory solution on `[a, b]` to the piecewise linear jump-ODE
`x t = x₀ + ∫ s in a..t, A s (x s) + ∑_{τ_k ≤ t} B_k (x (τ_k -))` for sorted jump times
`τ : Fin m → ℝ` in `(a, b]`. -/
noncomputable def piecewiseJumpLinearSol
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    ∀ {m : ℕ} (τ : Fin m → ℝ), StrictMono τ → (∀ k, τ k ∈ Ioc a b) →
      (Fin m → E →L[ℝ] E) → E → ℝ → E
  | 0, _, _, _, _, x₀, t =>
      (isCaratheodoryLipschitzOn_linear_sub le_rfl hab le_rfl hA hAnorm).forwardSol x₀ t
  | m + 1, τ, hτ_mono, hτ_mem, B, x₀, t =>
      let τ' : Fin m → ℝ := fun k ↦ τ k.castSucc
      let B' : Fin m → E →L[ℝ] E := fun k ↦ B k.castSucc
      let xPre := piecewiseJumpLinearSol hab hA hAnorm τ'
        (fun _ _ hij ↦ hτ_mono (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (fun k ↦ hτ_mem k.castSucc) B' x₀
      let t₀ : ℝ := τ (Fin.last m)
      let ht₀ : t₀ ∈ Ioc a b := hτ_mem (Fin.last m)
      let y₀ : E := xPre t₀ + B (Fin.last m) (xPre t₀)
      if t < t₀ then xPre t
      else (isCaratheodoryLipschitzOn_linear_sub ht₀.1.le ht₀.2 le_rfl hA hAnorm).forwardSol y₀ t

/-- The piecewise jump-ODE solution agrees with the prefix solution strictly before the final
jump time. -/
theorem piecewiseJumpLinearSol_succ_of_lt
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    {m : ℕ} {τ : Fin (m + 1) → ℝ} (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Ioc a b)
    (B : Fin (m + 1) → E →L[ℝ] E) (x₀ : E) {t : ℝ} (ht : t < τ (Fin.last m)) :
    piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀ t =
      piecewiseJumpLinearSol hab hA hAnorm (fun k : Fin m ↦ τ k.castSucc)
        (fun _ _ hij ↦ hτ_mono (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (fun k ↦ hτ_mem k.castSucc) (fun k : Fin m ↦ B k.castSucc) x₀ t := by
  simp only [piecewiseJumpLinearSol, ite_eq_left ht]

/-- At the initial time `a`, `piecewiseJumpLinearSol` equals `x₀`. -/
@[simp, grind =]
theorem piecewiseJumpLinearSol_initial
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    ∀ {m : ℕ} (τ : Fin m → ℝ) (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Ioc a b)
      (B : Fin m → E →L[ℝ] E) (x₀ : E),
      piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀ a = x₀
  | 0, _, _, _, _, x₀ =>
      (isCaratheodoryLipschitzOn_linear_sub le_rfl hab le_rfl hA hAnorm).forwardSol_initial x₀
  | m + 1, τ, hτ_mono, hτ_mem, B, x₀ => by
      rw [piecewiseJumpLinearSol_succ_of_lt hab hA hAnorm hτ_mono hτ_mem B x₀
        (hτ_mem (Fin.last m)).1]
      exact piecewiseJumpLinearSol_initial hab hA hAnorm _ _ _ _ x₀

/-- Left-hand jump pre-value $x(\tau_k-)$ of `piecewiseJumpLinearSol` at each jump index
`k : Fin m`. -/
noncomputable def piecewiseJumpLinearLeftVal
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    ∀ {m : ℕ} (τ : Fin m → ℝ), StrictMono τ → (∀ k, τ k ∈ Ioc a b) →
      (Fin m → E →L[ℝ] E) → E → Fin m → E
  | 0, _, _, _, _, _, k => k.elim0
  | m + 1, τ, hτ_mono, hτ_mem, B, x₀, k =>
      let τ' : Fin m → ℝ := fun j ↦ τ j.castSucc
      let B' : Fin m → E →L[ℝ] E := fun j ↦ B j.castSucc
      let hτ'_mono : StrictMono τ' := fun _ _ hij ↦ hτ_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
      let hτ'_mem : ∀ j, τ' j ∈ Ioc a b := fun j ↦ hτ_mem j.castSucc
      k.lastCases
        (piecewiseJumpLinearSol hab hA hAnorm τ' hτ'_mono hτ'_mem B' x₀ (τ (Fin.last m)))
        (piecewiseJumpLinearLeftVal hab hA hAnorm τ' hτ'_mono hτ'_mem B' x₀)

/-- Integral jump equation, measurable regularity, and left-limit pre-value identity for
`piecewiseJumpLinearSol` on `[a, b]`. -/
theorem piecewiseJumpLinearSol_eq_add_intervalIntegral
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    ∀ {m : ℕ} (τ : Fin m → ℝ) (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Ioc a b)
      (B : Fin m → E →L[ℝ] E) (x₀ : E),
      let x := piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀
      let xL := piecewiseJumpLinearLeftVal hab hA hAnorm τ hτ_mono hτ_mem B x₀
      AEStronglyMeasurable x (volume.restrict (Icc a b)) ∧
      IntegrableOn (fun t ↦ A t (x t)) (Icc a b) ∧
      (∀ t ∈ Icc a b, x t = x₀ + (∫ s in a..t, A s (x s)) +
        ∑ k : Fin m, if τ k ≤ t then B k (xL k) else 0) ∧
      (∀ k : Fin m, xL k = x₀ + (∫ s in a..(τ k), A s (x s)) +
        ∑ l : Fin m, if l < k then B l (xL l) else 0)
  | 0, _, _, _, _, x₀ => by
      have hf := isCaratheodoryLipschitzOn_linear_sub le_rfl hab le_rfl hA hAnorm
      refine ⟨(hf.continuousOn_forwardSol x₀).aestronglyMeasurable measurableSet_Icc,
        ?_, fun t ht ↦ ?_, fun k ↦ k.elim0⟩
      · simpa only [piecewiseJumpLinearSol] using
          hf.integrableOn_comp (hf.continuousOn_forwardSol x₀)
      · simpa only [piecewiseJumpLinearSol, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using
          hf.forwardSol_eq_add_intervalIntegral x₀ t ht
  | m + 1, τ, hτ_mono, hτ_mem, B, x₀ => by
      let τ' : Fin m → ℝ := fun k ↦ τ k.castSucc
      let B' : Fin m → E →L[ℝ] E := fun k ↦ B k.castSucc
      let hτ'_mono : StrictMono τ' := fun _ _ hij ↦ hτ_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
      let hτ'_mem : ∀ k, τ' k ∈ Ioc a b := fun k ↦ hτ_mem k.castSucc
      let xPre := piecewiseJumpLinearSol hab hA hAnorm τ' hτ'_mono hτ'_mem B' x₀
      let xPreL := piecewiseJumpLinearLeftVal hab hA hAnorm τ' hτ'_mono hτ'_mem B' x₀
      obtain ⟨hxPre_meas, hxPre_int, hxPre_eq, hxPreL_eq⟩ :=
        piecewiseJumpLinearSol_eq_add_intervalIntegral hab hA hAnorm τ' hτ'_mono hτ'_mem B' x₀
      let t₀ : ℝ := τ (Fin.last m)
      have ht₀ : t₀ ∈ Ioc a b := hτ_mem (Fin.last m)
      let y₀ : E := xPre t₀ + B (Fin.last m) (xPre t₀)
      let hfLast := isCaratheodoryLipschitzOn_linear_sub ht₀.1.le ht₀.2 le_rfl hA hAnorm
      let xPost := hfLast.forwardSol y₀
      let x := piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀
      let xL := piecewiseJumpLinearLeftVal hab hA hAnorm τ hτ_mono hτ_mem B x₀
      have hx_eq_split : ∀ t, x t = if t < t₀ then xPre t else xPost t := fun _ ↦ rfl
      have hxPost_cont : ContinuousOn xPost (Icc t₀ b) := hfLast.continuousOn_forwardSol y₀
      have hxPost_int : IntegrableOn (fun t ↦ A t (xPost t)) (Icc t₀ b) :=
        hfLast.integrableOn_comp hxPost_cont
      have hx_meas : AEStronglyMeasurable x (volume.restrict (Icc a b)) := by
        have hxPost_meas : AEStronglyMeasurable xPost (volume.restrict (Icc t₀ b)) :=
          hxPost_cont.aestronglyMeasurable measurableSet_Icc
        have hx_ind : x = (Iio t₀).indicator xPre + (Ici t₀).indicator xPost := by
          ext t
          by_cases hlt : t < t₀
          · simp [hx_eq_split t, hlt, not_le.mpr hlt]
          · simp [hx_eq_split t, hlt, not_lt.mp hlt]
        rw [hx_ind]
        refine (hxPre_meas.indicator measurableSet_Iio).add ?_
        have hset : Icc a b ∩ Ici t₀ = Icc t₀ b := by
          ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht₀.1.le.trans h1, h2⟩, h1⟩⟩
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici, inter_comm, hset]
        exact hxPost_meas
      have hx_int : IntegrableOn (fun t ↦ A t (x t)) (Icc a b) := by
        have hIco : IntegrableOn (fun t ↦ A t (x t)) (Ico a t₀) := by
          refine (hxPre_int.mono_set
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₀.2))).congr_fun
            (fun t ht ↦ ?_) measurableSet_Ico
          rw [hx_eq_split t, ite_eq_left ht.2]
        have hIcc : IntegrableOn (fun t ↦ A t (x t)) (Icc t₀ b) := by
          refine hxPost_int.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
          rw [hx_eq_split t, ite_eq_right (not_lt.mpr ht.1)]
        have hunion : Ico a t₀ ∪ Icc t₀ b = Icc a b := Ico_union_Icc_eq_Icc ht₀.1.le ht₀.2
        rw [← hunion]
        exact hIco.union hIcc
      have h_int_congr : ∀ t ∈ Icc a t₀,
          (∫ s in a..t, A s (x s)) = ∫ s in a..t, A s (xPre s) := by
        intro t ht
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ s : ℝ, s ≠ t₀ := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with s hs_ne hs_uIoc
        rw [uIoc_of_le ht.1] at hs_uIoc
        have hlt : s < t₀ := lt_of_le_of_ne (hs_uIoc.2.trans ht.2) hs_ne
        rw [hx_eq_split s, ite_eq_left hlt]
      have hxL_eq : ∀ k : Fin (m + 1),
          xL k = x₀ + (∫ s in a..(τ k), A s (x s)) +
            ∑ l : Fin (m + 1), if l < k then B l (xL l) else 0 := by
        intro k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · have hxPre_t₀ : xPre t₀ = x₀ + (∫ s in a..t₀, A s (xPre s)) +
              ∑ l : Fin m, if τ' l ≤ t₀ then B' l (xPreL l) else 0 :=
            hxPre_eq t₀ ⟨ht₀.1.le, ht₀.2⟩
          dsimp only [xL, piecewiseJumpLinearLeftVal]
          rw [Fin.lastCases_last]
          change xPre t₀ = _
          rw [hxPre_t₀, h_int_congr t₀ ⟨ht₀.1.le, le_rfl⟩,
            Fin.sum_univ_castSucc, ite_eq_right (lt_irrefl _), add_zero]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hlt_l : τ' l < t₀ := hτ_mono (Fin.castSucc_lt_last l)
          simp only [Fin.castSucc_lt_last, ↓reduceIte, hlt_l.le, B', Fin.lastCases_castSucc]
          rfl
        · have hj : xPreL j = x₀ + (∫ s in a..(τ' j), A s (xPre s)) +
              ∑ l : Fin m, if l < j then B' l (xPreL l) else 0 := hxPreL_eq j
          have hτj_le_t₀ : τ' j ≤ t₀ := (hτ_mono (Fin.castSucc_lt_last j)).le
          have hj_int := h_int_congr (τ' j) ⟨(hτ'_mem j).1.le, hτj_le_t₀⟩
          dsimp only [xL, piecewiseJumpLinearLeftVal]
          rw [Fin.lastCases_castSucc]
          change xPreL j = _
          rw [hj, ← hj_int, Fin.sum_univ_castSucc,
            ite_eq_right (not_lt.mpr (Fin.le_last j.castSucc)), add_zero]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Fin.castSucc_lt_castSucc_iff, B', Fin.lastCases_castSucc]
          rfl
      have hx_eq : ∀ t ∈ Icc a b, x t = x₀ + (∫ s in a..t, A s (x s)) +
          ∑ k : Fin (m + 1), if τ k ≤ t then B k (xL k) else 0 := by
        intro t ht
        by_cases hlt : t < t₀
        · have hxPre_t : xPre t = x₀ + (∫ s in a..t, A s (xPre s)) +
              ∑ k : Fin m, if τ' k ≤ t then B' k (xPreL k) else 0 := hxPre_eq t ht
          rw [hx_eq_split t, ite_eq_left hlt, hxPre_t, h_int_congr t ⟨ht.1, hlt.le⟩,
            Fin.sum_univ_castSucc, ite_eq_right (not_le.mpr hlt), add_zero]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [B', xL, piecewiseJumpLinearLeftVal, Fin.lastCases_castSucc]
          rfl
        · have ht₀_le : t₀ ≤ t := not_lt.mp hlt
          have hxPost_eq := hfLast.forwardSol_eq_add_intervalIntegral y₀ t ⟨ht₀_le, ht.2⟩
          have hxt_eq : x t = xPost t := by rw [hx_eq_split t, ite_eq_right hlt]
          have h_post_int : (∫ s in t₀..t, A s (xPost s)) = ∫ s in t₀..t, A s (x s) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le ht₀_le] at hs
            rw [hx_eq_split s, ite_eq_right (not_lt.mpr hs.1)]
          have hxPre_t₀_eq : xPre t₀ = x₀ + (∫ s in a..t₀, A s (x s)) +
              ∑ k : Fin m, B' k (xPreL k) := by
            have hxPre_t₀ : xPre t₀ = x₀ + (∫ s in a..t₀, A s (xPre s)) +
                ∑ k : Fin m, if τ' k ≤ t₀ then B' k (xPreL k) else 0 :=
              hxPre_eq t₀ ⟨ht₀.1.le, ht₀.2⟩
            rw [hxPre_t₀, h_int_congr t₀ ⟨ht₀.1.le, le_rfl⟩]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ ite_eq_left (hτ_mono (Fin.castSucc_lt_last k)).le
          have hsum_all : (∑ k : Fin (m + 1), if τ k ≤ t then B k (xL k) else 0) =
              (∑ k : Fin m, B' k (xPreL k)) + B (Fin.last m) (xPre t₀) := by
            rw [Fin.sum_univ_castSucc, ite_eq_left ht₀_le]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hτk_le : τ k.castSucc ≤ t :=
                (hτ_mono (Fin.castSucc_lt_last k)).le.trans ht₀_le
              simp only [hτk_le, ↓reduceIte, B', xL, piecewiseJumpLinearLeftVal,
                Fin.lastCases_castSucc]
              rfl
            · simp [xL, piecewiseJumpLinearLeftVal]; rfl
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1.le).mpr
              (hx_int.mono_set (Icc_subset_Icc_right ht₀.2)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_le).mpr
              (hx_int.mono_set (Icc_subset_Icc ht₀.1.le ht.2)))
          rw [hxt_eq]
          dsimp only [xPost]
          rw [hxPost_eq, h_post_int, hsum_all]
          dsimp only [y₀]
          rw [hxPre_t₀_eq, ← hadj]
          abel
      exact ⟨hx_meas, hx_int, hx_eq, hxL_eq⟩

omit [CompleteSpace E] in
private lemma tendsto_of_jump_integral_eq {a b : ℝ} {x f_x : ℝ → E}
    {m : ℕ} {τ : Fin m → ℝ} (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Ioc a b)
    (J_x : Fin m → E) (hx_int : IntegrableOn f_x (Icc a b))
    (hx_eq : ∀ t ∈ Icc a b,
      x t = x a + (∫ s in a..t, f_x s) + ∑ k : Fin m, if τ k ≤ t then J_x k else 0)
    (k : Fin m) :
    Tendsto x (𝓝[<] τ k)
      (𝓝 (x a + (∫ s in a..(τ k), f_x s) + ∑ l : Fin m, if l < k then J_x l else 0)) := by
  have hab : a ≤ b := (hτ_mem k).1.le.trans (hτ_mem k).2
  let p : ℝ → E := fun s ↦ x a + (∫ r in a..s, f_x r) +
    ∑ l : Fin m, if l < k then J_x l else 0
  have hp_cont : ContinuousOn p (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hx_int)
    rw [uIcc_of_le hab] at hprim
    exact (continuousOn_const.add hprim).add continuousOn_const
  let c : ℝ := if hk0 : (k : ℕ) = 0 then a else τ ⟨(k : ℕ) - 1, by omega⟩
  have hck : c < τ k := by
    by_cases hk0 : (k : ℕ) = 0
    · simp only [c, dite_eq_left hk0]; exact (hτ_mem k).1
    · simp only [c, dite_eq_right hk0]
      exact hτ_mono (Fin.mk_lt_mk.mpr (by omega))
  have hc_ge : a ≤ c := by
    by_cases hk0 : (k : ℕ) = 0
    · simp only [c, dite_eq_left hk0]; rfl
    · simp only [c, dite_eq_right hk0]; exact (hτ_mem _).1.le
  have hIoo_mem : Ioo c (τ k) ∈ 𝓝[<] τ k := Ioo_mem_nhdsLT hck
  have hev : p =ᶠ[𝓝[<] τ k] x := by
    filter_upwards [hIoo_mem] with s hs
    have hs_Icc : s ∈ Icc a b := ⟨hc_ge.trans hs.1.le, hs.2.le.trans (hτ_mem k).2⟩
    rw [hx_eq s hs_Icc]
    dsimp only [p]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlk : l < k
    · have hτl : τ l ≤ s := by
        by_cases hk0 : (k : ℕ) = 0
        · exfalso; exact absurd hlk (by rw [Fin.lt_def, hk0]; exact Nat.not_lt_zero _)
        · have hl_le : (l : ℕ) ≤ (k : ℕ) - 1 := by rw [Fin.lt_def] at hlk; omega
          have hc_eq : c = τ ⟨(k : ℕ) - 1, by omega⟩ := dite_eq_right hk0
          have h1 : τ l ≤ τ ⟨(k : ℕ) - 1, by omega⟩ :=
            hτ_mono.monotone (Fin.mk_le_mk.mpr hl_le)
          exact h1.trans (hc_eq ▸ hs.1.le)
      simp [hlk, hτl]
    · have hτl : ¬ τ l ≤ s := not_le.mpr (hs.2.trans_le (hτ_mono.monotone (not_lt.mp hlk)))
      simp [hlk, hτl]
  have hp_tend : Tendsto p (𝓝[<] τ k) (𝓝 (p (τ k))) := by
    have hcontWithin := hp_cont (τ k) ⟨(hτ_mem k).1.le, (hτ_mem k).2⟩
    have h_sub : 𝓝[<] τ k ≤ 𝓝[Icc a b] τ k :=
      nhdsWithin_le_iff.mpr (mem_of_superset hIoo_mem fun s hs ↦
        ⟨hc_ge.trans hs.1.le, hs.2.le.trans (hτ_mem k).2⟩)
    exact hcontWithin.tendsto.mono_left h_sub
  exact hp_tend.congr' hev

/-- At each jump time `τ k`, `piecewiseJumpLinearSol` has left limit equal to
`piecewiseJumpLinearLeftVal`. -/
theorem tendsto_nhdsLT_piecewiseJumpLinearSol
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    {m : ℕ} (τ : Fin m → ℝ) (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Ioc a b)
    (B : Fin m → E →L[ℝ] E) (x₀ : E) (k : Fin m) :
    Tendsto (piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀)
      (𝓝[<] τ k) (𝓝 (piecewiseJumpLinearLeftVal hab hA hAnorm τ hτ_mono hτ_mem B x₀ k)) := by
  let x := piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀
  let xL := piecewiseJumpLinearLeftVal hab hA hAnorm τ hτ_mono hτ_mem B x₀
  obtain ⟨_, hx_int, hx_eq, hxL_eq⟩ :=
    piecewiseJumpLinearSol_eq_add_intervalIntegral hab hA hAnorm τ hτ_mono hτ_mem B x₀
  have hxa : x a = x₀ := piecewiseJumpLinearSol_initial hab hA hAnorm τ hτ_mono hτ_mem B x₀
  change Tendsto x (𝓝[<] τ k) (𝓝 (xL k))
  rw [show xL k = x₀ + (∫ s in a..(τ k), A s (x s)) +
    ∑ l : Fin m, if l < k then B l (xL l) else 0 from hxL_eq k, ← hxa]
  exact tendsto_of_jump_integral_eq (x := x) hτ_mono hτ_mem (fun l ↦ B l (xL l)) hx_int
    (fun t ht ↦ by rw [hxa]; exact hx_eq t ht) k

/-- **Uniqueness of piecewise Carathéodory linear jump-ODE solutions** from explicit left limits:
if `y` satisfies the integral jump equation on `Icc a b` with left-hand limits `yL k` at each
`τ k`, then `y` agrees with `piecewiseJumpLinearSol` on `Icc a b`. -/
theorem eqOn_piecewiseJumpLinearSol_of_eq
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    {m : ℕ} {τ : Fin m → ℝ} (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Ioc a b)
    (B : Fin m → E →L[ℝ] E) (x₀ : E) {y : ℝ → E} {yL : Fin m → E}
    (hy_int : IntegrableOn (fun t ↦ A t (y t)) (Icc a b))
    (hy_lim : ∀ k : Fin m, Tendsto y (𝓝[<] τ k) (𝓝 (yL k)))
    (hy_eq : ∀ t ∈ Icc a b, y t = x₀ + (∫ s in a..t, A s (y s)) +
      ∑ k : Fin m, if τ k ≤ t then B k (yL k) else 0) :
    EqOn y (piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀) (Icc a b) := by
  obtain ⟨_, hx_int, hx_eq, hxL_eq⟩ :=
    piecewiseJumpLinearSol_eq_add_intervalIntegral hab hA hAnorm τ hτ_mono hτ_mem B x₀
  let x := piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀
  let xL := piecewiseJumpLinearLeftVal hab hA hAnorm τ hτ_mono hτ_mem B x₀
  have hya : y a = x₀ := by
    have h_init := hy_eq a (left_mem_Icc.mpr hab)
    simp only [intervalIntegral.integral_same, add_zero] at h_init
    rw [h_init, add_eq_left]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (not_le.mpr (hτ_mem k).1)
  have hxa : x a = x₀ := piecewiseJumpLinearSol_initial hab hA hAnorm τ hτ_mono hτ_mem B x₀
  have hyL_eq : ∀ k : Fin m,
      yL k = y a + (∫ s in a..(τ k), A s (y s)) + ∑ l : Fin m, if l < k then B l (yL l) else 0 := by
    intro k
    have ht_lim := tendsto_of_jump_integral_eq (x := y) hτ_mono hτ_mem (fun l ↦ B l (yL l)) hy_int
      (fun t ht ↦ by rw [hya]; exact hy_eq t ht) k
    exact tendsto_nhds_unique (hy_lim k) ht_lim
  have hbound := norm_sub_le_of_jump_integral_eq (x := y) (y := x) (f_x := fun t ↦ A t (y t))
    (f_y := fun t ↦ A t (x t)) (k := fun t ↦ ‖A t‖) (δ_drift := fun _ ↦ 0) hab hy_int hx_int
    hAnorm (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrableOn_zero) (fun _ _ ↦ le_rfl)
    (Eventually.of_forall fun t ↦ by
      rw [← map_sub, add_zero]; exact (A t).le_opNorm (y t - x t))
    τ hτ_mono hτ_mem (fun k ↦ B k (yL k)) (fun k ↦ B k (xL k)) (fun k ↦ ‖B k‖) (fun _ ↦ 0)
    (fun k ↦ norm_nonneg _) (fun _ ↦ le_rfl)
    (fun t ht ↦ by rw [hya]; exact hy_eq t ht)
    (fun t ht ↦ by rw [hxa]; exact hx_eq t ht)
    (fun k ↦ by
      rw [← map_sub, add_zero, ← hyL_eq k, hxa, ← hxL_eq k]
      exact (B k).le_opNorm (yL k - xL k))
  intro t ht
  have hbt := hbound t ht
  simp only [hya, hxa, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    Finset.sum_const_zero, ite_self, zero_mul] at hbt
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbt)

/-- **A priori pathwise jump-product norm bound for `piecewiseJumpLinearSol`**:
`‖x t‖ ≤ ‖x₀‖ * exp (∫ a..t, ‖A‖) * ∏_{τ_k ≤ t} (1 + ‖B_k‖)` for all `t ∈ Icc a b`. -/
theorem norm_piecewiseJumpLinearSol_le
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    {m : ℕ} (τ : Fin m → ℝ) (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Ioc a b)
    (B : Fin m → E →L[ℝ] E) (x₀ : E) :
    ∀ t ∈ Icc a b,
      ‖piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀ t‖ ≤
        ‖x₀‖ * Real.exp (∫ s in a..t, ‖A s‖) *
          ∏ k : Fin m, if τ k ≤ t then (1 + ‖B k‖) else 1 := by
  obtain ⟨_, hx_int, hx_eq, hxL_eq⟩ :=
    piecewiseJumpLinearSol_eq_add_intervalIntegral hab hA hAnorm τ hτ_mono hτ_mem B x₀
  let x := piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀
  let xL := piecewiseJumpLinearLeftVal hab hA hAnorm τ hτ_mono hτ_mem B x₀
  have hxa : x a = x₀ := piecewiseJumpLinearSol_initial hab hA hAnorm τ hτ_mono hτ_mem B x₀
  have hbound := norm_sub_le_of_jump_integral_eq (x := x) (y := fun _ ↦ (0 : E))
    (f_x := fun t ↦ A t (x t)) (f_y := fun _ ↦ (0 : E))
    (k := fun t ↦ ‖A t‖) (δ_drift := fun _ ↦ 0) hab hx_int integrableOn_zero
    hAnorm (Eventually.of_forall fun _ ↦ norm_nonneg _) integrableOn_zero (fun _ _ ↦ le_rfl)
    (Eventually.of_forall fun t ↦ by
      simp only [sub_zero, add_zero]; exact (A t).le_opNorm (x t))
    τ hτ_mono hτ_mem (fun k ↦ B k (xL k)) (fun _ ↦ 0) (fun k ↦ ‖B k‖) (fun _ ↦ 0)
    (fun k ↦ norm_nonneg _) (fun _ ↦ le_rfl)
    (fun t ht ↦ by rw [hxa]; exact hx_eq t ht)
    (fun _ _ ↦ by
      simp only [intervalIntegral.integral_zero, Finset.sum_const_zero, ite_self, add_zero])
    (fun k ↦ by
      simp only [intervalIntegral.integral_zero, Finset.sum_const_zero, ite_self, add_zero,
        sub_zero]
      rw [hxa, ← hxL_eq k]
      exact (B k).le_opNorm (xL k))
  intro t ht
  simpa only [sub_zero, hxa, intervalIntegral.integral_zero, add_zero,
    Finset.sum_const_zero, ite_self] using hbound t ht

/-- **Global Metzler positivity preservation for piecewise Carathéodory linear jump-ODEs**:
if $A(t)$ is a.e. Metzler on $[a, b]$, every jump multiplier $I + B_k$ maps the nonnegative orthant
into itself, and $x_0$ lies in the nonnegative orthant, then
`piecewiseJumpLinearSol ... t i ≥ 0` for all $t \in [a, b]$ and all coordinates $i$. -/
theorem piecewiseJumpLinearSol_mem_nonnegOrthant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hMetz : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ i j : ι, i ≠ j → 0 ≤ (A t (EuclideanSpace.single j (1 : ℝ))) i) :
    ∀ {m : ℕ} (τ : Fin m → ℝ) (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Ioc a b)
      (B : Fin m → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (∀ k (y : EuclideanSpace ℝ ι), (∀ i, 0 ≤ y i) → ∀ i, 0 ≤ (y + B k y) i) →
      ∀ (x₀ : EuclideanSpace ℝ ι), (∀ i, 0 ≤ x₀ i) →
      ∀ t ∈ Icc a b, ∀ i,
        0 ≤ piecewiseJumpLinearSol hab hA hAnorm τ hτ_mono hτ_mem B x₀ t i
  | 0, _, _, _, _, _, x₀, hx₀, t, ht, i => by
      have hf := isCaratheodoryLipschitzOn_linear_sub le_rfl hab le_rfl hA hAnorm
      have hx_cont := hf.continuousOn_forwardSol x₀
      have hx_int : IntegrableOn (fun s ↦ A s (hf.forwardSol x₀ s)) (Icc a b) := by
        simpa only using hf.integrableOn_comp hx_cont
      have hx_sol : ∀ s ∈ Icc a b, hf.forwardSol x₀ s =
          hf.forwardSol x₀ a + ∫ r in a..s, A r (hf.forwardSol x₀ r) := fun s hs ↦ by
        rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₀ s hs
      exact mem_nonnegOrthant_of_caratheodory_metzler hab hx_int hAnorm hMetz hx_sol
        (fun j ↦ by rw [hf.forwardSol_initial]; exact hx₀ j) t ht i
  | m + 1, τ, hτ_mono, hτ_mem, B, hB, x₀, hx₀, t, ht, i => by
      let τ' : Fin m → ℝ := fun k ↦ τ k.castSucc
      let B' : Fin m → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := fun k ↦ B k.castSucc
      let hτ'_mono : StrictMono τ' := fun _ _ hij ↦ hτ_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
      let hτ'_mem : ∀ k, τ' k ∈ Ioc a b := fun k ↦ hτ_mem k.castSucc
      have ih := piecewiseJumpLinearSol_mem_nonnegOrthant hab hA hAnorm hMetz τ' hτ'_mono hτ'_mem B'
        (fun k ↦ hB k.castSucc) x₀ hx₀
      let t₀ : ℝ := τ (Fin.last m)
      have ht₀ : t₀ ∈ Ioc a b := hτ_mem (Fin.last m)
      by_cases hlt : t < t₀
      · rw [piecewiseJumpLinearSol_succ_of_lt hab hA hAnorm hτ_mono hτ_mem B x₀ hlt]
        exact ih t ht i
      · have ht₀_le : t₀ ≤ t := not_lt.mp hlt
        let xPre := piecewiseJumpLinearSol hab hA hAnorm τ' hτ'_mono hτ'_mem B' x₀
        let y₀ := xPre t₀ + B (Fin.last m) (xPre t₀)
        have hy₀ : ∀ j, 0 ≤ y₀ j := hB (Fin.last m) (xPre t₀) (ih t₀ ⟨ht₀.1.le, ht₀.2⟩)
        let hfLast := isCaratheodoryLipschitzOn_linear_sub ht₀.1.le ht₀.2 le_rfl hA hAnorm
        have hxPost_int : IntegrableOn (fun s ↦ A s (hfLast.forwardSol y₀ s)) (Icc t₀ b) := by
          simpa only using hfLast.integrableOn_comp (hfLast.continuousOn_forwardSol y₀)
        have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1.le
        have hMetz' : ∀ᵐ s ∂volume.restrict (Icc t₀ b),
            ∀ i j : ι, i ≠ j → 0 ≤ (A s (EuclideanSpace.single j (1 : ℝ))) i :=
          ae_restrict_of_ae_restrict_of_subset hsub hMetz
        have hxPost_sol : ∀ s ∈ Icc t₀ b, hfLast.forwardSol y₀ s =
            hfLast.forwardSol y₀ t₀ + ∫ r in t₀..s, A r (hfLast.forwardSol y₀ r) :=
          fun s hs ↦ by
            rw [hfLast.forwardSol_initial]; exact hfLast.forwardSol_eq_add_intervalIntegral y₀ s hs
        have hpos_post := mem_nonnegOrthant_of_caratheodory_metzler ht₀.2 hxPost_int
          (hAnorm.mono_set hsub) hMetz' hxPost_sol
          (fun j ↦ by rw [hfLast.forwardSol_initial]; exact hy₀ j) t ⟨ht₀_le, ht.2⟩ i
        rw [piecewiseJumpLinearSol, ite_eq_right hlt]
        exact hpos_post

end PiecewiseJumpLinearODE

section Witnesses

/-- Concrete positive witness: a 2-dimensional Metzler jump-ODE with exchange drift
`[[0, 1], [1, 0]]`, one jump at `t = 1/2` scaling by `1/2`, and nonnegative initial value `(1, 0)`
stays inside `nonnegOrthant` on `[0, 1]`. -/
theorem metzlerTwoDimPositiveWitness :
    let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)
    let A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ M
    let B : Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2,
      0 ≤ piecewiseJumpLinearSol (A := A) (zero_le_one) (aestronglyMeasurable_const)
        (integrableOn_const (C := ‖M‖) measure_Icc_lt_top.ne) τ
        (fun a b hab ↦ False.elim (by omega))
        (fun _ ↦ ⟨by norm_num, by norm_num⟩) B (EuclideanSpace.single 0 1) t i := by
  intro M A B τ t ht i
  have hMetz : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ p q : Fin 2, p ≠ q → 0 ≤ (A s (EuclideanSpace.single q (1 : ℝ))) p := by
    refine Eventually.of_forall fun s p q hpq ↦ ?_
    have hval (u : ℝ) : (A u (EuclideanSpace.single q (1 : ℝ))) p =
        ∑ r : Fin 2, (if p = r then (0 : ℝ) else 1) * (EuclideanSpace.single q (1 : ℝ)) r := by
      change (M (EuclideanSpace.single q (1 : ℝ))).ofLp p = _
      simp only [M, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · rw [hval s]; simp
    · rw [hval s]; simp
    · exact absurd rfl hpq
  have hB : ∀ k (y : EuclideanSpace ℝ (Fin 2)), (∀ j, 0 ≤ y j) → ∀ j, 0 ≤ (y + B k y) j := by
    intro k y hy j
    have hyj : (y + B k y) j = (1 / 2 : ℝ) * y j := by
      dsimp only [B]
      change y j + ((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) y) j = _
      simp only [ContinuousLinearMap.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hyj]
    exact mul_nonneg (by norm_num) (hy j)
  have hx₀ : ∀ j : Fin 2, 0 ≤ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) j := by
    intro j; fin_cases j <;> simp
  exact piecewiseJumpLinearSol_mem_nonnegOrthant (zero_le_one) (aestronglyMeasurable_const)
    (integrableOn_const (C := ‖M‖) measure_Icc_lt_top.ne) hMetz τ _ _ B hB _ hx₀ t ht i

/-- Concrete negative witness: violating the Metzler off-diagonal condition with negative coupling
`A = [[0, -1], [0, 0]]` allows a trajectory starting in `nonnegOrthant` (`(0, 1)`) to become
strictly negative on `(0, 1]`. -/
theorem nonMetzlerLeavesOrthantWitness :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 1)))
      (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc 0 1))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      (∀ i, 0 ≤ x₀ i) ∧ t ∈ Icc (0 : ℝ) 1 ∧
      (piecewiseJumpLinearSol zero_le_one hA hAnorm
        Fin.elim0 (fun k ↦ k.elim0) (fun k ↦ k.elim0) Fin.elim0 x₀ t) 0 < 0 := by
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (-1 : ℝ) else 0)
  let A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ M
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let y : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -t else 1)
  have hA_eq : ∀ s : ℝ, A s (y s) = EuclideanSpace.single 0 (-1 : ℝ) := by
    intro s
    ext i
    have hval : (A s (y s)) i =
        ∑ r : Fin 2, (if i = 0 ∧ r = 1 then (-1 : ℝ) else 0) * (y s) r := by
      change (M (y s)).ofLp i = _
      simp only [M, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hval]
    fin_cases i
    · simp [y, Fin.sum_univ_two]
    · simp [y]
  have hsol : ∀ t ∈ Icc (0 : ℝ) 1,
      y t = x₀ + (∫ s in (0 : ℝ)..t, A s (y s)) +
        ∑ k : Fin 0, if (Fin.elim0 k : ℝ) ≤ t then Fin.elim0 k else 0 := by
    intro t _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    simp_rw [hA_eq, intervalIntegral.integral_const, sub_zero]
    ext i
    fin_cases i
    · simp [y, x₀]
    · simp [y, x₀]
  have hy_int : IntegrableOn (fun s ↦ A s (y s)) (Icc (0 : ℝ) 1) := by
    simp_rw [hA_eq]
    exact integrableOn_const measure_Icc_lt_top.ne
  have hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc 0 1) :=
    integrableOn_const (C := ‖M‖) measure_Icc_lt_top.ne
  have heq := eqOn_piecewiseJumpLinearSol_of_eq (A := A) (a := 0) (b := 1) zero_le_one
    aestronglyMeasurable_const hAnorm
    (m := 0) (τ := Fin.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0) Fin.elim0 x₀
    (yL := Fin.elim0) hy_int (fun k ↦ k.elim0) hsol
  refine ⟨A, aestronglyMeasurable_const, hAnorm, x₀, 1, ?_, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · intro i; fin_cases i <;> simp [x₀]
  · rw [← heq ⟨zero_le_one, le_rfl⟩]
    simp [y]

end Witnesses

end ODE
