module

public import PaperLib.Probability.JumpDirichletHeatKernel.EllipticComparison
public import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalGenerator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# Parabolic $L^2$ Energy Barrier Comparison for Killed Jump Heat Kernels

Establishes the (under standard Lean axioms) parabolic $L^2$ energy comparison principle for the
killed Dirichlet heat
kernel $p_D(t, x, y)$ against a localized superharmonic barrier $(W, w)$ separated from $y$:

1. **Positive-part $L^2$ energy derivative** (`hasDerivWithinAt_half_sq_excessOn`): for a
   $C^1$ curve $s \mapsto u(s) \in L^2(D)$ and a nonnegative measurable barrier $g \ge 0$, the
   localized excess energy $s \mapsto \frac{1}{2}\int_W (u(s, z) - g(z))_+^2\,dz$ is
   differentiable with derivative $\langle u'(s), \mathbf{1}_W (u(s) - g)_+ \rangle_{L^2(D)}$.
2. **Localized Dirichlet energy lower bound** (`dirichletForm_excess_lower` and
   `dirichletForm_barrier_lower_of_ccLip`): decomposes $\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(u -
   M w, v_+)$ via the nonnegativity of the local part on $B(x, r_2) \times B(x, r_2)$ and the
   long-range jump kernel bound $J_{\mathrm{sup}}$ across distance $r_2 - r_1$.
3. **Pointwise parabolic barrier comparison** (`killed_kernel_le_of_barrier`): proves
   $$p_D(t, x, y) \le \max(M_1, J_{\mathrm{sup}} / c_{\mathrm{bar}})\, w(x)$$
   by time-mollified semigroup $L^2$ energy decay and spatial ball-average convergence at $y$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Positive-Part $L^2$ Excess Functional and Derivative -/

section ExcessDerivative

variable {d : ℕ}

private lemma sq_posPart_sub_bounds (a b : ℝ) :
    0 ≤ (1 / 2 : ℝ) * max b 0 ^ 2 - (1 / 2 : ℝ) * max a 0 ^ 2 - max a 0 * (b - a) ∧
      (1 / 2 : ℝ) * max b 0 ^ 2 - (1 / 2 : ℝ) * max a 0 ^ 2 - max a 0 * (b - a) ≤
        (1 / 2 : ℝ) * (b - a) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; constructor <;> nlinarith
  · rw [max_eq_right ha, max_eq_left hb]; constructor <;> nlinarith
  · rw [max_eq_left ha, max_eq_right hb]; constructor <;> nlinarith
  · rw [max_eq_left ha, max_eq_left hb]; constructor <;> nlinarith [sq_nonneg (b - a)]

private lemma abs_max_sub_le (a b c : ℝ) :
    |max (a - c) 0 - max (b - c) 0| ≤ |a - b| := by
  have h1 := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
    (a - c) (b - c)
  simpa only [sub_sub_sub_cancel_right] using h1

private lemma norm_sq_Lp_eq_integral_sq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ z, ((u : EuclideanSpace ℝ (Fin d) → ℝ) z) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma memLp_excessOn {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_meas : MeasurableSet W) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ z, 0 ≤ g z) (v : Lp ℝ 2 (volume.restrict D)) :
    MemLp (W.indicator (fun z ↦ max ((v : EuclideanSpace ℝ (Fin d) → ℝ) z - g z) 0)) 2
      (volume.restrict D) := by
  have hsm : AEStronglyMeasurable
      (W.indicator (fun z ↦ max ((v : EuclideanSpace ℝ (Fin d) → ℝ) z - g z) 0))
      (volume.restrict D) :=
    (((Lp.aestronglyMeasurable v).aemeasurable.sub hg_meas.aemeasurable).max
      aemeasurable_const).aestronglyMeasurable.indicator hW_meas
  refine (Lp.memLp v).mono hsm (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ W
  · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (by linarith [le_abs_self ((v : EuclideanSpace ℝ (Fin d) → ℝ) z), hg_nn z])
      (abs_nonneg _)
  · rw [Set.indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _

private noncomputable def excessLp {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_meas : MeasurableSet W) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ z, 0 ≤ g z)
    (v : Lp ℝ 2 (volume.restrict D)) : Lp ℝ 2 (volume.restrict D) :=
  (memLp_excessOn hW_meas hg_meas hg_nn v).toLp _

private lemma norm_excessLp_sub_le {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_meas : MeasurableSet W) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ z, 0 ≤ g z)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict D)) :
    ‖excessLp hW_meas hg_meas hg_nn v₁ - excessLp hW_meas hg_meas hg_nn v₂‖ ≤ ‖v₁ - v₂‖ := by
  have hsq : ‖excessLp hW_meas hg_meas hg_nn v₁ - excessLp hW_meas hg_meas hg_nn v₂‖ ^ 2 ≤
      ‖v₁ - v₂‖ ^ 2 := by
    rw [norm_sq_Lp_eq_integral_sq, norm_sq_Lp_eq_integral_sq]
    refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
    filter_upwards [Lp.coeFn_sub (excessLp hW_meas hg_meas hg_nn v₁)
      (excessLp hW_meas hg_meas hg_nn v₂),
      (memLp_excessOn hW_meas hg_meas hg_nn v₁).coeFn_toLp,
      (memLp_excessOn hW_meas hg_meas hg_nn v₂).coeFn_toLp,
      Lp.coeFn_sub v₁ v₂] with z hsub h1' h2' hv
    rw [hsub, Pi.sub_apply,
      show (excessLp hW_meas hg_meas hg_nn v₁ : EuclideanSpace ℝ (Fin d) → ℝ) z =
        W.indicator (fun z ↦ max ((v₁ : EuclideanSpace ℝ (Fin d) → ℝ) z - g z) 0) z from h1',
      show (excessLp hW_meas hg_meas hg_nn v₂ : EuclideanSpace ℝ (Fin d) → ℝ) z =
        W.indicator (fun z ↦ max ((v₂ : EuclideanSpace ℝ (Fin d) → ℝ) z - g z) 0) z from h2',
      hv, Pi.sub_apply]
    by_cases hz : z ∈ W
    · simp only [Set.indicator_of_mem hz]
      have habs := abs_max_sub_le (v₁ z) (v₂ z) (g z)
      nlinarith [sq_abs (max (v₁ z - g z) 0 - max (v₂ z - g z) 0), sq_abs (v₁ z - v₂ z),
        abs_nonneg (max (v₁ z - g z) 0 - max (v₂ z - g z) 0), abs_nonneg (v₁ z - v₂ z)]
    · simp only [Set.indicator_of_notMem hz, sub_self, sq, zero_mul]
      exact mul_self_nonneg _
  nlinarith [norm_nonneg (excessLp hW_meas hg_meas hg_nn v₁ - excessLp hW_meas hg_meas hg_nn v₂),
    norm_nonneg (v₁ - v₂)]

private lemma half_sq_excessLp_sub_bounds {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_meas : MeasurableSet W) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ z, 0 ≤ g z)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict D)) :
    let e₁ := excessLp hW_meas hg_meas hg_nn v₁
    let e₂ := excessLp hW_meas hg_meas hg_nn v₂
    0 ≤ (1 / 2 : ℝ) * ‖e₂‖ ^ 2 - (1 / 2 : ℝ) * ‖e₁‖ ^ 2 - ⟪e₁, v₂ - v₁⟫_ℝ ∧
      (1 / 2 : ℝ) * ‖e₂‖ ^ 2 - (1 / 2 : ℝ) * ‖e₁‖ ^ 2 - ⟪e₁, v₂ - v₁⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖v₂ - v₁‖ ^ 2 := by
  intro e₁ e₂
  have h1 : (1 / 2 : ℝ) * ‖e₂‖ ^ 2 - (1 / 2 : ℝ) * ‖e₁‖ ^ 2 - ⟪e₁, v₂ - v₁⟫_ℝ =
      ∫ z in D, ((1 / 2 : ℝ) * (e₂ z) ^ 2 - (1 / 2 : ℝ) * (e₁ z) ^ 2 -
        e₁ z * (v₂ - v₁) z) := by
    rw [norm_sq_Lp_eq_integral_sq e₂, norm_sq_Lp_eq_integral_sq e₁, L2.inner_def]
    have hi2 : Integrable (fun z ↦ (1 / 2 : ℝ) * (e₂ z) ^ 2) (volume.restrict D) :=
      (Lp.memLp e₂).integrable_sq.const_mul _
    have hi1 : Integrable (fun z ↦ (1 / 2 : ℝ) * (e₁ z) ^ 2) (volume.restrict D) :=
      (Lp.memLp e₁).integrable_sq.const_mul _
    have hi3 : Integrable (fun z ↦ e₁ z * (v₂ - v₁) z) (volume.restrict D) :=
      (Lp.memLp e₁).integrable_mul (Lp.memLp (v₂ - v₁))
    have h3_eq : (∫ a in D, ⟪e₁ a, (v₂ - v₁) a⟫_ℝ) = ∫ a in D, e₁ a * (v₂ - v₁) a :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        simp only [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [h3_eq, ← integral_const_mul, ← integral_const_mul]
    have hsub1 := (integral_sub hi2 hi1).symm
    have hsub2 := (integral_sub (hi2.sub hi1) hi3).symm
    simpa only [Pi.sub_apply] using (congrArg (· - ∫ a in D, e₁ a * (v₂ - v₁) a) hsub1).trans hsub2
  rw [h1, norm_sq_Lp_eq_integral_sq (v₂ - v₁), ← integral_const_mul]
  have hint_mid : Integrable (fun z ↦ (1 / 2 : ℝ) * (e₂ z) ^ 2 - (1 / 2 : ℝ) * (e₁ z) ^ 2 -
      e₁ z * (v₂ - v₁) z) (volume.restrict D) :=
    ((Lp.memLp e₂).integrable_sq.const_mul _ |>.sub
      ((Lp.memLp e₁).integrable_sq.const_mul _)).sub
      ((Lp.memLp e₁).integrable_mul (Lp.memLp (v₂ - v₁)))
  have hpt : ∀ᵐ z ∂volume.restrict D,
      0 ≤ (1 / 2 : ℝ) * (e₂ z) ^ 2 - (1 / 2 : ℝ) * (e₁ z) ^ 2 - e₁ z * (v₂ - v₁) z ∧
      (1 / 2 : ℝ) * (e₂ z) ^ 2 - (1 / 2 : ℝ) * (e₁ z) ^ 2 - e₁ z * (v₂ - v₁) z ≤
        (1 / 2 : ℝ) * ((v₂ - v₁) z) ^ 2 := by
    filter_upwards [(memLp_excessOn hW_meas hg_meas hg_nn v₁).coeFn_toLp,
      (memLp_excessOn hW_meas hg_meas hg_nn v₂).coeFn_toLp,
      Lp.coeFn_sub v₂ v₁] with z he1 he2 hv
    rw [show e₁ z = W.indicator (fun w ↦ max (v₁ w - g w) 0) z from he1,
      show e₂ z = W.indicator (fun w ↦ max (v₂ w - g w) 0) z from he2, hv, Pi.sub_apply]
    by_cases hz : z ∈ W
    · simp only [Set.indicator_of_mem hz]
      have h := sq_posPart_sub_bounds (v₁ z - g z) (v₂ z - g z)
      simpa only [sub_sub_sub_cancel_right] using h
    · simp only [Set.indicator_of_notMem hz, sq, zero_mul, mul_zero, sub_self]
      exact ⟨le_rfl, mul_nonneg (by norm_num) (mul_self_nonneg _)⟩
  exact ⟨integral_nonneg_of_ae (hpt.mono fun _ h ↦ h.1),
    integral_mono_ae hint_mid ((Lp.memLp (v₂ - v₁)).integrable_sq.const_mul _)
      (hpt.mono fun _ h ↦ h.2)⟩

private lemma hasDerivWithinAt_half_sq_excessLp {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_meas : MeasurableSet W) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ z, 0 ≤ g z)
    {u : ℝ → Lp ℝ 2 (volume.restrict D)} {u' : Lp ℝ 2 (volume.restrict D)}
    {S : Set ℝ} {s : ℝ} (hu : HasDerivWithinAt u u' S s) :
    HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * ‖excessLp hW_meas hg_meas hg_nn (u r)‖ ^ 2)
      ⟪excessLp hW_meas hg_meas hg_nn (u s), u'⟫_ℝ S s := by
  rw [hasDerivWithinAt_iff_isLittleO] at hu ⊢
  set e := excessLp hW_meas hg_meas hg_nn (u s)
  have hO : (fun r : ℝ ↦ u r - u s) =O[nhdsWithin s S] fun r : ℝ ↦ r - s := by
    have hlin : (fun r : ℝ ↦ (r - s) • u') =O[nhdsWithin s S] fun r : ℝ ↦ r - s :=
      Asymptotics.isBigO_iff.mpr ⟨‖u'‖, Eventually.of_forall fun r ↦ by
        rw [norm_smul, mul_comm]⟩
    have hsum := hu.isBigO.add hlin
    exact hsum.congr' (Eventually.of_forall fun r ↦ by simp only [sub_add_cancel]) EventuallyEq.rfl
  have hsq_o : (fun r : ℝ ↦ (1 / 2 : ℝ) * ‖u r - u s‖ ^ 2) =o[nhdsWithin s S]
      fun r : ℝ ↦ r - s := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    set M_C : ℝ := max C 1
    have hM_pos : 0 < M_C := zero_lt_one.trans_le (le_max_right _ _)
    have hC_le : C ≤ M_C := le_max_left _ _
    have hnear : ∀ᶠ r in nhdsWithin s S, ‖r - s‖ < c / M_C ^ 2 := by
      have h0 : Tendsto (fun r : ℝ ↦ r - s) (nhdsWithin s S) (nhds 0) := by
        have hsub : Continuous (fun r : ℝ ↦ r - s) := continuous_id.sub continuous_const
        have ht := hsub.tendsto s
        rw [sub_self] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      have hnorm : Tendsto (fun r : ℝ ↦ ‖r - s‖) (nhdsWithin s S) (nhds 0) := by
        simpa only [norm_zero] using h0.norm
      exact (Metric.tendsto_nhds.mp hnorm (c / M_C ^ 2) (div_pos hc (sq_pos_of_pos hM_pos))).mono
        fun r hr ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hr
    filter_upwards [hC, hnear] with r hr_bd hr_lt
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖u r - u s‖ ≤ M_C * ‖r - s‖ :=
      hr_bd.trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
    have h2 : ‖u r - u s‖ ^ 2 ≤ M_C ^ 2 * ‖r - s‖ ^ 2 := by
      nlinarith [norm_nonneg (u r - u s), mul_nonneg hM_pos.le (norm_nonneg (r - s))]
    have h3 : M_C ^ 2 * ‖r - s‖ ≤ c := by
      have := (lt_div_iff₀' (sq_pos_of_pos hM_pos)).mp hr_lt; linarith
    have h4 : M_C ^ 2 * ‖r - s‖ ^ 2 ≤ c * ‖r - s‖ := by
      nlinarith [norm_nonneg (r - s)]
    nlinarith [sq_nonneg ‖u r - u s‖, norm_nonneg (r - s)]
  have hrem_o : (fun r : ℝ ↦ ‖e‖ * ‖u r - u s - (r - s) • u'‖) =o[nhdsWithin s S]
      fun r : ℝ ↦ r - s :=
    hu.norm_left.const_mul_left ‖e‖
  have hdom : (fun r : ℝ ↦ (1 / 2 : ℝ) * ‖excessLp hW_meas hg_meas hg_nn (u r)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖e‖ ^ 2 - (r - s) • ⟪e, u'⟫_ℝ) =O[nhdsWithin s S]
      fun r : ℝ ↦ ‖e‖ * ‖u r - u s - (r - s) • u'‖ + (1 / 2 : ℝ) * ‖u r - u s‖ ^ 2 := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun r ↦ ?_⟩
    rw [one_mul]
    have hb := half_sq_excessLp_sub_bounds hW_meas hg_meas hg_nn (u s) (u r)
    have hrew : (1 / 2 : ℝ) * ‖excessLp hW_meas hg_meas hg_nn (u r)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖e‖ ^ 2 - (r - s) • ⟪e, u'⟫_ℝ =
        ((1 / 2 : ℝ) * ‖excessLp hW_meas hg_meas hg_nn (u r)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖e‖ ^ 2 - ⟪e, u r - u s⟫_ℝ) +
          ⟪e, u r - u s - (r - s) • u'⟫_ℝ := by
      simp only [inner_sub_right, inner_smul_right, smul_eq_mul]; ring
    rw [hrew, Real.norm_eq_abs]
    have habs1 : |(1 / 2 : ℝ) * ‖excessLp hW_meas hg_meas hg_nn (u r)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖e‖ ^ 2 - ⟪e, u r - u s⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖u r - u s‖ ^ 2 := by
      rw [abs_of_nonneg hb.1]; exact hb.2
    have habs2 : |⟪e, u r - u s - (r - s) • u'⟫_ℝ| ≤ ‖e‖ * ‖u r - u s - (r - s) • u'‖ :=
      abs_real_inner_le_norm e _
    have hnn : 0 ≤ ‖e‖ * ‖u r - u s - (r - s) • u'‖ + (1 / 2 : ℝ) * ‖u r - u s‖ ^ 2 := by
      positivity
    rw [Real.norm_of_nonneg hnn]
    exact (abs_add_le _ _).trans (by linarith)
  exact hdom.trans_isLittleO (hrem_o.add hsq_o)

end ExcessDerivative

/-! ### 2. Localized Dirichlet Energy Lower Bounds -/

section LocalizedDirichletEnergy

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma dirichletForm_excess_lower (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hW_bdd : Bornology.IsBounded W)
    {x : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hW_ball : W ⊆ Metric.ball x r₁)
    {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu_nn : ∀ z, 0 ≤ u z) (hu_int : Integrable u volume) (hu_l1 : ∫ z, u z ≤ 1)
    (hu_L2 : MemLp u 2 volume)
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_nn : ∀ z, 0 ≤ w z)
    {M J_sup : ℝ} (hM : 0 ≤ M) (hJ_nn : 0 ≤ J_sup)
    (hu_out_W : ∀ z ∈ Metric.ball x r₂ \ W, u z ≤ M * w z)
    (hJ_bd : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      r₂ - r₁ ≤ ‖z₁ - z₂‖ → stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ J_sup) :
    let v : EuclideanSpace ℝ (Fin d) → ℝ := W.indicator (fun z ↦ max (u z - M * w z) 0)
    v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      MemLp v 2 volume ∧
      Integrable v volume ∧
      -J_sup * ∫ z in W, v z ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun z ↦ u z - M * w z) v := by
  intro v
  have hψ := hadm.hasTemperingProfile
  have hκ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨L₃, _, _, hκ'⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ
  have hL₃ : 0 < L₃ := hκ'.L₃_pos
  have hv_meas : Measurable v :=
    ((hu_dom.1.sub (measurable_const.mul hw_dom.1)).max measurable_const).indicator hW.measurableSet
  have hv_nn : ∀ z, 0 ≤ v z := fun z ↦ by
    dsimp only [v]
    by_cases hz : z ∈ W
    · rw [Set.indicator_of_mem hz]; exact le_max_right _ _
    · rw [Set.indicator_of_notMem hz]
  have hv_le_u : ∀ z, v z ≤ u z := fun z ↦ by
    dsimp only [v]
    by_cases hz : z ∈ W
    · rw [Set.indicator_of_mem hz]
      exact max_le (by linarith [mul_nonneg hM (hw_nn z)]) (hu_nn z)
    · rw [Set.indicator_of_notMem hz]; exact hu_nn z
  have hv_L2 : MemLp v 2 volume :=
    hu_L2.mono hv_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hv_nn z), Real.norm_of_nonneg (hu_nn z)]; exact hv_le_u z)
  have hv_int : Integrable v volume :=
    hu_int.mono hv_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hv_nn z), Real.norm_of_nonneg (hu_nn z)]; exact hv_le_u z)
  have hv_eq_on_B : ∀ z ∈ Metric.ball x r₂, v z = max (u z - M * w z) 0 := fun z hz ↦ by
    dsimp only [v]
    by_cases hzW : z ∈ W
    · rw [Set.indicator_of_mem hzW]
    · rw [Set.indicator_of_notMem hzW, max_eq_right (sub_nonpos.mpr (hu_out_W z ⟨hz, hzW⟩))]
  have hsep_of : ∀ {z₁ z₂ : EuclideanSpace ℝ (Fin d)},
      z₁ ∈ W → z₂ ∉ Metric.ball x r₂ → r₂ - r₁ ≤ ‖z₁ - z₂‖ := fun {z₁ z₂} hz₁ hz₂ ↦ by
    have h1 : ‖z₁ - x‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hW_ball hz₁
    have h2 : r₂ ≤ ‖z₂ - x‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hz₂
    have htri : ‖z₂ - x‖ ≤ ‖z₁ - z₂‖ + ‖z₁ - x‖ := by
      calc ‖z₂ - x‖ = ‖(z₂ - z₁) + (z₁ - x)‖ := by abel_nf
        _ ≤ ‖z₂ - z₁‖ + ‖z₁ - x‖ := norm_add_le _ _
        _ = ‖z₁ - z₂‖ + ‖z₁ - x‖ := by rw [norm_sub_rev]
    linarith
  have hd_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  -- Prove `v ∈ nonlocalEuclideanDirichletDomain`.
  have humw_dom : (fun z ↦ u z - M * w z) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_sub hψ hκ hu_dom
      (mem_nonlocalEuclideanDirichletDomain_const_mul hw_dom M)
  obtain ⟨Ctail, _, hcompl⟩ := radialProfile_compl_ball_bound hadm
  have htail_int : Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₂ - r₁))ᶜ.indicator
        (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) h) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr (hcompl hd_pos).1
  let tail : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₂ - r₁))ᶜ.indicator
      (fun h ↦ L₃ * stableLikeRadialProfile β d α ψ ‖h‖)
  have htail_int' : Integrable tail volume := by
    have heq : tail = fun h ↦ L₃ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₂ - r₁))ᶜ.indicator
        (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) h := by
      ext h; dsimp only [tail]
      by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₂ - r₁))ᶜ
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh]
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh, mul_zero]
    rw [heq]; exact htail_int.const_mul L₃
  have htail_nn : ∀ h, 0 ≤ tail h := fun h ↦ by
    dsimp only [tail]
    by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₂ - r₁))ᶜ
    · rw [Set.indicator_of_mem hh]
      exact mul_nonneg hL₃.le (stableLikeRadialProfile_nonneg d α hψ ‖h‖)
    · rw [Set.indicator_of_notMem hh]
  have hprod1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v q.1 ^ 2 * tail (q.2 - q.1)) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v q.1 ^ 2 * tail (q.2 - q.1)) (volume.prod volume) := by
      have ht_m : Measurable tail :=
        (measurable_const.mul ((measurable_stableLikeRadialProfile d α hψ).comp
          continuous_norm.measurable)).indicator Metric.isOpen_ball.measurableSet.compl
      exact ((hv_meas.pow_const 2).comp measurable_fst).mul
        (ht_m.comp (measurable_snd.sub measurable_fst)) |>.aestronglyMeasurable
    rw [integrable_prod_iff hsm]
    refine ⟨ae_of_all _ fun z₁ ↦ ?_, ?_⟩
    · exact (htail_int'.comp_sub_right z₁).const_mul (v z₁ ^ 2)
    · have heq : (fun z₁ ↦ ∫ z₂, ‖v z₁ ^ 2 * tail (z₂ - z₁)‖) =
          fun z₁ ↦ v z₁ ^ 2 * ∫ h, tail h := by
        ext z₁
        have h1 : (fun z₂ ↦ ‖v z₁ ^ 2 * tail (z₂ - z₁)‖) = fun z₂ ↦ v z₁ ^ 2 * tail (z₂ - z₁) :=
          funext fun z₂ ↦ Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (htail_nn _))
        rw [h1, integral_const_mul, integral_sub_right_eq_self tail z₁]
      rw [heq]; exact hv_L2.integrable_sq.mul_const _
  have hprod2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v q.2 ^ 2 * tail (q.1 - q.2)) (volume.prod volume) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hprod1
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    refine ⟨hv_meas, ?_⟩
    rw [univ_prod_univ, integrableOn_univ]
    have hdom_u : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
      simpa [univ_prod_univ, integrableOn_univ] using humw_dom.2
    refine ((hdom_u.add hprod1).add hprod2).mono'
      ((((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).pow_const 2).mul
        (measurable_uncurry_stableLikeJumpKernel hψ hκ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hJ_nn' := stableLikeJumpKernel_nonneg hψ hκ q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ_nn')]
    have h1_nn : 0 ≤ ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 := mul_nonneg (sq_nonneg _) hJ_nn'
    have h2_nn : 0 ≤ v q.1 ^ 2 * tail (q.2 - q.1) := mul_nonneg (sq_nonneg _) (htail_nn _)
    have h3_nn : 0 ≤ v q.2 ^ 2 * tail (q.1 - q.2) := mul_nonneg (sq_nonneg _) (htail_nn _)
    dsimp only [Pi.add_apply]
    by_cases h1B : q.1 ∈ Metric.ball x r₂ <;> by_cases h2B : q.2 ∈ Metric.ball x r₂
    · rw [hv_eq_on_B q.1 h1B] at h2_nn ⊢
      rw [hv_eq_on_B q.2 h2B] at h3_nn ⊢
      have hlip := abs_max_sub_le (u q.1 - M * w q.1) (u q.2 - M * w q.2) 0
      simp only [sub_zero] at hlip
      have hsq : (max (u q.1 - M * w q.1) 0 - max (u q.2 - M * w q.2) 0) ^ 2 ≤
          ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) ^ 2 := by
        nlinarith [sq_abs (max (u q.1 - M * w q.1) 0 - max (u q.2 - M * w q.2) 0),
          sq_abs ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)),
          abs_nonneg (max (u q.1 - M * w q.1) 0 - max (u q.2 - M * w q.2) 0),
          abs_nonneg ((u q.1 - M * w q.1) - (u q.2 - M * w q.2))]
      linarith [mul_le_mul_of_nonneg_right hsq hJ_nn']
    · have hv2 : v q.2 = 0 := by
        dsimp only [v]
        exact Set.indicator_of_notMem
          (fun hm ↦ h2B (Metric.ball_subset_ball hr₁₂.le (hW_ball hm))) _
      by_cases h1W : q.1 ∈ W
      · have hsep := hsep_of h1W h2B
        have hmem_c : q.2 - q.1 ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₂ - r₁))ᶜ := by
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, norm_sub_rev]
          exact hsep
        have hJ_le : stableLikeJumpKernel β α ψ κ q.1 q.2 ≤ tail (q.2 - q.1) := by
          dsimp only [tail]; rw [Set.indicator_of_mem hmem_c, norm_sub_rev]
          exact (stableLikeJumpKernel_bounds hψ hκ' q.1 q.2).2
        rw [hv2, sub_zero]
        linarith [mul_le_mul_of_nonneg_left hJ_le (sq_nonneg (v q.1))]
      · have hv1 : v q.1 = 0 := Set.indicator_of_notMem h1W _
        rw [hv1, hv2, sub_self, sq, zero_mul, zero_mul]; linarith
    · have hv1 : v q.1 = 0 := by
        dsimp only [v]
        exact Set.indicator_of_notMem
          (fun hm ↦ h1B (Metric.ball_subset_ball hr₁₂.le (hW_ball hm))) _
      by_cases h2W : q.2 ∈ W
      · have hsep := hsep_of h2W h1B
        have hmem_c : q.1 - q.2 ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₂ - r₁))ᶜ := by
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, norm_sub_rev]
          exact hsep
        have hJ_le : stableLikeJumpKernel β α ψ κ q.1 q.2 ≤ tail (q.1 - q.2) := by
          dsimp only [tail]; rw [Set.indicator_of_mem hmem_c]
          exact (stableLikeJumpKernel_bounds hψ hκ' q.1 q.2).2
        rw [hv1, zero_sub, neg_sq]
        linarith [mul_le_mul_of_nonneg_left hJ_le (sq_nonneg (v q.2))]
      · have hv2 : v q.2 = 0 := Set.indicator_of_notMem h2W _
        rw [hv1, hv2, sub_self, sq, zero_mul, zero_mul]; linarith
    · have hv1 : v q.1 = 0 :=
        Set.indicator_of_notMem (fun hm ↦ h1B (Metric.ball_subset_ball hr₁₂.le (hW_ball hm))) _
      have hv2 : v q.2 = 0 :=
        Set.indicator_of_notMem (fun hm ↦ h2B (Metric.ball_subset_ball hr₁₂.le (hW_ball hm))) _
      rw [hv1, hv2, sub_self, sq, zero_mul, zero_mul]; linarith
  refine ⟨hv_dom, hv_L2, hv_int, ?_⟩
  -- Lower bound `(1 / 2) * ℰ(u - M * w, v)` via a single global product-integral comparison.
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ humw_dom hv_dom]
  have hint_E : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) * (v q.1 - v q.2) *
        stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using
      integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ humw_dom hv_dom
  have hint_vu : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v q.1 * u q.2) (volume.prod volume) := hv_int.mul_prod hu_int
  have hint_uv : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v q.2 * u q.1) (volume.prod volume) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_vu
  have hint_lb : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      -(J_sup * (v q.1 * u q.2 + v q.2 * u q.1))) (volume.prod volume) :=
    ((hint_vu.add hint_uv).const_mul J_sup).neg
  have hpt_lb : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      -(J_sup * (v q.1 * u q.2 + v q.2 * u q.1)) ≤
        ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) * (v q.1 - v q.2) *
          stableLikeJumpKernel β α ψ κ q.1 q.2 := fun q ↦ by
    have hJ_nn' := stableLikeJumpKernel_nonneg hψ hκ q.1 q.2
    have hneg_le0 : -(J_sup * (v q.1 * u q.2 + v q.2 * u q.1)) ≤ 0 := by
      have : 0 ≤ J_sup * (v q.1 * u q.2 + v q.2 * u q.1) :=
        mul_nonneg hJ_nn (add_nonneg (mul_nonneg (hv_nn _) (hu_nn _))
          (mul_nonneg (hv_nn _) (hu_nn _)))
      linarith
    by_cases h1B : q.1 ∈ Metric.ball x r₂ <;> by_cases h2B : q.2 ∈ Metric.ball x r₂
    · rw [hv_eq_on_B q.1 h1B, hv_eq_on_B q.2 h2B] at hneg_le0 ⊢
      have hmon : 0 ≤ ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) *
          (max (u q.1 - M * w q.1) 0 - max (u q.2 - M * w q.2) 0) := by
        rcases le_total (u q.1 - M * w q.1) (u q.2 - M * w q.2) with hle | hle
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
            (sub_nonpos.mpr (max_le_max_right 0 hle))
        · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (max_le_max_right 0 hle))
      exact hneg_le0.trans (mul_nonneg hmon hJ_nn')
    · have hv2 : v q.2 = 0 :=
        Set.indicator_of_notMem (fun hm ↦ h2B (Metric.ball_subset_ball hr₁₂.le (hW_ball hm))) _
      by_cases h1W : q.1 ∈ W
      · have hsep := hsep_of h1W h2B
        have hJ_le := hJ_bd q.1 q.2 hsep
        have h1 : -(v q.1 * u q.2) ≤
            ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) * v q.1 := by
          have hv1_eq : v q.1 = max (u q.1 - M * w q.1) 0 := Set.indicator_of_mem h1W _
          have hMw2 : 0 ≤ M * w q.2 * v q.1 := mul_nonneg (mul_nonneg hM (hw_nn _)) (hv_nn _)
          rcases le_total (u q.1 - M * w q.1) 0 with hle | hle
          · rw [hv1_eq, max_eq_right hle, mul_zero, zero_mul, neg_zero]
          · rw [hv1_eq, max_eq_left hle] at hMw2 ⊢
            nlinarith [sq_nonneg (u q.1 - M * w q.1)]
        rw [hv2, sub_zero]
        have h2 : -(v q.1 * u q.2) * J_sup ≤
            ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) * v q.1 *
              stableLikeJumpKernel β α ψ κ q.1 q.2 := by
          calc -(v q.1 * u q.2) * J_sup
              ≤ -(v q.1 * u q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
                have := mul_le_mul_of_nonneg_left hJ_le (mul_nonneg (hv_nn q.1) (hu_nn q.2))
                linarith
            _ ≤ ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) * v q.1 *
                  stableLikeJumpKernel β α ψ κ q.1 q.2 :=
                mul_le_mul_of_nonneg_right h1 hJ_nn'
        have h3 : 0 ≤ J_sup * (v q.2 * u q.1) :=
          mul_nonneg hJ_nn (mul_nonneg (hv_nn _) (hu_nn _))
        linarith
      · have hv1 : v q.1 = 0 := Set.indicator_of_notMem h1W _
        rw [hv1, hv2]
        simp only [sub_self, mul_zero, zero_mul, add_zero, neg_zero, le_refl]
    · have hv1 : v q.1 = 0 :=
        Set.indicator_of_notMem (fun hm ↦ h1B (Metric.ball_subset_ball hr₁₂.le (hW_ball hm))) _
      by_cases h2W : q.2 ∈ W
      · have hsep := hsep_of h2W h1B
        have hJ_le := hJ_bd q.1 q.2 (by rw [norm_sub_rev]; exact hsep)
        have h1 : -(v q.2 * u q.1) ≤
            ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) * (-v q.2) := by
          have hv2_eq : v q.2 = max (u q.2 - M * w q.2) 0 := Set.indicator_of_mem h2W _
          have hMw1 : 0 ≤ M * w q.1 * v q.2 := mul_nonneg (mul_nonneg hM (hw_nn _)) (hv_nn _)
          rcases le_total (u q.2 - M * w q.2) 0 with hle | hle
          · rw [hv2_eq, max_eq_right hle, neg_zero, mul_zero, zero_mul, neg_zero]
          · rw [hv2_eq, max_eq_left hle] at hMw1 ⊢
            nlinarith [sq_nonneg (u q.2 - M * w q.2)]
        rw [hv1, zero_sub]
        have h2 : -(v q.2 * u q.1) * J_sup ≤
            ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) * (-v q.2) *
              stableLikeJumpKernel β α ψ κ q.1 q.2 := by
          calc -(v q.2 * u q.1) * J_sup
              ≤ -(v q.2 * u q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
                have := mul_le_mul_of_nonneg_left hJ_le (mul_nonneg (hv_nn q.2) (hu_nn q.1))
                linarith
            _ ≤ ((u q.1 - M * w q.1) - (u q.2 - M * w q.2)) * (-v q.2) *
                  stableLikeJumpKernel β α ψ κ q.1 q.2 :=
                mul_le_mul_of_nonneg_right h1 hJ_nn'
        have h3 : 0 ≤ J_sup * (v q.1 * u q.2) :=
          mul_nonneg hJ_nn (mul_nonneg (hv_nn _) (hu_nn _))
        linarith
      · have hv2 : v q.2 = 0 := Set.indicator_of_notMem h2W _
        rw [hv1, hv2]
        simp only [sub_self, mul_zero, zero_mul, add_zero, neg_zero, le_refl]
    · have hv1 : v q.1 = 0 :=
        Set.indicator_of_notMem (fun hm ↦ h1B (Metric.ball_subset_ball hr₁₂.le (hW_ball hm))) _
      have hv2 : v q.2 = 0 :=
        Set.indicator_of_notMem (fun hm ↦ h2B (Metric.ball_subset_ball hr₁₂.le (hW_ball hm))) _
      rw [hv1, hv2]
      simp only [sub_self, mul_zero, zero_mul, add_zero, neg_zero, le_refl]
  have hint_mono := integral_mono hint_lb hint_E hpt_lb
  have hlb_eval : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      -(J_sup * (v q.1 * u q.2 + v q.2 * u q.1)) ∂(volume.prod volume) =
      -(2 * J_sup * (∫ z, v z) * (∫ z, u z)) := by
    rw [integral_neg, integral_const_mul, integral_add hint_vu hint_uv,
      integral_prod_mul (f := v) (g := u),
      show (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        v q.2 * u q.1 ∂(volume.prod volume)) = (∫ z, u z) * (∫ z, v z) from by
        have hrew : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            v q.2 * u q.1) = fun q ↦ u q.1 * v q.2 := funext fun _ ↦ mul_comm _ _
        rw [hrew, integral_prod_mul (f := u) (g := v)]]
    ring
  rw [hlb_eval] at hint_mono
  have hv_int_eq : ∫ z, v z = ∫ z in W, v z := by
    rw [← integral_indicator hW.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [v]
    by_cases hz : z ∈ W
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  have hv_int_nn : 0 ≤ ∫ z in W, v z := setIntegral_nonneg hW.measurableSet fun z _ ↦ hv_nn z
  rw [hv_int_eq] at hint_mono
  have hprod_le : J_sup * (∫ z in W, v z) * (∫ z, u z) ≤ J_sup * (∫ z in W, v z) :=
    mul_le_of_le_one_right (mul_nonneg hJ_nn hv_int_nn) hu_l1
  have _ := hW_bdd
  rw [univ_prod_univ, setIntegral_univ]
  linarith

private lemma dirichletForm_barrier_lower_of_ccLip (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : HasLocalInwardTranslation W)
    (hW_bdd : Bornology.IsBounded W)
    {w v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_L2 : MemLp v 2 volume) (hv_nn : ∀ z, 0 ≤ v z) (hv_zero : ∀ z, z ∉ W → v z = 0)
    {c_bar : ℝ} (hc_bar : 0 ≤ c_bar)
    (hw_super : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ z, 0 ≤ φ z) →
      c_bar * ∫ z in W, φ z ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ) :
    c_bar * ∫ z in W, v z ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w v := by
  have hψ := hadm.hasTemperingProfile
  have hκ := hadm.hasEllipticHolderJumpCoeff
  have hW_fin : volume W ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hW_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    exact ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  set Ew : ℝ := nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w
  have hEw_nn : 0 ≤ Ew := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ w
  set V : ℝ := volume.real W
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set M_err : ℝ := c_bar * Real.sqrt V + (1 / 2 : ℝ) * Real.sqrt Ew + 1
  have hMerr_pos : 0 < M_err := by positivity
  set δ : ℝ := (ε / M_err) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hε hMerr_pos)
  obtain ⟨φ, K, hφ_supp, hφ_W, hφ_lip, hφ_nn_imp, hφ_L2, hφ_E⟩ :=
    exists_ccLip_approx_of_hasLocalInwardTranslation hadm hW hv_L2 hv_dom
      (ae_of_all _ fun z hz ↦ hv_zero z hz) hδ_pos
  have hφ_nn : ∀ z, 0 ≤ φ z := hφ_nn_imp (ae_of_all _ hv_nn)
  have hφ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hφ_supp hφ_lip
  have hdiff_dom := mem_nonlocalEuclideanDirichletDomain_sub hψ hκ hφ_dom hv_dom
  -- Bound `|∫_W v - ∫_W φ| ≤ √V * (ε / M_err)`.
  have hφ_int : IntegrableOn φ W volume :=
    hφ_lip.continuous.integrable_of_hasCompactSupport hφ_supp |>.integrableOn
  have hv_int : IntegrableOn v W volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) hW_fin).add
      hv_L2.integrable_sq.integrableOn).mono' hv_dom.1.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (hv_nn z)]
    nlinarith [sq_nonneg (v z - 1)]
  have hφv_sq_all : Integrable (fun z ↦ (φ z - v z) ^ 2) volume := by
    have hφ_L2 : MemLp φ 2 volume := by
      simpa only [Measure.restrict_univ] using
        memLp_two_of_continuous_hasCompactSupport (D := Set.univ) hφ_lip.continuous hφ_supp
    simpa only [Pi.sub_apply] using (hφ_L2.sub hv_L2).integrable_sq
  have hint_diff : |(∫ z in W, v z) - ∫ z in W, φ z| ≤ Real.sqrt V * (ε / M_err) := by
    have hsub_eq : (∫ z in W, v z) - ∫ z in W, φ z = ∫ z in W, (v z - φ z) :=
      (integral_sub hv_int hφ_int).symm
    have hdiff_sq : IntegrableOn (fun z ↦ (φ z - v z) ^ 2) W volume := hφv_sq_all.integrableOn
    have hcs_sq : (∫ z in W, |φ z - v z|) ^ 2 ≤ V * ∫ z in W, (φ z - v z) ^ 2 := by
      rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
      · have hW0 : volume W = 0 := by
          have := (ENNReal.toReal_eq_zero_iff (volume W)).mp hV0.symm
          exact this.resolve_right hW_fin
        simp [Measure.restrict_eq_zero.mpr hW0, ← hV0]
      · set avg : ℝ := (∫ z in W, |φ z - v z|) / V
        have hnn : 0 ≤ ∫ z in W, (|φ z - v z| - avg) ^ 2 :=
          setIntegral_nonneg hW.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
        have habs_int : IntegrableOn (fun z ↦ |φ z - v z|) W volume :=
          (hφ_int.sub hv_int).norm
        have hexp : ∫ z in W, (|φ z - v z| - avg) ^ 2 =
            (∫ z in W, (φ z - v z) ^ 2) - 2 * avg * (∫ z in W, |φ z - v z|) + V * avg ^ 2 := by
          have ha : IntegrableOn (fun z ↦ (φ z - v z) ^ 2 - 2 * avg * |φ z - v z|) W volume :=
            hdiff_sq.sub (habs_int.const_mul _)
          have hb : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ avg ^ 2) W volume :=
            integrableOn_const hW_fin
          calc ∫ z in W, (|φ z - v z| - avg) ^ 2
              = ∫ z in W, (((φ z - v z) ^ 2 - 2 * avg * |φ z - v z|) + avg ^ 2) :=
                setIntegral_congr_fun hW.isOpen.measurableSet fun z _ ↦ by
                  rw [sub_sq, sq_abs]; ring
            _ = (∫ z in W, ((φ z - v z) ^ 2 - 2 * avg * |φ z - v z|)) + ∫ _ in W, avg ^ 2 :=
                integral_add ha hb
            _ = (∫ z in W, (φ z - v z) ^ 2) - 2 * avg * (∫ z in W, |φ z - v z|) + V * avg ^ 2 := by
                rw [integral_sub hdiff_sq (habs_int.const_mul _), integral_const_mul,
                  setIntegral_const, smul_eq_mul]
        rw [hexp] at hnn
        have hmul : V * avg = ∫ z in W, |φ z - v z| := mul_div_cancel₀ _ hVpos.ne'
        nlinarith [sq_nonneg avg, hmul]
    have hset_le : ∫ z in W, (φ z - v z) ^ 2 ≤ ∫ z, (φ z - v z) ^ 2 :=
      setIntegral_le_integral hφv_sq_all (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hcs_lt : (∫ z in W, |φ z - v z|) ^ 2 ≤ (Real.sqrt V * (ε / M_err)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hV_nn]
      exact hcs_sq.trans (mul_le_mul_of_nonneg_left (hset_le.trans hφ_L2.le) hV_nn)
    have hle_abs : |∫ z in W, (v z - φ z)| ≤ ∫ z in W, |φ z - v z| := by
      calc |∫ z in W, (v z - φ z)|
          ≤ ∫ z in W, |v z - φ z| := abs_integral_le_integral_abs
        _ = ∫ z in W, |φ z - v z| :=
            setIntegral_congr_fun hW.isOpen.measurableSet fun z _ ↦ abs_sub_comm _ _
    have hint_nn : 0 ≤ ∫ z in W, |φ z - v z| :=
      setIntegral_nonneg hW.isOpen.measurableSet fun _ _ ↦ abs_nonneg _
    rw [hsub_eq]
    have hprod_nn : 0 ≤ Real.sqrt V * (ε / M_err) := by positivity
    nlinarith [hle_abs, hcs_lt, hint_nn, hprod_nn]
  -- Bound `|ℰ(w, φ) - ℰ(w, v)| ≤ √Ew * (ε / M_err)`.
  have hE_split : nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ -
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ w v =
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ w (fun z ↦ φ z - v z) := by
    have h1 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hw_dom hφ_dom
    have h2 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hw_dom hv_dom
    have h3 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hw_dom hdiff_dom
    have hi1 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hw_dom hφ_dom
    have hi2 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hw_dom hv_dom
    rw [h1, h2, h3, ← integral_sub hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
  have hE_cs : |nonlocalEuclideanDirichletForm β α ψ κ Set.univ w (fun z ↦ φ z - v z)| ≤
      Real.sqrt Ew * (ε / M_err) := by
    have hsq := sq_nonlocalEuclideanDirichletForm_le hψ hκ hw_dom hdiff_dom
    have hbd : (nonlocalEuclideanDirichletForm β α ψ κ Set.univ w (fun z ↦ φ z - v z)) ^ 2 ≤
        (Real.sqrt Ew * (ε / M_err)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hEw_nn]
      exact hsq.trans (mul_le_mul_of_nonneg_left hφ_E.le hEw_nn)
    have hprod_nn : 0 ≤ Real.sqrt Ew * (ε / M_err) := by positivity
    nlinarith [sq_abs (nonlocalEuclideanDirichletForm β α ψ κ Set.univ w (fun z ↦ φ z - v z)),
      abs_nonneg (nonlocalEuclideanDirichletForm β α ψ κ Set.univ w (fun z ↦ φ z - v z))]
  have hsup := hw_super hφ_supp hφ_W hφ_lip hφ_nn
  have h1 := (abs_le.mp hint_diff).2
  have h2 := (abs_le.mp hE_cs).2
  have hmul_c : c_bar * (Real.sqrt V * (ε / M_err)) +
      (1 / 2 : ℝ) * (Real.sqrt Ew * (ε / M_err)) ≤ ε := by
    have hfac : c_bar * (Real.sqrt V * (ε / M_err)) +
        (1 / 2 : ℝ) * (Real.sqrt Ew * (ε / M_err)) =
        (c_bar * Real.sqrt V + (1 / 2 : ℝ) * Real.sqrt Ew) * (ε / M_err) := by ring
    rw [hfac, mul_div_assoc', div_le_iff₀ hMerr_pos]
    dsimp only [M_err]; nlinarith [hε]
  have hc_step : c_bar * (∫ z in W, v z) - c_bar * (∫ z in W, φ z) ≤
      c_bar * (Real.sqrt V * (ε / M_err)) := by
    have := mul_le_mul_of_nonneg_left h1 hc_bar; linarith
  linarith

end LocalizedDirichletEnergy

/-! ### 3. Pointwise Parabolic Barrier Comparison Theorem -/

section ParabolicComparison

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma norm_bochner_Ioc_avg_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} (hF : Continuous F) {a δ : ℝ} (hδ : 0 < δ) {c : ℝ} {η : ℝ}
    (hη : ∀ r ∈ Ioc a (a + δ), ‖F r - F c‖ ≤ η) :
    ‖δ⁻¹ • (∫ r in Ioc a (a + δ), F r) - F c‖ ≤ η := by
  have hint : IntegrableOn F (Ioc a (a + δ)) volume :=
    hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hconst : IntegrableOn (fun _ : ℝ ↦ F c) (Ioc a (a + δ)) volume :=
    integrableOn_const (by simp)
  have hvol : (volume : Measure ℝ).real (Ioc a (a + δ)) = δ := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hδ.le]
  have hrew : δ⁻¹ • (∫ r in Ioc a (a + δ), F r) - F c =
      δ⁻¹ • ∫ r in Ioc a (a + δ), (F r - F c) := by
    rw [integral_sub hint hconst, setIntegral_const, hvol, smul_sub, smul_smul,
      inv_mul_cancel₀ hδ.ne', one_smul]
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  have hbound : ‖∫ r in Ioc a (a + δ), (F r - F c)‖ ≤ ∫ _ in Ioc a (a + δ), η := by
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_on (hint.sub hconst).norm (integrableOn_const (by simp))
      measurableSet_Ioc hη
  rw [setIntegral_const, hvol, smul_eq_mul] at hbound
  calc δ⁻¹ * ‖∫ r in Ioc a (a + δ), (F r - F c)‖
      ≤ δ⁻¹ * (δ * η) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hδ.le)
    _ = η := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]

private lemma timeAvgKilled_l1_le_one (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_nn : ∀ ξ, 0 ≤ f₀ ξ) (hf₀_int : Integrable f₀ (volume.restrict D))
    (hf₀_l1 : ∫ ξ in D, f₀ ξ = 1)
    {s δ : ℝ} (hs0 : 0 ≤ s) (hδ_pos : 0 < δ) :
    let u_rep : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ δ⁻¹ * timeAvgKilled pD D s (s + δ) f₀ z
    Integrable u_rep volume ∧ ∫ z, u_rep z ≤ 1 := by
  intro u_rep
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hu_rep_zero : ∀ z, z ∉ D → u_rep z = 0 := fun z hz ↦ by
    dsimp only [u_rep]; rw [timeAvgKilled_of_notMem pD hz, mul_zero]
  have hF_int : ∀ r ∈ Ioc s (s + δ),
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD D r q.1 q.2 * f₀ q.2) ((volume.restrict D).prod (volume.restrict D)) := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_le_of_lt hs0 hr.1
    have hmeas_q : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ pD D r q.1 q.2 * f₀ q.2) :=
      (hp.measurable.comp (measurable_const.prodMk measurable_id)).mul
        (hf₀_meas.comp measurable_snd)
    rw [integrable_prod_iff' hmeas_q.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ξ ↦ ?_, ?_⟩
    · have heq : (fun z ↦ pD D r z ξ * f₀ ξ) = fun z ↦ f₀ ξ * pD D r ξ z :=
        funext fun z ↦ by rw [hp.symm hr_pos z ξ, mul_comm]
      rw [heq]; exact (hp.integrableOn hr_pos ξ).const_mul _
    · refine hf₀_int.mono' (MeasureTheory.StronglyMeasurable.integral_prod_left
          hmeas_q.norm.stronglyMeasurable).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
      have hnn_int : 0 ≤ ∫ z in D, ‖pD D r z ξ * f₀ ξ‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn_int]
      have heq : ∫ z in D, ‖pD D r z ξ * f₀ ξ‖ =
          f₀ ξ * survivalProb (pD D) D r ξ volume := by
        rw [survivalProb_apply, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hr_pos z ξ) (hf₀_nn ξ)),
          hp.symm hr_pos z ξ, mul_comm]
      rw [heq]
      exact mul_le_of_le_one_right (hf₀_nn ξ) (hp.survivalProb_le_one hr_pos ξ)
  have hslice : ∀ r ∈ Ioc s (s + δ),
      IntegrableOn (fun z ↦ ∫ ξ in D, pD D r z ξ * f₀ ξ) D volume ∧
        ∫ z in D, (∫ ξ in D, pD D r z ξ * f₀ ξ) ≤ 1 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_le_of_lt hs0 hr.1
    have hi := hF_int r hr
    refine ⟨hi.integral_prod_left, ?_⟩
    rw [integral_integral_swap hi]
    have hle : ∫ ξ in D, (∫ z in D, pD D r z ξ * f₀ ξ) ≤ ∫ ξ in D, f₀ ξ := by
      refine integral_mono hi.integral_prod_right hf₀_int fun ξ ↦ ?_
      have heq : ∫ z in D, pD D r z ξ * f₀ ξ = f₀ ξ * survivalProb (pD D) D r ξ volume := by
        rw [survivalProb_apply, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [hp.symm hr_pos z ξ, mul_comm]
      rw [heq]
      exact mul_le_of_le_one_right (hf₀_nn ξ) (hp.survivalProb_le_one hr_pos ξ)
    exact hle.trans hf₀_l1.le
  have hmeas_rz : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ ξ in D, pD D q.1 q.2 ξ * f₀ ξ) := by
    have hj : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ pD D q.1.1 q.1.2 q.2 * f₀ q.2) :=
      (hp.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        (hf₀_meas.comp measurable_snd)
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  have hprod_rz : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ ξ in D, pD D q.1 q.2 ξ * f₀ ξ)
      ((volume.restrict (Ioc s (s + δ))).prod (volume.restrict D)) := by
    rw [integrable_prod_iff hmeas_rz.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ (hslice r hr).1), ?_⟩
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (hmeas_rz.norm.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ ?_))
    have hr_pos : 0 < r := lt_of_le_of_lt hs0 hr.1
    have hnn_int : 0 ≤ ∫ z in D, ‖∫ ξ in D, pD D r z ξ * f₀ ξ‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn_int]
    have heq : ∫ z in D, ‖∫ ξ in D, pD D r z ξ * f₀ ξ‖ =
        ∫ z in D, ∫ ξ in D, pD D r z ξ * f₀ ξ :=
      integral_congr_ae (ae_of_all _ fun z ↦ Real.norm_of_nonneg
        (setIntegral_nonneg hD.measurableSet fun ξ _ ↦
          mul_nonneg (hp.nonneg hr_pos z ξ) (hf₀_nn ξ)))
    rw [heq]; exact (hslice r hr).2
  have hu_int_D : IntegrableOn u_rep D volume := by
    have h1 : IntegrableOn (fun z ↦ δ⁻¹ * ∫ r in Ioc s (s + δ),
        ∫ ξ in D, pD D r z ξ * f₀ ξ) D volume :=
      hprod_rz.integral_prod_right.const_mul δ⁻¹
    refine h1.congr_fun (fun z hz ↦ ?_) hD.measurableSet
    dsimp only [u_rep]; rw [timeAvgKilled_of_mem pD hz]
  have hu_int_all : Integrable u_rep volume := by
    have heq : u_rep = D.indicator u_rep := by
      ext z; by_cases hz : z ∈ D
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, hu_rep_zero z hz]
    rw [heq]; exact (integrable_indicator_iff hD.measurableSet).mpr hu_int_D
  refine ⟨hu_int_all, ?_⟩
  have h1 : ∫ z, u_rep z = δ⁻¹ * ∫ r in Ioc s (s + δ),
      ∫ z in D, ∫ ξ in D, pD D r z ξ * f₀ ξ := by
    have heq1 : ∫ z, u_rep z = ∫ z in D, u_rep z := by
      rw [← integral_indicator hD.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ D
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, hu_rep_zero z hz]
    rw [heq1]
    have heq2 : ∫ z in D, u_rep z =
        δ⁻¹ * ∫ z in D, ∫ r in Ioc s (s + δ), ∫ ξ in D, pD D r z ξ * f₀ ξ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hD.measurableSet fun z hz ↦ by
        dsimp only [u_rep]; rw [timeAvgKilled_of_mem pD hz]
    rw [heq2, ← integral_integral_swap hprod_rz]
  rw [h1]
  have h2 : ∫ r in Ioc s (s + δ), (∫ z in D, ∫ ξ in D, pD D r z ξ * f₀ ξ) ≤
      ∫ _ in Ioc s (s + δ), (1 : ℝ) :=
    setIntegral_mono_on hprod_rz.integral_prod_left (integrableOn_const (by simp))
      measurableSet_Ioc fun r hr ↦ (hslice r hr).2
  rw [setIntegral_const, show (volume : Measure ℝ).real (Ioc s (s + δ)) = δ by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hδ_pos.le],
    smul_eq_mul, mul_one] at h2
  calc δ⁻¹ * ∫ r in Ioc s (s + δ), ∫ z in D, ∫ ξ in D, pD D r z ξ * f₀ ξ
      ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ_pos.le)
    _ = 1 := inv_mul_cancel₀ hδ_pos.ne'

private lemma mollified_excess_decay (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hD : HasLocalInwardTranslation D) (hW : HasLocalInwardTranslation W)
    (hW_sub : W ⊆ D) (hW_bdd : Bornology.IsBounded W)
    {x y : EuclideanSpace ℝ (Fin d)} {r₁ r₂ ε : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hW_ball : W ⊆ Metric.ball x r₁) (hBε_sub_D : Metric.ball y ε ⊆ D)
    (hdisj_ε : Disjoint (Metric.ball x r₂) (Metric.ball y ε))
    {t δ : ℝ} (hδ : δ ∈ Ioo 0 (t / 2))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_nn : ∀ z, 0 ≤ w z) (hw_DW : ∀ z ∈ D \ W, 1 ≤ w z)
    {c_bar M₁ J_sup M : ℝ} (hc_bar : 0 < c_bar)
    (_hM₁ : 0 ≤ M₁) (hJ_nn : 0 ≤ J_sup) (hM_nn : 0 ≤ M)
    (hM₁_le : M₁ ≤ M) (hJc_le : J_sup ≤ M * c_bar)
    (hw_super : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ z, 0 ≤ φ z) →
      c_bar * ∫ z in W, φ z ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ)
    (hker_bd : ∀ r ∈ Ioc 0 t, ∀ z ∈ (D \ W) ∩ Metric.ball x r₂, ∀ ξ ∈ Metric.ball y ε,
      pD D r z ξ ≤ M₁)
    (hJ_bd : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      r₂ - r₁ ≤ ‖z₁ - z₂‖ → stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ J_sup)
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_nn : ∀ ξ, 0 ≤ f₀ ξ) (hf₀_int : Integrable f₀ (volume.restrict D))
    (hf₀_l1 : ∫ ξ in D, f₀ ξ = 1) (hf₀_out : ∀ ξ, ξ ∉ Metric.ball y ε → f₀ ξ = 0)
    (fLp : Lp ℝ 2 (volume.restrict D))
    (hf₀_ae : f₀ =ᵐ[volume.restrict D] (fLp : EuclideanSpace ℝ (Fin d) → ℝ)) :
    let S₀ := (killedSemigroup hsys hD.isOpen).toStronglyContinuousSemigroup
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ M * w z
    have hg_meas : Measurable g := measurable_const.mul hw_dom.1
    have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ mul_nonneg hM_nn (hw_nn z)
    ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn
        (δ⁻¹ • ∫ r in Ioc (t - δ) t, S₀.realOperator r fLp)‖ ≤
      ‖δ⁻¹ • (∫ r in Ioc 0 δ, S₀.realOperator r fLp) - fLp‖ := by
  intro S₀ g hg_meas hg_nn
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  let S := killedSemigroup hsys hD.isOpen
  have hδ_pos : 0 < δ := hδ.1
  have hmild := S₀.isMildSolution_realOperator fLp
  have hint_dom : (∫ r in Ioc 0 δ, S₀.realOperator r fLp) ∈ S₀.generator.domain :=
    hmild.integral_mem_domain hδ_pos.le
  let u₀ : Lp ℝ 2 (volume.restrict D) := δ⁻¹ • ∫ r in Ioc 0 δ, S₀.realOperator r fLp
  have hu₀_dom : u₀ ∈ S₀.domain := by
    rw [← S₀.generator_domain]; exact S₀.generator.domain.smul_mem δ⁻¹ hint_dom
  let u : ℝ → Lp ℝ 2 (volume.restrict D) := fun s ↦ S₀.realOperator s u₀
  have hu_eq_avg : ∀ s ≥ 0,
      u s = δ⁻¹ • ∫ r in Ioc s (s + δ), S₀.realOperator r fLp := fun s hs ↦ by
    have hcont_f : Continuous (fun r ↦ S₀.realOperator r fLp) :=
      S₀.continuous_realOperator_apply fLp
    have hi0 : IntegrableOn (fun r ↦ S₀.realOperator r fLp) (Ioc 0 δ) volume :=
      hcont_f.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hcomm : S₀.realOperator s (∫ r in Ioc 0 δ, S₀.realOperator r fLp) =
        ∫ r in Ioc 0 δ, S₀.realOperator s (S₀.realOperator r fLp) :=
      ((S₀.realOperator s).integral_comp_comm hi0).symm
    dsimp only [u, u₀]
    rw [map_smul, hcomm]
    congr 1
    have hadd_eq : ∫ r in Ioc 0 δ, S₀.realOperator s (S₀.realOperator r fLp) =
        ∫ r in Ioc 0 δ, S₀.realOperator (s + r) fLp :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        (S₀.realOperator_add_apply s r hs hr.1.le fLp).symm
    rw [hadd_eq]
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun r ↦ (Ioc s (s + δ)).indicator (fun r' ↦ S₀.realOperator r' fLp) r) s
    rw [integral_indicator measurableSet_Ioc] at hshift
    rw [← hshift, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    have hmem_iff : s + r ∈ Ioc s (s + δ) ↔ r ∈ Ioc 0 δ := by
      simp only [mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
    by_cases hr : r ∈ Ioc 0 δ
    · dsimp only; rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hmem_iff.mpr hr)]
    · dsimp only; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (mt hmem_iff.mp hr)]
  let F : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn (u s)‖ ^ 2
  have hF_cont : ContinuousOn F (Icc 0 (t - δ)) := by
    have hlip_e : Continuous (fun v : Lp ℝ 2 (volume.restrict D) ↦
        excessLp hW.isOpen.measurableSet hg_meas hg_nn v) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun v₁ v₂ ↦ by
        simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
          norm_excessLp_sub_le hW.isOpen.measurableSet hg_meas hg_nn v₁ v₂).continuous
    exact (continuous_const.mul ((hlip_e.comp
      (S₀.continuous_realOperator_apply u₀)).norm.pow 2)).continuousOn
  have hu_mem_dom : ∀ s : ℝ, u s ∈ S₀.generator.domain := fun s ↦ by
    rw [S₀.generator_domain]; exact S₀.realOperator_mem_domain hu₀_dom
  have hF_deriv : ∀ s ∈ interior (Icc 0 (t - δ)),
      HasDerivWithinAt F
        ⟪excessLp hW.isOpen.measurableSet hg_meas hg_nn (u s),
          S₀.generator ⟨u s, hu_mem_dom s⟩⟫_ℝ
        (interior (Icc 0 (t - δ))) s := fun s hs ↦ by
    rw [interior_Icc] at hs ⊢
    have hd_ici := S₀.realOperator_hasDerivWithinAt_Ici ⟨u₀, hu₀_dom⟩ hs.1.le
    have hd : HasDerivWithinAt u (S₀.generator ⟨u s, hu_mem_dom s⟩) (Ioo 0 (t - δ)) s :=
      hd_ici.mono (fun r (hr : r ∈ Ioo 0 (t - δ)) ↦ hr.1.le)
    exact hasDerivWithinAt_half_sq_excessLp hW.isOpen.measurableSet hg_meas hg_nn hd
  have hF_nonpos : ∀ s ∈ interior (Icc 0 (t - δ)),
      ⟪excessLp hW.isOpen.measurableSet hg_meas hg_nn (u s),
        S₀.generator ⟨u s, hu_mem_dom s⟩⟫_ℝ ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hsd : s + δ ≤ t := by linarith [hs.2]
    let u_rep : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ δ⁻¹ * timeAvgKilled pD D s (s + δ) f₀ z
    obtain ⟨htavg_meas, htavg_ae⟩ :=
      timeAvgKilled_ae_eq_bochner hsys hD.isOpen (a := s) (b := s + δ) hs0 (by linarith)
        fLp hf₀_meas hf₀_ae
    have hu_rep_meas : Measurable u_rep := measurable_const.mul htavg_meas
    have hu_rep_ae : u_rep =ᵐ[volume.restrict D] (u s : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [hu_eq_avg s hs0]
      filter_upwards [htavg_ae, Lp.coeFn_smul δ⁻¹ (∫ r in Ioc s (s + δ), S₀.realOperator r fLp)]
        with z hz hsm
      dsimp only [u_rep]
      rw [hsm, Pi.smul_apply, smul_eq_mul, hz]
    have hu_rep_zero : ∀ z, z ∉ D → u_rep z = 0 := fun z hz ↦ by
      dsimp only [u_rep]; rw [timeAvgKilled_of_notMem pD hz, mul_zero]
    have hu_rep_nn : ∀ z, 0 ≤ u_rep z := fun z ↦
      mul_nonneg (inv_nonneg.mpr hδ_pos.le)
        (timeAvgKilled_nonneg hsys hD.isOpen hs0 (fun ξ _ ↦ hf₀_nn ξ) z)
    have hu_rep_L2 : MemLp u_rep 2 volume := by
      have hmemD : MemLp u_rep 2 (volume.restrict D) := (Lp.memLp (u s)).ae_eq hu_rep_ae.symm
      rw [memLp_two_iff_integrable_sq hu_rep_meas.aestronglyMeasurable]
      have h1 : IntegrableOn (fun z ↦ u_rep z ^ 2) D volume := hmemD.integrable_sq
      have heq : (fun z ↦ u_rep z ^ 2) = D.indicator (fun z ↦ u_rep z ^ 2) := by
        ext z; by_cases hz : z ∈ D
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz, hu_rep_zero z hz, sq, zero_mul]
      rw [heq]; exact (integrable_indicator_iff hD.isOpen.measurableSet).mpr h1
    have hu_rep_dom : u_rep ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      have hmem_form : u s ∈ semigroupFormDom S :=
        (mem_semigroupFormDom_of_mem_generator (killedSemigroup_inner_comm hsys hD.isOpen)
          ⟨u s, hu_mem_dom s⟩).1
      exact (semigroupFormDom_killed_iff hsys hD hu_rep_meas hu_rep_ae
        (ae_of_all _ hu_rep_zero)).mp hmem_form
    have hu_rep_l1 := timeAvgKilled_l1_le_one hsys hD.isOpen hf₀_meas hf₀_nn hf₀_int hf₀_l1
      hs0 hδ_pos
    have hu_out_W : ∀ z ∈ Metric.ball x r₂ \ W, u_rep z ≤ M * w z := fun z ⟨hzB, hzW⟩ ↦ by
      by_cases hzD : z ∈ D
      · have hle1 : u_rep z ≤ M₁ := by
          dsimp only [u_rep]
          rw [timeAvgKilled_of_mem pD hzD]
          have hinner : ∀ r ∈ Ioc s (s + δ), ∫ ξ in D, pD D r z ξ * f₀ ξ ≤ M₁ := fun r hr ↦ by
            have hr_pos : 0 < r := lt_of_le_of_lt hs0 hr.1
            have hr_Ioc : r ∈ Ioc 0 t := ⟨hr_pos, hr.2.trans hsd⟩
            have hint_pf : IntegrableOn (fun ξ ↦ pD D r z ξ * f₀ ξ) D volume := by
              refine (hf₀_int.const_mul M₁).mono'
                (((hp.integrableOn hr_pos z).1).mul hf₀_meas.aestronglyMeasurable)
                ((ae_restrict_iff' hD.isOpen.measurableSet).mpr (ae_of_all _ fun ξ _ ↦ ?_))
              rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hr_pos z ξ) (hf₀_nn ξ))]
              by_cases hξ : ξ ∈ Metric.ball y ε
              · exact mul_le_mul_of_nonneg_right
                  (hker_bd r hr_Ioc z ⟨⟨hzD, hzW⟩, hzB⟩ ξ hξ) (hf₀_nn ξ)
              · rw [hf₀_out ξ hξ, mul_zero, mul_zero]
            calc ∫ ξ in D, pD D r z ξ * f₀ ξ
                ≤ ∫ ξ in D, M₁ * f₀ ξ := by
                  refine setIntegral_mono_on hint_pf (hf₀_int.const_mul M₁)
                    hD.isOpen.measurableSet fun ξ _ ↦ ?_
                  by_cases hξ : ξ ∈ Metric.ball y ε
                  · exact mul_le_mul_of_nonneg_right
                      (hker_bd r hr_Ioc z ⟨⟨hzD, hzW⟩, hzB⟩ ξ hξ) (hf₀_nn ξ)
                  · rw [hf₀_out ξ hξ, mul_zero, mul_zero]
              _ = M₁ := by rw [integral_const_mul, hf₀_l1, mul_one]
          have hmeas_in : Measurable (fun r ↦ ∫ ξ in D, pD D r z ξ * f₀ ξ) := by
            have hj : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                pD D q.1 z q.2 * f₀ q.2) :=
              (hp.measurable.comp (measurable_fst.prodMk
                (measurable_const.prodMk measurable_snd))).mul (hf₀_meas.comp measurable_snd)
            exact hj.stronglyMeasurable.integral_prod_right.measurable
          have hint_in : IntegrableOn (fun r ↦ ∫ ξ in D, pD D r z ξ * f₀ ξ)
              (Ioc s (s + δ)) volume :=
            (integrableOn_const (C := M₁) (by simp)).mono' hmeas_in.aestronglyMeasurable
              ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ by
                have hr_pos : 0 < r := lt_of_le_of_lt hs0 hr.1
                rw [Real.norm_of_nonneg (setIntegral_nonneg hD.isOpen.measurableSet fun ξ _ ↦
                  mul_nonneg (hp.nonneg hr_pos z ξ) (hf₀_nn ξ))]
                exact hinner r hr))
          have hle_int : ∫ r in Ioc s (s + δ), (∫ ξ in D, pD D r z ξ * f₀ ξ) ≤
              ∫ _ in Ioc s (s + δ), M₁ :=
            setIntegral_mono_on hint_in (integrableOn_const (by simp)) measurableSet_Ioc hinner
          rw [setIntegral_const, show (volume : Measure ℝ).real (Ioc s (s + δ)) = δ by
            simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hδ_pos.le],
            smul_eq_mul] at hle_int
          calc δ⁻¹ * ∫ r in Ioc s (s + δ), ∫ ξ in D, pD D r z ξ * f₀ ξ
              ≤ δ⁻¹ * (δ * M₁) := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hδ_pos.le)
            _ = M₁ := by rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
        calc u_rep z ≤ M₁ := hle1
          _ ≤ M := hM₁_le
          _ ≤ M * w z := le_mul_of_one_le_right hM_nn (hw_DW z ⟨hzD, hzW⟩)
      · rw [hu_rep_zero z hzD]; exact mul_nonneg hM_nn (hw_nn z)
    let v_rep : EuclideanSpace ℝ (Fin d) → ℝ := W.indicator (fun z ↦ max (u_rep z - M * w z) 0)
    obtain ⟨hv_dom, hv_L2, _, hE_diff_lb⟩ :=
      dirichletForm_excess_lower hsys.admissible hW.isOpen hW_bdd hr₁ hr₁₂ hW_ball
        hu_rep_dom hu_rep_nn hu_rep_l1.1 hu_rep_l1.2 hu_rep_L2 hw_dom hw_nn hM_nn hJ_nn
        hu_out_W hJ_bd
    have hv_nn : ∀ z, 0 ≤ v_rep z := fun z ↦ by
      dsimp only [v_rep]; by_cases hz : z ∈ W
      · rw [Set.indicator_of_mem hz]; exact le_max_right _ _
      · rw [Set.indicator_of_notMem hz]
    have hv_zero_W : ∀ z, z ∉ W → v_rep z = 0 := fun z hz ↦ Set.indicator_of_notMem hz _
    have hv_zero_D : ∀ᵐ z ∂volume, z ∉ D → v_rep z = 0 :=
      ae_of_all _ fun z hz ↦ hv_zero_W z (fun hm ↦ hz (hW_sub hm))
    have hv_ae_D : v_rep =ᵐ[volume.restrict D]
        (excessLp hW.isOpen.measurableSet hg_meas hg_nn (u s) :
          EuclideanSpace ℝ (Fin d) → ℝ) := by
      filter_upwards [hu_rep_ae,
        (memLp_excessOn hW.isOpen.measurableSet hg_meas hg_nn (u s)).coeFn_toLp] with z hz he
      dsimp only [v_rep, excessLp]
      rw [he]; by_cases hzW : z ∈ W
      · simp only [Set.indicator_of_mem hzW, g, hz]
      · simp only [Set.indicator_of_notMem hzW]
    have hv_form : excessLp hW.isOpen.measurableSet hg_meas hg_nn (u s) ∈ semigroupFormDom S :=
      (semigroupFormDom_killed_iff hsys hD hv_dom.1 hv_ae_D hv_zero_D).mpr hv_dom
    have hu_form : u s ∈ semigroupFormDom S :=
      (mem_semigroupFormDom_of_mem_generator (killedSemigroup_inner_comm hsys hD.isOpen)
        ⟨u s, hu_mem_dom s⟩).1
    have hbilin := semigroupFormBilin_killed_eq hsys hD hu_form hv_form hu_rep_meas hv_dom.1
      hu_rep_ae hv_ae_D (ae_of_all _ hu_rep_zero) hv_zero_D
    have hgen_eq := semigroupFormBilin_eq_neg_inner_generator
      (killedSemigroup_inner_comm hsys hD.isOpen) ⟨u s, hu_mem_dom s⟩ hv_form
    have hEw_lb := dirichletForm_barrier_lower_of_ccLip hsys.admissible hW hW_bdd
      hw_dom hv_dom hv_L2 hv_nn hv_zero_W hc_bar.le hw_super
    have hE_split : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u_rep v_rep =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun z ↦ u_rep z - M * w z) v_rep +
          M * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w v_rep := by
      have humw_dom := mem_nonlocalEuclideanDirichletDomain_sub hψ hκ hu_rep_dom
        (mem_nonlocalEuclideanDirichletDomain_const_mul hw_dom M)
      have h1 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu_rep_dom hv_dom
      have h2 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ humw_dom hv_dom
      have h3 := nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hw_dom hv_dom
      have hi2 :=
        integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ humw_dom hv_dom
      have hi3 :=
        integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hw_dom hv_dom
      rw [h1, h2, h3, ← integral_const_mul, ← integral_add hi2 (hi3.const_mul M)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
    have hv_int_nn : 0 ≤ ∫ z in W, v_rep z :=
      setIntegral_nonneg hW.isOpen.measurableSet fun z _ ↦ hv_nn z
    have hEw_M : M * c_bar * ∫ z in W, v_rep z ≤
        (1 / 2 : ℝ) * (M * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w v_rep) := by
      have := mul_le_mul_of_nonneg_left hEw_lb hM_nn; linarith
    have hE_tot_nn : 0 ≤ (1 / 2 : ℝ) *
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u_rep v_rep := by
      rw [hE_split]
      have hJm : J_sup * ∫ z in W, v_rep z ≤ M * c_bar * ∫ z in W, v_rep z :=
        mul_le_mul_of_nonneg_right hJc_le hv_int_nn
      linarith
    rw [real_inner_comm]
    linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (t - δ))
    hF_cont hF_deriv hF_nonpos
  have hFt_le_F0 : F (t - δ) ≤ F 0 :=
    hanti ⟨le_rfl, by linarith [hδ.2]⟩ ⟨by linarith [hδ.2], le_rfl⟩ (by linarith [hδ.2])
  have hF0_le : F 0 ≤ (1 / 2 : ℝ) * ‖u 0 - fLp‖ ^ 2 := by
    dsimp only [F]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [norm_sq_Lp_eq_integral_sq, norm_sq_Lp_eq_integral_sq]
    refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
    filter_upwards [(memLp_excessOn hW.isOpen.measurableSet hg_meas hg_nn (u 0)).coeFn_toLp,
      Lp.coeFn_sub (u 0) fLp, hf₀_ae] with z he hsub hf
    rw [show (excessLp hW.isOpen.measurableSet hg_meas hg_nn (u 0) :
      EuclideanSpace ℝ (Fin d) → ℝ) z =
      W.indicator (fun w ↦ max ((u 0 : EuclideanSpace ℝ (Fin d) → ℝ) w - g w) 0) z from he,
      hsub, Pi.sub_apply]
    by_cases hzW : z ∈ W
    · rw [Set.indicator_of_mem hzW]
      have hz_notBy : z ∉ Metric.ball y ε := fun hm ↦
        Set.disjoint_left.mp hdisj_ε (Metric.ball_subset_ball hr₁₂.le (hW_ball hzW)) hm
      have hf0 : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) z = 0 := by
        rw [← hf]; exact hf₀_out z hz_notBy
      rw [hf0, sub_zero]
      have h1 : 0 ≤ max ((u 0 : EuclideanSpace ℝ (Fin d) → ℝ) z - g z) 0 := le_max_right _ _
      have h2 : max ((u 0 : EuclideanSpace ℝ (Fin d) → ℝ) z - g z) 0 ≤
          |(u 0 : EuclideanSpace ℝ (Fin d) → ℝ) z| :=
        max_le (by linarith [le_abs_self ((u 0 : EuclideanSpace ℝ (Fin d) → ℝ) z), hg_nn z])
          (abs_nonneg _)
      nlinarith [sq_abs ((u 0 : EuclideanSpace ℝ (Fin d) → ℝ) z)]
    · rw [Set.indicator_of_notMem hzW, sq, zero_mul]; exact sq_nonneg _
  have hu0_eq : u 0 = u₀ := S₀.realOperator_zero_apply u₀
  have hut_eq : u (t - δ) = δ⁻¹ • ∫ r in Ioc (t - δ) t, S₀.realOperator r fLp := by
    simpa [sub_add_cancel] using hu_eq_avg (t - δ) (by linarith [hδ.2])
  have hsq_le : ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn
      (δ⁻¹ • ∫ r in Ioc (t - δ) t, S₀.realOperator r fLp)‖ ^ 2 ≤ ‖u₀ - fLp‖ ^ 2 := by
    have h1 : F (t - δ) ≤ (1 / 2 : ℝ) * ‖u 0 - fLp‖ ^ 2 := hFt_le_F0.trans hF0_le
    dsimp only [F] at h1
    rw [hut_eq, hu0_eq] at h1
    linarith
  have _ := hBε_sub_D
  nlinarith [norm_nonneg (excessLp hW.isOpen.measurableSet hg_meas hg_nn
    (δ⁻¹ • ∫ r in Ioc (t - δ) t, S₀.realOperator r fLp)), norm_nonneg (u₀ - fLp)]

private lemma excess_norm_zero_of_barrier (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hD : HasLocalInwardTranslation D) (hW : HasLocalInwardTranslation W)
    (hW_sub : W ⊆ D) (hW_bdd : Bornology.IsBounded W)
    {x y : EuclideanSpace ℝ (Fin d)}
    {r₁ r₂ ε : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hW_ball : W ⊆ Metric.ball x r₁) (hBε_sub_D : Metric.ball y ε ⊆ D)
    (hdisj_ε : Disjoint (Metric.ball x r₂) (Metric.ball y ε))
    {t : ℝ} (ht : 0 < t)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_nn : ∀ z, 0 ≤ w z) (hw_DW : ∀ z ∈ D \ W, 1 ≤ w z)
    {c_bar M₁ J_sup M : ℝ} (hc_bar : 0 < c_bar) (hM₁ : 0 ≤ M₁) (hJ_nn : 0 ≤ J_sup)
    (hM_nn : 0 ≤ M) (hM₁_le : M₁ ≤ M) (hJc_le : J_sup ≤ M * c_bar)
    (hw_super : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ z, 0 ≤ φ z) →
      c_bar * ∫ z in W, φ z ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ)
    (hker_bd : ∀ r ∈ Ioc 0 t, ∀ z ∈ (D \ W) ∩ Metric.ball x r₂, ∀ ξ ∈ Metric.ball y ε,
      pD D r z ξ ≤ M₁)
    (hJ_bd : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      r₂ - r₁ ≤ ‖z₁ - z₂‖ → stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ J_sup)
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_meas : Measurable f₀) (hf₀_nn : ∀ ξ, 0 ≤ f₀ ξ)
    (hf₀_int : Integrable f₀ (volume.restrict D)) (hf₀_l1 : ∫ ξ in D, f₀ ξ = 1)
    (hf₀_out : ∀ ξ, ξ ∉ Metric.ball y ε → f₀ ξ = 0)
    (fLp : Lp ℝ 2 (volume.restrict D))
    (hf₀_ae : f₀ =ᵐ[volume.restrict D] (fLp : EuclideanSpace ℝ (Fin d) → ℝ)) :
    let S₀ := (killedSemigroup hsys hD.isOpen).toStronglyContinuousSemigroup
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ M * w z
    have hg_meas : Measurable g := measurable_const.mul hw_dom.1
    have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ mul_nonneg hM_nn (hw_nn z)
    ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn (S₀.realOperator t fLp)‖ = 0 := by
  intro S₀ g hg_meas hg_nn
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  rw [zero_add]
  have hcont_f : Continuous (fun r ↦ S₀.realOperator r fLp) :=
    S₀.continuous_realOperator_apply fLp
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont_f.continuousAt (x := 0))
    (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hcont_f.continuousAt (x := t))
    (η / 2) (half_pos hη)
  set δ : ℝ := min (t / 4) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ_lt_t2 : δ < t / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_lt_1 : δ < δ₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
  have hδ_lt_2 : δ < δ₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
  have h0_bd : ‖δ⁻¹ • (∫ r in Ioc 0 δ, S₀.realOperator r fLp) - fLp‖ ≤ η / 2 := by
    have h0' := norm_bochner_Ioc_avg_sub_le (a := 0) (c := 0) hcont_f hδ_pos (η := η / 2)
      fun r hr ↦ by
        rw [zero_add] at hr
        have hdist : dist r 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2.trans_lt hδ_lt_1
        exact le_of_lt (by simpa only [dist_eq_norm] using hδ₁ hdist)
    rwa [zero_add, S₀.realOperator_zero_apply] at h0'
  have ht_bd : ‖δ⁻¹ • (∫ r in Ioc (t - δ) t, S₀.realOperator r fLp) -
      S₀.realOperator t fLp‖ ≤ η / 2 := by
    have ht' := norm_bochner_Ioc_avg_sub_le (a := t - δ) (c := t) hcont_f hδ_pos (η := η / 2)
      fun r hr ↦ by
        rw [sub_add_cancel] at hr
        have hdist : dist r t < δ₂ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]; linarith [hr.1]
        exact le_of_lt (by simpa only [dist_eq_norm] using hδ₂ hdist)
    rwa [sub_add_cancel] at ht'
  have htri : ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn (S₀.realOperator t fLp)‖ ≤
      ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn (S₀.realOperator t fLp) -
        excessLp hW.isOpen.measurableSet hg_meas hg_nn
          (δ⁻¹ • ∫ r in Ioc (t - δ) t, S₀.realOperator r fLp)‖ +
      ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn
        (δ⁻¹ • ∫ r in Ioc (t - δ) t, S₀.realOperator r fLp)‖ :=
    norm_le_norm_sub_add _ _
  have hlip : ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn (S₀.realOperator t fLp) -
      excessLp hW.isOpen.measurableSet hg_meas hg_nn
        (δ⁻¹ • ∫ r in Ioc (t - δ) t, S₀.realOperator r fLp)‖ ≤ η / 2 := by
    refine (norm_excessLp_sub_le hW.isOpen.measurableSet hg_meas hg_nn
      (S₀.realOperator t fLp) (δ⁻¹ • ∫ r in Ioc (t - δ) t, S₀.realOperator r fLp)).trans ?_
    rw [norm_sub_rev]; exact ht_bd
  have hdec := (mollified_excess_decay hsys hD hW hW_sub hW_bdd hr₁ hr₁₂ hW_ball
    hBε_sub_D hdisj_ε ⟨hδ_pos, hδ_lt_t2⟩ hw_dom hw_nn hw_DW hc_bar hM₁ hJ_nn hM_nn
    hM₁_le hJc_le hw_super hker_bd hJ_bd hf₀_meas hf₀_nn hf₀_int hf₀_l1 hf₀_out fLp
    hf₀_ae).trans h0_bd
  linarith

private lemma ball_avg_le_of_barrier (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hD : HasLocalInwardTranslation D) (hW : HasLocalInwardTranslation W)
    (hW_sub : W ⊆ D) (hW_bdd : Bornology.IsBounded W)
    {x y : EuclideanSpace ℝ (Fin d)} (hxW : x ∈ W)
    {r₁ r₂ ε : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hε_pos : 0 < ε)
    (hW_ball : W ⊆ Metric.ball x r₁) (hBε_sub_D : Metric.ball y ε ⊆ D)
    (hdisj_ε : Disjoint (Metric.ball x r₂) (Metric.ball y ε))
    {t : ℝ} (ht : 0 < t)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_cont : ContinuousOn w W) (hw_nn : ∀ z, 0 ≤ w z) (hw_DW : ∀ z ∈ D \ W, 1 ≤ w z)
    {c_bar M₁ J_sup M : ℝ} (hc_bar : 0 < c_bar) (hM₁ : 0 ≤ M₁) (hJ_nn : 0 ≤ J_sup)
    (hM_nn : 0 ≤ M) (hM₁_le : M₁ ≤ M) (hJc_le : J_sup ≤ M * c_bar)
    (hw_super : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ z, 0 ≤ φ z) →
      c_bar * ∫ z in W, φ z ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ)
    (hker_bd : ∀ r ∈ Ioc 0 t, ∀ z ∈ (D \ W) ∩ Metric.ball x r₂, ∀ ξ ∈ Metric.ball y ε,
      pD D r z ξ ≤ M₁)
    (hJ_bd : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      r₂ - r₁ ≤ ‖z₁ - z₂‖ → stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ J_sup) :
    (volume.real (Metric.ball y ε))⁻¹ * ∫ ξ in Metric.ball y ε, pD D t x ξ ≤ M * w x := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  let S₀ := (killedSemigroup hsys hD.isOpen).toStronglyContinuousSemigroup
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ M * w z
  have hg_meas : Measurable g := measurable_const.mul hw_dom.1
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ mul_nonneg hM_nn (hw_nn z)
  have hBε_fin : volume (Metric.ball y ε) ≠ ⊤ := measure_ball_lt_top.ne
  have hVε_pos : 0 < volume.real (Metric.ball y ε) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hε_pos),
      measure_ball_lt_top⟩
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball y ε).indicator (fun _ ↦ (volume.real (Metric.ball y ε))⁻¹)
  have hf₀_meas : Measurable f₀ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hf₀_nn : ∀ ξ, 0 ≤ f₀ ξ := fun ξ ↦ by
    dsimp only [f₀]; by_cases h : ξ ∈ Metric.ball y ε
    · rw [Set.indicator_of_mem h]; positivity
    · rw [Set.indicator_of_notMem h]
  have hf₀_out : ∀ ξ, ξ ∉ Metric.ball y ε → f₀ ξ = 0 := fun ξ h ↦ Set.indicator_of_notMem h _
  have hf₀_int : Integrable f₀ (volume.restrict D) :=
    ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const hBε_fin)).integrableOn
  have hf₀_l1 : ∫ ξ in D, f₀ ξ = 1 := by
    have h1 : ∫ ξ in D, f₀ ξ = ∫ ξ in Metric.ball y ε, (volume.real (Metric.ball y ε))⁻¹ := by
      rw [setIntegral_indicator Metric.isOpen_ball.measurableSet,
        Set.inter_eq_right.mpr hBε_sub_D]
    rw [h1, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hVε_pos.ne']
  have hf₀_L2 : MemLp f₀ 2 (volume.restrict D) := by
    rw [memLp_two_iff_integrable_sq hf₀_meas.aestronglyMeasurable]
    have hsq : (fun ξ ↦ f₀ ξ ^ 2) =
        (Metric.ball y ε).indicator (fun _ ↦ ((volume.real (Metric.ball y ε))⁻¹) ^ 2) := by
      ext ξ; dsimp only [f₀]
      by_cases h : ξ ∈ Metric.ball y ε
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, sq, zero_mul]
    rw [hsq]
    exact ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const hBε_fin)).integrableOn
  let fLp : Lp ℝ 2 (volume.restrict D) := hf₀_L2.toLp f₀
  have hf₀_ae : f₀ =ᵐ[volume.restrict D] (fLp : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hf₀_L2.coeFn_toLp.symm
  have hexcess_zero : ‖excessLp hW.isOpen.measurableSet hg_meas hg_nn
      (S₀.realOperator t fLp)‖ = 0 :=
    excess_norm_zero_of_barrier hsys hD hW hW_sub hW_bdd hr₁ hr₁₂ hW_ball hBε_sub_D hdisj_ε
      ht hw_dom hw_nn hw_DW hc_bar hM₁ hJ_nn hM_nn hM₁_le hJc_le hw_super hker_bd hJ_bd
      hf₀_meas hf₀_nn hf₀_int hf₀_l1 hf₀_out fLp hf₀_ae
  have he_ae0 : (excessLp hW.isOpen.measurableSet hg_meas hg_nn
      (S₀.realOperator t fLp) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] 0 := by
    rw [norm_eq_zero.mp hexcess_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict D)
  have hker_ae : ∀ᵐ z ∂volume.restrict W,
      ∫ ξ in D, pD D t z ξ * f₀ ξ ≤ M * w z := by
    have hres : ∀ᵐ z ∂volume.restrict D, z ∈ W → ∫ ξ in D, pD D t z ξ * f₀ ξ ≤ M * w z := by
      have hker_coe := coeFn_kernelCLM hp (t := t.toNNReal)
        (by rwa [Real.coe_toNNReal t ht.le]) fLp
      rw [Real.coe_toNNReal t ht.le] at hker_coe
      filter_upwards [he_ae0,
        (memLp_excessOn hW.isOpen.measurableSet hg_meas hg_nn
          (S₀.realOperator t fLp)).coeFn_toLp, hker_coe] with z hz0 he hkc hzW
      have hmax0 : max ((S₀.realOperator t fLp : EuclideanSpace ℝ (Fin d) → ℝ) z - M * w z) 0 =
          0 := by
        have h1 : W.indicator (fun z' ↦
            max ((S₀.realOperator t fLp : EuclideanSpace ℝ (Fin d) → ℝ) z' - g z') 0) z = 0 := by
          rw [← he]; exact hz0
        rwa [Set.indicator_of_mem hzW] at h1
      have hle_S : (S₀.realOperator t fLp : EuclideanSpace ℝ (Fin d) → ℝ) z ≤ M * w z :=
        sub_nonpos.mp (max_eq_right_iff.mp hmax0)
      have heq_f : ∫ ξ in D, pD D t z ξ * f₀ ξ =
          ∫ ξ in D, pD D t z ξ * (fLp : EuclideanSpace ℝ (Fin d) → ℝ) ξ :=
        integral_congr_ae (hf₀_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
      rw [heq_f, ← hkc]
      simpa [S₀, killedSemigroup_realOperator] using hle_S
    rw [ae_restrict_iff' hD.isOpen.measurableSet] at hres
    exact (ae_restrict_iff' hW.isOpen.measurableSet).mpr
      (hres.mono fun z hz hzW ↦ hz (hW_sub hzW) hzW)
  have hker_cont : ContinuousOn (fun z ↦ ∫ ξ in D, pD D t z ξ * f₀ ξ) W :=
    (continuousOn_kernelOp_of_memLp hp ht
      (hsys.killedFamily.continuousOn_space hD.isOpen (by positivity)) hf₀_L2).mono hW_sub
  have hpt_x := ae_le_to_forall_of_lsc_continuous hW.isOpen
    hker_cont.lowerSemicontinuousOn (continuousOn_const.mul hw_cont) hker_ae x hxW
  have hrew_x : ∫ ξ in D, pD D t x ξ * f₀ ξ =
      (volume.real (Metric.ball y ε))⁻¹ * ∫ ξ in Metric.ball y ε, pD D t x ξ := by
    rw [← integral_const_mul]
    have h1 : ∫ ξ in D, pD D t x ξ * f₀ ξ =
        ∫ ξ in D, (Metric.ball y ε).indicator
          (fun ξ ↦ (volume.real (Metric.ball y ε))⁻¹ * pD D t x ξ) ξ := by
      refine setIntegral_congr_fun hD.isOpen.measurableSet fun ξ _ ↦ ?_
      dsimp only [f₀]
      by_cases h : ξ ∈ Metric.ball y ε
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_comm]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [h1, setIntegral_indicator Metric.isOpen_ball.measurableSet,
      Set.inter_eq_right.mpr hBε_sub_D]
  rwa [hrew_x] at hpt_x

/-- **Parabolic Barrier Comparison Theorem**: for a regular open domain $D$, bounded collar
$W \subseteq D \cap B(x, r_1)$ containing $x$, target point $y \in D$ with $B(y, r_y) \subseteq D$
disjoint from $B(x, r_2)$ ($r_1 < r_2$), and a superharmonic barrier
$w \in \mathcal{F}(\mathbb{R}^d)$ on $W$ satisfying $w \ge 1$ on $D \setminus W$ and
$c_{\mathrm{bar}} \int_W \varphi \le \frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(w, \varphi)$, the killed
heat kernel obeys
$$p_D(t, x, y) \le \max(M_1, J_{\mathrm{sup}} / c_{\mathrm{bar}})\, w(x)$$
whenever $p_D(r, z, \xi) \le M_1$ on $(0, t] \times ((D \setminus W) \cap B(x, r_2)) \times
B(y, r_y)$ and $J(z_1, z_2) \le J_{\mathrm{sup}}$ for $\|z_1 - z_2\| \ge r_2 - r_1$. -/
theorem killed_kernel_le_of_barrier (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D W : Set (EuclideanSpace ℝ (Fin d))}
    (hD : HasLocalInwardTranslation D) (hW : HasLocalInwardTranslation W)
    (hW_sub : W ⊆ D) (hW_bdd : Bornology.IsBounded W)
    {x y : EuclideanSpace ℝ (Fin d)} (hxW : x ∈ W) (hyD : y ∈ D)
    {r₁ r₂ r_y : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hry : 0 < r_y)
    (hW_ball : W ⊆ Metric.ball x r₁) (hBy_sub : Metric.ball y r_y ⊆ D)
    (hdisj : Disjoint (Metric.ball x r₂) (Metric.ball y r_y))
    {t : ℝ} (ht : 0 < t)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_cont : ContinuousOn w W) (hw_nn : ∀ z, 0 ≤ w z) (hw_DW : ∀ z ∈ D \ W, 1 ≤ w z)
    {c_bar : ℝ} (hc_bar : 0 < c_bar)
    (hw_super : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ z, 0 ≤ φ z) →
      c_bar * ∫ z in W, φ z ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ)
    {M₁ J_sup : ℝ} (hM₁ : 0 ≤ M₁) (hJ_nn : 0 ≤ J_sup)
    (hker_bd : ∀ r ∈ Ioc 0 t, ∀ z ∈ (D \ W) ∩ Metric.ball x r₂, ∀ ξ ∈ Metric.ball y r_y,
      pD D r z ξ ≤ M₁)
    (hJ_bd : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      r₂ - r₁ ≤ ‖z₁ - z₂‖ → stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ J_sup) :
    pD D t x y ≤ max M₁ (J_sup / c_bar) * w x := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  set M : ℝ := max M₁ (J_sup / c_bar)
  have hM_nn : 0 ≤ M := hM₁.trans (le_max_left _ _)
  have hM₁_le : M₁ ≤ M := le_max_left _ _
  have hJc_le : J_sup ≤ M * c_bar := (div_le_iff₀ hc_bar).mp (le_max_right _ _)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hcont_y : ContinuousAt (fun ξ ↦ pD D t x ξ) y := by
    have hc : ContinuousOn (fun ξ ↦ pD D t x ξ) D :=
      (hsys.killedFamily.continuousOn_space hD.isOpen ht).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun ξ hξ ↦ ⟨hW_sub hxW, hξ⟩)
    exact hc.continuousAt (hD.isOpen.mem_nhds hyD)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_y η hη
  set ε : ℝ := min r_y (δ / 2)
  have hε_pos : 0 < ε := lt_min hry (half_pos hδ_pos)
  have hε_le_ry : ε ≤ r_y := min_le_left _ _
  have hε_lt_δ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hBε_sub_By : Metric.ball y ε ⊆ Metric.ball y r_y := Metric.ball_subset_ball hε_le_ry
  have hVε_pos : 0 < volume.real (Metric.ball y ε) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hε_pos),
      measure_ball_lt_top⟩
  have hlo : pD D t x y - η ≤
      (volume.real (Metric.ball y ε))⁻¹ * ∫ ξ in Metric.ball y ε, pD D t x ξ := by
    have hint_B : IntegrableOn (fun ξ ↦ pD D t x ξ) (Metric.ball y ε) volume :=
      (hp.integrableOn ht x).mono_set (hBε_sub_By.trans hBy_sub)
    have hmono : ∫ _ in Metric.ball y ε, (pD D t x y - η) ≤
        ∫ ξ in Metric.ball y ε, pD D t x ξ := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_B
        Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
      have hdist : dist ξ y < δ := (Metric.mem_ball.mp hξ).trans hε_lt_δ
      have habs : |pD D t x ξ - pD D t x y| < η := by simpa [Real.dist_eq] using hδ hdist
      linarith [(abs_lt.mp habs).1]
    rw [setIntegral_const, smul_eq_mul] at hmono
    calc pD D t x y - η
        = (volume.real (Metric.ball y ε))⁻¹ *
            (volume.real (Metric.ball y ε) * (pD D t x y - η)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hVε_pos.ne', one_mul]
      _ ≤ (volume.real (Metric.ball y ε))⁻¹ * ∫ ξ in Metric.ball y ε, pD D t x ξ :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hVε_pos.le)
  have hhi := ball_avg_le_of_barrier hsys hD hW hW_sub hW_bdd hxW hr₁ hr₁₂ hε_pos hW_ball
    (hBε_sub_By.trans hBy_sub) (hdisj.mono_right hBε_sub_By) ht hw_dom hw_cont hw_nn hw_DW
    hc_bar hM₁ hJ_nn hM_nn hM₁_le hJc_le hw_super
    (fun r hr z hz ξ hξ ↦ hker_bd r hr z hz ξ (hBε_sub_By hξ)) hJ_bd
  linarith

end ParabolicComparison

end ProbabilityTheory
