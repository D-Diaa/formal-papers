module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential Linear Unit (ELU): Calculus, Regularity, and Network Realizations

This module develops the order, asymptotic, range, calculus, Lipschitz, convexity, exact
`C¹ \ C²` regularity, and feedforward neural network realization theory for the canonical
`Real.elu` activation function (Clevert–Unterthiner–Hochreiter, 2016) defined in
`PaperLib.Analysis.Approximation.ActivationLipschitz` as
`Real.elu α x = if 0 ≤ x then x else α * (Real.exp x - 1)`, together with its formal piecewise
derivative `Real.eluDeriv α x = if 0 < x then 1 else α * Real.exp x`.

## Main declarations

- **Derivative and branch API**:
  `Real.elu_eq_ite_lt`, `Real.elu_of_pos`, `Real.elu_of_nonpos`, `Real.eluDeriv`,
  `Real.eluDeriv_def`, `Real.eluDeriv_of_pos`, `Real.eluDeriv_of_nonpos`, `Real.eluDeriv_zero`,
  `Real.eluDeriv_one_of_nonneg`.
- **Order, range, dominance, and asymptotic limits**:
  `Real.neg_lt_elu`, `Real.strictMono_elu`, `Real.monotone_elu`, `Real.elu_pos_iff`,
  `Real.elu_neg_iff`, `Real.elu_eq_zero_iff`, `Real.elu_le_relu`, `Real.abs_elu_le`,
  `Real.tendsto_elu_atBot`, `Real.tendsto_elu_atTop`, `Real.range_elu`.
- **Regularity, Lipschitz continuity, convexity, and `C¹ \ C²` sharpness**:
  `Real.continuous_elu`, `Real.measurable_elu`, `Real.hasDerivAt_elu_of_pos`,
  `Real.hasDerivAt_elu_of_neg`, `Real.hasDerivAt_elu_one`, `Real.differentiable_elu_one`,
  `Real.deriv_elu_one`, `Real.continuous_eluDeriv_one`, `Real.contDiff_one_elu_one`,
  `Real.not_differentiableAt_elu_zero_of_ne_one`, `Real.differentiableAt_elu_zero_iff`,
  `Real.lipschitzWith_elu`, `Real.monotone_eluDeriv_one`, `Real.convexOn_elu_one`,
  `Real.not_differentiableAt_eluDeriv_one_zero`, `Real.not_contDiff_two_elu_one`.
- **Network realizations and non-vacuity witnesses**:
  `NeuralNetwork.ANNChain.contDiff_one_realize_elu`,
  `NeuralNetwork.ANN.contDiff_one_realize_elu`, `NeuralNetwork.ANN.contDiff_one_realizeAt_elu`,
  `NeuralNetwork.ANN.contDiff_one_realizeEuclidVec_elu`,
  `NeuralNetwork.ANN.contDiff_one_realizeEuclidScalar_elu`,
  `NeuralNetwork.ANN.continuous_realize_elu`, `NeuralNetwork.ANN.measurable_realize_elu`,
  `Real.elu_one_one`, `Real.elu_one_neg_one`, `Real.elu_one_neg_one_neg`,
  `Real.not_differentiableAt_elu_two_zero`,
  `NeuralNetwork.exists_twoLayer_ann_inDim_three_contDiff_one_elu`.
-/

public section

namespace Real

open Filter Topology

/-! ### Branch Helpers and Piecewise Derivative API -/

section Defs

/-- Equivalent strict-inequality piecewise form of `Real.elu`. -/
lemma elu_eq_ite_lt (α x : ℝ) :
    elu α x = if 0 < x then x else α * (Real.exp x - 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [elu_of_neg hx, ite_eq_right (not_lt.mpr hx.le)]
  · simp
  · rw [elu_of_nonneg hx.le, ite_eq_left hx]

/-- Evaluation of `Real.elu` on strictly positive inputs. -/
lemma elu_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) : elu α x = x :=
  elu_of_nonneg hx.le

/-- Evaluation of `Real.elu` on nonpositive inputs. -/
lemma elu_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    elu α x = α * (Real.exp x - 1) := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · exact elu_of_neg hlt

/-- Formal piecewise derivative of `Real.elu α`, equal to `1` for `x > 0` and
`α * Real.exp x` for `x ≤ 0`. -/
noncomputable def eluDeriv (α x : ℝ) : ℝ :=
  if 0 < x then 1 else α * Real.exp x

/-- Definitional expansion of `Real.eluDeriv`. -/
lemma eluDeriv_def (α x : ℝ) :
    eluDeriv α x = if 0 < x then 1 else α * Real.exp x := by rfl

/-- Evaluation of `Real.eluDeriv` on strictly positive inputs. -/
lemma eluDeriv_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) : eluDeriv α x = 1 :=
  ite_eq_left hx

/-- Evaluation of `Real.eluDeriv` on nonpositive inputs. -/
lemma eluDeriv_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    eluDeriv α x = α * Real.exp x :=
  ite_eq_right (not_lt.mpr hx)

/-- `Real.eluDeriv α` evaluates to `α` at the origin. -/
@[simp, grind =]
lemma eluDeriv_zero (α : ℝ) : eluDeriv α 0 = α := by
  simp [eluDeriv_def]

/-- For unit scale `α = 1`, `Real.eluDeriv 1` equals `1` on `[0, +∞)`. -/
lemma eluDeriv_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : eluDeriv 1 x = 1 := by
  rcases hx.eq_or_lt with rfl | hpos
  · exact eluDeriv_zero 1
  · exact eluDeriv_of_pos 1 hpos

end Defs

/-! ### Order, Range, Dominance, and Asymptotic Bounds -/

section OrderAndRange

/-- For `α > 0`, `Real.elu α` is strictly bounded below by `-α`. -/
theorem neg_lt_elu {α : ℝ} (hα : 0 < α) (x : ℝ) : -α < elu α x := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [elu_of_pos α hx]
    linarith
  · rw [elu_of_nonpos α hx]
    have hexp : 0 < Real.exp x := Real.exp_pos x
    nlinarith

/-- For `α > 0`, `Real.elu α` is strictly increasing on `ℝ`. -/
theorem strictMono_elu {α : ℝ} (hα : 0 < α) : StrictMono (elu α) := by
  intro x y hxy
  rcases lt_or_ge 0 x with hx | hx
  · rw [elu_of_pos α hx, elu_of_pos α (hx.trans hxy)]
    exact hxy
  · rcases lt_or_ge 0 y with hy | hy
    · rw [elu_of_nonpos α hx, elu_of_pos α hy]
      have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
      have hneg : α * (Real.exp x - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
      linarith
    · rw [elu_of_nonpos α hx, elu_of_nonpos α hy]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr hxy) 1) hα

/-- For `α ≥ 0`, `Real.elu α` is monotone on `ℝ`. -/
theorem monotone_elu {α : ℝ} (hα : 0 ≤ α) : Monotone (elu α) := by
  rcases hα.eq_or_lt with rfl | hpos
  · intro x y hxy
    rcases lt_or_ge 0 x with hx | hx
    · rw [elu_of_pos 0 hx, elu_of_pos 0 (hx.trans_le hxy)]
      exact hxy
    · rw [elu_of_nonpos 0 hx, zero_mul]
      rcases lt_or_ge 0 y with hy | hy
      · rw [elu_of_pos 0 hy]
        exact hy.le
      · rw [elu_of_nonpos 0 hy, zero_mul]
  · exact (strictMono_elu hpos).monotone

/-- For `α ≥ 0`, `Real.elu α x` is strictly positive if and only if `x > 0`. -/
theorem elu_pos_iff {α : ℝ} (hα : 0 ≤ α) {x : ℝ} : 0 < elu α x ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    push Not at hx
    rw [elu_of_nonpos α hx] at h
    have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    have hle : α * (Real.exp x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα (by linarith)
    linarith
  · intro hx
    rwa [elu_of_pos α hx]

/-- For `α > 0`, `Real.elu α x` is strictly negative if and only if `x < 0`. -/
theorem elu_neg_iff {α : ℝ} (hα : 0 < α) {x : ℝ} : elu α x < 0 ↔ x < 0 := by
  simpa [elu_zero] using (strictMono_elu hα).lt_iff_lt (a := x) (b := 0)

/-- For `α > 0`, `Real.elu α x = 0` if and only if `x = 0`. -/
theorem elu_eq_zero_iff {α : ℝ} (hα : 0 < α) {x : ℝ} : elu α x = 0 ↔ x = 0 := by
  simpa [elu_zero] using (strictMono_elu hα).injective.eq_iff (a := x) (b := 0)

/-- For `α ≥ 0`, `Real.elu α` is dominated pointwise by `Real.relu`. -/
theorem elu_le_relu {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : elu α x ≤ relu x := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [elu_of_pos α hx, relu_of_nonneg hx.le]
  · rw [elu_of_nonpos α hx, relu_of_nonpos hx]
    have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    exact mul_nonpos_of_nonneg_of_nonpos hα (by linarith)

/-- For `α ≥ 0`, `|Real.elu α x| ≤ max |x| α` for every `x : ℝ`. -/
theorem abs_elu_le {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : |elu α x| ≤ max |x| α := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [elu_of_pos α hx]
    exact le_max_left |x| α
  · rw [elu_of_nonpos α hx]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hexp_le : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    have hle : |α * (Real.exp x - 1)| ≤ α := by
      rw [abs_le]
      constructor <;> nlinarith
    exact hle.trans (le_max_right |x| α)

/-- As `x → -∞`, `Real.elu α x` converges to `-α` for every `α : ℝ`. -/
theorem tendsto_elu_atBot (α : ℝ) : Tendsto (elu α) atBot (𝓝 (-α)) := by
  have hev : elu α =ᶠ[atBot] fun x : ℝ ↦ α * (Real.exp x - 1) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact elu_of_nonpos α hx
  have hlim : Tendsto (fun x : ℝ ↦ α * (Real.exp x - 1)) atBot (𝓝 (-α)) := by
    simpa using (Real.tendsto_exp_atBot.sub_const 1).const_mul α
  exact hlim.congr' hev.symm

/-- As `x → +∞`, `Real.elu α x` diverges to `+∞` for every `α : ℝ`. -/
theorem tendsto_elu_atTop (α : ℝ) : Tendsto (elu α) atTop atTop := by
  have hev : elu α =ᶠ[atTop] id := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact elu_of_pos α hx
  exact tendsto_id.congr' hev.symm

/-- For `α > 0`, the exact range of `Real.elu α` is the open ray `(-α, +∞)`. -/
theorem range_elu {α : ℝ} (hα : 0 < α) : Set.range (elu α) = Set.Ioi (-α) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact neg_lt_elu hα x
  · intro hy
    rcases lt_or_ge 0 y with hypos | hynonpos
    · exact ⟨y, elu_of_pos α hypos⟩
    · have harg_pos : 0 < y / α + 1 := by
        have hy' : -α < y := Set.mem_Ioi.mp hy
        have hlt : -1 < y / α := by
          rw [lt_div_iff₀ hα]
          linarith
        linarith
      have harg_le : y / α + 1 ≤ 1 := by
        have hle : y / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg hynonpos hα.le
        linarith
      refine ⟨Real.log (y / α + 1), ?_⟩
      rw [elu_of_nonpos α (Real.log_nonpos harg_pos.le harg_le),
        Real.exp_log harg_pos, add_sub_cancel_right, mul_div_cancel₀ y hα.ne']

end OrderAndRange

/-! ### Regularity, Lipschitz Continuity, Convexity, and Sharpness -/

section Regularity

/-- For every `α : ℝ`, `Real.elu α` is continuous on `ℝ`. -/
theorem continuous_elu (α : ℝ) : Continuous (elu α) := by
  have heq : elu α = fun x : ℝ ↦ if 0 ≤ x then x else α * (Real.exp x - 1) :=
    funext (elu_def α)
  rw [heq]
  exact Continuous.if_le continuous_id ((Real.continuous_exp.sub continuous_const).const_mul α)
    continuous_const continuous_id fun x hx ↦ by simp [← hx]

/-- For every `α : ℝ`, `Real.elu α` is Borel measurable on `ℝ`. -/
theorem measurable_elu (α : ℝ) : Measurable (elu α) :=
  (continuous_elu α).measurable

/-- On the open positive half-line `(0, +∞)`, `Real.elu α` has derivative `1`. -/
theorem hasDerivAt_elu_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (elu α) 1 x := by
  have hev : elu α =ᶠ[𝓝 x] id := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact elu_of_pos α ht
  exact (hasDerivAt_id x).congr_of_eventuallyEq hev

/-- On the open negative half-line `(-∞, 0)`, `Real.elu α` has derivative `α * Real.exp x`. -/
theorem hasDerivAt_elu_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (elu α) (α * Real.exp x) x := by
  have hev : elu α =ᶠ[𝓝 x] fun t : ℝ ↦ α * (Real.exp t - 1) := by
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact elu_of_nonpos α (le_of_lt ht)
  have hd : HasDerivAt (fun t : ℝ ↦ α * (Real.exp t - 1)) (α * Real.exp x) x := by
    simpa using ((Real.hasDerivAt_exp x).sub_const 1).const_mul α
  exact hd.congr_of_eventuallyEq hev

private lemma tendsto_slope_elu_zero_right (α : ℝ) :
    Tendsto (slope (elu α) 0) (𝓝[>] 0) (𝓝 1) := by
  have hev : slope (elu α) 0 =ᶠ[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : (0 : ℝ) < t := ht
    rw [slope_def_field, elu_of_pos α hpos, elu_zero, sub_zero, div_self hpos.ne']
  exact tendsto_const_nhds.congr' hev.symm

private lemma tendsto_slope_elu_zero_left (α : ℝ) :
    Tendsto (slope (elu α) 0) (𝓝[<] 0) (𝓝 α) := by
  have hd : HasDerivAt (fun t : ℝ ↦ α * (Real.exp t - 1)) α 0 := by
    simpa using ((Real.hasDerivAt_exp 0).sub_const 1).const_mul α
  have hlim : Tendsto (slope (fun t : ℝ ↦ α * (Real.exp t - 1)) 0) (𝓝[<] 0) (𝓝 α) :=
    hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
  have hev : slope (elu α) 0 =ᶠ[𝓝[<] 0] slope (fun t : ℝ ↦ α * (Real.exp t - 1)) 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hneg : t < 0 := ht
    simp [slope_def_field, elu_of_nonpos α hneg.le]
  exact hlim.congr' hev.symm

/-- For every `x : ℝ`, `Real.elu 1` has derivative `Real.eluDeriv 1 x` at `x`. -/
theorem hasDerivAt_elu_one (x : ℝ) : HasDerivAt (elu 1) (eluDeriv 1 x) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [eluDeriv_of_nonpos 1 hneg.le, one_mul]
    simpa [one_mul] using hasDerivAt_elu_of_neg 1 hneg
  · rw [eluDeriv_zero, hasDerivAt_iff_tendsto_slope_left_right]
    exact ⟨tendsto_slope_elu_zero_left 1, tendsto_slope_elu_zero_right 1⟩
  · rw [eluDeriv_of_pos 1 hpos]
    exact hasDerivAt_elu_of_pos 1 hpos

/-- The canonical ELU activation `Real.elu 1` is everywhere differentiable on `ℝ`. -/
theorem differentiable_elu_one : Differentiable ℝ (elu 1) :=
  fun x ↦ (hasDerivAt_elu_one x).differentiableAt

/-- The derivative of `Real.elu 1` is `Real.eluDeriv 1`. -/
theorem deriv_elu_one : deriv (elu 1) = eluDeriv 1 := by
  funext x
  exact (hasDerivAt_elu_one x).deriv

/-- The derivative `Real.eluDeriv 1` is continuous on `ℝ`. -/
theorem continuous_eluDeriv_one : Continuous (eluDeriv 1) := by
  have heq : eluDeriv 1 = fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else Real.exp x := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, eluDeriv_one_of_nonneg hx]
    · rw [ite_eq_right hx, eluDeriv_of_nonpos 1 (le_of_not_ge hx), one_mul]
  rw [heq]
  exact Continuous.if_le continuous_const Real.continuous_exp continuous_const continuous_id
    fun x hx ↦ by simp [← hx]

/-- The canonical ELU activation `Real.elu 1` is continuously differentiable (`C^1`) on `ℝ`. -/
theorem contDiff_one_elu_one : ContDiff ℝ 1 (elu 1) :=
  contDiff_one_iff_deriv.mpr ⟨differentiable_elu_one, deriv_elu_one ▸ continuous_eluDeriv_one⟩

/-- For `α ≠ 1`, `Real.elu α` is not differentiable at `0` (left derivative `α` vs. right
derivative `1`). -/
theorem not_differentiableAt_elu_zero_of_ne_one {α : ℝ} (hα : α ≠ 1) :
    ¬ DifferentiableAt ℝ (elu α) 0 := by
  intro hdiff
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt
  have h1 : deriv (elu α) 0 = 1 :=
    tendsto_nhds_unique hright (tendsto_slope_elu_zero_right α)
  have hα' : deriv (elu α) 0 = α :=
    tendsto_nhds_unique hleft (tendsto_slope_elu_zero_left α)
  exact hα (hα'.symm.trans h1)

/-- `Real.elu α` is differentiable at `0` if and only if `α = 1`. -/
theorem differentiableAt_elu_zero_iff (α : ℝ) :
    DifferentiableAt ℝ (elu α) 0 ↔ α = 1 := by
  constructor
  · intro hdiff
    by_contra hne
    exact not_differentiableAt_elu_zero_of_ne_one hne hdiff
  · rintro rfl
    exact (hasDerivAt_elu_one 0).differentiableAt

private lemma elu_sub_le_of_le {α : ℝ} (hα : 0 ≤ α) {x y : ℝ} (hxy : x ≤ y) :
    elu α y - elu α x ≤ max 1 α * (y - x) := by
  have hK1 : (1 : ℝ) ≤ max 1 α := le_max_left 1 α
  have hKα : α ≤ max 1 α := le_max_right 1 α
  rcases le_or_gt 0 x with hx | hx
  · rw [elu_of_nonneg (hx.trans hxy), elu_of_nonneg hx]
    nlinarith
  · rcases le_or_gt 0 y with hy | hy
    · rw [elu_of_nonneg hy, elu_of_neg hx]
      have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
      have h1 : 1 - Real.exp x ≤ -x := by linarith
      have h2 : -(α * (Real.exp x - 1)) ≤ α * (-x) := by nlinarith
      nlinarith
    · rw [elu_of_neg hy, elu_of_neg hx]
      have hdiff_exp : Real.exp y - Real.exp x ≤ y - x := by
        have hstep : (x - y) + 1 ≤ Real.exp (x - y) := Real.add_one_le_exp (x - y)
        have hprod : Real.exp y * (1 - Real.exp (x - y)) ≤ Real.exp y * (y - x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos y).le
        have hrewrite : Real.exp y * (1 - Real.exp (x - y)) = Real.exp y - Real.exp x := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        have hexpy : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy.le
        rw [hrewrite] at hprod
        nlinarith
      have hnonneg : 0 ≤ Real.exp y - Real.exp x :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
      nlinarith

/-- For every `α ≥ 0`, `Real.elu α` is globally Lipschitz on `ℝ` with constant `max 1 α`
(strengthening `Real.lipschitzWith_one_elu` for `α > 1`). -/
theorem lipschitzWith_elu {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith (NNReal.mk (max 1 α) (le_trans zero_le_one (le_max_left 1 α))) (elu α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_mk, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (monotone_elu hα hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
    exact elu_sub_le_of_le hα hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_elu hα hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact elu_sub_le_of_le hα hyx

/-- The derivative `Real.eluDeriv 1` is monotone on `ℝ`. -/
theorem monotone_eluDeriv_one : Monotone (eluDeriv 1) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [eluDeriv_one_of_nonneg hx, eluDeriv_one_of_nonneg (hx.trans hxy)]
  · rcases le_or_gt 0 y with hy | hy
    · rw [eluDeriv_of_nonpos 1 hx.le, one_mul, eluDeriv_one_of_nonneg hy]
      exact Real.exp_le_one_iff.mpr hx.le
    · rw [eluDeriv_of_nonpos 1 hx.le, eluDeriv_of_nonpos 1 hy.le, one_mul, one_mul]
      exact Real.exp_le_exp.mpr hxy

/-- The canonical ELU activation `Real.elu 1` is convex on all of `ℝ`. -/
theorem convexOn_elu_one : ConvexOn ℝ Set.univ (elu 1) :=
  (deriv_elu_one ▸ monotone_eluDeriv_one).convexOn_univ_of_deriv differentiable_elu_one

/-- The derivative `Real.eluDeriv 1` is not differentiable at `0` (left derivative `1` vs.
right derivative `0`). -/
theorem not_differentiableAt_eluDeriv_one_zero : ¬ DifferentiableAt ℝ (eluDeriv 1) 0 := by
  intro hdiff
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt
  have hright_lim : Tendsto (slope (eluDeriv 1) 0) (𝓝[>] 0) (𝓝 0) := by
    have hev : slope (eluDeriv 1) 0 =ᶠ[𝓝[>] 0] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpos : (0 : ℝ) < t := ht
      rw [slope_def_field, eluDeriv_of_pos 1 hpos, eluDeriv_zero, sub_self, zero_div]
    exact tendsto_const_nhds.congr' hev.symm
  have hleft_lim : Tendsto (slope (eluDeriv 1) 0) (𝓝[<] 0) (𝓝 1) := by
    have hlim : Tendsto (slope Real.exp 0) (𝓝[<] 0) (𝓝 1) := by
      simpa using (Real.hasDerivAt_exp 0).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
    have hev : slope (eluDeriv 1) 0 =ᶠ[𝓝[<] 0] slope Real.exp 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hneg : t < 0 := ht
      simp [slope_def_field, eluDeriv_of_nonpos 1 hneg.le]
    exact hlim.congr' hev.symm
  have h0 : deriv (eluDeriv 1) 0 = 0 := tendsto_nhds_unique hright hright_lim
  have h1 : deriv (eluDeriv 1) 0 = 1 := tendsto_nhds_unique hleft hleft_lim
  linarith

/-- Sharpness of ELU regularity: `Real.elu 1` is `C^1` but not `C^2` on `ℝ`. -/
theorem not_contDiff_two_elu_one : ¬ ContDiff ℝ 2 (elu 1) := by
  intro h2
  have hdiff : DifferentiableAt ℝ (deriv (elu 1)) 0 := h2.differentiable_deriv_two 0
  rw [deriv_elu_one] at hdiff
  exact not_differentiableAt_eluDeriv_one_zero hdiff

end Regularity

/-! ### Scalar Non-Vacuity and Separation Witnesses -/

section ScalarWitnesses

/-- Concrete positive evaluation witness: `Real.elu 1 1 = 1`. -/
theorem elu_one_one : elu 1 1 = 1 :=
  elu_of_pos 1 one_pos

/-- Concrete negative evaluation witness: `Real.elu 1 (-1) = Real.exp (-1) - 1`. -/
theorem elu_one_neg_one : elu 1 (-1) = Real.exp (-1) - 1 := by
  simp

/-- Concrete strict-negativity witness: `Real.elu 1 (-1) < 0`. -/
theorem elu_one_neg_one_neg : elu 1 (-1) < 0 :=
  (elu_neg_iff one_pos (x := -1)).mpr (by norm_num)

/-- Concrete separation witness for general `α ≠ 1`: `Real.elu 2` is not differentiable at `0`. -/
theorem not_differentiableAt_elu_two_zero : ¬ DifferentiableAt ℝ (elu 2) 0 :=
  not_differentiableAt_elu_zero_of_ne_one (by norm_num)

end ScalarWitnesses

end Real

/-! ### Network Realization Regularity with ELU -/

namespace NeuralNetwork

section NetworkRealizations

/-- Every `ANNChain` realization with canonical ELU activation `Real.elu 1` is `C^1`. -/
theorem ANNChain.contDiff_one_realize_elu {m n : ℕ} (c : ANNChain m n) :
    ContDiff ℝ 1 (c.realize (Real.elu 1)) :=
  c.contDiff_realize Real.contDiff_one_elu_one

/-- Every `ANN` realization with canonical ELU activation `Real.elu 1` is `C^1`. -/
theorem ANN.contDiff_one_realize_elu (Φ : ANN) :
    ContDiff ℝ 1 (Φ.realize (Real.elu 1)) :=
  Φ.contDiff_realize Real.contDiff_one_elu_one

/-- Every dimension-transported `ANN` realization with canonical ELU activation `Real.elu 1`
is `C^1`. -/
theorem ANN.contDiff_one_realizeAt_elu (Φ : ANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    ContDiff ℝ 1 (Φ.realizeAt (Real.elu 1) hin hout) :=
  Φ.contDiff_realizeAt Real.contDiff_one_elu_one hin hout

/-- Every Euclidean vector `ANN` realization with canonical ELU activation `Real.elu 1`
is `C^1`. -/
theorem ANN.contDiff_one_realizeEuclidVec_elu (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    ContDiff ℝ 1 (Φ.realizeEuclidVec (Real.elu 1) hin hout) :=
  Φ.contDiff_realizeEuclidVec Real.contDiff_one_elu_one hin hout

/-- Every Euclidean scalar `ANN` realization with canonical ELU activation `Real.elu 1`
is `C^1`. -/
theorem ANN.contDiff_one_realizeEuclidScalar_elu (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ 1 (Φ.realizeEuclidScalar (Real.elu 1) hin hout) :=
  Φ.contDiff_realizeEuclidScalar Real.contDiff_one_elu_one hin hout

/-- Every `ANN` realization with parameterized ELU activation `Real.elu α` is continuous. -/
theorem ANN.continuous_realize_elu (Φ : ANN) (α : ℝ) :
    Continuous (Φ.realize (Real.elu α)) :=
  Φ.continuous_realize (Real.continuous_elu α)

/-- Every `ANN` realization with parameterized ELU activation `Real.elu α` is Borel measurable. -/
theorem ANN.measurable_realize_elu (Φ : ANN) (α : ℝ) :
    Measurable (Φ.realize (Real.elu α)) :=
  (Φ.continuous_realize_elu α).measurable

end NetworkRealizations

/-! ### Network Non-Vacuity Witness -/

section NetworkWitnesses

/-- Non-vacuity witness on a concrete 2-layer network (`ℝ³ → ℝ² → ℝ¹`): there exists a positive-
dimension depth-2 `ANN` with `inDim = 3` and `outDim = 1` whose canonical ELU realization is `C^1`
and strictly positive at the all-ones input. -/
theorem exists_twoLayer_ann_inDim_three_contDiff_one_elu :
    ∃ (Φ : ANN) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.HasPosDims ∧ ContDiff ℝ 1 (Φ.realize (Real.elu 1)) ∧
      ContDiff ℝ 1 (Φ.realizeEuclidScalar (Real.elu 1) hin hout) ∧
      0 < Φ.realizeAt (Real.elu 1) hin hout (fun _ ↦ 1) 0 := by
  let L₁ : AffineLayer 3 2 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  let L₂ : AffineLayer 2 1 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  let Φ : ANN := ⟨3, 1, ANNChain.cons L₁ (ANNChain.single L₂)⟩
  refine ⟨Φ, rfl, rfl, rfl, ?_, Φ.contDiff_one_realize_elu,
    Φ.contDiff_one_realizeEuclidScalar_elu rfl rfl, ?_⟩
  · simp [Φ]
  · change 0 < ((L₂.eval (multidimAct (Real.elu 1) (L₁.eval (fun _ : Fin 3 ↦ (1 : ℝ))))) 0)
    simp only [L₁, L₂, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply, add_zero, multidimAct_apply, Fin.sum_univ_three, Fin.sum_univ_two, mul_one]
    have h3 : (0 : ℝ) < (1 : ℝ) + 1 + 1 := by norm_num
    rw [Real.elu_of_pos 1 h3]
    norm_num

end NetworkWitnesses

end NeuralNetwork
