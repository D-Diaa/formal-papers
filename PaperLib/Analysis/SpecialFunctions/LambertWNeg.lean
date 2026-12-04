module

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lower Real Branch of the Lambert $W$ Function

This module defines the lower real branch `Real.LambertWNeg.lambertWNeg` ($W_{-1}$) of the Lambert
$W$ function as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$, and
establishes its characterizing functional equations, special values, branch separation from the
principal branch `Real.lambertW` ($W_0$), strict antitonicity, order equivalences, continuity,
divergence to $-\infty$ as $x \to 0^-$, strict differentiability and derivative formula on
$(-e^{-1}, 0)$, logarithmic identity, explicit two-sided bounds, and the
Corless--Gonnet--Hare--Jeffrey--Knuth two-term asymptotic expansion as $z \to 0^-$.

## Main declarations

* `Real.LambertWNeg.lambertWNeg`, `Real.LambertWNeg.lambertWNeg_def`: lower real branch $W_{-1}$
  defined via `Function.invFunOn` of $w \mapsto w e^w$ on `Set.Iic (-1)`.
* `Real.LambertWNeg.lambertWNeg_le_neg_one`, `Real.LambertWNeg.lambertWNeg_mul_exp`,
  `Real.LambertWNeg.exp_lambertWNeg`, `Real.LambertWNeg.lambertWNeg_mul_exp_self`,
  `Real.LambertWNeg.lambertWNeg_eq_iff`: branch range, left and right inverse laws, exponential
  form, and uniqueness.
* `Real.LambertWNeg.lambertWNeg_neg_exp_neg_one`,
  `Real.LambertWNeg.lambertWNeg_neg_two_mul_exp_neg_two`,
  `Real.LambertWNeg.lambertWNeg_lt_neg_one`,
  `Real.LambertWNeg.lambertWNeg_ne_lambertW_of_mem_Ioo`: special values, interior range bound, and
  branch separation from $W_0$ on $(-e^{-1}, 0)$.
* `Real.LambertWNeg.lambertWNeg_strictAntiOn`, `Real.LambertWNeg.lambertWNeg_antiOn`,
  `Real.LambertWNeg.lambertWNeg_le_iff`, `Real.LambertWNeg.le_lambertWNeg_iff`,
  `Real.LambertWNeg.continuousOn_lambertWNeg`, `Real.LambertWNeg.continuousAt_lambertWNeg`,
  `Real.LambertWNeg.tendsto_lambertWNeg_nhdsLT_zero`: strict antitonicity, order equivalences,
  continuity, and divergence to $-\infty$ as $x \to 0^-$.
* `Real.LambertWNeg.hasStrictDerivAt_lambertWNeg`, `Real.LambertWNeg.hasDerivAt_lambertWNeg`,
  `Real.LambertWNeg.differentiableOn_lambertWNeg`, `Real.LambertWNeg.deriv_lambertWNeg`:
  differentiability and derivative formula on $(-e^{-1}, 0)$.
* `Real.LambertWNeg.lambertWNeg_add_log_neg`,
  `Real.LambertWNeg.lambertWNeg_lt_log_neg_sub_log_neg_log`,
  `Real.LambertWNeg.log_neg_sub_log_neg_log_sub_le_lambertWNeg`,
  `Real.LambertWNeg.isBigO_lambertWNeg_sub_log_add_log_log`,
  `Real.LambertWNeg.tendsto_lambertWNeg_sub_log_add_log_log`: logarithmic identity, explicit
  two-sided bounds, and two-term asymptotic expansion as $z \to 0^-$.
-/

public section

noncomputable section

open Asymptotics Filter Real Set
open scoped Asymptotics Topology

namespace Real
namespace LambertWNeg

/-! ### Private properties of `w ↦ w * exp w` on `(-∞, -1]` -/

private lemma hasStrictDerivAt_mul_exp_neg (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) ((w + 1) * exp w) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1
  ring

private lemma continuous_mul_exp_neg : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma strictAntiOn_mul_exp_Iic : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) continuous_mul_exp_neg.continuousOn ?_
  intro w hw
  rw [interior_Iic] at hw
  rw [(hasStrictDerivAt_mul_exp_neg w).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (exp_pos w)

private lemma mapsTo_mul_exp_Iic :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro w hw
  refine ⟨?_, mul_neg_of_neg_of_pos (by linarith [mem_Iic.mp hw]) (exp_pos w)⟩
  have hge : (-1 : ℝ) * exp (-1) ≤ w * exp w :=
    strictAntiOn_mul_exp_Iic.antitoneOn hw self_mem_Iic hw
  simpa using hge

private lemma surjOn_mul_exp_Iic :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro x hx
  have hx_neg : 0 < -x := neg_pos.mpr hx.2
  set t : ℝ := max 1 (4 / (-x))
  have ht1 : 1 ≤ t := le_max_left 1 (4 / (-x))
  have ht4 : 4 / (-x) ≤ t := le_max_right 1 (4 / (-x))
  have ht_pos : 0 < t := by linarith
  have hexp_half : 1 + t / 2 ≤ exp (t / 2) := by
    linarith [add_one_le_exp (t / 2)]
  have hexp_gt : t ^ 2 / 4 < exp t := by
    have hsq : (1 + t / 2) ^ 2 ≤ exp (t / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hexp_half 2
    have hpow : exp (t / 2) ^ 2 = exp t := by
      rw [sq, ← exp_add]
      congr 1
      ring
    nlinarith
  have hmul_lt : t * exp (-t) < -x := by
    rw [exp_neg]
    have h4 : 4 / t ≤ -x := by
      rw [div_le_iff₀ ht_pos]
      have h' := (div_le_iff₀ hx_neg).mp ht4
      linarith
    have hlt : t * (exp t)⁻¹ < 4 / t := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos t) ht_pos]
      linarith
    linarith
  have hgt : x < (-t) * exp (-t) := by linarith
  have hmem : x ∈ Icc ((-1 : ℝ) * exp (-1)) ((-t) * exp (-t)) :=
    ⟨by simpa using hx.1, hgt.le⟩
  have hle_end : -t ≤ (-1 : ℝ) := by linarith
  obtain ⟨w, hwIcc, hw⟩ :=
    intermediate_value_Icc' hle_end continuous_mul_exp_neg.continuousOn hmem
  exact ⟨w, hwIcc.2, hw⟩

private lemma neg_exp_neg_two_ge_neg_exp_neg_one : -exp (-1) ≤ -exp (-2) := by
  exact neg_le_neg (exp_le_exp.mpr (by norm_num))

/-! ### Definition, inverse laws, and special values -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
def lambertWNeg (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `Real.lambertWNeg`. -/
theorem lambertWNeg_def (x : ℝ) :
    lambertWNeg x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := by
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWNeg_le_neg_one {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWNeg x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_Iic hx)

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWNeg_mul_exp {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWNeg x * exp (lambertWNeg x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_Iic hx)

/-- Exponential representation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWNeg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    exp (lambertWNeg x) = x / lambertWNeg x := by
  have hne : lambertWNeg x ≠ 0 := by linarith [lambertWNeg_le_neg_one hx]
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact lambertWNeg_mul_exp hx)

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWNeg_mul_exp_self {w : ℝ} (hw : w ≤ -1) : lambertWNeg (w * exp w) = w := by
  have hx : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  exact strictAntiOn_mul_exp_Iic.injOn (lambertWNeg_le_neg_one hx) hw (lambertWNeg_mul_exp hx)

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWNeg_eq_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWNeg x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertWNeg_mul_exp hx
  · rintro rfl
    exact lambertWNeg_mul_exp_self hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWNeg_neg_exp_neg_one : lambertWNeg (-exp (-1)) = -1 := by
  simpa using lambertWNeg_mul_exp_self (w := -1) le_rfl

/-- Concrete evaluation of the lower Lambert $W$ branch: $W_{-1}(-2 e^{-2}) = -2$. -/
theorem lambertWNeg_neg_two_mul_exp_neg_two : lambertWNeg (-2 * exp (-2)) = -2 :=
  lambertWNeg_mul_exp_self (w := -2) (by norm_num)

/-! ### Monotonicity, order equivalences, continuity, and divergence -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem lambertWNeg_strictAntiOn : StrictAntiOn lambertWNeg (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hanti : lambertWNeg y * exp (lambertWNeg y) ≤ lambertWNeg x * exp (lambertWNeg x) :=
    strictAntiOn_mul_exp_Iic.antitoneOn (lambertWNeg_le_neg_one hx)
      (lambertWNeg_le_neg_one hy) hle
  rw [lambertWNeg_mul_exp hy, lambertWNeg_mul_exp hx] at hanti
  linarith

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem lambertWNeg_antiOn : AntitoneOn lambertWNeg (Ico (-exp (-1)) 0) :=
  lambertWNeg_strictAntiOn.antitoneOn

/-- On the open interval $(-e^{-1}, 0)$, the lower Lambert $W$ branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWNeg_lt_neg_one {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) : lambertWNeg x < -1 := by
  rw [← lambertWNeg_neg_exp_neg_one]
  exact lambertWNeg_strictAntiOn ⟨le_rfl, neg_lt_zero.mpr (exp_pos (-1))⟩
    ⟨hx.1.le, hx.2⟩ hx.1

/-- Branch separation on $(-e^{-1}, 0)$: the lower branch $W_{-1}(z)$ is strictly separated from
the principal branch $W_0(z)$, since $W_{-1}(z) < -1 < W_0(z)$. -/
theorem lambertWNeg_ne_lambertW_of_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (-exp (-1)) 0) :
    lambertWNeg z ≠ lambertW z := by
  have hlt : lambertWNeg z < -1 := lambertWNeg_lt_neg_one hz
  have hgt : -1 < lambertW z := lambertW_neg_one_lt hz.1
  linarith

/-- Order characterization of the lower Lambert $W$ branch: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$W_{-1}(x) \le w$ if and only if $w e^w \le x$. -/
theorem lambertWNeg_le_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWNeg x ≤ w ↔ w * exp w ≤ x := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc w * exp w ≤ lambertWNeg x * exp (lambertWNeg x) :=
          strictAntiOn_mul_exp_Iic.antitoneOn (lambertWNeg_le_neg_one hx) hw h
      _ = x := lambertWNeg_mul_exp hx
  · intro h
    calc lambertWNeg x ≤ lambertWNeg (w * exp w) := lambertWNeg_antiOn hxw hx h
      _ = w := lambertWNeg_mul_exp_self hw

/-- Dual order characterization of the lower Lambert $W$ branch: for $x \in [-e^{-1}, 0)$ and
$w \le -1$, $w \le W_{-1}(x)$ if and only if $x \le w e^w$. -/
theorem le_lambertWNeg_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w ≤ lambertWNeg x ↔ x ≤ w * exp w := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc x = lambertWNeg x * exp (lambertWNeg x) := (lambertWNeg_mul_exp hx).symm
      _ ≤ w * exp w := strictAntiOn_mul_exp_Iic.antitoneOn hw (lambertWNeg_le_neg_one hx) h
  · intro h
    calc w = lambertWNeg (w * exp w) := (lambertWNeg_mul_exp_self hw).symm
      _ ≤ lambertWNeg x := lambertWNeg_antiOn hx hxw h

private def wewNegOrderIso : Iic (-1 : ℝ) ≃o OrderDual (Ico (-exp (-1)) 0) where
  toFun w := OrderDual.toDual ⟨w.1 * exp w.1, mapsTo_mul_exp_Iic w.2⟩
  invFun x := ⟨lambertWNeg (OrderDual.ofDual x).1, lambertWNeg_le_neg_one (OrderDual.ofDual x).2⟩
  left_inv w := Subtype.ext (lambertWNeg_mul_exp_self w.2)
  right_inv x := by
    apply OrderDual.ofDual_inj.mp
    exact Subtype.ext (lambertWNeg_mul_exp (OrderDual.ofDual x).2)
  map_rel_iff' {u v} := by
    change v.1 * exp v.1 ≤ u.1 * exp u.1 ↔ u.1 ≤ v.1
    exact strictAntiOn_mul_exp_Iic.le_iff_ge v.2 u.2

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWNeg : ContinuousOn lambertWNeg (Ico (-exp (-1)) 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp wewNegOrderIso.toHomeomorph.symm.continuous

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWNeg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    ContinuousAt lambertWNeg x :=
  continuousOn_lambertWNeg.continuousAt
    (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Ico_self)

/-- Divergence at zero from the left: $W_{-1}(x) \to -\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWNeg_nhdsLT_zero : Tendsto lambertWNeg (𝓝[<] (0 : ℝ)) atBot := by
  rw [tendsto_atBot]
  intro M
  set w : ℝ := min (-1) M
  have hw : w ≤ -1 := min_le_left (-1) M
  have hwM : w ≤ M := min_le_right (-1) M
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  filter_upwards [Ioo_mem_nhdsLT hxw.2] with x hx
  have hx_mem : x ∈ Ico (-exp (-1)) 0 := ⟨hxw.1.trans hx.1.le, hx.2⟩
  have hle : lambertWNeg x ≤ w := (lambertWNeg_le_iff hx_mem hw).mpr hx.1.le
  exact hle.trans hwM

/-! ### Differentiability and derivative formula -/

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasStrictDerivAt_lambertWNeg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasStrictDerivAt lambertWNeg (lambertWNeg x / (x * (1 + lambertWNeg x))) x := by
  have hW : lambertWNeg x < -1 := lambertWNeg_lt_neg_one hx
  have h1 : lambertWNeg x + 1 ≠ 0 := by linarith
  have h1' : 1 + lambertWNeg x ≠ 0 := by linarith
  have hx0 : x ≠ 0 := hx.2.ne
  have hf' : (lambertWNeg x + 1) * exp (lambertWNeg x) ≠ 0 :=
    mul_ne_zero h1 (exp_ne_zero _)
  have hfg : ∀ᶠ y in 𝓝 x, lambertWNeg y * exp (lambertWNeg y) = y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      lambertWNeg_mul_exp ⟨hy.1.le, hy.2⟩
  have hder :=
    (hasStrictDerivAt_mul_exp_neg (lambertWNeg x)).of_local_left_inverse
      (continuousAt_lambertWNeg hx) hf' hfg
  convert hder using 1
  have hmul : lambertWNeg x * exp (lambertWNeg x) = x := lambertWNeg_mul_exp ⟨hx.1.le, hx.2⟩
  field_simp [hx0, h1, h1', exp_ne_zero]
  nlinarith

/-- Differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWNeg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWNeg (lambertWNeg x / (x * (1 + lambertWNeg x))) x :=
  (hasStrictDerivAt_lambertWNeg hx).hasDerivAt

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWNeg : DifferentiableOn ℝ lambertWNeg (Ioo (-exp (-1)) 0) :=
  fun _ hx ↦ (hasDerivAt_lambertWNeg hx).differentiableAt.differentiableWithinAt

/-- Derivative formula for the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem deriv_lambertWNeg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWNeg x = lambertWNeg x / (x * (1 + lambertWNeg x)) :=
  (hasDerivAt_lambertWNeg hx).deriv

/-! ### Logarithmic identity, explicit two-sided bounds, and asymptotics as `z → 0⁻` -/

/-- Logarithmic identity for the lower Lambert $W$ branch: for every $z \in (-e^{-1}, 0)$,
$W_{-1}(z) + \ln(-W_{-1}(z)) = \ln(-z)$. -/
theorem lambertWNeg_add_log_neg {z : ℝ} (hz : z ∈ Ioo (-exp (-1)) 0) :
    lambertWNeg z + log (-lambertWNeg z) = log (-z) := by
  have hW_lt : lambertWNeg z < -1 := lambertWNeg_lt_neg_one hz
  have hnegW_pos : 0 < -lambertWNeg z := by linarith
  have hmul : (-lambertWNeg z) * exp (lambertWNeg z) = -z := by
    have h := lambertWNeg_mul_exp ⟨hz.1.le, hz.2⟩
    linarith
  calc lambertWNeg z + log (-lambertWNeg z)
      = log (exp (lambertWNeg z)) + log (-lambertWNeg z) := by rw [log_exp]
    _ = log (-lambertWNeg z) + log (exp (lambertWNeg z)) := add_comm _ _
    _ = log ((-lambertWNeg z) * exp (lambertWNeg z)) :=
        (log_mul hnegW_pos.ne' (exp_ne_zero _)).symm
    _ = log (-z) := by rw [hmul]

/-- Strict upper bound for the lower Lambert $W$ branch: for every $z \in (-e^{-1}, 0)$,
$W_{-1}(z) < \ln(-z) - \ln(-\ln(-z))$. -/
theorem lambertWNeg_lt_log_neg_sub_log_neg_log {z : ℝ} (hz : z ∈ Ioo (-exp (-1)) 0) :
    lambertWNeg z < log (-z) - log (-log (-z)) := by
  have hz_pos : 0 < -z := neg_pos.mpr hz.2
  have hz_lt : -z < exp (-1) := by linarith [hz.1]
  have hlog_lt : log (-z) < -1 := by
    simpa [log_exp] using log_lt_log hz_pos hz_lt
  have hL_pos : 0 < -log (-z) := by linarith
  have hW_lt : lambertWNeg z < -1 := lambertWNeg_lt_neg_one hz
  have hnegW_gt_one : 1 < -lambertWNeg z := by linarith
  have hlogW_pos : 0 < log (-lambertWNeg z) := log_pos hnegW_gt_one
  have hid := lambertWNeg_add_log_neg hz
  have hL_lt_negW : -log (-z) < -lambertWNeg z := by linarith
  have hlog_lt_log : log (-log (-z)) < log (-lambertWNeg z) :=
    log_lt_log hL_pos hL_lt_negW
  linarith

/-- Explicit lower bound for the lower Lambert $W$ branch: for every $z \in (-e^{-2}, 0)$,
$\ln(-z) - \ln(-\ln(-z)) - 2 \ln(-\ln(-z)) / (-\ln(-z)) \le W_{-1}(z)$. -/
theorem log_neg_sub_log_neg_log_sub_le_lambertWNeg {z : ℝ} (hz : z ∈ Ioo (-exp (-2)) 0) :
    log (-z) - log (-log (-z)) - 2 * log (-log (-z)) / (-log (-z)) ≤ lambertWNeg z := by
  have hz_pos : 0 < -z := neg_pos.mpr hz.2
  have hz_lt : -z < exp (-2) := by linarith [hz.1]
  have hz_mem : z ∈ Ico (-exp (-1)) 0 :=
    ⟨neg_exp_neg_two_ge_neg_exp_neg_one.trans hz.1.le, hz.2⟩
  set L : ℝ := -log (-z)
  have hL_gt_two : 2 < L := by
    have hlog : log (-z) < -2 := by
      simpa [log_exp] using log_lt_log hz_pos hz_lt
    linarith
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < log L := log_pos (by linarith)
  set u : ℝ := log L / L
  have hu_pos : 0 < u := div_pos hlogL_pos hL_pos
  set t : ℝ := -L - log L - 2 * u
  have ht_eq : log (-z) - log (-log (-z)) - 2 * log (-log (-z)) / (-log (-z)) = t := by
    simp only [t, u, L]
    ring
  rw [ht_eq]
  have ht_le : t ≤ -1 := by linarith
  rw [le_lambertWNeg_iff hz_mem ht_le]
  have hexp_t : exp t = (-z / L) * exp (-2 * u) := by
    have h1 : t = log (-z) - log L + (-2 * u) := by
      simp only [t, L]
      ring
    rw [h1, exp_add, exp_sub, exp_log hz_pos, exp_log hL_pos]
  have hprod : (-t) * exp t = (-z) * (1 + u + 2 * u / L) * exp (-2 * u) := by
    rw [hexp_t]
    have hneg_t : -t = L + log L + 2 * u := by simp only [t]; ring
    rw [hneg_t]
    simp only [u]
    field_simp [hL_pos.ne']
  have h2u_lt : 2 * u / L < u := by
    rw [div_lt_iff₀ hL_pos]
    nlinarith
  have h1_le_exp : 1 + u + 2 * u / L ≤ exp (2 * u) := by
    linarith [add_one_le_exp (2 * u)]
  have hmul_le : (-t) * exp t ≤ -z := by
    rw [hprod]
    calc (-z) * (1 + u + 2 * u / L) * exp (-2 * u)
        ≤ (-z) * exp (2 * u) * exp (-2 * u) := by
          have hfac : 0 ≤ (-z) * exp (-2 * u) := by positivity
          nlinarith
      _ = -z := by
          rw [mul_assoc, ← exp_add]
          simp
  linarith

/-- Two-term asymptotic error estimate of Corless--Gonnet--Hare--Jeffrey--Knuth as $z \to 0^-$:
$W_{-1}(z) - (\ln(-z) - \ln(-\ln(-z))) = O(\ln(-\ln(-z)) / \ln(-z))$. -/
theorem isBigO_lambertWNeg_sub_log_add_log_log :
    (fun z : ℝ ↦ lambertWNeg z - (log (-z) - log (-log (-z)))) =O[𝓝[<] (0 : ℝ)]
      (fun z : ℝ ↦ log (-log (-z)) / log (-z)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  have hneg_lt : -exp (-2) < 0 := neg_lt_zero.mpr (exp_pos (-2))
  filter_upwards [Ioo_mem_nhdsLT hneg_lt] with z hz
  have hz_mem_Ioo : z ∈ Ioo (-exp (-1)) 0 :=
    ⟨lt_of_le_of_lt neg_exp_neg_two_ge_neg_exp_neg_one hz.1, hz.2⟩
  have hup := lambertWNeg_lt_log_neg_sub_log_neg_log hz_mem_Ioo
  have hlow := log_neg_sub_log_neg_log_sub_le_lambertWNeg hz
  have hz_pos : 0 < -z := neg_pos.mpr hz.2
  have hz_lt : -z < exp (-2) := by linarith [hz.1]
  have hlog_lt : log (-z) < -2 := by
    simpa [log_exp] using log_lt_log hz_pos hz_lt
  have hL_gt_one : 1 < -log (-z) := by linarith
  have hlogL_pos : 0 < log (-log (-z)) := log_pos hL_gt_one
  have hfrac_pos : 0 < log (-log (-z)) / (-log (-z)) :=
    div_pos hlogL_pos (by linarith)
  have hdiff_neg : lambertWNeg z - (log (-z) - log (-log (-z))) ≤ 0 := by linarith
  have hdiff_ge : -(2 * (log (-log (-z)) / (-log (-z)))) ≤
      lambertWNeg z - (log (-z) - log (-log (-z))) := by
    have : 2 * log (-log (-z)) / (-log (-z)) = 2 * (log (-log (-z)) / (-log (-z))) := by ring
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hdiff_neg, abs_div,
    abs_of_pos hlogL_pos, abs_of_neg (by linarith : log (-z) < 0)]
  linarith

/-- Two-term asymptotic expansion as $z \to 0^-$:
$W_{-1}(z) - (\ln(-z) - \ln(-\ln(-z))) \to 0$ as $z \to 0^-$. -/
theorem tendsto_lambertWNeg_sub_log_add_log_log :
    Tendsto (fun z : ℝ ↦ lambertWNeg z - (log (-z) - log (-log (-z)))) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  have hneg_zero : Tendsto (fun z : ℝ ↦ -z) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  have hlog_bot : Tendsto (fun z : ℝ ↦ log (-z)) (𝓝[<] (0 : ℝ)) atBot :=
    tendsto_log_nhdsGT_zero.comp hneg_zero
  have hL_top : Tendsto (fun z : ℝ ↦ -log (-z)) (𝓝[<] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp hlog_bot
  have hratio_neg : Tendsto (fun z : ℝ ↦ log (-log (-z)) / (-log (-z))) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL_top
  have hratio : Tendsto (fun z : ℝ ↦ log (-log (-z)) / log (-z)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have h := hratio_neg.neg
    simp only [neg_zero] at h
    refine h.congr fun z ↦ ?_
    ring
  exact isBigO_lambertWNeg_sub_log_add_log_log.trans_tendsto hratio

end LambertWNeg
end Real
