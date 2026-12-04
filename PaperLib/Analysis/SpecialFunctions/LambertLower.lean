module

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Real Branch of the Lambert $W$ Function

This module defines the lower real branch `Real.lambertWLower` ($W_{-1}$) of the Lambert $W$
function as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$, and
establishes its characterizing functional equations, branch-point evaluation $W_{-1}(-e^{-1}) = -1$,
strict antitonicity and order equivalences, continuity on $[-e^{-1}, 0)$, blow-up to $-\infty$ and
two-term asymptotic expansion as $x \to 0^-$, strict differentiability and derivative formulas on
$(-e^{-1}, 0)$, exponential and logarithmic identities with sharp linear-in-$\ln(-x)$ bounds,
log-exponential root characterizations for quantile inversion on $[1, \infty) \times (0, e^{-1}]$,
and strict branch separation $W_{-1}(x) < -1 < W_0(x)$ on $(-e^{-1}, 0)$.

## Main declarations

* `Real.lambertWLower`, `Real.lambertWLower_def`: lower branch $W_{-1}$ defined via
  `Function.invFunOn` of $w \mapsto w e^w$ on `Set.Iic (-1)`.
* `Real.lambertWLower_le_neg_one`, `Real.lambertWLower_mul_exp`,
  `Real.lambertWLower_mul_exp_self`, `Real.lambertWLower_eq_iff`,
  `Real.lambertWLower_neg_exp_neg_one`: branch range, left and right inverse laws, uniqueness,
  and branch-point evaluation $W_{-1}(-e^{-1}) = -1$.
* `Real.lambertWLower_strictAntiOn`, `Real.lambertWLower_antiOn`, `Real.lambertWLower_lt_neg_one`,
  `Real.lambertWLower_le_iff`, `Real.le_lambertWLower_iff`, `Real.lambertWLower_lt_iff`,
  `Real.lt_lambertWLower_iff`: strict antitonicity and order characterizations.
* `Real.continuousOn_lambertWLower`, `Real.continuousAt_lambertWLower`,
  `Real.tendsto_lambertWLower_nhdsLT_zero`, `Real.tendsto_lambertWLower_div_log_neg_nhdsLT_zero`,
  `Real.tendsto_lambertWLower_sub_log_neg_add_log_nhdsLT_zero`: continuity on $[-e^{-1}, 0)$,
  divergence to $-\infty$, and first- and two-term asymptotics as $x \to 0^-$.
* `Real.hasStrictDerivAt_lambertWLower`, `Real.hasDerivAt_lambertWLower`,
  `Real.hasDerivAt_lambertWLower_of_ne_zero`, `Real.differentiableOn_lambertWLower`,
  `Real.deriv_lambertWLower`, `Real.deriv_lambertWLower_neg`: differentiability and derivative
  formulas on $(-e^{-1}, 0)$.
* `Real.exp_lambertWLower`, `Real.lambertWLower_add_log_neg_eq_log`,
  `Real.lambertWLower_le_log_neg`, `Real.lambertWLower_ge_mul_log_neg`,
  `Real.two_mul_log_neg_le_lambertWLower`: exponential/logarithmic identities and two-sided
  logarithmic enclosures on $[-e^{-1}, 0)$.
* `Real.neg_mul_exp_neg_eq_iff`, `Real.neg_mul_exp_neg_lt_iff`,
  `Real.neg_mul_exp_neg_le_iff`, `Real.lt_neg_mul_exp_neg_iff`,
  `Real.le_neg_mul_exp_neg_iff`: quantile inversion characterizations for $t e^{-t} = c$ on
  $[1, \infty) \times (0, e^{-1}]$.
* `Real.lambertWLower_le_lambertW`, `Real.lambertWLower_lt_lambertW`,
  `Real.exists_two_mul_exp_eq`, `Real.lambertWLower_neg_two_mul_exp_neg_two`: branch separation
  $W_{-1}(x) < -1 < W_0(x)$ and two-root witnesses for $w e^w = x$ on $(-e^{-1}, 0)$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private properties of `w ↦ w * exp w` on `(-∞, -1]` -/

private lemma hasStrictDerivAt_mul_exp (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) ((w + 1) * exp w) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1
  ring

private lemma continuous_mul_exp : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma strictAntiOn_mul_exp_Iic : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) continuous_mul_exp.continuousOn fun w hw ↦ ?_
  rw [interior_Iic] at hw
  rw [(hasStrictDerivAt_mul_exp w).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (exp_pos w)

private lemma mapsTo_mul_exp_Iic :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro w hw
  have hw0 : w < 0 := by linarith [mem_Iic.mp hw]
  have hle : (-1 : ℝ) * exp (-1) ≤ w * exp w :=
    strictAntiOn_mul_exp_Iic.antitoneOn hw self_mem_Iic hw
  exact ⟨by simpa using hle, mul_neg_of_neg_of_pos hw0 (exp_pos w)⟩

private lemma surjOn_mul_exp_Iic :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro x hx
  have hx_neg : x < 0 := hx.2
  have hpos_negx : 0 < -x := neg_pos.mpr hx_neg
  set b : ℝ := min (-1) (-2 / (-x) - 1)
  have hb_le : b ≤ -1 := min_le_left _ _
  have hb_lt : b < -2 / (-x) := by
    have : b ≤ -2 / (-x) - 1 := min_le_right _ _
    linarith
  have hb_pos : 0 < -b := by linarith
  have hpow : (-b) ^ 2 / (Nat.factorial 2 : ℝ) ≤ exp (-b) :=
    Real.pow_div_factorial_le_exp (-b) hb_pos.le 2
  have hexp_ge : (-b) ^ 2 / 2 ≤ exp (-b) := by
    simpa using hpow
  have hmul_le : (-b) * exp b ≤ 2 / (-b) := by
    have hexp_b : exp b = (exp (-b))⁻¹ := by rw [← exp_neg, neg_neg]
    rw [hexp_b, ← div_eq_mul_inv]
    have hdiv : (-b) / exp (-b) ≤ (-b) / ((-b) ^ 2 / 2) :=
      div_le_div_of_nonneg_left hb_pos.le (by positivity) hexp_ge
    refine hdiv.trans_eq ?_
    field_simp [hb_pos.ne']
  have h2_lt : 2 / (-b) < -x := by
    rw [div_lt_iff₀ hb_pos]
    have h1 : 2 / (-x) < -b := by
      rw [neg_div] at hb_lt
      linarith
    calc 2 = (-x) * (2 / (-x)) := (mul_div_cancel₀ 2 hpos_negx.ne').symm
      _ < (-x) * (-b) := mul_lt_mul_of_pos_left h1 hpos_negx
  have hfb : x ≤ b * exp b := by linarith
  have hfa : (-1 : ℝ) * exp (-1) ≤ x := by simpa using hx.1
  obtain ⟨w, hwIcc, hw⟩ :=
    intermediate_value_Icc' hb_le continuous_mul_exp.continuousOn ⟨hfa, hfb⟩
  exact ⟨w, hwIcc.2, hw⟩

private lemma neg_exp_neg_one_lt_zero : -exp (-1) < 0 :=
  neg_lt_zero.mpr (exp_pos (-1))

/-! ### Definition and basic properties -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
def lambertWLower (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `Real.lambertWLower`. -/
theorem lambertWLower_def (x : ℝ) :
    lambertWLower x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := by
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWLower_le_neg_one {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_Iic hx)

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWLower_mul_exp {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x * exp (lambertWLower x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_Iic hx)

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWLower_mul_exp_self {w : ℝ} (hw : w ≤ -1) :
    lambertWLower (w * exp w) = w := by
  have hx : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  exact strictAntiOn_mul_exp_Iic.injOn (lambertWLower_le_neg_one hx) hw (lambertWLower_mul_exp hx)

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWLower_eq_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWLower x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertWLower_mul_exp hx
  · rintro rfl
    exact lambertWLower_mul_exp_self hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWLower_neg_exp_neg_one : lambertWLower (-exp (-1)) = -1 := by
  simpa using lambertWLower_mul_exp_self (w := -1) le_rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < 0$. -/
theorem lambertWLower_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWLower x < 0 := by
  linarith [lambertWLower_le_neg_one hx]

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \ne 0$. -/
theorem lambertWLower_ne_zero {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWLower x ≠ 0 :=
  (lambertWLower_neg hx).ne

/-- For $x \in [-e^{-1}, 0)$, $W_{-1}(x) = -1$ if and only if $x = -e^{-1}$. -/
theorem lambertWLower_eq_neg_one_iff {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x = -1 ↔ x = -exp (-1) := by
  rw [lambertWLower_eq_iff hx le_rfl]
  simp [eq_comm]

/-! ### Antitonicity, order equivalences, continuity, and asymptotics at `0⁻` -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem lambertWLower_strictAntiOn : StrictAntiOn lambertWLower (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hanti : lambertWLower y * exp (lambertWLower y) ≤ lambertWLower x * exp (lambertWLower x) :=
    strictAntiOn_mul_exp_Iic.antitoneOn (lambertWLower_le_neg_one hx) (lambertWLower_le_neg_one hy)
      hle
  rw [lambertWLower_mul_exp hy, lambertWLower_mul_exp hx] at hanti
  linarith

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem lambertWLower_antiOn : AntitoneOn lambertWLower (Ico (-exp (-1)) 0) :=
  lambertWLower_strictAntiOn.antitoneOn

/-- For every $x \in (-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWLower_lt_neg_one {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    lambertWLower x < -1 := by
  rw [← lambertWLower_neg_exp_neg_one]
  exact lambertWLower_strictAntiOn ⟨le_rfl, neg_exp_neg_one_lt_zero⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) \le w$ if and only
if $w e^w \le x$. -/
theorem lambertWLower_le_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWLower x ≤ w ↔ w * exp w ≤ x := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc w * exp w ≤ lambertWLower x * exp (lambertWLower x) :=
          strictAntiOn_mul_exp_Iic.antitoneOn (lambertWLower_le_neg_one hx) hw h
      _ = x := lambertWLower_mul_exp hx
  · intro h
    calc lambertWLower x ≤ lambertWLower (w * exp w) := lambertWLower_antiOn hxw hx h
      _ = w := lambertWLower_mul_exp_self hw

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w \le W_{-1}(x)$ if and only
if $x \le w e^w$. -/
theorem le_lambertWLower_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w ≤ lambertWLower x ↔ x ≤ w * exp w := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc x = lambertWLower x * exp (lambertWLower x) := (lambertWLower_mul_exp hx).symm
      _ ≤ w * exp w := strictAntiOn_mul_exp_Iic.antitoneOn hw (lambertWLower_le_neg_one hx) h
  · intro h
    calc w = lambertWLower (w * exp w) := (lambertWLower_mul_exp_self hw).symm
      _ ≤ lambertWLower x := lambertWLower_antiOn hx hxw h

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) < w$ if and
only if $w e^w < x$. -/
theorem lambertWLower_lt_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWLower x < w ↔ w * exp w < x := by
  simpa only [not_le] using not_congr (le_lambertWLower_iff hx hw)

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w < W_{-1}(x)$ if and
only if $x < w e^w$. -/
theorem lt_lambertWLower_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w < lambertWLower x ↔ x < w * exp w := by
  simpa only [not_le] using not_congr (lambertWLower_le_iff hx hw)

private def wewLowerOrderIso : (Iic (-1 : ℝ))ᵒᵈ ≃o Ico (-exp (-1)) 0 where
  toFun w := ⟨w.ofDual.1 * exp w.ofDual.1, mapsTo_mul_exp_Iic w.ofDual.2⟩
  invFun x := OrderDual.toDual ⟨lambertWLower x.1, lambertWLower_le_neg_one x.2⟩
  left_inv w := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (lambertWLower_mul_exp_self w.ofDual.2)
  right_inv x := Subtype.ext (lambertWLower_mul_exp x.2)
  map_rel_iff' {u v} := by
    change u.ofDual.1 * exp u.ofDual.1 ≤ v.ofDual.1 * exp v.ofDual.1 ↔ v.ofDual.1 ≤ u.ofDual.1
    exact strictAntiOn_mul_exp_Iic.le_iff_ge u.ofDual.2 v.ofDual.2

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWLower : ContinuousOn lambertWLower (Ico (-exp (-1)) 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hof : Continuous (OrderDual.ofDual : (Iic (-1 : ℝ))ᵒᵈ → Iic (-1 : ℝ)) := continuous_id
  exact continuous_subtype_val.comp (hof.comp wewLowerOrderIso.toHomeomorph.symm.continuous)

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWLower {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    ContinuousAt lambertWLower x :=
  continuousOn_lambertWLower.continuousAt (Ico_mem_nhds hx.1 hx.2)

/-- The lower Lambert $W$ branch tends to $-\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWLower_nhdsLT_zero : Tendsto lambertWLower (𝓝[<] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  set w : ℝ := min (-1) M
  have hw : w ≤ -1 := min_le_left (-1) M
  have hw_mem : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  filter_upwards [Ioo_mem_nhdsLT hw_mem.2] with x hx
  have hx_mem : x ∈ Ico (-exp (-1)) 0 := ⟨hw_mem.1.trans hx.1.le, hx.2⟩
  have hle : lambertWLower x ≤ w := (lambertWLower_le_iff hx_mem hw).mpr hx.1.le
  exact hle.trans (min_le_right (-1) M)

/-! ### Differentiability, derivatives, and exponential/logarithmic identities -/

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasStrictDerivAt_lambertWLower {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasStrictDerivAt lambertWLower (exp (-lambertWLower x) / (1 + lambertWLower x)) x := by
  have hW : lambertWLower x < -1 := lambertWLower_lt_neg_one hx
  have h1 : lambertWLower x + 1 ≠ 0 := by linarith
  have hf' : (lambertWLower x + 1) * exp (lambertWLower x) ≠ 0 :=
    mul_ne_zero h1 (exp_ne_zero _)
  have hfg : ∀ᶠ y in 𝓝 x, lambertWLower y * exp (lambertWLower y) = y :=
    Filter.eventually_of_mem (Ico_mem_nhds hx.1 hx.2) fun y hy ↦ lambertWLower_mul_exp hy
  have hder :=
    (hasStrictDerivAt_mul_exp (lambertWLower x)).of_local_left_inverse
      (continuousAt_lambertWLower hx) hf' hfg
  convert hder using 1
  rw [exp_neg, div_eq_mul_inv, mul_inv, mul_comm, add_comm]

/-- Differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasDerivAt_lambertWLower {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWLower (exp (-lambertWLower x) / (1 + lambertWLower x)) x :=
  (hasStrictDerivAt_lambertWLower hx).hasDerivAt

/-- Alternative derivative formula on $(-e^{-1}, 0)$ (where $x \ne 0$):
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWLower_of_ne_zero {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWLower (lambertWLower x / (x * (1 + lambertWLower x))) x := by
  convert hasDerivAt_lambertWLower hx using 1
  have hW1 : 1 + lambertWLower x ≠ 0 := by linarith [lambertWLower_lt_neg_one hx]
  have hx0 : x ≠ 0 := hx.2.ne
  have hmul : lambertWLower x * exp (lambertWLower x) = x :=
    lambertWLower_mul_exp ⟨hx.1.le, hx.2⟩
  rw [exp_neg]
  field_simp [hx0, hW1, exp_ne_zero]
  linarith

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWLower : DifferentiableOn ℝ lambertWLower (Ioo (-exp (-1)) 0) :=
  fun _ hx ↦ (hasDerivAt_lambertWLower hx).differentiableAt.differentiableWithinAt

/-- Derivative of the lower Lambert $W$ branch for $x \in (-e^{-1}, 0)$. -/
theorem deriv_lambertWLower {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWLower x = exp (-lambertWLower x) / (1 + lambertWLower x) :=
  (hasDerivAt_lambertWLower hx).deriv

/-- Strict negativity of the derivative of the lower Lambert $W$ branch on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWLower_neg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWLower x < 0 := by
  rw [deriv_lambertWLower hx]
  exact div_neg_of_pos_of_neg (exp_pos _) (by linarith [lambertWLower_lt_neg_one hx])

/-- For every $x \in [-e^{-1}, 0)$, $e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWLower {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    exp (lambertWLower x) = x / lambertWLower x :=
  eq_div_of_mul_eq (lambertWLower_ne_zero hx) (by rw [mul_comm]; exact lambertWLower_mul_exp hx)

/-- Logarithmic identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) + \ln(-W_{-1}(x)) = \ln(-x)$. -/
theorem lambertWLower_add_log_neg_eq_log {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x + log (-lambertWLower x) = log (-x) := by
  have hWpos : 0 < -lambertWLower x := neg_pos.mpr (lambertWLower_neg hx)
  have hmul : (-lambertWLower x) * exp (lambertWLower x) = -x := by
    linarith [lambertWLower_mul_exp hx]
  calc lambertWLower x + log (-lambertWLower x)
      = log (exp (lambertWLower x)) + log (-lambertWLower x) := by rw [log_exp]
    _ = log (-lambertWLower x) + log (exp (lambertWLower x)) := add_comm _ _
    _ = log ((-lambertWLower x) * exp (lambertWLower x)) :=
      (log_mul hWpos.ne' (exp_ne_zero _)).symm
    _ = log (-x) := by rw [hmul]

/-- Logarithmic upper bound $W_{-1}(x) \le \ln(-x)$ for all $x \in [-e^{-1}, 0)$. -/
theorem lambertWLower_le_log_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x ≤ log (-x) := by
  have hge : 1 ≤ -lambertWLower x := by linarith [lambertWLower_le_neg_one hx]
  have hlog : 0 ≤ log (-lambertWLower x) := log_nonneg hge
  linarith [lambertWLower_add_log_neg_eq_log hx]

/-- Sharp linear-in-$\ln(-x)$ lower bound: for all $x \in [-e^{-1}, 0)$,
$\frac{e}{e - 1} \ln(-x) \le W_{-1}(x)$. -/
theorem lambertWLower_ge_mul_log_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    (exp 1 / (exp 1 - 1)) * log (-x) ≤ lambertWLower x := by
  set y : ℝ := -lambertWLower x
  have hy_ge : 1 ≤ y := by linarith [lambertWLower_le_neg_one hx]
  have hy_pos : 0 < y := by linarith
  have he_gt : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hlog_div : log (y / exp 1) ≤ y / exp 1 - 1 :=
    log_le_sub_one_of_pos (div_pos hy_pos (exp_pos 1))
  rw [log_div hy_pos.ne' (exp_pos 1).ne', log_exp] at hlog_div
  have hlog_le : log y ≤ y / exp 1 := by linarith
  have hlog_x : log (-x) = -y + log y := by
    simpa [y] using (lambertWLower_add_log_neg_eq_log hx).symm
  have hle_coeff : log (-x) ≤ ((exp 1 - 1) / exp 1) * (-y) := by
    have hcoeff : ((exp 1 - 1) / exp 1) * (-y) = -y + y / exp 1 := by
      field_simp [(exp_pos 1).ne']
      ring
    linarith
  have hpos_coeff : 0 < (exp 1 - 1) / exp 1 := div_pos (by linarith) (exp_pos 1)
  have hmul := (div_le_iff₀' hpos_coeff).mpr hle_coeff
  have hid : log (-x) / ((exp 1 - 1) / exp 1) = (exp 1 / (exp 1 - 1)) * log (-x) := by
    field_simp [(exp_pos 1).ne', (sub_pos.mpr he_gt).ne']
  rw [hid] at hmul
  simpa [y] using hmul

/-- Elementary linear-in-$\ln(-x)$ lower bound: for all $x \in [-e^{-1}, 0)$,
$2 \ln(-x) \le W_{-1}(x)$. -/
theorem two_mul_log_neg_le_lambertWLower {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    2 * log (-x) ≤ lambertWLower x := by
  have he_gt_two : 2 < exp 1 := by linarith [exp_one_gt_d9]
  have hcoeff_lt : exp 1 / (exp 1 - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog_nonpos : log (-x) ≤ 0 := by
    have hx_le : -x ≤ exp (-1) := by linarith [hx.1]
    have hx_pos : 0 < -x := neg_pos.mpr hx.2
    have hlog_le : log (-x) ≤ -1 := by
      simpa [log_exp] using log_le_log hx_pos hx_le
    linarith
  calc 2 * log (-x) ≤ (exp 1 / (exp 1 - 1)) * log (-x) :=
        mul_le_mul_of_nonpos_right hcoeff_lt hlog_nonpos
    _ ≤ lambertWLower x := lambertWLower_ge_mul_log_neg hx

/-- First-order asymptotic as $x \to 0^-$: $W_{-1}(x) / \ln(-x) \to 1$. -/
theorem tendsto_lambertWLower_div_log_neg_nhdsLT_zero :
    Tendsto (fun x : ℝ ↦ lambertWLower x / log (-x)) (𝓝[<] 0) (𝓝 1) := by
  have hnegW : Tendsto (fun x : ℝ ↦ -lambertWLower x) (𝓝[<] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_lambertWLower_nhdsLT_zero
  have hlog_div : Tendsto (fun x : ℝ ↦ log (-lambertWLower x) / (-lambertWLower x))
      (𝓝[<] 0) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnegW
  have hquot : Tendsto (fun x : ℝ ↦ 1 - log (-lambertWLower x) / (-lambertWLower x))
      (𝓝[<] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlog_div
  have hlog_over_W : Tendsto (fun x : ℝ ↦ log (-x) / lambertWLower x) (𝓝[<] 0) (𝓝 1) := by
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT neg_exp_neg_one_lt_zero] with x hx
    have hx_mem : x ∈ Ico (-exp (-1)) 0 := ⟨hx.1.le, hx.2⟩
    have hW0 : lambertWLower x ≠ 0 := lambertWLower_ne_zero hx_mem
    rw [← lambertWLower_add_log_neg_eq_log hx_mem]
    field_simp [hW0]
    ring
  have hinv := hlog_over_W.inv₀ one_ne_zero
  simpa [inv_div] using hinv

/-- Two-term asymptotic expansion as $x \to 0^-$:
$W_{-1}(x) - (\ln(-x) - \ln(-\ln(-x))) \to 0$. -/
theorem tendsto_lambertWLower_sub_log_neg_add_log_nhdsLT_zero :
    Tendsto (fun x : ℝ ↦ lambertWLower x - (log (-x) - log (-log (-x)))) (𝓝[<] 0) (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ -log (lambertWLower x / log (-x))) (𝓝[<] 0) (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).neg.tendsto.comp
      tendsto_lambertWLower_div_log_neg_nhdsLT_zero
    simpa [Function.comp_def, log_one] using h
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT neg_exp_neg_one_lt_zero] with x hx
  have hx_mem : x ∈ Ico (-exp (-1)) 0 := ⟨hx.1.le, hx.2⟩
  have hWpos : 0 < -lambertWLower x := neg_pos.mpr (lambertWLower_neg hx_mem)
  have hlog_neg : log (-x) ≤ -1 := by
    have hx_le : -x ≤ exp (-1) := by linarith [hx.1]
    simpa [log_exp] using log_le_log (neg_pos.mpr hx.2) hx_le
  have hlogpos : 0 < -log (-x) := by linarith
  have hdiv : lambertWLower x / log (-x) = (-lambertWLower x) / (-log (-x)) := by
    rw [neg_div_neg_eq]
  rw [hdiv, log_div hWpos.ne' hlogpos.ne']
  linarith [lambertWLower_add_log_neg_eq_log hx_mem]

/-! ### Log-exponential quantile inversion and branch separation -/

private lemma neg_mem_Ico_of_mem_Ioc {c : ℝ} (hc : c ∈ Ioc 0 (exp (-1))) :
    -c ∈ Ico (-exp (-1)) 0 :=
  ⟨neg_le_neg hc.2, neg_lt_zero.mpr hc.1⟩

/-- Exact log-exponential root characterization for quantile inversion: for $t \ge 1$ and
$c \in (0, e^{-1}]$, $t e^{-t} = c$ if and only if $t = -W_{-1}(-c)$. -/
theorem neg_mul_exp_neg_eq_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    t * exp (-t) = c ↔ t = -lambertWLower (-c) := by
  have hmem : -c ∈ Ico (-exp (-1)) 0 := neg_mem_Ico_of_mem_Ioc hc
  have hw : -t ≤ -1 := by linarith
  have heq : t * exp (-t) = c ↔ (-t) * exp (-t) = -c := by
    constructor <;> intro h <;> linarith
  have hneg : t = -lambertWLower (-c) ↔ lambertWLower (-c) = -t := by
    constructor <;> intro h <;> linarith
  rw [heq, hneg, lambertWLower_eq_iff hmem hw]

/-- Strict log-exponential quantile comparison: for $t \ge 1$ and $c \in (0, e^{-1}]$,
$t e^{-t} < c$ if and only if $-W_{-1}(-c) < t$. -/
theorem neg_mul_exp_neg_lt_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    t * exp (-t) < c ↔ -lambertWLower (-c) < t := by
  have hmem : -c ∈ Ico (-exp (-1)) 0 := neg_mem_Ico_of_mem_Ioc hc
  have hw : -t ≤ -1 := by linarith
  have hlt : t * exp (-t) < c ↔ -c < (-t) * exp (-t) := by
    constructor <;> intro h <;> linarith
  have hneg : -lambertWLower (-c) < t ↔ -t < lambertWLower (-c) := by
    constructor <;> intro h <;> linarith
  rw [hlt, hneg, lt_lambertWLower_iff hmem hw]

/-- Log-exponential quantile comparison: for $t \ge 1$ and $c \in (0, e^{-1}]$,
$t e^{-t} \le c$ if and only if $-W_{-1}(-c) \le t$. -/
theorem neg_mul_exp_neg_le_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    t * exp (-t) ≤ c ↔ -lambertWLower (-c) ≤ t := by
  have hmem : -c ∈ Ico (-exp (-1)) 0 := neg_mem_Ico_of_mem_Ioc hc
  have hw : -t ≤ -1 := by linarith
  have hle : t * exp (-t) ≤ c ↔ -c ≤ (-t) * exp (-t) := by
    constructor <;> intro h <;> linarith
  have hneg : -lambertWLower (-c) ≤ t ↔ -t ≤ lambertWLower (-c) := by
    constructor <;> intro h <;> linarith
  rw [hle, hneg, le_lambertWLower_iff hmem hw]

/-- Strict log-exponential quantile comparison: for $t \ge 1$ and $c \in (0, e^{-1}]$,
$c < t e^{-t}$ if and only if $t < -W_{-1}(-c)$. -/
theorem lt_neg_mul_exp_neg_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    c < t * exp (-t) ↔ t < -lambertWLower (-c) := by
  simpa only [not_le] using not_congr (neg_mul_exp_neg_le_iff ht hc)

/-- Log-exponential quantile comparison: for $t \ge 1$ and $c \in (0, e^{-1}]$,
$c \le t e^{-t}$ if and only if $t \le -W_{-1}(-c)$. -/
theorem le_neg_mul_exp_neg_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    c ≤ t * exp (-t) ↔ t ≤ -lambertWLower (-c) := by
  simpa only [not_lt] using not_congr (neg_mul_exp_neg_lt_iff ht hc)

/-- Branch ordering on $[-e^{-1}, 0)$: $W_{-1}(x) \le W_0(x)$. -/
theorem lambertWLower_le_lambertW {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x ≤ lambertW x :=
  (lambertWLower_le_neg_one hx).trans (lambertW_ge_neg_one hx.1)

/-- Strict branch separation on $(-e^{-1}, 0)$: $W_{-1}(x) < W_0(x)$. -/
theorem lambertWLower_lt_lambertW {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    lambertWLower x < lambertW x :=
  (lambertWLower_lt_neg_one hx).trans (lambertW_neg_one_lt hx.1)

/-- Two-root witness for $w e^w = x$ on $(-e^{-1}, 0)$: for every $x \in (-e^{-1}, 0)$, there
exist $w_1 < -1 < w_2$ such that $w_1 e^{w_1} = x$ and $w_2 e^{w_2} = x$. -/
theorem exists_two_mul_exp_eq {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    ∃ w₁ w₂ : ℝ, w₁ < -1 ∧ -1 < w₂ ∧ w₁ * exp w₁ = x ∧ w₂ * exp w₂ = x :=
  ⟨lambertWLower x, lambertW x, lambertWLower_lt_neg_one hx, lambertW_neg_one_lt hx.1,
    lambertWLower_mul_exp ⟨hx.1.le, hx.2⟩, lambertW_mul_exp hx.1.le⟩

/-- Concrete branch-separation witness at $x = -2 e^{-2} \in (-e^{-1}, 0)$:
$W_{-1}(-2 e^{-2}) = -2 < -1 < W_0(-2 e^{-2})$. -/
theorem lambertWLower_neg_two_mul_exp_neg_two :
    lambertWLower (-2 * exp (-2)) = -2 ∧ -1 < lambertW (-2 * exp (-2)) := by
  have hmem : (-2 : ℝ) * exp (-2) ∈ Ioo (-exp (-1)) 0 := by
    have hlt : (-1 : ℝ) * exp (-1) < (-2 : ℝ) * exp (-2) :=
      strictAntiOn_mul_exp_Iic (by norm_num : (-2 : ℝ) ∈ Iic (-1)) self_mem_Iic (by norm_num)
    exact ⟨by simpa using hlt, mul_neg_of_neg_of_pos (by norm_num) (exp_pos _)⟩
  exact ⟨lambertWLower_mul_exp_self (by norm_num), lambertW_neg_one_lt hmem.1⟩

end Real
