module

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lower Real Branch of the Lambert $W$ Function

This module defines the lower real branch `Real.lambertWM1` ($W_{-1}$) of the Lambert $W$ function
as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$, and establishes its
characterizing functional equations, special values, strict sign and branch bounds, strict
antitonicity, order equivalences, continuity, divergence to $-\infty$ at $0^-$, strict
differentiability and derivative formulas on $(-e^{-1}, 0)$, exponential and logarithmic
identities, logarithmic upper bounds, closed-form lower-branch solutions of $a x + b \ln x = c$,
first- and two-term asymptotic expansions as $x \to 0^-$, and strict branch separation from the
principal branch `Real.lambertW` ($W_0$).

## Main declarations

* `Real.lambertWM1`, `Real.lambertWM1_def`: lower real branch $W_{-1}$ defined via
  `Function.invFunOn` of $w \mapsto w e^w$ on `Set.Iic (-1)`.
* `Real.lambertWM1_le_neg_one`, `Real.lambertWM1_mul_exp`, `Real.lambertWM1_mul_exp_self`,
  `Real.lambertWM1_eq_iff`: branch range, right and left inverse laws, and uniqueness.
* `Real.lambertWM1_neg_exp_neg_one`, `Real.lambertWM1_neg_exp_neg_one_eq_lambertW`,
  `Real.lambertWM1_neg_two_mul_exp_neg_two`, `Real.lambertWM1_lt_neg_one`,
  `Real.one_add_lambertWM1_neg`, `Real.one_add_lambertWM1_ne_zero`, `Real.lambertWM1_neg`,
  `Real.lambertWM1_ne_zero`: special values and strict sign/branch bounds.
* `Real.strictAntiOn_lambertWM1`, `Real.antitoneOn_lambertWM1`, `Real.lambertWM1_le_iff`,
  `Real.le_lambertWM1_iff`, `Real.lambertWM1_lt_iff`, `Real.lt_lambertWM1_iff`,
  `Real.continuousOn_lambertWM1`, `Real.continuousAt_lambertWM1`,
  `Real.tendsto_lambertWM1_nhdsWithin_zero`: strict antitonicity, order equivalences, continuity,
  and divergence to $-\infty$ as $x \to 0^-$.
* `Real.hasStrictDerivAt_lambertWM1`, `Real.hasStrictDerivAt_lambertWM1_exp`,
  `Real.hasDerivAt_lambertWM1`, `Real.differentiableAt_lambertWM1`,
  `Real.differentiableOn_lambertWM1`, `Real.deriv_lambertWM1`,
  `Real.deriv_lambertWM1_eq_exp_div`, `Real.deriv_lambertWM1_neg`: strict differentiability,
  derivative formulas, and derivative negativity on $(-e^{-1}, 0)$.
* `Real.exp_lambertWM1`, `Real.lambertWM1_add_log_neg_eq_log_neg`,
  `Real.lambertWM1_le_log_neg_sub_log_neg_log_neg`, `Real.lambertWM1_le_log_neg`,
  `Real.lambertWM1_lt_log_neg`, `Real.lambertWM1_exp_mul_eq_iff`,
  `Real.eq_lambertWM1_of_add_log`: exponential/logarithmic identities, logarithmic upper bounds,
  and lower-branch log-linear root characterizations.
* `Real.tendsto_lambertWM1_div_log_neg`,
  `Real.tendsto_lambertWM1_sub_log_neg_add_log_neg_log_neg`, `Real.lambertWM1_lt_lambertW`,
  `Real.lambertWM1_neg_two_mul_exp_neg_two_lt_lambertW`: first- and two-term asymptotics at $0^-$
  and strict branch separation from `Real.lambertW`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private properties of `w ↦ w * exp w` on `(-∞, -1]` -/

private lemma hasStrictDerivAt_mul_exp_lower (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) ((w + 1) * exp w) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1
  ring

private lemma continuous_mul_exp_lower : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma strictAntiOn_mul_exp_Iic : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) continuous_mul_exp_lower.continuousOn
    fun w hw ↦ ?_
  rw [interior_Iic] at hw
  rw [(hasStrictDerivAt_mul_exp_lower w).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (exp_pos w)

private lemma mapsTo_mul_exp_Iic :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro w hw
  have hge : (-1 : ℝ) * exp (-1) ≤ w * exp w :=
    strictAntiOn_mul_exp_Iic.antitoneOn hw self_mem_Iic hw
  have hlt : w * exp w < 0 :=
    mul_neg_of_neg_of_pos (by linarith [mem_Iic.mp hw]) (exp_pos w)
  exact ⟨by simpa using hge, hlt⟩

private lemma mul_exp_neg_lt_four_div {t : ℝ} (ht : 0 < t) :
    t * exp (-t) < 4 / t := by
  have hhalf : 0 < t / 2 := half_pos ht
  have h1 : t / 2 + 1 ≤ exp (t / 2) := add_one_le_exp (t / 2)
  have hsq : (t / 2 + 1) ^ 2 ≤ exp t := by
    calc (t / 2 + 1) ^ 2 ≤ (exp (t / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = exp t := by rw [← exp_nat_mul]; ring_nf
  have ht2 : t ^ 2 / 4 < exp t := by nlinarith
  rw [exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos t) ht]
  nlinarith

private lemma surjOn_mul_exp_Iic :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro x hx
  have hx_ge : -exp (-1) ≤ x := hx.1
  have hx0 : x < 0 := hx.2
  have hnegx : 0 < -x := neg_pos.mpr hx0
  set t : ℝ := max 1 (4 / (-x))
  have ht1 : 1 ≤ t := le_max_left 1 (4 / (-x))
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have ht_bound : 4 / (-x) ≤ t := le_max_right 1 (4 / (-x))
  have hfour_div : 4 / t ≤ -x := by
    rw [div_le_iff₀ ht_pos]
    have h := (div_le_iff₀ hnegx).mp ht_bound
    linarith
  have hgt : x < (-t) * exp (-t) := by
    have hlt : t * exp (-t) < -x := (mul_exp_neg_lt_four_div ht_pos).trans_le hfour_div
    linarith
  have hle_neg : -t ≤ (-1 : ℝ) := by linarith
  have hmem : x ∈ Icc ((-1 : ℝ) * exp (-1)) ((-t) * exp (-t)) :=
    ⟨by simpa using hx_ge, hgt.le⟩
  obtain ⟨w, hwIcc, hw⟩ :=
    intermediate_value_Icc' hle_neg continuous_mul_exp_lower.continuousOn hmem
  exact ⟨w, hwIcc.2, hw⟩

private lemma neg_two_mul_exp_neg_two_gt : -exp (-1) < -2 * exp (-2) := by
  have h2 : (2 : ℝ) < exp 1 := by
    have h := add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp : exp (-1) = exp 1 * exp (-2) := by
    rw [← exp_add]
    ring_nf
  rw [hexp]
  nlinarith [exp_pos (-2)]

private lemma neg_two_mul_exp_neg_two_lt_zero : -2 * exp (-2) < 0 := by
  nlinarith [exp_pos (-2)]

/-! ### Definition, inverse laws, special values, and sign bounds -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
def lambertWM1 (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `Real.lambertWM1`. -/
theorem lambertWM1_def (x : ℝ) :
    lambertWM1 x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := by
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWM1_le_neg_one {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_Iic ⟨hx, hx0⟩)

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWM1_mul_exp {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x * exp (lambertWM1 x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_Iic ⟨hx, hx0⟩)

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWM1_mul_exp_self {w : ℝ} (hw : w ≤ -1) : lambertWM1 (w * exp w) = w := by
  have hx : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  exact strictAntiOn_mul_exp_Iic.injOn (lambertWM1_le_neg_one hx.1 hx.2) hw
    (lambertWM1_mul_exp hx.1 hx.2)

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWM1_eq_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    lambertWM1 x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertWM1_mul_exp hx hx0
  · rintro rfl
    exact lambertWM1_mul_exp_self hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWM1_neg_exp_neg_one : lambertWM1 (-exp (-1)) = -1 := by
  simpa using lambertWM1_mul_exp_self (w := -1) le_rfl

/-- Coincidence of the lower and principal branches at the branch point $-e^{-1}$:
$W_{-1}(-e^{-1}) = W_0(-e^{-1})$. -/
theorem lambertWM1_neg_exp_neg_one_eq_lambertW :
    lambertWM1 (-exp (-1)) = lambertW (-exp (-1)) := by
  rw [lambertWM1_neg_exp_neg_one, lambertW_neg_exp_neg_one]

/-- Benchmark value of the lower Lambert $W$ branch at $-2 e^{-2}$: $W_{-1}(-2 e^{-2}) = -2$. -/
theorem lambertWM1_neg_two_mul_exp_neg_two : lambertWM1 (-2 * exp (-2)) = -2 :=
  lambertWM1_mul_exp_self (w := -2) (by norm_num)

/-- For every $x \in (-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWM1_lt_neg_one {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    lambertWM1 x < -1 := by
  refine lt_of_le_of_ne (lambertWM1_le_neg_one hx.le hx0) fun hEq ↦ ?_
  have hmul := lambertWM1_mul_exp hx.le hx0
  rw [hEq] at hmul
  linarith

/-- For every $x \in (-e^{-1}, 0)$, $1 + W_{-1}(x) < 0$. -/
theorem one_add_lambertWM1_neg {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    1 + lambertWM1 x < 0 := by
  linarith [lambertWM1_lt_neg_one hx hx0]

/-- For every $x \in (-e^{-1}, 0)$, $1 + W_{-1}(x) \ne 0$. -/
theorem one_add_lambertWM1_ne_zero {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    1 + lambertWM1 x ≠ 0 :=
  (one_add_lambertWM1_neg hx hx0).ne

/-- For every $x \in [-e^{-1}, 0)$, $W_{-1}(x) < 0$. -/
theorem lambertWM1_neg {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x < 0 := by
  linarith [lambertWM1_le_neg_one hx hx0]

/-- For every $x \in [-e^{-1}, 0)$, $W_{-1}(x) \ne 0$. -/
theorem lambertWM1_ne_zero {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x ≠ 0 :=
  (lambertWM1_neg hx hx0).ne

/-! ### Strict antitonicity, order equivalences, continuity, and limit at `0⁻` -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem strictAntiOn_lambertWM1 : StrictAntiOn lambertWM1 (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hanti : lambertWM1 x * exp (lambertWM1 x) ≥ lambertWM1 y * exp (lambertWM1 y) :=
    strictAntiOn_mul_exp_Iic.antitoneOn (lambertWM1_le_neg_one hx.1 hx.2)
      (lambertWM1_le_neg_one hy.1 hy.2) hle
  rw [lambertWM1_mul_exp hx.1 hx.2, lambertWM1_mul_exp hy.1 hy.2] at hanti
  linarith

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem antitoneOn_lambertWM1 : AntitoneOn lambertWM1 (Ico (-exp (-1)) 0) :=
  strictAntiOn_lambertWM1.antitoneOn

/-- Order characterization on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$W_{-1}(x) \le w$ if and only if $w e^w \le x$. -/
theorem lambertWM1_le_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    lambertWM1 x ≤ w ↔ w * exp w ≤ x := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc w * exp w ≤ lambertWM1 x * exp (lambertWM1 x) :=
          strictAntiOn_mul_exp_Iic.antitoneOn (lambertWM1_le_neg_one hx hx0) hw h
      _ = x := lambertWM1_mul_exp hx hx0
  · intro h
    calc lambertWM1 x ≤ lambertWM1 (w * exp w) := antitoneOn_lambertWM1 hxw ⟨hx, hx0⟩ h
      _ = w := lambertWM1_mul_exp_self hw

/-- Order characterization on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$w \le W_{-1}(x)$ if and only if $x \le w e^w$. -/
theorem le_lambertWM1_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    w ≤ lambertWM1 x ↔ x ≤ w * exp w := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc x = lambertWM1 x * exp (lambertWM1 x) := (lambertWM1_mul_exp hx hx0).symm
      _ ≤ w * exp w := strictAntiOn_mul_exp_Iic.antitoneOn hw (lambertWM1_le_neg_one hx hx0) h
  · intro h
    calc w = lambertWM1 (w * exp w) := (lambertWM1_mul_exp_self hw).symm
      _ ≤ lambertWM1 x := antitoneOn_lambertWM1 ⟨hx, hx0⟩ hxw h

/-- Strict order characterization on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$W_{-1}(x) < w$ if and only if $w e^w < x$. -/
theorem lambertWM1_lt_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    lambertWM1 x < w ↔ w * exp w < x := by
  rw [← not_le, ← not_le, le_lambertWM1_iff hx hx0 hw]

/-- Strict order characterization on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$w < W_{-1}(x)$ if and only if $x < w e^w$. -/
theorem lt_lambertWM1_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    w < lambertWM1 x ↔ x < w * exp w := by
  rw [← not_le, ← not_le, lambertWM1_le_iff hx hx0 hw]

private def wewLowerOrderIso : Ici (1 : ℝ) ≃o Ico (-exp (-1)) 0 where
  toFun t := ⟨(-t.1) * exp (-t.1), mapsTo_mul_exp_Iic (mem_Iic.mpr (by linarith [mem_Ici.mp t.2]))⟩
  invFun x := ⟨-lambertWM1 x.1, mem_Ici.mpr (by linarith [lambertWM1_le_neg_one x.2.1 x.2.2])⟩
  left_inv t := Subtype.ext <| by
    have ht : -t.1 ≤ -1 := by linarith [mem_Ici.mp t.2]
    simpa using congrArg Neg.neg (lambertWM1_mul_exp_self ht)
  right_inv x := Subtype.ext <| by
    simpa using lambertWM1_mul_exp x.2.1 x.2.2
  map_rel_iff' {u v} := by
    change (-u.1) * exp (-u.1) ≤ (-v.1) * exp (-v.1) ↔ u.1 ≤ v.1
    have hu : -u.1 ≤ -1 := by linarith [mem_Ici.mp u.2]
    have hv : -v.1 ≤ -1 := by linarith [mem_Ici.mp v.2]
    rw [strictAntiOn_mul_exp_Iic.le_iff_ge hu hv]
    exact neg_le_neg_iff

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWM1 : ContinuousOn lambertWM1 (Ico (-exp (-1)) 0) := by
  have hneg : ContinuousOn (fun x ↦ -lambertWM1 x) (Ico (-exp (-1)) 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp wewLowerOrderIso.toHomeomorph.symm.continuous
  simpa using hneg.neg

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    ContinuousAt lambertWM1 x :=
  continuousOn_lambertWM1.continuousAt
    (mem_nhds_iff.mpr ⟨Ioo (-exp (-1)) 0, Ioo_subset_Ico_self, isOpen_Ioo, ⟨hx, hx0⟩⟩)

/-- The lower Lambert $W$ branch diverges to $-\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWM1_nhdsWithin_zero : Tendsto lambertWM1 (𝓝[<] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  set w : ℝ := min (-1) M
  have hw : w ≤ -1 := min_le_left (-1) M
  have hwM : w ≤ M := min_le_right (-1) M
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  have hnhds : Ioo (w * exp w) 0 ∈ 𝓝[<] (0 : ℝ) :=
    Ioo_mem_nhdsLT hxw.2
  filter_upwards [hnhds] with x hx
  have hx_ge : -exp (-1) ≤ x := hxw.1.trans hx.1.le
  exact ((lambertWM1_lt_iff hx_ge hx.2 hw).mpr hx.1).le.trans hwM

/-! ### Strict differentiability and derivative formulas on `(-exp (-1), 0)` -/

/-- Strict differentiability of the lower Lambert $W$ branch in exponential form on
$(-e^{-1}, 0)$: $W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasStrictDerivAt_lambertWM1_exp {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    HasStrictDerivAt lambertWM1 (exp (-lambertWM1 x) / (1 + lambertWM1 x)) x := by
  have h1 : lambertWM1 x + 1 ≠ 0 := by linarith [lambertWM1_lt_neg_one hx hx0]
  have hf' : (lambertWM1 x + 1) * exp (lambertWM1 x) ≠ 0 :=
    mul_ne_zero h1 (exp_ne_zero _)
  have hfg : ∀ᶠ y in 𝓝 x, lambertWM1 y * exp (lambertWM1 y) = y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx hx0) fun y hy ↦ lambertWM1_mul_exp hy.1.le hy.2
  have hder :=
    (hasStrictDerivAt_mul_exp_lower (lambertWM1 x)).of_local_left_inverse
      (continuousAt_lambertWM1 hx hx0) hf' hfg
  convert hder using 1
  rw [exp_neg, div_eq_mul_inv, mul_inv, mul_comm, add_comm]

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasStrictDerivAt_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    HasStrictDerivAt lambertWM1 (lambertWM1 x / (x * (1 + lambertWM1 x))) x := by
  convert hasStrictDerivAt_lambertWM1_exp hx hx0 using 1
  have hW1 : 1 + lambertWM1 x ≠ 0 := one_add_lambertWM1_ne_zero hx hx0
  have hmul : lambertWM1 x * exp (lambertWM1 x) = x := lambertWM1_mul_exp hx.le hx0
  rw [exp_neg]
  field_simp [hx0.ne, hW1, exp_ne_zero]
  linarith

/-- Differentiability of the lower Lambert $W$ branch at $x \in (-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    HasDerivAt lambertWM1 (lambertWM1 x / (x * (1 + lambertWM1 x))) x :=
  (hasStrictDerivAt_lambertWM1 hx hx0).hasDerivAt

/-- The lower Lambert $W$ branch is differentiable at every $x \in (-e^{-1}, 0)$. -/
theorem differentiableAt_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    DifferentiableAt ℝ lambertWM1 x :=
  (hasDerivAt_lambertWM1 hx hx0).differentiableAt

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWM1 : DifferentiableOn ℝ lambertWM1 (Ioo (-exp (-1)) 0) :=
  fun _ hx ↦ (differentiableAt_lambertWM1 hx.1 hx.2).differentiableWithinAt

/-- Derivative of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem deriv_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    deriv lambertWM1 x = lambertWM1 x / (x * (1 + lambertWM1 x)) :=
  (hasDerivAt_lambertWM1 hx hx0).deriv

/-- Exponential formula for the derivative of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem deriv_lambertWM1_eq_exp_div {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    deriv lambertWM1 x = exp (-lambertWM1 x) / (1 + lambertWM1 x) :=
  (hasStrictDerivAt_lambertWM1_exp hx hx0).hasDerivAt.deriv

/-- The derivative of the lower Lambert $W$ branch is strictly negative on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWM1_neg {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    deriv lambertWM1 x < 0 := by
  rw [deriv_lambertWM1_eq_exp_div hx hx0]
  exact div_neg_of_pos_of_neg (exp_pos _) (one_add_lambertWM1_neg hx hx0)

/-! ### Exponential/logarithmic identities, bounds, and log-linear roots -/

/-- Exponential identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWM1 {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    exp (lambertWM1 x) = x / lambertWM1 x :=
  eq_div_of_mul_eq (lambertWM1_ne_zero hx hx0) (by rw [mul_comm]; exact lambertWM1_mul_exp hx hx0)

/-- Logarithmic identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) + \ln(-W_{-1}(x)) = \ln(-x)$. -/
theorem lambertWM1_add_log_neg_eq_log_neg {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x + log (-lambertWM1 x) = log (-x) := by
  have hWpos : 0 < -lambertWM1 x := neg_pos.mpr (lambertWM1_neg hx hx0)
  have hmul : (-lambertWM1 x) * exp (lambertWM1 x) = -x := by
    linarith [lambertWM1_mul_exp hx hx0]
  calc lambertWM1 x + log (-lambertWM1 x)
      = log (exp (lambertWM1 x)) + log (-lambertWM1 x) := by rw [log_exp]
    _ = log (-lambertWM1 x) + log (exp (lambertWM1 x)) := add_comm _ _
    _ = log ((-lambertWM1 x) * exp (lambertWM1 x)) :=
      (log_mul hWpos.ne' (exp_ne_zero _)).symm
    _ = log (-x) := by rw [hmul]

/-- Two-term logarithmic upper bound for $x \in [-e^{-1}, 0)$:
$W_{-1}(x) \le \ln(-x) - \ln(-\ln(-x))$. -/
theorem lambertWM1_le_log_neg_sub_log_neg_log_neg {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x ≤ log (-x) - log (-log (-x)) := by
  have hnegx_pos : 0 < -x := neg_pos.mpr hx0
  have hnegx_le : -x ≤ exp (-1) := by linarith
  have hlog_le : log (-x) ≤ -1 := by
    simpa [log_exp] using log_le_log hnegx_pos hnegx_le
  have hy_ge : 1 ≤ -log (-x) := by linarith
  have hy_pos : 0 < -log (-x) := by linarith
  have hloglog_nonneg : 0 ≤ log (-log (-x)) := log_nonneg hy_ge
  have hw_le : log (-x) - log (-log (-x)) ≤ -1 := by linarith
  rw [lambertWM1_le_iff hx hx0 hw_le]
  have hexp : exp (log (-x) - log (-log (-x))) = (-x) / (-log (-x)) := by
    rw [exp_sub, exp_log hnegx_pos, exp_log hy_pos]
  rw [hexp]
  have hquot_nonneg : 0 ≤ (-x) * (log (-log (-x)) / (-log (-x))) := by positivity
  have hid :
      (log (-x) - log (-log (-x))) * ((-x) / (-log (-x))) =
        x - (-x) * (log (-log (-x)) / (-log (-x))) := by
    rw [sub_mul, div_eq_mul_inv, div_eq_mul_inv]
    have hinv : log (-x) * (-log (-x))⁻¹ = -1 := by
      have h1 : (-log (-x)) * (-log (-x))⁻¹ = 1 := mul_inv_cancel₀ hy_pos.ne'
      linarith
    calc log (-x) * (-x * (-log (-x))⁻¹) - log (-log (-x)) * (-x * (-log (-x))⁻¹)
        = (-x) * (log (-x) * (-log (-x))⁻¹) - (-x) * (log (-log (-x)) * (-log (-x))⁻¹) := by ring
      _ = (-x) * (-1) - (-x) * (log (-log (-x)) * (-log (-x))⁻¹) := by rw [hinv]
      _ = x - (-x) * (log (-log (-x)) * (-log (-x))⁻¹) := by ring
  linarith

/-- Elementary logarithmic upper bound $W_{-1}(x) \le \ln(-x)$ for all $x \in [-e^{-1}, 0)$. -/
theorem lambertWM1_le_log_neg {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x ≤ log (-x) := by
  have hW_ge : 1 ≤ -lambertWM1 x := by linarith [lambertWM1_le_neg_one hx hx0]
  have hlog : 0 ≤ log (-lambertWM1 x) := log_nonneg hW_ge
  linarith [lambertWM1_add_log_neg_eq_log_neg hx hx0]

/-- Strict logarithmic upper bound $W_{-1}(x) < \ln(-x)$ for all $x \in (-e^{-1}, 0)$. -/
theorem lambertWM1_lt_log_neg {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    lambertWM1 x < log (-x) := by
  have hW_gt : 1 < -lambertWM1 x := by linarith [lambertWM1_lt_neg_one hx hx0]
  have hlog : 0 < log (-lambertWM1 x) := log_pos hW_gt
  linarith [lambertWM1_add_log_neg_eq_log_neg hx.le hx0]

/-- Exact characterization of lower-branch roots of $a x + b \ln x = c$ ($a < 0 < b$) on
$[-b / a, \infty)$: when $(a / b) e^{c / b} \ge -e^{-1}$,
$a x + b \ln x = c \iff x = \frac{b}{a} W_{-1}(\frac{a}{b} e^{c / b})$. -/
theorem lambertWM1_exp_mul_eq_iff {a b c x : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : -exp (-1) ≤ (a / b) * exp (c / b)) (hx : -b / a ≤ x) :
    a * x + b * log x = c ↔ x = (b / a) * lambertWM1 ((a / b) * exp (c / b)) := by
  have hab : a / b < 0 := div_neg_of_neg_of_pos ha hb
  have hba_pos : 0 < -b / a := by
    rw [neg_div]
    exact neg_pos.mpr (div_neg_of_pos_of_neg hb ha)
  have hx_pos : 0 < x := hba_pos.trans_le hx
  have hz0 : (a / b) * exp (c / b) < 0 := mul_neg_of_neg_of_pos hab (exp_pos _)
  have hwx : (a / b) * x ≤ -1 := by
    have hmul : (a / b) * x ≤ (a / b) * (-b / a) := mul_le_mul_of_nonpos_left hx hab.le
    have hcancel : (a / b) * (-b / a) = -1 := by field_simp [ha.ne, hb.ne']
    rwa [hcancel] at hmul
  have heq : (x = (b / a) * lambertWM1 ((a / b) * exp (c / b))) ↔
      lambertWM1 ((a / b) * exp (c / b)) = (a / b) * x := by
    constructor <;> intro h
    · rw [h]; field_simp [ha.ne, hb.ne']
    · rw [h]; field_simp [ha.ne, hb.ne']
  rw [heq, lambertWM1_eq_iff hc hz0 hwx]
  constructor
  · intro h
    have hdiv : (a / b) * x + log x = c / b := by
      have h' : (a * x + b * log x) / b = c / b := congrArg (· / b) h
      rwa [add_div, mul_div_right_comm, mul_div_cancel_left₀ _ hb.ne'] at h'
    have hexp : exp ((a / b) * x + log x) = exp (c / b) := congrArg exp hdiv
    rw [exp_add, exp_log hx_pos] at hexp
    calc (a / b) * x * exp ((a / b) * x)
        = (a / b) * (exp ((a / b) * x) * x) := by ring
      _ = (a / b) * exp (c / b) := by rw [hexp]
  · intro h
    have hmul : exp ((a / b) * x) * x = exp (c / b) := by
      have h' : (a / b) * (exp ((a / b) * x) * x) = (a / b) * exp (c / b) := by
        linarith [h]
      exact mul_left_cancel₀ hab.ne h'
    have hlog : log (exp ((a / b) * x) * x) = c / b := by
      rw [hmul, log_exp]
    rw [log_mul (exp_ne_zero _) hx_pos.ne', log_exp] at hlog
    have hb_mul : b * ((a / b) * x + log x) = b * (c / b) := congrArg (b * ·) hlog
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ hb.ne'] at hb_mul
    exact hb_mul

/-- Forward direction of `Real.lambertWM1_exp_mul_eq_iff`: any root $x \ge -b / a$ of
$a x + b \ln x = c$ ($a < 0 < b$) satisfies $x = \frac{b}{a} W_{-1}(\frac{a}{b} e^{c / b})$. -/
theorem eq_lambertWM1_of_add_log {a b c x : ℝ} (ha : a < 0) (hb : 0 < b) (hx : -b / a ≤ x)
    (h : a * x + b * log x = c) :
    x = (b / a) * lambertWM1 ((a / b) * exp (c / b)) := by
  have hab : a / b < 0 := div_neg_of_neg_of_pos ha hb
  have hba_pos : 0 < -b / a := by
    rw [neg_div]
    exact neg_pos.mpr (div_neg_of_pos_of_neg hb ha)
  have hx_pos : 0 < x := hba_pos.trans_le hx
  have hwx : (a / b) * x ≤ -1 := by
    have hmul : (a / b) * x ≤ (a / b) * (-b / a) := mul_le_mul_of_nonpos_left hx hab.le
    have hcancel : (a / b) * (-b / a) = -1 := by field_simp [ha.ne, hb.ne']
    rwa [hcancel] at hmul
  have hdiv : (a / b) * x + log x = c / b := by
    have h' : (a * x + b * log x) / b = c / b := congrArg (· / b) h
    rwa [add_div, mul_div_right_comm, mul_div_cancel_left₀ _ hb.ne'] at h'
  have hexp : exp ((a / b) * x + log x) = exp (c / b) := congrArg exp hdiv
  rw [exp_add, exp_log hx_pos] at hexp
  have hz_eq : (a / b) * exp (c / b) = ((a / b) * x) * exp ((a / b) * x) := by
    rw [← hexp]
    ring
  have hc : -exp (-1) ≤ (a / b) * exp (c / b) := by
    rw [hz_eq]
    exact (mapsTo_mul_exp_Iic hwx).1
  exact (lambertWM1_exp_mul_eq_iff ha hb hc hx).mp h

/-! ### Asymptotics near `0⁻` and strict branch separation from `Real.lambertW` -/

/-- First-order asymptotic as $x \to 0^-$: $W_{-1}(x) / \ln(-x) \to 1$. -/
theorem tendsto_lambertWM1_div_log_neg :
    Tendsto (fun x : ℝ ↦ lambertWM1 x / log (-x)) (𝓝[<] 0) (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · have hnhds : Ioo (-exp (-1)) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr (exp_pos (-1)))
    filter_upwards [hnhds] with x hx
    have hnegx_pos : 0 < -x := neg_pos.mpr hx.2
    have hlog_lt : log (-x) < -1 := by
      simpa [log_exp] using log_lt_log hnegx_pos (by linarith [hx.1] : -x < exp (-1))
    have hlog_neg : log (-x) < 0 := by linarith
    have hle : lambertWM1 x ≤ log (-x) := lambertWM1_le_log_neg hx.1.le hx.2
    have hsub_nonneg : 0 ≤ (lambertWM1 x - log (-x)) / log (-x) :=
      div_nonneg_of_nonpos (by linarith) hlog_neg.le
    have hid : 1 + (lambertWM1 x - log (-x)) / log (-x) = lambertWM1 x / log (-x) := by
      rw [sub_div, div_self hlog_neg.ne]
      ring
    linarith
  · have hc_sub : 0 < c - 1 := sub_pos.mpr hc
    have hc_pos : 0 < c := zero_lt_one.trans hc
    set Y : ℝ := max 1 (4 * c / (c - 1) ^ 2)
    have hY1 : 1 ≤ Y := le_max_left 1 _
    have hYc : 4 * c / (c - 1) ^ 2 ≤ Y := le_max_right 1 _
    have hnhds : Ioo (-exp (-Y)) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr (exp_pos (-Y)))
    filter_upwards [hnhds] with x hx
    have hx_ge : -exp (-1) ≤ x := by
      have hexp_le : exp (-Y) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
      linarith [hx.1]
    have hnegx_pos : 0 < -x := neg_pos.mpr hx.2
    have hlog_lt : log (-x) < -Y := by
      simpa [log_exp] using log_lt_log hnegx_pos (by linarith [hx.1] : -x < exp (-Y))
    set y : ℝ := -log (-x)
    have hyY : Y < y := by dsimp [y]; linarith
    have hy1 : 1 < y := hY1.trans_lt hyY
    have hy_pos : 0 < y := zero_lt_one.trans hy1
    have hlog_neg : log (-x) < 0 := by dsimp [y] at hy_pos; linarith
    have hexp_sq : ((c - 1) ^ 2 / 4) * y ^ 2 < exp ((c - 1) * y) := by
      set u : ℝ := (c - 1) * y / 2
      have hu_pos : 0 < u := by positivity
      have h1 : u + 1 ≤ exp u := add_one_le_exp u
      have hsq : (u + 1) ^ 2 ≤ exp ((c - 1) * y) := by
        calc (u + 1) ^ 2 ≤ (exp u) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = exp ((c - 1) * y) := by
            rw [← exp_nat_mul]
            dsimp [u]
            ring_nf
      have hu2 : ((c - 1) ^ 2 / 4) * y ^ 2 < (u + 1) ^ 2 := by
        dsimp [u]
        nlinarith
      exact hu2.trans_le hsq
    have hcy_lt : c * y < exp ((c - 1) * y) := by
      have hYc' : 4 * c / (c - 1) ^ 2 < y := hYc.trans_lt hyY
      have hmul : 4 * c < y * (c - 1) ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc_sub)).mp hYc'
      have hquad : c * y < ((c - 1) ^ 2 / 4) * y ^ 2 := by nlinarith
      exact hquad.trans hexp_sq
    have hprod_lt : c * y * exp (-(c - 1) * y) < 1 := by
      rw [neg_sub, show (1 - c) * y = -((c - 1) * y) by ring, exp_neg]
      exact (mul_inv_lt_iff₀ (exp_pos _)).mpr (by simpa using hcy_lt)
    set w : ℝ := c * log (-x)
    have hw_lt : w < -1 := by
      have : w = -c * y := by dsimp [w, y]; ring
      rw [this]
      nlinarith
    have hwew_gt : x < w * exp w := by
      have hw_split : w = log (-x) + (-(c - 1) * y) := by dsimp [w, y]; ring
      have hwew_eq : w * exp w = x * (c * y * exp (-(c - 1) * y)) := by
        calc w * exp w = (-c * y) * exp (log (-x) + (-(c - 1) * y)) := by
              rw [← hw_split]
              dsimp [w, y]
              ring_nf
          _ = (-c * y) * ((-x) * exp (-(c - 1) * y)) := by rw [exp_add, exp_log hnegx_pos]
          _ = x * (c * y * exp (-(c - 1) * y)) := by ring
      rw [hwew_eq]
      nlinarith [hx.2]
    have hw_lt_W : w < lambertWM1 x := (lt_lambertWM1_iff hx_ge hx.2 hw_lt.le).mpr hwew_gt
    have hdiff_pos : 0 < (c * log (-x) - lambertWM1 x) / log (-x) :=
      div_pos_of_neg_of_neg (by dsimp [w] at hw_lt_W; linarith) hlog_neg
    have hid : c - lambertWM1 x / log (-x) = (c * log (-x) - lambertWM1 x) / log (-x) := by
      rw [sub_div, mul_div_cancel_right₀ c hlog_neg.ne]
    linarith

/-- Two-term asymptotic expansion as $x \to 0^-$:
$W_{-1}(x) - (\ln(-x) - \ln(-\ln(-x))) \to 0$. -/
theorem tendsto_lambertWM1_sub_log_neg_add_log_neg_log_neg :
    Tendsto (fun x : ℝ ↦ lambertWM1 x - (log (-x) - log (-log (-x)))) (𝓝[<] 0) (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ -log (lambertWM1 x / log (-x))) (𝓝[<] 0) (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).neg.tendsto.comp tendsto_lambertWM1_div_log_neg
    simpa [Function.comp_def, log_one] using h
  refine hneg.congr' ?_
  have hnhds : Ioo (-exp (-1)) 0 ∈ 𝓝[<] (0 : ℝ) :=
    Ioo_mem_nhdsLT (neg_lt_zero.mpr (exp_pos (-1)))
  filter_upwards [hnhds] with x hx
  have hnegx_pos : 0 < -x := neg_pos.mpr hx.2
  have hlog_lt : log (-x) < -1 := by
    simpa [log_exp] using log_lt_log hnegx_pos (by linarith [hx.1] : -x < exp (-1))
  have hy_pos : 0 < -log (-x) := by linarith
  have hW_pos : 0 < -lambertWM1 x := neg_pos.mpr (lambertWM1_neg hx.1.le hx.2)
  have hdiv_eq : lambertWM1 x / log (-x) = (-lambertWM1 x) / (-log (-x)) := by
    rw [neg_div_neg_eq]
  rw [hdiv_eq, log_div hW_pos.ne' hy_pos.ne']
  linarith [lambertWM1_add_log_neg_eq_log_neg hx.1.le hx.2]

/-- Strict branch separation on $(-e^{-1}, 0)$: $W_{-1}(x) < W_0(x)$ for every
$x \in (-e^{-1}, 0)$. -/
theorem lambertWM1_lt_lambertW {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    lambertWM1 x < lambertW x :=
  (lambertWM1_lt_neg_one hx hx0).trans (lambertW_neg_one_lt hx)

/-- Concrete branch-separation benchmark at $x = -2 e^{-2} \in (-e^{-1}, 0)$:
$W_{-1}(-2 e^{-2}) < W_0(-2 e^{-2})$. -/
theorem lambertWM1_neg_two_mul_exp_neg_two_lt_lambertW :
    lambertWM1 (-2 * exp (-2)) < lambertW (-2 * exp (-2)) :=
  lambertWM1_lt_lambertW neg_two_mul_exp_neg_two_gt neg_two_mul_exp_neg_two_lt_zero

end Real

end
