module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Branch of the Lambert $W$ Function and Power-Exponential Inversion

This module defines the lower real branch `Real.lambertWMinusOne` ($W_{-1}$) of the Lambert $W$
function as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$, and establishes
its
characterizing functional equations, concrete evaluations at $-e^{-1}$ and $-2 e^{-2}$, sharp
failure of injectivity of $w \mapsto w e^w$ across $-1$, strict antitonicity, order equivalences,
continuity, strict differentiability and derivative formulas on $(-e^{-1}, 0)$, divergence to
$-\infty$ at $0^-$, explicit logarithmic enclosures and two-term asymptotic expansion as
$\varepsilon \to 0^+$, and exact supercritical inversion of $y^m r^y = z$ together with the
asymptotic ratio and two-term expansion of the threshold sequence at $z = 1 / (c k)$.

## Main declarations

* `Real.lambertWMinusOne`, `Real.lambertWMinusOne_def`: lower branch $W_{-1}$ defined via
  `Function.invFunOn` of $w \mapsto w e^w$ on `Set.Iic (-1)`.
* `Real.bijOn_mul_exp_Iic`, `Real.lambertWMinusOne_le_neg_one`, `Real.lambertWMinusOne_lt_neg_one`,
  `Real.lambertWMinusOne_neg`, `Real.lambertWMinusOne_mul_exp`,
  `Real.lambertWMinusOne_mul_exp_self`, `Real.lambertWMinusOne_eq_iff`: branch bijectivity, range
  bounds, inverse laws, and uniqueness.
* `Real.lambertWMinusOne_neg_exp_neg_one`, `Real.lambertWMinusOne_neg_two_mul_exp_neg_two`,
  `Real.not_injOn_mul_exp_Iic_of_neg_one_lt`, `Real.injOn_mul_exp_Iic_iff`,
  `Real.not_injective_mul_exp`,
  `Real.exists_mem_Ioo_neg_one_zero_mul_exp_eq_neg_two_mul_exp_neg_two`:
  concrete branch values and sharp injectivity threshold at $-1$.
* `Real.strictAntiOn_lambertWMinusOne`, `Real.antitoneOn_lambertWMinusOne`,
  `Real.lambertWMinusOne_le_iff`, `Real.le_lambertWMinusOne_iff`, `Real.lambertWMinusOne_lt_iff`,
  `Real.lt_lambertWMinusOne_iff`, `Real.continuousOn_lambertWMinusOne`,
  `Real.continuousAt_lambertWMinusOne`, `Real.tendsto_lambertWMinusOne_nhdsLT_zero`: antitonicity,
  order equivalences, continuity, and
  divergence to $-\infty$ as $x \to 0^-$.
* `Real.hasStrictDerivAt_lambertWMinusOne`, `Real.hasDerivAt_lambertWMinusOne`,
  `Real.hasStrictDerivAt_lambertWMinusOne_div`, `Real.hasDerivAt_lambertWMinusOne_div`,
  `Real.differentiableOn_lambertWMinusOne`, `Real.deriv_lambertWMinusOne`,
  `Real.deriv_lambertWMinusOne_eq_div`, `Real.deriv_lambertWMinusOne_neg`,
  `Real.exp_lambertWMinusOne`, `Real.lambertWMinusOne_add_log_neg_eq_log_neg`:
  strict differentiability, derivative formulas, and exponential/logarithmic identities.
* `Real.lambertWMinusOne_neg_le_log_sub_log_neg_log`, `Real.lambertWMinusOne_neg_le_log`,
  `Real.lambertWMinusOne_neg_lt_log`, `Real.log_sub_two_mul_log_neg_log_le_lambertWMinusOne_neg`,
  `Real.tendsto_lambertWMinusOne_neg_div_log`,
  `Real.tendsto_lambertWMinusOne_neg_sub_log_sub_log_neg_log`: logarithmic enclosures and first- and
  two-term asymptotic expansions as $\varepsilon \to 0^+$.
* `Real.rpow_mul_rpow_le_max`, `Real.div_log_one_div_le_neg_mul_lambertWMinusOne`,
  `Real.rpow_mul_rpow_neg_mul_lambertWMinusOne`, `Real.rpow_mul_rpow_eq_iff_lambertWMinusOne`,
  `Real.rpow_mul_rpow_le_iff_lambertWMinusOne`, `Real.le_rpow_mul_rpow_iff_lambertWMinusOne`: exact
  supercritical inversion of $y^m r^y = z$.
* `Real.tendsto_neg_div_log_mul_lambertWMinusOne_div_atTop`,
  `Real.tendsto_neg_div_log_mul_lambertWMinusOne_sub_atTop`,
  `Real.isEquivalent_neg_div_log_mul_lambertWMinusOne`,
  `Real.tendsto_nat_neg_div_log_mul_lambertWMinusOne_div_atTop`,
  `Real.tendsto_nat_neg_div_log_mul_lambertWMinusOne_sub_atTop`,
  `Real.isEquivalent_nat_neg_div_log_mul_lambertWMinusOne`: leading ratio and two-term asymptotic
  expansions for inverse power-exponential thresholds on $\mathbb{R}$ and $\mathbb{N}$.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Asymptotics Topology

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

private lemma strictMonoOn_mul_exp_Ici : StrictMonoOn (fun w : ℝ ↦ w * exp w) (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) continuous_mul_exp.continuousOn fun w hw ↦ ?_
  rw [interior_Ici] at hw
  rw [(hasStrictDerivAt_mul_exp w).hasDerivAt.deriv]
  exact mul_pos (by linarith [mem_Ioi.mp hw]) (exp_pos w)

/-- The map $w \mapsto w e^w$ is strictly decreasing on $(-\infty, -1]$. -/
theorem strictAntiOn_mul_exp_Iic : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) continuous_mul_exp.continuousOn fun w hw ↦ ?_
  rw [interior_Iic] at hw
  rw [(hasStrictDerivAt_mul_exp w).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (exp_pos w)

private lemma mapsTo_mul_exp_Iic :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro w hw
  refine ⟨?_, mul_neg_of_neg_of_pos (by linarith [mem_Iic.mp hw]) (exp_pos w)⟩
  have hle : (-1 : ℝ) * exp (-1) ≤ w * exp w :=
    strictAntiOn_mul_exp_Iic.antitoneOn hw self_mem_Iic hw
  simpa using hle

private lemma surjOn_mul_exp_Iic :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro x hx
  have hx_neg : x < 0 := hx.2
  have hneg_x : 0 < -x := neg_pos.mpr hx_neg
  set s : ℝ := max 1 (2 / (-x))
  have hs1 : 1 ≤ s := le_max_left 1 (2 / (-x))
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hs_div : 2 / (-x) ≤ s := le_max_right 1 (2 / (-x))
  set w₀ : ℝ := -2 * s
  have hw₀_le : w₀ ≤ -1 := by linarith
  have hexp_s : s < exp s := by linarith [add_one_le_exp s]
  have hexp_2s : s ^ 2 < exp (2 * s) := by
    have hmul : s * s < exp s * exp s :=
      mul_lt_mul hexp_s hexp_s.le hs_pos (exp_pos s).le
    calc s ^ 2 = s * s := sq s
      _ < exp s * exp s := hmul
      _ = exp (s + s) := (exp_add s s).symm
      _ = exp (2 * s) := by ring_nf
  have h2s_le : 2 * s ≤ (-x) * s ^ 2 := by
    have h1 : 2 ≤ (-x) * s := (div_le_iff₀' hneg_x).mp hs_div
    nlinarith
  have hfw₀ : x ≤ w₀ * exp w₀ := by
    have hlt : 2 * s * exp (-2 * s) < -x := by
      have h1 : 2 * s < (-x) * exp (2 * s) :=
        h2s_le.trans_lt (mul_lt_mul_of_pos_left hexp_2s hneg_x)
      calc 2 * s * exp (-2 * s) = 2 * s / exp (2 * s) := by
            rw [show -2 * s = -(2 * s) by ring, exp_neg, div_eq_mul_inv]
        _ < -x := (div_lt_iff₀ (exp_pos (2 * s))).mpr h1
    have hw₀_eq : w₀ * exp w₀ = -(2 * s * exp (-2 * s)) := by
      simp only [w₀]; ring
    linarith
  have hmem : x ∈ Icc ((-1 : ℝ) * exp (-1)) (w₀ * exp w₀) := ⟨by simpa using hx.1, hfw₀⟩
  obtain ⟨w, hwIcc, hw⟩ :=
    intermediate_value_Icc' hw₀_le continuous_mul_exp.continuousOn hmem
  exact ⟨w, hwIcc.2, hw⟩

/-- The map $w \mapsto w e^w$ maps $(-\infty, -1]$ bijectively onto $[-e^{-1}, 0)$. -/
theorem bijOn_mul_exp_Iic : BijOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) :=
  ⟨mapsTo_mul_exp_Iic, strictAntiOn_mul_exp_Iic.injOn, surjOn_mul_exp_Iic⟩

/-! ### Definition, inverse laws, concrete evaluations, and branch-point sharpness -/

/-- The lower branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
def lambertWMinusOne (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `Real.lambertWMinusOne`. -/
theorem lambertWMinusOne_def (x : ℝ) :
    lambertWMinusOne x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := by
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWMinusOne_le_neg_one {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWMinusOne x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_Iic hx)

/-- For every $x \in [-e^{-1}, 0)$, $W_{-1}(x) < 0$. -/
theorem lambertWMinusOne_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWMinusOne x < 0 :=
  (lambertWMinusOne_le_neg_one hx).trans_lt (by norm_num)

/-- For every $x \in [-e^{-1}, 0)$, $W_{-1}(x) \ne 0$. -/
theorem lambertWMinusOne_ne_zero {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWMinusOne x ≠ 0 :=
  (lambertWMinusOne_neg hx).ne

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWMinusOne_mul_exp {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWMinusOne x * exp (lambertWMinusOne x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_Iic hx)

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWMinusOne_mul_exp_self {w : ℝ} (hw : w ≤ -1) : lambertWMinusOne (w * exp w) = w := by
  have hx : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  exact strictAntiOn_mul_exp_Iic.injOn (lambertWMinusOne_le_neg_one hx) hw
    (lambertWMinusOne_mul_exp hx)

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for
$x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWMinusOne_eq_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWMinusOne x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertWMinusOne_mul_exp hx
  · rintro rfl
    exact lambertWMinusOne_mul_exp_self hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWMinusOne_neg_exp_neg_one : lambertWMinusOne (-exp (-1)) = -1 := by
  simpa using lambertWMinusOne_mul_exp_self (w := -1) le_rfl

/-- Concrete evaluation on the interior of the lower branch: $W_{-1}(-2 e^{-2}) = -2$. -/
theorem lambertWMinusOne_neg_two_mul_exp_neg_two : lambertWMinusOne (-(2 * exp (-2))) = -2 := by
  simpa using lambertWMinusOne_mul_exp_self (w := -2) (by norm_num)

/-- For every $x \in (-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWMinusOne_lt_neg_one {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    lambertWMinusOne x < -1 := by
  have hx' : x ∈ Ico (-exp (-1)) 0 := ⟨hx.1.le, hx.2⟩
  refine lt_of_le_of_ne (lambertWMinusOne_le_neg_one hx') fun hEq ↦ ?_
  have hmul : lambertWMinusOne x * exp (lambertWMinusOne x) = x := lambertWMinusOne_mul_exp hx'
  rw [hEq, neg_one_mul] at hmul
  exact hx.1.ne hmul

/-- Sharpness of the branch cut at $-1$: for every $a > -1$, $w \mapsto w e^w$ fails to be
injective on $(-\infty, a]$. -/
theorem not_injOn_mul_exp_Iic_of_neg_one_lt {a : ℝ} (ha : -1 < a) :
    ¬ InjOn (fun w : ℝ ↦ w * exp w) (Iic a) := by
  intro hinj
  set u : ℝ := min a (-1 / 2)
  have hu_gt : -1 < u := lt_min ha (by norm_num)
  have hu_lt : u < 0 := (min_le_right a (-1 / 2)).trans_lt (by norm_num)
  have hu_le : u ≤ a := min_le_left a (-1 / 2)
  have hx_gt : -exp (-1) < u * exp u := by
    have h := strictMonoOn_mul_exp_Ici self_mem_Ici (mem_Ici.mpr hu_gt.le) hu_gt
    simpa using h
  have hx_lt : u * exp u < 0 := mul_neg_of_neg_of_pos hu_lt (exp_pos u)
  have hx_mem : u * exp u ∈ Ico (-exp (-1)) 0 := ⟨hx_gt.le, hx_lt⟩
  set w : ℝ := lambertWMinusOne (u * exp u)
  have hw_le : w ≤ -1 := lambertWMinusOne_le_neg_one hx_mem
  have hw_a : w ≤ a := hw_le.trans ha.le
  have hwu : w = u := hinj hw_a hu_le (lambertWMinusOne_mul_exp hx_mem)
  linarith

/-- Exact injectivity threshold of $w \mapsto w e^w$ on lower half-lines: $w \mapsto w e^w$ is
injective on $(-\infty, a]$ if and only if $a \le -1$. -/
theorem injOn_mul_exp_Iic_iff {a : ℝ} :
    InjOn (fun w : ℝ ↦ w * exp w) (Iic a) ↔ a ≤ -1 := by
  constructor
  · intro hinj
    by_contra hlt
    exact not_injOn_mul_exp_Iic_of_neg_one_lt (lt_of_not_ge hlt) hinj
  · intro ha
    exact strictAntiOn_mul_exp_Iic.injOn.mono (Iic_subset_Iic.mpr ha)

/-- Global non-injectivity of $w \mapsto w e^w$ on $\mathbb{R}$ across the critical point $-1$. -/
theorem not_injective_mul_exp : ¬ Function.Injective (fun w : ℝ ↦ w * exp w) := by
  intro hinj
  exact not_injOn_mul_exp_Iic_of_neg_one_lt (a := 0) (by norm_num) hinj.injOn

/-- Concrete two-branch witness: $-2 e^{-2}$ admits a second preimage in $(-1, 0)$ under
$w \mapsto w e^w$ distinct from $W_{-1}(-2 e^{-2}) = -2$. -/
theorem exists_mem_Ioo_neg_one_zero_mul_exp_eq_neg_two_mul_exp_neg_two :
    ∃ u ∈ Ioo (-1 : ℝ) 0, u * exp u = -2 * exp (-2) := by
  have hx_gt : -exp (-1) < -2 * exp (-2) := by
    have h := strictAntiOn_mul_exp_Iic (by norm_num : (-2 : ℝ) ≤ -1) self_mem_Iic
      (by norm_num : (-2 : ℝ) < -1)
    simpa using h
  have hx_lt : -2 * exp (-2) < 0 := mul_neg_of_neg_of_pos (by norm_num) (exp_pos (-2))
  have hmem : -2 * exp (-2) ∈ Icc ((-1 : ℝ) * exp (-1)) (0 * exp 0) := by
    refine ⟨by simpa using hx_gt.le, ?_⟩
    simpa using hx_lt.le
  obtain ⟨u, huIcc, huEq⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) continuous_mul_exp.continuousOn hmem
  refine ⟨u, ⟨lt_of_le_of_ne huIcc.1 ?_, lt_of_le_of_ne huIcc.2 ?_⟩, huEq⟩
  · rintro rfl
    simp only [neg_one_mul] at huEq
    exact hx_gt.ne huEq
  · rintro rfl
    simp only [zero_mul] at huEq
    exact hx_lt.ne' huEq

/-! ### Antitonicity, order equivalences, continuity, and divergence at `0⁻` -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem strictAntiOn_lambertWMinusOne : StrictAntiOn lambertWMinusOne (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hanti :
      lambertWMinusOne y * exp (lambertWMinusOne y) ≤
        lambertWMinusOne x * exp (lambertWMinusOne x) :=
    strictAntiOn_mul_exp_Iic.antitoneOn
      (lambertWMinusOne_le_neg_one hx) (lambertWMinusOne_le_neg_one hy) hle
  rw [lambertWMinusOne_mul_exp hy, lambertWMinusOne_mul_exp hx] at hanti
  linarith

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem antitoneOn_lambertWMinusOne : AntitoneOn lambertWMinusOne (Ico (-exp (-1)) 0) :=
  strictAntiOn_lambertWMinusOne.antitoneOn

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) \le w$ if and only
if $w e^w \le x$. -/
theorem lambertWMinusOne_le_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWMinusOne x ≤ w ↔ w * exp w ≤ x := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc w * exp w ≤ lambertWMinusOne x * exp (lambertWMinusOne x) :=
          strictAntiOn_mul_exp_Iic.antitoneOn (lambertWMinusOne_le_neg_one hx) hw h
      _ = x := lambertWMinusOne_mul_exp hx
  · intro h
    calc lambertWMinusOne x ≤ lambertWMinusOne (w * exp w) := antitoneOn_lambertWMinusOne hxw hx h
      _ = w := lambertWMinusOne_mul_exp_self hw

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w \le W_{-1}(x)$ if and only
if $x \le w e^w$. -/
theorem le_lambertWMinusOne_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w ≤ lambertWMinusOne x ↔ x ≤ w * exp w := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc x = lambertWMinusOne x * exp (lambertWMinusOne x) := (lambertWMinusOne_mul_exp hx).symm
      _ ≤ w * exp w := strictAntiOn_mul_exp_Iic.antitoneOn hw (lambertWMinusOne_le_neg_one hx) h
  · intro h
    calc w = lambertWMinusOne (w * exp w) := (lambertWMinusOne_mul_exp_self hw).symm
      _ ≤ lambertWMinusOne x := antitoneOn_lambertWMinusOne hx hxw h

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) < w$ if and
only if $w e^w < x$. -/
theorem lambertWMinusOne_lt_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWMinusOne x < w ↔ w * exp w < x := by
  rw [← not_le, le_lambertWMinusOne_iff hx hw, not_le]

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w < W_{-1}(x)$ if and
only if $x < w e^w$. -/
theorem lt_lambertWMinusOne_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w < lambertWMinusOne x ↔ x < w * exp w := by
  rw [← not_le, lambertWMinusOne_le_iff hx hw, not_le]

private def negWewOrderIso : Ici (1 : ℝ) ≃o Ico (-exp (-1)) 0 where
  toFun t := ⟨-t.1 * exp (-t.1), mapsTo_mul_exp_Iic (mem_Iic.mpr (by linarith [mem_Ici.mp t.2]))⟩
  invFun x := ⟨-lambertWMinusOne x.1, mem_Ici.mpr (by linarith [lambertWMinusOne_le_neg_one x.2])⟩
  left_inv t := Subtype.ext <| by
    have h := lambertWMinusOne_mul_exp_self (w := -t.1) (by linarith [mem_Ici.mp t.2])
    linarith
  right_inv x := Subtype.ext <| by
    simpa using lambertWMinusOne_mul_exp x.2
  map_rel_iff' {u v} := by
    change -u.1 * exp (-u.1) ≤ -v.1 * exp (-v.1) ↔ u.1 ≤ v.1
    rw [strictAntiOn_mul_exp_Iic.le_iff_ge
      (mem_Iic.mpr (by linarith [mem_Ici.mp u.2]))
      (mem_Iic.mpr (by linarith [mem_Ici.mp v.2]))]
    exact neg_le_neg_iff

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWMinusOne : ContinuousOn lambertWMinusOne (Ico (-exp (-1)) 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hneg : Continuous (fun x : Ico (-exp (-1)) 0 ↦ -lambertWMinusOne x.1) :=
    continuous_subtype_val.comp negWewOrderIso.toHomeomorph.symm.continuous
  exact hneg.neg.congr fun x ↦ neg_neg _

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWMinusOne {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    ContinuousAt lambertWMinusOne x :=
  continuousOn_lambertWMinusOne.continuousAt
    (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Ico_self)

/-- The lower Lambert $W$ branch tends to $-\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWMinusOne_nhdsLT_zero : Tendsto lambertWMinusOne (𝓝[<] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  set w : ℝ := min (-1) M
  have hw : w ≤ -1 := min_le_left (-1) M
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  filter_upwards [Ioo_mem_nhdsLT hxw.2] with x hx
  have hx_mem : x ∈ Ico (-exp (-1)) 0 := ⟨hxw.1.trans hx.1.le, hx.2⟩
  calc lambertWMinusOne x ≤ lambertWMinusOne (w * exp w) :=
        antitoneOn_lambertWMinusOne hxw hx_mem hx.1.le
    _ = w := lambertWMinusOne_mul_exp_self hw
    _ ≤ M := min_le_right (-1) M

/-! ### Differentiability, derivatives, and logarithmic identity -/

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasStrictDerivAt_lambertWMinusOne {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasStrictDerivAt lambertWMinusOne (exp (-lambertWMinusOne x) / (1 + lambertWMinusOne x)) x := by
  have hW : lambertWMinusOne x < -1 := lambertWMinusOne_lt_neg_one hx
  have h1 : lambertWMinusOne x + 1 ≠ 0 := by linarith
  have hf' : (lambertWMinusOne x + 1) * exp (lambertWMinusOne x) ≠ 0 :=
    mul_ne_zero h1 (exp_ne_zero _)
  have hfg : ∀ᶠ y in 𝓝 x, lambertWMinusOne y * exp (lambertWMinusOne y) = y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
      fun _ hy ↦ lambertWMinusOne_mul_exp ⟨hy.1.le, hy.2⟩
  have hder :=
    (hasStrictDerivAt_mul_exp (lambertWMinusOne x)).of_local_left_inverse
      (continuousAt_lambertWMinusOne hx) hf' hfg
  convert hder using 1
  rw [exp_neg, div_eq_mul_inv, mul_inv, mul_comm, add_comm]

/-- Differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasDerivAt_lambertWMinusOne {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWMinusOne (exp (-lambertWMinusOne x) / (1 + lambertWMinusOne x)) x :=
  (hasStrictDerivAt_lambertWMinusOne hx).hasDerivAt

/-- Rational strict-derivative formula for the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasStrictDerivAt_lambertWMinusOne_div {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasStrictDerivAt lambertWMinusOne (lambertWMinusOne x / (x * (1 + lambertWMinusOne x))) x := by
  convert hasStrictDerivAt_lambertWMinusOne hx using 1
  have hW1 : 1 + lambertWMinusOne x ≠ 0 := by linarith [lambertWMinusOne_lt_neg_one hx]
  have hmul : lambertWMinusOne x * exp (lambertWMinusOne x) = x :=
    lambertWMinusOne_mul_exp ⟨hx.1.le, hx.2⟩
  rw [exp_neg]
  field_simp [hx.2.ne, hW1, exp_ne_zero]
  linarith

/-- Rational derivative formula for the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWMinusOne_div {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWMinusOne (lambertWMinusOne x / (x * (1 + lambertWMinusOne x))) x :=
  (hasStrictDerivAt_lambertWMinusOne_div hx).hasDerivAt

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWMinusOne :
    DifferentiableOn ℝ lambertWMinusOne (Ioo (-exp (-1)) 0) :=
  fun _ hx ↦ (hasDerivAt_lambertWMinusOne hx).differentiableAt.differentiableWithinAt

/-- Derivative of the lower Lambert $W$ branch for $x \in (-e^{-1}, 0)$. -/
theorem deriv_lambertWMinusOne {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWMinusOne x = exp (-lambertWMinusOne x) / (1 + lambertWMinusOne x) :=
  (hasDerivAt_lambertWMinusOne hx).deriv

/-- Rational derivative identity for the lower Lambert $W$ branch on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWMinusOne_eq_div {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWMinusOne x = lambertWMinusOne x / (x * (1 + lambertWMinusOne x)) :=
  (hasDerivAt_lambertWMinusOne_div hx).deriv

/-- Strict negativity of the derivative of $W_{-1}$ on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWMinusOne_neg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWMinusOne x < 0 := by
  rw [deriv_lambertWMinusOne hx]
  exact div_neg_of_pos_of_neg (exp_pos _) (by linarith [lambertWMinusOne_lt_neg_one hx])

/-- Exponential identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWMinusOne {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    exp (lambertWMinusOne x) = x / lambertWMinusOne x :=
  eq_div_of_mul_eq (lambertWMinusOne_ne_zero hx)
    (by rw [mul_comm]; exact lambertWMinusOne_mul_exp hx)

/-- Logarithmic identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) + \ln(-W_{-1}(x)) = \ln(-x)$. -/
theorem lambertWMinusOne_add_log_neg_eq_log_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWMinusOne x + log (-lambertWMinusOne x) = log (-x) := by
  have hW_neg : 0 < -lambertWMinusOne x := neg_pos.mpr (lambertWMinusOne_neg hx)
  have hmul : (-lambertWMinusOne x) * exp (lambertWMinusOne x) = -x := by
    linarith [lambertWMinusOne_mul_exp hx]
  calc lambertWMinusOne x + log (-lambertWMinusOne x)
      = log (exp (lambertWMinusOne x)) + log (-lambertWMinusOne x) := by rw [log_exp]
    _ = log (-lambertWMinusOne x) + log (exp (lambertWMinusOne x)) := add_comm _ _
    _ = log ((-lambertWMinusOne x) * exp (lambertWMinusOne x)) :=
        (log_mul hW_neg.ne' (exp_ne_zero _)).symm
    _ = log (-x) := by rw [hmul]

/-! ### Logarithmic enclosures and two-term asymptotic expansion as `ε → 0⁺` -/

/-- Two-term upper bound $W_{-1}(-\varepsilon) \le \ln \varepsilon - \ln(-\ln \varepsilon)$ for all
$\varepsilon \in (0, e^{-1}]$. -/
theorem lambertWMinusOne_neg_le_log_sub_log_neg_log {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ exp (-1)) :
    lambertWMinusOne (-ε) ≤ log ε - log (-log ε) := by
  have hx : -ε ∈ Ico (-exp (-1)) 0 := ⟨neg_le_neg hε, neg_lt_zero.mpr hε0⟩
  have hlog_le : log ε ≤ -1 := by
    simpa [log_exp] using log_le_log hε0 hε
  have hu_ge : 1 ≤ -log ε := by linarith
  have hu_pos : 0 < -log ε := zero_lt_one.trans_le hu_ge
  have hlog_u_nonneg : 0 ≤ log (-log ε) := log_nonneg hu_ge
  have hw_le : log ε - log (-log ε) ≤ -1 := by linarith
  rw [lambertWMinusOne_le_iff hx hw_le]
  have hexp : exp (log ε - log (-log ε)) = ε / (-log ε) := by
    rw [exp_sub, exp_log hε0, exp_log hu_pos]
  rw [hexp]
  have hprod_nonneg : 0 ≤ ε * (log (-log ε) / (-log ε)) := by positivity
  have hid : (log ε - log (-log ε)) * (ε / (-log ε)) = -ε - ε * (log (-log ε) / (-log ε)) := by
    have hlog_ne : log ε ≠ 0 := by linarith
    field_simp [hu_pos.ne', hlog_ne]
    ring
  linarith

/-- Elementary upper bound $W_{-1}(-\varepsilon) \le \ln \varepsilon$ for all
$\varepsilon \in (0, e^{-1}]$. -/
theorem lambertWMinusOne_neg_le_log {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ exp (-1)) :
    lambertWMinusOne (-ε) ≤ log ε := by
  have hlog_le : log ε ≤ -1 := by
    simpa [log_exp] using log_le_log hε0 hε
  have hlog_u_nonneg : 0 ≤ log (-log ε) := log_nonneg (by linarith)
  linarith [lambertWMinusOne_neg_le_log_sub_log_neg_log hε0 hε]

/-- Strict upper bound $W_{-1}(-\varepsilon) < \ln \varepsilon$ for all
$\varepsilon \in (0, e^{-1})$. -/
theorem lambertWMinusOne_neg_lt_log {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exp (-1)) :
    lambertWMinusOne (-ε) < log ε := by
  have hx : -ε ∈ Ico (-exp (-1)) 0 := ⟨(neg_lt_neg hε).le, neg_lt_zero.mpr hε0⟩
  have hlog_lt : log ε < -1 := by
    simpa [log_exp] using log_lt_log hε0 hε
  rw [lambertWMinusOne_lt_iff hx hlog_lt.le, exp_log hε0]
  nlinarith

/-- Lower bound $\ln \varepsilon - 2 \ln(-\ln \varepsilon) \le W_{-1}(-\varepsilon)$ for all
$\varepsilon \in (0, e^{-2}]$. -/
theorem log_sub_two_mul_log_neg_log_le_lambertWMinusOne_neg {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ exp (-2)) :
    log ε - 2 * log (-log ε) ≤ lambertWMinusOne (-ε) := by
  have hexp2_le : exp (-2) ≤ exp (-1) := exp_le_exp.mpr (by norm_num)
  have hx : -ε ∈ Ico (-exp (-1)) 0 :=
    ⟨neg_le_neg (hε.trans hexp2_le), neg_lt_zero.mpr hε0⟩
  have hlog_le : log ε ≤ -2 := by
    simpa [log_exp] using log_le_log hε0 hε
  set u : ℝ := -log ε
  have hu_ge : 2 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hlog_u_nonneg : 0 ≤ log u := log_nonneg (by linarith)
  have hw_le : log ε - 2 * log u ≤ -1 := by linarith
  rw [le_lambertWMinusOne_iff hx hw_le]
  have hexp : exp (log ε - 2 * log u) = ε / u ^ 2 := by
    rw [exp_sub, exp_log hε0, show (2 : ℝ) * log u = log u + log u by ring,
      exp_add, exp_log hu_pos, sq]
  rw [hexp]
  have hlog_sub : log u ≤ u - 1 := log_le_sub_one_of_pos hu_pos
  have hquad : u + 2 * log u ≤ u ^ 2 := by
    have h1 : 0 ≤ (u - 1) * (u - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hdiv_le : (u + 2 * log u) / u ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hu_pos)).mpr hquad
  have hid : (log ε - 2 * log u) * (ε / u ^ 2) = -ε * ((u + 2 * log u) / u ^ 2) := by
    have hlog_eq : log ε = -u := by simp [u]
    rw [hlog_eq]
    ring
  rw [hid]
  nlinarith

/-- First-order asymptotic at $0^-$: $W_{-1}(-\varepsilon) / \ln \varepsilon \to 1$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_lambertWMinusOne_neg_div_log :
    Tendsto (fun ε : ℝ ↦ lambertWMinusOne (-ε) / log ε) (𝓝[>] 0) (𝓝 1) := by
  have hneg_log_top : Tendsto (fun ε : ℝ ↦ -log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hlog_div : Tendsto (fun ε : ℝ ↦ log (-log ε) / (-log ε)) (𝓝[>] 0) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hneg_log_top
  have hup_tendsto :
      Tendsto (fun ε : ℝ ↦ 1 + 2 * (log (-log ε) / (-log ε))) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlog_div.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tendsto ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (exp_pos (-2))] with ε hε
    have hexp2_le : exp (-2) ≤ exp (-1) := exp_le_exp.mpr (by norm_num)
    have hlog_neg : log ε < 0 := by
      have h : log ε < -2 := by simpa [log_exp] using log_lt_log hε.1 hε.2
      linarith
    exact (one_le_div_of_neg hlog_neg).mpr
      (lambertWMinusOne_neg_le_log hε.1 (hε.2.le.trans hexp2_le))
  · filter_upwards [Ioo_mem_nhdsGT (exp_pos (-2))] with ε hε
    have hlog_neg : log ε < 0 := by
      have h : log ε < -2 := by simpa [log_exp] using log_lt_log hε.1 hε.2
      linarith
    rw [div_le_iff_of_neg hlog_neg]
    have hid : (1 + 2 * (log (-log ε) / (-log ε))) * log ε = log ε - 2 * log (-log ε) := by
      have hne : -log ε ≠ 0 := neg_ne_zero.mpr hlog_neg.ne
      field_simp [hne, hlog_neg.ne]
      ring
    rw [hid]
    exact log_sub_two_mul_log_neg_log_le_lambertWMinusOne_neg hε.1 hε.2.le

/-- Two-term asymptotic expansion at $0^-$:
$W_{-1}(-\varepsilon) - (\ln \varepsilon - \ln(-\ln \varepsilon)) \to 0$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_lambertWMinusOne_neg_sub_log_sub_log_neg_log :
    Tendsto (fun ε : ℝ ↦ lambertWMinusOne (-ε) - (log ε - log (-log ε))) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Tendsto (fun ε : ℝ ↦ -log (lambertWMinusOne (-ε) / log ε)) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).neg.tendsto.comp tendsto_lambertWMinusOne_neg_div_log
    simpa [Function.comp_def, log_one] using h
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (exp_pos (-1))] with ε hε
  have hx : -ε ∈ Ico (-exp (-1)) 0 := ⟨hε.2.le |> neg_le_neg, neg_lt_zero.mpr hε.1⟩
  have hlog_lt : log ε < -1 := by
    simpa [log_exp] using log_lt_log hε.1 hε.2
  have hu_pos : 0 < -log ε := by linarith
  have hW_pos : 0 < -lambertWMinusOne (-ε) := neg_pos.mpr (lambertWMinusOne_neg hx)
  have hdiv_eq : lambertWMinusOne (-ε) / log ε = (-lambertWMinusOne (-ε)) / (-log ε) :=
    (neg_div_neg_eq _ _).symm
  rw [hdiv_eq, log_div hW_pos.ne' hu_pos.ne']
  have hid := lambertWMinusOne_add_log_neg_eq_log_neg hx
  simp only [neg_neg] at hid
  linarith

/-! ### Supercritical power-exponential inversion (`y ^ m * r ^ y = z`) -/

private lemma log_one_div_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < log (1 / r) :=
  log_pos ((one_lt_div hr0).mpr hr1)

private lemma arg_power_exp_mem_Ico {m r z : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1)
    (hz0 : 0 < z) (hz : z ≤ (m / (log (1 / r) * exp 1)) ^ m) :
    -(log (1 / r) / m) * z ^ (1 / m) ∈ Ico (-exp (-1)) 0 := by
  have hα : 0 < log (1 / r) := log_one_div_pos hr0 hr1
  have hαm : 0 < log (1 / r) / m := div_pos hα hm
  have hz_rpow_pos : 0 < z ^ (1 / m) := rpow_pos_of_pos hz0 (1 / m)
  have hbase_pos : 0 < m / (log (1 / r) * exp 1) :=
    div_pos hm (mul_pos hα (exp_pos 1))
  have hz_rpow_le : z ^ (1 / m) ≤ m / (log (1 / r) * exp 1) := by
    calc z ^ (1 / m)
        ≤ ((m / (log (1 / r) * exp 1)) ^ m) ^ (1 / m) :=
          rpow_le_rpow hz0.le hz (one_div_pos.mpr hm).le
      _ = m / (log (1 / r) * exp 1) := by
          rw [← rpow_mul hbase_pos.le, mul_one_div_cancel hm.ne', rpow_one]
  have hprod_le : (log (1 / r) / m) * z ^ (1 / m) ≤ exp (-1) := by
    calc (log (1 / r) / m) * z ^ (1 / m)
        ≤ (log (1 / r) / m) * (m / (log (1 / r) * exp 1)) :=
          mul_le_mul_of_nonneg_left hz_rpow_le hαm.le
      _ = (exp 1)⁻¹ := by
          field_simp [hα.ne', hm.ne', (exp_pos 1).ne']
      _ = exp (-1) := (exp_neg 1).symm
  refine ⟨?_, ?_⟩
  · linarith
  · have hpos : 0 < (log (1 / r) / m) * z ^ (1 / m) := mul_pos hαm hz_rpow_pos
    linarith

private lemma rpow_mul_rpow_one_div {m r y : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hy0 : 0 < y) :
    (y ^ m * r ^ y) ^ (1 / m) = y * exp (-(log (1 / r) / m) * y) := by
  have hym_pos : 0 < y ^ m := rpow_pos_of_pos hy0 m
  have hry_pos : 0 < r ^ y := rpow_pos_of_pos hr0 y
  have hlog_r : log r = -log (1 / r) := by
    rw [one_div, log_inv, neg_neg]
  rw [mul_rpow hym_pos.le hry_pos.le, ← rpow_mul hy0.le, mul_one_div_cancel hm.ne', rpow_one,
    ← rpow_mul hr0.le, rpow_def_of_pos hr0, hlog_r]
  congr 2
  ring

/-- Global upper bound on $(0, \infty)$: for $m > 0$, $0 < r < 1$, and every $y > 0$,
$y^m r^y \le \bigl(\frac{m}{\ln(1 / r)\,e}\bigr)^m$. -/
theorem rpow_mul_rpow_le_max {m r y : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1)
    (hy0 : 0 < y) :
    y ^ m * r ^ y ≤ (m / (log (1 / r) * exp 1)) ^ m := by
  have hα : 0 < log (1 / r) := log_one_div_pos hr0 hr1
  set t : ℝ := (log (1 / r) / m) * y
  have ht : 0 < t := mul_pos (div_pos hα hm) hy0
  have hlog_t : log t - t ≤ -1 := by linarith [log_le_sub_one_of_pos ht]
  have hexp_t : t * exp (-t) ≤ exp (-1) := by
    have h := exp_le_exp.mpr hlog_t
    rwa [sub_eq_add_neg, exp_add, exp_log ht] at h
  have hy_exp : y * exp (-t) ≤ m / (log (1 / r) * exp 1) := by
    have hmul : (m / log (1 / r)) * (t * exp (-t)) ≤ (m / log (1 / r)) * exp (-1) :=
      mul_le_mul_of_nonneg_left hexp_t (div_pos hm hα).le
    have hlhs : (m / log (1 / r)) * (t * exp (-t)) = y * exp (-t) := by
      simp only [t]
      field_simp [hm.ne', hα.ne']
    have hrhs : (m / log (1 / r)) * exp (-1) = m / (log (1 / r) * exp 1) := by
      rw [exp_neg]
      field_simp [hα.ne', (exp_pos 1).ne']
    linarith
  have hprod_pos : 0 < y ^ m * r ^ y :=
    mul_pos (rpow_pos_of_pos hy0 m) (rpow_pos_of_pos hr0 y)
  have h1 : (y ^ m * r ^ y) ^ (1 / m) ≤ m / (log (1 / r) * exp 1) := by
    have heq : -(log (1 / r) / m) * y = -t := by simp only [t]; ring
    rw [rpow_mul_rpow_one_div hm hr0 hy0, heq]
    exact hy_exp
  calc y ^ m * r ^ y
      = ((y ^ m * r ^ y) ^ (1 / m)) ^ m := by
          rw [← rpow_mul hprod_pos.le, one_div_mul_cancel hm.ne', rpow_one]
    _ ≤ (m / (log (1 / r) * exp 1)) ^ m :=
          rpow_le_rpow (rpow_pos_of_pos hprod_pos _).le h1 hm.le

/-- Supercritical range of the closed-form $W_{-1}$ solution: for $m > 0$, $0 < r < 1$, and
$0 < z \le \bigl(\frac{m}{\ln(1 / r)\,e}\bigr)^m$, one has
$\frac{m}{\ln(1 / r)} \le -\frac{m}{\ln(1 / r)} W_{-1}\bigl(-\frac{\ln(1 / r)}{m} z^{1 / m}\bigr)$.
-/
theorem div_log_one_div_le_neg_mul_lambertWMinusOne {m r z : ℝ} (hm : 0 < m) (hr0 : 0 < r)
    (hr1 : r < 1) (hz0 : 0 < z) (hz : z ≤ (m / (log (1 / r) * exp 1)) ^ m) :
    m / log (1 / r) ≤ -(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) := by
  have hα : 0 < log (1 / r) := log_one_div_pos hr0 hr1
  have hW : lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) ≤ -1 :=
    lambertWMinusOne_le_neg_one (arg_power_exp_mem_Ico hm hr0 hr1 hz0 hz)
  have hmα : 0 < m / log (1 / r) := div_pos hm hα
  nlinarith

private lemma neg_div_mul_le_neg_one {m r y : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1)
    (hy : m / log (1 / r) ≤ y) :
    -(log (1 / r) / m) * y ≤ -1 := by
  have hα : 0 < log (1 / r) := log_one_div_pos hr0 hr1
  have hmul : (log (1 / r) / m) * (m / log (1 / r)) ≤ (log (1 / r) / m) * y :=
    mul_le_mul_of_nonneg_left hy (div_pos hα hm).le
  have hc : (log (1 / r) / m) * (m / log (1 / r)) = 1 := by field_simp [hα.ne', hm.ne']
  linarith

/-- Exact equivalence for supercritical power-exponential roots: for $m > 0$, $0 < r < 1$,
$0 < z \le \bigl(\frac{m}{\ln(1 / r)\,e}\bigr)^m$, and $y \ge \frac{m}{\ln(1 / r)}$,
$y^m r^y = z \iff y = -\frac{m}{\ln(1 / r)} W_{-1}\bigl(-\frac{\ln(1 / r)}{m} z^{1 / m}\bigr)$. -/
theorem rpow_mul_rpow_eq_iff_lambertWMinusOne {m r z y : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1)
    (hz0 : 0 < z) (hz : z ≤ (m / (log (1 / r) * exp 1)) ^ m) (hy : m / log (1 / r) ≤ y) :
    y ^ m * r ^ y = z ↔
      y = -(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) := by
  have hα : 0 < log (1 / r) := log_one_div_pos hr0 hr1
  have hy0 : 0 < y := (div_pos hm hα).trans_le hy
  have hx := arg_power_exp_mem_Ico hm hr0 hr1 hz0 hz
  have hw := neg_div_mul_le_neg_one hm hr0 hr1 hy
  have heq_y :
      (y = -(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m))) ↔
        lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) = -(log (1 / r) / m) * y := by
    constructor <;> intro h <;> (rw [h]; field_simp [hα.ne', hm.ne'])
  rw [heq_y, lambertWMinusOne_eq_iff hx hw]
  have hprod_pos : 0 < y ^ m * r ^ y :=
    mul_pos (rpow_pos_of_pos hy0 m) (rpow_pos_of_pos hr0 y)
  constructor
  · intro h
    have h1 : (y ^ m * r ^ y) ^ (1 / m) = z ^ (1 / m) := congrArg (· ^ (1 / m)) h
    rw [rpow_mul_rpow_one_div hm hr0 hy0] at h1
    linear_combination -(log (1 / r) / m) * h1
  · intro h
    have h1 : y * exp (-(log (1 / r) / m) * y) = z ^ (1 / m) :=
      mul_left_cancel₀ (neg_ne_zero.mpr (div_pos hα hm).ne') (by linarith [h])
    rw [← rpow_mul_rpow_one_div hm hr0 hy0] at h1
    have h2 : ((y ^ m * r ^ y) ^ (1 / m)) ^ m = (z ^ (1 / m)) ^ m := congrArg (· ^ m) h1
    rwa [← rpow_mul hprod_pos.le, ← rpow_mul hz0.le, one_div_mul_cancel hm.ne',
      rpow_one, rpow_one] at h2

/-- Direct right-inverse identity for the $W_{-1}$ root of $y^m r^y = z$. -/
theorem rpow_mul_rpow_neg_mul_lambertWMinusOne {m r z : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1)
    (hz0 : 0 < z) (hz : z ≤ (m / (log (1 / r) * exp 1)) ^ m) :
    (-(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m))) ^ m *
      r ^ (-(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m))) = z :=
  (rpow_mul_rpow_eq_iff_lambertWMinusOne hm hr0 hr1 hz0 hz
    (div_log_one_div_le_neg_mul_lambertWMinusOne hm hr0 hr1 hz0 hz)).mpr rfl

/-- Supercritical upper-tail inequality characterization: for $m > 0$, $0 < r < 1$,
$0 < z \le \bigl(\frac{m}{\ln(1 / r)\,e}\bigr)^m$, and $y \ge \frac{m}{\ln(1 / r)}$,
$y^m r^y \le z \iff -\frac{m}{\ln(1 / r)} W_{-1}\bigl(-\frac{\ln(1 / r)}{m} z^{1 / m}\bigr) \le y$.
-/
theorem rpow_mul_rpow_le_iff_lambertWMinusOne {m r z y : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1)
    (hz0 : 0 < z) (hz : z ≤ (m / (log (1 / r) * exp 1)) ^ m) (hy : m / log (1 / r) ≤ y) :
    y ^ m * r ^ y ≤ z ↔
      -(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) ≤ y := by
  have hα : 0 < log (1 / r) := log_one_div_pos hr0 hr1
  have hmα : 0 < m / log (1 / r) := div_pos hm hα
  have hαm : 0 < log (1 / r) / m := div_pos hα hm
  have hy0 : 0 < y := hmα.trans_le hy
  have hx := arg_power_exp_mem_Ico hm hr0 hr1 hz0 hz
  have hw := neg_div_mul_le_neg_one hm hr0 hr1 hy
  have hle_y :
      (-(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) ≤ y) ↔
        -(log (1 / r) / m) * y ≤ lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) := by
    constructor <;> intro h
    · have h1 := mul_le_mul_of_nonneg_left h hαm.le
      have hc : (log (1 / r) / m) * (-(m / log (1 / r)) *
          lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m))) =
          -lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) := by field_simp [hα.ne', hm.ne']
      linarith
    · have h1 := mul_le_mul_of_nonneg_left h hmα.le
      have hc : (m / log (1 / r)) * (-(log (1 / r) / m) * y) = -y := by field_simp [hα.ne', hm.ne']
      linarith
  rw [hle_y, le_lambertWMinusOne_iff hx hw]
  have hprod_pos : 0 < y ^ m * r ^ y :=
    mul_pos (rpow_pos_of_pos hy0 m) (rpow_pos_of_pos hr0 y)
  constructor
  · intro h
    have h1 := rpow_le_rpow hprod_pos.le h (one_div_pos.mpr hm).le
    rw [rpow_mul_rpow_one_div hm hr0 hy0] at h1
    linarith [mul_le_mul_of_nonneg_left h1 hαm.le]
  · intro h
    have h1 : y * exp (-(log (1 / r) / m) * y) ≤ z ^ (1 / m) := by
      have h2 := mul_le_mul_of_nonneg_left h hmα.le
      have hl : (m / log (1 / r)) * (-(log (1 / r) / m) * z ^ (1 / m)) = -z ^ (1 / m) := by
        field_simp [hα.ne', hm.ne']
      have hr : (m / log (1 / r)) *
          (-(log (1 / r) / m) * y * exp (-(log (1 / r) / m) * y)) =
          -(y * exp (-(log (1 / r) / m) * y)) := by field_simp [hα.ne', hm.ne']
      linarith
    rw [← rpow_mul_rpow_one_div hm hr0 hy0] at h1
    have h2 := rpow_le_rpow (rpow_pos_of_pos hprod_pos _).le h1 hm.le
    rwa [← rpow_mul hprod_pos.le, ← rpow_mul hz0.le, one_div_mul_cancel hm.ne',
      rpow_one, rpow_one] at h2

/-- Supercritical lower-tail inequality characterization: for $m > 0$, $0 < r < 1$,
$0 < z \le \bigl(\frac{m}{\ln(1 / r)\,e}\bigr)^m$, and $y \ge \frac{m}{\ln(1 / r)}$,
$z \le y^m r^y \iff y \le -\frac{m}{\ln(1 / r)} W_{-1}\bigl(-\frac{\ln(1 / r)}{m} z^{1 / m}\bigr)$.
-/
theorem le_rpow_mul_rpow_iff_lambertWMinusOne {m r z y : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1)
    (hz0 : 0 < z) (hz : z ≤ (m / (log (1 / r) * exp 1)) ^ m) (hy : m / log (1 / r) ≤ y) :
    z ≤ y ^ m * r ^ y ↔
      y ≤ -(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * z ^ (1 / m)) := by
  have hle := rpow_mul_rpow_le_iff_lambertWMinusOne hm hr0 hr1 hz0 hz hy
  have heq := rpow_mul_rpow_eq_iff_lambertWMinusOne hm hr0 hr1 hz0 hz hy
  constructor <;> intro h <;> by_contra hlt <;> push Not at hlt
  · linarith [heq.mp (le_antisymm (hle.mpr hlt.le) h)]
  · linarith [heq.mpr (le_antisymm h (hle.mp hlt.le))]

/-! ### Asymptotics of inverse power-exponential thresholds -/

private lemma tendsto_power_exp_eps_nhdsGT_zero {c m r : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun x : ℝ ↦ (log (1 / r) / m) * (1 / (c * x)) ^ (1 / m)) atTop (𝓝[>] 0) := by
  have hαm : 0 < log (1 / r) / m := div_pos (log_one_div_pos hr0 hr1) hm
  have hcx : Tendsto (fun x : ℝ ↦ c * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have hrpow : Tendsto (fun x : ℝ ↦ (1 / (c * x)) ^ (1 / m)) atTop (𝓝 0) := by
    refine ((_root_.tendsto_rpow_neg_atTop (one_div_pos.mpr hm)).comp hcx).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hcx_pos : 0 < c * x := mul_pos hc hx
    rw [Function.comp_apply, rpow_neg hcx_pos.le, ← inv_rpow hcx_pos.le, one_div (c * x)]
  have h0 : Tendsto (fun x : ℝ ↦ (log (1 / r) / m) * (1 / (c * x)) ^ (1 / m)) atTop (𝓝 0) := by
    simpa using hrpow.const_mul (log (1 / r) / m)
  refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact mul_pos hαm (rpow_pos_of_pos (one_div_pos.mpr (mul_pos hc hx)) _)

private lemma log_power_exp_eps {c m r x : ℝ} (hc : 0 < c) (hm : 0 < m) (hr0 : 0 < r)
    (hr1 : r < 1) (hx0 : 0 < x) :
    log ((log (1 / r) / m) * (1 / (c * x)) ^ (1 / m)) =
      log (log (1 / r) / m) - (1 / m) * (log c + log x) := by
  have hαm : 0 < log (1 / r) / m := div_pos (log_one_div_pos hr0 hr1) hm
  have hcx_pos : 0 < c * x := mul_pos hc hx0
  have hrpow_pos : 0 < (1 / (c * x)) ^ (1 / m) := rpow_pos_of_pos (one_div_pos.mpr hcx_pos) _
  rw [log_mul hαm.ne' hrpow_pos.ne', log_rpow (one_div_pos.mpr hcx_pos), one_div (c * x),
    log_inv, log_mul hc.ne' hx0.ne']
  ring

/-- Leading ratio limit for inverse power-exponential thresholds on $\mathbb{R}$: for $c > 0$,
$m > 0$, and $0 < r < 1$,
$\frac{-(m / \ln(1 / r)) W_{-1}(-(\ln(1 / r) / m) (1 / (c x))^{1 / m})}{\ln x / \ln(1 / r)} \to 1$
as $x \to +\infty$. -/
theorem tendsto_neg_div_log_mul_lambertWMinusOne_div_atTop {c m r : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun x : ℝ ↦
      (-(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * (1 / (c * x)) ^ (1 / m))) /
        (log x / log (1 / r)))
      atTop (𝓝 1) := by
  have hα : 0 < log (1 / r) := log_one_div_pos hr0 hr1
  set ε : ℝ → ℝ := fun x ↦ (log (1 / r) / m) * (1 / (c * x)) ^ (1 / m)
  set K : ℝ := log c - m * log (log (1 / r) / m)
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) := tendsto_power_exp_eps_nhdsGT_zero hc hm hr0 hr1
  have hW_div : Tendsto (fun x : ℝ ↦ lambertWMinusOne (-ε x) / log (ε x)) atTop (𝓝 1) :=
    tendsto_lambertWMinusOne_neg_div_log.comp hε_gt
  have hK_div : Tendsto (fun x : ℝ ↦ 1 + K / log x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_atTop)
  have hprod : Tendsto (fun x : ℝ ↦ (lambertWMinusOne (-ε x) / log (ε x)) * (1 + K / log x))
      atTop (𝓝 1) := by
    simpa using hW_div.mul hK_div
  refine hprod.congr' ?_
  have hev_eps : ∀ᶠ x in atTop, ε x ∈ Ioo (0 : ℝ) 1 :=
    hε_gt.eventually (Ioo_mem_nhdsGT zero_lt_one)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_eps] with x hx1 hεx
  have hlogx : 0 < log x := log_pos hx1
  have hlog_eps_neg : log (ε x) < 0 := log_neg hεx.1 hεx.2
  have hlog_eps_eq : log (ε x) = log (log (1 / r) / m) - (1 / m) * (log c + log x) :=
    log_power_exp_eps hc hm hr0 hr1 (zero_lt_one.trans hx1)
  have h1K : 1 + K / log x = -m * log (ε x) / log x := by
    rw [hlog_eps_eq]; dsimp only [K]; field_simp [hm.ne', hlogx.ne']; ring
  have hneg_eq : -(log (1 / r) / m) * (1 / (c * x)) ^ (1 / m) = -ε x := by dsimp only [ε]; ring
  rw [hneg_eq, h1K]
  field_simp [hα.ne', hlogx.ne', hlog_eps_neg.ne]

/-- Two-term asymptotic expansion for inverse power-exponential thresholds on $\mathbb{R}$:
for $c > 0$, $m > 0$, and $0 < r < 1$,
$-(m / \ln(1 / r)) W_{-1}(-(\ln(1 / r) / m) (1 / (c x))^{1 / m})
  - \bigl(\frac{\ln x}{\ln(1 / r)} + \frac{m}{\ln(1 / r)} \ln\frac{\ln x}{\ln(1 / r)}
    + \frac{\ln c}{\ln(1 / r)}\bigr) \to 0$ as $x \to +\infty$. -/
theorem tendsto_neg_div_log_mul_lambertWMinusOne_sub_atTop {c m r : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun x : ℝ ↦
      -(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * (1 / (c * x)) ^ (1 / m)) -
        (log x / log (1 / r) + (m / log (1 / r)) * log (log x / log (1 / r)) +
          log c / log (1 / r)))
      atTop (𝓝 0) := by
  have hα : 0 < log (1 / r) := log_one_div_pos hr0 hr1
  have hαm : 0 < log (1 / r) / m := div_pos hα hm
  set ε : ℝ → ℝ := fun x ↦ (log (1 / r) / m) * (1 / (c * x)) ^ (1 / m)
  set K : ℝ := log c - m * log (log (1 / r) / m)
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) := tendsto_power_exp_eps_nhdsGT_zero hc hm hr0 hr1
  have hE1 : Tendsto (fun x : ℝ ↦ lambertWMinusOne (-ε x) - (log (ε x) - log (-log (ε x))))
      atTop (𝓝 0) :=
    tendsto_lambertWMinusOne_neg_sub_log_sub_log_neg_log.comp hε_gt
  have hlog_1K : Tendsto (fun x : ℝ ↦ log (1 + K / log x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + K / log x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_atTop)
    have h2 := (continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [Function.comp_def, log_one] using h2
  have hcomb : Tendsto (fun x : ℝ ↦
      -(m / log (1 / r)) * (lambertWMinusOne (-ε x) - (log (ε x) - log (-log (ε x)))) +
        (m / log (1 / r)) * log (1 + K / log x))
      atTop (𝓝 0) := by
    simpa using (hE1.const_mul (-(m / log (1 / r)))).add (hlog_1K.const_mul (m / log (1 / r)))
  refine hcomb.congr' ?_
  have hev_log : ∀ᶠ x : ℝ in atTop, max 1 (-K) < log x :=
    tendsto_log_atTop.eventually_gt_atTop (max 1 (-K))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_log] with x hx1 hx_log
  have hlogx_gt_one : 1 < log x := (le_max_left 1 (-K)).trans_lt hx_log
  have hlogx_gt_negK : -K < log x := (le_max_right 1 (-K)).trans_lt hx_log
  have hlogx_pos : 0 < log x := zero_lt_one.trans hlogx_gt_one
  have hlogx_div_pos : 0 < log x / log (1 / r) := div_pos hlogx_pos hα
  have h1K_pos : 0 < 1 + K / log x := by
    have heq : 1 + K / log x = (log x + K) / log x := by field_simp [hlogx_pos.ne']
    rw [heq]; exact div_pos (by linarith) hlogx_pos
  have hlog_eps_eq : log (ε x) = log (log (1 / r) / m) - (1 / m) * (log c + log x) :=
    log_power_exp_eps hc hm hr0 hr1 (zero_lt_one.trans hx1)
  have hneg_log_eps_eq :
      -log (ε x) = (log (1 / r) / m) * (log x / log (1 / r)) * (1 + K / log x) := by
    rw [hlog_eps_eq]; dsimp only [K]; field_simp [hα.ne', hm.ne', hlogx_pos.ne']; ring
  have hlog_neg_log_eps :
      log (-log (ε x)) =
        log (log (1 / r) / m) + log (log x / log (1 / r)) + log (1 + K / log x) := by
    rw [hneg_log_eps_eq, log_mul (mul_pos hαm hlogx_div_pos).ne' h1K_pos.ne',
      log_mul hαm.ne' hlogx_div_pos.ne']
  have hneg_arg : -(log (1 / r) / m) * (1 / (c * x)) ^ (1 / m) = -ε x := by
    dsimp only [ε]; ring
  rw [hneg_arg, hlog_neg_log_eps, hlog_eps_eq]
  field_simp [hα.ne', hm.ne']
  ring

/-- Asymptotic equivalence of the inverse power-exponential threshold on $\mathbb{R}$:
for $c > 0$, $m > 0$, and $0 < r < 1$,
$-(m / \ln(1 / r)) W_{-1}(-(\ln(1 / r) / m) (1 / (c x))^{1 / m}) \sim \ln x / \ln(1 / r)$
as $x \to +\infty$. -/
theorem isEquivalent_neg_div_log_mul_lambertWMinusOne {c m r : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) :
    (fun x : ℝ ↦
      -(m / log (1 / r)) * lambertWMinusOne (-(log (1 / r) / m) * (1 / (c * x)) ^ (1 / m))) ~[atTop]
      (fun x : ℝ ↦ log x / log (1 / r)) :=
  isEquivalent_of_tendsto_one (tendsto_neg_div_log_mul_lambertWMinusOne_div_atTop hc hm hr0 hr1)

/-- Natural-number leading ratio limit for inverse power-exponential thresholds: for $c > 0$,
$m > 0$, and $0 < r < 1$, setting
$b_k = -(m / \ln(1 / r)) W_{-1}(-(\ln(1 / r) / m) (1 / (c k))^{1 / m})$, one has
$b_k / (\ln k / \ln(1 / r)) \to 1$ as $k \to \infty$. -/
theorem tendsto_nat_neg_div_log_mul_lambertWMinusOne_div_atTop {c m r : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦
      (-(m / log (1 / r)) *
        lambertWMinusOne (-(log (1 / r) / m) * (1 / (c * (k : ℝ))) ^ (1 / m))) /
        (log (k : ℝ) / log (1 / r)))
      atTop (𝓝 1) :=
  (tendsto_neg_div_log_mul_lambertWMinusOne_div_atTop hc hm hr0 hr1).comp
    tendsto_natCast_atTop_atTop

/-- Natural-number two-term asymptotic expansion for inverse power-exponential thresholds: for
$c > 0$, $m > 0$, and $0 < r < 1$, setting
$b_k = -(m / \ln(1 / r)) W_{-1}(-(\ln(1 / r) / m) (1 / (c k))^{1 / m})$, one has
$b_k - \bigl(\frac{\ln k}{\ln(1 / r)} + \frac{m}{\ln(1 / r)} \ln\frac{\ln k}{\ln(1 / r)}
  + \frac{\ln c}{\ln(1 / r)}\bigr) \to 0$ as $k \to \infty$. -/
theorem tendsto_nat_neg_div_log_mul_lambertWMinusOne_sub_atTop {c m r : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦
      -(m / log (1 / r)) *
        lambertWMinusOne (-(log (1 / r) / m) * (1 / (c * (k : ℝ))) ^ (1 / m)) -
        (log (k : ℝ) / log (1 / r) +
          (m / log (1 / r)) * log (log (k : ℝ) / log (1 / r)) +
          log c / log (1 / r)))
      atTop (𝓝 0) :=
  (tendsto_neg_div_log_mul_lambertWMinusOne_sub_atTop hc hm hr0 hr1).comp
    tendsto_natCast_atTop_atTop

/-- Natural-number asymptotic equivalence of inverse power-exponential thresholds: for $c > 0$,
$m > 0$, and $0 < r < 1$,
$-(m / \ln(1 / r)) W_{-1}(-(\ln(1 / r) / m) (1 / (c k))^{1 / m}) \sim \ln k / \ln(1 / r)$
as $k \to \infty$. -/
theorem isEquivalent_nat_neg_div_log_mul_lambertWMinusOne {c m r : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) :
    (fun k : ℕ ↦
      -(m / log (1 / r)) *
        lambertWMinusOne (-(log (1 / r) / m) * (1 / (c * (k : ℝ))) ^ (1 / m))) ~[atTop]
      (fun k : ℕ ↦ log (k : ℝ) / log (1 / r)) :=
  (isEquivalent_neg_div_log_mul_lambertWMinusOne hc hm hr0 hr1).comp_tendsto
    tendsto_natCast_atTop_atTop

end Real
