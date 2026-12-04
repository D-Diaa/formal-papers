module

public import PaperLib.NumberTheory.SmoothNumbers.BuchstabFunction

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Jurkat–Richert Linear Sieve Delayed-Differential Functions

This module constructs the Jurkat–Richert linear sieve functions `Nat.linearSieveF` and
`Nat.linearSievef` together with their difference `Nat.linearSieveH = F - f` via the stagewise
construction `Nat.jrMStage` / `Nat.jrM`, and proves their exact analytic properties using standard
Lean axioms:

- Closed forms $F(s) = 2 e^{\gamma} / s$ for $0 < s \le 3$, $f(s) = 0$ for $s \le 2$, and
  $f(s) = 2 e^{\gamma} \log(s - 1) / s$ for $2 \le s \le 4$.
- Continuity on $(0, \infty)$, the delay differential equations $(s F(s))' = f(s - 1)$ and
  $(s f(s))' = F(s - 1)$ for $s > 2$, and the Buchstab integral recurrences.
- Positivity and factorial decay $H(s) > 0$, $H(s) \le 2 e^{\gamma} / (\lfloor s \rfloor_+ - 1)!$,
  and the adjoint Laplace-transform proof that $0 \le f(s) < 1 < F(s)$ for all $s > 0$, with $F$
  strictly decreasing on $(0, \infty)$ and $f$ strictly increasing on $[2, \infty)$.

## Main declarations

- `Nat.jrMStage`, `Nat.jrM`, `Nat.linearSieveH`, `Nat.linearSieveF`, `Nat.linearSievef`
- `Nat.linearSieveF_of_pos_le_three`, `Nat.linearSievef_of_le_two`,
  `Nat.linearSievef_of_mem_Icc_two_four`, `Nat.linearSieveH_of_pos_le_two`
- `Nat.hasDerivAt_mul_linearSieveF`, `Nat.hasDerivAt_mul_linearSievef`,
  `Nat.mul_linearSieveF_sub_mul_linearSieveF`, `Nat.mul_linearSievef_sub_mul_linearSievef`
- `Nat.jrM_pos`, `Nat.linearSieveH_pos`, `Nat.linearSieveH_le_div_factorial_mul`,
  `Nat.tendsto_linearSieveF_atTop`, `Nat.tendsto_linearSievef_atTop`
- `Nat.linearSievef_lt_one`, `Nat.one_lt_linearSieveF`, `Nat.linearSievef_pos`,
  `Nat.strictAntiOn_linearSieveF`, `Nat.strictMonoOn_linearSievef`, `Nat.monotone_linearSievef`
-/

public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Nat

/-! ### Stagewise Difference Auxiliary Function `jrM` -/

/-- Recursive stagewise approximation to the normalized linear-sieve difference
$m(s) = \frac{s}{2 e^{\gamma}} (F(s) - f(s))$. -/
noncomputable def jrMStage : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, s =>
      if s ≤ (k + 2 : ℝ) then jrMStage k s
      else jrMStage k (k + 2) -
        ∫ t in (k + 2 : ℝ)..s, jrMStage k (t - 1) / (t - 1)

/-- Definitional unfolding lemma for `Nat.jrMStage`. -/
theorem jrMStage_def (k : ℕ) (s : ℝ) :
    jrMStage k s =
      match k with
      | 0 => 1
      | k + 1 =>
          if s ≤ (k + 2 : ℝ) then jrMStage k s
          else jrMStage k (k + 2) -
            ∫ t in (k + 2 : ℝ)..s, jrMStage k (t - 1) / (t - 1) := by
  cases k <;> rfl

/-- Zero-stage evaluation of `Nat.jrMStage`. -/
@[simp, grind =]
theorem jrMStage_zero (s : ℝ) : jrMStage 0 s = 1 := by
  rw [jrMStage]

/-- Successor-stage recurrence of `Nat.jrMStage`. -/
theorem jrMStage_succ (k : ℕ) (s : ℝ) :
    jrMStage (k + 1) s =
      if s ≤ (k + 2 : ℝ) then jrMStage k s
      else jrMStage k (k + 2) -
        ∫ t in (k + 2 : ℝ)..s, jrMStage k (t - 1) / (t - 1) := by
  rw [jrMStage]

private lemma jrMStage_succ_of_le (k : ℕ) {s : ℝ} (hs : s ≤ (k + 2 : ℝ)) :
    jrMStage (k + 1) s = jrMStage k s := by
  simp [jrMStage_succ, hs]

/-- Stage stabilization: for $k \le m$ and $s \le k + 2$, `jrMStage m s = jrMStage k s`. -/
theorem jrMStage_of_le {k m : ℕ} (hkm : k ≤ m) {s : ℝ} (hs : s ≤ (k + 2 : ℝ)) :
    jrMStage m s = jrMStage k s := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hs' : s ≤ (m + 2 : ℝ) := hs.trans (by exact_mod_cast Nat.add_le_add_right hkm 2)
    rw [jrMStage_succ_of_le m hs', ih]

/-- Normalized Jurkat–Richert difference function $m(s) = \frac{s}{2 e^{\gamma}}(F(s) - f(s))$. -/
noncomputable def jrM (s : ℝ) : ℝ :=
  if s ≤ 2 then 1 else jrMStage ⌊s⌋₊ s

/-- Definitional unfolding lemma for `Nat.jrM`. -/
theorem jrM_def (s : ℝ) : jrM s = if s ≤ 2 then 1 else jrMStage ⌊s⌋₊ s := by
  rw [jrM]

/-- Initial condition: $m(s) = 1$ for all $s \le 2$. -/
theorem jrM_of_le_two {s : ℝ} (hs : s ≤ 2) : jrM s = 1 := by
  simp [jrM_def, hs]

/-- At $s = 2$, $m(2) = 1$. -/
@[simp]
theorem jrM_two : jrM 2 = 1 := jrM_of_le_two le_rfl

/-- Agreement of `Nat.jrM` with `Nat.jrMStage k` on $(-\infty, k + 2]$. -/
theorem jrM_eq_jrMStage (k : ℕ) {s : ℝ} (hs : s ≤ (k + 2 : ℝ)) :
    jrM s = jrMStage k s := by
  by_cases hs2 : s ≤ 2
  · rw [jrM_of_le_two hs2, jrMStage_of_le (Nat.zero_le k) (by simpa using hs2), jrMStage_zero]
  · simp only [jrM_def, hs2, ↓reduceIte]
    rcases le_total ⌊s⌋₊ k with hle | hge
    · have hs_floor : s ≤ (⌊s⌋₊ + 2 : ℝ) := (Nat.lt_floor_add_one s).le.trans (by linarith)
      exact (jrMStage_of_le hle hs_floor).symm
    · exact jrMStage_of_le hge hs

private lemma hasDerivAt_primitive_Ioi_one {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 1))
    {a u : ℝ} (ha : 1 < a) (hu : 1 < u) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f u) u := by
  have hsub : uIcc a u ⊆ Ioi 1 := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hu) ht.1
  exact integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hf.continuousAt (Ioi_mem_nhds hu))

/-- Every stage function `Nat.jrMStage k` is continuous on $\mathbb{R}$. -/
theorem continuous_jrMStage (k : ℕ) : Continuous (jrMStage k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hf_cont : ContinuousOn (fun t : ℝ ↦ jrMStage k (t - 1) / (t - 1)) (Ioi 1) :=
      (ih.comp (continuous_id.sub continuous_const)).continuousOn.div
        (continuous_id.sub continuous_const).continuousOn
        fun _ (ht : 1 < _) ↦ sub_ne_zero.mpr ht.ne'
    have hk_gt : (1 : ℝ) < (k + 2 : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
    let g : ℝ → ℝ := fun s ↦
      jrMStage k (k + 2) -
        ∫ t in (k + 2 : ℝ)..max s (k + 2 : ℝ), jrMStage k (t - 1) / (t - 1)
    have h_prim : ContinuousOn
        (fun x : ℝ ↦ ∫ t in (k + 2 : ℝ)..x, jrMStage k (t - 1) / (t - 1)) (Ioi 1) :=
      fun _ hx ↦ (hasDerivAt_primitive_Ioi_one hf_cont hk_gt hx).continuousAt.continuousWithinAt
    have hg_cont : Continuous g :=
      continuous_const.sub (h_prim.comp_continuous (continuous_id.max continuous_const)
        fun s ↦ lt_of_lt_of_le hk_gt (le_max_right s (k + 2 : ℝ)))
    have h_eq : jrMStage (k + 1) = fun s ↦
        if s ≤ (k + 2 : ℝ) then jrMStage k s else g s := by
      ext s; rw [jrMStage_succ]
      split_ifs with h
      · rfl
      · simp [g, max_eq_left (le_of_not_ge h)]
    rw [h_eq]
    exact Continuous.if_le ih hg_cont continuous_id continuous_const fun s hs ↦ by simp [g, hs]

/-- Global continuity of `Nat.jrM` on $\mathbb{R}$. -/
theorem continuous_jrM : Continuous jrM := by
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℕ := ⌊|x|⌋₊ + 1
  have hx_lt : x < (k + 2 : ℝ) := by
    dsimp [k]; push_cast; linarith [le_abs_self x, Nat.lt_floor_add_one |x|]
  have h_eq : jrM =ᶠ[𝓝 x] jrMStage k := by
    filter_upwards [Iio_mem_nhds hx_lt] with s hs
    exact jrM_eq_jrMStage k (le_of_lt hs)
  exact (continuous_jrMStage k).continuousAt.congr h_eq.symm

private lemma continuousOn_jrM_sub_one_div :
    ContinuousOn (fun t : ℝ ↦ jrM (t - 1) / (t - 1)) (Ioi 1) :=
  (continuous_jrM.comp (continuous_id.sub continuous_const)).continuousOn.div
    (continuous_id.sub continuous_const).continuousOn fun _ (ht : 1 < _) ↦ sub_ne_zero.mpr ht.ne'

private lemma intervalIntegrable_jrM_sub_one_div {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ jrM (t - 1) / (t - 1)) volume a b := by
  have hsub : uIcc a b ⊆ Ioi 1 := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hb) ht.1
  exact (continuousOn_jrM_sub_one_div.mono hsub).intervalIntegrable

private lemma jrMStage_eq_one_sub_integral (k : ℕ) {s : ℝ} (hs1 : 2 ≤ s)
    (hs2 : s ≤ (k + 2 : ℝ)) :
    jrMStage k s = 1 - ∫ t in (2 : ℝ)..s, jrM (t - 1) / (t - 1) := by
  induction k generalizing s with
  | zero =>
    have hs_eq : s = 2 := le_antisymm (by simpa using hs2) hs1
    simp [hs_eq]
  | succ k ih =>
    by_cases hle : s ≤ (k + 2 : ℝ)
    · rw [jrMStage_succ_of_le k hle, ih hs1 hle]
    · have hge : (k + 2 : ℝ) ≤ s := le_of_not_ge hle
      have hk2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
      simp only [jrMStage_succ, hle, ↓reduceIte, ih hk2 le_rfl]
      have h_congr : (∫ t in (k + 2 : ℝ)..s, jrMStage k (t - 1) / (t - 1)) =
          ∫ t in (k + 2 : ℝ)..s, jrM (t - 1) / (t - 1) := by
        refine integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hge] at ht
        rw [jrM_eq_jrMStage k (by push_cast at hs2; linarith [ht.2])]
      rw [h_congr, sub_sub, integral_add_adjacent_intervals
        (intervalIntegrable_jrM_sub_one_div (by norm_num) (by linarith))
        (intervalIntegrable_jrM_sub_one_div (by linarith) (by linarith))]

/-- Global integral equation for `Nat.jrM`: for all $s \ge 2$,
$m(s) = 1 - \int_2^s \frac{m(t - 1)}{t - 1}\,dt$. -/
theorem jrM_eq_one_sub_integral {s : ℝ} (hs : 2 ≤ s) :
    jrM s = 1 - ∫ t in (2 : ℝ)..s, jrM (t - 1) / (t - 1) := by
  have hs_le : s ≤ (⌊s⌋₊ + 2 : ℝ) := (Nat.lt_floor_add_one s).le.trans (by linarith)
  rw [jrM_eq_jrMStage ⌊s⌋₊ hs_le, jrMStage_eq_one_sub_integral ⌊s⌋₊ hs hs_le]

/-- Closed form of `Nat.jrM` on $[2, 3]$: $m(s) = 1 - \log(s - 1)$. -/
theorem jrM_eq_one_sub_log_sub_one {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    jrM s = 1 - Real.log (s - 1) := by
  rw [jrM_eq_one_sub_integral hs2]
  have h_congr : (∫ t in (2 : ℝ)..s, jrM (t - 1) / (t - 1)) =
      ∫ t in (2 : ℝ)..s, (t - 1)⁻¹ := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs2] at ht
    rw [jrM_of_le_two (by linarith [ht.2]), one_div]
  have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) (1 : ℝ) (a := 2) (b := s)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hsub
  have h0 : (0 : ℝ) ∉ uIcc 1 (s - 1) := by
    rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]
  rw [h_congr, hsub, integral_inv h0, div_one]

/-- Delay differential equation for `Nat.jrM`: $m'(s) = -m(s - 1) / (s - 1)$ for $s > 2$. -/
theorem hasDerivAt_jrM {s : ℝ} (hs : 2 < s) :
    HasDerivAt jrM (-jrM (s - 1) / (s - 1)) s := by
  have h_eq : jrM =ᶠ[𝓝 s] fun x ↦ 1 - ∫ t in (2 : ℝ)..x, jrM (t - 1) / (t - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact jrM_eq_one_sub_integral (le_of_lt hx)
  have hd := (hasDerivAt_primitive_Ioi_one continuousOn_jrM_sub_one_div
    (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) < s)).const_sub 1
  exact (hd.congr_of_eventuallyEq h_eq).congr_deriv (by ring)

/-! ### Difference Function `linearSieveH = F - f` -/

/-- Jurkat–Richert linear-sieve difference function $H(s) := F(s) - f(s)$, defined on $(0, \infty)$
by $H(s) = 2 e^{\gamma} m(s) / s$ and extended by $0$ on $(-\infty, 0]$. -/
noncomputable def linearSieveH (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else 2 * Real.exp Real.eulerMascheroniConstant * jrM s / s

/-- Definitional unfolding lemma for `Nat.linearSieveH`. -/
theorem linearSieveH_def (s : ℝ) :
    linearSieveH s =
      if s ≤ 0 then 0 else 2 * Real.exp Real.eulerMascheroniConstant * jrM s / s := by
  rw [linearSieveH]

/-- Evaluation of `Nat.linearSieveH` on $(-\infty, 0]$. -/
theorem linearSieveH_of_le_zero {s : ℝ} (hs : s ≤ 0) : linearSieveH s = 0 := by
  simp [linearSieveH_def, hs]

/-- Evaluation of `Nat.linearSieveH` on $(0, 2]$: $H(s) = 2 e^{\gamma} / s$. -/
theorem linearSieveH_of_pos_le_two {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) :
    linearSieveH s = 2 * Real.exp Real.eulerMascheroniConstant / s := by
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0)),
    jrM_of_le_two hs2, mul_one]

/-- Evaluation of `Nat.linearSieveH` on $[2, 3]$: $H(s) = 2 e^{\gamma} (1 - \log(s - 1)) / s$. -/
theorem linearSieveH_of_mem_Icc_two_three {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    linearSieveH s = 2 * Real.exp Real.eulerMascheroniConstant * (1 - Real.log (s - 1)) / s := by
  have hs0 : ¬ s ≤ 0 := not_le.mpr (by linarith)
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hs0),
    jrM_eq_one_sub_log_sub_one hs2 hs3]

/-- Continuity of `Nat.linearSieveH` on $(0, \infty)$. -/
theorem continuousOn_linearSieveH : ContinuousOn linearSieveH (Ioi 0) := by
  have hc : ContinuousOn
      (fun s : ℝ ↦ 2 * Real.exp Real.eulerMascheroniConstant * jrM s / s) (Ioi 0) :=
    (continuous_const.mul continuous_jrM).continuousOn.div continuousOn_id
      fun _ (hs : 0 < _) ↦ hs.ne'
  refine hc.congr fun s (hs : 0 < s) ↦ ?_
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs))]

/-- Multiplicative delay derivative $(s H(s))' = -H(s - 1)$ for $s > 2$. -/
theorem hasDerivAt_mul_linearSieveH {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x ↦ x * linearSieveH x) (-linearSieveH (s - 1)) s := by
  have h_eq : (fun x ↦ x * linearSieveH x) =ᶠ[𝓝 s]
      fun x ↦ 2 * Real.exp Real.eulerMascheroniConstant * jrM x := by
    filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < s)] with x hx
    rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)),
      mul_div_cancel₀ _ hx.ne']
  have hs1 : 0 < s - 1 := by linarith
  have hd := (hasDerivAt_jrM hs).const_mul (2 * Real.exp Real.eulerMascheroniConstant)
  refine (hd.congr_of_eventuallyEq h_eq).congr_deriv ?_
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs1))]
  ring

/-- Delay derivative $H'(s) = -(H(s) + H(s - 1)) / s$ for $s > 2$. -/
theorem hasDerivAt_linearSieveH {s : ℝ} (hs : 2 < s) :
    HasDerivAt linearSieveH (-(linearSieveH s + linearSieveH (s - 1)) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h_eq : linearSieveH =ᶠ[𝓝 s] fun x ↦ (x * linearSieveH x) / x := by
    filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < s)] with x (hx : 0 < x)
    rw [mul_div_cancel_left₀ _ hx.ne']
  have hd := (hasDerivAt_mul_linearSieveH hs).div (hasDerivAt_id' s) hs0
  refine (hd.congr_of_eventuallyEq h_eq).congr_deriv ?_
  field_simp [hs0]; ring

/-- Integral identity for `s * H(s)`: for $s \ge 2$,
$s H(s) = 2 e^{\gamma} - \int_2^s H(t - 1)\,dt$. -/
theorem mul_linearSieveH_eq_sub_integral {s : ℝ} (hs : 2 ≤ s) :
    s * linearSieveH s = 2 * Real.exp Real.eulerMascheroniConstant -
      ∫ t in (2 : ℝ)..s, linearSieveH (t - 1) := by
  have hs0 : 0 < s := by linarith
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0)),
    mul_div_cancel₀ _ hs0.ne', jrM_eq_one_sub_integral hs, mul_sub, mul_one]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hs] at ht
  have ht1 : 0 < t - 1 := by linarith [ht.1]
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht1))]
  ring

/-- Exact adjoint identity for `Nat.jrM`: for all $s \ge 2$,
$(s - 1) m(s) = \int_{s - 1}^s m(t)\,dt$. -/
theorem mul_sub_one_jrM_eq_integral {s : ℝ} (hs : 2 ≤ s) :
    (s - 1) * jrM s = ∫ t in (s - 1)..s, jrM t := by
  let P : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, jrM t
  have hP_deriv : ∀ x : ℝ, HasDerivAt P (jrM x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (continuous_jrM.intervalIntegrable 0 x)
      (continuous_jrM.continuousOn.stronglyMeasurableAtFilter isOpen_univ x (mem_univ x))
      continuous_jrM.continuousAt
  let Φ : ℝ → ℝ := fun x ↦ (x - 1) * jrM x - (P x - P (x - 1))
  have hΦ_cont : Continuous Φ :=
    ((continuous_id.sub continuous_const).mul continuous_jrM).sub
      ((continuous_iff_continuousAt.mpr fun x ↦ (hP_deriv x).continuousAt).sub
        ((continuous_iff_continuousAt.mpr fun x ↦ (hP_deriv x).continuousAt).comp
          (continuous_id.sub continuous_const)))
  have hΦ_deriv : ∀ x ∈ Ioi (2 : ℝ), HasDerivAt Φ 0 x := by
    intro x (hx : 2 < x)
    have h1 : HasDerivAt (fun y ↦ (y - 1) * jrM y) (jrM x - jrM (x - 1)) x := by
      have hd := ((hasDerivAt_id' x).sub_const 1).mul (hasDerivAt_jrM hx)
      have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (by linarith)
      refine hd.congr_deriv ?_
      field_simp [hx1]
      ring
    have hP_shift : HasDerivAt (fun y ↦ P (y - 1)) (jrM (x - 1)) x := by
      have hcomp := (hP_deriv (x - 1)).comp x ((hasDerivAt_id' x).sub_const 1)
      exact hcomp.congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun y ↦ P y - P (y - 1)) (jrM x - jrM (x - 1)) x :=
      (hP_deriv x).sub hP_shift
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hΦ_eq_int : ∀ x : ℝ, Φ x = (x - 1) * jrM x - ∫ t in (x - 1)..x, jrM t := fun x ↦ by
    dsimp only [Φ, P]
    rw [intervalIntegral.integral_interval_sub_left (continuous_jrM.intervalIntegrable 0 x)
      (continuous_jrM.intervalIntegrable 0 (x - 1))]
  have hΦ2 : Φ 2 = 0 := by
    rw [hΦ_eq_int, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, jrM_two]
    have h12 : (∫ t in (1 : ℝ)..2, jrM t) = ∫ _ in (1 : ℝ)..2, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      exact jrM_of_le_two ht.2
    rw [h12, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num
  have hΦ_zero : Φ s = 0 := by
    rcases eq_or_lt_of_le hs with rfl | hs_gt
    · exact hΦ2
    · have hconst : ∀ x ∈ Ioi (2 : ℝ), Φ x = Φ s := fun x hx ↦
        isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (2 : ℝ)).isPreconnected
          (fun y hy ↦ (hΦ_deriv y hy).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ (hΦ_deriv y hy).deriv) hx hs_gt
      have htend : Tendsto Φ (𝓝[>] 2) (𝓝 (Φ 2)) :=
        (hΦ_cont.continuousAt (x := 2)).tendsto.mono_left nhdsWithin_le_nhds
      have hconst_lim : Tendsto Φ (𝓝[>] 2) (𝓝 (Φ s)) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hconst x hx).symm)
      rw [← hΦ2]
      exact tendsto_nhds_unique hconst_lim htend
  linarith [hΦ_eq_int s]

/-- Exact adjoint identity for $H$: for all $s \ge 2$,
$s(s - 1) H(s) = \int_{s - 1}^s t H(t)\,dt$. -/
theorem mul_mul_sub_one_linearSieveH_eq_integral {s : ℝ} (hs : 2 ≤ s) :
    s * (s - 1) * linearSieveH s = ∫ t in (s - 1)..s, t * linearSieveH t := by
  have hs0 : 0 < s := by linarith
  have hmul : s * (s - 1) * linearSieveH s =
      2 * Real.exp Real.eulerMascheroniConstant * ((s - 1) * jrM s) := by
    rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0))]
    field_simp [hs0.ne']
  rw [hmul, mul_sub_one_jrM_eq_integral hs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith : s - 1 ≤ s)] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht0)),
    mul_div_cancel₀ _ ht0.ne']

/-- Strict positivity of `Nat.jrM` on all of $\mathbb{R}$. -/
theorem jrM_pos (s : ℝ) : 0 < jrM s := by
  by_contra! hle
  have hs2 : 2 < s := by
    by_contra! h2
    linarith [jrM_of_le_two h2]
  let Z : Set ℝ := Icc 2 s ∩ jrM ⁻¹' {0}
  have hZ_comp : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage continuous_jrM)
  have hZ_ne : Z.Nonempty := by
    have hmem : (0 : ℝ) ∈ Icc (jrM s) (jrM 2) := by
      rw [jrM_two]
      exact ⟨hle, zero_le_one⟩
    rcases intermediate_value_Icc' hs2.le continuous_jrM.continuousOn hmem with ⟨z, hz, hz0⟩
    exact ⟨z, hz, hz0⟩
  rcases hZ_comp.exists_isLeast hZ_ne with ⟨s₀, ⟨hs₀_Icc, hs₀_zero⟩, hs₀_min⟩
  have hs₀_eq : jrM s₀ = 0 := mem_singleton_iff.mp hs₀_zero
  have hs₀_gt2 : 2 < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun h ↦ by
    have : jrM s₀ = 1 := h ▸ jrM_two
    linarith [hs₀_eq]
  have h_nonneg : ∀ t ≤ s₀, 0 ≤ jrM t := by
    intro t ht
    by_contra! hneg
    have ht2 : 2 < t := by
      by_contra! ht2
      linarith [jrM_of_le_two ht2]
    have hmem : (0 : ℝ) ∈ Icc (jrM t) (jrM 2) := by
      rw [jrM_two]
      exact ⟨hneg.le, zero_le_one⟩
    rcases intermediate_value_Icc' ht2.le continuous_jrM.continuousOn hmem with ⟨z, hz, hz0⟩
    have hlt : z < s₀ := lt_of_le_of_ne (hz.2.trans ht) fun heq ↦ by
      have : z = t := le_antisymm hz.2 (heq ▸ ht)
      linarith [this ▸ hz0]
    exact hlt.not_ge (hs₀_min ⟨⟨hz.1, hz.2.trans (ht.trans hs₀_Icc.2)⟩, hz0⟩)
  have hc_pos : 0 < jrM (s₀ - 1) := by
    by_cases hc2 : s₀ - 1 ≤ 2
    · rw [jrM_of_le_two hc2]; exact zero_lt_one
    · push Not at hc2
      have hne : jrM (s₀ - 1) ≠ 0 := fun hz0 ↦
        (by linarith : ¬ s₀ ≤ s₀ - 1)
          (hs₀_min ⟨⟨hc2.le, (by linarith : s₀ - 1 ≤ s₀).trans hs₀_Icc.2⟩, hz0⟩)
      exact lt_of_le_of_ne (h_nonneg (s₀ - 1) (by linarith)) hne.symm
  have hint_pos : 0 < ∫ t in (s₀ - 1)..s₀, jrM t :=
    intervalIntegral.integral_pos (by linarith) continuous_jrM.continuousOn
      (fun t ht ↦ h_nonneg t ht.2) ⟨s₀ - 1, ⟨le_rfl, by linarith⟩, hc_pos⟩
  have hrec := mul_sub_one_jrM_eq_integral hs₀_Icc.1
  rw [hs₀_eq, mul_zero] at hrec
  linarith

/-- Nonnegativity of `Nat.jrM` on all of $\mathbb{R}$. -/
theorem jrM_nonneg (s : ℝ) : 0 ≤ jrM s :=
  (jrM_pos s).le

/-- Strict positivity of `Nat.linearSieveH` on $(0, \infty)$. -/
theorem linearSieveH_pos {s : ℝ} (hs : 0 < s) : 0 < linearSieveH s := by
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs))]
  have hc : (0 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant := by positivity
  exact _root_.div_pos (mul_pos hc (jrM_pos s)) hs

/-- Nonnegativity of `Nat.linearSieveH` on all of $\mathbb{R}$. -/
theorem linearSieveH_nonneg (s : ℝ) : 0 ≤ linearSieveH s := by
  by_cases hs : s ≤ 0
  · rw [linearSieveH_of_le_zero hs]
  · exact (linearSieveH_pos (lt_of_not_ge hs)).le

/-- Strict antitonicity of `Nat.jrM` on $[2, \infty)$. -/
theorem strictAntiOn_jrM : StrictAntiOn jrM (Ici 2) := by
  intro a ha b hb hab
  have ha1 : 1 < a := by linarith [show (2 : ℝ) ≤ a from ha]
  have hb1 : 1 < b := by linarith [show (2 : ℝ) ≤ b from hb]
  rw [jrM_eq_one_sub_integral ha, jrM_eq_one_sub_integral hb]
  have hint1 := intervalIntegrable_jrM_sub_one_div one_lt_two ha1
  have hint2 := intervalIntegrable_jrM_sub_one_div ha1 hb1
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hcont : ContinuousOn (fun t : ℝ ↦ jrM (t - 1) / (t - 1)) (Icc a b) :=
    continuousOn_jrM_sub_one_div.mono fun _ ht ↦ lt_of_lt_of_le ha1 ht.1
  have hpos : 0 < ∫ t in a..b, jrM (t - 1) / (t - 1) :=
    intervalIntegral.integral_pos hab hcont
      (fun t ht ↦ div_nonneg (jrM_nonneg _) (sub_nonneg.mpr (by linarith [ha1, ht.1])))
      ⟨a, ⟨le_rfl, hab.le⟩,
        _root_.div_pos (jrM_pos (a - 1)) (sub_pos.mpr ha1)⟩
  linarith

/-- Global antitonicity of `Nat.jrM` on $\mathbb{R}$. -/
theorem antitone_jrM : Antitone jrM := by
  intro a b hab
  by_cases ha2 : a ≤ 2
  · rw [jrM_of_le_two ha2]
    by_cases hb2 : b ≤ 2
    · rw [jrM_of_le_two hb2]
    · push Not at hb2
      rw [← jrM_two]
      exact (strictAntiOn_jrM (le_rfl : (2 : ℝ) ∈ Ici 2) hb2.le hb2).le
  · push Not at ha2
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_jrM ha2.le (ha2.trans hlt).le hlt).le

/-- Upper bound $m(s) \le 1$ on all of $\mathbb{R}$. -/
theorem jrM_le_one (s : ℝ) : jrM s ≤ 1 := by
  by_cases hs : s ≤ 2
  · rw [jrM_of_le_two hs]
  · rw [← jrM_two]
    exact antitone_jrM (le_of_not_ge hs)

/-- Strict antitonicity of `Nat.linearSieveH` on $(0, \infty)$. -/
theorem strictAntiOn_linearSieveH : StrictAntiOn linearSieveH (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  simp only [linearSieveH_def, not_le.mpr ha0, not_le.mpr hb0, ↓reduceIte]
  have hnum : 2 * Real.exp Real.eulerMascheroniConstant * jrM b ≤
      2 * Real.exp Real.eulerMascheroniConstant * jrM a :=
    mul_le_mul_of_nonneg_left (antitone_jrM hab.le) (by positivity)
  have hden : 2 * Real.exp Real.eulerMascheroniConstant * jrM b / b <
      2 * Real.exp Real.eulerMascheroniConstant * jrM b / a :=
    div_lt_div_of_pos_left (mul_pos (by positivity) (jrM_pos b)) ha0 hab
  exact hden.trans_le (div_le_div_of_nonneg_right hnum ha0.le)

/-- Factorial decay of `Nat.jrM`: for every $k \in \mathbb{N}$ and $s \ge k + 1$,
$m(s) \le (k!)^{-1}$. -/
theorem jrM_le_inv_factorial_of_natCast_add_one_le (k : ℕ) {s : ℝ} (hs : (k : ℝ) + 1 ≤ s) :
    jrM s ≤ (k.factorial : ℝ)⁻¹ := by
  induction k generalizing s with
  | zero => simpa using jrM_le_one s
  | succ k ih =>
    push_cast at hs
    have hs2 : 2 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hint_le : ∫ t in (s - 1)..s, jrM t ≤ (k.factorial : ℝ)⁻¹ := by
      calc ∫ t in (s - 1)..s, jrM t
          ≤ ∫ _t in (s - 1)..s, (k.factorial : ℝ)⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith)
              (continuous_jrM.intervalIntegrable _ _) intervalIntegrable_const
              fun t ht ↦ ih (by linarith [ht.1])
        _ = (k.factorial : ℝ)⁻¹ := by simp
    have hmul : ((k : ℝ) + 1) * jrM s ≤ (k.factorial : ℝ)⁻¹ := by
      calc ((k : ℝ) + 1) * jrM s ≤ (s - 1) * jrM s :=
            mul_le_mul_of_nonneg_right (by linarith) (jrM_nonneg s)
        _ = ∫ t in (s - 1)..s, jrM t := mul_sub_one_jrM_eq_integral hs2
        _ ≤ (k.factorial : ℝ)⁻¹ := hint_le
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
    exact (le_inv_mul_iff₀ hk_pos).mpr hmul

/-- Factorial decay bound on `Nat.jrM` in terms of $\lfloor s \rfloor_+ - 1$: for $s \ge 1$,
$m(s) \le ((\lfloor s \rfloor_+ - 1)!)^{-1}$. -/
theorem jrM_le_inv_factorial_floor_sub_one {s : ℝ} (hs : 1 ≤ s) :
    jrM s ≤ ((⌊s⌋₊ - 1).factorial : ℝ)⁻¹ := by
  have h1 : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by exact_mod_cast hs)
  refine jrM_le_inv_factorial_of_natCast_add_one_le (⌊s⌋₊ - 1) ?_
  have hcast : ((⌊s⌋₊ - 1 : ℕ) : ℝ) + 1 = (⌊s⌋₊ : ℝ) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hcast]
  exact Nat.floor_le (zero_le_one.trans hs)

/-- Factorial decay of `Nat.linearSieveH`: for $s \ge 1$,
$H(s) \le \frac{2 e^{\gamma}}{s (\lfloor s \rfloor_+ - 1)!}$. -/
theorem linearSieveH_le_div_factorial_mul {s : ℝ} (hs : 1 ≤ s) :
    linearSieveH s ≤
      2 * Real.exp Real.eulerMascheroniConstant / (((⌊s⌋₊ - 1).factorial : ℝ) * s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0)),
    div_mul_eq_div_div, div_le_div_iff_of_pos_right hs0]
  have hm := jrM_le_inv_factorial_floor_sub_one hs
  calc 2 * Real.exp Real.eulerMascheroniConstant * jrM s
      ≤ 2 * Real.exp Real.eulerMascheroniConstant * ((⌊s⌋₊ - 1).factorial : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 2 * Real.exp Real.eulerMascheroniConstant / ((⌊s⌋₊ - 1).factorial : ℝ) := by
        rw [div_eq_mul_inv]

/-- Factorial decay of `Nat.linearSieveH`: for $s \ge 1$,
$H(s) \le \frac{2 e^{\gamma}}{(\lfloor s \rfloor_+ - 1)!}$. -/
theorem linearSieveH_le_div_factorial {s : ℝ} (hs : 1 ≤ s) :
    linearSieveH s ≤
      2 * Real.exp Real.eulerMascheroniConstant / ((⌊s⌋₊ - 1).factorial : ℝ) := by
  refine (linearSieveH_le_div_factorial_mul hs).trans ?_
  gcongr
  exact le_mul_of_one_le_right (by positivity) hs

/-- Convergence `Nat.jrM s → 0` as $s \to \infty$. -/
theorem tendsto_jrM_atTop : Tendsto jrM atTop (𝓝 0) := by
  have htend : Tendsto (fun s : ℝ ↦ (s - 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))
  refine squeeze_zero' (Eventually.of_forall jrM_nonneg) ?_ htend
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
  have hfloor1 : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hle_fac : ((⌊s⌋₊ - 1 : ℕ) : ℝ) ≤ ((⌊s⌋₊ - 1).factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial (⌊s⌋₊ - 1)
  have hs2_le : s - 2 ≤ ((⌊s⌋₊ - 1).factorial : ℝ) := by
    have hlt : s - 1 < (⌊s⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one s]
    have hsub : ((⌊s⌋₊ - 1 : ℕ) : ℝ) = (⌊s⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hfloor1, Nat.cast_one]
    linarith
  exact (jrM_le_inv_factorial_floor_sub_one (by linarith)).trans
    (inv_anti₀ (by linarith : 0 < s - 2) hs2_le)

/-- Convergence `Nat.linearSieveH s → 0` as $s \to \infty$. -/
theorem tendsto_linearSieveH_atTop : Tendsto linearSieveH atTop (𝓝 0) := by
  have htend :
      Tendsto (fun s : ℝ ↦ 2 * Real.exp Real.eulerMascheroniConstant * s⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ ↦ 2 * Real.exp Real.eulerMascheroniConstant * s⁻¹)
        atTop (𝓝 (2 * Real.exp Real.eulerMascheroniConstant * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rwa [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall linearSieveH_nonneg) ?_ htend
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s (hs : 0 < s)
  rw [linearSieveH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs)),
    div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (inv_nonneg.mpr hs.le) (jrM_le_one s)) (by positivity)

/-! ### Jurkat–Richert Upper and Lower Sieve Functions `F` and `f` -/

/-- Jurkat–Richert linear sieve upper function $F(s)$, equal to
$e^{\gamma} \omega(s) + H(s) / 2$ for $s > 0$ and $0$ for $s \le 0$. -/
noncomputable def linearSieveF (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else
    Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s + linearSieveH s / 2

/-- Jurkat–Richert linear sieve lower function $f(s)$, equal to
$e^{\gamma} \omega(s) - H(s) / 2$ for $s > 0$ and $0$ for $s \le 0$. -/
noncomputable def linearSievef (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else
    Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s - linearSieveH s / 2

/-- Definitional unfolding lemma for `Nat.linearSieveF`. -/
theorem linearSieveF_def (s : ℝ) :
    linearSieveF s =
      if s ≤ 0 then 0 else
        Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s +
          linearSieveH s / 2 := by
  rw [linearSieveF]

/-- Definitional unfolding lemma for `Nat.linearSievef`. -/
theorem linearSievef_def (s : ℝ) :
    linearSievef s =
      if s ≤ 0 then 0 else
        Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s -
          linearSieveH s / 2 := by
  rw [linearSievef]

/-- Evaluation of `Nat.linearSieveF` on $(-\infty, 0]$. -/
theorem linearSieveF_of_nonpos {s : ℝ} (hs : s ≤ 0) : linearSieveF s = 0 := by
  simp [linearSieveF_def, hs]

/-- Evaluation of `Nat.linearSievef` on $(-\infty, 0]$. -/
theorem linearSievef_of_nonpos {s : ℝ} (hs : s ≤ 0) : linearSievef s = 0 := by
  simp [linearSievef_def, hs]

/-- Difference identity $F(s) - f(s) = H(s)$ for all $s \in \mathbb{R}$. -/
@[simp]
theorem linearSieveF_sub_linearSievef (s : ℝ) :
    linearSieveF s - linearSievef s = linearSieveH s := by
  by_cases hs : s ≤ 0
  · rw [linearSieveF_of_nonpos hs, linearSievef_of_nonpos hs, linearSieveH_of_le_zero hs, sub_zero]
  · rw [linearSieveF_def, linearSievef_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
    ring

/-- Sum identity $F(s) + f(s) = 2 e^{\gamma} \omega(s)$ for $s > 0$. -/
theorem linearSieveF_add_linearSievef {s : ℝ} (hs : 0 < s) :
    linearSieveF s + linearSievef s =
      2 * Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s := by
  rw [linearSieveF_def, linearSievef_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs))]
  ring

/-- Closed form $F(s) = 2 e^{\gamma} / s$ on $(0, 3]$. -/
theorem linearSieveF_of_pos_le_three {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) :
    linearSieveF s = 2 * Real.exp Real.eulerMascheroniConstant / s := by
  rw [linearSieveF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0)),
    SmoothNumbers.buchstabOmega_def]
  by_cases hs2 : s ≤ 2
  · rw [SmoothNumbers.buchstabSigma_of_le_one (by linarith), linearSieveH_of_pos_le_two hs0 hs2]
    ring
  · push Not at hs2
    rw [SmoothNumbers.buchstabSigma_eq_one_add_log (by linarith) (by linarith),
      linearSieveH_of_mem_Icc_two_three hs2.le hs3]
    ring

/-- Vanishing $f(s) = 0$ for all $s \le 2$. -/
theorem linearSievef_of_le_two {s : ℝ} (hs : s ≤ 2) : linearSievef s = 0 := by
  by_cases hs0 : s ≤ 0
  · exact linearSievef_of_nonpos hs0
  · push Not at hs0
    rw [linearSievef_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0)),
      SmoothNumbers.buchstabOmega_def, SmoothNumbers.buchstabSigma_of_le_one (by linarith),
      linearSieveH_of_pos_le_two hs0 hs]
    ring

/-- At $s = 2$, $f(2) = 0$. -/
@[simp]
theorem linearSievef_two : linearSievef 2 = 0 :=
  linearSievef_of_le_two le_rfl

/-- Continuity of `Nat.linearSieveF` on $(0, \infty)$. -/
theorem continuousOn_linearSieveF : ContinuousOn linearSieveF (Ioi 0) := by
  have hc : ContinuousOn
      (fun s : ℝ ↦ Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s +
        linearSieveH s / 2) (Ioi 0) :=
    (continuousOn_const.mul SmoothNumbers.continuousOn_buchstabOmega).add
      (continuousOn_linearSieveH.div_const 2)
  refine hc.congr fun s (hs : 0 < s) ↦ ?_
  rw [linearSieveF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs))]

/-- Continuity of `Nat.linearSievef` on $(0, \infty)$. -/
theorem continuousOn_linearSievef_Ioi : ContinuousOn linearSievef (Ioi 0) := by
  have hc : ContinuousOn
      (fun s : ℝ ↦ Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s -
        linearSieveH s / 2) (Ioi 0) :=
    (continuousOn_const.mul SmoothNumbers.continuousOn_buchstabOmega).sub
      (continuousOn_linearSieveH.div_const 2)
  refine hc.congr fun s (hs : 0 < s) ↦ ?_
  rw [linearSievef_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs))]

/-- Global continuity of `Nat.linearSievef` on $\mathbb{R}$. -/
theorem continuous_linearSievef : Continuous linearSievef := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s < 2
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (by filter_upwards [Iio_mem_nhds hs] with x hx; exact (linearSievef_of_le_two hx.le).symm)
  · push Not at hs
    exact continuousOn_linearSievef_Ioi.continuousAt (Ioi_mem_nhds (by linarith))

private lemma intervalIntegrable_exp_mul_buchstabOmega_sub_one {s : ℝ} (hs : 2 ≤ s) :
    IntervalIntegrable
      (fun t ↦ Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega (t - 1))
      volume 2 s := by
  refine (ContinuousOn.const_mul (SmoothNumbers.continuousOn_buchstabOmega.comp
    (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_) _).intervalIntegrable
  rw [uIcc_of_le hs] at ht
  change 0 < t - 1
  linarith [ht.1]

private lemma intervalIntegrable_linearSieveH_sub_one_div_two {s : ℝ} (hs : 2 ≤ s) :
    IntervalIntegrable (fun t ↦ linearSieveH (t - 1) / 2) volume 2 s := by
  refine (ContinuousOn.div_const (continuousOn_linearSieveH.comp
    (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_) 2).intervalIntegrable
  rw [uIcc_of_le hs] at ht
  change 0 < t - 1
  linarith [ht.1]

/-- Integral recurrence for `s * F(s)`: for $s \ge 2$,
$s F(s) = 2 e^{\gamma} + \int_2^s f(t - 1)\,dt$. -/
theorem mul_linearSieveF_eq_add_integral {s : ℝ} (hs : 2 ≤ s) :
    s * linearSieveF s =
      2 * Real.exp Real.eulerMascheroniConstant + ∫ t in (2 : ℝ)..s, linearSievef (t - 1) := by
  have hs0 : 0 < s := by linarith
  have hω := SmoothNumbers.mul_buchstabOmega_eq_one_add_integral hs
  have hω_sub := intervalIntegral.integral_comp_sub_right SmoothNumbers.buchstabOmega (1 : ℝ)
    (a := 2) (b := s)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hω_sub
  rw [← hω_sub] at hω
  have hcongr : (∫ t in (2 : ℝ)..s,
      (Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega (t - 1) -
        linearSieveH (t - 1) / 2)) = ∫ t in (2 : ℝ)..s, linearSievef (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs] at ht
    rw [linearSievef_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [ht.1])))]
  rw [linearSieveF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0)),
    mul_add, ← mul_assoc, mul_comm s (Real.exp Real.eulerMascheroniConstant), mul_assoc, hω,
    mul_div_assoc', mul_linearSieveH_eq_sub_integral hs, ← hcongr,
    intervalIntegral.integral_sub (intervalIntegrable_exp_mul_buchstabOmega_sub_one hs)
      (intervalIntegrable_linearSieveH_sub_one_div_two hs),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  ring

/-- Integral recurrence for `s * f(s)`: for $s \ge 2$,
$s f(s) = \int_2^s F(t - 1)\,dt$. -/
theorem mul_linearSievef_eq_integral {s : ℝ} (hs : 2 ≤ s) :
    s * linearSievef s = ∫ t in (2 : ℝ)..s, linearSieveF (t - 1) := by
  have hs0 : 0 < s := by linarith
  have hω := SmoothNumbers.mul_buchstabOmega_eq_one_add_integral hs
  have hω_sub := intervalIntegral.integral_comp_sub_right SmoothNumbers.buchstabOmega (1 : ℝ)
    (a := 2) (b := s)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hω_sub
  rw [← hω_sub] at hω
  have hcongr : (∫ t in (2 : ℝ)..s,
      (Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega (t - 1) +
        linearSieveH (t - 1) / 2)) = ∫ t in (2 : ℝ)..s, linearSieveF (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs] at ht
    rw [linearSieveF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [ht.1])))]
  rw [linearSievef_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0)),
    mul_sub, ← mul_assoc, mul_comm s (Real.exp Real.eulerMascheroniConstant), mul_assoc, hω,
    mul_div_assoc', mul_linearSieveH_eq_sub_integral hs, ← hcongr,
    intervalIntegral.integral_add (intervalIntegrable_exp_mul_buchstabOmega_sub_one hs)
      (intervalIntegrable_linearSieveH_sub_one_div_two hs),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  ring

/-- Closed form $f(s) = 2 e^{\gamma} \log(s - 1) / s$ on $[2, 4]$. -/
theorem linearSievef_of_mem_Icc_two_four {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    linearSievef s = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s := by
  have hs0 : 0 < s := by linarith
  have hcongr : (∫ t in (2 : ℝ)..s, linearSieveF (t - 1)) =
      ∫ t in (2 : ℝ)..s, (2 * Real.exp Real.eulerMascheroniConstant) * (t - 1)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs2] at ht
    rw [linearSieveF_of_pos_le_three (by linarith [ht.1]) (by linarith [ht.2, hs4]),
      div_eq_mul_inv]
  have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) (1 : ℝ) (a := 2) (b := s)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hsub
  have h0 : (0 : ℝ) ∉ uIcc 1 (s - 1) := by
    rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]
  have hmul : s * linearSievef s =
      2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) := by
    rw [mul_linearSievef_eq_integral hs2, hcongr, intervalIntegral.integral_const_mul,
      hsub, integral_inv h0, div_one]
  exact eq_div_of_mul_eq hs0.ne' (by linarith)

/-- Multiplicative delay differential equation $(s F(s))' = f(s - 1)$ for $s > 2$. -/
theorem hasDerivAt_mul_linearSieveF {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x ↦ x * linearSieveF x) (linearSievef (s - 1)) s := by
  have h_eq : (fun x ↦ x * linearSieveF x) =ᶠ[𝓝 s]
      fun x ↦ 2 * Real.exp Real.eulerMascheroniConstant +
        ∫ t in (2 : ℝ)..x, linearSievef (t - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact mul_linearSieveF_eq_add_integral (le_of_lt hx)
  have hf_cont : Continuous (fun t : ℝ ↦ linearSievef (t - 1)) :=
    continuous_linearSievef.comp (continuous_id.sub continuous_const)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 2 s)
    (hf_cont.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (mem_univ s))
    hf_cont.continuousAt).const_add (2 * Real.exp Real.eulerMascheroniConstant)
  exact hd.congr_of_eventuallyEq h_eq

/-- Multiplicative delay differential equation $(s f(s))' = F(s - 1)$ for $s > 2$. -/
theorem hasDerivAt_mul_linearSievef {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x ↦ x * linearSievef x) (linearSieveF (s - 1)) s := by
  have h_eq : (fun x ↦ x * linearSievef x) =ᶠ[𝓝 s]
      fun x ↦ ∫ t in (2 : ℝ)..x, linearSieveF (t - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact mul_linearSievef_eq_integral (le_of_lt hx)
  have hF_cont1 : ContinuousOn (fun t : ℝ ↦ linearSieveF (t - 1)) (Ioi 1) :=
    continuousOn_linearSieveF.comp (continuous_id.sub continuous_const).continuousOn
      fun t (ht : 1 < t) ↦ by change 0 < t - 1; linarith
  have hd := hasDerivAt_primitive_Ioi_one hF_cont1 one_lt_two (by linarith : (1 : ℝ) < s)
  exact hd.congr_of_eventuallyEq h_eq

/-- Delay differential equation $F'(s) = (f(s - 1) - F(s)) / s$ for $s > 2$. -/
theorem hasDerivAt_linearSieveF {s : ℝ} (hs : 2 < s) :
    HasDerivAt linearSieveF ((linearSievef (s - 1) - linearSieveF s) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h_eq : linearSieveF =ᶠ[𝓝 s] fun x ↦ (x * linearSieveF x) / x := by
    filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < s)] with x (hx : 0 < x)
    rw [mul_div_cancel_left₀ _ hx.ne']
  have hd := (hasDerivAt_mul_linearSieveF hs).div (hasDerivAt_id' s) hs0
  refine (hd.congr_of_eventuallyEq h_eq).congr_deriv ?_
  field_simp [hs0]

/-- Delay differential equation $f'(s) = (F(s - 1) - f(s)) / s$ for $s > 2$. -/
theorem hasDerivAt_linearSievef {s : ℝ} (hs : 2 < s) :
    HasDerivAt linearSievef ((linearSieveF (s - 1) - linearSievef s) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h_eq : linearSievef =ᶠ[𝓝 s] fun x ↦ (x * linearSievef x) / x := by
    filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < s)] with x (hx : 0 < x)
    rw [mul_div_cancel_left₀ _ hx.ne']
  have hd := (hasDerivAt_mul_linearSievef hs).div (hasDerivAt_id' s) hs0
  refine (hd.congr_of_eventuallyEq h_eq).congr_deriv ?_
  field_simp [hs0]

/-- Buchstab integral difference identity for `Nat.linearSieveF`: for $2 \le u \le s$,
$s F(s) - u F(u) = \int_u^s f(t - 1)\,dt$. -/
theorem mul_linearSieveF_sub_mul_linearSieveF {u s : ℝ} (hu : 2 ≤ u) (hus : u ≤ s) :
    s * linearSieveF s - u * linearSieveF u = ∫ t in u..s, linearSievef (t - 1) := by
  rw [mul_linearSieveF_eq_add_integral (hu.trans hus), mul_linearSieveF_eq_add_integral hu]
  have hf_cont : Continuous (fun t : ℝ ↦ linearSievef (t - 1)) :=
    continuous_linearSievef.comp (continuous_id.sub continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable 2 u) (hf_cont.intervalIntegrable u s)]
  ring

/-- Buchstab integral difference identity for `Nat.linearSievef`: for $2 \le u \le s$,
$s f(s) - u f(u) = \int_u^s F(t - 1)\,dt$. -/
theorem mul_linearSievef_sub_mul_linearSievef {u s : ℝ} (hu : 2 ≤ u) (hus : u ≤ s) :
    s * linearSievef s - u * linearSievef u = ∫ t in u..s, linearSieveF (t - 1) := by
  rw [mul_linearSievef_eq_integral (hu.trans hus), mul_linearSievef_eq_integral hu]
  have hF_cont : ContinuousOn (fun t : ℝ ↦ linearSieveF (t - 1)) (Ioi 1) :=
    continuousOn_linearSieveF.comp (continuous_id.sub continuous_const).continuousOn
      fun t (ht : 1 < t) ↦ by change 0 < t - 1; linarith
  have hsub1 : uIcc 2 u ⊆ Ioi 1 := fun t ht ↦ by
    rw [uIcc_of_le hu] at ht; change 1 < t; linarith [ht.1]
  have hsub2 : uIcc u s ⊆ Ioi 1 := fun t ht ↦ by
    rw [uIcc_of_le hus] at ht; change 1 < t; linarith [ht.1, hu]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.mono hsub1).intervalIntegrable (hF_cont.mono hsub2).intervalIntegrable]
  ring

/-- Convergence $F(s) \to 1$ as $s \to \infty$. -/
theorem tendsto_linearSieveF_atTop : Tendsto linearSieveF atTop (𝓝 1) := by
  have htend : Tendsto
      (fun s : ℝ ↦ Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s +
        linearSieveH s / 2) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := Real.exp Real.eulerMascheroniConstant)).mul
      SmoothNumbers.tendsto_buchstabOmega
    have h2 := tendsto_linearSieveH_atTop.div_const 2
    have hadd := h1.add h2
    have hval : Real.exp Real.eulerMascheroniConstant *
        Real.exp (-Real.eulerMascheroniConstant) + 0 / 2 = 1 := by
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', zero_div, add_zero]
    rwa [hval] at hadd
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s (hs : 0 < s)
  rw [linearSieveF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs))]

/-- Convergence $f(s) \to 1$ as $s \to \infty$. -/
theorem tendsto_linearSievef_atTop : Tendsto linearSievef atTop (𝓝 1) := by
  have htend : Tendsto
      (fun s : ℝ ↦ Real.exp Real.eulerMascheroniConstant * SmoothNumbers.buchstabOmega s -
        linearSieveH s / 2) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := Real.exp Real.eulerMascheroniConstant)).mul
      SmoothNumbers.tendsto_buchstabOmega
    have h2 := tendsto_linearSieveH_atTop.div_const 2
    have hsub := h1.sub h2
    have hval : Real.exp Real.eulerMascheroniConstant *
        Real.exp (-Real.eulerMascheroniConstant) - 0 / 2 = 1 := by
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', zero_div, sub_zero]
    rwa [hval] at hsub
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s (hs : 0 < s)
  rw [linearSievef_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs))]

/-! ### Adjoint Laplace Transform, Strict Bounds, and Monotonicity -/

private lemma three_lt_two_mul_exp_eulerMascheroni :
    (3 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant := by
  have hγ_gt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 3
  have hseq : Real.eulerMascheroniSeq 3 = 11 / 6 - 2 * Real.log 2 := by
    rw [Real.eulerMascheroniSeq, harmonic_succ, harmonic_succ, harmonic_succ, harmonic_zero]
    have hlog4 : Real.log (((3 : ℕ) : ℝ) + 1) = 2 * Real.log 2 := by
      rw [show ((3 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      ring
    push_cast at hlog4 ⊢
    rw [hlog4]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have hγ_lb : (0.447 : ℝ) < Real.eulerMascheroniConstant := by linarith
  have hexp_third : (1.149 : ℝ) ≤ Real.exp (Real.eulerMascheroniConstant / 3) := by
    linarith [Real.add_one_le_exp (Real.eulerMascheroniConstant / 3)]
  have hexp_pow : (1.5 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
    have hcube : (1.5 : ℝ) < (1.149 : ℝ) ^ 3 := by norm_num
    have hpow : (1.149 : ℝ) ^ 3 ≤ Real.exp (Real.eulerMascheroniConstant / 3) ^ 3 := by
      gcongr
    have hexp_eq : Real.exp (Real.eulerMascheroniConstant / 3) ^ 3 =
        Real.exp Real.eulerMascheroniConstant := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linarith
  linarith

private lemma expIntegralSeries_neg_nonpos {t : ℝ} (ht : 0 ≤ t) :
    Real.expIntegralSeries (-t) ≤ 0 := by
  let g : ℝ → ℝ := fun x ↦ Real.expIntegralSeries (-x)
  have hg_diff : Differentiable ℝ g :=
    Real.differentiable_expIntegralSeries.comp differentiable_neg
  have hg_anti : AntitoneOn g (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun x hx ↦ ?_
    have hx_pos : 0 < x := by simpa using hx
    have hcomp : HasDerivAt g (-deriv Real.expIntegralSeries (-x)) x := by
      have h1 := (Real.differentiable_expIntegralSeries (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
      exact h1.congr_deriv (by ring)
    have hmul : x * deriv g x = Real.exp (-x) - 1 := by
      rw [hcomp.deriv]
      have hm := Real.mul_deriv_expIntegralSeries (-x)
      linarith
    have hle1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have h0 : g 0 = 0 := by simp [g]
  exact (hg_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht).trans_eq h0

private lemma integrableOn_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-a * t)) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ (2 / a) * Real.exp (-(a / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by linarith)) 0).const_mul (2 / a)
  refine hexp.mono' ((continuous_id.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h1 : (a / 2) * t ≤ Real.exp ((a / 2) * t) := by
    linarith [Real.add_one_le_exp ((a / 2) * t)]
  have h2 : t ≤ (2 / a) * Real.exp ((a / 2) * t) := by
    have : t = (2 / a) * ((a / 2) * t) := by field_simp [ha.ne']
    nlinarith [show (0 : ℝ) < 2 / a from _root_.div_pos zero_lt_two ha]
  have hexp_pos : 0 < Real.exp (-a * t) := Real.exp_pos _
  rw [Real.norm_of_nonneg (mul_nonneg ht.le hexp_pos.le)]
  calc t * Real.exp (-a * t)
      ≤ ((2 / a) * Real.exp ((a / 2) * t)) * Real.exp (-a * t) :=
        mul_le_mul_of_nonneg_right h2 hexp_pos.le
    _ = (2 / a) * (Real.exp ((a / 2) * t) * Real.exp (-a * t)) := by ring
    _ = (2 / a) * Real.exp (-(a / 2) * t) := by rw [← Real.exp_add]; congr 2; ring

private noncomputable def jrQ (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-s * t + Real.expIntegralSeries (-t))

private lemma continuous_jrQ_kernel (s : ℝ) :
    Continuous (fun t : ℝ ↦ Real.exp (-s * t + Real.expIntegralSeries (-t))) :=
  Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).add
      (Real.differentiable_expIntegralSeries.continuous.comp continuous_neg))

private lemma integrableOn_jrQ_kernel {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t + Real.expIntegralSeries (-t))) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono'
    (continuous_jrQ_kernel s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by linarith [expIntegralSeries_neg_nonpos ht.le])

private lemma integrableOn_mul_jrQ_kernel {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-s * t + Real.expIntegralSeries (-t))) (Ioi 0) := by
  refine (integrableOn_mul_exp_neg_Ioi hs).mono'
    ((continuous_id.mul (continuous_jrQ_kernel s)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [expIntegralSeries_neg_nonpos ht.le])) ht.le

private lemma jrQ_pos {s : ℝ} (hs : 0 < s) : 0 < jrQ s := by
  have hIoc : 0 < ∫ t in (0 : ℝ)..1, Real.exp (-s * t + Real.expIntegralSeries (-t)) :=
    intervalIntegral.integral_pos zero_lt_one (continuous_jrQ_kernel s).continuousOn
      (fun t _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at hIoc
  have hsub : Ioc (0 : ℝ) 1 ≤ᵐ[volume] Ioi 0 :=
    Eventually.of_forall fun _ (hx : _ ∈ Ioc (0 : ℝ) 1) ↦ (mem_Ioc.mp hx).1
  have hle := setIntegral_mono_set (integrableOn_jrQ_kernel hs)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hsub
  exact hIoc.trans_le hle

private lemma mul_jrQ_le_one {s : ℝ} (hs : 0 < s) : s * jrQ s ≤ 1 := by
  have hle : jrQ s ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) := by
    refine setIntegral_mono_on (integrableOn_jrQ_kernel hs)
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0) measurableSet_Ioi
      fun t (ht : 0 < t) ↦ ?_
    exact Real.exp_le_exp.mpr (by linarith [expIntegralSeries_neg_nonpos ht.le])
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0, mul_zero, Real.exp_zero] at hle
  have hexp_eq : -(1 : ℝ) / -s = 1 / s := by ring
  rw [hexp_eq] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hs.le
  rwa [mul_one_div_cancel hs.ne'] at hmul

private lemma hasDerivAt_jrQ_raw {s : ℝ} (hs : 0 < s) :
    HasDerivAt jrQ
      (-∫ t in Ioi (0 : ℝ), t * Real.exp (-s * t + Real.expIntegralSeries (-t))) s := by
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (s / 2))
    (F := fun y t ↦ Real.exp (-y * t + Real.expIntegralSeries (-t)))
    (F' := fun y t ↦ -(t * Real.exp (-y * t + Real.expIntegralSeries (-t))))
    (bound := fun t ↦ t * Real.exp (-(s / 2) * t))
    (isOpen_Ioi.mem_nhds (by linarith : s / 2 < s))
    (Eventually.of_forall fun y ↦ (continuous_jrQ_kernel y).aestronglyMeasurable)
    (integrableOn_jrQ_kernel hs)
    ((continuous_id.mul (continuous_jrQ_kernel s)).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y (hy : s / 2 < y)
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [expIntegralSeries_neg_nonpos ht.le])) ht.le)
    (integrableOn_mul_exp_neg_Ioi (by linarith))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y _
      have h1 : HasDerivAt (fun z ↦ -z * t + Real.expIntegralSeries (-t)) (-t) y := by
        simpa using ((hasDerivAt_neg y).mul_const t).add_const (Real.expIntegralSeries (-t))
      exact h1.exp.congr_deriv (by ring))
  have h := hdom.2
  rw [MeasureTheory.integral_neg] at h
  exact h

private lemma hasDerivAt_jrQ {s : ℝ} (hs : 0 < s) :
    HasDerivAt jrQ (-jrQ (s + 1) / s) s := by
  let g : ℝ → ℝ := fun t ↦ t * Real.exp (-s * t + Real.expIntegralSeries (-t))
  let g' : ℝ → ℝ := fun t ↦
    Real.exp (-(s + 1) * t + Real.expIntegralSeries (-t)) -
      s * (t * Real.exp (-s * t + Real.expIntegralSeries (-t)))
  have hg_cont : Continuous g := continuous_id.mul (continuous_jrQ_kernel s)
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t (ht : 0 < t)
    have hS : HasDerivAt (fun u ↦ Real.expIntegralSeries (-u))
        ((Real.exp (-t) - 1) / t) t := by
      have hc := (Real.differentiable_expIntegralSeries (-t)).hasDerivAt.comp t
        (hasDerivAt_neg t)
      have hm := Real.mul_deriv_expIntegralSeries (-t)
      have hderiv : -deriv Real.expIntegralSeries (-t) = (Real.exp (-t) - 1) / t := by
        rw [eq_div_iff ht.ne']; linarith
      exact hc.congr_deriv (by rw [← hderiv]; ring)
    have hexp : HasDerivAt (fun u ↦ Real.exp (-s * u + Real.expIntegralSeries (-u)))
        ((-s + (Real.exp (-t) - 1) / t) *
          Real.exp (-s * t + Real.expIntegralSeries (-t))) t :=
      ((((hasDerivAt_id' t).const_mul (-s)).congr_deriv (mul_one _) |>.add hS).exp).congr_deriv
        (mul_comm _ _)
    have hprod := (hasDerivAt_id' t).mul hexp
    refine hprod.congr_deriv ?_
    dsimp only [g']
    have hexp1 : Real.exp (-(s + 1) * t + Real.expIntegralSeries (-t)) =
        Real.exp (-t) * Real.exp (-s * t + Real.expIntegralSeries (-t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp1]
    field_simp [ht.ne']
    ring
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    (integrableOn_jrQ_kernel (by linarith)).sub ((integrableOn_mul_jrQ_kernel hs).const_mul s)
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have h_dom : Tendsto (fun t : ℝ ↦ (2 / s) * Real.exp (-(s / 2) * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -(s / 2) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa using (tendsto_const_nhds (x := 2 / s)).mul h2
    refine squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ mul_nonneg ht (Real.exp_pos _).le)
      ?_ h_dom
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    have h1 : (s / 2) * t ≤ Real.exp ((s / 2) * t) := by
      linarith [Real.add_one_le_exp ((s / 2) * t)]
    have h2 : t ≤ (2 / s) * Real.exp ((s / 2) * t) := by
      have : t = (2 / s) * ((s / 2) * t) := by field_simp [hs.ne']
      nlinarith [show (0 : ℝ) < 2 / s from _root_.div_pos zero_lt_two hs]
    have hle_exp : Real.exp (-s * t + Real.expIntegralSeries (-t)) ≤ Real.exp (-s * t) :=
      Real.exp_le_exp.mpr (by linarith [expIntegralSeries_neg_nonpos ht.le])
    calc g t ≤ t * Real.exp (-s * t) := mul_le_mul_of_nonneg_left hle_exp ht.le
      _ ≤ ((2 / s) * Real.exp ((s / 2) * t)) * Real.exp (-s * t) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (2 / s) * Real.exp (-(s / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont.continuousWithinAt hg_deriv hg'_int
    hg_tendsto
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), g' t =
      jrQ (s + 1) - s * ∫ t in Ioi (0 : ℝ), g t := by
    dsimp only [g']
    rw [integral_sub (integrableOn_jrQ_kernel (by linarith))
        ((integrableOn_mul_jrQ_kernel hs).const_mul s), MeasureTheory.integral_const_mul]
    rfl
  have hint_eq : -∫ t in Ioi (0 : ℝ), g t = -jrQ (s + 1) / s := by
    have hq : jrQ (s + 1) = s * ∫ t in Ioi (0 : ℝ), g t := by linarith
    rw [eq_div_iff hs.ne']
    linarith
  exact (hasDerivAt_jrQ_raw hs).congr_deriv hint_eq

private lemma continuousOn_jrQ : ContinuousOn jrQ (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_jrQ hx).continuousAt.continuousWithinAt

private lemma intervalIntegrable_Ioi_zero {h : ℝ → ℝ} (hh : ContinuousOn h (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable h volume a b := by
  have hsub : uIcc a b ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hb) ht.1
  exact (hh.mono hsub).intervalIntegrable

private lemma hasDerivAt_integral_half_to {h : ℝ → ℝ} (hh : ContinuousOn h (Ioi 0))
    {x : ℝ} (hx : 1 / 2 < x) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in (1 / 2 : ℝ)..y, h t) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_Ioi_zero hh (by norm_num) (by linarith))
    (hh.stronglyMeasurableAtFilter isOpen_Ioi x (by change 0 < x; linarith))
    (hh.continuousAt (Ioi_mem_nhds (by linarith)))

private lemma continuousOn_intervalIntegral_shift {h : ℝ → ℝ} (hh : ContinuousOn h (Ioi 0)) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (x - 1)..x, h t) (Ici 2) := by
  let P : ℝ → ℝ := fun x ↦ ∫ t in (1 / 2 : ℝ)..x, h t
  have hP_cont : ContinuousOn P (Ioi (1 / 2 : ℝ)) :=
    fun x hx ↦ (hasDerivAt_integral_half_to hh hx).continuousAt.continuousWithinAt
  have hdiff_cont : ContinuousOn (fun x : ℝ ↦ P x - P (x - 1)) (Ici 2) :=
    (hP_cont.mono (Ici_subset_Ioi.mpr (by norm_num : (1 / 2 : ℝ) < 2))).sub
      (hP_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun x (hx : 2 ≤ x) ↦ by change 1 / 2 < x - 1; linarith)
  refine hdiff_cont.congr fun x (hx : 2 ≤ x) ↦ ?_
  exact (intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_Ioi_zero hh (by norm_num) (by linarith))
    (intervalIntegrable_Ioi_zero hh (by norm_num) (by linarith))).symm

private lemma hasDerivAt_intervalIntegral_shift {h : ℝ → ℝ} (hh : ContinuousOn h (Ioi 0))
    {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (x - 1)..x, h t) (h s - h (s - 1)) s := by
  let P : ℝ → ℝ := fun x ↦ ∫ t in (1 / 2 : ℝ)..x, h t
  have h_eq : (fun x : ℝ ↦ ∫ t in (x - 1)..x, h t) =ᶠ[𝓝 s] fun x ↦ P x - P (x - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with x (hx : 2 < x)
    exact (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_Ioi_zero hh (by norm_num) (by linarith))
      (intervalIntegrable_Ioi_zero hh (by norm_num) (by linarith))).symm
  have hP_s : HasDerivAt P (h s) s := hasDerivAt_integral_half_to hh (by linarith)
  have hP_s1 : HasDerivAt (fun x ↦ P (x - 1)) (h (s - 1)) s :=
    ((hasDerivAt_integral_half_to hh (by linarith)).comp s
      ((hasDerivAt_id' s).sub_const 1)).congr_deriv (mul_one _)
  exact (hP_s.sub hP_s1).congr_of_eventuallyEq h_eq

private lemma tendsto_intervalIntegral_mul_jrQ_shift {h : ℝ → ℝ}
    (htend : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∫ t in (x - 1)..x, h t * jrQ (t + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp htend (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨max (N + 1) 1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxN : N + 1 ≤ x := le_trans (le_max_left _ _) hx
  have hbound : ∀ t ∈ uIoc (x - 1) x, ‖h t * jrQ (t + 1)‖ ≤ ε / 2 := by
    intro t ht
    rw [uIoc_of_le (by linarith : x - 1 ≤ x)] at ht
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have hq_le : jrQ (t + 1) ≤ 1 := by
      have h1 := mul_jrQ_le_one ht1
      nlinarith [jrQ_pos ht1, show (1 : ℝ) ≤ t + 1 by linarith [ht.1]]
    have hnorm_h : |h t| < ε / 2 := by simpa [Real.dist_eq] using hN t (by linarith [ht.1])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (jrQ_pos ht1)]
    calc |h t| * jrQ (t + 1) ≤ |h t| * 1 := mul_le_mul_of_nonneg_left hq_le (abs_nonneg _)
      _ ≤ ε / 2 := by rw [mul_one]; exact hnorm_h.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [show |x - (x - 1)| = 1 by norm_num, mul_one] at hint
  simpa [Real.dist_eq] using hint.trans_lt (by linarith)

private lemma strictAntiOn_Ici_tendsto_zero_pos {A : ℝ → ℝ} (hanti : StrictAntiOn A (Ici 2))
    (htend : Tendsto A atTop (𝓝 0)) {s : ℝ} (hs : 2 ≤ s) : 0 < A s := by
  by_contra! hle
  have h1 : A (s + 1) < A s := hanti hs (show (2 : ℝ) ≤ s + 1 by linarith) (by linarith)
  have hlim : 0 ≤ A (s + 1) := le_of_tendsto htend
    ((eventually_ge_atTop (s + 1)).mono fun x hx ↦
      hanti.antitoneOn (show (2 : ℝ) ≤ s + 1 by linarith) (show (2 : ℝ) ≤ x by linarith) hx)
  linarith

private lemma jrAdjoint_pos {w h : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ioi 0)) (hh_cont : ContinuousOn h (Ioi 0))
    (hw_deriv : ∀ x : ℝ, 2 < x → HasDerivAt (fun y ↦ y * w y) (-h (x - 1)) x)
    (hw_tend : Tendsto w atTop (𝓝 0)) (hh_tend : Tendsto h atTop (𝓝 0))
    (hsum : ∀ x : ℝ, 0 < x → w x + h x = linearSieveH x) {s : ℝ} (hs : 2 ≤ s) :
    0 < s * w s * jrQ s - ∫ t in (s - 1)..s, h t * jrQ (t + 1) := by
  let A : ℝ → ℝ := fun x ↦ x * w x * jrQ x - ∫ t in (x - 1)..x, h t * jrQ (t + 1)
  have hq_cont : ContinuousOn (fun t : ℝ ↦ h t * jrQ (t + 1)) (Ioi 0) :=
    hh_cont.mul (continuousOn_jrQ.comp (continuous_id.add continuous_const).continuousOn
      fun t (ht : 0 < t) ↦ by change 0 < t + 1; linarith)
  have hcont : ContinuousOn A (Ici 2) :=
    (((continuousOn_id.mul hw_cont).mul continuousOn_jrQ).mono
      (Ici_subset_Ioi.mpr (by norm_num : (0 : ℝ) < 2))).sub
      (continuousOn_intervalIntegral_shift hq_cont)
  have hderiv : ∀ x ∈ interior (Ici (2 : ℝ)), deriv A x < 0 := by
    intro x hx
    rw [interior_Ici] at hx
    have hx2 : 2 < x := hx
    have hx0 : 0 < x := by linarith
    have htot : HasDerivAt A (-linearSieveH x * jrQ (x + 1)) x := by
      refine (((hw_deriv x hx2).mul (hasDerivAt_jrQ hx0)).sub
        (hasDerivAt_intervalIntegral_shift hq_cont hx2)).congr_deriv ?_
      have hmul_eq : x * w x * (-jrQ (x + 1) / x) = -w x * jrQ (x + 1) := by
        field_simp [hx0.ne']
      rw [hmul_eq, ← hsum x hx0]
      ring
    rw [htot.deriv]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (linearSieveH_pos hx0)) (jrQ_pos (by linarith))
  have htend : Tendsto A atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun x : ℝ ↦ x * w x * jrQ x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hw_tend.abs)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
      rw [Real.norm_eq_abs, show x * w x * jrQ x = w x * (x * jrQ x) by ring, abs_mul,
        abs_of_pos (mul_pos hx (jrQ_pos hx))]
      exact mul_le_of_le_one_right (abs_nonneg _) (mul_jrQ_le_one hx)
    have hsub := hterm1.sub (tendsto_intervalIntegral_mul_jrQ_shift hh_tend)
    rwa [sub_zero] at hsub
  exact strictAntiOn_Ici_tendsto_zero_pos (strictAntiOn_of_deriv_neg (convex_Ici 2) hcont hderiv)
    htend hs

private lemma linearSievef_lt_one_and_one_lt_linearSieveF_of_pos_le_two {s : ℝ}
    (hs0 : 0 < s) (hs2 : s ≤ 2) : linearSievef s < 1 ∧ 1 < linearSieveF s := by
  refine ⟨by rw [linearSievef_of_le_two hs2]; exact zero_lt_one, ?_⟩
  rw [linearSieveF_of_pos_le_three hs0 (by linarith)]
  have h1 : (2 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant := by
    linarith [three_lt_two_mul_exp_eulerMascheroni]
  exact lt_of_lt_of_le (by linarith : (1 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant / 2)
    (div_le_div_of_nonneg_left (by positivity) hs0 hs2)

private lemma linearSievef_lt_one_and_one_lt_linearSieveF {s : ℝ} (hs : 0 < s) :
    linearSievef s < 1 ∧ 1 < linearSieveF s := by
  by_contra! hfail
  let g : ℝ → ℝ := fun t ↦ (linearSieveF t - 1) ⊓ (1 - linearSievef t)
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (continuousOn_linearSieveF.sub continuousOn_const).inf
      (continuousOn_const.sub continuous_linearSievef.continuousOn)
  have hg_pos_le_two : ∀ {t : ℝ}, 0 < t → t ≤ 2 → 0 < g t := fun {t} ht0 ht2 ↦ by
    have h := linearSievef_lt_one_and_one_lt_linearSieveF_of_pos_le_two ht0 ht2
    exact lt_min (by linarith [h.2]) (by linarith [h.1])
  have hs2 : 2 < s := by
    by_contra! hle
    exact (hg_pos_le_two hs hle).not_ge (min_le_iff.mpr (by
      by_cases hf : linearSievef s < 1
      · exact Or.inl (by linarith [hfail hf])
      · exact Or.inr (by linarith)))
  have hgs_le : g s ≤ 0 := by
    by_cases hf : linearSievef s < 1
    · exact (min_le_left _ _).trans (by linarith [hfail hf])
    · exact (min_le_right _ _).trans (by linarith)
  have hg_Icc : ∀ u : ℝ, ContinuousOn g (Icc 2 u) := fun u ↦
    hg_cont.mono fun x (hx : x ∈ Icc 2 u) ↦ show (0 : ℝ) < x from by linarith [hx.1]
  let Z : Set ℝ := Icc 2 s ∩ g ⁻¹' {0}
  have hZ_comp : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset
      ((hg_Icc s).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hZ_ne : Z.Nonempty := by
    have hmem : (0 : ℝ) ∈ Icc (g s) (g 2) := ⟨hgs_le, (hg_pos_le_two zero_lt_two le_rfl).le⟩
    rcases intermediate_value_Icc' hs2.le (hg_Icc s) hmem with ⟨z, hz, hz0⟩
    exact ⟨z, hz, hz0⟩
  rcases hZ_comp.exists_isLeast hZ_ne with ⟨s₀, ⟨hs₀_Icc, hs₀_zero⟩, hs₀_min⟩
  have hs₀_eq : g s₀ = 0 := mem_singleton_iff.mp hs₀_zero
  have hs₀_gt2 : 2 < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun h ↦ by
    have := h ▸ hs₀_eq
    linarith [hg_pos_le_two zero_lt_two le_rfl]
  have hg_pos_lt : ∀ t, 0 < t → t < s₀ → 0 < g t := fun t ht0 hts₀ ↦ by
    by_cases ht2 : t ≤ 2
    · exact hg_pos_le_two ht0 ht2
    · push Not at ht2
      by_contra! hgt_le
      have hmem : (0 : ℝ) ∈ Icc (g t) (g 2) := ⟨hgt_le, (hg_pos_le_two zero_lt_two le_rfl).le⟩
      rcases intermediate_value_Icc' ht2.le (hg_Icc t) hmem with ⟨z, hz, hz0⟩
      exact (hz.2.trans_lt hts₀).not_ge
        (hs₀_min ⟨⟨hz.1, hz.2.trans (hts₀.le.trans hs₀_Icc.2)⟩, hz0⟩)
  have hf_le_s₀ : linearSievef s₀ ≤ 1 := by
    linarith [hs₀_eq.ge, min_le_right (linearSieveF s₀ - 1) (1 - linearSievef s₀)]
  have hF_ge_s₀ : 1 ≤ linearSieveF s₀ := by
    linarith [hs₀_eq.ge, min_le_left (linearSieveF s₀ - 1) (1 - linearSievef s₀)]
  rcases le_total (linearSieveF s₀ - 1) (1 - linearSievef s₀) with hmin | hmin
  · have hF0 : linearSieveF s₀ - 1 = 0 := by simpa [g, min_eq_left hmin] using hs₀_eq
    have hadj := jrAdjoint_pos
      (w := fun x ↦ linearSieveF x - 1) (h := fun x ↦ 1 - linearSievef x)
      (continuousOn_linearSieveF.sub continuousOn_const)
      (continuousOn_const.sub continuous_linearSievef.continuousOn)
      (fun x hx2 ↦ by
        have h_eq : (fun y ↦ y * (linearSieveF y - 1)) = fun y ↦ y * linearSieveF y - y := by
          ext y; ring
        rw [h_eq]
        exact ((hasDerivAt_mul_linearSieveF hx2).sub (hasDerivAt_id' x)).congr_deriv (by ring))
      (by simpa using tendsto_linearSieveF_atTop.sub_const 1)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_linearSievef_atTop)
      (fun x _ ↦ by rw [← linearSieveF_sub_linearSievef x]; ring) hs₀_Icc.1
    rw [hF0, mul_zero, zero_mul, zero_sub] at hadj
    have hcont_sub : ContinuousOn (fun t : ℝ ↦ (1 - linearSievef t) * jrQ (t + 1))
        (Icc (s₀ - 1) s₀) :=
      (continuousOn_const.sub continuous_linearSievef.continuousOn).mul
        (continuousOn_jrQ.comp (continuous_id.add continuous_const).continuousOn
          fun t ht ↦ by change 0 < t + 1; linarith [ht.1])
    have hint_pos : 0 < ∫ t in (s₀ - 1)..s₀, (1 - linearSievef t) * jrQ (t + 1) :=
      intervalIntegral.integral_pos (by linarith) hcont_sub
        (fun t ht ↦ mul_nonneg (by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · linarith
          · linarith [hg_pos_lt t (by linarith [ht.1]) hlt,
              min_le_right (linearSieveF t - 1) (1 - linearSievef t)])
          (jrQ_pos (by linarith [ht.1])).le)
        ⟨s₀ - 1, ⟨le_rfl, by linarith⟩, mul_pos (by
          linarith [hg_pos_lt (s₀ - 1) (by linarith) (by linarith),
            min_le_right (linearSieveF (s₀ - 1) - 1) (1 - linearSievef (s₀ - 1))])
          (jrQ_pos (by linarith))⟩
    linarith
  · have hf0 : 1 - linearSievef s₀ = 0 := by simpa [g, min_eq_right hmin] using hs₀_eq
    have hadj := jrAdjoint_pos
      (w := fun x ↦ 1 - linearSievef x) (h := fun x ↦ linearSieveF x - 1)
      (continuousOn_const.sub continuous_linearSievef.continuousOn)
      (continuousOn_linearSieveF.sub continuousOn_const)
      (fun x hx2 ↦ by
        have h_eq : (fun y ↦ y * (1 - linearSievef y)) = fun y ↦ y - y * linearSievef y := by
          ext y; ring
        rw [h_eq]
        exact ((hasDerivAt_id' x).sub (hasDerivAt_mul_linearSievef hx2)).congr_deriv (by ring))
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_linearSievef_atTop)
      (by simpa using tendsto_linearSieveF_atTop.sub_const 1)
      (fun x _ ↦ by rw [← linearSieveF_sub_linearSievef x]; ring) hs₀_Icc.1
    rw [hf0, mul_zero, zero_mul, zero_sub] at hadj
    have hcont_sub : ContinuousOn (fun t : ℝ ↦ (linearSieveF t - 1) * jrQ (t + 1))
        (Icc (s₀ - 1) s₀) :=
      ((continuousOn_linearSieveF.mono fun t ht ↦ by change 0 < t; linarith [ht.1]).sub
        continuousOn_const).mul
        (continuousOn_jrQ.comp (continuous_id.add continuous_const).continuousOn
          fun t ht ↦ by change 0 < t + 1; linarith [ht.1])
    have hint_pos : 0 < ∫ t in (s₀ - 1)..s₀, (linearSieveF t - 1) * jrQ (t + 1) :=
      intervalIntegral.integral_pos (by linarith) hcont_sub
        (fun t ht ↦ mul_nonneg (by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · linarith
          · linarith [hg_pos_lt t (by linarith [ht.1]) hlt,
              min_le_left (linearSieveF t - 1) (1 - linearSievef t)])
          (jrQ_pos (by linarith [ht.1])).le)
        ⟨s₀ - 1, ⟨le_rfl, by linarith⟩, mul_pos (by
          linarith [hg_pos_lt (s₀ - 1) (by linarith) (by linarith),
            min_le_left (linearSieveF (s₀ - 1) - 1) (1 - linearSievef (s₀ - 1))])
          (jrQ_pos (by linarith))⟩
    linarith

/-- Strict upper bound $f(s) < 1$ for all $s \in \mathbb{R}$. -/
theorem linearSievef_lt_one (s : ℝ) : linearSievef s < 1 := by
  by_cases hs : 0 < s
  · exact (linearSievef_lt_one_and_one_lt_linearSieveF hs).1
  · rw [linearSievef_of_nonpos (not_lt.mp hs)]; exact zero_lt_one

/-- Strict lower bound $1 < F(s)$ for all $s > 0$. -/
theorem one_lt_linearSieveF {s : ℝ} (hs : 0 < s) : 1 < linearSieveF s :=
  (linearSievef_lt_one_and_one_lt_linearSieveF hs).2

/-- Strict positivity $F(s) > 0$ for all $s > 0$. -/
theorem linearSieveF_pos {s : ℝ} (hs : 0 < s) : 0 < linearSieveF s :=
  zero_lt_one.trans (one_lt_linearSieveF hs)

/-- Strict positivity $f(s) > 0$ for all $s > 2$. -/
theorem linearSievef_pos {s : ℝ} (hs : 2 < s) : 0 < linearSievef s := by
  have hmul : 0 < s * linearSievef s := by
    rw [mul_linearSievef_eq_integral hs.le]
    have hcont : ContinuousOn (fun t : ℝ ↦ linearSieveF (t - 1)) (Icc 2 s) :=
      continuousOn_linearSieveF.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ by change 0 < t - 1; linarith [ht.1]
    exact intervalIntegral.integral_pos hs hcont
      (fun t ht ↦ (linearSieveF_pos (by linarith [ht.1])).le)
      ⟨2, ⟨le_rfl, hs.le⟩, linearSieveF_pos (by norm_num)⟩
  exact pos_of_mul_pos_right hmul (by linarith)

/-- Global nonnegativity $0 \le f(s)$ on $\mathbb{R}$. -/
theorem linearSievef_nonneg (s : ℝ) : 0 ≤ linearSievef s := by
  by_cases hs : s ≤ 2
  · rw [linearSievef_of_le_two hs]
  · exact (linearSievef_pos (lt_of_not_ge hs)).le

/-- Strict antitonicity of `Nat.linearSieveF` on $(0, \infty)$. -/
theorem strictAntiOn_linearSieveF : StrictAntiOn linearSieveF (Ioi 0) := by
  have hIci : StrictAntiOn linearSieveF (Ici 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 2)
      (continuousOn_linearSieveF.mono (Ici_subset_Ioi.mpr (by norm_num))) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx2 : 2 < x := hx
    rw [(hasDerivAt_linearSieveF hx2).deriv]
    exact div_neg_of_neg_of_pos
      (sub_neg.mpr ((linearSievef_lt_one (x - 1)).trans (one_lt_linearSieveF (by linarith))))
      (by linarith)
  have hIoc : StrictAntiOn linearSieveF (Ioc 0 3) := by
    intro a ha b hb hab
    rw [linearSieveF_of_pos_le_three ha.1 ha.2, linearSieveF_of_pos_le_three hb.1 hb.2]
    exact div_lt_div_of_pos_left (by positivity) ha.1 hab
  intro a ha b hb hab
  rcases le_or_gt b 3 with hb3 | hb3
  · exact hIoc ⟨ha, hab.le.trans hb3⟩ ⟨hb, hb3⟩ hab
  · rcases le_or_gt 2 a with ha2 | ha2
    · exact hIci ha2 (by change 2 ≤ b; linarith) hab
    · exact (hIci (by norm_num : (2 : ℝ) ≤ 3) (by change 2 ≤ b; linarith) hb3).trans
        (hIoc ⟨ha, by change a ≤ 3; linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith : a < 3))

/-- Strict monotonicity of `Nat.linearSievef` on $[2, \infty)$. -/
theorem strictMonoOn_linearSievef : StrictMonoOn linearSievef (Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2)
    (continuous_linearSievef.continuousOn) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx2 : 2 < x := hx
  rw [(hasDerivAt_linearSievef hx2).deriv]
  exact _root_.div_pos
    (sub_pos.mpr ((linearSievef_lt_one x).trans (one_lt_linearSieveF (by linarith))))
    (by linarith)

/-- Global monotonicity of `Nat.linearSievef` on $\mathbb{R}$. -/
theorem monotone_linearSievef : Monotone linearSievef := by
  intro a b hab
  by_cases ha2 : a ≤ 2
  · rw [linearSievef_of_le_two ha2]
    exact linearSievef_nonneg b
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_linearSievef (le_of_not_ge ha2)
        ((le_of_not_ge ha2).trans hab) hlt).le

end Nat
