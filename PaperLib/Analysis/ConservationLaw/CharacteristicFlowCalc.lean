module

public import PaperLib.Analysis.ConservationLaw.NonlocalScalar
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Characteristic Flow Calculus and Transport Tools

This module develops (under standard Lean axioms) calculus tools for one-dimensional
characteristic flows and linear transport equations on $[0, T] \times \mathbb{R}$, supporting
fixed-point existence, uniqueness, and $W^{2,\infty}$ regularity estimates for nonlocal and local
scalar conservation laws.

## Main declarations

* `ConservationLaw.integral_gronwall_le`, `ConservationLaw.integral_gronwall_zero`: integral
  Grönwall inequalities on $[0, T]$ for continuous functions.
* `ConservationLaw.extendTimeLinear`, `ConservationLaw.extendTimeLinear_eq_of_mem`,
  `ConservationLaw.hasDerivAt_extendTimeLinear`: two-sided linear time extension of a
  differentiable function from $[0, T] \times \mathbb{R}$ to $\mathbb{R} \times \mathbb{R}$.
* `ConservationLaw.hasDerivAt_of_uniform_limit_c11`: Landau–Kolmogorov uniform-limit
  differentiation lemma for uniformly $C^{1,1}$ sequences on $[0, T] \times \mathbb{R}$.
* `ConservationLaw.hasDerivAt_comp_char_w2`: chain rule along differentiable characteristic
  curves for $W^{2,\infty}([0, T] \times \mathbb{R})$ functions.
* `ConservationLaw.charFlow`, `ConservationLaw.charJacobianAt`, `ConservationLaw.charJacobian`:
  one-dimensional characteristic flow and its exponential Jacobian factor.
* `ConservationLaw.abs_charFlow_sub_le`, `ConservationLaw.continuousOn_charFlow`,
  `ConservationLaw.abs_charFlow_field_sub_le`: spacetime Lipschitz continuity and two-field
  perturbation bounds for `charFlow`.
* `ConservationLaw.hasDerivAt_charFlow_space`: exact spatial differentiation of `charFlow`.
-/

public section

noncomputable section

namespace ConservationLaw

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology

/-! ### 1. Integral Grönwall inequalities -/

/-- **Integral Grönwall inequality**: if $f$ is continuous on $[0, T]$ and satisfies
$f(t) \le A + C \int_0^t f(s)\,ds$ on $[0, T]$ with $C \ge 0$, then
$f(t) \le A e^{C t}$ for all $t \in [0, T]$. -/
theorem integral_gronwall_le {T A C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_le : ∀ t ∈ Icc 0 T, f t ≤ A + C * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ A * Real.exp (C * t) := by
  intro t ht
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · simpa using hf_le t ht
  let g : ℝ → ℝ := fun s ↦ f (projIcc 0 T hT s)
  have hg_cont : Continuous g :=
    hf_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      fun s ↦ (projIcc 0 T hT s).2
  have hint_eq : ∀ r ∈ Icc 0 T, ∫ s in (0 : ℝ)..r, g s = ∫ s in (0 : ℝ)..r, f s := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ hr hs)]
  let H : ℝ → ℝ := fun r ↦ Real.exp (-C * r) * (A + C * ∫ s in (0 : ℝ)..r, g s)
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add (continuous_const.mul
        (intervalIntegral.continuous_primitive
          (fun a b ↦ hg_cont.intervalIntegrable a b) 0)))).continuousOn
  have hH_deriv : ∀ r ∈ Ioo 0 T,
      HasDerivAt H (Real.exp (-C * r) * C * (f r - (A + C * ∫ s in (0 : ℝ)..r, f s))) r := by
    intro r hr
    have hr_Icc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have h1 : HasDerivAt (fun s ↦ Real.exp (-C * s)) (Real.exp (-C * r) * (-C)) r := by
      simpa using ((hasDerivAt_id r).const_mul (-C)).exp
    have h2 : HasDerivAt (fun s ↦ A + C * ∫ u in (0 : ℝ)..s, g u) (C * f r) r := by
      have hp : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g r) r :=
        (hg_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
      simpa [g, projIcc_of_mem hT hr_Icc] using (hp.const_mul C).const_add A
    convert h1.mul h2 using 1
    rw [hint_eq r hr_Icc]
    ring
  have hH_anti : AntitoneOn H (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hH_cont ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact (hH_deriv r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hH_deriv r hr).deriv]
      have hle := hf_le r (Ioo_subset_Icc_self hr)
      have hpos : 0 ≤ Real.exp (-C * r) * C := by positivity
      nlinarith
  have hHt : H t ≤ H 0 := hH_anti ⟨le_rfl, hT⟩ ht ht.1
  have hH0 : H 0 = A := by simp [H]
  rw [hH0] at hHt
  have hHt' : Real.exp (-C * t) * (A + C * ∫ s in (0 : ℝ)..t, f s) ≤ A := by
    simpa only [H, hint_eq t ht] using hHt
  have hmul := mul_le_mul_of_nonneg_left hHt' (Real.exp_pos (C * t)).le
  rw [← mul_assoc, ← Real.exp_add, show C * t + -C * t = 0 by ring, Real.exp_zero, one_mul,
    mul_comm (Real.exp (C * t)) A] at hmul
  exact (hf_le t ht).trans hmul

/-- **Homogeneous integral Grönwall inequality**: if $f \ge 0$ is continuous on $[0, T]$ and
$f(t) \le C \int_0^t f(s)\,ds$ with $C \ge 0$, then $f \equiv 0$ on $[0, T]$. -/
theorem integral_gronwall_zero {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hf_le : ∀ t ∈ Icc 0 T, f t ≤ C * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  intro t ht
  have hle := integral_gronwall_le (A := 0) hT hC hf_cont
    (fun s hs ↦ by simpa using hf_le s hs) t ht
  exact le_antisymm (by simpa using hle) (hf_nn t ht)

/-! ### 2. Two-sided linear time extension -/

/-- Two-sided linear time extension of `u` from $[0, T] \times \mathbb{R}$ to
$\mathbb{R} \times \mathbb{R}$ matching prescribed time derivatives `ut` at $t = 0$ and $t = T$. -/
def extendTimeLinear (T : ℝ) (u ut : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.1 < 0 then u (0, q.2) + q.1 * ut (0, q.2)
  else if T < q.1 then u (T, q.2) + (q.1 - T) * ut (T, q.2)
  else u q

/-- Unfolding equality for `extendTimeLinear`. -/
theorem extendTimeLinear_def (T : ℝ) (u ut : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    extendTimeLinear T u ut q =
      if q.1 < 0 then u (0, q.2) + q.1 * ut (0, q.2)
      else if T < q.1 then u (T, q.2) + (q.1 - T) * ut (T, q.2)
      else u q := by rfl

/-- Evaluation formula for `extendTimeLinear`. -/
@[simp, grind =]
theorem extendTimeLinear_apply (T : ℝ) (u ut : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    extendTimeLinear T u ut q =
      if q.1 < 0 then u (0, q.2) + q.1 * ut (0, q.2)
      else if T < q.1 then u (T, q.2) + (q.1 - T) * ut (T, q.2)
      else u q := by rfl

/-- On $[0, T] \times \mathbb{R}$, `extendTimeLinear` agrees with `u`. -/
theorem extendTimeLinear_eq_of_mem {T : ℝ} {u ut : ℝ × ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : ℝ) :
    extendTimeLinear T u ut (t, x) = u (t, x) := by
  simp [extendTimeLinear_apply, not_lt.mpr ht.1, not_lt.mpr ht.2]

/-- Two-sided differentiability in time of `extendTimeLinear` at every $t \in [0, T]$ from
within-interval differentiability of `u` on $[0, T]$. -/
theorem hasDerivAt_extendTimeLinear {T : ℝ} (hT : 0 < T) {u ut : ℝ × ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ u (s, x)) (ut (t, x)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun s ↦ extendTimeLinear T u ut (s, x)) (ut (t, x)) t := by
  have hIcc : HasDerivWithinAt (fun s ↦ extendTimeLinear T u ut (s, x)) (ut (t, x)) (Icc 0 T) t :=
    (hderiv t ht x).congr (fun s hs ↦ extendTimeLinear_eq_of_mem hs x)
      (extendTimeLinear_eq_of_mem ht x)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hleft :
        HasDerivWithinAt (fun s ↦ extendTimeLinear T u ut (s, x)) (ut (0, x)) (Iic 0) 0 := by
      have hlin : HasDerivAt (fun s ↦ u (0, x) + s * ut (0, x)) (ut (0, x)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ut (0, x))).const_add (u (0, x))
      refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_)
        (by simp [extendTimeLinear_apply, not_lt.mpr hT.le])
      rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hs_neg
      · simp [extendTimeLinear_apply, not_lt.mpr hT.le]
      · simp [extendTimeLinear_apply, hs_neg]
    have hright :
        HasDerivWithinAt (fun s ↦ extendTimeLinear T u ut (s, x)) (ut (0, x)) (Ici 0) 0 :=
      hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  · rcases eq_or_lt_of_le ht.2 with htT_eq | htT
    · rw [htT_eq] at hIcc ⊢
      have hleft :
          HasDerivWithinAt (fun s ↦ extendTimeLinear T u ut (s, x)) (ut (T, x)) (Iic T) T :=
        hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hT)
      have hright :
          HasDerivWithinAt (fun s ↦ extendTimeLinear T u ut (s, x)) (ut (T, x)) (Ici T) T := by
        have hlin : HasDerivAt (fun s ↦ u (T, x) + (s - T) * ut (T, x)) (ut (T, x)) T := by
          simpa using
            (((hasDerivAt_id T).sub_const T).mul_const (ut (T, x))).const_add (u (T, x))
        refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_)
          (by simp [extendTimeLinear_apply, not_lt.mpr hT.le])
        rcases eq_or_lt_of_le (mem_Ici.mp hs) with hs_eq | hs_gt
        · rw [← hs_eq]; simp [extendTimeLinear_apply, not_lt.mpr hT.le]
        · have hs_nn : ¬ s < 0 := not_lt.mpr (hT.le.trans hs_gt.le)
          simp [extendTimeLinear_apply, hs_nn, hs_gt]
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := T)]
      exact hleft.union hright
    · exact hIcc.hasDerivAt (Icc_mem_nhds ht0 htT)

/-! ### 3. Landau–Kolmogorov `C^{1,1}` uniform-limit differentiation lemma -/

/-- Mean-value difference-quotient error bound for a $C^{1,1}$ function of one real variable. -/
private lemma abs_slope_sub_deriv_le {f : ℝ → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf : Differentiable ℝ f)
    (hlip : ∀ x y, |deriv f y - deriv f x| ≤ M₂ * |y - x|)
    (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    |(f (x + h) - f x) / h - deriv f x| ≤ M₂ * |h| := by
  have hex : ∃ ξ : ℝ, |ξ - x| ≤ |h| ∧ (f (x + h) - f x) / h = deriv f ξ := by
    rcases lt_or_gt_of_ne hh with hneg | hpos
    · obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope f (by linarith : x + h < x)
        (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hf y).differentiableWithinAt)
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, abs_of_neg hneg]
      · have heq : (f x - f (x + h)) / (x - (x + h)) = (f (x + h) - f x) / h := by
          field_simp [hh]; ring
        rw [← heq, hmvt]
    · obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope f (by linarith : x < x + h)
        (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hf y).differentiableWithinAt)
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, abs_of_pos hpos]
      · simpa [add_sub_cancel_left] using hmvt.symm
  obtain ⟨ξ, hξ, hslope⟩ := hex
  rw [hslope]
  exact (hlip x ξ).trans (mul_le_mul_of_nonneg_left hξ hM₂)

/-- **Landau–Kolmogorov `C^{1,1}` uniform-limit differentiation lemma**: if a sequence
`un` of spatially differentiable functions on $[0, T] \times \mathbb{R}$ converges uniformly to
`u` on $[0, T] \times \mathbb{R}$, with continuous spatial derivatives uniformly bounded by $M_1$
and spatially $M_2$-Lipschitz, then `u` is spatially differentiable with continuous spatial
derivative bounded by $M_1$ and spatially $M_2$-Lipschitz. -/
theorem hasDerivAt_of_uniform_limit_c11 {T M₁ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    {un : ℕ → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hun_diff : ∀ n, ∀ t ∈ Icc 0 T, Differentiable ℝ (fun y ↦ un n (t, y)))
    (hun_cont_dx : ∀ n, ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ un n (q.1, y)) q.2)
      (Icc 0 T ×ˢ univ))
    (hun_b1 : ∀ n, ∀ t ∈ Icc 0 T, ∀ x, |deriv (fun y ↦ un n (t, y)) x| ≤ M₁)
    (hun_b2 : ∀ n, ∀ t ∈ Icc 0 T, ∀ x y,
      |deriv (fun z ↦ un n (t, z)) y - deriv (fun z ↦ un n (t, z)) x| ≤ M₂ * |y - x|)
    (hun_tendsto : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ∀ x, |un n (t, x) - u (t, x)| ≤ ε) :
    (∀ t ∈ Icc 0 T, Differentiable ℝ (fun y ↦ u (t, y))) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ u (q.1, y)) q.2) (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, ∀ x, |deriv (fun y ↦ u (t, y)) x| ≤ M₁) ∧
      (∀ t ∈ Icc 0 T, ∀ x y,
        |deriv (fun z ↦ u (t, z)) y - deriv (fun z ↦ u (t, z)) x| ≤ M₂ * |y - x|) := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  let vn : ℕ → ℝ × ℝ → ℝ := fun n q ↦ deriv (fun y ↦ un n (q.1, y)) q.2
  have hcauchy_unif : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ q ∈ S, |vn m q - vn n q| < ε := by
    intro ε hε
    let h : ℝ := ε / (4 * (M₂ + 1))
    have hh_pos : 0 < h := by positivity
    let δ : ℝ := ε * h / 8
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := hun_tendsto δ hδ_pos
    refine ⟨N, fun m hm n hn q hq ↦ ?_⟩
    have h1 := abs_slope_sub_deriv_le hM₂ (hun_diff m q.1 hq.1) (hun_b2 m q.1 hq.1) q.2 hh_pos.ne'
    have h2 := abs_slope_sub_deriv_le hM₂ (hun_diff n q.1 hq.1) (hun_b2 n q.1 hq.1) q.2 hh_pos.ne'
    have hd1 : |un m (q.1, q.2 + h) - un n (q.1, q.2 + h)| ≤ 2 * δ := by
      calc |un m (q.1, q.2 + h) - un n (q.1, q.2 + h)|
          = |(un m (q.1, q.2 + h) - u (q.1, q.2 + h)) -
              (un n (q.1, q.2 + h) - u (q.1, q.2 + h))| := by ring_nf
        _ ≤ |un m (q.1, q.2 + h) - u (q.1, q.2 + h)| +
              |un n (q.1, q.2 + h) - u (q.1, q.2 + h)| := abs_sub _ _
        _ ≤ δ + δ := add_le_add (hN m hm q.1 hq.1 _) (hN n hn q.1 hq.1 _)
        _ = 2 * δ := by ring
    have hd0 : |un m (q.1, q.2) - un n (q.1, q.2)| ≤ 2 * δ := by
      calc |un m (q.1, q.2) - un n (q.1, q.2)|
          = |(un m (q.1, q.2) - u (q.1, q.2)) - (un n (q.1, q.2) - u (q.1, q.2))| := by ring_nf
        _ ≤ |un m (q.1, q.2) - u (q.1, q.2)| + |un n (q.1, q.2) - u (q.1, q.2)| := abs_sub _ _
        _ ≤ δ + δ := add_le_add (hN m hm q.1 hq.1 _) (hN n hn q.1 hq.1 _)
        _ = 2 * δ := by ring
    have hqdiff : |(un m (q.1, q.2 + h) - un m (q.1, q.2)) / h -
        (un n (q.1, q.2 + h) - un n (q.1, q.2)) / h| ≤ 4 * δ / h := by
      have hrew : (un m (q.1, q.2 + h) - un m (q.1, q.2)) / h -
          (un n (q.1, q.2 + h) - un n (q.1, q.2)) / h =
          ((un m (q.1, q.2 + h) - un n (q.1, q.2 + h)) -
            (un m (q.1, q.2) - un n (q.1, q.2))) / h := by ring
      rw [hrew, abs_div, abs_of_pos hh_pos]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hh_pos.le
    have hsplit : vn m q - vn n q =
        (vn m q - (un m (q.1, q.2 + h) - un m (q.1, q.2)) / h) +
        ((un m (q.1, q.2 + h) - un m (q.1, q.2)) / h -
          (un n (q.1, q.2 + h) - un n (q.1, q.2)) / h) +
        ((un n (q.1, q.2 + h) - un n (q.1, q.2)) / h - vn n q) := by ring
    have hle : |vn m q - vn n q| ≤ 2 * (M₂ * h) + 4 * δ / h := by
      rw [hsplit]
      have h1' : |vn m q - (un m (q.1, q.2 + h) - un m (q.1, q.2)) / h| ≤ M₂ * h := by
        rw [abs_sub_comm]; simpa [vn, abs_of_pos hh_pos] using h1
      have h2' : |(un n (q.1, q.2 + h) - un n (q.1, q.2)) / h - vn n q| ≤ M₂ * h := by
        simpa [vn, abs_of_pos hh_pos] using h2
      have htri1 := abs_add_le
        ((vn m q - (un m (q.1, q.2 + h) - un m (q.1, q.2)) / h) +
          ((un m (q.1, q.2 + h) - un m (q.1, q.2)) / h -
            (un n (q.1, q.2 + h) - un n (q.1, q.2)) / h))
        ((un n (q.1, q.2 + h) - un n (q.1, q.2)) / h - vn n q)
      have htri2 := abs_add_le
        (vn m q - (un m (q.1, q.2 + h) - un m (q.1, q.2)) / h)
        ((un m (q.1, q.2 + h) - un m (q.1, q.2)) / h -
          (un n (q.1, q.2 + h) - un n (q.1, q.2)) / h)
      linarith
    have hlt1 : 2 * (M₂ * h) < ε / 2 := by
      dsimp only [h]
      have hM : M₂ < M₂ + 1 := lt_add_one M₂
      have hpos : 0 < 4 * (M₂ + 1) := by positivity
      rw [show 2 * (M₂ * (ε / (4 * (M₂ + 1)))) = (2 * M₂ * ε) / (4 * (M₂ + 1)) by ring]
      rw [div_lt_div_iff₀ hpos zero_lt_two]
      nlinarith
    have heq2 : 4 * δ / h = ε / 2 := by
      dsimp only [δ]; field_simp [hh_pos.ne']; ring
    linarith
  have hv_cauchy : ∀ q ∈ S, CauchySeq (fun n ↦ vn n q) := fun q hq ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy_unif ε hε
      exact ⟨N, fun m hm n hn ↦ by simpa [Real.dist_eq] using hN m hm n hn q hq⟩
  let v : ℝ × ℝ → ℝ := fun q ↦ limUnder atTop (fun n ↦ vn n q)
  have hv_tend_pt : ∀ q ∈ S, Tendsto (fun n ↦ vn n q) atTop (𝓝 (v q)) := fun q hq ↦
    (cauchySeq_tendsto_of_complete (hv_cauchy q hq)).choose_spec |> fun hlim ↦
      tendsto_nhds_limUnder ⟨_, hlim⟩
  have hv_unif : TendstoUniformlyOn vn v atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_unif (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn q hq
    have hle : |v q - vn n q| ≤ ε / 2 := by
      have htend : Tendsto (fun m ↦ |vn m q - vn n q|) atTop (𝓝 |v q - vn n q|) :=
        ((hv_tend_pt q hq).sub tendsto_const_nhds).abs
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      exact (hN m hm n hn q hq).le
    rw [Real.dist_eq]; linarith
  have hv_cont : ContinuousOn v S :=
    hv_unif.continuousOn (Filter.Eventually.of_forall hun_cont_dx).frequently
  have hu_tend_pt : ∀ q ∈ S, Tendsto (fun n ↦ un n q) atTop (𝓝 (u q)) := fun q hq ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hun_tendsto (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq]
      exact (hN n hn q.1 hq.1 q.2).trans_lt (half_lt_self hε)⟩
  have hu_deriv : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y ↦ u (t, y)) (v (t, x)) x := by
    intro t ht x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbound : ∀ h : ℝ, h ≠ 0 → |(u (t, x + h) - u (t, x)) / h - v (t, x)| ≤ M₂ * |h| := by
      intro h hh
      have htend : Tendsto (fun n ↦ |(un n (t, x + h) - un n (t, x)) / h - vn n (t, x)|)
          atTop (𝓝 |(u (t, x + h) - u (t, x)) / h - v (t, x)|) :=
        ((((hu_tend_pt (t, x +
          h) ⟨ht, trivial⟩).sub (hu_tend_pt (t, x) ⟨ht, trivial⟩)).div_const h).sub
          (hv_tend_pt (t, x) ⟨ht, trivial⟩)).abs
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
        abs_slope_sub_deriv_le hM₂ (hun_diff n t ht) (hun_b2 n t ht) x hh)
    have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < ε / (M₂ + 1) := by
      have : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_abs.tendsto (0 : ℝ))
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with h (hh : h ≠ 0) hlt
    rw [Real.dist_eq, smul_eq_mul, ← div_eq_inv_mul]
    calc |(u (t, x + h) - u (t, x)) / h - v (t, x)|
        ≤ M₂ * |h| := hbound h hh
      _ ≤ (M₂ + 1) * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
      _ < (M₂ + 1) * (ε / (M₂ + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hderiv_eq : ∀ q ∈ S, deriv (fun y ↦ u (q.1, y)) q.2 = v q := fun q hq ↦
    (hu_deriv q.1 hq.1 q.2).deriv
  refine ⟨fun t ht x ↦ (hu_deriv t ht x).differentiableAt,
    hv_cont.congr hderiv_eq, ?_, ?_⟩
  · intro t ht x
    rw [hderiv_eq (t, x) ⟨ht, trivial⟩]
    exact le_of_tendsto (hv_tend_pt (t, x) ⟨ht, trivial⟩).abs
      (Filter.Eventually.of_forall fun n ↦ hun_b1 n t ht x)
  · intro t ht x y
    rw [hderiv_eq (t, y) ⟨ht, trivial⟩, hderiv_eq (t, x) ⟨ht, trivial⟩]
    exact le_of_tendsto ((hv_tend_pt (t, y) ⟨ht, trivial⟩).sub
      (hv_tend_pt (t, x) ⟨ht, trivial⟩)).abs
      (Filter.Eventually.of_forall fun n ↦ hun_b2 n t ht x y)

/-! ### 4. Chain rule along characteristics for `W^{2,\infty}` functions -/

/-- **Chain rule along a differentiable characteristic curve** for
$u \in W^{2,\infty}([0, T] \times \mathbb{R})$ at an interior time $s \in (0, T)$. -/
theorem hasDerivAt_comp_char_w2 {T : ℝ} {u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {s v : ℝ}
    (hu : MemW2InftySpacetime T u) (hs : s ∈ Ioo 0 T) (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun τ ↦ u (τ, γ τ))
      (deriv (fun τ ↦ u (τ, γ s)) s + deriv (fun y ↦ u (s, y)) (γ s) * v) s := by
  have hs_Icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have htime : HasDerivAt (fun τ ↦ u (τ, γ s)) (deriv (fun τ ↦ u (τ, γ s)) s) s :=
    (hu.differentiableAt_time s hs_Icc (γ s)).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at htime hγ ⊢
  have hsub : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      h⁻¹ • (u (s + h, γ (s + h)) - u (s, γ s)) =
        h⁻¹ • (u (s + h, γ s) - u (s, γ s)) +
          h⁻¹ • (u (s + h, γ (s + h)) - u (s + h, γ s)) :=
    Filter.Eventually.of_forall fun h ↦ by simp only [smul_eq_mul]; ring
  refine Tendsto.congr' (hsub.mono fun _ h ↦ h.symm) (htime.add ?_)
  have hcont_ux : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun y ↦ u (q.1, y)) q.2) (s, γ s) :=
    hu.continuousOn_spaceDeriv.continuousAt
      (Filter.mem_of_superset (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨hs, trivial⟩)
        (prod_mono Ioo_subset_Icc_self Subset.rfl))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hγ_tend : Tendsto (fun h : ℝ ↦ γ (s + h)) (𝓝[≠] 0) (𝓝 (γ s)) := by
    have h0 : Tendsto (fun h : ℝ ↦ h * (h⁻¹ • (γ (s + h) - γ s))) (𝓝[≠] 0) (𝓝 (0 * v)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hγ
    rw [zero_mul] at h0
    have heq : ∀ᶠ h in 𝓝[≠] (0 : ℝ), γ (s + h) = γ s + h * (h⁻¹ • (γ (s + h) - γ s)) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [smul_eq_mul]; field_simp [hh]; ring
    simpa using (tendsto_const_nhds.add h0).congr' (heq.mono fun _ h ↦ h.symm)
  let δ₁ : ℝ := ε / (2 * (|v| + 1))
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont_ux δ₁ (by positivity)
  have h_s_mem : ∀ᶠ h in 𝓝[≠] (0 : ℝ), s + h ∈ Ioo 0 T := by
    have hc : Continuous (fun h : ℝ ↦ s + h) := continuous_const.add continuous_id
    have htend : Tendsto (fun h : ℝ ↦ s + h) (𝓝[≠] 0) (𝓝 s) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (0 : ℝ))
    exact htend.eventually (Ioo_mem_nhds hs.1 hs.2)
  have h_h_small : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < r :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using continuous_abs.tendsto (0 : ℝ))).eventually (gt_mem_nhds hr_pos)
  have h_γ_near : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |γ (s + h) - γ s| < r := by
    have hc : Continuous (fun y : ℝ ↦ |y - γ s|) :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    have htend : Tendsto (fun h : ℝ ↦ |γ (s + h) - γ s|) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (hc.tendsto (γ s)).comp hγ_tend
    exact htend.eventually (gt_mem_nhds hr_pos)
  have h_slope_near : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      |h⁻¹ * (γ (s + h) - γ s) - v| <
        min 1 (ε / (2 * (|deriv (fun y ↦ u (s, y)) (γ s)| + 1))) := by
    have hmin : 0 < min 1 (ε / (2 * (|deriv (fun y ↦ u (s, y)) (γ s)| + 1))) :=
      lt_min zero_lt_one (by positivity)
    exact (Metric.tendsto_nhds.mp hγ _ hmin).mono fun h hh ↦ by
      simpa [Real.dist_eq, smul_eq_mul] using hh
  filter_upwards [self_mem_nhdsWithin, h_s_mem, h_h_small, h_γ_near, h_slope_near] with
    h (_ : h ≠ 0) hs_h hh_r hγ_r hslope
  have hs_h_Icc : s + h ∈ Icc 0 T := Ioo_subset_Icc_self hs_h
  have hslope_bdd : |h⁻¹ * (γ (s + h) - γ s)| ≤ |v| + 1 := by
    have := abs_sub_abs_le_abs_sub (h⁻¹ * (γ (s + h) - γ s)) v
    linarith [lt_of_lt_of_le hslope (min_le_left _ _)]
  have hex_mvt : ∃ ξ : ℝ, |ξ - γ s| ≤ |γ (s + h) - γ s| ∧
      u (s + h, γ (s + h)) - u (s + h, γ s) =
        deriv (fun y ↦ u (s + h, y)) ξ * (γ (s + h) - γ s) := by
    rcases lt_trichotomy (γ s) (γ (s + h)) with hlt | heq | hgt
    · obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (fun y ↦ u (s + h, y)) hlt
        (fun y _ ↦ (hu.differentiableAt_space (s + h) hs_h_Icc y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hu.differentiableAt_space (s + h) hs_h_Icc y).differentiableWithinAt)
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hξ.1.le), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
        linarith [hξ.2]
      · have hne : γ (s + h) - γ s ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne] at hmvt; linarith
    · exact ⟨γ s, by simp [heq], by simp [heq]⟩
    · obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (fun y ↦ u (s + h, y)) hgt
        (fun y _ ↦ (hu.differentiableAt_space (s + h) hs_h_Icc y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hu.differentiableAt_space (s + h) hs_h_Icc y).differentiableWithinAt)
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hξ.2.le), abs_of_nonpos (sub_nonpos.mpr hgt.le)]
        linarith [hξ.1]
      · have hne : γ s - γ (s + h) ≠ 0 := sub_ne_zero.mpr hgt.ne'
        field_simp [hne] at hmvt; linarith
  obtain ⟨ξ, hξ_dist, hmvt⟩ := hex_mvt
  have hdist_q : dist (s + h, ξ) (s, γ s) < r := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hh_r)
      (lt_of_le_of_lt (by simpa [Real.dist_eq] using hξ_dist) hγ_r)
  have hux_close : |deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)| < δ₁ := by
    simpa [Real.dist_eq] using hr hdist_q
  rw [Real.dist_eq, smul_eq_mul, hmvt,
    show h⁻¹ * (deriv (fun y ↦ u (s + h, y)) ξ * (γ (s + h) - γ s)) -
        deriv (fun y ↦ u (s, y)) (γ s) * v =
      (deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)) *
        (h⁻¹ * (γ (s + h) - γ s)) +
      deriv (fun y ↦ u (s, y)) (γ s) * (h⁻¹ * (γ (s + h) - γ s) - v) by ring]
  have h1 : |(deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)) *
      (h⁻¹ * (γ (s + h) - γ s))| < ε / 2 := by
    rw [abs_mul]
    calc _ ≤ |deriv (fun y ↦ u (s + h, y)) ξ - deriv (fun y ↦ u (s, y)) (γ s)| * (|v| + 1) :=
          mul_le_mul_of_nonneg_left hslope_bdd (abs_nonneg _)
      _ < δ₁ * (|v| + 1) := mul_lt_mul_of_pos_right hux_close (by positivity)
      _ = ε / 2 := by dsimp [δ₁]; field_simp [show |v| + 1 ≠ 0 by positivity]
  have h2 : |deriv (fun y ↦ u (s, y)) (γ s) * (h⁻¹ * (γ (s + h) - γ s) - v)| < ε / 2 := by
    rw [abs_mul]
    calc _ ≤ (|deriv (fun y ↦ u (s, y)) (γ s)| + 1) * |h⁻¹ * (γ (s + h) - γ s) - v| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|deriv (fun y ↦ u (s, y)) (γ s)| + 1) *
            (ε / (2 * (|deriv (fun y ↦ u (s, y)) (γ s)| + 1))) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hslope (min_le_right _ _)) (by positivity)
      _ = ε / 2 := by field_simp [show |deriv (fun y ↦ u (s, y)) (γ s)| + 1 ≠ 0 by positivity]
  calc _ ≤ _ + _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### 5. One-dimensional characteristic flow and Jacobian definitions -/

/-- One-dimensional characteristic flow $\xi(s; t, x)$ solving
$\partial_s \xi = a(s, \xi)$ on $[0, T]$ with $\xi(t; t, x) = x$. -/
def charFlow (a : ℝ → ℝ → ℝ) (T s t x : ℝ) : ℝ :=
  ODE.nonautFlow a 0 T t x s

/-- Unfolding equality for `charFlow`. -/
theorem charFlow_def (a : ℝ → ℝ → ℝ) (T s t x : ℝ) :
    charFlow a T s t x = ODE.nonautFlow a 0 T t x s := by rfl

/-- Evaluation formula for `charFlow`. -/
@[simp, grind =]
theorem charFlow_apply (a : ℝ → ℝ → ℝ) (T s t x : ℝ) :
    charFlow a T s t x = ODE.nonautFlow a 0 T t x s := by rfl

/-- Initial condition $\xi(t; t, x) = x$ for $t \in [0, T]$. -/
theorem charFlow_self (a : ℝ → ℝ → ℝ) {T t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    charFlow a T t t x = x :=
  ODE.nonautFlow_init a ht x

/-- Exponential Jacobian factor $\exp\bigl(\int_t^s b(\tau, \xi(\tau; t, x))\,d\tau\bigr)$
representing $\partial_x \xi(s; t, x)$. -/
def charJacobianAt (a b : ℝ → ℝ → ℝ) (T s t x : ℝ) : ℝ :=
  Real.exp (∫ τ in t..s, b τ (charFlow a T τ t x))

/-- Unfolding equality for `charJacobianAt`. -/
theorem charJacobianAt_def (a b : ℝ → ℝ → ℝ) (T s t x : ℝ) :
    charJacobianAt a b T s t x = Real.exp (∫ τ in t..s, b τ (charFlow a T τ t x)) := by rfl

/-- Evaluation formula for `charJacobianAt`. -/
@[simp, grind =]
theorem charJacobianAt_apply (a b : ℝ → ℝ → ℝ) (T s t x : ℝ) :
    charJacobianAt a b T s t x = Real.exp (∫ τ in t..s, b τ (charFlow a T τ t x)) := by rfl

/-- At $s = t$, `charJacobianAt` equals $1$. -/
theorem charJacobianAt_self (a b : ℝ → ℝ → ℝ) (T t x : ℝ) :
    charJacobianAt a b T t t x = 1 := by
  simp [charJacobianAt_apply]

/-- Backward Jacobian factor $J(t, x) = \exp\bigl(-\int_0^t b(\tau, \xi(\tau; t, x))\,d\tau\bigr)$
representing $\partial_x \xi(0; t, x)$. -/
def charJacobian (a b : ℝ → ℝ → ℝ) (T t x : ℝ) : ℝ :=
  Real.exp (-∫ τ in (0 : ℝ)..t, b τ (charFlow a T τ t x))

/-- Unfolding equality for `charJacobian`. -/
theorem charJacobian_def (a b : ℝ → ℝ → ℝ) (T t x : ℝ) :
    charJacobian a b T t x =
      Real.exp (-∫ τ in (0 : ℝ)..t, b τ (charFlow a T τ t x)) := by rfl

/-- Evaluation formula for `charJacobian`. -/
@[simp, grind =]
theorem charJacobian_apply (a b : ℝ → ℝ → ℝ) (T t x : ℝ) :
    charJacobian a b T t x =
      Real.exp (-∫ τ in (0 : ℝ)..t, b τ (charFlow a T τ t x)) := by rfl

/-- At $t = 0$, `charJacobian` equals $1$. -/
theorem charJacobian_zero (a b : ℝ → ℝ → ℝ) (T x : ℝ) :
    charJacobian a b T 0 x = 1 := by
  simp [charJacobian_apply]

/-- Evaluation of `charJacobianAt` at $s = 0$ equals `charJacobian`. -/
theorem charJacobianAt_zero (a b : ℝ → ℝ → ℝ) (T t x : ℝ) :
    charJacobianAt a b T 0 t x = charJacobian a b T t x := by
  rw [charJacobianAt_apply, charJacobian_apply, intervalIntegral.integral_symm]

/-! ### 6. Lipschitz, continuity, perturbation, and spatial derivative of `charFlow` -/

/-- Helper converting an `abs`-Lipschitz hypothesis into a `norm`-Lipschitz hypothesis on `ℝ`. -/
private lemma norm_lip_of_abs_lip {a : ℝ → ℝ → ℝ} {T C : ℝ}
    (hlip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C * |y - z|) :
    ∀ τ ∈ Icc 0 T, ∀ y z, ‖a τ y - a τ z‖ ≤ C * ‖y - z‖ := fun τ hτ y z ↦ by
  simpa [Real.norm_eq_abs] using hlip τ hτ y z

/-- Helper deriving global spatial Lipschitz continuity from a uniformly bounded derivative. -/
private lemma abs_lip_of_hasDerivAt_bdd {f f' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ y, HasDerivAt f (f' y) y) (hbdd : ∀ y, |f' y| ≤ C) :
    ∀ y z, |f y - f z| ≤ C * |y - z| := fun y z ↦ by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hderiv w).hasDerivWithinAt)
      (fun w _ ↦ by rw [Real.norm_eq_abs]; exact hbdd w)
      convex_univ (mem_univ z) (mem_univ y)

/-- **Spacetime Lipschitz bound for `charFlow`**: for $s, t_1, t_2 \in [0, T]$ and
$x_1, x_2 \in \mathbb{R}$,
$|\xi(s; t_2, x_2) - \xi(s; t_1, x_1)| \le e^{C_b T}(|x_2 - x_1| + B_a |t_2 - t_1|)$. -/
theorem abs_charFlow_sub_le {a : ℝ → ℝ → ℝ} {T B_a C_b : ℝ}
    (hBa : 0 ≤ B_a) (hCb : 0 ≤ C_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    {s t₁ t₂ : ℝ} (hs : s ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T)
    (x₁ x₂ : ℝ) :
    |charFlow a T s t₂ x₂ - charFlow a T s t₁ x₁| ≤
      Real.exp (C_b * T) * (|x₂ - x₁| + B_a * |t₂ - t₁|) := by
  have hlip := norm_lip_of_abs_lip ha_lip
  have hcomp : charFlow a T s t₂ x₂ = charFlow a T s t₁ (charFlow a T t₁ t₂ x₂) :=
    (ODE.nonautFlow_comp ht₂ ht₁ hs ha_cont hlip x₂).symm
  rw [hcomp]
  have hdist := ODE.dist_nonautFlow_self_le ht₁ hs ha_cont hlip (charFlow a T t₁ t₂ x₂) x₁
  rw [Real.dist_eq, Real.dist_eq] at hdist
  have hstep : |charFlow a T t₁ t₂ x₂ - x₂| ≤ B_a * |t₂ - t₁| := by
    have hint := ODE.nonautFlow_eq_integral ht₂ ha_cont hlip x₂ ht₁
    have hsub : charFlow a T t₁ t₂ x₂ - x₂ =
        ∫ τ in t₂..t₁, a τ (charFlow a T τ t₂ x₂) := by
      simp only [charFlow_apply]; linarith
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂) (b := t₁)
      (f := fun τ ↦ a τ (charFlow a T τ t₂ x₂)) (C := B_a)
      fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact ha_bdd τ (uIcc_subset_Icc ht₂ ht₁ (uIoc_subset_uIcc hτ)) _
    simpa [Real.norm_eq_abs, abs_sub_comm] using hbd
  have htri : |charFlow a T t₁ t₂ x₂ - x₁| ≤ |x₂ - x₁| + B_a * |t₂ - t₁| := by
    calc |charFlow a T t₁ t₂ x₂ - x₁|
        = |(charFlow a T t₁ t₂ x₂ - x₂) + (x₂ - x₁)| := by ring_nf
      _ ≤ |charFlow a T t₁ t₂ x₂ - x₂| + |x₂ - x₁| := abs_add_le _ _
      _ ≤ |x₂ - x₁| + B_a * |t₂ - t₁| := by linarith
  have hs_dist : |s - t₁| ≤ T := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht₁.1, ht₁.2]
  have hexp : Real.exp (C_b * |s - t₁|) ≤ Real.exp (C_b * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_dist hCb)
  calc |charFlow a T s t₁ (charFlow a T t₁ t₂ x₂) - charFlow a T s t₁ x₁|
      ≤ |charFlow a T t₁ t₂ x₂ - x₁| * Real.exp (C_b * |s - t₁|) := hdist
    _ ≤ (|x₂ - x₁| + B_a * |t₂ - t₁|) * Real.exp (C_b * T) :=
        mul_le_mul htri hexp (Real.exp_pos _).le (by positivity)
    _ = Real.exp (C_b * T) * (|x₂ - x₁| + B_a * |t₂ - t₁|) := mul_comm _ _

/-- **Joint continuity of `charFlow`** in `(s, t, x)` on `[0, T] × [0, T] × ℝ`. -/
theorem continuousOn_charFlow {a : ℝ → ℝ → ℝ} {T B_a C_b : ℝ}
    (hBa : 0 ≤ B_a) (hCb : 0 ≤ C_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ charFlow a T p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
  have hlip := norm_lip_of_abs_lip ha_lip
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  let L : ℝ := B_a + Real.exp (C_b * T) * (1 + B_a) + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, by positivity, fun q hq hdist ↦ ?_⟩
  have hs_d : |q.1 - p.1| < ε / L := by
    have h1 : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
    simpa [Real.dist_eq] using h1.trans_lt hdist
  have ht_d : |q.2.1 - p.2.1| < ε / L := by
    have h1 : dist q.2.1 p.2.1 ≤ dist q p := by
      rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    simpa [Real.dist_eq] using h1.trans_lt hdist
  have hx_d : |q.2.2 - p.2.2| < ε / L := by
    have h1 : dist q.2.2 p.2.2 ≤ dist q p := by
      rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    simpa [Real.dist_eq] using h1.trans_lt hdist
  have h1 : |charFlow a T q.1 q.2.1 q.2.2 - charFlow a T p.1 q.2.1 q.2.2| ≤ B_a * |q.1 - p.1| := by
    have hint1 := ODE.nonautFlow_eq_integral hq.2.1 ha_cont hlip q.2.2 hq.1
    have hint2 := ODE.nonautFlow_eq_integral hq.2.1 ha_cont hlip q.2.2 hp.1
    have hcont_f : ContinuousOn (fun τ ↦ a τ (charFlow a T τ q.2.1 q.2.2)) (Icc 0 T) :=
      ha_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hq.2.1 ha_cont hlip q.2.2))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    have hsub : charFlow a T q.1 q.2.1 q.2.2 - charFlow a T p.1 q.2.1 q.2.2 =
        ∫ τ in p.1..q.1, a τ (charFlow a T τ q.2.1 q.2.2) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_f.mono (uIcc_subset_Icc hq.2.1 hp.1)).intervalIntegrable (μ := volume))
        ((hcont_f.mono (uIcc_subset_Icc hp.1 hq.1)).intervalIntegrable (μ := volume))
      simp only [charFlow_apply] at hint1 hint2 hadj ⊢
      linarith
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := p.1) (b := q.1)
      (f := fun τ ↦ a τ (charFlow a T τ q.2.1 q.2.2)) (C := B_a)
      fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact ha_bdd τ (uIcc_subset_Icc hp.1 hq.1 (uIoc_subset_uIcc hτ)) _
    simpa [Real.norm_eq_abs] using hbd
  have h2 : |charFlow a T p.1 q.2.1 q.2.2 - charFlow a T p.1 p.2.1 p.2.2| ≤
      Real.exp (C_b * T) * (|q.2.2 - p.2.2| + B_a * |q.2.1 - p.2.1|) :=
    abs_charFlow_sub_le hBa hCb ha_cont ha_bdd ha_lip hp.1 hp.2.1 hq.2.1 p.2.2 q.2.2
  rw [Real.dist_eq]
  have htri : |charFlow a T q.1 q.2.1 q.2.2 - charFlow a T p.1 p.2.1 p.2.2| ≤
      B_a * |q.1 - p.1| + Real.exp (C_b * T) * (|q.2.2 - p.2.2| + B_a * |q.2.1 - p.2.1|) := by
    calc |charFlow a T q.1 q.2.1 q.2.2 - charFlow a T p.1 p.2.1 p.2.2|
        = |(charFlow a T q.1 q.2.1 q.2.2 - charFlow a T p.1 q.2.1 q.2.2) +
            (charFlow a T p.1 q.2.1 q.2.2 - charFlow a T p.1 p.2.1 p.2.2)| := by ring_nf
      _ ≤ |charFlow a T q.1 q.2.1 q.2.2 - charFlow a T p.1 q.2.1 q.2.2| +
            |charFlow a T p.1 q.2.1 q.2.2 - charFlow a T p.1 p.2.1 p.2.2| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hle : B_a * |q.1 - p.1| + Real.exp (C_b * T) * (|q.2.2 - p.2.2| + B_a * |q.2.1 - p.2.1|) ≤
      (B_a + Real.exp (C_b * T) * (1 + B_a)) * (ε / L) := by
    have h1' : B_a * |q.1 - p.1| ≤ B_a * (ε / L) :=
      mul_le_mul_of_nonneg_left hs_d.le hBa
    have h2' : |q.2.2 - p.2.2| + B_a * |q.2.1 - p.2.1| ≤ (1 + B_a) * (ε / L) := by
      have : B_a * |q.2.1 - p.2.1| ≤ B_a * (ε / L) :=
        mul_le_mul_of_nonneg_left ht_d.le hBa
      linarith
    have h3' := mul_le_mul_of_nonneg_left h2' (Real.exp_pos (C_b * T)).le
    linarith
  have hlt : (B_a + Real.exp (C_b * T) * (1 + B_a)) * (ε / L) < L * (ε / L) :=
    mul_lt_mul_of_pos_right (by dsimp [L]; linarith) (by positivity)
  rw [mul_div_cancel₀ ε hL_pos.ne'] at hlt
  linarith

/-- **Two-field perturbation bound for `charFlow`**: if $|a_1(\tau, y) - a_2(\tau, y)| \le d(\tau)$
with $d \ge 0$ continuous on $[0, T]$, then for $0 \le s \le t \le T$,
$|\xi_1(s; t, x) - \xi_2(s; t, x)| \le e^{C_b (t - s)} \int_s^t d(\tau)\,d\tau$. -/
theorem abs_charFlow_field_sub_le {a₁ a₂ : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T C_b C₂ : ℝ}
    (hCb : 0 ≤ C_b)
    (ha₁_cont : ContinuousOn (uncurry a₁) (Icc 0 T ×ˢ univ))
    (ha₁_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a₁ τ y - a₁ τ z| ≤ C_b * |y - z|)
    (ha₂_cont : ContinuousOn (uncurry a₂) (Icc 0 T ×ˢ univ))
    (ha₂_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a₂ τ y - a₂ τ z| ≤ C₂ * |y - z|)
    (hd_cont : ContinuousOn d (Icc 0 T))
    (hd_nn : ∀ τ ∈ Icc 0 T, 0 ≤ d τ)
    (hdiff : ∀ τ ∈ Icc 0 T, ∀ y, |a₁ τ y - a₂ τ y| ≤ d τ)
    {s t : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) (x : ℝ) :
    |charFlow a₁ T s t x - charFlow a₂ T s t x| ≤
      Real.exp (C_b * (t - s)) * ∫ τ in s..t, d τ := by
  have hlip₁ := norm_lip_of_abs_lip ha₁_lip
  have hlip₂ := norm_lip_of_abs_lip ha₂_lip
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  let ξ₁ : ℝ → ℝ := fun τ ↦ charFlow a₁ T τ t x
  let ξ₂ : ℝ → ℝ := fun τ ↦ charFlow a₂ T τ t x
  have hξ₁_cont : ContinuousOn ξ₁ (Icc 0 T) := ODE.continuousOn_nonautFlow ht ha₁_cont hlip₁ x
  have hξ₂_cont : ContinuousOn ξ₂ (Icc 0 T) := ODE.continuousOn_nonautFlow ht ha₂_cont hlip₂ x
  let g : ℝ → ℝ := fun r ↦ |ξ₁ (t - r) - ξ₂ (t - r)|
  have hg_cont : ContinuousOn g (Icc 0 (t - s)) := by
    have hsub_maps : MapsTo (fun r ↦ t - r) (Icc 0 (t - s)) (Icc 0 T) := fun r hr ↦
      ⟨by linarith [hs.1, hr.2], by linarith [ht.2, hr.1]⟩
    exact ((hξ₁_cont.comp (continuous_const.sub continuous_id).continuousOn hsub_maps).sub
      (hξ₂_cont.comp (continuous_const.sub continuous_id).continuousOn hsub_maps)).abs
  have hA : ∀ r ∈ Icc 0 (t - s),
      g r ≤ (∫ τ in s..t, d τ) + C_b * ∫ ρ in (0 : ℝ)..r, g ρ := by
    intro r hr
    have htr_mem : t - r ∈ Icc 0 T := ⟨by linarith [hs.1, hr.2], by linarith [ht.2, hr.1]⟩
    have htr_le : t - r ≤ t := by linarith [hr.1]
    have h1 := ODE.nonautFlow_eq_integral ht ha₁_cont hlip₁ x htr_mem
    have h2 := ODE.nonautFlow_eq_integral ht ha₂_cont hlip₂ x htr_mem
    have hf1_cont : ContinuousOn (fun τ ↦ a₁ τ (ξ₁ τ)) (Icc 0 T) :=
      ha₁_cont.comp (continuousOn_id.prodMk hξ₁_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    have hf2_cont : ContinuousOn (fun τ ↦ a₂ τ (ξ₂ τ)) (Icc 0 T) :=
      ha₂_cont.comp (continuousOn_id.prodMk hξ₂_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    have hsub_eq : ξ₁ (t - r) - ξ₂ (t - r) =
        -(∫ τ in (t - r)..t, (a₁ τ (ξ₁ τ) - a₂ τ (ξ₂ τ))) := by
      have hint1 := (hf1_cont.mono (uIcc_subset_Icc ht htr_mem)).intervalIntegrable (μ := volume)
      have hint2 := (hf2_cont.mono (uIcc_subset_Icc ht htr_mem)).intervalIntegrable (μ := volume)
      rw [← intervalIntegral.integral_symm, intervalIntegral.integral_sub hint1 hint2]
      simp only [ξ₁, ξ₂, charFlow_apply] at h1 h2 ⊢
      linarith
    have hbd_int : ContinuousOn (fun τ ↦ d τ + C_b * |ξ₁ τ - ξ₂ τ|) (Icc 0 T) :=
      hd_cont.add (continuousOn_const.mul (hξ₁_cont.sub hξ₂_cont).abs)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (a := t - r) (b := t) htr_le
      (Filter.Eventually.of_forall fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Icc 0 T := ⟨by linarith [htr_mem.1, hτ.1], hτ.2.trans ht.2⟩
        rw [Real.norm_eq_abs]
        calc |a₁ τ (ξ₁ τ) - a₂ τ (ξ₂ τ)|
            = |(a₁ τ (ξ₁ τ) - a₁ τ (ξ₂ τ)) + (a₁ τ (ξ₂ τ) - a₂ τ (ξ₂ τ))| := by ring_nf
          _ ≤ |a₁ τ (ξ₁ τ) - a₁ τ (ξ₂ τ)| + |a₁ τ (ξ₂ τ) - a₂ τ (ξ₂ τ)| := abs_add_le _ _
          _ ≤ C_b * |ξ₁ τ - ξ₂ τ| + d τ :=
              add_le_add (ha₁_lip τ hτ_Icc _ _) (hdiff τ hτ_Icc _)
          _ = d τ + C_b * |ξ₁ τ - ξ₂ τ| := add_comm _ _)
      ((hbd_int.mono (uIcc_subset_Icc htr_mem ht)).intervalIntegrable (μ := volume))
    rw [Real.norm_eq_abs] at hnorm
    have hsplit_int : ∫ τ in (t - r)..t, (d τ + C_b * |ξ₁ τ - ξ₂ τ|) =
        (∫ τ in (t - r)..t, d τ) + C_b * ∫ τ in (t - r)..t, |ξ₁ τ - ξ₂ τ| := by
      have hmul_int : IntervalIntegrable (fun τ ↦ C_b * |ξ₁ τ - ξ₂ τ|) volume (t - r) t :=
        ((continuousOn_const.mul (hξ₁_cont.sub hξ₂_cont).abs).mono
          (uIcc_subset_Icc htr_mem ht)).intervalIntegrable (μ := volume)
      rw [intervalIntegral.integral_add
        ((hd_cont.mono (uIcc_subset_Icc htr_mem ht)).intervalIntegrable (μ := volume))
        hmul_int,
        intervalIntegral.integral_const_mul]
    have hd_mono : ∫ τ in (t - r)..t, d τ ≤ ∫ τ in s..t, d τ := by
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals (a := s) (b := t - r) (c := t)
        ((hd_cont.mono (uIcc_subset_Icc hs_Icc htr_mem)).intervalIntegrable (μ := volume))
        ((hd_cont.mono (uIcc_subset_Icc htr_mem ht)).intervalIntegrable (μ := volume))
      have hnn : 0 ≤ ∫ τ in s..(t - r), d τ :=
        intervalIntegral.integral_nonneg (by linarith [hr.2]) fun τ hτ ↦
          hd_nn τ ⟨hs.1.trans hτ.1, hτ.2.trans htr_mem.2⟩
      linarith
    have hcomp_int : ∫ τ in (t - r)..t, |ξ₁ τ - ξ₂ τ| = ∫ ρ in (0 : ℝ)..r, g ρ := by
      have h := intervalIntegral.integral_comp_sub_left (fun τ ↦ |ξ₁ τ - ξ₂ τ|) t (a := 0) (b := r)
      simpa [g] using h.symm
    calc g r = |-(∫ τ in (t - r)..t, (a₁ τ (ξ₁ τ) - a₂ τ (ξ₂ τ)))| := by
          simp only [g, hsub_eq]
      _ = |∫ τ in (t - r)..t, (a₁ τ (ξ₁ τ) - a₂ τ (ξ₂ τ))| := abs_neg _
      _ ≤ ∫ τ in (t - r)..t, (d τ + C_b * |ξ₁ τ - ξ₂ τ|) := hnorm
      _ = (∫ τ in (t - r)..t, d τ) + C_b * ∫ ρ in (0 : ℝ)..r, g ρ := by
          rw [hsplit_int, hcomp_int]
      _ ≤ (∫ τ in s..t, d τ) + C_b * ∫ ρ in (0 : ℝ)..r, g ρ := by linarith
  have hgr := integral_gronwall_le hts hCb hg_cont hA (t - s) ⟨hts, le_rfl⟩
  simpa only [g, ξ₁, ξ₂, sub_sub_cancel, mul_comm] using hgr

/-- Helper: Taylor remainder bound for a $C^{1,1}$ function of one real variable. -/
private lemma abs_sub_linear_le {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hderiv : ∀ y, HasDerivAt f (f' y) y)
    (hlip : ∀ y z, |f' y - f' z| ≤ L * |y - z|) (y z : ℝ) :
    |f y - f z - f' z * (y - z)| ≤ L * |y - z| ^ 2 := by
  rcases eq_or_ne y z with rfl | hne
  · simp
  · have hslope := abs_slope_sub_deriv_le hL (fun w ↦ (hderiv w).differentiableAt)
      (fun u v ↦ by simpa only [(hderiv u).deriv, (hderiv v).deriv] using hlip v u)
      z (sub_ne_zero.mpr hne)
    rw [add_sub_cancel, (hderiv z).deriv] at hslope
    have hmul := mul_le_mul_of_nonneg_right hslope (abs_nonneg (y - z))
    have hrew : |(f y - f z) / (y - z) - f' z| * |y - z| = |f y - f z - f' z * (y - z)| := by
      rw [← abs_mul]
      congr 1
      field_simp [sub_ne_zero.mpr hne]
    rw [hrew] at hmul
    linarith [show L * |y - z| * |y - z| = L * |y - z| ^ 2 by ring]

/-- **Exact spatial derivative of `charFlow`**: under `C^{1,1}` spatial regularity of `a` with
spatial derivative `b`, for all $s, t \in [0, T]$ and $x \in \mathbb{R}$,
$\partial_x \xi(s; t, x) = \exp\bigl(\int_t^s b(\tau, \xi(\tau; t, x))\,d\tau\bigr)$. -/
theorem hasDerivAt_charFlow_space {a b : ℝ → ℝ → ℝ} {T C_b L_b : ℝ}
    (hT : 0 ≤ T) (hCb : 0 ≤ C_b) (hLb : 0 ≤ L_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (a τ) (b τ y) y)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ L_b * |y - z|)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ charFlow a T s t y) (charJacobianAt a b T s t x) x := by
  have ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (ha_deriv τ hτ) (hb_bdd τ hτ)
  have hlip := norm_lip_of_abs_lip ha_lip
  let ξ : ℝ → ℝ → ℝ := fun y r ↦ charFlow a T r t y
  have hξ_cont : ∀ y, ContinuousOn (ξ y) (Icc 0 T) := fun y ↦
    ODE.continuousOn_nonautFlow ht ha_cont hlip y
  let g : ℝ → ℝ := fun τ ↦ b (projIcc 0 T hT τ) (ξ x (projIcc 0 T hT τ))
  have hg_cont : Continuous g :=
    (hb_cont.comp (continuousOn_id.prodMk (hξ_cont x)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      fun τ ↦ (projIcc 0 T hT τ).2
  let J : ℝ → ℝ := fun r ↦ Real.exp (∫ τ in t..r, g τ)
  have hJ_eq : ∀ r ∈ Icc 0 T, J r = charJacobianAt a b T r t x := fun r hr ↦ by
    simp only [J, charJacobianAt_apply]
    congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [g, ξ, projIcc_of_mem hT (uIcc_subset_Icc ht hr hτ)]
  have hJ_int : ∀ r ∈ Icc 0 T, J r = 1 + ∫ τ in t..r, b τ (ξ x τ) * J τ := by
    intro r hr
    have hderiv_J : ∀ τ ∈ uIcc t r, HasDerivAt J (g τ * J τ) τ := fun τ _ ↦ by
      have hp := (hg_cont.integral_hasStrictDerivAt t τ).hasDerivAt
      simpa [J, mul_comm] using hp.exp
    have hcont_gJ : Continuous (fun τ ↦ g τ * J τ) :=
      hg_cont.mul (continuous_exp.comp
        (intervalIntegral.continuous_primitive (fun c d ↦ hg_cont.intervalIntegrable c d) t))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_J
      (hcont_gJ.intervalIntegrable t r)
    have hJt : J t = 1 := by simp [J]
    have hcongr : ∫ τ in t..r, g τ * J τ = ∫ τ in t..r, b τ (ξ x τ) * J τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        simp only [g, projIcc_of_mem hT (uIcc_subset_Icc ht hr hτ)]
    rw [hJt, hcongr] at hftc
    linarith
  have hrem_bound : ∀ h : ℝ,
      |ξ (x + h) s - ξ x s - h * charJacobianAt a b T s t x| ≤
        L_b * Real.exp (2 * C_b * T) * T * h ^ 2 * Real.exp (C_b * T) := by
    intro h
    let R : ℝ → ℝ := fun r ↦ ξ (x + h) r - ξ x r - h * J r
    have hR_cont : ContinuousOn R (Icc 0 T) :=
      ((hξ_cont (x + h)).sub (hξ_cont x)).sub
        (continuousOn_const.mul (continuous_exp.comp
          (intervalIntegral.continuous_primitive
            (fun c d ↦ hg_cont.intervalIntegrable c d) t)).continuousOn)
    have hR_int : ∀ r ∈ Icc 0 T,
        R r = ∫ τ in t..r, (a τ (ξ (x + h) τ) - a τ (ξ x τ) - b τ (ξ x τ) * (ξ (x + h) τ - ξ x τ) +
          b τ (ξ x τ) * R τ) := by
      intro r hr
      have h1 := ODE.nonautFlow_eq_integral ht ha_cont hlip (x + h) hr
      have h2 := ODE.nonautFlow_eq_integral ht ha_cont hlip x hr
      have h3 := hJ_int r hr
      have hc1 : ContinuousOn (fun τ ↦ a τ (ξ (x + h) τ)) (Icc 0 T) :=
        ha_cont.comp (continuousOn_id.prodMk (hξ_cont (x + h))) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
      have hc2 : ContinuousOn (fun τ ↦ a τ (ξ x τ)) (Icc 0 T) :=
        ha_cont.comp (continuousOn_id.prodMk (hξ_cont x)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
      have hc3 : ContinuousOn (fun τ ↦ b τ (ξ x τ) * J τ) (Icc 0 T) :=
        (hb_cont.comp (continuousOn_id.prodMk (hξ_cont x)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
          (continuous_exp.comp (intervalIntegral.continuous_primitive
            (fun c d ↦ hg_cont.intervalIntegrable c d) t)).continuousOn
      have hi1 := (hc1.mono (uIcc_subset_Icc ht hr)).intervalIntegrable (μ := volume)
      have hi2 := (hc2.mono (uIcc_subset_Icc ht hr)).intervalIntegrable (μ := volume)
      have hi3 := (hc3.mono (uIcc_subset_Icc ht hr)).intervalIntegrable (μ := volume)
      have hcomb : (∫ τ in t..r, a τ (ξ (x + h) τ)) - (∫ τ in t..r, a τ (ξ x τ)) -
          h * (∫ τ in t..r, b τ (ξ x τ) * J τ) =
          ∫ τ in t..r, (a τ (ξ (x + h) τ) - a τ (ξ x τ) - b τ (ξ x τ) * (ξ (x + h) τ - ξ x τ) +
            b τ (ξ x τ) * R τ) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2,
          ← intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul h)]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp only [R]; ring
      dsimp only [R] at hcomb ⊢
      simp only [ξ, charFlow_apply] at h1 h2 h3 hcomb ⊢
      rw [h1, h2, h3, ← hcomb]
      ring
    have hpt_bd : ∀ τ ∈ Icc 0 T,
        |a τ (ξ (x + h) τ) - a τ (ξ x τ) - b τ (ξ x τ) * (ξ (x + h) τ - ξ x τ) +
          b τ (ξ x τ) * R τ| ≤
        L_b * Real.exp (2 * C_b * T) * h ^ 2 + C_b * |R τ| := by
      intro τ hτ
      have hdist_τ := ODE.dist_nonautFlow_self_le ht hτ ha_cont hlip (x + h) x
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hdist_τ
      have hτt : |τ - t| ≤ T := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, ht.1, ht.2]
      have hξ_bd : |ξ (x + h) τ - ξ x τ| ≤ |h| * Real.exp (C_b * T) :=
        hdist_τ.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτt hCb)) (abs_nonneg h))
      have htay : |a τ (ξ (x + h) τ) - a τ (ξ x τ) - b τ (ξ x τ) * (ξ (x + h) τ - ξ x τ)| ≤
          L_b * Real.exp (2 * C_b * T) * h ^ 2 := by
        calc _ ≤ L_b * |ξ (x + h) τ - ξ x τ| ^ 2 :=
              abs_sub_linear_le hLb (ha_deriv τ hτ) (hb_lip τ hτ) _ _
          _ ≤ L_b * (|h| * Real.exp (C_b * T)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hξ_bd 2) hLb
          _ = L_b * Real.exp (2 * C_b * T) * h ^ 2 := by
              rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
              rw [show ((2 : ℕ) : ℝ) * (C_b * T) = 2 * C_b * T by push_cast; ring]
              ring
      have hlin : |b τ (ξ x τ) * R τ| ≤ C_b * |R τ| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb_bdd τ hτ _) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add htay hlin)
    let A : ℝ := L_b * Real.exp (2 * C_b * T) * T * h ^ 2
    have hA_nn : 0 ≤ A := by positivity
    rw [← hJ_eq s hs]
    rcases le_total t s with hts | hst
    · have hlen : 0 ≤ s - t := sub_nonneg.mpr hts
      let φ : ℝ → ℝ := fun r ↦ |R (t + r)|
      have hadd_cont : ContinuousOn (fun r : ℝ ↦ t + r) (Icc 0 (s - t)) :=
        (continuous_const.add continuous_id).continuousOn
      have hφ_cont : ContinuousOn φ (Icc 0 (s - t)) :=
        (hR_cont.comp hadd_cont
          fun r hr ↦ ⟨by linarith [ht.1, hr.1], by linarith [hs.2, hr.2]⟩).abs
      have hφ_le : ∀ r ∈ Icc 0 (s - t), φ r ≤ A + C_b * ∫ ρ in (0 : ℝ)..r, φ ρ := by
        intro r hr
        have htr : t + r ∈ Icc 0 T := ⟨by linarith [ht.1, hr.1], by linarith [hs.2, hr.2]⟩
        have hbd_c : ContinuousOn (fun τ ↦ L_b * Real.exp (2 * C_b * T) * h ^ 2 + C_b * |R τ|)
            (Icc 0 T) := continuousOn_const.add (continuousOn_const.mul hR_cont.abs)
        have hn := intervalIntegral.norm_integral_le_of_norm_le (a := t) (b := t + r)
          (by linarith [hr.1])
          (Filter.Eventually.of_forall fun τ hτ ↦ by
            rw [Real.norm_eq_abs]
            exact hpt_bd τ ⟨by linarith [ht.1, hτ.1], hτ.2.trans htr.2⟩)
          ((hbd_c.mono (uIcc_subset_Icc ht htr)).intervalIntegrable (μ := volume))
        have hc_int : IntervalIntegrable
            (fun _ : ℝ ↦ L_b * Real.exp (2 * C_b * T) * h ^ 2) volume t (t + r) :=
          continuousOn_const.intervalIntegrable
        have hR_int_mul : IntervalIntegrable (fun τ ↦ C_b * |R τ|) volume t (t + r) :=
          ((continuousOn_const.mul hR_cont.abs).mono
            (uIcc_subset_Icc ht htr)).intervalIntegrable (μ := volume)
        rw [Real.norm_eq_abs, ← hR_int (t + r) htr, intervalIntegral.integral_add hc_int hR_int_mul,
          intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
          intervalIntegral.integral_const_mul] at hn
        have hshift : ∫ τ in t..(t + r), |R τ| = ∫ ρ in (0 : ℝ)..r, φ ρ := by
          simpa [φ, add_comm] using
            (intervalIntegral.integral_comp_add_left (fun τ ↦ |R τ|) t (a := 0) (b := r)).symm
        rw [hshift] at hn
        have hrT : r ≤ T := by linarith [hr.2, hs.2, ht.1]
        have h1 : r * (L_b * Real.exp (2 * C_b * T) * h ^ 2) ≤ A := by
          dsimp [A]
          have := mul_le_mul_of_nonneg_right hrT (show 0 ≤
            L_b * Real.exp (2 * C_b * T) * h ^ 2 by positivity)
          linarith
        exact hn.trans (by linarith)
      have hgr := integral_gronwall_le hlen hCb hφ_cont hφ_le (s - t) ⟨hlen, le_rfl⟩
      have hstT : s - t ≤ T := by linarith [hs.2, ht.1]
      simpa [φ, R, A] using hgr.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstT hCb)) hA_nn)
    · have hlen : 0 ≤ t - s := sub_nonneg.mpr hst
      let φ : ℝ → ℝ := fun r ↦ |R (t - r)|
      have hsub_cont : ContinuousOn (fun r : ℝ ↦ t - r) (Icc 0 (t - s)) :=
        (continuous_const.sub continuous_id).continuousOn
      have hφ_cont : ContinuousOn φ (Icc 0 (t - s)) :=
        (hR_cont.comp hsub_cont
          fun r hr ↦ ⟨by linarith [hs.1, hr.2], by linarith [ht.2, hr.1]⟩).abs
      have hφ_le : ∀ r ∈ Icc 0 (t - s), φ r ≤ A + C_b * ∫ ρ in (0 : ℝ)..r, φ ρ := by
        intro r hr
        have htr : t - r ∈ Icc 0 T := ⟨by linarith [hs.1, hr.2], by linarith [ht.2, hr.1]⟩
        have hbd_c : ContinuousOn (fun τ ↦ L_b * Real.exp (2 * C_b * T) * h ^ 2 + C_b * |R τ|)
            (Icc 0 T) := continuousOn_const.add (continuousOn_const.mul hR_cont.abs)
        have hn := intervalIntegral.norm_integral_le_of_norm_le (a := t - r) (b := t)
          (by linarith [hr.1])
          (Filter.Eventually.of_forall fun τ hτ ↦ by
            rw [Real.norm_eq_abs]
            exact hpt_bd τ ⟨by linarith [htr.1, hτ.1], hτ.2.trans ht.2⟩)
          ((hbd_c.mono (uIcc_subset_Icc htr ht)).intervalIntegrable (μ := volume))
        rw [Real.norm_eq_abs] at hn
        have hsym : |R (t - r)| = |∫ τ in (t - r)..t,
            (a τ (ξ (x + h) τ) - a τ (ξ x τ) - b τ (ξ x τ) * (ξ (x + h) τ - ξ x τ) +
              b τ (ξ x τ) * R τ)| := by
          rw [hR_int (t - r) htr, intervalIntegral.integral_symm, abs_neg]
        have hc_int : IntervalIntegrable
            (fun _ : ℝ ↦ L_b * Real.exp (2 * C_b * T) * h ^ 2) volume (t - r) t :=
          continuousOn_const.intervalIntegrable
        have hR_int_mul : IntervalIntegrable (fun τ ↦ C_b * |R τ|) volume (t - r) t :=
          ((continuousOn_const.mul hR_cont.abs).mono
            (uIcc_subset_Icc htr ht)).intervalIntegrable (μ := volume)
        rw [← hsym, intervalIntegral.integral_add hc_int hR_int_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel,
          intervalIntegral.integral_const_mul] at hn
        have hshift : ∫ τ in (t - r)..t, |R τ| = ∫ ρ in (0 : ℝ)..r, φ ρ := by
          simpa [φ] using
            (intervalIntegral.integral_comp_sub_left (fun τ ↦ |R τ|) t (a := 0) (b := r)).symm
        rw [hshift] at hn
        have hrT : r ≤ T := by linarith [hr.2, ht.2, hs.1]
        have h1 : r * (L_b * Real.exp (2 * C_b * T) * h ^ 2) ≤ A := by
          dsimp [A]
          have := mul_le_mul_of_nonneg_right hrT (show 0 ≤
            L_b * Real.exp (2 * C_b * T) * h ^ 2 by positivity)
          linarith
        exact hn.trans (by linarith)
      have hgr := integral_gronwall_le hlen hCb hφ_cont hφ_le (t - s) ⟨hlen, le_rfl⟩
      have htsT : t - s ≤ T := by linarith [ht.2, hs.1]
      simpa [φ, R, A] using hgr.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htsT hCb)) hA_nn)
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := L_b * Real.exp (2 * C_b * T) * T * Real.exp (C_b * T) + 1
  have hK_pos : 0 < K := by positivity
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < ε / K :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using continuous_abs.tendsto (0 : ℝ))).eventually (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hsmall] with h (hh : h ≠ 0) hlt
  rw [Real.dist_eq, smul_eq_mul]
  have hdiv : |h⁻¹ * (ξ (x + h) s - ξ x s) - charJacobianAt a b T s t x| =
      |ξ (x + h) s - ξ x s - h * charJacobianAt a b T s t x| / |h| := by
    rw [← abs_div]
    congr 1
    field_simp [hh]
  rw [show charFlow a T s t (x + h) = ξ (x + h) s from rfl,
    show charFlow a T s t x = ξ x s from rfl, hdiv]
  calc |ξ (x + h) s - ξ x s - h * charJacobianAt a b T s t x| / |h|
      ≤ (L_b * Real.exp (2 * C_b * T) * T * h ^ 2 * Real.exp (C_b * T)) / |h| :=
        div_le_div_of_nonneg_right (hrem_bound h) (abs_nonneg h)
    _ = L_b * Real.exp (2 * C_b * T) * T * Real.exp (C_b * T) * |h| := by
        rw [← sq_abs h]; field_simp [abs_ne_zero.mpr hh]
    _ ≤ K * |h| := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg h)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

end ConservationLaw

end
