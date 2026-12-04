module

public import PaperLib.InformationTheory.Divergence.AlphaDivergence.Basic
public import PaperLib.InformationTheory.Renyi.NegativeDivergence

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Unnormalized Alpha-Divergence and Variational Equivalence

This module develops the scalar $\alpha$-divergence generator `InformationTheory.alphaDivGen`,
its extended-real perspective extension `InformationTheory.alphaDivPersp`, the unnormalized
$\alpha$-divergence `InformationTheory.unnormAlphaDiv` for nonnegative measurable densities
$(q, p)$ on $(Y, \nu)$, and the Amari–Rényi divergence `InformationTheory.amariRenyiDiv`
across all real orders $\alpha \in \mathbb{R}$.

## Main declarations

* `InformationTheory.alphaDivGen`, `InformationTheory.strictConvexOn_alphaDivGen`,
  `InformationTheory.sub_one_div_le_alphaDivGen`,
  `InformationTheory.alphaDivGen_le_log_div_sub_one`: scalar Csiszár generator and bounds.
* `InformationTheory.alphaDivPersp`, `InformationTheory.alphaDivPerspReal`,
  `InformationTheory.measurable_alphaDivPersp`, `InformationTheory.sub_div_le_alphaDivPersp`:
  lower semicontinuous perspective $(q, p) \mapsto p f_\alpha(q/p)$ in $[-\infty, +\infty]$.
* `InformationTheory.unnormAlphaDiv`, `InformationTheory.unnormAlphaDivReal`,
  `InformationTheory.unnormAlphaDiv_ne_bot`, `InformationTheory.unnormAlphaDiv_lt_top_of_Ioo`,
  `InformationTheory.unnormAlphaDiv_nonneg`: unnormalized $\alpha$-divergence and properties.
* `InformationTheory.unnormAlphaDiv_zero_normalized`,
  `InformationTheory.unnormAlphaDiv_one_normalized`,
  `InformationTheory.unnormAlphaDiv_normalized_of_ne`,
  `InformationTheory.unnormAlphaDiv_normalized`,
  `InformationTheory.unnormAlphaDiv_normalized_le_iff`: affine normalization equivalence.
* `InformationTheory.unnormAlphaDiv_zero_eq_klDiv`,
  `InformationTheory.unnormAlphaDiv_one_eq_klDiv`,
  `InformationTheory.unnormAlphaDiv_eq_deltaDiv`, `InformationTheory.unnormAlphaDiv_eq_fDiv`:
  exact bridges to `klDiv`, `deltaDiv`, and `fDiv`.
* `InformationTheory.amariRenyiDiv`, `InformationTheory.amariRenyiDiv_nonneg`,
  `InformationTheory.amariRenyiDiv_eq_zero_iff`: full-order Amari–Rényi divergence.
* `InformationTheory.exists_bool_unnormAlphaDiv_witness`: finite and $\infty$-boundary witnesses.
-/

public section

open Filter MeasureTheory PaperLib.InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Scalar generator `alphaDivGen` -/

section Generator

/-- Scalar generator $f_\alpha(u)$ for the unnormalized $\alpha$-divergence, defined on
$u \in (0, \infty)$ by $-\log u$ at $\alpha = 0$, $u \log u$ at $\alpha = 1$, and
$(u^\alpha - 1) / (\alpha (\alpha - 1))$ otherwise. -/
noncomputable def alphaDivGen (α u : ℝ) : ℝ :=
  if α = 0 then -Real.log u else if α = 1 then u * Real.log u else (u ^ α - 1) / (α * (α - 1))

/-- Definitional unfolding of `alphaDivGen`. -/
theorem alphaDivGen_def (α u : ℝ) :
    alphaDivGen α u =
      if α = 0 then -Real.log u
      else if α = 1 then u * Real.log u
      else (u ^ α - 1) / (α * (α - 1)) := by rfl

/-- Evaluation of `alphaDivGen` at order $\alpha = 0$. -/
@[simp, grind =]
theorem alphaDivGen_zero (u : ℝ) : alphaDivGen 0 u = -Real.log u := by simp [alphaDivGen_def]

/-- Evaluation of `alphaDivGen` at order $\alpha = 1$. -/
@[simp, grind =]
theorem alphaDivGen_one (u : ℝ) : alphaDivGen 1 u = u * Real.log u := by simp [alphaDivGen_def]

/-- Evaluation of `alphaDivGen` away from $\alpha \in \{0, 1\}$. -/
theorem alphaDivGen_of_ne {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (u : ℝ) :
    alphaDivGen α u = (u ^ α - 1) / (α * (α - 1)) := by
  rw [alphaDivGen_def, ite_eq_right hα₀, ite_eq_right hα₁]

/-- Normalization of `alphaDivGen α` at $u = 1$ for every order $\alpha \in \mathbb{R}$. -/
@[simp, grind =]
theorem alphaDivGen_one_pt (α : ℝ) : alphaDivGen α 1 = 0 := by
  by_cases h0 : α = 0
  · subst h0; simp
  by_cases h1 : α = 1
  · subst h1; simp
  rw [alphaDivGen_of_ne h0 h1, Real.one_rpow, sub_self, zero_div]

/-- Relation between `alphaDivGen` and `deltaGen` away from $\alpha \in \{0, 1\}$:
$f_\alpha(u) = \delta_\alpha(u) + \frac{u - 1}{\alpha - 1}$. -/
theorem alphaDivGen_eq_deltaGen_add {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (u : ℝ) :
    alphaDivGen α u = deltaGen α u + (u - 1) / (α - 1) := by
  rw [alphaDivGen_of_ne hα₀ hα₁, deltaGen_def]
  field_simp [hα₀, sub_ne_zero.2 hα₁, sub_ne_zero.2 hα₁.symm]; ring

/-- Derivative of `alphaDivGen 0` at any $u \ne 0$. -/
theorem hasDerivAt_alphaDivGen_zero {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (alphaDivGen 0) (-u⁻¹) u := by
  rw [show alphaDivGen 0 = fun t ↦ -Real.log t from funext alphaDivGen_zero]
  exact (Real.hasDerivAt_log hu).neg

/-- Derivative of `alphaDivGen 1` at any $u \ne 0$. -/
theorem hasDerivAt_alphaDivGen_one {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (alphaDivGen 1) (Real.log u + 1) u := by
  rw [show alphaDivGen 1 = fun t ↦ t * Real.log t from funext alphaDivGen_one]
  exact Real.hasDerivAt_mul_log hu

/-- Derivative of `alphaDivGen α` away from $\alpha \in \{0, 1\}$ at any $u \ne 0$. -/
theorem hasDerivAt_alphaDivGen_of_ne {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (alphaDivGen α) (u ^ (α - 1) / (α - 1)) u := by
  rw [show alphaDivGen α = fun t ↦ (t ^ α - 1) / (α * (α - 1)) from
    funext (alphaDivGen_of_ne hα₀ hα₁)]
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ α - 1) (α * u ^ (α - 1)) u := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hu)).sub_const 1
  convert hr.div_const (α * (α - 1)) using 1; field_simp [hα₀, sub_ne_zero.2 hα₁]

/-- Continuity of `alphaDivGen α` on $(0, \infty)$ for every $\alpha \in \mathbb{R}$. -/
theorem continuousOn_alphaDivGen (α : ℝ) : ContinuousOn (alphaDivGen α) (Set.Ioi 0) := by
  by_cases h0 : α = 0
  · subst h0; rw [show alphaDivGen 0 = fun t ↦ -Real.log t from funext alphaDivGen_zero]
    exact (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx).neg
  by_cases h1 : α = 1
  · subst h1; rw [show alphaDivGen 1 = fun t ↦ t * Real.log t from funext alphaDivGen_one]
    exact Real.continuous_mul_log.continuousOn
  rw [show alphaDivGen α = fun t ↦ (t ^ α - 1) / (α * (α - 1)) from
    funext (alphaDivGen_of_ne h0 h1)]
  exact ContinuousOn.div_const (ContinuousOn.sub (fun x hx ↦
    (Real.continuousAt_rpow_const x α (Or.inl (ne_of_gt hx))).continuousWithinAt)
    continuousOn_const) _

/-- Strict convexity of `alphaDivGen α` on $(0, \infty)$ for every $\alpha \in \mathbb{R}$. -/
theorem strictConvexOn_alphaDivGen (α : ℝ) : StrictConvexOn ℝ (Set.Ioi 0) (alphaDivGen α) := by
  by_cases h0 : α = 0
  · subst h0; rw [show alphaDivGen 0 = fun t ↦ -Real.log t from funext alphaDivGen_zero]
    exact strictConcaveOn_log_Ioi.neg
  by_cases h1 : α = 1
  · subst h1; rw [show alphaDivGen 1 = fun t ↦ t * Real.log t from funext alphaDivGen_one]
    exact Real.strictConvexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (continuousOn_alphaDivGen α) ?_
  rw [interior_Ioi]; intro x hx y hy hxy
  rw [(hasDerivAt_alphaDivGen_of_ne h0 h1 (ne_of_gt hx)).deriv,
    (hasDerivAt_alphaDivGen_of_ne h0 h1 (ne_of_gt hy)).deriv, div_eq_mul_inv, div_eq_mul_inv]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact mul_lt_mul_of_neg_right (Real.rpow_lt_rpow_of_neg hx hxy (sub_neg.2 hlt))
      (inv_lt_zero.2 (sub_neg.2 hlt))
  · exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (le_of_lt hx) hxy (sub_pos.2 hgt))
      (inv_pos.2 (sub_pos.2 hgt))

/-- Convexity of `alphaDivGen α` on $(0, \infty)$ for every $\alpha \in \mathbb{R}$. -/
theorem convexOn_alphaDivGen (α : ℝ) : ConvexOn ℝ (Set.Ioi 0) (alphaDivGen α) :=
  (strictConvexOn_alphaDivGen α).convexOn

/-- Tangent lower bound on `alphaDivGen α` at $u = 1$ for $\alpha \ne 1$ and $u > 0$:
$(u - 1) / (\alpha - 1) \le f_\alpha(u)$. -/
theorem sub_one_div_le_alphaDivGen {α u : ℝ} (hα : α ≠ 1) (hu : 0 < u) :
    (u - 1) / (α - 1) ≤ alphaDivGen α u := by
  let g : ℝ → ℝ := fun t ↦ alphaDivGen α t - (t - 1) / (α - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcvx := (convexOn_alphaDivGen α).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hcvx ⊢; dsimp [g]
    have hlin : (a * x + b * y - 1) / (α - 1) =
        a * ((x - 1) / (α - 1)) + b * ((y - 1) / (α - 1)) := by nth_rw 1 [← hab]; ring
    linarith
  have hd_gen : HasDerivAt (alphaDivGen α) ((α - 1)⁻¹) 1 := by
    by_cases h0 : α = 0
    · subst h0; simpa using hasDerivAt_alphaDivGen_zero one_ne_zero
    · simpa using hasDerivAt_alphaDivGen_of_ne h0 hα one_ne_zero
  have hd_lin : HasDerivAt (fun t : ℝ ↦ (t - 1) / (α - 1)) ((α - 1)⁻¹) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).div_const (α - 1)
  have hd_g : HasDerivAt g 0 1 := by convert hd_gen.sub hd_lin using 1; simp
  exact sub_nonneg.1 (by
    simpa [g, alphaDivGen_one_pt] using hg_cvx.isMinOn_of_rightDeriv_eq_zero (by simp)
      (hd_g.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1)) hu)

/-- Tangent lower bound on `alphaDivGen 1` at $u = 1$ for $u \ge 0$:
$u - 1 \le f_1(u)$. -/
theorem sub_one_le_alphaDivGen_one {u : ℝ} (hu : 0 ≤ u) : u - 1 ≤ alphaDivGen 1 u := by
  have hkl := klFun_nonneg hu; rw [klFun_apply] at hkl; rw [alphaDivGen_one]; linarith

/-- Logarithmic upper bound on `alphaDivGen α` for $0 \le \alpha < 1$ and $u > 0$:
$f_\alpha(u) \le \log u / (\alpha - 1)$. -/
theorem alphaDivGen_le_log_div_sub_one {α u : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hu : 0 < u) :
    alphaDivGen α u ≤ Real.log u / (α - 1) := by
  rcases hα₀.eq_or_lt with rfl | hα_pos
  · rw [alphaDivGen_zero]; exact le_of_eq (by ring)
  rw [alphaDivGen_of_ne hα_pos.ne' hα₁.ne]
  have hlog : α * Real.log u ≤ u ^ α - 1 := by
    simpa [Real.log_rpow hu] using Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)
  have hdiv : (u ^ α - 1) / (α * (α - 1)) ≤ (α * Real.log u) / (α * (α - 1)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hlog
      (inv_nonpos.2 (mul_neg_of_pos_of_neg hα_pos (sub_neg.2 hα₁)).le)
  refine hdiv.trans_eq ?_; field_simp [hα_pos.ne', sub_ne_zero.2 hα₁.ne]

/-- Equality characterization in the logarithmic upper bound for $0 \le \alpha < 1$ and $u > 0$:
$f_\alpha(u) = \log u / (\alpha - 1)$ if and only if $\alpha = 0$ or $u = 1$. -/
theorem alphaDivGen_eq_log_div_sub_one_iff {α u : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hu : 0 < u) :
    alphaDivGen α u = Real.log u / (α - 1) ↔ α = 0 ∨ u = 1 := by
  constructor
  · intro heq; by_cases h0 : α = 0
    · exact Or.inl h0
    have hα_pos : 0 < α := lt_of_le_of_ne hα₀ (Ne.symm h0)
    right; by_contra hu1
    have hua1 : u ^ α ≠ 1 := (lt_or_gt_of_ne hu1).elim
      (fun hlt ↦ (Real.rpow_lt_one hu.le hlt hα_pos).ne)
      (fun hgt ↦ (Real.one_lt_rpow hgt hα_pos).ne')
    have hlog_lt : α * Real.log u < u ^ α - 1 := by
      simpa [Real.log_rpow hu] using Real.log_lt_sub_one_of_pos (Real.rpow_pos_of_pos hu α) hua1
    have hstrict : (u ^ α - 1) / (α * (α - 1)) < (α * Real.log u) / (α * (α - 1)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right hlog_lt
        (inv_lt_zero.2 (mul_neg_of_pos_of_neg hα_pos (sub_neg.2 hα₁)))
    rw [← alphaDivGen_of_ne h0 hα₁.ne, heq, mul_div_mul_left _ _ h0] at hstrict
    exact lt_irrefl _ hstrict
  · rintro (rfl | rfl)
    · rw [alphaDivGen_zero]; ring
    · simp

end Generator

/-! ### Perspective extension `alphaDivPersp` and `alphaDivPerspReal` -/

section Perspective

/-- Extended-real perspective function $(q, p) \mapsto p f_\alpha(q / p)$ extended by lower
semicontinuity to all $(q, p) \in \mathbb{R}^2$. -/
noncomputable def alphaDivPersp (α q p : ℝ) : EReal :=
  if q ≤ 0 then
    (if p ≤ 0 then 0 else if α ≤ 0 then ⊤ else ((alphaDivGen α 0 * p : ℝ) : EReal))
  else
    if p ≤ 0 then (if α < 1 then 0 else ⊤) else ((alphaDivGen α (q / p) * p : ℝ) : EReal)

/-- Definitional unfolding of `alphaDivPersp`. -/
theorem alphaDivPersp_def (α q p : ℝ) :
    alphaDivPersp α q p =
      if q ≤ 0 then
        (if p ≤ 0 then 0 else if α ≤ 0 then ⊤ else ((alphaDivGen α 0 * p : ℝ) : EReal))
      else
        if p ≤ 0 then (if α < 1 then 0 else ⊤)
        else ((alphaDivGen α (q / p) * p : ℝ) : EReal) := by rfl

/-- Real-valued perspective expression $p f_\alpha(q / p)$. -/
noncomputable def alphaDivPerspReal (α q p : ℝ) : ℝ := alphaDivGen α (q / p) * p

/-- Definitional unfolding of `alphaDivPerspReal`. -/
theorem alphaDivPerspReal_def (α q p : ℝ) :
    alphaDivPerspReal α q p = alphaDivGen α (q / p) * p := by rfl

/-- Evaluation of `alphaDivPerspReal`. -/
@[simp, grind =]
theorem alphaDivPerspReal_apply (α q p : ℝ) :
    alphaDivPerspReal α q p = alphaDivGen α (q / p) * p := by rfl

/-- `alphaDivPersp` never takes the value $-\infty$ (`⊥`). -/
theorem alphaDivPersp_ne_bot (α q p : ℝ) : alphaDivPersp α q p ≠ ⊥ := by
  rw [alphaDivPersp_def]
  split_ifs <;> first | exact EReal.zero_ne_bot | exact top_ne_bot | exact EReal.coe_ne_bot _

/-- Evaluation of `alphaDivPersp` on strictly positive arguments $q > 0, p > 0$. -/
theorem alphaDivPersp_of_pos (α : ℝ) {q p : ℝ} (hq : 0 < q) (hp : 0 < p) :
    alphaDivPersp α q p = ((alphaDivGen α (q / p) * p : ℝ) : EReal) := by
  rw [alphaDivPersp_def, ite_eq_right (not_le.2 hq), ite_eq_right (not_le.2 hp)]

/-- For $\alpha < 1$ and $q > 0, p \ge 0$, `alphaDivPersp` agrees with the real perspective
`alphaDivPerspReal`. -/
theorem alphaDivPersp_eq_of_pos_left {α q p : ℝ} (hα₁ : α < 1) (hq : 0 < q) (hp : 0 ≤ p) :
    alphaDivPersp α q p = ((alphaDivPerspReal α q p : ℝ) : EReal) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · rw [alphaDivPersp_def, ite_eq_right (not_le.2 hq), ite_eq_left le_rfl, ite_eq_left hα₁]; simp
  · rw [alphaDivPersp_of_pos α hq hp_pos, alphaDivPerspReal_apply]

/-- For $\alpha \in (0, 1)$ and $q \ge 0, p \ge 0$, `alphaDivPersp` agrees with the real
perspective `alphaDivPerspReal`. -/
theorem alphaDivPersp_eq_of_Ioo {α q p : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hq : 0 ≤ q) (hp : 0 ≤ p) :
    alphaDivPersp α q p = ((alphaDivPerspReal α q p : ℝ) : EReal) := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · rcases hp.eq_or_lt with rfl | hp_pos
    · rw [alphaDivPersp_def, ite_eq_left le_rfl, ite_eq_left le_rfl]; simp
    · rw [alphaDivPersp_def, ite_eq_left le_rfl, ite_eq_right (not_le.2 hp_pos),
        ite_eq_right (not_le.2 hα₀), alphaDivPerspReal_apply, zero_div]
  · exact alphaDivPersp_eq_of_pos_left hα₁ hq_pos hp

/-- Closed-form expression for `alphaDivPerspReal` when $\alpha \in (0, 1)$ and $q, p \ge 0$. -/
theorem alphaDivPerspReal_eq_of_Ioo {α q p : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hq : 0 ≤ q) (hp : 0 ≤ p) :
    alphaDivPerspReal α q p = (q ^ α * p ^ (1 - α) - p) / (α * (α - 1)) := by
  rw [alphaDivPerspReal_apply, alphaDivGen_of_ne hα₀.ne' hα₁.ne]
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp [Real.zero_rpow (sub_ne_zero.2 hα₁.ne')]
  · rw [Real.div_rpow hq hp_pos.le]
    have hpow : q ^ α / p ^ α * p = q ^ α * p ^ (1 - α) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hp_pos.le]
      nth_rw 2 [← Real.rpow_one p]; rw [← Real.rpow_add hp_pos, neg_add_eq_sub]
    calc ((q ^ α / p ^ α - 1) / (α * (α - 1))) * p
        = ((q ^ α / p ^ α) * p - p) / (α * (α - 1)) := by ring
      _ = (q ^ α * p ^ (1 - α) - p) / (α * (α - 1)) := by rw [hpow]

private lemma measurable_alphaDivGen (α : ℝ) : Measurable (alphaDivGen α) := by
  by_cases h0 : α = 0
  · subst h0; rw [show alphaDivGen 0 = fun t ↦ -Real.log t from funext alphaDivGen_zero]
    exact Real.measurable_log.neg
  by_cases h1 : α = 1
  · subst h1; rw [show alphaDivGen 1 = fun t ↦ t * Real.log t from funext alphaDivGen_one]
    exact measurable_id.mul Real.measurable_log
  rw [show alphaDivGen α = fun t ↦ (t ^ α - 1) / (α * (α - 1)) from
    funext (alphaDivGen_of_ne h0 h1)]
  exact ((measurable_id.pow_const α).sub measurable_const).div_const _

/-- Joint Borel measurability of `alphaDivPersp α` on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_alphaDivPersp (α : ℝ) :
    Measurable (fun x : ℝ × ℝ ↦ alphaDivPersp α x.1 x.2) := by
  have hgen : Measurable (fun x : ℝ × ℝ ↦ ((alphaDivGen α (x.1 / x.2) * x.2 : ℝ) : EReal)) :=
    measurable_coe_real_ereal.comp
      (((measurable_alphaDivGen α).comp (measurable_fst.div measurable_snd)).mul measurable_snd)
  have hzero : Measurable (fun x : ℝ × ℝ ↦ ((alphaDivGen α 0 * x.2 : ℝ) : EReal)) :=
    measurable_coe_real_ereal.comp (measurable_const.mul measurable_snd)
  have hleft : Measurable (fun x : ℝ × ℝ ↦
      if x.2 ≤ 0 then (0 : EReal)
      else if α ≤ 0 then ⊤ else ((alphaDivGen α 0 * x.2 : ℝ) : EReal)) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
      (by by_cases hα : α ≤ 0
          · simp only [hα, ↓reduceIte]; exact measurable_const
          · simp only [hα, ↓reduceIte]; exact hzero)
  have hright : Measurable (fun x : ℝ × ℝ ↦
      if x.2 ≤ 0 then (if α < 1 then (0 : EReal) else ⊤)
      else ((alphaDivGen α (x.1 / x.2) * x.2 : ℝ) : EReal)) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const hgen
  simpa [alphaDivPersp] using
    Measurable.ite (measurableSet_le measurable_fst measurable_const) hleft hright

/-- Linear lower bound on `alphaDivPersp` away from $\alpha = 1$ for $q, p \ge 0$:
$(q - p) / (\alpha - 1) \le D_\alpha^{\mathrm{persp}}(q, p)$. -/
theorem sub_div_le_alphaDivPersp {α q p : ℝ} (hα : α ≠ 1) (hq : 0 ≤ q) (hp : 0 ≤ p) :
    (((q - p) / (α - 1) : ℝ) : EReal) ≤ alphaDivPersp α q p := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · rcases hp.eq_or_lt with rfl | hp_pos
    · rw [alphaDivPersp_def, ite_eq_left le_rfl, ite_eq_left le_rfl]; simp
    · rw [alphaDivPersp_def, ite_eq_left le_rfl, ite_eq_right (not_le.2 hp_pos)]
      by_cases hα₀ : α ≤ 0
      · rw [ite_eq_left hα₀]; exact le_top
      · rw [ite_eq_right hα₀, EReal.coe_le_coe_iff]
        have hα_pos : 0 < α := lt_of_not_ge hα₀
        have hdiff : alphaDivGen α 0 * p - (0 - p) / (α - 1) = p / α := by
          rw [alphaDivGen_of_ne hα_pos.ne' hα, Real.zero_rpow hα_pos.ne']
          field_simp [hα_pos.ne', sub_ne_zero.2 hα]; ring
        linarith [div_pos hp_pos hα_pos]
  · rcases hp.eq_or_lt with rfl | hp_pos
    · rw [alphaDivPersp_def, ite_eq_right (not_le.2 hq_pos), ite_eq_left le_rfl]
      by_cases hα₁ : α < 1
      · rw [ite_eq_left hα₁, EReal.coe_nonpos]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hq_pos.le) (sub_neg.2 hα₁).le
      · rw [ite_eq_right hα₁]; exact le_top
    · rw [alphaDivPersp_of_pos α hq_pos hp_pos, EReal.coe_le_coe_iff]
      have hmul := mul_le_mul_of_nonneg_right
        (sub_one_div_le_alphaDivGen hα (div_pos hq_pos hp_pos)) hp_pos.le
      exact (le_of_eq (by field_simp [hp_pos.ne'])).trans hmul

/-- Linear lower bound on `alphaDivPersp 1` for $q, p \ge 0$:
$q - p \le D_1^{\mathrm{persp}}(q, p)$. -/
theorem sub_le_alphaDivPersp_one {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) :
    ((q - p : ℝ) : EReal) ≤ alphaDivPersp 1 q p := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · rcases hp.eq_or_lt with rfl | hp_pos
    · rw [alphaDivPersp_def, ite_eq_left le_rfl, ite_eq_left le_rfl]; simp
    · rw [alphaDivPersp_def, ite_eq_left le_rfl, ite_eq_right (not_le.2 hp_pos),
        ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0), alphaDivGen_one, zero_mul, zero_mul]
      exact EReal.coe_le_coe_iff.2 (by linarith)
  · rcases hp.eq_or_lt with rfl | hp_pos
    · rw [alphaDivPersp_def, ite_eq_right (not_le.2 hq_pos), ite_eq_left le_rfl,
        ite_eq_right (by norm_num : ¬ (1 : ℝ) < 1)]; exact le_top
    · rw [alphaDivPersp_of_pos 1 hq_pos hp_pos, EReal.coe_le_coe_iff]
      have hmul := mul_le_mul_of_nonneg_right
        (sub_one_le_alphaDivGen_one (div_nonneg hq_pos.le hp_pos.le)) hp_pos.le
      exact (le_of_eq (by field_simp [hp_pos.ne'])).trans hmul

end Perspective

/-! ### Unnormalized $\alpha$-divergence `unnormAlphaDiv` -/

section Unnormalized

variable {Y : Type*} [MeasurableSpace Y]

/-- **Unnormalized $\alpha$-divergence** between nonnegative densities $q, p : Y \to \mathbb{R}$
with respect to a reference measure $\nu$, defined in $[-\infty, +\infty]$ as the difference of
positive- and negative-part Lebesgue integrals of `alphaDivPersp α (q y) (p y)`. -/
noncomputable def unnormAlphaDiv (α : ℝ) (q p : Y → ℝ) (ν : Measure Y) : EReal :=
  ((∫⁻ y, (alphaDivPersp α (q y) (p y)).toENNReal ∂ν : ℝ≥0∞) : EReal) -
    ((∫⁻ y, (-alphaDivPersp α (q y) (p y)).toENNReal ∂ν : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `unnormAlphaDiv`. -/
theorem unnormAlphaDiv_def (α : ℝ) (q p : Y → ℝ) (ν : Measure Y) :
    unnormAlphaDiv α q p ν =
      ((∫⁻ y, (alphaDivPersp α (q y) (p y)).toENNReal ∂ν : ℝ≥0∞) : EReal) -
        ((∫⁻ y, (-alphaDivPersp α (q y) (p y)).toENNReal ∂ν : ℝ≥0∞) : EReal) := by rfl

/-- Real-valued integral of `alphaDivPerspReal α (q y) (p y)` with respect to $\nu$. -/
noncomputable def unnormAlphaDivReal (α : ℝ) (q p : Y → ℝ) (ν : Measure Y) : ℝ :=
  ∫ y, alphaDivPerspReal α (q y) (p y) ∂ν

/-- Definitional unfolding of `unnormAlphaDivReal`. -/
theorem unnormAlphaDivReal_def (α : ℝ) (q p : Y → ℝ) (ν : Measure Y) :
    unnormAlphaDivReal α q p ν = ∫ y, alphaDivPerspReal α (q y) (p y) ∂ν := by rfl

private lemma coe_ennreal_eq_coe_toReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (x : EReal) = ((x.toReal : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_toReal hx, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx]

private lemma ae_ne_top_of_lintegral_toENNReal_ne_top {f : Y → EReal} {ν : Measure Y}
    (hfm : Measurable f) (hpos : ∫⁻ y, (f y).toENNReal ∂ν ≠ ⊤) : ∀ᵐ y ∂ν, f y ≠ ⊤ := by
  have hm : MeasurableSet (f ⁻¹' {⊤}) := hfm (measurableSet_singleton ⊤)
  have hle : (⊤ : ℝ≥0∞) * ν (f ⁻¹' {⊤}) ≤ ∫⁻ y, (f y).toENNReal ∂ν := by
    rw [← setLIntegral_const (f ⁻¹' {⊤}) ⊤]
    refine (setLIntegral_mono' hm fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    simp only [mem_preimage, mem_singleton_iff] at hy; simp [hy]
  rw [ae_iff]; simp only [not_ne_iff]; change ν (f ⁻¹' {⊤}) = 0; by_contra hne
  rw [ENNReal.top_mul hne, top_le_iff] at hle; exact hpos hle

private lemma integrable_toReal_of_lintegral_toENNReal_lt_top {f : Y → EReal} {ν : Measure Y}
    (hfm : Measurable f) (hf_bot : ∀ y, f y ≠ ⊥)
    (hpos : ∫⁻ y, (f y).toENNReal ∂ν ≠ ⊤) (hneg : ∫⁻ y, (-f y).toENNReal ∂ν < ⊤) :
    Integrable (fun y ↦ (f y).toReal) ν ∧
      ((∫⁻ y, (f y).toENNReal ∂ν : ℝ≥0∞) : EReal) -
          ((∫⁻ y, (-f y).toENNReal ∂ν : ℝ≥0∞) : EReal) =
        ((∫ y, (f y).toReal ∂ν : ℝ) : EReal) := by
  have hae_top := ae_ne_top_of_lintegral_toENNReal_ne_top hfm hpos
  let h : Y → ℝ := fun y ↦ (f y).toReal
  have hpos_ae : (fun y ↦ (f y).toENNReal) =ᵐ[ν] fun y ↦ ENNReal.ofReal (h y) := by
    filter_upwards [hae_top] with y hy; rw [EReal.toENNReal_of_ne_top hy]
  have hneg_ae : (fun y ↦ (-f y).toENNReal) =ᵐ[ν] fun y ↦ ENNReal.ofReal (-h y) := by
    filter_upwards [hae_top] with y hy
    rw [EReal.toENNReal_of_ne_top (by simp [hf_bot y]), EReal.toReal_neg_eq]
  have hh_int : Integrable h ν := by
    refine ⟨(measurable_ereal_toReal.comp hfm).aestronglyMeasurable, ?_⟩
    have hle : ∀ᵐ y ∂ν, ‖h y‖ₑ ≤ (f y).toENNReal + (-f y).toENNReal := by
      filter_upwards [hae_top] with y hy
      rw [Real.eNorm_eq_ofReal_abs, EReal.toENNReal_of_ne_top hy,
        EReal.toENNReal_of_ne_top (by simp [hf_bot y]), EReal.toReal_neg_eq]
      rcases le_total 0 (f y).toReal with hr | hr
      · rw [abs_of_nonneg hr]; exact le_self_add
      · rw [abs_of_nonpos hr]; exact le_add_self
    refine (lintegral_mono_ae hle).trans_lt ?_
    rw [lintegral_add_left (by fun_prop)]
    exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hpos, hneg⟩
  refine ⟨hh_int, ?_⟩
  rw [coe_ennreal_eq_coe_toReal hpos, coe_ennreal_eq_coe_toReal hneg.ne, ← EReal.coe_sub,
    lintegral_congr_ae hpos_ae, lintegral_congr_ae hneg_ae,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh_int]

private lemma lintegral_neg_alphaDivPersp_lt_top (α : ℝ) {q p : Y → ℝ} {ν : Measure Y}
    (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) :
    ∫⁻ y, (-alphaDivPersp α (q y) (p y)).toENNReal ∂ν < ⊤ := by
  let g : Y → ℝ := fun y ↦ if α = 1 then q y - p y else (q y - p y) / (α - 1)
  have hsub : Integrable (fun y ↦ q y - p y) ν := by
    simpa only [Pi.sub_def] using hq_int.sub hp_int
  have hg_int : Integrable g ν := by
    by_cases h1 : α = 1 <;> [simpa [g, h1] using hsub; simpa [g, h1] using hsub.div_const (α - 1)]
  have hpt : ∀ y, (-alphaDivPersp α (q y) (p y)).toENNReal ≤ ENNReal.ofReal ‖g y‖ := fun y ↦ by
    have hg_le : ((g y : ℝ) : EReal) ≤ alphaDivPersp α (q y) (p y) := by
      by_cases h1 : α = 1
      · simpa [g, h1] using sub_le_alphaDivPersp_one (hq y) (hp y)
      · simpa [g, h1] using sub_div_le_alphaDivPersp h1 (hq y) (hp y)
    have h1 := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hg_le)
    rw [← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (neg_le_abs (g y)))
  exact (lintegral_mono hpt).trans_lt (by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hg_int.hasFiniteIntegral)

/-- Under integrability and nonnegativity of `q` and `p`, `unnormAlphaDiv α q p ν ≠ ⊥`. -/
theorem unnormAlphaDiv_ne_bot (α : ℝ) {q p : Y → ℝ} {ν : Measure Y}
    (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) :
    unnormAlphaDiv α q p ν ≠ ⊥ := by
  rw [unnormAlphaDiv_def, sub_eq_add_neg, EReal.add_ne_bot_iff]
  refine ⟨EReal.coe_ennreal_ne_bot _, ?_⟩
  rw [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]
  exact (lintegral_neg_alphaDivPersp_lt_top α hq hp hq_int hp_int).ne

/-- When `alphaDivPersp α (q y) (p y)` agrees $\nu$-a.e. with an integrable real perspective
`alphaDivPerspReal α (q y) (p y)`, `unnormAlphaDiv` coincides with the real Bochner integral
`unnormAlphaDivReal`. -/
theorem unnormAlphaDiv_eq_coe_integral (α : ℝ) {q p : Y → ℝ} {ν : Measure Y}
    (hae : ∀ᵐ y ∂ν,
      alphaDivPersp α (q y) (p y) = ((alphaDivPerspReal α (q y) (p y) : ℝ) : EReal))
    (hint : Integrable (fun y ↦ alphaDivPerspReal α (q y) (p y)) ν) :
    unnormAlphaDiv α q p ν = ((unnormAlphaDivReal α q p ν : ℝ) : EReal) := by
  have hpos_ae : (fun y ↦ (alphaDivPersp α (q y) (p y)).toENNReal) =ᵐ[ν]
      fun y ↦ ENNReal.ofReal (alphaDivPerspReal α (q y) (p y)) := by
    filter_upwards [hae] with y hy
    rw [hy, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have hneg_ae : (fun y ↦ (-alphaDivPersp α (q y) (p y)).toENNReal) =ᵐ[ν]
      fun y ↦ ENNReal.ofReal (-alphaDivPerspReal α (q y) (p y)) := by
    filter_upwards [hae] with y hy
    rw [hy, ← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have hpos_top : ∫⁻ y, ENNReal.ofReal (alphaDivPerspReal α (q y) (p y)) ∂ν ≠ ⊤ :=
    ((lintegral_mono fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
      hint.hasFiniteIntegral).ne
  have hneg_top : ∫⁻ y, ENNReal.ofReal (-alphaDivPerspReal α (q y) (p y)) ∂ν ≠ ⊤ :=
    ((lintegral_mono fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans_lt
      hint.hasFiniteIntegral).ne
  rw [unnormAlphaDiv_def, lintegral_congr_ae hpos_ae, lintegral_congr_ae hneg_ae,
    coe_ennreal_eq_coe_toReal hpos_top, coe_ennreal_eq_coe_toReal hneg_top, ← EReal.coe_sub,
    unnormAlphaDivReal_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]

private lemma integrable_rpow_mul_rpow_of_Ioo {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {q p : Y → ℝ} {ν : Measure Y} (hqm : Measurable q) (hpm : Measurable p)
    (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) :
    Integrable (fun y ↦ q y ^ α * p y ^ (1 - α)) ν := by
  refine ((hq_int.const_mul α).add (hp_int.const_mul (1 - α))).mono'
    ((hqm.pow_const α).mul (hpm.pow_const (1 - α))).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hq y) _) (Real.rpow_nonneg (hp y) _))]
  exact rpow_mul_rpow_le_linear_comb ⟨hα₀, hα₁⟩ (hq y) (hp y)

private lemma integrable_alphaDivPerspReal_of_Ioo {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {q p : Y → ℝ} {ν : Measure Y} (hqm : Measurable q) (hpm : Measurable p)
    (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) :
    Integrable (fun y ↦ alphaDivPerspReal α (q y) (p y)) ν := by
  have hprod := integrable_rpow_mul_rpow_of_Ioo hα₀ hα₁ hqm hpm hq hp hq_int hp_int
  rw [show (fun y ↦ alphaDivPerspReal α (q y) (p y)) =
      fun y ↦ (q y ^ α * p y ^ (1 - α) - p y) / (α * (α - 1)) from
    funext fun y ↦ alphaDivPerspReal_eq_of_Ioo hα₀ hα₁ (hq y) (hp y)]
  exact (hprod.sub hp_int).div_const _

/-- For $\alpha \in (0, 1)$ and nonnegative measurable integrable densities $q, p$,
`unnormAlphaDiv α q p ν < ⊤`. -/
theorem unnormAlphaDiv_lt_top_of_Ioo {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {q p : Y → ℝ} {ν : Measure Y} (hqm : Measurable q) (hpm : Measurable p)
    (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) :
    unnormAlphaDiv α q p ν < ⊤ := by
  rw [unnormAlphaDiv_eq_coe_integral α (Filter.Eventually.of_forall fun y ↦
      alphaDivPersp_eq_of_Ioo hα₀ hα₁ (hq y) (hp y))
    (integrable_alphaDivPerspReal_of_Ioo hα₀ hα₁ hqm hpm hq hp hq_int hp_int)]
  exact EReal.coe_lt_top _

private lemma lintegral_pos_sub_neg_ge_integral {f : Y → EReal} {g : Y → ℝ} {ν : Measure Y}
    (hfm : Measurable f) (hf_bot : ∀ y, f y ≠ ⊥)
    (hg_int : Integrable g ν) (hfg : ∀ᵐ y ∂ν, (g y : EReal) ≤ f y)
    (hneg_top : ∫⁻ y, (-f y).toENNReal ∂ν < ⊤) :
    ((∫ y, g y ∂ν : ℝ) : EReal) ≤
      ((∫⁻ y, (f y).toENNReal ∂ν : ℝ≥0∞) : EReal) -
        ((∫⁻ y, (-f y).toENNReal ∂ν : ℝ≥0∞) : EReal) := by
  by_cases hpos_top : ∫⁻ y, (f y).toENNReal ∂ν = ⊤
  · rw [hpos_top, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.2 hneg_top.ne)]
    exact le_top
  obtain ⟨hh_int, hdiff_eq⟩ :=
    integrable_toReal_of_lintegral_toENNReal_lt_top hfm hf_bot hpos_top hneg_top
  have hle_ae : ∀ᵐ y ∂ν, g y ≤ (f y).toReal := by
    filter_upwards [hfg, ae_ne_top_of_lintegral_toENNReal_ne_top hfm hpos_top] with y h1 h2
    have hfeq : f y = (((f y).toReal : ℝ) : EReal) := (EReal.coe_toReal h2 (hf_bot y)).symm
    rw [hfeq, EReal.coe_le_coe_iff] at h1; exact h1
  rw [hdiff_eq, EReal.coe_le_coe_iff]; exact integral_mono_ae hg_int hh_int hle_ae

/-- **Nonnegativity of unnormalized $\alpha$-divergence**: when $q, p \ge 0$ are measurable,
integrable, and have equal total mass $\int q \, d\nu = \int p \, d\nu$,
$0 \le D_\alpha(q \Vert p; \nu)$ for all $\alpha \in \mathbb{R}$. -/
theorem unnormAlphaDiv_nonneg (α : ℝ) {q p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν)
    (heq : ∫ y, q y ∂ν = ∫ y, p y ∂ν) :
    0 ≤ unnormAlphaDiv α q p ν := by
  have hfm : Measurable (fun y ↦ alphaDivPersp α (q y) (p y)) :=
    (measurable_alphaDivPersp α).comp (hqm.prodMk hpm)
  have hneg := lintegral_neg_alphaDivPersp_lt_top α hq hp hq_int hp_int
  have hsub : Integrable (fun y ↦ q y - p y) ν := by
    simpa only [Pi.sub_def] using hq_int.sub hp_int
  by_cases h1 : α = 1
  · subst h1
    have hg_zero : ∫ y, (q y - p y) ∂ν = 0 := by rw [integral_sub hq_int hp_int, heq, sub_self]
    have hle := lintegral_pos_sub_neg_ge_integral hfm (fun y ↦ alphaDivPersp_ne_bot 1 (q y) (p y))
      hsub (Filter.Eventually.of_forall fun y ↦ sub_le_alphaDivPersp_one (hq y) (hp y)) hneg
    rwa [hg_zero, EReal.coe_zero] at hle
  · have hg_zero : ∫ y, (q y - p y) / (α - 1) ∂ν = 0 := by
      rw [integral_div, integral_sub hq_int hp_int, heq, sub_self, zero_div]
    have hle := lintegral_pos_sub_neg_ge_integral hfm (fun y ↦ alphaDivPersp_ne_bot α (q y) (p y))
      (hsub.div_const (α - 1))
      (Filter.Eventually.of_forall fun y ↦ sub_div_le_alphaDivPersp h1 (hq y) (hp y)) hneg
    rwa [hg_zero, EReal.coe_zero] at hle

end Unnormalized

/-! ### Variational affine equivalence under normalization -/

section Normalization

variable {Y : Type*} [MeasurableSpace Y]

private lemma ereal_integral_affine_transform {A B : Y → EReal} {h : Y → ℝ} {ν : Measure Y}
    (hAm : Measurable A) (hBm : Measurable B)
    (hA_bot : ∀ y, A y ≠ ⊥) (hB_bot : ∀ y, B y ≠ ⊥)
    (hA_neg : ∫⁻ y, (-A y).toENNReal ∂ν < ⊤) (hB_neg : ∫⁻ y, (-B y).toENNReal ∂ν < ⊤)
    (hh_int : Integrable h ν) {a : ℝ} (ha : 0 < a)
    (hpt : ∀ y, B y = ((a : ℝ) : EReal) * A y + (h y : EReal)) :
    ((∫⁻ y, (B y).toENNReal ∂ν : ℝ≥0∞) : EReal) -
        ((∫⁻ y, (-B y).toENNReal ∂ν : ℝ≥0∞) : EReal) =
      ((a : ℝ) : EReal) *
          (((∫⁻ y, (A y).toENNReal ∂ν : ℝ≥0∞) : EReal) -
            ((∫⁻ y, (-A y).toENNReal ∂ν : ℝ≥0∞) : EReal)) +
        ((∫ y, h y ∂ν : ℝ) : EReal) := by
  have hB_top_iff : ∫⁻ y, (B y).toENNReal ∂ν = ⊤ ↔ ∫⁻ y, (A y).toENNReal ∂ν = ⊤ := by
    have hmul : ∀ y, (((a : ℝ) : EReal) * A y).toENNReal = ENNReal.ofReal a * (A y).toENNReal :=
      fun y ↦ by cases hAy : A y with
        | bot => exact absurd hAy (hA_bot y)
        | coe r =>
          rw [← EReal.coe_mul, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
            EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, EReal.toReal_coe,
            ENNReal.ofReal_mul ha.le]
        | top =>
          rw [EReal.coe_mul_top_of_pos ha, EReal.toENNReal_top,
            ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne']
    have hAB : ∀ y, (B y).toENNReal ≤ ENNReal.ofReal a * (A y).toENNReal + ENNReal.ofReal ‖h y‖ :=
      fun y ↦ (hpt y ▸ EReal.toENNReal_add_le).trans (add_le_add (hmul y).le (by
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)))
    have hBA : ∀ y, ENNReal.ofReal a * (A y).toENNReal ≤ (B y).toENNReal + ENNReal.ofReal ‖h y‖ :=
      fun y ↦ by
        have hB_add : ((a : ℝ) : EReal) * A y = B y + ((-h y : ℝ) : EReal) := by
          rw [hpt y, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
        rw [← hmul y, hB_add]; refine EReal.toENNReal_add_le.trans (add_le_add le_rfl ?_)
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    have hh_top : ∫⁻ y, ENNReal.ofReal ‖h y‖ ∂ν < ⊤ := by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hh_int.hasFiniteIntegral
    have hAm_enn : Measurable (fun y ↦ (A y).toENNReal) := measurable_ereal_toENNReal.comp hAm
    have hBm_enn : Measurable (fun y ↦ (B y).toENNReal) := measurable_ereal_toENNReal.comp hBm
    refine ⟨fun hBt ↦ by_contra fun hAnt ↦ ?_, fun hAt ↦ by_contra fun hBnt ↦ ?_⟩
    · have hB_le : ∫⁻ y, (B y).toENNReal ∂ν ≤
          ENNReal.ofReal a * ∫⁻ y, (A y).toENNReal ∂ν + ∫⁻ y, ENNReal.ofReal ‖h y‖ ∂ν :=
        (lintegral_mono hAB).trans_eq (by
          rw [lintegral_add_left (hAm_enn.const_mul _) _, lintegral_const_mul _ hAm_enn])
      exact (hBt ▸ hB_le).not_gt (ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hAnt), hh_top⟩)
    · have hA_le : ENNReal.ofReal a * ∫⁻ y, (A y).toENNReal ∂ν ≤
          ∫⁻ y, (B y).toENNReal ∂ν + ∫⁻ y, ENNReal.ofReal ‖h y‖ ∂ν := by
        rw [← lintegral_const_mul _ hAm_enn]
        exact (lintegral_mono hBA).trans_eq (lintegral_add_left hBm_enn _)
      rw [hAt, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne'] at hA_le
      exact hA_le.not_gt (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hBnt, hh_top⟩)
  by_cases hA_top : ∫⁻ y, (A y).toENNReal ∂ν = ⊤
  · rw [hA_top, hB_top_iff.2 hA_top, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.2 hB_neg.ne),
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.2 hA_neg.ne),
      EReal.coe_mul_top_of_pos ha, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · obtain ⟨hfA_int, hA_eq⟩ :=
      integrable_toReal_of_lintegral_toENNReal_lt_top hAm hA_bot hA_top hA_neg
    obtain ⟨hfB_int, hB_eq⟩ := integrable_toReal_of_lintegral_toENNReal_lt_top hBm hB_bot
      (mt hB_top_iff.1 hA_top) hB_neg
    have hpt_real : (fun y ↦ (B y).toReal) =ᵐ[ν] fun y ↦ a * (A y).toReal + h y := by
      filter_upwards [ae_ne_top_of_lintegral_toENNReal_ne_top hAm hA_top] with y hy
      have hAy : A y = (((A y).toReal : ℝ) : EReal) := (EReal.coe_toReal hy (hA_bot y)).symm
      conv_lhs => rw [hpt y, hAy, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    rw [hA_eq, hB_eq, integral_congr_ae hpt_real, integral_add (hfA_int.const_mul a) hh_int,
      integral_const_mul, ← EReal.coe_mul, ← EReal.coe_add]

private lemma unnormAlphaDiv_affine_pPost {α c C : ℝ} {q p h : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) (hZ : 0 < ∫ z, p z ∂ν) (hc : 0 < c)
    (hh_int : Integrable h ν) (hh_val : ∫ y, h y ∂ν = C)
    (hpt : ∀ y, alphaDivPersp α (q y) ((∫ z, p z ∂ν)⁻¹ * p y) =
      ((c : ℝ) : EReal) * alphaDivPersp α (q y) (p y) + (h y : EReal)) :
    unnormAlphaDiv α q (fun y ↦ (∫ z, p z ∂ν)⁻¹ * p y) ν =
      ((c : ℝ) : EReal) * unnormAlphaDiv α q p ν + ((C : ℝ) : EReal) := by
  let Z := ∫ z, p z ∂ν
  have htransf := ereal_integral_affine_transform
    ((measurable_alphaDivPersp α).comp (hqm.prodMk hpm))
    ((measurable_alphaDivPersp α).comp (hqm.prodMk (hpm.const_mul Z⁻¹)))
    (fun y ↦ alphaDivPersp_ne_bot α (q y) (p y))
    (fun y ↦ alphaDivPersp_ne_bot α (q y) (Z⁻¹ * p y))
    (lintegral_neg_alphaDivPersp_lt_top α hq hp hq_int hp_int)
    (lintegral_neg_alphaDivPersp_lt_top α hq (fun y ↦ mul_nonneg (inv_pos.2 hZ).le (hp y))
      hq_int (hp_int.const_mul Z⁻¹)) hh_int hc hpt
  rwa [hh_val] at htransf

/-- **Normalization equivalence at order $\alpha = 0$**: for $Z = \int p \, d\nu > 0$ and
$p_{\mathrm{post}} = Z^{-1} p$,
$D_0(q \Vert p_{\mathrm{post}}; \nu) = Z^{-1} D_0(q \Vert p; \nu) - \log Z$. -/
theorem unnormAlphaDiv_zero_normalized {q p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) (hZ : 0 < ∫ z, p z ∂ν) :
    let Z := ∫ z, p z ∂ν
    unnormAlphaDiv 0 q (fun y ↦ Z⁻¹ * p y) ν =
      ((Z⁻¹ : ℝ) : EReal) * unnormAlphaDiv 0 q p ν - ((Real.log Z : ℝ) : EReal) := by
  intro Z; have hZinv : 0 < Z⁻¹ := inv_pos.2 hZ
  have hpt : ∀ y, alphaDivPersp 0 (q y) (Z⁻¹ * p y) = ((Z⁻¹ : ℝ) : EReal) *
      alphaDivPersp 0 (q y) (p y) + ((-Real.log Z * (Z⁻¹ * p y) : ℝ) : EReal) := fun y ↦ by
    rcases (hq y).eq_or_lt with hq0 | hq_pos
    · rcases (hp y).eq_or_lt with hp0 | hp_pos
      · simp [alphaDivPersp_def, ← hq0, ← hp0]
      · simp only [← hq0, alphaDivPersp_def, le_refl, ↓reduceIte, not_le.2 (mul_pos hZinv hp_pos),
          not_le.2 hp_pos, EReal.coe_mul_top_of_pos hZinv, EReal.top_add_coe]
    · rcases (hp y).eq_or_lt with hp0 | hp_pos
      · simp [alphaDivPersp_def, ← hp0, not_le.2 hq_pos]
      · rw [alphaDivPersp_of_pos 0 hq_pos (mul_pos hZinv hp_pos),
          alphaDivPersp_of_pos 0 hq_pos hp_pos, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_eq_coe_iff, alphaDivGen_zero, alphaDivGen_zero,
          show q y / (Z⁻¹ * p y) = (q y / p y) * Z by field_simp [hp_pos.ne', hZ.ne'],
          Real.log_mul (div_pos hq_pos hp_pos).ne' hZ.ne']; ring
  have hres := unnormAlphaDiv_affine_pPost hqm hpm hq hp hq_int hp_int hZ hZinv
    ((hp_int.const_mul Z⁻¹).const_mul (-Real.log Z))
    (by rw [integral_const_mul, integral_const_mul, inv_mul_cancel₀ hZ.ne', mul_one]) hpt
  rwa [EReal.coe_neg, ← sub_eq_add_neg] at hres

/-- **Normalization equivalence at order $\alpha = 1$**: for $Z = \int p \, d\nu > 0$,
$p_{\mathrm{post}} = Z^{-1} p$, and normalized $q$ ($\int q \, d\nu = 1$),
$D_1(q \Vert p_{\mathrm{post}}; \nu) = D_1(q \Vert p; \nu) + \log Z$. -/
theorem unnormAlphaDiv_one_normalized {q p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν)
    (hq_one : ∫ y, q y ∂ν = 1) (hZ : 0 < ∫ z, p z ∂ν) :
    let Z := ∫ z, p z ∂ν
    unnormAlphaDiv 1 q (fun y ↦ Z⁻¹ * p y) ν =
      unnormAlphaDiv 1 q p ν + ((Real.log Z : ℝ) : EReal) := by
  intro Z; have hZinv : 0 < Z⁻¹ := inv_pos.2 hZ
  have hpt : ∀ y, alphaDivPersp 1 (q y) (Z⁻¹ * p y) = ((1 : ℝ) : EReal) *
      alphaDivPersp 1 (q y) (p y) + ((Real.log Z * q y : ℝ) : EReal) := fun y ↦ by
    rw [EReal.coe_one, one_mul]
    rcases (hq y).eq_or_lt with hq0 | hq_pos
    · rcases (hp y).eq_or_lt with hp0 | hp_pos
      · simp [alphaDivPersp_def, ← hq0, ← hp0]
      · simp [alphaDivPersp_def, ← hq0, not_le.2 (mul_pos hZinv hp_pos), not_le.2 hp_pos]
    · rcases (hp y).eq_or_lt with hp0 | hp_pos
      · simp only [← hp0, mul_zero, alphaDivPersp_def, not_le.2 hq_pos, ↓reduceIte, le_refl,
          (by norm_num : ¬ (1 : ℝ) < 1), EReal.top_add_coe]
      · rw [alphaDivPersp_of_pos 1 hq_pos (mul_pos hZinv hp_pos),
          alphaDivPersp_of_pos 1 hq_pos hp_pos, ← EReal.coe_add, EReal.coe_eq_coe_iff,
          alphaDivGen_one, alphaDivGen_one,
          show q y / (Z⁻¹ * p y) = (q y / p y) * Z by field_simp [hp_pos.ne', hZ.ne'],
          Real.log_mul (div_pos hq_pos hp_pos).ne' hZ.ne']
        have hZne : Z ≠ 0 := hZ.ne'; field_simp [hp_pos.ne', hZne]; ring
  have hres := unnormAlphaDiv_affine_pPost hqm hpm hq hp hq_int hp_int hZ zero_lt_one
    (hq_int.const_mul (Real.log Z)) (by rw [integral_const_mul, hq_one, mul_one]) hpt
  rwa [EReal.coe_one, one_mul] at hres

/-- **Normalization equivalence away from $\alpha \in \{0, 1\}$**: for $Z = \int p \, d\nu > 0$
and $p_{\mathrm{post}} = Z^{-1} p$,
$D_\alpha(q \Vert p_{\mathrm{post}}; \nu) =
Z^{\alpha - 1} D_\alpha(q \Vert p; \nu) + f_\alpha(Z)$. -/
theorem unnormAlphaDiv_normalized_of_ne {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    {q p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) (hZ : 0 < ∫ z, p z ∂ν) :
    let Z := ∫ z, p z ∂ν
    unnormAlphaDiv α q (fun y ↦ Z⁻¹ * p y) ν =
      ((Z ^ (α - 1) : ℝ) : EReal) * unnormAlphaDiv α q p ν +
        ((alphaDivGen α Z : ℝ) : EReal) := by
  intro Z; have hZinv : 0 < Z⁻¹ := inv_pos.2 hZ
  have hZa : 0 < Z ^ (α - 1) := Real.rpow_pos_of_pos hZ (α - 1)
  have hZp : Z ^ (α - 1) = Z ^ α * Z⁻¹ := by rw [Real.rpow_sub hZ, Real.rpow_one, div_eq_mul_inv]
  have hpt : ∀ y, alphaDivPersp α (q y) (Z⁻¹ * p y) = ((Z ^ (α - 1) : ℝ) : EReal) *
      alphaDivPersp α (q y) (p y) + ((alphaDivGen α Z * (Z⁻¹ * p y) : ℝ) : EReal) := fun y ↦ by
    rcases (hq y).eq_or_lt with hq0 | hq_pos
    · rcases (hp y).eq_or_lt with hp0 | hp_pos
      · simp [alphaDivPersp_def, ← hq0, ← hp0]
      · simp only [← hq0, alphaDivPersp_def, le_refl, ↓reduceIte, not_le.2 (mul_pos hZinv hp_pos),
          not_le.2 hp_pos]
        by_cases hle : α ≤ 0
        · simp only [hle, ↓reduceIte, EReal.coe_mul_top_of_pos hZa, EReal.top_add_coe]
        · have hα_pos : 0 < α := lt_of_not_ge hle
          simp only [hle, ↓reduceIte, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff,
            alphaDivGen_of_ne hα₀ hα₁, Real.zero_rpow hα_pos.ne']
          rw [hZp]; ring
    · rcases (hp y).eq_or_lt with hp0 | hp_pos
      · simp only [← hp0, mul_zero, alphaDivPersp_def, not_le.2 hq_pos, ↓reduceIte, le_refl]
        by_cases hlt : α < 1
        · simp [hlt]
        · simp only [hlt, ↓reduceIte, EReal.coe_mul_top_of_pos hZa, EReal.top_add_coe]
      · rw [alphaDivPersp_of_pos α hq_pos (mul_pos hZinv hp_pos),
          alphaDivPersp_of_pos α hq_pos hp_pos, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_eq_coe_iff]
        simp only [alphaDivGen_of_ne hα₀ hα₁]
        rw [show q y / (Z⁻¹ * p y) = (q y / p y) * Z by field_simp [hp_pos.ne', hZ.ne'],
          Real.mul_rpow (div_pos hq_pos hp_pos).le hZ.le, hZp]
        field_simp [hα₀, sub_ne_zero.2 hα₁]; ring
  exact unnormAlphaDiv_affine_pPost hqm hpm hq hp hq_int hp_int hZ hZa
    ((hp_int.const_mul Z⁻¹).const_mul (alphaDivGen α Z))
    (by rw [integral_const_mul, integral_const_mul, inv_mul_cancel₀ hZ.ne', mul_one]) hpt

/-- Unified normalization affine-equivalence formula for all $\alpha \in \mathbb{R}$. -/
theorem unnormAlphaDiv_normalized (α : ℝ) {q p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν)
    (hq_one : ∫ y, q y ∂ν = 1) (hZ : 0 < ∫ z, p z ∂ν) :
    let Z := ∫ z, p z ∂ν
    unnormAlphaDiv α q (fun y ↦ Z⁻¹ * p y) ν =
      if α = 0 then ((Z⁻¹ : ℝ) : EReal) * unnormAlphaDiv 0 q p ν - ((Real.log Z : ℝ) : EReal)
      else if α = 1 then unnormAlphaDiv 1 q p ν + ((Real.log Z : ℝ) : EReal)
      else ((Z ^ (α - 1) : ℝ) : EReal) * unnormAlphaDiv α q p ν +
        ((alphaDivGen α Z : ℝ) : EReal) := by
  by_cases h0 : α = 0
  · subst h0; simpa using unnormAlphaDiv_zero_normalized hqm hpm hq hp hq_int hp_int hZ
  by_cases h1 : α = 1
  · subst h1; simpa using unnormAlphaDiv_one_normalized hqm hpm hq hp hq_int hp_int hq_one hZ
  simpa [h0, h1] using unnormAlphaDiv_normalized_of_ne h0 h1 hqm hpm hq hp hq_int hp_int hZ

private lemma ereal_coe_mul_le_coe_mul_iff {a : ℝ} (ha : 0 < a) (x y : EReal) :
    (a : EReal) * x ≤ (a : EReal) * y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 ha.le)⟩
  have hinv : 0 < a⁻¹ := inv_pos.2 ha
  have h1 := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hinv.le)
  have hmul (z : EReal) : ((a⁻¹ : ℝ) : EReal) * ((a : EReal) * z) = z := by
    cases z with
    | bot => rw [EReal.coe_mul_bot_of_pos ha, EReal.coe_mul_bot_of_pos hinv]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    | top => rw [EReal.coe_mul_top_of_pos ha, EReal.coe_mul_top_of_pos hinv]
  rwa [hmul x, hmul y] at h1

/-- **Variational order-equivalence under normalization**: for all $\alpha \in \mathbb{R}$,
normalized densities $q_1, q_2$, and unnormalized density $p$ with $Z = \int p \, d\nu > 0$ and
$p_{\mathrm{post}} = Z^{-1} p$,
$D_\alpha(q_1 \Vert p_{\mathrm{post}}; \nu) \le D_\alpha(q_2 \Vert p_{\mathrm{post}}; \nu)$ if and
only if $D_\alpha(q_1 \Vert p; \nu) \le D_\alpha(q_2 \Vert p; \nu)$. -/
theorem unnormAlphaDiv_normalized_le_iff (α : ℝ) {q₁ q₂ p : Y → ℝ} {ν : Measure Y}
    (hq₁m : Measurable q₁) (hq₂m : Measurable q₂) (hpm : Measurable p)
    (hq₁ : ∀ y, 0 ≤ q₁ y) (hq₂ : ∀ y, 0 ≤ q₂ y) (hp : ∀ y, 0 ≤ p y)
    (hq₁_int : Integrable q₁ ν) (hq₂_int : Integrable q₂ ν) (hp_int : Integrable p ν)
    (hq₁_one : ∫ y, q₁ y ∂ν = 1) (hq₂_one : ∫ y, q₂ y ∂ν = 1) (hZ : 0 < ∫ z, p z ∂ν) :
    let Z := ∫ z, p z ∂ν
    unnormAlphaDiv α q₁ (fun y ↦ Z⁻¹ * p y) ν ≤ unnormAlphaDiv α q₂ (fun y ↦ Z⁻¹ * p y) ν ↔
      unnormAlphaDiv α q₁ p ν ≤ unnormAlphaDiv α q₂ p ν := by
  intro Z; by_cases h0 : α = 0
  · subst h0
    rw [unnormAlphaDiv_zero_normalized hq₁m hpm hq₁ hp hq₁_int hp_int hZ,
      unnormAlphaDiv_zero_normalized hq₂m hpm hq₂ hp hq₂_int hp_int hZ,
      sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg,
      (EReal.addLECancellable_coe (-Real.log Z)).add_le_add_iff_right]
    exact ereal_coe_mul_le_coe_mul_iff (inv_pos.2 hZ) _ _
  by_cases h1 : α = 1
  · subst h1
    rw [unnormAlphaDiv_one_normalized hq₁m hpm hq₁ hp hq₁_int hp_int hq₁_one hZ,
      unnormAlphaDiv_one_normalized hq₂m hpm hq₂ hp hq₂_int hp_int hq₂_one hZ,
      (EReal.addLECancellable_coe (Real.log Z)).add_le_add_iff_right]
  · rw [unnormAlphaDiv_normalized_of_ne h0 h1 hq₁m hpm hq₁ hp hq₁_int hp_int hZ,
      unnormAlphaDiv_normalized_of_ne h0 h1 hq₂m hpm hq₂ hp hq₂_int hp_int hZ,
      (EReal.addLECancellable_coe (alphaDivGen α Z)).add_le_add_iff_right]
    exact ereal_coe_mul_le_coe_mul_iff (Real.rpow_pos_of_pos hZ (α - 1)) _ _

end Normalization

/-! ### Bridges to `klDiv`, `deltaDiv`, and `fDiv` -/

section DivergenceBridges

variable {Y : Type*} [MeasurableSpace Y]

private lemma measurable_ofReal_apply {f : Y → ℝ} (hf : Measurable f) :
    Measurable (fun y ↦ ENNReal.ofReal (f y)) := ENNReal.measurable_ofReal.comp hf

private lemma integrable_of_integral_eq_one {f : Y → ℝ} {ν : Measure Y}
    (hf_one : ∫ y, f y ∂ν = 1) : Integrable f ν := by
  by_contra hnot; rw [integral_undef hnot] at hf_one; norm_num at hf_one

private lemma isProbabilityMeasure_withDensity_of_integral_eq_one {f : Y → ℝ} {ν : Measure Y}
    (hf : ∀ y, 0 ≤ f y) (hf_one : ∫ y, f y ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity (fun y ↦ ENNReal.ofReal (f y))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_one)
      (Filter.Eventually.of_forall hf), hf_one, ENNReal.ofReal_one]⟩

private lemma withDensity_ac_iff_ae_eq_zero {q p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y) :
    ν.withDensity (fun y ↦ ENNReal.ofReal (q y)) ≪
        ν.withDensity (fun y ↦ ENNReal.ofReal (p y)) ↔
      ∀ᵐ y ∂ν, p y = 0 → q y = 0 := by
  constructor
  · intro hac; let S : Set Y := {y | p y = 0}
    have hS : MeasurableSet S := hpm (measurableSet_singleton 0)
    have hPS : ν.withDensity (fun y ↦ ENNReal.ofReal (p y)) S = 0 := by
      rw [withDensity_apply _ hS, setLIntegral_eq_zero_iff hS (measurable_ofReal_apply hpm)]
      filter_upwards with y hy; simp only [S, mem_ofPred_eq] at hy; simp [hy]
    have hQS := hac hPS
    rw [withDensity_apply _ hS, setLIntegral_eq_zero_iff hS (measurable_ofReal_apply hqm)] at hQS
    filter_upwards [hQS] with y hy hp0
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (hy hp0)) (hq y)
  · intro hae; refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs (measurable_ofReal_apply hpm)] at hPs
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs (measurable_ofReal_apply hqm)]
    filter_upwards [hae, hPs] with y himp hy hys
    simp [himp (le_antisymm (ENNReal.ofReal_eq_zero.1 (hy hys)) (hp y))]

private lemma lintegral_withDensity_ofReal_mul {p : Y → ℝ} {g : Y → ℝ≥0∞} {ν : Measure Y}
    (hpm : Measurable p) :
    ∫⁻ y, g y ∂ν.withDensity (fun y ↦ ENNReal.ofReal (p y)) =
      ∫⁻ y, g y * ENNReal.ofReal (p y) ∂ν := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ ν
    (measurable_ofReal_apply hpm).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact lintegral_congr fun y ↦ by rw [Pi.mul_apply, mul_comm]

private lemma rnDeriv_withDensity_ofReal_toReal {f : Y → ℝ} {ν : Measure Y} [SigmaFinite ν]
    (hfm : Measurable f) (hf : ∀ y, 0 ≤ f y) :
    (fun y ↦ ((ν.withDensity (fun y ↦ ENNReal.ofReal (f y))).rnDeriv ν y).toReal) =ᵐ[ν] f := by
  filter_upwards [Measure.rnDeriv_withDensity ν (measurable_ofReal_apply hfm)] with y hy
  rw [hy, ENNReal.toReal_ofReal (hf y)]

private lemma rnDeriv_withDensity_eq_div_of_ac {q p : Y → ℝ} {ν : Measure Y} [SigmaFinite ν]
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν)
    (hQP : ν.withDensity (fun y ↦ ENNReal.ofReal (q y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) :
    (ν.withDensity (fun y ↦ ENNReal.ofReal (q y))).rnDeriv
        (ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) =ᵐ[
          ν.withDensity (fun y ↦ ENNReal.ofReal (p y))]
      fun y ↦ ENNReal.ofReal (q y / p y) := by
  let P := ν.withDensity (fun y ↦ ENNReal.ofReal (p y))
  let r : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (q y / p y)
  have hr_m : Measurable r := ENNReal.measurable_ofReal.comp (hqm.div hpm)
  have _ : IsFiniteMeasure P := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (Filter.Eventually.of_forall hp)]
    exact ENNReal.ofReal_lt_top⟩
  have _ : IsFiniteMeasure (ν.withDensity (fun y ↦ ENNReal.ofReal (q y))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (Filter.Eventually.of_forall hq)]
    exact ENNReal.ofReal_lt_top⟩
  have hae_zero := (withDensity_ac_iff_ae_eq_zero hqm hpm hq hp).1 hQP
  have hQ_eq : ν.withDensity (fun y ↦ ENNReal.ofReal (q y)) = P.withDensity r := by
    ext s hs; dsimp only [P]
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ ν
        (measurable_ofReal_apply hpm).aemeasurable r hs
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [hae_zero] with y hy _
    rcases (hp y).eq_or_lt with hp0 | hp_pos
    · simp [r, ← hp0, hy hp0.symm]
    · change ENNReal.ofReal (q y) = ENNReal.ofReal (p y) * ENNReal.ofReal (q y / p y)
      rw [← ENNReal.ofReal_mul hp_pos.le, mul_div_cancel₀ _ hp_pos.ne']
  change (ν.withDensity (fun y ↦ ENNReal.ofReal (q y))).rnDeriv P =ᵐ[P] r
  rw [hQ_eq]; exact Measure.rnDeriv_withDensity P hr_m

private lemma ereal_integral_add_zero_eq_lintegral {A : Y → EReal} {g : Y → ℝ} {F : Y → ℝ≥0∞}
    {ν : Measure Y} (hAm : Measurable A) (hgm : Measurable g) (hA_bot : ∀ y, A y ≠ ⊥)
    (hA_neg : ∫⁻ y, (-A y).toENNReal ∂ν < ⊤) (hg_int : Integrable g ν)
    (hg_zero : ∫ y, g y ∂ν = 0)
    (hAE : ∀ᵐ y ∂ν, A y + (g y : EReal) = (F y : EReal)) :
    ((∫⁻ y, (A y).toENNReal ∂ν : ℝ≥0∞) : EReal) -
        ((∫⁻ y, (-A y).toENNReal ∂ν : ℝ≥0∞) : EReal) = ((∫⁻ y, F y ∂ν : ℝ≥0∞) : EReal) := by
  let B : Y → EReal := fun y ↦ A y + (g y : EReal)
  have hBm : Measurable B := hAm.add (measurable_coe_real_ereal.comp hgm)
  have hB_pos_ae : (fun y ↦ (B y).toENNReal) =ᵐ[ν] F := by
    filter_upwards [hAE] with y hy; dsimp [B]; rw [hy, EReal.toENNReal_coe]
  have hB_neg_ae : (fun y ↦ (-B y).toENNReal) =ᵐ[ν] fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [hAE] with y hy; dsimp [B]; rw [hy]; simp
  have hB_neg : ∫⁻ y, (-B y).toENNReal ∂ν < ⊤ := by
    rw [lintegral_congr_ae hB_neg_ae, lintegral_zero]; exact ENNReal.zero_lt_top
  have htransf := ereal_integral_affine_transform (A := A) (B := B) hAm hBm hA_bot
    (fun y ↦ EReal.add_ne_bot_iff.2 ⟨hA_bot y, EReal.coe_ne_bot _⟩) hA_neg hB_neg hg_int
    zero_lt_one (fun y ↦ by simp [B])
  rw [EReal.coe_one, one_mul, hg_zero, EReal.coe_zero, add_zero,
    lintegral_congr_ae hB_pos_ae, lintegral_congr_ae hB_neg_ae, lintegral_zero,
    EReal.coe_ennreal_zero, sub_zero] at htransf
  exact htransf.symm

private lemma klDiv_withDensity_eq_lintegral {a b : Y → ℝ} {ν : Measure Y} [SigmaFinite ν]
    (ham : Measurable a) (hbm : Measurable b) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (ha_one : ∫ y, a y ∂ν = 1) (hb_one : ∫ y, b y ∂ν = 1)
    (hab : ν.withDensity (fun y ↦ ENNReal.ofReal (a y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (b y))) :
    (klDiv (ν.withDensity (fun y ↦ ENNReal.ofReal (a y)))
      (ν.withDensity (fun y ↦ ENNReal.ofReal (b y))) : EReal) =
      ((∫⁻ y, ENNReal.ofReal (klFun (a y / b y) * b y) ∂ν : ℝ≥0∞) : EReal) := by
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one ha ha_one
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hb hb_one
  have hrn := rnDeriv_withDensity_eq_div_of_ac ham hbm ha hb
    (integrable_of_integral_eq_one ha_one) (integrable_of_integral_eq_one hb_one) hab
  rw [klDiv_eq_lintegral_klFun_of_ac hab]; congr 1
  have hcongr : (fun y ↦ ENNReal.ofReal (klFun ((ν.withDensity (fun y ↦
      ENNReal.ofReal (a y))).rnDeriv (ν.withDensity (fun y ↦ ENNReal.ofReal (b y))) y).toReal))
      =ᵐ[ν.withDensity (fun y ↦ ENNReal.ofReal (b y))]
      fun y ↦ ENNReal.ofReal (klFun (a y / b y)) := by
    filter_upwards [hrn] with y hy; rw [hy, ENNReal.toReal_ofReal (div_nonneg (ha y) (hb y))]
  rw [lintegral_congr_ae hcongr, lintegral_withDensity_ofReal_mul hbm]
  exact lintegral_congr fun y ↦ by
    rw [← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg (ha y) (hb y)))]

private lemma unnormAlphaDiv_eq_top_of_not_ac {α : ℝ} {q p a b : Y → ℝ} {ν : Measure Y}
    (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν)
    (ham : Measurable a) (hbm : Measurable b) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (hnot : ¬ ν.withDensity (fun y ↦ ENNReal.ofReal (a y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (b y)))
    (htop : ∀ y, b y = 0 → 0 < a y → alphaDivPersp α (q y) (p y) = ⊤) :
    unnormAlphaDiv α q p ν = ⊤ := by
  have hneg := lintegral_neg_alphaDivPersp_lt_top α hq hp hq_int hp_int
  have hnot_ae : ¬ ∀ᵐ y ∂ν, b y = 0 → a y = 0 :=
    mt (withDensity_ac_iff_ae_eq_zero ham hbm ha hb).2 hnot
  let S : Set Y := {y | b y = 0 ∧ 0 < a y}
  have hS : MeasurableSet S :=
    (hbm (measurableSet_singleton 0)).inter (measurableSet_lt measurable_const ham)
  have hνS : ν S ≠ 0 := by
    intro hS0; apply hnot_ae; rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hS0
    simp only [not_imp, mem_ofPred_eq] at hy
    exact ⟨hy.1, lt_of_le_of_ne (ha y) (Ne.symm hy.2)⟩
  have hpos_top : ∫⁻ y, (alphaDivPersp α (q y) (p y)).toENNReal ∂ν = ⊤ := by
    rw [← top_le_iff]
    calc (∞ : ℝ≥0∞) = ⊤ * ν S := (ENNReal.top_mul hνS).symm
      _ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂ν := (setLIntegral_const S ⊤).symm
      _ ≤ ∫⁻ y in S, (alphaDivPersp α (q y) (p y)).toENNReal ∂ν :=
          setLIntegral_mono' hS fun y hy ↦ by rw [htop y hy.1 hy.2, EReal.toENNReal_top]
      _ ≤ ∫⁻ y, (alphaDivPersp α (q y) (p y)).toENNReal ∂ν := setLIntegral_le_lintegral _ _
  rw [unnormAlphaDiv_def, hpos_top, EReal.coe_ennreal_top,
    EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.2 hneg.ne)]

/-- **Order-zero bridge to inclusive Kullback–Leibler divergence**: for normalized nonnegative
measurable densities $q, p$ with $Q = q \cdot \nu$ and $P = p \cdot \nu$,
$D_0(q \Vert p; \nu) = D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem unnormAlphaDiv_zero_eq_klDiv {q p : Y → ℝ} {ν : Measure Y} [SigmaFinite ν]
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_one : ∫ y, q y ∂ν = 1) (hp_one : ∫ y, p y ∂ν = 1) :
    unnormAlphaDiv 0 q p ν =
      (klDiv (ν.withDensity (fun y ↦ ENNReal.ofReal (p y)))
        (ν.withDensity (fun y ↦ ENNReal.ofReal (q y))) : EReal) := by
  have hq_int := integrable_of_integral_eq_one hq_one
  have hp_int := integrable_of_integral_eq_one hp_one
  by_cases hPQ : ν.withDensity (fun y ↦ ENNReal.ofReal (p y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (q y))
  · rw [klDiv_withDensity_eq_lintegral hpm hqm hp hq hp_one hq_one hPQ, unnormAlphaDiv_def]
    refine ereal_integral_add_zero_eq_lintegral (g := fun y ↦ q y - p y)
      ((measurable_alphaDivPersp 0).comp (hqm.prodMk hpm)) (hqm.sub hpm)
      (fun y ↦ alphaDivPersp_ne_bot 0 (q y) (p y))
      (lintegral_neg_alphaDivPersp_lt_top 0 hq hp hq_int hp_int)
      (by simpa only [Pi.sub_def] using hq_int.sub hp_int)
      (by rw [integral_sub hq_int hp_int, hq_one, hp_one, sub_self]) ?_
    filter_upwards [(withDensity_ac_iff_ae_eq_zero hpm hqm hp hq).1 hPQ] with y hy
    rw [EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (klFun_nonneg (div_nonneg (hp y) (hq y))) (hq y))]
    rcases (hq y).eq_or_lt with hq0 | hq_pos
    · simp [alphaDivPersp_def, ← hq0, hy hq0.symm]
    · rcases (hp y).eq_or_lt with hp0 | hp_pos
      · simp [alphaDivPersp_def, ← hp0, not_le.2 hq_pos, klFun_zero]
      · rw [alphaDivPersp_of_pos 0 hq_pos hp_pos, ← EReal.coe_add, EReal.coe_eq_coe_iff,
          alphaDivGen_zero, klFun_apply, show Real.log (p y / q y) = -Real.log (q y / p y) by
            rw [← Real.log_inv, inv_div]]
        field_simp [hq_pos.ne', hp_pos.ne']; ring
  · rw [klDiv_of_not_ac hPQ]
    exact unnormAlphaDiv_eq_top_of_not_ac hq hp hq_int hp_int hpm hqm hp hq hPQ fun y hq0 hp_pos ↦
      by simp [alphaDivPersp_def, hq0, not_le.2 hp_pos]

/-- **Order-one bridge to exclusive Kullback–Leibler divergence**: for normalized nonnegative
measurable densities $q, p$ with $Q = q \cdot \nu$ and $P = p \cdot \nu$,
$D_1(q \Vert p; \nu) = D_{\mathrm{KL}}(Q \Vert P)$. -/
theorem unnormAlphaDiv_one_eq_klDiv {q p : Y → ℝ} {ν : Measure Y} [SigmaFinite ν]
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_one : ∫ y, q y ∂ν = 1) (hp_one : ∫ y, p y ∂ν = 1) :
    unnormAlphaDiv 1 q p ν =
      (klDiv (ν.withDensity (fun y ↦ ENNReal.ofReal (q y)))
        (ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) : EReal) := by
  have hq_int := integrable_of_integral_eq_one hq_one
  have hp_int := integrable_of_integral_eq_one hp_one
  by_cases hQP : ν.withDensity (fun y ↦ ENNReal.ofReal (q y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (p y))
  · rw [klDiv_withDensity_eq_lintegral hqm hpm hq hp hq_one hp_one hQP, unnormAlphaDiv_def]
    refine ereal_integral_add_zero_eq_lintegral (g := fun y ↦ p y - q y)
      ((measurable_alphaDivPersp 1).comp (hqm.prodMk hpm)) (hpm.sub hqm)
      (fun y ↦ alphaDivPersp_ne_bot 1 (q y) (p y))
      (lintegral_neg_alphaDivPersp_lt_top 1 hq hp hq_int hp_int)
      (by simpa only [Pi.sub_def] using hp_int.sub hq_int)
      (by rw [integral_sub hp_int hq_int, hp_one, hq_one, sub_self]) ?_
    filter_upwards [(withDensity_ac_iff_ae_eq_zero hqm hpm hq hp).1 hQP] with y hy
    rw [EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (klFun_nonneg (div_nonneg (hq y) (hp y))) (hp y))]
    rcases (hp y).eq_or_lt with hp0 | hp_pos
    · simp [alphaDivPersp_def, ← hp0, hy hp0.symm]
    · rcases (hq y).eq_or_lt with hq0 | hq_pos
      · simp [alphaDivPersp_def, ← hq0, not_le.2 hp_pos, klFun_zero,
          (by norm_num : ¬ (1 : ℝ) ≤ 0)]
      · rw [alphaDivPersp_of_pos 1 hq_pos hp_pos, ← EReal.coe_add, EReal.coe_eq_coe_iff,
          alphaDivGen_one, klFun_apply]
        field_simp [hp_pos.ne']; ring
  · rw [klDiv_of_not_ac hQP]
    exact unnormAlphaDiv_eq_top_of_not_ac hq hp hq_int hp_int hqm hpm hq hp hQP fun y hp0 hq_pos ↦
      by simp [alphaDivPersp_def, hp0, not_le.2 hq_pos]

/-- **Order-$\alpha \in (0, 1)$ bridge to `deltaDiv`**: for normalized nonnegative measurable
densities $q, p$ with $Q = q \cdot \nu$ and $P = p \cdot \nu$,
$D_\alpha(q \Vert p; \nu) = D^{(\alpha)}(Q \Vert P)$. -/
theorem unnormAlphaDiv_eq_deltaDiv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {q p : Y → ℝ} {ν : Measure Y} [SigmaFinite ν]
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_one : ∫ y, q y ∂ν = 1) (hp_one : ∫ y, p y ∂ν = 1) :
    unnormAlphaDiv α q p ν =
      (ENNReal.ofReal (deltaDiv α
        (ν.withDensity (fun y ↦ ENNReal.ofReal (q y)))
        (ν.withDensity (fun y ↦ ENNReal.ofReal (p y)))) : EReal) := by
  have hq_int := integrable_of_integral_eq_one hq_one
  have hp_int := integrable_of_integral_eq_one hp_one
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hq hq_one
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hp hp_one
  have hdelta_eq : deltaDiv α (ν.withDensity (fun y ↦ ENNReal.ofReal (q y)))
      (ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) = deltaDivDensity α q p ν := by
    rw [deltaDiv_eq_deltaDivDensity ⟨hα₀, hα₁⟩
      (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _),
      deltaDivDensity_def, deltaDivDensity_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [rnDeriv_withDensity_ofReal_toReal hqm hq,
      rnDeriv_withDensity_ofReal_toReal hpm hp] with y hyQ hyP; rw [hyQ, hyP]
  have hprod_int := integrable_rpow_mul_rpow_of_Ioo hα₀ hα₁ hqm hpm hq hp hq_int hp_int
  have hreal_eq : unnormAlphaDivReal α q p ν =
      deltaDiv α (ν.withDensity (fun y ↦ ENNReal.ofReal (q y)))
        (ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) := by
    rw [hdelta_eq, deltaDivDensity_eq_one_sub_integral_div ⟨hα₀, hα₁⟩
      (Filter.Eventually.of_forall hq) (Filter.Eventually.of_forall hp)
      hq_int hp_int hq_one hp_one, unnormAlphaDivReal_def,
      show (fun y ↦ alphaDivPerspReal α (q y) (p y)) =
          fun y ↦ (q y ^ α * p y ^ (1 - α) - p y) / (α * (α - 1)) from
        funext fun y ↦ alphaDivPerspReal_eq_of_Ioo hα₀ hα₁ (hq y) (hp y),
      integral_div, integral_sub hprod_int hp_int, hp_one]
    field_simp [hα₀.ne', sub_ne_zero.2 hα₁.ne, sub_ne_zero.2 hα₁.ne']; ring
  rw [unnormAlphaDiv_eq_coe_integral α (Filter.Eventually.of_forall fun y ↦
      alphaDivPersp_eq_of_Ioo hα₀ hα₁ (hq y) (hp y))
    (integrable_alphaDivPerspReal_of_Ioo hα₀ hα₁ hqm hpm hq hp hq_int hp_int),
    hreal_eq, EReal.coe_ennreal_ofReal, max_eq_left (deltaDiv_nonneg ⟨hα₀, hα₁⟩ _ _)]

private lemma tendsto_rpow_nhdsGT_zero_atTop {α : ℝ} (hα : α < 0) :
    Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[>] 0) atTop := by
  have htend : Tendsto (fun s : ℝ ↦ s ^ (-α)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (neg_pos.2 hα).ne'] using
      (Real.continuousAt_rpow_const 0 (-α) (Or.inr (neg_pos.2 hα).le)).tendsto.mono_left
        nhdsWithin_le_nhds
  refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨htend,
    eventually_nhdsWithin_of_forall fun _ hs ↦ Real.rpow_pos_of_pos hs (-α)⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, Real.rpow_neg hs.le, inv_inv]

private lemma fDivShifted_alphaDivGen_zero (α : ℝ) :
    let a : ℝ := if α = 1 then 1 else (α - 1)⁻¹
    fDivShifted (alphaDivGen α) a 0 =
      if α ≤ 0 then ⊤ else ENNReal.ofReal (alphaDivGen α 0 + a) := by
  intro a; rw [fDivShifted_of_nonpos (alphaDivGen α) a le_rfl]
  by_cases hα₀ : α ≤ 0
  · rw [ite_eq_left hα₀, iSup_eq_top]; intro b hb
    have htend : Tendsto (fun s : ℝ ↦ alphaDivGen α s - a * (s - 1)) (𝓝[>] 0) atTop := by
      have hlin : Tendsto (fun s : ℝ ↦ -(a * (s - 1))) (𝓝[>] 0) (𝓝 a) := by
        simpa using ((by fun_prop : Continuous fun s : ℝ ↦ -(a * (s - 1))).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      by_cases h0 : α = 0
      · subst h0; simp_rw [alphaDivGen_zero, sub_eq_add_neg]
        exact (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_add hlin
      · have hα_neg : α < 0 := lt_of_le_of_ne hα₀ h0
        simp_rw [alphaDivGen_of_ne h0 (hα_neg.trans zero_lt_one).ne, div_eq_mul_inv,
          sub_eq_add_neg]
        exact (Tendsto.atTop_mul_const
          (inv_pos.2 (mul_pos_of_neg_of_neg hα_neg (sub_neg.2 (hα_neg.trans zero_lt_one))))
          ((tendsto_rpow_nhdsGT_zero_atTop hα_neg).atTop_add tendsto_const_nhds)).atTop_add hlin
    obtain ⟨s, hs_gt, hs_mem⟩ := ((htend.eventually_gt_atTop (b.toReal + 1)).and
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    refine ⟨⟨s, hs_mem⟩, ?_⟩; rw [← ENNReal.ofReal_toReal hb.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := b)])).2
      (by linarith)
  · rw [ite_eq_right hα₀]; have hα_pos : 0 < α := lt_of_not_ge hα₀
    refine le_antisymm (iSup_le fun s ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · by_cases h1 : α = 1
      · subst h1
        rw [show a = 1 by simp [a], alphaDivGen_one, alphaDivGen_one, zero_mul, zero_add]
        linarith [mul_nonpos_of_nonneg_of_nonpos s.2.1.le (Real.log_nonpos s.2.1.le s.2.2.le),
          s.2.1]
      · rw [show a = (α - 1)⁻¹ by simp [a, h1], alphaDivGen_of_ne hα_pos.ne' h1,
          alphaDivGen_of_ne hα_pos.ne' h1, Real.zero_rpow hα_pos.ne']
        have hdiff : ((-1 : ℝ) / (α * (α - 1)) + (α - 1)⁻¹) -
            ((s.1 ^ α - 1) / (α * (α - 1)) - (α - 1)⁻¹ * (s.1 - 1)) =
            (α * s.1 - s.1 ^ α) / (α * (α - 1)) := by
          field_simp [hα_pos.ne', sub_ne_zero.2 h1]; ring
        have hnn : 0 ≤ (α * s.1 - s.1 ^ α) / (α * (α - 1)) := by
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have h1' := Real.rpow_le_rpow_of_exponent_ge s.2.1 s.2.2.le hlt.le
            rw [Real.rpow_one] at h1'
            exact div_nonneg_of_nonpos (by linarith [mul_le_mul_of_nonneg_right hlt.le s.2.1.le])
              (mul_neg_of_pos_of_neg hα_pos (sub_neg.2 hlt)).le
          · have h1' := (Real.rpow_le_rpow_of_exponent_ge s.2.1 s.2.2.le hgt.le).trans_eq
              (Real.rpow_one s.1)
            exact div_nonneg (by linarith [mul_le_mul_of_nonneg_right hgt.le s.2.1.le])
              (mul_pos hα_pos (sub_pos.2 hgt)).le
        linarith
    · have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (alphaDivGen α s - a * (s - 1)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (alphaDivGen α 0 + a))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hcont : ContinuousAt (fun s : ℝ ↦ alphaDivGen α s - a * (s - 1)) 0 := by
          by_cases h1 : α = 1
          · subst h1; simp_rw [alphaDivGen_one]
            exact (Real.continuous_mul_log.sub (by fun_prop)).continuousAt
          · simp_rw [alphaDivGen_of_ne hα_pos.ne' h1]
            exact (((continuousAt_id.rpow_const (Or.inr hα_pos.le)).sub
              continuousAt_const).div_const _).sub
              (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        exact (show alphaDivGen α 0 - a * (0 - 1 : ℝ) = alphaDivGen α 0 + a by ring) ▸
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
      exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦
        ENNReal.ofReal (alphaDivGen α u.1 - a * (u.1 - 1))) ⟨s, hs⟩

/-- **Csiszár $f$-divergence bridge**: for normalized nonnegative measurable densities $q, p$ with
$Q = q \cdot \nu$, $P = p \cdot \nu$, and $Q \ll P$,
$D_\alpha(q \Vert p; \nu) = D_{f_\alpha}(Q \Vert P)$ for all $\alpha \in \mathbb{R}$. -/
theorem unnormAlphaDiv_eq_fDiv (α : ℝ) {q p : Y → ℝ} {ν : Measure Y} [SigmaFinite ν]
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y)
    (hq_one : ∫ y, q y ∂ν = 1) (hp_one : ∫ y, p y ∂ν = 1)
    (hQP : ν.withDensity (fun y ↦ ENNReal.ofReal (q y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) :
    unnormAlphaDiv α q p ν =
      (fDiv (alphaDivGen α)
        (ν.withDensity (fun y ↦ ENNReal.ofReal (q y)))
        (ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) : EReal) := by
  have hq_int := integrable_of_integral_eq_one hq_one
  have hp_int := integrable_of_integral_eq_one hp_one
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hq hq_one
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hp hp_one
  let a : ℝ := if α = 1 then 1 else (α - 1)⁻¹
  have ha : ∀ t > 0, a * (t - 1) ≤ alphaDivGen α t := fun t ht ↦ by
    by_cases h1 : α = 1
    · simpa [a, h1] using sub_one_le_alphaDivGen_one ht.le
    · simpa [a, h1, div_eq_inv_mul] using sub_one_div_le_alphaDivGen h1 ht
  have hfDiv_eq : (fDiv (alphaDivGen α) (ν.withDensity (fun y ↦ ENNReal.ofReal (q y)))
      (ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) : EReal) =
      ((∫⁻ y, fDivShifted (alphaDivGen α) a (q y / p y) * ENNReal.ofReal (p y) ∂ν : ℝ≥0∞) :
        EReal) := by
    rw [fDiv_eq_lintegral_of_subgrad (convexOn_alphaDivGen α) (alphaDivGen_one_pt α) ha hQP]
    congr 1
    have hcongr : (fun y ↦ fDivShifted (alphaDivGen α) a ((ν.withDensity (fun y ↦
        ENNReal.ofReal (q y))).rnDeriv (ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) y).toReal)
        =ᵐ[ν.withDensity (fun y ↦ ENNReal.ofReal (p y))]
        fun y ↦ fDivShifted (alphaDivGen α) a (q y / p y) := by
      filter_upwards [rnDeriv_withDensity_eq_div_of_ac hqm hpm hq hp hq_int hp_int hQP] with y hy
      rw [hy, ENNReal.toReal_ofReal (div_nonneg (hq y) (hp y))]
    rw [lintegral_congr_ae hcongr, lintegral_withDensity_ofReal_mul hpm]
  let g : Y → ℝ := fun y ↦ -a * (q y - p y)
  rw [hfDiv_eq, unnormAlphaDiv_def]
  refine ereal_integral_add_zero_eq_lintegral (g := g)
    ((measurable_alphaDivPersp α).comp (hqm.prodMk hpm)) ((hqm.sub hpm).const_mul (-a))
    (fun y ↦ alphaDivPersp_ne_bot α (q y) (p y))
    (lintegral_neg_alphaDivPersp_lt_top α hq hp hq_int hp_int)
    (by simpa only [Pi.sub_def] using (hq_int.sub hp_int).const_mul (-a))
    (by dsimp [g]; rw [integral_const_mul, integral_sub hq_int hp_int, hq_one, hp_one, sub_self,
      mul_zero]) ?_
  filter_upwards [(withDensity_ac_iff_ae_eq_zero hqm hpm hq hp).1 hQP] with y hy
  rcases (hp y).eq_or_lt with hp0 | hp_pos
  · have hq0 : q y = 0 := hy hp0.symm; dsimp [g]; rw [← hp0, hq0]; simp [alphaDivPersp_def]
  · have hpp_ne0 : ENNReal.ofReal (p y) ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
    rcases (hq y).eq_or_lt with hq0 | hq_pos
    · have hg_y : g y = a * p y := by dsimp [g]; rw [← hq0]; ring
      rw [← hq0, zero_div, fDivShifted_alphaDivGen_zero α, hg_y]
      by_cases hα₀ : α ≤ 0
      · rw [ite_eq_left hα₀, ENNReal.top_mul hpp_ne0, EReal.coe_ennreal_top, alphaDivPersp_def,
          ite_eq_left le_rfl, ite_eq_right (not_le.2 hp_pos), ite_eq_left hα₀, EReal.top_add_coe]
      · have hα_pos : 0 < α := lt_of_not_ge hα₀
        have h0_nn : 0 ≤ alphaDivGen α 0 + a := by
          by_cases h1 : α = 1
          · subst h1; simp [a]
          · rw [show a = (α - 1)⁻¹ by simp [a, h1], alphaDivGen_of_ne hα_pos.ne' h1,
              Real.zero_rpow hα_pos.ne']
            exact (show ((0 : ℝ) - 1) / (α * (α - 1)) + (α - 1)⁻¹ = α⁻¹ by
              field_simp [hα_pos.ne', sub_ne_zero.2 h1]; ring) ▸ (inv_pos.2 hα_pos).le
        rw [ite_eq_right hα₀, show (if α = 1 then (1 : ℝ) else (α - 1)⁻¹) = a from rfl,
          alphaDivPersp_def, ite_eq_left le_rfl, ite_eq_right (not_le.2 hp_pos),
          ite_eq_right hα₀, ← EReal.coe_add, ← ENNReal.ofReal_mul h0_nn, EReal.coe_ennreal_ofReal,
          max_eq_left (mul_nonneg h0_nn hp_pos.le), EReal.coe_eq_coe_iff]; ring
    · rw [alphaDivPersp_of_pos α hq_pos hp_pos,
        fDivShifted_of_pos (alphaDivGen α) a (div_pos hq_pos hp_pos),
        ← ENNReal.ofReal_mul (sub_nonneg.2 (ha _ (div_pos hq_pos hp_pos))),
        EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg (sub_nonneg.2 (ha _ (div_pos hq_pos hp_pos))) hp_pos.le),
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      dsimp [g]; field_simp [hp_pos.ne']; ring

end DivergenceBridges

/-! ### Amari–Rényi divergence `amariRenyiDiv` -/

section AmariRenyi

variable {Y : Type*} [MeasurableSpace Y]

/-- **Amari–Rényi divergence** $D_\alpha^{\mathrm{AR}}(Q \Vert P)$ across all real orders
$\alpha \in \mathbb{R}$, equal to `klDiv P Q` at $\alpha = 0$,
$\alpha^{-1} D_\alpha^{\mathrm{neg}}(Q \Vert P)$ for $\alpha < 0$, and
$\alpha^{-1} D_\alpha(Q \Vert P)$ for $\alpha > 0$. -/
noncomputable def amariRenyiDiv (α : ℝ) (Q P : Measure Y) : EReal :=
  if α = 0 then (klDiv P Q : EReal)
  else if α < 0 then ((α⁻¹ : ℝ) : EReal) * negRenyiDiv α Q P
  else ((α⁻¹ : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) Q P : EReal)

/-- Definitional unfolding of `amariRenyiDiv`. -/
theorem amariRenyiDiv_def (α : ℝ) (Q P : Measure Y) :
    amariRenyiDiv α Q P =
      if α = 0 then (klDiv P Q : EReal)
      else if α < 0 then ((α⁻¹ : ℝ) : EReal) * negRenyiDiv α Q P
      else ((α⁻¹ : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) Q P : EReal) := by rfl

/-- At order $\alpha = 0$, `amariRenyiDiv 0 Q P = (klDiv P Q : EReal)`. -/
@[simp, grind =]
theorem amariRenyiDiv_zero (Q P : Measure Y) :
    amariRenyiDiv 0 Q P = (klDiv P Q : EReal) := by simp [amariRenyiDiv_def]

/-- At order $\alpha = 1$, `amariRenyiDiv 1 Q P = (klDiv Q P : EReal)`. -/
@[simp, grind =]
theorem amariRenyiDiv_one (Q P : Measure Y) :
    amariRenyiDiv 1 Q P = (klDiv Q P : EReal) := by simp [amariRenyiDiv_def]

/-- For negative order $\alpha < 0$,
`amariRenyiDiv α Q P = ((α⁻¹ : ℝ) : EReal) * negRenyiDiv α Q P`. -/
theorem amariRenyiDiv_of_neg {α : ℝ} (hα : α < 0) (Q P : Measure Y) :
    amariRenyiDiv α Q P = ((α⁻¹ : ℝ) : EReal) * negRenyiDiv α Q P := by
  rw [amariRenyiDiv_def, ite_eq_right hα.ne, ite_eq_left hα]

/-- For positive order $\alpha > 0$,
`amariRenyiDiv α Q P = ((α⁻¹ : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) Q P : EReal)`. -/
theorem amariRenyiDiv_of_pos {α : ℝ} (hα : 0 < α) (Q P : Measure Y) :
    amariRenyiDiv α Q P = ((α⁻¹ : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) Q P : EReal) := by
  rw [amariRenyiDiv_def, ite_eq_right hα.ne', ite_eq_right (not_lt.2 hα.le)]

/-- **Nonnegativity of Amari–Rényi divergence**: for any probability measures $Q, P$ and any
$\alpha \in \mathbb{R}$, $0 \le D_\alpha^{\mathrm{AR}}(Q \Vert P)$. -/
theorem amariRenyiDiv_nonneg (α : ℝ) (Q P : Measure Y)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    0 ≤ amariRenyiDiv α Q P := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [amariRenyiDiv_of_neg hneg]
    have hinv : α⁻¹ < 0 := inv_lt_zero.2 hneg
    have hnr := negRenyiDiv_nonpos (ν := Q) (μ := P) hneg
    cases h : negRenyiDiv α Q P with
    | bot => rw [EReal.coe_mul_bot_of_neg hinv]; exact le_top
    | coe r =>
      rw [h, EReal.coe_nonpos] at hnr; rw [← EReal.coe_mul, EReal.coe_nonneg]
      exact mul_nonneg_of_nonpos_of_nonpos hinv.le hnr
    | top => rw [h] at hnr; exact absurd hnr (not_le_of_gt (EReal.coe_lt_top 0))
  · rw [amariRenyiDiv_zero]; exact EReal.coe_ennreal_nonneg _
  · rw [amariRenyiDiv_of_pos hpos]
    exact mul_nonneg (EReal.coe_nonneg.2 (inv_pos.2 hpos).le) (EReal.coe_ennreal_nonneg _)

/-- **Positive definiteness of Amari–Rényi divergence**: for any probability measures $Q, P$ and
any $\alpha \in \mathbb{R}$, $D_\alpha^{\mathrm{AR}}(Q \Vert P) = 0$ if and only if $Q = P$. -/
theorem amariRenyiDiv_eq_zero_iff (α : ℝ) (Q P : Measure Y)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    amariRenyiDiv α Q P = 0 ↔ Q = P := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [amariRenyiDiv_of_neg hneg, ← negRenyiDiv_eq_zero_iff hneg]
    have hinv : α⁻¹ < 0 := inv_lt_zero.2 hneg
    cases negRenyiDiv α Q P with
    | bot => simp [EReal.coe_mul_bot_of_neg hinv]
    | coe r =>
      rw [← EReal.coe_mul, EReal.coe_eq_zero, EReal.coe_eq_zero, mul_eq_zero,
        or_iff_right hinv.ne]
    | top => simp [EReal.coe_mul_top_of_neg hinv]
  · rw [amariRenyiDiv_zero, EReal.coe_ennreal_eq_zero, klDiv_eq_zero_iff, eq_comm]
  · rw [amariRenyiDiv_of_pos hpos,
      ← renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 hpos).ne' (μ := Q) (ν := P)]
    have hpos_inv : 0 < α⁻¹ := inv_pos.2 hpos
    by_cases htop : renyiDiv (ENNReal.ofReal α) Q P = ⊤
    · rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hpos_inv]; simp
    · rw [coe_ennreal_eq_coe_toReal htop, ← EReal.coe_mul, EReal.coe_eq_zero, mul_eq_zero,
        or_iff_right hpos_inv.ne', ENNReal.toReal_eq_zero_iff, or_iff_left htop]

/-- Self-vanishing of `amariRenyiDiv` for any probability measure $P$ and $\alpha \in \mathbb{R}$.
-/
@[simp, grind =]
theorem amariRenyiDiv_self (α : ℝ) (P : Measure Y) [IsProbabilityMeasure P] :
    amariRenyiDiv α P P = 0 :=
  (amariRenyiDiv_eq_zero_iff α P P).2 rfl

end AmariRenyi

/-! ### Non-vacuity and infinite-boundary witnesses on `Bool` -/

section Witnesses

/-- **Concrete finite interior and infinite-boundary witness on `Bool`**: with respect to
counting measure $\nu = \mathrm{count}$ on `Bool`, there exist normalized nonnegative densities
$(q, p)$ with $D_{1/2}(q \Vert q; \nu) = 0$ and
$0 < D_{1/2}(q \Vert p; \nu) = 4 - (\sqrt{2} + \sqrt{6}) < \infty$, together with normalized
densities $(q_0, p_0)$ witnessing $D_0(q_0 \Vert p_0; \nu) = \infty$ while
$D_1(q_0 \Vert p_0; \nu) = \log 2 < \infty$. -/
theorem exists_bool_unnormAlphaDiv_witness :
    (∃ (q p : Bool → ℝ), Measurable q ∧ Measurable p ∧ (∀ b, 0 ≤ q b) ∧ (∀ b, 0 ≤ p b) ∧
      Integrable q Measure.count ∧ Integrable p Measure.count ∧
      (∫ b, q b ∂Measure.count = 1) ∧ (∫ b, p b ∂Measure.count = 1) ∧
      unnormAlphaDiv (1 / 2) q q Measure.count = 0 ∧
      unnormAlphaDiv (1 / 2) q p Measure.count = ((4 - (√2 + √6) : ℝ) : EReal) ∧
      0 < unnormAlphaDiv (1 / 2) q p Measure.count ∧
      unnormAlphaDiv (1 / 2) q p Measure.count < ⊤) ∧
    (∃ (q₀ p₀ : Bool → ℝ), Measurable q₀ ∧ Measurable p₀ ∧ (∀ b, 0 ≤ q₀ b) ∧ (∀ b, 0 ≤ p₀ b) ∧
      Integrable q₀ Measure.count ∧ Integrable p₀ Measure.count ∧
      (∫ b, q₀ b ∂Measure.count = 1) ∧ (∫ b, p₀ b ∂Measure.count = 1) ∧
      unnormAlphaDiv 0 q₀ p₀ Measure.count = ⊤ ∧
      unnormAlphaDiv 1 q₀ p₀ Measure.count = ((Real.log 2 : ℝ) : EReal)) := by
  have _ : IsFiniteMeasure (Measure.count : Measure Bool) := ⟨by simp⟩
  let q : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let p : Bool → ℝ := fun _ ↦ 1 / 2
  have hq_nn : ∀ b, 0 ≤ q b := fun b ↦ by cases b <;> norm_num [q]
  have hp_nn : ∀ b, 0 ≤ p b := fun _ ↦ by norm_num [p]
  have hq_one : ∫ b, q b ∂Measure.count = 1 := by
    rw [integral_fintype .of_finite, Fintype.sum_bool]; norm_num [q]
  have hp_one : ∫ b, p b ∂Measure.count = 1 := by
    rw [integral_fintype .of_finite, Fintype.sum_bool]; norm_num [p]
  have ⟨h12₀, h12₁⟩ : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hqq : unnormAlphaDiv (1 / 2) q q Measure.count = 0 := by
    rw [unnormAlphaDiv_eq_coe_integral (1 / 2) (Filter.Eventually.of_forall fun b ↦
          alphaDivPersp_eq_of_Ioo h12₀ h12₁ (hq_nn b) (hq_nn b))
        (integrable_alphaDivPerspReal_of_Ioo h12₀ h12₁ .of_discrete .of_discrete hq_nn hq_nn
          .of_finite .of_finite),
      unnormAlphaDivReal_def, integral_fintype .of_finite, Fintype.sum_bool]
    dsimp [q]; norm_num [alphaDivPerspReal_apply]
  have hqp_val : unnormAlphaDiv (1 / 2) q p Measure.count = ((4 - (√2 + √6) : ℝ) : EReal) := by
    rw [unnormAlphaDiv_eq_coe_integral (1 / 2) (Filter.Eventually.of_forall fun b ↦
          alphaDivPersp_eq_of_Ioo h12₀ h12₁ (hq_nn b) (hp_nn b))
        (integrable_alphaDivPerspReal_of_Ioo h12₀ h12₁ .of_discrete .of_discrete hq_nn hp_nn
          .of_finite .of_finite),
      EReal.coe_eq_coe_iff, unnormAlphaDivReal_def, integral_fintype .of_finite, Fintype.sum_bool,
      alphaDivPerspReal_eq_of_Ioo h12₀ h12₁ (hq_nn false) (hp_nn false),
      alphaDivPerspReal_eq_of_Ioo h12₀ h12₁ (hq_nn true) (hp_nn true)]
    have ha : √(1 / 2 : ℝ) = √2 / 2 := by
      rw [eq_div_iff two_ne_zero]
      nth_rw 2 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hb : √(3 / 4 : ℝ) = √3 / 2 := by
      rw [Real.sqrt_div (by norm_num),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hprod : (√3 / 2) * (√2 / 2) = √6 / 4 := by
      rw [div_mul_div_comm, ← Real.sqrt_mul (by norm_num)]; norm_num
    dsimp [q, p]; norm_num; simp only [← Real.sqrt_eq_rpow, ha, hb]; linarith [hprod]
  have hqp_pos : 0 < unnormAlphaDiv (1 / 2) q p Measure.count := by
    rw [hqp_val, EReal.coe_pos]
    linarith [(Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num)),
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (6 : ℝ) < (5 / 2) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))]
  let q₀ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let p₀ : Bool → ℝ := fun _ ↦ 1 / 2
  have hq₀_nn : ∀ b, 0 ≤ q₀ b := fun b ↦ by cases b <;> norm_num [q₀]
  have hp₀_nn : ∀ b, 0 ≤ p₀ b := fun _ ↦ by norm_num [p₀]
  have hq₀_one : ∫ b, q₀ b ∂Measure.count = 1 := by
    rw [integral_fintype .of_finite, Fintype.sum_bool]; norm_num [q₀]
  have hp₀_one : ∫ b, p₀ b ∂Measure.count = 1 := by
    rw [integral_fintype .of_finite, Fintype.sum_bool]; norm_num [p₀]
  have h0_top : unnormAlphaDiv 0 q₀ p₀ Measure.count = ⊤ := by
    rw [unnormAlphaDiv_def, show ∫⁻ b, (alphaDivPersp 0 (q₀ b) (p₀ b)).toENNReal ∂Measure.count =
          ⊤ by
        rw [lintegral_fintype, Fintype.sum_bool]
        simp [show alphaDivPersp 0 (q₀ false) (p₀ false) = ⊤ by simp [q₀, p₀, alphaDivPersp_def]],
      EReal.coe_ennreal_top, EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.2
        (lintegral_neg_alphaDivPersp_lt_top 0 hq₀_nn hp₀_nn .of_finite .of_finite).ne)]
  have h1_val : unnormAlphaDiv 1 q₀ p₀ Measure.count = ((Real.log 2 : ℝ) : EReal) := by
    have hfalse : alphaDivPersp 1 (q₀ false) (p₀ false) = 0 := by simp [q₀, p₀, alphaDivPersp_def]
    have htrue : alphaDivPersp 1 (q₀ true) (p₀ true) = ((Real.log 2 : ℝ) : EReal) := by
      rw [show q₀ true = 1 by rfl, show p₀ true = 1 / 2 by rfl,
        alphaDivPersp_of_pos 1 zero_lt_one (by norm_num), alphaDivGen_one]
      norm_num; rw [← EReal.coe_mul, ← EReal.coe_mul,
        show (2 : ℝ) * Real.log 2 * (1 / 2) = Real.log 2 by ring]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    rw [unnormAlphaDiv_def, show ∫⁻ b, (alphaDivPersp 1 (q₀ b) (p₀ b)).toENNReal ∂Measure.count =
          ENNReal.ofReal (Real.log 2) by
        rw [lintegral_fintype, Fintype.sum_bool, hfalse, htrue]; simp,
      show ∫⁻ b, (-alphaDivPersp 1 (q₀ b) (p₀ b)).toENNReal ∂Measure.count = 0 by
        rw [lintegral_fintype, Fintype.sum_bool, hfalse, htrue, ← EReal.coe_neg]; simp [hlog2],
      EReal.coe_ennreal_zero, sub_zero, EReal.coe_ennreal_ofReal, max_eq_left hlog2]
  exact ⟨⟨q, p, .of_discrete, .of_discrete, hq_nn, hp_nn, .of_finite, .of_finite, hq_one, hp_one,
      hqq, hqp_val, hqp_pos, hqp_val ▸ EReal.coe_lt_top _⟩,
    ⟨q₀, p₀, .of_discrete, .of_discrete, hq₀_nn, hp₀_nn, .of_finite, .of_finite, hq₀_one, hp₀_one,
      h0_top, h1_val⟩⟩

end Witnesses

end InformationTheory
