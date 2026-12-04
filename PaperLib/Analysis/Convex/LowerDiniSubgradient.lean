/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Lower Directional Dini Derivatives and Dini Subgradients

This module develops the extended-real lower directional Dini derivative `lowerDiniDeriv` on real
vector spaces and the lower Dini subdifferential `lowerDiniSubdiff` on real seminormed and normed
spaces, building directly on `Real.lowerRightDini` from `PaperLib.Analysis.Real.DiniDeriv`.
Working in `EReal` avoids totalized real `Filter.liminf` junk values, agrees with the coerced real
`Filter.liminf` for globally Lipschitz functions, and yields an unconditional opposite-direction
emptiness criterion for `lowerDiniSubdiff`.

## Main declarations

* `lowerDiniDeriv`, `lowerDiniDeriv_def`, `lowerDiniDeriv_eq_liminf`, `lowerDiniDeriv_zero_right`,
  `lowerDiniDeriv_const`, `lowerDiniDeriv_smul_right_of_pos`, `lowerDiniDeriv_add_linear`:
  `EReal`-valued lower directional Dini derivative, positive homogeneity, and linear-shift rule.
* `lowerDiniDeriv_le_of_frequently`, `le_lowerDiniDeriv_of_eventually`,
  `lowerDiniDeriv_le_of_forall_pos_frequently`, `le_lowerDiniDeriv_of_forall_pos_eventually`:
  filter and `ε`-slack comparison criteria for `lowerDiniDeriv`.
* `LipschitzWith.neg_mul_norm_le_lowerDiniDeriv`, `LipschitzWith.lowerDiniDeriv_le_mul_norm`,
  `LipschitzWith.lowerDiniDeriv_ne_bot`, `LipschitzWith.lowerDiniDeriv_ne_top`,
  `LipschitzWith.lowerDiniDeriv_eq_coe_liminf`: Lipschitz finiteness and real `Filter.liminf`
  agreement.
* `lowerDiniDeriv_norm_zero`, `lowerDiniDeriv_neg_norm_zero`, `HasLineDerivAt.lowerDiniDeriv_eq`,
  `HasFDerivAt.lowerDiniDeriv_eq`: norm evaluations and line/Fréchet derivative compatibility.
* `lowerDiniSubdiff`, `lowerDiniSubdiff_def`, `mem_lowerDiniSubdiff_iff`,
  `LipschitzWith.mem_lowerDiniSubdiff_iff_liminf`, `convex_lowerDiniSubdiff`,
  `isClosed_lowerDiniSubdiff`, `IsLocalMin.zero_mem_lowerDiniSubdiff`,
  `lowerDiniSubdiff_eq_empty_of_neg_both_dirs`,
  `lowerDiniSubdiff_eq_singleton_of_forall_hasLineDerivAt`,
  `HasFDerivAt.lowerDiniSubdiff_eq_singleton`: lower Dini subdifferential, convexity, closedness,
  Fermat's rule, unconditional emptiness, and singleton collapse at Gâteaux/Fréchet points.
* `lowerDiniSubdiff_norm_zero`, `lowerDiniSubdiff_neg_norm_zero`,
  `zero_mem_lowerDiniSubdiff_abs_zero`, `id_mem_lowerDiniSubdiff_abs_zero`,
  `lowerDiniSubdiff_neg_abs_zero`, `two_smul_id_notMem_lowerDiniSubdiff_abs_zero`: exact norm
  subdifferentials and nontrivial positive/negative witnesses on `ℝ`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

/-! ### 1. Extended-Real Lower Directional Dini Derivative -/

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The extended-real lower directional Dini derivative of `f : E → ℝ` at `x` in direction `v`,
defined as the one-dimensional lower right Dini derivative of `t ↦ f (x + t • v)` at `0`. -/
noncomputable def lowerDiniDeriv (f : E → ℝ) (x v : E) : EReal :=
  Real.lowerRightDini (fun t : ℝ ↦ f (x + t • v)) 0

/-- Definitional expansion of `lowerDiniDeriv` via `Real.lowerRightDini`. -/
theorem lowerDiniDeriv_def (f : E → ℝ) (x v : E) :
    lowerDiniDeriv f x v = Real.lowerRightDini (fun t : ℝ ↦ f (x + t • v)) 0 := rfl

/-- Characterization of `lowerDiniDeriv` as the `EReal`-valued `Filter.liminf` of forward
difference quotients `(f (x + t • v) - f x) / t` along `𝓝[>] (0 : ℝ)`. -/
theorem lowerDiniDeriv_eq_liminf (f : E → ℝ) (x v : E) :
    lowerDiniDeriv f x v =
      Filter.liminf (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0) := by
  rw [lowerDiniDeriv_def, Real.lowerRightDini_def]
  congr 1; ext t; simp [slope_def_field]

/-- The lower directional Dini derivative in direction `0` vanishes. -/
@[simp, grind =]
theorem lowerDiniDeriv_zero_right (f : E → ℝ) (x : E) : lowerDiniDeriv f x 0 = 0 := by
  simp [lowerDiniDeriv_def]

/-- The lower directional Dini derivative of a constant function vanishes. -/
@[simp]
theorem lowerDiniDeriv_const (c : ℝ) (x v : E) : lowerDiniDeriv (fun _ ↦ c) x v = 0 := by
  simp [lowerDiniDeriv_def]

private lemma map_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.map (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
  have himg : (fun t : ℝ ↦ c * t) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y
    exact ⟨fun ⟨_, ht, h⟩ ↦ h ▸ mul_pos hc ht,
      fun hy ↦ ⟨c⁻¹ * y, mul_pos (inv_pos.mpr hc) hy, by field_simp [hc.ne']⟩⟩
  simpa [himg] using (Homeomorph.mulLeft₀ c hc.ne').isEmbedding.map_nhdsWithin_eq (Set.Ioi 0) 0

/-- Positive homogeneity of `lowerDiniDeriv` in the direction argument. -/
theorem lowerDiniDeriv_smul_right_of_pos (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 < c) :
    lowerDiniDeriv f x (c • v) = (c : EReal) * lowerDiniDeriv f x v := by
  rw [lowerDiniDeriv_eq_liminf, lowerDiniDeriv_eq_liminf]
  have hfun : (fun t : ℝ ↦ (((f (x + t • (c • v)) - f x) / t : ℝ) : EReal)) =
      fun t : ℝ ↦ (c : EReal) * (((f (x + (c * t) • v) - f x) / (c * t) : ℝ) : EReal) := by
    ext t
    rw [← EReal.coe_mul, smul_smul, mul_comm t c]
    by_cases ht : t = 0 <;> [simp [ht]; (congr 1; field_simp [hc.ne', ht])]
  rw [hfun, EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le)
    (EReal.coe_ne_top c)]
  congr 1
  change Filter.limsInf (Filter.map
    ((fun s : ℝ ↦ (((f (x + s • v) - f x) / s : ℝ) : EReal)) ∘ (fun t : ℝ ↦ c * t))
    (𝓝[>] (0 : ℝ))) = _
  rw [← Filter.map_map, map_mul_nhdsGT_zero hc]; rfl

/-- Adding a linear functional shifts `lowerDiniDeriv` unconditionally by `(L v : EReal)`. -/
@[simp]
theorem lowerDiniDeriv_add_linear (f : E → ℝ) (L : E →ₗ[ℝ] ℝ) (x v : E) :
    lowerDiniDeriv (fun y ↦ f y + L y) x v = lowerDiniDeriv f x v + (L v : EReal) := by
  have h : (fun t : ℝ ↦ f (x + t • v) + L (x + t • v)) =
      fun t : ℝ ↦ f (x + t • v) + (L v * t + L x) := by
    ext t; simp [map_add, map_smul, smul_eq_mul, mul_comm, add_comm]
  rw [lowerDiniDeriv_def, h, Real.lowerRightDini_add_linear, lowerDiniDeriv_def]

/-- Upper bound on `lowerDiniDeriv` from a frequent bound on forward difference quotients along
`𝓝[>] (0 : ℝ)`. -/
theorem lowerDiniDeriv_le_of_frequently {f : E → ℝ} {x v : E} {b : EReal}
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), (((f (x + t • v) - f x) / t : ℝ) : EReal) ≤ b) :
    lowerDiniDeriv f x v ≤ b := by
  rw [lowerDiniDeriv_eq_liminf]; exact Filter.liminf_le_of_frequently_le' h

/-- Lower bound on `lowerDiniDeriv` from an eventual bound on forward difference quotients along
`𝓝[>] (0 : ℝ)`. -/
theorem le_lowerDiniDeriv_of_eventually {f : E → ℝ} {x v : E} {b : EReal}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤ (((f (x + t • v) - f x) / t : ℝ) : EReal)) :
    b ≤ lowerDiniDeriv f x v := by
  rw [lowerDiniDeriv_eq_liminf]; exact Filter.le_liminf_of_le (by isBoundedDefault) h

/-- Upper bound on `lowerDiniDeriv` from frequent `ε`-slack upper bounds on forward difference
quotients for every `ε > 0`. -/
theorem lowerDiniDeriv_le_of_forall_pos_frequently {f : E → ℝ} {x v : E} {b : ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ᶠ t in 𝓝[>] (0 : ℝ), (f (x + t • v) - f x) / t ≤ b + ε) :
    lowerDiniDeriv f x v ≤ b := by
  refine le_of_forall_gt fun y hy ↦ ?_
  obtain ⟨c, hbc, hcy⟩ := EReal.exists_between_coe_real hy
  have hfreq := h (c - b) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hbc))
  exact (lowerDiniDeriv_le_of_frequently <| hfreq.mono fun _ ht ↦
    EReal.coe_le_coe_iff.mpr (by linarith)).trans_lt hcy

/-- Lower bound on `lowerDiniDeriv` from eventual `ε`-slack lower bounds on forward difference
quotients for every `ε > 0`. -/
theorem le_lowerDiniDeriv_of_forall_pos_eventually {f : E → ℝ} {x v : E} {b : ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), b - ε ≤ (f (x + t • v) - f x) / t) :
    (b : EReal) ≤ lowerDiniDeriv f x v := by
  refine le_of_forall_lt fun y hy ↦ ?_
  obtain ⟨c, hyc, hcb⟩ := EReal.exists_between_coe_real hy
  have hev := h (b - c) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcb))
  exact hyc.trans_le (le_lowerDiniDeriv_of_eventually <| hev.mono fun _ ht ↦
    EReal.coe_le_coe_iff.mpr (by linarith))

/-- If `f` has a two-sided line derivative `f'` at `x` along `v`, then `lowerDiniDeriv f x v`
equals `(f' : EReal)`. -/
theorem HasLineDerivAt.lowerDiniDeriv_eq {f : E → ℝ} {f' : ℝ} {x v : E}
    (hf : HasLineDerivAt ℝ f f' x v) : lowerDiniDeriv f x v = (f' : EReal) :=
  (Real.hasDerivAt_iff_dini.mp hf).2.1

end VectorSpace

/-! ### 2. Lipschitz Finiteness, Real `Filter.liminf` Agreement, and Norm Derivatives -/

section SeminormedDeriv

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma LipschitzWith.eventually_abs_secant_le {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |(f (x + t • v) - f x) / t| ≤ (K : ℝ) * ‖v‖ := by
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
  have hdist : |f (x + t • v) - f x| ≤ (K : ℝ) * (t * ‖v‖) := by
    simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.le] using
      hf.dist_le_mul (x + t • v) x
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; linarith

/-- For a `K`-Lipschitz function `f`, `-(K * ‖v‖) ≤ lowerDiniDeriv f x v`. -/
theorem LipschitzWith.neg_mul_norm_le_lowerDiniDeriv {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) :
    (-((K : ℝ) * ‖v‖) : EReal) ≤ lowerDiniDeriv f x v :=
  le_lowerDiniDeriv_of_eventually <| (hf.eventually_abs_secant_le x v).mono fun _ ht ↦
    EReal.coe_le_coe_iff.mpr (neg_le_of_abs_le ht)

/-- For a `K`-Lipschitz function `f`, `lowerDiniDeriv f x v ≤ K * ‖v‖`. -/
theorem LipschitzWith.lowerDiniDeriv_le_mul_norm {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) :
    lowerDiniDeriv f x v ≤ ((K : ℝ) * ‖v‖ : EReal) :=
  lowerDiniDeriv_le_of_frequently <| (hf.eventually_abs_secant_le x v).frequently.mono fun _ ht ↦
    EReal.coe_le_coe_iff.mpr (le_of_abs_le ht)

/-- The lower directional Dini derivative of a Lipschitz function is never `⊥`. -/
theorem LipschitzWith.lowerDiniDeriv_ne_bot {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) : lowerDiniDeriv f x v ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hf.neg_mul_norm_le_lowerDiniDeriv x v)

/-- The lower directional Dini derivative of a Lipschitz function is never `⊤`. -/
theorem LipschitzWith.lowerDiniDeriv_ne_top {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) : lowerDiniDeriv f x v ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (hf.lowerDiniDeriv_le_mul_norm x v)

/-- For a globally Lipschitz function, the `EReal`-valued `lowerDiniDeriv` equals the coercion of
the real `Filter.liminf` of forward difference quotients along `𝓝[>] (0 : ℝ)`. -/
theorem LipschitzWith.lowerDiniDeriv_eq_coe_liminf {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) :
    lowerDiniDeriv f x v =
      ((Filter.liminf (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) : ℝ) : EReal) := by
  rw [lowerDiniDeriv_eq_liminf]
  have hge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ (f (x + t • v) - f x) / t) :=
    ⟨-((K : ℝ) * ‖v‖), (hf.eventually_abs_secant_le x v).mono fun _ ht ↦ neg_le_of_abs_le ht⟩
  have hle : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ (f (x + t • v) - f x) / t) :=
    ⟨(K : ℝ) * ‖v‖, (hf.eventually_abs_secant_le x v).mono fun _ ht ↦ le_of_abs_le ht⟩
  exact (Monotone.map_liminf_of_continuousAt (f := Real.toEReal) EReal.coe_strictMono.monotone
    (fun t ↦ (f (x + t • v) - f x) / t) continuous_coe_real_ereal.continuousAt
    hle.isCoboundedUnder_ge hge).symm

/-- The lower directional Dini derivative of `y ↦ ‖y‖` at `0` in direction `v` is
`(‖v‖ : EReal)`. -/
@[simp]
theorem lowerDiniDeriv_norm_zero (v : E) :
    lowerDiniDeriv (fun y : E ↦ ‖y‖) 0 v = (‖v‖ : EReal) := by
  rw [lowerDiniDeriv_eq_liminf, Filter.liminf_congr (v := fun _ ↦ (‖v‖ : EReal)),
    Filter.liminf_const]
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
  simp [norm_smul, Real.norm_of_nonneg ht.le, mul_div_cancel_left₀ _ ht.ne']

/-- The lower directional Dini derivative of `y ↦ -‖y‖` at `0` in direction `v` is
`-(‖v‖ : EReal)`. -/
@[simp]
theorem lowerDiniDeriv_neg_norm_zero (v : E) :
    lowerDiniDeriv (fun y : E ↦ -‖y‖) 0 v = -(‖v‖ : EReal) := by
  rw [lowerDiniDeriv_eq_liminf, Filter.liminf_congr (v := fun _ ↦ -(‖v‖ : EReal)),
    Filter.liminf_const]
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
  simp [norm_smul, Real.norm_of_nonneg ht.le, neg_div, mul_div_cancel_left₀ _ ht.ne']

private lemma HasFDerivAt.hasLineDerivAt_real {f : E → ℝ} {f' : StrongDual ℝ E} {x : E}
    (hf : HasFDerivAt f f' x) (v : E) : HasLineDerivAt ℝ f (f' v) x v := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using hcont.tendsto 0
  have hO : ((fun x' ↦ x' - x) ∘ fun t : ℝ ↦ x + t • v) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t) :=
    Asymptotics.IsBigO.of_bound ‖v‖ <| Eventually.of_forall fun t ↦ by simp [norm_smul, mul_comm]
  rw [HasLineDerivAt, hasDerivAt_iff_isLittleO]
  simpa [Function.comp_def, map_smul] using (hf.isLittleO.comp_tendsto htend).trans_isBigO hO

/-- If `f` has Fréchet derivative `f'` at `x`, then `lowerDiniDeriv f x v = (f' v : EReal)` for
every direction `v`. -/
theorem HasFDerivAt.lowerDiniDeriv_eq {f : E → ℝ} {f' : StrongDual ℝ E} {x : E}
    (hf : HasFDerivAt f f' x) (v : E) : lowerDiniDeriv f x v = (f' v : EReal) :=
  (hf.hasLineDerivAt_real v).lowerDiniDeriv_eq

end SeminormedDeriv

/-! ### 3. Lower Dini Subdifferential -/

section Subdiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lower Dini subdifferential of `f : E → ℝ` at `x : E`, consisting of all continuous linear
functionals `xStar : StrongDual ℝ E` with `(xStar v : EReal) ≤ lowerDiniDeriv f x v` for all
`v : E`. -/
def lowerDiniSubdiff (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {xStar : StrongDual ℝ E | ∀ v : E, (xStar v : EReal) ≤ lowerDiniDeriv f x v}

/-- Definitional expansion of `lowerDiniSubdiff`. -/
theorem lowerDiniSubdiff_def (f : E → ℝ) (x : E) :
    lowerDiniSubdiff f x =
      {xStar : StrongDual ℝ E | ∀ v : E, (xStar v : EReal) ≤ lowerDiniDeriv f x v} := rfl

/-- Membership characterization for `lowerDiniSubdiff`. -/
@[simp, grind =]
theorem mem_lowerDiniSubdiff_iff {f : E → ℝ} {x : E} {xStar : StrongDual ℝ E} :
    xStar ∈ lowerDiniSubdiff f x ↔ ∀ v : E, (xStar v : EReal) ≤ lowerDiniDeriv f x v := Iff.rfl

/-- For a globally Lipschitz function `f`, membership in `lowerDiniSubdiff f x` is equivalent to
the real `Filter.liminf` inequality
`xStar v ≤ Filter.liminf (fun t ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0)` for every `v : E`. -/
theorem LipschitzWith.mem_lowerDiniSubdiff_iff_liminf {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) {x : E} {xStar : StrongDual ℝ E} :
    xStar ∈ lowerDiniSubdiff f x ↔
      ∀ v : E, xStar v ≤ Filter.liminf (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) := by
  simp_rw [mem_lowerDiniSubdiff_iff, hf.lowerDiniDeriv_eq_coe_liminf, EReal.coe_le_coe_iff]

/-- The lower Dini subdifferential `lowerDiniSubdiff f x` is convex in `StrongDual ℝ E`. -/
theorem convex_lowerDiniSubdiff (f : E → ℝ) (x : E) : Convex ℝ (lowerDiniSubdiff f x) := by
  intro xStar hx yStar hy a b ha hb hab v
  induction hd : lowerDiniDeriv f x v using EReal.rec with
  | bot => exact absurd (le_bot_iff.mp (hd ▸ hx v)) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe r =>
    have h1 : xStar v ≤ r := EReal.coe_le_coe_iff.mp (hd ▸ hx v)
    have h2 : yStar v ≤ r := EReal.coe_le_coe_iff.mp (hd ▸ hy v)
    refine EReal.coe_le_coe_iff.mpr ?_
    calc
      (a • xStar + b • yStar) v = a * xStar v + b * yStar v := by simp
      _ ≤ a * r + b * r := by gcongr
      _ = r := by rw [← add_mul, hab, one_mul]

/-- The lower Dini subdifferential `lowerDiniSubdiff f x` is closed in the operator-norm topology
on `StrongDual ℝ E`. -/
theorem isClosed_lowerDiniSubdiff (f : E → ℝ) (x : E) : IsClosed (lowerDiniSubdiff f x) := by
  have heq : lowerDiniSubdiff f x =
      ⋂ v : E, (fun xStar : StrongDual ℝ E ↦ (xStar v : EReal)) ⁻¹'
        Set.Iic (lowerDiniDeriv f x v) := by
    ext xStar; simp [mem_lowerDiniSubdiff_iff]
  rw [heq]
  exact isClosed_iInter fun v ↦ isClosed_Iic.preimage
    (continuous_coe_real_ereal.comp (ContinuousLinearMap.apply ℝ ℝ v).continuous)

/-- Fermat's necessary condition for lower Dini subgradients: at a local minimum `x`, `0` belongs
to `lowerDiniSubdiff f x`. -/
theorem IsLocalMin.zero_mem_lowerDiniSubdiff {f : E → ℝ} {x : E} (hf : IsLocalMin f x) :
    (0 : StrongDual ℝ E) ∈ lowerDiniSubdiff f x := by
  intro v
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hf0 : IsLocalMin f ((fun t : ℝ ↦ x + t • v) 0) := by simpa using hf
  have hmin : IsLocalMin (fun t : ℝ ↦ f (x + t • v)) 0 :=
    hf0.comp_continuous (g := fun t : ℝ ↦ x + t • v) hcont.continuousAt
  simpa [lowerDiniDeriv_def] using hmin.lowerRightDini_nonneg

/-- Unconditional opposite-direction emptiness criterion: if `f` has strictly negative lower
directional Dini derivatives in both directions `v` and `-v`, then `lowerDiniSubdiff f x = ∅`. -/
theorem lowerDiniSubdiff_eq_empty_of_neg_both_dirs {f : E → ℝ} {x v : E}
    (hv : lowerDiniDeriv f x v < 0) (hneg : lowerDiniDeriv f x (-v) < 0) :
    lowerDiniSubdiff f x = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro xStar hx
  have h1 : xStar v < 0 := EReal.coe_neg'.mp ((hx v).trans_lt hv)
  have h2 : xStar (-v) < 0 := EReal.coe_neg'.mp ((hx (-v)).trans_lt hneg)
  rw [map_neg] at h2; linarith

/-- If `f` admits line derivatives along every direction given by a continuous linear functional
`f' : StrongDual ℝ E`, then `lowerDiniSubdiff f x = {f'}`. -/
theorem lowerDiniSubdiff_eq_singleton_of_forall_hasLineDerivAt {f : E → ℝ}
    {f' : StrongDual ℝ E} {x : E} (hf : ∀ v : E, HasLineDerivAt ℝ f (f' v) x v) :
    lowerDiniSubdiff f x = {f'} := by
  ext xStar
  simp only [mem_lowerDiniSubdiff_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ by rw [h, (hf v).lowerDiniDeriv_eq]⟩
  ext v
  have h1 := h v; have h2 := h (-v)
  rw [(hf v).lowerDiniDeriv_eq, EReal.coe_le_coe_iff] at h1
  rw [(hf (-v)).lowerDiniDeriv_eq, EReal.coe_le_coe_iff, map_neg, map_neg, neg_le_neg_iff] at h2
  exact le_antisymm h1 h2

/-- If `f` has Fréchet derivative `f'` at `x`, then `lowerDiniSubdiff f x = {f'}`. -/
theorem HasFDerivAt.lowerDiniSubdiff_eq_singleton {f : E → ℝ} {f' : StrongDual ℝ E} {x : E}
    (hf : HasFDerivAt f f' x) : lowerDiniSubdiff f x = {f'} :=
  lowerDiniSubdiff_eq_singleton_of_forall_hasLineDerivAt fun v ↦ hf.hasLineDerivAt_real v

/-- The lower Dini subdifferential of `y ↦ ‖y‖` at `0` is the closed unit ball in
`StrongDual ℝ E`. -/
theorem lowerDiniSubdiff_norm_zero :
    lowerDiniSubdiff (fun y : E ↦ ‖y‖) 0 = Metric.closedBall (0 : StrongDual ℝ E) 1 := by
  ext xStar
  rw [mem_lowerDiniSubdiff_iff, mem_closedBall_zero_iff,
    ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp_rw [lowerDiniDeriv_norm_zero, EReal.coe_le_coe_iff, one_mul, Real.norm_eq_abs]
  exact ⟨fun h v ↦ abs_le.mpr ⟨by simpa [map_neg, norm_neg] using neg_le_neg (h (-v)), h v⟩,
    fun h v ↦ le_of_abs_le (h v)⟩

end Subdiff

section NormedSubdiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any nontrivial real normed space, the negated norm `y ↦ -‖y‖` has empty lower Dini
subdifferential at `0`. -/
theorem lowerDiniSubdiff_neg_norm_zero [Nontrivial E] :
    lowerDiniSubdiff (fun y : E ↦ -‖y‖) 0 = ∅ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hneg : -(‖v‖ : EReal) < 0 := by
    rw [← EReal.coe_neg]; exact EReal.coe_neg'.mpr (neg_lt_zero.mpr (norm_pos_iff.mpr hv))
  refine lowerDiniSubdiff_eq_empty_of_neg_both_dirs (v := v) ?_ ?_
  · simpa [lowerDiniDeriv_neg_norm_zero] using hneg
  · simpa [lowerDiniDeriv_neg_norm_zero, norm_neg] using hneg

end NormedSubdiff

/-! ### 4. Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: `0` is a lower Dini subgradient of `x ↦ |x|` at `0`. -/
theorem zero_mem_lowerDiniSubdiff_abs_zero :
    (0 : StrongDual ℝ ℝ) ∈ lowerDiniSubdiff (fun x : ℝ ↦ |x|) 0 := by
  rw [show (fun x : ℝ ↦ |x|) = fun x : ℝ ↦ ‖x‖ from rfl, lowerDiniSubdiff_norm_zero]
  exact Metric.mem_closedBall_self zero_le_one

/-- Positive witness: the identity functional is a lower Dini subgradient of `x ↦ |x|` at `0`. -/
theorem id_mem_lowerDiniSubdiff_abs_zero :
    ContinuousLinearMap.id ℝ ℝ ∈ lowerDiniSubdiff (fun x : ℝ ↦ |x|) 0 := by
  rw [show (fun x : ℝ ↦ |x|) = fun x : ℝ ↦ ‖x‖ from rfl, lowerDiniSubdiff_norm_zero,
    mem_closedBall_zero_iff]
  simp

/-- Negative witness: `x ↦ -|x|` has empty lower Dini subdifferential at `0`. -/
theorem lowerDiniSubdiff_neg_abs_zero :
    lowerDiniSubdiff (fun x : ℝ ↦ -|x|) 0 = ∅ := by
  rw [show (fun x : ℝ ↦ -|x|) = fun x : ℝ ↦ -‖x‖ from rfl]
  exact lowerDiniSubdiff_neg_norm_zero

/-- Negative witness: `(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ` is not a lower Dini subgradient of
`x ↦ |x|` at `0`. -/
theorem two_smul_id_notMem_lowerDiniSubdiff_abs_zero :
    (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∉ lowerDiniSubdiff (fun x : ℝ ↦ |x|) 0 := by
  rw [show (fun x : ℝ ↦ |x|) = fun x : ℝ ↦ ‖x‖ from rfl, lowerDiniSubdiff_norm_zero,
    mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg zero_le_two,
    ContinuousLinearMap.norm_id]
  norm_num

end Witnesses
