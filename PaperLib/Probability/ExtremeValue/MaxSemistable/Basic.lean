module

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.ExtremeValue.MaxStability

import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Cdf

/-!
# Max-Semistable Distributions, Left-Ray Periodic Extensions, and Geometric Partial Attraction

This module develops the functional and measure-theoretic foundations of Grinevich's max-semistable
distribution families and domains of geometric partial attraction on `ℝ`:

1. **Left-ray periodic extensions (`rayPeriodicExtend`)**: canonical `T`-periodic extension from a
   left half-ray `(-∞, t₀]` to `ℝ` via ceiling translation into `(t₀ - T, t₀]`, exact agreement on
   `(-∞, t₀]`, global continuity on `ℝ`, uniqueness among `T`-periodic extensions, and uniform
   positive bounds `0 < m ≤ ν t ≤ M` for continuous positive `T`-periodic functions.
2. **Grinevich's canonical max-semistable profiles**: Gumbel-type (`gumbelMaxSemistableCdf`),
   Fréchet-type (`frechetMaxSemistableCdf`), and reversed-Weibull-type (`weibullMaxSemistableCdf`)
   profiles together with their logarithmic coordinate bridges and Gumbel/Fréchet semistability
   identities.
3. **Reversed-Weibull max-semistable laws, Megyesi's rescaled family, and sharpness**: extension of
   hazard monotonicity `y ↦ y ^ α * ν (log y)` from `(0, y₀]` to `(0, ∞)` by periodicity, global
   continuity, monotonicity, asymptotic limits, `IsCdf` and `IsNonDegenerateLaw` instances/bridges,
   max-semistability identities, Megyesi's rescaled family `weibullMaxSemistableRescaled`,
   constant-`ν` GEV specialization, and an explicit high-amplitude periodic counterexample failing
   monotonicity.
4. **Domain of geometric partial attraction (`InGeomPartialAttractionAlong`,
   `InGeomPartialAttraction`)**: definition along geometric skeletons `k(n + 1) / k(n) → c ≥ 1`,
   exact lower-tail formula for affinely normalized i.i.d. partial maxima over `Finset.range m`,
   distributional partial-maxima equivalence, classical `c = 1, k(n) = n` reduction to
   `InMaxDomainOfAttractionAlong`, and self-attraction of reversed-Weibull max-semistable laws.

## Main declarations

* `PaperLib.ProbabilityTheory.rayPeriodicExtend`,
  `PaperLib.ProbabilityTheory.periodic_rayPeriodicExtend`,
  `PaperLib.ProbabilityTheory.rayPeriodicExtend_eq_of_le`,
  `PaperLib.ProbabilityTheory.continuous_rayPeriodicExtend`,
  `PaperLib.ProbabilityTheory.eq_rayPeriodicExtend_of_periodic`,
  `PaperLib.ProbabilityTheory.exists_pos_le_and_le_of_continuous_periodic`.
* `PaperLib.ProbabilityTheory.gumbelMaxSemistableCdf`,
  `PaperLib.ProbabilityTheory.frechetMaxSemistableCdf`,
  `PaperLib.ProbabilityTheory.weibullMaxSemistableCdf`,
  `PaperLib.ProbabilityTheory.weibullMaxSemistableRescaled`.
* `PaperLib.ProbabilityTheory.monotoneOn_rpow_mul_log_of_periodic`,
  `PaperLib.ProbabilityTheory.continuous_weibullMaxSemistableCdf`,
  `PaperLib.ProbabilityTheory.monotone_weibullMaxSemistableCdf`,
  `PaperLib.ProbabilityTheory.isCdf_weibullMaxSemistableCdf`,
  `PaperLib.ProbabilityTheory.isNonDegenerateLaw_weibullMaxSemistableCdf`,
  `PaperLib.ProbabilityTheory.weibullMaxSemistableCdf_scale_rpow`,
  `PaperLib.ProbabilityTheory.weibullMaxSemistableCdf_rpow_eq_scale`,
  `PaperLib.ProbabilityTheory.weibullMaxSemistableRescaled_eq_self`,
  `PaperLib.ProbabilityTheory.exists_periodic_pos_not_monotone_weibullMaxSemistableCdf`.
* `PaperLib.ProbabilityTheory.InGeomPartialAttractionAlong`,
  `PaperLib.ProbabilityTheory.InGeomPartialAttraction`,
  `PaperLib.ProbabilityTheory.measureReal_mul_sup'_range_sub_le_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.inGeomPartialAttractionAlong_cdf_iff_tendsto_sup'_range`,
  `PaperLib.ProbabilityTheory.inGeomPartialAttractionAlong_cdf_id_iff_inMaxDomainOfAttractionAlong`,
  `PaperLib.ProbabilityTheory.inGeomPartialAttraction_weibullMaxSemistableCdf_self`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability

namespace PaperLib.ProbabilityTheory

/-! ### 1. Left-Ray Periodic Extensions -/

/-- Canonical `T`-periodic extension `t ↦ g (t - ⌈(t - t₀) / T⌉ * T)` of a function `g : ℝ → ℝ`
from the left ray `(-∞, t₀]` to all of `ℝ`. -/
noncomputable def rayPeriodicExtend (T t₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g (t - (⌈(t - t₀) / T⌉ : ℝ) * T)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.rayPeriodicExtend`. -/
theorem rayPeriodicExtend_def (T t₀ : ℝ) (g : ℝ → ℝ) :
    rayPeriodicExtend T t₀ g = fun t ↦ g (t - (⌈(t - t₀) / T⌉ : ℝ) * T) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.rayPeriodicExtend`. -/
@[grind =]
theorem rayPeriodicExtend_apply (T t₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    rayPeriodicExtend T t₀ g t = g (t - (⌈(t - t₀) / T⌉ : ℝ) * T) :=
  (rfl)

/-- For `0 < T`, the ceiling shift `t - ⌈(t - t₀) / T⌉ * T` maps every `t : ℝ` into the half-open
fundamental cell `(t₀ - T, t₀]`. -/
theorem rayPeriodicExtend_shift_mem_Ioc {T : ℝ} (hT : 0 < T) (t₀ t : ℝ) :
    t - (⌈(t - t₀) / T⌉ : ℝ) * T ∈ Set.Ioc (t₀ - T) t₀ := by
  have hlo : (t - t₀) / T ≤ (⌈(t - t₀) / T⌉ : ℝ) := Int.le_ceil _
  have hhi : (⌈(t - t₀) / T⌉ : ℝ) < (t - t₀) / T + 1 := Int.ceil_lt_add_one _
  have hmul_lo : t - t₀ ≤ (⌈(t - t₀) / T⌉ : ℝ) * T := (div_le_iff₀ hT).mp hlo
  have hmul_hi : (⌈(t - t₀) / T⌉ : ℝ) * T < t - t₀ + T := by
    have h := mul_lt_mul_of_pos_right hhi hT
    rwa [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at h
  exact ⟨by linarith, by linarith⟩

/-- For `0 < T`, `rayPeriodicExtend T t₀ g` is `T`-periodic on `ℝ`. -/
theorem periodic_rayPeriodicExtend {T : ℝ} (hT : 0 < T) (t₀ : ℝ) (g : ℝ → ℝ) :
    Function.Periodic (rayPeriodicExtend T t₀ g) T := by
  intro t
  simp only [rayPeriodicExtend_apply]
  have hdiv : (t + T - t₀) / T = (t - t₀) / T + 1 := by
    rw [show t + T - t₀ = (t - t₀) + T by ring, add_div, div_self hT.ne']
  rw [hdiv, Int.ceil_add_one, Int.cast_add, Int.cast_one]
  congr 1
  ring

private lemma ray_periodic_sub_nat_mul {T t₀ : ℝ} {g : ℝ → ℝ} (hT : 0 ≤ T)
    (hg : ∀ t ≤ t₀, g (t - T) = g t) :
    ∀ (n : ℕ) {t : ℝ}, t ≤ t₀ → g (t - (n : ℝ) * T) = g t
  | 0, t, _ => by simp
  | n + 1, t, ht => by
    have hle : t - (n : ℝ) * T ≤ t₀ :=
      sub_le_self t (mul_nonneg (Nat.cast_nonneg n) hT) |>.trans ht
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub, hg _ hle,
      ray_periodic_sub_nat_mul hT hg n ht]

/-- If `0 < T` and `g (t - T) = g t` for all `t ≤ t₀`, then `rayPeriodicExtend T t₀ g` agrees with
`g` on the entire left half-ray `(-∞, t₀]`. -/
theorem rayPeriodicExtend_eq_of_le {T t₀ : ℝ} {g : ℝ → ℝ} (hT : 0 < T)
    (hg : ∀ t ≤ t₀, g (t - T) = g t) {t : ℝ} (ht : t ≤ t₀) :
    rayPeriodicExtend T t₀ g t = g t := by
  rw [rayPeriodicExtend_apply]
  set k : ℤ := ⌈(t - t₀) / T⌉
  have hk_nonpos : k ≤ 0 :=
    Int.ceil_le.mpr (by simpa using div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hT.le)
  lift -k to ℕ using neg_nonneg.mpr hk_nonpos with n hn
  have hk_cast : (k : ℝ) = -(n : ℝ) := by
    have hk_eq : k = -(n : ℤ) := neg_eq_iff_eq_neg.mp hn.symm
    exact_mod_cast hk_eq
  set s : ℝ := t - (k : ℝ) * T
  have hs_le : s ≤ t₀ := (rayPeriodicExtend_shift_mem_Ioc hT t₀ t).2
  have hs_sub : s - (n : ℝ) * T = t := by
    dsimp [s]
    rw [hk_cast]
    ring
  rw [← hs_sub, ray_periodic_sub_nat_mul hT.le hg n hs_le]

/-- If `0 < T`, `g` is continuous on `(-∞, t₀]`, and `g (t - T) = g t` for all `t ≤ t₀`, then
`rayPeriodicExtend T t₀ g` is continuous on all of `ℝ`. -/
theorem continuous_rayPeriodicExtend {T t₀ : ℝ} {g : ℝ → ℝ} (hT : 0 < T)
    (hg_cont : ContinuousOn g (Set.Iic t₀)) (hg_per : ∀ t ≤ t₀, g (t - T) = g t) :
    Continuous (rayPeriodicExtend T t₀ g) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt ((x - t₀) / T)
  have hz_lt : x - (m : ℝ) * T < t₀ := by
    have hmul : x - t₀ < (m : ℝ) * T := (div_lt_iff₀ hT).mp hm
    linarith
  set z : ℝ := x - (m : ℝ) * T
  have hg_at_z : ContinuousAt g z :=
    (hg_cont z hz_lt.le).continuousAt (Iic_mem_nhds hz_lt)
  have hext_at_z : ContinuousAt (rayPeriodicExtend T t₀ g) z := by
    refine hg_at_z.congr ?_
    filter_upwards [Iic_mem_nhds hz_lt] with y hy
    exact (rayPeriodicExtend_eq_of_le hT hg_per hy).symm
  have hshift_eq : rayPeriodicExtend T t₀ g =
      fun y ↦ rayPeriodicExtend T t₀ g (y - (m : ℝ) * T) := by
    ext y
    exact ((periodic_rayPeriodicExtend hT t₀ g).sub_nat_mul_eq m).symm
  rw [hshift_eq]
  exact ContinuousAt.comp (g := rayPeriodicExtend T t₀ g) (f := fun y : ℝ ↦ y - (m : ℝ) * T)
    hext_at_z (by fun_prop)

/-- Uniqueness of the `T`-periodic extension (`0 < T`): any `T`-periodic function `h : ℝ → ℝ`
agreeing with `g` on `(-∞, t₀]` equals `rayPeriodicExtend T t₀ g`. -/
theorem eq_rayPeriodicExtend_of_periodic {T t₀ : ℝ} {g h : ℝ → ℝ} (hT : 0 < T)
    (hh_per : Function.Periodic h T) (hh_eq : ∀ t ≤ t₀, h t = g t) :
    h = rayPeriodicExtend T t₀ g := by
  ext t
  rw [rayPeriodicExtend_apply, ← hh_eq _ (rayPeriodicExtend_shift_mem_Ioc hT t₀ t).2]
  exact (hh_per.sub_int_mul_eq ⌈(t - t₀) / T⌉).symm

/-- Every continuous, strictly positive, `T`-periodic function `ν : ℝ → ℝ` (`0 < T`) satisfies
uniform positive bounds `0 < m ≤ ν t ≤ M` on `ℝ`. -/
theorem exists_pos_le_and_le_of_continuous_periodic {T : ℝ} {ν : ℝ → ℝ} (hT : 0 < T)
    (hν_cont : Continuous ν) (hν_per : Function.Periodic ν T) (hν_pos : ∀ t, 0 < ν t) :
    ∃ m > 0, ∃ M > 0, ∀ t, m ≤ ν t ∧ ν t ≤ M := by
  have hne : (Set.Icc 0 T).Nonempty := nonempty_Icc.mpr hT.le
  obtain ⟨t_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hν_cont.continuousOn
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hν_cont.continuousOn
  refine ⟨ν t_min, hν_pos t_min, ν t_max, hν_pos t_max, fun t ↦ ?_⟩
  set j : ℤ := ⌊t / T⌋
  set s : ℝ := t - (j : ℝ) * T
  have hs_mem : s ∈ Set.Icc 0 T := by
    have h1 : (j : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have h2 : t < ((j : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hν_eq : ν t = ν s := (hν_per.sub_int_mul_eq j).symm
  rw [hν_eq]
  exact ⟨hmin hs_mem, hmax hs_mem⟩

/-! ### 2. Grinevich's Three Canonical Max-Semistable Profiles -/

/-- Grinevich's Gumbel-type max-semistable cumulative distribution profile
`x ↦ exp (-exp (-x) * ν x)`. -/
noncomputable def gumbelMaxSemistableCdf (ν : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-x) * ν x)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.gumbelMaxSemistableCdf`. -/
theorem gumbelMaxSemistableCdf_def (ν : ℝ → ℝ) :
    gumbelMaxSemistableCdf ν = fun x ↦ Real.exp (-Real.exp (-x) * ν x) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gumbelMaxSemistableCdf`. -/
@[simp, grind =]
theorem gumbelMaxSemistableCdf_apply (ν : ℝ → ℝ) (x : ℝ) :
    gumbelMaxSemistableCdf ν x = Real.exp (-Real.exp (-x) * ν x) :=
  (rfl)

/-- Grinevich's Fréchet-type max-semistable cumulative distribution profile:
`exp (-(x ^ (-α)) * ν (log x))` for `0 < x`, and `0` for `x ≤ 0`. -/
noncomputable def frechetMaxSemistableCdf (α : ℝ) (ν : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(x ^ (-α)) * ν (Real.log x)) else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.frechetMaxSemistableCdf`. -/
theorem frechetMaxSemistableCdf_def (α : ℝ) (ν : ℝ → ℝ) :
    frechetMaxSemistableCdf α ν =
      fun x ↦ if 0 < x then Real.exp (-(x ^ (-α)) * ν (Real.log x)) else 0 :=
  (rfl)

/-- Evaluation of `PaperLib.ProbabilityTheory.frechetMaxSemistableCdf` on `(0, ∞)`. -/
@[simp, grind =]
theorem frechetMaxSemistableCdf_of_pos (α : ℝ) (ν : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    frechetMaxSemistableCdf α ν x = Real.exp (-(x ^ (-α)) * ν (Real.log x)) :=
  ite_eq_left hx

/-- Evaluation of `PaperLib.ProbabilityTheory.frechetMaxSemistableCdf` on `(-∞, 0]`. -/
@[simp, grind =]
theorem frechetMaxSemistableCdf_of_nonpos (α : ℝ) (ν : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    frechetMaxSemistableCdf α ν x = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- Grinevich's reversed-Weibull-type max-semistable cumulative distribution profile:
`exp (-((-x) ^ α) * ν (log (-x)))` for `x < 0`, and `1` for `0 ≤ x`. -/
noncomputable def weibullMaxSemistableCdf (α : ℝ) (ν : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then Real.exp (-((-x) ^ α) * ν (Real.log (-x))) else 1

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.weibullMaxSemistableCdf`. -/
theorem weibullMaxSemistableCdf_def (α : ℝ) (ν : ℝ → ℝ) :
    weibullMaxSemistableCdf α ν =
      fun x ↦ if x < 0 then Real.exp (-((-x) ^ α) * ν (Real.log (-x))) else 1 :=
  (rfl)

/-- Evaluation of `PaperLib.ProbabilityTheory.weibullMaxSemistableCdf` on `(-∞, 0)`. -/
@[simp, grind =]
theorem weibullMaxSemistableCdf_of_neg (α : ℝ) (ν : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    weibullMaxSemistableCdf α ν x = Real.exp (-((-x) ^ α) * ν (Real.log (-x))) :=
  ite_eq_left hx

/-- Evaluation of `PaperLib.ProbabilityTheory.weibullMaxSemistableCdf` on `[0, ∞)`. -/
@[simp, grind =]
theorem weibullMaxSemistableCdf_of_nonneg (α : ℝ) (ν : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    weibullMaxSemistableCdf α ν x = 1 :=
  ite_eq_right (not_lt.mpr hx)

/-- Logarithmic coordinate bridge from `frechetMaxSemistableCdf` on `(0, ∞)` to
`gumbelMaxSemistableCdf`. -/
theorem frechetMaxSemistableCdf_eq_gumbelMaxSemistableCdf {α x : ℝ} (hα : α ≠ 0) (hx : 0 < x)
    (ν : ℝ → ℝ) :
    frechetMaxSemistableCdf α ν x =
      gumbelMaxSemistableCdf (fun t ↦ ν (t / α)) (α * Real.log x) := by
  rw [frechetMaxSemistableCdf_of_pos α ν hx, gumbelMaxSemistableCdf_apply,
    mul_div_cancel_left₀ _ hα, show -(α * Real.log x) = Real.log x * (-α) by ring,
    ← Real.rpow_def_of_pos hx]

/-- Logarithmic coordinate bridge from `weibullMaxSemistableCdf` on `(-∞, 0)` to
`gumbelMaxSemistableCdf`. -/
theorem weibullMaxSemistableCdf_eq_gumbelMaxSemistableCdf {α x : ℝ} (hα : α ≠ 0) (hx : x < 0)
    (ν : ℝ → ℝ) :
    weibullMaxSemistableCdf α ν x =
      gumbelMaxSemistableCdf (fun t ↦ ν (-t / α)) (-α * Real.log (-x)) := by
  have hnx : 0 < -x := neg_pos.mpr hx
  rw [weibullMaxSemistableCdf_of_neg α ν hx, gumbelMaxSemistableCdf_apply,
    show -(-α * Real.log (-x)) = Real.log (-x) * α by ring, ← Real.rpow_def_of_pos hnx,
    mul_div_cancel_right₀ (Real.log (-x)) hα]

/-- Max-semistability identity for `gumbelMaxSemistableCdf`: if `0 < c` and `ν` has period
`Real.log c`, then `gumbelMaxSemistableCdf ν (x + Real.log c) ^ c = gumbelMaxSemistableCdf ν x`. -/
theorem gumbelMaxSemistableCdf_add_log_rpow {c : ℝ} {ν : ℝ → ℝ} (hc : 0 < c)
    (hν_per : Function.Periodic ν (Real.log c)) (x : ℝ) :
    gumbelMaxSemistableCdf ν (x + Real.log c) ^ c = gumbelMaxSemistableCdf ν x := by
  rw [gumbelMaxSemistableCdf_apply, gumbelMaxSemistableCdf_apply, ← Real.exp_mul, hν_per x,
    neg_add, Real.exp_add, Real.exp_neg (Real.log c), Real.exp_log hc]
  congr 1
  field_simp [hc.ne']

/-- Max-semistability identity for `frechetMaxSemistableCdf`: if `0 < α`, `0 < c`, and `ν` has
period `Real.log c / α`, then
`frechetMaxSemistableCdf α ν (c ^ (1 / α) * x) ^ c = frechetMaxSemistableCdf α ν x`. -/
theorem frechetMaxSemistableCdf_scale_rpow {α c : ℝ} {ν : ℝ → ℝ} (hα : 0 < α) (hc : 0 < c)
    (hν_per : Function.Periodic ν (Real.log c / α)) (x : ℝ) :
    frechetMaxSemistableCdf α ν (c ^ (1 / α) * x) ^ c = frechetMaxSemistableCdf α ν x := by
  have hs : 0 < c ^ (1 / α) := Real.rpow_pos_of_pos hc (1 / α)
  rcases le_or_gt x 0 with hx | hx
  · rw [frechetMaxSemistableCdf_of_nonpos α ν (mul_nonpos_of_nonneg_of_nonpos hs.le hx),
      frechetMaxSemistableCdf_of_nonpos α ν hx, Real.zero_rpow hc.ne']
  · rw [frechetMaxSemistableCdf_of_pos α ν (mul_pos hs hx), frechetMaxSemistableCdf_of_pos α ν hx,
      ← Real.exp_mul, Real.mul_rpow hs.le hx.le, ← Real.rpow_mul hc.le,
      show 1 / α * -α = -1 by field_simp [hα.ne'], Real.rpow_neg_one,
      Real.log_mul hs.ne' hx.ne', Real.log_rpow hc,
      show 1 / α * Real.log c + Real.log x = Real.log x + Real.log c / α by ring,
      hν_per (Real.log x)]
    congr 1
    field_simp [hc.ne']

/-! ### 3. Reversed-Weibull Max-Semistable CDFs, Rescaled Families, and Sharpness -/

/-- If `0 < T`, `ν` is `T`-periodic, `0 < y₀`, and `y ↦ y ^ α * ν (log y)` is monotone on
`(0, y₀]`, then `y ↦ y ^ α * ν (log y)` is monotone on all of `(0, ∞)`. -/
theorem monotoneOn_rpow_mul_log_of_periodic {α T y₀ : ℝ} {ν : ℝ → ℝ} (hT : 0 < T)
    (hν_per : Function.Periodic ν T) (hy₀ : 0 < y₀)
    (hmono : MonotoneOn (fun y : ℝ ↦ y ^ α * ν (Real.log y)) (Set.Ioc 0 y₀)) :
    MonotoneOn (fun y : ℝ ↦ y ^ α * ν (Real.log y)) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log (y₂ / y₀) / T)
  set s : ℝ := Real.exp (-(m : ℝ) * T)
  have hs_pos : 0 < s := Real.exp_pos _
  have hy₂s_le : y₂ * s ≤ y₀ := by
    have hlog : -(m : ℝ) * T < -Real.log (y₂ / y₀) := by
      have hmul : Real.log (y₂ / y₀) < (m : ℝ) * T := (div_lt_iff₀ hT).mp hm
      linarith
    have hexp : s < (y₂ / y₀)⁻¹ := by
      calc s = Real.exp (-(m : ℝ) * T) := rfl
        _ < Real.exp (-Real.log (y₂ / y₀)) := Real.exp_lt_exp.mpr hlog
        _ = (y₂ / y₀)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hy₂ hy₀)]
    calc y₂ * s ≤ y₂ * (y₂ / y₀)⁻¹ := mul_le_mul_of_nonneg_left hexp.le hy₂.le
      _ = y₀ := by field_simp [hy₂.ne', hy₀.ne']
  have hy₁s_mem : y₁ * s ∈ Set.Ioc 0 y₀ :=
    ⟨mul_pos hy₁ hs_pos, (mul_le_mul_of_nonneg_right hy₁₂ hs_pos.le).trans hy₂s_le⟩
  have hy₂s_mem : y₂ * s ∈ Set.Ioc 0 y₀ := ⟨mul_pos hy₂ hs_pos, hy₂s_le⟩
  have hscale {y : ℝ} (hy : 0 < y) :
      (y * s) ^ α * ν (Real.log (y * s)) = s ^ α * (y ^ α * ν (Real.log y)) := by
    have hlog_s : Real.log s = -((m : ℝ) * T) := by
      dsimp [s]
      rw [Real.log_exp]
      ring
    rw [Real.mul_rpow hy.le hs_pos.le, Real.log_mul hy.ne' hs_pos.ne', hlog_s, ← sub_eq_add_neg,
      hν_per.sub_nat_mul_eq m]
    ring
  have hineq := hmono hy₁s_mem hy₂s_mem (mul_le_mul_of_nonneg_right hy₁₂ hs_pos.le)
  dsimp only at hineq ⊢
  rw [hscale hy₁, hscale hy₂] at hineq
  exact le_of_mul_le_mul_left hineq (Real.rpow_pos_of_pos hs_pos α)

/-- For `0 < α`, `0 < T`, and continuous `T`-periodic `ν : ℝ → ℝ`, `weibullMaxSemistableCdf α ν`
is continuous on `ℝ`. -/
theorem continuous_weibullMaxSemistableCdf {α T : ℝ} {ν : ℝ → ℝ} (hα : 0 < α) (hT : 0 < T)
    (hν_cont : Continuous ν) (hν_per : Function.Periodic ν T) :
    Continuous (weibullMaxSemistableCdf α ν) := by
  obtain ⟨C, hC_nn, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |ν t| ≤ C := by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
      (continuous_abs.comp hν_cont).continuousOn
    refine ⟨|ν t₀|, abs_nonneg _, fun t ↦ ?_⟩
    set j : ℤ := ⌊t / T⌋
    have hs : t - (j : ℝ) * T ∈ Set.Icc 0 T :=
      ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))],
        by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]⟩
    have hper_eq : ν (t - (j : ℝ) * T) = ν t := hν_per.sub_int_mul_eq j
    rw [← hper_eq]
    exact ht₀ hs
  let g : ℝ → ℝ := fun y ↦ if y < 0 then -((-y) ^ α) * ν (Real.log (-y)) else 0
  have hcdf_eq : weibullMaxSemistableCdf α ν = fun y ↦ Real.exp (g y) := by
    ext y
    rcases lt_or_ge y 0 with hy | hy
    · dsimp only [g]
      rw [weibullMaxSemistableCdf_of_neg α ν hy, ite_eq_left hy]
    · dsimp only [g]
      rw [weibullMaxSemistableCdf_of_nonneg α ν hy, ite_eq_right (not_lt.mpr hy), Real.exp_zero]
  rw [hcdf_eq]
  refine Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun x ↦ ?_)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcont_neg : ContinuousAt (fun y : ℝ ↦ -((-y) ^ α) * ν (Real.log (-y))) x := by
      have hnx : -x ≠ 0 := neg_ne_zero.mpr hx.ne
      refine ContinuousAt.mul ?_ ?_
      · exact (ContinuousAt.rpow_const continuous_neg.continuousAt (Or.inl hnx)).neg
      · exact ContinuousAt.comp (g := ν) (f := fun y : ℝ ↦ Real.log (-y))
          hν_cont.continuousAt (ContinuousAt.log continuous_neg.continuousAt hnx)
    refine hcont_neg.congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (ite_eq_left (mem_Iio.mp hy)).symm
  · rw [ContinuousAt]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0]
    have habs_rpow : Tendsto (fun y : ℝ ↦ C * |y| ^ α) (𝓝 0) (𝓝 0) := by
      have hrp : Continuous (fun u : ℝ ↦ u ^ α) := Real.continuous_rpow_const hα.le
      have hcomp : Continuous (fun y : ℝ ↦ C * |y| ^ α) :=
        continuous_const.mul (hrp.comp continuous_abs)
      simpa [Real.zero_rpow hα.ne'] using hcomp.tendsto 0
    refine squeeze_zero_norm (a := fun y : ℝ ↦ C * |y| ^ α) (fun y ↦ ?_) habs_rpow
    rw [Real.norm_eq_abs]
    rcases lt_or_ge y 0 with hy | hy
    · dsimp only [g]
      rw [ite_eq_left hy, abs_mul, abs_neg, abs_of_neg hy,
        abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hy).le α)]
      have h1 := mul_le_mul_of_nonneg_left (hC (Real.log (-y)))
        (Real.rpow_nonneg (neg_pos.mpr hy).le α)
      linarith
    · dsimp only [g]
      rw [ite_eq_right (not_lt.mpr hy), abs_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg (abs_nonneg y) α)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (ite_eq_right (not_lt.mpr (mem_Ioi.mp hy).le)).symm

/-- Every `weibullMaxSemistableCdf α ν` is strictly positive everywhere on `ℝ`. -/
theorem weibullMaxSemistableCdf_pos (α : ℝ) (ν : ℝ → ℝ) (x : ℝ) :
    0 < weibullMaxSemistableCdf α ν x := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [weibullMaxSemistableCdf_of_neg α ν hx]
    exact Real.exp_pos _
  · rw [weibullMaxSemistableCdf_of_nonneg α ν hx]
    exact zero_lt_one

/-- When `ν` is strictly positive on `ℝ`, `weibullMaxSemistableCdf α ν x < 1` for every `x < 0`. -/
theorem weibullMaxSemistableCdf_lt_one_of_neg {α : ℝ} {ν : ℝ → ℝ} (hν_pos : ∀ t, 0 < ν t)
    {x : ℝ} (hx : x < 0) :
    weibullMaxSemistableCdf α ν x < 1 := by
  rw [weibullMaxSemistableCdf_of_neg α ν hx, Real.exp_lt_one_iff]
  have hpos : 0 < (-x) ^ α * ν (Real.log (-x)) :=
    mul_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) α) (hν_pos _)
  linarith

/-- When `ν` is nonnegative on `ℝ`, `weibullMaxSemistableCdf α ν x ≤ 1` for all `x : ℝ`. -/
theorem weibullMaxSemistableCdf_le_one {α : ℝ} {ν : ℝ → ℝ} (hν_nonneg : ∀ t, 0 ≤ ν t) (x : ℝ) :
    weibullMaxSemistableCdf α ν x ≤ 1 := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [weibullMaxSemistableCdf_of_neg α ν hx, Real.exp_le_one_iff]
    have hnn : 0 ≤ (-x) ^ α * ν (Real.log (-x)) :=
      mul_nonneg (Real.rpow_nonneg (neg_pos.mpr hx).le α) (hν_nonneg _)
    linarith
  · rw [weibullMaxSemistableCdf_of_nonneg α ν hx]

/-- Monotonicity of `weibullMaxSemistableCdf α ν` on `ℝ` when `ν` is nonnegative and
`y ↦ y ^ α * ν (log y)` is monotone on `(0, ∞)`. -/
theorem monotone_weibullMaxSemistableCdf_of_monotoneOn_Ioi {α : ℝ} {ν : ℝ → ℝ}
    (hν_nonneg : ∀ t, 0 ≤ ν t)
    (hmono : MonotoneOn (fun y : ℝ ↦ y ^ α * ν (Real.log y)) (Set.Ioi 0)) :
    Monotone (weibullMaxSemistableCdf α ν) := by
  intro x₁ x₂ hx₁₂
  rcases lt_or_ge x₂ 0 with hx₂ | hx₂
  · have hx₁ : x₁ < 0 := hx₁₂.trans_lt hx₂
    rw [weibullMaxSemistableCdf_of_neg α ν hx₁, weibullMaxSemistableCdf_of_neg α ν hx₂,
      Real.exp_le_exp]
    have hle := hmono (neg_pos.mpr hx₂) (neg_pos.mpr hx₁) (neg_le_neg hx₁₂)
    dsimp only at hle
    linarith
  · rw [weibullMaxSemistableCdf_of_nonneg α ν hx₂]
    exact weibullMaxSemistableCdf_le_one hν_nonneg x₁

/-- Monotonicity of `weibullMaxSemistableCdf α ν` on `ℝ` from `T`-periodicity (`0 < T`),
nonnegativity of `ν`, and hazard monotonicity on an initial interval `(0, y₀]` (`0 < y₀`). -/
theorem monotone_weibullMaxSemistableCdf {α T y₀ : ℝ} {ν : ℝ → ℝ} (hT : 0 < T)
    (hν_per : Function.Periodic ν T) (hν_nonneg : ∀ t, 0 ≤ ν t) (hy₀ : 0 < y₀)
    (hmono : MonotoneOn (fun y : ℝ ↦ y ^ α * ν (Real.log y)) (Set.Ioc 0 y₀)) :
    Monotone (weibullMaxSemistableCdf α ν) :=
  monotone_weibullMaxSemistableCdf_of_monotoneOn_Ioi hν_nonneg
    (monotoneOn_rpow_mul_log_of_periodic hT hν_per hy₀ hmono)

/-- `weibullMaxSemistableCdf α ν` tends to `1` as `x → +∞`. -/
theorem tendsto_weibullMaxSemistableCdf_atTop (α : ℝ) (ν : ℝ → ℝ) :
    Tendsto (weibullMaxSemistableCdf α ν) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ (weibullMaxSemistableCdf_of_nonneg α ν hx).symm

/-- For `0 < α`, `0 < T`, and continuous positive `T`-periodic `ν`, `weibullMaxSemistableCdf α ν`
tends to `0` as `x → -∞`. -/
theorem tendsto_weibullMaxSemistableCdf_atBot {α T : ℝ} {ν : ℝ → ℝ} (hα : 0 < α) (hT : 0 < T)
    (hν_cont : Continuous ν) (hν_per : Function.Periodic ν T) (hν_pos : ∀ t, 0 < ν t) :
    Tendsto (weibullMaxSemistableCdf α ν) atBot (𝓝 0) := by
  obtain ⟨m, hm_pos, _, _, hbounds⟩ :=
    exists_pos_le_and_le_of_continuous_periodic hT hν_cont hν_per hν_pos
  have hupper : Tendsto (fun x : ℝ ↦ Real.exp (-m * (-x) ^ α)) atBot (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ (-x) ^ α) atBot atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_neg_atBot_atTop
    have hmul : Tendsto (fun x : ℝ ↦ -m * (-x) ^ α) atBot atBot :=
      hrpow.const_mul_atTop_of_neg (neg_neg_of_pos hm_pos)
    exact Real.tendsto_exp_atBot.comp hmul
  refine squeeze_zero' (Eventually.of_forall fun x ↦ (weibullMaxSemistableCdf_pos α ν x).le) ?_
    hupper
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [weibullMaxSemistableCdf_of_neg α ν hx, Real.exp_le_exp]
  have hrp_nn : 0 ≤ (-x) ^ α := Real.rpow_nonneg (neg_pos.mpr hx).le α
  have hm_le : m * (-x) ^ α ≤ (-x) ^ α * ν (Real.log (-x)) := by
    nlinarith [(hbounds (Real.log (-x))).1]
  linarith

/-- `IsCdf` witness for `weibullMaxSemistableCdf α ν` when `0 < α`, `0 < T`, `ν` is continuous,
strictly positive, and `T`-periodic, and `y ↦ y ^ α * ν (log y)` is monotone on `(0, ∞)`. -/
theorem isCdf_weibullMaxSemistableCdf_of_monotoneOn_Ioi {α T : ℝ} {ν : ℝ → ℝ} (hα : 0 < α)
    (hT : 0 < T) (hν_cont : Continuous ν) (hν_per : Function.Periodic ν T)
    (hν_pos : ∀ t, 0 < ν t)
    (hmono : MonotoneOn (fun y : ℝ ↦ y ^ α * ν (Real.log y)) (Set.Ioi 0)) :
    IsCdf (weibullMaxSemistableCdf α ν) where
  monotone := monotone_weibullMaxSemistableCdf_of_monotoneOn_Ioi (fun t ↦ (hν_pos t).le) hmono
  continuousWithinAt_Ici _ :=
    (continuous_weibullMaxSemistableCdf hα hT hν_cont hν_per).continuousWithinAt
  tendsto_atBot := tendsto_weibullMaxSemistableCdf_atBot hα hT hν_cont hν_per hν_pos
  tendsto_atTop := tendsto_weibullMaxSemistableCdf_atTop α ν

/-- `IsCdf` witness for `weibullMaxSemistableCdf α ν` when `0 < α`, `0 < T`, `ν` is continuous,
strictly positive, and `T`-periodic, and `y ↦ y ^ α * ν (log y)` is monotone on `(0, y₀]` for some
`0 < y₀`. -/
theorem isCdf_weibullMaxSemistableCdf {α T y₀ : ℝ} {ν : ℝ → ℝ} (hα : 0 < α) (hT : 0 < T)
    (hν_cont : Continuous ν) (hν_per : Function.Periodic ν T) (hν_pos : ∀ t, 0 < ν t)
    (hy₀ : 0 < y₀) (hmono : MonotoneOn (fun y : ℝ ↦ y ^ α * ν (Real.log y)) (Set.Ioc 0 y₀)) :
    IsCdf (weibullMaxSemistableCdf α ν) :=
  isCdf_weibullMaxSemistableCdf_of_monotoneOn_Ioi hα hT hν_cont hν_per hν_pos
    (monotoneOn_rpow_mul_log_of_periodic hT hν_per hy₀ hmono)

/-- Functional non-degeneracy witness for `weibullMaxSemistableCdf α ν`: when `ν` is strictly
positive on `ℝ`, `0 < weibullMaxSemistableCdf α ν (-1) < 1`. -/
theorem exists_mem_Ioo_weibullMaxSemistableCdf {α : ℝ} {ν : ℝ → ℝ} (hν_pos : ∀ t, 0 < ν t) :
    ∃ x : ℝ, 0 < weibullMaxSemistableCdf α ν x ∧ weibullMaxSemistableCdf α ν x < 1 :=
  ⟨-1, weibullMaxSemistableCdf_pos α ν (-1),
    weibullMaxSemistableCdf_lt_one_of_neg hν_pos (by norm_num)⟩

/-- Measure-level non-degeneracy (`IsNonDegenerateLaw`) of the Lebesgue–Stieltjes Borel probability
measure induced by `weibullMaxSemistableCdf α ν` whenever `ν` is strictly positive on `ℝ`. -/
theorem isNonDegenerateLaw_weibullMaxSemistableCdf {α : ℝ} {ν : ℝ → ℝ}
    (hF : IsCdf (weibullMaxSemistableCdf α ν)) (hν_pos : ∀ t, 0 < ν t) :
    IsNonDegenerateLaw hF.toStieltjesFunction.measure := by
  let _ : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  rw [isNonDegenerateLaw_iff_exists_cdf_mem_Ioo]
  simpa only [hF.cdf_measure] using exists_mem_Ioo_weibullMaxSemistableCdf hν_pos

/-- Megyesi's rescaled reversed-Weibull max-semistable family
`G_r(x) = weibullMaxSemistableCdf α ν (r ^ (-(1 / α)) * x) ^ r`. -/
noncomputable def weibullMaxSemistableRescaled (α : ℝ) (ν : ℝ → ℝ) (r x : ℝ) : ℝ :=
  weibullMaxSemistableCdf α ν (r ^ (-(1 / α)) * x) ^ r

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.weibullMaxSemistableRescaled`. -/
theorem weibullMaxSemistableRescaled_def (α : ℝ) (ν : ℝ → ℝ) (r : ℝ) :
    weibullMaxSemistableRescaled α ν r =
      fun x ↦ weibullMaxSemistableCdf α ν (r ^ (-(1 / α)) * x) ^ r :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.weibullMaxSemistableRescaled`. -/
@[grind =]
theorem weibullMaxSemistableRescaled_apply (α : ℝ) (ν : ℝ → ℝ) (r x : ℝ) :
    weibullMaxSemistableRescaled α ν r x =
      weibullMaxSemistableCdf α ν (r ^ (-(1 / α)) * x) ^ r :=
  (rfl)

/-- Closed-form evaluation of `weibullMaxSemistableRescaled α ν r x` for `0 < α`, `0 < r`, and
`x < 0`: `exp (-((-x) ^ α) * ν (log (-x) - log r / α))`. -/
@[grind =]
theorem weibullMaxSemistableRescaled_of_neg {α r x : ℝ} (hα : 0 < α) (hr : 0 < r) (hx : x < 0)
    (ν : ℝ → ℝ) :
    weibullMaxSemistableRescaled α ν r x =
      Real.exp (-((-x) ^ α) * ν (Real.log (-x) - Real.log r / α)) := by
  have hs : 0 < r ^ (-(1 / α)) := Real.rpow_pos_of_pos hr _
  have hnx : 0 < -x := neg_pos.mpr hx
  rw [weibullMaxSemistableRescaled_apply,
    weibullMaxSemistableCdf_of_neg α ν (mul_neg_of_pos_of_neg hs hx), ← Real.exp_mul,
    neg_mul_eq_mul_neg, Real.mul_rpow hs.le hnx.le, ← Real.rpow_mul hr.le,
    show -(1 / α) * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one,
    Real.log_mul hs.ne' hnx.ne', Real.log_rpow hr,
    show -(1 / α) * Real.log r + Real.log (-x) = Real.log (-x) - Real.log r / α by ring]
  congr 1
  field_simp [hr.ne']

/-- Evaluation of `weibullMaxSemistableRescaled α ν r x` for `0 < r` and `0 ≤ x`: equals `1`. -/
@[grind =]
theorem weibullMaxSemistableRescaled_of_nonneg (α : ℝ) (ν : ℝ → ℝ) {r x : ℝ} (hr : 0 < r)
    (hx : 0 ≤ x) :
    weibullMaxSemistableRescaled α ν r x = 1 := by
  rw [weibullMaxSemistableRescaled_apply,
    weibullMaxSemistableCdf_of_nonneg α ν (mul_nonneg (Real.rpow_pos_of_pos hr _).le hx),
    Real.one_rpow]

/-- At `r = 1`, `weibullMaxSemistableRescaled α ν 1 x` equals `weibullMaxSemistableCdf α ν x`. -/
@[simp, grind =]
theorem weibullMaxSemistableRescaled_one (α : ℝ) (ν : ℝ → ℝ) (x : ℝ) :
    weibullMaxSemistableRescaled α ν 1 x = weibullMaxSemistableCdf α ν x := by
  rw [weibullMaxSemistableRescaled_apply, Real.one_rpow, one_mul, Real.rpow_one]

/-- Endpoint coincidence of Megyesi's rescaled family: for `0 < α`, `0 < c`, and
`(Real.log c / α)`-periodic `ν`, `weibullMaxSemistableRescaled α ν c x` equals
`weibullMaxSemistableCdf α ν x`. -/
@[grind =]
theorem weibullMaxSemistableRescaled_eq_self {α c : ℝ} {ν : ℝ → ℝ} (hα : 0 < α) (hc : 0 < c)
    (hν_per : Function.Periodic ν (Real.log c / α)) (x : ℝ) :
    weibullMaxSemistableRescaled α ν c x = weibullMaxSemistableCdf α ν x := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [weibullMaxSemistableRescaled_of_neg hα hc hx ν, weibullMaxSemistableCdf_of_neg α ν hx,
      hν_per.sub_eq]
  · rw [weibullMaxSemistableRescaled_of_nonneg α ν hc hx, weibullMaxSemistableCdf_of_nonneg α ν hx]

/-- Max-semistability identity `(weibullMaxSemistableCdf α ν (c ^ (-(1 / α)) * x)) ^ c =
weibullMaxSemistableCdf α ν x` for `0 < α`, `0 < c`, and `(Real.log c / α)`-periodic `ν`. -/
theorem weibullMaxSemistableCdf_scale_rpow {α c : ℝ} {ν : ℝ → ℝ} (hα : 0 < α) (hc : 0 < c)
    (hν_per : Function.Periodic ν (Real.log c / α)) (x : ℝ) :
    weibullMaxSemistableCdf α ν (c ^ (-(1 / α)) * x) ^ c = weibullMaxSemistableCdf α ν x :=
  weibullMaxSemistableRescaled_eq_self hα hc hν_per x

/-- Dual max-semistability identity
`(weibullMaxSemistableCdf α ν x) ^ c = weibullMaxSemistableCdf α ν (c ^ (1 / α) * x)` for `0 < α`,
`0 < c`, and `(Real.log c / α)`-periodic `ν`. -/
theorem weibullMaxSemistableCdf_rpow_eq_scale {α c : ℝ} {ν : ℝ → ℝ} (hα : 0 < α) (hc : 0 < c)
    (hν_per : Function.Periodic ν (Real.log c / α)) (x : ℝ) :
    weibullMaxSemistableCdf α ν x ^ c = weibullMaxSemistableCdf α ν (c ^ (1 / α) * x) := by
  have hid := weibullMaxSemistableCdf_scale_rpow hα hc hν_per (c ^ (1 / α) * x)
  rwa [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul] at hid

/-- Constant-`ν` specialization: for `0 < α` and `0 < κ`, `weibullMaxSemistableCdf α (fun _ ↦ κ)`
coincides with the cumulative distribution function of the reversed-Weibull generalized
extreme-value law `GEV(-κ ^ (-(1 / α)), α⁻¹ * κ ^ (-(1 / α)), -α⁻¹)`. -/
theorem weibullMaxSemistableCdf_const_eq_cdf_generalizedExtremeValueMeasure {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (x : ℝ) :
    weibullMaxSemistableCdf α (fun _ ↦ κ) x =
      cdf (generalizedExtremeValueMeasure (-(κ ^ (-(1 / α))))
        (α⁻¹ * κ ^ (-(1 / α))) (-α⁻¹)) x := by
  set r : ℝ := κ ^ (-(1 / α))
  have hr : 0 < r := Real.rpow_pos_of_pos hκ _
  have hs : 0 < α⁻¹ * r := mul_pos (inv_pos.mpr hα) hr
  have hξ : -α⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_pos.mpr hα).ne'
  rw [cdf_generalizedExtremeValueMeasure_eq hs hξ,
    show 1 + -α⁻¹ * ((x - -r) / (α⁻¹ * r)) = -(x / r) by field_simp [hα.ne', hr.ne']; ring,
    show -1 / -α⁻¹ = α by field_simp [hα.ne'],
    ite_eq_right (by linarith [inv_pos.mpr hα] : ¬ 0 < -α⁻¹)]
  rcases lt_or_ge x 0 with hx | hx
  · have hpos : 0 < -(x / r) := by
      rw [← neg_div]
      exact div_pos (neg_pos.mpr hx) hr
    rw [weibullMaxSemistableCdf_of_neg α _ hx, ite_eq_left hpos,
      show -(x / r) = (-x) * r⁻¹ by ring,
      Real.mul_rpow (neg_pos.mpr hx).le (inv_pos.mpr hr).le,
      Real.inv_rpow hr.le, ← Real.rpow_mul hκ.le,
      show -(1 / α) * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one, inv_inv]
    ring_nf
  · have hnonpos : ¬ 0 < -(x / r) := not_lt.mpr (neg_nonpos.mpr (div_nonneg hx hr.le))
    rw [weibullMaxSemistableCdf_of_nonneg α _ hx, ite_eq_right hnonpos]

private lemma high_amp_periodic_sin :
    Function.Periodic (fun t : ℝ ↦ 2 + 3 / 2 * Real.sin (2 * Real.pi * t)) 1 := by
  intro t
  dsimp only
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

private lemma high_amp_pos_sin (t : ℝ) :
    0 < 2 + 3 / 2 * Real.sin (2 * Real.pi * t) := by
  linarith [Real.neg_one_le_sin (2 * Real.pi * t)]

private lemma high_amp_eval_quarter :
    2 + 3 / 2 * Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 7 / 2 := by
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

private lemma high_amp_eval_three_quarters :
    2 + 3 / 2 * Real.sin (2 * Real.pi * (3 / 4 : ℝ)) = 1 / 2 := by
  rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two]
  norm_num

/-- Explicit continuous, `1`-periodic, strictly positive witness `ν(t) = 2 + (3 / 2) sin(2π t)`
for which `y ↦ y * ν (log y)` fails to be monotone on `(0, y₀]` for every `y₀ > 0`. -/
theorem exists_periodic_pos_not_monotoneOn_rpow_mul_log :
    ∃ ν : ℝ → ℝ, Continuous ν ∧ Function.Periodic ν 1 ∧ (∀ t, 0 < ν t) ∧
      ∀ y₀ > 0, ¬ MonotoneOn (fun y : ℝ ↦ y ^ (1 : ℝ) * ν (Real.log y)) (Set.Ioc 0 y₀) := by
  let ν : ℝ → ℝ := fun t ↦ 2 + 3 / 2 * Real.sin (2 * Real.pi * t)
  refine ⟨ν, by fun_prop, high_amp_periodic_sin, high_amp_pos_sin, fun y₀ hy₀ hmono ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / 4 - Real.log y₀)
  let y₁ : ℝ := Real.exp (1 / 4 - (k : ℝ))
  let y₂ : ℝ := Real.exp (3 / 4 - (k : ℝ))
  have hy₁₂ : y₁ < y₂ := Real.exp_lt_exp.mpr (by linarith)
  have hy₂_le : y₂ ≤ y₀ := by
    calc y₂ = Real.exp (3 / 4 - (k : ℝ)) := rfl
      _ ≤ Real.exp (Real.log y₀) := Real.exp_le_exp.mpr (by linarith)
      _ = y₀ := Real.exp_log hy₀
  have hle := hmono ⟨Real.exp_pos _, hy₁₂.le.trans hy₂_le⟩ ⟨Real.exp_pos _, hy₂_le⟩ hy₁₂.le
  dsimp only at hle
  have hν₁ : ν (1 / 4 - (k : ℝ)) = 7 / 2 := by
    have hper : ν (1 / 4 - (k : ℝ) * 1) = ν (1 / 4) := high_amp_periodic_sin.sub_nat_mul_eq k
    rw [mul_one] at hper
    exact hper.trans high_amp_eval_quarter
  have hν₂ : ν (3 / 4 - (k : ℝ)) = 1 / 2 := by
    have hper : ν (3 / 4 - (k : ℝ) * 1) = ν (3 / 4) := high_amp_periodic_sin.sub_nat_mul_eq k
    rw [mul_one] at hper
    exact hper.trans high_amp_eval_three_quarters
  rw [Real.rpow_one, Real.rpow_one, Real.log_exp, Real.log_exp, hν₁, hν₂] at hle
  have hexp_half : Real.exp (1 / 2) < 7 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_lt
      (Real.exp_one_lt_d9.trans (by norm_num))
  have hexp_split : Real.exp (3 / 4 - (k : ℝ)) = Real.exp (1 / 4 - (k : ℝ)) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split] at hle
  nlinarith [Real.exp_pos (1 / 4 - (k : ℝ)), hexp_half]

/-- Sharpness of the half-line monotonicity hypothesis: there exists a continuous, `1`-periodic,
strictly positive function `ν : ℝ → ℝ` such that `weibullMaxSemistableCdf 1 ν` is not monotone on
`ℝ`. -/
theorem exists_periodic_pos_not_monotone_weibullMaxSemistableCdf :
    ∃ ν : ℝ → ℝ, Continuous ν ∧ Function.Periodic ν 1 ∧ (∀ t, 0 < ν t) ∧
      ¬ Monotone (weibullMaxSemistableCdf 1 ν) := by
  obtain ⟨ν, hcont, hper, hpos, hnot_mono⟩ := exists_periodic_pos_not_monotoneOn_rpow_mul_log
  refine ⟨ν, hcont, hper, hpos, fun hmono_cdf ↦ hnot_mono 1 zero_lt_one ?_⟩
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have hx₁ : -y₂ < 0 := neg_lt_zero.mpr hy₂.1
  have hx₂ : -y₁ < 0 := neg_lt_zero.mpr hy₁.1
  have hcdf := hmono_cdf (neg_le_neg hy₁₂)
  rw [weibullMaxSemistableCdf_of_neg 1 ν hx₁, weibullMaxSemistableCdf_of_neg 1 ν hx₂,
    neg_neg, neg_neg, Real.exp_le_exp] at hcdf
  dsimp only
  linarith

/-! ### 4. Domain of Geometric Partial Attraction and Independent Partial Maxima -/

/-- `F` belongs to the *domain of geometric partial attraction* of `H` along integer block sequence
`k : ℕ → ℕ`, asymptotic block ratio `c ≥ 1`, and normalizing sequences `a, b : ℕ → ℝ` (`a n > 0`
for `n ≥ 1`) when `F` and `H` are cumulative distribution functions, `H` is non-degenerate,
`k n > 0` (`n ≥ 1`), `k (n + 1) / k n → c`, and `F ((a n)⁻¹ * x + b n) ^ k n → H x` at every
continuity point `x` of `H`. -/
def InGeomPartialAttractionAlong (F H : ℝ → ℝ) (k : ℕ → ℕ) (c : ℝ) (a b : ℕ → ℝ) : Prop :=
  IsCdf F ∧ IsCdf H ∧ (∃ x, 0 < H x ∧ H x < 1) ∧ 1 ≤ c ∧ (∀ n ≥ 1, 0 < k n) ∧
    Filter.Tendsto (fun n : ℕ ↦ (k (n + 1) : ℝ) / (k n : ℝ)) Filter.atTop (nhds c) ∧
    (∀ n ≥ 1, 0 < a n) ∧
    ∀ x : ℝ, ContinuousAt H x →
      Filter.Tendsto (fun n : ℕ ↦ F ((a n)⁻¹ * x + b n) ^ k n) Filter.atTop (nhds (H x))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.InGeomPartialAttractionAlong`. -/
theorem inGeomPartialAttractionAlong_def (F H : ℝ → ℝ) (k : ℕ → ℕ) (c : ℝ) (a b : ℕ → ℝ) :
    InGeomPartialAttractionAlong F H k c a b =
      (IsCdf F ∧ IsCdf H ∧ (∃ x, 0 < H x ∧ H x < 1) ∧ 1 ≤ c ∧ (∀ n ≥ 1, 0 < k n) ∧
        Filter.Tendsto (fun n : ℕ ↦ (k (n + 1) : ℝ) / (k n : ℝ)) Filter.atTop (nhds c) ∧
        (∀ n ≥ 1, 0 < a n) ∧
        ∀ x : ℝ, ContinuousAt H x →
          Filter.Tendsto (fun n : ℕ ↦ F ((a n)⁻¹ * x + b n) ^ k n) Filter.atTop (nhds (H x))) :=
  (rfl)

/-- Unpacks `PaperLib.ProbabilityTheory.InGeomPartialAttractionAlong` into its cumulative
distribution, non-degeneracy, geometric skeleton, positive scale, and pointwise continuity-limit
clauses. -/
@[grind =]
theorem inGeomPartialAttractionAlong_iff {F H : ℝ → ℝ} {k : ℕ → ℕ} {c : ℝ} {a b : ℕ → ℝ} :
    InGeomPartialAttractionAlong F H k c a b ↔
      IsCdf F ∧ IsCdf H ∧ (∃ x, 0 < H x ∧ H x < 1) ∧ 1 ≤ c ∧ (∀ n ≥ 1, 0 < k n) ∧
        Filter.Tendsto (fun n : ℕ ↦ (k (n + 1) : ℝ) / (k n : ℝ)) Filter.atTop (nhds c) ∧
        (∀ n ≥ 1, 0 < a n) ∧
        ∀ x : ℝ, ContinuousAt H x →
          Filter.Tendsto (fun n : ℕ ↦ F ((a n)⁻¹ * x + b n) ^ k n) Filter.atTop (nhds (H x)) :=
  Iff.rfl

/-- `F` belongs to the *domain of geometric partial attraction* of `H` with asymptotic block ratio
`c` if `InGeomPartialAttractionAlong F H k c a b` holds for some `(k, a, b)`. -/
def InGeomPartialAttraction (F H : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ k a b, InGeomPartialAttractionAlong F H k c a b

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.InGeomPartialAttraction`. -/
theorem inGeomPartialAttraction_def (F H : ℝ → ℝ) (c : ℝ) :
    InGeomPartialAttraction F H c = ∃ k a b, InGeomPartialAttractionAlong F H k c a b :=
  (rfl)

/-- Unpacks `PaperLib.ProbabilityTheory.InGeomPartialAttraction` into existence of `(k, a, b)`. -/
@[grind =]
theorem inGeomPartialAttraction_iff {F H : ℝ → ℝ} {c : ℝ} :
    InGeomPartialAttraction F H c ↔ ∃ k a b, InGeomPartialAttractionAlong F H k c a b :=
  Iff.rfl

/-- Exact lower-tail probability of the affinely normalized partial maximum over `Finset.range m`
for an independent identically distributed sequence `Y : ℕ → Ω → ℝ` with common law `μ`: for
`0 < m` and `0 < a`, `P.real {ω | a * (max_{0 ≤ j < m} Y j ω - b) ≤ x} = cdf μ (a⁻¹ * x + b) ^ m`.
-/
theorem measureReal_mul_sup'_range_sub_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ j, HasLaw (Y j) μ P) {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    P.real {ω | a * ((Finset.range m).sup' (Finset.nonempty_range_iff.mpr hm.ne')
      (fun j ↦ Y j ω) - b) ≤ x} = cdf μ (a⁻¹ * x + b) ^ m := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp hP
  set y : ℝ := a⁻¹ * x + b
  have hset : {ω | a * ((Finset.range m).sup' (Finset.nonempty_range_iff.mpr hm.ne')
      (fun j ↦ Y j ω) - b) ≤ x} = ⋂ j ∈ Finset.range m, Y j ⁻¹' Set.Iic y := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    rw [mul_comm a _, ← le_div_iff₀ ha, div_eq_inv_mul, sub_le_iff_le_add, Finset.sup'_le_iff]
  have hpre (j : ℕ) : P (Y j ⁻¹' Set.Iic y) = μ (Set.Iic y) := by
    rw [← Measure.map_apply_of_aemeasurable (hlaw j).aemeasurable measurableSet_Iic,
      (hlaw j).map_eq]
  rw [measureReal_def, hset,
    hindep.measure_inter_preimage_eq_mul (Finset.range m) (sets := fun _ ↦ Set.Iic y)
      fun _ _ ↦ measurableSet_Iic,
    Finset.prod_congr rfl fun j _ ↦ hpre j,
    Finset.prod_const, Finset.card_range, ENNReal.toReal_pow, ← measureReal_def, ← cdf_eq_real]

/-- Characterization of `InGeomPartialAttractionAlong (cdf μ) H k c a b` via convergence of
affinely normalized i.i.d. partial maxima `a (n + 1) * (max_{0 ≤ j < k (n + 1)} Y j - b (n + 1))`.
-/
theorem inGeomPartialAttractionAlong_cdf_iff_tendsto_sup'_range {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ j, HasLaw (Y j) μ P) {H : ℝ → ℝ} (hH : IsCdf H)
    (hH_nd : ∃ x, 0 < H x ∧ H x < 1) {k : ℕ → ℕ} {c : ℝ} (hc : 1 ≤ c)
    (hk : ∀ n ≥ 1, 0 < k n)
    (hratio : Tendsto (fun n : ℕ ↦ (k (n + 1) : ℝ) / (k n : ℝ)) atTop (nhds c))
    {a b : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 < a n) :
    InGeomPartialAttractionAlong (cdf μ) H k c a b ↔
      ∀ x : ℝ, ContinuousAt H x →
        Tendsto (fun n : ℕ ↦ P.real {ω | a (n + 1) *
          ((Finset.range (k (n + 1))).sup'
            (Finset.nonempty_range_iff.mpr (hk (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).ne')
            (fun j ↦ Y j ω) - b (n + 1)) ≤ x}) atTop (nhds (H x)) := by
  have heq (n : ℕ) (x : ℝ) :
      P.real {ω | a (n + 1) * ((Finset.range (k (n + 1))).sup'
        (Finset.nonempty_range_iff.mpr (hk (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).ne')
        (fun j ↦ Y j ω) - b (n + 1)) ≤ x} =
        cdf μ ((a (n + 1))⁻¹ * x + b (n + 1)) ^ k (n + 1) :=
    measureReal_mul_sup'_range_sub_le_of_iIndepFun hindep hlaw
      (hk (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
      (ha (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) (b (n + 1)) x
  rw [inGeomPartialAttractionAlong_iff]
  refine ⟨fun ⟨_, _, _, _, _, _, _, hlim⟩ x hx ↦
      ((tendsto_add_atTop_iff_nat 1).mpr (hlim x hx)).congr fun n ↦ (heq n x).symm,
    fun hlim ↦ ⟨isCdf_cdf μ, hH, hH_nd, hc, hk, hratio, ha, fun x hx ↦
      (tendsto_add_atTop_iff_nat 1).mp ((hlim x hx).congr fun n ↦ heq n x)⟩⟩

/-- Classical `c = 1, k(n) = n` specialization: for `[IsProbabilityMeasure μ]`,
`[IsNonDegenerateLaw ρ]`, and `a n > 0` (`n ≥ 1`), `InGeomPartialAttractionAlong (cdf μ) (cdf ρ)
(fun n ↦ n) 1 a b` is equivalent to `InMaxDomainOfAttractionAlong μ ρ (fun n ↦ (a n)⁻¹) b`. -/
theorem inGeomPartialAttractionAlong_cdf_id_iff_inMaxDomainOfAttractionAlong
    (μ ρ : Measure ℝ) [hμ : IsProbabilityMeasure μ] [hρ : IsNonDegenerateLaw ρ]
    {a b : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 < a n) :
    InGeomPartialAttractionAlong (cdf μ) (cdf ρ) (fun n ↦ n) 1 a b ↔
      InMaxDomainOfAttractionAlong μ ρ (fun n ↦ (a n)⁻¹) b := by
  have hnd : ∃ x : ℝ, 0 < cdf ρ x ∧ cdf ρ x < 1 :=
    (isNonDegenerateLaw_iff_exists_cdf_mem_Ioo (μ := ρ)).mp hρ
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    push_cast
    rw [add_div, div_self hn0, one_div]
  rw [inGeomPartialAttractionAlong_iff, inMaxDomainOfAttractionAlong_iff]
  refine ⟨fun ⟨_, _, _, _, _, _, _, hlim⟩ ↦
      ⟨hμ, hρ.toIsProbabilityMeasure, fun n hn ↦ inv_pos.mpr (ha n hn),
        fun x hx ↦ (hlim x hx).congr fun n ↦ by rw [add_comm]⟩,
    fun ⟨_, _, _, hlim⟩ ↦
      ⟨isCdf_cdf μ, isCdf_cdf ρ, hnd, le_rfl, fun n hn ↦ hn, hratio, ha,
        fun x hx ↦ (hlim x hx).congr fun n ↦ by rw [add_comm]⟩⟩

private lemma tendsto_natFloor_pow_div {c : ℝ} (hc : 1 < c) :
    Tendsto (fun n : ℕ ↦ ((⌊c ^ n⌋₊ : ℕ) : ℝ) / c ^ n) atTop (nhds 1) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hinv : Tendsto (fun n : ℕ ↦ (c ^ n)⁻¹) atTop (nhds 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr hc_pos).le (inv_lt_one_of_one_lt₀ hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hpow_pos : 0 < c ^ n := pow_pos hc_pos n
    have hlt : c ^ n - 1 < (⌊c ^ n⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (c ^ n)]
    calc 1 - (c ^ n)⁻¹ = (c ^ n - 1) / c ^ n := by rw [sub_div, div_self hpow_pos.ne', one_div]
      _ ≤ (⌊c ^ n⌋₊ : ℝ) / c ^ n := div_le_div_of_nonneg_right hlt.le hpow_pos.le
  · refine Eventually.of_forall fun n ↦ ?_
    have hpow_pos : 0 < c ^ n := pow_pos hc_pos n
    exact (div_le_one hpow_pos).mpr (Nat.floor_le (pow_nonneg hc_pos.le n))

/-- Every reversed-Weibull max-semistable cumulative distribution function
`H = weibullMaxSemistableCdf α ν` (`0 < α`, `1 < c`, `ν` continuous, positive, and
`(log c / α)`-periodic, with `y ↦ y ^ α * ν (log y)` monotone on `(0, y₀]`) belongs to its own
domain of geometric partial attraction along `k n = ⌊c ^ n⌋₊`, `a n = c ^ ((n : ℝ) / α)`, and
`b n = 0`. -/
theorem inGeomPartialAttractionAlong_weibullMaxSemistableCdf_self {α c y₀ : ℝ} {ν : ℝ → ℝ}
    (hα : 0 < α) (hc : 1 < c) (hν_cont : Continuous ν)
    (hν_per : Function.Periodic ν (Real.log c / α)) (hν_pos : ∀ t, 0 < ν t) (hy₀ : 0 < y₀)
    (hmono : MonotoneOn (fun y : ℝ ↦ y ^ α * ν (Real.log y)) (Set.Ioc 0 y₀)) :
    InGeomPartialAttractionAlong (weibullMaxSemistableCdf α ν) (weibullMaxSemistableCdf α ν)
      (fun n ↦ ⌊c ^ n⌋₊) c (fun n ↦ c ^ ((n : ℝ) / α)) (fun _ ↦ 0) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hT : 0 < Real.log c / α := div_pos (Real.log_pos hc) hα
  have hH : IsCdf (weibullMaxSemistableCdf α ν) :=
    isCdf_weibullMaxSemistableCdf hα hT hν_cont hν_per hν_pos hy₀ hmono
  have hk_pos : ∀ n ≥ 1, 0 < ⌊c ^ n⌋₊ := fun n _ ↦
    Nat.floor_pos.mpr (one_le_pow₀ hc.le)
  have hq := tendsto_natFloor_pow_div hc
  have hratio : Tendsto (fun n : ℕ ↦ ((⌊c ^ (n + 1)⌋₊ : ℕ) : ℝ) / (⌊c ^ n⌋₊ : ℝ))
      atTop (nhds c) := by
    have hnum : Tendsto (fun n : ℕ ↦ ((⌊c ^ (n + 1)⌋₊ : ℕ) : ℝ) / c ^ (n + 1)) atTop (nhds 1) :=
      (tendsto_add_atTop_iff_nat 1).mpr hq
    have hcomb : Tendsto (fun n : ℕ ↦ c * (((⌊c ^ (n + 1)⌋₊ : ℕ) : ℝ) / c ^ (n + 1)) /
        (((⌊c ^ n⌋₊ : ℕ) : ℝ) / c ^ n)) atTop (nhds (c * 1 / 1)) :=
      (hnum.const_mul c).div hq one_ne_zero
    rw [mul_one, div_one] at hcomb
    refine hcomb.congr fun n ↦ ?_
    have hc_pow : c ^ n ≠ 0 := (pow_pos hc_pos n).ne'
    rw [pow_succ']
    field_simp [hc_pos.ne', hc_pow]
  have hiter (n : ℕ) (x : ℝ) :
      weibullMaxSemistableCdf α ν ((c ^ ((n : ℝ) / α))⁻¹ * x) =
        weibullMaxSemistableCdf α ν x ^ ((c ^ n)⁻¹) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have hscale_split : (c ^ (((n + 1 : ℕ) : ℝ) / α))⁻¹ * x =
          (c ^ ((n : ℝ) / α))⁻¹ * (c ^ (-(1 / α)) * x) := by
        rw [← Real.rpow_neg hc_pos.le, ← Real.rpow_neg hc_pos.le, ← mul_assoc,
          ← Real.rpow_add hc_pos]
        congr 2
        push_cast
        ring
      rw [hscale_split, ih, ← weibullMaxSemistableCdf_scale_rpow hα hc_pos hν_per x,
        ← Real.rpow_mul (weibullMaxSemistableCdf_pos α ν _).le, pow_succ', mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  refine ⟨hH, hH, exists_mem_Ioo_weibullMaxSemistableCdf hν_pos, hc.le, hk_pos, hratio,
    fun n _ ↦ Real.rpow_pos_of_pos hc_pos _, fun x _ ↦ ?_⟩
  have hpos_x : 0 < weibullMaxSemistableCdf α ν x := weibullMaxSemistableCdf_pos α ν x
  have hexp_lim : Tendsto
      (fun n : ℕ ↦ weibullMaxSemistableCdf α ν x ^ (((⌊c ^ n⌋₊ : ℕ) : ℝ) / c ^ n))
      atTop (nhds (weibullMaxSemistableCdf α ν x ^ (1 : ℝ))) :=
    (Real.continuous_const_rpow hpos_x.ne').continuousAt.tendsto.comp hq
  rw [Real.rpow_one] at hexp_lim
  refine hexp_lim.congr fun n ↦ ?_
  rw [add_zero, hiter n x, ← Real.rpow_natCast _ ⌊c ^ n⌋₊,
    ← Real.rpow_mul hpos_x.le, inv_mul_eq_div]

/-- Existential corollary: every reversed-Weibull max-semistable cumulative distribution function
`weibullMaxSemistableCdf α ν` (`0 < α`, `1 < c`, `ν` continuous, positive, and
`(log c / α)`-periodic with half-line hazard monotonicity) satisfies `InGeomPartialAttraction` with
itself at ratio `c`. -/
theorem inGeomPartialAttraction_weibullMaxSemistableCdf_self {α c y₀ : ℝ} {ν : ℝ → ℝ}
    (hα : 0 < α) (hc : 1 < c) (hν_cont : Continuous ν)
    (hν_per : Function.Periodic ν (Real.log c / α)) (hν_pos : ∀ t, 0 < ν t) (hy₀ : 0 < y₀)
    (hmono : MonotoneOn (fun y : ℝ ↦ y ^ α * ν (Real.log y)) (Set.Ioc 0 y₀)) :
    InGeomPartialAttraction (weibullMaxSemistableCdf α ν) (weibullMaxSemistableCdf α ν) c :=
  ⟨_, _, _,
    inGeomPartialAttractionAlong_weibullMaxSemistableCdf_self hα hc hν_cont hν_per hν_pos hy₀ hmono⟩

end PaperLib.ProbabilityTheory
