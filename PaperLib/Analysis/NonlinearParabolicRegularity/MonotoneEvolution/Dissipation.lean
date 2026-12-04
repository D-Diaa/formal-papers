module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotone Evolution Operator Families and Integral Power Dissipation

For a real normed space `V`, a real normed pivot space `H`, and a continuous linear map
`ι : V →L[ℝ] H`, this module defines shifted monotone, strongly monotone, and pivot `p`-coercive
time-dependent operator families `A : ℝ → V → StrongDual ℝ V`, together with sharp scalar integral
power-dissipation comparison inequalities across the superlinear (`θ > 1`), linear (`θ = 1`), and
sublinear (`0 < θ < 1`) regimes.

## Main declarations

* `TauCeti.PDE.IsShiftedMonotoneOn`, `TauCeti.PDE.IsStronglyMonotoneOn`,
  `TauCeti.PDE.IsPivotPCoerciveOn`, `TauCeti.PDE.isStronglyMonotoneOn_of_garding`.
* `TauCeti.PDE.antitoneOn_of_sub_le_neg_mul_integral_rpow`,
  `TauCeti.PDE.eq_zero_of_mem_Icc_of_sub_le_neg_mul_integral_rpow`,
  `TauCeti.PDE.le_rpow_add_mul_sub_of_sub_le_neg_mul_integral_rpow`,
  `TauCeti.PDE.le_rpow_mul_sub_of_sub_le_neg_mul_integral_rpow`,
  `TauCeti.PDE.le_max_rpow_of_sub_le_neg_mul_integral_rpow`,
  `TauCeti.PDE.eq_zero_of_add_div_le_of_sub_le_neg_mul_integral_rpow`,
  `TauCeti.PDE.le_mul_exp_neg_of_sub_le_neg_mul_integral`,
  `TauCeti.PDE.le_mul_exp_neg_of_sub_le_neg_mul_integral_rpow_one`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### Monotone, strongly monotone, and pivot `p`-coercive operator families -/

section Operators

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A time-dependent operator family `A : ℝ → V → StrongDual ℝ V` is **shifted monotone** on `I`
relative to `ι : V →L[ℝ] H` with shift `ω : ℝ` if `-ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤
(A t v₁ - A t v₂) (v₁ - v₂)` for all `t ∈ I` and `v₁, v₂ : V`. -/
def IsShiftedMonotoneOn (ι : V →L[ℝ] H) (I : Set ℝ) (A : ℝ → V → StrongDual ℝ V) (ω : ℝ) : Prop :=
  ∀ ⦃t⦄, t ∈ I → ∀ v₁ v₂ : V, -ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂)

/-- Definitional unfolding of `IsShiftedMonotoneOn`. -/
theorem isShiftedMonotoneOn_def {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V} {ω : ℝ} :
    IsShiftedMonotoneOn ι I A ω =
      ∀ ⦃t⦄, t ∈ I → ∀ v₁ v₂ : V, -ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂) := by
  rfl

/-- Logical characterization of `IsShiftedMonotoneOn`. -/
@[simp, grind =]
theorem isShiftedMonotoneOn_iff {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V} {ω : ℝ} :
    IsShiftedMonotoneOn ι I A ω ↔
      ∀ ⦃t⦄, t ∈ I → ∀ v₁ v₂ : V, -ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂) :=
  Iff.rfl

/-- Pointwise shifted-monotonicity inequality extracted from `IsShiftedMonotoneOn`. -/
theorem IsShiftedMonotoneOn.le_sub_apply {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {ω : ℝ} (hA : IsShiftedMonotoneOn ι I A ω) {t : ℝ} (ht : t ∈ I) (v₁ v₂ : V) :
    -ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂) :=
  hA ht v₁ v₂

/-- Shifted monotonicity restricts to any subset of the time domain. -/
theorem IsShiftedMonotoneOn.mono_set {ι : V →L[ℝ] H} {I J : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {ω : ℝ} (hA : IsShiftedMonotoneOn ι J A ω) (hIJ : I ⊆ J) :
    IsShiftedMonotoneOn ι I A ω :=
  fun _ ht v₁ v₂ ↦ hA (hIJ ht) v₁ v₂

/-- Increasing the shift constant preserves `IsShiftedMonotoneOn`. -/
theorem IsShiftedMonotoneOn.mono_shift {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {ω₁ ω₂ : ℝ} (hA : IsShiftedMonotoneOn ι I A ω₁) (hω : ω₁ ≤ ω₂) :
    IsShiftedMonotoneOn ι I A ω₂ := fun _ ht v₁ v₂ ↦
  (mul_le_mul_of_nonneg_right (neg_le_neg hω) (sq_nonneg _)).trans (hA ht v₁ v₂)

/-- A time-dependent operator family `A : ℝ → V → StrongDual ℝ V` is **strongly monotone** on `I`
relative to `ι : V →L[ℝ] H` with coercivity `μ > 0` and shift `ω : ℝ` if `0 < μ` and
`μ * ‖v₁ - v₂‖ ^ 2 - ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂)` on `I`. -/
def IsStronglyMonotoneOn (ι : V →L[ℝ] H) (I : Set ℝ) (A : ℝ → V → StrongDual ℝ V)
    (μ ω : ℝ) : Prop :=
  0 < μ ∧ ∀ ⦃t⦄, t ∈ I → ∀ v₁ v₂ : V,
    μ * ‖v₁ - v₂‖ ^ 2 - ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂)

/-- Definitional unfolding of `IsStronglyMonotoneOn`. -/
theorem isStronglyMonotoneOn_def {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {μ ω : ℝ} :
    IsStronglyMonotoneOn ι I A μ ω =
      (0 < μ ∧ ∀ ⦃t⦄, t ∈ I → ∀ v₁ v₂ : V,
        μ * ‖v₁ - v₂‖ ^ 2 - ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂)) := by
  rfl

/-- Logical characterization of `IsStronglyMonotoneOn`. -/
@[simp, grind =]
theorem isStronglyMonotoneOn_iff {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {μ ω : ℝ} :
    IsStronglyMonotoneOn ι I A μ ω ↔
      0 < μ ∧ ∀ ⦃t⦄, t ∈ I → ∀ v₁ v₂ : V,
        μ * ‖v₁ - v₂‖ ^ 2 - ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂) :=
  Iff.rfl

/-- Positivity of the coercivity constant `μ` extracted from `IsStronglyMonotoneOn`. -/
theorem IsStronglyMonotoneOn.pos {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {μ ω : ℝ} (hA : IsStronglyMonotoneOn ι I A μ ω) : 0 < μ :=
  hA.1

/-- Pointwise strong-monotonicity inequality extracted from `IsStronglyMonotoneOn`. -/
theorem IsStronglyMonotoneOn.le_sub_apply {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {μ ω : ℝ} (hA : IsStronglyMonotoneOn ι I A μ ω) {t : ℝ} (ht : t ∈ I) (v₁ v₂ : V) :
    μ * ‖v₁ - v₂‖ ^ 2 - ω * ‖ι (v₁ - v₂)‖ ^ 2 ≤ (A t v₁ - A t v₂) (v₁ - v₂) :=
  hA.2 ht v₁ v₂

/-- Strong monotonicity restricts to any subset of the time domain. -/
theorem IsStronglyMonotoneOn.mono_set {ι : V →L[ℝ] H} {I J : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {μ ω : ℝ} (hA : IsStronglyMonotoneOn ι J A μ ω) (hIJ : I ⊆ J) :
    IsStronglyMonotoneOn ι I A μ ω :=
  ⟨hA.1, fun _ ht v₁ v₂ ↦ hA.2 (hIJ ht) v₁ v₂⟩

/-- Increasing the shift constant preserves `IsStronglyMonotoneOn`. -/
theorem IsStronglyMonotoneOn.mono_shift {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {μ ω₁ ω₂ : ℝ} (hA : IsStronglyMonotoneOn ι I A μ ω₁) (hω : ω₁ ≤ ω₂) :
    IsStronglyMonotoneOn ι I A μ ω₂ :=
  ⟨hA.1, fun _ ht v₁ v₂ ↦ by
    linarith [hA.2 ht v₁ v₂, mul_le_mul_of_nonneg_right (neg_le_neg hω) (sq_nonneg ‖ι (v₁ - v₂)‖)]⟩

/-- Decreasing the positive coercivity constant preserves `IsStronglyMonotoneOn`. -/
theorem IsStronglyMonotoneOn.mono_coercivity {ι : V →L[ℝ] H} {I : Set ℝ}
    {A : ℝ → V → StrongDual ℝ V} {μ₁ μ₂ ω : ℝ} (hA : IsStronglyMonotoneOn ι I A μ₂ ω)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    IsStronglyMonotoneOn ι I A μ₁ ω :=
  ⟨hμ₁, fun _ ht v₁ v₂ ↦ by
    linarith [hA.2 ht v₁ v₂, mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖v₁ - v₂‖)]⟩

/-- Every strongly monotone operator family is shifted monotone with the same shift constant. -/
theorem IsStronglyMonotoneOn.isShiftedMonotoneOn {ι : V →L[ℝ] H} {I : Set ℝ}
    {A : ℝ → V → StrongDual ℝ V} {μ ω : ℝ} (hA : IsStronglyMonotoneOn ι I A μ ω) :
    IsShiftedMonotoneOn ι I A ω :=
  fun _ ht v₁ v₂ ↦ by linarith [hA.2 ht v₁ v₂, mul_nonneg hA.1.le (sq_nonneg ‖v₁ - v₂‖)]

/-- Any family of continuous linear operators `B : ℝ → V →L[ℝ] StrongDual ℝ V` satisfying
Gårding's inequality `μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 ≤ B t v v` on `I` (`0 < μ`) is strongly monotone
on `I` relative to `ι`. -/
theorem isStronglyMonotoneOn_of_garding {ι : V →L[ℝ] H} {I : Set ℝ}
    {B : ℝ → V →L[ℝ] StrongDual ℝ V} {μ ω : ℝ} (hμ : 0 < μ)
    (hB : ∀ t ∈ I, ∀ v : V, μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 ≤ B t v v) :
    IsStronglyMonotoneOn ι I (fun t v ↦ B t v) μ ω :=
  ⟨hμ, fun t ht v₁ v₂ ↦ by simpa only [← map_sub] using hB t ht (v₁ - v₂)⟩

/-- A time-dependent operator family `A : ℝ → V → StrongDual ℝ V` is **pivot `p`-coercive** on `I`
relative to `ι : V →L[ℝ] H` with exponent `p > 0` and constant `c₀ > 0` if `0 < p`, `0 < c₀`, and
`c₀ * ‖ι v‖ ^ p ≤ A t v v` for all `t ∈ I` and `v : V`. -/
def IsPivotPCoerciveOn (ι : V →L[ℝ] H) (I : Set ℝ) (A : ℝ → V → StrongDual ℝ V)
    (p c₀ : ℝ) : Prop :=
  0 < p ∧ 0 < c₀ ∧ ∀ ⦃t⦄, t ∈ I → ∀ v : V, c₀ * ‖ι v‖ ^ p ≤ A t v v

/-- Definitional unfolding of `IsPivotPCoerciveOn`. -/
theorem isPivotPCoerciveOn_def {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {p c₀ : ℝ} :
    IsPivotPCoerciveOn ι I A p c₀ =
      (0 < p ∧ 0 < c₀ ∧ ∀ ⦃t⦄, t ∈ I → ∀ v : V, c₀ * ‖ι v‖ ^ p ≤ A t v v) := by
  rfl

/-- Logical characterization of `IsPivotPCoerciveOn`. -/
@[simp, grind =]
theorem isPivotPCoerciveOn_iff {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {p c₀ : ℝ} :
    IsPivotPCoerciveOn ι I A p c₀ ↔
      0 < p ∧ 0 < c₀ ∧ ∀ ⦃t⦄, t ∈ I → ∀ v : V, c₀ * ‖ι v‖ ^ p ≤ A t v v :=
  Iff.rfl

/-- Positivity of the coercivity exponent `p` extracted from `IsPivotPCoerciveOn`. -/
theorem IsPivotPCoerciveOn.exponent_pos {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {p c₀ : ℝ} (hA : IsPivotPCoerciveOn ι I A p c₀) : 0 < p :=
  hA.1

/-- Positivity of the coercivity constant `c₀` extracted from `IsPivotPCoerciveOn`. -/
theorem IsPivotPCoerciveOn.const_pos {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {p c₀ : ℝ} (hA : IsPivotPCoerciveOn ι I A p c₀) : 0 < c₀ :=
  hA.2.1

/-- Pointwise pivot `p`-coercivity inequality extracted from `IsPivotPCoerciveOn`. -/
theorem IsPivotPCoerciveOn.le_apply {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {p c₀ : ℝ} (hA : IsPivotPCoerciveOn ι I A p c₀) {t : ℝ} (ht : t ∈ I) (v : V) :
    c₀ * ‖ι v‖ ^ p ≤ A t v v :=
  hA.2.2 ht v

/-- Pivot `p`-coercivity restricts to any subset of the time domain. -/
theorem IsPivotPCoerciveOn.mono_set {ι : V →L[ℝ] H} {I J : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {p c₀ : ℝ} (hA : IsPivotPCoerciveOn ι J A p c₀) (hIJ : I ⊆ J) :
    IsPivotPCoerciveOn ι I A p c₀ :=
  ⟨hA.1, hA.2.1, fun _ ht v ↦ hA.2.2 (hIJ ht) v⟩

/-- Decreasing the positive coercivity constant preserves `IsPivotPCoerciveOn`. -/
theorem IsPivotPCoerciveOn.mono_const {ι : V →L[ℝ] H} {I : Set ℝ} {A : ℝ → V → StrongDual ℝ V}
    {p c₁ c₂ : ℝ} (hA : IsPivotPCoerciveOn ι I A p c₂) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    IsPivotPCoerciveOn ι I A p c₁ :=
  ⟨hA.1, hc₁, fun _ ht v ↦
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (norm_nonneg _) _)).trans (hA.2.2 ht v)⟩

end Operators

/-! ### Integral power-dissipation comparison and finite-time extinction -/

section IntegralPowerDissipation

private theorem hasDerivAt_const_add_mul_sub (c m a x : ℝ) :
    HasDerivAt (fun s ↦ c + m * (s - a)) m x := by
  simpa only [id_eq, mul_one] using (((hasDerivAt_id x).sub_const a).const_mul m).const_add c

private theorem hasDerivAt_const_sub_mul_sub (c m a x : ℝ) :
    HasDerivAt (fun s ↦ c - m * (s - a)) (-m) x := by
  simpa only [id_eq, mul_one] using (((hasDerivAt_id x).sub_const a).const_mul m).const_sub c

private theorem exists_frequently_slope_lt_of_sub_le_integral {E f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → E t - E s ≤ ∫ r in s..t, f r)
    {x : ℝ} (hx : x ∈ Ico a b) {r : ℝ} (hr : f x < r) :
    ∃ᶠ z in 𝓝[>] x, slope E x z < r := by
  have hint : IntegrableOn f (Icc a b) := hf.integrableOn_Icc
  have hmem : Icc a b ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hx
  have hsub : uIcc a x ⊆ Icc a b := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2.le
  have hderiv : HasDerivWithinAt (fun z ↦ ∫ s in a..z, f s) (f x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right (hint.mono_set hsub).intervalIntegrable
      ((hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hf x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem)
  have hslope_prim : ∀ᶠ z in 𝓝[>] x, slope (fun z ↦ ∫ s in a..z, f s) x z < r :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hderiv.Ioi_of_Ici (Iio_mem_nhds hr)
  refine Filter.Eventually.frequently ?_
  filter_upwards [hslope_prim, Ioc_mem_nhdsGT hx.2] with z hz_lt hz_mem
  have hx_icc : x ∈ Icc a b := Ico_subset_Icc_self hx
  have hz_icc : z ∈ Icc a b := ⟨hx.1.trans hz_mem.1.le, hz_mem.2⟩
  have haz_sub : uIcc a z ⊆ Icc a b := by
    rw [uIcc_of_le hz_icc.1]; exact Icc_subset_Icc_right hz_icc.2
  have hprim_sub : (∫ s in a..z, f s) - (∫ s in a..x, f s) = ∫ s in x..z, f s :=
    intervalIntegral.integral_interval_sub_left (hint.mono_set haz_sub).intervalIntegrable
      (hint.mono_set hsub).intervalIntegrable
  have hle : slope E x z ≤ slope (fun z ↦ ∫ s in a..z, f s) x z := by
    rw [slope_def_field, slope_def_field, hprim_sub]
    exact div_le_div_of_nonneg_right (hdiss hx_icc hz_icc hz_mem.1.le) (sub_pos.2 hz_mem.1).le
  exact hle.trans_lt hz_lt

/-- **Antitonicity under integral power dissipation.** If `0 ≤ k`, `E` is nonnegative on `[a, b]`,
and `E t - E s ≤ -k * ∫ r in s..t, E r ^ θ` whenever `a ≤ s ≤ t ≤ b`, then `E` is nonincreasing on
`[a, b]`. -/
theorem antitoneOn_of_sub_le_neg_mul_integral_rpow {E : ℝ → ℝ} {a b k θ : ℝ}
    (hk : 0 ≤ k) (hE_nonneg : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ -k * ∫ r in s..t, E r ^ θ) :
    AntitoneOn E (Icc a b) := fun s hs t ht hst ↦ by
  have hint_nn : 0 ≤ ∫ r in s..t, E r ^ θ :=
    intervalIntegral.integral_nonneg hst fun r hr ↦
      Real.rpow_nonneg (hE_nonneg r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩) θ
  nlinarith [hdiss hs ht hst]

/-- **Zero propagation under integral power dissipation.** Under the hypotheses of
`antitoneOn_of_sub_le_neg_mul_integral_rpow`, if `E s₀ = 0` at `s₀ ∈ [a, b]`, then `E t = 0` for
all `t ∈ [s₀, b]`. -/
theorem eq_zero_of_mem_Icc_of_sub_le_neg_mul_integral_rpow {E : ℝ → ℝ} {a b k θ s₀ : ℝ}
    (hk : 0 ≤ k) (hE_nonneg : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ -k * ∫ r in s..t, E r ^ θ)
    (hs₀ : s₀ ∈ Icc a b) (hEs₀ : E s₀ = 0) {t : ℝ} (ht : t ∈ Icc s₀ b) :
    E t = 0 := by
  have ht_ab : t ∈ Icc a b := ⟨hs₀.1.trans ht.1, ht.2⟩
  exact le_antisymm
    ((antitoneOn_of_sub_le_neg_mul_integral_rpow hk hE_nonneg hdiss hs₀ ht_ab ht.1).trans_eq hEs₀)
    (hE_nonneg t ht_ab)

private theorem le_barrier_superlinear {E : ℝ → ℝ} {a b k k' θ δ : ℝ}
    (hk'₀ : 0 < k') (hk'k : k' < k) (hθ : 1 < θ) (hδ : 0 < δ) (ha_le : E a ≤ δ)
    (hE_cont : ContinuousOn E (Icc a b))
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ -k * ∫ r in s..t, E r ^ θ) :
    ∀ ⦃t⦄, t ∈ Icc a b →
      E t ≤ (δ ^ (1 - θ) + (θ - 1) * k' * (t - a)) ^ (-1 / (θ - 1)) := by
  have hθ1 : 0 < θ - 1 := sub_pos.2 hθ
  set g : ℝ → ℝ := fun s ↦ δ ^ (1 - θ) + (θ - 1) * k' * (s - a)
  set B : ℝ → ℝ := fun s ↦ g s ^ (-1 / (θ - 1))
  have hg_pos : ∀ s ∈ Icc a b, 0 < g s := fun s hs ↦
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hδ _)
      (mul_nonneg (mul_nonneg hθ1.le hk'₀.le) (sub_nonneg.2 hs.1))
  have hf_cont : ContinuousOn (fun r ↦ -k * E r ^ θ) (Icc a b) :=
    continuousOn_const.mul (hE_cont.rpow_const fun _ _ ↦ Or.inr (by linarith))
  have hdiss' : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ ∫ r in s..t, (-k * E r ^ θ) := fun s t hs ht hst ↦ by
    simpa only [intervalIntegral.integral_const_mul] using hdiss hs ht hst
  have hBa : B a = δ := by
    simp only [B, g, sub_self, mul_zero, add_zero, ← Real.rpow_mul hδ.le]
    have hexp : (1 - θ) * (-1 / (θ - 1)) = 1 := by have := hθ1.ne'; field_simp; ring
    rw [hexp, Real.rpow_one]
  have hB_cont : ContinuousOn B (Icc a b) :=
    (by fun_prop : Continuous g).continuousOn.rpow_const fun s hs ↦ Or.inl (hg_pos s hs).ne'
  have hB_deriv : ∀ x ∈ Ico a b, HasDerivWithinAt B (-k' * B x ^ θ) (Ici x) x := by
    intro x hx
    have hgx : 0 < g x := hg_pos x (Ico_subset_Icc_self hx)
    have hg_d : HasDerivAt g ((θ - 1) * k') x :=
      hasDerivAt_const_add_mul_sub (δ ^ (1 - θ)) ((θ - 1) * k') a x
    refine ((hg_d.rpow_const (p := -1 / (θ - 1)) (Or.inl hgx.ne')).congr_deriv ?_).hasDerivWithinAt
    have hpow : B x ^ θ = g x ^ (-1 / (θ - 1) - 1) := by
      simp only [B, ← Real.rpow_mul hgx.le]
      congr 1; have := hθ1.ne'; field_simp; ring
    rw [hpow]; have := hθ1.ne'; field_simp
  refine image_le_of_liminf_slope_right_lt_deriv_boundary' hE_cont
    (fun x hx r hr ↦ exists_frequently_slope_lt_of_sub_le_integral hf_cont hdiss' hx hr)
    (ha_le.trans_eq hBa.symm) hB_cont hB_deriv fun x hx hEB ↦ ?_
  have hBxθ_pos : 0 < B x ^ θ :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hg_pos x (Ico_subset_Icc_self hx)) _) θ
  rw [hEB]
  exact mul_lt_mul_of_pos_right (neg_lt_neg hk'k) hBxθ_pos

/-- **Superlinear integral power-dissipation bound (`1 < θ`, positive initial energy).** If `0 < k`,
`1 < θ`, `E` is continuous on `[a, b]` with `0 < E a`, and `E t - E s ≤ -k * ∫ r in s..t, E r ^ θ`
whenever `a ≤ s ≤ t ≤ b`, then `E t ≤ (E a ^ (1 - θ) + (θ - 1) * k * (t - a)) ^ (-1 / (θ - 1))`
for every `t ∈ [a, b]` (without requiring pointwise nonnegativity of `E`). -/
theorem le_rpow_add_mul_sub_of_sub_le_neg_mul_integral_rpow {E : ℝ → ℝ} {a b k θ : ℝ}
    (hk : 0 < k) (hθ : 1 < θ) (hE_cont : ContinuousOn E (Icc a b)) (hEa : 0 < E a)
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ -k * ∫ r in s..t, E r ^ θ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    E t ≤ (E a ^ (1 - θ) + (θ - 1) * k * (t - a)) ^ (-1 / (θ - 1)) := by
  have hbase_pos : 0 < E a ^ (1 - θ) + (θ - 1) * k * (t - a) :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hEa _)
      (mul_nonneg (mul_nonneg (sub_nonneg.2 hθ.le) hk.le) (sub_nonneg.2 ht.1))
  have htend : Tendsto
      (fun k' : ℝ ↦ (E a ^ (1 - θ) + (θ - 1) * k' * (t - a)) ^ (-1 / (θ - 1)))
      (𝓝[<] k) (𝓝 ((E a ^ (1 - θ) + (θ - 1) * k * (t - a)) ^ (-1 / (θ - 1)))) :=
    (((by fun_prop : Continuous fun k' : ℝ ↦
      E a ^ (1 - θ) + (θ - 1) * k' * (t - a)).continuousAt).rpow_const
      (Or.inl hbase_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hk] with k' hk'
  exact le_barrier_superlinear hk'.1 hk'.2 hθ hEa le_rfl hE_cont hdiss ht

/-- **Universal initial-data-independent superlinear bound (`1 < θ`).** If `0 < k`, `1 < θ`, `E` is
continuous on `[a, b]`, and `E t - E s ≤ -k * ∫ r in s..t, E r ^ θ` whenever `a ≤ s ≤ t ≤ b`, then
without any hypothesis on `E a`, `E t ≤ ((θ - 1) * k * (t - a)) ^ (-1 / (θ - 1))` for all
`t ∈ (a, b]`. -/
theorem le_rpow_mul_sub_of_sub_le_neg_mul_integral_rpow {E : ℝ → ℝ} {a b k θ : ℝ}
    (hk : 0 < k) (hθ : 1 < θ) (hE_cont : ContinuousOn E (Icc a b))
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ -k * ∫ r in s..t, E r ^ θ)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    E t ≤ ((θ - 1) * k * (t - a)) ^ (-1 / (θ - 1)) := by
  have hθ1 : 0 < θ - 1 := sub_pos.2 hθ
  have hta : 0 < t - a := sub_pos.2 ht.1
  set δ : ℝ := max (E a) 1
  have hδ : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbase_pos : 0 < (θ - 1) * k * (t - a) := mul_pos (mul_pos hθ1 hk) hta
  have htend : Tendsto
      (fun k' : ℝ ↦ ((θ - 1) * k' * (t - a)) ^ (-1 / (θ - 1)))
      (𝓝[<] k) (𝓝 (((θ - 1) * k * (t - a)) ^ (-1 / (θ - 1)))) :=
    (((by fun_prop : Continuous fun k' : ℝ ↦
      (θ - 1) * k' * (t - a)).continuousAt).rpow_const
      (Or.inl hbase_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hk] with k' hk'
  have hle_bar := le_barrier_superlinear hk'.1 hk'.2 hθ hδ (le_max_left _ _) hE_cont hdiss
    (Ioc_subset_Icc_self ht)
  have hδ_pos : 0 < δ ^ (1 - θ) := Real.rpow_pos_of_pos hδ _
  exact hle_bar.trans (Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos hθ1 hk'.1) hta)
    (by linarith) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ1.le))

/-- **Sublinear fast-diffusion integral power-dissipation bound (`0 < θ < 1`).** If `0 < k`,
`0 < θ`, `θ < 1`, `E` is continuous and nonnegative on `[a, b]`, and
`E t - E s ≤ -k * ∫ r in s..t, E r ^ θ` whenever `a ≤ s ≤ t ≤ b`, then
`E t ≤ max (E a ^ (1 - θ) - (1 - θ) * k * (t - a)) 0 ^ (1 / (1 - θ))` for all `t ∈ [a, b]`. -/
theorem le_max_rpow_of_sub_le_neg_mul_integral_rpow {E : ℝ → ℝ} {a b k θ : ℝ}
    (hk : 0 < k) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hE_cont : ContinuousOn E (Icc a b))
    (hE_nonneg : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ -k * ∫ r in s..t, E r ^ θ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    E t ≤ max (E a ^ (1 - θ) - (1 - θ) * k * (t - a)) 0 ^ (1 / (1 - θ)) := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  rcases (hE_nonneg a ha_mem).eq_or_lt with hEa0 | hEa_pos
  · rw [eq_zero_of_mem_Icc_of_sub_le_neg_mul_integral_rpow hk.le hE_nonneg hdiss ha_mem
      hEa0.symm ht]
    exact Real.rpow_nonneg (le_max_right _ _) _
  have hf_cont : ContinuousOn (fun r ↦ -k * E r ^ θ) (Icc a b) :=
    continuousOn_const.mul (hE_cont.rpow_const fun _ _ ↦ Or.inr hθ₀.le)
  have hdiss' : ∀ ⦃s₁ s₂⦄, s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₁ ≤ s₂ →
      E s₂ - E s₁ ≤ ∫ r in s₁..s₂, (-k * E r ^ θ) := fun s₁ s₂ hs₁ hs₂ hs₁₂ ↦ by
    simpa only [intervalIntegral.integral_const_mul] using hdiss hs₁ hs₂ hs₁₂
  have hbar_k' : ∀ k' ∈ Ioo 0 k,
      E t ≤ max (E a ^ (1 - θ) - (1 - θ) * k' * (t - a)) 0 ^ (1 / (1 - θ)) := by
    intro k' hk'
    set g : ℝ → ℝ := fun s ↦ E a ^ (1 - θ) - (1 - θ) * k' * (s - a)
    set B : ℝ → ℝ := fun s ↦ max (g s) 0 ^ (1 / (1 - θ))
    set T' : ℝ := a + E a ^ (1 - θ) / ((1 - θ) * k')
    have hdenom : 0 < (1 - θ) * k' := mul_pos h1θ hk'.1
    have haT' : a < T' := lt_add_of_pos_right a (div_pos (Real.rpow_pos_of_pos hEa_pos _) hdenom)
    have hbefore : ∀ τ ∈ Icc a b, τ < T' → E τ ≤ B τ := by
      intro τ hτ hτT'
      have hsub_τ : Icc a τ ⊆ Icc a b := Icc_subset_Icc_right hτ.2
      have hg_pos : ∀ s ∈ Icc a τ, 0 < g s := fun s hs ↦ by
        have hmul : (1 - θ) * k' * (s - a) < E a ^ (1 - θ) := by
          rw [mul_comm]; exact (lt_div_iff₀ hdenom).1 (by linarith [hs.2])
        linarith
      set B₀ : ℝ → ℝ := fun s ↦ g s ^ (1 / (1 - θ))
      have hB₀a : B₀ a = E a := by
        simp only [B₀, g, sub_self, mul_zero, sub_zero, ← Real.rpow_mul hEa_pos.le]
        have hexp : (1 - θ) * (1 / (1 - θ)) = 1 := by have := h1θ.ne'; field_simp
        rw [hexp, Real.rpow_one]
      have hB₀_cont : ContinuousOn B₀ (Icc a τ) :=
        (by fun_prop : Continuous g).continuousOn.rpow_const fun s hs ↦ Or.inl (hg_pos s hs).ne'
      have hB₀_deriv : ∀ x ∈ Ico a τ, HasDerivWithinAt B₀ (-k' * B₀ x ^ θ) (Ici x) x := by
        intro x hx
        have hgx : 0 < g x := hg_pos x (Ico_subset_Icc_self hx)
        have hg_d : HasDerivAt g (-((1 - θ) * k')) x :=
          hasDerivAt_const_sub_mul_sub (E a ^ (1 - θ)) ((1 - θ) * k') a x
        refine ((hg_d.rpow_const (p := 1 / (1 - θ)) (Or.inl hgx.ne')).congr_deriv
          ?_).hasDerivWithinAt
        have hpow : B₀ x ^ θ = g x ^ (1 / (1 - θ) - 1) := by
          simp only [B₀, ← Real.rpow_mul hgx.le]
          congr 1; have := h1θ.ne'; field_simp; ring
        rw [hpow]; have := h1θ.ne'; field_simp
      have hdiss_τ : ∀ ⦃s₁ s₂⦄, s₁ ∈ Icc a τ → s₂ ∈ Icc a τ → s₁ ≤ s₂ →
          E s₂ - E s₁ ≤ ∫ r in s₁..s₂, (-k * E r ^ θ) :=
        fun s₁ s₂ hs₁ hs₂ hs₁₂ ↦ hdiss' (hsub_τ hs₁) (hsub_τ hs₂) hs₁₂
      have hle_τ := image_le_of_liminf_slope_right_lt_deriv_boundary' (hE_cont.mono hsub_τ)
        (fun x hx r hr ↦ exists_frequently_slope_lt_of_sub_le_integral
          (hf_cont.mono hsub_τ) hdiss_τ hx hr)
        hB₀a.symm.le hB₀_cont hB₀_deriv (fun x hx hEB ↦ by
          have hBxθ_pos : 0 < B₀ x ^ θ :=
            Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hg_pos x (Ico_subset_Icc_self hx)) _) θ
          rw [hEB]; exact mul_lt_mul_of_pos_right (neg_lt_neg hk'.2) hBxθ_pos)
        (right_mem_Icc.2 hτ.1)
      simpa only [B₀, B, max_eq_left (hg_pos τ (right_mem_Icc.2 hτ.1)).le] using hle_τ
    rcases lt_or_ge t T' with htT' | hT't
    · exact hbefore t ht htT'
    · have hT'_mem : T' ∈ Icc a b := ⟨haT'.le, hT't.trans ht.2⟩
      have hBT' : B T' = 0 := by
        have hgT' : g T' = 0 := by
          simp only [g, T']
          have := h1θ.ne'; have := hk'.1.ne'; field_simp; ring
        simp only [B, hgT', max_self, Real.zero_rpow (one_div_ne_zero h1θ.ne')]
      have hB_cont : Continuous B :=
        ((by fun_prop : Continuous g).max continuous_const).rpow_const
          fun _ ↦ Or.inr (div_nonneg zero_le_one h1θ.le)
      have hE_lim : Tendsto E (𝓝[<] T') (𝓝 (E T')) :=
        (hE_cont T' hT'_mem).tendsto.mono_left <| nhdsWithin_le_iff.2 <|
          Filter.mem_of_superset (Ioo_mem_nhdsLT haT')
            fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hT'_mem.2⟩
      have hET'_le : E T' ≤ B T' := by
        refine le_of_tendsto_of_tendsto hE_lim
          (hB_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT haT'] with τ hτ
        exact hbefore τ ⟨hτ.1.le, hτ.2.le.trans hT'_mem.2⟩ hτ.2
      have hET'0 : E T' = 0 := le_antisymm (hET'_le.trans_eq hBT') (hE_nonneg T' hT'_mem)
      rw [eq_zero_of_mem_Icc_of_sub_le_neg_mul_integral_rpow hk.le hE_nonneg hdiss hT'_mem hET'0
        ⟨hT't, ht.2⟩]
      exact Real.rpow_nonneg (le_max_right _ _) _
  have hcont_k' : Continuous fun k' : ℝ ↦
      max (E a ^ (1 - θ) - (1 - θ) * k' * (t - a)) 0 ^ (1 / (1 - θ)) :=
    ((by fun_prop : Continuous fun k' : ℝ ↦
      E a ^ (1 - θ) - (1 - θ) * k' * (t - a)).max continuous_const).rpow_const
      fun _ ↦ Or.inr (div_nonneg zero_le_one h1θ.le)
  refine ge_of_tendsto (x := 𝓝[<] k)
    (hcont_k'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hk] with k' hk'
  exact hbar_k' k' hk'

/-- **Finite-time extinction under sublinear integral power dissipation (`0 < θ < 1`).** Under the
hypotheses of `le_max_rpow_of_sub_le_neg_mul_integral_rpow`, `E t = 0` for every `t ∈ [a, b]`
satisfying `a + E a ^ (1 - θ) / ((1 - θ) * k) ≤ t`. -/
theorem eq_zero_of_add_div_le_of_sub_le_neg_mul_integral_rpow {E : ℝ → ℝ} {a b k θ : ℝ}
    (hk : 0 < k) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hE_cont : ContinuousOn E (Icc a b))
    (hE_nonneg : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ -k * ∫ r in s..t, E r ^ θ)
    {t : ℝ} (ht : t ∈ Icc a b) (hext : a + E a ^ (1 - θ) / ((1 - θ) * k) ≤ t) :
    E t = 0 := by
  have hle := le_max_rpow_of_sub_le_neg_mul_integral_rpow hk hθ₀ hθ₁ hE_cont hE_nonneg hdiss ht
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  have hmul : E a ^ (1 - θ) ≤ (1 - θ) * k * (t - a) := by
    rw [mul_comm]; exact (div_le_iff₀ (mul_pos h1θ hk)).1 (by linarith)
  rw [max_eq_right (by linarith), Real.zero_rpow (one_div_ne_zero h1θ.ne')] at hle
  exact le_antisymm hle (hE_nonneg t ht)

/-- **Linear integral dissipation and growth comparison (arbitrary real rate `k`).** If `E` is
continuous on `[a, b]` and `E t - E s ≤ -k * ∫ r in s..t, E r` whenever `a ≤ s ≤ t ≤ b`, then
`E t ≤ E a * Real.exp (-k * (t - a))` for all `t ∈ [a, b]`. -/
theorem le_mul_exp_neg_of_sub_le_neg_mul_integral {E : ℝ → ℝ} {a b k : ℝ}
    (hE_cont : ContinuousOn E (Icc a b))
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → E t - E s ≤ -k * ∫ r in s..t, E r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    E t ≤ E a * Real.exp (-k * (t - a)) := by
  have hf_cont : ContinuousOn (fun r ↦ -k * E r) (Icc a b) := continuousOn_const.mul hE_cont
  have hdiss' : ∀ ⦃s₁ s₂⦄, s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₁ ≤ s₂ →
      E s₂ - E s₁ ≤ ∫ r in s₁..s₂, (-k * E r) := fun s₁ s₂ hs₁ hs₂ hs₁₂ ↦ by
    simpa only [intervalIntegral.integral_const_mul] using hdiss hs₁ hs₂ hs₁₂
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := fun x ↦ -k * E x)
    (δ := E a) (K := -k) (ε := 0) hE_cont
    (fun x hx r hr ↦ by
      simpa only [slope_def_field, div_eq_inv_mul] using
        exists_frequently_slope_lt_of_sub_le_integral hf_cont hdiss' hx hr)
    le_rfl (fun _ _ ↦ by simp) t ht
  simpa only [gronwallBound_ε0] using hgr

/-- **Linear regime (`θ = 1`) of integral power dissipation.** If `E` is continuous on `[a, b]`
and `E t - E s ≤ -k * ∫ r in s..t, E r ^ (1 : ℝ)` whenever `a ≤ s ≤ t ≤ b`, then
`E t ≤ E a * Real.exp (-k * (t - a))` for every `t ∈ [a, b]`. -/
theorem le_mul_exp_neg_of_sub_le_neg_mul_integral_rpow_one {E : ℝ → ℝ} {a b k : ℝ}
    (hE_cont : ContinuousOn E (Icc a b))
    (hdiss : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      E t - E s ≤ -k * ∫ r in s..t, E r ^ (1 : ℝ))
    {t : ℝ} (ht : t ∈ Icc a b) :
    E t ≤ E a * Real.exp (-k * (t - a)) :=
  le_mul_exp_neg_of_sub_le_neg_mul_integral hE_cont
    (fun s₁ s₂ hs₁ hs₂ hs₁₂ ↦ by simpa only [Real.rpow_one] using hdiss hs₁ hs₂ hs₁₂) ht

end IntegralPowerDissipation

end TauCeti.PDE
