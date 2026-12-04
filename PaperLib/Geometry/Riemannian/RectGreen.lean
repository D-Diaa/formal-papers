module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Rectangular Circulation and `C¹` Green's Identity on `ℝ²`

Self-contained real-analysis foundations on `ℝ × ℝ` for the `C²` proof of Hilbert's
non-immersion theorem for the hyperbolic plane in `ℝ³`:

1. **Rectangular circulation and interval-integral Fubini** (`TauCeti.rectCirc`,
   `TauCeti.intervalIntegral_swap_continuous`, `TauCeti.rectCirc_eq_zero_of_hasFDerivAt`,
   `TauCeti.rectCirc_add_horiz`, `TauCeti.rectCirc_add_vert`, `TauCeti.rectCirc_linear_comb`,
   `TauCeti.rectCirc_swap`).
2. **`C¹` Green's identity on rectangles** (`TauCeti.rectCirc_inner_fderiv`): proves
   `∮_{∂R} ⟨u, dv⟩ = ∬_R (⟨∂₁u, ∂₂v⟩ - ⟨∂₂u, ∂₁v⟩)` for arbitrary `C¹` maps `u, v : ℝ × ℝ → F`
   via 2D box-average smoothing `v_h(x, y) = h⁻² ∬_{[0,h]²} v(x+s, y+t)`, 1D FTC, and Fubini.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Pointwise Topology

noncomputable section

namespace TauCeti

/-! ### 1. Rectangular circulation and interval-integral Fubini -/

/-- Counterclockwise circulation of the 1-form `P dx + Q dy` around the boundary of the
coordinate rectangle `[a, b] × [c, d]`. -/
def rectCirc (P Q : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) -
    (∫ x in a..b, P (x, d)) - (∫ y in c..d, Q (a, y))

/-- Definitional unfolding of `rectCirc`. -/
@[simp]
theorem rectCirc_def (P Q : ℝ × ℝ → ℝ) (a b c d : ℝ) :
    rectCirc P Q a b c d =
      (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) -
        (∫ x in a..b, P (x, d)) - (∫ y in c..d, Q (a, y)) := rfl

/-- Fubini's theorem for interval integrals of a continuous function on `ℝ × ℝ`. -/
theorem intervalIntegral_swap_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, f (x, y)) = ∫ y in c..d, ∫ x in a..b, f (x, y) := by
  have swap_le : ∀ {a₁ b₁ c₁ d₁ : ℝ}, a₁ ≤ b₁ → c₁ ≤ d₁ →
      (∫ x in a₁..b₁, ∫ y in c₁..d₁, f (x, y)) =
        ∫ y in c₁..d₁, ∫ x in a₁..b₁, f (x, y) := fun {a₁ b₁ c₁ d₁} hab hcd ↦ by
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    have hint : Integrable f
        ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc c₁ d₁))) := by
      rw [Measure.prod_restrict]
      exact (hf.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap (f := fun x y ↦ f (x, y)) hint
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact swap_le hab hcd
  · rw [intervalIntegral.integral_symm d c]
    simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]
    exact congrArg Neg.neg (swap_le hab hdc)
  · rw [intervalIntegral.integral_symm b a]
    simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    exact congrArg Neg.neg (swap_le hba hcd)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm d c]
    simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm d c,
      intervalIntegral.integral_neg, neg_neg]
    exact swap_le hba hdc

/-- Rectangular circulation of a `C¹` gradient vanishes. -/
theorem rectCirc_eq_zero_of_hasFDerivAt {s P Q : ℝ × ℝ → ℝ}
    (hP : Continuous P) (hQ : Continuous Q)
    (hs : ∀ z, HasFDerivAt s
      (P z • ContinuousLinearMap.fst ℝ ℝ ℝ + Q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (a b c d : ℝ) : rectCirc P Q a b c d = 0 := by
  have hx (y : ℝ) : (∫ x in a..b, P (x, y)) = s (b, y) - s (a, y) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have hpair : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x :=
        HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y)
      have h1 := (hs (x, y)).comp_hasDerivAt x hpair
      simpa [Function.comp_def] using h1
    · exact (hP.comp (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable _ _
  have hy (x : ℝ) : (∫ y in c..d, Q (x, y)) = s (x, d) - s (x, c) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      have hpair : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
        HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y)
      have h1 := (hs (x, y)).comp_hasDerivAt y hpair
      simpa [Function.comp_def] using h1
    · exact (hQ.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
  rw [rectCirc_def, hx c, hx d, hy b, hy a]
  ring

/-- Additivity of `rectCirc` under splitting the first coordinate interval `[a, b]` at `m`. -/
theorem rectCirc_add_horiz {P Q : ℝ × ℝ → ℝ} (hP : Continuous P) (a m b c d : ℝ) :
    rectCirc P Q a m c d + rectCirc P Q m b c d = rectCirc P Q a b c d := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hP.comp (continuous_id.prodMk (continuous_const (y := c)))).intervalIntegrable a m)
    ((hP.comp (continuous_id.prodMk (continuous_const (y := c)))).intervalIntegrable m b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hP.comp (continuous_id.prodMk (continuous_const (y := d)))).intervalIntegrable a m)
    ((hP.comp (continuous_id.prodMk (continuous_const (y := d)))).intervalIntegrable m b)
  simp only [Function.comp_apply, id_eq] at h1 h2
  simp only [rectCirc_def]
  linarith [h1, h2]

/-- Additivity of `rectCirc` under splitting the second coordinate interval `[c, d]` at `m`. -/
theorem rectCirc_add_vert {P Q : ℝ × ℝ → ℝ} (hQ : Continuous Q) (a b c m d : ℝ) :
    rectCirc P Q a b c m + rectCirc P Q a b m d = rectCirc P Q a b c d := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hQ.comp ((continuous_const (y := b)).prodMk continuous_id)).intervalIntegrable c m)
    ((hQ.comp ((continuous_const (y := b)).prodMk continuous_id)).intervalIntegrable m d)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hQ.comp ((continuous_const (y := a)).prodMk continuous_id)).intervalIntegrable c m)
    ((hQ.comp ((continuous_const (y := a)).prodMk continuous_id)).intervalIntegrable m d)
  simp only [Function.comp_apply, id_eq] at h1 h2
  simp only [rectCirc_def]
  linarith [h1, h2]

/-- Linearity of `rectCirc`: linear combination of two continuous 1-forms. -/
theorem rectCirc_linear_comb {P₁ Q₁ P₂ Q₂ : ℝ × ℝ → ℝ}
    (hP₁ : Continuous P₁) (hQ₁ : Continuous Q₁) (hP₂ : Continuous P₂) (hQ₂ : Continuous Q₂)
    (α β a b c d : ℝ) :
    rectCirc (fun z ↦ α * P₁ z + β * P₂ z) (fun z ↦ α * Q₁ z + β * Q₂ z) a b c d =
      α * rectCirc P₁ Q₁ a b c d + β * rectCirc P₂ Q₂ a b c d := by
  have hiP (y : ℝ) : (∫ x in a..b, α * P₁ (x, y) + β * P₂ (x, y)) =
      α * (∫ x in a..b, P₁ (x, y)) + β * (∫ x in a..b, P₂ (x, y)) := by
    have h1 : IntervalIntegrable (fun x ↦ α * P₁ (x, y)) volume a b :=
      (continuous_const.mul (hP₁.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
        a b
    have h2 : IntervalIntegrable (fun x ↦ β * P₂ (x, y)) volume a b :=
      (continuous_const.mul (hP₂.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
        a b
    rw [intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hiQ (x : ℝ) : (∫ y in c..d, α * Q₁ (x, y) + β * Q₂ (x, y)) =
      α * (∫ y in c..d, Q₁ (x, y)) + β * (∫ y in c..d, Q₂ (x, y)) := by
    have h1 : IntervalIntegrable (fun y ↦ α * Q₁ (x, y)) volume c d :=
      (continuous_const.mul (hQ₁.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
        c d
    have h2 : IntervalIntegrable (fun y ↦ β * Q₂ (x, y)) volume c d :=
      (continuous_const.mul (hQ₂.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
        c d
    rw [intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [rectCirc_def, hiP, hiQ]
  ring

/-- Swapping coordinates reverses the orientation of `rectCirc`. -/
theorem rectCirc_swap (P Q : ℝ × ℝ → ℝ) (a b c d : ℝ) :
    rectCirc (fun z ↦ Q (z.2, z.1)) (fun z ↦ P (z.2, z.1)) c d a b = -rectCirc P Q a b c d := by
  simp only [rectCirc_def]
  ring

/-! ### 2. `C¹` Green's identity on rectangles via 2D box averaging -/

section GreenC1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Green's identity on a rectangle for `⟨u, dv⟩` when `u` is `C¹` and `v` has continuous
partial derivatives `v₁, v₂` whose mixed partials agree and equal a continuous `v₁₂`. -/
private lemma rectCirc_inner_of_symm_mixed {u v₁ v₂ v₁₂ : ℝ × ℝ → F}
    (hu : ContDiff ℝ 1 u)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) (hv₁₂ : Continuous v₁₂)
    (h12 : ∀ x y, HasDerivAt (fun t ↦ v₁ (x, t)) (v₁₂ (x, y)) y)
    (h21 : ∀ x y, HasDerivAt (fun s ↦ v₂ (s, y)) (v₁₂ (x, y)) x)
    (a b c d : ℝ) :
    rectCirc (fun p ↦ inner ℝ (u p) (v₁ p)) (fun p ↦ inner ℝ (u p) (v₂ p)) a b c d =
      ∫ x in a..b, ∫ y in c..d,
        (inner ℝ (fderiv ℝ u (x, y) (1, 0)) (v₂ (x, y)) -
          inner ℝ (fderiv ℝ u (x, y) (0, 1)) (v₁ (x, y))) := by
  have hu_cont : Continuous u := hu.continuous
  have hdu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hu₁_cont : Continuous (fun p ↦ fderiv ℝ u p (1, 0)) :=
    hdu.clm_apply continuous_const
  have hu₂_cont : Continuous (fun p ↦ fderiv ℝ u p (0, 1)) :=
    hdu.clm_apply continuous_const
  have hu₁ (x y : ℝ) : HasDerivAt (fun s ↦ u (s, y)) (fderiv ℝ u (x, y) (1, 0)) x := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) x :=
      HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y)
    have h := (hu.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x hpair
    simpa [Function.comp_def] using h
  have hu₂ (x y : ℝ) : HasDerivAt (fun t ↦ u (x, t)) (fderiv ℝ u (x, y) (0, 1)) y := by
    have hpair : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
      HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y)
    have h := (hu.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y hpair
    simpa [Function.comp_def] using h
  have hQ (y : ℝ) : (∫ x in a..b,
        (inner ℝ (fderiv ℝ u (x, y) (1, 0)) (v₂ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))) =
      inner ℝ (u (b, y)) (v₂ (b, y)) - inner ℝ (u (a, y)) (v₂ (a, y)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      simpa [add_comm] using HasDerivAt.inner ℝ (hu₁ x y) (h21 x y)
    · exact (((hu₁_cont.inner hv₂).add (hu_cont.inner hv₁₂)).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hP (x : ℝ) : (∫ y in c..d,
        (inner ℝ (fderiv ℝ u (x, y) (0, 1)) (v₁ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))) =
      inner ℝ (u (x, d)) (v₁ (x, d)) - inner ℝ (u (x, c)) (v₁ (x, c)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      simpa [add_comm] using HasDerivAt.inner ℝ (hu₂ x y) (h12 x y)
    · exact (((hu₂_cont.inner hv₁).add (hu_cont.inner hv₁₂)).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hF1 : Continuous (fun p : ℝ × ℝ ↦
      inner ℝ (fderiv ℝ u p (1, 0)) (v₂ p) + inner ℝ (u p) (v₁₂ p)) :=
    (hu₁_cont.inner hv₂).add (hu_cont.inner hv₁₂)
  have hF2 : Continuous (fun p : ℝ × ℝ ↦
      inner ℝ (fderiv ℝ u p (0, 1)) (v₁ p) + inner ℝ (u p) (v₁₂ p)) :=
    (hu₂_cont.inner hv₁).add (hu_cont.inner hv₁₂)
  have hswap := intervalIntegral_swap_continuous hF1 a b c d
  have hsub : (∫ x in a..b, ∫ y in c..d,
        (inner ℝ (fderiv ℝ u (x, y) (1, 0)) (v₂ (x, y)) -
          inner ℝ (fderiv ℝ u (x, y) (0, 1)) (v₁ (x, y)))) =
      (∫ x in a..b, ∫ y in c..d,
        (inner ℝ (fderiv ℝ u (x, y) (1, 0)) (v₂ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))) -
      (∫ x in a..b, ∫ y in c..d,
        (inner ℝ (fderiv ℝ u (x, y) (0, 1)) (v₁ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))) := by
    have hinner (x : ℝ) : (∫ y in c..d,
          (inner ℝ (fderiv ℝ u (x, y) (1, 0)) (v₂ (x, y)) -
            inner ℝ (fderiv ℝ u (x, y) (0, 1)) (v₁ (x, y)))) =
        (∫ y in c..d,
          (inner ℝ (fderiv ℝ u (x, y) (1, 0)) (v₂ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))) -
        (∫ y in c..d,
          (inner ℝ (fderiv ℝ u (x, y) (0, 1)) (v₁ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))) := by
      have hi1 : IntervalIntegrable (fun y ↦
          inner ℝ (fderiv ℝ u (x, y) (1, 0)) (v₂ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))
          volume c d :=
        (hF1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y ↦
          inner ℝ (fderiv ℝ u (x, y) (0, 1)) (v₁ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))
          volume c d :=
        (hF2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      congr 1; funext y; ring
    simp_rw [hinner]
    have hcont1 : Continuous (fun x ↦ ∫ y in c..d,
        (inner ℝ (fderiv ℝ u (x, y) (1, 0)) (v₂ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF1 c d
    have hcont2 : Continuous (fun x ↦ ∫ y in c..d,
        (inner ℝ (fderiv ℝ u (x, y) (0, 1)) (v₁ (x, y)) + inner ℝ (u (x, y)) (v₁₂ (x, y)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF2 c d
    exact intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)
  rw [hsub, hswap]
  simp_rw [hQ, hP]
  have hiQb : IntervalIntegrable (fun y ↦ inner ℝ (u (b, y)) (v₂ (b, y))) volume c d :=
    ((hu_cont.inner hv₂).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hiQa : IntervalIntegrable (fun y ↦ inner ℝ (u (a, y)) (v₂ (a, y))) volume c d :=
    ((hu_cont.inner hv₂).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hiPd : IntervalIntegrable (fun x ↦ inner ℝ (u (x, d)) (v₁ (x, d))) volume a b :=
    ((hu_cont.inner hv₁).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hiPc : IntervalIntegrable (fun x ↦ inner ℝ (u (x, c)) (v₁ (x, c))) volume a b :=
    ((hu_cont.inner hv₁).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hiQb hiQa, intervalIntegral.integral_sub hiPd hiPc,
    rectCirc_def]
  ring

/-- 2D box average of a continuous function `g : ℝ × ℝ → F` over `[0, h] × [0, h]`. -/
private def boxAvg (g : ℝ × ℝ → F) (h : ℝ) (p : ℝ × ℝ) : F :=
  (h ^ 2)⁻¹ • ∫ s in (0 : ℝ)..h, ∫ t in (0 : ℝ)..h, g (p.1 + s, p.2 + t)

omit [CompleteSpace F] in
private lemma continuous_boxAvg {g : ℝ × ℝ → F} (hg : Continuous g) (h : ℝ) :
    Continuous (boxAvg g h) := by
  have hg' : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ g (q.1.1.1 + q.1.2, q.1.1.2 + q.2)) := by
    fun_prop
  have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ∫ t in (0 : ℝ)..h, g (q.1.1 + q.2, q.1.2 + t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg' 0 h
  have h2 : Continuous (fun p : ℝ × ℝ ↦
      ∫ s in (0 : ℝ)..h, ∫ t in (0 : ℝ)..h, g (p.1 + s, p.2 + t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 h
  exact h2.const_smul (h ^ 2)⁻¹

private lemma boxAvg_deriv_shift {g : ℝ → F} (hg : Continuous g) (h x : ℝ) :
    HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..h, g (s + r)) (g (x + h) - g x) x := by
  have heq : (fun s ↦ ∫ r in (0 : ℝ)..h, g (s + r)) = fun s ↦ ∫ r in s..(s + h), g r := by
    funext s
    rw [intervalIntegral.integral_comp_add_left g s, add_zero]
  rw [heq]
  have h_eq2 : (fun s ↦ ∫ r in s..(s + h), g r) =
      fun s ↦ (∫ r in (0 : ℝ)..(s + h), g r) - (∫ r in (0 : ℝ)..s, g r) := by
    funext s
    exact (intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable 0 (s + h)) (hg.intervalIntegrable 0 s)).symm
  rw [h_eq2]
  have hA : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..(s + h), g r) (g (x + h)) x := by
    have h0 := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (x + h))
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    simpa [Function.comp_def, one_smul] using h0.scomp x ((hasDerivAt_id x).add_const h)
  have hB : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  exact hA.sub hB

private lemma boxAvg_partial_eq {v : ℝ × ℝ → F} (hv : ContDiff ℝ 1 v) {h : ℝ} :
    let v₁ := fun p : ℝ × ℝ ↦ fderiv ℝ v p (1, 0)
    let v₂ := fun p : ℝ × ℝ ↦ fderiv ℝ v p (0, 1)
    let v₁₂ := fun p : ℝ × ℝ ↦
      (h ^ 2)⁻¹ • (v (p.1 + h, p.2 + h) - v (p.1, p.2 + h) - v (p.1 + h, p.2) + v p)
    (∀ x y, HasDerivAt (fun t ↦ boxAvg v₁ h (x, t)) (v₁₂ (x, y)) y) ∧
    (∀ x y, HasDerivAt (fun s ↦ boxAvg v₂ h (s, y)) (v₁₂ (x, y)) x) := by
  intro v₁ v₂ v₁₂
  have hv_cont : Continuous v := hv.continuous
  have hv₁_cont : Continuous v₁ := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv₂_cont : Continuous v₂ := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  constructor
  · intro x y
    have hfun : (fun t ↦ boxAvg v₁ h (x, t)) =
        fun t ↦ (h ^ 2)⁻¹ • ∫ r in (0 : ℝ)..h, (v (x + h, t + r) - v (x, t + r)) := by
      funext t
      unfold boxAvg
      dsimp only
      congr 1
      have hc : Continuous (fun q : ℝ × ℝ ↦ v₁ (x + q.1, t + q.2)) := by fun_prop
      rw [intervalIntegral_swap_continuous hc 0 h 0 h]
      congr 1; funext r
      simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ v (x + s, t + r)) (f' := fun s ↦ v₁ (x + s, t + r)) (a := 0) (b := h)
        (fun s _ ↦ by
          have hpair : HasDerivAt (fun u : ℝ ↦ (x + u, t + r)) (1, 0) s :=
            HasDerivAt.prodMk ((hasDerivAt_id s).const_add x) (hasDerivAt_const s (t + r))
          have hd := (hv.differentiable one_ne_zero (x + s, t + r)).hasFDerivAt.comp_hasDerivAt
            s hpair
          simpa [Function.comp_def, v₁] using hd)
        (Continuous.intervalIntegrable (by fun_prop) 0 h)
    rw [hfun]
    have hg : Continuous (fun r : ℝ ↦ v (x + h, r) - v (x, r)) :=
      (hv_cont.comp (continuous_const.prodMk continuous_id)).sub
        (hv_cont.comp (continuous_const.prodMk continuous_id))
    have hd := (boxAvg_deriv_shift hg h y).const_smul (h ^ 2)⁻¹
    convert hd using 1
    simp only [v₁₂]
    congr 1
    abel
  · intro x y
    have hfun : (fun s ↦ boxAvg v₂ h (s, y)) =
        fun s ↦ (h ^ 2)⁻¹ • ∫ r in (0 : ℝ)..h, (v (s + r, y + h) - v (s + r, y)) := by
      funext s
      unfold boxAvg
      dsimp only
      congr 1; congr 1; funext r
      simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ v (s + r, y + t)) (f' := fun t ↦ v₂ (s + r, y + t)) (a := 0) (b := h)
        (fun t _ ↦ by
          have hpair : HasDerivAt (fun u : ℝ ↦ (s + r, y + u)) (0, 1) t :=
            HasDerivAt.prodMk (hasDerivAt_const t (s + r)) ((hasDerivAt_id t).const_add y)
          have hd := (hv.differentiable one_ne_zero (s + r, y + t)).hasFDerivAt.comp_hasDerivAt
            t hpair
          simpa [Function.comp_def, v₂] using hd)
        (Continuous.intervalIntegrable (by fun_prop) 0 h)
    rw [hfun]
    have hg : Continuous (fun r : ℝ ↦ v (r, y + h) - v (r, y)) :=
      (hv_cont.comp (continuous_id.prodMk continuous_const)).sub
        (hv_cont.comp (continuous_id.prodMk continuous_const))
    have hd := (boxAvg_deriv_shift hg h x).const_smul (h ^ 2)⁻¹
    convert hd using 1
    simp only [v₁₂]
    congr 1
    abel

private lemma norm_boxAvg_sub_le {g : ℝ × ℝ → F} (hg : Continuous g) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ p ∈ K, ‖boxAvg g h p - g p‖ ≤ ε := by
  have hK' : IsCompact (K + (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    hK.add (isCompact_Icc.prod isCompact_Icc)
  have huc := hK'.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hdist⟩ := huc ε hε
  refine ⟨min (min δ₀ 1) 1, lt_min (lt_min hδ₀ one_pos) one_pos, fun h ⟨hh0, hhδ⟩ p hp ↦ ?_⟩
  have hh1 : h ≤ 1 := (hhδ.trans_le (min_le_right _ _)).le
  have hhδ₀ : h < δ₀ := hhδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hconst : g p = (h ^ 2)⁻¹ • ∫ _s in (0 : ℝ)..h, ∫ _t in (0 : ℝ)..h, g p := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_smul]
    rw [show (h ^ 2)⁻¹ * (h * h) = 1 by field_simp [hh0.ne'], one_smul]
  have hsub : boxAvg g h p - g p =
      (h ^ 2)⁻¹ • ∫ s in (0 : ℝ)..h, ∫ t in (0 : ℝ)..h, (g (p.1 + s, p.2 + t) - g p) := by
    unfold boxAvg
    conv_lhs => rhs; rw [hconst]
    rw [← smul_sub]
    congr 1
    have hinner (s : ℝ) :
        (∫ t in (0 : ℝ)..h, g (p.1 + s, p.2 + t)) - (∫ _t in (0 : ℝ)..h, g p) =
          ∫ t in (0 : ℝ)..h, (g (p.1 + s, p.2 + t) - g p) :=
      (intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 h) intervalIntegrable_const).symm
    have hcont1 : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..h, g (p.1 + s, p.2 + t)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t ↦ g (p.1 + s, p.2 + t)) (by fun_prop) 0 h
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 h) intervalIntegrable_const]
    congr 1; funext s; exact hinner s
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hh0))]
  have hinner_bd : ∀ s ∈ uIoc (0 : ℝ) h,
      ‖∫ t in (0 : ℝ)..h, (g (p.1 + s, p.2 + t) - g p)‖ ≤ ε * h := fun s hs ↦ by
    rw [Set.uIoc_of_le hh0.le] at hs
    have hbd : ∀ t ∈ uIoc (0 : ℝ) h, ‖g (p.1 + s, p.2 + t) - g p‖ ≤ ε := fun t ht ↦ by
      rw [Set.uIoc_of_le hh0.le] at ht
      have hmem1 : (p.1 + s, p.2 + t) ∈ K + (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        ⟨p, hp, (s, t), ⟨⟨hs.1.le, hs.2.trans hh1⟩, ⟨ht.1.le, ht.2.trans hh1⟩⟩, rfl⟩
      have hmem2 : p ∈ K + (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        ⟨p, hp, (0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by simp⟩
      have hdst : dist (p.1 + s, p.2 + t) p < δ₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [add_sub_cancel_left, abs_of_pos hs.1, abs_of_pos ht.1]
        exact max_lt (hs.2.trans_lt hhδ₀) (ht.2.trans_lt hhδ₀)
      have h1 := hdist _ hmem1 _ hmem2 hdst
      rw [dist_eq_norm] at h1
      exact h1.le
    simpa [abs_of_pos hh0] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const hinner_bd
  simp only [sub_zero, abs_of_pos hh0] at houter
  calc (h ^ 2)⁻¹ * ‖∫ s in (0 : ℝ)..h, ∫ t in (0 : ℝ)..h, (g (p.1 + s, p.2 + t) - g p)‖
      ≤ (h ^ 2)⁻¹ * (ε * h * h) := by gcongr
    _ = ε := by field_simp [hh0.ne']

/-- **`C¹` Green's Identity on Rectangles**: for any `C¹` vector-valued maps `u, v : ℝ × ℝ → F`,
`∮_{∂R} ⟨u, dv⟩ = ∬_R (⟨∂₁u, ∂₂v⟩ - ⟨∂₂u, ∂₁v⟩)`. -/
theorem rectCirc_inner_fderiv {u v : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (a b c d : ℝ) :
    rectCirc (fun p ↦ inner ℝ (u p) (fderiv ℝ v p (1, 0)))
      (fun p ↦ inner ℝ (u p) (fderiv ℝ v p (0, 1))) a b c d =
      ∫ x in a..b, ∫ y in c..d,
        (inner ℝ (fderiv ℝ u (x, y) (1, 0)) (fderiv ℝ v (x, y) (0, 1)) -
          inner ℝ (fderiv ℝ u (x, y) (0, 1)) (fderiv ℝ v (x, y) (1, 0))) := by
  let v₁ : ℝ × ℝ → F := fun p ↦ fderiv ℝ v p (1, 0)
  let v₂ : ℝ × ℝ → F := fun p ↦ fderiv ℝ v p (0, 1)
  let u₁ : ℝ × ℝ → F := fun p ↦ fderiv ℝ u p (1, 0)
  let u₂ : ℝ × ℝ → F := fun p ↦ fderiv ℝ u p (0, 1)
  have hu_cont : Continuous u := hu.continuous
  have hv_cont : Continuous v := hv.continuous
  have hu₁_cont : Continuous u₁ := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hu₂_cont : Continuous u₂ := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv₁_cont : Continuous v₁ := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv₂_cont : Continuous v₂ := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  suffices hdiff : ∀ ε > 0,
      |rectCirc (fun p ↦ inner ℝ (u p) (v₁ p)) (fun p ↦ inner ℝ (u p) (v₂ p)) a b c d -
        ∫ x in a..b, ∫ y in c..d,
          (inner ℝ (u₁ (x, y)) (v₂ (x, y)) - inner ℝ (u₂ (x, y)) (v₁ (x, y)))| ≤ ε by
    by_contra hne
    let D : ℝ := rectCirc (fun p ↦ inner ℝ (u p) (v₁ p)) (fun p ↦ inner ℝ (u p) (v₂ p)) a b c d -
      ∫ x in a..b, ∫ y in c..d,
        (inner ℝ (u₁ (x, y)) (v₂ (x, y)) - inner ℝ (u₂ (x, y)) (v₁ (x, y)))
    have hpos : 0 < |D| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hdiff (|D| / 2) (half_pos hpos)]
  intro ε hε
  let K : Set (ℝ × ℝ) := uIcc a b ×ˢ uIcc c d
  have hK : IsCompact K := isCompact_uIcc.prod isCompact_uIcc
  have hK_ne : K.Nonempty := ⟨(a, c), left_mem_uIcc, left_mem_uIcc⟩
  obtain ⟨p₀, -, hp₀⟩ := hK.exists_isMaxOn hK_ne hu_cont.norm.continuousOn
  obtain ⟨p₁, -, hp₁⟩ := hK.exists_isMaxOn hK_ne hu₁_cont.norm.continuousOn
  obtain ⟨p₂, -, hp₂⟩ := hK.exists_isMaxOn hK_ne hu₂_cont.norm.continuousOn
  let M : ℝ := max (‖u p₀‖) (max ‖u₁ p₁‖ ‖u₂ p₂‖) + 1
  have hM_pos : 0 < M := by positivity
  have hM_u : ∀ p ∈ K, ‖u p‖ ≤ M := fun p hp ↦
    (hp₀ hp).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hM_u₁ : ∀ p ∈ K, ‖u₁ p‖ ≤ M := fun p hp ↦
    (hp₁ hp).trans (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hM_u₂ : ∀ p ∈ K, ‖u₂ p‖ ≤ M := fun p hp ↦
    (hp₂ hp).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_right zero_le_one))
  let L : ℝ := 2 * |b - a| + 2 * |d - c| + 2 * |b - a| * |d - c| + 1
  have hL_pos : 0 < L := by positivity
  let η : ℝ := ε / (M * L)
  have hη_pos : 0 < η := div_pos hε (mul_pos hM_pos hL_pos)
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := norm_boxAvg_sub_le hv₁_cont hK hη_pos
  obtain ⟨δ₂, hδ₂, hbd₂⟩ := norm_boxAvg_sub_le hv₂_cont hK hη_pos
  let h : ℝ := min δ₁ δ₂ / 2
  have hh_pos : 0 < h := half_pos (lt_min hδ₁ hδ₂)
  have hh₁ : h ∈ Ioo 0 δ₁ :=
    ⟨hh_pos, (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)⟩
  have hh₂ : h ∈ Ioo 0 δ₂ :=
    ⟨hh_pos, (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)⟩
  have hgreen :
      rectCirc (fun p ↦ inner ℝ (u p) (boxAvg v₁ h p))
        (fun p ↦ inner ℝ (u p) (boxAvg v₂ h p)) a b c d =
        ∫ x in a..b, ∫ y in c..d,
          (inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y)) -
            inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y))) :=
    rectCirc_inner_of_symm_mixed hu (continuous_boxAvg hv₁_cont h)
      (continuous_boxAvg hv₂_cont h)
      ((((hv_cont.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.add continuous_const))).sub
        (hv_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))).sub
        (hv_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))).add
        hv_cont |>.const_smul (h ^ 2)⁻¹)
      (boxAvg_partial_eq hv (h := h)).1 (boxAvg_partial_eq hv (h := h)).2 a b c d
  have hcirc_diff :
      |rectCirc (fun p ↦ inner ℝ (u p) (v₁ p)) (fun p ↦ inner ℝ (u p) (v₂ p)) a b c d -
        rectCirc (fun p ↦ inner ℝ (u p) (boxAvg v₁ h p))
          (fun p ↦ inner ℝ (u p) (boxAvg v₂ h p)) a b c d| ≤
        M * η * (2 * |b - a| + 2 * |d - c|) := by
    have hsideP (y : ℝ) (hy : y ∈ uIcc c d) :
        |(∫ x in a..b, inner ℝ (u (x, y)) (v₁ (x, y))) -
          (∫ x in a..b, inner ℝ (u (x, y)) (boxAvg v₁ h (x, y)))| ≤ M * η * |b - a| := by
      have hi1 : IntervalIntegrable (fun x ↦ inner ℝ (u (x, y)) (v₁ (x, y))) volume a b :=
        ((hu_cont.inner hv₁_cont).comp (continuous_id.prodMk continuous_const)).intervalIntegrable
          a b
      have hi2 : IntervalIntegrable (fun x ↦ inner ℝ (u (x, y)) (boxAvg v₁ h (x, y)))
          volume a b :=
        ((hu_cont.inner (continuous_boxAvg hv₁_cont h)).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable a b
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * η)
        (f := fun x ↦ inner ℝ (u (x, y)) (v₁ (x, y)) - inner ℝ (u (x, y)) (boxAvg v₁ h (x, y)))
        (a := a) (b := b) fun x hx ↦ by
          have hmem : (x, y) ∈ K := ⟨uIoc_subset_uIcc hx, hy⟩
          rw [← inner_sub_right, Real.norm_eq_abs]
          calc |inner ℝ (u (x, y)) (v₁ (x, y) - boxAvg v₁ h (x, y))|
              ≤ ‖u (x, y)‖ * ‖v₁ (x, y) - boxAvg v₁ h (x, y)‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖u (x, y)‖ * ‖boxAvg v₁ h (x, y) - v₁ (x, y)‖ := by rw [norm_sub_rev]
            _ ≤ M * η :=
                mul_le_mul (hM_u _ hmem) (hbd₁ h hh₁ _ hmem) (norm_nonneg _) hM_pos.le
      simpa only [Real.norm_eq_abs] using hbd
    have hsideQ (x : ℝ) (hx : x ∈ uIcc a b) :
        |(∫ y in c..d, inner ℝ (u (x, y)) (v₂ (x, y))) -
          (∫ y in c..d, inner ℝ (u (x, y)) (boxAvg v₂ h (x, y)))| ≤ M * η * |d - c| := by
      have hi1 : IntervalIntegrable (fun y ↦ inner ℝ (u (x, y)) (v₂ (x, y))) volume c d :=
        ((hu_cont.inner hv₂_cont).comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          c d
      have hi2 : IntervalIntegrable (fun y ↦ inner ℝ (u (x, y)) (boxAvg v₂ h (x, y)))
          volume c d :=
        ((hu_cont.inner (continuous_boxAvg hv₂_cont h)).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable c d
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * η)
        (f := fun y ↦ inner ℝ (u (x, y)) (v₂ (x, y)) - inner ℝ (u (x, y)) (boxAvg v₂ h (x, y)))
        (a := c) (b := d) fun y hy ↦ by
          have hmem : (x, y) ∈ K := ⟨hx, uIoc_subset_uIcc hy⟩
          rw [← inner_sub_right, Real.norm_eq_abs]
          calc |inner ℝ (u (x, y)) (v₂ (x, y) - boxAvg v₂ h (x, y))|
              ≤ ‖u (x, y)‖ * ‖v₂ (x, y) - boxAvg v₂ h (x, y)‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖u (x, y)‖ * ‖boxAvg v₂ h (x, y) - v₂ (x, y)‖ := by rw [norm_sub_rev]
            _ ≤ M * η :=
                mul_le_mul (hM_u _ hmem) (hbd₂ h hh₂ _ hmem) (norm_nonneg _) hM_pos.le
      simpa only [Real.norm_eq_abs] using hbd
    have h1 := hsideP c left_mem_uIcc
    have h2 := hsideP d right_mem_uIcc
    have h3 := hsideQ b right_mem_uIcc
    have h4 := hsideQ a left_mem_uIcc
    simp only [rectCirc_def]
    have htri := abs_add_le
      (((∫ x in a..b, inner ℝ (u (x, c)) (v₁ (x, c))) -
        ∫ x in a..b, inner ℝ (u (x, c)) (boxAvg v₁ h (x, c))) +
      ((∫ y in c..d, inner ℝ (u (b, y)) (v₂ (b, y))) -
        ∫ y in c..d, inner ℝ (u (b, y)) (boxAvg v₂ h (b, y))))
      (-((∫ x in a..b, inner ℝ (u (x, d)) (v₁ (x, d))) -
        ∫ x in a..b, inner ℝ (u (x, d)) (boxAvg v₁ h (x, d))) -
      ((∫ y in c..d, inner ℝ (u (a, y)) (v₂ (a, y))) -
        ∫ y in c..d, inner ℝ (u (a, y)) (boxAvg v₂ h (a, y))))
    have htri1 := abs_add_le
      ((∫ x in a..b, inner ℝ (u (x, c)) (v₁ (x, c))) -
        ∫ x in a..b, inner ℝ (u (x, c)) (boxAvg v₁ h (x, c)))
      ((∫ y in c..d, inner ℝ (u (b, y)) (v₂ (b, y))) -
        ∫ y in c..d, inner ℝ (u (b, y)) (boxAvg v₂ h (b, y)))
    have htri2 := abs_sub
      (-((∫ x in a..b, inner ℝ (u (x, d)) (v₁ (x, d))) -
        ∫ x in a..b, inner ℝ (u (x, d)) (boxAvg v₁ h (x, d))))
      ((∫ y in c..d, inner ℝ (u (a, y)) (v₂ (a, y))) -
        ∫ y in c..d, inner ℝ (u (a, y)) (boxAvg v₂ h (a, y)))
    rw [abs_neg] at htri2
    have hrearr :
        ((∫ x in a..b, inner ℝ (u (x, c)) (v₁ (x, c))) +
          (∫ y in c..d, inner ℝ (u (b, y)) (v₂ (b, y))) -
          (∫ x in a..b, inner ℝ (u (x, d)) (v₁ (x, d))) -
          (∫ y in c..d, inner ℝ (u (a, y)) (v₂ (a, y)))) -
        ((∫ x in a..b, inner ℝ (u (x, c)) (boxAvg v₁ h (x, c))) +
          (∫ y in c..d, inner ℝ (u (b, y)) (boxAvg v₂ h (b, y))) -
          (∫ x in a..b, inner ℝ (u (x, d)) (boxAvg v₁ h (x, d))) -
          (∫ y in c..d, inner ℝ (u (a, y)) (boxAvg v₂ h (a, y)))) =
        (((∫ x in a..b, inner ℝ (u (x, c)) (v₁ (x, c))) -
          ∫ x in a..b, inner ℝ (u (x, c)) (boxAvg v₁ h (x, c))) +
        ((∫ y in c..d, inner ℝ (u (b, y)) (v₂ (b, y))) -
          ∫ y in c..d, inner ℝ (u (b, y)) (boxAvg v₂ h (b, y)))) +
        (-((∫ x in a..b, inner ℝ (u (x, d)) (v₁ (x, d))) -
          ∫ x in a..b, inner ℝ (u (x, d)) (boxAvg v₁ h (x, d))) -
        ((∫ y in c..d, inner ℝ (u (a, y)) (v₂ (a, y))) -
          ∫ y in c..d, inner ℝ (u (a, y)) (boxAvg v₂ h (a, y)))) := by ring
    rw [hrearr]
    linarith
  have harea_diff :
      |(∫ x in a..b, ∫ y in c..d,
          (inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y)) -
            inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y)))) -
        (∫ x in a..b, ∫ y in c..d,
          (inner ℝ (u₁ (x, y)) (v₂ (x, y)) - inner ℝ (u₂ (x, y)) (v₁ (x, y))))| ≤
        2 * M * η * |b - a| * |d - c| := by
    have hF1 : Continuous (fun p : ℝ × ℝ ↦
        inner ℝ (u₁ p) (boxAvg v₂ h p) - inner ℝ (u₂ p) (boxAvg v₁ h p)) :=
      (hu₁_cont.inner (continuous_boxAvg hv₂_cont h)).sub
        (hu₂_cont.inner (continuous_boxAvg hv₁_cont h))
    have hF2 : Continuous (fun p : ℝ × ℝ ↦
        inner ℝ (u₁ p) (v₂ p) - inner ℝ (u₂ p) (v₁ p)) :=
      (hu₁_cont.inner hv₂_cont).sub (hu₂_cont.inner hv₁_cont)
    rw [← intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hF1 c d).intervalIntegrable a b)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hF2 c d).intervalIntegrable a b)]
    have houter : ∀ x ∈ uIoc a b,
        ‖(∫ y in c..d, (inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y)) -
            inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y)))) -
          (∫ y in c..d, (inner ℝ (u₁ (x, y)) (v₂ (x, y)) -
            inner ℝ (u₂ (x, y)) (v₁ (x, y))))‖ ≤ 2 * M * η * |d - c| := fun x hx ↦ by
      have hi1 : IntervalIntegrable (fun y ↦
          inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y)) - inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y)))
          volume c d :=
        (hF1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
      have hi2 : IntervalIntegrable (fun y ↦
          inner ℝ (u₁ (x, y)) (v₂ (x, y)) - inner ℝ (u₂ (x, y)) (v₁ (x, y)))
          volume c d :=
        (hF2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * η) fun y hy ↦ by
        have hmem : (x, y) ∈ K := ⟨uIoc_subset_uIcc hx, uIoc_subset_uIcc hy⟩
        rw [show (inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y)) -
              inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y))) -
            (inner ℝ (u₁ (x, y)) (v₂ (x, y)) - inner ℝ (u₂ (x, y)) (v₁ (x, y))) =
            inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y) - v₂ (x, y)) -
              inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y) - v₁ (x, y)) by
          rw [inner_sub_right, inner_sub_right]; ring]
        rw [Real.norm_eq_abs]
        have h1 : |inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y) - v₂ (x, y))| ≤ M * η :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hM_u₁ _ hmem) (hbd₂ h hh₂ _ hmem) (norm_nonneg _) hM_pos.le)
        have h2 : |inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y) - v₁ (x, y))| ≤ M * η :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hM_u₂ _ hmem) (hbd₁ h hh₁ _ hmem) (norm_nonneg _) hM_pos.le)
        linarith [abs_sub (inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y) - v₂ (x, y)))
          (inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y) - v₁ (x, y)))]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const houter
    rw [Real.norm_eq_abs] at hbd
    linarith [hbd,
      show 2 * M * η * |d - c| * |b - a| = 2 * M * η * |b - a| * |d - c| by ring]
  have hsplit := abs_add_le
    (rectCirc (fun p ↦ inner ℝ (u p) (v₁ p)) (fun p ↦ inner ℝ (u p) (v₂ p)) a b c d -
      rectCirc (fun p ↦ inner ℝ (u p) (boxAvg v₁ h p))
        (fun p ↦ inner ℝ (u p) (boxAvg v₂ h p)) a b c d)
    ((∫ x in a..b, ∫ y in c..d,
        (inner ℝ (u₁ (x, y)) (boxAvg v₂ h (x, y)) -
          inner ℝ (u₂ (x, y)) (boxAvg v₁ h (x, y)))) -
      (∫ x in a..b, ∫ y in c..d,
        (inner ℝ (u₁ (x, y)) (v₂ (x, y)) - inner ℝ (u₂ (x, y)) (v₁ (x, y)))))
  rw [hgreen, sub_add_sub_cancel] at hsplit
  rw [hgreen] at hcirc_diff
  have hfinal : M * η * (2 * |b - a| + 2 * |d - c|) + 2 * M * η * |b - a| * |d - c| ≤ ε := by
    have h1 : M * η * (2 * |b - a| + 2 * |d - c|) + 2 * M * η * |b - a| * |d - c| =
        M * η * (2 * |b - a| + 2 * |d - c| + 2 * |b - a| * |d - c|) := by ring
    rw [h1]
    have hle : 2 * |b - a| + 2 * |d - c| + 2 * |b - a| * |d - c| ≤ L := by
      dsimp only [L]; linarith
    calc M * η * (2 * |b - a| + 2 * |d - c| + 2 * |b - a| * |d - c|)
        ≤ M * η * L := mul_le_mul_of_nonneg_left hle (mul_nonneg hM_pos.le hη_pos.le)
      _ = ε := by dsimp only [η]; field_simp [hM_pos.ne', hL_pos.ne']
  exact hsplit.trans (by linarith)

end GreenC1

end TauCeti

end
