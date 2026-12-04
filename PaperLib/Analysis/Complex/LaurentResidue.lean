module

public import TauCeti.Analysis.Complex.Laurent.Expansion
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Order.WithBot
import TauCeti.Topology.MetricSpace.EBall

/-!
# Strictly Positive Laurent Parts, Annular Residues, and Cauchy Residue Pairing

Develops three general components of Laurent-series analysis on concentric annuli in `ℂ`:

1. **Strictly positive Laurent parts (`Complex.laurentStrictPosPart`)**: splitting the nonnegative
   Laurent part `TauCeti.laurentPosPart` into its constant term `a 0` and strictly positive series,
   establishing the three-way Laurent decomposition `f w = m_+ + a 0 + m_-` on open concentric
   annuli, complex analyticity, and term-by-term differentiation on `Metric.eball c R`.
2. **Annular Cauchy residues (`Complex.annularResidue`)**: the `(-1)`-st circle Laurent coefficient
   around `C(c, ρ)`, its agreement with `TauCeti.Contour.residue` on punctured neighborhoods of
   meromorphic points, and its nontriviality at isolated essential singularities witnessed by
   `z ↦ Complex.exp z⁻¹`.
3. **Cauchy residue pairing (`TauCeti.HasLaurentSeriesOnAnnulus`)**: unconditional convergence of
   paired Laurent coefficients `∑' n : ℕ, (n + 1) * a (-(n + 1)) * b (n + 1)` and identification
   with the annular Cauchy residue of
   `w ↦ laurentNegPart a c w * deriv (laurentStrictPosPart b c) w` on concentric annuli.

All results hold under standard Lean axioms.

## Main declarations

* `Complex.laurentStrictPosPart`, `Complex.laurentStrictPosPart_def`,
  `Complex.laurentStrictPosPart_at_center`,
  `Complex.laurentStrictPosPart_eq_zero_of_pos_eq_zero`,
  `Complex.laurentPosPart_eq_add_laurentStrictPosPart`:
  strictly positive Laurent series part and splitting of `TauCeti.laurentPosPart`.
* `TauCeti.HasLaurentSeriesOnAnnulus.hasSum_laurentStrictPosPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.laurentPosPart_eq_add_laurentStrictPosPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.laurentStrictPosPart_eq_laurentPosPart_sub`,
  `TauCeti.HasLaurentSeriesOnAnnulus.eq_laurentStrictPosPart_add_const_add_laurentNegPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.analyticOnNhd_laurentStrictPosPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.hasDerivAt_laurentStrictPosPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.hasSum_deriv_laurentStrictPosPart`:
  convergence, three-way splitting, analyticity, and termwise differentiation on `Metric.eball c R`.
* `Complex.annularResidue`, `Complex.annularResidue_def`,
  `Complex.annularResidue_eq_circleIntegral`, `Complex.annularResidue_congr`,
  `Complex.annularResidue_zero`, `Complex.annularResidue_const_smul`, `Complex.annularResidue_add`,
  `Complex.annularResidue_eq_of_differentiableOn`,
  `Complex.annularResidue_eq_zero_of_differentiableOn_closedBall`,
  `Complex.annularResidue_sub_zpow_smul`,
  `TauCeti.HasLaurentSeriesOnAnnulus.annularResidue_eq`:
  annular Cauchy residue, linearity, radius invariance, and Laurent coefficient extraction.
* `Complex.annularResidue_eq_contourResidue_of_differentiableOn_punctured_eball`,
  `Complex.annularResidue_eq_contourResidue_of_meromorphicAt`,
  `Complex.hasLaurentSeriesOnAnnulus_exp_inv`, `Complex.annularResidue_exp_inv`,
  `Complex.not_meromorphicAt_exp_inv`,
  `Complex.annularResidue_exp_inv_ne_contourResidue`:
  meromorphic residue comparison and essential-singularity separation at `z ↦ Complex.exp z⁻¹`.
* In `TauCeti.HasLaurentSeriesOnAnnulus`: `summable_nat_mul_laurentCoeff`,
  `hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart`,
  `annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_eq_tsum`,
  `hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self`,
  `annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self_eq_tsum`:
  Cauchy residue pairing (loop-cocycle) theorem and self-pairing specializations.
-/

public section

open Complex Set Metric Filter TauCeti
open scoped Real NNReal ENNReal Topology

/-! ### Strictly positive Laurent parts -/

namespace Complex

section StrictPosPart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Strictly positive-degree part `∑' n : ℕ, (w - c) ^ (n + 1) • a (n + 1)` of a Laurent series.
-/
noncomputable def laurentStrictPosPart (a : ℤ → E) (c w : ℂ) : E :=
  ∑' n : ℕ, (w - c) ^ (n + 1) • a (n + 1)

/-- Defining series formula for `laurentStrictPosPart`. -/
theorem laurentStrictPosPart_def (a : ℤ → E) (c w : ℂ) :
    laurentStrictPosPart a c w = ∑' n : ℕ, (w - c) ^ (n + 1) • a (n + 1) := by rfl

/-- At the center `c`, `laurentStrictPosPart a c c` vanishes. -/
@[simp] theorem laurentStrictPosPart_at_center (a : ℤ → E) (c : ℂ) :
    laurentStrictPosPart a c c = 0 := by
  rw [laurentStrictPosPart_def, sub_self]
  simp_rw [zero_pow (Nat.succ_ne_zero _), zero_smul, tsum_zero]

/-- If all positive-degree coefficients vanish, `laurentStrictPosPart` vanishes identically. -/
theorem laurentStrictPosPart_eq_zero_of_pos_eq_zero {a : ℤ → E} (ha : ∀ k : ℕ, a (k + 1) = 0)
    (c w : ℂ) : laurentStrictPosPart a c w = 0 := by
  rw [laurentStrictPosPart_def]; simp [ha]

/-- Splitting `laurentPosPart` into `a 0 + laurentStrictPosPart a c w` under summability. -/
theorem laurentPosPart_eq_add_laurentStrictPosPart {a : ℤ → E} {c w : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (w - c) ^ n • a n)) :
    laurentPosPart a c w = a 0 + laurentStrictPosPart a c w := by
  rw [laurentPosPart_def, laurentStrictPosPart_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, Nat.cast_zero]
  exact congrArg (a 0 + ·) (tsum_congr fun n ↦ by simp [Nat.cast_add])

end StrictPosPart

end Complex

namespace TauCeti.HasLaurentSeriesOnAnnulus

private lemma summable_coe_add_one_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q ^ n) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) :=
    (summable_norm_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hq0])).congr fun n ↦ by simp [Real.norm_of_nonneg hq0]
  exact (h1.add (summable_geometric_of_lt_one hq0 hq1)).congr fun n ↦ by
    simp only [Nat.cast_add, Nat.cast_one]; ring

section StrictPosPart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma summable_deriv_strictPosPart_bound {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    {r r₁ r₂ : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R)
    (hr₁_pos : 0 < r₁) (hr₁₂ : r₁ < r₂) (hrr₂ : r < r₂) (hr₂R : ENNReal.ofReal r₂ < R) :
    ∃ C : ℝ, 0 ≤ C ∧ (Summable fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n)) ∧
      ∀ n : ℕ, ∀ z ∈ closedBall c r₁, ‖(((n + 1 : ℕ) : ℂ) * (z - c) ^ n) • a (n + 1)‖ ≤
        C * (((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n) := by
  have hr₂_pos := hr₁_pos.trans hr₁₂
  obtain ⟨M, hM⟩ := ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ ‖a n‖ * r₂ ^ n)).2
    (h.summable_norm_mul_pow hrr₂ hr₂R)).tendsto_atTop_zero.bddAbove_range
  refine ⟨max M 0 / r₂, div_nonneg (le_max_right _ _) hr₂_pos.le,
    (summable_coe_add_one_mul_geom (div_nonneg hr₁_pos.le hr₂_pos.le)
      ((div_lt_one hr₂_pos).2 hr₁₂)).mul_left _, fun n z hz ↦ ?_⟩
  have hz_le : ‖z - c‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hz
  rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n := by positivity
  calc ((n + 1 : ℕ) : ℝ) * ‖z - c‖ ^ n * ‖a (n + 1)‖
      ≤ ((n + 1 : ℕ) : ℝ) * r₁ ^ n * ‖a (n + 1)‖ := by gcongr
    _ = ((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n * (‖a (n + 1)‖ * r₂ ^ (n + 1)) / r₂ := by
      rw [div_pow, pow_succ]; field_simp [hr₂_pos.ne']
    _ ≤ ((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n * max M 0 / r₂ := by
      gcongr; exact (hM ⟨n, rfl⟩).trans (le_max_left _ _)
    _ = (max M 0 / r₂) * (((n + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ n) := by ring

private lemma exists_radii_strictPosPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ dist w c < r₁ ∧ r₁ < r₂ ∧ r < r₂ ∧ ENNReal.ofReal r₂ < R := by
  obtain ⟨r₁, -, hwr₁, hr₁R⟩ := ENNReal.lt_iff_exists_real_btwn.1
    (max_lt (by simpa [mem_eball, edist_dist] using hw) h.r_lt)
  obtain ⟨r₂, -, hr₁r₂, hr₂R⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr₁R
  exact ⟨r₁, r₂, h.r_nonneg.trans_lt
    (ENNReal.ofReal_lt_ofReal_iff'.1 ((le_max_right _ _).trans_lt hwr₁)).1,
    (ENNReal.ofReal_lt_ofReal_iff'.1 ((le_max_left _ _).trans_lt hwr₁)).1,
    (ENNReal.ofReal_lt_ofReal_iff'.1 hr₁r₂).1,
    (ENNReal.ofReal_lt_ofReal_iff'.1 ((le_max_right _ _).trans_lt hwr₁)).1.trans
      (ENNReal.ofReal_lt_ofReal_iff'.1 hr₁r₂).1, hr₂R⟩

section CompleteSpace
variable [CompleteSpace E]

/-- On `Metric.eball c R`, the strictly positive series converges to `laurentStrictPosPart`. -/
theorem hasSum_laurentStrictPosPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R) :
    HasSum (fun n : ℕ ↦ (w - c) ^ (n + 1) • a (n + 1)) (laurentStrictPosPart a c w) := by
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (w - c) ^ n • a n)).2
    (h.hasSum_laurentPosPart hw)
  simp only [Finset.sum_range_one, pow_zero, one_smul, Nat.cast_zero] at hshift
  have hsum : HasSum (fun n : ℕ ↦ (w - c) ^ (n + 1) • a (n + 1)) (laurentPosPart a c w - a 0) :=
    hshift.congr_fun fun n ↦ by simp [Nat.cast_add]
  rwa [laurentStrictPosPart_def, hsum.tsum_eq]

/-- On `Metric.eball c R`, `laurentPosPart a c w = a 0 + laurentStrictPosPart a c w`. -/
theorem laurentPosPart_eq_add_laurentStrictPosPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ}
    {r : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R) :
    laurentPosPart a c w = a 0 + laurentStrictPosPart a c w :=
  Complex.laurentPosPart_eq_add_laurentStrictPosPart (h.hasSum_laurentPosPart hw).summable

/-- On `Metric.eball c R`, `laurentStrictPosPart a c w = laurentPosPart a c w - a 0`. -/
theorem laurentStrictPosPart_eq_laurentPosPart_sub {f : ℂ → E} {a : ℤ → E} {c w : ℂ}
    {r : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R) :
    laurentStrictPosPart a c w = laurentPosPart a c w - a 0 :=
  eq_sub_of_add_eq' (h.laurentPosPart_eq_add_laurentStrictPosPart hw).symm

/-- Three-way Laurent splitting `f w = m_+ + a₀ + m_-` on `eball c R \ closedBall c r`. -/
theorem eq_laurentStrictPosPart_add_const_add_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ}
    {r : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R)
    (hw : w ∈ eball c R \ closedBall c r) :
    f w = laurentStrictPosPart a c w + a 0 + laurentNegPart a c w := by
  rw [h.eq_laurentPosPart_add_laurentNegPart hw,
    h.laurentPosPart_eq_add_laurentStrictPosPart hw.1, add_comm (a 0)]

/-- Complex analyticity of `laurentStrictPosPart a c` on `Metric.eball c R`. -/
theorem analyticOnNhd_laurentStrictPosPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    AnalyticOnNhd ℂ (laurentStrictPosPart a c) (eball c R) := fun w hw ↦
  ((h.analyticOnNhd_laurentPosPart w hw).sub (analyticAt_const (v := a 0))).congr
    (Eventually.mono (isOpen_eball.mem_nhds hw) fun _ hz ↦
      (h.laurentStrictPosPart_eq_laurentPosPart_sub hz).symm)

/-- Term-by-term derivative of `laurentStrictPosPart a c` on `Metric.eball c R`. -/
theorem hasDerivAt_laurentStrictPosPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R) : HasDerivAt
      (laurentStrictPosPart a c) (∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * (w - c) ^ n) • a (n + 1)) w := by
  obtain ⟨r₁, r₂, hr₁_pos, hwr₁', hr₁₂, hrr₂, hr₂R⟩ := h.exists_radii_strictPosPart hw
  obtain ⟨C, _, hu, hbound⟩ := summable_deriv_strictPosPart_bound h hr₁_pos hr₁₂ hrr₂ hr₂R
  have hderiv : ∀ n : ℕ, ∀ z ∈ ball c r₁, HasDerivAt (fun z : ℂ ↦ (z - c) ^ (n + 1) • a (n + 1))
      ((((n + 1 : ℕ) : ℂ) * (z - c) ^ n) • a (n + 1)) z := fun n z _ ↦
    (((hasDerivAt_id' z).sub_const c).pow (n + 1) |>.congr_deriv (by simp)).smul_const (a (n + 1))
  exact (hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball c r₁).isPreconnected hderiv
    (fun n z hz ↦ hbound n z (ball_subset_closedBall hz)) (mem_ball_self hr₁_pos)
    (by simp [summable_zero]) (mem_ball.2 hwr₁')).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (laurentStrictPosPart_def a c z).symm)

/-- Term-by-term `HasSum` formula for `deriv (laurentStrictPosPart a c)` on `Metric.eball c R`.
-/
theorem hasSum_deriv_laurentStrictPosPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R) :
    HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * (w - c) ^ n) • a (n + 1))
      (_root_.deriv (laurentStrictPosPart a c) w) := by
  rw [(h.hasDerivAt_laurentStrictPosPart hw).deriv]
  obtain ⟨r₁, r₂, hr₁_pos, hwr₁', hr₁₂, hrr₂, hr₂R⟩ := h.exists_radii_strictPosPart hw
  obtain ⟨_, _, hu, hbound⟩ := summable_deriv_strictPosPart_bound h hr₁_pos hr₁₂ hrr₂ hr₂R
  exact (Summable.of_norm_bounded hu fun n ↦ hbound n w hwr₁'.le).hasSum

end CompleteSpace
end StrictPosPart

end TauCeti.HasLaurentSeriesOnAnnulus

/-! ### Annular Cauchy residue and meromorphic / essential-singularity comparison -/

namespace Complex

section AnnularResidue
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **annular Cauchy residue** of `f : ℂ → E` around `C(c, ρ)`, defined as
`circleLaurentCoeff f c ρ (-1)`. Remains valid and nontrivial at isolated essential singularities.
-/
noncomputable def annularResidue (f : ℂ → E) (c : ℂ) (ρ : ℝ) : E := circleLaurentCoeff f c ρ (-1)

/-- Defining formula for `annularResidue`. -/
theorem annularResidue_def (f : ℂ → E) (c : ℂ) (ρ : ℝ) :
    annularResidue f c ρ = circleLaurentCoeff f c ρ (-1) := by rfl

/-- Circle-integral expression `annularResidue f c ρ = (2πi)⁻¹ • ∮_{C(c, ρ)} f`. -/
theorem annularResidue_eq_circleIntegral (f : ℂ → E) (c : ℂ) (ρ : ℝ) :
    annularResidue f c ρ = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, ρ), f z := by
  rw [annularResidue_def, circleLaurentCoeff_def]; simp

/-- `annularResidue` depends only on the values of `f` on `Metric.sphere c ρ`. -/
theorem annularResidue_congr {f g : ℂ → E} {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hfg : EqOn f g (sphere c ρ)) : annularResidue f c ρ = annularResidue g c ρ :=
  circleLaurentCoeff_congr hρ hfg (-1)

/-- The annular residue of the zero function vanishes. -/
@[simp] theorem annularResidue_zero (c : ℂ) (ρ : ℝ) :
    annularResidue (fun _ ↦ (0 : E)) c ρ = 0 := circleLaurentCoeff_zero c ρ (-1)

/-- Scalar homogeneity of `annularResidue`. -/
@[simp] theorem annularResidue_const_smul (a : ℂ) (f : ℂ → E) (c : ℂ) (ρ : ℝ) :
    annularResidue (fun z ↦ a • f z) c ρ = a • annularResidue f c ρ :=
  circleLaurentCoeff_smul a f c ρ (-1)

/-- Additivity of `annularResidue` for circle-integrable functions. -/
theorem annularResidue_add {f g : ℂ → E} {c : ℂ} {ρ : ℝ}
    (hf : CircleIntegrable f c ρ) (hg : CircleIntegrable g c ρ) :
    annularResidue (fun z ↦ f z + g z) c ρ = annularResidue f c ρ + annularResidue g c ρ :=
  circleLaurentCoeff_add hf hg (-1)

/-- Radius invariance of `annularResidue` on an open concentric annulus where `f` is complex
differentiable. -/
theorem annularResidue_eq_of_differentiableOn {f : ℂ → E} {c : ℂ} {r ρ₁ ρ₂ : ℝ} {R : ℝ≥0∞}
    (hf : DifferentiableOn ℂ f (eball c R \ closedBall c r)) (hr : 0 ≤ r) (hρ₁ : r < ρ₁)
    (hρ₂ : r < ρ₂) (hρ₁R : ENNReal.ofReal ρ₁ < R) (hρ₂R : ENNReal.ofReal ρ₂ < R) :
    annularResidue f c ρ₁ = annularResidue f c ρ₂ :=
  circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable hr hρ₁ hρ₂ hρ₁R hρ₂R
    countable_empty hf.continuousOn (fun z hz ↦ (hf z hz.1).differentiableAt
      ((isOpen_eball.sdiff isClosed_closedBall).mem_nhds hz.1)) (-1)

/-- Cauchy–Goursat vanishing of `annularResidue` on `Metric.closedBall c ρ`. -/
theorem annularResidue_eq_zero_of_differentiableOn_closedBall {f : ℂ → E} {c : ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : DifferentiableOn ℂ f (closedBall c ρ)) : annularResidue f c ρ = 0 := by
  rw [annularResidue_eq_circleIntegral,
    (hf.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hρ, smul_zero]

section CompleteSpace
variable [CompleteSpace E]

/-- Annular residue of a single Laurent monomial `(z - c) ^ m • a`. -/
@[simp] theorem annularResidue_sub_zpow_smul (a : E) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) :
    annularResidue (fun z ↦ (z - c) ^ m • a) c ρ = if m = -1 then a else 0 := by
  rw [annularResidue_def, circleLaurentCoeff_sub_zpow_smul a c hρ m (-1)]; simp only [eq_comm]

/-- On `Metric.eball c R \ {c}`, if `f` is complex-differentiable and meromorphic at `c`, then
`annularResidue f c ρ = TauCeti.Contour.residue f c` for every `ρ ∈ (0, R)`. -/
theorem annularResidue_eq_contourResidue_of_differentiableOn_punctured_eball
    {f : ℂ → E} {c : ℂ} {ρ : ℝ} {R : ℝ≥0∞} (hf : DifferentiableOn ℂ f (eball c R \ {c}))
    (hm : MeromorphicAt f c) (hρ : 0 < ρ) (hρR : ENNReal.ofReal ρ < R) :
    annularResidue f c ρ = Contour.residue f c := by
  obtain ⟨m, hm1, hm_le⟩ := WithTop.exists_le_and_coe_le (meromorphicOrderAt f c) (-1)
  obtain ⟨g, hg_an, hfg⟩ := Contour.exists_analyticAt_eventuallyEq_zpow_smul hm hm_le
  rw [Contour.residue_eq_of_eventuallyEq_zpow_smul hm1 hg_an hfg]
  obtain ⟨ε₁, hε₁, hε₁_an⟩ := hg_an.exists_ball_analyticOnNhd
  obtain ⟨ε₂, hε₂, hε₂_fg⟩ := EMetric.mem_nhdsWithin_iff.1 hfg
  obtain ⟨ρ', -, hρ'0, hρ'R₁⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min (zero_le.trans_lt
    ((ENNReal.ofReal_pos.2 hρ).trans hρR)) (lt_min (ENNReal.ofReal_pos.2 hε₁) hε₂))
  have hρ'_pos := ENNReal.ofReal_pos.1 hρ'0
  have hρ'ε₁ := (ENNReal.ofReal_lt_ofReal_iff hε₁).1
    (hρ'R₁.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  rw [annularResidue_eq_of_differentiableOn (by simpa using hf) le_rfl hρ hρ'_pos hρR
      (hρ'R₁.trans_le (min_le_left _ _)), annularResidue_def,
    circleLaurentCoeff_congr hρ'_pos.le (fun z hz ↦ hε₂_fg
      ⟨sphere_subset_eball (hρ'R₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hz,
        ne_of_mem_sphere hz hρ'_pos.ne'⟩) (-1), circleLaurentCoeff_sub_zpow_smul_apply]
  set k : ℕ := (-1 - m).toNat
  rw [← Int.toNat_of_nonneg (show 0 ≤ -1 - m by omega), circleLaurentCoeff_def]
  have hg_diff : DifferentiableOn ℂ g (closedBall c ρ') := fun z hz ↦
    (hε₁_an z ((mem_closedBall.1 hz).trans_lt hρ'ε₁)).differentiableAt.differentiableWithinAt
  have hfun : (fun z : ℂ ↦ (z - c) ^ (-(k : ℤ) - 1) • g z) =
      fun z : ℂ ↦ (1 / (z - c) ^ (k + 1)) • g z := funext fun z ↦ by
    congr 1; rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  rw [hfun, hg_diff.circleIntegral_one_div_sub_center_pow_smul hρ'_pos k, smul_smul, div_eq_mul_inv,
    ← mul_assoc (2 * π * I : ℂ)⁻¹, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

/-- For `f : ℂ → E` meromorphic at `c`, `annularResidue f c ρ = Contour.residue f c` for all
sufficiently small `ρ > 0`. -/
theorem annularResidue_eq_contourResidue_of_meromorphicAt {f : ℂ → E} {c : ℂ}
    (hm : MeromorphicAt f c) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), annularResidue f c ρ = Contour.residue f c := by
  obtain ⟨R, hR, han⟩ := EMetric.mem_nhdsWithin_iff.1 hm.eventually_analyticAt
  obtain ⟨q, -, hq0, hqR⟩ := ENNReal.lt_iff_exists_real_btwn.1 hR
  filter_upwards [Ioo_mem_nhdsGT (ENNReal.ofReal_pos.1 hq0)] with ρ ⟨hρ0, hρq⟩
  exact annularResidue_eq_contourResidue_of_differentiableOn_punctured_eball (fun z hz ↦
    (han ⟨hz.1, hz.2⟩).differentiableAt.differentiableWithinAt) hm hρ0
    ((ENNReal.ofReal_le_ofReal hρq.le).trans_lt hqR)

end CompleteSpace
end AnnularResidue

end Complex

namespace TauCeti.HasLaurentSeriesOnAnnulus

/-- For a convergent Laurent series on an open annulus, `annularResidue` extracts `a (-1)`. -/
theorem annularResidue_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    annularResidue f c ρ = a (-1) :=
  h.circleLaurentCoeff_eq hrρ hρR (-1)

end TauCeti.HasLaurentSeriesOnAnnulus

namespace Complex

/-- Laurent expansion of `z ↦ Complex.exp z⁻¹` on `ℂ \ {0}`. -/
theorem hasLaurentSeriesOnAnnulus_exp_inv :
    HasLaurentSeriesOnAnnulus (fun z : ℂ ↦ Complex.exp z⁻¹)
      (fun n : ℤ ↦ if n ≤ 0 then ((-n).toNat.factorial : ℂ)⁻¹ else 0) 0 0 ⊤ where
  r_nonneg := le_rfl
  r_lt := by simp
  hasSum {w} _ := by
    have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * (w⁻¹) ^ n) (Complex.exp w⁻¹) := by
      have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (w⁻¹)
      rw [← Complex.exp_eq_exp_ℂ] at hs
      exact hs.congr_fun fun n ↦ by simp [NormedSpace.expSeries, smul_eq_mul, mul_comm]
    have hp : HasSum (fun n : ℕ ↦ (w - 0) ^ (n : ℤ) •
        (if (n : ℤ) ≤ 0 then ((-(n : ℤ)).toNat.factorial : ℂ)⁻¹ else 0)) 1 :=
      (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
    have hn : HasSum (fun k : ℕ ↦ (w - 0) ^ (-((k : ℤ) + 1)) •
        (if -((k : ℤ) + 1) ≤ 0 then ((-(-((k : ℤ) + 1))).toNat.factorial : ℂ)⁻¹ else 0))
        (Complex.exp w⁻¹ - 1) := by
      have hshift := (hasSum_nat_add_iff' 1
        (f := fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * (w⁻¹) ^ n)).2 hexp
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        mul_one] at hshift
      refine hshift.congr_fun fun k ↦ ?_
      have hle : -((k : ℤ) + 1) ≤ 0 := by omega
      have hnat : (-(-((k : ℤ) + 1))).toNat = k + 1 := by omega
      simp only [hle, ↓reduceIte, hnat, sub_zero, smul_eq_mul]
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow,
        mul_comm]
    simpa only [add_sub_cancel] using HasSum.of_nat_of_neg_add_one
      (f := fun n : ℤ ↦ (w - 0) ^ n • (if n ≤ 0 then ((-n).toNat.factorial : ℂ)⁻¹ else 0)) hp hn

/-- For every `ρ > 0`, `annularResidue (fun z ↦ Complex.exp z⁻¹) 0 ρ = 1`. -/
theorem annularResidue_exp_inv {ρ : ℝ} (hρ : 0 < ρ) :
    annularResidue (fun z : ℂ ↦ Complex.exp z⁻¹) 0 ρ = 1 := by
  rw [hasLaurentSeriesOnAnnulus_exp_inv.annularResidue_eq hρ ENNReal.ofReal_lt_top]; simp

/-- `z ↦ Complex.exp z⁻¹` is not meromorphic at `0`. -/
theorem not_meromorphicAt_exp_inv : ¬ MeromorphicAt (fun z : ℂ ↦ Complex.exp z⁻¹) 0 := by
  intro hm
  obtain ⟨m, _, hm_le⟩ :=
    WithTop.exists_le_and_coe_le (meromorphicOrderAt (fun z : ℂ ↦ Complex.exp z⁻¹) 0) (-1)
  obtain ⟨φ, hφ_an, hφ_eq⟩ := Contour.exists_analyticAt_eventuallyEq_zpow_smul hm hm_le
  have h_ofReal0 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)).tendsto
  have hcont : Tendsto (fun x : ℝ ↦ ‖φ (x : ℂ)‖) (𝓝[>] 0) (𝓝 ‖φ 0‖) :=
    ((continuous_norm.continuousAt.tendsto.comp hφ_an.continuousAt.tendsto).comp
      h_ofReal0).mono_left nhdsWithin_le_nhds
  have h_ofReal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h_ofReal0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hx : 0 < _) ↦ Complex.ofReal_ne_zero.mpr hx.ne'⟩
  set n₀ : ℕ := (-m).toNat
  have hev_gt : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖φ 0‖ + 1 < ‖φ (x : ℂ)‖ := by
    filter_upwards [h_ofReal.eventually hφ_eq, self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds zero_lt_one),
      ((by simpa [div_eq_mul_inv, Real.rpow_neg] using Real.tendsto_exp_div_pow_atTop (n₀ + 1) :
        Tendsto (fun y : ℝ ↦ Real.exp y / y ^ (n₀ + 1)) atTop atTop).comp
        tendsto_inv_nhdsGT_zero).eventually_gt_atTop (‖φ 0‖ + 1)]
      with x hx_eq (hx0 : 0 < x) (hx1 : x < 1) hx_big
    have hφx : φ (x : ℂ) = ((x : ℂ) ^ (-m)) • Complex.exp ((x : ℂ)⁻¹) := by
      have h1 : Complex.exp ((x : ℂ)⁻¹) = (x : ℂ) ^ m • φ (x : ℂ) := by simpa using hx_eq
      rw [h1, smul_smul, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hx0.ne'), neg_add_cancel,
        zpow_zero, one_smul]
    have hnorm : ‖φ (x : ℂ)‖ = x ^ n₀ * Real.exp (x⁻¹) := by
      rw [hφx, norm_smul, ← show (n₀ : ℤ) = -m from Int.toNat_of_nonneg (by omega),
        zpow_natCast, norm_pow, Complex.norm_of_nonneg hx0.le, ← Complex.ofReal_inv,
        Complex.norm_exp_ofReal]
    rw [Function.comp_apply, inv_pow, div_inv_eq_mul, mul_comm] at hx_big
    have hle : x ^ (n₀ + 1) * Real.exp x⁻¹ ≤ ‖φ (x : ℂ)‖ := by
      rw [hnorm]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hx0.le hx1.le (Nat.le_succ n₀)) (Real.exp_pos _).le
    linarith
  obtain ⟨x, hx1, hx2⟩ := (hev_gt.and (hcont.eventually
    ((isOpen_lt continuous_id continuous_const).mem_nhds (lt_add_one _)))).exists
  change ‖φ (x : ℂ)‖ < ‖φ 0‖ + 1 at hx2; linarith

/-- **Essential-singularity separation witness**: `annularResidue (exp ·⁻¹) 0 1 = 1` whereas
`TauCeti.Contour.residue (exp ·⁻¹) 0 = 0`. -/
theorem annularResidue_exp_inv_ne_contourResidue :
    annularResidue (fun z : ℂ ↦ Complex.exp z⁻¹) 0 1 = 1 ∧
      Contour.residue (fun z : ℂ ↦ Complex.exp z⁻¹) 0 = 0 ∧
      annularResidue (fun z : ℂ ↦ Complex.exp z⁻¹) 0 1 ≠
        Contour.residue (fun z : ℂ ↦ Complex.exp z⁻¹) 0 :=
  ⟨annularResidue_exp_inv one_pos,
    Contour.residue_of_not_meromorphicAt not_meromorphicAt_exp_inv,
    by rw [annularResidue_exp_inv one_pos,
      Contour.residue_of_not_meromorphicAt not_meromorphicAt_exp_inv]; exact one_ne_zero⟩

end Complex

/-! ### Cauchy residue pairing / loop-cocycle theorem -/

namespace TauCeti.HasLaurentSeriesOnAnnulus

/-- Unconditional summability of `((n + 1 : ℕ) : ℝ) * ‖a (-(n + 1))‖ * ‖b (n + 1)‖` for two
convergent Laurent series on the same open annulus. -/
theorem summable_nat_mul_laurentCoeff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F}
    {a : ℤ → E} {b : ℤ → F} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (ha : HasLaurentSeriesOnAnnulus f a c r R) (hb : HasLaurentSeriesOnAnnulus g b c r R) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖a (-((n : ℤ) + 1))‖ * ‖b (n + 1)‖) := by
  obtain ⟨ρ₁, hrρ₁, hρ₁R⟩ := ha.exists_radius
  obtain ⟨ρ₂, -, hρ₁ρ₂', hρ₂R⟩ := ENNReal.lt_iff_exists_real_btwn.1 hρ₁R
  have hρ₁_pos := ha.r_nonneg.trans_lt hrρ₁
  have hρ₁ρ₂ := (ENNReal.ofReal_lt_ofReal_iff'.1 hρ₁ρ₂').1
  have hρ₂_pos := hρ₁_pos.trans hρ₁ρ₂
  obtain ⟨M₁, hM₁⟩ :=
    (ha.summable_norm_mul_zpow_neg_add_one hrρ₁ hρ₁R).tendsto_atTop_zero.bddAbove_range
  obtain ⟨M₂, hM₂⟩ := ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ ‖b n‖ * ρ₂ ^ n)).2
    (hb.summable_norm_mul_pow (hrρ₁.trans hρ₁ρ₂) hρ₂R)).tendsto_atTop_zero.bddAbove_range
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) ((summable_coe_add_one_mul_geom
    (div_nonneg hρ₁_pos.le hρ₂_pos.le) ((div_lt_one hρ₂_pos).2 hρ₁ρ₂)).mul_left
    (max M₁ 0 * max M₂ 0 * (ρ₁ / ρ₂)))
  have hnonneg1 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (ρ₁ / ρ₂) ^ (n + 1) := by positivity
  calc ((n + 1 : ℕ) : ℝ) * ‖a (-((n : ℤ) + 1))‖ * ‖b (n + 1)‖
      = ((n + 1 : ℕ) : ℝ) * (ρ₁ / ρ₂) ^ (n + 1) *
          (‖a (-((n : ℤ) + 1))‖ * ρ₁ ^ (-((n : ℤ) + 1))) * (‖b (n + 1)‖ * ρ₂ ^ (n + 1)) := by
        rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, div_pow]
        field_simp [hρ₁_pos.ne', hρ₂_pos.ne']
    _ ≤ ((n + 1 : ℕ) : ℝ) * (ρ₁ / ρ₂) ^ (n + 1) * max M₁ 0 * max M₂ 0 := mul_le_mul
        (mul_le_mul_of_nonneg_left ((hM₁ ⟨n, rfl⟩).trans (le_max_left _ _)) hnonneg1)
        ((hM₂ ⟨n, rfl⟩).trans (le_max_left _ _)) (by positivity)
        (mul_nonneg hnonneg1 (le_max_right _ _))
    _ = max M₁ 0 * max M₂ 0 * (ρ₁ / ρ₂) * (((n + 1 : ℕ) : ℝ) * (ρ₁ / ρ₂) ^ n) := by
      rw [pow_succ]; ring

/-- **Cauchy residue pairing / loop-cocycle theorem**: for scalar Laurent series `f, g : ℂ → ℂ`
on `Metric.eball c R \ Metric.closedBall c r` and `ρ ∈ (r, R)`, the annular residue of
`m_- · ∂_w m_+` equals `∑' n : ℕ, (n + 1) * a (-(n + 1)) * b (n + 1)`. -/
theorem hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart
    {f g : ℂ → ℂ} {a b : ℤ → ℂ} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (ha : HasLaurentSeriesOnAnnulus f a c r R) (hb : HasLaurentSeriesOnAnnulus g b c r R)
    (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * a (-((n : ℤ) + 1)) * b (n + 1))
      (annularResidue (fun w ↦ laurentNegPart a c w * _root_.deriv (laurentStrictPosPart b c) w)
        c ρ) := by
  have hρ_pos := ha.r_nonneg.trans_lt hrρ
  have hsphere_ann := sphere_subset_eball_sdiff_closedBall hrρ hρR (c := c)
  obtain ⟨ρ₂, -, hρρ₂', hρ₂R⟩ := ENNReal.lt_iff_exists_real_btwn.1 hρR
  have hρρ₂ := (ENNReal.ofReal_lt_ofReal_iff'.1 hρρ₂').1
  let u : ℕ → ℝ := fun m ↦ ‖a (-((m : ℤ) + 1))‖ * ρ ^ (-((m : ℤ) + 1))
  let v : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ * ρ ^ (n + 1)
  have hu : Summable u := ha.summable_norm_mul_zpow_neg_add_one hrρ hρR
  have hv : Summable v := by
    obtain ⟨C, _, hC, hbound⟩ :=
      summable_deriv_strictPosPart_bound hb hρ_pos hρρ₂ (hrρ.trans hρρ₂) hρ₂R
    refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hC.mul_left ρ)
    have hb_n := hbound n (c + ρ) (by simp [mem_closedBall, dist_eq_norm, abs_of_pos hρ_pos])
    simp only [add_sub_cancel_left, norm_smul, norm_mul, Complex.norm_natCast, norm_pow,
      Complex.norm_of_nonneg hρ_pos.le] at hb_n
    calc v n = ρ * (((n + 1 : ℕ) : ℝ) * ρ ^ n * ‖b (n + 1)‖) := by dsimp [v]; rw [pow_succ]; ring
      _ ≤ ρ * (C * (((n + 1 : ℕ) : ℝ) * (ρ / ρ₂) ^ n)) := by gcongr
  let term : ℕ × ℕ → ℂ → ℂ := fun p w ↦
    ((p.2 + 1 : ℕ) : ℂ) * a (-((p.1 : ℤ) + 1)) * b (p.2 + 1) * (w - c) ^ ((p.2 : ℤ) - p.1 - 1)
  have hsum_point : ∀ w ∈ sphere c ρ, HasSum (fun p : ℕ × ℕ ↦ term p w)
      (laurentNegPart a c w * _root_.deriv (laurentStrictPosPart b c) w) := fun w hw ↦ by
    have hw_norm : ‖w - c‖ = ρ := mem_sphere_iff_norm.1 hw
    have hwc_ne : w - c ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hw hρ_pos.ne')
    have hs1 : Summable (fun m : ℕ ↦ ‖(w - c) ^ (-((m : ℤ) + 1)) • a (-((m : ℤ) + 1))‖) :=
      hu.congr fun m ↦ by simp [hw_norm, u, mul_comm]
    have hs2 : Summable (fun n : ℕ ↦ ‖(((n + 1 : ℕ) : ℂ) * (w - c) ^ n) • b (n + 1)‖) :=
      (hv.mul_left ρ⁻¹).congr fun n ↦ by
        simp only [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, hw_norm, v]
        rw [pow_succ]; field_simp [hρ_pos.ne']
    refine ((ha.hasSum_laurentNegPart (hsphere_ann hw).2).mul
      (hb.hasSum_deriv_laurentStrictPosPart (hsphere_ann hw).1)
      (summable_mul_of_summable_norm hs1 hs2)).congr_fun fun p ↦ ?_
    simp only [term, smul_eq_mul]; rw [← zpow_natCast (w - c) p.2,
      show ((p.2 : ℤ) - (p.1 : ℤ) - 1) = (-((p.1 : ℤ) + 1)) + (p.2 : ℤ) by omega,
      zpow_add₀ hwc_ne]; ring
  have hsum_int : HasSum (fun p : ℕ × ℕ ↦ ∮ w in C(c, ρ), term p w)
      (∮ w in C(c, ρ), laurentNegPart a c w * _root_.deriv (laurentStrictPosPart b c) w) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ ↦ u p.1 * v p.2) (fun p ↦ ?_) (fun p ↦ ?_)
      (Eventually.of_forall fun _ _ ↦ hu.mul_of_nonneg hv (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)) intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦
        (hsum_point _ (circleMap_mem_sphere c hρ_pos.le θ)).const_smul _)
    · have hne : ∀ θ : ℝ, circleMap c ρ θ - c ≠ 0 :=
        fun θ ↦ sub_ne_zero.mpr (circleMap_ne_center hρ_pos.ne')
      simp_rw [deriv_circleMap, smul_eq_mul, term]
      exact (((continuous_circleMap 0 ρ).mul continuous_const).mul (continuous_const.mul
        (((continuous_circleMap c ρ).sub continuous_const).zpow₀ _
          fun θ ↦ Or.inl (hne θ)))).aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have hnorm_sub : ‖circleMap c ρ θ - c‖ = ρ := by
        simp [circleMap_sub_center, abs_of_pos hρ_pos]
      simp only [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, abs_of_pos hρ_pos,
        norm_I, mul_one, term, Complex.norm_natCast, norm_zpow, hnorm_sub]
      apply le_of_eq; dsimp [u, v]
      have hpow1 : ρ ^ (-((p.1 : ℤ) + 1)) = (ρ * ρ ^ p.1)⁻¹ := by
        rw [show -((p.1 : ℤ) + 1) = -((p.1 + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          pow_succ']
      have hpow2 : ρ ^ ((p.2 : ℤ) - (p.1 : ℤ) - 1) = ρ ^ p.2 * (ρ * ρ ^ p.1)⁻¹ := by
        rw [zpow_sub₀ hρ_pos.ne', zpow_sub₀ hρ_pos.ne', zpow_one, zpow_natCast, zpow_natCast]
        field_simp [hρ_pos.ne']
      rw [hpow1, hpow2, pow_succ ρ p.2]; ring
  let F : ℕ × ℕ → ℂ := fun p ↦
    if p.1 = p.2 then ((p.2 + 1 : ℕ) : ℂ) * a (-((p.2 : ℤ) + 1)) * b (p.2 + 1) else 0
  have hsum_res : HasSum F (annularResidue (fun w ↦ laurentNegPart a c w *
      _root_.deriv (laurentStrictPosPart b c) w) c ρ) := by
    have h0 : HasSum (fun p : ℕ × ℕ ↦ annularResidue (term p) c ρ) (annularResidue
        (fun w ↦ laurentNegPart a c w * _root_.deriv (laurentStrictPosPart b c) w) c ρ) := by
      simp_rw [annularResidue_eq_circleIntegral]; exact hsum_int.const_smul (2 * π * I : ℂ)⁻¹
    refine h0.congr_fun fun p ↦ ?_
    rw [show term p = fun w ↦ (w - c) ^ ((p.2 : ℤ) - p.1 - 1) •
          (((p.2 + 1 : ℕ) : ℂ) * a (-((p.1 : ℤ) + 1)) * b (p.2 + 1)) from funext fun w ↦ by
        simp only [term, smul_eq_mul]; ring, annularResidue_sub_zpow_smul _ c hρ_pos]; dsimp [F]
    by_cases hp : p.1 = p.2
    · rw [ite_eq_left hp]; symm; rw [hp]; exact ite_eq_left (by omega)
    · rw [ite_eq_right hp]; symm; exact ite_eq_right (by omega)
  have hinj : Function.Injective (fun n : ℕ ↦ (n, n)) := fun _ _ h ↦ (Prod.ext_iff.1 h).1
  refine ((hinj.hasSum_iff (f := F) ?_).2 hsum_res).congr_fun fun n ↦ ?_
  · rintro ⟨m, n⟩ hmn; dsimp [F]; exact ite_eq_right fun h ↦ hmn ⟨m, by subst h; rfl⟩
  · dsimp [Function.comp_def, F]; exact (ite_eq_left (rfl : n = n)).symm

/-- `tsum` corollary of the Cauchy residue pairing theorem. -/
theorem annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_eq_tsum
    {f g : ℂ → ℂ} {a b : ℤ → ℂ} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (ha : HasLaurentSeriesOnAnnulus f a c r R) (hb : HasLaurentSeriesOnAnnulus g b c r R)
    (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    annularResidue (fun w ↦ laurentNegPart a c w * _root_.deriv (laurentStrictPosPart b c) w) c ρ =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (-((n : ℤ) + 1)) * b (n + 1) :=
  (ha.hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart hb hrρ hρR).tsum_eq.symm

/-- Self-pairing (`g = f, b = a`) `HasSum` specialization of the Cauchy residue pairing theorem. -/
theorem hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self
    {f : ℂ → ℂ} {a : ℤ → ℂ} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (ha : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * a (-((n : ℤ) + 1)) * a (n + 1))
      (annularResidue (fun w ↦ laurentNegPart a c w * _root_.deriv (laurentStrictPosPart a c) w)
        c ρ) :=
  ha.hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart ha hrρ hρR

/-- Self-pairing (`g = f, b = a`) `tsum` specialization of the Cauchy residue pairing theorem. -/
theorem annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self_eq_tsum
    {f : ℂ → ℂ} {a : ℤ → ℂ} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (ha : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    annularResidue (fun w ↦ laurentNegPart a c w * _root_.deriv (laurentStrictPosPart a c) w) c ρ =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (-((n : ℤ) + 1)) * a (n + 1) :=
  ha.annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_eq_tsum ha hrρ hρR

end TauCeti.HasLaurentSeriesOnAnnulus
