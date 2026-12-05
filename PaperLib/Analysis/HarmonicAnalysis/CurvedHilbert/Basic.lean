module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedMaximal
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Principal-Value Hilbert Transforms Along Homogeneous Curves

Pointwise principal-value theory, equivariance, Schwartz convergence, exact 1D base cases, and
sharpness counterexamples for Hilbert transforms along homogeneous power curves under standard Lean
axioms, following Nagel–Rivière–Wainger (1976), Stein–Wainger (1978), and Stein (1993, Ch. XI).

## Main declarations

* `MeasureTheory.IsHomogeneousCurve`, `MeasureTheory.parabolaCurve`,
  `MeasureTheory.signedParabolaCurve`: homogeneous power curves and planar parabolas.
* `MeasureTheory.curvedHilbertTruncated`, `MeasureTheory.HasCurvedHilbertPV`,
  `MeasureTheory.curvedHilbertTransform`, `MeasureTheory.curvedHilbertTransform_of_even`:
  truncated/principal-value operators, equivariance, and even-curve cancellation.
* `MeasureTheory.hasCurvedHilbertPV_schwartz`,
  `MeasureTheory.curvedHilbertTransform_id_ae_eq_rieszTransform`,
  `MeasureTheory.exists_eLpNorm_curvedHilbert_single_oddRpow_le`: Schwartz convergence and 1D $L^q$.
* `MeasureTheory.not_exists_eLpNorm_one_curvedHilbert_single_id_le`,
  `MeasureTheory.exists_not_integrableOn_curvedHilbert_zero_exponent`,
  `MeasureTheory.exists_not_hasCurvedHilbertPV_zero_first_exponent`: endpoint sharpness.
-/

public section

open Filter Metric Set Topology
open scoped Convolution ENNReal FourierTransform NNReal Real SchwartzMap

namespace MeasureTheory

/-! ### 1. Homogeneous Power Curves -/

section HomogeneousCurves

/-- For `t ≠ 0`, `MeasureTheory.oddRpow α` is odd: `oddRpow α (-t) = -oddRpow α t`. -/
theorem oddRpow_neg_of_ne_zero (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    oddRpow α (-t) = -oddRpow α t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [oddRpow_of_pos α (neg_pos.mpr hneg), oddRpow_of_neg α hneg, neg_neg]
  · rw [oddRpow_of_neg α (neg_lt_zero.mpr hpos), neg_neg, oddRpow_of_pos α hpos]

/-- For `0 < α`, `MeasureTheory.oddRpow α` is an odd function on all of `ℝ`. -/
@[simp, grind =]
theorem oddRpow_neg {α : ℝ} (hα : 0 < α) (t : ℝ) : oddRpow α (-t) = -oddRpow α t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [neg_zero, oddRpow_zero hα, neg_zero]
  · exact oddRpow_neg_of_ne_zero α ht

/-- `MeasureTheory.oddRpow 1` is the identity map on `ℝ`. -/
@[simp, grind =]
theorem oddRpow_one (t : ℝ) : oddRpow 1 t = t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [oddRpow_of_nonneg 1 ht, Real.rpow_one]
  · rw [oddRpow_of_neg 1 ht, Real.rpow_one, neg_neg]

/-- `MeasureTheory.evenRpow α` is an even function on all of `ℝ`. -/
@[simp, grind =]
theorem evenRpow_neg (α t : ℝ) : evenRpow α (-t) = evenRpow α t := by
  rw [evenRpow_def, evenRpow_def, abs_neg]

/-- A curve `γ : ℝ → EuclideanSpace ℝ (Fin d)` is a **homogeneous power curve** with exponent
vector `α : Fin d → ℝ` if all exponents are strictly positive (`0 < α i`), strictly increasing
(`StrictMono α`), and every coordinate `t ↦ γ t i` is an admissible power map of exponent `α i`. -/
def IsHomogeneousCurve {d : ℕ} (α : Fin d → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, 0 < α i) ∧ StrictMono α ∧ ∀ i, IsAdmissiblePower (α i) (fun t ↦ γ t i)

/-- Unapplied definitional unfolding of `MeasureTheory.IsHomogeneousCurve`. -/
theorem isHomogeneousCurve_def {d : ℕ} :
    IsHomogeneousCurve (d := d) = fun α γ ↦
      (∀ i, 0 < α i) ∧ StrictMono α ∧ ∀ i, IsAdmissiblePower (α i) (fun t ↦ γ t i) := by rfl

@[simp, grind =]
theorem isHomogeneousCurve_iff {d : ℕ} (α : Fin d → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsHomogeneousCurve α γ ↔
      (∀ i, 0 < α i) ∧ StrictMono α ∧ ∀ i, IsAdmissiblePower (α i) (fun t ↦ γ t i) := by rfl

/-- Every homogeneous power curve is Borel measurable. -/
theorem IsHomogeneousCurve.measurable {d : ℕ} {α : Fin d → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsHomogeneousCurve α γ) : Measurable γ := by
  change Measurable ((WithLp.toLp 2) ∘ fun t : ℝ ↦ fun i : Fin d ↦ γ t i)
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (hγ.2.2 i).measurable)

/-- In dimension `d = 1`, `t ↦ EuclideanSpace.single 0 (oddRpow α₀ t)` is a homogeneous power
curve for every `0 < α₀`. -/
theorem isHomogeneousCurve_single_oddRpow {α₀ : ℝ} (hα₀ : 0 < α₀) :
    IsHomogeneousCurve (fun _ : Fin 1 ↦ α₀)
      (fun t ↦ EuclideanSpace.single (0 : Fin 1) (oddRpow α₀ t)) :=
  ⟨fun _ ↦ hα₀, fun _ _ hij ↦ absurd hij (by omega),
    fun i ↦ by fin_cases i; simpa using oddRpow_isAdmissiblePower α₀⟩

/-- In dimension `d = 1`, `t ↦ EuclideanSpace.single 0 t` is a homogeneous curve of exponent `1`. -/
theorem isHomogeneousCurve_single_id :
    IsHomogeneousCurve (fun _ : Fin 1 ↦ (1 : ℝ)) (fun t ↦ EuclideanSpace.single (0 : Fin 1) t) := by
  simpa only [oddRpow_one] using isHomogeneousCurve_single_oddRpow zero_lt_one

/-- The standard planar parabola `t ↦ (t, t ^ 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def parabolaCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t ^ 2]

theorem parabolaCurve_def : parabolaCurve = fun t : ℝ ↦ WithLp.toLp 2 ![t, t ^ 2] := by rfl

@[simp, grind =] theorem parabolaCurve_apply_zero (t : ℝ) : parabolaCurve t 0 = t := by rfl

@[simp, grind =] theorem parabolaCurve_apply_one (t : ℝ) : parabolaCurve t 1 = t ^ 2 := by rfl

/-- The planar parabola `t ↦ (t, t ^ 2)` is a homogeneous power curve with exponents `(1, 2)`. -/
theorem isHomogeneousCurve_parabolaCurve : IsHomogeneousCurve ![1, 2] parabolaCurve :=
  ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i; exacts [by simp [parabolaCurve_apply_zero], pow_isAdmissiblePower 2]⟩

/-- The signed planar parabola `t ↦ (t, oddRpow 2 t)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def signedParabolaCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, oddRpow 2 t]

theorem signedParabolaCurve_def :
    signedParabolaCurve = fun t : ℝ ↦ WithLp.toLp 2 ![t, oddRpow 2 t] := by rfl

@[simp, grind =]
theorem signedParabolaCurve_apply_zero (t : ℝ) : signedParabolaCurve t 0 = t := by rfl

@[simp, grind =]
theorem signedParabolaCurve_apply_one (t : ℝ) : signedParabolaCurve t 1 = oddRpow 2 t := by rfl

/-- `signedParabolaCurve` is an odd homogeneous power curve with exponents `(1, 2)`. -/
theorem isHomogeneousCurve_signedParabolaCurve :
    IsHomogeneousCurve ![1, 2] signedParabolaCurve :=
  ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by
      fin_cases i
      exacts [by simp [signedParabolaCurve_apply_zero], oddRpow_isAdmissiblePower 2]⟩

@[simp, grind =]
theorem signedParabolaCurve_neg (t : ℝ) : signedParabolaCurve (-t) = -signedParabolaCurve t := by
  ext i; fin_cases i <;> simp [oddRpow_neg two_pos t]

end HomogeneousCurves

/-! ### 2. Truncated and Principal-Value Curved Hilbert Transforms -/

section Operator

variable {E : Type*} [AddCommGroup E]

/-- The `ε`-truncated Hilbert transform along a curve `γ : ℝ → E`,
`(H_{γ, ε} f)(x) = ∫_{|t| > ε} f(x - γ(t)) \frac{dt}{t}`. -/
noncomputable def curvedHilbertTruncated (γ : ℝ → E) (f : E → ℂ) (ε : ℝ) (x : E) : ℂ :=
  ∫ t in {t : ℝ | ε < |t|}, f (x - γ t) / (t : ℂ)

theorem curvedHilbertTruncated_def (γ : ℝ → E) (f : E → ℂ) :
    curvedHilbertTruncated γ f = fun ε x ↦ ∫ t in {t : ℝ | ε < |t|}, f (x - γ t) / (t : ℂ) := by rfl

theorem curvedHilbertTruncated_apply (γ : ℝ → E) (f : E → ℂ) (ε : ℝ) (x : E) :
    curvedHilbertTruncated γ f ε x = ∫ t in {t : ℝ | ε < |t|}, f (x - γ t) / (t : ℂ) := by rfl

/-- Pointwise principal-value convergence predicate asserting that
`lim_{ε → 0⁺} curvedHilbertTruncated γ f ε x = L`. -/
def HasCurvedHilbertPV (γ : ℝ → E) (f : E → ℂ) (x : E) (L : ℂ) : Prop :=
  Tendsto (fun ε ↦ curvedHilbertTruncated γ f ε x) (𝓝[>] 0) (𝓝 L)

theorem hasCurvedHilbertPV_def (γ : ℝ → E) (f : E → ℂ) :
    HasCurvedHilbertPV γ f = fun x L ↦
      Tendsto (fun ε ↦ curvedHilbertTruncated γ f ε x) (𝓝[>] 0) (𝓝 L) := by rfl

@[simp, grind =]
theorem hasCurvedHilbertPV_iff (γ : ℝ → E) (f : E → ℂ) (x : E) (L : ℂ) :
    HasCurvedHilbertPV γ f x L ↔
      Tendsto (fun ε ↦ curvedHilbertTruncated γ f ε x) (𝓝[>] 0) (𝓝 L) := by rfl

/-- The principal-value **curved Hilbert transform** along `γ : ℝ → E`,
`(H_γ f)(x) = \lim_{ε → 0⁺} ∫_{|t| > ε} f(x - γ(t)) \frac{dt}{t}`. -/
noncomputable def curvedHilbertTransform (γ : ℝ → E) (f : E → ℂ) (x : E) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ curvedHilbertTruncated γ f ε x)

theorem curvedHilbertTransform_def (γ : ℝ → E) (f : E → ℂ) :
    curvedHilbertTransform γ f =
      fun x ↦ limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ curvedHilbertTruncated γ f ε x) := by rfl

theorem curvedHilbertTransform_apply (γ : ℝ → E) (f : E → ℂ) (x : E) :
    curvedHilbertTransform γ f x =
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ curvedHilbertTruncated γ f ε x) := by rfl

/-- If `HasCurvedHilbertPV γ f x L` holds, then `curvedHilbertTransform γ f x = L`. -/
theorem HasCurvedHilbertPV.curvedHilbertTransform_eq {γ : ℝ → E} {f : E → ℂ} {x : E} {L : ℂ}
    (h : HasCurvedHilbertPV γ f x L) : curvedHilbertTransform γ f x = L := h.limUnder_eq

/-- Uniqueness of the principal-value limit along `γ`. -/
theorem HasCurvedHilbertPV.unique {γ : ℝ → E} {f : E → ℂ} {x : E} {L₁ L₂ : ℂ}
    (h₁ : HasCurvedHilbertPV γ f x L₁) (h₂ : HasCurvedHilbertPV γ f x L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

@[simp, grind =] theorem curvedHilbertTruncated_zero_right (γ : ℝ → E) (ε : ℝ) (x : E) :
    curvedHilbertTruncated γ 0 ε x = 0 := by simp [curvedHilbertTruncated_apply]

theorem hasCurvedHilbertPV_zero_right (γ : ℝ → E) (x : E) : HasCurvedHilbertPV γ 0 x 0 := by
  simp [hasCurvedHilbertPV_iff]

@[simp, grind =] theorem curvedHilbertTransform_zero_right (γ : ℝ → E) (x : E) :
    curvedHilbertTransform γ 0 x = 0 :=
  (hasCurvedHilbertPV_zero_right γ x).curvedHilbertTransform_eq

theorem curvedHilbertTruncated_neg (γ : ℝ → E) (f : E → ℂ) (ε : ℝ) (x : E) :
    curvedHilbertTruncated γ (fun y ↦ -f y) ε x = -curvedHilbertTruncated γ f ε x := by
  simp [curvedHilbertTruncated_apply, neg_div, integral_neg]

theorem curvedHilbertTruncated_const_mul (γ : ℝ → E) (c : ℂ) (f : E → ℂ) (ε : ℝ) (x : E) :
    curvedHilbertTruncated γ (fun y ↦ c * f y) ε x = c * curvedHilbertTruncated γ f ε x := by
  simp [curvedHilbertTruncated_apply, mul_div_assoc, integral_const_mul]

theorem curvedHilbertTruncated_add {γ : ℝ → E} {f g : E → ℂ} {ε : ℝ} {x : E}
    (hf : IntegrableOn (fun t : ℝ ↦ f (x - γ t) / (t : ℂ)) {t : ℝ | ε < |t|} volume)
    (hg : IntegrableOn (fun t : ℝ ↦ g (x - γ t) / (t : ℂ)) {t : ℝ | ε < |t|} volume) :
    curvedHilbertTruncated γ (fun y ↦ f y + g y) ε x =
      curvedHilbertTruncated γ f ε x + curvedHilbertTruncated γ g ε x := by
  simp only [curvedHilbertTruncated_apply, add_div]; exact integral_add hf hg

theorem curvedHilbertTruncated_sub {γ : ℝ → E} {f g : E → ℂ} {ε : ℝ} {x : E}
    (hf : IntegrableOn (fun t : ℝ ↦ f (x - γ t) / (t : ℂ)) {t : ℝ | ε < |t|} volume)
    (hg : IntegrableOn (fun t : ℝ ↦ g (x - γ t) / (t : ℂ)) {t : ℝ | ε < |t|} volume) :
    curvedHilbertTruncated γ (fun y ↦ f y - g y) ε x =
      curvedHilbertTruncated γ f ε x - curvedHilbertTruncated γ g ε x := by
  simp only [curvedHilbertTruncated_apply, sub_div]; exact integral_sub hf hg

/-- Translation equivariance of `curvedHilbertTruncated`. -/
theorem curvedHilbertTruncated_translate (γ : ℝ → E) (f : E → ℂ) (a : E) (ε : ℝ) (x : E) :
    curvedHilbertTruncated γ (fun y ↦ f (y + a)) ε x = curvedHilbertTruncated γ f ε (x + a) := by
  simp only [curvedHilbertTruncated_apply, sub_add_eq_add_sub]

/-- Translation equivariance of `curvedHilbertTransform`. -/
theorem curvedHilbertTransform_translate (γ : ℝ → E) (f : E → ℂ) (a x : E) :
    curvedHilbertTransform γ (fun y ↦ f (y + a)) x = curvedHilbertTransform γ f (x + a) := by
  simp only [curvedHilbertTransform_apply, curvedHilbertTruncated_translate]

private lemma measurableSet_abs_gt (ε : ℝ) : MeasurableSet {t : ℝ | ε < |t|} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet

/-- Values of `γ` at `t = 0` do not affect `curvedHilbertTruncated` for any `0 ≤ ε`. -/
theorem curvedHilbertTruncated_congr_of_ne_zero {γ₁ γ₂ : ℝ → E}
    (hγ : ∀ t ≠ 0, γ₁ t = γ₂ t) (f : E → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    curvedHilbertTruncated γ₁ f ε x = curvedHilbertTruncated γ₂ f ε x :=
  setIntegral_congr_fun (measurableSet_abs_gt ε) fun t ht ↦ by
    have ht0 : t ≠ 0 := fun h0 ↦ by simp only [h0, mem_ofPred_eq, abs_zero] at ht; linarith
    rw [hγ t ht0]

/-- Values of `γ` at `t = 0` do not affect `curvedHilbertTransform`. -/
theorem curvedHilbertTransform_congr_of_ne_zero {γ₁ γ₂ : ℝ → E}
    (hγ : ∀ t ≠ 0, γ₁ t = γ₂ t) (f : E → ℂ) (x : E) :
    curvedHilbertTransform γ₁ f x = curvedHilbertTransform γ₂ f x := by
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact curvedHilbertTruncated_congr_of_ne_zero hγ f hε.le x

/-- **One-sided to two-sided reduction**: for `0 ≤ ε` and an integrable truncated integrand,
`curvedHilbertTruncated γ φ ε x` folds onto `(ε, ∞)` as
`∫ t in Ioi ε, (φ (x - γ t) - φ (x - γ (-t))) / t`. -/
theorem curvedHilbertTruncated_eq_setIntegral_Ioi {γ : ℝ → E} {φ : E → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    {x : E} (hint : IntegrableOn (fun t : ℝ ↦ φ (x - γ t) / (t : ℂ)) {t : ℝ | ε < |t|} volume) :
    curvedHilbertTruncated γ φ ε x = ∫ t in Ioi ε, (φ (x - γ t) - φ (x - γ (-t))) / (t : ℂ) := by
  have hset : {t : ℝ | ε < |t|} = Iio (-ε) ∪ Ioi ε := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  have hdisj : Disjoint (Iio (-ε)) (Ioi ε) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 ↦ by linarith [mem_Iio.mp ht1, mem_Ioi.mp ht2]
  have hint_neg : IntegrableOn _ (Iio (-ε)) volume :=
    hint.mono_set fun _ ht ↦ show ε < |_| from lt_abs.mpr (Or.inr (lt_neg.mp (mem_Iio.mp ht)))
  have hint_pos : IntegrableOn _ (Ioi ε) volume :=
    hint.mono_set fun _ ht ↦ show ε < |_| from lt_abs.mpr (Or.inl ht)
  rw [curvedHilbertTruncated_apply, hset,
    setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos]
  let gNeg : ℝ → ℂ := (Iio (-ε)).indicator (fun t : ℝ ↦ φ (x - γ t) / (t : ℂ))
  let gPos : ℝ → ℂ := (Ioi ε).indicator (fun t : ℝ ↦ -(φ (x - γ (-t)) / (t : ℂ)))
  have hpt : ∀ t : ℝ, gNeg (-t) = gPos t := fun t ↦ by
    have hmem : -t ∈ Iio (-ε) ↔ t ∈ Ioi ε := by simp [neg_lt_neg_iff]
    dsimp only [gNeg, gPos]; by_cases ht : t ∈ Ioi ε
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, Complex.ofReal_neg, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hneg_eq : (∫ t in Iio (-ε), φ (x - γ t) / (t : ℂ)) =
      ∫ t in Ioi ε, -(φ (x - γ (-t)) / (t : ℂ)) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self gNeg volume]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hint_pos2 : IntegrableOn (fun t : ℝ ↦ -(φ (x - γ (-t)) / (t : ℂ))) (Ioi ε) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    exact (((integrable_indicator_iff measurableSet_Iio).mpr hint_neg).comp_neg).congr
      (Filter.Eventually.of_forall hpt)
  rw [hneg_eq, add_comm, ← integral_add hint_pos hint_pos2]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- **One-sided branch formula**: if `γ` agrees with `γPos` on `(0, ∞)` and `t ↦ γ (-t)` agrees
with `γNeg` on `(0, ∞)`, then for `0 ≤ ε` the folded `(ε, ∞)` integral along `(γPos, γNeg)` equals
`curvedHilbertTruncated γ φ ε x`. -/
theorem setIntegral_Ioi_branches_eq_curvedHilbertTruncated {γ γPos γNeg : ℝ → E} {φ : E → ℂ}
    (hpos : ∀ t > 0, γ t = γPos t) (hneg : ∀ t > 0, γ (-t) = γNeg t) {ε : ℝ} (hε : 0 ≤ ε) {x : E}
    (hint : IntegrableOn (fun t : ℝ ↦ φ (x - γ t) / (t : ℂ)) {t : ℝ | ε < |t|} volume) :
    (∫ t in Ioi ε, (φ (x - γPos t) - φ (x - γNeg t)) / (t : ℂ)) =
      curvedHilbertTruncated γ φ ε x := by
  rw [curvedHilbertTruncated_eq_setIntegral_Ioi hε hint]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [hpos t (hε.trans_lt ht), hneg t (hε.trans_lt ht)]

end Operator

section LinearEquivariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous-linear-map intertwining for `curvedHilbertTruncated`. -/
theorem curvedHilbertTruncated_comp_continuousLinearMap (L : E →L[ℝ] F)
    (γ : ℝ → E) (f : F → ℂ) (ε : ℝ) (x : E) :
    curvedHilbertTruncated (L ∘ γ) f ε (L x) = curvedHilbertTruncated γ (f ∘ L) ε x := by
  simp only [curvedHilbertTruncated_apply, Function.comp_apply, map_sub]

/-- Continuous-linear-equivalence intertwining for `curvedHilbertTruncated`. -/
theorem curvedHilbertTruncated_comp_continuousLinearEquiv (L : E ≃L[ℝ] F)
    (γ : ℝ → E) (f : F → ℂ) (ε : ℝ) (x : E) :
    curvedHilbertTruncated (L ∘ γ) f ε (L x) = curvedHilbertTruncated γ (f ∘ L) ε x :=
  curvedHilbertTruncated_comp_continuousLinearMap L.toContinuousLinearMap γ f ε x

/-- Principal-value equivalence under a continuous linear equivalence. -/
theorem hasCurvedHilbertPV_comp_continuousLinearEquiv_iff (L : E ≃L[ℝ] F)
    (γ : ℝ → E) (f : F → ℂ) (x : E) (z : ℂ) :
    HasCurvedHilbertPV (L ∘ γ) f (L x) z ↔ HasCurvedHilbertPV γ (f ∘ L) x z := by
  simp only [hasCurvedHilbertPV_iff, curvedHilbertTruncated_comp_continuousLinearEquiv]

/-- Continuous-linear-map intertwining for `curvedHilbertTransform`. -/
theorem curvedHilbertTransform_comp_continuousLinearMap (L : E →L[ℝ] F)
    (γ : ℝ → E) (f : F → ℂ) (x : E) :
    curvedHilbertTransform (L ∘ γ) f (L x) = curvedHilbertTransform γ (f ∘ L) x := by
  simp only [curvedHilbertTransform_apply, curvedHilbertTruncated_comp_continuousLinearMap]

/-- Continuous-linear-equivalence intertwining for `curvedHilbertTransform`. -/
theorem curvedHilbertTransform_comp_continuousLinearEquiv (L : E ≃L[ℝ] F)
    (γ : ℝ → E) (f : F → ℂ) (x : E) :
    curvedHilbertTransform (L ∘ γ) f (L x) = curvedHilbertTransform γ (f ∘ L) x :=
  curvedHilbertTransform_comp_continuousLinearMap L.toContinuousLinearMap γ f x

end LinearEquivariance

/-! ### 3. Base Case 1: Vanishing Along Even Curves -/

section EvenCurve

variable {E : Type*} [AddCommGroup E]

private lemma setIntegral_odd_symm_eq_zero {S : Set ℝ} (hSm : MeasurableSet S)
    (hS_symm : ∀ t : ℝ, -t ∈ S ↔ t ∈ S) {g : ℝ → ℂ} (hg_odd : ∀ t : ℝ, g (-t) = -g t) :
    (∫ t in S, g t) = 0 := by
  rw [← integral_indicator hSm]; let h : ℝ → ℂ := S.indicator g
  refine CharZero.eq_neg_self_iff.mp ?_
  calc (∫ t : ℝ, h t) = ∫ t : ℝ, h (-t) := (integral_neg_eq_self h volume).symm
    _ = ∫ t : ℝ, -(h t) := integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [h]; by_cases ht : t ∈ S
        · rw [indicator_of_mem ((hS_symm t).mpr ht), indicator_of_mem ht, hg_odd]
        · rw [indicator_of_notMem (mt (hS_symm t).mp ht), indicator_of_notMem ht, neg_zero])
    _ = -(∫ t : ℝ, h t) := integral_neg h

/-- **Base case 1 (truncation)**: along any even curve `γ (-t) = γ t`, every `ε`-truncated curved
Hilbert integral vanishes identically. -/
theorem curvedHilbertTruncated_of_even {γ : ℝ → E} (heven : ∀ t : ℝ, γ (-t) = γ t)
    (f : E → ℂ) (ε : ℝ) (x : E) : curvedHilbertTruncated γ f ε x = 0 :=
  setIntegral_odd_symm_eq_zero (measurableSet_abs_gt ε) (fun _ ↦ by simp [abs_neg]) fun t ↦ by
    rw [heven t, Complex.ofReal_neg, div_neg]

/-- Along any even curve `γ (-t) = γ t`, the principal value exists everywhere and equals `0`. -/
theorem hasCurvedHilbertPV_of_even {γ : ℝ → E} (heven : ∀ t : ℝ, γ (-t) = γ t)
    (f : E → ℂ) (x : E) : HasCurvedHilbertPV γ f x 0 := by
  rw [hasCurvedHilbertPV_iff]; simp_rw [curvedHilbertTruncated_of_even heven]
  exact tendsto_const_nhds

/-- **Base case 1 (principal value)**: along any even curve `γ (-t) = γ t`, the curved Hilbert
transform vanishes identically. -/
theorem curvedHilbertTransform_of_even {γ : ℝ → E} (heven : ∀ t : ℝ, γ (-t) = γ t)
    (f : E → ℂ) (x : E) : curvedHilbertTransform γ f x = 0 :=
  (hasCurvedHilbertPV_of_even heven f x).curvedHilbertTransform_eq

end EvenCurve

/-! ### 4. Pointwise Convergence and Subtracted Representation on Schwartz Functions -/

section SchwartzPV

private lemma integrableOn_inv_sq_abs_ge_one :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) {t : ℝ | 1 ≤ |t|} volume := by
  have hpos_Ioi : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
      (fun t ht ↦ by dsimp only; rw [Real.rpow_neg (zero_lt_one.trans ht).le, Real.rpow_two])
      measurableSet_Ioi
  have hpos : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Ici 1) volume :=
    (hpos_Ioi.union (by simp [IntegrableOn] : IntegrableOn _ ({1} : Set ℝ) volume)).mono_set
      fun _ ht ↦ (lt_or_eq_of_le ht).imp id Eq.symm
  have hneg : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Iic (-1)) volume := by
    rw [← integrable_indicator_iff measurableSet_Iic]
    refine (((integrable_indicator_iff measurableSet_Ici).mpr hpos).comp_neg).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hmem : -t ∈ Ici (1 : ℝ) ↔ t ∈ Iic (-1 : ℝ) :=
      ⟨fun h ↦ mem_Iic.mpr (by linarith [mem_Ici.mp h]),
        fun h ↦ mem_Ici.mpr (by linarith [mem_Iic.mp h])⟩
    by_cases ht : t ∈ Iic (-1 : ℝ) <;>
      simp [ht, hmem.mpr, mt hmem.mp, indicator_of_mem, indicator_of_notMem]
  exact (hneg.union hpos).mono_set fun t (ht : 1 ≤ |t|) ↦
    (le_abs.mp ht).elim Or.inr fun h ↦ Or.inl (mem_Iic.mpr (by linarith))

private lemma integrableOn_abs_rpow_sub_one_abs_lt_one {α₀ : ℝ} (hα₀ : 0 < α₀) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ (α₀ - 1)) {t : ℝ | |t| < 1} volume := by
  have hpos : IntegrableOn (fun t : ℝ ↦ |t| ^ (α₀ - 1)) (Ioc (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := α₀ - 1) (a := (0 : ℝ)) (b := 1)
        (by linarith))).congr_fun (fun _ ht ↦ by dsimp only; rw [abs_of_pos ht.1]) measurableSet_Ioc
  have hneg : IntegrableOn (fun t : ℝ ↦ |t| ^ (α₀ - 1)) (Ico (-1 : ℝ) 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ico]
    refine (((integrable_indicator_iff measurableSet_Ioc).mpr hpos).comp_neg).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hmem : -t ∈ Ioc (0 : ℝ) 1 ↔ t ∈ Ico (-1 : ℝ) 0 := by
      simp only [mem_Ioc, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases ht : t ∈ Ico (-1 : ℝ) 0
    · simp only [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, abs_neg]
    · simp only [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  refine ((hneg.union hpos).union
    (by simp [IntegrableOn] : IntegrableOn _ ({0} : Set ℝ) volume)).mono_set fun t ht ↦ ?_
  rw [mem_ofPred_eq, abs_lt] at ht
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  exacts [Or.inl (Or.inl ⟨ht.1.le, hlt⟩), Or.inr rfl, Or.inl (Or.inr ⟨hgt, ht.2.le⟩)]

private lemma schwartz_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E, ℂ)) (x y : E) : ‖f x - f y‖ ≤ SchwartzMap.seminorm ℝ 0 1 f * ‖x - y‖ := by
  have hdiff : Differentiable ℝ (f : E → ℂ) := (f.smooth (⊤ : ℕ∞)).differentiable (by simp)
  have hbound : ∀ z : E, ‖fderiv ℝ (f : E → ℂ) z‖ ≤ SchwartzMap.seminorm ℝ 0 1 f := fun z ↦ by
    rw [← norm_iteratedFDeriv_one]; exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 z
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z) (fun z _ ↦ hbound z)
    convex_univ (mem_univ y) (mem_univ x)

private lemma norm_homogeneousCurve_le_near {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) {t : ℝ}
    (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) : ‖γ t‖ ≤ (d : ℝ) * |t| ^ α ⟨0, hd⟩ := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hsq : ‖γ t‖ ^ 2 ≤ ((d : ℝ) * |t| ^ α ⟨0, hd⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∑ i : Fin d, ‖γ t i‖ ^ 2 ≤ ∑ _i : Fin d, (|t| ^ α ⟨0, hd⟩) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, (hγ.2.2 i).abs_eq_rpow ht0]
        exact pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht0) ht1
            (hγ.2.1.monotone (Fin.zero_le i))) 2
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    calc ∑ i : Fin d, ‖γ t i‖ ^ 2 ≤ ∑ _i : Fin d, (|t| ^ α ⟨0, hd⟩) ^ 2 := hle
      _ = (d : ℝ) * (|t| ^ α ⟨0, hd⟩) ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * (|t| ^ α ⟨0, hd⟩) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = ((d : ℝ) * |t| ^ α ⟨0, hd⟩) ^ 2 := (mul_pow _ _ _).symm
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by linarith)

private lemma integrableOn_curvedHilbert_schwartz_far {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦ (f (x - γ t) : ℂ) / (t : ℂ)) {t : ℝ | 1 ≤ |t|} volume := by
  let i₀ : Fin d := ⟨0, hd⟩; let k : ℕ := ⌈1 / α i₀⌉₊
  have hk : 1 ≤ (k : ℝ) * α i₀ := (div_le_iff₀ (hγ.1 i₀)).mp (Nat.le_ceil _)
  let S : ℝ := ((Finset.Iic (k, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  let C : ℝ := (1 + ‖x‖) ^ k * (2 ^ k * S)
  have hmeas : Measurable (fun t : ℝ ↦ (f (x - γ t) : ℂ) / (t : ℂ)) :=
    (f.continuous.measurable.comp (measurable_const.sub hγ.measurable)).div
      Complex.measurable_ofReal
  refine (integrableOn_inv_sq_abs_ge_one.const_mul C).mono' hmeas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
    with t (ht : 1 ≤ |t|)
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ht
  have hcoord : |t| ^ α i₀ ≤ ‖γ t‖ := by
    rw [← (hγ.2.2 i₀).abs_eq_rpow (abs_pos.mp ht_pos), ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (γ t) i₀
  have htri : 1 + ‖γ t‖ ≤ (1 + ‖x‖) * (1 + ‖x - γ t‖) := by
    have h1 : ‖γ t‖ ≤ ‖x‖ + ‖x - γ t‖ := by simpa [sub_sub_cancel] using norm_sub_le x (x - γ t)
    nlinarith [norm_nonneg x, norm_nonneg (x - γ t)]
  have ht_le : |t| ≤ (1 + ‖x‖) ^ k * (1 + ‖x - γ t‖) ^ k := by
    calc |t| = |t| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |t| ^ ((k : ℝ) * α i₀) := Real.rpow_le_rpow_of_exponent_le ht hk
      _ = (|t| ^ α i₀) ^ k := by rw [mul_comm, Real.rpow_mul ht_pos.le, Real.rpow_natCast]
      _ ≤ ((1 + ‖x‖) * (1 + ‖x - γ t‖)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (1 + ‖x‖) ^ k * (1 + ‖x - γ t‖) ^ k := mul_pow _ _ _
  have hdecay : (1 + ‖x - γ t‖) ^ k * ‖f (x - γ t)‖ ≤ 2 ^ k * S := by
    simpa [S] using f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl (x - γ t)
  have hprod : |t| * ‖f (x - γ t)‖ ≤ C :=
    (mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdecay (by positivity)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ ht_pos]
  calc ‖f (x - γ t)‖ ≤ C / |t| := (le_div_iff₀ ht_pos).mpr (by linarith)
    _ = C * (t ^ 2)⁻¹ * |t| := by rw [← sq_abs]; field_simp [ht_pos.ne']

private lemma integrableOn_curvedHilbert_schwartz_sub_near {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦ ((f (x - γ t) : ℂ) - f x) / (t : ℂ))
      {t : ℝ | |t| < 1} volume := by
  let i₀ : Fin d := ⟨0, hd⟩
  let L : ℝ := SchwartzMap.seminorm ℝ 0 1 f * (d : ℝ)
  have hL_nn : 0 ≤ SchwartzMap.seminorm ℝ 0 1 f := apply_nonneg (SchwartzMap.seminorm ℝ 0 1) f
  have hmeas : Measurable (fun t : ℝ ↦ ((f (x - γ t) : ℂ) - f x) / (t : ℂ)) :=
    ((f.continuous.measurable.comp (measurable_const.sub hγ.measurable)).sub
      measurable_const).div Complex.measurable_ofReal
  refine ((integrableOn_abs_rpow_sub_one_abs_lt_one (hγ.1 i₀)).const_mul L).mono'
    hmeas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (isOpen_lt continuous_abs continuous_const).measurableSet]
    with t (ht : |t| < 1)
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Complex.ofReal_zero, div_zero, norm_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hL_nn (Nat.cast_nonneg d)) (Real.rpow_nonneg le_rfl _)
  · have ht_pos : 0 < |t| := abs_pos.mpr ht0
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc ‖(f (x - γ t) : ℂ) - f x‖ / |t|
        ≤ (SchwartzMap.seminorm ℝ 0 1 f * ‖(x - γ t) - x‖) / |t| := by
          gcongr; exact schwartz_norm_sub_le f (x - γ t) x
      _ ≤ (SchwartzMap.seminorm ℝ 0 1 f * ((d : ℝ) * |t| ^ α i₀)) / |t| := by
          rw [sub_sub_cancel_left, norm_neg]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_homogeneousCurve_le_near hd hγ ht0 ht.le) hL_nn)
            ht_pos.le
      _ = L * |t| ^ (α i₀ - 1) := by rw [Real.rpow_sub ht_pos, Real.rpow_one]; dsimp [L]; ring

/-- For `0 < d`, any homogeneous curve `γ`, any Schwartz function `f`, and `0 < ε`, the truncated
curved Hilbert integrand `t ↦ f(x - γ(t)) / t` is Lebesgue integrable on `{|t| > ε}`. -/
theorem integrableOn_curvedHilbert_schwartz {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦ (f (x - γ t) : ℂ) / (t : ℂ)) {t : ℝ | ε < |t|} volume := by
  have hmeas : Measurable (fun t : ℝ ↦ (f (x - γ t) : ℂ) / (t : ℂ)) :=
    (f.continuous.measurable.comp (measurable_const.sub hγ.measurable)).div
      Complex.measurable_ofReal
  have hm_ann : MeasurableSet {t : ℝ | ε < |t| ∧ |t| < 1} :=
    (measurableSet_abs_gt ε).inter (isOpen_lt continuous_abs continuous_const).measurableSet
  let _ : Fact (volume {t : ℝ | ε < |t| ∧ |t| < 1} < (∞ : ℝ≥0∞)) :=
    ⟨lt_of_le_of_lt (measure_mono fun _ ht ↦ abs_lt.mp ht.2) measure_Ioo_lt_top⟩
  have hann : IntegrableOn (fun t : ℝ ↦ (f (x - γ t) : ℂ) / (t : ℂ))
      {t : ℝ | ε < |t| ∧ |t| < 1} volume := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable.restrict
      (SchwartzMap.seminorm ℝ 0 0 f / ε) ?_
    filter_upwards [ae_restrict_mem hm_ann] with t ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (f.norm_le_seminorm ℝ _) (hε.trans ht.1).le).trans
      (div_le_div_of_nonneg_left (apply_nonneg _ _) hε ht.1.le)
  exact (hann.union (integrableOn_curvedHilbert_schwartz_far hd hγ f x)).mono_set
    fun _ ht ↦ (lt_or_ge _ 1).imp (fun h ↦ ⟨ht, h⟩) id

/-- **Pointwise convergence and subtracted representation on Schwartz functions**: for `0 < d`,
every homogeneous curve `γ`, and every `f ∈ 𝓢(ℝ^d, ℂ)`, the principal value `(H_γ f)(x)` exists at
every `x ∈ ℝ^d` and equals
`∫_{|t| < 1} (f(x - γ(t)) - f(x)) \frac{dt}{t} + ∫_{|t| ≥ 1} f(x - γ(t)) \frac{dt}{t}`. -/
theorem hasCurvedHilbertPV_schwartz {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    HasCurvedHilbertPV γ f x
      ((∫ t in {t : ℝ | |t| < 1}, ((f (x - γ t) : ℂ) - f x) / (t : ℂ)) +
        ∫ t in {t : ℝ | 1 ≤ |t|}, (f (x - γ t) : ℂ) / (t : ℂ)) := by
  rw [hasCurvedHilbertPV_iff]
  let gNear : ℝ → ℂ := fun t ↦ ((f (x - γ t) : ℂ) - f x) / (t : ℂ)
  let gFar : ℝ → ℂ := fun t ↦ (f (x - γ t) : ℂ) / (t : ℂ)
  have hgNear := integrableOn_curvedHilbert_schwartz_sub_near hd hγ f x
  have hgFar := integrableOn_curvedHilbert_schwartz_far hd hγ f x
  have hlim : Tendsto
      (fun ε : ℝ ↦ ∫ t in {t : ℝ | |t| < 1}, ({t : ℝ | ε < |t|}).indicator gNear t)
      (𝓝[>] 0) (𝓝 (∫ t in {t : ℝ | |t| < 1}, gNear t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖gNear t‖)
      (Filter.Eventually.of_forall fun ε ↦
        hgNear.aestronglyMeasurable.indicator (measurableSet_abs_gt ε))
      (Filter.Eventually.of_forall fun _ ↦
        Filter.Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _) hgNear.norm ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with t ht0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr ht0)] with ε hε
    exact (indicator_of_mem (show t ∈ {t : ℝ | ε < |t|} from hε.2) gNear).symm
  refine (hlim.add tendsto_const_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hset : {t : ℝ | ε < |t|} = {t : ℝ | ε < |t| ∧ |t| < 1} ∪ {t : ℝ | 1 ≤ |t|} := by
    ext t; simp only [mem_ofPred_eq, mem_union]
    exact ⟨fun h ↦ (lt_or_ge |t| 1).imp (fun h1 ↦ ⟨h, h1⟩) id,
      fun h ↦ h.elim And.left fun h1 ↦ hε.2.trans_le h1⟩
  have hdisj : Disjoint {t : ℝ | ε < |t| ∧ |t| < 1} {t : ℝ | 1 ≤ |t|} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hm_far : MeasurableSet {t : ℝ | 1 ≤ |t|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hm_ann : MeasurableSet {t : ℝ | ε < |t| ∧ |t| < 1} :=
    (measurableSet_abs_gt ε).inter (isOpen_lt continuous_abs continuous_const).measurableSet
  have hint_ann : IntegrableOn gFar {t : ℝ | ε < |t| ∧ |t| < 1} volume :=
    (integrableOn_curvedHilbert_schwartz hd hγ f hε.1 x).mono_set fun _ ht ↦ ht.1
  have hint_const : IntegrableOn (fun t : ℝ ↦ (f x : ℂ) / (t : ℂ))
      {t : ℝ | ε < |t| ∧ |t| < 1} volume := by
    let _ : Fact (volume {t : ℝ | ε < |t| ∧ |t| < 1} < (∞ : ℝ≥0∞)) :=
      ⟨lt_of_le_of_lt (measure_mono fun _ ht ↦ abs_lt.mp ht.2) measure_Ioo_lt_top⟩
    refine Integrable.of_bound
      ((measurable_const.div Complex.measurable_ofReal).aestronglyMeasurable.restrict)
      (‖f x‖ / ε) ?_
    filter_upwards [ae_restrict_mem hm_ann] with t ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hε.1 ht.1.le
  have hzero_const : (∫ t in {t : ℝ | ε < |t| ∧ |t| < 1}, (f x : ℂ) / (t : ℂ)) = 0 :=
    setIntegral_odd_symm_eq_zero hm_ann (fun _ ↦ by simp [abs_neg]) fun _ ↦ by
      rw [Complex.ofReal_neg, div_neg]
  conv_rhs => rw [curvedHilbertTruncated_apply, hset, setIntegral_union hdisj hm_far hint_ann hgFar]
  congr 1
  rw [setIntegral_indicator (measurableSet_abs_gt ε),
    show {t : ℝ | |t| < 1} ∩ {t : ℝ | ε < |t|} = {t : ℝ | ε < |t| ∧ |t| < 1} by ext; exact and_comm,
    show (∫ t in {t : ℝ | ε < |t| ∧ |t| < 1}, gNear t) =
      (∫ t in {t : ℝ | ε < |t| ∧ |t| < 1}, gFar t) -
        ∫ t in {t : ℝ | ε < |t| ∧ |t| < 1}, (f x : ℂ) / (t : ℂ) by
      rw [← integral_sub hint_ann hint_const]
      exact setIntegral_congr_fun hm_ann fun _ _ ↦ sub_div _ _ _,
    hzero_const, sub_zero]

/-- Subtracted integral formula for `curvedHilbertTransform γ f x` on Schwartz functions. -/
theorem curvedHilbertTransform_schwartz_eq {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    curvedHilbertTransform γ f x =
      (∫ t in {t : ℝ | |t| < 1}, ((f (x - γ t) : ℂ) - f x) / (t : ℂ)) +
        ∫ t in {t : ℝ | 1 ≤ |t|}, (f (x - γ t) : ℂ) / (t : ℂ) :=
  (hasCurvedHilbertPV_schwartz hd hγ f x).curvedHilbertTransform_eq

/-- Every Schwartz function has principal value equal to `curvedHilbertTransform γ f x`. -/
theorem hasCurvedHilbertPV_curvedHilbertTransform_schwartz {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    HasCurvedHilbertPV γ f x (curvedHilbertTransform γ f x) := by
  rw [curvedHilbertTransform_schwartz_eq hd hγ f x]; exact hasCurvedHilbertPV_schwartz hd hγ f x

/-- Additivity of `curvedHilbertTransform` on Schwartz functions. -/
theorem curvedHilbertTransform_schwartz_add {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    curvedHilbertTransform γ ((f + g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : _) x =
      curvedHilbertTransform γ f x + curvedHilbertTransform γ g x := by
  refine HasCurvedHilbertPV.curvedHilbertTransform_eq (hasCurvedHilbertPV_iff _ _ _ _ |>.mpr ?_)
  refine (((hasCurvedHilbertPV_iff _ _ _ _).mp
    (hasCurvedHilbertPV_curvedHilbertTransform_schwartz hd hγ f x)).add
    ((hasCurvedHilbertPV_iff _ _ _ _).mp
      (hasCurvedHilbertPV_curvedHilbertTransform_schwartz hd hγ g x))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (curvedHilbertTruncated_add (integrableOn_curvedHilbert_schwartz hd hγ f hε x)
    (integrableOn_curvedHilbert_schwartz hd hγ g hε x)).symm

/-- Complex scalar linearity of `curvedHilbertTransform` on Schwartz functions. -/
theorem curvedHilbertTransform_schwartz_smul {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (c : ℂ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    curvedHilbertTransform γ ((c • f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : _) x =
      c * curvedHilbertTransform γ f x := by
  refine HasCurvedHilbertPV.curvedHilbertTransform_eq (hasCurvedHilbertPV_iff _ _ _ _ |>.mpr ?_)
  refine (((hasCurvedHilbertPV_iff _ _ _ _).mp
    (hasCurvedHilbertPV_curvedHilbertTransform_schwartz hd hγ f x)).const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  exact (curvedHilbertTruncated_const_mul γ c f ε x).symm

end SchwartzPV

/-! ### 5. Base Case 2: One-Dimensional Odd Power Curves ($1 < q < \infty$) -/

section OneDimOddPower

private noncomputable def fin1Iso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; fin_cases i; simp
  right_inv t := by simp
  norm_map' x := by change ‖x 0‖ = ‖x‖; rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma fin1Iso_apply (x : EuclideanSpace ℝ (Fin 1)) : fin1Iso x = x 0 := rfl

private lemma fin1Iso_symm_apply (t : ℝ) : fin1Iso.symm t = EuclideanSpace.single 0 t := rfl

/-- Change-of-variables reduction for `d = 1` odd power curves (`u = oddRpow α₀ t`, `du / u =
α₀ dt / t`): for every `0 < α₀`, `0 < ε`, and `f ∈ 𝓢(ℝ^1, ℂ)`,
`curvedHilbertTruncated (single 0 ∘ oddRpow α₀) f ε x =
α₀⁻¹ * curvedHilbertTruncated (single 0) f (ε ^ α₀) x`. -/
theorem curvedHilbertTruncated_single_oddRpow_eq {α₀ : ℝ} (hα₀ : 0 < α₀)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 1)) :
    curvedHilbertTruncated (fun t ↦ EuclideanSpace.single (0 : Fin 1) (oddRpow α₀ t)) f ε x =
      (α₀⁻¹ : ℂ) * curvedHilbertTruncated (fun t ↦ EuclideanSpace.single (0 : Fin 1) t) f
        (ε ^ α₀) x := by
  have hεα : 0 < ε ^ α₀ := Real.rpow_pos_of_pos hε α₀
  rw [curvedHilbertTruncated_eq_setIntegral_Ioi hε.le
      (integrableOn_curvedHilbert_schwartz zero_lt_one (isHomogeneousCurve_single_oddRpow hα₀)
        f hε x),
    curvedHilbertTruncated_eq_setIntegral_Ioi hεα.le
      (integrableOn_curvedHilbert_schwartz zero_lt_one isHomogeneousCurve_single_id f hεα x)]
  let φ : ℝ → ℝ := fun u ↦ u ^ α₀⁻¹
  have hφ_img : φ '' Ioi (ε ^ α₀) = Ioi ε := by
    ext t; simp only [mem_image, mem_Ioi, φ]
    refine ⟨?_, fun ht ↦ ⟨t ^ α₀, Real.rpow_lt_rpow hε.le ht hα₀, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      have hlt := Real.rpow_lt_rpow hεα.le hu (inv_pos.mpr hα₀)
      rwa [← Real.rpow_mul hε.le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one] at hlt
    · rw [← Real.rpow_mul (hε.trans ht).le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
  have hφ_inj : InjOn φ (Ioi (ε ^ α₀)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hpow := congrArg (· ^ α₀) heq; dsimp only [φ] at hpow
    rwa [← Real.rpow_mul (hεα.trans hu₁).le, ← Real.rpow_mul (hεα.trans hu₂).le,
      inv_mul_cancel₀ hα₀.ne', Real.rpow_one, Real.rpow_one] at hpow
  have hφ_deriv : ∀ u ∈ Ioi (ε ^ α₀),
      HasDerivWithinAt φ (α₀⁻¹ * u ^ (α₀⁻¹ - 1)) (Ioi (ε ^ α₀)) u := fun u hu ↦
    (Real.hasDerivAt_rpow_const (p := α₀⁻¹) (Or.inl (hεα.trans hu).ne')).hasDerivWithinAt
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := hεα.trans hu
  have hφu_pos : 0 < φ u := Real.rpow_pos_of_pos hu0 α₀⁻¹
  have hcomp : (φ u) ^ α₀ = u := by
    dsimp [φ]; rw [← Real.rpow_mul hu0.le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
  have hga_pos : oddRpow α₀ (φ u) = u := by rw [oddRpow_of_pos α₀ hφu_pos, hcomp]
  have hga_neg : oddRpow α₀ (-φ u) = -u := by
    rw [oddRpow_of_neg α₀ (neg_lt_zero.mpr hφu_pos), neg_neg, hcomp]
  have hjac : |α₀⁻¹ * u ^ (α₀⁻¹ - 1)| = α₀⁻¹ * (u ^ α₀⁻¹ / u) := by
    rw [abs_of_pos (mul_pos (inv_pos.mpr hα₀) (Real.rpow_pos_of_pos hu0 _)),
      Real.rpow_sub hu0, Real.rpow_one]
  rw [hga_pos, hga_neg, hjac, Complex.real_smul]; push_cast
  have hpow_ne : ((u ^ α₀⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu0 _).ne'
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  dsimp only [φ]; field_simp [hpow_ne, hu_ne]

/-- **Scaling identity for 1D odd power curves**: for `0 < α₀`, the curved Hilbert transform along
`t ↦ single 0 (oddRpow α₀ t)` equals `α₀⁻¹` times the linear Hilbert transform along
`t ↦ single 0 t`. -/
theorem curvedHilbertTransform_single_oddRpow_eq {α₀ : ℝ} (hα₀ : 0 < α₀)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x : EuclideanSpace ℝ (Fin 1)) :
    curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) (oddRpow α₀ t)) f x =
      (α₀⁻¹ : ℂ) * curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) t) f x := by
  refine HasCurvedHilbertPV.curvedHilbertTransform_eq (hasCurvedHilbertPV_iff _ _ _ _ |>.mpr ?_)
  have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ α₀) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa [Real.zero_rpow hα₀.ne'] using
          (Real.continuousAt_rpow_const 0 α₀ (Or.inr hα₀.le)).tendsto :
        Tendsto (fun ε : ℝ ↦ ε ^ α₀) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact Real.rpow_pos_of_pos hε α₀)
  refine ((((hasCurvedHilbertPV_iff _ _ _ _).mp
    (hasCurvedHilbertPV_curvedHilbertTransform_schwartz zero_lt_one
      isHomogeneousCurve_single_id f x)).comp hrpow).const_mul (α₀⁻¹ : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (curvedHilbertTruncated_single_oddRpow_eq hα₀ f hε x).symm

private noncomputable def hilbertAnnulusKernel (k : ℕ) (t : ℝ) : ℝ :=
  if ((k : ℝ) + 1)⁻¹ < |t| ∧ |t| < (k : ℝ) + 1 then t⁻¹ else 0

private lemma hilbertAnnulusKernel_neg (k : ℕ) (t : ℝ) :
    hilbertAnnulusKernel k (-t) = -hilbertAnnulusKernel k t := by
  simp only [hilbertAnnulusKernel, abs_neg, inv_neg]; split_ifs <;> simp

private lemma integrable_hilbertAnnulusKernel (k : ℕ) :
    Integrable (hilbertAnnulusKernel k) volume := by
  let R : ℝ := (k : ℝ) + 1
  have hR : 0 < R := by positivity
  have hm : Measurable (hilbertAnnulusKernel k) :=
    Measurable.ite ((measurableSet_abs_gt R⁻¹).inter
      (isOpen_lt continuous_abs continuous_const).measurableSet) measurable_id.inv measurable_const
  have hsupp : IntegrableOn (hilbertAnnulusKernel k) (Icc (-R) R) volume := by
    refine Integrable.of_bound hm.aestronglyMeasurable.restrict R ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    rw [Real.norm_eq_abs]; dsimp only [hilbertAnnulusKernel]
    split_ifs with h
    · rw [abs_inv]; exact (inv_anti₀ (inv_pos.mpr hR) h.1.le).trans (inv_inv R).le
    · rw [abs_zero]; exact hR.le
  refine ((integrable_indicator_iff measurableSet_Icc).mpr hsupp).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc (-R) R
  · simp [ht]
  · rw [indicator_of_notMem ht]
    have hge : R ≤ |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      exact ht.elim (fun h ↦ by rw [abs_of_neg (by linarith)]; linarith)
        fun h ↦ by rw [abs_of_pos (by linarith)]; linarith
    dsimp [hilbertAnnulusKernel, R] at hge ⊢
    split_ifs with h; exacts [absurd h.2 (not_lt.mpr hge), rfl]

private lemma integral_sin_mul_div_interval (a b ω : ℝ) :
    (∫ t in a..b, Real.sin (ω * t) / t) =
      Real.sineIntegral (ω * b) - Real.sineIntegral (ω * a) := by
  have hint_sinc : ∀ c d : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ ω * Real.sinc (ω * t)) volume c d := fun c d ↦
    (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable c d
  have hae_eq : ∀ c d : ℝ,
      (∫ t in c..d, Real.sin (ω * t) / t) = ∫ t in c..d, ω * Real.sinc (ω * t) := fun _ _ ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 _
    by_cases hω : ω = 0; · simp [hω]
    rw [Real.sinc_of_ne_zero (mul_ne_zero hω ht0)]; field_simp [hω]
  have h0 : ∀ R : ℝ, (∫ t in (0 : ℝ)..R, ω * Real.sinc (ω * t)) = Real.sineIntegral (ω * R) :=
    fun R ↦ by
      rw [← hae_eq 0 R, Real.sineIntegral_eq_integral_sin_div]
      by_cases hω : ω = 0; · simp [hω]
      have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := R)
        (fun v : ℝ ↦ Real.sin v / v) hω
      simp only [mul_zero, smul_eq_mul] at hsub
      rw [show ∫ v in (0 : ℝ)..(ω * R), Real.sin v / v =
          ω * ∫ t in (0 : ℝ)..R, Real.sin (ω * t) / (ω * t) by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hω, one_mul], ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        by_cases ht : t = 0 <;> [simp [ht]; field_simp [hω, ht]]
  rw [hae_eq a b]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hint_sinc 0 a) (hint_sinc a b),
    h0 a, h0 b]

private lemma fourier_hilbertAnnulusKernel (k : ℕ) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (hilbertAnnulusKernel k t : ℂ)) ξ = (-2 * Complex.I) *
      ((Real.sineIntegral (2 * π * ξ * ((k : ℝ) + 1)) -
        Real.sineIntegral (2 * π * ξ * ((k : ℝ) + 1)⁻¹) : ℝ) : ℂ) := by
  let R : ℝ := (k : ℝ) + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hRinv_le : R⁻¹ ≤ R := (inv_le_one_of_one_le₀ hR).trans hR
  have hK_int := integrable_hilbertAnnulusKernel k; rw [Real.fourier_eq']
  let F : ℝ → ℂ := fun t ↦
    Complex.exp (↑(-2 * π * (t * ξ)) * Complex.I) * (hilbertAnnulusKernel k t : ℂ)
  rw [show (fun t : ℝ ↦ Complex.exp (↑(-2 * π * inner ℝ t ξ) * Complex.I) •
      (hilbertAnnulusKernel k t : ℂ)) = F from
    funext fun _ ↦ by simp [F, RCLike.inner_apply, mul_comm]]
  have hF_int : Integrable F volume :=
    hK_int.norm.mono' (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [F]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  let gSin : ℝ → ℝ := fun t ↦ Real.sin (2 * π * ξ * t) * hilbertAnnulusKernel k t
  have hgSin_int : Integrable gSin volume :=
    hK_int.norm.mono' ((Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable.mul
      hK_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [gSin]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
  have hpt : ∀ t : ℝ, F t + F (-t) = (-2 * Complex.I) * ((gSin t : ℝ) : ℂ) := fun t ↦ by
    let θ : ℝ := 2 * π * ξ * t
    have h1 : (-2 * π * (t * ξ) : ℝ) = -θ := by dsimp [θ]; ring
    have h2 : (-2 * π * (-t * ξ) : ℝ) = θ := by dsimp [θ]; ring
    have hsin : Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
        (-2 * Complex.I) * Complex.sin (θ : ℂ) := by
      rw [Complex.sin]; field_simp [mul_ne_zero (two_ne_zero' ℂ) Complex.I_ne_zero]
      simp only [Complex.I_sq]; ring
    dsimp only [F, gSin]
    rw [h1, h2, hilbertAnnulusKernel_neg, Complex.ofReal_neg, Complex.ofReal_neg]
    calc Complex.exp (-(θ : ℂ) * Complex.I) * (hilbertAnnulusKernel k t : ℂ) +
          Complex.exp ((θ : ℂ) * Complex.I) * -(hilbertAnnulusKernel k t : ℂ)
        = (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
            (hilbertAnnulusKernel k t : ℂ) := by ring
      _ = (-2 * Complex.I) * ((Real.sin θ * hilbertAnnulusKernel k t : ℝ) : ℂ) := by
          rw [hsin, ← Complex.ofReal_sin, Complex.ofReal_mul]; ring
  have hF_eval : ∫ t : ℝ, F t = (-Complex.I) * ((∫ t : ℝ, gSin t : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    have hsum : (2 : ℂ) * ∫ t : ℝ, F t = (-2 * Complex.I) * ((∫ t : ℝ, gSin t : ℝ) : ℂ) := by
      calc (2 : ℂ) * ∫ t : ℝ, F t = (∫ t : ℝ, F t) + ∫ t : ℝ, F (-t) := by
            rw [two_mul]; congr 1; exact (integral_neg_eq_self F volume).symm
        _ = (-2 * Complex.I) * ((∫ t : ℝ, gSin t : ℝ) : ℂ) := by
            rw [← integral_add hF_int hF_int.comp_neg,
              integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
              show ∫ a : ℝ, ((gSin a : ℝ) : ℂ) = ↑(∫ t : ℝ, gSin t) from
                Complex.ofRealCLM.integral_comp_comm hgSin_int]
    linear_combination hsum
  have hgSin_even : ∀ t : ℝ, gSin (-t) = gSin t := fun t ↦ by
    dsimp only [gSin]; rw [show 2 * π * ξ * (-t) = -(2 * π * ξ * t) by ring, Real.sin_neg,
      hilbertAnnulusKernel_neg, neg_mul_neg]
  have hsplit : ∫ t : ℝ, gSin t = 2 * ∫ t in Ioi (0 : ℝ), gSin t := by
    have hadd := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hgSin_int
    rw [Set.compl_Ioi] at hadd
    have hIic : ∫ t in Iic (0 : ℝ), gSin t = ∫ t in Ioi (0 : ℝ), gSin t := by
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self ((Iio (0 : ℝ)).indicator gSin) volume]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · have ht0 : 0 < t := ht
        rw [indicator_of_mem (show -t ∈ Iio (0 : ℝ) from neg_lt_zero.mpr ht0),
          indicator_of_mem ht, hgSin_even]
      · rw [indicator_of_notMem (fun hmem : -t ∈ Iio (0 : ℝ) ↦ ht (neg_lt_zero.mp hmem)),
          indicator_of_notMem ht]
    rw [← hadd, hIic, two_mul]
  have hIoi_eq : ∫ t in Ioi (0 : ℝ), gSin t = ∫ t in R⁻¹..R, Real.sin (2 * π * ξ * t) / t := by
    rw [intervalIntegral.integral_of_le hRinv_le, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton R)] with t htR
    by_cases ht0 : t ∈ Ioi (0 : ℝ)
    · have ht_pos : 0 < t := ht0
      rw [indicator_of_mem ht0]; dsimp only [gSin, hilbertAnnulusKernel, R] at htR ⊢
      rw [abs_of_pos ht_pos]; split_ifs with h1
      · rw [indicator_of_mem (⟨h1.1, h1.2.le⟩ : t ∈ Ioc ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 1)),
          div_eq_mul_inv]
      · rw [mul_zero, indicator_of_notMem
          (fun hmem : t ∈ Ioc ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 1) ↦
            h1 ⟨hmem.1, lt_of_le_of_ne hmem.2 htR⟩)]
    · rw [indicator_of_notMem ht0,
        indicator_of_notMem (fun hmem : t ∈ Ioc R⁻¹ R ↦ ht0 ((inv_pos.mpr hR_pos).trans hmem.1))]
  rw [hF_eval, hsplit, hIoi_eq, integral_sin_mul_div_interval]; push_cast; dsimp only [R]; ring

private lemma norm_fourier_hilbertAnnulusKernel_le (k : ℕ) (ξ : ℝ) :
    ‖𝓕 (fun t : ℝ ↦ (hilbertAnnulusKernel k t : ℂ)) ξ‖ ≤ 2 * π + 8 := by
  rw [fourier_hilbertAnnulusKernel, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 := Real.abs_sineIntegral_le (2 * π * ξ * ((k : ℝ) + 1))
  have h2 := Real.abs_sineIntegral_le (2 * π * ξ * ((k : ℝ) + 1)⁻¹)
  linarith [abs_sub (Real.sineIntegral (2 * π * ξ * ((k : ℝ) + 1)))
    (Real.sineIntegral (2 * π * ξ * ((k : ℝ) + 1)⁻¹))]

private lemma tendsto_fourier_hilbertAnnulusKernel (ξ : ℝ) :
    Tendsto (fun k : ℕ ↦ 𝓕 (fun t : ℝ ↦ (hilbertAnnulusKernel k t : ℂ)) ξ)
      atTop (𝓝 ((π : ℂ) * TauCeti.rieszSymbol (1 : ℝ) ξ)) := by
  simp_rw [fourier_hilbertAnnulusKernel]
  have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hinner0 : Tendsto
      (fun k : ℕ ↦ Real.sineIntegral (2 * π * ξ * ((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sineIntegral_zero] using
      (Real.continuous_sineIntegral.tendsto 0).comp
        (by simpa [one_div] using hinv0.const_mul (2 * π * ξ))
  have hatTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
  · have harg : Tendsto (fun k : ℕ ↦ 2 * π * ξ * ((k : ℝ) + 1)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg Real.two_pi_pos hneg) hatTop
    have houter := Real.tendsto_sineIntegral_atBot.comp harg
    rw [show (π : ℂ) * TauCeti.rieszSymbol (1 : ℝ) ξ = (-2 * Complex.I) * ((-(π / 2) - 0 : ℝ) : ℂ)
      by rw [TauCeti.rieszSymbol_apply]; simp [RCLike.inner_apply, abs_of_neg hneg,
        div_neg_self hneg.ne]; ring]
    exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (houter.sub hinner0))
  · simp [TauCeti.rieszSymbol_zero_right]
  · have harg : Tendsto (fun k : ℕ ↦ 2 * π * ξ * ((k : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos Real.two_pi_pos hpos) hatTop
    have houter := Real.tendsto_sineIntegral_atTop.comp harg
    rw [show (π : ℂ) * TauCeti.rieszSymbol (1 : ℝ) ξ = (-2 * Complex.I) * ((π / 2 - 0 : ℝ) : ℂ)
      by rw [TauCeti.rieszSymbol_apply]; simp [RCLike.inner_apply, abs_of_pos hpos,
        div_self hpos.ne']; ring]
    exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (houter.sub hinner0))

private lemma tendsto_hilbertAnnulusConv_pointwise (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Tendsto
      (fun k : ℕ ↦ ((fun t : ℝ ↦ (hilbertAnnulusKernel k t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (g : ℝ → ℂ)) x)
      atTop (𝓝 (curvedHilbertTransform id g x)) := by
  let f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ fin1Iso.toContinuousLinearEquiv g
  have hf_eq : ∀ t : ℝ, (f (fin1Iso.symm x - EuclideanSpace.single 0 t) : ℂ) / (t : ℂ) =
      (g (x - t) : ℂ) / (t : ℂ) := fun t ↦ by
    change g (fin1Iso (fin1Iso.symm x - EuclideanSpace.single 0 t)) / (t : ℂ) = _
    rw [map_sub, fin1Iso.apply_symm_apply, fin1Iso_apply]; simp
  have htr_eq : ∀ ε : ℝ, curvedHilbertTruncated id g ε x =
      curvedHilbertTruncated (fun t ↦ EuclideanSpace.single 0 t) f ε (fin1Iso.symm x) := fun ε ↦
    setIntegral_congr_fun (measurableSet_abs_gt ε) fun t _ ↦ (hf_eq t).symm
  have hpv_g : HasCurvedHilbertPV id g x (curvedHilbertTransform id g x) := by
    rw [hasCurvedHilbertPV_iff, show curvedHilbertTransform id g x =
      curvedHilbertTransform (fun t ↦ EuclideanSpace.single 0 t) f (fin1Iso.symm x) by
        rw [curvedHilbertTransform_apply, curvedHilbertTransform_apply]; simp_rw [htr_eq]]
    exact ((hasCurvedHilbertPV_iff _ _ _ _).mp
      (hasCurvedHilbertPV_curvedHilbertTransform_schwartz zero_lt_one
        isHomogeneousCurve_single_id f (fin1Iso.symm x))).congr fun ε ↦ (htr_eq ε).symm
  have hinv_gt : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Filter.Eventually.of_forall fun k : ℕ ↦ show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity)
  have hlim_trunc := ((hasCurvedHilbertPV_iff _ _ _ _).mp hpv_g).comp hinv_gt
  have hfar_int : IntegrableOn (fun t : ℝ ↦ (g (x - t) : ℂ) / (t : ℂ))
      {t : ℝ | 1 ≤ |t|} volume :=
    (integrableOn_curvedHilbert_schwartz_far zero_lt_one isHomogeneousCurve_single_id f
      (fin1Iso.symm x)).congr_fun (fun t _ ↦ hf_eq t)
      (isClosed_le continuous_const continuous_abs).measurableSet
  have htail : Tendsto
      (fun k : ℕ ↦ ∫ t in {t : ℝ | (k : ℝ) + 1 ≤ |t|}, (g (x - t) : ℂ) / (t : ℂ))
      atTop (𝓝 0) := by
    let G : ℝ → ℂ := fun t ↦ (g (x - t) : ℂ) / (t : ℂ)
    have hm_ge : ∀ c : ℝ, MeasurableSet {t : ℝ | c ≤ |t|} := fun _ ↦
      (isClosed_le continuous_const continuous_abs).measurableSet
    have hdom : Tendsto
        (fun k : ℕ ↦ ∫ t in {t : ℝ | 1 ≤ |t|}, ({t : ℝ | (k : ℝ) + 1 ≤ |t|}).indicator G t)
        atTop (𝓝 (∫ _t in {t : ℝ | 1 ≤ |t|}, (0 : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖G t‖)
        (Filter.Eventually.of_forall fun _ ↦ hfar_int.aestronglyMeasurable.indicator (hm_ge _))
        (Filter.Eventually.of_forall fun _ ↦
          Filter.Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hfar_int.norm (Filter.Eventually.of_forall fun t ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt |t|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      exact (indicator_of_notMem (not_le.mpr
        (hN.trans_le (by linarith [(Nat.cast_le (α := ℝ)).mpr hk]))) G).symm
    rw [integral_zero] at hdom
    refine hdom.congr fun k ↦ ?_
    rw [setIntegral_indicator (hm_ge _), inter_eq_right.mpr fun t ht ↦ by
      simp only [mem_ofPred_eq] at ht ⊢; linarith [Nat.cast_nonneg (α := ℝ) k]]
  refine (by simpa [sub_zero] using hlim_trunc.sub htail : Tendsto _ atTop _).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  let R : ℝ := (k : ℝ) + 1
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  have hR_pos : 0 < R := by linarith
  have hRinv_lt : R⁻¹ < R := by linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < R)]
  have hset : {t : ℝ | R⁻¹ < |t|} = {t : ℝ | R⁻¹ < |t| ∧ |t| < R} ∪ {t : ℝ | R ≤ |t|} := by
    ext t; simp only [mem_ofPred_eq, mem_union]
    exact ⟨fun h ↦ (lt_or_ge |t| R).imp (fun hlt ↦ ⟨h, hlt⟩) id,
      fun h ↦ h.elim And.left fun hge ↦ hRinv_lt.trans_le hge⟩
  have hdisj : Disjoint {t : ℝ | R⁻¹ < |t| ∧ |t| < R} {t : ℝ | R ≤ |t|} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hm_ann : MeasurableSet {t : ℝ | R⁻¹ < |t| ∧ |t| < R} :=
    (measurableSet_abs_gt R⁻¹).inter (isOpen_lt continuous_abs continuous_const).measurableSet
  have hm_tail : MeasurableSet {t : ℝ | R ≤ |t|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hint_all : IntegrableOn (fun t : ℝ ↦ (g (x - id t) : ℂ) / (t : ℂ))
      {t : ℝ | R⁻¹ < |t|} volume :=
    (integrableOn_curvedHilbert_schwartz zero_lt_one isHomogeneousCurve_single_id f
      (inv_pos.mpr hR_pos) (fin1Iso.symm x)).congr_fun (fun t _ ↦ hf_eq t)
      (measurableSet_abs_gt R⁻¹)
  have hint_ann : IntegrableOn (fun t : ℝ ↦ (g (x - id t) : ℂ) / (t : ℂ))
      {t : ℝ | R⁻¹ < |t| ∧ |t| < R} volume := hint_all.mono_set fun _ ht ↦ ht.1
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (g (x - id t) : ℂ) / (t : ℂ))
      {t : ℝ | R ≤ |t|} volume := hint_all.mono_set fun _ ht ↦ hRinv_lt.trans_le ht
  have hconv_eq : ((fun t : ℝ ↦ (hilbertAnnulusKernel k t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (g : ℝ → ℂ)) x =
      ∫ t in {t : ℝ | R⁻¹ < |t| ∧ |t| < R}, (g (x - t) : ℂ) / (t : ℂ) := by
    rw [MeasureTheory.convolution_def, ← integral_indicator hm_ann]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [ContinuousLinearMap.mul_apply', hilbertAnnulusKernel]
    by_cases ht : t ∈ {t : ℝ | R⁻¹ < |t| ∧ |t| < R}
    · have ht' : ((k : ℝ) + 1)⁻¹ < |t| ∧ |t| < (k : ℝ) + 1 := ht
      split_ifs; rw [indicator_of_mem ht]; push_cast; ring
    · have ht' : ¬ (((k : ℝ) + 1)⁻¹ < |t| ∧ |t| < (k : ℝ) + 1) := ht
      split_ifs; rw [Complex.ofReal_zero, zero_mul, indicator_of_notMem ht]
  rw [curvedHilbertTruncated_apply, show ((k : ℝ) + 1) = R from rfl, hset,
    setIntegral_union hdisj hm_tail hint_ann hint_tail]; dsimp only [id_eq]
  rw [add_sub_cancel_right, hconv_eq]

/-- Almost-everywhere identification of the one-dimensional linear principal-value Hilbert
transform on `𝓢(ℝ, ℂ)` with `π` times `TauCeti.rieszTransform ℂ (1 : ℝ)`. -/
theorem curvedHilbertTransform_id_ae_eq_rieszTransform (g : 𝓢(ℝ, ℂ)) :
    curvedHilbertTransform id g =ᵐ[volume]
      fun x : ℝ ↦ (π : ℂ) * TauCeti.rieszTransform ℂ (1 : ℝ) (g.toLp 2 volume) x := by
  let KC : ℕ → ℝ → ℂ := fun k t ↦ (hilbertAnnulusKernel k t : ℂ)
  have hKC_int : ∀ k : ℕ, Integrable (KC k) volume := fun k ↦
    Complex.ofRealCLM.integrable_comp (integrable_hilbertAnnulusKernel k)
  let F : ℕ → ℝ → ℂ := fun k ↦ KC k ⋆[ContinuousLinearMap.mul ℂ ℂ] (g : ℝ → ℂ)
  have hF_int : ∀ k : ℕ, Integrable (F k) volume := fun k ↦
    (hKC_int k).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) g.integrable
  have hF_mem2 : ∀ k : ℕ, MemLp (F k) 2 volume := fun k ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hF_int k).aestronglyMeasurable]
    let M : ℝ := (∫ t : ℝ, ‖KC k t‖) * SchwartzMap.seminorm ℝ 0 0 g
    have hbdd : ∀ x : ℝ, ‖F k x‖ ≤ M := fun x ↦ by
      dsimp only [F, M]; rw [MeasureTheory.convolution_def, ← integral_mul_const]
      exact (norm_integral_le_integral_norm _).trans <|
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((hKC_int k).norm.mul_const _) (Filter.Eventually.of_forall fun t ↦ by
            dsimp only; rw [ContinuousLinearMap.mul_apply', norm_mul]
            exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℝ _) (norm_nonneg _))
    refine ((hF_int k).norm.const_mul M).mono' ((hF_int k).aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)
  let m_bdd : ∀ k : ℕ, MemLp (𝓕 (KC k)) (∞ : ℝ≥0∞) volume := fun k ↦
    memLp_top_of_bound (hKC_int k).continuous_fourier.aestronglyMeasurable (2 * π + 8)
      (Filter.Eventually.of_forall (norm_fourier_hilbertAnnulusKernel_le k))
  let mLp : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := fun k ↦ (m_bdd k).toLp (𝓕 (KC k))
  have hmLp_norm : ∀ k : ℕ, ‖mLp k‖ ≤ 2 * π + 8 := fun k ↦ by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [(m_bdd k).coeFn_toLp] with ξ hξ
    rw [hξ]; exact norm_fourier_hilbertAnnulusKernel_le k ξ
  have hF_eq_mult : ∀ k : ℕ,
      (hF_mem2 k).toLp (F k) = Lp.fourierMultiplierCLM ℂ (mLp k) (g.toLp 2 volume) := fun k ↦ by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    change 𝓕 ((hF_mem2 k).toLp (F k)) = 𝓕 (Lp.fourierMultiplierCLM ℂ (mLp k) (g.toLp 2 volume))
    rw [Lp.fourier_fourierMultiplierCLM]
    have hg_toLp : g.toLp 2 volume = (g.memLp 2 volume).toLp g := rfl
    apply Lp.ext
    filter_upwards [(hF_int k).coeFn_fourier_toLp (hF_mem2 k),
      Lp.coeFn_lpSMul (r := 2) (mLp k) (𝓕 (g.toLp 2 volume)),
      (m_bdd k).coeFn_toLp,
      hg_toLp ▸ g.integrable.coeFn_fourier_toLp (g.memLp 2 volume)] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.smul_apply', h₃, h₄, smul_eq_mul,
      Real.fourier_bilin_convolution_eq (ContinuousLinearMap.mul ℂ ℂ) (hKC_int k) g.integrable]
    rfl
  let m₀ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := (π : ℂ) • TauCeti.rieszSymbolLp (1 : ℝ)
  have hm_tendsto : ∀ᵐ ξ : ℝ ∂volume, Tendsto (fun k : ℕ ↦ mLp k ξ) atTop (𝓝 (m₀ ξ)) := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ (m_bdd k).coeFn_toLp,
      Lp.coeFn_smul (π : ℂ) (TauCeti.rieszSymbolLp (1 : ℝ)),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ)] with ξ hk hsmul hriesz
    rw [hsmul, Pi.smul_apply, hriesz, smul_eq_mul]
    exact (tendsto_fourier_hilbertAnnulusKernel ξ).congr fun k ↦ (hk k).symm
  have hL2_lim : Tendsto (fun k : ℕ ↦ (hF_mem2 k).toLp (F k)) atTop
      (𝓝 ((π : ℂ) • TauCeti.rieszTransform ℂ (1 : ℝ) (g.toLp 2 volume))) := by
    have hmult := Lp.tendsto_fourierMultiplierCLM_apply (l := atTop) (m := mLp) (m₀ := m₀)
      (C := 2 * π + 8) (Filter.Eventually.of_forall hmLp_norm) hm_tendsto (g.toLp 2 volume)
    rw [show (π : ℂ) • TauCeti.rieszTransform ℂ (1 : ℝ) (g.toLp 2 volume) =
      Lp.fourierMultiplierCLM ℂ m₀ (g.toLp 2 volume) by
        rw [Lp.fourierMultiplierCLM_smul, TauCeti.rieszTransform_def]; rfl]
    exact hmult.congr fun k ↦ (hF_eq_mult k).symm
  obtain ⟨ns, hns, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp hL2_lim).exists_seq_tendsto_ae
  filter_upwards [hae_sub, ae_all_iff.mpr fun n : ℕ ↦ (hF_mem2 (ns n)).coeFn_toLp,
    Lp.coeFn_smul (π : ℂ) (TauCeti.rieszTransform ℂ (1 : ℝ) (g.toLp 2 volume))]
    with x hx_lim hx_coe hx_smul
  have hpt : Tendsto (fun n : ℕ ↦ ((hF_mem2 (ns n)).toLp (F (ns n)) : ℝ → ℂ) x)
      atTop (𝓝 (curvedHilbertTransform id g x)) :=
    ((tendsto_hilbertAnnulusConv_pointwise g x).comp hns.tendsto_atTop).congr
      fun n ↦ (hx_coe n).symm
  rw [tendsto_nhds_unique hpt hx_lim, hx_smul, Pi.smul_apply, smul_eq_mul]

/-- **Base case 2 ($d = 1$ homogeneous odd power curve, all $1 < q < \infty$)**: for every
`0 < α₀` and `1 < q`, the curved Hilbert transform along `γ(t) = single 0 (oddRpow α₀ t)` is
bounded on `L^q(ℝ^1)` over all Schwartz functions under standard Lean axioms. -/
theorem exists_eLpNorm_curvedHilbert_single_oddRpow_le {α₀ : ℝ} (hα₀ : 0 < α₀) {q : ℝ}
    (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      MemLp (curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) (oddRpow α₀ t)) f)
        (ENNReal.ofReal q) volume ∧
      eLpNorm (curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) (oddRpow α₀ t)) f)
        (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin 1) → ℂ) (ENNReal.ofReal q) volume := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := ℝ) (F := ℂ)
    (ENNReal.one_lt_ofReal.mpr hq) ENNReal.ofReal_ne_top
  refine ⟨‖((π / α₀ : ℝ) : ℂ)‖₊ * C₀, fun f ↦ ?_⟩
  let g : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ fin1Iso.symm.toContinuousLinearEquiv f
  have hH_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) (oddRpow α₀ t)) f x =
        ((α₀⁻¹ : ℂ) * curvedHilbertTransform id g (fin1Iso x)) := fun x ↦ by
    rw [curvedHilbertTransform_single_oddRpow_eq hα₀ f x]; congr 1
    rw [curvedHilbertTransform_apply, curvedHilbertTransform_apply]
    have htr : ∀ ε : ℝ, curvedHilbertTruncated (fun t ↦ EuclideanSpace.single 0 t) f ε x =
        curvedHilbertTruncated id g ε (fin1Iso x) := fun ε ↦
      setIntegral_congr_fun (measurableSet_abs_gt ε) fun t _ ↦ by
        change (f (x - EuclideanSpace.single 0 t) : ℂ) / (t : ℂ) =
          (f (fin1Iso.symm (fin1Iso x - t)) : ℂ) / (t : ℂ)
        rw [fin1Iso.symm.map_sub, fin1Iso.symm_apply_apply, fin1Iso_symm_apply]
    simp_rw [htr]
  have hae_real : (fun y : ℝ ↦ (α₀⁻¹ : ℂ) * curvedHilbertTransform id g y) =ᵐ[volume]
      fun y : ℝ ↦ ((π / α₀ : ℝ) : ℂ) * TauCeti.rieszTransform ℂ (1 : ℝ) (g.toLp 2 volume) y := by
    filter_upwards [curvedHilbertTransform_id_ae_eq_rieszTransform g] with y hy; rw [hy]; push_cast
    ring
  have hae_eucl : curvedHilbertTransform
      (fun t ↦ EuclideanSpace.single (0 : Fin 1) (oddRpow α₀ t)) f =ᵐ[volume]
      (fun y : ℝ ↦ ((π / α₀ : ℝ) : ℂ) *
        TauCeti.rieszTransform ℂ (1 : ℝ) (g.toLp 2 volume) y) ∘ fin1Iso :=
    Filter.EventuallyEq.trans (Filter.Eventually.of_forall hH_eq)
      (fin1Iso.measurePreserving.quasiMeasurePreserving.ae_eq_comp hae_real)
  have hnorm_le : eLpNorm
      (curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) (oddRpow α₀ t)) f)
      p volume ≤ ((‖((π / α₀ : ℝ) : ℂ)‖₊ * C₀ : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (f : EuclideanSpace ℝ (Fin 1) → ℂ) p volume := by
    rw [eLpNorm_congr_ae hae_eucl,
      eLpNorm_comp_measurePreserving
        ((Lp.aestronglyMeasurable _).const_mul _) fin1Iso.measurePreserving,
      show (fun y : ℝ ↦ ((π / α₀ : ℝ) : ℂ) *
          TauCeti.rieszTransform ℂ (1 : ℝ) (g.toLp 2 volume) y) =
        (((π / α₀ : ℝ) : ℂ) • ⇑(TauCeti.rieszTransform ℂ (1 : ℝ) (g.toLp 2 volume))) from rfl,
      eLpNorm_const_smul, eNorm_eq_nnNorm, ENNReal.coe_mul, mul_assoc]
    have hg_norm : eLpNorm (g.toLp 2 volume) (ENNReal.ofReal q) volume =
        eLpNorm (f : EuclideanSpace ℝ (Fin 1) → ℂ) (ENNReal.ofReal q) volume := by
      rw [eLpNorm_congr_ae (g.coeFn_toLp 2 volume)]
      exact eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable
        fin1Iso.symm.measurePreserving
    have hR := hC₀ (1 : ℝ) (g.toLp 2 volume)
    simp only [nnNorm_one, ENNReal.coe_one, mul_one, hg_norm] at hR; dsimp only [p]; gcongr
  exact ⟨lt_of_le_of_lt hnorm_le (ENNReal.mul_lt_top ENNReal.coe_lt_top (f.memLp p volume)),
    hnorm_le⟩

end OneDimOddPower

/-! ### 6. Sharpness Counterexamples ($q = 1$ Endpoint and $\alpha_0 = 0$ Exponent) -/

section Sharpness

private noncomputable def unitBump {E : Type*} (c : E) : ContDiffBump c :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma unitBump_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c : E) :
    HasCompactSupport (fun y : E ↦ (unitBump c y : ℂ)) :=
  (unitBump c).hasCompactSupport.comp_left Complex.ofReal_zero

private lemma unitBump_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E ↦ (unitBump c y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (unitBump c).contDiff

private noncomputable def unitBumpSchwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c : E) : 𝓢(E, ℂ) :=
  (unitBump_hasCompactSupport c).toSchwartzMap (unitBump_contDiff c)

private lemma unitBumpSchwartz_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c y : E) :
    unitBumpSchwartz c y = (unitBump c y : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun (unitBump_hasCompactSupport c) (unitBump_contDiff c) y

/-- **Sharpness counterexample 1 (endpoint $q = 1$ fails)**: the linear Hilbert transform on
`EuclideanSpace ℝ (Fin 1)` is unbounded on `L^1(ℝ^1)` over Schwartz functions. -/
theorem not_exists_eLpNorm_one_curvedHilbert_single_id_le :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      eLpNorm (curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) t) f) 1 volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin 1) → ℂ) 1 volume := by
  rintro ⟨C, hC⟩
  let b : ContDiffBump (0 : ℝ) := unitBump 0
  have hrIn : b.rIn = 1 / 2 := rfl
  have hrOut : b.rOut = 1 := rfl
  let f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ fin1Iso.toContinuousLinearEquiv
      (unitBumpSchwartz (0 : ℝ))
  have hf_apply : ∀ z : EuclideanSpace ℝ (Fin 1), f z = (b (z.ofLp 0) : ℂ) := fun z ↦
    unitBumpSchwartz_apply 0 (z.ofLp 0)
  have htail_ge : ∀ x : ℝ, 2 ≤ x → (x + 1)⁻¹ ≤
      ‖curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) t) f (fin1Iso.symm x)‖ :=
    fun x hx ↦ by
    rw [curvedHilbertTransform_schwartz_eq zero_lt_one isHomogeneousCurve_single_id f
      (fin1Iso.symm x)]
    have hfx0 : f (fin1Iso.symm x) = 0 := by
      rw [hf_apply, show (fin1Iso.symm x).ofLp 0 = x from rfl, b.zero_of_le_dist (by
        rw [hrOut, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith),
        Complex.ofReal_zero]
    have hcoord_sub : ∀ t : ℝ, (fin1Iso.symm x - EuclideanSpace.single 0 t).ofLp 0 = x - t :=
      fun t ↦ by simp [fin1Iso_symm_apply]
    have hnear0 : (∫ t in {t : ℝ | |t| < 1},
        ((f (fin1Iso.symm x - EuclideanSpace.single 0 t) : ℂ) - f (fin1Iso.symm x)) / (t : ℂ)) =
        0 := by
      refine (setIntegral_congr_fun (isOpen_lt continuous_abs continuous_const).measurableSet
        fun t (ht : |t| < 1) ↦ ?_).trans (MeasureTheory.integral_zero _ _)
      have hxt0 : f (fin1Iso.symm x - EuclideanSpace.single 0 t) = 0 := by
        rw [hf_apply, hcoord_sub t, b.zero_of_le_dist (by
          rw [hrOut, Real.dist_eq, sub_zero]; rw [abs_lt] at ht
          rw [abs_of_pos (by linarith)]; linarith), Complex.ofReal_zero]
      simp [hxt0, hfx0]
    rw [hnear0, zero_add]
    have hm_far : MeasurableSet {t : ℝ | 1 ≤ |t|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have hpt : ∀ t : ℝ, (f (fin1Iso.symm x - EuclideanSpace.single 0 t) : ℂ) / (t : ℂ) =
        ((b (x - t) / t : ℝ) : ℂ) := fun t ↦ by rw [hf_apply, hcoord_sub t, Complex.ofReal_div]
    have hint_r : IntegrableOn (fun t : ℝ ↦ b (x - t) / t) {t : ℝ | 1 ≤ |t|} volume :=
      ((integrableOn_curvedHilbert_schwartz_far zero_lt_one isHomogeneousCurve_single_id
        f (fin1Iso.symm x)).re).congr_fun
        (fun t _ ↦ by dsimp only; rw [hpt t, RCLike.re_to_complex, Complex.ofReal_re]) hm_far
    rw [setIntegral_congr_fun hm_far fun t _ ↦ hpt t,
      show (∫ t in {t : ℝ | 1 ≤ |t|}, ((b (x - t) / t : ℝ) : ℂ)) =
        ↑(∫ t in {t : ℝ | 1 ≤ |t|}, b (x - t) / t) from Complex.ofRealCLM.integral_comp_comm hint_r,
      Complex.norm_real]
    have hnonneg : ∀ t ∈ {t : ℝ | 1 ≤ |t|}, 0 ≤ b (x - t) / t := fun t _ ↦ by
      rcases le_or_gt 0 t with ht0 | ht0
      · exact div_nonneg b.nonneg ht0
      · rw [b.zero_of_le_dist (by
          rw [hrOut, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith), zero_div]
    have hsub_set : Ioc (x - 1 / 2) (x + 1 / 2) ⊆ {t : ℝ | 1 ≤ |t|} := fun t ht ↦ by
      change 1 ≤ |t|; rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    refine (?_ : (x + 1)⁻¹ ≤ ∫ t in {t : ℝ | 1 ≤ |t|}, b (x - t) / t).trans (le_abs_self _)
    calc (x + 1)⁻¹ = ∫ _t in Ioc (x - 1 / 2) (x + 1 / 2), (x + 1)⁻¹ := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]; ring
      _ ≤ ∫ t in Ioc (x - 1 / 2) (x + 1 / 2), b (x - t) / t :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hint_r.mono_set hsub_set) measurableSet_Ioc fun t ht ↦ by
              rw [b.one_of_mem_closedBall (by
                rw [hrIn, mem_closedBall, Real.dist_eq, sub_zero, abs_le]
                exact ⟨by linarith [ht.2], by linarith [ht.1]⟩), one_div]
              exact inv_anti₀ (by linarith [ht.1]) (by linarith [ht.2])
      _ ≤ ∫ t in {t : ℝ | 1 ≤ |t|}, b (x - t) / t :=
          setIntegral_mono_set hint_r (ae_restrict_of_forall_mem hm_far hnonneg)
            hsub_set.eventuallySubset
  have heLp_top : eLpNorm
      (curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) t) f) 1 volume = ∞ := by
    by_cases hmeas : AEStronglyMeasurable
      (curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) t) f) volume
    swap; · exact eLpNorm_of_not_aestronglyMeasurable hmeas
    rw [eLpNorm_one_eq_lintegral_eNorm (hf := hmeas),
      ← fin1Iso.symm.measurePreserving.lintegral_comp_emb
        fin1Iso.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun z ↦ ‖curvedHilbertTransform (fun t ↦ EuclideanSpace.single (0 : Fin 1) t) f z‖ₑ),
      eq_top_iff]
    have hlog_top : Tendsto (fun R : ℝ ↦ Real.log (R + 1) - Real.log (2 + 1)) atTop atTop := by
      have hlog1 : Tendsto (fun R : ℝ ↦ Real.log (R + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp (Filter.tendsto_atTop.mpr fun M ↦ by
          filter_upwards [eventually_ge_atTop M] with R hR; linarith)
      exact Filter.tendsto_atTop.mpr fun M ↦ by
        filter_upwards [hlog1.eventually_ge_atTop (M + Real.log (2 + 1))] with R hR; linarith
    refine le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp hlog_top) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hint_inv : IntervalIntegrable (fun x : ℝ ↦ (x + 1)⁻¹) volume 2 R :=
      ContinuousOn.intervalIntegrable ((continuousOn_id.add continuousOn_const).inv₀ fun x hx ↦ by
        rw [uIcc_of_le hR] at hx; simp only [Pi.add_apply, id_eq]; linarith [hx.1])
    have hftc : ∫ x in (2 : ℝ)..R, (x + 1)⁻¹ = Real.log (R + 1) - Real.log (2 + 1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
        rw [uIcc_of_le hR] at hx
        simpa using ((hasDerivAt_id x).add_const (1 : ℝ)).log
          (by simp only [id_eq]; linarith [hx.1])) hint_inv
    dsimp only [Function.comp_apply]
    rw [← hftc, intervalIntegral.integral_of_le hR,
      ofReal_integral_eq_lintegral_ofReal hint_inv.1
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Filter.Eventually.of_forall fun x hx ↦ inv_nonneg.mpr (by linarith [hx.1])))]
    exact (setLIntegral_mono' measurableSet_Ioc fun x hx ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (htail_ge x hx.1.le)).trans
      (setLIntegral_le_lintegral _ _)
  have hbound := hC f
  rw [heLp_top, top_le_iff] at hbound
  exact (ENNReal.mul_lt_top ENNReal.coe_lt_top (f.memLp 1 volume)).ne hbound

/-- **Sharpness counterexample 2a ($\alpha_0 = 0$ destroys truncation integrability in $d = 1$)**:
for the zero-exponent curve `γ₀(t) = single 0 (if 0 < t then 1 else if t < 0 then -1 else 0)`,
there exist `f ∈ 𝓢(ℝ^1, ℂ)` and `x ∈ ℝ^1` such that `t ↦ f(x - γ₀(t)) / t` fails to be
integrable on `{|t| > ε}` for every `0 < ε`. -/
theorem exists_not_integrableOn_curvedHilbert_zero_exponent :
    let γ₀ : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ EuclideanSpace.single (0 : Fin 1)
        (if 0 < t then (1 : ℝ) else if t < 0 then -1 else 0)
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x : EuclideanSpace ℝ (Fin 1)),
      ∀ ε > 0, ¬ IntegrableOn (fun t : ℝ ↦ (f (x - γ₀ t) : ℂ) / (t : ℂ))
        {t : ℝ | ε < |t|} volume := by
  intro γ₀
  let f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := unitBumpSchwartz 0
  have hf_zero : f 0 = 1 := by
    rw [unitBumpSchwartz_apply, (unitBump 0).one_of_mem_closedBall
      (mem_closedBall_self (by change (0 : ℝ) ≤ 1 / 2; norm_num)), Complex.ofReal_one]
  refine ⟨f, EuclideanSpace.single 0 1, fun ε hε hint ↦ ?_⟩
  have hint_pos : IntegrableOn (fun t : ℝ ↦ (f (EuclideanSpace.single 0 1 - γ₀ t) : ℂ) / (t : ℂ))
      (Ioi ε) volume :=
    hint.mono_set fun t (ht : ε < t) ↦ by change ε < |t|; rwa [abs_of_pos (hε.trans ht)]
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi ε) volume := by
    refine (hint_pos.re).congr_fun (fun t (ht : ε < t) ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := hε.trans ht
    dsimp only
    rw [show γ₀ t = EuclideanSpace.single 0 1 by simp [γ₀, ht0], sub_self, hf_zero, one_div,
      ← Complex.ofReal_inv, RCLike.re_to_complex, Complex.ofReal_re, Real.rpow_neg_one]
  exact (by rw [integrableOn_Ioi_rpow_iff hε]; norm_num :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi ε) volume) hint_inv

/-- **Sharpness counterexample 2b (dropping $0 < \alpha_0$ destroys principal-value convergence)**:
for the planar power curve `γ(t) = (oddRpow 0 t, t)` with exponent vector `α = ![0, 1]` (which
satisfies `StrictMono α` and `∀ i, IsAdmissiblePower (α i) (fun t ↦ γ t i)`, dropping solely
`0 < α 0`), all truncated integrals on `{|t| > ε}` (`ε > 0`) are Lebesgue integrable, yet there
exist `f ∈ 𝓢(ℝ^2, ℂ)` and `x ∈ ℝ^2` at which the principal-value limit fails to exist. -/
theorem exists_not_hasCurvedHilbertPV_zero_first_exponent :
    let α : Fin 2 → ℝ := ![0, 1]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![oddRpow 0 t, t]
    StrictMono α ∧ (∀ i, IsAdmissiblePower (α i) (fun t ↦ γ t i)) ∧
      ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)),
        (∀ ε > 0, IntegrableOn (fun t : ℝ ↦ (f (x - γ t) : ℂ) / (t : ℂ))
          {t : ℝ | ε < |t|} volume) ∧
        ¬ ∃ L : ℂ, HasCurvedHilbertPV γ f x L := by
  intro α γ
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [α],
    fun i ↦ by fin_cases i; exacts [oddRpow_isAdmissiblePower 0, by simp [α, γ]], ?_⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let b : ContDiffBump c := unitBump c
  have hrIn : b.rIn = 1 / 2 := rfl
  have hrOut : b.rOut = 1 := rfl
  let f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := unitBumpSchwartz c
  have hf_apply : ∀ y : EuclideanSpace ℝ (Fin 2), f y = (b y : ℂ) := unitBumpSchwartz_apply c
  have hγ_meas : Measurable γ :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i; exacts [(oddRpow_isAdmissiblePower 0).measurable, measurable_id])
  have hb_neg : ∀ t < (0 : ℝ), b (0 - γ t) = 0 := fun t ht ↦ by
    refine b.zero_of_le_dist ?_; rw [hrOut, dist_eq_norm, zero_sub]
    have h0 : ‖(-γ t - c) 0‖ ≤ ‖-γ t - c‖ := PiLp.norm_apply_le _ 0
    have hval : (-γ t - c).ofLp 0 = 2 := by simp [γ, c, oddRpow_of_neg 0 ht]; ring
    rw [hval, Real.norm_eq_abs] at h0; norm_num at h0; linarith
  have hb_far : ∀ t ≥ (1 : ℝ), b (0 - γ t) = 0 := fun t ht ↦ by
    refine b.zero_of_le_dist ?_; rw [hrOut, dist_eq_norm, zero_sub]
    have h1 : ‖(-γ t - c) 1‖ ≤ ‖-γ t - c‖ := PiLp.norm_apply_le _ 1
    have hval : (-γ t - c).ofLp 1 = -t := by simp [γ, c]
    rw [hval, Real.norm_eq_abs, abs_neg, abs_of_pos (zero_lt_one.trans_le ht)] at h1
    exact ht.trans h1
  have hint : ∀ ε > (0 : ℝ), IntegrableOn (fun t : ℝ ↦ (f (0 - γ t) : ℂ) / (t : ℂ))
      {t : ℝ | ε < |t|} volume := fun ε hε ↦ by
    have hmeas : Measurable (fun t : ℝ ↦ (f (0 - γ t) : ℂ) / (t : ℂ)) :=
      (f.continuous.measurable.comp (measurable_const.sub hγ_meas)).div Complex.measurable_ofReal
    let _ : Fact (volume (Ioo ε 1) < (∞ : ℝ≥0∞)) := ⟨measure_Ioo_lt_top⟩
    have hsupp : IntegrableOn (fun t : ℝ ↦ (f (0 - γ t) : ℂ) / (t : ℂ)) (Ioo ε 1) volume := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable.restrict (1 / ε) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hf_apply, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg b.nonneg, abs_of_pos (hε.trans ht.1)]
      exact div_le_div₀ zero_le_one b.le_one hε ht.1.le
    rw [← integrable_indicator_iff (measurableSet_abs_gt ε)]
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr hsupp).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo ε 1
    · rw [indicator_of_mem ht, indicator_of_mem (by
        change ε < |t|; rw [abs_of_pos (hε.trans ht.1)]; exact ht.1)]
    · rw [indicator_of_notMem ht]
      by_cases hmem : t ∈ {t : ℝ | ε < |t|}
      · rw [indicator_of_mem hmem, hf_apply]
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · rw [hb_neg t hlt, Complex.ofReal_zero, zero_div]
        · exfalso; simp only [mem_ofPred_eq, abs_zero] at hmem; linarith
        · rw [hb_far t (by
            by_contra hlt1; exact ht ⟨by simpa [abs_of_pos hgt] using hmem, not_le.mp hlt1⟩),
            Complex.ofReal_zero, zero_div]
      · rw [indicator_of_notMem hmem]
  refine ⟨f, 0, hint, ?_⟩
  rintro ⟨L, hL⟩
  have hre_lim : Tendsto (fun ε : ℝ ↦ (curvedHilbertTruncated γ f ε 0).re)
      (𝓝[>] 0) (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp ((hasCurvedHilbertPV_iff _ _ _ _).mp hL)
  have hre_ge : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      Real.log (1 / 2) - Real.log ε ≤ (curvedHilbertTruncated γ f ε 0).re := fun ε hε ↦ by
    have hpt : ∀ t : ℝ, (f (0 - γ t) : ℂ) / (t : ℂ) = ((b (0 - γ t) / t : ℝ) : ℂ) := fun t ↦ by
      rw [hf_apply, Complex.ofReal_div]
    have hint_r : IntegrableOn (fun t : ℝ ↦ b (0 - γ t) / t) {t : ℝ | ε < |t|} volume :=
      (((hint ε hε.1).re).congr_fun
        (fun t _ ↦ by dsimp only; rw [hpt t, RCLike.re_to_complex, Complex.ofReal_re])
        (measurableSet_abs_gt ε))
    rw [curvedHilbertTruncated_apply,
      setIntegral_congr_fun (measurableSet_abs_gt ε) fun t _ ↦ hpt t,
      show (∫ t in {t : ℝ | ε < |t|}, ((b (0 - γ t) / t : ℝ) : ℂ)) =
        ↑(∫ t in {t : ℝ | ε < |t|}, b (0 - γ t) / t) from
        Complex.ofRealCLM.integral_comp_comm hint_r,
      Complex.ofReal_re]
    have hnonneg : ∀ t ∈ {t : ℝ | ε < |t|}, 0 ≤ b (0 - γ t) / t := fun t _ ↦ by
      rcases le_or_gt 0 t with ht0 | ht0
      · exact div_nonneg b.nonneg ht0
      · rw [hb_neg t ht0, zero_div]
    have hsub_set : Ioc ε (1 / 2) ⊆ {t : ℝ | ε < |t|} := fun t ht ↦ by
      change ε < |t|; rw [abs_of_pos (hε.1.trans ht.1)]; exact ht.1
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume ε (1 / 2) :=
      ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ fun t ht ↦ by
        rw [uIcc_of_le hε.2.le] at ht; simp only [id_eq]; linarith [hε.1, ht.1])
    have hftc : ∫ t in ε..(1 / 2 : ℝ), t⁻¹ = Real.log (1 / 2) - Real.log ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ by
          rw [uIcc_of_le hε.2.le] at ht; exact Real.hasDerivAt_log (by linarith [hε.1, ht.1]))
        hint_inv
    rw [← hftc, intervalIntegral.integral_of_le hε.2.le]
    calc ∫ t in Ioc ε (1 / 2), t⁻¹
        ≤ ∫ t in Ioc ε (1 / 2), b (0 - γ t) / t :=
            setIntegral_mono_on hint_inv.1 (hint_r.mono_set hsub_set) measurableSet_Ioc
              fun t ht ↦ by
                have ht_pos : 0 < t := hε.1.trans ht.1
                have hb1 : b (0 - γ t) = 1 := b.one_of_mem_closedBall (by
                  rw [hrIn, mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
                  have hc0 : (0 - γ t - c).ofLp 0 = 0 := by
                    simp [γ, c, oddRpow_of_pos 0 ht_pos]
                  have hc1 : (0 - γ t - c).ofLp 1 = -t := by simp [γ, c]
                  rw [Fin.sum_univ_two, hc0, hc1]
                  simp [Real.sqrt_sq_eq_abs, abs_of_pos ht_pos]
                  linarith [ht.2])
                rw [hb1, one_div]
      _ ≤ ∫ t in {t : ℝ | ε < |t|}, b (0 - γ t) / t :=
            setIntegral_mono_set hint_r
              (ae_restrict_of_forall_mem (measurableSet_abs_gt ε) hnonneg) hsub_set.eventuallySubset
  have hlog_div : Tendsto (fun ε : ℝ ↦ Real.log (1 / 2) - Real.log ε) (𝓝[>] 0) atTop := by
    have hneg_log := Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact Filter.tendsto_atTop.mpr fun M ↦ by
      filter_upwards [hneg_log.eventually_ge_atTop (M - Real.log (1 / 2))] with ε hε
      dsimp only [Function.comp_apply] at hε; linarith
  have hdiv : Tendsto (fun ε : ℝ ↦ (curvedHilbertTruncated γ f ε 0).re) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0)
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
          exact hre_ge ε hε) hlog_div
  exact not_tendsto_nhds_of_tendsto_atTop hdiv L.re hre_lim

end Sharpness

end MeasureTheory
