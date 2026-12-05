/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev
public import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Aleksandrov–Bakelman–Pucci Maximum Principle with Drift and Narrow-Domain Principle

This module extends the drift-free Aleksandrov–Bakelman–Pucci (ABP) maximum principle to
second-order linear elliptic operators in non-divergence form with lower-order drift `b ∈ Lⁿ` and
zeroth-order coefficient `c`, proving Gilbarg–Trudinger Theorem 9.1 for classical
`C²(Ω) ∩ C(closure Ω)` and strong `W^{2,n}(Ω)` / `W^{2,n}_loc(Ω)` subsolutions, together with the
two-sided `L^∞` bound, comparison principle with `Lⁿ` drift, and Berestycki–Nirenberg–Varadhan
narrow-domain and small-volume maximum principles, plus positive and sharpness witnesses.
All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PDE.MaxPrinciple.setLIntegral_image_le_lintegral_abs_det_fderiv`,
  `PDE.MaxPrinciple.setLIntegral_image_gradient_le_lintegral_abs_det_hessianOperator`,
  `PDE.MaxPrinciple.setLIntegral_ball_inv_norm_pow_add`,
  `PDE.MaxPrinciple.setLIntegral_ball_inv_norm_pow_add_euclidean`: Jacobian and radial integral
  identities.
* `PDE.MaxPrinciple.abpDriftExp`, `PDE.MaxPrinciple.abpDriftExp_def`,
  `PDE.MaxPrinciple.abpDriftScale`, `PDE.MaxPrinciple.abpDriftScale_def`,
  `PDE.MaxPrinciple.abpDriftExp_pos`, `PDE.MaxPrinciple.abpDriftScale_pos`: dimensional ABP drift
  constants.
* `PDE.MaxPrinciple.abp_weighted_measure_le_of_drift`, `PDE.MaxPrinciple.abp_le_of_drift`,
  `PDE.MaxPrinciple.abp_le_of_drift_of_c_eq_zero`, `PDE.MaxPrinciple.abp_le_of_drift_wkpLoc`,
  `PDE.MaxPrinciple.abp_le_of_drift_wkp`: classical `C²` and strong `W^{2,n}_{loc}` / `W^{2,n}`
  ABP estimates with `Lⁿ` drift.
* `PDE.MaxPrinciple.abp_abs_le_of_drift`, `PDE.MaxPrinciple.abp_comparison_of_drift`,
  `PDE.MaxPrinciple.abp_narrow_domain_max_principle`,
  `PDE.MaxPrinciple.abp_small_volume_max_principle`: two-sided bound, comparison principle, and
  BNV narrow-domain / small-volume maximum principles.
* `PDE.MaxPrinciple.abp_drift_positive_witness`,
  `PDE.MaxPrinciple.abp_narrow_domain_sharpness_witness`: positive and sharpness witnesses.
-/

public section
noncomputable section
open Filter InnerProductSpace Matrix Metric MeasureTheory Module Set Topology TopologicalSpace
open scoped ENNReal Gradient RealInnerProductSpace
namespace PDE.MaxPrinciple
/-! ### Section 1: Weighted Gradient-Image Inequality -/
section WeightedImage
/-- **Weighted Jacobian upper bound for images.** For measurable `s ⊆ E`, `g : E → ℝ≥0∞`, and
`f : E → E` with within-derivative `f'` on `s`,
`∫⁻ p in f '' s, g p ∂μ ≤ ∫⁻ y in s, ENNReal.ofReal |(f' y).det| * g (f y) ∂μ`. -/
theorem setLIntegral_image_le_lintegral_abs_det_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E} {g : E → ℝ≥0∞}
    (hs : MeasurableSet s) (hg : Measurable g) (hf' : ∀ y ∈ s, HasFDerivWithinAt f (f' y) s y) :
    ∫⁻ p in f '' s, g p ∂μ ≤ ∫⁻ y in s, ENNReal.ofReal |(f' y).det| * g (f y) ∂μ := by
  have hcont : ContinuousOn f s := fun y hy => (hf' y hy).continuousWithinAt
  have hpre : ∀ {A : Set E}, MeasurableSet A → MeasurableSet (s ∩ f ⁻¹' A) := fun {A} hA => by
    have himg : ((↑) : s → E) '' ((s.domRestrict f) ⁻¹' A) = s ∩ f ⁻¹' A := by
      ext y; exact ⟨fun ⟨⟨_, hz⟩, hzf, h⟩ => h ▸ ⟨hz, hzf⟩, fun ⟨hy, hyf⟩ => ⟨⟨y, hy⟩, hyf, rfl⟩⟩
    rw [← himg]
    exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.2
      ((continuousOn_iff_continuous_domRestrict.1 hcont).measurable hA)
  rw [lintegral_eq_iSup_eapprox_lintegral hg]
  refine iSup_le fun k => ?_
  set φ := SimpleFunc.eapprox g k
  rw [SimpleFunc.lintegral]
  have hterm : ∀ c ∈ φ.range, c * (μ.restrict (f '' s)) (φ ⁻¹' {c}) ≤
      ∫⁻ y in s ∩ f ⁻¹' (φ ⁻¹' {c}), ENNReal.ofReal |(f' y).det| * g (f y) ∂μ := by
    intro c hc
    have hcf : MeasurableSet (φ ⁻¹' {c}) := φ.measurableSet_fiber c
    have hsc : MeasurableSet (s ∩ f ⁻¹' (φ ⁻¹' {c})) := hpre hcf
    obtain ⟨p₀, rfl⟩ := SimpleFunc.mem_range.1 hc
    rw [Measure.restrict_apply hcf, inter_comm, ← image_inter_preimage]
    calc φ p₀ * μ (f '' (s ∩ f ⁻¹' (φ ⁻¹' {φ p₀})))
        ≤ φ p₀ * ∫⁻ y in s ∩ f ⁻¹' (φ ⁻¹' {φ p₀}), ENNReal.ofReal |(f' y).det| ∂μ := by
          gcongr
          exact addHaar_image_le_lintegral_abs_det_fderiv μ hsc
            fun y hy => (hf' y hy.1).mono inter_subset_left
      _ = ∫⁻ y in s ∩ f ⁻¹' (φ ⁻¹' {φ p₀}), φ p₀ * ENNReal.ofReal |(f' y).det| ∂μ := by
          rw [lintegral_const_mul' _ _ (SimpleFunc.eapprox_lt_top g k p₀).ne]
      _ ≤ ∫⁻ y in s ∩ f ⁻¹' (φ ⁻¹' {φ p₀}), ENNReal.ofReal |(f' y).det| * g (f y) ∂μ := by
          refine setLIntegral_mono' hsc fun y hy => ?_
          rw [mul_comm]
          have hle : φ p₀ ≤ g (f y) := by
            rw [← (hy.2 : φ (f y) = φ p₀), ← SimpleFunc.iSup_eapprox_apply hg (f y)]
            exact le_iSup (fun n => SimpleFunc.eapprox g n (f y)) k
          exact mul_le_mul_of_nonneg_left hle zero_le
  have hpart : (⋃ c ∈ φ.range, s ∩ f ⁻¹' (φ ⁻¹' {c})) = s := by
    ext y
    exact ⟨fun hy => by obtain ⟨_, _, h1, _⟩ := mem_iUnion₂.1 hy; exact h1,
      fun hy => mem_biUnion (SimpleFunc.mem_range_self φ (f y)) ⟨hy, rfl⟩⟩
  refine (Finset.sum_le_sum hterm).trans (Eq.le ?_)
  conv_rhs => rw [← hpart]
  exact (lintegral_biUnion_finset
    (fun _ _ _ _ hne => Disjoint.mono inter_subset_right inter_subset_right
      ((disjoint_singleton.2 hne).preimage (φ ∘ f)))
    (fun c _ => hpre (φ.measurableSet_fiber c)) _).symm

/-- **Weighted gradient-image inequality for `C²` functions.** -/
theorem setLIntegral_image_gradient_le_lintegral_abs_det_hessianOperator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω s : Set E} {u : E → ℝ} {g : E → ℝ≥0∞}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hs : MeasurableSet s) (hsΩ : s ⊆ Ω)
    (hg : Measurable g) :
    ∫⁻ p in ∇ u '' s, g p ∂μ ≤
      ∫⁻ y in s, ENNReal.ofReal |(TauCeti.hessianOperator u y).det| * g (∇ u y) ∂μ :=
  setLIntegral_image_le_lintegral_abs_det_fderiv μ hs hg fun _ hy =>
    (hu.contDiffAt (hΩ.mem_nhds (hsΩ hy))).hasFDerivAt_gradient.hasFDerivWithinAt

end WeightedImage
/-! ### Section 2: Exact Radial Integral Identity on Balls -/
section RadialIntegral

/-- **Exact radial integral identity on balls.** For `μ > 0`, `R ≥ 0`, and nontrivial `E`,
`∫⁻ p in ball 0 R, ENNReal.ofReal ((‖p‖ⁿ + μⁿ)⁻¹) = ENNReal.ofReal (ωₙ log (1 + (R / μ)ⁿ))`. -/
theorem setLIntegral_ball_inv_norm_pow_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ R : ℝ} (hμ : 0 < μ) (hR : 0 ≤ R) :
    ∫⁻ p in ball (0 : E) R,
        ENNReal.ofReal ((‖p‖ ^ finrank ℝ E + μ ^ finrank ℝ E)⁻¹) =
      ENNReal.ofReal ((volume (ball (0 : E) 1)).toReal *
        Real.log (1 + (R / μ) ^ finrank ℝ E)) := by
  set n := finrank ℝ E; have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 finrank_pos
  set ω := (volume (ball (0 : E) 1)).toReal
  have hω_eq : volume (ball (0 : E) 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hω_nonneg : 0 ≤ ω := ENNReal.toReal_nonneg
  have hmeas : Measurable (fun p : E => ENNReal.ofReal ((‖p‖ ^ n + μ ^ n)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (((continuous_norm.pow n).add continuous_const).inv₀ fun p =>
      (add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg p) n) (pow_pos hμ n)).ne').measurable
  rw [TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere (0 : E) R hmeas]
  have hslice : ∀ r ∈ Ioo (0 : ℝ) R,
      ∫⁻ y in sphere (0 : E) r, ENNReal.ofReal ((‖y‖ ^ n + μ ^ n)⁻¹) ∂μHE[n - 1] =
        ENNReal.ofReal ω * ENNReal.ofReal ((n : ℝ) * r ^ (n - 1) / (r ^ n + μ ^ n)) := by
    intro r hr
    have hconst : ∫⁻ y in sphere (0 : E) r, ENNReal.ofReal ((‖y‖ ^ n + μ ^ n)⁻¹) ∂μHE[n - 1] =
        ∫⁻ _y in sphere (0 : E) r, ENNReal.ofReal ((r ^ n + μ ^ n)⁻¹) ∂μHE[n - 1] :=
      setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy => by
        rw [mem_sphere_zero_iff_norm.1 hy]
    rw [hconst, setLIntegral_const, TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hr.1,
      hω_eq, ← ENNReal.ofReal_pow hr.1.le]
    change ENNReal.ofReal (r ^ n + μ ^ n)⁻¹ *
      ((n : ℝ≥0∞) * ENNReal.ofReal ω * ENNReal.ofReal (r ^ (n - 1))) = _
    have hpos_inv : 0 ≤ (r ^ n + μ ^ n)⁻¹ :=
      inv_nonneg.2 (add_nonneg (pow_nonneg hr.1.le n) (pow_pos hμ n).le)
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) hω_nonneg),
      ← ENNReal.ofReal_mul hpos_inv, ← ENNReal.ofReal_mul hω_nonneg]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hslice,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set h : ℝ → ℝ := fun r => (n : ℝ) * r ^ (n - 1) / (r ^ n + μ ^ n)
  have hcont_Icc : ContinuousOn h (Icc 0 R) :=
    ContinuousOn.div (continuousOn_const.mul (continuousOn_pow (n - 1)))
      ((continuousOn_pow n).add continuousOn_const) fun r hr =>
        (add_pos_of_nonneg_of_pos (pow_nonneg hr.1 n) (pow_pos hμ n)).ne'
  have hderiv : ∀ r ∈ uIcc 0 R, HasDerivAt (fun t => Real.log (t ^ n + μ ^ n)) (h r) r := by
    intro r hr; rw [uIcc_of_le hR] at hr
    have h1 : HasDerivAt (fun t : ℝ => t ^ n + μ ^ n) ((n : ℝ) * r ^ (n - 1)) r := by
      simpa using (hasDerivAt_pow n r).add_const (μ ^ n)
    simpa [h, div_eq_mul_inv] using h1.log
      (add_pos_of_nonneg_of_pos (pow_nonneg hr.1 n) (pow_pos hμ n)).ne'
  have hftc : ∫ r in (0 : ℝ)..R, h r = Real.log (1 + (R / μ) ^ n) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((uIcc_of_le hR).symm ▸ hcont_Icc).intervalIntegrable, zero_pow hn0, zero_add,
      ← Real.log_div (add_pos_of_nonneg_of_pos (pow_nonneg hR n) (pow_pos hμ n)).ne'
        (pow_pos hμ n).ne']
    congr 1; rw [div_pow]; field_simp [(pow_pos hμ n).ne']; ring
  have hIoo : ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (h r) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..R, h r) := by
    rw [intervalIntegral.integral_of_le hR, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hcont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr.1.le _))
      (add_pos_of_nonneg_of_pos (pow_nonneg hr.1.le n) (pow_pos hμ n)).le
  rw [hIoo, hftc, ← ENNReal.ofReal_mul hω_nonneg]

/-- Exact radial integral identity on balls in `EuclideanSpace ℝ ι` (`[Nonempty ι]`). -/
theorem setLIntegral_ball_inv_norm_pow_add_euclidean
    {ι : Type*} [Fintype ι] [Nonempty ι] {μ R : ℝ} (hμ : 0 < μ) (hR : 0 ≤ R) :
    ∫⁻ p in ball (0 : EuclideanSpace ℝ ι) R,
        ENNReal.ofReal ((‖p‖ ^ Fintype.card ι + μ ^ Fintype.card ι)⁻¹) =
      ENNReal.ofReal ((volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal *
        Real.log (1 + (R / μ) ^ Fintype.card ι)) := by
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace]; exact Fintype.card_pos)
  simpa only [finrank_euclideanSpace] using
    setLIntegral_ball_inv_norm_pow_add (E := EuclideanSpace ℝ ι) hμ hR

end RadialIntegral
/-! ### Section 3: Dimensional Constants and Pointwise Algebraic Core -/
section Constants
variable (ι : Type*) [Fintype ι]

/-- Exponential drift constant in the ABP estimate: `2^(n - 1) / (n^(n + 1) ωₙ)`. -/
def abpDriftExp : ℝ :=
  (2 : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι : ℝ) ^ (Fintype.card ι + 1) *
    (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal)

/-- Definitional unfolding of `abpDriftExp`. -/
theorem abpDriftExp_def : abpDriftExp ι = (2 : ℝ) ^ (Fintype.card ι - 1) /
    ((Fintype.card ι : ℝ) ^ (Fintype.card ι + 1) *
      (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal) := by unfold abpDriftExp; rfl

/-- Leading scaling constant in the ABP drift estimate: `(2^(n - 1) / (nⁿ ωₙ))^(1/n) exp(1/n)`. -/
def abpDriftScale : ℝ :=
  ((2 : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι : ℝ) ^ Fintype.card ι *
    (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal)) ^ (Fintype.card ι : ℝ)⁻¹ *
    Real.exp (Fintype.card ι : ℝ)⁻¹

/-- Definitional unfolding of `abpDriftScale`. -/
theorem abpDriftScale_def : abpDriftScale ι =
    ((2 : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι : ℝ) ^ Fintype.card ι *
      (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal)) ^ (Fintype.card ι : ℝ)⁻¹ *
      Real.exp (Fintype.card ι : ℝ)⁻¹ := by unfold abpDriftScale; rfl

/-- Positivity of `abpDriftExp ι` for nonempty `ι`. -/
theorem abpDriftExp_pos [Nonempty ι] : 0 < abpDriftExp ι := by
  have hω : 0 < (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [abpDriftExp_def]; positivity

/-- Positivity of `abpDriftScale ι` for nonempty `ι`. -/
theorem abpDriftScale_pos [Nonempty ι] : 0 < abpDriftScale ι := by
  have hω : 0 < (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [abpDriftScale_def]; positivity

end Constants
section AlgebraicCore
private lemma isOpen_diam_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {Ω : Set E} {x : E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hx : x ∈ Ω) : 0 < diam Ω :=
  diam_pos (infinite_of_mem_nhds x (hΩ.mem_nhds hx)).nontrivial hΩb

private lemma add_pow_le_two_pow_mul_pow_add {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ n ≤ (2 : ℝ) ^ (n - 1) * (a ^ n + b ^ n) := by
  have hconv := (convexOn_pow n).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (2 : ℝ)⁻¹ * a + (2 : ℝ)⁻¹ * b = (a + b) / 2 by ring, div_pow] at hconv
  have h2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc (a + b) ^ n = (2 : ℝ) ^ n * ((a + b) ^ n / 2 ^ n) := by field_simp
    _ ≤ (2 : ℝ) ^ n * (2⁻¹ * a ^ n + 2⁻¹ * b ^ n) := by gcongr
    _ = (2 : ℝ) ^ (n - 1) * (a ^ n + b ^ n) := by rw [h2]; ring

private lemma abs_det_mul_inv_norm_pow_add_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} (hT : (-T).IsPositive)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {b p : EuclideanSpace ℝ ι} {f μ : ℝ}
    (hμ : 0 < μ) (hf : f ≤ ∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i + ⟪b, p⟫) :
    |LinearMap.det T| * (‖p‖ ^ Fintype.card ι + μ ^ Fintype.card ι)⁻¹ ≤
      (2 : ℝ) ^ (Fintype.card ι - 1) / (Fintype.card ι : ℝ) ^ Fintype.card ι *
        ((‖b‖ / A.det ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι +
          (f⁻ / A.det ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι / μ ^ Fintype.card ι) := by
  set n := Fintype.card ι; have hn : 1 ≤ n := Fintype.card_pos; have hn0 : n ≠ 0 :=
    Fintype.card_ne_zero
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn; have hAdet : 0 < A.det := hA.det_pos
  set D := A.det ^ (n : ℝ)⁻¹; have hD : 0 < D := Real.rpow_pos_of_pos hAdet _
  have hDn : D ^ n = A.det := Real.rpow_inv_natCast_pow hAdet.le hn0
  have hdet := TauCeti.PDE.abs_det_le_negPart_div_card_pow_div_det hT hA
    (c := f - ⟪b, p⟫) (by linarith)
  have hneg : (f - ⟪b, p⟫)⁻ ≤ ‖b‖ * ‖p‖ + f⁻ := by
    rw [negPart_def]
    exact max_le (by linarith [real_inner_le_norm b p, neg_le_negPart f]) (by positivity)
  have hden_pos : 0 < ‖p‖ ^ n + μ ^ n :=
    add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg p) n) (pow_pos hμ n)
  set β := ‖b‖ / D; set φ := f⁻ / D
  have hβ : 0 ≤ β := div_nonneg (norm_nonneg b) hD.le
  have hφ : 0 ≤ φ := div_nonneg (negPart_nonneg f) hD.le
  have hnum : (‖b‖ * ‖p‖ + f⁻) / D = β * ‖p‖ + (φ / μ) * μ := by
    simp only [β, φ]; field_simp [hD.ne', hμ.ne']
  have hpow : (β * ‖p‖ + (φ / μ) * μ) ^ n ≤
      (2 : ℝ) ^ (n - 1) * (β ^ n + (φ / μ) ^ n) * (‖p‖ ^ n + μ ^ n) := by
    calc (β * ‖p‖ + (φ / μ) * μ) ^ n
        ≤ (2 : ℝ) ^ (n - 1) * ((β * ‖p‖) ^ n + ((φ / μ) * μ) ^ n) :=
          add_pow_le_two_pow_mul_pow_add hn (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (n - 1) * (β ^ n * ‖p‖ ^ n + (φ / μ) ^ n * μ ^ n) := by rw [mul_pow, mul_pow]
      _ ≤ (2 : ℝ) ^ (n - 1) * ((β ^ n + (φ / μ) ^ n) * (‖p‖ ^ n + μ ^ n)) := by
          gcongr
          nlinarith [mul_nonneg (pow_nonneg hβ n) (pow_pos hμ n).le,
            mul_nonneg (pow_nonneg (div_nonneg hφ hμ.le) n) (pow_nonneg (norm_nonneg p) n)]
      _ = (2 : ℝ) ^ (n - 1) * (β ^ n + (φ / μ) ^ n) * (‖p‖ ^ n + μ ^ n) := by ring
  calc |LinearMap.det T| * (‖p‖ ^ n + μ ^ n)⁻¹
      ≤ (((f - ⟪b, p⟫)⁻ / n) ^ n / A.det) * (‖p‖ ^ n + μ ^ n)⁻¹ := by gcongr
    _ ≤ (((‖b‖ * ‖p‖ + f⁻) / n) ^ n / A.det) * (‖p‖ ^ n + μ ^ n)⁻¹ := by gcongr
    _ = ((n : ℝ) ^ n)⁻¹ * ((‖b‖ * ‖p‖ + f⁻) / D) ^ n * (‖p‖ ^ n + μ ^ n)⁻¹ := by
        rw [← hDn, div_pow, div_pow]; field_simp [hD.ne', (pow_pos hnpos n).ne']
    _ = ((n : ℝ) ^ n)⁻¹ * (β * ‖p‖ + (φ / μ) * μ) ^ n * (‖p‖ ^ n + μ ^ n)⁻¹ := by rw [hnum]
    _ ≤ ((n : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (n - 1) * (β ^ n + (φ / μ) ^ n) * (‖p‖ ^ n + μ ^ n)) *
          (‖p‖ ^ n + μ ^ n)⁻¹ := by gcongr
    _ = (2 : ℝ) ^ (n - 1) / (n : ℝ) ^ n * (β ^ n + φ ^ n / μ ^ n) := by
        rw [div_pow (a := φ)]; field_simp [hden_pos.ne']

private lemma radius_le_of_forall_log_le {n : ℕ} (hn : 1 ≤ n) {K R B F : ℝ}
    (hK : 0 < K) (hR : 0 ≤ R) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hlog : ∀ μ : ℝ, 0 < μ → Real.log (1 + (R / μ) ^ n) ≤ K * (B ^ n + F ^ n / μ ^ n)) :
    R ≤ K ^ (n : ℝ)⁻¹ * Real.exp (n : ℝ)⁻¹ * Real.exp (K / n * B ^ n) * F := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 hn; have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases eq_or_lt_of_le hF with rfl | hFpos
  · rw [mul_zero]; by_contra hRpos; push Not at hRpos
    set E0 := Real.exp (K * B ^ n); set μ := R / (2 * E0 ^ (n : ℝ)⁻¹)
    have hE0 : 0 < E0 := Real.exp_pos _; have hμ : 0 < μ := by positivity
    have h1 := hlog μ hμ; simp only [zero_pow hn0, zero_div, add_zero] at h1
    have h2 : 1 + (R / μ) ^ n ≤ E0 :=
      (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.2 h1)
    have hRμ : R / μ = 2 * E0 ^ (n : ℝ)⁻¹ := by
      simp only [μ]; field_simp [hRpos.ne', (Real.rpow_pos_of_pos hE0 _).ne']
    rw [hRμ, mul_pow, Real.rpow_inv_natCast_pow hE0.le hn0] at h2
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
    nlinarith
  · set μ := K ^ (n : ℝ)⁻¹ * F; have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hK _) hFpos
    have hμn : μ ^ n = K * F ^ n := by rw [mul_pow, Real.rpow_inv_natCast_pow hK.le hn0]
    have h1 := hlog μ hμ
    rw [show K * (B ^ n + F ^ n / μ ^ n) = K * B ^ n + 1 by
      rw [hμn]; field_simp [hK.ne', (pow_pos hFpos n).ne']] at h1
    have h2 : (R / μ) ^ n ≤ Real.exp (K * B ^ n + 1) := by
      have := (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.2 h1); linarith
    have h3 : R / μ ≤ Real.exp ((K * B ^ n + 1) / n) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le hn0).1 ?_
      rw [← Real.exp_nat_mul, show (n : ℝ) * ((K * B ^ n + 1) / n) = K * B ^ n + 1 by field_simp]
      exact h2
    have h4 : R ≤ μ * Real.exp ((K * B ^ n + 1) / n) := by linarith [(div_le_iff₀ hμ).1 h3]
    rw [show Real.exp ((K * B ^ n + 1) / n) = Real.exp (K / n * B ^ n) * Real.exp (n : ℝ)⁻¹ by
      rw [← Real.exp_add]; congr 1; ring] at h4
    linarith [show μ * (Real.exp (K / n * B ^ n) * Real.exp (n : ℝ)⁻¹) =
      K ^ (n : ℝ)⁻¹ * Real.exp (n : ℝ)⁻¹ * Real.exp (K / n * B ^ n) * F by simp only [μ]; ring]

private lemma setLIntegral_drift_rhs_le {E : Type*} [MeasurableSpace E] {μm : Measure E}
    {Γ : Set E} {n : ℕ} (hn0 : n ≠ 0) {β φ : E → ℝ} {c0 μ : ℝ} (hc0 : 0 ≤ c0) (hμ : 0 < μ)
    (hb : MemLp β n (μm.restrict Γ)) (hf : MemLp φ n (μm.restrict Γ)) :
    ∫⁻ y in Γ, ENNReal.ofReal (c0 * (β y ^ n + φ y ^ n / μ ^ n)) ∂μm ≤
      ENNReal.ofReal c0 * (eLpNorm β n (μm.restrict Γ) ^ n +
        ENNReal.ofReal (μ ^ n)⁻¹ * eLpNorm φ n (μm.restrict Γ) ^ n) := by
  have hpow_le : ∀ r : ℝ, ENNReal.ofReal (r ^ n) ≤ ‖r‖ₑ ^ n := fun r => by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r)]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by rw [abs_pow]))
  have hpoint : ∀ y, ENNReal.ofReal (c0 * (β y ^ n + φ y ^ n / μ ^ n)) ≤
      ENNReal.ofReal c0 * (‖β y‖ₑ ^ n + ENNReal.ofReal (μ ^ n)⁻¹ * ‖φ y‖ₑ ^ n) := fun y => by
    rw [ENNReal.ofReal_mul hc0]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_add_le.trans (add_le_add (hpow_le _) ?_))
      zero_le
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (hpow_le _) zero_le
  refine (lintegral_mono hpoint).trans (Eq.le ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left' (hb.aestronglyMeasurable.eNorm.pow_const n),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow hn0 hb.aestronglyMeasurable,
    TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow hn0 hf.aestronglyMeasurable]

private lemma le_of_forall_weighted_ball_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ω Γ : Set (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ} {m t : ℝ}
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Γ))
    (hf : MemLp (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Γ))
    (hkey : ∀ μ : ℝ, 0 < μ →
      ∫⁻ p in ball (0 : EuclideanSpace ℝ ι) ((t - m) / diam Ω),
          ENNReal.ofReal ((‖p‖ ^ Fintype.card ι + μ ^ Fintype.card ι)⁻¹) ≤
        ∫⁻ y in Γ, ENNReal.ofReal
          ((2 : ℝ) ^ (Fintype.card ι - 1) / (Fintype.card ι : ℝ) ^ Fintype.card ι *
            ((‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι +
              ((f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι /
                μ ^ Fintype.card ι))) :
    t ≤ m + abpDriftScale ι * diam Ω *
        Real.exp (abpDriftExp ι *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict Γ)).toReal ^ Fintype.card ι) *
        (eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict Γ)).toReal := by
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace]; exact Fintype.card_pos)
  set n := Fintype.card ι; have hn : 1 ≤ n := Fintype.card_pos
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  set β := fun y => ‖b y‖ / (a y).det ^ (n : ℝ)⁻¹; set φ := fun y => (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹
  set B := (eLpNorm β n (volume.restrict Γ)).toReal
  set F := (eLpNorm φ n (volume.restrict Γ)).toReal
  rcases le_or_gt t m with htm | htm
  · have : 0 ≤ abpDriftScale ι * diam Ω * Real.exp (abpDriftExp ι * B ^ n) * F :=
      mul_nonneg (mul_nonneg (mul_nonneg (abpDriftScale_pos ι).le diam_nonneg)
        (Real.exp_pos _).le) ENNReal.toReal_nonneg
    linarith
  have hd : 0 < diam Ω := isOpen_diam_pos hΩ hΩb hx
  set R := (t - m) / diam Ω; have hR : 0 < R := div_pos (sub_pos.2 htm) hd
  set ω := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set K := (2 : ℝ) ^ (n - 1) / ((n : ℝ) ^ n * ω); have hK : 0 < K := by positivity
  have hlog : ∀ μ : ℝ, 0 < μ → Real.log (1 + (R / μ) ^ n) ≤ K * (B ^ n + F ^ n / μ ^ n) := by
    intro μ hμ; set c0 := (2 : ℝ) ^ (n - 1) / (n : ℝ) ^ n; have hc0 : 0 ≤ c0 := by positivity
    have hk := (hkey μ hμ).trans (setLIntegral_drift_rhs_le hn0 hc0 hμ hb hf)
    rw [setLIntegral_ball_inv_norm_pow_add_euclidean hμ hR.le] at hk
    have hfin : ENNReal.ofReal c0 * (eLpNorm β n (volume.restrict Γ) ^ n +
        ENNReal.ofReal (μ ^ n)⁻¹ * eLpNorm φ n (volume.restrict Γ) ^ n) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.pow_ne_top hb.eLpNorm_lt_top.ne,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hf.eLpNorm_lt_top.ne)⟩)
    have hreal := ENNReal.toReal_mono hfin hk
    have hlog_nn : 0 ≤ Real.log (1 + (R / μ) ^ n) :=
      Real.log_nonneg (by linarith [pow_nonneg (div_nonneg hR.le hμ.le) n])
    change (ENNReal.ofReal (ω * Real.log (1 + (R / μ) ^ n))).toReal ≤ _ at hreal
    rw [ENNReal.toReal_ofReal (mul_nonneg hω.le hlog_nn), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc0, ENNReal.toReal_add (ENNReal.pow_ne_top hb.eLpNorm_lt_top.ne)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hf.eLpNorm_lt_top.ne)),
      ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_pow] at hreal
    rw [← mul_le_mul_iff_right₀ hω]
    exact hreal.trans_eq (by simp only [K, c0, B, F]; field_simp [hω.ne'])
  have hR_le := radius_le_of_forall_log_le hn hK hR.le ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hlog
  have hR_eq : t - m = R * diam Ω := by simp only [R]; field_simp [hd.ne']
  rw [abpDriftScale_def ι, show abpDriftExp ι = K / n by
    rw [abpDriftExp_def]; simp only [K]; rw [pow_succ]; ring]
  linarith [mul_le_mul_of_nonneg_right hR_le hd.le]

end AlgebraicCore
/-! ### Section 4: Classical `C²` ABP Maximum Principle with Drift (Gilbarg–Trudinger Thm 9.1) -/
section ClassicalABP
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : Set (EuclideanSpace ℝ ι)} {u f c : EuclideanSpace ℝ ι → ℝ}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {m₀ : ℝ} {x : EuclideanSpace ℝ ι}

omit [DecidableEq ι] in
private lemma lt_of_mem_upperContactSet_inter_preimage
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {m : ℝ} (hx : x ∈ Ω) {y : EuclideanSpace ℝ ι}
    (hy : y ∈ TauCeti.PDE.upperContactSet u Ω ∩
      ∇ u ⁻¹' ball (0 : EuclideanSpace ℝ ι) ((u x - m) / diam Ω)) :
    m < u y := by
  have hsupp := ((TauCeti.PDE.mem_upperContactSet_iff_gradient hΩ
    (hu.differentiableOn two_ne_zero)).1 hy.1).2 x hx
  have hp : ‖∇ u y‖ < (u x - m) / diam Ω := mem_ball_zero_iff.1 hy.2
  have hd : 0 < diam Ω := by
    rcases div_pos_iff.1 ((norm_nonneg (∇ u y)).trans_lt hp) with h | h
    · exact h.2
    · exact absurd h.2 (not_lt.2 diam_nonneg)
  have hpd : ‖∇ u y‖ * diam Ω < u x - m := (lt_div_iff₀ hd).1 hp
  have hxy : ‖x - y‖ ≤ diam Ω := (dist_eq_norm x y).symm.trans_le
    (dist_le_diam_of_mem hΩb hx (TauCeti.PDE.upperContactSet_subset hy.1))
  have hcs : ⟪∇ u y, x - y⟫ ≤ ‖∇ u y‖ * diam Ω :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
  linarith

private lemma pointwise_weighted_bound_classical [Nonempty ι]
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {y : EuclideanSpace ℝ ι}
    (hy : y ∈ TauCeti.PDE.upperContactSet u Ω ∩
      ∇ u ⁻¹' ball (0 : EuclideanSpace ℝ ι) ((u x - max m₀ 0) / diam Ω))
    (ha : (a y).PosDef) (hc : c y ≤ 0)
    (hf : f y ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + ⟪b y, ∇ u y⟫ + c y * u y)
    (hx : x ∈ Ω) {μ : ℝ} (hμ : 0 < μ) :
    ENNReal.ofReal |(TauCeti.hessianOperator u y).det| *
        ENNReal.ofReal ((‖∇ u y‖ ^ Fintype.card ι + μ ^ Fintype.card ι)⁻¹) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Fintype.card ι - 1) / (Fintype.card ι : ℝ) ^ Fintype.card ι *
        ((‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι +
          ((f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι /
            μ ^ Fintype.card ι)) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have huy_pos : 0 < u y :=
    (le_max_right m₀ 0).trans_lt (lt_of_mem_upperContactSet_inter_preimage hΩb hΩ hu hx hy)
  have hcyu : c y * u y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc huy_pos.le
  have hfy : f y ≤ ∑ i, ∑ j, a y i j *
      (TauCeti.hessianOperator u y).toLinearMap (EuclideanSpace.single j 1) i + ⟪b y, ∇ u y⟫ := by
    simp only [ContinuousLinearMap.coe_coe,
      TauCeti.hessianOperator_single_apply
        (hu.contDiffAt (hΩ.mem_nhds (TauCeti.PDE.upperContactSet_subset hy.1)))]
    linarith
  exact abs_det_mul_inv_norm_pow_add_le
    (TauCeti.PDE.isPositive_neg_hessianOperator_of_mem_upperContactSet hΩ hu hy.1).toLinearMap
    ha hμ hfy

/-- **Weighted measure form of the classical ABP estimate with drift and `c ≤ 0`.** -/
theorem abp_weighted_measure_le_of_drift [Nonempty ι]
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω)
    (ha : ∀ y ∈ TauCeti.PDE.upperContactSet u Ω, (a y).PosDef)
    (hc : ∀ y ∈ TauCeti.PDE.upperContactSet u Ω, c y ≤ 0)
    (hf : ∀ y ∈ TauCeti.PDE.upperContactSet u Ω,
      f y ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ⟪b y, ∇ u y⟫ + c y * u y)
    (hm : ∀ z ∈ frontier Ω, u z ≤ m₀) (hx : x ∈ Ω) {μ : ℝ} (hμ : 0 < μ) :
    ∫⁻ p in ball (0 : EuclideanSpace ℝ ι) ((u x - max m₀ 0) / diam Ω),
        ENNReal.ofReal ((‖p‖ ^ Fintype.card ι + μ ^ Fintype.card ι)⁻¹) ≤
      ∫⁻ y in TauCeti.PDE.upperContactSet u Ω, ENNReal.ofReal
        ((2 : ℝ) ^ (Fintype.card ι - 1) / (Fintype.card ι : ℝ) ^ Fintype.card ι *
          ((‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι +
            ((f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι /
              μ ^ Fintype.card ι)) := by
  set R := (u x - max m₀ 0) / diam Ω
  set S := TauCeti.PDE.upperContactSet u Ω ∩ ∇ u ⁻¹' ball (0 : EuclideanSpace ℝ ι) R
  have hm' : ∀ z ∈ frontier Ω, u z ≤ max m₀ 0 := fun z hz => (hm z hz).trans (le_max_left m₀ 0)
  have hS_meas : MeasurableSet S :=
    (TauCeti.PDE.measurableSet_upperContactSet hΩ (hu.of_le (by norm_num))).inter
      (TauCeti.measurable_gradient u measurableSet_ball)
  have hg_meas : Measurable (fun p : EuclideanSpace ℝ ι =>
      ENNReal.ofReal ((‖p‖ ^ Fintype.card ι + μ ^ Fintype.card ι)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.pow _).add continuous_const).inv₀ fun p =>
        (add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg p) _) (pow_pos hμ _)).ne').measurable
  have hball_sub : ball (0 : EuclideanSpace ℝ ι) R ⊆ ∇ u '' S := by
    rw [image_inter_preimage]
    exact subset_inter
      (TauCeti.PDE.ball_subset_image_gradient_upperContactSet hΩb hΩ hcont
        (hu.differentiableOn two_ne_zero) hm' hx) subset_rfl
  exact (lintegral_mono_set hball_sub).trans
    ((setLIntegral_image_gradient_le_lintegral_abs_det_hessianOperator volume hΩ hu hS_meas
      (inter_subset_left.trans TauCeti.PDE.upperContactSet_subset) hg_meas).trans
      ((setLIntegral_mono' hS_meas fun y hy =>
        pointwise_weighted_bound_classical hΩb hΩ hu hy (ha y hy.1) (hc y hy.1) (hf y hy.1)
          hx hμ).trans (lintegral_mono_set inter_subset_left)))

/-- **Gilbarg–Trudinger Theorem 9.1 (Classical `C²` ABP Maximum Principle with Drift and
`c ≤ 0`).** -/
theorem abp_le_of_drift [Nonempty ι]
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω)
    (ha : ∀ y ∈ TauCeti.PDE.upperContactSet u Ω, (a y).PosDef)
    (hc : ∀ y ∈ TauCeti.PDE.upperContactSet u Ω, c y ≤ 0)
    (hf : ∀ y ∈ TauCeti.PDE.upperContactSet u Ω,
      f y ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ⟪b y, ∇ u y⟫ + c y * u y)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet u Ω)))
    (hf_lp : MemLp (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet u Ω)))
    (hm : ∀ z ∈ frontier Ω, u z ≤ m₀) (hx : x ∈ Ω) :
    u x ≤ max m₀ 0 + abpDriftScale ι * diam Ω *
        Real.exp (abpDriftExp ι *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal ^ Fintype.card ι) *
        (eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal :=
  le_of_forall_weighted_ball_le hΩb hΩ hx hb hf_lp fun _ hμ =>
    abp_weighted_measure_le_of_drift hΩb hΩ hcont hu ha hc hf hm hx hμ

/-- **Classical `C²` ABP Maximum Principle with Drift and `c = 0`** (no sign restriction
on `m₀`). -/
theorem abp_le_of_drift_of_c_eq_zero [Nonempty ι]
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω)
    (ha : ∀ y ∈ TauCeti.PDE.upperContactSet u Ω, (a y).PosDef)
    (hf : ∀ y ∈ TauCeti.PDE.upperContactSet u Ω,
      f y ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ⟪b y, ∇ u y⟫)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet u Ω)))
    (hf_lp : MemLp (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet u Ω)))
    (hm : ∀ z ∈ frontier Ω, u z ≤ m₀) (hx : x ∈ Ω) :
    u x ≤ m₀ + abpDriftScale ι * diam Ω *
        Real.exp (abpDriftExp ι *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal ^ Fintype.card ι) *
        (eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal := by
  set v : EuclideanSpace ℝ ι → ℝ := fun z => u z - m₀
  have hΓ : TauCeti.PDE.upperContactSet v Ω = TauCeti.PDE.upperContactSet u Ω := by
    ext y; simp only [TauCeti.PDE.mem_upperContactSet, v]
    exact ⟨fun ⟨hy, p, hp⟩ => ⟨hy, p, fun z hz => by linarith [hp z hz]⟩,
      fun ⟨hy, p, hp⟩ => ⟨hy, p, fun z hz => by linarith [hp z hz]⟩⟩
  have hfd : ∀ y ∈ Ω, fderiv ℝ v y = fderiv ℝ u y := fun y hy =>
    (((hu.differentiableOn two_ne_zero).differentiableAt
      (hΩ.mem_nhds hy)).hasFDerivAt.sub_const m₀).fderiv
  have hv_le := abp_le_of_drift (u := v) (a := a) (b := b) (c := fun _ => 0) (f := f) (m₀ := 0)
    hΩb hΩ (hcont.sub continuousOn_const) (hu.sub contDiffOn_const)
    (by rwa [hΓ]) (fun _ _ => le_rfl)
    (fun y hy => by
      rw [hΓ] at hy; have hyΩ := TauCeti.PDE.upperContactSet_subset hy
      have h2 : fderiv ℝ (fderiv ℝ v) y = fderiv ℝ (fderiv ℝ u) y :=
        Filter.EventuallyEq.fderiv_eq (by
          filter_upwards [hΩ.mem_nhds hyΩ] with z hz; exact hfd z hz)
      rw [h2, show ∇ v y = ∇ u y by simp only [gradient, hfd y hyΩ], zero_mul, add_zero]
      exact hf y hy)
    (by rwa [hΓ]) (by rwa [hΓ]) (fun z hz => sub_nonpos.2 (hm z hz)) hx
  rw [hΓ, max_self, zero_add] at hv_le; simp only [v] at hv_le; linarith

end ClassicalABP
/-! ### Section 5: Strong `W^{2,n}` and `W^{2,n}_loc` ABP with Drift and `c ≤ 0` -/
section SobolevABP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma limsup_weighted_indicator_le {Ω : Set E} {u : E → ℝ} {U : ℕ → Set E}
    {v : ℕ → E → ℝ} {D₁ : E → E} {H : E → E →L[ℝ] E} {r μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hUo : ∀ k, IsOpen (U k)) (hUΩ : ∀ k, U k ⊆ Ω)
    (hUball : ∀ z ∈ Ω, ∃ ρ > 0, ∀ᶠ k in atTop, closedBall z ρ ⊆ U k)
    (hv : ∀ k, ContDiff ℝ 2 (v k))
    (hvu : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ U k, |v k z - u z| ≤ ε)
    {y : E} (hD₁ : y ∈ Ω → Tendsto (fun k => ∇ (v k) y) atTop (𝓝 (D₁ y)))
    (hH : y ∈ Ω → Tendsto (fun k => TauCeti.hessianOperator (v k) y) atTop (𝓝 (H y))) :
    limsup (fun k =>
      (TauCeti.PDE.upperContactSet (v k) (U k) ∩ ∇ (v k) ⁻¹' ball 0 r).indicator
        (fun z => ENNReal.ofReal |(TauCeti.hessianOperator (v k) z).det| *
          ENNReal.ofReal ((‖∇ (v k) z‖ ^ finrank ℝ E + μ₀ ^ finrank ℝ E)⁻¹)) y) atTop ≤
    ({z | z ∈ Ω ∧ D₁ z ∈ closedBall (0 : E) r ∧ ∀ w ∈ Ω, u w ≤ u z + ⟪D₁ z, w - z⟫} ∩
      {z | (-H z).IsPositive}).indicator
      (fun z => ENNReal.ofReal |(H z).det| *
        ENNReal.ofReal ((‖D₁ z‖ ^ finrank ℝ E + μ₀ ^ finrank ℝ E)⁻¹)) y := by
  by_cases hfreq : ∃ᶠ k in atTop,
      y ∈ TauCeti.PDE.upperContactSet (v k) (U k) ∩ ∇ (v k) ⁻¹' ball 0 r
  · obtain ⟨k₀, hk₀⟩ := hfreq.exists
    have hyΩ : y ∈ Ω := hUΩ k₀ (TauCeti.PDE.upperContactSet_subset hk₀.1)
    have hconv : ∀ z ∈ Ω, Tendsto (fun k => v k z) atTop (𝓝 (u z)) := fun z hz => by
      obtain ⟨ρ, hρ, hsb⟩ := hUball z hz
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hsb, hvu (ε / 2) (half_pos hε)] with k hk hk'
      rw [Real.dist_eq]; exact (hk' z (hk (mem_closedBall_self hρ.le))).trans_lt (half_lt_self hε)
    have hD₁y := hD₁ hyΩ; have hHy := hH hyΩ
    have hD₁_ball : D₁ y ∈ closedBall (0 : E) r :=
      isClosed_closedBall.mem_of_frequently_of_tendsto
        (hfreq.mono fun _ hk => ball_subset_closedBall hk.2) hD₁y
    have hsupp : ∀ w ∈ Ω, u w ≤ u y + ⟪D₁ y, w - y⟫ := fun w hw => by
      obtain ⟨ρ, hρ, hwb⟩ := hUball w hw
      have hfreq' : ∃ᶠ k in atTop, v k w ≤ v k y + ⟪∇ (v k) y, w - y⟫ :=
        (hfreq.and_eventually hwb).mono fun k ⟨hk, hkw⟩ =>
          ((TauCeti.PDE.mem_upperContactSet_iff_gradient (hUo k)
            ((hv k).differentiable two_ne_zero).differentiableOn).1 hk.1).2 w
              (hkw (mem_closedBall_self hρ.le))
      obtain ⟨σ, hσ, hσle⟩ := extraction_of_frequently_atTop hfreq'
      exact le_of_tendsto_of_tendsto ((hconv w hw).comp hσ.tendsto_atTop)
        (((hconv y hyΩ).add (hD₁y.inner tendsto_const_nhds)).comp hσ.tendsto_atTop)
        (Eventually.of_forall hσle)
    have hHpos : (-H y).IsPositive :=
      ((ContinuousLinearMapWOT.isClosed_setOf_isPositive.preimage
        ContinuousLinearMapWOT.continuous_ofCLM).preimage
          continuous_neg).mem_of_frequently_of_tendsto
        (hfreq.mono fun k hk => TauCeti.PDE.isPositive_neg_hessianOperator_of_mem_upperContactSet
          (hUo k) (hv k).contDiffOn hk.1) hHy
    have hy_mem : y ∈ {z | z ∈ Ω ∧ D₁ z ∈ closedBall (0 : E) r ∧
        ∀ w ∈ Ω, u w ≤ u z + ⟪D₁ z, w - z⟫} ∩ {z | (-H z).IsPositive} :=
      ⟨⟨hyΩ, hD₁_ball, hsupp⟩, hHpos⟩
    rw [indicator_of_mem hy_mem]
    refine (limsup_le_limsup (Eventually.of_forall fun k => indicator_le_self _ _ y)).trans
      (le_of_eq ?_)
    have hdet_t : Tendsto (fun k => ENNReal.ofReal |(TauCeti.hessianOperator (v k) y).det|)
        atTop (𝓝 (ENNReal.ofReal |(H y).det|)) :=
      ((ENNReal.continuous_ofReal.comp
        (continuous_abs.comp ContinuousLinearMap.continuous_det)).tendsto _).comp hHy
    have hg_cont : Continuous (fun p : E =>
        ENNReal.ofReal ((‖p‖ ^ finrank ℝ E + μ₀ ^ finrank ℝ E)⁻¹)) :=
      ENNReal.continuous_ofReal.comp (((continuous_norm.pow _).add continuous_const).inv₀ fun p =>
        (add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg p) _) (pow_pos hμ₀ _)).ne')
    exact (ENNReal.Tendsto.mul hdet_t (Or.inr ENNReal.ofReal_ne_top)
      ((hg_cont.tendsto _).comp hD₁y) (Or.inr ENNReal.ofReal_ne_top)).limsup_eq
  · rw [not_frequently] at hfreq
    refine (limsup_le_limsup (hfreq.mono fun k hk => ?_)).trans (limsup_const_bot.trans_le bot_le)
    rw [indicator_of_notMem hk]; exact le_rfl

private lemma weighted_ball_le_of_tendsto [Nontrivial E]
    {Ω : Set E} {ū : E → ℝ} {x : E} {m r s μ₀ : ℝ}
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hs : s < r) (hr : r ≤ (ū x - m) / diam Ω) (hμ₀ : 0 < μ₀)
    {U : ℕ → Set E} (hUo : ∀ k, IsOpen (U k)) (hUΩ : ∀ k, U k ⊆ Ω)
    (hUball : ∀ z ∈ Ω, ∃ ρ > 0, ∀ᶠ k in atTop, closedBall z ρ ⊆ U k)
    {v : ℕ → E → ℝ} (hv : ∀ k, ContDiff ℝ 2 (v k))
    (hvu : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ U k, |v k z - ū z| ≤ ε)
    (hvm : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ frontier (U k), v k z ≤ m + ε)
    {D₁ : E → E} {H : E → E →L[ℝ] E}
    (hD₁m : AEStronglyMeasurable D₁ (volume.restrict Ω))
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hD₁_fin : ∫⁻ y in Ω, ‖D₁ y‖ₑ ^ finrank ℝ E ≠ ∞)
    (hH_fin : ∫⁻ y in Ω, ‖H y‖ₑ ^ finrank ℝ E ≠ ∞)
    (hvD₁ : Tendsto (fun k => ∫⁻ y in U k, ‖∇ (v k) y - D₁ y‖ₑ ^ finrank ℝ E) atTop (𝓝 0))
    (hvH : Tendsto (fun k => ∫⁻ y in U k, ‖TauCeti.hessianOperator (v k) y - H y‖ₑ ^ finrank ℝ E)
      atTop (𝓝 0)) :
    ∫⁻ q in ball (0 : E) s, ENNReal.ofReal ((‖q‖ ^ finrank ℝ E + μ₀ ^ finrank ℝ E)⁻¹) ≤
      ∫⁻ y in {y | y ∈ Ω ∧ D₁ y ∈ closedBall (0 : E) r ∧ ∀ z ∈ Ω, ū z ≤ ū y + ⟪D₁ y, z - y⟫},
        {y | (-H y).IsPositive}.indicator
          (fun y => ENNReal.ofReal |(H y).det| *
            ENNReal.ofReal ((‖D₁ y‖ ^ finrank ℝ E + μ₀ ^ finrank ℝ E)⁻¹)) y := by
  set n := finrank ℝ E; have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 finrank_pos
  have hmeasH : ∀ k, Measurable (TauCeti.hessianOperator (v k)) := fun k => by
    simpa only [funext (TauCeti.fderiv_gradient (v k))] using measurable_fderiv ℝ (∇ (v k))
  obtain ⟨α, hα, ⟨G, hGfin, hG⟩, hconvH⟩ :=
    TauCeti.exists_strictMono_enorm_pow_le_and_ae_tendsto_of_tendsto_lintegral hn0
      hΩ.measurableSet (fun k => (hUo k).measurableSet) hUΩ
      (fun z hz => (hUball z hz).elim fun ρ ⟨hρ, hsb⟩ =>
        hsb.mono fun k hk => hk (mem_closedBall_self hρ.le))
      (fun k => (hmeasH k).aestronglyMeasurable) hHm hH_fin hvH
  obtain ⟨β, hβ, -, hconvD₁⟩ :=
    TauCeti.exists_strictMono_enorm_pow_le_and_ae_tendsto_of_tendsto_lintegral hn0
      hΩ.measurableSet (fun j => (hUo (α j)).measurableSet) (fun j => hUΩ (α j))
      (fun z hz => (hUball z hz).elim fun ρ ⟨hρ, hsb⟩ =>
        (hα.tendsto_atTop.eventually hsb).mono fun j hj => hj (mem_closedBall_self hρ.le))
      (fun j => (TauCeti.measurable_gradient (v (α j))).aestronglyMeasurable)
      hD₁m hD₁_fin (hvD₁.comp hα.tendsto_atTop)
  set ψ := α ∘ β; have hψt : Tendsto ψ atTop atTop := hα.tendsto_atTop.comp hβ.tendsto_atTop
  set Γ : ℕ → Set E := fun j =>
    TauCeti.PDE.upperContactSet (v (ψ j)) (U (ψ j)) ∩ ∇ (v (ψ j)) ⁻¹' ball 0 r
  set wμ : E → ℝ≥0∞ := fun q => ENNReal.ofReal ((‖q‖ ^ n + μ₀ ^ n)⁻¹)
  have hwμ_meas : Measurable wμ :=
    ENNReal.measurable_ofReal.comp (((continuous_norm.pow n).add continuous_const).inv₀ fun q =>
      (add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg q) n) (pow_pos hμ₀ n)).ne').measurable
  set g : ℕ → E → ℝ≥0∞ := fun j => (Γ j).indicator fun y =>
    ENNReal.ofReal |(TauCeti.hessianOperator (v (ψ j)) y).det| * wμ (∇ (v (ψ j)) y)
  have hΓ : ∀ j, MeasurableSet (Γ j) := fun j =>
    (TauCeti.PDE.measurableSet_upperContactSet (hUo _) ((hv _).contDiffOn.of_le one_le_two)).inter
      (TauCeti.measurable_gradient _ measurableSet_ball)
  have hg_meas : ∀ j, Measurable (g j) := fun j =>
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (hmeasH _)))).mul
      (hwμ_meas.comp (TauCeti.measurable_gradient _))).indicator (hΓ j)
  set G' : E → ℝ≥0∞ := fun y => ENNReal.ofReal (μ₀ ^ n)⁻¹ * G y
  have hG'fin : ∫⁻ y, G' y ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin
  have hgG' : ∀ j y, g j y ≤ G' y := fun j y => by
    by_cases hy : y ∈ Γ j
    · simp only [g, indicator_of_mem hy]
      have hdet_le : ENNReal.ofReal |(TauCeti.hessianOperator (v (ψ j)) y).det| ≤ G y := by
        refine le_trans ?_ (hG (β j) y (TauCeti.PDE.upperContactSet_subset hy.1))
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (TauCeti.hessianOperator (v (ψ j)) y).abs_det_le_opNorm_pow
      have hw_le : wμ (∇ (v (ψ j)) y) ≤ ENNReal.ofReal (μ₀ ^ n)⁻¹ := ENNReal.ofReal_le_ofReal
        (inv_anti₀ (pow_pos hμ₀ n) (by linarith [pow_nonneg (norm_nonneg (∇ (v (ψ j)) y)) n]))
      exact (mul_le_mul' hdet_le hw_le).trans_eq (mul_comm _ _)
    · simp only [g, indicator_of_notMem hy]; exact zero_le
  have hlim : ∀ᵐ y, limsup (fun j => g j y) atTop ≤
      ({y | y ∈ Ω ∧ D₁ y ∈ closedBall (0 : E) r ∧ ∀ z ∈ Ω, ū z ≤ ū y + ⟪D₁ y, z - y⟫} ∩
        {y | (-H y).IsPositive}).indicator (fun y => ENNReal.ofReal |(H y).det| * wμ (D₁ y)) y := by
    filter_upwards [hconvH, hconvD₁] with y hyH hyD₁
    exact limsup_weighted_indicator_le hμ₀ (fun _ => hUo _) (fun _ => hUΩ _)
      (fun z hz => (hUball z hz).imp fun ρ ⟨hρ, h⟩ => ⟨hρ, hψt.eventually h⟩) (fun _ => hv _)
      (fun ε hε => hψt.eventually (hvu ε hε)) hyD₁ (fun hyΩ => (hyH hyΩ).comp hβ.tendsto_atTop)
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [ball_eq_empty.2 hs0, setLIntegral_empty]; exact zero_le
  have hd : 0 < diam Ω := isOpen_diam_pos hΩ hΩb hx
  set ε := ((ū x - m) / diam Ω - s) * diam Ω / 2
  have hε : 0 < ε := by have : 0 < (ū x - m) / diam Ω - s := sub_pos.2 (hs.trans_le hr); positivity
  have hsε : s = (ū x - m - 2 * ε) / diam Ω := by simp only [ε]; field_simp [hd.ne']; ring
  obtain ⟨ρ, hρ, hxball⟩ := hUball x hx
  have hev : ∀ᶠ j in atTop, ∫⁻ q in ball (0 : E) s, wμ q ≤ ∫⁻ y, g j y := by
    filter_upwards [hψt.eventually hxball, hψt.eventually (hvu ε hε),
      hψt.eventually (hvm ε hε)] with j hj hju hjm
    have hxU : x ∈ U (ψ j) := hj (mem_closedBall_self hρ.le)
    have hdU : 0 < diam (U (ψ j)) := isOpen_diam_pos (hUo _) (hΩb.subset (hUΩ _)) hxU
    have hsU : s ≤ (v (ψ j) x - (m + ε)) / diam (U (ψ j)) := by
      have ha : 0 < ū x - m - 2 * ε := (div_pos_iff_of_pos_right hd).1 (hsε ▸ hs0)
      rw [hsε]
      exact (div_le_div_of_nonneg_left ha.le hdU (diam_mono (hUΩ _) hΩb)).trans
        (div_le_div_of_nonneg_right (by linarith [(abs_le.1 (hju x hxU)).1]) hdU.le)
    have hball_sub : ball (0 : E) s ⊆ ∇ (v (ψ j)) '' Γ j := by
      rw [image_inter_preimage]
      exact subset_inter ((ball_subset_ball hsU).trans
        (TauCeti.PDE.ball_subset_image_gradient_upperContactSet (hΩb.subset (hUΩ _)) (hUo _)
          (hv _).continuous.continuousOn ((hv _).differentiable two_ne_zero).differentiableOn
          hjm hxU)) (ball_subset_ball hs.le)
    rw [lintegral_indicator (hΓ j)]
    exact (lintegral_mono_set hball_sub).trans
      (setLIntegral_image_gradient_le_lintegral_abs_det_hessianOperator volume (hUo _)
        (hv _).contDiffOn (hΓ j) (inter_subset_left.trans TauCeti.PDE.upperContactSet_subset)
        hwμ_meas)
  exact (le_limsup_of_frequently_le hev.frequently).trans
    ((limsup_lintegral_le G' hg_meas (fun j => ae_of_all _ (hgG' j)) hG'fin).trans
      ((lintegral_mono_ae hlim).trans
        (by rw [← indicator_indicator]; exact lintegral_indicator_le _ _)))

private lemma weighted_ball_le_lintegral_of_wkp [Nontrivial E]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ū : E → ℝ} {x : E} {m r s μ₀ : ℝ}
    (hΩb : Bornology.IsBounded (Ω : Set E)) (hp : p = finrank ℝ E)
    (u : TauCeti.Wkp volume Ω p 2) (hcont : ContinuousOn ū (closure Ω))
    (hū : (TauCeti.Wkp.value 2 u : E → ℝ) =ᵐ[volume.restrict Ω] ū)
    (hm : ∀ z ∈ frontier (Ω : Set E), ū z ≤ m)
    (hx : x ∈ Ω) (hs : s < r) (hr : r ≤ (ū x - m) / diam (Ω : Set E)) (hμ₀ : 0 < μ₀) :
    ∫⁻ q in ball (0 : E) s, ENNReal.ofReal ((‖q‖ ^ finrank ℝ E + μ₀ ^ finrank ℝ E)⁻¹) ≤
      ∫⁻ y in {y | y ∈ (Ω : Set E) ∧
          (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) y : E) ∈
            closedBall (0 : E) r ∧
          ∀ z ∈ (Ω : Set E), ū z ≤
            ū y + ⟪(TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) y : E), z - y⟫},
        {y | (-(TauCeti.Wkp.iteratedGradient 1 u y : E →L[ℝ] E)).IsPositive}.indicator
          (fun y => ENNReal.ofReal |(TauCeti.Wkp.iteratedGradient 1 u y : E →L[ℝ] E).det| *
            ENNReal.ofReal ((‖(TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) y : E)‖ ^
              finrank ℝ E + μ₀ ^ finrank ℝ E)⁻¹)) y := by
  subst hp; set n := finrank ℝ E; have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 finrank_pos
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun _ => Nat.one_div_pos_of_nat
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set U : ℕ → Set E := fun k => {y | δ k < infDist y (Ω : Set E)ᶜ}
  set φ : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨δ k / 4, δ k / 2, by have := hδ k; positivity, by have := hδ k; linarith⟩
  have hφ0 : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by simpa using hδ0.div_const 2
  set v : ℕ → E → ℝ := fun k => TauCeti.Wkp.smoothField (φ k) (TauCeti.Wkp.value 2 u)
  have hball : ∀ k, ∀ {y : E}, δ k ≤ infDist y (Ω : Set E)ᶜ → closedBall y (φ k).rOut ⊆ Ω :=
    fun k _ hy => (closedBall_subset_ball ((half_lt_self (hδ k)).trans_le hy)).trans
      ball_infDist_compl_subset
  have hUo : ∀ k, IsOpen (U k) := fun _ => isOpen_lt continuous_const (continuous_infDist_pt _)
  have hUΩ : ∀ k, U k ⊆ Ω :=
    fun k _ hy => ball_infDist_compl_subset (mem_ball_self ((hδ k).trans hy))
  have hclose : ∀ ε > 0, ∀ᶠ k in atTop, ∀ y, closedBall y (φ k).rOut ⊆ Ω → |v k y - ū y| ≤ ε := by
    intro ε hε
    obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hΩb.isCompact_closure.uniformContinuousOn_of_continuous hcont) ε hε
    filter_upwards [hφ0.eventually (gt_mem_nhds hρ)] with k hk y hy
    rw [← Real.dist_eq]
    exact TauCeti.Wkp.dist_smoothField_le (φ k) hū (ball_subset_closedBall.trans hy) fun z hz =>
      (h z (subset_closure (hy (ball_subset_closedBall hz))) y
        (subset_closure (hy (mem_closedBall_self (φ k).rOut_pos.le))) (hz.trans hk)).le
  have hvm : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ frontier (U k), v k z ≤ m + ε := by
    intro ε hε
    obtain ⟨d, hd, hdm⟩ := Ω.isOpen.exists_pos_forall_lt_add_of_infDist_lt hΩb
      (nonempty_of_mem hΩb.compl) hcont hm (half_pos hε)
    filter_upwards [hδ0.eventually (gt_mem_nhds hd), hclose (ε / 2) (half_pos hε)] with
      k hk hk' z hz
    have hz' : δ k = infDist z (Ω : Set E)ᶜ :=
      frontier_lt_subset_eq continuous_const (continuous_infDist_pt _) hz
    have := hdm z (hball k hz'.le (mem_closedBall_self (φ k).rOut_pos.le)) (hz' ▸ hk)
    linarith [(abs_le.1 (hk' z (hball k hz'.le))).2]
  have hvH : Tendsto (fun k => ∫⁻ y in U k,
      ‖TauCeti.hessianOperator (v k) y - (TauCeti.Wkp.iteratedGradient 1 u y : E →L[ℝ] E)‖ₑ ^ n)
      atTop (𝓝 0) := by
    have h := (ENNReal.continuous_pow n).tendsto 0 |>.comp
      (TauCeti.Wkp.tendsto_eLpNorm_smoothField_sub (ENNReal.natCast_ne_top n) hφ0
        (TauCeti.Wkp.iteratedGradient 1 u))
    rw [zero_pow hn0] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => ?_
    rw [Function.comp_apply, ← TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow hn0
      ((TauCeti.Wkp.contDiff_smoothField _ _).continuous.aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable _))]
    refine (setLIntegral_congr_fun (hUo k).measurableSet fun y hy => ?_).trans_le
      (lintegral_mono_set (hUΩ k))
    rw [← TauCeti.fderiv_gradient,
      TauCeti.Wkp.fderiv_gradient_smoothField_value u (φ k) (hball k hy.le), Pi.sub_apply]
  have hvD₁ : Tendsto (fun k => ∫⁻ y in U k,
      ‖∇ (v k) y - (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) y : E)‖ₑ ^ n)
      atTop (𝓝 0) := by
    have h := (ENNReal.continuous_pow n).tendsto 0 |>.comp
      (TauCeti.Wkp.tendsto_eLpNorm_smoothField_sub (ENNReal.natCast_ne_top n) hφ0
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)))
    rw [zero_pow hn0] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => ?_
    rw [Function.comp_apply, ← TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow hn0
      ((TauCeti.Wkp.contDiff_smoothField _ _).continuous.aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable _))]
    refine (setLIntegral_congr_fun (hUo k).measurableSet fun y hy => ?_).trans_le
      (lintegral_mono_set (hUΩ k))
    have hgrad_eq : ∇ (v k) y = TauCeti.Wkp.smoothField (φ k)
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) y := by
      rw [show v k =
        TauCeti.Wkp.smoothField (φ k) (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u))
        from by simp only [v, TauCeti.Wkp.value_succ 1 u]]
      exact TauCeti.Wkp.gradient_smoothField (TauCeti.Wkp.lowerOrder 1 u) (φ k) y (hball k hy.le)
    rw [hgrad_eq, Pi.sub_apply]
  exact weighted_ball_le_of_tendsto hΩb Ω.isOpen hx hs hr hμ₀ hUo hUΩ
    (fun z hz => Ω.isOpen.exists_eventually_closedBall_subset_setOf_lt_infDist
      (nonempty_of_mem hΩb.compl) hδ0 hz)
    (fun k => contDiff_infty.1 (TauCeti.Wkp.contDiff_smoothField _ _) 2)
    (fun ε hε => (hclose ε hε).mono fun k hk z hz => hk z (hball k (le_of_lt hz)))
    hvm (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    (by rw [TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow hn0 (Lp.aestronglyMeasurable _)]
        exact ENNReal.pow_ne_top (Lp.eLpNorm_lt_top _).ne)
    (by rw [TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow hn0 (Lp.aestronglyMeasurable _)]
        exact ENNReal.pow_ne_top (Lp.eLpNorm_lt_top _).ne)
    hvD₁ hvH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : Opens (EuclideanSpace ℝ ι)} {ū f c : EuclideanSpace ℝ ι → ℝ}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {m₀ : ℝ}
  {x : EuclideanSpace ℝ ι} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Gilbarg–Trudinger Theorem 9.1 for local strong subsolutions (`W^{2,n}_loc` with drift and
`c ≤ 0`).** -/
theorem abp_le_of_drift_wkpLoc
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hp : p = Fintype.card ι)
    (hcont : ContinuousOn ū (closure Ω))
    (hloc : ∀ K ⊆ (Ω : Set (EuclideanSpace ℝ ι)), IsCompact K →
      ∃ (V : Opens (EuclideanSpace ℝ ι)) (v : TauCeti.Wkp volume V p 2), K ⊆ V ∧
        (TauCeti.Wkp.value 2 v : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict V] ū ∧
        ∀ᵐ y ∂volume.restrict (TauCeti.PDE.upperContactSet ū Ω ∩ V),
          f y ≤ ∑ i, ∑ j, a y i j *
              TauCeti.Wkp.iteratedGradient 1 v y (EuclideanSpace.single j 1) i +
            ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 v) y⟫ + c y * ū y)
    (ha : ∀ᵐ y ∂volume.restrict (TauCeti.PDE.upperContactSet ū Ω), (a y).PosDef)
    (hc : ∀ᵐ y ∂volume.restrict (TauCeti.PDE.upperContactSet ū Ω), c y ≤ 0)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet ū Ω)))
    (hf_lp : MemLp (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet ū Ω)))
    (hm : ∀ z ∈ frontier (Ω : Set (EuclideanSpace ℝ ι)), ū z ≤ m₀) (hx : x ∈ Ω) :
    ū x ≤ max m₀ 0 + abpDriftScale ι * diam (Ω : Set (EuclideanSpace ℝ ι)) *
        Real.exp (abpDriftExp ι *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict (TauCeti.PDE.upperContactSet ū Ω))).toReal ^ Fintype.card ι) *
        (eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict (TauCeti.PDE.upperContactSet ū Ω))).toReal := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by
    have h := (Fact.out : 1 ≤ p); rw [hp] at h; exact_mod_cast h)
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace]; exact Fintype.card_pos)
  set n := Fintype.card ι; set m := max m₀ 0
  have hm' : ∀ z ∈ frontier (Ω : Set (EuclideanSpace ℝ ι)), ū z ≤ m :=
    fun z hz => (hm z hz).trans (le_max_left m₀ 0)
  refine le_of_forall_weighted_ball_le hΩb Ω.isOpen hx hb hf_lp fun μ hμ => ?_
  set R := (ū x - m) / diam (Ω : Set (EuclideanSpace ℝ ι))
  rcases le_or_gt R 0 with hR0 | hRpos
  · rw [ball_eq_empty.2 hR0, setLIntegral_empty]; exact zero_le
  have hd : 0 < diam (Ω : Set (EuclideanSpace ℝ ι)) := isOpen_diam_pos Ω.isOpen hΩb hx
  set RHS : ℝ≥0∞ := ∫⁻ y in TauCeti.PDE.upperContactSet ū Ω, ENNReal.ofReal
    ((2 : ℝ) ^ (n - 1) / (n : ℝ) ^ n *
      ((‖b y‖ / (a y).det ^ (n : ℝ)⁻¹) ^ n + ((f y)⁻ / (a y).det ^ (n : ℝ)⁻¹) ^ n / μ ^ n))
  have hsub : ∀ s : ℝ, 0 < s → s < R →
      ∫⁻ q in ball (0 : EuclideanSpace ℝ ι) s, ENNReal.ofReal ((‖q‖ ^ n + μ ^ n)⁻¹) ≤ RHS := by
    intro s hs0 hsR; set s' := (s + R) / 2
    have hss' : s < s' := by simp only [s']; linarith
    have hs'R : s' < R := by simp only [s']; linarith
    set c₀ := ū x - s' * diam (Ω : Set (EuclideanSpace ℝ ι))
    have hmc₀ : m < c₀ := by have := (lt_div_iff₀ hd).1 hs'R; simp only [c₀]; linarith
    set K := closure (Ω : Set (EuclideanSpace ℝ ι)) ∩ ū ⁻¹' Ici c₀
    have hKc : IsClosed K := hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    have hKΩ : K ⊆ Ω := fun y ⟨hy, hcy⟩ => by_contra fun h =>
      (hm' y ⟨hy, by rwa [Ω.isOpen.interior_eq]⟩).not_gt (hmc₀.trans_le hcy)
    obtain ⟨V, v, hKV, hvū, hvf⟩ :=
      hloc K hKΩ (hΩb.isCompact_closure.of_isClosed_subset hKc inter_subset_left)
    set S : Opens (EuclideanSpace ℝ ι) :=
      ⟨Ω ∩ ū ⁻¹' Ioi c₀, (hcont.mono subset_closure).isOpen_inter_preimage Ω.isOpen isOpen_Ioi⟩
    have hSK : (S : Set (EuclideanSpace ℝ ι)) ⊆ K :=
      fun y hy => ⟨subset_closure hy.1, le_of_lt hy.2⟩
    have hSV : S ≤ V := hSK.trans hKV
    have hxS : x ∈ S := ⟨hx, by simp only [c₀, mem_preimage, mem_Ioi]; nlinarith⟩
    set w := TauCeti.Wkp.restrictL hSV 2 v
    have hwū : (TauCeti.Wkp.value 2 w : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict S] ū :=
      (TauCeti.Wkp.value_restrictL_ae hSV 2 v).trans (ae_restrict_of_ae_restrict_of_subset hSV hvū)
    have hmS : ∀ z ∈ frontier (S : Set (EuclideanSpace ℝ ι)), ū z ≤ c₀ := fun z hz =>
      not_lt.1 fun h => hz.2 (by
        rw [S.isOpen.interior_eq]; exact ⟨hKΩ (hKc.closure_subset_iff.2 hSK hz.1), h⟩)
    have hs'S : s' ≤ (ū x - c₀) / diam (S : Set (EuclideanSpace ℝ ι)) := by
      rw [le_div_iff₀ (isOpen_diam_pos S.isOpen (hΩb.subset inter_subset_left) hxS)]
      simp only [c₀, sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left (diam_mono inter_subset_left hΩb) (hs0.trans hss').le
    set ΓS := {y | y ∈ (S : Set (EuclideanSpace ℝ ι)) ∧
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) y : EuclideanSpace ℝ ι) ∈
        closedBall (0 : EuclideanSpace ℝ ι) s' ∧
      ∀ z ∈ (S : Set (EuclideanSpace ℝ ι)), ū z ≤
        ū y + ⟪(TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) y :
          EuclideanSpace ℝ ι), z - y⟫}
    have hΓS : ΓS ⊆ TauCeti.PDE.upperContactSet ū Ω ∩ S := fun y ⟨hyS, hq, hsupp⟩ =>
      ⟨TauCeti.PDE.mem_upperContactSet_of_forall_le_add_inner hΩb inter_subset_left
        (fun z hz hzS => not_lt.1 fun h => hzS ⟨hz, h⟩) hxS hyS
        (by simpa only [c₀, sub_sub_cancel] using
          mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hq) diam_nonneg) hsupp, hyS⟩
    have h1 := weighted_ball_le_lintegral_of_wkp (hΩb.subset inter_subset_left)
      (by rw [hp, finrank_euclideanSpace]) w (hcont.mono (closure_mono inter_subset_left))
      hwū hmS hxS hss' hs'S hμ
    simp only [finrank_euclideanSpace] at h1
    refine h1.trans ((lintegral_mono_ae ?_).trans
      (lintegral_mono_set (hΓS.trans inter_subset_left)))
    have hwaeH : (TauCeti.Wkp.iteratedGradient 1 w :
        EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =ᵐ[volume.restrict ΓS]
        TauCeti.Wkp.iteratedGradient 1 v := ae_restrict_of_ae_restrict_of_subset
      (hΓS.trans inter_subset_right) (TauCeti.Wkp.iteratedGradient_restrictL_ae hSV 1 v)
    have hwaeG : (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) :
        EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =ᵐ[volume.restrict ΓS]
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 v) := by
      rw [TauCeti.Wkp.lowerOrder_restrictL]
      exact ae_restrict_of_ae_restrict_of_subset (hΓS.trans inter_subset_right)
        (TauCeti.Wkp.iteratedGradient_restrictL_ae hSV 0 (TauCeti.Wkp.lowerOrder 1 v))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hΓS.trans inter_subset_left) ha,
      ae_restrict_of_ae_restrict_of_subset (hΓS.trans inter_subset_left) hc,
      ae_restrict_of_ae_restrict_of_subset (hΓS.trans (inter_subset_inter_right _ hSV)) hvf,
      hwaeH, hwaeG, ae_restrict_of_ae_restrict_of_subset (hΓS.trans inter_subset_right)
        (ae_restrict_mem S.isOpen.measurableSet)] with y hay hcy hfy hH_eq hG_eq hyS
    by_cases hpos : (-(TauCeti.Wkp.iteratedGradient 1 w y :
        EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).IsPositive
    · rw [indicator_of_mem hpos, ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcyu : c y * ū y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcy ((le_max_right m₀ 0).trans_lt (hmc₀.trans hyS.2)).le
      have hTpos : (-(TauCeti.Wkp.iteratedGradient 1 w y :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).toLinearMap).IsPositive := by
        rw [← ContinuousLinearMap.toLinearMap_neg]; exact hpos.toLinearMap
      have hfy' : f y ≤ ∑ i, ∑ j, a y i j *
          ((TauCeti.Wkp.iteratedGradient 1 w y :
            EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).toLinearMap
              (EuclideanSpace.single j 1)) i +
          ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) y⟫ := by
        rw [show TauCeti.Wkp.iteratedGradient 1 v y = TauCeti.Wkp.iteratedGradient 1 w y from
          hH_eq.symm, show TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 v) y =
          TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) y from hG_eq.symm] at hfy
        simp only [ContinuousLinearMap.coe_coe]; linarith
      exact abs_det_mul_inv_norm_pow_add_le hTpos hay hμ hfy'
    · rw [indicator_of_notMem hpos]; exact zero_le
  rw [setLIntegral_ball_inv_norm_pow_add_euclidean hμ hRpos.le]
  have hcont_lhs : ContinuousOn (fun s : ℝ =>
      ENNReal.ofReal ((volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal *
        Real.log (1 + (s / μ) ^ n))) (Icc 0 R) :=
    ENNReal.continuous_ofReal.continuousOn.comp
      (continuousOn_const.mul (ContinuousOn.log (continuousOn_const.add
        ((continuousOn_id.div_const μ).pow n)) fun s hs =>
          (add_pos_of_pos_of_nonneg one_pos (pow_nonneg (div_nonneg hs.1 hμ.le) n)).ne'))
      (mapsTo_univ _ _)
  have htend : Tendsto (fun k : ℕ => R * ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 R) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1))
      rw [sub_zero] at h2
      refine h2.congr fun k => ?_; push_cast
      have h2ne : (k : ℝ) + 2 ≠ 0 := by positivity
      have hadd : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
      rw [hadd]; field_simp [h2ne]; ring
    simpa [mul_div_assoc] using tendsto_const_nhds.mul h1
  have hlt : ∀ k : ℕ, 0 < R * ((k : ℝ) + 1) / ((k : ℝ) + 2) ∧
      R * ((k : ℝ) + 1) / ((k : ℝ) + 2) < R := fun k =>
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
  refine le_of_tendsto ((hcont_lhs R ⟨hRpos.le, le_rfl⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall fun k => ⟨(hlt k).1.le, (hlt k).2.le⟩)))
    (Eventually.of_forall fun k => ?_)
  have hk := hsub (R * ((k : ℝ) + 1) / ((k : ℝ) + 2)) (hlt k).1 (hlt k).2
  rwa [setLIntegral_ball_inv_norm_pow_add_euclidean hμ (hlt k).1.le] at hk

/-- **Gilbarg–Trudinger Theorem 9.1 for global strong subsolutions (`W^{2,n}(Ω)` with drift and
`c ≤ 0`).** -/
theorem abp_le_of_drift_wkp
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hp : p = Fintype.card ι)
    (u : TauCeti.Wkp volume Ω p 2) (hcont : ContinuousOn ū (closure Ω))
    (hū : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict Ω] ū)
    (ha : ∀ᵐ y ∂volume.restrict (TauCeti.PDE.upperContactSet ū Ω), (a y).PosDef)
    (hc : ∀ᵐ y ∂volume.restrict (TauCeti.PDE.upperContactSet ū Ω), c y ≤ 0)
    (hf : ∀ᵐ y ∂volume.restrict (TauCeti.PDE.upperContactSet ū Ω),
      f y ≤ ∑ i, ∑ j, a y i j *
          TauCeti.Wkp.iteratedGradient 1 u y (EuclideanSpace.single j 1) i +
        ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) y⟫ + c y * ū y)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet ū Ω)))
    (hf_lp : MemLp (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet ū Ω)))
    (hm : ∀ z ∈ frontier (Ω : Set (EuclideanSpace ℝ ι)), ū z ≤ m₀) (hx : x ∈ Ω) :
    ū x ≤ max m₀ 0 + abpDriftScale ι * diam (Ω : Set (EuclideanSpace ℝ ι)) *
        Real.exp (abpDriftExp ι *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict (TauCeti.PDE.upperContactSet ū Ω))).toReal ^ Fintype.card ι) *
        (eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict (TauCeti.PDE.upperContactSet ū Ω))).toReal :=
  abp_le_of_drift_wkpLoc hΩb hp hcont
    (fun _ hK _ => ⟨Ω, u, hK, hū, ae_restrict_of_ae_restrict_of_subset inter_subset_left hf⟩)
    ha hc hb hf_lp hm hx

end SobolevABP
/-! ### Section 6: Two-Sided Bound, Comparison Principle, and BNV Narrow-Domain Principle -/
section Consequences
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : Set (EuclideanSpace ℝ ι)} {u v f c : EuclideanSpace ℝ ι → ℝ}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}

omit [DecidableEq ι] in
private lemma abp_exp_eLpNorm_mono [Nonempty ι] {Γ : Set (EuclideanSpace ℝ ι)}
    {β : EuclideanSpace ℝ ι → ℝ} (hΓ : Γ ⊆ Ω) (hb : MemLp β (Fintype.card ι) (volume.restrict Ω)) :
    Real.exp (abpDriftExp ι * (eLpNorm β (Fintype.card ι) (volume.restrict Γ)).toReal ^
        Fintype.card ι) ≤
      Real.exp (abpDriftExp ι * (eLpNorm β (Fintype.card ι) (volume.restrict Ω)).toReal ^
        Fintype.card ι) := by
  have hB : (eLpNorm β (Fintype.card ι) (volume.restrict Γ)).toReal ≤
      (eLpNorm β (Fintype.card ι) (volume.restrict Ω)).toReal :=
    ENNReal.toReal_mono hb.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono hΓ le_rfl))
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hB _) (abpDriftExp_pos ι).le)

/-- **Two-sided `L^∞` ABP estimate with `Lⁿ` drift and `c ≤ 0`.** -/
theorem abp_abs_le_of_drift [Nonempty ι] {M : ℝ} (hM : 0 ≤ M)
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω)
    (ha : ∀ y ∈ Ω, (a y).PosDef) (hc : ∀ y ∈ Ω, c y ≤ 0)
    (hL : ∀ y ∈ Ω, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ⟪b y, ∇ u y⟫ + c y * u y = f y)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Ω))
    (hf_lp : MemLp (fun y => f y / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Ω))
    (hm : ∀ z ∈ frontier Ω, |u z| ≤ M) (hx : x ∈ Ω) :
    |u x| ≤ M + abpDriftScale ι * diam Ω *
        Real.exp (abpDriftExp ι *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict Ω)).toReal ^ Fintype.card ι) *
        (eLpNorm (fun y => f y / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict Ω)).toReal := by
  set n := Fintype.card ι
  set β := fun y => ‖b y‖ / (a y).det ^ (n : ℝ)⁻¹
  set φ := fun y => f y / (a y).det ^ (n : ℝ)⁻¹
  have hupper : ∀ (w g : EuclideanSpace ℝ ι → ℝ), ContinuousOn w (closure Ω) →
      ContDiffOn ℝ 2 w Ω →
      (∀ y ∈ Ω, g y ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ⟪b y, ∇ w y⟫ + c y * w y) →
      (∀ y ∈ Ω, |g y| = |f y|) →
      AEStronglyMeasurable (fun y => g y / (a y).det ^ (n : ℝ)⁻¹) (volume.restrict Ω) →
      (∀ z ∈ frontier Ω, w z ≤ M) →
      w x ≤ M + abpDriftScale ι * diam Ω *
          Real.exp (abpDriftExp ι * (eLpNorm β n (volume.restrict Ω)).toReal ^ n) *
          (eLpNorm φ n (volume.restrict Ω)).toReal := by
    intro w g hcw hdw hLg hgf hgm hwm
    set Γ := TauCeti.PDE.upperContactSet w Ω
    have hΓ_sub : Γ ⊆ Ω := TauCeti.PDE.upperContactSet_subset
    have hΓ_meas : MeasurableSet Γ :=
      TauCeti.PDE.measurableSet_upperContactSet hΩ (hdw.of_le (by norm_num))
    have hg_eq : (fun y => (g y)⁻ / (a y).det ^ (n : ℝ)⁻¹) =ᵐ[volume.restrict Γ]
        fun y => (g y / (a y).det ^ (n : ℝ)⁻¹)⁻ := by
      filter_upwards [ae_restrict_mem hΓ_meas] with y hy
      have hD : 0 < (a y).det ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos (ha y (hΓ_sub hy)).det_pos _
      simp only [negPart_def]
      rcases le_or_gt (g y) 0 with hgy | hgy
      · rw [max_eq_left (neg_nonneg.2 hgy),
          max_eq_left (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hgy hD.le)), neg_div]
      · rw [max_eq_right (neg_nonpos.2 hgy.le), zero_div,
          max_eq_right (neg_nonpos.2 (div_nonneg hgy.le hD.le))]
    have hg_meas : AEStronglyMeasurable (fun y => (g y)⁻ / (a y).det ^ (n : ℝ)⁻¹)
        (volume.restrict Γ) := (continuous_negPart.comp_aestronglyMeasurable
      (hgm.mono_measure (Measure.restrict_mono hΓ_sub le_rfl))).congr hg_eq.symm
    have hg_dom : ∀ᵐ y ∂volume.restrict Γ, ‖(g y)⁻ / (a y).det ^ (n : ℝ)⁻¹‖ ≤ ‖φ y‖ := by
      filter_upwards [ae_restrict_mem hΓ_meas] with y hy
      have hD : 0 < (a y).det ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos (ha y (hΓ_sub hy)).det_pos _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hD,
        abs_of_nonneg (negPart_nonneg _), ← hgf y (hΓ_sub hy)]
      exact div_le_div_of_nonneg_right
        (by rw [negPart_def]; exact max_le (neg_le_abs _) (abs_nonneg _)) hD.le
    have hstep := abp_le_of_drift hΩb hΩ hcw hdw (fun y hy => ha y (hΓ_sub hy))
      (fun y hy => hc y (hΓ_sub hy)) (fun y hy => hLg y (hΓ_sub hy))
      (hb.mono_measure (Measure.restrict_mono hΓ_sub le_rfl))
      ((hf_lp.mono_measure (Measure.restrict_mono hΓ_sub le_rfl)).mono hg_meas hg_dom) hwm hx
    rw [max_eq_left hM] at hstep
    have hF_le : (eLpNorm (fun y => (g y)⁻ / (a y).det ^ (n : ℝ)⁻¹) n (volume.restrict Γ)).toReal ≤
        (eLpNorm φ n (volume.restrict Ω)).toReal := ENNReal.toReal_mono hf_lp.eLpNorm_lt_top.ne
      ((eLpNorm_mono_ae hg_meas hg_dom).trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono hΓ_sub le_rfl)))
    have hExp_le := abp_exp_eLpNorm_mono hΓ_sub hb
    have hpref : 0 ≤ abpDriftScale ι * diam Ω := mul_nonneg (abpDriftScale_pos ι).le diam_nonneg
    nlinarith [mul_le_mul hExp_le hF_le ENNReal.toReal_nonneg (Real.exp_pos _).le]
  refine abs_le.2 ⟨?_, ?_⟩
  · have hneg_meas : AEStronglyMeasurable (fun y => (-f) y / (a y).det ^ (n : ℝ)⁻¹)
        (volume.restrict Ω) := by
      rw [show (fun y => (-f) y / (a y).det ^ (n : ℝ)⁻¹) = -φ from funext fun _ => neg_div _ _]
      exact hf_lp.aestronglyMeasurable.neg
    have hneg := hupper (-u) (-f) hcont.neg hu.neg (fun y hy => by
      have hyΩ := hΩ.mem_nhds hy
      have hfd : fderiv ℝ (-u) =ᶠ[𝓝 y] fun z => -fderiv ℝ u z := by
        filter_upwards [hyΩ] with z hz
        exact ((hu.differentiableOn two_ne_zero).differentiableAt
          (hΩ.mem_nhds hz)).hasFDerivAt.neg.fderiv
      have h2 : fderiv ℝ (fderiv ℝ (-u)) y = -fderiv ℝ (fderiv ℝ u) y := by
        rw [hfd.fderiv_eq]
        exact (((hu.contDiffAt hyΩ).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt.neg.fderiv
      have h1 : ∇ (-u) y = -∇ u y := by
        simp only [gradient,
          ((hu.differentiableOn two_ne_zero).differentiableAt hyΩ).hasFDerivAt.neg.fderiv, map_neg]
      simp only [Pi.neg_apply, h2, h1, neg_apply, inner_neg_right, mul_neg, Finset.sum_neg_distrib]
      linarith [hL y hy]) (fun _ _ => abs_neg _) hneg_meas
      (fun z hz => by simp only [Pi.neg_apply]; linarith [(abs_le.1 (hm z hz)).1])
    simp only [Pi.neg_apply] at hneg; linarith
  · exact hupper u f hcont hu (fun y hy => (hL y hy).ge) (fun _ _ => rfl)
      hf_lp.aestronglyMeasurable (fun z hz => (abs_le.1 (hm z hz)).2)

/-- **Comparison principle with `Lⁿ` drift and `c ≤ 0`.** -/
theorem abp_comparison_of_drift [Nonempty ι]
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    (hcu : ContinuousOn u (closure Ω)) (hcv : ContinuousOn v (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (ha : ∀ y ∈ Ω, (a y).PosDef) (hc : ∀ y ∈ Ω, c y ≤ 0)
    (hL : ∀ y ∈ Ω,
      ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + ⟪b y, ∇ v y⟫ + c y * v y ≤
        ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + ⟪b y, ∇ u y⟫ + c y * u y)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Ω))
    (hm : ∀ z ∈ frontier Ω, u z ≤ v z) (hx : x ∈ Ω) :
    u x ≤ v x := by
  set w := u - v
  have hLw : ∀ y ∈ TauCeti.PDE.upperContactSet w Ω,
      (0 : ℝ) ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ⟪b y, ∇ w y⟫ + c y * w y := by
    intro y hy; have hyΩ := TauCeti.PDE.upperContactSet_subset hy; have hnhds := hΩ.mem_nhds hyΩ
    have hfd : fderiv ℝ w =ᶠ[𝓝 y] fun z => fderiv ℝ u z - fderiv ℝ v z := by
      filter_upwards [hnhds] with z hz
      exact (((hu.differentiableOn two_ne_zero).differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt.sub
        ((hv.differentiableOn two_ne_zero).differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fderiv ℝ w) y = fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ v) y := by
      rw [hfd.fderiv_eq]
      exact ((((hu.contDiffAt hnhds).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt.sub
        (((hv.contDiffAt hnhds).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt).fderiv
    have h1 : ∇ w y = ∇ u y - ∇ v y := by simp only [gradient, hfd.eq_of_nhds, map_sub]
    simp only [w, Pi.sub_apply, h2, h1, sub_apply, mul_sub, Finset.sum_sub_distrib, inner_sub_right]
    linarith [hL y hyΩ]
  have hΓ_sub : TauCeti.PDE.upperContactSet w Ω ⊆ Ω := TauCeti.PDE.upperContactSet_subset
  have hres := abp_le_of_drift (u := w) (f := fun _ => 0) (m₀ := 0) hΩb hΩ (hcu.sub hcv)
    (hu.sub hv) (fun y hy => ha y (hΓ_sub hy)) (fun y hy => hc y (hΓ_sub hy)) hLw
    (hb.mono_measure (Measure.restrict_mono hΓ_sub le_rfl)) (by simp)
    (fun z hz => sub_nonpos.2 (hm z hz)) hx
  have hzero_norm : eLpNorm (fun y => (0 : ℝ)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
      (Fintype.card ι) (volume.restrict (TauCeti.PDE.upperContactSet w Ω)) = 0 := by simp
  rw [hzero_norm, ENNReal.toReal_zero, mul_zero, max_self, zero_add] at hres
  exact sub_nonpos.1 hres

/-- **Berestycki–Nirenberg–Varadhan narrow-domain maximum principle.** -/
theorem abp_narrow_domain_max_principle [Nonempty ι]
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (ha : ∀ y ∈ Ω, (a y).PosDef)
    (hL : ∀ y ∈ Ω, 0 ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ⟪b y, ∇ u y⟫ + c y * u y)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Ω))
    (hc_pos : MemLp (fun y => max (c y) 0 / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Ω))
    (hsmall : abpDriftScale ι * diam Ω *
        Real.exp (abpDriftExp ι *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict Ω)).toReal ^ Fintype.card ι) *
        (eLpNorm (fun y => max (c y) 0 / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict Ω)).toReal < 1)
    (hm : ∀ z ∈ frontier Ω, u z ≤ 0) (hx : x ∈ Ω) :
    u x ≤ 0 := by
  by_contra hux; push Not at hux
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
    hΩb.isCompact_closure.exists_isMaxOn ⟨x, subset_closure hx⟩ hcont
  set M := u x₀; have hM : 0 < M := hux.trans_le (hx₀_max (subset_closure hx))
  have hx₀ : x₀ ∈ Ω := by_contra fun h => (hm x₀ ⟨hx₀_cl, by rwa [hΩ.interior_eq]⟩).not_gt hM
  set n := Fintype.card ι; set Γ := TauCeti.PDE.upperContactSet u Ω
  have hΓ_sub : Γ ⊆ Ω := TauCeti.PDE.upperContactSet_subset
  have hΓ_meas : MeasurableSet Γ :=
    TauCeti.PDE.measurableSet_upperContactSet hΩ (hu.of_le (by norm_num))
  set f' : EuclideanSpace ℝ ι → ℝ := fun y => -(max (c y) 0 * u y)
  set c' : EuclideanSpace ℝ ι → ℝ := fun y => -(c y)⁻
  have hsplit : ∀ y, c y = max (c y) 0 + c' y := fun y => by
    simp only [c', negPart_def]
    rcases le_or_gt (c y) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h.le, max_eq_right (neg_nonpos.2 h.le)]; ring
  have hf'_dom : ∀ᵐ y ∂volume.restrict Γ,
      ‖(f' y)⁻ / (a y).det ^ (n : ℝ)⁻¹‖ ≤ ‖M • (max (c y) 0 / (a y).det ^ (n : ℝ)⁻¹)‖ := by
    filter_upwards [ae_restrict_mem hΓ_meas] with y hy
    have hD : 0 < (a y).det ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos (ha y (hΓ_sub hy)).det_pos _
    have hneg : (f' y)⁻ ≤ M * max (c y) 0 := by
      simp only [f', negPart_def, neg_neg]
      exact max_le (mul_comm (max (c y) 0) (u y) ▸ mul_le_mul_of_nonneg_right
        (hx₀_max (subset_closure (hΓ_sub hy))) (le_max_right _ _))
        (mul_nonneg hM.le (le_max_right _ _))
    rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (negPart_nonneg _) hD.le),
      abs_of_nonneg (mul_nonneg hM.le (div_nonneg (le_max_right _ _) hD.le)), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hneg hD.le
  have hf'_meas : AEStronglyMeasurable (fun y => (f' y)⁻ / (a y).det ^ (n : ℝ)⁻¹)
      (volume.restrict Γ) := by
    have h1 : (fun y => (f' y)⁻ / (a y).det ^ (n : ℝ)⁻¹) =ᵐ[volume.restrict Γ]
        fun y => (max (c y) 0 / (a y).det ^ (n : ℝ)⁻¹) * max (u y) 0 := by
      filter_upwards [ae_restrict_mem hΓ_meas] with y _
      simp only [f', negPart_def, neg_neg, div_mul_eq_mul_div]; congr 1
      rcases le_or_gt (u y) 0 with hu0 | hu0
      · rw [max_eq_right hu0, mul_zero,
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) hu0)]
      · rw [max_eq_left hu0.le, max_eq_left (mul_nonneg (le_max_right _ _) hu0.le)]
    exact ((hc_pos.mono_measure (Measure.restrict_mono hΓ_sub le_rfl)).aestronglyMeasurable.mul
      (((hcont.mono (hΓ_sub.trans subset_closure)).aestronglyMeasurable hΓ_meas).sup
        aestronglyMeasurable_const)).congr h1.symm
  have habp := abp_le_of_drift (u := u) (a := a) (b := b) (c := c') (f := f') (m₀ := 0)
    hΩb hΩ hcont hu (fun y hy => ha y (hΓ_sub hy)) (fun _ _ => neg_nonpos.2 (negPart_nonneg _))
    (fun y hy => by
      have h1 := hL y (hΓ_sub hy); rw [hsplit y, add_mul] at h1; simp only [f']; linarith)
    (hb.mono_measure (Measure.restrict_mono hΓ_sub le_rfl))
    (((hc_pos.const_smul M).mono_measure (Measure.restrict_mono hΓ_sub le_rfl)).mono
      hf'_meas hf'_dom) hm hx₀
  rw [max_self, zero_add] at habp
  have hF_le : (eLpNorm (fun y => (f' y)⁻ / (a y).det ^ (n : ℝ)⁻¹) n (volume.restrict Γ)).toReal ≤
      M * (eLpNorm (fun y => max (c y) 0 / (a y).det ^ (n : ℝ)⁻¹) n
        (volume.restrict Ω)).toReal := by
    have h2 := ENNReal.toReal_mono (hc_pos.const_smul M).eLpNorm_lt_top.ne
      ((eLpNorm_mono_ae hf'_meas hf'_dom).trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono hΓ_sub le_rfl)))
    rwa [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hM.le,
      ENNReal.toReal_ofReal hM.le] at h2
  have hExp_le := abp_exp_eLpNorm_mono hΓ_sub hb
  have hpref : 0 ≤ abpDriftScale ι * diam Ω := mul_nonneg (abpDriftScale_pos ι).le diam_nonneg
  have hM_le : M ≤ abpDriftScale ι * diam Ω *
      Real.exp (abpDriftExp ι *
        (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (n : ℝ)⁻¹) n (volume.restrict Ω)).toReal ^ n) *
      (M * (eLpNorm (fun y => max (c y) 0 / (a y).det ^ (n : ℝ)⁻¹) n (volume.restrict Ω)).toReal) :=
    habp.trans (by gcongr)
  nlinarith

/-- **Berestycki–Nirenberg–Varadhan small-volume maximum principle.** -/
theorem abp_small_volume_max_principle [Nonempty ι] {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (ha : ∀ y ∈ Ω, (a y).PosDef)
    (hL : ∀ y ∈ Ω, 0 ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ⟪b y, ∇ u y⟫ + c y * u y)
    (hb : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict Ω))
    (hc_meas : AEStronglyMeasurable (fun y => max (c y) 0 / (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
      (volume.restrict Ω))
    (hc_bd : ∀ y ∈ Ω, max (c y) 0 / (a y).det ^ (Fintype.card ι : ℝ)⁻¹ ≤ C₀)
    (hvol : abpDriftScale ι * diam Ω *
        Real.exp (abpDriftExp ι *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict Ω)).toReal ^ Fintype.card ι) *
        (C₀ * (volume Ω).toReal ^ (Fintype.card ι : ℝ)⁻¹) < 1)
    (hm : ∀ z ∈ frontier Ω, u z ≤ 0) (hx : x ∈ Ω) :
    u x ≤ 0 := by
  set n := Fintype.card ι; have hn0 : n ≠ 0 := Fintype.card_ne_zero
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  have hconst_lp : MemLp (fun _ : EuclideanSpace ℝ ι => C₀) n (volume.restrict Ω) := memLp_const C₀
  have hc_dom : ∀ᵐ y ∂volume.restrict Ω, ‖max (c y) 0 / (a y).det ^ (n : ℝ)⁻¹‖ ≤ ‖C₀‖ := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have hD : 0 < (a y).det ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos (ha y hy).det_pos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_max_right _ _) hD.le), abs_of_nonneg hC₀]
    exact hc_bd y hy
  have heLp_le : (eLpNorm (fun y => max (c y) 0 / (a y).det ^ (n : ℝ)⁻¹) n
      (volume.restrict Ω)).toReal ≤ C₀ * (volume Ω).toReal ^ (n : ℝ)⁻¹ := by
    have h1 := ENNReal.toReal_mono hconst_lp.eLpNorm_lt_top.ne (eLpNorm_mono_ae hc_meas hc_dom)
    have hμ0 : (volume.restrict Ω) ≠ 0 := fun h => (hΩ.measure_pos volume ⟨x, hx⟩).ne'
      (by simpa [Measure.restrict_apply_univ] using congrArg (fun m => m univ) h)
    rw [eLpNorm_const C₀ (by exact_mod_cast hn0) hμ0, Measure.restrict_apply_univ,
      ENNReal.toReal_mul, Real.eNorm_eq_ofReal hC₀, ENNReal.toReal_ofReal hC₀,
      ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at h1
    simpa [one_div] using h1
  have hpref : 0 ≤ abpDriftScale ι * diam Ω *
      Real.exp (abpDriftExp ι *
        (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (n : ℝ)⁻¹) n (volume.restrict Ω)).toReal ^ n) :=
    mul_nonneg (mul_nonneg (abpDriftScale_pos ι).le diam_nonneg) (Real.exp_pos _).le
  exact abp_narrow_domain_max_principle hΩb hΩ hcont hu ha hL hb (hconst_lp.mono hc_meas hc_dom)
    ((mul_le_mul_of_nonneg_left heLp_le hpref).trans_lt hvol) hm hx

end Consequences
/-! ### Section 7: Non-Degenerate Positive and Sharpness Witnesses -/
section Witnesses

/-- **Non-degenerate positive witness for the ABP drift estimate.** On `Ω = ball 0 1 ⊆ ℝ²`,
`u x = 1 - ‖x‖²` with `a = 1`, nonzero drift `b x = x`, `c x = -1`, and `f x = -6` satisfies
`abp_le_of_drift` with `m₀ = 0`, `u 0 = 1`, and `b (e₀) ≠ 0`. -/
theorem abp_drift_positive_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => 1 - ‖x‖ ^ 2
    let a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => x
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ => -1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ => -6
    b (EuclideanSpace.single 0 1) ≠ 0 ∧ c 0 = -1 ∧ u 0 = 1 ∧
      ∀ x ∈ Ω, u x ≤ abpDriftScale (Fin 2) * diam Ω *
        Real.exp (abpDriftExp (Fin 2) *
          (eLpNorm (fun y => ‖b y‖ / (a y).det ^ (Fintype.card (Fin 2) : ℝ)⁻¹)
            (Fintype.card (Fin 2)) (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal ^
              Fintype.card (Fin 2)) *
        (eLpNorm (fun y => (f y)⁻ / (a y).det ^ (Fintype.card (Fin 2) : ℝ)⁻¹)
          (Fintype.card (Fin 2)) (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal := by
  intro Ω u a b c f
  refine ⟨by simp [b], rfl, by simp [u], fun x hx => ?_⟩
  have hu_cd : ContDiff ℝ 2 u :=
    contDiff_const.sub ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 2))).of_le le_top)
  have hfderiv_u : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt u (innerSL ℝ ((-2 : ℝ) • y)) y := fun y => by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ y) y := by
      simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) y
    convert (hasFDerivAt_const (1 : ℝ) y).sub h1 using 1
    ext v; simp [innerSL_apply_apply]
  have hgrad_u : ∀ y : EuclideanSpace ℝ (Fin 2), ∇ u y = (-2 : ℝ) • y := fun y => by
    simp only [gradient, (hfderiv_u y).fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply _
  have h2_u : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ u) y = (-2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun y => by
    have hfun : fderiv ℝ u = fun z => (-2 : ℝ) • innerSL ℝ z := by
      ext z v; simp [(hfderiv_u z).fderiv, innerSL_apply_apply]
    rw [hfun]
    exact (((innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).const_smul (-2 : ℝ)).fderiv
  have hΓ_sub : TauCeti.PDE.upperContactSet u Ω ⊆ Ω := TauCeti.PDE.upperContactSet_subset
  have : IsFiniteMeasure (volume.restrict (TauCeti.PDE.upperContactSet u Ω)) :=
    ⟨by simpa using (measure_mono hΓ_sub).trans_lt isBounded_ball.measure_lt_top⟩
  have hb_lp : MemLp (fun y => ‖b y‖ / (a y).det ^ (Fintype.card (Fin 2) : ℝ)⁻¹)
      (Fintype.card (Fin 2)) (volume.restrict (TauCeti.PDE.upperContactSet u Ω)) := by
    have hcont_b : Continuous (fun y : EuclideanSpace ℝ (Fin 2) =>
        ‖b y‖ / (a y).det ^ (Fintype.card (Fin 2) : ℝ)⁻¹) := by
      simp only [b, a, Matrix.det_one, Real.one_rpow, div_one]; exact continuous_norm
    exact (memLp_top_of_bound hcont_b.aestronglyMeasurable 1 (by
      filter_upwards [ae_restrict_mem (TauCeti.PDE.measurableSet_upperContactSet isOpen_ball
        (hu_cd.contDiffOn.of_le one_le_two))] with y hy
      simp only [b, a, Matrix.det_one, Real.one_rpow, div_one, norm_norm]
      exact (mem_ball_zero_iff.1 (hΓ_sub hy)).le)).mono_exponent le_top
  have hf_lp : MemLp (fun y => (f y)⁻ / (a y).det ^ (Fintype.card (Fin 2) : ℝ)⁻¹)
      (Fintype.card (Fin 2)) (volume.restrict (TauCeti.PDE.upperContactSet u Ω)) := by
    simp only [f, a, Matrix.det_one, Real.one_rpow, div_one]; exact memLp_const _
  have hres := abp_le_of_drift (Ω := Ω) (u := u) (a := a) (b := b) (c := c) (f := f) (m₀ := 0)
    isBounded_ball isOpen_ball hu_cd.continuous.continuousOn hu_cd.contDiffOn
    (fun _ _ => Matrix.PosDef.one) (fun _ _ => by norm_num [c])
    (fun y hy => by
      have hsq : ‖y‖ ^ 2 ≤ 1 := by
        have := mem_ball_zero_iff.1 (hΓ_sub hy); nlinarith [norm_nonneg y]
      have hsum : ∑ i : Fin 2, ∑ j : Fin 2, a y i j *
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = -4 := by
        rw [h2_u y]
        have hself : ∀ i : Fin 2,
            (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i 1) = 1 :=
          fun i => by rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
        simp [a, Matrix.one_apply, hself]; norm_num
      have hdrift : ⟪b y, ∇ u y⟫ = -2 * ‖y‖ ^ 2 := by
        rw [hgrad_u y]; simp only [b, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hsum, hdrift]; simp only [f, c, u]; linarith)
    hb_lp hf_lp
    (fun z hz => by
      have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1
        (frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero ▸ hz)
      simp [u, hz']) hx
  simpa only [max_self, zero_add] using hres

/-- **Sharpness witness for the narrow-domain threshold.** On `Ω = ball 0 (π / 2) ⊆ ℝ¹`,
`u x = cos (x 0)` satisfies `u'' + u = 0` on `Ω` and `u = 0` on `frontier Ω`, yet `u 0 = 1 > 0`. -/
theorem abp_narrow_domain_sharpness_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 (Real.pi / 2)
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => Real.cos (x 0)
    Bornology.IsBounded Ω ∧ IsOpen Ω ∧ ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
      (∀ y ∈ Ω, ∑ i : Fin 1, ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        (1 : ℝ) * u y = 0) ∧
      (∀ z ∈ frontier Ω, u z ≤ 0) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω ∧ 0 < u 0 := by
  intro Ω u
  have hpi : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hu_cd : ContDiff ℝ 2 u := (Real.contDiff_cos.comp π.contDiff).of_le le_top
  have hfd1 : ∀ y : EuclideanSpace ℝ (Fin 1), HasFDerivAt u ((-Real.sin (y 0)) • π) y := fun y =>
    HasFDerivAt.congr_fderiv (show HasFDerivAt u (-(Real.sin (y 0) • π)) y by
      simpa [u, π, Function.comp_def, smul_eq_mul] using
        (Real.hasDerivAt_cos (y 0)).comp_hasFDerivAt y π.hasFDerivAt) (by ext v; simp [π])
  have hfd2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
        -Real.cos (y 0) := fun y => by
    have hscalar : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) => -Real.sin (z 0))
        ((-Real.cos (y 0)) • π) y :=
      HasFDerivAt.congr_fderiv (show HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) =>
          -Real.sin (z 0)) (-(Real.cos (y 0) • π)) y by
        simpa [π, Function.comp_def, smul_eq_mul] using
          ((Real.hasDerivAt_sin (y 0)).neg).comp_hasFDerivAt y π.hasFDerivAt) (by ext v; simp [π])
    rw [show fderiv ℝ u = fun z => (-Real.sin (z 0)) • π from funext fun z => (hfd1 z).fderiv,
      (hscalar.smul_const π).fderiv]; simp [π]
  refine ⟨isBounded_ball, isOpen_ball, hu_cd.continuous.continuousOn, hu_cd.contDiffOn,
    fun y _ => by simp [hfd2 y, u], fun z hz => ?_, mem_ball_self hpi, by simp [u]⟩
  have hz' : ‖z‖ = Real.pi / 2 := mem_sphere_zero_iff_norm.1
    (frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) hpi.ne' ▸ hz)
  have habs : |z 0| = Real.pi / 2 := by
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hz'
  rcases (abs_eq hpi.le).1 habs with h | h <;> simp [u, h, Real.cos_pi_div_two]

end Witnesses
end PDE.MaxPrinciple
