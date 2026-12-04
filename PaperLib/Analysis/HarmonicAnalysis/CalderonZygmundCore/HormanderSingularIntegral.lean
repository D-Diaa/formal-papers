module

public import TauCeti.Analysis.Fourier.RieszTransform.Kernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StrongType
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.WeakType
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Hörmander and Standard Calderón–Zygmund Kernels and Singular Integral Bounds

This module defines Hörmander's integral regularity condition (`HormanderKernel`) and pointwise
standard Calderón–Zygmund size and smoothness bounds (`StandardCZKernel`) on finite-dimensional
real inner product spaces, proves that standard kernels satisfy Hörmander's condition, and
establishes quantitative weak-type `(1, 1)` and sharp `O(p^2 / (p - 1))` strong-type `(p, p)`
bounds (`1 < p < ∞`) with no blow-up near `p = 2`, together with instantiations for the Hilbert
and Riesz transforms. All results are proved under standard Lean axioms.

## Main definitions and theorems

* `CalderonZygmund.HormanderKernel`: Hörmander's integral regularity condition on a
  pseudo-metric measure space.
* `CalderonZygmund.StandardCZKernel`: pointwise size and Hölder smoothness bounds for
  Calderón–Zygmund kernels on inner product spaces.
* `CalderonZygmund.standardCZKernel_toHormanderKernel`: every standard Calderón–Zygmund kernel
  satisfies Hörmander's condition.
* `CalderonZygmund.weakTypeOneOne_of_l2_and_hormander`:
  quantitative weak-type `(1, 1)` bound for `L²`-bounded operators with a Hörmander kernel.
* `CalderonZygmund.lp_bounded_of_calderonZygmund`:
  strong-type `(p, p)` bound (`1 < p < ∞`) with explicit constant `O(p^2 / (p - 1))`.
* `CalderonZygmund.hilbertTransform_kernel_isStandardCZ` and
  `CalderonZygmund.rieszTransform_kernel_isStandardCZ`: standard Calderón–Zygmund kernel and
  `Lᵖ` bounds for the Hilbert and Riesz transforms.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Module WithLp
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace CalderonZygmund

/-! ### 1. Hörmander Kernels -/

/-- A measurable two-variable kernel `K : V → V → G` satisfies **Hörmander's condition** with
constant `B : ℝ≥0∞` with respect to `μ` if `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ₑ dμ(x) ≤ B`
for all `y, y' : V`. -/
@[expose]
def HormanderKernel {V G : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [SeminormedAddGroup G] (K : V → V → G) (B : ℝ≥0∞)
    (μ : Measure V := by volume_tac) : Prop :=
  StronglyMeasurable (Function.uncurry K) ∧
    ∀ y y' : V, ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B

/-- Definitional unfolding of `HormanderKernel`. -/
theorem hormanderKernel_def {V G : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [SeminormedAddGroup G] (K : V → V → G) (B : ℝ≥0∞) (μ : Measure V := by volume_tac) :
    HormanderKernel K B μ = (StronglyMeasurable (Function.uncurry K) ∧
      ∀ y y' : V, ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B) := rfl

/-- Characterization of `HormanderKernel` in terms of joint strong measurability and the
off-diagonal `L¹` difference bound. -/
@[simp, grind =]
theorem hormanderKernel_iff {V G : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [SeminormedAddGroup G] {K : V → V → G} {B : ℝ≥0∞} {μ : Measure V} :
    HormanderKernel K B μ ↔ StronglyMeasurable (Function.uncurry K) ∧
      ∀ y y' : V, ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B := Iff.rfl

/-- Monotonicity of Hörmander's condition in the bound `B`. -/
theorem HormanderKernel.mono {V G : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [SeminormedAddGroup G] {K : V → V → G} {B₁ B₂ : ℝ≥0∞} {μ : Measure V}
    (hK : HormanderKernel K B₁ μ) (hB : B₁ ≤ B₂) : HormanderKernel K B₂ μ :=
  ⟨hK.1, fun y y' ↦ (hK.2 y y').trans hB⟩

/-- The zero kernel satisfies Hörmander's condition with bound `0`. -/
theorem hormanderKernel_zero {V G : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [SeminormedAddGroup G] (μ : Measure V := by volume_tac) :
    HormanderKernel (0 : V → V → G) 0 μ := ⟨stronglyMeasurable_const, by simp⟩

/-- Sum of two Hörmander kernels satisfies Hörmander's condition with the sum of bounds. -/
theorem HormanderKernel.add {V G : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [SeminormedAddCommGroup G] {K₁ K₂ : V → V → G} {B₁ B₂ : ℝ≥0∞} {μ : Measure V}
    (h₁ : HormanderKernel K₁ B₁ μ) (h₂ : HormanderKernel K₂ B₂ μ) :
    HormanderKernel (K₁ + K₂) (B₁ + B₂) μ := by
  refine ⟨h₁.1.add h₂.1, fun y y' ↦ ?_⟩
  have hm₁ : Measurable fun x ↦ ‖K₁ x y - K₁ x y'‖ₑ :=
    ((h₁.1.comp_measurable (measurable_id.prodMk measurable_const)).sub
      (h₁.1.comp_measurable (measurable_id.prodMk measurable_const))).eNorm
  calc ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖(K₁ + K₂) x y - (K₁ + K₂) x y'‖ₑ ∂μ
      ≤ ∫⁻ x in {x | 2 * dist y y' < dist x y'},
          (‖K₁ x y - K₁ x y'‖ₑ + ‖K₂ x y - K₂ x y'‖ₑ) ∂μ := lintegral_mono fun x ↦ by
        rw [show (K₁ + K₂) x y - (K₁ + K₂) x y' = (K₁ x y - K₁ x y') + (K₂ x y - K₂ x y') by
          simp only [Pi.add_apply]; abel]; exact eNorm_add_le _ _
    _ = (∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K₁ x y - K₁ x y'‖ₑ ∂μ) +
          (∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K₂ x y - K₂ x y'‖ₑ ∂μ) :=
        lintegral_add_left hm₁ _
    _ ≤ B₁ + B₂ := add_le_add (h₁.2 y y') (h₂.2 y y')

/-- Scalar multiple of a Hörmander kernel satisfies Hörmander's condition with scaled bound. -/
theorem HormanderKernel.smul {R V G : Type*} [SeminormedRing R] [PseudoMetricSpace V]
    [MeasurableSpace V] [SeminormedAddCommGroup G] [Module R G] [IsBoundedSMul R G]
    {K : V → V → G} {B : ℝ≥0∞} {μ : Measure V} (c : R) (hK : HormanderKernel K B μ) :
    HormanderKernel (c • K) (‖c‖ₑ * B) μ := by
  refine ⟨hK.1.const_smul c, fun y y' ↦ ?_⟩
  have hm : Measurable fun x ↦ ‖K x y - K x y'‖ₑ :=
    ((hK.1.comp_measurable (measurable_id.prodMk measurable_const)).sub
      (hK.1.comp_measurable (measurable_id.prodMk measurable_const))).eNorm
  calc ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖(c • K) x y - (c • K) x y'‖ₑ ∂μ
      ≤ ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖c‖ₑ * ‖K x y - K x y'‖ₑ ∂μ :=
        lintegral_mono fun x ↦ by simp only [Pi.smul_apply, ← smul_sub]; exact eNorm_smul_le
    _ = ‖c‖ₑ * ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ :=
        lintegral_const_mul _ hm
    _ ≤ ‖c‖ₑ * B := mul_le_mul_of_nonneg_left (hK.2 y y') zero_le

/-- On a nontrivial finite-dimensional real inner product space with Lebesgue measure, spheres have
measure zero, so non-strict (`2 * dist y y' ≤ dist x y'`) and strict (`2 * dist y y' < dist x y'`)
integration regions yield the same Hörmander condition. -/
theorem hormanderKernel_le_iff_lt {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [SeminormedAddGroup G] {K : V → V → G} {B : ℝ≥0∞} :
    (StronglyMeasurable (Function.uncurry K) ∧
      ∀ y y' : V, ∫⁻ x in {x | 2 * dist y y' ≤ dist x y'}, ‖K x y - K x y'‖ₑ ≤ B) ↔
      HormanderKernel K B := by
  have heq : ∀ y y' : V, ∫⁻ x in {x | 2 * dist y y' ≤ dist x y'}, ‖K x y - K x y'‖ₑ =
      ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ := fun y y' ↦ by
    refine setLIntegral_congr ?_
    have hae : ∀ᵐ x : V, dist x y' ≠ 2 * dist y y' := by
      rw [ae_iff, show {a : V | ¬dist a y' ≠ 2 * dist y y'} = Metric.sphere y' (2 * dist y y') by
        ext; simp [dist_eq_norm]]
      exact Measure.addHaar_sphere volume y' (2 * dist y y')
    filter_upwards [hae] with x hx
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (Ne.symm hx), le_of_lt⟩
  simp only [hormanderKernel_iff, heq]

/-- A kernel dominated in difference by a translation-invariant kernel satisfying the
translation-invariant Hörmander bound satisfies `HormanderKernel`. -/
theorem hormanderKernel_of_translation_invariant {V G G' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup G] [NormedAddCommGroup G']
    {K : V → G'} (hK : Integrable K) {k : V → V → G}
    (hkm : StronglyMeasurable (Function.uncurry k))
    (hk : ∀ x y y', ‖k x y - k x y'‖ ≤ ‖K (x - y) - K (x - y')‖)
    {B : ℝ} (hB : ∀ h, ∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖K (x - h) - K x‖ ≤ B) :
    HormanderKernel k (ENNReal.ofReal B) :=
  ⟨hkm, fun y y' ↦ TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le hK hk hB y y'⟩

/-- Negative witness: a kernel constant in `x` and supported at `y = 0` with nonzero value `c`
does not satisfy Hörmander's condition with bound `0`. -/
theorem not_hormanderKernel_zero_const_of_ne_zero {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V]
    [BorelSpace V] [DecidableEq V] [SeminormedAddGroup G] {c : G} (hc : ‖c‖ ≠ 0) :
    ¬ HormanderKernel (fun (_ : V) (y : V) ↦ if y = 0 then c else 0) 0 := by
  rintro ⟨_, hB⟩
  obtain ⟨y', hy'⟩ := exists_ne (0 : V)
  have h := hB 0 y'
  have hdiff : ‖(if (0 : V) = 0 then c else 0) - (if y' = 0 then c else 0)‖ₑ = ‖c‖ₑ := by simp [hy']
  dsimp only at h; rw [hdiff, setLIntegral_const] at h
  have hvol_pos : 0 < volume {x : V | 2 * dist (0 : V) y' < dist x y'} := by
    refine (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measure_pos volume
      ⟨y' + (3 : ℝ) • y', ?_⟩
    simp only [mem_ofPred_eq, id_eq, dist_eq_norm, zero_sub, norm_neg, add_sub_cancel_left,
      norm_smul, Real.norm_ofNat]
    linarith [norm_pos_iff.2 hy']
  have hc_pos : 0 < ‖c‖ₑ := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_pos.2 (lt_of_le_of_ne (norm_nonneg c) hc.symm)
  exact not_lt_of_ge h (ENNReal.mul_pos hc_pos.ne' hvol_pos.ne')

/-! ### 2. Standard Calderón–Zygmund Kernels -/

/-- A measurable two-variable kernel `K : V → V → G` on a finite-dimensional real inner product
space is a **standard Calderón–Zygmund kernel** with constant `A : ℝ≥0` and Hölder exponent
`δ > 0` if it satisfies the size bound `‖K x y‖ ≤ A dist x y ^ (-d)` for `x ≠ y` and two-sided
Hölder smoothness bounds `‖K x y - K x y'‖ ≤ A dist y y' ^ δ dist x y' ^ (-(d + δ))` for
`2 dist y y' < dist x y'` and `‖K x y - K x' y‖ ≤ A dist x x' ^ δ dist x' y ^ (-(d + δ))` for
`2 dist x x' < dist x' y`, where `d = Module.finrank ℝ V`. -/
@[expose]
def StandardCZKernel {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [SeminormedAddGroup G] (K : V → V → G) (A : ℝ≥0) (δ : ℝ) : Prop :=
  FiniteDimensional ℝ V ∧ StronglyMeasurable (Function.uncurry K) ∧ 0 < δ ∧
    (∀ x y : V, x ≠ y → ‖K x y‖ ≤ A * dist x y ^ (-(Module.finrank ℝ V : ℝ))) ∧
    (∀ x y y' : V, 2 * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤ A * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ)))) ∧
    (∀ x x' y : V, 2 * dist x x' < dist x' y →
      ‖K x y - K x' y‖ ≤ A * (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ))))

/-- Definitional unfolding of `StandardCZKernel`. -/
theorem standardCZKernel_def {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [SeminormedAddGroup G] (K : V → V → G) (A : ℝ≥0) (δ : ℝ) :
    StandardCZKernel K A δ = (FiniteDimensional ℝ V ∧ StronglyMeasurable (Function.uncurry K) ∧
      0 < δ ∧ (∀ x y : V, x ≠ y → ‖K x y‖ ≤ A * dist x y ^ (-(Module.finrank ℝ V : ℝ))) ∧
      (∀ x y y' : V, 2 * dist y y' < dist x y' →
        ‖K x y - K x y'‖ ≤ A * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ)))) ∧
      (∀ x x' y : V, 2 * dist x x' < dist x' y →
        ‖K x y - K x' y‖ ≤ A * (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ))))) := rfl

/-- Characterization of `StandardCZKernel` in terms of its size and two-sided Hölder
smoothness bounds. -/
@[simp, grind =]
theorem standardCZKernel_iff {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [SeminormedAddGroup G] {K : V → V → G} {A : ℝ≥0} {δ : ℝ} :
    StandardCZKernel K A δ ↔ FiniteDimensional ℝ V ∧ StronglyMeasurable (Function.uncurry K) ∧
      0 < δ ∧ (∀ x y : V, x ≠ y → ‖K x y‖ ≤ A * dist x y ^ (-(Module.finrank ℝ V : ℝ))) ∧
      (∀ x y y' : V, 2 * dist y y' < dist x y' →
        ‖K x y - K x y'‖ ≤ A * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ)))) ∧
      (∀ x x' y : V, 2 * dist x x' < dist x' y →
        ‖K x y - K x' y‖ ≤ A * (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ)))) := Iff.rfl

/-- Monotonicity of `StandardCZKernel` in the constant `A`. -/
theorem StandardCZKernel.mono {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [SeminormedAddGroup G] {K : V → V → G} {A₁ A₂ : ℝ≥0} {δ : ℝ}
    (hK : StandardCZKernel K A₁ δ) (hA : A₁ ≤ A₂) :
    StandardCZKernel K A₂ δ := by
  rcases hK with ⟨hfd, hsm, hδ, hsize, hright, hleft⟩
  have hle : (A₁ : ℝ) ≤ A₂ := NNReal.coe_le_coe.2 hA
  exact ⟨hfd, hsm, hδ,
    fun x y hxy ↦ (hsize x y hxy).trans (mul_le_mul_of_nonneg_right hle (by positivity)),
    fun x y y' h ↦ (hright x y y' h).trans (mul_le_mul_of_nonneg_right hle (by positivity)),
    fun x x' y h ↦ (hleft x x' y h).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

/-- The zero kernel is a standard Calderón–Zygmund kernel with constant `0`. -/
theorem standardCZKernel_zero {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [SeminormedAddGroup G] {δ : ℝ} (hδ : 0 < δ) :
    StandardCZKernel (0 : V → V → G) 0 δ := by
  refine ⟨inferInstance, stronglyMeasurable_const, hδ, ?_, ?_, ?_⟩ <;> simp

/-- Swapping the arguments of a standard Calderón–Zygmund kernel preserves the standard
Calderón–Zygmund condition with the same constant and exponent. -/
theorem StandardCZKernel.swap {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [SeminormedAddGroup G] {K : V → V → G} {A : ℝ≥0} {δ : ℝ}
    (hK : StandardCZKernel K A δ) :
    StandardCZKernel (fun x y ↦ K y x) A δ := by
  rcases hK with ⟨hfd, hsm, hδ, hsize, hright, hleft⟩
  exact ⟨hfd, hsm.comp_measurable measurable_swap, hδ,
    fun x y hxy ↦ by simpa only [dist_comm] using hsize y x hxy.symm,
    fun x y y' h ↦ by rw [dist_comm x y'] at h ⊢; exact hleft y y' x h,
    fun x x' y h ↦ by rw [dist_comm x' y] at h ⊢; exact hright y x x' h⟩

/-- Taking Hilbert-space adjoints of the transposed kernel preserves the standard
Calderón–Zygmund condition with the same constant and exponent. -/
theorem StandardCZKernel.adjoint {𝕜 V H G : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    {K : V → V → H →L[𝕜] G} {A : ℝ≥0} {δ : ℝ} (hK : StandardCZKernel K A δ) :
    StandardCZKernel (fun x y ↦ ContinuousLinearMap.adjoint (K y x)) A δ := by
  rcases hK.swap with ⟨hfd, hsm, hδ, hsize, hright, hleft⟩
  exact ⟨hfd, ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable hsm, hδ,
    fun x y hxy ↦ by rw [LinearIsometryEquiv.norm_map]; exact hsize x y hxy,
    fun x y y' h ↦ by rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hright x y y' h,
    fun x x' y h ↦ by rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hleft x x' y h⟩

/-- Lifting a scalar standard Calderón–Zygmund kernel to scalar multiples of the identity
operator preserves the standard Calderón–Zygmund condition. -/
theorem StandardCZKernel.smul_id {𝕜 V E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {k : V → V → 𝕜} {A : ℝ≥0} {δ : ℝ} (hK : StandardCZKernel k A δ) :
    StandardCZKernel (fun x y ↦ k x y • ContinuousLinearMap.id 𝕜 E) A δ := by
  rcases hK with ⟨hfd, hsm, hδ, hsize, hright, hleft⟩
  have hsm' : StronglyMeasurable
      (Function.uncurry fun x y ↦ k x y • ContinuousLinearMap.id 𝕜 E) :=
    hsm.smul_const (ContinuousLinearMap.id 𝕜 E)
  have hle : ∀ c : 𝕜, ‖c • ContinuousLinearMap.id 𝕜 E‖ ≤ ‖c‖ := fun c ↦
    (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
  exact ⟨hfd, hsm', hδ, fun x y hxy ↦ (hle _).trans (hsize x y hxy),
    fun x y y' h ↦ by rw [← sub_smul]; exact (hle _).trans (hright x y y' h),
    fun x x' y h ↦ by rw [← sub_smul]; exact (hle _).trans (hleft x x' y h)⟩

/-- Negative witness: a nonzero constant kernel on a nontrivial inner product space is never a
standard Calderón–Zygmund kernel. -/
theorem not_standardCZKernel_const_of_ne_zero {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Nontrivial V] [MeasurableSpace V] [SeminormedAddGroup G]
    {c : G} (hc : ‖c‖ ≠ 0) (A : ℝ≥0) (δ : ℝ) :
    ¬ StandardCZKernel (fun (_ _ : V) ↦ c) A δ := by
  rintro ⟨hfd, _, _, hsize, _, _⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hlim : Tendsto (fun t : ℝ ↦ (A : ℝ) * (t * ‖u‖) ^ (-(Module.finrank ℝ V : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop
      (Nat.cast_pos.2 Module.finrank_pos)).comp (Tendsto.atTop_mul_const (norm_pos_iff.2 hu)
        tendsto_id))
  obtain ⟨t, ht1, ht2⟩ := ((tendsto_order.1 hlim).2 ‖c‖
    (lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc))).and (eventually_gt_atTop (0 : ℝ)) |>.exists
  have hbound := hsize (t • u) 0 (smul_ne_zero ht2.ne' hu)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht2.le] at hbound
  linarith

/-! ### 3. Standard Kernels Satisfy Hörmander's Condition -/

/-- Every standard Calderón–Zygmund kernel satisfies Hörmander's condition with explicit
constant `A * volume (Metric.closedBall (0 : V) 1) * ENNReal.ofReal (2 ^ d / (2 ^ δ - 1))`. -/
theorem standardCZKernel_toHormanderKernel {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SeminormedAddGroup G] {K : V → V → G} {A : ℝ≥0} {δ : ℝ} (hK : StandardCZKernel K A δ) :
    HormanderKernel K
      (A * volume (Metric.closedBall (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) := by
  rcases hK with ⟨_, hsm, hδ, _, hright, _⟩
  refine ⟨hsm, fun y y' ↦ ?_⟩
  have hμ : ∀ r : ℝ, 0 < r → volume (Metric.closedBall y' r) ≤
      volume (Metric.closedBall (0 : V) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ V : ℝ)) := by
    intro r hr
    rw [Measure.addHaar_closedBall volume y' hr.le, Real.rpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (measure_mono Metric.ball_subset_closedBall) zero_le
  exact TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow hμ hδ (hright · y y')

/-- Dot-notation alias for `standardCZKernel_toHormanderKernel`. -/
theorem StandardCZKernel.toHormanderKernel {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SeminormedAddGroup G] {K : V → V → G} {A : ℝ≥0} {δ : ℝ} (hK : StandardCZKernel K A δ) :
    HormanderKernel K
      (A * volume (Metric.closedBall (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) :=
  standardCZKernel_toHormanderKernel hK

/-- The transposed kernel `fun x y ↦ K y x` of a standard Calderón–Zygmund kernel satisfies
Hörmander's condition with the same explicit constant. -/
theorem StandardCZKernel.toHormanderKernel_swap {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SeminormedAddGroup G] {K : V → V → G} {A : ℝ≥0} {δ : ℝ} (hK : StandardCZKernel K A δ) :
    HormanderKernel (fun x y ↦ K y x)
      (A * volume (Metric.closedBall (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) :=
  hK.swap.toHormanderKernel

/-- Every standard Calderón–Zygmund kernel admits a finite (`ℝ≥0`) Hörmander constant. -/
theorem StandardCZKernel.exists_hormanderKernel_nnreal {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SeminormedAddGroup G] {K : V → V → G} {A : ℝ≥0} {δ : ℝ} (hK : StandardCZKernel K A δ) :
    ∃ B : ℝ≥0, HormanderKernel K B := by
  have hfin : (A : ℝ≥0∞) * volume (Metric.closedBall (0 : V) 1) *
      ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne)
      ENNReal.ofReal_ne_top
  refine ⟨((A : ℝ≥0∞) * volume (Metric.closedBall (0 : V) 1) *
    ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))).toNNReal, ?_⟩
  simpa only [ENNReal.coe_toNNReal hfin] using hK.toHormanderKernel

/-! ### 4. Weak-Type `(1, 1)` Bound under Hörmander's Condition -/

/-- Explicit dimensional constant `2^d * 4 + (2 √d)^d + 4` appearing in the quantitative
weak-type `(1, 1)` Calderón–Zygmund inequality. -/
@[expose]
def weakTypeCZConst (d : ℕ) : ℝ≥0 :=
  2 ^ d * 4 + (2 * NNReal.sqrt d) ^ d + 4

section WeakType

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private noncomputable def czCoord : (Fin (Module.finrank ℝ V) → ℝ) ≃ᵐ V :=
  (MeasurableEquiv.toLp 2 _).trans (stdOrthonormalBasis ℝ V).measurableEquiv.symm

private theorem dist_le_dist_czCoord (x x' : Fin (Module.finrank ℝ V) → ℝ) :
    dist x x' ≤ dist (czCoord (V := V) x) (czCoord (V := V) x') := by
  change dist x x' ≤ dist ((stdOrthonormalBasis ℝ V).repr.symm (toLp 2 x))
    ((stdOrthonormalBasis ℝ V).repr.symm (toLp 2 x'))
  rw [LinearIsometryEquiv.dist_map]
  simpa using (PiLp.lipschitzWith_ofLp 2
    (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)).dist_le_mul (toLp 2 x) (toLp 2 x')

private theorem dist_czCoord_le (x x' : Fin (Module.finrank ℝ V) → ℝ) :
    dist (czCoord (V := V) x) (czCoord (V := V) x') ≤
      NNReal.sqrt (Module.finrank ℝ V) * dist x x' := by
  change dist ((stdOrthonormalBasis ℝ V).repr.symm (toLp 2 x))
    ((stdOrthonormalBasis ℝ V).repr.symm (toLp 2 x')) ≤ _
  rw [LinearIsometryEquiv.dist_map]
  have h := (PiLp.lipschitzWith_toLp 2
    (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)).dist_le_mul x x'
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Fintype.card_fin] at h
  rwa [NNReal.sqrt_eq_rpow]

private theorem measurePreserving_czCoord : MeasurePreserving (czCoord (V := V)) :=
  (stdOrthonormalBasis ℝ V).measurePreserving_measurableEquiv.symm.comp
    (PiLp.volume_preserving_toLp _)

private noncomputable def czLpCoord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E 2 (volume : Measure V) ≃ₗᵢ[ℝ]
      Lp E 2 (volume : Measure (Fin (Module.finrank ℝ V) → ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_czCoord (V := V))
    (measurePreserving_czCoord (V := V)).symm
    (.of_forall fun v ↦ (czCoord (V := V)).apply_symm_apply v)

private noncomputable def czCoordConj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) :
    Lp E 2 (volume : Measure (Fin (Module.finrank ℝ V) → ℝ)) →L[ℝ]
      Lp F 2 (volume : Measure (Fin (Module.finrank ℝ V) → ℝ)) :=
  (czLpCoord (V := V) F : Lp F 2 (volume : Measure V) →L[ℝ] _) ∘L T ∘L
    ((czLpCoord (V := V) E).symm :
      Lp E 2 (volume : Measure (Fin (Module.finrank ℝ V) → ℝ)) →L[ℝ] _)

private theorem czCoordConj_lpCoord {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
    (f : Lp E 2 (volume : Measure V)) :
    czCoordConj T (czLpCoord (V := V) E f) = czLpCoord (V := V) F (T f) := by
  change czLpCoord (V := V) F (T ((czLpCoord (V := V) E).symm (czLpCoord (V := V) E f))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem enorm_czCoordConj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) :
    ‖czCoordConj T‖ₑ = ‖T‖ₑ := by
  suffices ‖czCoordConj T‖ = ‖T‖ by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm, coe_nnNorm,
      this]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f ↦ by
      change ‖czLpCoord (V := V) F (T ((czLpCoord (V := V) E).symm f))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact (T.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map]))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      have h := (czCoordConj T).le_opNorm (czLpCoord (V := V) E f)
      rwa [czCoordConj_lpCoord, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h)

private theorem mul_volume_lt_enorm_le_of_czCoordConj
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {A : ℝ≥0∞}
    (hA : ∀ (f : Lp E 2 (volume : Measure (Fin (Module.finrank ℝ V) → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖czCoordConj T f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ)
    (f : Lp E 2 (volume : Measure V)) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ := by
  have he := measurePreserving_czCoord (V := V)
  have h := hA (czLpCoord (V := V) E f) t
  have hS : MeasurableSet {v | t < ‖T f v‖ₑ} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (T f)).eNorm
  have hlevel : volume {x | t < ‖czCoordConj T (czLpCoord (V := V) E f) x‖ₑ} =
      volume {v | t < ‖T f v‖ₑ} := by
    rw [czCoordConj_lpCoord, ← he.measure_preimage hS.nullMeasurableSet]
    refine measure_congr ?_
    have hcoe : (czLpCoord (V := V) F (T f) : _ → F) =ᵐ[volume] (T f : V → F) ∘ czCoord :=
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ..
    filter_upwards [hcoe] with x hx
    simp only [hx, Function.comp_apply, mem_ofPred_eq, mem_preimage]
  have hnorm : ∫⁻ x, ‖czLpCoord (V := V) E f x‖ₑ = ∫⁻ v, ‖f v‖ₑ := by
    have hcoe : (czLpCoord (V := V) E f : _ → E) =ᵐ[volume] (f : V → E) ∘ czCoord :=
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ..
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      eLpNorm_congr_ae hcoe, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) he]
  rwa [hlevel, hnorm] at h

private theorem setLIntegral_compl_closedBall_enorm_czCoordConj_le
    {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {B : ℝ≥0∞} (hK : HormanderKernel K B)
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z))
    (f : Lp H 2 (volume : Measure (Fin (Module.finrank ℝ V) → ℝ)))
    (y : Fin (Module.finrank ℝ V) → ℝ) (r : ℝ)
    (hf : ∀ᵐ x, x ∉ Metric.closedBall y r → f x = 0) (hmean : ∫ x, f x = 0) :
    ∫⁻ x in (Metric.closedBall y (2 * NNReal.sqrt (Module.finrank ℝ V) * r))ᶜ,
      ‖czCoordConj T f x‖ₑ ≤ B * ∫⁻ x, ‖f x‖ₑ := by
  set e := czCoord (V := V)
  set L : ℝ := (NNReal.sqrt (Module.finrank ℝ V) : ℝ)
  have he := measurePreserving_czCoord (V := V)
  set g := (czLpCoord (V := V) H).symm f
  have hgsymm : (g : V → H) =ᵐ[volume] f ∘ e.symm := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ..
  have hge : g ∘ e =ᵐ[volume] f := by
    filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hgsymm] with x hx
    change g (e x) = f (e.symm (e x)) at hx; rwa [e.symm_apply_apply] at hx
  have hgs : ∀ᵐ v, v ∉ Metric.closedBall (e y) (L * r) → g v = 0 := by
    filter_upwards [hgsymm, he.symm.quasiMeasurePreserving.ae hf] with v hv hv' hvs
    rw [hv]; refine hv' fun hmem ↦ hvs ?_; rw [Metric.mem_closedBall] at hmem ⊢
    calc dist v (e y) = dist (e (e.symm v)) (e y) := by rw [e.apply_symm_apply]
      _ ≤ L * dist (e.symm v) y := dist_czCoord_le _ _
      _ ≤ L * r := by gcongr
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (e y) (L * r))) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hg : Integrable g := IntegrableOn.integrable_of_ae_notMem_eq_zero
    (((Lp.memLp g).restrict _).integrable one_le_two) hgs
  have hgmean : ∫ v, g v = 0 := by
    rw [← he.integral_comp' (fun v ↦ g v), ← hmean]; exact integral_congr_ae hge
  have hcanc := TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander hK.1 hK.2 hg hgs hgmean
    (hrep g _ (isCompact_closedBall _ _) hgs)
  have hsub : (Metric.closedBall y (2 * L * r))ᶜ ⊆
      e ⁻¹' (Metric.closedBall (e y) (2 * (L * r)))ᶜ := fun x hx hx' ↦ hx <| by
    rw [Metric.mem_closedBall, ← mul_assoc] at hx'; exact (dist_le_dist_czCoord x y).trans hx'
  calc ∫⁻ x in (Metric.closedBall y (2 * L * r))ᶜ, ‖czCoordConj T f x‖ₑ
      ≤ ∫⁻ x in e ⁻¹' (Metric.closedBall (e y) (2 * (L * r)))ᶜ, ‖czCoordConj T f x‖ₑ :=
        lintegral_mono_set hsub
    _ = ∫⁻ x in e ⁻¹' (Metric.closedBall (e y) (2 * (L * r)))ᶜ, ‖T g (e x)‖ₑ := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ he he.symm
          (.of_forall fun v ↦ (czCoord (V := V)).apply_symm_apply v) (T g)] with x hx
        change ‖czLpCoord (V := V) G (T g) x‖ₑ = _; rw [czLpCoord, hx, Function.comp_apply]
    _ = ∫⁻ v in (Metric.closedBall (e y) (2 * (L * r)))ᶜ, ‖T g v‖ₑ :=
        he.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun v ↦ ‖T g v‖ₑ) _
    _ ≤ B * ∫⁻ v, ‖g v‖ₑ := hcanc
    _ = B * ∫⁻ x, ‖f x‖ₑ := by
        rw [← he.lintegral_comp_emb e.measurableEmbedding]
        exact congrArg _ (lintegral_congr_ae (hge.mono fun x hx ↦ congrArg eNorm hx))

private theorem weakTypeOneOne_normalized [Nontrivial V]
    {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (U : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} (hU : ‖U‖ₑ ≤ 1) (hK : HormanderKernel K 1)
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → U f x = ∫ z, K x z (f z))
    (f : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞) :
    t * volume {x | t < ‖U f x‖ₑ} ≤ weakTypeCZConst (Module.finrank ℝ V) * ∫⁻ x, ‖f x‖ₑ := by
  have : Nonempty (Fin (Module.finrank ℝ V)) := ⟨⟨0, Module.finrank_pos⟩⟩
  refine mul_volume_lt_enorm_le_of_czCoordConj U (fun g s ↦ ?_) f t
  refine (ContinuousLinearMap.mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le
    (czCoordConj U)
    (setLIntegral_compl_closedBall_enorm_czCoordConj_le U hK hrep) g s).trans ?_
  rw [enorm_czCoordConj]
  have hconst : 2 ^ Fintype.card (Fin (Module.finrank ℝ V)) * (4 * ‖U‖ₑ ^ 2) +
      ENNReal.ofReal (2 * NNReal.sqrt (Module.finrank ℝ V)) ^
        Fintype.card (Fin (Module.finrank ℝ V)) + 4 * 1 ≤
      (weakTypeCZConst (Module.finrank ℝ V) : ℝ≥0∞) := by
    rw [Fintype.card_fin]
    have h4 : 4 * ‖U‖ₑ ^ 2 ≤ 4 := by
      calc 4 * ‖U‖ₑ ^ 2 ≤ 4 * 1 ^ 2 := by gcongr
        _ = 4 := by norm_num
    have hsqrt : ENNReal.ofReal (2 * NNReal.sqrt (Module.finrank ℝ V)) =
        ((2 * NNReal.sqrt (Module.finrank ℝ V) : ℝ≥0) : ℝ≥0∞) := by
      rw [← NNReal.coe_two, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    rw [hsqrt, weakTypeCZConst]; push_cast; gcongr; norm_num
  exact mul_le_mul_of_nonneg_right hconst zero_le

end WeakType

/-- **Calderón–Zygmund weak-type `(1, 1)` inequality under Hörmander's condition.** Any bounded
linear operator `T` on `L²(V)` over a nontrivial finite-dimensional real inner product space `V`
that agrees off compact supports with a Hörmander kernel `K` of bound `B : ℝ≥0` satisfies
`t * volume {x | t < ‖T f x‖ₑ} ≤ weakTypeCZConst d * (‖T‖ₑ + B) * ∫⁻ x, ‖f x‖ₑ`. -/
theorem weakTypeOneOne_of_l2_and_hormander {V H G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {B : ℝ≥0} (hK : HormanderKernel K B)
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z))
    (f : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤
      weakTypeCZConst (Module.finrank ℝ V) * (‖T‖ₑ + B) * ∫⁻ x, ‖f x‖ₑ := by
  set s : ℝ≥0 := ‖T‖₊ + B
  rcases eq_or_ne s 0 with hs0 | hs0
  · have hT0 : T = 0 := by
      rw [← nnNorm_eq_zero]; exact le_antisymm ((le_self_add : ‖T‖₊ ≤ s).trans_eq hs0) bot_le
    have hae : ∀ᵐ x, T f x = 0 := by rw [hT0, zero_apply]; exact Lp.coeFn_zero G 2 volume
    have hvol : volume {x | t < ‖T f x‖ₑ} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hae] with x hx; simp [hx]
    simp [hvol]
  · have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
    set c : ℝ≥0 := s⁻¹; have hc_pos : 0 < c := inv_pos.2 hs_pos
    set U : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V) := (c : ℝ) • T
    set K' : V → V → H →L[ℝ] G := fun x y ↦ (c : ℝ) • K x y
    have hU_norm : ‖U‖ₑ ≤ 1 := by
      rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      calc ‖U‖ ≤ ‖(c : ℝ)‖ * ‖T‖ := norm_smul_le _ _
        _ = (c : ℝ) * ‖T‖₊ := by simp [Real.norm_of_nonneg c.coe_nonneg]
        _ ≤ (c : ℝ) * s := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 le_self_add) c.coe_nonneg
        _ = 1 := inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hs0)
    have hK' : HormanderKernel K' 1 := by
      refine (hK.smul (c : ℝ)).mono ?_
      rw [Real.eNorm_eq_ofReal NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal,
        ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe]
      exact (mul_le_mul_of_nonneg_left le_add_self zero_le).trans_eq (inv_mul_cancel₀ hs0)
    have hrep' : ∀ (g : Lp H 2 (volume : Measure V)) (s₀ : Set V), IsCompact s₀ →
        (∀ᵐ x, x ∉ s₀ → g x = 0) → ∀ᵐ x, x ∉ s₀ → U g x = ∫ z, K' x z (g z) := by
      intro g s₀ hs₀ hg
      filter_upwards [Lp.coeFn_smul (c : ℝ) (T g), hrep g s₀ hs₀ hg] with x hx1 hx2 hxs₀
      rw [show U g = (c : ℝ) • T g from rfl, hx1, Pi.smul_apply, hx2 hxs₀]
      simp only [K', smul_apply]; exact (integral_smul (c : ℝ) fun z ↦ K x z (g z)).symm
    rcases eq_or_ne t 0 with rfl | ht0; · simp
    rcases eq_or_ne t ∞ with rfl | ht_top
    · rw [show {x : V | ∞ < ‖T f x‖ₑ} = ∅ by ext x; simp]; simp
    have hlevel : volume {x | t < ‖T f x‖ₑ} = volume {x | (c : ℝ≥0∞) * t < ‖U f x‖ₑ} := by
      refine measure_congr ?_
      filter_upwards [Lp.coeFn_smul (c : ℝ) (T f)] with x hx
      simp only [show U f = (c : ℝ) • T f from rfl, hx, Pi.smul_apply, eNorm_smul,
        Real.eNorm_eq_ofReal NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.mul_lt_mul_iff_right (ENNReal.coe_ne_zero.2 hc_pos.ne')
        ENNReal.coe_ne_top).symm
    have hstep := weakTypeOneOne_normalized U hU_norm hK' hrep' f ((c : ℝ≥0∞) * t)
    rw [← hlevel] at hstep
    have hsc : (s : ℝ≥0∞) * (c : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul, mul_inv_cancel₀ hs0, ENNReal.coe_one]
    have hs_eq : (s : ℝ≥0∞) = ‖T‖ₑ + B := by simp [s, eNorm_eq_nnNorm]
    calc t * volume {x | t < ‖T f x‖ₑ}
        = (s : ℝ≥0∞) * ((c : ℝ≥0∞) * t * volume {x | t < ‖T f x‖ₑ}) := by
          rw [← mul_assoc, ← mul_assoc, hsc, one_mul]
      _ ≤ (s : ℝ≥0∞) * (weakTypeCZConst (Module.finrank ℝ V) * ∫⁻ x, ‖f x‖ₑ) :=
          mul_le_mul_of_nonneg_left hstep zero_le
      _ = weakTypeCZConst (Module.finrank ℝ V) * (‖T‖ₑ + B) * ∫⁻ x, ‖f x‖ₑ := by rw [hs_eq]; ring

/-- `ℝ≥0∞`-bounded variant of `weakTypeOneOne_of_l2_and_hormander` for finite `B ≠ ∞`. -/
theorem weakTypeOneOne_of_l2_and_hormander_ennreal {V H G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {B : ℝ≥0∞} (hB_top : B ≠ ∞) (hK : HormanderKernel K B)
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z))
    (f : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤
      weakTypeCZConst (Module.finrank ℝ V) * (‖T‖ₑ + B) * ∫⁻ x, ‖f x‖ₑ := by
  have hK' : HormanderKernel K B.toNNReal := by simpa only [ENNReal.coe_toNNReal hB_top] using hK
  simpa only [ENNReal.coe_toNNReal hB_top] using weakTypeOneOne_of_l2_and_hormander T hK' hrep f t

/-! ### 5. Strong-Type `(p, p)` Bounds (`1 < p < ∞`) without Blow-up at `p = 2` -/

/-- Explicit dimensional constant appearing in the strong-type `(p, p)` Calderón–Zygmund
inequality `‖T f‖_p ≤ strongTypeCZConst d * (p^2 / (p - 1)) * (‖T‖ + max B B') * ‖f‖_p`. -/
@[expose]
def strongTypeCZConst (d : ℕ) : ℝ≥0 :=
  4 * weakTypeCZConst d + 8 * (5 * (4 * weakTypeCZConst d + 4)) ^ 3

section StrongType

variable {V H G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

private theorem rpow_one_div_le_self_of_one_le {x : ℝ≥0∞} (hx1 : 1 ≤ x)
    {P : ℝ} (hP : 1 ≤ P) : x ^ (1 / P) ≤ x :=
  (ENNReal.rpow_le_rpow_of_exponent_le hx1
    (div_le_one_of_le₀ hP (by positivity))).trans_eq (ENNReal.rpow_one x)

private theorem four_le_sq_div_sub_one {P : ℝ} (hP : 1 < P) : 4 ≤ P ^ 2 / (P - 1) := by
  rw [le_div_iff₀ (sub_pos.2 hP)]; nlinarith [sq_nonneg (P - 2)]

private theorem one_le_strongTypeCZConst (d : ℕ) : (1 : ℝ≥0∞) ≤ strongTypeCZConst d := by
  rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
  simp only [strongTypeCZConst, weakTypeCZConst]
  calc (1 : ℝ≥0) ≤ 4 * 4 := by norm_num
    _ ≤ 4 * (2 ^ d * 4 + (2 * NNReal.sqrt d) ^ d + 4) :=
          mul_le_mul_of_nonneg_left le_add_self zero_le
    _ ≤ 4 * (2 ^ d * 4 + (2 * NNReal.sqrt d) ^ d + 4) +
          8 * (5 * (4 * (2 ^ d * 4 + (2 * NNReal.sqrt d) ^ d + 4) + 4)) ^ 3 := le_self_add

omit [CompleteSpace H] [CompleteSpace G] in
private theorem strongType_regime_one
    (U : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)) (hU : ‖U‖ₑ ≤ 1)
    (hweak : ∀ (g : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖U g x‖ₑ} ≤
        (2 * (weakTypeCZConst (Module.finrank ℝ V) : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp32 : p ≤ ENNReal.ofReal (3 / 2))
    (f : Lp H 2 (volume : Measure V)) :
    eLpNorm (U f) p volume ≤
      (4 * weakTypeCZConst (Module.finrank ℝ V) + 4 : ℝ≥0) *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) * eLpNorm f p volume := by
  set d := Module.finrank ℝ V; set P := p.toReal
  have hp_top : p ≠ ∞ := (hp32.trans_lt ENNReal.ofReal_lt_top).ne
  have hP1 : 1 < P := by simpa [P] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
  have hp2 : p < 2 := hp32.trans_lt (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
  have hmarc := ContinuousLinearMap.eLpNorm_le_of_rpow_mul_meas_lt_le U zero_lt_one hp1 hp2
    ENNReal.ofNat_ne_top (fun g s ↦ by simpa using hweak g s) f
  refine hmarc.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  set C₁ : ℝ≥0 := 4 * weakTypeCZConst d + 4; set Q : ℝ := P ^ 2 / (P - 1)
  have hP32 : P ≤ 3 / 2 := by
    have h := (ENNReal.toReal_le_toReal hp_top ENNReal.ofReal_ne_top).2 hp32
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hQ4 : 4 ≤ Q := four_le_sq_div_sub_one hP1
  have hP_sub : 0 < P - 1 := sub_pos.2 hP1
  have hratio1 : P / (P - 1) ≤ Q := div_le_div_of_nonneg_right (by nlinarith) hP_sub.le
  have hratio2 : P / (2 - P) ≤ Q :=
    (div_le_div_of_nonneg_left (by linarith) hP_sub (by linarith)).trans hratio1
  have h1 : ENNReal.ofReal (P / (P - 1)) * (2 ^ (1 : ℝ) * (2 * weakTypeCZConst d)) ≤
      ENNReal.ofReal Q * (4 * weakTypeCZConst d) := by
    rw [ENNReal.rpow_one]
    calc ENNReal.ofReal (P / (P - 1)) * (2 * (2 * weakTypeCZConst d))
        = ENNReal.ofReal (P / (P - 1)) * (4 * weakTypeCZConst d) := by ring
      _ ≤ ENNReal.ofReal Q * (4 * weakTypeCZConst d) := by gcongr
  have h2 : ENNReal.ofReal (P / (2 - P)) * (2 ^ (2 : ℝ) * ‖U‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal Q * 4 := by
    have hU2 : (2 : ℝ≥0∞) ^ (2 : ℝ) * ‖U‖ₑ ^ (2 : ℝ) ≤ 4 :=
      (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hU (by norm_num)) zero_le).trans_eq
        (by norm_num)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hratio2) hU2
  have hbase : ENNReal.ofReal (P / (P - 1)) * (2 ^ (1 : ℝ) * (2 * weakTypeCZConst d)) +
      ENNReal.ofReal (P / (2 - P)) * (2 ^ (2 : ℝ) * ‖U‖ₑ ^ (2 : ℝ)) ≤
      (C₁ : ℝ≥0∞) * ENNReal.ofReal Q := by
    refine (add_le_add h1 h2).trans_eq ?_; simp only [C₁]; push_cast; ring
  have hge1 : 1 ≤ (C₁ : ℝ≥0∞) * ENNReal.ofReal Q := by
    have hC1 : (1 : ℝ≥0∞) ≤ C₁ := by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]; exact le_add_of_nonneg_of_le bot_le (by norm_num)
    have hQ1 : 1 ≤ ENNReal.ofReal Q :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ Q)
    exact one_mul (1 : ℝ≥0∞) ▸ mul_le_mul' hC1 hQ1
  simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat] using
    (ENNReal.rpow_le_rpow hbase (by positivity)).trans (rpow_one_div_le_self_of_one_le hge1 hP1.le)

private theorem strongType_three_of_dual
    (U : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)) (hU : ‖U‖ₑ ≤ 1)
    (hweak' : ∀ (g : Lp G 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖ContinuousLinearMap.adjoint U g x‖ₑ} ≤
        (2 * (weakTypeCZConst (Module.finrank ℝ V) : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ)
    (f : Lp H 2 (volume : Measure V)) :
    eLpNorm (U f) 3 volume ≤
      (5 * (4 * weakTypeCZConst (Module.finrank ℝ V) + 4) : ℝ≥0) * eLpNorm f 3 volume := by
  set d := Module.finrank ℝ V; set C₁ : ℝ≥0 := 4 * weakTypeCZConst d + 4
  have hAdj_norm : ‖ContinuousLinearMap.adjoint U‖ₑ ≤ 1 := by rwa [LinearIsometryEquiv.eNorm_map]
  have hconj : (3 : ℝ≥0∞).HolderConjugate (ENNReal.ofReal (3 / 2)) :=
    ENNReal.HolderConjugate.of_toReal <| by
      rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num)]
      exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hdual := ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le U (p := 3) (q := 3)
    (by norm_num) (fun g ↦ strongType_regime_one (ContinuousLinearMap.adjoint U) hAdj_norm hweak'
      (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
      le_rfl g) f
  refine hdual.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  have hval : ((ENNReal.ofReal (3 / 2)).toReal ^ 2 /
      ((ENNReal.ofReal (3 / 2)).toReal - 1)) ≤ 5 := by
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  calc (C₁ : ℝ≥0∞) * ENNReal.ofReal ((ENNReal.ofReal (3 / 2)).toReal ^ 2 /
          ((ENNReal.ofReal (3 / 2)).toReal - 1))
      ≤ (C₁ : ℝ≥0∞) * ENNReal.ofReal 5 := by gcongr
    _ = ((5 * C₁ : ℝ≥0) : ℝ≥0∞) := by
        rw [show ENNReal.ofReal 5 = (5 : ℝ≥0∞) by norm_num]; push_cast; ring

omit [CompleteSpace H] in
private theorem strongType_regime_mid
    (U : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    (hweak : ∀ (g : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖U g x‖ₑ} ≤
        (2 * (weakTypeCZConst (Module.finrank ℝ V) : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ)
    (h3 : ∀ g : Lp H 2 (volume : Measure V),
      eLpNorm (U g) 3 volume ≤
        (5 * (4 * weakTypeCZConst (Module.finrank ℝ V) + 4) : ℝ≥0) * eLpNorm g 3 volume)
    {p : ℝ≥0∞} (hp32 : ENNReal.ofReal (3 / 2) < p) (hp2 : p < 2)
    (f : Lp H 2 (volume : Measure V)) :
    eLpNorm (U f) p volume ≤
      strongTypeCZConst (Module.finrank ℝ V) *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) * eLpNorm f p volume := by
  set d := Module.finrank ℝ V; set P := p.toReal
  set W : ℝ≥0 := weakTypeCZConst d; set C₁ : ℝ≥0 := 4 * W + 4; set C₃ : ℝ≥0 := 5 * C₁
  have hp_top : p ≠ ∞ := (hp2.trans_le le_top).ne; have hp0 : p ≠ 0 := (pos_of_gt hp32).ne'
  have hP32 : 3 / 2 < P := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hp_top).2 hp32
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hP2 : P < 2 := by
    simpa [P] using (ENNReal.toReal_lt_toReal hp_top ENNReal.ofNat_ne_top).2 hp2
  have hP1 : 1 < P := by linarith
  have hP_pos : 0 < P := by linarith
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  set U₃ : Lp H 3 (volume : Measure V) →L[ℝ] Lp G 3 (volume : Measure V) :=
    U.strongTypeExtension C₃ (fun g _ ↦ h3 g) (by norm_num)
  have hpoint : ∀ t : ℝ, 0 < t →
      volume {y | ENNReal.ofReal t < ‖U f y‖ₑ} ≤
        ((4 * (W : ℝ≥0∞)) * ENNReal.ofReal (t ^ (-1 : ℝ)) *
          ∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) +
        ((8 * (C₃ : ℝ≥0∞) ^ 3) * ENNReal.ofReal (t ^ (-3 : ℝ)) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal t}, ‖f x‖ₑ ^ (3 : ℝ)) := by
    intro t ht
    set S := {x : V | ENNReal.ofReal t < ‖f x‖ₑ}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (Lp.stronglyMeasurable f).eNorm
    have hm₁ := (Lp.memLp f).indicator hS.nullMeasurableSet
    have hm₂ := (Lp.memLp f).indicator hS.compl.nullMeasurableSet
    set f₁ := hm₁.toLp (S.indicator f); set f₂ := hm₂.toLp (Sᶜ.indicator f)
    have hUf : U f = U f₁ + U f₂ := by
      rw [← map_add]; congr 1; refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add f₁ f₂, hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x hx h1 h2
      rw [hx, Pi.add_apply, h1, h2, indicator_self_add_compl_apply]
    have ht2_pos : 0 < t / 2 := half_pos ht
    have hpart1 : volume {y | ENNReal.ofReal (t / 2) < ‖U f₁ y‖ₑ} ≤
        (4 * (W : ℝ≥0∞)) * ENNReal.ofReal (t ^ (-1 : ℝ)) *
          ∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ) := by
      have hw := hweak f₁ (ENNReal.ofReal (t / 2))
      have hmul : ENNReal.ofReal (t / 2) ≠ 0 ∧ ENNReal.ofReal (t / 2) ≠ ∞ :=
        ⟨(ENNReal.ofReal_pos.2 ht2_pos).ne', ENNReal.ofReal_ne_top⟩
      have hle : volume {y | ENNReal.ofReal (t / 2) < ‖U f₁ y‖ₑ} ≤
          (ENNReal.ofReal (t / 2))⁻¹ * ((2 * (W : ℝ≥0∞)) * ∫⁻ x, ‖f₁ x‖ₑ) := by
        calc volume {y | ENNReal.ofReal (t / 2) < ‖U f₁ y‖ₑ}
            = (ENNReal.ofReal (t / 2))⁻¹ *
                (ENNReal.ofReal (t / 2) * volume {y | ENNReal.ofReal (t / 2) < ‖U f₁ y‖ₑ}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hmul.1 hmul.2, one_mul]
          _ ≤ (ENNReal.ofReal (t / 2))⁻¹ * ((2 * (W : ℝ≥0∞)) * ∫⁻ x, ‖f₁ x‖ₑ) :=
              mul_le_mul_of_nonneg_left hw zero_le
      have hnorm1 : ∫⁻ x, ‖f₁ x‖ₑ = ∫⁻ x in S, ‖f x‖ₑ ^ (1 : ℝ) := by
        simp_rw [ENNReal.rpow_one]; rw [← lintegral_indicator hS]
        refine lintegral_congr_ae ?_
        filter_upwards [hm₁.coeFn_toLp] with x hx
        rw [hx]; by_cases hxs : x ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hxs]
      have hinv : (ENNReal.ofReal (t / 2))⁻¹ * (2 * (W : ℝ≥0∞)) =
          (4 * (W : ℝ≥0∞)) * ENNReal.ofReal (t ^ (-1 : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
          ENNReal.inv_div (by norm_num) (by norm_num),
          Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos ht, div_eq_mul_inv]; ring
      rw [hnorm1, ← mul_assoc, hinv] at hle; exact hle
    have hf₂_mem3 : MemLp (f₂ : V → H) 3 volume := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f₂)]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
      have hbound : ∫⁻ x, ‖f₂ x‖ₑ ^ (3 : ℝ) ≤ ENNReal.ofReal t * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_const_mul'' _ ((Lp.aestronglyMeasurable f).eNorm.pow_const (2 : ℝ))]
        refine lintegral_mono_ae ?_
        filter_upwards [hm₂.coeFn_toLp] with x hx
        rw [show (f₂ : V → H) x = Sᶜ.indicator f x from hx]
        by_cases hxs : x ∈ S
        · simp only [indicator_of_notMem (show x ∉ Sᶜ from not_not.2 hxs), eNorm_zero,
            ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3), zero_le]
        · have hxle : ‖f x‖ₑ ≤ ENNReal.ofReal t := not_lt.1 hxs
          have h3eq : ‖Sᶜ.indicator (f : V → H) x‖ₑ ^ (3 : ℝ) = ‖f x‖ₑ * ‖f x‖ₑ ^ (2 : ℝ) := by
            simp only [indicator_of_mem (show x ∈ Sᶜ from hxs), ENNReal.rpow_ofNat, pow_succ']
          rw [h3eq]; exact mul_le_mul_of_nonneg_right hxle zero_le
      refine hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      have h2fin : eLpNorm f 2 volume < ∞ := Lp.memLp f
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat] at h2fin
      calc ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)
          = ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
            rw [one_div, ENNReal.rpow_inv_rpow (by norm_num)]
        _ < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) h2fin.ne
    have hU₃_eq : (U₃ (hf₂_mem3.toLp f₂) : V → G) =ᵐ[volume] U f₂ :=
      U.strongTypeExtension_apply_of_memLp C₃ (fun g _ ↦ h3 g) (by norm_num) f₂ hf₂_mem3
    have hUf₂_3 : eLpNorm (U f₂) 3 volume ≤ C₃ * eLpNorm f₂ 3 volume := by
      rw [← eLpNorm_congr_ae hU₃_eq, ← eLpNorm_congr_ae hf₂_mem3.coeFn_toLp]
      exact U₃.eLpNorm_apply_le_of_norm_le
        (U.norm_strongTypeExtension_le C₃ (fun g _ ↦ h3 g) (by norm_num)) _
    have hpart2 : volume {y | ENNReal.ofReal (t / 2) < ‖U f₂ y‖ₑ} ≤
        (8 * (C₃ : ℝ≥0∞) ^ 3) * ENNReal.ofReal (t ^ (-3 : ℝ)) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal t}, ‖f x‖ₑ ^ (3 : ℝ) := by
      have hchev := mul_meas_ge_le_pow_eLpNorm' (μ := volume) (f := (U f₂ : V → G))
        (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num) (ENNReal.ofReal (t / 2))
      have hmono : volume {y | ENNReal.ofReal (t / 2) < ‖U f₂ y‖ₑ} ≤
          volume {y | ENNReal.ofReal (t / 2) ≤ ‖U f₂ y‖ₑ} :=
        measure_mono fun _ (hy : ENNReal.ofReal (t / 2) < _) ↦ le_of_lt hy
      have hpow : eLpNorm (U f₂) 3 volume ^ (3 : ℝ) ≤
          (C₃ : ℝ≥0∞) ^ 3 * ∫⁻ x in Sᶜ, ‖f x‖ₑ ^ (3 : ℝ) := by
        calc eLpNorm (U f₂) 3 volume ^ (3 : ℝ)
            ≤ ((C₃ : ℝ≥0∞) * eLpNorm f₂ 3 volume) ^ (3 : ℝ) :=
              ENNReal.rpow_le_rpow hUf₂_3 (by norm_num)
          _ = (C₃ : ℝ≥0∞) ^ (3 : ℝ) * eLpNorm f₂ 3 volume ^ (3 : ℝ) :=
              ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
          _ = (C₃ : ℝ≥0∞) ^ 3 * ∫⁻ x, ‖f₂ x‖ₑ ^ (3 : ℝ) := by
              rw [ENNReal.rpow_ofNat, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
                (by norm_num) (Lp.aestronglyMeasurable f₂), ENNReal.toReal_ofNat,
                one_div, ENNReal.rpow_inv_rpow (by norm_num)]
          _ = (C₃ : ℝ≥0∞) ^ 3 * ∫⁻ x in Sᶜ, ‖f x‖ₑ ^ (3 : ℝ) := by
              congr 1; rw [← lintegral_indicator hS.compl]; refine lintegral_congr_ae ?_
              filter_upwards [hm₂.coeFn_toLp] with x hx
              rw [hx]; by_cases hxs : x ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hxs]
      have hmul3 : ENNReal.ofReal (t / 2) ^ 3 ≠ 0 ∧ ENNReal.ofReal (t / 2) ^ 3 ≠ ∞ :=
        ⟨pow_ne_zero 3 (ENNReal.ofReal_pos.2 ht2_pos).ne', ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
      have hle : volume {y | ENNReal.ofReal (t / 2) < ‖U f₂ y‖ₑ} ≤
          (ENNReal.ofReal (t / 2) ^ 3)⁻¹ *
            ((C₃ : ℝ≥0∞) ^ 3 * ∫⁻ x in Sᶜ, ‖f x‖ₑ ^ (3 : ℝ)) := by
        rw [ENNReal.toReal_ofNat] at hchev
        calc volume {y | ENNReal.ofReal (t / 2) < ‖U f₂ y‖ₑ}
            = (ENNReal.ofReal (t / 2) ^ 3)⁻¹ *
                (ENNReal.ofReal (t / 2) ^ 3 * volume {y | ENNReal.ofReal (t / 2) < ‖U f₂ y‖ₑ}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hmul3.1 hmul3.2, one_mul]
          _ ≤ (ENNReal.ofReal (t / 2) ^ 3)⁻¹ *
                ((C₃ : ℝ≥0∞) ^ 3 * ∫⁻ x in Sᶜ, ‖f x‖ₑ ^ (3 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le; rw [← ENNReal.rpow_ofNat]
              exact (mul_le_mul_of_nonneg_left hmono zero_le).trans (hchev.trans hpow)
      have hinv3 : (ENNReal.ofReal (t / 2) ^ 3)⁻¹ * (C₃ : ℝ≥0∞) ^ 3 =
          (8 * (C₃ : ℝ≥0∞) ^ 3) * ENNReal.ofReal (t ^ (-3 : ℝ)) := by
        rw [← ENNReal.ofReal_pow ht2_pos.le 3, ← ENNReal.ofReal_inv_of_pos (by positivity),
          div_pow, inv_div, ENNReal.ofReal_div_of_pos (by positivity),
          Real.rpow_neg ht.le, Real.rpow_ofNat, ENNReal.ofReal_inv_of_pos (by positivity),
          show ENNReal.ofReal ((2 : ℝ) ^ 3) = 8 by norm_num, div_eq_mul_inv]; ring
      have hSc : Sᶜ = {x | ‖f x‖ₑ ≤ ENNReal.ofReal t} := by ext x; simp [S]
      rw [hSc, ← mul_assoc, hinv3] at hle; exact hle
    have hsub : {y | ENNReal.ofReal t < ‖U f y‖ₑ} ≤ᵐ[volume]
        {y | ENNReal.ofReal (t / 2) < ‖U f₁ y‖ₑ} ∪
          {y | ENNReal.ofReal (t / 2) < ‖U f₂ y‖ₑ} := by
      filter_upwards [Lp.coeFn_add (U f₁) (U f₂)] with y hy hlt
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot hlt
      refine (hlt.trans_le ?_).false
      calc ‖U f y‖ₑ = ‖U f₁ y + U f₂ y‖ₑ := by rw [hUf, hy, Pi.add_apply]
        _ ≤ ‖U f₁ y‖ₑ + ‖U f₂ y‖ₑ := eNorm_add_le _ _
        _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add hnot.1 hnot.2
        _ = ENNReal.ofReal t := by
            rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.add_halves]
    exact ((measure_mono_ae hsub).trans (measure_union_le _ _)).trans (add_le_add hpart1 hpart2)
  have hlint := TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
    (Lp.aestronglyMeasurable f).eNorm (Lp.aestronglyMeasurable (U f)).eNorm
    zero_lt_one hP1 (by linarith : P < 3) one_pos
    (A₀ := 4 * (W : ℝ≥0∞)) (A₁ := 8 * (C₃ : ℝ≥0∞) ^ 3)
    (by simpa only [one_mul] using hpoint)
  simp only [Real.one_rpow, mul_one] at hlint
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable (U f)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f)]
  refine (ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hP_pos.le)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hP_pos.le)]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  set Q : ℝ := P ^ 2 / (P - 1)
  have hQ4 : 4 ≤ Q := four_le_sq_div_sub_one hP1
  have hP_sub : 0 < P - 1 := sub_pos.2 hP1
  have hratio1 : P / (P - 1) ≤ Q := by
    dsimp only [Q]; rw [div_le_div_iff₀ hP_sub hP_sub]; nlinarith
  have hratio3 : P / (3 - P) ≤ Q :=
    (div_le_div_of_nonneg_left hP_pos.le hP_sub (by linarith)).trans hratio1
  have hbase : ENNReal.ofReal (P / (P - 1)) * (4 * (W : ℝ≥0∞)) +
      ENNReal.ofReal (P / (3 - P)) * (8 * (C₃ : ℝ≥0∞) ^ 3) ≤
      (strongTypeCZConst d : ℝ≥0∞) * ENNReal.ofReal Q := by
    calc ENNReal.ofReal (P / (P - 1)) * (4 * (W : ℝ≥0∞)) +
          ENNReal.ofReal (P / (3 - P)) * (8 * (C₃ : ℝ≥0∞) ^ 3)
        ≤ ENNReal.ofReal Q * (4 * (W : ℝ≥0∞)) + ENNReal.ofReal Q * (8 * (C₃ : ℝ≥0∞) ^ 3) := by
          gcongr
      _ = (strongTypeCZConst d : ℝ≥0∞) * ENNReal.ofReal Q := by
          simp only [strongTypeCZConst, W, C₃, C₁]; push_cast; ring
  have hge1 : 1 ≤ (strongTypeCZConst d : ℝ≥0∞) * ENNReal.ofReal Q :=
    one_mul (1 : ℝ≥0∞) ▸ mul_le_mul' (one_le_strongTypeCZConst d)
      ((ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ Q)).trans_eq' ENNReal.ofReal_one)
  change (ENNReal.ofReal (P / (P - 1)) * (4 * (W : ℝ≥0∞)) +
      ENNReal.ofReal (P / (3 - P)) * (8 * (C₃ : ℝ≥0∞) ^ 3)) ^ (1 / P) ≤ _
  exact (ENNReal.rpow_le_rpow hbase (by positivity)).trans
    (rpow_one_div_le_self_of_one_le hge1 hP1.le)

private theorem strongType_lt_two
    (U : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)) (hU : ‖U‖ₑ ≤ 1)
    (hweak : ∀ (g : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖U g x‖ₑ} ≤
        (2 * (weakTypeCZConst (Module.finrank ℝ V) : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ)
    (hweak' : ∀ (g : Lp G 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖ContinuousLinearMap.adjoint U g x‖ₑ} ≤
        (2 * (weakTypeCZConst (Module.finrank ℝ V) : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p < 2)
    (f : Lp H 2 (volume : Measure V)) :
    eLpNorm (U f) p volume ≤
      strongTypeCZConst (Module.finrank ℝ V) *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) * eLpNorm f p volume := by
  rcases le_or_gt p (ENNReal.ofReal (3 / 2)) with hp32 | hp32
  · refine (strongType_regime_one U hU hweak hp1 hp32 f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ zero_le) zero_le)
    simp only [strongTypeCZConst, ENNReal.coe_le_coe]
    have h4 : (4 : ℝ≥0) ≤ 4 * weakTypeCZConst (Module.finrank ℝ V) + 4 := le_add_self
    exact add_le_add le_rfl <|
      (show (4 : ℝ≥0) ≤ 8 * (5 * 4) ^ 3 by norm_num).trans (by gcongr)
  · exact strongType_regime_mid U hweak (strongType_three_of_dual U hU hweak') hp32 hp2 f

private theorem strongType_normalized
    (U : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)) (hU : ‖U‖ₑ ≤ 1)
    (hweak : ∀ (g : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖U g x‖ₑ} ≤
        (2 * (weakTypeCZConst (Module.finrank ℝ V) : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ)
    (hweak' : ∀ (g : Lp G 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖ContinuousLinearMap.adjoint U g x‖ₑ} ≤
        (2 * (weakTypeCZConst (Module.finrank ℝ V) : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) (f : Lp H 2 (volume : Measure V)) :
    eLpNorm (U f) p volume ≤
      strongTypeCZConst (Module.finrank ℝ V) *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) * eLpNorm f p volume := by
  set d := Module.finrank ℝ V
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · exact strongType_lt_two U hU hweak hweak' hp1 hp2 f
  · have hP2 : (2 : ℝ≥0∞).toReal ^ 2 / ((2 : ℝ≥0∞).toReal - 1) = 4 := by norm_num
    have h4 : (1 : ℝ≥0∞) ≤ strongTypeCZConst d * ENNReal.ofReal 4 := by
      rw [show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num]
      exact one_mul (1 : ℝ≥0∞) ▸ mul_le_mul' (one_le_strongTypeCZConst d) (by norm_num)
    calc eLpNorm (U f) 2 volume ≤ ‖U‖ₑ * eLpNorm f 2 volume := by
          rw [← MeasureTheory.Lp.eNorm_def, ← MeasureTheory.Lp.eNorm_def]; exact U.le_opENorm f
      _ ≤ 1 * eLpNorm f 2 volume := mul_le_mul_of_nonneg_right hU zero_le
      _ ≤ (strongTypeCZConst d : ℝ≥0∞) * ENNReal.ofReal 4 * eLpNorm f 2 volume :=
          mul_le_mul_of_nonneg_right h4 zero_le
      _ = strongTypeCZConst d *
            ENNReal.ofReal ((2 : ℝ≥0∞).toReal ^ 2 / ((2 : ℝ≥0∞).toReal - 1)) *
            eLpNorm f 2 volume := by rw [hP2]
  · set P := p.toReal; set P' := P / (P - 1)
    have hP2 : 2 < P := by simpa [P] using (ENNReal.toReal_lt_toReal (by norm_num) hp_top).2 hp2
    have hP_sub : 0 < P - 1 := by linarith
    have hP'1 : 1 < P' := by rw [lt_div_iff₀ hP_sub]; linarith
    have hP'2 : P' < 2 := by rw [div_lt_iff₀ hP_sub]; linarith
    have hconj : p.HolderConjugate (ENNReal.ofReal P') := ENNReal.HolderConjugate.of_toReal <| by
      rw [ENNReal.toReal_ofReal (by positivity)]
      exact Real.HolderConjugate.conjExponent (by linarith)
    have hAdj_norm : ‖ContinuousLinearMap.adjoint U‖ₑ ≤ 1 := by rwa [LinearIsometryEquiv.eNorm_map]
    have hweak'' : ∀ (g : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint U) g x‖ₑ} ≤
          (2 * (weakTypeCZConst d : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ := by simpa using hweak
    have hp'_gt1 : 1 < ENNReal.ofReal P' :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hP'1)).2 hP'1
    have hp'_lt2 : ENNReal.ofReal P' < 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hP'2
    have hdual := ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le U (p := p) (q := p) hp_top
      (fun g ↦ strongType_lt_two (ContinuousLinearMap.adjoint U) hAdj_norm hweak' hweak''
        hp'_gt1 hp'_lt2 g) f
    have hconj_id : (ENNReal.ofReal P').toReal ^ 2 / ((ENNReal.ofReal P').toReal - 1) =
        P ^ 2 / (P - 1) := by
      rw [ENNReal.toReal_ofReal (by positivity)]; have hne1 : P - 1 ≠ 0 := hP_sub.ne'
      simp only [P']; field_simp; ring
    rwa [hconj_id] at hdual

end StrongType

/-- **Calderón–Zygmund strong-type `(p, p)` inequality (`1 < p < ∞`) with sharp
`O(p^2 / (p - 1))` dependence.** If `T` is a bounded linear operator on `L²(V)` whose kernel `K`
and transposed adjoint kernel `(K y x)†` satisfy Hörmander's condition with constants `B` and `B'`,
then `‖T f‖_p ≤ strongTypeCZConst d * (p^2 / (p - 1)) * (‖T‖ + max B B') * ‖f‖_p` for all
`1 < p < ∞` with no blow-up near `p = 2`. -/
theorem lp_bounded_of_calderonZygmund {V H G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {B B' : ℝ≥0}
    (hK : HormanderKernel K B)
    (hK' : HormanderKernel (fun x y ↦ ContinuousLinearMap.adjoint (K y x)) B')
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z))
    (hrep' : ∀ (f : Lp G 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) →
        ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint T f x =
          ∫ z, ContinuousLinearMap.adjoint (K z x) (f z))
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp H 2 (volume : Measure V)) :
    eLpNorm (T f) p volume ≤
      strongTypeCZConst (Module.finrank ℝ V) *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) *
        (‖T‖ₑ + max B B') * eLpNorm f p volume := by
  set d := Module.finrank ℝ V
  set s : ℝ≥0 := ‖T‖₊ + max B B'
  rcases eq_or_ne s 0 with hs0 | hs0
  · have hT0 : T = 0 := by
      rw [← nnNorm_eq_zero]
      exact le_antisymm ((le_self_add : ‖T‖₊ ≤ s).trans_eq hs0) bot_le
    have hae : ∀ᵐ x, T f x = 0 := by rw [hT0, zero_apply]; exact Lp.coeFn_zero G 2 volume
    rw [eLpNorm_congr_ae hae]; change eLpNorm (0 : V → G) p volume ≤ _; rw [eLpNorm_zero]
    exact bot_le
  · set c : ℝ≥0 := s⁻¹
    set U : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V) := (c : ℝ) • T
    set K₁ : V → V → H →L[ℝ] G := fun x y ↦ (c : ℝ) • K x y
    set K₂ : V → V → G →L[ℝ] H := fun x y ↦ (c : ℝ) • ContinuousLinearMap.adjoint (K y x)
    have hce : ‖(c : ℝ)‖ₑ = (c : ℝ≥0∞) := by
      rw [Real.eNorm_eq_ofReal NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
    have hU_norm : ‖U‖ₑ ≤ 1 := by
      rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      calc ‖U‖ ≤ ‖(c : ℝ)‖ * ‖T‖ := norm_smul_le _ _
        _ = (c : ℝ) * ‖T‖₊ := by simp [Real.norm_of_nonneg c.coe_nonneg]
        _ ≤ (c : ℝ) * s := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 le_self_add) c.coe_nonneg
        _ = 1 := inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hs0)
    have hK₁ : HormanderKernel K₁ 1 := by
      refine (hK.smul (c : ℝ)).mono ?_
      rw [hce, ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le).trans
        ((mul_le_mul_of_nonneg_left le_add_self zero_le).trans_eq (inv_mul_cancel₀ hs0))
    have hK₂ : HormanderKernel K₂ 1 := by
      refine (hK'.smul (c : ℝ)).mono ?_
      rw [hce, ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le).trans
        ((mul_le_mul_of_nonneg_left le_add_self zero_le).trans_eq (inv_mul_cancel₀ hs0))
    have hrep₁ : ∀ (g : Lp H 2 (volume : Measure V)) (s₀ : Set V), IsCompact s₀ →
        (∀ᵐ x, x ∉ s₀ → g x = 0) → ∀ᵐ x, x ∉ s₀ → U g x = ∫ z, K₁ x z (g z) := by
      intro g s₀ hs₀ hg
      filter_upwards [Lp.coeFn_smul (c : ℝ) (T g), hrep g s₀ hs₀ hg] with x hx1 hx2 hxs₀
      rw [show U g = (c : ℝ) • T g from rfl, hx1, Pi.smul_apply, hx2 hxs₀]
      simp only [K₁, smul_apply]; exact (integral_smul (c : ℝ) fun z ↦ K x z (g z)).symm
    have hrep₂ : ∀ (g : Lp G 2 (volume : Measure V)) (s₀ : Set V), IsCompact s₀ →
        (∀ᵐ x, x ∉ s₀ → g x = 0) →
          ∀ᵐ x, x ∉ s₀ → ContinuousLinearMap.adjoint U g x = ∫ z, K₂ x z (g z) := by
      intro g s₀ hs₀ hg
      have hadj : ContinuousLinearMap.adjoint U = (c : ℝ) • ContinuousLinearMap.adjoint T := by
        rw [show U = (c : ℝ) • T from rfl, map_smulₛₗ]; simp
      filter_upwards [Lp.coeFn_smul (c : ℝ) (ContinuousLinearMap.adjoint T g),
        hrep' g s₀ hs₀ hg] with x hx1 hx2 hxs₀
      rw [hadj, smul_apply, hx1, Pi.smul_apply, hx2 hxs₀]; simp only [K₂, smul_apply]
      exact (integral_smul (c : ℝ) fun z ↦ ContinuousLinearMap.adjoint (K z x) (g z)).symm
    have hweak₁ : ∀ (g : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖U g x‖ₑ} ≤ (2 * (weakTypeCZConst d : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ := fun g t ↦
      (weakTypeOneOne_of_l2_and_hormander U hK₁ hrep₁ g t).trans <|
        mul_le_mul_of_nonneg_right (by
          exact (mul_le_mul_of_nonneg_left (add_le_add_left hU_norm 1) zero_le).trans_eq (by ring))
          zero_le
    have hweak₂ : ∀ (g : Lp G 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖ContinuousLinearMap.adjoint U g x‖ₑ} ≤
          (2 * (weakTypeCZConst d : ℝ≥0∞)) * ∫⁻ x, ‖g x‖ₑ := fun g t ↦
      (weakTypeOneOne_of_l2_and_hormander (ContinuousLinearMap.adjoint U) hK₂ hrep₂ g t).trans <|
        mul_le_mul_of_nonneg_right (by
          have ha : ‖ContinuousLinearMap.adjoint U‖ₑ ≤ 1 := by rwa [LinearIsometryEquiv.eNorm_map]
          exact (mul_le_mul_of_nonneg_left (add_le_add_left ha 1) zero_le).trans_eq (by ring))
          zero_le
    have hU_strong := strongType_normalized U hU_norm hweak₁ hweak₂ hp hp_top f
    have hsc_real : (s : ℝ) * (c : ℝ) = 1 := by exact_mod_cast mul_inv_cancel₀ hs0
    have hTf_eq : eLpNorm (T f) p volume = (s : ℝ≥0∞) * eLpNorm (U f) p volume := by
      have hae : (T f : V → G) =ᵐ[volume] ((s : ℝ) • (U f : V → G)) := by
        filter_upwards [Lp.coeFn_smul (c : ℝ) (T f)] with x hx
        simp only [Pi.smul_apply]
        rw [show U f = (c : ℝ) • T f from rfl, hx, Pi.smul_apply, smul_smul, hsc_real, one_smul]
      rw [eLpNorm_congr_ae hae, eLpNorm_const_smul,
        Real.eNorm_eq_ofReal NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
    have hs_eq : (s : ℝ≥0∞) = ‖T‖ₑ + max B B' := by simp [s, eNorm_eq_nnNorm]
    calc eLpNorm (T f) p volume
        = (s : ℝ≥0∞) * eLpNorm (U f) p volume := hTf_eq
      _ ≤ (s : ℝ≥0∞) * (strongTypeCZConst d *
            ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) * eLpNorm f p volume) :=
          mul_le_mul_of_nonneg_left hU_strong zero_le
      _ = strongTypeCZConst d *
            ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) *
            (‖T‖ₑ + max B B') * eLpNorm f p volume := by rw [hs_eq]; ring

/-- Strong-type `(p, p)` bound (`1 < p < ∞`) for an `L²`-bounded operator with a standard
Calderón–Zygmund kernel. -/
theorem lp_bounded_of_standardCZKernel {V H G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {A : ℝ≥0} {δ : ℝ} (hK : StandardCZKernel K A δ)
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z))
    (hrep' : ∀ (f : Lp G 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) →
        ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint T f x =
          ∫ z, ContinuousLinearMap.adjoint (K z x) (f z))
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp H 2 (volume : Measure V)) :
    eLpNorm (T f) p volume ≤
      strongTypeCZConst (Module.finrank ℝ V) *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) *
        (‖T‖ₑ + A * volume (Metric.closedBall (0 : V) 1) *
          ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) *
        eLpNorm f p volume := by
  set B_enn : ℝ≥0∞ := A * volume (Metric.closedBall (0 : V) 1) *
    ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))
  have hfin : B_enn ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne) ENNReal.ofReal_ne_top
  set B : ℝ≥0 := B_enn.toNNReal; have hB_eq : (B : ℝ≥0∞) = B_enn := ENNReal.coe_toNNReal hfin
  have hH₁ : HormanderKernel K B := by rw [hB_eq]; exact hK.toHormanderKernel
  have hH₂ : HormanderKernel (fun x y ↦ ContinuousLinearMap.adjoint (K y x)) B := by
    rw [hB_eq]; exact hK.adjoint.toHormanderKernel
  simpa only [max_self, hB_eq] using lp_bounded_of_calderonZygmund T hH₁ hH₂ hrep hrep' hp hp_top f

/-- Unique continuous extension of a Calderón–Zygmund operator on `L²(V)` to a bounded linear
operator `S : Lp H p volume →L[ℝ] Lp G p volume` for every `1 < p < ∞`. -/
theorem exists_lp_extension_of_calderonZygmund {V H G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {B B' : ℝ≥0}
    (hK : HormanderKernel K B)
    (hK' : HormanderKernel (fun x y ↦ ContinuousLinearMap.adjoint (K y x)) B')
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z))
    (hrep' : ∀ (f : Lp G 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) →
        ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint T f x =
          ∫ z, ContinuousLinearMap.adjoint (K z x) (f z))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ S : Lp H p (volume : Measure V) →L[ℝ] Lp G p (volume : Measure V),
      ‖S‖ₑ ≤ strongTypeCZConst (Module.finrank ℝ V) *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) * (‖T‖ₑ + max B B') ∧
      (∀ (f : Lp H 2 (volume : Measure V)) (hf : MemLp (f : V → H) p volume),
        (S (hf.toLp f) : V → G) =ᵐ[volume] T f) ∧
      ∀ S' : Lp H p (volume : Measure V) →L[ℝ] Lp G p (volume : Measure V),
        (∀ (f : Lp H 2 (volume : Measure V)) (hf : MemLp (f : V → H) p volume),
          (S' (hf.toLp f) : V → G) =ᵐ[volume] T f) → S' = S := by
  set C_enn : ℝ≥0∞ := strongTypeCZConst (Module.finrank ℝ V) *
    ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) * (‖T‖ₑ + max B B')
  have hfin : C_enn ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, ENNReal.coe_ne_top⟩)
  set C : ℝ≥0 := C_enn.toNNReal; have hC_eq : (C : ℝ≥0∞) = C_enn := ENNReal.coe_toNNReal hfin
  have hT_bound : ∀ f : Lp H 2 (volume : Measure V),
      MemLp (f : V → H) p volume → eLpNorm (T f) p volume ≤ C * eLpNorm f p volume := fun f _ ↦ by
    rw [hC_eq]; exact lp_bounded_of_calderonZygmund T hK hK' hrep hrep' hp hp_top f
  refine ⟨T.strongTypeExtension C hT_bound hp_top, ?_,
    fun f hf ↦ T.strongTypeExtension_apply_of_memLp C hT_bound hp_top f hf,
    fun S' hS' ↦ T.strongTypeExtension_unique_of_ae C hT_bound hp_top S' hS'⟩
  rw [← hC_eq, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
  exact T.norm_strongTypeExtension_le C hT_bound hp_top

/-! ### 6. Hilbert and Riesz Transform Instantiations -/

section HilbertAndRiesz

private theorem rieszConst_real : TauCeti.rieszConst ℝ = Real.pi⁻¹ := by
  rw [TauCeti.rieszConst_def, Module.finrank_self]; norm_num [Real.Gamma_one]

private theorem rieszKernel_real_eq (x y : ℝ) :
    TauCeti.rieszKernel (1 : ℝ) (x - y) = (Real.pi * (x - y))⁻¹ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [TauCeti.rieszKernel_apply, rieszConst_real, Module.finrank_self,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    norm_num [sq_abs]
    have hsub : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

private theorem adjoint_rieszTransform_restrictScalars_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : E) :
    ContinuousLinearMap.adjoint ((TauCeti.rieszTransform ℂ v).restrictScalars ℝ) =
      -(TauCeti.rieszTransform ℂ v).restrictScalars ℝ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  set u := ContinuousLinearMap.adjoint ((TauCeti.rieszTransform ℂ v).restrictScalars ℝ) x -
    (-(TauCeti.rieszTransform ℂ v).restrictScalars ℝ) x
  have hre : ∀ a b : Lp ℂ 2 (volume : Measure E), inner ℝ a b = RCLike.re (inner ℂ a b) :=
    fun a b ↦ by
      rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) a b)]
      exact integral_congr_ae (.of_forall fun _ ↦ real_inner_eq_re_inner ℂ _ _)
  have horth : ∀ y : Lp ℂ 2 (volume : Measure E), inner ℝ u y = 0 := fun y ↦ by
    simp only [u, neg_apply, sub_neg_eq_add, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left (𝕜 := ℝ)]
    rw [hre, hre]
    change RCLike.re (inner ℂ x (TauCeti.rieszTransform ℂ v y)) +
      RCLike.re (inner ℂ (TauCeti.rieszTransform ℂ v x) y) = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, TauCeti.adjoint_rieszTransform,
      neg_apply, inner_neg_left, map_neg, neg_add_cancel]
  exact horth u

private theorem hilbert_ae_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) {s : Set ℝ}
    (hs : IsCompact s) (hg : ∀ᵐ x, x ∉ s → g x = 0) :
    ∀ᵐ x, x ∉ s →
      (TauCeti.rieszTransform ℂ (1 : ℝ)).restrictScalars ℝ g x =
        ∫ z, ((Real.pi * (x - z))⁻¹ • ContinuousLinearMap.id ℝ ℂ) (g z) := by
  filter_upwards [TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) g hs hg] with x hx hxs
  change TauCeti.rieszTransform ℂ (1 : ℝ) g x = _; rw [hx hxs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); simp [rieszKernel_real_eq]

private theorem riesz_ae_eq_integral (d : ℕ) (j : Fin d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s) (hg : ∀ᵐ x, x ∉ s → g x = 0) :
    ∀ᵐ x, x ∉ s →
      (TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ))).restrictScalars ℝ g x =
        ∫ z, (TauCeti.rieszKernel (EuclideanSpace.single j (1 : ℝ)) (x - z) •
          ContinuousLinearMap.id ℝ ℂ) (g z) := by
  filter_upwards [TauCeti.ae_rieszTransform_eq_integral
    (EuclideanSpace.single j (1 : ℝ)) g hs hg] with x hx hxs
  change TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) g x = _; rw [hx hxs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); simp

end HilbertAndRiesz

/-- The real Hilbert kernel `(x, y) ↦ (π (x - y))⁻¹` is a standard Calderón–Zygmund kernel
on `ℝ` with constant `(π⁻¹ * 48).toNNReal` and Hölder exponent `1`. -/
theorem hilbertTransform_kernel_real_isStandardCZ :
    StandardCZKernel (fun x y : ℝ ↦ (Real.pi * (x - y))⁻¹) (Real.pi⁻¹ * 48).toNNReal 1 := by
  set A : ℝ≥0 := (Real.pi⁻¹ * 48).toNNReal
  have hA : (A : ℝ) = Real.pi⁻¹ * 48 := Real.coe_toNNReal _ (by positivity [Real.pi_pos])
  have hsm : StronglyMeasurable (Function.uncurry fun x y : ℝ ↦ (Real.pi * (x - y))⁻¹) :=
    ((continuous_const.mul (continuous_fst.sub continuous_snd)).measurable.inv).stronglyMeasurable
  have hright : ∀ x y y' : ℝ, 2 * dist y y' < dist x y' →
      ‖(Real.pi * (x - y))⁻¹ - (Real.pi * (x - y'))⁻¹‖ ≤
        A * (dist y y' ^ (1 : ℝ) * dist x y' ^ (-(Module.finrank ℝ ℝ + 1 : ℝ))) := by
    intro x y y' h
    rw [← rieszKernel_real_eq, ← rieszKernel_real_eq, Real.norm_eq_abs, hA]
    have hab : (x - y) - (x - y') = y' - y := by abel
    have h' : 2 * ‖(x - y) - (x - y')‖ < ‖x - y'‖ := by
      rwa [hab, norm_sub_rev, ← dist_eq_norm, ← dist_eq_norm]
    refine (TauCeti.abs_rieszKernel_sub_le (1 : ℝ) h').trans_eq ?_
    rw [rieszConst_real, Module.finrank_self, norm_one, mul_one, Real.rpow_one,
      Real.rpow_neg dist_nonneg, hab, norm_sub_rev, dist_eq_norm, dist_eq_norm]
    norm_num [div_eq_mul_inv]; ring
  refine ⟨inferInstance, hsm, zero_lt_one, ?_, hright, ?_⟩
  · intro x y hxy
    rw [Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos Real.pi_pos, mul_inv,
      Module.finrank_self, Nat.cast_one, Real.rpow_neg_one, dist_eq_norm, Real.norm_eq_abs, hA]
    nlinarith [inv_pos.2 (abs_pos.2 (sub_ne_zero.2 hxy)), inv_nonneg.2 Real.pi_pos.le]
  · intro x x' y h
    have hswap : (Real.pi * (x - y))⁻¹ - (Real.pi * (x' - y))⁻¹ =
        -((Real.pi * (y - x))⁻¹ - (Real.pi * (y - x'))⁻¹) := by
      rw [show Real.pi * (x - y) = -(Real.pi * (y - x)) by ring,
        show Real.pi * (x' - y) = -(Real.pi * (y - x')) by ring, inv_neg, inv_neg]; ring
    rw [hswap, norm_neg, dist_comm x' y]; exact hright y x x' (by rwa [dist_comm y x'])

/-- The complex Hilbert kernel `(x, y) ↦ ((π (x - y))⁻¹ : ℂ)` is a standard Calderón–Zygmund
kernel on `ℝ` with constant `(π⁻¹ * 48).toNNReal` and Hölder exponent `1`. -/
theorem hilbertTransform_kernel_isStandardCZ :
    StandardCZKernel (fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℂ))
      (Real.pi⁻¹ * 48).toNNReal 1 := by
  rcases hilbertTransform_kernel_real_isStandardCZ with ⟨hfd, hsm, hδ, hsize, hright, hleft⟩
  have heq : (Function.uncurry fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℂ)) =
      Complex.ofReal ∘ Function.uncurry fun x y : ℝ ↦ (Real.pi * (x - y))⁻¹ := by ext ⟨x, y⟩; simp
  refine ⟨hfd, heq ▸ Complex.continuous_ofReal.comp_stronglyMeasurable hsm, hδ,
    fun x y hxy ↦ by
      simpa only [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
        Complex.norm_real] using hsize x y hxy,
    fun x y y' h ↦ by
      simpa only [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
        Complex.norm_real] using hright x y y' h,
    fun x x' y h ↦ by
      simpa only [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
        Complex.norm_real] using hleft x x' y h⟩

/-- Quantitative weak-type `(1, 1)` bound for the Hilbert transform
`TauCeti.rieszTransform ℂ (1 : ℝ)` on `L²(ℝ; ℂ)`. -/
theorem hilbertTransform_weakTypeOneOne (f : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ≥0∞) :
    t * volume {x | t < ‖TauCeti.rieszTransform ℂ (1 : ℝ) f x‖ₑ} ≤
      weakTypeCZConst 1 *
        (‖(TauCeti.rieszTransform ℂ (1 : ℝ)).restrictScalars ℝ‖ₑ +
          (Real.pi⁻¹ * 48).toNNReal * volume (Metric.closedBall (0 : ℝ) 1) *
            ENNReal.ofReal (2 ^ (1 : ℝ) / (2 ^ (1 : ℝ) - 1))) *
        ∫⁻ x, ‖f x‖ₑ := by
  set H := (TauCeti.rieszTransform ℂ (1 : ℝ)).restrictScalars ℝ
  have hK_horm : HormanderKernel
      (fun x y : ℝ ↦ (Real.pi * (x - y))⁻¹ • ContinuousLinearMap.id ℝ ℂ)
      ((Real.pi⁻¹ * 48).toNNReal * volume (Metric.closedBall (0 : ℝ) 1) *
        ENNReal.ofReal (2 ^ (1 : ℝ) / (2 ^ (1 : ℝ) - 1))) := by
    simpa only [Module.finrank_self, Nat.cast_one] using
      (hilbertTransform_kernel_real_isStandardCZ.smul_id (E := ℂ)).toHormanderKernel
  have h := weakTypeOneOne_of_l2_and_hormander_ennreal H
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne)
      ENNReal.ofReal_ne_top) hK_horm (fun g _ hs hg ↦ hilbert_ae_eq_integral g hs hg) f t
  rwa [Module.finrank_self] at h

/-- Quantitative strong-type `(p, p)` bound (`1 < p < ∞`) with sharp `O(p^2 / (p - 1))`
constant for the Hilbert transform `TauCeti.rieszTransform ℂ (1 : ℝ)` on `L²(ℝ; ℂ)`. -/
theorem hilbertTransform_lp_bounded {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    eLpNorm (TauCeti.rieszTransform ℂ (1 : ℝ) f) p volume ≤
      strongTypeCZConst 1 *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) *
        (‖(TauCeti.rieszTransform ℂ (1 : ℝ)).restrictScalars ℝ‖ₑ +
          (Real.pi⁻¹ * 48).toNNReal * volume (Metric.closedBall (0 : ℝ) 1) *
            ENNReal.ofReal (2 ^ (1 : ℝ) / (2 ^ (1 : ℝ) - 1))) *
        eLpNorm f p volume := by
  set H := (TauCeti.rieszTransform ℂ (1 : ℝ)).restrictScalars ℝ
  set K : ℝ → ℝ → ℂ →L[ℝ] ℂ := fun x y ↦ (Real.pi * (x - y))⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have hrep' : ∀ (g : Lp ℂ 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → g x = 0) →
        ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint H g x =
          ∫ z, ContinuousLinearMap.adjoint (K z x) (g z) := by
    intro g s hs hg
    filter_upwards [Lp.coeFn_neg (H g), hilbert_ae_eq_integral g hs hg] with x hx1 hx2 hxs
    rw [adjoint_rieszTransform_restrictScalars_real (1 : ℝ), neg_apply, hx1, Pi.neg_apply,
      hx2 hxs, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hneg : (Real.pi * (z - x))⁻¹ = -(Real.pi * (x - z))⁻¹ := by
      rw [show Real.pi * (z - x) = -(Real.pi * (x - z)) by ring, inv_neg]
    simp only [K, hneg, neg_smul, map_neg, map_smul, ContinuousLinearMap.adjoint_id, neg_apply,
      smul_apply]
  have h := lp_bounded_of_standardCZKernel H
    (hilbertTransform_kernel_real_isStandardCZ.smul_id (E := ℂ))
    (fun g _ hs hg ↦ hilbert_ae_eq_integral g hs hg) hrep' hp hp_top f
  rwa [Module.finrank_self, Nat.cast_one] at h

/-- The `j`-th Riesz transform kernel `(x, y) ↦ TauCeti.rieszKernel (EuclideanSpace.single j 1)
(x - y)` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) is a standard Calderón–Zygmund kernel. -/
theorem rieszTransform_kernel_isStandardCZ (d : ℕ) (j : Fin d) :
    StandardCZKernel
      (fun x y : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.rieszKernel (EuclideanSpace.single j (1 : ℝ)) (x - y))
      (TauCeti.rieszConst (EuclideanSpace ℝ (Fin d)) * ((d + 2) * 4 ^ (d + 1))).toNNReal 1 := by
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  set c := TauCeti.rieszConst (EuclideanSpace ℝ (Fin d))
  set A : ℝ≥0 := (c * ((d + 2) * 4 ^ (d + 1))).toNNReal
  have hc_nonneg : 0 ≤ c := TauCeti.rieszConst_nonneg _
  have hA : (A : ℝ) = c * ((d + 2) * 4 ^ (d + 1)) := Real.coe_toNNReal _ (by positivity)
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hsm : StronglyMeasurable (Function.uncurry
      fun x y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.rieszKernel v (x - y)) :=
    ((TauCeti.measurable_rieszKernel v).comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  have hright : ∀ x y y' : EuclideanSpace ℝ (Fin d), 2 * dist y y' < dist x y' →
      ‖TauCeti.rieszKernel v (x - y) - TauCeti.rieszKernel v (x - y')‖ ≤
        A * (dist y y' ^ (1 : ℝ) *
          dist x y' ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 : ℝ))) := by
    intro x y y' h
    rw [Real.norm_eq_abs, hA, finrank_euclideanSpace_fin, Real.rpow_one,
      Real.rpow_neg dist_nonneg, dist_eq_norm, dist_eq_norm]
    have hab : (x - y) - (x - y') = y' - y := by abel
    have h' : 2 * ‖(x - y) - (x - y')‖ < ‖x - y'‖ := by
      rwa [hab, norm_sub_rev, ← dist_eq_norm, ← dist_eq_norm]
    refine (TauCeti.abs_rieszKernel_sub_le v h').trans_eq ?_
    rw [finrank_euclideanSpace_fin, hv_norm, hab, norm_sub_rev,
      show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_eq_mul_inv]
    ring
  refine ⟨inferInstance, hsm, zero_lt_one, ?_, hright, ?_⟩
  · intro x y hxy
    rw [Real.norm_eq_abs, finrank_euclideanSpace_fin, Real.rpow_neg dist_nonneg,
      Real.rpow_natCast, dist_eq_norm, ← div_eq_mul_inv, hA]
    refine (TauCeti.abs_rieszKernel_le v (x - y)).trans ?_
    rw [hv_norm, mul_one, finrank_euclideanSpace_fin]
    have h1 : (1 : ℝ) ≤ (d + 2) * 4 ^ (d + 1) := by
      have : (1 : ℝ) ≤ 4 ^ (d + 1) := one_le_pow₀ (by norm_num); nlinarith
    have hden : 0 < ‖x - y‖ ^ d := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) d
    have hpos : 0 ≤ TauCeti.rieszConst (EuclideanSpace ℝ (Fin d)) * ‖x - y‖ ^ d :=
      mul_nonneg (TauCeti.rieszConst_nonneg _) hden.le
    rw [div_le_div_iff₀ hden hden]; dsimp only [c]; nlinarith
  · intro x x' y h
    have hswap : TauCeti.rieszKernel v (x - y) - TauCeti.rieszKernel v (x' - y) =
        -(TauCeti.rieszKernel v (y - x) - TauCeti.rieszKernel v (y - x')) := by
      simp only [TauCeti.rieszKernel_apply, ← neg_sub y x, ← neg_sub y x', inner_neg_left,
        norm_neg]; ring
    rw [hswap, norm_neg, dist_comm x' y]; exact hright y x x' (by rwa [dist_comm y x'])

/-- The explicit coordinate Riesz kernel `(x, y) ↦ c_d (x_j - y_j) / ‖x - y‖^(d + 1)` on
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) is a standard Calderón–Zygmund kernel. -/
theorem rieszTransform_coord_kernel_isStandardCZ (d : ℕ) (j : Fin d) :
    StandardCZKernel
      (fun x y : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.rieszConst (EuclideanSpace ℝ (Fin d)) * (x j - y j) / ‖x - y‖ ^ (d + 1))
      (TauCeti.rieszConst (EuclideanSpace ℝ (Fin d)) * ((d + 2) * 4 ^ (d + 1))).toNNReal 1 := by
  have heq : (fun x y : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.rieszConst (EuclideanSpace ℝ (Fin d)) * (x j - y j) / ‖x - y‖ ^ (d + 1)) =
      fun x y : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.rieszKernel (EuclideanSpace.single j (1 : ℝ)) (x - y) := by
    ext x y; simp [TauCeti.rieszKernel_apply, EuclideanSpace.inner_single_right, PiLp.sub_apply]
  rw [heq]; exact rieszTransform_kernel_isStandardCZ d j

/-- Quantitative weak-type `(1, 1)` bound for the `j`-th Riesz transform
`TauCeti.rieszTransform ℂ (EuclideanSpace.single j 1)` on `L²(ℝ^d; ℂ)`. -/
theorem rieszTransform_weakTypeOneOne (d : ℕ) (j : Fin d)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (t : ℝ≥0∞) :
    t * volume {x | t < ‖TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f x‖ₑ} ≤
      weakTypeCZConst d *
        (‖(TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ))).restrictScalars ℝ‖ₑ +
          (TauCeti.rieszConst (EuclideanSpace ℝ (Fin d)) *
            ((d + 2) * 4 ^ (d + 1))).toNNReal *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ENNReal.ofReal (2 ^ (d : ℝ) / (2 ^ (1 : ℝ) - 1))) *
        ∫⁻ x, ‖f x‖ₑ := by
  have : Nonempty (Fin d) := ⟨j⟩
  set R := (TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ))).restrictScalars ℝ
  have hK_horm : HormanderKernel
      (fun x y : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.rieszKernel (EuclideanSpace.single j (1 : ℝ)) (x - y) •
          ContinuousLinearMap.id ℝ ℂ)
      ((TauCeti.rieszConst (EuclideanSpace ℝ (Fin d)) * ((d + 2) * 4 ^ (d + 1))).toNNReal *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ENNReal.ofReal (2 ^ (d : ℝ) / (2 ^ (1 : ℝ) - 1))) := by
    simpa only [finrank_euclideanSpace_fin] using
      ((rieszTransform_kernel_isStandardCZ d j).smul_id (E := ℂ)).toHormanderKernel
  have h := weakTypeOneOne_of_l2_and_hormander_ennreal R
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne)
      ENNReal.ofReal_ne_top) hK_horm (fun g _ hs hg ↦ riesz_ae_eq_integral d j g hs hg) f t
  rwa [finrank_euclideanSpace_fin] at h

/-- Quantitative strong-type `(p, p)` bound (`1 < p < ∞`) with sharp `O(p^2 / (p - 1))`
constant for the `j`-th Riesz transform `TauCeti.rieszTransform ℂ (EuclideanSpace.single j 1)`
on `L²(ℝ^d; ℂ)`. -/
theorem rieszTransform_lp_bounded (d : ℕ) (j : Fin d)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm (TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f) p volume ≤
      strongTypeCZConst d *
        ENNReal.ofReal (p.toReal ^ 2 / (p.toReal - 1)) *
        (‖(TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ))).restrictScalars ℝ‖ₑ +
          (TauCeti.rieszConst (EuclideanSpace ℝ (Fin d)) *
            ((d + 2) * 4 ^ (d + 1))).toNNReal *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ENNReal.ofReal (2 ^ (d : ℝ) / (2 ^ (1 : ℝ) - 1))) *
        eLpNorm f p volume := by
  have : Nonempty (Fin d) := ⟨j⟩
  set R := (TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ))).restrictScalars ℝ
  set K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ →L[ℝ] ℂ :=
    fun x y ↦ TauCeti.rieszKernel (EuclideanSpace.single j (1 : ℝ)) (x - y) •
      ContinuousLinearMap.id ℝ ℂ
  have hrep' : ∀ (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (s : Set (EuclideanSpace ℝ (Fin d))), IsCompact s →
      (∀ᵐ x, x ∉ s → g x = 0) →
        ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint R g x =
          ∫ z, ContinuousLinearMap.adjoint (K z x) (g z) := by
    intro g s hs hg
    filter_upwards [Lp.coeFn_neg (R g), riesz_ae_eq_integral d j g hs hg] with x hx1 hx2 hxs
    rw [adjoint_rieszTransform_restrictScalars_real (EuclideanSpace.single j (1 : ℝ)), neg_apply,
      hx1, Pi.neg_apply, hx2 hxs, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hneg : TauCeti.rieszKernel (EuclideanSpace.single j (1 : ℝ)) (z - x) =
        -TauCeti.rieszKernel (EuclideanSpace.single j (1 : ℝ)) (x - z) := by
      simp only [TauCeti.rieszKernel_apply, ← neg_sub x z, inner_neg_left, norm_neg]; ring
    simp only [K, hneg, neg_smul, map_neg, map_smul, ContinuousLinearMap.adjoint_id, neg_apply,
      smul_apply]
  have h := lp_bounded_of_standardCZKernel R
    ((rieszTransform_kernel_isStandardCZ d j).smul_id (E := ℂ))
    (fun g _ hs hg ↦ riesz_ae_eq_integral d j g hs hg) hrep' hp hp_top f
  rwa [finrank_euclideanSpace_fin] at h

end CalderonZygmund
