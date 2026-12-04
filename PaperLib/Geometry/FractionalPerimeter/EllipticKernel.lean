module

public import PaperLib.Analysis.PDE.RieszWave.Kernel
public import PaperLib.Geometry.FractionalPerimeter.Basic
public import PaperLib.Geometry.SmoothBoundary.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Elliptic Non-Local Kernels, Non-Local Perimeters, and Mean Curvature

This module develops the foundational measure-theoretic definitions and basic integrability
estimates for non-local perimeters and principal-value non-local mean curvature operators associated
with symmetric, uniformly elliptic singular kernels `K : ℝ^d → ℝ` (`d ≥ 1`, `0 < s < 1`):

1. **Signed characteristic and uniformly elliptic kernels**: `MeasureTheory.signedCharacteristic`,
   `MeasureTheory.IsEllipticFractionalKernel`, and specialization to the homogeneous Riesz kernel
   `PaperLib.MeasureTheory.rieszKernel ((d : ℝ) + s)`.
2. **Non-local `K`-perimeter and mixed-order perimeter**: `MeasureTheory.nonlocalPerimeterK`,
   `MeasureTheory.fullNonlocalPerimeterK`, `MeasureTheory.mixedOrderPerimeter`, and
   `MeasureTheory.fullMixedOrderPerimeter` unifying fractional `α`-perimeters (`0 < α < 1`) and
   De Giorgi's classical perimeter (`α = 1`).
3. **Principal-value non-local mean curvature**: `MeasureTheory.truncNonlocalMeanCurvature`,
   `MeasureTheory.HasNonlocalMeanCurvature`, and `MeasureTheory.nonlocalMeanCurvatureK`, together
   with complementation duality and truncated tail integrability.

## Main declarations

* `MeasureTheory.signedCharacteristic`
* `MeasureTheory.IsEllipticFractionalKernel`, `MeasureTheory.isEllipticFractionalKernel_riesz`
* `MeasureTheory.nonlocalCrossSet`, `MeasureTheory.nonlocalPerimeterK`,
  `MeasureTheory.fullNonlocalPerimeterK`, `MeasureTheory.nonlocalPerimeterK_univ_eq`,
  `MeasureTheory.mixedOrderPerimeter`, `MeasureTheory.fullMixedOrderPerimeter`
* `MeasureTheory.truncNonlocalMeanCurvature`, `MeasureTheory.HasNonlocalMeanCurvature`,
  `MeasureTheory.nonlocalMeanCurvatureK`
* `MeasureTheory.integrableOn_norm_sub_rpow_compl_ball`,
  `MeasureTheory.integrableOn_signedCharacteristic_mul_kernel_compl_ball`
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module PaperLib.MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Signed Characteristic and Symmetric Uniformly Elliptic Kernels -/

section SignedCharacteristic

variable {α : Type*}

/-- The signed characteristic `χ_{Eᶜ} - χ_E` of a subset `E`, taking value `-1` on `E` and `1` on
`Eᶜ`. -/
def signedCharacteristic (E : Set α) (y : α) : ℝ :=
  Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) y - Set.indicator E (fun _ ↦ (1 : ℝ)) y

theorem signedCharacteristic_def (E : Set α) (y : α) :
    signedCharacteristic E y =
      Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) y - Set.indicator E (fun _ ↦ (1 : ℝ)) y :=
  rfl

@[simp]
theorem signedCharacteristic_of_mem {E : Set α} {y : α} (hy : y ∈ E) :
    signedCharacteristic E y = -1 := by
  simp [signedCharacteristic, hy]

@[simp]
theorem signedCharacteristic_of_notMem {E : Set α} {y : α} (hy : y ∉ E) :
    signedCharacteristic E y = 1 := by
  simp [signedCharacteristic, hy]

@[simp]
theorem signedCharacteristic_compl (E : Set α) (y : α) :
    signedCharacteristic Eᶜ y = -signedCharacteristic E y := by
  simp [signedCharacteristic]

theorem signedCharacteristic_eq_one_sub_two_indicator (E : Set α) (y : α) :
    signedCharacteristic E y = 1 - 2 * E.indicator (1 : α → ℝ) y := by
  by_cases hy : y ∈ E
  · simp [hy]; ring
  · simp [hy]

@[simp]
theorem abs_signedCharacteristic (E : Set α) (y : α) : |signedCharacteristic E y| = 1 := by
  by_cases hy : y ∈ E <;> simp [hy]

theorem norm_signedCharacteristic (E : Set α) (y : α) : ‖signedCharacteristic E y‖ = 1 := by
  rw [Real.norm_eq_abs, abs_signedCharacteristic]

theorem signedCharacteristic_sdiff_compl_ball {E B : Set α} (hdisj : Disjoint E B) (y : α) :
    signedCharacteristic E y - signedCharacteristic Bᶜ y =
      2 * (E ∪ B)ᶜ.indicator (1 : α → ℝ) y := by
  by_cases hyE : y ∈ E
  · have hyB : y ∉ B := Set.disjoint_left.mp hdisj hyE
    simp [hyE, hyB]
  · by_cases hyB : y ∈ B
    · simp [hyE, hyB]
    · simp [hyE, hyB]; ring

theorem measurable_signedCharacteristic [MeasurableSpace α] {E : Set α} (hE : MeasurableSet E) :
    Measurable (signedCharacteristic E) :=
  (measurable_const.indicator hE.compl).sub (measurable_const.indicator hE)

theorem aestronglyMeasurable_signedCharacteristic [MeasurableSpace α] {μ : Measure α} {E : Set α}
    (hE : NullMeasurableSet E μ) : AEStronglyMeasurable (signedCharacteristic E) μ :=
  ((aestronglyMeasurable_const).indicator₀ hE.compl).sub
    ((aestronglyMeasurable_const).indicator₀ hE)

end SignedCharacteristic

section EllipticKernel

/-- A measurable kernel `K : ℝ^d → ℝ` is symmetric and uniformly elliptic of order `s` with
constants `0 < lam ≤ Lam` if `K (-y) = K y` everywhere and
`lam / ‖y‖ ^ (d + s) ≤ K y ≤ Lam / ‖y‖ ^ (d + s)` for all `y ≠ 0`. -/
def IsEllipticFractionalKernel (d : ℕ) (s lam Lam : ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ Measurable K ∧ (∀ y, K (-y) = K y) ∧
    ∀ y, y ≠ 0 → lam / ‖y‖ ^ ((d : ℝ) + s) ≤ K y ∧ K y ≤ Lam / ‖y‖ ^ ((d : ℝ) + s)

theorem isEllipticFractionalKernel_def (d : ℕ) (s lam Lam : ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEllipticFractionalKernel d s lam Lam K ↔
      0 < lam ∧ lam ≤ Lam ∧ Measurable K ∧ (∀ y, K (-y) = K y) ∧
        ∀ y, y ≠ 0 → lam / ‖y‖ ^ ((d : ℝ) + s) ≤ K y ∧ K y ≤ Lam / ‖y‖ ^ ((d : ℝ) + s) :=
  Iff.rfl

@[grind =]
theorem isEllipticFractionalKernel_iff {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsEllipticFractionalKernel d s lam Lam K ↔
      0 < lam ∧ lam ≤ Lam ∧ Measurable K ∧ (∀ y, K (-y) = K y) ∧
        ∀ y, y ≠ 0 → lam / ‖y‖ ^ ((d : ℝ) + s) ≤ K y ∧ K y ≤ Lam / ‖y‖ ^ ((d : ℝ) + s) :=
  Iff.rfl

theorem IsEllipticFractionalKernel.lam_pos {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K) :
    0 < lam :=
  hK.1

theorem IsEllipticFractionalKernel.lam_le_Lam {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K) :
    lam ≤ Lam :=
  hK.2.1

theorem IsEllipticFractionalKernel.Lam_pos {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K) :
    0 < Lam :=
  lt_of_lt_of_le hK.1 hK.2.1

theorem IsEllipticFractionalKernel.measurable {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K) :
    Measurable K :=
  hK.2.2.1

theorem IsEllipticFractionalKernel.symm {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K)
    (y : EuclideanSpace ℝ (Fin d)) : K (-y) = K y :=
  hK.2.2.2.1 y

theorem IsEllipticFractionalKernel.lower {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    lam / ‖y‖ ^ ((d : ℝ) + s) ≤ K y :=
  (hK.2.2.2.2 y hy).1

theorem IsEllipticFractionalKernel.upper {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    K y ≤ Lam / ‖y‖ ^ ((d : ℝ) + s) :=
  (hK.2.2.2.2 y hy).2

theorem IsEllipticFractionalKernel.pos {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) : 0 < K y := by
  have hnorm : 0 < ‖y‖ ^ ((d : ℝ) + s) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _
  exact lt_of_lt_of_le (div_pos hK.lam_pos hnorm) (hK.lower hy)

theorem IsEllipticFractionalKernel.nonneg_of_ne_zero {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) : 0 ≤ K y :=
  (hK.pos hy).le

/-- Rescaling a symmetric uniformly elliptic kernel `K` by `r > 0` via `z ↦ r^d K (r • z)`
preserves symmetry and uniform ellipticity with constants `lam * r ^ (-s)` and
`Lam * r ^ (-s)`. -/
theorem IsEllipticFractionalKernel.rescale {d : ℕ} {s lam Lam : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K)
    {r : ℝ} (hr : 0 < r) :
    IsEllipticFractionalKernel d s (lam * r ^ (-s)) (Lam * r ^ (-s))
      (fun z ↦ r ^ d * K (r • z)) := by
  refine ⟨mul_pos hK.lam_pos (Real.rpow_pos_of_pos hr _),
    mul_le_mul_of_nonneg_right hK.lam_le_Lam (Real.rpow_nonneg hr.le _), ?_, ?_, ?_⟩
  · exact measurable_const.mul (hK.measurable.comp (measurable_const_smul r))
  · intro z
    dsimp only
    rw [smul_neg, hK.symm]
  · intro z hz
    have hrz : r • z ≠ 0 := smul_ne_zero hr.ne' hz
    have hnorm : ‖r • z‖ = r * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hpow : ‖r • z‖ ^ ((d : ℝ) + s) = r ^ d * r ^ s * ‖z‖ ^ ((d : ℝ) + s) := by
      rw [hnorm, Real.mul_rpow hr.le (norm_nonneg z), Real.rpow_add hr, Real.rpow_natCast]
    have hlo := hK.lower hrz
    have hhi := hK.upper hrz
    rw [hpow] at hlo hhi
    have hr_neg : r ^ (-s) = (r ^ s)⁻¹ := Real.rpow_neg hr.le s
    constructor
    · calc
        lam * r ^ (-s) / ‖z‖ ^ ((d : ℝ) + s)
            = r ^ d * (lam / (r ^ d * r ^ s * ‖z‖ ^ ((d : ℝ) + s))) := by
          rw [hr_neg]
          field_simp [hr.ne']
        _ ≤ r ^ d * K (r • z) := mul_le_mul_of_nonneg_left hlo (pow_nonneg hr.le d)
    · calc
        r ^ d * K (r • z)
            ≤ r ^ d * (Lam / (r ^ d * r ^ s * ‖z‖ ^ ((d : ℝ) + s))) :=
          mul_le_mul_of_nonneg_left hhi (pow_nonneg hr.le d)
        _ = Lam * r ^ (-s) / ‖z‖ ^ ((d : ℝ) + s) := by
          rw [hr_neg]
          field_simp [hr.ne']

/-- The homogeneous Riesz kernel `rieszKernel ((d : ℝ) + s)` satisfies
`IsEllipticFractionalKernel d s 1 1`. -/
theorem isEllipticFractionalKernel_riesz (d : ℕ) (s : ℝ) :
    IsEllipticFractionalKernel d s 1 1
      (rieszKernel (d := d) ((d : ℝ) + s)) := by
  refine ⟨zero_lt_one, le_rfl, ?_, rieszKernel_neg ((d : ℝ) + s), fun y hy ↦ ?_⟩
  · have hfn : (rieszKernel (d := d) ((d : ℝ) + s)) =
        fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-((d : ℝ) + s)) :=
      funext (rieszKernel_apply ((d : ℝ) + s))
    rw [hfn]
    fun_prop
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [rieszKernel_apply, one_div, Real.rpow_neg hpos.le]
    exact ⟨le_rfl, le_rfl⟩

end EllipticKernel

/-! ### Non-Local `K`-Perimeter and Mixed-Order Perimeter -/

section NonlocalPerimeter

variable {d : ℕ}

/-- The cross-interaction domain `Q(Ω) = (Ω × Ω) ∪ (Ωᶜ × Ω) ∪ (Ω × Ωᶜ)` in `α × α`. -/
def nonlocalCrossSet {α : Type*} (Ω : Set α) : Set (α × α) :=
  (Ω ×ˢ Ω) ∪ (Ωᶜ ×ˢ Ω) ∪ (Ω ×ˢ Ωᶜ)

theorem nonlocalCrossSet_eq_compl {α : Type*} (Ω : Set α) :
    nonlocalCrossSet Ω = (Ωᶜ ×ˢ Ωᶜ)ᶜ := by
  ext ⟨x, y⟩
  simp only [nonlocalCrossSet, mem_union, mem_prod, mem_compl_iff]
  tauto

@[simp]
theorem nonlocalCrossSet_univ {α : Type*} :
    nonlocalCrossSet (Set.univ : Set α) = Set.univ := by
  simp [nonlocalCrossSet_eq_compl]

theorem measurableSet_nonlocalCrossSet {α : Type*} [MeasurableSpace α] {Ω : Set α}
    (hΩ : MeasurableSet Ω) : MeasurableSet (nonlocalCrossSet Ω) := by
  rw [nonlocalCrossSet_eq_compl]
  exact (hΩ.compl.prod hΩ.compl).compl

/-- The localized non-local `K`-perimeter of `E` in `Ω`:
`Per_K(E; Ω) = (1 / 4) ∬_{Q(Ω)} |χ̃_E(x) - χ̃_E(y)| K(x - y) dy dx`. -/
def nonlocalPerimeterK (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  (4 : ℝ≥0∞)⁻¹ * ∫⁻ p in nonlocalCrossSet Ω,
    ENNReal.ofReal (|signedCharacteristic E p.1 - signedCharacteristic E p.2| * K (p.1 - p.2))

theorem nonlocalPerimeterK_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E Ω : Set (EuclideanSpace ℝ (Fin d))) :
    nonlocalPerimeterK K E Ω =
      (4 : ℝ≥0∞)⁻¹ * ∫⁻ p in nonlocalCrossSet Ω,
        ENNReal.ofReal
          (|signedCharacteristic E p.1 - signedCharacteristic E p.2| * K (p.1 - p.2)) :=
  rfl

/-- The full-space non-local `K`-perimeter `Per_K(E) = ∫_{ℝ^d \ E} ∫_E K(x - y) dy dx`. -/
def fullNonlocalPerimeterK (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∫⁻ x in Eᶜ, ∫⁻ y in E, ENNReal.ofReal (K (x - y))

theorem fullNonlocalPerimeterK_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    fullNonlocalPerimeterK K E = ∫⁻ x in Eᶜ, ∫⁻ y in E, ENNReal.ofReal (K (x - y)) :=
  rfl

/-- For any measurable symmetric kernel `K` and measurable set `E ⊆ ℝ^d`, the localized
`K`-perimeter on `Set.univ` coincides with `fullNonlocalPerimeterK K E`:
`Per_K(E; ℝ^d) = ∫_{ℝ^d \ E} ∫_E K(x - y) dy dx`. -/
theorem nonlocalPerimeterK_univ_eq {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable K) (hK_symm : ∀ y, K (-y) = K y)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    nonlocalPerimeterK K E Set.univ = fullNonlocalPerimeterK K E := by
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (|signedCharacteristic E p.1 - signedCharacteristic E p.2| * K (p.1 - p.2))
  have hf_meas : Measurable f := by
    refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
    · exact continuous_abs.measurable.comp
        ((measurable_signedCharacteristic hE).comp measurable_fst |>.sub
          ((measurable_signedCharacteristic hE).comp measurable_snd))
    · exact hK_meas.comp (measurable_fst.sub measurable_snd)
  let S₁ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := Eᶜ ×ˢ E
  let S₂ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := E ×ˢ Eᶜ
  have hS₁ : MeasurableSet S₁ := hE.compl.prod hE
  have hS₂ : MeasurableSet S₂ := hE.prod hE.compl
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.2 fun ⟨_, _⟩ h1 h2 ↦ h1.1 h2.1
  have hind : f = (S₁ ∪ S₂).indicator f := by
    ext ⟨x, y⟩
    by_cases hp : (x, y) ∈ S₁ ∪ S₂
    · simp [hp]
    · rw [indicator_of_notMem hp]
      simp only [S₁, S₂, mem_union, mem_prod, mem_compl_iff] at hp
      have hsign : signedCharacteristic E x - signedCharacteristic E y = 0 := by
        by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
        · simp [hx, hy]
        · exact absurd (Or.inr ⟨hx, hy⟩) hp
        · exact absurd (Or.inl ⟨hx, hy⟩) hp
        · simp [hx, hy]
      simp [f, hsign]
  have h1 : (∫⁻ p in S₁, f p) = 2 * fullNonlocalPerimeterK K E := by
    have hprod : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).restrict
        S₁ = (volume.restrict Eᶜ).prod (volume.restrict E) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change (∫⁻ p, f p ∂(volume.restrict S₁)) = 2 * fullNonlocalPerimeterK K E
    rw [hprod, lintegral_prod f hf_meas.aemeasurable, fullNonlocalPerimeterK_def]
    have hcongr : ∫⁻ x in Eᶜ, ∫⁻ y in E, f (x, y) =
        ∫⁻ x in Eᶜ, ∫⁻ y in E, 2 * ENNReal.ofReal (K (x - y)) := by
      refine setLIntegral_congr_fun hE.compl fun x hx ↦ setLIntegral_congr_fun hE fun y hy ↦ ?_
      have hx' : x ∉ E := hx
      have habs : |signedCharacteristic E x - signedCharacteristic E y| = 2 := by
        simp [hx', hy]; norm_num
      have h2 : ENNReal.ofReal 2 = 2 := by norm_num
      dsimp only [f]
      rw [habs, ENNReal.ofReal_mul zero_le_two, h2]
    rw [hcongr]
    have hK_ym : ∀ x, Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (K (x - y)) :=
      fun x ↦ (hK_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
    simp_rw [lintegral_const_mul _ (hK_ym _)]
    rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
  have h2 : (∫⁻ p in S₂, f p) = 2 * fullNonlocalPerimeterK K E := by
    have hprod : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).restrict
        S₂ = (volume.restrict E).prod (volume.restrict Eᶜ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change (∫⁻ p, f p ∂(volume.restrict S₂)) = 2 * fullNonlocalPerimeterK K E
    rw [hprod, lintegral_prod_symm f hf_meas.aemeasurable, fullNonlocalPerimeterK_def]
    have hcongr : ∫⁻ y in Eᶜ, ∫⁻ x in E, f (x, y) =
        ∫⁻ y in Eᶜ, ∫⁻ x in E, 2 * ENNReal.ofReal (K (y - x)) := by
      refine setLIntegral_congr_fun hE.compl fun y hy ↦ setLIntegral_congr_fun hE fun x hx ↦ ?_
      have hy' : y ∉ E := hy
      have habs : |signedCharacteristic E x - signedCharacteristic E y| = 2 := by
        simp [hx, hy']; norm_num
      have hsub : K (x - y) = K (y - x) := by
        have hneg : x - y = -(y - x) := by abel
        rw [hneg, hK_symm]
      have h2' : ENNReal.ofReal 2 = 2 := by norm_num
      dsimp only [f]
      rw [habs, hsub, ENNReal.ofReal_mul zero_le_two, h2']
    rw [hcongr]
    have hK_xm : ∀ y, Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (K (y - x)) :=
      fun y ↦ (hK_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
    simp_rw [lintegral_const_mul _ (hK_xm _)]
    rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
  rw [nonlocalPerimeterK_def, nonlocalCrossSet_univ, Measure.restrict_univ]
  change (4 : ℝ≥0∞)⁻¹ * (∫⁻ p, f p) = fullNonlocalPerimeterK K E
  conv_lhs => rw [hind]
  rw [lintegral_indicator (hS₁.union hS₂),
    Measure.restrict_union₀ hdisj.aedisjoint hS₂.nullMeasurableSet, lintegral_add_measure, h1, h2]
  have hsum : 2 * fullNonlocalPerimeterK K E + 2 * fullNonlocalPerimeterK K E =
      4 * fullNonlocalPerimeterK K E := by ring
  rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private theorem signedCharacteristic_sub_enorm_eq {α : Type*} (E : Set α) (x y : α) :
    ENNReal.ofReal |signedCharacteristic E x - signedCharacteristic E y| =
      ENNReal.ofReal |E.indicator (1 : α → ℝ) x - E.indicator (1 : α → ℝ) y| * 2 := by
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx, hy] <;> norm_num

private theorem setLIntegral_prod_signedCharacteristic_riesz {d : ℕ} (s : ℝ)
    {E A B : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hopp : (A ⊆ E ∧ B ⊆ Eᶜ) ∨ (A ⊆ Eᶜ ∧ B ⊆ E)) :
    (∫⁻ p in A ×ˢ B,
        ENNReal.ofReal (|signedCharacteristic E p.1 - signedCharacteristic E p.2| *
          rieszKernel ((d : ℝ) + s) (p.1 - p.2))) =
      2 * nonlocalInteraction s A B := by
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (|signedCharacteristic E p.1 - signedCharacteristic E p.2| *
      rieszKernel ((d : ℝ) + s) (p.1 - p.2))
  have hf_meas : Measurable f := by
    refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
    · exact continuous_abs.measurable.comp
        ((measurable_signedCharacteristic hE).comp measurable_fst |>.sub
          ((measurable_signedCharacteristic hE).comp measurable_snd))
    · exact (isEllipticFractionalKernel_riesz d s).measurable.comp
        (measurable_fst.sub measurable_snd)
  have hprod : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).restrict
      (A ×ˢ B) = (volume.restrict A).prod (volume.restrict B) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫⁻ p, f p ∂(volume.restrict (A ×ˢ B))) = 2 * nonlocalInteraction s A B
  rw [hprod, lintegral_prod_symm f hf_meas.aemeasurable, nonlocalInteraction_def]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hcongr : ∫⁻ y in B, ∫⁻ x in A, f (x, y) =
      ∫⁻ y in B, ∫⁻ x in A, 2 * ((ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + s)) := by
    refine setLIntegral_congr_fun hB fun y hy ↦ setLIntegral_congr_fun hA fun x hx ↦ ?_
    have habs : |signedCharacteristic E x - signedCharacteristic E y| = 2 := by
      rcases hopp with ⟨hAE, hBE⟩ | ⟨hAE, hBE⟩
      · have hxE : x ∈ E := hAE hx
        have hyE : y ∉ E := hBE hy
        simp [hxE, hyE]
        norm_num
      · have hxE : x ∉ E := hAE hx
        have hyE : y ∈ E := hBE hy
        simp [hxE, hyE]
        norm_num
    have hxy : x ≠ y := by
      rintro rfl
      rcases hopp with ⟨hAE, hBE⟩ | ⟨hAE, hBE⟩
      · exact hBE hy (hAE hx)
      · exact hAE hx (hBE hy)
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    dsimp only [f]
    rw [habs, rieszKernel_apply, ENNReal.ofReal_mul zero_le_two, h2,
      ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos),
      Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]
  rw [hcongr]
  have hker_meas : ∀ y, Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + s) := fun y ↦
    ((continuous_norm.comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal).inv.pow_const _
  simp_rw [lintegral_const_mul _ (hker_meas _)]
  rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
  congr 1
  simp only [hfin]

/-- For the homogeneous Riesz kernel `rieszKernel ((d : ℝ) + s)`,
`nonlocalPerimeterK (rieszKernel ((d : ℝ) + s)) E Ω` agrees with
`MeasureTheory.fractionalPerimeter s E Ω` whenever `E` and `Ω` are measurable. -/
theorem nonlocalPerimeterK_rieszKernel_eq (s : ℝ)
    {E Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (hΩ : MeasurableSet Ω) :
    nonlocalPerimeterK (rieszKernel (d := d) ((d : ℝ) + s)) E Ω =
      fractionalPerimeter s E Ω := by
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (|signedCharacteristic E p.1 - signedCharacteristic E p.2| *
      rieszKernel ((d : ℝ) + s) (p.1 - p.2))
  let S₁ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := (E ∩ Ω) ×ˢ Eᶜ
  let S₂ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := (E \ Ω) ×ˢ (Eᶜ ∩ Ω)
  let S₃ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := Eᶜ ×ˢ (E ∩ Ω)
  let S₄ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := (Eᶜ ∩ Ω) ×ˢ (E \ Ω)
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := S₁ ∪ S₂ ∪ S₃ ∪ S₄
  have hS₁ : MeasurableSet S₁ := (hE.inter hΩ).prod hE.compl
  have hS₂ : MeasurableSet S₂ := (hE.diff hΩ).prod (hE.compl.inter hΩ)
  have hS₃ : MeasurableSet S₃ := hE.compl.prod (hE.inter hΩ)
  have hS₄ : MeasurableSet S₄ := (hE.compl.inter hΩ).prod (hE.diff hΩ)
  have hS : MeasurableSet S := ((hS₁.union hS₂).union hS₃).union hS₄
  have hS_sub : S ⊆ nonlocalCrossSet Ω := by
    rw [nonlocalCrossSet_eq_compl]
    rintro ⟨x, y⟩ hp
    simp only [S, S₁, S₂, S₃, S₄, mem_union, mem_prod, mem_inter_iff, Set.mem_sdiff,
      mem_compl_iff] at hp ⊢
    rcases hp with ((h | h) | h) | h
    · exact fun ⟨hx, _⟩ ↦ hx h.1.2
    · exact fun ⟨_, hy⟩ ↦ hy h.2.2
    · exact fun ⟨_, hy⟩ ↦ hy h.2.2
    · exact fun ⟨hx, _⟩ ↦ hx h.1.2
  have hind_eq : (nonlocalCrossSet Ω).indicator f = S.indicator f := by
    ext ⟨x, y⟩
    by_cases hpS : (x, y) ∈ S
    · simp [hpS, hS_sub hpS]
    · by_cases hpQ : (x, y) ∈ nonlocalCrossSet Ω
      · rw [nonlocalCrossSet_eq_compl] at hpQ
        simp only [S, S₁, S₂, S₃, S₄, mem_union, mem_prod, mem_inter_iff, Set.mem_sdiff,
          mem_compl_iff] at hpS hpQ
        have hsign : signedCharacteristic E x - signedCharacteristic E y = 0 := by
          by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
          · simp [hx, hy]
          · exfalso
            by_cases hxΩ : x ∈ Ω
            · exact hpS (Or.inl (Or.inl (Or.inl ⟨⟨hx, hxΩ⟩, hy⟩)))
            · have hyΩ : y ∈ Ω := by_contra fun hyΩ ↦ hpQ ⟨hxΩ, hyΩ⟩
              exact hpS (Or.inl (Or.inl (Or.inr ⟨⟨hx, hxΩ⟩, ⟨hy, hyΩ⟩⟩)))
          · exfalso
            by_cases hyΩ : y ∈ Ω
            · exact hpS (Or.inl (Or.inr ⟨hx, ⟨hy, hyΩ⟩⟩))
            · have hxΩ : x ∈ Ω := by_contra fun hxΩ ↦ hpQ ⟨hxΩ, hyΩ⟩
              exact hpS (Or.inr ⟨⟨hx, hxΩ⟩, ⟨hy, hyΩ⟩⟩)
          · simp [hx, hy]
        have hf0 : f (x, y) = 0 := by
          dsimp only [f]
          rw [hsign, abs_zero, zero_mul, ENNReal.ofReal_zero]
        rw [indicator_of_mem (by rw [nonlocalCrossSet_eq_compl]; exact hpQ),
          indicator_of_notMem (by
            simp only [S, S₁, S₂, S₃, S₄, mem_union, mem_prod, mem_inter_iff, Set.mem_sdiff,
              mem_compl_iff]
            exact hpS),
          hf0]
      · simp [hpS, hpQ]
  have hd12 : Disjoint S₁ S₂ := Set.disjoint_left.2 fun ⟨_, _⟩ h1 h2 ↦ h2.1.2 h1.1.2
  have hd13 : Disjoint S₁ S₃ := Set.disjoint_left.2 fun ⟨_, _⟩ h1 h2 ↦ h2.1 h1.1.1
  have hd23 : Disjoint S₂ S₃ := Set.disjoint_left.2 fun ⟨_, _⟩ h1 h2 ↦ h2.1 h1.1.1
  have hd12_3 : Disjoint (S₁ ∪ S₂) S₃ := hd13.union_left hd23
  have hd14 : Disjoint S₁ S₄ := Set.disjoint_left.2 fun ⟨_, _⟩ h1 h2 ↦ h2.1.1 h1.1.1
  have hd24 : Disjoint S₂ S₄ := Set.disjoint_left.2 fun ⟨_, _⟩ h1 h2 ↦ h2.1.1 h1.1.1
  have hd34 : Disjoint S₃ S₄ := Set.disjoint_left.2 fun ⟨_, _⟩ h1 h2 ↦ h2.2.2 h1.2.2
  have hd123_4 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := (hd14.union_left hd24).union_left hd34
  have hQ_eq : (∫⁻ p in nonlocalCrossSet Ω, f p) =
      (∫⁻ p in S₁, f p) + (∫⁻ p in S₂, f p) + (∫⁻ p in S₃, f p) + (∫⁻ p in S₄, f p) := by
    rw [← lintegral_indicator (measurableSet_nonlocalCrossSet hΩ), hind_eq,
      lintegral_indicator hS]
    change (∫⁻ p in (S₁ ∪ S₂ ∪ S₃) ∪ S₄, f p) = _
    rw [Measure.restrict_union₀ hd123_4.aedisjoint hS₄.nullMeasurableSet,
      lintegral_add_measure,
      Measure.restrict_union₀ hd12_3.aedisjoint hS₃.nullMeasurableSet,
      lintegral_add_measure,
      Measure.restrict_union₀ hd12.aedisjoint hS₂.nullMeasurableSet,
      lintegral_add_measure]
  have h1 : (∫⁻ p in S₁, f p) = 2 * nonlocalInteraction s (E ∩ Ω) Eᶜ :=
    setLIntegral_prod_signedCharacteristic_riesz s hE (hE.inter hΩ) hE.compl
      (Or.inl ⟨inter_subset_left, Subset.rfl⟩)
  have h2 : (∫⁻ p in S₂, f p) = 2 * nonlocalInteraction s (E \ Ω) (Eᶜ ∩ Ω) :=
    setLIntegral_prod_signedCharacteristic_riesz s hE (hE.diff hΩ) (hE.compl.inter hΩ)
      (Or.inl ⟨Set.sdiff_subset, inter_subset_left⟩)
  have h3 : (∫⁻ p in S₃, f p) = 2 * nonlocalInteraction s (E ∩ Ω) Eᶜ := by
    rw [setLIntegral_prod_signedCharacteristic_riesz s hE hE.compl (hE.inter hΩ)
      (Or.inr ⟨Subset.rfl, inter_subset_left⟩), nonlocalInteraction_comm]
  have h4 : (∫⁻ p in S₄, f p) = 2 * nonlocalInteraction s (E \ Ω) (Eᶜ ∩ Ω) := by
    rw [setLIntegral_prod_signedCharacteristic_riesz s hE (hE.compl.inter hΩ) (hE.diff hΩ)
      (Or.inr ⟨inter_subset_left, Set.sdiff_subset⟩), nonlocalInteraction_comm]
  rw [nonlocalPerimeterK_def]
  change (4 : ℝ≥0∞)⁻¹ * (∫⁻ p in nonlocalCrossSet Ω, f p) = fractionalPerimeter s E Ω
  rw [hQ_eq, h1, h2, h3, h4, fractionalPerimeter_def]
  have hsum : 2 * nonlocalInteraction s (E ∩ Ω) Eᶜ +
      2 * nonlocalInteraction s (E \ Ω) (Eᶜ ∩ Ω) +
      2 * nonlocalInteraction s (E ∩ Ω) Eᶜ +
      2 * nonlocalInteraction s (E \ Ω) (Eᶜ ∩ Ω) =
      4 * (nonlocalInteraction s (E ∩ Ω) Eᶜ + nonlocalInteraction s (E \ Ω) (Eᶜ ∩ Ω)) := by
    ring
  rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The order-`α` perimeter of `E` in an open set `Ω` for `α ∈ (0, 1]`, equal to De Giorgi's
classical perimeter when `α = 1` and `MeasureTheory.fractionalPerimeter α E Ω` when `α < 1`. -/
def mixedOrderPerimeter (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  if α = 1 then TauCeti.perimeter volume Ω E
  else fractionalPerimeter α E (Ω : Set (EuclideanSpace ℝ (Fin d)))

theorem mixedOrderPerimeter_one (E : Set (EuclideanSpace ℝ (Fin d)))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    mixedOrderPerimeter 1 E Ω = TauCeti.perimeter volume Ω E := by
  simp [mixedOrderPerimeter]

theorem mixedOrderPerimeter_of_lt_one {α : ℝ} (hα : α < 1)
    (E : Set (EuclideanSpace ℝ (Fin d)))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    mixedOrderPerimeter α E Ω = fractionalPerimeter α E (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  simp [mixedOrderPerimeter, hα.ne]

/-- The full-space order-`α` perimeter `Per_α(E) = Per_α(E; ℝ^d)` for `α ∈ (0, 1]`. -/
def fullMixedOrderPerimeter (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  mixedOrderPerimeter α E ⊤

theorem fullMixedOrderPerimeter_one (E : Set (EuclideanSpace ℝ (Fin d))) :
    fullMixedOrderPerimeter 1 E = TauCeti.perimeter volume ⊤ E :=
  mixedOrderPerimeter_one E ⊤

theorem fullMixedOrderPerimeter_of_lt_one {α : ℝ} (hα : α < 1)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    fullMixedOrderPerimeter α E = fractionalPerimeter α E Set.univ := by
  simp [fullMixedOrderPerimeter, mixedOrderPerimeter_of_lt_one hα]

/-- Scaling law for `fullMixedOrderPerimeter α (ball 0 r)` (`r > 0`, `α ∈ (0, 1]`, `d ≥ 1`):
`Per_α(B_r) = r ^ (d - α) * Per_α(B_1)`. -/
theorem fullMixedOrderPerimeter_ball_scaling (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {r : ℝ} (hr : 0 < r) :
    fullMixedOrderPerimeter α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      ENNReal.ofReal (r ^ ((d : ℝ) - α)) *
        fullMixedOrderPerimeter α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · rw [fullMixedOrderPerimeter_one, fullMixedOrderPerimeter_one,
      TauCeti.perimeter_ball hr, TauCeti.perimeter_ball zero_lt_one]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [hfin]
    have hpow : (r ^ (d - 1) : ℝ) = r ^ ((d : ℝ) - 1) := by
      rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one]
    rw [hpow, one_pow, ENNReal.ofReal_one, mul_one]
    ring
  · rw [fullMixedOrderPerimeter_of_lt_one hα_lt, fullMixedOrderPerimeter_of_lt_one hα_lt]
    have huniv (ρ : ℝ) :
        fractionalPerimeter α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) Set.univ =
          nonlocalInteraction α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ := by
      simp [fractionalPerimeter_def]
    rw [huniv r, huniv 1]
    have himg : (r • ·) '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      ext x
      simp only [mem_image, mem_ball_zero_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_lt_mul_of_pos_left hy hr).trans_eq (mul_one r)
      · intro hx
        refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact (mul_lt_mul_of_pos_left hx (inv_pos.mpr hr)).trans_eq (inv_mul_cancel₀ hr.ne')
    have himg_compl : (r • ·) '' (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ := by
      ext x
      simp only [mem_image, mem_compl_iff, mem_ball_zero_iff, not_lt]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        calc
          r = r * 1 := (mul_one r).symm
          _ ≤ r * ‖y‖ := mul_le_mul_of_nonneg_left hy hr.le
      · intro hx
        refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        calc
          (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
          _ ≤ r⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)
    have hsmul := nonlocalInteraction_smul (E := EuclideanSpace ℝ (Fin d)) (s := α) hr
      (Metric.ball 0 1) (Metric.ball 0 1)ᶜ
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by
      rw [finrank_euclideanSpace_fin]
    rwa [himg, himg_compl, hfin] at hsmul

/-- Positivity and finiteness of `fullMixedOrderPerimeter α (ball 0 1)` for `α ∈ (0, 1]` and
`d ≥ 1`. -/
theorem fullMixedOrderPerimeter_ball_one_pos_and_lt_top (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 < fullMixedOrderPerimeter α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      fullMixedOrderPerimeter α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ := by
  have : NeZero d := ⟨by omega⟩
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · rw [fullMixedOrderPerimeter_one, TauCeti.perimeter_ball zero_lt_one]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [hfin, one_pow, ENNReal.ofReal_one, mul_one]
    have hd_pos : (0 : ℝ≥0∞) < d := Nat.cast_pos.mpr (by omega)
    have hvol_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
    have hvol_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
      measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)
    exact ⟨ENNReal.mul_pos hd_pos.ne' hvol_pos.ne',
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) hvol_lt⟩
  · rw [fullMixedOrderPerimeter_of_lt_one hα_lt]
    have huniv : fractionalPerimeter α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Set.univ =
        nonlocalInteraction α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
      simp [fractionalPerimeter_def]
    rw [huniv]
    refine ⟨?_, nonlocalInteraction_ball_compl_ball_lt_top hα0 hα_lt zero_le_one⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (1 / 2)
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((2 : ℝ) • e₀) (1 / 2)
    have hA_sub : A ⊆ Metric.ball 0 1 := Metric.ball_subset_ball (by norm_num)
    have hB_sub : B ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
      intro y hy
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      rw [mem_ball, dist_eq_norm] at hy
      have h2e : ‖(2 : ℝ) • e₀‖ = 2 := by
        rw [norm_smul, he₀, Real.norm_of_nonneg (by norm_num)]; norm_num
      have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖(2 : ℝ) • e₀ - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((2 : ℝ) • e₀ - y) y
      rw [norm_sub_rev] at htri
      linarith
    have hle : nonlocalInteraction α A B ≤
        nonlocalInteraction α (Metric.ball 0 1)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ :=
      nonlocalInteraction_mono hA_sub hB_sub
    refine lt_of_lt_of_le ?_ hle
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hker : ∀ y ∈ B, ∀ x ∈ A,
        ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) + α))) ≤
          (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + α) := by
      intro y hy x hx
      have hxA : x ∈ A := hx
      have hyB : y ∈ B := hy
      rw [mem_ball_zero_iff] at hx
      rw [mem_ball, dist_eq_norm] at hy
      have h2e : ‖(2 : ℝ) • e₀‖ = 2 := by
        rw [norm_smul, he₀, Real.norm_of_nonneg (by norm_num)]; norm_num
      have hdist : ‖x - y‖ ≤ 3 := by
        have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y - (2 : ℝ) • e₀‖ + ‖(2 : ℝ) • e₀‖ := by
          calc
            ‖x - y‖ = ‖(x - (y - (2 : ℝ) • e₀)) - (2 : ℝ) • e₀‖ := by abel_nf
            _ ≤ ‖x - (y - (2 : ℝ) • e₀)‖ + ‖(2 : ℝ) • e₀‖ := norm_sub_le _ _
            _ ≤ (‖x‖ + ‖y - (2 : ℝ) • e₀‖) + ‖(2 : ℝ) • e₀‖ := add_le_add (norm_sub_le _ _) le_rfl
        linarith
      have hpos : 0 < ‖x - y‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro hxy
        subst hxy
        exact (hB_sub hyB) (hA_sub hxA)
      rw [← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos),
        Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hpos hdist (by linarith))
    have hA_pos : 0 < volume A := measure_ball_pos volume 0 (by norm_num)
    have hB_pos : 0 < volume B := measure_ball_pos volume ((2 : ℝ) • e₀) (by norm_num)
    have hlow : ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) + α))) * volume A * volume B ≤
        nonlocalInteraction α A B := by
      rw [nonlocalInteraction_def]
      calc
        ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) + α))) * volume A * volume B
            = ∫⁻ _ in B, ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) + α))) * volume A := by
          rw [setLIntegral_const]
        _ = ∫⁻ _ in B, ∫⁻ _ in A, ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) + α))) := by
          simp_rw [setLIntegral_const]
        _ ≤ ∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + α) := by
          refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
          exact setLIntegral_mono' measurableSet_ball fun x hx ↦ hker y hy x hx
        _ = ∫⁻ y in B, ∫⁻ x in A,
              (ENNReal.ofReal ‖x - y‖)⁻¹ ^
                ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + α) := by
          simp only [hfin]
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) + α))) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    exact lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.mul_pos hc_pos.ne' hA_pos.ne').ne' hB_pos.ne') hlow

end NonlocalPerimeter

/-! ### Principal-Value Non-Local Mean Curvature and Geometric Helpers -/

section MeanCurvature

variable {d : ℕ}

/-- The `ε`-truncated non-local mean curvature integral
`H_{K, E}^{(ε)}(x) = ∫_{ℝ^d \ B_ε(x)} χ̃_E(y) K(x - y) dy`. -/
def truncNonlocalMeanCurvature (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  ∫ y in (Metric.ball x ε)ᶜ, signedCharacteristic E y * K (x - y)

theorem truncNonlocalMeanCurvature_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    truncNonlocalMeanCurvature K E x ε =
      ∫ y in (Metric.ball x ε)ᶜ, signedCharacteristic E y * K (x - y) :=
  rfl

/-- Predicate expressing that the principal-value non-local mean curvature `H_{K, E}(x)` converges
in `EReal` to `H` as `ε → 0⁺`. -/
def HasNonlocalMeanCurvature (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (H : EReal) : Prop :=
  Filter.Tendsto (fun ε : ℝ ↦ (truncNonlocalMeanCurvature K E x ε : EReal))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds H)

theorem hasNonlocalMeanCurvature_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (H : EReal) :
    HasNonlocalMeanCurvature K E x H ↔
      Filter.Tendsto (fun ε : ℝ ↦ (truncNonlocalMeanCurvature K E x ε : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H) :=
  Iff.rfl

@[grind =]
theorem hasNonlocalMeanCurvature_iff {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {H : EReal} :
    HasNonlocalMeanCurvature K E x H ↔
      Filter.Tendsto (fun ε : ℝ ↦ (truncNonlocalMeanCurvature K E x ε : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H) :=
  Iff.rfl

/-- Principal-value non-local mean curvature `H_{K, E}(x)` in `EReal`. -/
def nonlocalMeanCurvatureK (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))
    (fun ε : ℝ ↦ (truncNonlocalMeanCurvature K E x ε : EReal))

theorem nonlocalMeanCurvatureK_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalMeanCurvatureK K E x =
      Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))
        (fun ε : ℝ ↦ (truncNonlocalMeanCurvature K E x ε : EReal)) :=
  rfl

theorem HasNonlocalMeanCurvature.unique {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {H₁ H₂ : EReal}
    (h₁ : HasNonlocalMeanCurvature K E x H₁) (h₂ : HasNonlocalMeanCurvature K E x H₂) :
    H₁ = H₂ :=
  tendsto_nhds_unique h₁ h₂

theorem HasNonlocalMeanCurvature.nonlocalMeanCurvatureK_eq {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {H : EReal}
    (h : HasNonlocalMeanCurvature K E x H) :
    nonlocalMeanCurvatureK K E x = H :=
  h.limUnder_eq

@[simp]
theorem truncNonlocalMeanCurvature_compl (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    truncNonlocalMeanCurvature K Eᶜ x ε = -truncNonlocalMeanCurvature K E x ε := by
  simp only [truncNonlocalMeanCurvature_def, signedCharacteristic_compl, neg_mul, integral_neg]

@[simp]
theorem hasNonlocalMeanCurvature_compl_iff {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {H : EReal} :
    HasNonlocalMeanCurvature K Eᶜ x (-H) ↔ HasNonlocalMeanCurvature K E x H := by
  simp only [hasNonlocalMeanCurvature_def, truncNonlocalMeanCurvature_compl, EReal.coe_neg]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

theorem HasNonlocalMeanCurvature.nonlocalMeanCurvatureK_compl {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {H : EReal}
    (h : HasNonlocalMeanCurvature K E x H) :
    nonlocalMeanCurvatureK K Eᶜ x = -H :=
  (hasNonlocalMeanCurvature_compl_iff.mpr h).nonlocalMeanCurvatureK_eq

/-- Integrability of `y ↦ ‖x - y‖ ^ (-((d : ℝ) + s))` outside `Metric.ball x ε` for `ε > 0`
and `s > 0`. -/
theorem integrableOn_norm_sub_rpow_compl_ball {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ (-((d : ℝ) + s)))
      (Metric.ball x ε)ᶜ volume := by
  have hlt : ∫⁻ y in (Metric.ball x ε)ᶜ,
      ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) < ⊤ := by
    have hpres : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) volume volume :=
      measurePreserving_sub_left volume x
    have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
      (Homeomorph.subLeft x).measurableEmbedding
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) ⁻¹' {z : EuclideanSpace ℝ (Fin d) |
        ε / 2 < ‖z‖} = {y : EuclideanSpace ℝ (Fin d) | ε / 2 < ‖x - y‖} := rfl
    have hsub : (Metric.ball x ε)ᶜ ⊆ {y : EuclideanSpace ℝ (Fin d) | ε / 2 < ‖x - y‖} := by
      intro y hy
      rw [mem_compl_iff, mem_ball, dist_comm, dist_eq_norm, not_lt] at hy
      rw [mem_ofPred_eq]
      linarith
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (d : ℝ) + s := by
      simp [hs]
    have htail := Measure.setLIntegral_ofReal_norm_rpow_neg_le (μ := (volume : Measure _))
      (s := (d : ℝ) + s) hfin (half_pos hε)
    have hle : (∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | ε / 2 < ‖x - y‖},
        ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s)))) =
        ∫⁻ z in {z : EuclideanSpace ℝ (Fin d) | ε / 2 < ‖z‖},
          ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) := by
      rw [← hpre]
      exact hpres.setLIntegral_comp_preimage_emb hemb
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))))
        {z | ε / 2 < ‖z‖}
    calc
      ∫⁻ y in (Metric.ball x ε)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s)))
          ≤ ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | ε / 2 < ‖x - y‖},
              ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) := lintegral_mono_set hsub
      _ = ∫⁻ z in {z : EuclideanSpace ℝ (Fin d) | ε / 2 < ‖z‖},
              ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) := hle
      _ < ⊤ := htail.trans_lt (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)
  refine ⟨(by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
    ‖x - y‖ ^ (-((d : ℝ) + s))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (setLIntegral_mono' isOpen_ball.isClosed_compl.measurableSet
    fun y _ ↦ ?_) hlt
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- For a measurable kernel `K` bounded above by `Lam / ‖y‖ ^ (d + s)` (`s > 0`) and any
measurable set `E`, the truncated integrand `y ↦ χ̃_E(y) K(x - y)` is integrable on `(ball x ε)ᶜ`
for every `ε > 0`. -/
theorem integrableOn_signedCharacteristic_mul_kernel_compl_ball {s lam Lam : ℝ}
    (hs : 0 < s) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ signedCharacteristic E y * K (x - y)) (Metric.ball x ε)ᶜ volume := by
  have hint := (integrableOn_norm_sub_rpow_compl_ball hs x hε).const_mul Lam
  refine hint.mono' ?_ ?_
  · exact ((measurable_signedCharacteristic hE).mul
      (hK.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem isOpen_ball.isClosed_compl.measurableSet] with y hy
    rw [mem_compl_iff, mem_ball, dist_comm, dist_eq_norm, not_lt] at hy
    have hxy : x - y ≠ 0 := norm_pos_iff.mp (hε.trans_le hy)
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
    have hK_nonneg : 0 ≤ K (x - y) := hK.nonneg_of_ne_zero hxy
    have hup := hK.upper hxy
    rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le] at hup
    rw [Real.norm_eq_abs, abs_mul, abs_signedCharacteristic, one_mul, abs_of_nonneg hK_nonneg]
    exact hup

end MeanCurvature

end MeasureTheory
