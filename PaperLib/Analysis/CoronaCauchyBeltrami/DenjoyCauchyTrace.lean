module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.Complex.PoissonKernelUHP
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Denjoy Cauchy Transforms, Bounded Jump Representations, and $L^2$ Boundary Traces

This module develops the Cauchy transform and $L^2$ boundary trace core on real Denjoy domains
$\mathbb{C} \setminus E$ for compact $E \subset \mathbb{R}$:

- The Cauchy transform `Complex.Denjoy.cauchyE`, its holomorphicity, $O(1/|z|)$ decay, first-order
  asymptotic at infinity, and upper/lower $L^2(\mathbb{R})$ boundary limits.
- A general rectangle-deformation Cauchy representation theorem from $L^1$ boundary-trace
  convergence (`Complex.Denjoy.eq_cauchyE_of_tendsto_L1_seq`).
- Under standard Lean axioms, bounded Cauchy jump representation
  (`Complex.Denjoy.exists_bounded_cauchy_rep`) via
  weak-$*$ compactness in $L^2([-A, A])$.
- The `Complex.Denjoy.HasL2BoundaryValues` predicate together with sequential a.e. boundary limits
  and upper/lower $L^2$ convergence.

## Main declarations

- `Complex.Denjoy.cauchyE`, `Complex.Denjoy.HasL2BoundaryValues` and their `*_def` lemmas.
- `Complex.Denjoy.differentiableOn_cauchyE`, `Complex.Denjoy.norm_cauchyE_le`,
  `Complex.Denjoy.tendsto_cauchyE_cocompact`, `Complex.Denjoy.tendsto_mul_cauchyE_cocompact`.
- `Complex.Denjoy.tendsto_cauchyE_L2_upper`, `Complex.Denjoy.tendsto_cauchyE_L2_lower`.
- `Complex.Denjoy.eq_cauchyE_of_tendsto_L1_seq`, `Complex.Denjoy.exists_bounded_cauchy_rep`.
- `Complex.Denjoy.exists_seq_ae_tendsto_of_hasL2BoundaryValues`,
  `Complex.Denjoy.tendsto_L2_upper_of_hasL2BoundaryValues`,
  `Complex.Denjoy.tendsto_L2_lower_of_hasL2BoundaryValues`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open PaperLib.Analysis.Complex
open scoped ENNReal NNReal

namespace Complex.Denjoy

public section

noncomputable section

/-- Cauchy transform $\mathcal{C}_E \varphi(z) = \frac{1}{2\pi i} \int_E \frac{\varphi(t)}{t - z}
\,dt$ on a subset $E \subseteq \mathbb{R}$. -/
def cauchyE (E : Set ℝ) (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ∫ t in E, φ t / ((t : ℂ) - z)

/-- Equational lemma for `cauchyE`. -/
lemma cauchyE_def (E : Set ℝ) (φ : ℝ → ℂ) (z : ℂ) :
    cauchyE E φ z = (1 / (2 * Real.pi * Complex.I)) * ∫ t in E, φ t / ((t : ℂ) - z) := by rfl

/-- The Cauchy transform over the empty set vanishes identically. -/
@[simp]
theorem cauchyE_empty (φ : ℝ → ℂ) (z : ℂ) : cauchyE ∅ φ z = 0 := by
  simp [cauchyE]

/-- The Cauchy transform of the zero density vanishes identically. -/
@[simp]
theorem cauchyE_zero (E : Set ℝ) (z : ℂ) : cauchyE E 0 z = 0 := by
  simp [cauchyE]

/-- A holomorphic function $H$ on $\mathbb{C} \setminus E$ has $L^2$ upper and lower boundary
values $H_+, H_-$ if it admits a Cauchy representation $H = c + \mathcal{C}_E \varphi$ with
$\varphi \mathbf{1}_E \in L^2(\mathbb{R})$ and $H_\pm = c \pm \tfrac{1}{2} \varphi \mathbf{1}_E
+ \tfrac{i}{2} R_1(\varphi \mathbf{1}_E)$ almost everywhere. -/
def HasL2BoundaryValues (E : Set ℝ) (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ) : Prop :=
  ∃ (c : ℂ) (φ : ℝ → ℂ) (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)),
    (∀ z ∈ (Complex.ofReal '' E)ᶜ, H z = c + cauchyE E φ z) ∧
    (∀ᵐ x ∂(volume : Measure ℝ),
      H_plus x = c + (1 / 2 : ℂ) * E.indicator φ x +
        (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x) ∧
    (∀ᵐ x ∂(volume : Measure ℝ),
      H_minus x = c - (1 / 2 : ℂ) * E.indicator φ x +
        (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x)

/-- Equational lemma for `HasL2BoundaryValues`. -/
lemma hasL2BoundaryValues_def (E : Set ℝ) (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ) :
    HasL2BoundaryValues E H H_plus H_minus ↔
      ∃ (c : ℂ) (φ : ℝ → ℂ) (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)),
        (∀ z ∈ (Complex.ofReal '' E)ᶜ, H z = c + cauchyE E φ z) ∧
        (∀ᵐ x ∂(volume : Measure ℝ),
          H_plus x = c + (1 / 2 : ℂ) * E.indicator φ x +
            (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x) ∧
        (∀ᵐ x ∂(volume : Measure ℝ),
          H_minus x = c - (1 / 2 : ℂ) * E.indicator φ x +
            (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x) := Iff.rfl

end

end

/-! ### Section 1: Cauchy transform analyticity, decay, and $L^2$ boundary limits -/

private lemma isOpen_compl_ofReal_image {E : Set ℝ} (hE : IsCompact E) :
    IsOpen (Complex.ofReal '' E)ᶜ :=
  (hE.image Complex.continuous_ofReal).isClosed.isOpen_compl

private lemma mem_compl_ofReal_of_im_ne {E : Set ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ (Complex.ofReal '' E)ᶜ := by
  rintro ⟨t, _, rfl⟩; exact hz (by simp)

private lemma exists_radius_of_mem_compl {E : Set ℝ} (hE : IsCompact E) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (Complex.ofReal '' E)ᶜ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ E, r ≤ ‖(t : ℂ) - z‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_compl_ofReal_image hE) z₀ hz₀
  refine ⟨δ / 2, half_pos hδ, fun z hz t ht ↦ ?_⟩
  have h1 : ‖z - z₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h2 : δ ≤ ‖(t : ℂ) - z₀‖ := by
    by_contra hlt; push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) ⟨t, ht, rfl⟩
  have htri : ‖(t : ℂ) - z₀‖ ≤ ‖(t : ℂ) - z‖ + ‖z - z₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le ((t : ℂ) - z) (z - z₀)
  linarith

private lemma integrableOn_div_sub_of_bound {E : Set ℝ} (hE : MeasurableSet E) {φ : ℝ → ℂ}
    (hφ : IntegrableOn φ E (volume : Measure ℝ)) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hdist : ∀ t ∈ E, r ≤ ‖(t : ℂ) - z‖) :
    IntegrableOn (fun t : ℝ ↦ φ t / ((t : ℂ) - z)) E (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ φ t / ((t : ℂ) - z)) (volume.restrict E) :=
    (hφ.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.measurable.sub measurable_const).inv.aestronglyMeasurable)).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine (hφ.norm.const_mul r⁻¹).mono' hm ((ae_restrict_iff' hE).2 (.of_forall fun t ht ↦ ?_))
  rw [norm_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (hdist t ht)) (norm_nonneg _)

private lemma norm_inv_two_pi_I : ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
  rw [one_div, norm_inv, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private lemma integrableOn_of_memLp_indicator {E : Set ℝ} (hE : IsCompact E) {φ : ℝ → ℂ}
    (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)) :
    IntegrableOn φ E (volume : Measure ℝ) := by
  have hfin : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  exact ((memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).1 hmem).integrable
    one_le_two

public section

/-- The Cauchy transform `cauchyE E φ` is holomorphic on $\mathbb{C} \setminus E$ for compact
$E \subset \mathbb{R}$ and $\varphi \in L^1(E)$. -/
theorem differentiableOn_cauchyE {E : Set ℝ} (hE : IsCompact E) {φ : ℝ → ℂ}
    (hφ : IntegrableOn φ E (volume : Measure ℝ)) :
    DifferentiableOn ℂ (cauchyE E φ) (Complex.ofReal '' E)ᶜ := by
  intro z₀ hz₀
  obtain ⟨r, hr, hdist⟩ := exists_radius_of_mem_compl hE hz₀
  have hne : ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ E, (t : ℂ) - z ≠ 0 := fun z hz t ht h0 ↦ by
    have hge := hdist z hz t ht; rw [h0, norm_zero] at hge; linarith
  have hderiv : HasDerivAt (fun z : ℂ ↦ ∫ t in E, φ t / ((t : ℂ) - z))
      (∫ t in E, φ t / ((t : ℂ) - z₀) ^ 2) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t ↦ φ t / ((t : ℂ) - z))
      (F' := fun z t ↦ φ t / ((t : ℂ) - z) ^ 2)
      (μ := volume.restrict E) (Metric.ball_mem_nhds z₀ hr) ?_
      (integrableOn_div_sub_of_bound hE.measurableSet hφ hr (hdist z₀ (Metric.mem_ball_self hr)))
      ?_ ?_ (hφ.norm.const_mul (r ^ 2)⁻¹) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      exact (integrableOn_div_sub_of_bound hE.measurableSet hφ hr (hdist z hz)).aestronglyMeasurable
    · exact (hφ.aestronglyMeasurable.mul
        ((((Complex.continuous_ofReal.measurable.sub measurable_const).pow_const 2).inv
          ).aestronglyMeasurable)).congr (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    · refine (ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t ht z hz ↦ ?_)
      rw [norm_div, norm_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hr) (by nlinarith [hdist z hz t ht])) (norm_nonneg _)
    · refine (ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t ht z hz ↦ ?_)
      have h1 : HasDerivAt (fun u : ℂ ↦ (t : ℂ) - u) (-1) z := (hasDerivAt_id z).const_sub (t : ℂ)
      simpa [div_eq_mul_inv] using (h1.inv (hne z hz t ht)).const_mul (φ t)
  exact (hderiv.const_mul (1 / (2 * Real.pi * Complex.I))).differentiableAt.differentiableWithinAt
    |>.congr (fun _ _ ↦ (cauchyE_def ..).symm) (cauchyE_def ..).symm

/-- Quantitative $O(1/|z|)$ decay bound for `cauchyE E φ` outside twice the radius of $E$. -/
theorem norm_cauchyE_le {E : Set ℝ} (hE : MeasurableSet E) {φ : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hER : ∀ t ∈ E, |t| ≤ R) (hφ : IntegrableOn φ E (volume : Measure ℝ))
    {z : ℂ} (hz : 2 * R < ‖z‖) :
    ‖cauchyE E φ z‖ ≤ (∫ t in E, ‖φ t‖) / (Real.pi * ‖z‖) := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hdist : ∀ t ∈ E, ‖z‖ / 2 ≤ ‖(t : ℂ) - z‖ := fun t ht ↦ by
    have h1 := norm_sub_norm_le z (t : ℂ)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hER t ht]
  have hint := integrableOn_div_sub_of_bound hE hφ (half_pos hzpos) hdist
  rw [cauchyE_def, norm_mul, norm_inv_two_pi_I]
  calc (2 * Real.pi)⁻¹ * ‖∫ t in E, φ t / ((t : ℂ) - z)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ t in E, ‖φ t / ((t : ℂ) - z)‖ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t in E, (‖z‖ / 2)⁻¹ * ‖φ t‖ := by
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint.norm (hφ.norm.const_mul _) hE fun t ht ↦ ?_) (by positivity)
        rw [norm_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hzpos) (hdist t ht)) (norm_nonneg _)
    _ = (∫ t in E, ‖φ t‖) / (Real.pi * ‖z‖) := by
        rw [integral_const_mul]; field_simp

/-- The Cauchy transform `cauchyE E φ` vanishes at infinity for compact $E$ and $\varphi \in
L^1(E)$. -/
theorem tendsto_cauchyE_cocompact {E : Set ℝ} (hE : IsCompact E) {φ : ℝ → ℂ}
    (hφ : IntegrableOn φ E (volume : Measure ℝ)) :
    Tendsto (cauchyE E φ) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hER : ∀ t ∈ E, |t| ≤ R := fun t ht ↦
    le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ ht) (le_max_left _ _)
  rw [Metric.tendsto_nhds]; intro ε hε
  set B : ℝ := max (2 * R + 1) ((∫ t in E, ‖φ t‖) / (Real.pi * ε) + 1)
  refine mem_cocompact.2 ⟨Metric.closedBall (0 : ℂ) B, isCompact_closedBall 0 B, fun z hz ↦ ?_⟩
  have hzB : B < ‖z‖ := by
    have h := Metric.mem_closedBall.not.1 hz; rw [dist_zero_right] at h; exact not_le.1 h
  have hB1 : 2 * R < ‖z‖ :=
    lt_of_le_of_lt (by linarith [le_max_left (2 * R + 1) ((∫ t in E, ‖φ t‖) / (Real.pi * ε) + 1)])
      hzB
  have hle := norm_cauchyE_le hE.measurableSet hR hER hφ hB1
  change dist (cauchyE E φ z) 0 < ε
  rw [dist_zero_right]
  have hlt : (∫ t in E, ‖φ t‖) / (Real.pi * ‖z‖) < ε := by
    have hzpos : 0 < ‖z‖ := by linarith
    have hB2 : (∫ t in E, ‖φ t‖) / (Real.pi * ε) < ‖z‖ :=
      lt_of_le_of_lt
        (by linarith [le_max_right (2 * R + 1) ((∫ t in E, ‖φ t‖) / (Real.pi * ε) + 1)]) hzB
    rw [div_lt_iff₀ (by positivity)] at hB2 ⊢; linarith
  exact lt_of_le_of_lt hle hlt

/-- First-order asymptotic at infinity: $z \cdot \mathcal{C}_E \varphi(z) \to
-\frac{1}{2\pi i} \int_E \varphi(t)\,dt$ as $z \to \infty$. -/
theorem tendsto_mul_cauchyE_cocompact {E : Set ℝ} (hE : IsCompact E) {φ : ℝ → ℂ}
    (hφ : IntegrableOn φ E (volume : Measure ℝ)) :
    Tendsto (fun z : ℂ ↦ z * cauchyE E φ z) (cocompact ℂ)
      (𝓝 (-(1 / (2 * Real.pi * Complex.I)) * ∫ t in E, φ t)) := by
  have htφ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * φ t) E (volume : Measure ℝ) := by
    obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
    refine (hφ.norm.const_mul (max R 0)).mono'
      (Complex.continuous_ofReal.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      ((ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t ht ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle : |t| ≤ max R 0 :=
      le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR ht) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hlim := (tendsto_cauchyE_cocompact hE htφ).const_add
    (-(1 / (2 * Real.pi * Complex.I)) * ∫ t in E, φ t)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [(hE.image Complex.continuous_ofReal).compl_mem_cocompact] with z hz
  obtain ⟨r, hr, hdist⟩ := exists_radius_of_mem_compl hE hz
  have h1 := integrableOn_div_sub_of_bound hE.measurableSet htφ hr
    (hdist z (Metric.mem_ball_self hr))
  simp only [cauchyE_def]
  have hsub_eq : (∫ t in E, (t : ℂ) * φ t / ((t : ℂ) - z)) - ∫ t in E, φ t =
      z * ∫ t in E, φ t / ((t : ℂ) - z) := by
    rw [← integral_sub h1 hφ, ← integral_const_mul]
    refine setIntegral_congr_fun hE.measurableSet fun t ht ↦ ?_
    have hne : (t : ℂ) - z ≠ 0 := fun h0 ↦ by
      have hge := hdist z (Metric.mem_ball_self hr) t ht
      rw [h0, norm_zero] at hge; linarith
    field_simp [hne]; ring
  calc -(1 / (2 * Real.pi * Complex.I)) * (∫ t in E, φ t) +
        (1 / (2 * Real.pi * Complex.I)) * (∫ t in E, (t : ℂ) * φ t / ((t : ℂ) - z))
      = (1 / (2 * Real.pi * Complex.I)) *
          ((∫ t in E, (t : ℂ) * φ t / ((t : ℂ) - z)) - ∫ t in E, φ t) := by ring
    _ = (1 / (2 * Real.pi * Complex.I)) * (z * ∫ t in E, φ t / ((t : ℂ) - z)) := by rw [hsub_eq]
    _ = z * ((1 / (2 * Real.pi * Complex.I)) * ∫ t in E, φ t / ((t : ℂ) - z)) := by ring

end

private lemma cauchyE_eq_neg_I_div_two_mul {E : Set ℝ} (hE : MeasurableSet E) {φ : ℝ → ℂ}
    (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)) (z : ℂ) :
    cauchyE E φ z = (-Complex.I / 2 : ℂ) *
      ((1 / Real.pi : ℂ) * ∫ t : ℝ, (hmem.toLp _ : ℝ → ℂ) t / ((t : ℂ) - z)) := by
  rw [cauchyE_def, ← integral_indicator hE]
  have hint : ∫ t : ℝ, E.indicator (fun t ↦ φ t / ((t : ℂ) - z)) t =
      ∫ t : ℝ, (hmem.toLp _ : ℝ → ℂ) t / ((t : ℂ) - z) := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with t ht
    rw [ht]; by_cases hte : t ∈ E <;> simp [hte]
  rw [hint, ← mul_assoc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

public section

/-- Upper half-plane horizontal slice of `cauchyE E φ` belongs to $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem cauchyE_upper_memLp {E : Set ℝ} (hE : MeasurableSet E) {φ : ℝ → ℂ}
    (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ ↦ cauchyE E φ ((x : ℂ) + (y : ℂ) * Complex.I)) 2 (volume : Measure ℝ) :=
  ((cauchyReal_upper_memLp (hmem.toLp _) hy).const_mul (-Complex.I / 2)).ae_eq
    (.of_forall fun _ ↦ (cauchyE_eq_neg_I_div_two_mul hE hmem _).symm)

/-- Lower half-plane horizontal slice of `cauchyE E φ` belongs to $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem cauchyE_lower_memLp {E : Set ℝ} (hE : MeasurableSet E) {φ : ℝ → ℂ}
    (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ ↦ cauchyE E φ ((x : ℂ) - (y : ℂ) * Complex.I)) 2 (volume : Measure ℝ) :=
  ((cauchyReal_lower_memLp (hmem.toLp _) hy).const_mul (-Complex.I / 2)).ae_eq
    (.of_forall fun _ ↦ (cauchyE_eq_neg_I_div_two_mul hE hmem _).symm)

/-- Upper half-plane $L^2$ boundary limit of `cauchyE E φ`. -/
theorem tendsto_cauchyE_L2_upper {E : Set ℝ} (hE : MeasurableSet E) {φ : ℝ → ℂ}
    (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then (cauchyE_upper_memLp hE hmem hy).toLp _ else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _))) := by
  have hlim := (tendsto_cauchyReal_L2_upper (hmem.toLp _)).const_smul (-Complex.I / 2 : ℂ)
  have htarget :
      (-Complex.I / 2 : ℂ) • (-hilbertTransform1D (hmem.toLp _) + Complex.I • hmem.toLp _) =
      (1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) := by
    rw [smul_add, smul_neg, smul_smul, add_comm]
    have h1 : (-Complex.I / 2 : ℂ) * Complex.I = 1 / 2 := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    have h2 : -((-Complex.I / 2 : ℂ) • hilbertTransform1D (hmem.toLp _)) =
        (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) := by
      rw [← neg_smul]; congr 1; ring
    rw [h1, h2]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [dite_eq_left hy]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (-Complex.I / 2 : ℂ) ((cauchyReal_upper_memLp _ hy).toLp _),
    (cauchyReal_upper_memLp _ hy).coeFn_toLp, (cauchyE_upper_memLp hE hmem hy).coeFn_toLp]
    with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, cauchyE_eq_neg_I_div_two_mul hE hmem]

/-- Lower half-plane $L^2$ boundary limit of `cauchyE E φ`. -/
theorem tendsto_cauchyE_L2_lower {E : Set ℝ} (hE : MeasurableSet E) {φ : ℝ → ℂ}
    (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then (cauchyE_lower_memLp hE hmem hy).toLp _ else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _))) := by
  have hlim := (tendsto_cauchyReal_L2_lower (hmem.toLp _)).const_smul (-Complex.I / 2 : ℂ)
  have htarget :
      (-Complex.I / 2 : ℂ) • (-hilbertTransform1D (hmem.toLp _) - Complex.I • hmem.toLp _) =
      -(1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) := by
    rw [smul_sub, smul_neg, smul_smul, sub_eq_add_neg, add_comm]
    have h1 : (-Complex.I / 2 : ℂ) * Complex.I = 1 / 2 := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    have h2 : -((-Complex.I / 2 : ℂ) • hilbertTransform1D (hmem.toLp _)) =
        (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) := by
      rw [← neg_smul]; congr 1; ring
    rw [h1, h2, ← neg_smul]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [dite_eq_left hy]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (-Complex.I / 2 : ℂ) ((cauchyReal_lower_memLp _ hy).toLp _),
    (cauchyReal_lower_memLp _ hy).coeFn_toLp, (cauchyE_lower_memLp hE hmem hy).coeFn_toLp]
    with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, cauchyE_eq_neg_I_div_two_mul hE hmem]

end

/-! ### Section 2: Rectangle Cauchy integrals and boundary jump representation -/

private noncomputable def rectIntegral (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) : ℂ :=
  (∫ x : ℝ in a₁..a₂, f (x + b₁ * I)) - (∫ x : ℝ in a₁..a₂, f (x + b₂ * I)) +
    I * (∫ y : ℝ in b₁..b₂, f (a₂ + y * I)) - I * (∫ y : ℝ in b₁..b₂, f (a₁ + y * I))

private lemma norm_rect_comb_le (x y z w : ℂ) :
    ‖x - y + I * z - I * w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  calc ‖x - y + I * z - I * w‖ ≤ ‖x - y + I * z‖ + ‖I * w‖ := norm_sub_le _ _
    _ ≤ (‖x - y‖ + ‖I * z‖) + ‖I * w‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
        simp only [norm_mul, Complex.norm_I, one_mul]; linarith [norm_sub_le x y]

private lemma rectIntegral_eq_zero_of_diff {f : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂)
    (hb : b₁ ≤ b₂) (hf : DifferentiableOn ℂ f (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂)) :
    rectIntegral f a₁ a₂ b₁ b₂ = 0 := by
  simpa only [rectIntegral, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((a₁ : ℂ) + (b₁ : ℂ) * I)
      ((a₂ : ℂ) + (b₂ : ℂ) * I) (by simpa [Set.uIcc_of_le ha, Set.uIcc_of_le hb] using hf)

private lemma rectIntegral_norm_le {f : ℂ → ℂ} {a₁ a₂ b₁ b₂ Ch Cv : ℝ} (ha : a₁ ≤ a₂)
    (hb : b₁ ≤ b₂)
    (h1 : ∀ x ∈ Set.uIoc a₁ a₂, ‖f (x + b₁ * I)‖ ≤ Ch)
    (h2 : ∀ x ∈ Set.uIoc a₁ a₂, ‖f (x + b₂ * I)‖ ≤ Ch)
    (h3 : ∀ y ∈ Set.uIoc b₁ b₂, ‖f (a₂ + y * I)‖ ≤ Cv)
    (h4 : ∀ y ∈ Set.uIoc b₁ b₂, ‖f (a₁ + y * I)‖ ≤ Cv) :
    ‖rectIntegral f a₁ a₂ b₁ b₂‖ ≤ 2 * (a₂ - a₁) * Ch + 2 * (b₂ - b₁) * Cv := by
  unfold rectIntegral
  have hab := abs_of_nonneg (sub_nonneg.mpr ha)
  have hcd := abs_of_nonneg (sub_nonneg.mpr hb)
  linarith [norm_rect_comb_le (∫ x in a₁..a₂, f (x + b₁ * I)) (∫ x in a₁..a₂, f (x + b₂ * I))
    (∫ y in b₁..b₂, f (a₂ + y * I)) (∫ y in b₁..b₂, f (a₁ + y * I)),
    hab ▸ intervalIntegral.norm_integral_le_of_norm_le_const h1,
    hab ▸ intervalIntegral.norm_integral_le_of_norm_le_const h2,
    hcd ▸ intervalIntegral.norm_integral_le_of_norm_le_const h3,
    hcd ▸ intervalIntegral.norm_integral_le_of_norm_le_const h4]

private lemma rectIntegral_congr_add {f g h : ℂ → ℂ} {S : Set ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hbh : ∀ s ∈ ({b₁, b₂} : Set ℝ), ∀ x ∈ Set.Icc a₁ a₂, (x : ℂ) + (s : ℂ) * I ∈ S)
    (hbv : ∀ s ∈ ({a₁, a₂} : Set ℝ), ∀ y ∈ Set.Icc b₁ b₂, (s : ℂ) + (y : ℂ) * I ∈ S)
    (heq : ∀ w ∈ S, h w = f w + g w) :
    rectIntegral h a₁ a₂ b₁ b₂ = rectIntegral f a₁ a₂ b₁ b₂ + rectIntegral g a₁ a₂ b₁ b₂ := by
  have hch : ∀ s ∈ ({b₁, b₂} : Set ℝ), (∫ x in a₁..a₂, h (x + s * I)) =
      (∫ x in a₁..a₂, f (x + s * I)) + ∫ x in a₁..a₂, g (x + s * I) := fun s hs ↦ by
    have hi : ∀ {F : ℂ → ℂ}, ContinuousOn F S →
        IntervalIntegrable (fun x : ℝ ↦ F (x + s * I)) volume a₁ a₂ := fun hF ↦
      (hF.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (hbh s hs)).intervalIntegrable_of_Icc ha
    rw [← intervalIntegral.integral_add (hi hf) (hi hg)]
    exact intervalIntegral.integral_congr fun x hx ↦ heq _ (hbh s hs x (Set.uIcc_of_le ha ▸ hx))
  have hcv : ∀ s ∈ ({a₁, a₂} : Set ℝ), (∫ y in b₁..b₂, h (s + y * I)) =
      (∫ y in b₁..b₂, f (s + y * I)) + ∫ y in b₁..b₂, g (s + y * I) := fun s hs ↦ by
    have hi : ∀ {F : ℂ → ℂ}, ContinuousOn F S →
        IntervalIntegrable (fun y : ℝ ↦ F (s + y * I)) volume b₁ b₂ := fun hF ↦
      (hF.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (hbv s hs)).intervalIntegrable_of_Icc hb
    rw [← intervalIntegral.integral_add (hi hf) (hi hg)]
    exact intervalIntegral.integral_congr fun y hy ↦ heq _ (hbv s hs y (Set.uIcc_of_le hb ▸ hy))
  unfold rectIntegral
  rw [hch b₁ (Or.inl rfl), hch b₂ (Or.inr rfl), hcv a₂ (Or.inr rfl), hcv a₁ (Or.inl rfl)]; ring

private lemma rectIntegral_eq_annulus {f : ℂ → ℂ} {A ε B : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hAB : A < B) (hεB : ε < B)
    (hbot : DifferentiableOn ℂ f (Set.Icc (-B) B ×ℂ Set.Icc (-B) (-ε)))
    (htop : DifferentiableOn ℂ f (Set.Icc (-B) B ×ℂ Set.Icc ε B))
    (hleft : DifferentiableOn ℂ f (Set.Icc (-B) (-A) ×ℂ Set.Icc (-ε) ε))
    (hright : DifferentiableOn ℂ f (Set.Icc A B ×ℂ Set.Icc (-ε) ε)) :
    rectIntegral f (-B) B (-B) B = rectIntegral f (-A) A (-ε) ε := by
  have hsplit3 : ∀ {φ : ℝ → ℂ} {a b c d : ℝ}, IntervalIntegrable φ volume a b →
      IntervalIntegrable φ volume b c → IntervalIntegrable φ volume c d →
      (∫ t in a..d, φ t) = (∫ t in a..b, φ t) + (∫ t in b..c, φ t) + ∫ t in c..d, φ t :=
    fun h1 h2 h3 ↦ by
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hsh : ∀ {c₁ c₂ s : ℝ}, s ∈ Set.Icc c₁ c₂ →
      ContinuousOn f (Set.Icc (-B) B ×ℂ Set.Icc c₁ c₂) →
      (∫ x in -B..B, f (x + s * I)) = (∫ x in -B..-A, f (x + s * I)) +
        (∫ x in -A..A, f (x + s * I)) + ∫ x in A..B, f (x + s * I) := fun {_ _ s} hs hc ↦ by
    have hcx : ContinuousOn (fun x : ℝ ↦ f (x + s * I)) (Set.Icc (-B) B) :=
      hc.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ hx ↦ ⟨by simpa using hx, by simpa using hs⟩
    exact hsplit3 ((hcx.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
      (by linarith)) ((hcx.mono (Set.Icc_subset_Icc (by linarith)
        (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hcx.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))
  have hv : ∀ {a₁ a₂ b₁ b₂ x : ℝ}, b₁ ≤ b₂ → x ∈ Set.Icc a₁ a₂ →
      ContinuousOn f (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂) →
      IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) volume b₁ b₂ := fun hb hx hc ↦
    (hc.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun _ hy ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable_of_Icc hb
  have hs1 := hsh ⟨by linarith, le_rfl⟩ hbot.continuousOn
  have hs2 := hsh ⟨le_rfl, by linarith⟩ htop.continuousOn
  have hs3 := hsplit3 (hv (by linarith) ⟨by linarith, le_rfl⟩ hbot.continuousOn)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ hright.continuousOn)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ htop.continuousOn)
  have hs4 := hsplit3 (hv (by linarith) ⟨le_rfl, by linarith⟩ hbot.continuousOn)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ hleft.continuousOn)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ htop.continuousOn)
  refine sub_eq_zero.mp (Eq.trans
    (by simp only [rectIntegral]; rw [hs1, hs2, hs3, hs4]; ring)
    (show rectIntegral f (-B) B (-B) (-ε) + rectIntegral f (-B) B ε B +
        rectIntegral f (-B) (-A) (-ε) ε + rectIntegral f A B (-ε) ε = 0 by
      rw [rectIntegral_eq_zero_of_diff (by linarith) (by linarith) hbot,
        rectIntegral_eq_zero_of_diff (by linarith) (by linarith) htop,
        rectIntegral_eq_zero_of_diff (by linarith) (by linarith) hleft,
        rectIntegral_eq_zero_of_diff (by linarith) (by linarith) hright]; ring))

private lemma rectIntegral_inv {B : ℝ} (hB : 1 < B) :
    rectIntegral (fun w : ℂ ↦ w⁻¹) (-B) B (-B) B = 2 * Real.pi * I := by
  have hinv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) {0}ᶜ :=
    fun _ hw ↦ (differentiableAt_inv hw).differentiableWithinAt
  rw [rectIntegral_eq_annulus zero_lt_one zero_lt_one hB hB
    (hinv.mono fun w hw h0 ↦ by have h := hw.2.2; rw [h0] at h; norm_num at h)
    (hinv.mono fun w hw h0 ↦ by have h := hw.2.1; rw [h0] at h; norm_num at h)
    (hinv.mono fun w hw h0 ↦ by have h := hw.1.2; rw [h0] at h; norm_num at h)
    (hinv.mono fun w hw h0 ↦ by have h := hw.1.1; rw [h0] at h; norm_num at h)]
  have hne : ∀ (s x : ℝ), s ≠ 0 → (x : ℂ) + (s : ℂ) * I ≠ 0 := fun s x hs h0 ↦
    hs (by simpa using congrArg Complex.im h0)
  have hint : ∀ s : ℝ, s ≠ 0 →
      IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (s : ℂ) * I)⁻¹) volume (-1) 1 := fun s hs ↦
    ((Complex.continuous_ofReal.add continuous_const).inv₀ (hne s · hs)).intervalIntegrable _ _
  have hhoriz : (∫ x in (-1 : ℝ)..1, ((x : ℂ) + ((-1 : ℝ) : ℂ) * I)⁻¹) -
      (∫ x in (-1 : ℝ)..1, ((x : ℂ) + ((1 : ℝ) : ℂ) * I)⁻¹) = Real.pi * I := by
    rw [← intervalIntegral.integral_sub (hint (-1) (by norm_num)) (hint 1 one_ne_zero),
      show (∫ x in (-1 : ℝ)..1,
          (((x : ℂ) + ((-1 : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + ((1 : ℝ) : ℂ) * I)⁻¹)) =
          (2 * I) * ∫ x in (-1 : ℝ)..1, (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have h3 : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
        rw [inv_sub_inv (hne (-1) x (by norm_num)) (hne 1 x one_ne_zero),
          show ((x : ℂ) + ((-1 : ℝ) : ℂ) * I) * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) = 1 + (x : ℂ) ^ 2 by
            push_cast; linear_combination -Complex.I_sq]
        push_cast; field_simp [h3]; ring,
      intervalIntegral.integral_ofReal,
      show (∫ x : ℝ in (-1 : ℝ)..1, (1 + x ^ 2)⁻¹) = Real.pi / 2 by
        have h := integral_inv_one_add_sq (a := (-1 : ℝ)) (b := 1)
        rw [Real.arctan_one, Real.arctan_neg, Real.arctan_one] at h; linarith]
    push_cast; ring
  have hrot : ∀ (s : ℝ), I * (∫ y in (-1 : ℝ)..1, ((s : ℂ) + (y : ℂ) * I)⁻¹) =
      ∫ y in (-1 : ℝ)..1, ((y : ℂ) + ((-s : ℝ) : ℂ) * I)⁻¹ := fun s ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show (s : ℂ) + (y : ℂ) * I = ((y : ℂ) + ((-s : ℝ) : ℂ) * I) * I by
        rw [Complex.ofReal_neg]; linear_combination (s : ℂ) * Complex.I_sq,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  unfold rectIntegral; rw [hrot 1, hrot (-1), neg_neg]; linear_combination 2 * hhoriz

private lemma mem_compl_of_Ioo {E : Set ℝ} {A : ℝ} (hEA : E ⊆ Set.Ioo (-A) A)
    {w : ℂ} (hw : w.im ≠ 0 ∨ A ≤ |w.re|) : w ∈ (Complex.ofReal '' E)ᶜ := by
  rintro ⟨t, ht, rfl⟩
  exact hw.elim (fun h ↦ h (by simp)) fun h ↦ by
    simp only [Complex.ofReal_re] at h; linarith [abs_lt.mpr (hEA ht)]

private lemma rectIntegral_annulus_compl {E : Set ℝ} {A ε B : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hAB : A < B) (hεB : ε < B) (hEA : E ⊆ Set.Ioo (-A) A) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.ofReal '' E)ᶜ) :
    rectIntegral f (-B) B (-B) B = rectIntegral f (-A) A (-ε) ε :=
  rectIntegral_eq_annulus hA hε hAB hεB
    (hf.mono fun w hw ↦ mem_compl_of_Ioo hEA (Or.inl (by linarith [hw.2.2])))
    (hf.mono fun w hw ↦ mem_compl_of_Ioo hEA (Or.inl (by linarith [hw.2.1])))
    (hf.mono fun w hw ↦ mem_compl_of_Ioo hEA (Or.inr (by linarith [hw.1.2, neg_le_abs w.re])))
    (hf.mono fun w hw ↦ mem_compl_of_Ioo hEA (Or.inr (by linarith [hw.1.1, le_abs_self w.re])))

private lemma rectIntegral_small_eq_of_tendsto_zero {E : Set ℝ} (hE : IsCompact E)
    {A : ℝ} (hA : 0 < A) (hEA : E ⊆ Set.Ioo (-A) A) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Complex.ofReal '' E)ᶜ) (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) (hεz : ε < |z.im|) :
    rectIntegral (fun w ↦ G w / (w - z)) (-A) A (-ε) ε = -(G z * (2 * Real.pi * I)) := by
  have hH_diff : DifferentiableOn ℂ (dslope G z) (Complex.ofReal '' E)ᶜ :=
    (Complex.differentiableOn_dslope
      ((isOpen_compl_ofReal_image hE).mem_nhds (mem_compl_ofReal_of_im_ne hz))).2 hG
  have hlim_B : Tendsto (fun B : ℝ ↦ rectIntegral (dslope G z) (-B) B (-B) B)
      atTop (𝓝 (-(G z * (2 * Real.pi * I)))) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    rcases mem_cocompact.1 (Metric.tendsto_nhds.1 hG0 (δ / 32) (by positivity)) with ⟨K, hKc, hKsub⟩
    rcases hKc.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    let B₀ : ℝ := max (max A (max ε 1) + 1)
      (max (max R 0 + 1) (max (2 * ‖z‖ + 2) (32 * ‖G z * z‖ / δ + 1)))
    filter_upwards [Filter.Ioi_mem_atTop B₀] with B hB
    have ⟨hB1, hB2, hB3, hB4⟩ : max A (max ε 1) + 1 < B ∧ max R 0 + 1 < B ∧
        2 * ‖z‖ + 2 < B ∧ 32 * ‖G z * z‖ / δ + 1 < B := by simpa [B₀, max_lt_iff] using hB
    have hB_gt1 : 1 < B := by linarith [le_max_right A (max ε 1), le_max_right ε 1]
    have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
    have hS_sub : ∀ w : ℂ, B ≤ ‖w‖ → w ∈ (Complex.ofReal '' E)ᶜ ∧ w ≠ 0 := fun w hw ↦
      ⟨if him : w.im = 0 then mem_compl_of_Ioo hEA (Or.inr <| by
          have hnorm : ‖w‖ = |w.re| := by rw [← Complex.re_add_im w, him]; simp
          linarith [le_max_left A (max ε 1)])
        else mem_compl_ofReal_of_im_ne him,
        fun h0 ↦ by rw [h0, norm_zero] at hw; linarith⟩
    have hnorm_side : ∀ w : ℂ, B ≤ ‖w‖ →
        ‖dslope G z w + G z * w⁻¹‖ ≤ δ / (16 * B) + 2 * ‖G z * z‖ / B ^ 2 := fun w hw ↦ by
      have hwz_norm : B / 2 ≤ ‖w - z‖ := by linarith [norm_le_norm_sub_add w z]
      have hwz : w - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwz_norm; linarith
      have hGw : ‖G w‖ < δ / 32 := by
        simpa [dist_zero_right] using hKsub fun hm ↦ by
          have hle := Metric.mem_closedBall.1 (hR hm)
          rw [dist_zero_right] at hle; linarith [le_max_left R 0]
      rw [show dslope G z w + G z * w⁻¹ = G w / (w - z) - G z * z / (w * (w - z)) by
        rw [dslope_of_ne _ (sub_ne_zero.1 hwz), slope_def_field]
        field_simp [(hS_sub w hw).2, hwz]; ring]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div]; exact (div_le_div₀ (by positivity) hGw.le (by positivity) hwz_norm).trans_eq
          (by field_simp [hB_pos.ne']; ring)
      · rw [norm_div, norm_mul w (w - z)]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul hw hwz_norm (by positivity) (by positivity))).trans_eq
          (by field_simp [hB_pos.ne'])
    have habs_B : ∀ s ∈ ({-B, B} : Set ℝ), |s| = B := fun s hs ↦
      hs.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos hB_pos]) (fun h ↦ by rw [h, abs_of_pos hB_pos])
    have hbh_B : ∀ s ∈ ({-B, B} : Set ℝ), ∀ x : ℝ, B ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := fun s hs x ↦ by
      simpa [habs_B s hs] using Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I)
    have hbv_B : ∀ s ∈ ({-B, B} : Set ℝ), ∀ y : ℝ, B ≤ ‖(s : ℂ) + (y : ℂ) * I‖ := fun s hs y ↦ by
      simpa [habs_B s hs] using Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I)
    rw [dist_eq_norm, sub_neg_eq_add, show rectIntegral (dslope G z) (-B) B (-B) B +
        G z * (2 * Real.pi * I) =
        rectIntegral (fun w ↦ dslope G z w + G z * w⁻¹) (-B) B (-B) B by
      rw [← rectIntegral_inv hB_gt1, show G z * rectIntegral (fun w : ℂ ↦ w⁻¹)
        (-B) B (-B) B = rectIntegral (fun w : ℂ ↦ G z * w⁻¹) (-B) B (-B) B by
          unfold rectIntegral; simp only [intervalIntegral.integral_const_mul]; ring]
      exact (rectIntegral_congr_add (S := {w : ℂ | B ≤ ‖w‖}) (by linarith) (by linarith)
        (hH_diff.continuousOn.mono fun w hw ↦ (hS_sub w hw).1)
        (continuousOn_const.mul (continuousOn_inv₀.mono fun w hw ↦ (hS_sub w hw).2))
        (fun s hs x _ ↦ hbh_B s hs x) (fun s hs y _ ↦ hbv_B s hs y) fun _ _ ↦ rfl).symm]
    have hbd := rectIntegral_norm_le (f := fun w ↦ dslope G z w + G z * w⁻¹)
      (by linarith : -B ≤ B) (by linarith : -B ≤ B)
      (fun x _ ↦ hnorm_side _ (hbh_B (-B) (Or.inl rfl) x))
      (fun x _ ↦ hnorm_side _ (hbh_B B (Or.inr rfl) x))
      (fun y _ ↦ hnorm_side _ (hbv_B B (Or.inr rfl) y))
      (fun y _ ↦ hnorm_side _ (hbv_B (-B) (Or.inl rfl) y))
    rw [show 2 * (B - -B) * (δ / (16 * B) + 2 * ‖G z * z‖ / B ^ 2) +
      2 * (B - -B) * (δ / (16 * B) + 2 * ‖G z * z‖ / B ^ 2) =
      δ / 2 + 16 * ‖G z * z‖ / B by field_simp [hB_pos.ne']; ring] at hbd
    have hrem : 16 * ‖G z * z‖ / B < δ / 2 := by
      rw [div_lt_iff₀ hB_pos]; linarith [(div_lt_iff₀ hδ).1 (by linarith : 32 * ‖G z * z‖ / δ < B)]
    linarith
  have hsmall_dslope : rectIntegral (dslope G z) (-A) A (-ε) ε = -(G z * (2 * Real.pi * I)) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Filter.Ioi_mem_atTop (max A ε)] with B hB
      exact (rectIntegral_annulus_compl hA hε ((le_max_left A ε).trans_lt hB)
        ((le_max_right A ε).trans_lt hB) hEA hH_diff).symm)) hlim_B
  let Sb : Set ℂ := {w : ℂ | (|w.im| = ε ∨ |w.re| = A) ∧ |w.im| ≤ ε}
  have hSb_ne : ∀ w ∈ Sb, w - z ≠ 0 := fun w hw h0 ↦ by
    have hEq : w = z := sub_eq_zero.1 h0; subst hEq; linarith [hw.2]
  have hSb_E : Sb ⊆ (Complex.ofReal '' E)ᶜ := fun w hw ↦ mem_compl_of_Ioo hEA <| hw.1.elim
    (fun him ↦ Or.inl fun h0 ↦ by rw [h0, abs_zero] at him; linarith) fun hre ↦ Or.inr hre.ge
  have hsplit := rectIntegral_congr_add (S := Sb) (f := fun w ↦ G w / (w - z))
    (g := fun w ↦ -(G z / (w - z))) (h := dslope G z) (a₁ := -A) (a₂ := A) (b₁ := -ε) (b₂ := ε)
    (by linarith) (by linarith)
    ((hG.continuousOn.mono hSb_E).div (continuousOn_id.sub continuousOn_const) hSb_ne)
    ((continuousOn_const.div (continuousOn_id.sub continuousOn_const) hSb_ne).neg)
    (fun s hs _ _ ↦ by
      rcases hs with rfl | rfl <;>
        exact ⟨Or.inl (by simp [abs_of_pos hε]), by simp [abs_of_pos hε]⟩)
    (fun s hs _ hy ↦ by
      rcases hs with rfl | rfl <;>
        exact ⟨Or.inr (by simp [abs_of_pos hA]), by simpa using abs_le.2 hy⟩)
    fun w hw ↦ by
      rw [dslope_of_ne _ (sub_ne_zero.1 (hSb_ne w hw)), slope_def_field, sub_div, sub_eq_add_neg]
  rwa [hsplit, rectIntegral_eq_zero_of_diff (f := fun w ↦ -(G z / (w - z)))
    (by linarith) (by linarith)
    (((differentiableOn_const (G z)).div (differentiableOn_id.sub (differentiableOn_const z))
      fun w hw h0 ↦ by
        have hEq : w = z := sub_eq_zero.1 h0; subst hEq; linarith [abs_le.2 hw.2]).neg),
    add_zero] at hsmall_dslope

private lemma exists_limitAtInfty {E : Set ℝ} (hE : IsCompact E) {H : ℂ → ℂ}
    (hH : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H) :
    ∃ c : ℂ, Tendsto H (cocompact ℂ) (𝓝 c) := by
  have hEc : IsCompact (Complex.ofReal '' E) := hE.image Complex.continuous_ofReal
  rcases hEc.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  rcases hH.exists_norm_le with ⟨M, _, hMb⟩
  let r : ℝ := (max R 1 + 1)⁻¹
  have hr : 0 < r := by positivity
  have hmem_compl : ∀ w ∈ Metric.ball (0 : ℂ) r \ {0}, w⁻¹ ∈ (Complex.ofReal '' E)ᶜ := by
    rintro w ⟨hw, hw0⟩ hwE
    rw [mem_ball_zero_iff] at hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h1 : max R 1 + 1 < ‖w‖⁻¹ := by simpa [r] using inv_strictAnti₀ hw_pos hw
    have hle := Metric.mem_closedBall.1 (hR hwE)
    have h2 : ‖w⁻¹‖ ≤ R := by simpa [dist_zero_right] using hle
    rw [norm_inv] at h2; linarith [le_max_left R 1]
  have hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun w : ℂ ↦ H w⁻¹) w := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) {0}] with w hw
    exact (hH.differentiableOn.differentiableAt
      ((isOpen_compl_ofReal_image hE).mem_nhds (hmem_compl w hw))).comp w
        (differentiableAt_inv hw.2)
  have hb : Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun w ↦ ‖H w⁻¹ - H 0⁻¹‖) := by
    refine ⟨M + ‖H 0‖, Filter.eventually_map.2 ?_⟩
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) {0}] with w hw
    simpa using (norm_sub_le (H w⁻¹) (H 0)).trans (add_le_add (hMb w⁻¹ (hmem_compl w hw)) le_rfl)
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝[≠] (0 : ℂ)) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded'
  refine ⟨limUnder (𝓝[≠] (0 : ℂ)) (fun w ↦ H w⁻¹), (hlim.comp hinv).congr' ?_⟩
  filter_upwards [(isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact]
    with z _; simp

private lemma mapClusterPt_eq_of_tendsto {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f : α → β} {a b : β} (hc : MapClusterPt a l f) (ht : Tendsto f l (𝓝 b)) :
    a = b := by
  by_contra hab; obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation hab
  rcases (((mapClusterPt_iff_frequently.1 hc) u (hu.mem_nhds hau)).and_eventually
    (ht.eventually (hv.mem_nhds hbv))).exists with ⟨_, hxu, hxv⟩
  exact Set.disjoint_left.1 huv hxu hxv

private lemma mapClusterPt_norm_le {α : Type*} {l : Filter α} {f : α → ℂ} {a : ℂ} {B : ℝ}
    (hc : MapClusterPt a l f) (hB : ∀ x, ‖f x‖ ≤ B) : ‖a‖ ≤ B := by
  by_contra hlt; push Not at hlt
  rcases ((mapClusterPt_iff_frequently.1 hc) _
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt)).exists with ⟨x, hx⟩
  exact not_lt_of_ge (hB x) hx

private lemma eq_cauchyE_on_compl_of_off_real {E : Set ℝ} (hE : IsCompact E) {G : ℂ → ℂ}
    {φ : ℝ → ℂ} (hG : DifferentiableOn ℂ G (Complex.ofReal '' E)ᶜ)
    (hφ : IntegrableOn φ E (volume : Measure ℝ))
    (hoff : ∀ z : ℂ, z.im ≠ 0 → G z = cauchyE E φ z) :
    ∀ z ∈ (Complex.ofReal '' E)ᶜ, G z = cauchyE E φ z := fun z hz ↦ by
  have hnhds := (isOpen_compl_ofReal_image hE).mem_nhds hz
  have hinv_I : Tendsto (fun k : ℕ ↦ Complex.ofReal ((k : ℝ) + 1)⁻¹ * I) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const I
  let seq : ℕ → ℂ := fun k ↦ z + Complex.ofReal ((k : ℝ) + 1)⁻¹ * I
  have hseq : Tendsto seq atTop (𝓝 z) := by simpa [seq] using tendsto_const_nhds.add hinv_I
  have hev_im : ∀ᶠ k : ℕ in atTop, (seq k).im ≠ 0 := by
    by_cases hzim : z.im = 0
    · exact .of_forall fun k ↦ by
        rw [show (seq k).im = ((k : ℝ) + 1)⁻¹ by
          simp only [seq, Complex.add_im, hzim, zero_add, Complex.mul_I_im, Complex.ofReal_re]]
        positivity
    · exact (Complex.continuous_im.continuousAt.tendsto.comp hseq).eventually_ne hzim
  exact tendsto_nhds_unique ((hG.differentiableAt hnhds).continuousAt.tendsto.comp hseq)
    ((((differentiableOn_cauchyE hE hφ).differentiableAt hnhds).continuousAt.tendsto.comp
      hseq).congr' (by filter_upwards [hev_im] with k hk; exact (hoff (seq k) hk).symm))

public section

/-- General Cauchy representation from sequential $L^1$ boundary-trace convergence on $[-A, A]$:
if $G$ is holomorphic on $\mathbb{C} \setminus E$, vanishes at infinity, and converges in
$L^1([-A, A])$ from above and below along a sequence $\varepsilon_n \to 0^+$ to $G_+, G_-$ which
agree a.e. outside $E$, then $G = \mathcal{C}_E(G_+ - G_-)$ on $\mathbb{C} \setminus E$. -/
theorem eq_cauchyE_of_tendsto_L1_seq {E : Set ℝ} (hE : IsCompact E) {A : ℝ} (hA : 0 < A)
    (hEA : E ⊆ Set.Ioo (-A) A) {G : ℂ → ℂ} {Gp Gm : ℝ → ℂ}
    (hG : DifferentiableOn ℂ G (Complex.ofReal '' E)ᶜ) (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    (hGp_int : IntegrableOn Gp (Set.Icc (-A) A) volume)
    (hGm_int : IntegrableOn Gm (Set.Icc (-A) A) volume)
    (hcompl : ∀ᵐ x ∂(volume.restrict (Set.Icc (-A) A \ E)), Gp x = Gm x)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hL1_p : Tendsto (fun n ↦ ∫ x in Set.Icc (-A) A,
      ‖G ((x : ℂ) + (ε n : ℂ) * I) - Gp x‖) atTop (𝓝 0))
    (hL1_m : Tendsto (fun n ↦ ∫ x in Set.Icc (-A) A,
      ‖G ((x : ℂ) - (ε n : ℂ) * I) - Gm x‖) atTop (𝓝 0)) :
    ∀ z ∈ (Complex.ofReal '' E)ᶜ, G z = cauchyE E (fun x ↦ Gp x - Gm x) z := by
  have hE_sub : E ⊆ Set.Icc (-A) A := hEA.trans Set.Ioo_subset_Icc_self
  have hdiff_intE : IntegrableOn (fun x ↦ Gp x - Gm x) E volume :=
    (hGp_int.sub hGm_int).mono_set hE_sub
  refine eq_cauchyE_on_compl_of_off_real hE hG hdiff_intE fun z hz ↦ ?_
  have hzim_pos : 0 < |z.im| := abs_pos.2 hz
  set ε₀ : ℝ := |z.im| / 2
  have hε₀ : 0 < ε₀ := half_pos hzim_pos
  have hvert_bdd : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ s ∈ ({-A, A} : Set ℝ), ∀ y ∈ Set.Icc (-ε₀) ε₀,
      ‖G ((s : ℂ) + (y : ℂ) * I)‖ ≤ Mv := by
    have hcomp : ∀ s ∈ ({-A, A} : Set ℝ), ∃ Ms : ℝ, ∀ y ∈ Set.Icc (-ε₀) ε₀,
        ‖G ((s : ℂ) + (y : ℂ) * I)‖ ≤ Ms := fun s hs ↦ by
      have hc : ContinuousOn (fun y : ℝ ↦ G ((s : ℂ) + (y : ℂ) * I)) (Set.Icc (-ε₀) ε₀) :=
        hG.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y _ ↦ mem_compl_of_Ioo hEA (Or.inr (by
            rcases hs with rfl | rfl <;> simp [abs_of_pos hA]))
      exact isCompact_Icc.exists_bound_of_continuousOn hc
    obtain ⟨M₁, hM₁⟩ := hcomp (-A) (Or.inl rfl)
    obtain ⟨M₂, hM₂⟩ := hcomp A (Or.inr rfl)
    refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun s hs y hy ↦ ?_⟩
    rcases hs with rfl | rfl
    · exact (hM₁ y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hM₂ y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Mv, hMv0, hMv⟩ := hvert_bdd
  have h2pi_eq : ∫ x in Set.Icc (-A) A, (Gp x - Gm x) / ((x : ℂ) - z) =
      2 * Real.pi * I * G z := by
    refine tendsto_nhds_unique (l := atTop) (f := fun _ : ℕ ↦
      ∫ x in Set.Icc (-A) A, (Gp x - Gm x) / ((x : ℂ) - z)) tendsto_const_nhds ?_
    rw [Metric.tendsto_nhds]; intro δ hδ
    set L1_bd : ℝ := (∫ x in Set.Icc (-A) A, ‖Gp x‖) + (∫ x in Set.Icc (-A) A, ‖Gm x‖) + 2
    have hL1_pos : 0 < L1_bd := by
      dsimp [L1_bd]
      linarith [integral_nonneg (μ := volume.restrict (Set.Icc (-A) A))
        (f := fun x ↦ ‖Gp x‖) (fun _ ↦ norm_nonneg _),
        integral_nonneg (μ := volume.restrict (Set.Icc (-A) A))
        (f := fun x ↦ ‖Gm x‖) (fun _ ↦ norm_nonneg _)]
    have hterm_lim : Tendsto (fun n ↦
        |z.im|⁻¹ * (∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) + (ε n : ℂ) * I) - Gp x‖) +
        |z.im|⁻¹ * (∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) - (ε n : ℂ) * I) - Gm x‖) +
        (2 * L1_bd / z.im ^ 2 + 8 * Mv / |z.im|) * ε n) atTop (𝓝 0) := by
      simpa using ((hL1_p.const_mul |z.im|⁻¹).add (hL1_m.const_mul |z.im|⁻¹)).add
        (hε_lim.const_mul (2 * L1_bd / z.im ^ 2 + 8 * Mv / |z.im|))
    filter_upwards [hε_lim.eventually (gt_mem_nhds hε₀),
      hL1_p.eventually (gt_mem_nhds zero_lt_one),
      hL1_m.eventually (gt_mem_nhds zero_lt_one),
      hterm_lim.eventually (gt_mem_nhds hδ)] with n hεn_lt h1p h1m htot
    set e := ε n; have he_pos : 0 < e := hε_pos n
    have he_half : e < |z.im| / 2 := hεn_lt
    have hrect := rectIntegral_small_eq_of_tendsto_zero hE hA hEA hG hG0 hz he_pos
      (by linarith : e < |z.im|)
    have hxez_ge : ∀ (s x : ℝ), |s| ≤ e → |z.im| / 2 ≤ ‖(x : ℂ) + (s : ℂ) * I - z‖ := fun s x hs ↦
      by
      have h := Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I - z)
      rw [show ((x : ℂ) + (s : ℂ) * I - z).im = s - z.im by simp] at h
      have htri := abs_sub_abs_le_abs_sub z.im s; rw [abs_sub_comm] at htri; linarith
    have hcont_h : ∀ (s t : ℝ), s ≠ 0 → |t| ≤ e →
        ContinuousOn (fun x : ℝ ↦ G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (t : ℂ) * I - z))
          (Set.Icc (-A) A) := fun s t hs ht ↦
      (hG.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ _ ↦ mem_compl_ofReal_of_im_ne (by simpa using hs)).div
        ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
        fun x _ h0 ↦ by
          have hge := hxez_ge t x ht
          rw [show (x : ℂ) + (t : ℂ) * I - z = 0 from h0, norm_zero] at hge; linarith
    have hint_Gpz := integrableOn_div_sub_of_bound measurableSet_Icc hGp_int hzim_pos
      fun x _ ↦ by simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
    have hint_Gmz := integrableOn_div_sub_of_bound measurableSet_Icc hGm_int hzim_pos
      fun x _ ↦ by simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
    have hIp_int : IntegrableOn (fun x : ℝ ↦ G ((x : ℂ) + (e : ℂ) * I)) (Set.Icc (-A) A) volume :=
      (hG.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ _ ↦ mem_compl_ofReal_of_im_ne (by simp [he_pos.ne'])).integrableOn_Icc
    have hIm_int : IntegrableOn (fun x : ℝ ↦ G ((x : ℂ) - (e : ℂ) * I)) (Set.Icc (-A) A) volume :=
      (hG.continuousOn.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn
        fun _ _ ↦ mem_compl_ofReal_of_im_ne (by simp [he_pos.ne'])).integrableOn_Icc
    have hnorm_p : ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) + (e : ℂ) * I)‖ ≤
        (∫ x in Set.Icc (-A) A, ‖Gp x‖) + 1 := by
      have hsub_int : IntegrableOn (fun x : ℝ ↦ ‖G ((x : ℂ) + (e : ℂ) * I) - Gp x‖)
          (Set.Icc (-A) A) volume := (hIp_int.sub hGp_int).norm
      have hle : ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) + (e : ℂ) * I)‖ ≤
          ∫ x in Set.Icc (-A) A, (‖G ((x : ℂ) + (e : ℂ) * I) - Gp x‖ + ‖Gp x‖) :=
        integral_mono_ae hIp_int.norm (hsub_int.add hGp_int.norm)
          (.of_forall fun x ↦ norm_le_norm_sub_add _ _)
      rw [integral_add hsub_int hGp_int.norm] at hle; linarith
    have hnorm_m : ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) - (e : ℂ) * I)‖ ≤
        (∫ x in Set.Icc (-A) A, ‖Gm x‖) + 1 := by
      have hsub_int : IntegrableOn (fun x : ℝ ↦ ‖G ((x : ℂ) - (e : ℂ) * I) - Gm x‖)
          (Set.Icc (-A) A) volume := (hIm_int.sub hGm_int).norm
      have hle : ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) - (e : ℂ) * I)‖ ≤
          ∫ x in Set.Icc (-A) A, (‖G ((x : ℂ) - (e : ℂ) * I) - Gm x‖ + ‖Gm x‖) :=
        integral_mono_ae hIm_int.norm (hsub_int.add hGm_int.norm)
          (.of_forall fun x ↦ norm_le_norm_sub_add _ _)
      rw [integral_add hsub_int hGm_int.norm] at hle; linarith
    have hshift_side : ∀ (s : ℝ), s ≠ 0 → |s| = e →
        ‖(∫ x in Set.Icc (-A) A, G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) - z)) -
          ∫ x in -A..A, G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I - z)‖ ≤
          (2 / z.im ^ 2 * e) * ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) + (s : ℂ) * I)‖ :=
      fun s hs hse ↦ by
      have hi1 : IntegrableOn (fun x : ℝ ↦ G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) - z))
          (Set.Icc (-A) A) volume := by
        simpa using (hcont_h s 0 hs (by simp [he_pos.le])).integrableOn_Icc
      have hi2 : IntegrableOn (fun x : ℝ ↦ G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I - z))
          (Set.Icc (-A) A) volume := (hcont_h s s hs hse.le).integrableOn_Icc
      have hiG : IntegrableOn (fun x : ℝ ↦ G ((x : ℂ) + (s : ℂ) * I)) (Set.Icc (-A) A) volume :=
        (hG.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun _ _ ↦ mem_compl_ofReal_of_im_ne (by simpa using hs)).integrableOn_Icc
      rw [intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_ae (hi1.sub hi2).norm (hiG.norm.const_mul _) (.of_forall fun x ↦ ?_)
      dsimp only
      have hxz : |z.im| ≤ ‖(x : ℂ) - z‖ := by simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
      have h1 : (x : ℂ) - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxz; linarith
      have h2 : (x : ℂ) + (s : ℂ) * I - z ≠ 0 := fun h0 ↦ by
        have hge := hxez_ge s x hse.le; rw [h0, norm_zero] at hge; linarith
      rw [show G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) - z) -
          G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I - z) =
          G ((x : ℂ) + (s : ℂ) * I) * ((s : ℂ) * I) /
            (((x : ℂ) - z) * ((x : ℂ) + (s : ℂ) * I - z)) by field_simp [h1, h2]; ring,
        norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, hse]
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hxz (hxez_ge s x hse.le) (by positivity) (by positivity))).trans_eq ?_
      rw [← sq_abs z.im]; field_simp [hzim_pos.ne']
    have htr_p : ‖(∫ x in Set.Icc (-A) A, Gp x / ((x : ℂ) - z)) -
        ∫ x in Set.Icc (-A) A, G ((x : ℂ) + (e : ℂ) * I) / ((x : ℂ) - z)‖ ≤
        |z.im|⁻¹ * ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) + (e : ℂ) * I) - Gp x‖ := by
      have hi1 : IntegrableOn (fun x : ℝ ↦ G ((x : ℂ) + (e : ℂ) * I) / ((x : ℂ) - z))
          (Set.Icc (-A) A) volume := by
        simpa using (hcont_h e 0 he_pos.ne' (by simp [he_pos.le])).integrableOn_Icc
      rw [← integral_sub hint_Gpz hi1, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hint_Gpz.sub hi1).norm
        ((hIp_int.sub hGp_int).norm.const_mul _) (.of_forall fun x ↦ ?_))
      dsimp only
      rw [← sub_div, norm_div, norm_sub_rev, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hzim_pos (by simpa using Complex.abs_im_le_norm ((x : ℂ) - z))) (norm_nonneg _)
    have htr_m : ‖(∫ x in Set.Icc (-A) A, Gm x / ((x : ℂ) - z)) -
        ∫ x in Set.Icc (-A) A, G ((x : ℂ) - (e : ℂ) * I) / ((x : ℂ) - z)‖ ≤
        |z.im|⁻¹ * ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) - (e : ℂ) * I) - Gm x‖ := by
      have hi1 : IntegrableOn (fun x : ℝ ↦ G ((x : ℂ) - (e : ℂ) * I) / ((x : ℂ) - z))
          (Set.Icc (-A) A) volume := by
        have h : IntegrableOn (fun x : ℝ ↦ G ((x : ℂ) + ((-e : ℝ) : ℂ) * I) /
            ((x : ℂ) + ((0 : ℝ) : ℂ) * I - z)) (Set.Icc (-A) A) volume :=
          (hcont_h (-e) 0 (neg_ne_zero.2 he_pos.ne') (by simp [he_pos.le])).integrableOn_Icc
        exact h.congr_fun (fun x _ ↦ by simp [sub_eq_add_neg]) measurableSet_Icc
      rw [← integral_sub hint_Gmz hi1, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hint_Gmz.sub hi1).norm
        ((hIm_int.sub hGm_int).norm.const_mul _) (.of_forall fun x ↦ ?_))
      dsimp only
      rw [← sub_div, norm_div, norm_sub_rev, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hzim_pos (by simpa using Complex.abs_im_le_norm ((x : ℂ) - z))) (norm_nonneg _)
    have hvert_bd : ∀ s ∈ ({-A, A} : Set ℝ),
        ‖∫ y in -e..e, G ((s : ℂ) + (y : ℂ) * I) / ((s : ℂ) + (y : ℂ) * I - z)‖ ≤
          4 * Mv / |z.im| * e := fun s hs ↦ by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Mv / |z.im|)
        fun y hy ↦ ?_).trans_eq (by
          rw [show e - -e = 2 * e by ring, abs_of_pos (mul_pos two_pos he_pos)]; ring)
      rw [Set.uIoc_of_le (by linarith)] at hy; rw [norm_div]
      exact (div_le_div₀ hMv0 (hMv s hs y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (by positivity) (hxez_ge y s (abs_le.2 ⟨hy.1.le, hy.2⟩))).trans_eq
        (by field_simp [hzim_pos.ne'])
    have hsh_p := hshift_side e he_pos.ne' (abs_of_pos he_pos)
    have hsh_m := hshift_side (-e) (neg_ne_zero.2 he_pos.ne') (by rw [abs_neg, abs_of_pos he_pos])
    have hsh_m' : ‖(∫ x in Set.Icc (-A) A, G ((x : ℂ) - (e : ℂ) * I) / ((x : ℂ) - z)) -
        ∫ x in -A..A, G ((x : ℂ) + ((-e : ℝ) : ℂ) * I) / ((x : ℂ) + ((-e : ℝ) : ℂ) * I - z)‖ ≤
        (2 / z.im ^ 2 * e) * ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) - (e : ℂ) * I)‖ := by
      simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hsh_m
    have hsplit_int : ∫ x in Set.Icc (-A) A, (Gp x - Gm x) / ((x : ℂ) - z) =
        (∫ x in Set.Icc (-A) A, Gp x / ((x : ℂ) - z)) -
          ∫ x in Set.Icc (-A) A, Gm x / ((x : ℂ) - z) := by
      rw [← integral_sub hint_Gpz hint_Gmz]
      exact integral_congr_ae (.of_forall fun _ ↦ sub_div _ _ _)
    set A1 := (∫ x in Set.Icc (-A) A, Gp x / ((x : ℂ) - z)) -
      ∫ x in Set.Icc (-A) A, G ((x : ℂ) + (e : ℂ) * I) / ((x : ℂ) - z)
    set A2 := (∫ x in Set.Icc (-A) A, Gm x / ((x : ℂ) - z)) -
      ∫ x in Set.Icc (-A) A, G ((x : ℂ) - (e : ℂ) * I) / ((x : ℂ) - z)
    set B1 := (∫ x in Set.Icc (-A) A, G ((x : ℂ) + (e : ℂ) * I) / ((x : ℂ) - z)) -
      ∫ x in -A..A, G ((x : ℂ) + (e : ℂ) * I) / ((x : ℂ) + (e : ℂ) * I - z)
    set B2 := (∫ x in Set.Icc (-A) A, G ((x : ℂ) - (e : ℂ) * I) / ((x : ℂ) - z)) -
      ∫ x in -A..A, G ((x : ℂ) + ((-e : ℝ) : ℂ) * I) / ((x : ℂ) + ((-e : ℝ) : ℂ) * I - z)
    set V1 := ∫ y in -e..e, G ((A : ℂ) + (y : ℂ) * I) / ((A : ℂ) + (y : ℂ) * I - z)
    set V2 := ∫ y in -e..e, G (((-A : ℝ) : ℂ) + (y : ℂ) * I) / (((-A : ℝ) : ℂ) + (y : ℂ) * I - z)
    have hdecomp : (∫ x in Set.Icc (-A) A, (Gp x - Gm x) / ((x : ℂ) - z)) - 2 * Real.pi * I * G z =
        (A1 - A2) + (B1 - B2 + I * V1 - I * V2) := by
      rw [hsplit_int]; unfold rectIntegral at hrect; dsimp only [A1, A2, B1, B2, V1, V2]
      linear_combination -hrect
    rw [dist_eq_norm, hdecomp]
    have hle1 : ‖(A1 - A2) + (B1 - B2 + I * V1 - I * V2)‖ ≤
        ‖A1‖ + ‖A2‖ + ‖B1‖ + ‖B2‖ + ‖V1‖ + ‖V2‖ := by
      linarith [norm_add_le (A1 - A2) (B1 - B2 + I * V1 - I * V2), norm_sub_le A1 A2,
        norm_rect_comb_le B1 B2 V1 V2]
    have hB_sum : ‖B1‖ + ‖B2‖ ≤ 2 * L1_bd / z.im ^ 2 * e := by
      have hc : 0 ≤ 2 / z.im ^ 2 * e := by positivity
      have h1 : ‖B1‖ + ‖B2‖ ≤ (2 / z.im ^ 2 * e) * ((∫ x in Set.Icc (-A) A,
          ‖G ((x : ℂ) + (e : ℂ) * I)‖) + ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) - (e : ℂ) * I)‖) := by
        linarith
      have h2 : (∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) + (e : ℂ) * I)‖) +
          ∫ x in Set.Icc (-A) A, ‖G ((x : ℂ) - (e : ℂ) * I)‖ ≤ L1_bd := by dsimp [L1_bd]; linarith
      calc ‖B1‖ + ‖B2‖ ≤ (2 / z.im ^ 2 * e) * L1_bd := h1.trans (mul_le_mul_of_nonneg_left h2 hc)
        _ = 2 * L1_bd / z.im ^ 2 * e := by ring
    have hV1 : ‖V1‖ ≤ 4 * Mv / |z.im| * e := hvert_bd A (Or.inr rfl)
    have hV2 : ‖V2‖ ≤ 4 * Mv / |z.im| * e := hvert_bd (-A) (Or.inl rfl)
    have hdist_e : (2 * L1_bd / z.im ^ 2 + 8 * Mv / |z.im|) * e =
        2 * L1_bd / z.im ^ 2 * e + 4 * Mv / |z.im| * e + 4 * Mv / |z.im| * e := by ring
    linarith
  have hE_eq : ∫ x in E, (Gp x - Gm x) / ((x : ℂ) - z) =
      ∫ x in Set.Icc (-A) A, (Gp x - Gm x) / ((x : ℂ) - z) := by
    have hun : Set.Icc (-A) A = E ∪ (Set.Icc (-A) A \ E) := (Set.union_sdiff_cancel hE_sub).symm
    have hint_all : IntegrableOn (fun x : ℝ ↦ (Gp x - Gm x) / ((x : ℂ) - z))
        (Set.Icc (-A) A) volume :=
      integrableOn_div_sub_of_bound measurableSet_Icc (hGp_int.sub hGm_int) hzim_pos
        fun x _ ↦ by simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
    have hdisj : Disjoint E (Set.Icc (-A) A \ E) := disjoint_sdiff_self_right
    have h0 : ∫ x in Set.Icc (-A) A \ E, (Gp x - Gm x) / ((x : ℂ) - z) = 0 :=
      integral_eq_zero_of_ae (hcompl.mono fun x hx ↦ by simp [hx])
    conv_rhs => rw [hun]
    rw [setIntegral_union hdisj (measurableSet_Icc.diff hE.measurableSet)
      (hint_all.mono_set hE_sub) (hint_all.mono_set sdiff_subset), h0, add_zero]
  rw [cauchyE_def, hE_eq, h2pi_eq]
  field_simp [show (2 * Real.pi * I : ℂ) ≠ 0 by simp [Real.pi_ne_zero, Complex.I_ne_zero]]

end

private lemma tendsto_jump_integral_of_im_ne_zero {E : Set ℝ} (hE : IsCompact E)
    {A : ℝ} (hA : 0 < A) (hEA : E ⊆ Set.Ioo (-A) A)
    {G : ℂ → ℂ} {MG : ℝ} (hMG : 0 ≤ MG) (hG_diff : DifferentiableOn ℂ G (Complex.ofReal '' E)ᶜ)
    (hGM : ∀ w ∈ (Complex.ofReal '' E)ᶜ, ‖G w‖ ≤ MG) (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ in Set.Icc (-A) A,
      (G ((x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I) -
        G ((x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I)) / ((x : ℂ) - z))
      atTop (𝓝 (2 * Real.pi * I * G z)) := by
  have hzim_pos : 0 < |z.im| := abs_pos.2 hz
  rw [Metric.tendsto_nhds]; intro δ hδ
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hzim_pos)),
    (by simpa using h1.const_mul (8 * A * MG / z.im ^ 2 + 8 * MG / |z.im|) :
      Tendsto (fun n : ℕ ↦ (8 * A * MG / z.im ^ 2 + 8 * MG / |z.im|) * ((n : ℝ) + 1)⁻¹)
        atTop (𝓝 0)).eventually (gt_mem_nhds hδ)] with n hε_half hε_δ
  set ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε_pos : 0 < ε := by positivity
  have hrect := rectIntegral_small_eq_of_tendsto_zero hE hA hEA hG_diff hG0 hz hε_pos (by linarith)
  have hxez_ge : ∀ (s x : ℝ), |s| ≤ ε → |z.im| / 2 ≤ ‖(x : ℂ) + (s : ℂ) * I - z‖ := fun s x hs ↦ by
    have h := Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I - z)
    rw [show ((x : ℂ) + (s : ℂ) * I - z).im = s - z.im by simp] at h
    have htri := abs_sub_abs_le_abs_sub z.im s; rw [abs_sub_comm] at htri; linarith
  let Ih : ℝ → ℝ → ℂ := fun s t ↦
    ∫ x in -A..A, G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (t : ℂ) * I - z)
  let Iv : ℝ → ℂ := fun s ↦ ∫ y in -ε..ε, G ((s : ℂ) + (y : ℂ) * I) / ((s : ℂ) + (y : ℂ) * I - z)
  have hcont : ∀ (s t : ℝ), s ≠ 0 → |t| ≤ ε →
      IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (t : ℂ) * I - z))
        volume (-A) A := fun s t hs ht ↦
    ((hG_diff.continuousOn.comp
      (Complex.continuous_ofReal.add (continuous_const (y := (s : ℂ) * I))).continuousOn
      fun _ _ ↦ mem_compl_ofReal_of_im_ne (by simpa using hs)).div
      ((Complex.continuous_ofReal.add
        (continuous_const (y := (t : ℂ) * I))).sub continuous_const).continuousOn
      fun x _ h0 ↦ by
        have hge := hxez_ge t x ht
        rw [show (x : ℂ) + (t : ℂ) * I - z = 0 from h0, norm_zero] at hge; linarith
      ).intervalIntegrable_of_Icc (by linarith)
  have hhoriz_diff : ∀ (s : ℝ), s ≠ 0 → |s| = ε → ‖Ih s 0 - Ih s s‖ ≤ 4 * A * MG / z.im ^ 2 * ε :=
    fun s hs hse ↦ by
      dsimp only [Ih]
      rw [← intervalIntegral.integral_sub (hcont s 0 hs (by simp [hε_pos.le]))
        (hcont s s hs hse.le)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * MG * ε / z.im ^ 2)
        fun x _ ↦ ?_).trans_eq (by
          rw [show A - -A = 2 * A by ring, abs_of_pos (by positivity)]; ring)
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hxz : |z.im| ≤ ‖(x : ℂ) - z‖ := by simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
      have h1 : (x : ℂ) - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxz; linarith
      have h2 : (x : ℂ) + (s : ℂ) * I - z ≠ 0 := fun h0 ↦ by
        have hge := hxez_ge s x hse.le; rw [h0, norm_zero] at hge; linarith
      rw [show G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) - z) -
          G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I - z) =
          G ((x : ℂ) + (s : ℂ) * I) * ((s : ℂ) * I) /
            (((x : ℂ) - z) * ((x : ℂ) + (s : ℂ) * I - z)) by field_simp [h1, h2]; ring,
        norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, hse]
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (hGM _ (mem_compl_ofReal_of_im_ne (by simpa using hs))) hε_pos.le)
        (by positivity)
        (mul_le_mul hxz (hxez_ge s x hse.le) (by positivity) (by positivity))).trans_eq ?_
      rw [← sq_abs z.im]; field_simp [hzim_pos.ne']
  have hvert_bd : ∀ (s : ℝ), |s| = A → ‖Iv s‖ ≤ 4 * MG / |z.im| * ε := fun s hs ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * MG / |z.im|)
      fun y hy ↦ ?_).trans_eq (by
        rw [show ε - -ε = 2 * ε by ring, abs_of_pos (mul_pos two_pos hε_pos)]; ring)
    rw [Set.uIoc_of_le (by linarith)] at hy; rw [norm_div]
    exact (div_le_div₀ hMG (hGM _ (mem_compl_of_Ioo hEA (Or.inr (by simp [hs]))))
      (by positivity) (hxez_ge y s (abs_le.2 ⟨hy.1.le, hy.2⟩))).trans_eq
      (by field_simp [hzim_pos.ne'])
  have h_eq_int : (∫ x in Set.Icc (-A) A,
        (G ((x : ℂ) + (ε : ℂ) * I) - G ((x : ℂ) - (ε : ℂ) * I)) / ((x : ℂ) - z)) =
      Ih ε 0 - Ih (-ε) 0 := by
    dsimp only [Ih]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_sub (hcont ε 0 hε_pos.ne' (by simp [hε_pos.le]))
        (hcont (-ε) 0 (neg_ne_zero.2 hε_pos.ne') (by simp [hε_pos.le]))]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, sub_div]
  rw [dist_eq_norm, h_eq_int, show (Ih ε 0 - Ih (-ε) 0) - 2 * Real.pi * I * G z =
    (Ih ε 0 - Ih ε ε) - (Ih (-ε) 0 - Ih (-ε) (-ε)) + I * Iv A - I * Iv (-A) by
      unfold rectIntegral at hrect; dsimp only [Ih, Iv]; linear_combination -hrect]
  linarith [norm_rect_comb_le (Ih ε 0 - Ih ε ε) (Ih (-ε) 0 - Ih (-ε) (-ε)) (Iv A) (Iv (-A)),
    hhoriz_diff ε hε_pos.ne' (abs_of_pos hε_pos),
    hhoriz_diff (-ε) (neg_ne_zero.2 hε_pos.ne') (by rw [abs_neg, abs_of_pos hε_pos]),
    hvert_bd A (abs_of_pos hA), hvert_bd (-A) (by rw [abs_neg, abs_of_pos hA]),
    show 4 * A * MG / z.im ^ 2 * ε + 4 * A * MG / z.im ^ 2 * ε +
      4 * MG / |z.im| * ε + 4 * MG / |z.im| * ε = (8 * A * MG / z.im ^ 2 + 8 * MG / |z.im|) * ε by
        ring]

public section

/-- Under standard Lean axioms, bounded Cauchy jump representation on real Denjoy domains: every
$H \in H^\infty(\mathbb{C} \setminus E)$ with modulus bound $M \ge 0$ satisfies
$H(z) = c + \mathcal{C}_E \varphi(z)$ on $\mathbb{C} \setminus E$, with $\|c\| \le M$ and
strongly measurable $\varphi = \mathbf{1}_E \varphi$ satisfying $\|\varphi(t)\| \le 2 M$. -/
theorem exists_bounded_cauchy_rep {E : Set ℝ} (hE : IsCompact E) {H : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H)
    (hHM : ∀ z ∈ (Complex.ofReal '' E)ᶜ, ‖H z‖ ≤ M) :
    ∃ (c : ℂ) (φ : ℝ → ℂ),
      ‖c‖ ≤ M ∧ StronglyMeasurable φ ∧ φ = E.indicator φ ∧ (∀ t : ℝ, ‖φ t‖ ≤ 2 * M) ∧
      ∀ z ∈ (Complex.ofReal '' E)ᶜ, H z = c + cauchyE E φ z := by
  obtain ⟨c, hc_lim⟩ := exists_limitAtInfty hE hH
  have hc_norm : ‖c‖ ≤ M := by
    refine le_of_tendsto hc_lim.norm ?_
    filter_upwards [(hE.image Complex.continuous_ofReal).compl_mem_cocompact] with z hz
    exact hHM z hz
  let G : ℂ → ℂ := fun z ↦ H z - c
  have hG_diff : DifferentiableOn ℂ G (Complex.ofReal '' E)ᶜ :=
    hH.differentiableOn.sub (differentiableOn_const c)
  have hGM : ∀ w ∈ (Complex.ofReal '' E)ᶜ, ‖G w‖ ≤ 2 * M := fun w hw ↦
    (norm_sub_le _ _).trans (by linarith [hHM w hw])
  have hG0 : Tendsto G (cocompact ℂ) (𝓝 0) := by simpa [G] using hc_lim.sub_const c
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
  let A : ℝ := max R 0 + 1; have hA : 0 < A := by dsimp [A]; linarith [le_max_right R 0]
  have hEA : E ⊆ Set.Ioo (-A) A := fun t ht ↦ abs_lt.1 <| by
    have htR : |t| ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR ht
    dsimp [A]; linarith [le_max_left R 0]
  have hE_sub : E ⊆ Set.Icc (-A) A := hEA.trans Set.Ioo_subset_Icc_self
  let μA : Measure ℝ := volume.restrict (Set.Icc (-A) A)
  have hμA_fin : IsFiniteMeasure μA := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hinv_I : Tendsto (fun n : ℕ ↦ Complex.ofReal ((n : ℝ) + 1)⁻¹ * I) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const I
  let g : ℕ → ℝ → ℂ := fun n x ↦
    G ((x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I) -
      G ((x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I)
  have hmem_shift : ∀ (n : ℕ) (x : ℝ),
      (x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I ∈ (Complex.ofReal '' E)ᶜ ∧
      (x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I ∈ (Complex.ofReal '' E)ᶜ := fun n x ↦
    ⟨mem_compl_ofReal_of_im_ne (by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, zero_add, Complex.ofReal_re]
      positivity),
     mem_compl_ofReal_of_im_ne (by
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, zero_sub, Complex.ofReal_re,
        neg_ne_zero]
      positivity)⟩
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    (hG_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
      fun x ↦ (hmem_shift n x).1).sub
      (hG_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.sub continuous_const)
        fun x ↦ (hmem_shift n x).2)
  have hg_bound : ∀ n : ℕ, ∀ x : ℝ, ‖g n x‖ ≤ 2 * M := fun n x ↦ by
    have hsub : g n x = H ((x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I) -
        H ((x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I) := by dsimp [g, G]; ring
    rw [hsub]
    linarith [norm_sub_le (H ((x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I))
      (H ((x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I)),
      hHM _ (hmem_shift n x).1, hHM _ (hmem_shift n x).2]
  have hg_memLp : ∀ n : ℕ, MemLp (fun x ↦ starRingEnd ℂ (g n x)) 2 μA := fun n ↦
    MemLp.of_bound (Complex.continuous_conj.comp (hg_cont n)).aestronglyMeasurable (2 * M)
      (.of_forall fun x ↦ by simpa [RCLike.norm_conj] using hg_bound n x)
  let u : ℕ → Lp ℂ 2 μA := fun n ↦ (hg_memLp n).toLp (fun x ↦ starRingEnd ℂ (g n x))
  let L : ℕ → WeakDual ℂ (Lp ℂ 2 μA) := fun n ↦
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℂ (Lp ℂ 2 μA) (u n))
  have hL_apply : ∀ (n : ℕ) (v : Lp ℂ 2 μA), L n v = ∫ x, g n x * v x ∂μA := fun n v ↦ by
    change InnerProductSpace.toDual ℂ (Lp ℂ 2 μA) (u n) v = _
    rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [(hg_memLp n).coeFn_toLp] with x hx; rw [hx]; simp [mul_comm])
  let R₂ : ℝ := 2 * M * (μA Set.univ).toReal ^ (1 / 2 : ℝ)
  have hmap_le : Filter.map L atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R₂) :=
    Filter.le_principal_iff.2 (Filter.eventually_map.2 (.of_forall fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖InnerProductSpace.toDual ℂ (Lp ℂ 2 μA) (u n)‖ ≤ R₂
      rw [LinearIsometryEquiv.norm_map, Lp.norm_def]
      have heLp : eLpNorm (u n) 2 μA ≤ μA Set.univ ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * M) := by
        simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := μA) (C := 2 * M)
          (Lp.aestronglyMeasurable (u n)) (by
            filter_upwards [(hg_memLp n).coeFn_toLp] with x hx
            rw [hx]; simpa [RCLike.norm_conj] using hg_bound n x)
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (measure_ne_top μA Set.univ)) ENNReal.ofReal_ne_top) heLp).trans_eq ?_
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
        mul_comm]))
  obtain ⟨Linf, _, hL_clust⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ (Lp ℂ 2 μA)) R₂).exists_clusterPt hmap_le
  let uinf : Lp ℂ 2 μA :=
    (InnerProductSpace.toDual ℂ (Lp ℂ 2 μA)).symm (WeakDual.toStrongDual Linf)
  let φt : ℝ → ℂ := fun x ↦ starRingEnd ℂ (uinf x)
  have hφt_memLp : MemLp φt 2 μA := (Lp.memLp uinf).norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable uinf))
    (.of_forall fun _ ↦ by simp [φt])
  have hclust_eval : ∀ v : Lp ℂ 2 μA,
      MapClusterPt (∫ x, φt x * v x ∂μA) atTop (fun n ↦ ∫ x, g n x * v x ∂μA) := fun v ↦ by
    have hinf : Linf v = ∫ x, φt x * v x ∂μA := by
      change WeakDual.toStrongDual Linf v = _
      rw [← (InnerProductSpace.toDual_symm_apply : inner ℂ uinf v = WeakDual.toStrongDual Linf v),
        L2.inner_def]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp [φt, uinf, mul_comm])
    have hm : MapClusterPt (Linf v) atTop (fun n ↦ L n v) := by
      simpa [MapClusterPt, Filter.map_map, Function.comp_def] using
        hL_clust.map (WeakDual.eval_continuous v).continuousAt tendsto_map
    rwa [hinf, (funext fun n ↦ hL_apply n v : (fun n ↦ L n v) = _)] at hm
  let φm : ℝ → ℂ := hφt_memLp.aestronglyMeasurable.mk φt
  have hφm_sm : StronglyMeasurable φm := hφt_memLp.aestronglyMeasurable.stronglyMeasurable_mk
  have hφm_ae : φt =ᵐ[μA] φm := hφt_memLp.aestronglyMeasurable.ae_eq_mk
  have hCauchy_off : ∀ z : ℂ, z.im ≠ 0 →
      ∫ x, φt x / ((x : ℂ) - z) ∂μA = 2 * Real.pi * I * G z := fun z hz ↦ by
    have hxz : ∀ x : ℝ, |z.im| ≤ ‖(x : ℂ) - z‖ := fun x ↦ by
      simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
    have hv_mem : MemLp (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) 2 μA :=
      MemLp.of_bound ((Complex.continuous_ofReal.sub continuous_const).inv₀ fun x h0 ↦ by
        have hge := hxz x; rw [show (x : ℂ) - z = 0 from h0, norm_zero] at hge
        linarith [abs_pos.2 hz]).aestronglyMeasurable |z.im|⁻¹
        (.of_forall fun x ↦ by rw [norm_inv]; exact inv_anti₀ (abs_pos.2 hz) (hxz x))
    rw [← mapClusterPt_eq_of_tendsto (hclust_eval (hv_mem.toLp _))
      ((tendsto_jump_integral_of_im_ne_zero hE hA hEA (by positivity) hG_diff hGM hG0 hz).congr
        fun n ↦ integral_congr_ae (by
          filter_upwards [hv_mem.coeFn_toLp] with x hx; rw [hx, div_eq_mul_inv]))]
    exact integral_congr_ae
      (by filter_upwards [hv_mem.coeFn_toLp] with x hx; rw [hx, div_eq_mul_inv])
  have hφm_ae_le : ∀ᵐ x ∂μA, ‖φm x‖ ≤ 2 * M := by
    have hnull_eps : ∀ k : ℕ, μA {x : ℝ | 2 * M + ((k : ℝ) + 1)⁻¹ ≤ ‖φm x‖} = 0 := fun k ↦ by
      let εk : ℝ := ((k : ℝ) + 1)⁻¹; have hεk : 0 < εk := by positivity
      let S : Set ℝ := {x : ℝ | 2 * M + εk ≤ ‖φm x‖}
      have hS_meas : MeasurableSet S := measurableSet_le measurable_const hφm_sm.norm.measurable
      let w : ℝ → ℂ := S.indicator (fun x ↦ ((‖φm x‖ : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (φm x))
      have hw_norm : ∀ x : ℝ, ‖w x‖ = S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
        by_cases hx : x ∈ S
        · have hpos : 0 < ‖φm x‖ := by have hle : 2 * M + εk ≤ ‖φm x‖ := hx; linarith
          simp only [w, Set.indicator_of_mem hx, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hpos.le, RCLike.norm_conj]; exact inv_mul_cancel₀ hpos.ne'
        · simp [w, Set.indicator_of_notMem hx]
      have hw_mem : MemLp w 2 μA := MemLp.of_bound
        ((((Complex.continuous_ofReal.measurable.comp hφm_sm.norm.measurable).inv.mul
          (Complex.continuous_conj.measurable.comp hφm_sm.measurable)).stronglyMeasurable).indicator
          hS_meas).aestronglyMeasurable 1 (.of_forall fun x ↦ by
            rw [hw_norm x]; by_cases hx : x ∈ S <;> simp [hx])
      have hbd : ‖∫ x, φt x * hw_mem.toLp w x ∂μA‖ ≤ (2 * M) * μA.real S :=
        mapClusterPt_norm_le (hclust_eval (hw_mem.toLp w)) fun n ↦ by
          rw [integral_congr_ae (by filter_upwards [hw_mem.coeFn_toLp] with x hx; rw [hx] :
            (fun x ↦ g n x * hw_mem.toLp w x) =ᵐ[μA] fun x ↦ g n x * w x)]
          have h1S : Integrable (fun x ↦ (2 * M) * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) x) μA :=
            ((integrable_const (1 : ℝ)).indicator hS_meas).const_mul (2 * M)
          have hle : ∀ x, ‖g n x * w x‖ ≤ (2 * M) * S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
            rw [norm_mul, hw_norm x]
            exact mul_le_mul_of_nonneg_right (hg_bound n x)
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
          exact (norm_integral_le_integral_norm _).trans <| (integral_mono_ae
            (h1S.mono' ((hg_cont n).aestronglyMeasurable.mul hw_mem.aestronglyMeasurable).norm
              (.of_forall fun x ↦ by simpa [norm_norm] using hle x))
            h1S (.of_forall hle)).trans_eq <| by
              rw [integral_const_mul, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
      have hprod : (∫ x, φt x * hw_mem.toLp w x ∂μA) = (((∫ x in S, ‖φm x‖ ∂μA : ℝ)) : ℂ) := by
        rw [← integral_indicator hS_meas, ← integral_complex_ofReal]
        refine integral_congr_ae ?_; filter_upwards [hφm_ae, hw_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]; by_cases hx : x ∈ S
        · have hpos : 0 < ‖φm x‖ := by have hle : 2 * M + εk ≤ ‖φm x‖ := hx; linarith
          have hne : ((‖φm x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
          simp only [w, Set.indicator_of_mem hx]
          rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; field_simp [hne]
        · simp [w, Set.indicator_of_notMem hx]
      have hlow : (2 * M + εk) * μA.real S ≤ ∫ x in S, ‖φm x‖ ∂μA := by
        simpa [integral_const, smul_eq_mul, mul_comm] using integral_mono_ae (integrable_const _)
          (((hφt_memLp.integrable one_le_two).congr hφm_ae).norm.integrableOn)
          ((ae_restrict_iff' hS_meas).2 (.of_forall fun _ hx ↦ hx))
      rw [hprod, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hbd
      exact (ENNReal.toReal_eq_zero_iff _).1
        (by nlinarith [show 0 ≤ μA.real S by simp [Measure.real]] : μA.real S = 0)
        |>.resolve_right (measure_ne_top μA S)
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hnull_eps)
    simp only [Set.mem_ofPred_eq, not_le] at hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx); rw [one_div] at hk
    exact Set.mem_iUnion.2 ⟨k, by change 2 * M + ((k : ℝ) + 1)⁻¹ ≤ ‖φm x‖; linarith⟩
  have hφt_zero_compl : ∀ᵐ x ∂(μA.restrict Eᶜ), φt x = 0 := by
    let w : ℝ → ℂ := Eᶜ.indicator (fun x ↦ starRingEnd ℂ (φt x))
    have hw_mem : MemLp w 2 μA := hφt_memLp.norm.mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        hφt_memLp.aestronglyMeasurable).indicator hE.measurableSet.compl)
      (.of_forall fun x ↦ by by_cases hx : x ∈ Eᶜ <;> simp [w, hx])
    have hzero_int : (∫ x, φt x * hw_mem.toLp w x ∂μA) = 0 :=
      mapClusterPt_eq_of_tendsto (hclust_eval (hw_mem.toLp w)) <| by
        simp_rw [fun n : ℕ ↦ integral_congr_ae
          (by filter_upwards [hw_mem.coeFn_toLp] with x hx; rw [hx] :
            (fun x ↦ g n x * hw_mem.toLp w x) =ᵐ[μA] fun x ↦ g n x * w x)]
        have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun x ↦ (2 * M) * ‖φt x‖)
          (fun n ↦ (hg_cont n).aestronglyMeasurable.mul hw_mem.aestronglyMeasurable)
          ((hφt_memLp.integrable one_le_two).norm.const_mul (2 * M))
          (fun n ↦ .of_forall fun x ↦ by
            simp only [Pi.mul_apply, norm_mul]
            exact mul_le_mul (hg_bound n x) (by by_cases hx : x ∈ Eᶜ <;> simp [w, hx])
              (norm_nonneg _) (by positivity))
          (.of_forall fun x ↦ by
            by_cases hx : x ∈ Eᶜ
            · have hxC : (x : ℂ) ∈ (Complex.ofReal '' E)ᶜ := fun ⟨t, ht, htx⟩ ↦
                hx (Complex.ofReal_injective htx ▸ ht)
              have hc := (hG_diff.differentiableAt
                ((isOpen_compl_ofReal_image hE).mem_nhds hxC)).continuousAt.tendsto
              simpa [g] using ((hc.comp (by simpa using tendsto_const_nhds.add hinv_I)).sub
                (hc.comp (by simpa using tendsto_const_nhds.sub hinv_I))).mul_const (w x)
            · simp [w, hx])
        simpa using hdom
    rw [show (∫ x, φt x * hw_mem.toLp w x ∂μA) =
        (((∫ x in Eᶜ, ‖φt x‖ ^ 2 ∂μA : ℝ)) : ℂ) by
      rw [← integral_indicator hE.measurableSet.compl, ← integral_complex_ofReal]
      refine integral_congr_ae ?_; filter_upwards [hw_mem.coeFn_toLp] with x hx
      rw [hx]; by_cases hxE : x ∈ Eᶜ <;>
        simp [w, hxE, Complex.mul_conj, Complex.normSq_eq_norm_sq]] at hzero_int
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hφt_memLp.norm.integrable_sq).integrableOn).1 (Complex.ofReal_eq_zero.1 hzero_int)]
      with x hx; exact norm_eq_zero.1 (sq_eq_zero_iff.1 hx)
  let φ : ℝ → ℂ := E.indicator (fun x ↦ if ‖φm x‖ ≤ 2 * M then φm x else 0)
  have hφ_sm : StronglyMeasurable φ :=
    (hφm_sm.ite (measurableSet_le hφm_sm.norm.measurable measurable_const)
      stronglyMeasurable_const).indicator hE.measurableSet
  have hφ_ind : φ = E.indicator φ := by ext t; by_cases ht : t ∈ E <;> simp [φ, ht]
  have hφ_bd : ∀ t : ℝ, ‖φ t‖ ≤ 2 * M := fun t ↦ by
    dsimp [φ]; by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht]; split_ifs with hle
      · exact hle
      · rw [norm_zero]; linarith
    · rw [Set.indicator_of_notMem ht, norm_zero]; linarith
  have hvolE_le : volume.restrict E ≤ μA := Measure.restrict_mono hE_sub le_rfl
  have hφ_ae_E : φ =ᵐ[volume.restrict E] φt := by
    filter_upwards [self_mem_ae_restrict hE.measurableSet,
      hφm_ae.filter_mono (MeasureTheory.ae_mono hvolE_le),
      hφm_ae_le.filter_mono (MeasureTheory.ae_mono hvolE_le)] with x hxE h1 h2
    simp [φ, hxE, h2, h1]
  have hφ_int : IntegrableOn φ E (volume : Measure ℝ) := by
    have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
    exact Integrable.of_bound hφ_sm.aestronglyMeasurable (2 * M) (.of_forall hφ_bd)
  have hG_rep : ∀ z ∈ (Complex.ofReal '' E)ᶜ, G z = cauchyE E φ z :=
    eq_cauchyE_on_compl_of_off_real hE hG_diff hφ_int fun z hz ↦ by
      rw [cauchyE_def]
      have hEq1 : ∫ t in E, φ t / ((t : ℂ) - z) = ∫ t in E, φt t / ((t : ℂ) - z) :=
        integral_congr_ae (hφ_ae_E.mono fun t ht ↦ by dsimp only; rw [ht])
      have hEq2 : ∫ t in E, φt t / ((t : ℂ) - z) = ∫ t, φt t / ((t : ℂ) - z) ∂μA := by
        rw [show volume.restrict E = μA.restrict E by
          rw [Measure.restrict_restrict hE.measurableSet, Set.inter_eq_self_of_subset_left hE_sub]]
        have hsplit := integral_add_compl hE.measurableSet (f := fun x ↦ φt x / ((x : ℂ) - z))
          (μ := μA)
          (((hφt_memLp.integrable one_le_two).norm.const_mul |z.im|⁻¹).mono'
            ((hφt_memLp.aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.sub
              measurable_const).inv.aestronglyMeasurable).congr
              (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
            (.of_forall fun x ↦ by
              rw [norm_div, div_eq_mul_inv, mul_comm]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.2 hz)
                (by simpa using Complex.abs_im_le_norm ((x : ℂ) - z))) (norm_nonneg _)))
        have hcompl0 : (∫ x in Eᶜ, φt x / ((x : ℂ) - z) ∂μA) = 0 :=
          integral_eq_zero_of_ae (hφt_zero_compl.mono fun x hx ↦ by simp [hx])
        rwa [hcompl0, add_zero] at hsplit
      rw [hEq1, hEq2, hCauchy_off z hz]
      field_simp [show (2 * Real.pi * I : ℂ) ≠ 0 by simp [Real.pi_ne_zero, Complex.I_ne_zero]]
  exact ⟨c, φ, hc_norm, hφ_sm, hφ_ind, hφ_bd, fun z hz ↦ eq_add_of_sub_eq' (hG_rep z hz)⟩

end

/-! ### Section 3: $L^2$ boundary trace API and algebraic closure -/

private lemma tendsto_L2_integral_of_tendsto_Lp {u : ℝ → Lp ℂ 2 (volume : Measure ℝ)}
    {u₀ : Lp ℂ 2 (volume : Measure ℝ)} {l : Filter ℝ} (hl : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖u y x - u₀ x‖ ^ 2) l (𝓝 0) := by
  have hnorm : Tendsto (fun y : ℝ ↦ ‖u y - u₀‖ ^ 2) l (𝓝 0) := by
    simpa using (hl.sub_const u₀).norm.pow 2
  refine hnorm.congr fun y ↦ ?_
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hint : Integrable (fun x : ℝ ↦ ‖u y x - u₀ x‖ ^ 2) volume :=
    ((Lp.memLp (u y - u₀)).norm.integrable_sq).congr
      ((Lp.coeFn_sub (u y) u₀).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply])
  have hli : ∫⁻ x : ℝ, ‖(u y - u₀ : Lp ℂ 2 (volume : Measure ℝ)) x‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (∫ x : ℝ, ‖u y x - u₀ x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u y) u₀] with x hx
    rw [hx, Pi.sub_apply, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hli' : ∫⁻ x : ℝ, ‖((u y - u₀ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (∫ x : ℝ, ‖u y x - u₀ x‖ ^ 2) := hli
  change (∫⁻ x : ℝ, ‖((u y - u₀ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ₑ ^ (2 : ℕ)).toReal = _
  rw [hli', ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

public section

/-- Given a sequence $y_n \to 0^+$ and a function with `HasL2BoundaryValues`, there is a
subsequence along which $H(x \pm i y_{n_k}) \to H_\pm(x)$ almost everywhere on $\mathbb{R}$. -/
theorem exists_seq_ae_tendsto_of_hasL2BoundaryValues {E : Set ℝ} (hE : IsCompact E)
    {H : ℂ → ℂ} {H_plus H_minus : ℝ → ℂ} (hH : HasL2BoundaryValues E H H_plus H_minus)
    {y : ℕ → ℝ} (hy_pos : ∀ n, 0 < y n) (hy_lim : Tendsto y atTop (𝓝[>] (0 : ℝ))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ x : ℝ ∂(volume : Measure ℝ),
        Tendsto (fun k ↦ H ((x : ℂ) + (y (ns k) : ℂ) * I)) atTop (𝓝 (H_plus x))) ∧
      (∀ᵐ x : ℝ ∂(volume : Measure ℝ),
        Tendsto (fun k ↦ H ((x : ℂ) - (y (ns k) : ℂ) * I)) atTop (𝓝 (H_minus x))) := by
  obtain ⟨c, φ, hmem, hrep, hplus, hminus⟩ := (hasL2BoundaryValues_def E H H_plus H_minus).1 hH
  have hup := (tendsto_cauchyE_L2_upper hE.measurableSet hmem).comp hy_lim
  have hup' : Tendsto (fun n ↦ (cauchyE_upper_memLp hE.measurableSet hmem (hy_pos n)).toLp _)
      atTop
      (𝓝 ((1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _))) := by
    simpa only [Function.comp_def, dite_eq_left (hy_pos _)] using hup
  obtain ⟨ns₁, hns₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp hup').exists_seq_tendsto_ae
  have hlo := ((tendsto_cauchyE_L2_lower hE.measurableSet hmem).comp hy_lim).comp hns₁.tendsto_atTop
  have hlo' : Tendsto (fun n ↦ (cauchyE_lower_memLp hE.measurableSet hmem (hy_pos (ns₁ n))).toLp _)
      atTop
      (𝓝 (-(1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _))) := by
    simpa only [Function.comp_def, dite_eq_left (hy_pos _)] using hlo
  obtain ⟨ns₂, hns₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp hlo').exists_seq_tendsto_ae
  refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_, ?_⟩
  · have hae_eval : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k : ℕ,
        ((cauchyE_upper_memLp hE.measurableSet hmem (hy_pos (ns₁ (ns₂ k)))).toLp _ : ℝ → ℂ) x =
          cauchyE E φ ((x : ℂ) + (y (ns₁ (ns₂ k)) : ℂ) * I) :=
      ae_all_iff.2 fun k ↦
        (cauchyE_upper_memLp hE.measurableSet hmem (hy_pos (ns₁ (ns₂ k)))).coeFn_toLp
    filter_upwards [hae₁, hae_eval, hplus,
      Lp.coeFn_add ((1 / 2 : ℂ) • hmem.toLp _) ((Complex.I / 2) • hilbertTransform1D (hmem.toLp _)),
      Lp.coeFn_smul (1 / 2 : ℂ) (hmem.toLp _),
      Lp.coeFn_smul (Complex.I / 2) (hilbertTransform1D (hmem.toLp _)), hmem.coeFn_toLp]
      with x hx hev hp h1 h2 h3 h4
    have hlim := (hx.comp hns₂.tendsto_atTop).const_add c
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
      ← add_assoc, ← hp] at hlim
    refine hlim.congr fun k ↦ ?_
    simp only [Function.comp_apply, hev k]
    exact (hrep _ (mem_compl_ofReal_of_im_ne (by simp [(hy_pos _).ne']))).symm
  · have hae_eval : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k : ℕ,
        ((cauchyE_lower_memLp hE.measurableSet hmem (hy_pos (ns₁ (ns₂ k)))).toLp _ : ℝ → ℂ) x =
          cauchyE E φ ((x : ℂ) - (y (ns₁ (ns₂ k)) : ℂ) * I) :=
      ae_all_iff.2 fun k ↦
        (cauchyE_lower_memLp hE.measurableSet hmem (hy_pos (ns₁ (ns₂ k)))).coeFn_toLp
    filter_upwards [hae₂, hae_eval, hminus,
      Lp.coeFn_add (-(1 / 2 : ℂ) • hmem.toLp _)
        ((Complex.I / 2) • hilbertTransform1D (hmem.toLp _)),
      Lp.coeFn_smul (-(1 / 2 : ℂ)) (hmem.toLp _),
      Lp.coeFn_smul (Complex.I / 2) (hilbertTransform1D (hmem.toLp _)), hmem.coeFn_toLp]
      with x hx hev hm h1 h2 h3 h4
    have hlim := hx.const_add c
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply,
      smul_eq_mul, h4, neg_mul, ← add_assoc, ← sub_eq_add_neg, ← hm] at hlim
    refine hlim.congr fun k ↦ ?_
    simp only [Function.comp_apply, hev k]
    exact (hrep _ (mem_compl_ofReal_of_im_ne (by simp [(hy_pos _).ne']))).symm

/-- Upper $L^2(\mathbb{R})$ convergence $\int \|H(x + iy) - H_+(x)\|^2\,dx \to 0$ as $y \to 0^+$
for any function with `HasL2BoundaryValues`. -/
theorem tendsto_L2_upper_of_hasL2BoundaryValues {E : Set ℝ} (hE : IsCompact E)
    {H : ℂ → ℂ} {H_plus H_minus : ℝ → ℂ} (hH : HasL2BoundaryValues E H H_plus H_minus) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨c, φ, hmem, hrep, hplus, _⟩ := (hasL2BoundaryValues_def E H H_plus H_minus).1 hH
  have hlim := tendsto_L2_integral_of_tendsto_Lp (tendsto_cauchyE_L2_upper hE.measurableSet hmem)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [dite_eq_left hy]
  refine integral_congr_ae ?_
  filter_upwards [(cauchyE_upper_memLp hE.measurableSet hmem hy).coeFn_toLp, hplus,
    Lp.coeFn_add ((1 / 2 : ℂ) • hmem.toLp _) ((Complex.I / 2) • hilbertTransform1D (hmem.toLp _)),
    Lp.coeFn_smul (1 / 2 : ℂ) (hmem.toLp _),
    Lp.coeFn_smul (Complex.I / 2) (hilbertTransform1D (hmem.toLp _)), hmem.coeFn_toLp]
    with x hx hp h1 h2 h3 h4
  rw [hx, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
    hrep _ (mem_compl_ofReal_of_im_ne (by simp [hy.ne'])), hp]
  congr 2; ring

/-- Lower $L^2(\mathbb{R})$ convergence $\int \|H(x - iy) - H_-(x)\|^2\,dx \to 0$ as $y \to 0^+$
for any function with `HasL2BoundaryValues`. -/
theorem tendsto_L2_lower_of_hasL2BoundaryValues {E : Set ℝ} (hE : IsCompact E)
    {H : ℂ → ℂ} {H_plus H_minus : ℝ → ℂ} (hH : HasL2BoundaryValues E H H_plus H_minus) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨c, φ, hmem, hrep, _, hminus⟩ := (hasL2BoundaryValues_def E H H_plus H_minus).1 hH
  have hlim := tendsto_L2_integral_of_tendsto_Lp (tendsto_cauchyE_L2_lower hE.measurableSet hmem)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [dite_eq_left hy]
  refine integral_congr_ae ?_
  filter_upwards [(cauchyE_lower_memLp hE.measurableSet hmem hy).coeFn_toLp, hminus,
    Lp.coeFn_add (-(1 / 2 : ℂ) • hmem.toLp _) ((Complex.I / 2) • hilbertTransform1D (hmem.toLp _)),
    Lp.coeFn_smul (-(1 / 2 : ℂ)) (hmem.toLp _),
    Lp.coeFn_smul (Complex.I / 2) (hilbertTransform1D (hmem.toLp _)), hmem.coeFn_toLp]
    with x hx hm h1 h2 h3 h4
  rw [hx, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
    hrep _ (mem_compl_ofReal_of_im_ne (by simp [hy.ne'])), hm]
  congr 2; ring

end

end Complex.Denjoy
