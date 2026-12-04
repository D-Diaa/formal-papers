module

public import PaperLib.Geometry.SubRiemannian.OutwardMinimizing
public import PaperLib.Geometry.SubRiemannian.PansuSphere

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Exact Horizontal Perimeter of Axially Symmetric Domains and Pansu Balls in `ℍ¹`

Horizontal divergence identities, exact horizontal perimeter formulas for axially symmetric open
domains `axialDomain R₀ f = {(x, y, z) | x² + y² < R₀², |z| < f(√(x² + y²))}`, and exact
horizontal perimeters of Pansu balls and Pansu annuli in `ℍ¹`.

## Main declarations

- `Heisenberg.axialDomain`, `Heisenberg.axialDomain_def`, `Heisenberg.mem_axialDomain_iff`,
  `Heisenberg.axialUpperGrad`, `Heisenberg.axialUpperGrad_def`, `Heisenberg.axialUpperGrad_fst`,
  `Heisenberg.axialUpperGrad_snd`, `Heisenberg.axialLowerGrad`, `Heisenberg.axialLowerGrad_def`,
  `Heisenberg.axialLowerGrad_fst`, `Heisenberg.axialLowerGrad_snd`,
  `Heisenberg.horizNorm_axialUpperGrad`, `Heisenberg.horizNorm_axialLowerGrad`,
  `Heisenberg.isOpen_axialDomain`, `Heisenberg.isBounded_axialDomain`,
  `Heisenberg.axialDomain_symmDilation`.
- `Heisenberg.integral_horizDiv_axialDomain`, `Heisenberg.horizPerim_axialDomain`.
- `Heisenberg.horizPerim_pansuBall`, `Heisenberg.isCaccioppoliSet_pansuBall`,
  `Heisenberg.horizPerim_pansuAnnulus`, `Heisenberg.isCaccioppoliSet_pansuAnnulus`,
  `Heisenberg.not_isOutwardMinimizing_pansuAnnulus`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real symmDiff

noncomputable section

namespace Heisenberg

/-! ### 1. Axially Symmetric Domains and Boundary Horizontal Gradients -/

section AxialDomain

/-- Axially symmetric open domain `B = {(x, y, z) | x² + y² < R₀², |z| < f(√(x² + y²))}` in `ℍ¹`. -/
def axialDomain (R₀ : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 < R₀ ^ 2 ∧ |p.2.2| < f √(p.1 ^ 2 + p.2.1 ^ 2)}

lemma axialDomain_def (R₀ : ℝ) (f : ℝ → ℝ) : axialDomain R₀ f =
    {p | p.1 ^ 2 + p.2.1 ^ 2 < R₀ ^ 2 ∧ |p.2.2| < f √(p.1 ^ 2 + p.2.1 ^ 2)} := rfl

@[simp, grind =] lemma mem_axialDomain_iff {R₀ : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ axialDomain R₀ f ↔
      p.1 ^ 2 + p.2.1 ^ 2 < R₀ ^ 2 ∧ |p.2.2| < f √(p.1 ^ 2 + p.2.1 ^ 2) := Iff.rfl

/-- Outward horizontal gradient normal vector on the upper cap `z = f(r)` of `axialDomain R₀ f`. -/
def axialUpperGrad (f : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let r := √(q.1 ^ 2 + q.2 ^ 2)
  (-deriv f r * q.1 / r - q.2 / 2, -deriv f r * q.2 / r + q.1 / 2)

lemma axialUpperGrad_def (f : ℝ → ℝ) (q : ℝ × ℝ) : axialUpperGrad f q =
    (-deriv f √(q.1 ^ 2 + q.2 ^ 2) * q.1 / √(q.1 ^ 2 + q.2 ^ 2) - q.2 / 2,
     -deriv f √(q.1 ^ 2 + q.2 ^ 2) * q.2 / √(q.1 ^ 2 + q.2 ^ 2) + q.1 / 2) := rfl

@[simp, grind =] lemma axialUpperGrad_fst (f : ℝ → ℝ) (q : ℝ × ℝ) : (axialUpperGrad f q).1 =
    -deriv f √(q.1 ^ 2 + q.2 ^ 2) * q.1 / √(q.1 ^ 2 + q.2 ^ 2) - q.2 / 2 := rfl

@[simp, grind =] lemma axialUpperGrad_snd (f : ℝ → ℝ) (q : ℝ × ℝ) : (axialUpperGrad f q).2 =
    -deriv f √(q.1 ^ 2 + q.2 ^ 2) * q.2 / √(q.1 ^ 2 + q.2 ^ 2) + q.1 / 2 := rfl

/-- Outward horizontal gradient normal vector on the lower cap `z = -f(r)` of `axialDomain R₀ f`. -/
def axialLowerGrad (f : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let r := √(q.1 ^ 2 + q.2 ^ 2)
  (-deriv f r * q.1 / r + q.2 / 2, -deriv f r * q.2 / r - q.1 / 2)

lemma axialLowerGrad_def (f : ℝ → ℝ) (q : ℝ × ℝ) : axialLowerGrad f q =
    (-deriv f √(q.1 ^ 2 + q.2 ^ 2) * q.1 / √(q.1 ^ 2 + q.2 ^ 2) + q.2 / 2,
     -deriv f √(q.1 ^ 2 + q.2 ^ 2) * q.2 / √(q.1 ^ 2 + q.2 ^ 2) - q.1 / 2) := rfl

@[simp, grind =] lemma axialLowerGrad_fst (f : ℝ → ℝ) (q : ℝ × ℝ) : (axialLowerGrad f q).1 =
    -deriv f √(q.1 ^ 2 + q.2 ^ 2) * q.1 / √(q.1 ^ 2 + q.2 ^ 2) + q.2 / 2 := rfl

@[simp, grind =] lemma axialLowerGrad_snd (f : ℝ → ℝ) (q : ℝ × ℝ) : (axialLowerGrad f q).2 =
    -deriv f √(q.1 ^ 2 + q.2 ^ 2) * q.2 / √(q.1 ^ 2 + q.2 ^ 2) - q.1 / 2 := rfl

private lemma horizNorm_axialGrad_sq (a : ℝ) {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 ≠ 0) (s : ℝ) :
    (-a * q.1 / √(q.1 ^ 2 + q.2 ^ 2) - s * (q.2 / 2)) ^ 2 +
      (-a * q.2 / √(q.1 ^ 2 + q.2 ^ 2) + s * (q.1 / 2)) ^ 2 =
      a ^ 2 + s ^ 2 * ((q.1 ^ 2 + q.2 ^ 2) / 4) := by
  set r := √(q.1 ^ 2 + q.2 ^ 2)
  have hr2 : q.1 ^ 2 + q.2 ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hq))).ne'
  rw [hr2]; refine mul_left_cancel₀ (by positivity : 4 * r ^ 2 ≠ 0) ?_
  field_simp [hr0]; linear_combination (16 * a ^ 2 + 4 * s ^ 2 * r ^ 2) * hr2

/-- Horizontal Euclidean norm of `axialUpperGrad f q` away from `(0, 0)`. -/
lemma horizNorm_axialUpperGrad {f : ℝ → ℝ} {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 ≠ 0) :
    horizNorm (axialUpperGrad f q) =
      √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) := by
  rw [horizNorm_def, axialUpperGrad]
  simpa using congrArg Real.sqrt (horizNorm_axialGrad_sq (deriv f √(q.1 ^ 2 + q.2 ^ 2)) hq 1)

/-- Horizontal Euclidean norm of `axialLowerGrad f q` away from `(0, 0)`. -/
lemma horizNorm_axialLowerGrad {f : ℝ → ℝ} {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 ≠ 0) :
    horizNorm (axialLowerGrad f q) =
      √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) := by
  rw [horizNorm_def, axialLowerGrad]
  simpa [sub_eq_add_neg] using
    congrArg Real.sqrt (horizNorm_axialGrad_sq (deriv f √(q.1 ^ 2 + q.2 ^ 2)) hq (-1))

/-- Every axially symmetric domain `axialDomain R₀ f` with `f` continuous on `[0, R₀]` is open. -/
lemma isOpen_axialDomain {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R₀)) :
    IsOpen (axialDomain R₀ f) := by
  let U : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 < R₀ ^ 2}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  rw [show axialDomain R₀ f = {p ∈ U | |p.2.2| < f √(p.1 ^ 2 + p.2.1 ^ 2)} from rfl,
    isOpen_iff_mem_nhds]
  rintro p ⟨hpU, hpz⟩
  have hsq : Continuous (fun q : ℝ × ℝ × ℝ ↦ √(q.1 ^ 2 + q.2.1 ^ 2)) := by fun_prop
  have hm : MapsTo (fun q : ℝ × ℝ × ℝ ↦ √(q.1 ^ 2 + q.2.1 ^ 2)) U (Icc 0 R₀) :=
    fun _ (hq : _ < R₀ ^ 2) ↦
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hq.le).trans_eq (Real.sqrt_sq hR₀.le)⟩
  have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f √(q.1 ^ 2 + q.2.1 ^ 2) - |q.2.2|) U :=
    (hf.comp hsq.continuousOn hm).sub
      (continuous_abs.comp (continuous_snd.comp continuous_snd)).continuousOn
  filter_upwards [hU.mem_nhds hpU,
    (hc.continuousAt (hU.mem_nhds hpU)).eventually (Ioi_mem_nhds (sub_pos.mpr hpz))] with q h1 h2
  exact ⟨h1, sub_pos.mp h2⟩

/-- Every axially symmetric domain `axialDomain R₀ f` with `f` continuous on `[0, R₀]` is
bounded. -/
lemma isBounded_axialDomain {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R₀)) :
    Bornology.IsBounded (axialDomain R₀ f) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max R₀ (max M 0), fun p hp ↦ ?_⟩
  have hf_le : f √(p.1 ^ 2 + p.2.1 ^ 2) ≤ max M 0 :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ ⟨Real.sqrt_nonneg _,
      (Real.sqrt_le_sqrt hp.1.le).trans_eq (Real.sqrt_sq hR₀.le)⟩)).trans (le_max_left M 0)
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  exact max_le ((abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2.1, hp.1]) hR₀.le).trans
      (le_max_left _ _))
    (max_le ((abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1, hp.1]) hR₀.le).trans
      (le_max_left _ _)) ((hp.2.le.trans hf_le).trans (le_max_right _ _)))

/-- Parabolic dilation of an axially symmetric domain scales the radius by `l` and the vertical
profile by `r ↦ l² f(r / l)`. -/
theorem axialDomain_symmDilation {l : ℝ} (hl : 0 < l) (R₀ : ℝ) (f : ℝ → ℝ) :
    symmDilation l '' axialDomain R₀ f = axialDomain (l * R₀) (fun r ↦ l ^ 2 * f (r / l)) := by
  ext ⟨x, y, z⟩; simp only [mem_image, mem_axialDomain_iff, symmDilation_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, b, c⟩, ⟨hab, hc⟩, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, hyz⟩; rcases Prod.mk.inj hyz with ⟨rfl, rfl⟩
    have hsq : (l * a) ^ 2 + (l * b) ^ 2 = l ^ 2 * (a ^ 2 + b ^ 2) := by ring
    refine ⟨by rw [hsq, mul_pow]; exact mul_lt_mul_of_pos_left hab (sq_pos_of_pos hl), ?_⟩
    rw [hsq, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le, mul_div_cancel_left₀ _ hl.ne',
      abs_mul, abs_of_pos (sq_pos_of_pos hl)]
    exact mul_lt_mul_of_pos_left hc (sq_pos_of_pos hl)
  · rintro ⟨hxy, hz⟩
    have hsq : (x / l) ^ 2 + (y / l) ^ 2 = (x ^ 2 + y ^ 2) / l ^ 2 := by ring
    refine ⟨(x / l, y / l, z / l ^ 2), ⟨?_, ?_⟩, by ext <;> dsimp only <;> field_simp [hl.ne']⟩
    · rw [hsq, div_lt_iff₀ (sq_pos_of_pos hl)]; nlinarith
    · rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hl.le, abs_div,
        abs_of_pos (sq_pos_of_pos hl), div_lt_iff₀ (sq_pos_of_pos hl)]; linarith

end AxialDomain

/-! ### 2. Fubini–Leibniz Divergence Identity on Axially Symmetric Domains -/

section DivergenceIdentity

private lemma polarCoord_symm_sq (r θ : ℝ) :
    (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
  simp only [polarCoord_symm_apply]; nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma polarCoord_symm_mem_disk_iff {R₀ r θ : ℝ} (hr0 : 0 < r) (hR₀ : 0 ≤ R₀) :
    polarCoord.symm (r, θ) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} ↔ r < R₀ := by
  change (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 < R₀ ^ 2 ↔ r < R₀
  rw [polarCoord_symm_sq]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma setIntegral_disk_polarCoord {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (g : ℝ × ℝ → ℝ) :
    ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}, g q ∂volume =
      ∫ p in Ioo 0 R₀ ×ˢ Ioo (-π) π, p.1 * g (polarCoord.symm p) ∂volume := by
  let D : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}
  let P : Set (ℝ × ℝ) := Ioo 0 R₀ ×ˢ Ioo (-π) π
  have hD : MeasurableSet D := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hP : MeasurableSet P := measurableSet_Ioo.prod measurableSet_Ioo
  rw [← integral_indicator hD, ← integral_comp_polarCoord_symm (D.indicator g),
    show ∫ p in P, p.1 * g (polarCoord.symm p) ∂volume =
      ∫ p in polarCoord.target, P.indicator (fun p ↦ p.1 * g (polarCoord.symm p)) p ∂volume by
      rw [setIntegral_indicator hP, polarCoord_target,
        inter_eq_right.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl)]]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun ⟨r, θ⟩ hrθ ↦ ?_
  dsimp only; by_cases hrR : r < R₀
  · rw [indicator_of_mem ((polarCoord_symm_mem_disk_iff hrθ.1 hR₀).mpr hrR),
      indicator_of_mem (show (r, θ) ∈ P from ⟨⟨hrθ.1, hrR⟩, hrθ.2⟩), smul_eq_mul]
  · rw [indicator_of_notMem (mt (polarCoord_symm_mem_disk_iff hrθ.1 hR₀).mp hrR), smul_zero,
      indicator_of_notMem (show (r, θ) ∉ P from fun h ↦ hrR h.1.2)]

private lemma integrableOn_polarCoord_symm_of_integrable {g : ℝ × ℝ → ℝ}
    (hg : Integrable g volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (polarCoord.symm p)) polarCoord.target volume := by
  have hqmp : QuasiMeasurePreserving polarCoord.symm
      (volume.restrict polarCoord.target) volume := by
    refine ⟨continuous_polarCoord_symm.measurable.aemeasurable,
      Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    have hlin := lintegral_comp_polarCoord_symm (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator hs, setLIntegral_const, one_mul, hs0] at hlin
    simp only [smul_eq_mul] at hlin
    have hnull := ae_iff.mp ((lintegral_eq_zero_iff
      ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1).mul
        ((measurable_const.indicator hs).comp continuous_polarCoord_symm.measurable))).mp hlin)
    rw [Measure.map_apply continuous_polarCoord_symm.measurable hs,
      Measure.restrict_apply (continuous_polarCoord_symm.measurable hs)]
    rw [Measure.restrict_apply₀' polarCoord.open_target.measurableSet.nullMeasurableSet] at hnull
    refine measure_mono_null (fun p hp ↦ ?_) hnull
    refine ⟨?_, hp.2⟩
    change ((fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) *
      (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∘ polarCoord.symm) p ≠ 0
    simp only [Pi.mul_apply, Function.comp_apply,
      indicator_of_mem (show polarCoord.symm p ∈ s from hp.1), mul_one]
    exact (ENNReal.ofReal_pos.mpr hp.2.1).ne'
  refine ⟨continuous_fst.aestronglyMeasurable.smul (hg.1.comp_quasiMeasurePreserving hqmp), ?_⟩
  rw [HasFiniteIntegral]
  refine (setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_).trans_lt
    ((lintegral_comp_polarCoord_symm (fun q ↦ ‖g q‖ₑ)).trans_lt hg.2)
  rw [eNorm_smul, Real.eNorm_eq_ofReal hp.1.le]; rfl

private lemma integrableOn_polar_rect_of_integrableOn_disk {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * g (polarCoord.symm p))
      (Ioo 0 R₀ ×ˢ Ioo (-π) π) volume := by
  have hD : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  refine ((integrableOn_polarCoord_symm_of_integrable
    ((integrable_indicator_iff hD).mpr hg)).mono_set
      (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl)).congr_fun (fun ⟨r, θ⟩ hp ↦ by
        dsimp only
        rw [indicator_of_mem ((polarCoord_symm_mem_disk_iff hp.1.1 hR₀).mpr hp.1.2), smul_eq_mul])
    (measurableSet_Ioo.prod measurableSet_Ioo)

private lemma tendsto_div_add_nat_zero (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + (k : ℝ) + 1)) atTop (𝓝 0) := by
  simpa [Nat.cast_add, add_assoc] using
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat k)).const_mul
      c).congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_add]; ring

private lemma volume_zero_planar_origin : volume {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 0} = 0 := by
  have heq : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 0} = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma puncturedDisk_ae_eq (R₀ : ℝ) :
    ({q : ℝ × ℝ | 0 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} : Set (ℝ × ℝ)) =ᵐ[volume]
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} := by
  filter_upwards [compl_mem_ae_iff.mpr volume_zero_planar_origin] with q hq
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_ne (by positivity) (Ne.symm hq), h⟩⟩

private lemma ae_restrict_disk_ne_zero (R₀ : ℝ) :
    ∀ᵐ q ∂volume.restrict {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}, q.1 ^ 2 + q.2 ^ 2 ≠ 0 :=
  ae_restrict_of_ae (by rw [ae_iff]; simpa only [not_ne_iff] using volume_zero_planar_origin)

private def axialPairing (f : ℝ → ℝ) (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  ((φ (q.1, q.2, f √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialUpperGrad f q).1 +
      (φ (q.1, q.2, f √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialUpperGrad f q).2) +
    ((φ (q.1, q.2, -f √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialLowerGrad f q).1 +
      (φ (q.1, q.2, -f √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialLowerGrad f q).2)

private lemma abs_axialPairing_le {f : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ p, horizNorm (φ p) ≤ 1) {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 ≠ 0) :
    |axialPairing f φ q| ≤
      2 * √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) := by
  have h1 := (abs_inner_le_horizNorm (φ (q.1, q.2, f √(q.1 ^ 2 + q.2 ^ 2)))
    (axialUpperGrad f q)).trans (mul_le_of_le_one_left (horizNorm_nonneg _) (hφ _))
  have h2 := (abs_inner_le_horizNorm (φ (q.1, q.2, -f √(q.1 ^ 2 + q.2 ^ 2)))
    (axialLowerGrad f q)).trans (mul_le_of_le_one_left (horizNorm_nonneg _) (hφ _))
  rw [horizNorm_axialUpperGrad hq] at h1; rw [horizNorm_axialLowerGrad hq] at h2
  dsimp only [axialPairing]; exact (abs_add_le _ _).trans (by linarith)

private lemma continuousOn_axialPairing {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀))
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContinuousOn (axialPairing f φ)
      {q : ℝ × ℝ | 0 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} := by
  let Dpos : Set (ℝ × ℝ) := {q | 0 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}
  have hr_c : ContinuousOn (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2)) Dpos := by fun_prop
  have hmr : MapsTo (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2)) Dpos (Ioo 0 R₀) :=
    fun q hq ↦ ⟨Real.sqrt_pos.mpr hq.1, (Real.sqrt_lt' hR₀).mpr hq.2⟩
  have hf_c := (hf_cont.mono Ioo_subset_Icc_self).comp hr_c hmr
  have hdf_q := (hf_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp hr_c hmr
  have hr_ne : ∀ q ∈ Dpos, √(q.1 ^ 2 + q.2 ^ 2) ≠ 0 := fun q hq ↦ (Real.sqrt_pos.mpr hq.1).ne'
  have hc1 := (contDiff_fst.comp hφ).continuous; have hc2 := (contDiff_snd.comp hφ).continuous
  have hup := ((hc1.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_snd.prodMk hf_c))).mul
      (((hdf_q.neg.mul continuousOn_fst).div hr_c hr_ne).sub (continuousOn_snd.div_const 2))).add
    ((hc2.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_snd.prodMk hf_c))).mul
      (((hdf_q.neg.mul continuousOn_snd).div hr_c hr_ne).add (continuousOn_fst.div_const 2)))
  have hlo := ((hc1.comp_continuousOn
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk hf_c.neg))).mul
      (((hdf_q.neg.mul continuousOn_fst).div hr_c hr_ne).add (continuousOn_snd.div_const 2))).add
    ((hc2.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_snd.prodMk hf_c.neg))).mul
      (((hdf_q.neg.mul continuousOn_snd).div hr_c hr_ne).sub (continuousOn_fst.div_const 2)))
  exact hup.add hlo

private lemma integrableOn_axialDom {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀))
    (hint_surf : IntegrableOn (fun r ↦ r * √((deriv f r) ^ 2 + r ^ 2 / 4)) (Ioo 0 R₀) volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦
      2 * √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4))
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} volume := by
  let D : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}
  let Dpos : Set (ℝ × ℝ) := {q | 0 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}
  have hsq_c : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hc_dom : ContinuousOn (fun q : ℝ × ℝ ↦
      2 * √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4)) Dpos :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      ((((hf_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp
        (by fun_prop : ContinuousOn (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2)) Dpos)
        fun q hq ↦ ⟨Real.sqrt_pos.mpr hq.1, (Real.sqrt_lt' hR₀).mpr hq.2⟩).pow 2).add
        (hsq_c.continuousOn.div_const 4)))
  refine ⟨by rw [← Measure.restrict_congr_set (puncturedDisk_ae_eq R₀)]
             exact hc_dom.aestronglyMeasurable (isOpen_Ioo.preimage hsq_c).measurableSet, ?_⟩
  rw [HasFiniteIntegral,
    ← lintegral_indicator (isOpen_lt hsq_c continuous_const).measurableSet,
    ← lintegral_comp_polarCoord_symm]
  let P : Set (ℝ × ℝ) := Ioo 0 R₀ ×ˢ Ioo (-π) π
  have hP_meas : MeasurableSet P := measurableSet_Ioo.prod measurableSet_Ioo
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
      (D.indicator fun q ↦ ‖2 * √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 +
        (q.1 ^ 2 + q.2 ^ 2) / 4)‖ₑ) (polarCoord.symm p))
      (P.indicator fun p : ℝ × ℝ ↦
        ENNReal.ofReal (2 * (p.1 * √((deriv f p.1) ^ 2 + p.1 ^ 2 / 4)))) polarCoord.target := by
    rintro ⟨r, θ⟩ hrθ; dsimp only; by_cases hrR : r < R₀
    · rw [indicator_of_mem ((polarCoord_symm_mem_disk_iff hrθ.1 hR₀.le).mpr hrR),
        indicator_of_mem (show (r, θ) ∈ P from ⟨⟨hrθ.1, hrR⟩, hrθ.2⟩), polarCoord_symm_sq,
        Real.sqrt_sq hrθ.1.le, Real.eNorm_eq_ofReal (by positivity), smul_eq_mul,
        ← ENNReal.ofReal_mul hrθ.1.le]; congr 1; ring
    · rw [indicator_of_notMem (mt (polarCoord_symm_mem_disk_iff hrθ.1 hR₀.le).mp hrR), smul_zero,
        indicator_of_notMem (show (r, θ) ∉ P from fun h ↦ hrR h.1.2)]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hP_meas, polarCoord_target,
    inter_eq_left.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl)]
  have hdomP : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * √((deriv f p.1) ^ 2 + p.1 ^ 2 / 4)) * 1)
      (volume.restrict P) := by
    rw [show P = Ioo 0 R₀ ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hint_surf.const_mul 2).mul_prod (integrableOn_const (C := (1 : ℝ)) (by simp))
  refine (setLIntegral_congr_fun hP_meas fun ⟨r, θ⟩ hrθ ↦ ?_).trans_lt hdomP.2
  have hr0 : 0 < r := hrθ.1.1; dsimp only; rw [Real.eNorm_eq_ofReal (by positivity), mul_one]

private lemma integrableOn_axialBoundaryPairing {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀))
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField univ φ)
    (hdomD_int : IntegrableOn (fun q : ℝ × ℝ ↦
      2 * √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4))
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} volume) :
    IntegrableOn (axialPairing f φ) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} volume := by
  have hsq_c : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  refine hdomD_int.mono' ?_ ((ae_restrict_disk_ne_zero R₀).mono fun q hq ↦ by
    rw [Real.norm_eq_abs]; exact abs_axialPairing_le hφ.2.2.2 hq)
  rw [← Measure.restrict_congr_set (puncturedDisk_ae_eq R₀)]
  exact (continuousOn_axialPairing hR₀ hf_cont hf_cd hφ.1).aestronglyMeasurable
    ((isOpen_lt continuous_const hsq_c).inter (isOpen_lt hsq_c continuous_const)).measurableSet

private lemma intervalIntegral_symm_eq_sub {G : ℝ → ℝ} (hG : Continuous G) (a : ℝ) :
    (∫ z in -a..a, G z) = (∫ z in (0 : ℝ)..a, G z) - ∫ z in (0 : ℝ)..-a, G z := by
  rw [sub_eq_add_neg, ← intervalIntegral.integral_symm, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _)
      (hG.intervalIntegrable _ _)]

private lemma tendsto_setIntegral_of_exhaustion {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {S_seq : ℕ → Set α} {g : α → ℝ} (hInt : IntegrableOn g S μ)
    (hMeas : ∀ n, MeasurableSet (S_seq n)) (hSub : ∀ n, S_seq n ⊆ S)
    (hExhaust : ∀ᵐ x ∂μ.restrict S, ∀ᶠ n in atTop, x ∈ S_seq n) :
    Tendsto (fun n ↦ ∫ x in S_seq n, g x ∂μ) atTop (𝓝 (∫ x in S, g x ∂μ)) := by
  have heq : ∀ n, ∫ x in S_seq n, g x ∂μ = ∫ x in S, (S_seq n).indicator g x ∂μ := fun n ↦ by
    rw [setIntegral_indicator (hMeas n), inter_eq_right.mpr (hSub n)]
  simp_rw [heq]
  exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun n ↦ hInt.aestronglyMeasurable.indicator (hMeas n)) hInt.norm
    (fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    (hExhaust.mono fun x hx ↦ tendsto_const_nhds.congr'
      (hx.mono fun n hn ↦ (indicator_of_mem hn g).symm))

private lemma hasDerivAt_intervalIntegral_symm {h : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b r : ℝ}
    (hh : ContDiff ℝ 1 h.uncurry) (hf : ContDiffOn ℝ 1 f (Ioo a b)) (hr : r ∈ Ioo a b) :
    HasDerivAt (fun s ↦ ∫ z in -f s..f s, h s z)
      ((∫ z in -f r..f r, deriv (fun s ↦ h s z) r) +
        deriv f r * (h r (f r) + h r (-f r))) r := by
  let H : ℝ → ℝ → ℝ := fun s y ↦ ∫ z in (0 : ℝ)..y, h s z
  have hH_cd : ContDiff ℝ 1 H.uncurry := by
    let g : (ℝ × ℝ) → ℝ → ℝ := fun q t ↦ q.2 * h q.1 (t * q.2)
    have hg : ContDiff ℝ 1 g.uncurry := (contDiff_snd.comp contDiff_fst).mul
      (hh.comp (by fun_prop : ContDiff ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ (x.1.1, x.2 * x.1.2))))
    rw [← (funext fun ⟨s, y⟩ ↦ by
      simpa [H, g, mul_zero, one_mul, smul_eq_mul] using
        intervalIntegral.smul_integral_comp_mul_right (fun z ↦ h s z) y (a := 0) (b := 1) :
      (fun q : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, g q t) = H.uncurry)]
    exact contDiffOn_univ.mp (hg.contDiffOn.parametric_intervalIntegral isOpen_univ)
  let ds : ℝ → ℝ → ℝ := fun s z ↦ fderiv ℝ h.uncurry (s, z) (1, 0)
  have hds_cont : Continuous ds.uncurry :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds_has : ∀ s z, HasDerivAt (fun u ↦ h u z) (ds s z) s := fun s z ↦
    ((hh.differentiable one_ne_zero (s, z)).hasFDerivAt).comp_hasDerivAt_of_eq s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z)) rfl
  have hH_s : ∀ y, HasDerivAt (fun s ↦ H s y) (∫ z in (0 : ℝ)..y, deriv (fun s ↦ h s z) r) r :=
    fun y ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
        hds_cont.continuousOn
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := h) (F' := ds) (x₀ := r) (s := Icc (r - 1) (r + 1)) (a := 0) (b := y)
        (bound := fun _ ↦ M) (μ := volume) (Icc_mem_nhds (by linarith) (by linarith))
        (Eventually.of_forall fun s ↦ (hh.continuous.comp (.prodMk_right s)).aestronglyMeasurable)
        ((hh.continuous.comp (.prodMk_right r)).intervalIntegrable 0 y)
        (hds_cont.comp (.prodMk_right r)).aestronglyMeasurable
        (Eventually.of_forall fun z hz s hs ↦ hM (s, z) ⟨hs, Set.uIoc_subset_uIcc hz⟩)
        intervalIntegrable_const (Eventually.of_forall fun z _ s _ ↦ hds_has s z)).2.congr_deriv
          (intervalIntegral.integral_congr fun z _ ↦ (hds_has r z).deriv.symm)
  have hp1 : ∀ y, HasFDerivAt H.uncurry
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (∫ z in (0 : ℝ)..y, deriv (fun s ↦ h s z) r)).coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (h r y))) (r, y) := fun y ↦ by
    have hd := (hH_cd.differentiable one_ne_zero (r, y)).hasFDerivAt
    have hd1 := hd.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))
    have hd2 := hd.comp_hasDerivAt y ((hasDerivAt_const y r).prodMk (hasDerivAt_id y))
    have hc : Continuous (h r) := hh.continuous.comp (.prodMk_right r)
    have hHy := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
      (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
    rw [show (u, v) = u • (1, (0 : ℝ)) + v • ((0 : ℝ), 1) by ext <;> simp,
      map_add, map_smul, map_smul, hd1.unique (hH_s y), hd2.unique hHy]; simp
  have hdf : HasDerivAt f (deriv f r) r :=
    ((hf.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
  rw [show (fun s ↦ ∫ z in -f s..f s, h s z) = fun s ↦ H s (f s) - H s (-f s) from
    funext fun s ↦ intervalIntegral_symm_eq_sub (hh.continuous.comp (.prodMk_right s)) (f s)]
  refine (((hp1 (f r)).comp_hasDerivAt r ((hasDerivAt_id r).prodMk hdf)).sub
    ((hp1 (-f r)).comp_hasDerivAt r ((hasDerivAt_id r).prodMk hdf.fun_neg))).congr_deriv ?_
  have hadj := intervalIntegral_symm_eq_sub ((hds_cont.comp (.prodMk_right r)).congr
    fun z ↦ (hds_has r z).deriv.symm) (f r)
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]; linarith

private def axialGRad (f : ℝ → ℝ) (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) : ℝ :=
  r * ∫ z in -f r..f r,
    Real.cos θ * (φ (r * Real.cos θ, r * Real.sin θ, z)).1 +
      Real.sin θ * (φ (r * Real.cos θ, r * Real.sin θ, z)).2

private def axialGAng (f : ℝ → ℝ) (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) : ℝ :=
  ∫ z in -f r..f r,
    -Real.sin θ * (φ (r * Real.cos θ, r * Real.sin θ, z)).1 +
      Real.cos θ * (φ (r * Real.cos θ, r * Real.sin θ, z)).2

private def axialDAng (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  let pt := (p.1 * Real.cos p.2, p.1 * Real.sin p.2, z)
  (-Real.cos p.2 * (φ pt).1 - Real.sin p.2 * (φ pt).2) +
    (-Real.sin p.2) * (-p.1 * Real.sin p.2 * fderiv ℝ (fun q ↦ (φ q).1) pt (1, 0, 0) +
      p.1 * Real.cos p.2 * fderiv ℝ (fun q ↦ (φ q).1) pt (0, 1, 0)) +
    Real.cos p.2 * (-p.1 * Real.sin p.2 * fderiv ℝ (fun q ↦ (φ q).2) pt (1, 0, 0) +
      p.1 * Real.cos p.2 * fderiv ℝ (fun q ↦ (φ q).2) pt (0, 1, 0))

private def axialDRad (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  let pt := (p.1 * Real.cos p.2, p.1 * Real.sin p.2, z)
  Real.cos p.2 * (Real.cos p.2 * fderiv ℝ (fun q ↦ (φ q).1) pt (1, 0, 0) +
      Real.sin p.2 * fderiv ℝ (fun q ↦ (φ q).1) pt (0, 1, 0)) +
    Real.sin p.2 * (Real.cos p.2 * fderiv ℝ (fun q ↦ (φ q).2) pt (1, 0, 0) +
      Real.sin p.2 * fderiv ℝ (fun q ↦ (φ q).2) pt (0, 1, 0))

private lemma continuous_axialDAng_and_DRad {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (axialDAng φ).uncurry ∧ Continuous (axialDRad φ).uncurry := by
  have hpt : Continuous (fun x : (ℝ × ℝ) × ℝ ↦
      (x.1.1 * Real.cos x.1.2, x.1.1 * Real.sin x.1.2, x.2)) := by fun_prop
  have h1 : Continuous (fun x : (ℝ × ℝ) × ℝ ↦
      fderiv ℝ (fun q ↦ (φ q).1) (x.1.1 * Real.cos x.1.2, x.1.1 * Real.sin x.1.2, x.2)) :=
    ((contDiff_fst.comp hφ).continuous_fderiv one_ne_zero).comp hpt
  have h2 : Continuous (fun x : (ℝ × ℝ) × ℝ ↦
      fderiv ℝ (fun q ↦ (φ q).2) (x.1.1 * Real.cos x.1.2, x.1.1 * Real.sin x.1.2, x.2)) :=
    ((contDiff_snd.comp hφ).continuous_fderiv one_ne_zero).comp hpt
  have hp1 : Continuous (fun x : (ℝ × ℝ) × ℝ ↦
      (φ (x.1.1 * Real.cos x.1.2, x.1.1 * Real.sin x.1.2, x.2)).1) :=
    (contDiff_fst.comp hφ).continuous.comp hpt
  have hp2 : Continuous (fun x : (ℝ × ℝ) × ℝ ↦
      (φ (x.1.1 * Real.cos x.1.2, x.1.1 * Real.sin x.1.2, x.2)).2) :=
    (contDiff_snd.comp hφ).continuous.comp hpt
  have hc1x := h1.clm_apply (continuous_const (y := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))
  have hc1y := h1.clm_apply (continuous_const (y := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))
  have hc2x := h2.clm_apply (continuous_const (y := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))
  have hc2y := h2.clm_apply (continuous_const (y := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))
  exact ⟨by have hA : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ axialDAng φ x.1 x.2) := by
              unfold axialDAng; fun_prop
            exact hA,
         by have hR : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ axialDRad φ x.1 x.2) := by
              unfold axialDRad; fun_prop
            exact hR⟩

private lemma hasDerivAt_axialGAng (f : ℝ → ℝ) {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : ContDiff ℝ 1 φ) (r θ : ℝ) :
    HasDerivAt (fun α ↦ axialGAng f φ r α) (∫ z in -f r..f r, axialDAng φ (r, θ) z) θ := by
  have hφ1 : ContDiff ℝ 1 (fun q ↦ (φ q).1) := contDiff_fst.comp hφ
  have hφ2 : ContDiff ℝ 1 (fun q ↦ (φ q).2) := contDiff_snd.comp hφ
  let hA : ℝ → ℝ → ℝ := fun α z ↦ -Real.sin α * (φ (r * Real.cos α, r * Real.sin α, z)).1 +
    Real.cos α * (φ (r * Real.cos α, r * Real.sin α, z)).2
  have hm_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (r * Real.cos q.1, r * Real.sin q.1, q.2)) := by
    fun_prop
  have hhA_cd : ContDiff ℝ 1 hA.uncurry :=
    (((Real.contDiff_sin.comp contDiff_fst).neg).mul (hφ1.comp hm_cd)).add
      ((Real.contDiff_cos.comp contDiff_fst).mul (hφ2.comp hm_cd))
  refine (hasDerivAt_intervalIntegral_symm hhA_cd (contDiffOn_const (c := f r))
    (show θ ∈ Ioo (θ - 1) (θ + 1) from ⟨by linarith, by linarith⟩)).congr_deriv ?_
  simp only [deriv_const, zero_mul, add_zero]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  have hm : HasDerivAt (fun u ↦ (r * Real.cos u, r * Real.sin u, z))
      (-r * Real.sin θ, r * Real.cos θ, 0) θ :=
    (((Real.hasDerivAt_cos θ).const_mul r).congr_deriv (by ring)).prodMk
      (((Real.hasDerivAt_sin θ).const_mul r).prodMk (hasDerivAt_const θ z))
  have hsum : HasDerivAt (fun s ↦ hA s z) _ θ := (((Real.hasDerivAt_sin θ).neg.mul
    ((hφ1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq θ hm rfl)).add
    ((Real.hasDerivAt_cos θ).mul
      ((hφ2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq θ hm rfl)))
  rw [hsum.deriv, show (-r * Real.sin θ, r * Real.cos θ, (0 : ℝ)) =
      (-r * Real.sin θ) • (1, 0, 0) + (r * Real.cos θ) • (0, 1, 0) by ext <;> simp,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, Function.comp_apply, Pi.neg_apply, axialDAng]; ring

private lemma hasDerivAt_axialGRad {R₀ : ℝ} {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀))
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 1 φ) {r : ℝ} (hr : r ∈ Ioo 0 R₀) (θ : ℝ) :
    HasDerivAt (fun s ↦ axialGRad f φ s θ)
      ((∫ z in -f r..f r, Real.cos θ * (φ (r * Real.cos θ, r * Real.sin θ, z)).1 +
          Real.sin θ * (φ (r * Real.cos θ, r * Real.sin θ, z)).2) +
        r * ((∫ z in -f r..f r, axialDRad φ (r, θ) z) +
          deriv f r * ((Real.cos θ * (φ (r * Real.cos θ, r * Real.sin θ, f r)).1 +
              Real.sin θ * (φ (r * Real.cos θ, r * Real.sin θ, f r)).2) +
            (Real.cos θ * (φ (r * Real.cos θ, r * Real.sin θ, -f r)).1 +
              Real.sin θ * (φ (r * Real.cos θ, r * Real.sin θ, -f r)).2)))) r := by
  have hφ1 : ContDiff ℝ 1 (fun q ↦ (φ q).1) := contDiff_fst.comp hφ
  have hφ2 : ContDiff ℝ 1 (fun q ↦ (φ q).2) := contDiff_snd.comp hφ
  let hR : ℝ → ℝ → ℝ := fun s z ↦ Real.cos θ * (φ (s * Real.cos θ, s * Real.sin θ, z)).1 +
    Real.sin θ * (φ (s * Real.cos θ, s * Real.sin θ, z)).2
  have hm_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 * Real.cos θ, q.1 * Real.sin θ, q.2)) := by
    fun_prop
  have hhR_cd : ContDiff ℝ 1 hR.uncurry :=
    (contDiff_const.mul (hφ1.comp hm_cd)).add (contDiff_const.mul (hφ2.comp hm_cd))
  refine ((hasDerivAt_id r).mul (hasDerivAt_intervalIntegral_symm hhR_cd hf_cd hr)).congr_deriv ?_
  simp only [one_mul, id_eq]; congr 2; congr 1
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  have hm : HasDerivAt (fun s ↦ (s * Real.cos θ, s * Real.sin θ, z))
      (Real.cos θ, Real.sin θ, 0) r :=
    ((hasDerivAt_id r).mul_const _ |>.congr_deriv (one_mul _)).prodMk
      (((hasDerivAt_id r).mul_const _ |>.congr_deriv (one_mul _)).prodMk (hasDerivAt_const r z))
  have hsum : HasDerivAt (fun s ↦ hR s z) _ r :=
    (((hφ1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq r hm rfl).const_mul
      (Real.cos θ)).add (((hφ2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq r
        hm rfl).const_mul (Real.sin θ))
  rw [hsum.deriv, show (Real.cos θ, Real.sin θ, (0 : ℝ)) =
      Real.cos θ • (1, 0, 0) + Real.sin θ • (0, 1, 0) by ext <;> simp,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, axialDRad]

private lemma axial_polar_pointwise_identity {R₀ : ℝ} {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀)) {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 1 φ)
    {r : ℝ} (hr : r ∈ Ioo 0 R₀) (θ : ℝ) :
    r * (∫ z in -f r..f r, horizDiv φ (r * Real.cos θ, r * Real.sin θ, z)) =
      deriv (fun s ↦ axialGRad f φ s θ) r + deriv (fun α ↦ axialGAng f φ r α) θ +
        r * axialPairing f φ (polarCoord.symm (r, θ)) := by
  let pPt : ℝ → ℝ × ℝ × ℝ := fun z ↦ (r * Real.cos θ, r * Real.sin θ, z)
  have hpPt : Continuous pPt := by fun_prop
  have hφ1 := contDiff_fst.comp hφ; have hφ2 := contDiff_snd.comp hφ
  have hc_d1x : Continuous (fun z ↦ fderiv ℝ (fun q ↦ (φ q).1) (pPt z) (1, 0, 0)) :=
    ((hφ1.continuous_fderiv one_ne_zero).comp hpPt).clm_apply continuous_const
  have hc_d2y : Continuous (fun z ↦ fderiv ℝ (fun q ↦ (φ q).2) (pPt z) (0, 1, 0)) :=
    ((hφ2.continuous_fderiv one_ne_zero).comp hpPt).clm_apply continuous_const
  have hcd3 : ContDiff ℝ 1 (fun q ↦ (horizLift φ q).2.2) := by
    rw [show (fun q ↦ (horizLift φ q).2.2) =
      fun q ↦ (φ q).1 * (-q.2.1 / 2) + (φ q).2 * (q.1 / 2) from funext (horizLift_snd_snd φ)]
    exact (hφ1.mul (by fun_prop)).add (hφ2.mul (by fun_prop))
  have hcd_hl : ContDiff ℝ 1 (fun w ↦ (horizLift φ (pPt w)).2.2) := hcd3.comp (by fun_prop)
  have hdiv_eq : ∀ z, horizDiv φ (pPt z) =
      (fderiv ℝ (fun q ↦ (φ q).1) (pPt z) (1, 0, 0) +
        fderiv ℝ (fun q ↦ (φ q).2) (pPt z) (0, 1, 0)) +
        deriv (fun w ↦ (horizLift φ (pPt w)).2.2) z := fun z ↦ by
    have hd_pt : HasDerivAt pPt (0, 0, 1) z :=
      (hasDerivAt_const z (r * Real.cos θ)).prodMk
        ((hasDerivAt_const z (r * Real.sin θ)).prodMk (hasDerivAt_id' z))
    have hd3 := ((hcd3.differentiable one_ne_zero (pPt z)).hasFDerivAt).comp_hasDerivAt_of_eq
      z hd_pt rfl
    have hd3' : deriv (fun w ↦ (horizLift φ (pPt w)).2.2) z =
        fderiv ℝ (fun q ↦ (horizLift φ q).2.2) (pPt z) (0, 0, 1) := hd3.deriv
    rw [horizDiv_eq_eucDiv_horizLift (hφ.differentiable one_ne_zero _), eucDiv_def, hd3']
    simp only [horizLift_fst, horizLift_snd_fst]
  have hint_split : ∫ z in -f r..f r, horizDiv φ (pPt z) =
      (∫ z in -f r..f r, fderiv ℝ (fun q ↦ (φ q).1) (pPt z) (1, 0, 0) +
        fderiv ℝ (fun q ↦ (φ q).2) (pPt z) (0, 1, 0)) +
        ((horizLift φ (pPt (f r))).2.2 - (horizLift φ (pPt (-f r))).2.2) := by
    simp_rw [hdiv_eq]
    rw [intervalIntegral.integral_add (f := fun z ↦ fderiv ℝ (fun q ↦ (φ q).1) (pPt z) (1, 0, 0) +
        fderiv ℝ (fun q ↦ (φ q).2) (pPt z) (0, 1, 0))
        ((hc_d1x.add hc_d2y).intervalIntegrable _ _)
        ((hcd_hl.continuous_deriv le_rfl).intervalIntegrable _ _),
      intervalIntegral.integral_deriv_eq_sub (fun z _ ↦ hcd_hl.differentiable one_ne_zero z)
        ((hcd_hl.continuous_deriv le_rfl).intervalIntegrable _ _)]
  rw [hint_split, (hasDerivAt_axialGRad hf_cd hφ hr θ).deriv, (hasDerivAt_axialGAng f hφ r θ).deriv]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hrhs_eval : r * axialPairing f φ (polarCoord.symm (r, θ)) =
      -r * deriv f r * ((Real.cos θ * (φ (pPt (f r))).1 + Real.sin θ * (φ (pPt (f r))).2) +
        (Real.cos θ * (φ (pPt (-f r))).1 + Real.sin θ * (φ (pPt (-f r))).2)) +
        r * ((horizLift φ (pPt (f r))).2.2 - (horizLift φ (pPt (-f r))).2.2) := by
    dsimp only [axialPairing, axialUpperGrad, axialLowerGrad, pPt]
    simp only [polarCoord_symm_apply, hsq, Real.sqrt_sq hr.1.le, horizLift_snd_snd]
    field_simp [hr.1.ne']; ring
  rw [hrhs_eval]
  have hi_hR : IntervalIntegrable (fun z ↦ Real.cos θ * (φ (pPt z)).1 +
      Real.sin θ * (φ (pPt z)).2) volume (-f r) (f r) :=
    ((continuous_const.mul (hφ1.continuous.comp hpPt)).add
      (continuous_const.mul (hφ2.continuous.comp hpPt))).intervalIntegrable _ _
  have hc_both := continuous_axialDAng_and_DRad hφ
  have hi_dsR : IntervalIntegrable (fun z ↦ axialDRad φ (r, θ) z) volume (-f r) (f r) :=
    (hc_both.2.comp (Continuous.prodMk_right (r, θ))).intervalIntegrable (-f r) (f r)
  have hi_dsA : IntervalIntegrable (fun z ↦ axialDAng φ (r, θ) z) volume (-f r) (f r) :=
    (hc_both.1.comp (Continuous.prodMk_right (r, θ))).intervalIntegrable (-f r) (f r)
  have hint_comb : (∫ z in -f r..f r, Real.cos θ * (φ (pPt z)).1 + Real.sin θ * (φ (pPt z)).2) +
      r * (∫ z in -f r..f r, axialDRad φ (r, θ) z) + (∫ z in -f r..f r, axialDAng φ (r, θ) z) =
      r * ∫ z in -f r..f r, fderiv ℝ (fun q ↦ (φ q).1) (pPt z) (1, 0, 0) +
        fderiv ℝ (fun q ↦ (φ q).2) (pPt z) (0, 1, 0) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi_hR (hi_dsR.const_mul r),
      ← intervalIntegral.integral_add (hi_hR.add (hi_dsR.const_mul r)) hi_dsA]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp only [axialDRad, axialDAng, pPt]
    linear_combination r * (fderiv ℝ (fun q ↦ (φ q).1) (pPt z) (1, 0, 0) +
      fderiv ℝ (fun q ↦ (φ q).2) (pPt z) (0, 1, 0)) * Real.sin_sq_add_cos_sq θ
  dsimp only [pPt] at hint_comb; linarith [hint_comb]

private lemma continuousOn_param_symm_integral {S : Set (ℝ × ℝ)} {f : ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) S)
    {G : (ℝ × ℝ) → ℝ → ℝ} (hG : Continuous G.uncurry) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in -f p.1..f p.1, G p z) S := by
  have hp1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ∫ z in (0 : ℝ)..q.2, G q.1 z ∂volume) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : (ℝ × ℝ) × ℝ) (z : ℝ) ↦ G q.1 z)
      (hG.comp (by fun_prop : Continuous fun x : ((ℝ × ℝ) × ℝ) × ℝ ↦ (x.1.1, x.2))) continuous_snd
  refine ((hp1.comp_continuousOn (continuousOn_id.prodMk hf)).sub
    (hp1.comp_continuousOn (continuousOn_id.prodMk hf.neg))).congr fun p _ ↦
    intervalIntegral_symm_eq_sub (hG.comp (Continuous.prodMk_right p)) (f p.1)

private lemma tendsto_integral_axialGRad_zero {R₀ r₀ : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_pos : ∀ r ∈ Ico 0 R₀, 0 < f r) (hf_R₀ : f R₀ = 0)
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : ∀ p, horizNorm (φ p) ≤ 1) (hr₀ : r₀ ∈ Icc 0 R₀)
    {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc 0 R₀) (hut : Tendsto u atTop (𝓝 r₀)) (hr₀0 : r₀ * f r₀ = 0) :
    Tendsto (fun n ↦ ∫ θ in (-π)..π, axialGRad f φ (u n) θ) atTop (𝓝 0) := by
  have hfu_tend : Tendsto (fun n ↦ 4 * π * u n * f (u n)) atTop (𝓝 0) := by
    have hmul := (hut.const_mul (4 * π)).mul ((hf_cont r₀ hr₀).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hut, Eventually.of_forall hu⟩))
    rwa [show 4 * π * r₀ * f r₀ = 4 * π * (r₀ * f r₀) by ring, hr₀0, mul_zero] at hmul
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hfu_tend (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  set r := u n; have hr := hu n
  have hf_nn : 0 ≤ f r := (eq_or_lt_of_le hr.2).elim
    (fun heq ↦ by change 0 ≤ f (u n); rw [heq, hf_R₀]) (fun hlt ↦ (hf_pos r ⟨hr.1, hlt⟩).le)
  have hg_pt : ∀ θ, ‖axialGRad f φ r θ‖ ≤ 2 * r * f r := fun θ ↦ by
    rw [Real.norm_eq_abs]; dsimp [axialGRad]; rw [abs_mul, abs_of_nonneg hr.1]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := -f r) (b := f r) (C := 1)
      (f := fun z ↦ Real.cos θ * (φ (r * Real.cos θ, r * Real.sin θ, z)).1 +
        Real.sin θ * (φ (r * Real.cos θ, r * Real.sin θ, z)).2) fun z _ ↦ by
      rw [Real.norm_eq_abs]
      have hcs := (abs_inner_le_horizNorm (Real.cos θ, Real.sin θ)
        (φ (r * Real.cos θ, r * Real.sin θ, z))).trans
        (mul_le_of_le_one_right (horizNorm_nonneg _) (hφ _))
      rwa [horizNorm_def, Real.cos_sq_add_sin_sq θ, Real.sqrt_one] at hcs
    rw [Real.norm_eq_abs, show |f r - -f r| = 2 * f r by
      rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]] at hi
    nlinarith [hr.1]
  have hi2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := 2 * r * f r) (f := fun θ ↦ axialGRad f φ r θ) fun θ _ ↦ hg_pt θ
  rw [show |π - -π| = 2 * π by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]] at hi2
  linarith

private lemma axial_rect_boundary_diff {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀))
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField univ φ)
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hbR : b < R₀) :
    (∫ p in Ioo a b ×ˢ Ioo (-π) π,
      p.1 * (∫ z in -f √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)..
        f √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2),
        horizDiv φ ((polarCoord.symm p).1, (polarCoord.symm p).2, z))) -
      (∫ p in Ioo a b ×ˢ Ioo (-π) π, p.1 * axialPairing f φ (polarCoord.symm p)) =
      (∫ θ in (-π)..π, axialGRad f φ b θ) - (∫ θ in (-π)..π, axialGRad f φ a θ) := by
  let lhsFn : ℝ × ℝ → ℝ := fun q ↦
    ∫ z in -f √(q.1 ^ 2 + q.2 ^ 2)..f √(q.1 ^ 2 + q.2 ^ 2), horizDiv φ (q.1, q.2, z)
  let U : Set (ℝ × ℝ) := Ioo 0 R₀ ×ˢ univ
  have hf_U : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) U :=
    (hf_cont.mono Ioo_subset_Icc_self).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hc_lhs : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * lhsFn (polarCoord.symm p)) U :=
    (continuous_fst.continuousOn.mul (continuousOn_param_symm_integral hf_U
      (G := fun p z ↦ horizDiv φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2, z))
      (hφ.continuous_horizDiv.comp (by fun_prop)))).congr fun ⟨r, θ⟩ hrθ ↦ by
        dsimp only [lhsFn]; rw [polarCoord_symm_sq, Real.sqrt_sq hrθ.1.1.le]; rfl
  have hc_rhs : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * axialPairing f φ (polarCoord.symm p)) U :=
    continuous_fst.continuousOn.mul ((continuousOn_axialPairing hR₀ hf_cont hf_cd hφ.1).comp
      continuous_polarCoord_symm.continuousOn fun ⟨r, θ⟩ hrθ ↦ by
        change 0 < _ ∧ _ < R₀ ^ 2; rw [polarCoord_symm_sq]
        exact ⟨sq_pos_of_pos hrθ.1.1, by nlinarith [hrθ.1.1, hrθ.1.2]⟩)
  have hc_dAng : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun α ↦ axialGAng f φ p.1 α) p.2) U :=
    (continuousOn_param_symm_integral hf_U (continuous_axialDAng_and_DRad hφ.1).1).congr
      fun ⟨r, θ⟩ _ ↦ (hasDerivAt_axialGAng f hφ.1 r θ).deriv
  have hpt : ∀ r ∈ Ioo 0 R₀, ∀ θ : ℝ, r * lhsFn (polarCoord.symm (r, θ)) =
      deriv (fun s ↦ axialGRad f φ s θ) r + deriv (fun α ↦ axialGAng f φ r α) θ +
        r * axialPairing f φ (polarCoord.symm (r, θ)) := fun r hr θ ↦ by
    rw [show lhsFn (polarCoord.symm (r, θ)) =
        ∫ z in -f r..f r, horizDiv φ (r * Real.cos θ, r * Real.sin θ, z) by
      dsimp only [lhsFn]; rw [polarCoord_symm_sq, Real.sqrt_sq hr.1.le]; rfl]
    exact axial_polar_pointwise_identity hf_cd hφ.1 hr θ
  have hc_dRad : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ axialGRad f φ s p.2) p.1) U :=
    ((hc_lhs.sub hc_dAng).sub hc_rhs).congr fun ⟨r, θ⟩ hrθ ↦ by
      dsimp only [Pi.sub_apply]; linarith [hpt r hrθ.1 θ]
  have hc_gRad : ContinuousOn (fun p : ℝ × ℝ ↦ axialGRad f φ p.1 p.2) (Icc 0 R₀ ×ˢ univ) := by
    have hp_c : Continuous (fun x : (ℝ × ℝ) × ℝ ↦
        (x.1.1 * Real.cos x.1.2, x.1.1 * Real.sin x.1.2, x.2)) := by fun_prop
    have hc1 := (contDiff_fst.comp hφ.1).continuous.comp hp_c
    have hc2 := (contDiff_snd.comp hφ.1).continuous.comp hp_c
    exact continuous_fst.continuousOn.mul (continuousOn_param_symm_integral
      (S := Icc 0 R₀ ×ˢ univ) (hf_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1))
      (G := fun p z ↦ Real.cos p.2 * (φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2, z)).1 +
        Real.sin p.2 * (φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2, z)).2) (by fun_prop))
  have hK_sub : Icc a b ×ˢ Icc (-π) π ⊆ U := Set.prod_mono (Icc_subset_Ioo ha0 hbR) (subset_univ _)
  have hK0 : Ioo a b ×ˢ Ioo (-π) π ⊆ Icc a b ×ˢ Icc (-π) π :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hKc : IsCompact (Icc a b ×ˢ Icc (-π) π : Set (ℝ × ℝ)) :=
    isCompact_Icc.prod (isCompact_Icc (a := -π) (b := π))
  have hi_dRadK := ((hc_dRad.mono hK_sub).integrableOn_compact (μ := volume) hKc).mono_set hK0
  have hi_dAngK := ((hc_dAng.mono hK_sub).integrableOn_compact (μ := volume) hKc).mono_set hK0
  rw [← integral_sub (((hc_lhs.mono hK_sub).integrableOn_compact (μ := volume) hKc).mono_set hK0)
      (((hc_rhs.mono hK_sub).integrableOn_compact (μ := volume) hKc).mono_set hK0),
    show ∫ p in Ioo a b ×ˢ Ioo (-π) π,
        (p.1 * lhsFn (polarCoord.symm p) - p.1 * axialPairing f φ (polarCoord.symm p)) =
      (∫ p in Ioo a b ×ˢ Ioo (-π) π, deriv (fun s ↦ axialGRad f φ s p.2) p.1) +
        ∫ p in Ioo a b ×ˢ Ioo (-π) π, deriv (fun α ↦ axialGAng f φ p.1 α) p.2 by
      rw [← integral_add hi_dRadK hi_dAngK]
      exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        fun ⟨r, θ⟩ hrθ ↦ by linarith [hpt r ⟨ha0.trans hrθ.1.1, hrθ.1.2.trans hbR⟩ θ]]
  have h_ang0 : ∫ p in Ioo a b ×ˢ Ioo (-π) π, deriv (fun α ↦ axialGAng f φ p.1 α) p.2 = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
      intervalIntegral.integral_deriv_eq_sub
        (fun θ _ ↦ (hasDerivAt_axialGAng f hφ.1 r θ).differentiableAt)
        ((hc_dAng.comp (Continuous.prodMk_right r).continuousOn
          (fun _ _ ↦ ⟨⟨ha0.trans hr.1, hr.2.trans hbR⟩, trivial⟩)).intervalIntegrable)]
    dsimp [axialGAng]; simp [Real.sin_neg, Real.cos_neg]
  have h_rad : ∫ p in Ioo a b ×ˢ Ioo (-π) π, deriv (fun s ↦ axialGRad f φ s p.2) p.1 =
      (∫ θ in (-π)..π, axialGRad f φ b θ) - (∫ θ in (-π)..π, axialGRad f φ a θ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]),
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans (intervalIntegral.integral_sub
      ((hc_gRad.comp (Continuous.prodMk_right b).continuousOn
        (fun _ _ ↦ ⟨⟨(ha0.trans_le hab).le, hbR.le⟩, trivial⟩)).intervalIntegrable)
      ((hc_gRad.comp (Continuous.prodMk_right a).continuousOn
        (fun _ _ ↦ ⟨⟨ha0.le, (hab.trans_lt hbR).le⟩, trivial⟩)).intervalIntegrable))
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_deriv_eq_sub (f := fun s ↦ axialGRad f φ s θ)
      (fun s hs ↦ by
        rw [uIcc_of_le hab] at hs
        exact (hasDerivAt_axialGRad hf_cd hφ.1 ⟨ha0.trans_le hs.1, hs.2.trans_lt hbR⟩
          θ).differentiableAt)
      ((hc_dRad.comp (Continuous.prodMk_left θ).continuousOn (fun s hs ↦ by
        rw [uIcc_of_le hab] at hs
        exact ⟨⟨ha0.trans_le hs.1, hs.2.trans_lt hbR⟩, trivial⟩)).intervalIntegrable)
  rw [h_ang0, add_zero, h_rad]

/-- **Fubini–Leibniz divergence identity on an axially symmetric domain**: for every `C¹`
compactly supported horizontal test field `φ`, the volume integral of `div_ℍ φ` over
`axialDomain R₀ f` equals the planar integral of the boundary pairing with `axialUpperGrad f`
and `axialLowerGrad f`. -/
theorem integral_horizDiv_axialDomain {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_pos : ∀ r ∈ Ico 0 R₀, 0 < f r) (hf_R₀ : f R₀ = 0)
    (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀))
    (hint_surf : IntegrableOn (fun r ↦ r * √((deriv f r) ^ 2 + r ^ 2 / 4)) (Ioo 0 R₀) volume)
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField univ φ) :
    ∫ p in axialDomain R₀ f, horizDiv φ p ∂volume =
      ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2},
        (((φ (q.1, q.2, f √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialUpperGrad f q).1 +
            (φ (q.1, q.2, f √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialUpperGrad f q).2) +
          ((φ (q.1, q.2, -f √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialLowerGrad f q).1 +
            (φ (q.1, q.2, -f √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialLowerGrad f q).2)) ∂volume := by
  change ∫ p in axialDomain R₀ f, horizDiv φ p ∂volume =
    ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}, axialPairing f φ q ∂volume
  let B := axialDomain R₀ f; have hB_open : IsOpen B := isOpen_axialDomain hR₀ hf_cont
  let e : (ℝ × ℝ × ℝ) ≃ᵐ ((ℝ × ℝ) × ℝ) := MeasurableEquiv.prodAssoc.symm
  have he_mp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_prodAssoc.symm
  let D : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}
  have hD_open : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  let lhsFn : ℝ × ℝ → ℝ := fun q ↦
    ∫ z in -f √(q.1 ^ 2 + q.2 ^ 2)..f √(q.1 ^ 2 + q.2 ^ 2), horizDiv φ (q.1, q.2, z)
  have hiB : Integrable (fun w : (ℝ × ℝ) × ℝ ↦ B.indicator (horizDiv φ) (e.symm w)) volume :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (hφ.integrable_horizDiv.indicator hB_open.measurableSet)
  have hslice_eq : ∀ q : ℝ × ℝ,
      ∫ z, B.indicator (horizDiv φ) (e.symm (q, z)) = D.indicator lhsFn q := fun q ↦ by
    by_cases hq : q ∈ D
    · simp only [indicator_of_mem hq, lhsFn]
      have hpos_f := hf_pos _ ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' hR₀).mpr hq⟩
      have hslice : (fun z ↦ B.indicator (horizDiv φ) (e.symm (q, z))) =
          (Ioo (-f √(q.1 ^ 2 + q.2 ^ 2)) (f √(q.1 ^ 2 + q.2 ^ 2))).indicator
            (fun z ↦ horizDiv φ (q.1, q.2, z)) := funext fun z ↦ by
        have hmem : e.symm (q, z) ∈ B ↔ |z| < f √(q.1 ^ 2 + q.2 ^ 2) := ⟨(·.2), (⟨hq, ·⟩)⟩
        by_cases hz : |z| < f √(q.1 ^ 2 + q.2 ^ 2)
        · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem (abs_lt.mp hz)]; rfl
        · rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem (mt abs_lt.mpr hz)]
      rw [hslice, integral_indicator measurableSet_Ioo,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        intervalIntegral.integral_of_le (by linarith)]
    · rw [indicator_of_notMem hq]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun z ↦
        indicator_of_notMem (fun hm : e.symm (q, z) ∈ B ↦ hq hm.1) _)
  rw [← integral_indicator hB_open.measurableSet,
    ← he_mp.symm.integral_comp e.symm.measurableEmbedding (B.indicator (horizDiv φ)),
    Measure.volume_eq_prod, integral_prod _ hiB,
    integral_congr_ae (Eventually.of_forall hslice_eq), integral_indicator hD_open.measurableSet,
    setIntegral_disk_polarCoord hR₀.le lhsFn,
    setIntegral_disk_polarCoord hR₀.le (axialPairing f φ)]
  let P : Set (ℝ × ℝ) := Ioo 0 R₀ ×ˢ Ioo (-π) π
  have hint_lhs : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * lhsFn (polarCoord.symm p)) P volume :=
    integrableOn_polar_rect_of_integrableOn_disk hR₀.le
      ((integrable_indicator_iff hD_open.measurableSet).mp
        (hiB.integral_prod_left.congr (Eventually.of_forall hslice_eq)))
  have hint_rhs : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * axialPairing f φ (polarCoord.symm p))
      P volume := integrableOn_polar_rect_of_integrableOn_disk hR₀.le
    (integrableOn_axialBoundaryPairing hR₀ hf_cont hf_cd hφ
      (integrableOn_axialDom hR₀ hf_cd hint_surf))
  let a : ℕ → ℝ := fun n ↦ R₀ / ((n : ℝ) + 3); let b : ℕ → ℝ := fun n ↦ R₀ - R₀ / ((n : ℝ) + 3)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have hab_le : ∀ n, a n ≤ b n := fun n ↦ by
    have hle : 2 * (R₀ / ((n : ℝ) + 3)) ≤ R₀ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp [a, b]; linarith
  have hb_lt : ∀ n, b n < R₀ := fun n ↦ by
    dsimp [b]; linarith [show 0 < R₀ / ((n : ℝ) + 3) by positivity]
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    (tendsto_div_add_nat_zero R₀ 2).congr fun n ↦ by dsimp [a]; ring
  have hb_tend : Tendsto b atTop (𝓝 R₀) := by simpa [b] using tendsto_const_nhds.sub ha_tend
  let dFun : ℝ × ℝ → ℝ := fun p ↦
    p.1 * lhsFn (polarCoord.symm p) - p.1 * axialPairing f φ (polarCoord.symm p)
  have hlhs_lim : Tendsto (fun n ↦ ∫ p in Ioo (a n) (b n) ×ˢ Ioo (-π) π, dFun p)
      atTop (𝓝 (∫ p in P, dFun p)) :=
    tendsto_setIntegral_of_exhaustion (hint_lhs.sub hint_rhs)
      (fun _ ↦ measurableSet_Ioo.prod measurableSet_Ioo)
      (fun n ↦ Set.prod_mono (Ioo_subset_Ioo (ha_pos n).le (hb_lt n).le) Subset.rfl)
      ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun ⟨r, θ⟩ hrθ ↦
        (ha_tend.eventually (gt_mem_nhds hrθ.1.1)).and
          (hb_tend.eventually (lt_mem_nhds hrθ.1.2)) |>.mono fun _ ⟨hna, hnb⟩ ↦ ⟨⟨hna, hnb⟩, hrθ.2⟩)
  have hrhs_lim : Tendsto (fun n ↦ (∫ θ in (-π)..π, axialGRad f φ (b n) θ) -
      (∫ θ in (-π)..π, axialGRad f φ (a n) θ)) atTop (𝓝 0) := by
    simpa using (tendsto_integral_axialGRad_zero hf_cont hf_pos hf_R₀ hφ.2.2.2 ⟨hR₀.le, le_rfl⟩
      (fun n ↦ ⟨(ha_pos n).le.trans (hab_le n), (hb_lt n).le⟩) hb_tend (by simp [hf_R₀])).sub
      (tendsto_integral_axialGRad_zero hf_cont hf_pos hf_R₀ hφ.2.2.2 ⟨le_rfl, hR₀.le⟩
        (fun n ↦ ⟨(ha_pos n).le, (hab_le n).trans (hb_lt n).le⟩) ha_tend (by simp))
  have hdiff_zero : ∫ p in P, dFun p = 0 :=
    tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ by
      rw [← axial_rect_boundary_diff hR₀ hf_cont hf_cd hφ (ha_pos n) (hab_le n) (hb_lt n)]
      have hsubP : Ioo (a n) (b n) ×ˢ Ioo (-π) π ⊆ P :=
        Set.prod_mono (Ioo_subset_Ioo (ha_pos n).le (hb_lt n).le) Subset.rfl
      exact (integral_sub (hint_lhs.mono_set hsubP) (hint_rhs.mono_set hsubP)).symm)
  rwa [integral_sub hint_lhs hint_rhs, sub_eq_zero] at hdiff_zero

end DivergenceIdentity

/-! ### 3. Exact Horizontal Perimeter of Axially Symmetric Domains -/

section AxialPerimeterFormula

private lemma polar_integral_disk_eq {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (g : ℝ → ℝ) :
    ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}, g √(q.1 ^ 2 + q.2 ^ 2) ∂volume =
      ∫ r in Ioo 0 R₀, 2 * π * (r * g r) ∂volume := by
  rw [setIntegral_disk_polarCoord hR₀,
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      (g := fun p ↦ (p.1 * g p.1) * 1) fun ⟨r, θ⟩ hrθ ↦ by
        dsimp only; rw [polarCoord_symm_sq, Real.sqrt_sq hrθ.1.1.le, mul_one],
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (f := fun r : ℝ ↦ r * g r) (g := fun _ : ℝ ↦ (1 : ℝ)), setIntegral_const,
    Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ π - -π),
    show π - -π = 2 * π by ring, smul_eq_mul, mul_one, ← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring

private def axialCollarField (χ_r : ℝ × ℝ → ℝ) (χ_z w_sm τ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  if p.1 ^ 2 + p.2.1 ^ 2 = 0 then 0 else
    let r := √(p.1 ^ 2 + p.2.1 ^ 2); let d := √(w_sm r ^ 2 + r ^ 2 / 4)
    (χ_r (p.1, p.2.1) * χ_z p.2.2) •
      ((-w_sm r * p.1 / r - τ p.2.2 * (p.2.1 / 2)) / d,
       (-w_sm r * p.2.1 / r + τ p.2.2 * (p.1 / 2)) / d)

private lemma isHorizTestField_axialCollarField {r₁ r₄ : ℝ} (hr₁ : 0 < r₁)
    {χ_r : ℝ × ℝ → ℝ} (hχr : ContDiff ℝ 1 χ_r) (hχr_rng : ∀ q, 0 ≤ χ_r q ∧ χ_r q ≤ 1)
    (hχr_supp : HasCompactSupport χ_r)
    (hχr_sub : tsupport χ_r ⊆ {q : ℝ × ℝ | r₁ ^ 2 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < r₄ ^ 2})
    {χ_z w_sm τ : ℝ → ℝ} (hχz : ContDiff ℝ 1 χ_z) (hχz_rng : ∀ z, 0 ≤ χ_z z ∧ χ_z z ≤ 1)
    (hχz_supp : HasCompactSupport χ_z) (hw : ContDiff ℝ 1 w_sm)
    (hτ : ContDiff ℝ 1 τ) (hτ_abs : ∀ z, |τ z| ≤ 1) :
    IsHorizTestField univ (axialCollarField χ_r χ_z w_sm τ) := by
  have hsq3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) := by fun_prop
  refine ⟨contDiff_iff_contDiffAt.mpr fun p ↦ ?_, ?_, subset_univ _, fun p ↦ ?_⟩
  · by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 = 0
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hsq3 continuous_const).mem_nhds
        (show p.1 ^ 2 + p.2.1 ^ 2 < r₁ ^ 2 by rw [hp]; exact sq_pos_of_pos hr₁)] with q hq
      by_cases h0 : q.1 ^ 2 + q.2.1 ^ 2 = 0
      · simp [axialCollarField, h0]
      · simp only [axialCollarField, h0, ↓reduceIte, image_eq_zero_of_notMem_tsupport
          fun (hm : (q.1, q.2.1) ∈ tsupport χ_r) ↦ not_lt_of_ge (hχr_sub hm).1.le hq,
          zero_mul, zero_smul]
    · have hr_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ √(q.1 ^ 2 + q.2.1 ^ 2)) p :=
        ((contDiffAt_fst.pow 2).add ((contDiffAt_fst.comp p contDiffAt_snd).pow 2)).sqrt hp
      have hw_p := hw.contDiffAt.comp p hr_cd
      have hp0 : 0 < p.1 ^ 2 + p.2.1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
      have hd_pos : 0 < w_sm √(p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + √(p.1 ^ 2 + p.2.1 ^ 2) ^ 2 / 4 := by
        rw [Real.sq_sqrt hp0.le]; positivity
      have hd_cd := ((hw_p.pow 2).add ((hr_cd.pow 2).div_const 4)).sqrt hd_pos.ne'
      have hr_ne := (Real.sqrt_pos.mpr hp0).ne'; have hd_ne := (Real.sqrt_pos.mpr hd_pos).ne'
      have hχ_p := (hχr.contDiffAt.comp p (contDiffAt_fst.prodMk
        (contDiffAt_fst.comp p contDiffAt_snd))).mul
        (hχz.contDiffAt.comp p (contDiffAt_snd.comp p contDiffAt_snd))
      have hτ_p := hτ.contDiffAt.comp p (contDiffAt_snd.comp p contDiffAt_snd)
      refine (hχ_p.smul (((((hw_p.neg.mul contDiffAt_fst).div hr_cd hr_ne).sub
        (hτ_p.mul ((contDiffAt_fst.comp p contDiffAt_snd).div_const 2))).div hd_cd hd_ne).prodMk
        ((((hw_p.neg.mul (contDiffAt_fst.comp p contDiffAt_snd)).div hr_cd hr_ne).add
          (hτ_p.mul (contDiffAt_fst.div_const 2))).div hd_cd hd_ne))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne_fun hsq3 continuous_const).mem_nhds hp] with q hq
      simp [axialCollarField, show q.1 ^ 2 + q.2.1 ^ 2 ≠ 0 from hq]
  · have hcomp : IsCompact ((fun w : (ℝ × ℝ) × ℝ ↦ (w.1.1, w.1.2, w.2)) ''
        (tsupport χ_r ×ˢ tsupport χ_z)) := (hχr_supp.prod hχz_supp).image (by fun_prop)
    exact HasCompactSupport.of_support_subset_isCompact hcomp fun p hp ↦
      ⟨((p.1, p.2.1), p.2.2),
        ⟨subset_tsupport χ_r fun h0 ↦ hp (by by_cases hp0 : p.1 ^ 2 + p.2.1 ^ 2 = 0 <;>
          simp [axialCollarField, hp0, h0]),
         subset_tsupport χ_z fun h0 ↦ hp (by by_cases hp0 : p.1 ^ 2 + p.2.1 ^ 2 = 0 <;>
          simp [axialCollarField, hp0, h0])⟩, rfl⟩
  · by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 = 0
    · simp [axialCollarField, hp]
    · simp only [axialCollarField, hp, ↓reduceIte, horizNorm_smul]
      have h1 := hχr_rng (p.1, p.2.1); have h2 := hχz_rng p.2.2
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      refine (mul_le_mul ((mul_le_of_le_one_right h1.1 h2.2).trans h1.2) ?_
        (horizNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      set r := √(p.1 ^ 2 + p.2.1 ^ 2); set d := √(w_sm r ^ 2 + r ^ 2 / 4)
      have hr2 : p.1 ^ 2 + p.2.1 ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hd0 : 0 < d := Real.sqrt_pos.mpr
        (by linarith [sq_nonneg (w_sm r), lt_of_le_of_ne (by positivity) (Ne.symm hp), hr2])
      rw [horizNorm_def]; refine Real.sqrt_le_one.mpr ?_
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hd0),
        Real.sq_sqrt (by positivity), horizNorm_axialGrad_sq (w_sm r) (q := (p.1, p.2.1)) hp _]
      have hτ2 : τ p.2.2 ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hτ_abs p.2.2) 2
      nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, hr2, hτ2]

private lemma axialCollar_dot_lb {a b c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hab : |a - b| ≤ δ) :
    √(b ^ 2 + c) - 2 * δ ≤ (a * b + c) / √(a ^ 2 + c) := by
  set da := √(a ^ 2 + c); set db := √(b ^ 2 + c)
  have hda : 0 < da := Real.sqrt_pos.mpr (by positivity)
  have hda2 : da ^ 2 = a ^ 2 + c := Real.sq_sqrt (by positivity)
  have hdb2 : db ^ 2 = b ^ 2 + c := Real.sq_sqrt (by positivity)
  have ha_le : |a| ≤ da := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hb_le : |b| ≤ db := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiff : |db - da| ≤ δ := by
    have hs : 0 < db + da := by positivity
    refine le_of_mul_le_mul_right ?_ hs
    calc |db - da| * (db + da) = |(db - da) * (db + da)| := by rw [abs_mul, abs_of_pos hs]
      _ = |a - b| * |b + a| := by
          rw [show (db - da) * (db + da) = (b - a) * (b + a) by nlinarith [hda2, hdb2],
            abs_mul, abs_sub_comm]
      _ ≤ δ * (db + da) :=
          mul_le_mul hab ((abs_add_le _ _).trans (add_le_add hb_le ha_le)) (abs_nonneg _) hδ.le
  have herr : |a * (b - a) / da| ≤ δ := by
    rw [abs_div, abs_mul, abs_of_pos hda, div_le_iff₀ hda, abs_sub_comm]
    exact (mul_comm |a| _).trans_le (mul_le_mul hab ha_le (abs_nonneg _) hδ.le)
  rw [show (a * b + c) / da = da + a * (b - a) / da by field_simp [hda.ne']; linarith [hda2]]
  linarith [(abs_le.mp hdiff).2, (abs_le.mp herr).1]

private lemma axial_collar_lower_bound {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_pos : ∀ r ∈ Ico 0 R₀, 0 < f r) (hf_R₀ : f R₀ = 0)
    (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀))
    (hint_surf : IntegrableOn (fun r ↦ r * √((deriv f r) ^ 2 + r ^ 2 / 4)) (Ioo 0 R₀) volume)
    {r₁ r₂ r₃ r₄ δ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr₃₄ : r₃ < r₄)
    (hr₄R : r₄ < R₀) (hδ : 0 < δ) :
    ENNReal.ofReal ((∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2} ∩
          {q : ℝ × ℝ | r₂ ^ 2 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < r₃ ^ 2},
        2 * √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) ∂volume) -
        4 * δ * volume.real {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}) ≤
      horizPerim (axialDomain R₀ f) univ := by
  let B := axialDomain R₀ f; let D : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}
  have hB_meas : NullMeasurableSet B volume :=
    (isOpen_axialDomain hR₀ hf_cont).measurableSet.nullMeasurableSet
  have hsq_c : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hD_meas : MeasurableSet D := (isOpen_lt hsq_c continuous_const).measurableSet
  have hD_bdd : Bornology.IsBounded D := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨R₀, fun q (hq : q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2) ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
      exact max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q.2]) hR₀.le)
        (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q.1]) hR₀.le)⟩
  let dom : ℝ × ℝ → ℝ := fun q ↦
    2 * √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4)
  have hdomD_int : IntegrableOn dom D volume := integrableOn_axialDom hR₀ hf_cd hint_surf
  obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  let Z₀ : ℝ := max M_f 0 + 1
  have hf_le_Z₀ : ∀ r ∈ Icc 0 R₀, f r < Z₀ := fun r hr ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_f r hr)).trans_lt
      (by dsimp [Z₀]; linarith [le_max_left M_f 0])
  have hK_ann_comp :
      IsCompact {q : ℝ × ℝ | r₂ ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ r₃ ^ 2} :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const hsq_c).inter (isClosed_le hsq_c continuous_const))
      (hD_bdd.subset fun q hq ↦ by change q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2; nlinarith [hq.2])
  obtain ⟨χ_r, hχr_top, hχr_rng, hχr_one, hχr_supp, hχr_sub⟩ :=
    hK_ann_comp.exists_contDiff_cutoff_eventuallyEq_one
      (U := (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) ⁻¹' Ioo (r₁ ^ 2) (r₄ ^ 2))
      (isOpen_Ioo.preimage hsq_c)
      fun q hq ↦ ⟨lt_of_lt_of_le (by nlinarith) hq.1, lt_of_le_of_lt hq.2 (by nlinarith)⟩
  obtain ⟨χ_z, hχz_top, hχz_rng, hχz_one, hχz_supp, _⟩ :=
    (isCompact_Icc (a := -Z₀) (b := Z₀)).exists_contDiff_cutoff_eventuallyEq_one
      (isOpen_Ioo (a := -(2 * Z₀)) (b := 2 * Z₀))
      (Icc_subset_Ioo (by linarith [le_max_right M_f 0]) (by linarith [le_max_right M_f 0]))
  let w_cont : ℝ → ℝ := fun r ↦ deriv f (min (max r r₁) r₄)
  have hw_cont : Continuous w_cont := ((hf_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono
    (Icc_subset_Ioo hr₁ hr₄R)).comp_continuous ((continuous_id.max continuous_const).min
      continuous_const) fun r ↦ ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  obtain ⟨w_sm, hw_sm_top, hw_dist, -⟩ :=
    hw_cont.exists_contDiff_approx (⊤ : ℕ∞) continuous_const (fun _ ↦ hδ)
  obtain ⟨c_f, hc_f_pos, hc_f_le⟩ :=
    (isCompact_Icc (a := r₁) (b := r₄)).exists_isMinOn (nonempty_Icc.mpr (by linarith))
      (hf_cont.mono (Icc_subset_Icc hr₁.le hr₄R.le))
  have hcf0 : 0 < f c_f := hf_pos c_f ⟨hr₁.le.trans hc_f_pos.1, hc_f_pos.2.trans_lt hr₄R⟩
  let ε_z : ℝ := f c_f / 2
  let τ : ℝ → ℝ := fun z ↦ 2 * Real.smoothTransition ((z + ε_z) / (2 * ε_z)) - 1
  let Φ := axialCollarField χ_r χ_z w_sm τ
  have hΦ_test : IsHorizTestField univ Φ := isHorizTestField_axialCollarField hr₁
    (hχr_top.of_le (by simp)) (fun q ↦ hχr_rng ⟨q, rfl⟩) hχr_supp hχr_sub
    (hχz_top.of_le (by simp)) (fun z ↦ hχz_rng ⟨z, rfl⟩) hχz_supp (hw_sm_top.of_le (by simp))
    ((contDiff_const.mul ((Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop))).sub
      contDiff_const)
    fun z ↦ abs_le.mpr
      ⟨by dsimp [τ]; linarith [Real.smoothTransition.nonneg ((z + ε_z) / (2 * ε_z))],
       by dsimp [τ]; linarith [Real.smoothTransition.le_one ((z + ε_z) / (2 * ε_z))]⟩
  let S_in : Set (ℝ × ℝ) := D ∩ {q | r₂ ^ 2 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < r₃ ^ 2}
  have hSin_meas : MeasurableSet S_in := hD_meas.inter (isOpen_Ioo.preimage hsq_c).measurableSet
  have hint_ge : (∫ q in S_in, dom q ∂volume) - 4 * δ * volume.real D ≤
      ∫ p in B, horizDiv Φ p ∂volume := by
    rw [integral_horizDiv_axialDomain hR₀ hf_cont hf_pos hf_R₀ hf_cd hint_surf hΦ_test]
    change _ ≤ ∫ q in D, axialPairing f Φ q ∂volume
    have hτ_pm : ∀ r ∈ Icc r₁ r₄, τ (f r) = 1 ∧ τ (-f r) = -1 := fun r hr ↦ by
      have hge : ε_z ≤ f r := by dsimp [ε_z]; linarith [show f c_f ≤ f r from hc_f_le hr, hcf0]
      exact ⟨by dsimp [τ]; rw [Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ (by positivity)]; linarith)]; ring,
        by dsimp [τ]; rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]; ring⟩
    have hχz_pm : ∀ r ∈ Icc r₁ r₄, χ_z (f r) = 1 ∧ χ_z (-f r) = 1 := fun r hr ↦ by
      have hfp := hf_pos r ⟨hr₁.le.trans hr.1, hr.2.trans_lt hr₄R⟩
      have hfz := hf_le_Z₀ r ⟨hr₁.le.trans hr.1, hr.2.trans_lt hr₄R |>.le⟩
      exact ⟨(hχz_one (f r) ⟨by linarith, hfz.le⟩).self_of_nhds,
        (hχz_one (-f r) ⟨by linarith, by linarith⟩).self_of_nhds⟩
    have hpair_eval : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 ≠ 0 → √(q.1 ^ 2 + q.2 ^ 2) ∈ Icc r₁ r₄ →
        axialPairing f Φ q = 2 * χ_r q *
          ((w_sm √(q.1 ^ 2 + q.2 ^ 2) * deriv f √(q.1 ^ 2 + q.2 ^ 2) + (q.1 ^ 2 + q.2 ^ 2) / 4) /
            √(w_sm √(q.1 ^ 2 + q.2 ^ 2) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4)) := fun q hq0 hrm ↦ by
      have hr0 := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hq0))
      have hr2 : q.1 ^ 2 + q.2 ^ 2 = √(q.1 ^ 2 + q.2 ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      dsimp only [axialPairing, Φ]
      simp only [axialCollarField, hq0, ↓reduceIte, Prod.mk.eta, (hχz_pm _ hrm).1, (hχz_pm _ hrm).2,
        (hτ_pm _ hrm).1, (hτ_pm _ hrm).2, Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2),
        axialUpperGrad_def, axialLowerGrad_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
        one_mul, neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg]
      set r := √(q.1 ^ 2 + q.2 ^ 2); set d_w := √(w_sm r ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4)
      have hd0 : 0 < d_w := Real.sqrt_pos.mpr (by linarith [sq_nonneg (w_sm r), sq_pos_of_pos hr0])
      refine mul_left_cancel₀ (by positivity : 2 * r ^ 2 * d_w ≠ 0) ?_
      field_simp [hr0.ne', hd0.ne']; linear_combination 32 * χ_r q * w_sm r * deriv f r * hr2
    have hdot_lb : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 ≠ 0 → √(q.1 ^ 2 + q.2 ^ 2) ∈ Icc r₁ r₄ →
        √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) - 2 * δ ≤
          (w_sm √(q.1 ^ 2 + q.2 ^ 2) * deriv f √(q.1 ^ 2 + q.2 ^ 2) + (q.1 ^ 2 + q.2 ^ 2) / 4) /
            √(w_sm √(q.1 ^ 2 + q.2 ^ 2) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) := fun q hq0 hrm ↦
      axialCollar_dot_lb (div_pos (lt_of_le_of_ne (by positivity) (Ne.symm hq0)) (by positivity)) hδ
        (by have heq : w_cont √(q.1 ^ 2 + q.2 ^ 2) = deriv f √(q.1 ^ 2 + q.2 ^ 2) := by
              dsimp [w_cont]; rw [max_eq_left hrm.1, min_eq_left hrm.2]
            have hd := (hw_dist √(q.1 ^ 2 + q.2 ^ 2)).le; rwa [Real.dist_eq, heq] at hd)
    have hpt_lb : ∀ q ∈ D, q.1 ^ 2 + q.2 ^ 2 ≠ 0 →
        S_in.indicator dom q - 4 * δ ≤ axialPairing f Φ q := fun q _ hq0 ↦ by
      by_cases hqS : q ∈ S_in
      · have hrm : √(q.1 ^ 2 + q.2 ^ 2) ∈ Icc r₁ r₄ :=
          ⟨(Real.sqrt_sq hr₁.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [hqS.2.1])),
           (Real.sqrt_le_sqrt (by nlinarith [hqS.2.2])).trans_eq (Real.sqrt_sq (by linarith))⟩
        rw [indicator_of_mem hqS, hpair_eval q hq0 hrm,
          (hχr_one q ⟨hqS.2.1.le, hqS.2.2.le⟩).self_of_nhds, mul_one]
        dsimp only [dom]; linarith [hdot_lb q hq0 hrm]
      · rw [indicator_of_notMem hqS, zero_sub]
        by_cases hqU : q ∈ tsupport χ_r
        · have hq_ann := hχr_sub hqU
          have hrm : √(q.1 ^ 2 + q.2 ^ 2) ∈ Icc r₁ r₄ :=
            ⟨(Real.sqrt_sq hr₁.le).symm.trans_le (Real.sqrt_le_sqrt hq_ann.1.le),
             (Real.sqrt_le_sqrt hq_ann.2.le).trans_eq (Real.sqrt_sq (by linarith))⟩
          rw [hpair_eval q hq0 hrm]; have hχ_rng := hχr_rng ⟨q, rfl⟩
          have hq_ge : -(2 * δ) ≤
              (w_sm √(q.1 ^ 2 + q.2 ^ 2) * deriv f √(q.1 ^ 2 + q.2 ^ 2) + (q.1 ^ 2 + q.2 ^ 2) / 4) /
                √(w_sm √(q.1 ^ 2 + q.2 ^ 2) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) := by
            linarith [hdot_lb q hq0 hrm,
              Real.sqrt_nonneg ((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4)]
          have h1 := mul_le_mul_of_nonneg_left hq_ge (by linarith [hχ_rng.1] : 0 ≤ 2 * χ_r q)
          nlinarith [hχ_rng.2, hδ]
        · simp only [axialPairing, Φ, axialCollarField, hq0, ↓reduceIte, Prod.mk.eta,
            image_eq_zero_of_notMem_tsupport hqU, zero_mul, zero_smul, Prod.fst_zero,
            Prod.snd_zero, add_zero]; linarith
    have hi_ind := hdomD_int.indicator hSin_meas
    have hi_const : IntegrableOn (fun _ : ℝ × ℝ ↦ (4 * δ : ℝ)) D volume :=
      integrableOn_const hD_bdd.measure_lt_top.ne
    have hmono := integral_mono_ae (f := fun q ↦ S_in.indicator dom q - 4 * δ) (hi_ind.sub hi_const)
      (integrableOn_axialBoundaryPairing hR₀ hf_cont hf_cd hΦ_test hdomD_int)
      (((ae_restrict_mem hD_meas).and (ae_restrict_disk_ne_zero R₀)).mono fun q ⟨hqD, hq0⟩ ↦
        hpt_lb q hqD hq0)
    rwa [integral_sub hi_ind hi_const, setIntegral_indicator hSin_meas,
      inter_eq_right.mpr inter_subset_left, setIntegral_const, smul_eq_mul, mul_comm] at hmono
  exact (ENNReal.ofReal_le_ofReal hint_ge).trans (ofReal_setIntegral_le_horizPerim hB_meas hΦ_test)

/-- **Exact horizontal perimeter of an axially symmetric domain**: if `R₀ > 0` and `f : ℝ → ℝ` is
continuous on `[0, R₀]`, strictly positive on `[0, R₀)`, vanishes at `R₀`, is `C¹` on `(0, R₀)`,
and `r ↦ r √(f'(r)² + r² / 4)` is integrable on `(0, R₀)`, then
`P_ℍ(axialDomain R₀ f) = ENNReal.ofReal (∫ r in Ioo 0 R₀, 4 * π * r * √(f'(r)² + r² / 4))`. -/
theorem horizPerim_axialDomain {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_pos : ∀ r ∈ Ico 0 R₀, 0 < f r) (hf_R₀ : f R₀ = 0)
    (hf_cd : ContDiffOn ℝ 1 f (Ioo 0 R₀))
    (hint_surf : IntegrableOn (fun r ↦ r * √((deriv f r) ^ 2 + r ^ 2 / 4)) (Ioo 0 R₀) volume) :
    horizPerim (axialDomain R₀ f) univ =
      ENNReal.ofReal (∫ r in Ioo 0 R₀, 4 * π * r * √((deriv f r) ^ 2 + r ^ 2 / 4) ∂volume) := by
  let B := axialDomain R₀ f; let D : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < R₀ ^ 2}
  have hB_meas : NullMeasurableSet B volume :=
    (isOpen_axialDomain hR₀ hf_cont).measurableSet.nullMeasurableSet
  have hsq_c : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hD_meas : MeasurableSet D := (isOpen_lt hsq_c continuous_const).measurableSet
  let dom : ℝ × ℝ → ℝ := fun q ↦
    2 * √((deriv f √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4)
  have hsurf_eq_D : ∫ q in D, dom q ∂volume =
      ∫ r in Ioo 0 R₀, 4 * π * r * √((deriv f r) ^ 2 + r ^ 2 / 4) ∂volume := by
    let g_rad : ℝ → ℝ := fun r ↦ 2 * √((deriv f r) ^ 2 + r ^ 2 / 4)
    rw [setIntegral_congr_fun hD_meas (g := fun q ↦ g_rad √(q.1 ^ 2 + q.2 ^ 2)) fun q _ ↦ by
        dsimp only [dom, g_rad]; rw [Real.sq_sqrt (by positivity)],
      polar_integral_disk_eq hR₀.le g_rad]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by dsimp only [g_rad]; ring
  have hdomD_int : IntegrableOn dom D volume := integrableOn_axialDom hR₀ hf_cd hint_surf
  have hae_D := ae_restrict_disk_ne_zero R₀
  refine le_antisymm ?_ ?_
  · rw [horizPerim_eq_iSup hB_meas]
    refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [integral_horizDiv_axialDomain hR₀ hf_cont hf_pos hf_R₀ hf_cd hint_surf hφ, ← hsurf_eq_D]
    exact integral_mono_ae (integrableOn_axialBoundaryPairing hR₀ hf_cont hf_cd hφ hdomD_int)
      hdomD_int (hae_D.mono fun q hq ↦ (le_abs_self _).trans (abs_axialPairing_le hφ.2.2.2 hq))
  · let a : ℕ → ℝ := fun n ↦ R₀ / ((n : ℝ) + 4); let b : ℕ → ℝ := fun n ↦ R₀ - R₀ / ((n : ℝ) + 4)
    have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
    have hab_lt : ∀ n, 2 * a n < b n := fun n ↦ by
      have hlt : 3 * R₀ / ((n : ℝ) + 4) < R₀ := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp [a, b]; linarith [show 2 * (R₀ / ((n : ℝ) + 4)) + R₀ / ((n : ℝ) + 4) =
        3 * R₀ / ((n : ℝ) + 4) by ring]
    have hb_lt : ∀ n, b n < R₀ := fun n ↦ by
      dsimp [b]; linarith [show 0 < R₀ / ((n : ℝ) + 4) by positivity]
    have ha_tend : Tendsto a atTop (𝓝 0) :=
      (tendsto_div_add_nat_zero R₀ 3).congr fun n ↦ by dsimp [a]; ring
    have hb_tend : Tendsto b atTop (𝓝 R₀) := by simpa [b] using tendsto_const_nhds.sub ha_tend
    let S_seq : ℕ → Set (ℝ × ℝ) := fun n ↦
      D ∩ {q | (2 * a n) ^ 2 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < ((b n + R₀) / 2) ^ 2}
    have hstep : ∀ n, ENNReal.ofReal
        ((∫ q in S_seq n, dom q ∂volume) - (1 / ((n : ℝ) + 1)) * volume.real D) ≤
        horizPerim B univ := fun n ↦ by
      have h := axial_collar_lower_bound hR₀ hf_cont hf_pos hf_R₀ hf_cd hint_surf
        (r₁ := a n) (r₂ := 2 * a n) (r₃ := (b n + R₀) / 2) (r₄ := (b n + 3 * R₀) / 4)
        (δ := (1 / ((n : ℝ) + 1)) / 4) (ha_pos n) (by linarith [ha_pos n])
        (by linarith [hab_lt n, hb_lt n]) (by linarith [hb_lt n]) (by linarith [hb_lt n])
        (by positivity)
      change ENNReal.ofReal ((∫ q in S_seq n, dom q ∂volume) -
          4 * ((1 / ((n : ℝ) + 1)) / 4) * volume.real D) ≤ horizPerim B univ at h
      rwa [show 4 * ((1 / ((n : ℝ) + 1)) / 4) = 1 / ((n : ℝ) + 1) by ring] at h
    have hlim_S := tendsto_setIntegral_of_exhaustion hdomD_int
      (fun _ ↦ hD_meas.inter (isOpen_Ioo.preimage hsq_c).measurableSet) (fun _ ↦ inter_subset_left)
      (((ae_restrict_mem hD_meas).and hae_D).mono fun q ⟨hqD, hq0⟩ ↦ by
        have hr_pos := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hq0))
        filter_upwards [(by simpa using ha_tend.const_mul 2 :
            Tendsto (fun n ↦ 2 * a n) atTop (𝓝 0)).eventually (gt_mem_nhds hr_pos),
          (by simpa [show (R₀ + R₀) / 2 = R₀ by ring] using
            (hb_tend.add (tendsto_const_nhds (x := R₀))).div_const 2 :
            Tendsto (fun n ↦ (b n + R₀) / 2) atTop (𝓝 R₀)).eventually
              (lt_mem_nhds ((Real.sqrt_lt' hR₀).mpr hqD))] with n hna hnb
        exact ⟨hqD,
          by simpa [Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2)] using
               pow_lt_pow_left₀ hna (by positivity) two_ne_zero,
          by simpa [Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2)] using
               pow_lt_pow_left₀ hnb hr_pos.le two_ne_zero⟩)
    have hsub := hlim_S.sub (by simpa using
      ((tendsto_div_add_nat_zero 1 0).congr fun n ↦ by ring).mul_const (volume.real D) :
      Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * volume.real D) atTop (𝓝 0))
    rw [sub_zero] at hsub; rw [← hsurf_eq_D]
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub)
      (Eventually.of_forall hstep)

end AxialPerimeterFormula

/-! ### 4. Pansu Balls and Pansu Annuli -/

section PansuPerimeter

private lemma pansuProfile_continuous (R : ℝ) : Continuous (pansuProfile R) := by
  rw [funext (pansuProfile_def R)]; fun_prop

private lemma pansuProfile_pos_Ico {R : ℝ} (hR : 0 < R) : ∀ r ∈ Ico 0 R, 0 < pansuProfile R r :=
  fun r hr ↦ by
    rw [pansuProfile_def]
    have harc : 0 < Real.arccos (r / R) := Real.arccos_pos.mpr ((div_lt_one hR).mpr hr.2)
    have h2_nn : 0 ≤ 1 / 4 * r * √(R ^ 2 - r ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hr.1) (Real.sqrt_nonneg _)
    nlinarith [sq_pos_of_pos hR]

private lemma pansuProfile_contDiffOn {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ 1 (pansuProfile R) (Ioo 0 R) := by
  have hc : ContinuousOn (fun r : ℝ ↦ -r ^ 2 / (2 * √(R ^ 2 - r ^ 2))) (Ioo 0 R) :=
    (continuous_pow 2).neg.continuousOn.div (by fun_prop)
      fun r hr ↦ (mul_pos two_pos (Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2]))).ne'
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r hr ↦ (hasDerivAt_pansuProfile hR
      (by rw [abs_of_pos hr.1]; exact hr.2)).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr (hc.congr fun r hr ↦
      (hasDerivAt_pansuProfile hR (by rw [abs_of_pos hr.1]; exact hr.2)).deriv)⟩

private lemma pansuProfile_surf_integrableOn {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r ↦ r * √((deriv (pansuProfile R) r) ^ 2 + r ^ 2 / 4)) (Ioo 0 R) volume := by
  have hcongr : EqOn (fun r ↦ r * √((deriv (pansuProfile R) r) ^ 2 + r ^ 2 / 4))
      (fun r ↦ (R / 2) * (r ^ 2 / √(R ^ 2 - r ^ 2))) (Ioo 0 R) := fun r hr ↦ by
    dsimp only; have hpos : 0 < R ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_pos := Real.sqrt_pos.mpr hpos
    rw [(hasDerivAt_pansuProfile hR (by rw [abs_of_pos hr.1]; exact hr.2)).deriv,
      show (-r ^ 2 / (2 * √(R ^ 2 - r ^ 2))) ^ 2 + r ^ 2 / 4 = (r * R) ^ 2 / (4 * (R ^ 2 - r ^ 2))
        by field_simp [hpos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith [mul_pos hr.1 hR]),
      show 4 * (R ^ 2 - r ^ 2) = 2 ^ 2 * (R ^ 2 - r ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hsq_pos.ne']
  have hsub : IntervalIntegrable (fun r : ℝ ↦ (R - r) ^ (-(1 / 2 : ℝ))) volume 0 R := by
    simpa using (((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by norm_num))).comp_sub_left R).symm
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ 2 / √(R ^ 2 - r ^ 2)) (Ioo 0 R) volume := by
    refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hsub).const_mul
      (R ^ 2 / √R)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hRm : 0 < R - r := sub_pos.mpr hr.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (div_le_div₀ (sq_nonneg R) (by nlinarith [hr.1, hr.2])
      (mul_pos (Real.sqrt_pos.mpr hR) (Real.sqrt_pos.mpr hRm))
      (by rw [← Real.sqrt_mul hR.le]; exact Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2]))).trans_eq
      ?_
    rw [Real.rpow_neg hRm.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hR).ne', (Real.sqrt_pos.mpr hRm).ne']
  exact IntegrableOn.congr_fun (hint.const_mul (R / 2)) (fun _ hr ↦ (hcongr hr).symm)
    measurableSet_Ioo

/-- **Exact horizontal perimeter of the Pansu ball**: `P_ℍ(B_P^R) = π² R³ / 2` for `R > 0`. -/
theorem horizPerim_pansuBall {R : ℝ} (hR : 0 < R) :
    horizPerim (pansuBall R) univ = ENNReal.ofReal (π ^ 2 * R ^ 3 / 2) := by
  rw [show pansuBall R = axialDomain R (pansuProfile R) by ext; simp,
    horizPerim_axialDomain hR (pansuProfile_continuous R).continuousOn (pansuProfile_pos_Ico hR)
      (pansuProfile_self hR.ne') (pansuProfile_contDiffOn hR) (pansuProfile_surf_integrableOn hR),
    pansuHorizSurfaceArea hR]

/-- Every Pansu ball `B_P^R` (`R > 0`) is an `ℍ`-Caccioppoli set. -/
theorem isCaccioppoliSet_pansuBall {R : ℝ} (hR : 0 < R) : IsCaccioppoliSet (pansuBall R) :=
  ⟨(isOpen_pansuBall R).measurableSet.nullMeasurableSet,
    by rw [volume_pansuBall hR]; exact ENNReal.ofReal_lt_top,
    by rw [horizPerim_pansuBall hR]; exact ENNReal.ofReal_lt_top⟩

private lemma closure_pansuBall_subset_pansuBall {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (h12 : R₁ < R₂) :
    closure (pansuBall R₁) ⊆ pansuBall R₂ := by
  have hR₂ : 0 < R₂ := hR₁.trans h12
  have hsq_c : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2) := by fun_prop
  let C : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ^ 2 + p.2.1 ^ 2 ≤ R₁ ^ 2 ∧ |p.2.2| ≤ pansuProfile R₁ √(p.1 ^ 2 + p.2.1 ^ 2)}
  have hsubC : pansuBall R₁ ⊆ C := fun q hq ↦
    ⟨(mem_pansuBall_iff.mp hq).1.le, (mem_pansuBall_iff.mp hq).2.le⟩
  intro p hp
  obtain ⟨hxy, hz⟩ := closure_minimal hsubC ((isClosed_le hsq_c continuous_const).inter
    (isClosed_le (by fun_prop)
      ((pansuProfile_continuous R₁).comp (Real.continuous_sqrt.comp hsq_c)))) hp
  refine ⟨by nlinarith, hz.trans_lt ?_⟩
  set r := √(p.1 ^ 2 + p.2.1 ^ 2); have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrR₂ : r < R₂ := ((Real.sqrt_le_sqrt hxy).trans_eq (Real.sqrt_sq hR₁.le)).trans_lt h12
  have harc_le : Real.arccos (r / R₁) ≤ Real.arccos (r / R₂) :=
    Real.arccos_le_arccos ((div_le_div_iff₀ hR₂ hR₁).mpr (by nlinarith))
  have harc_pos : 0 < Real.arccos (r / R₂) := Real.arccos_pos.mpr ((div_lt_one hR₂).mpr hrR₂)
  have hsq_le : √(R₁ ^ 2 - r ^ 2) ≤ √(R₂ ^ 2 - r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hsqR : R₁ ^ 2 < R₂ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hR₁, abs_of_pos hR₂]; exact h12)
  rw [pansuProfile_def, pansuProfile_def]
  nlinarith [mul_lt_mul_of_pos_right hsqR harc_pos, sq_pos_of_pos hR₁]

private lemma volume_frontier_pansuBall {R : ℝ} (hR : 0 < R) :
    volume (frontier (pansuBall R)) = 0 := by
  rw [(isOpen_pansuBall R).frontier_eq, measure_sdiff subset_closure
    (isOpen_pansuBall R).measurableSet.nullMeasurableSet
    (by rw [volume_pansuBall hR]; exact ENNReal.ofReal_ne_top)]
  refine tsub_eq_zero_of_le ?_
  have h2 : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * R) atTop (𝓝 R) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_div_add_nat_zero 1 0).congr fun n ↦ by ring)).mul_const R
  rw [volume_pansuBall hR]
  refine ge_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((h2.pow 4).const_mul (3 * π ^ 2)).div_const 16)) (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← volume_pansuBall (by positivity : 0 < (1 + 1 / ((n : ℝ) + 1)) * R)]
  exact measure_mono (closure_pansuBall_subset_pansuBall hR
    (by nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))

private lemma isHorizTestField_smul {U : Set (ℝ × ℝ × ℝ)} {χ : ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hχ_cd : ContDiff ℝ 1 χ) (hφ_cd : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport fun p ↦ χ p • φ p)
    (hsub : tsupport (fun p ↦ χ p • φ p) ⊆ U)
    (hχ_bd : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1) (hφ_bd : ∀ p, horizNorm (φ p) ≤ 1) :
    IsHorizTestField U (fun p ↦ χ p • φ p) :=
  ⟨hχ_cd.smul hφ_cd, hsupp, hsub, fun p ↦ by
    rw [horizNorm_smul, abs_of_nonneg (hχ_bd p).1]
    exact (mul_le_mul (hχ_bd p).2 (hφ_bd p) (horizNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

private lemma horizPerim_le_of_closure_subset {E U : Set (ℝ × ℝ × ℝ)} (hE : IsOpen E)
    (hBdd : Bornology.IsBounded E) (hU : IsOpen U) (hsub : closure E ⊆ U) :
    horizPerim E univ ≤ horizPerim E U := by
  rw [horizPerim_eq_iSup hE.measurableSet.nullMeasurableSet]
  obtain ⟨χ, hχ_top, hχ_rng, hχ_one, hχ_supp, hχ_sub⟩ := (Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hBdd.closure).exists_contDiff_cutoff_eventuallyEq_one hU hsub
  refine iSup₂_le fun φ hφ ↦ ?_
  let ψ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ χ p • φ p
  have hψ := isHorizTestField_smul (hχ_top.of_le (by simp)) hφ.1 hχ_supp.smul_right
    ((tsupport_smul_subset_left χ φ).trans hχ_sub) (fun p ↦ hχ_rng ⟨p, rfl⟩) hφ.2.2.2
  rw [setIntegral_congr_fun hE.measurableSet (g := horizDiv ψ) fun p hp ↦ by
    have hev1 : (fun q ↦ (ψ q).1) =ᶠ[𝓝 p] (fun q ↦ (φ q).1) :=
      (hχ_one p (subset_closure hp)).mono fun q hq ↦ by simp [ψ, hq]
    have hev2 : (fun q ↦ (ψ q).2) =ᶠ[𝓝 p] (fun q ↦ (φ q).2) :=
      (hχ_one p (subset_closure hp)).mono fun q hq ↦ by simp [ψ, hq]
    rw [horizDiv_def, horizDiv_def, derivX_def, derivX_def, derivY_def, derivY_def,
      hev1.fderiv_eq, hev2.fderiv_eq]]
  exact ofReal_setIntegral_le_horizPerim hE.measurableSet.nullMeasurableSet hψ

private lemma horizPerim_le_of_compact_subset {E K : Set (ℝ × ℝ × ℝ)} (hE : IsOpen E)
    (hK : IsCompact K) (hsub : K ⊆ E) : horizPerim E univ ≤ horizPerim E Kᶜ := by
  rw [horizPerim_eq_iSup hE.measurableSet.nullMeasurableSet]
  obtain ⟨χ, hχ_top, hχ_rng, hχ_one, hχ_supp, hχ_sub⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hE hsub
  have hχ_cd : ContDiff ℝ 1 χ := hχ_top.of_le (by simp)
  refine iSup₂_le fun φ hφ ↦ ?_
  let ψ₁ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ χ p • φ p
  let ψ₂ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (1 - χ p) • φ p
  have hψ₁ : IsHorizTestField E ψ₁ := isHorizTestField_smul hχ_cd hφ.1 hχ_supp.smul_right
    ((tsupport_smul_subset_left χ φ).trans hχ_sub) (fun p ↦ hχ_rng ⟨p, rfl⟩) hφ.2.2.2
  have hψ₂ : IsHorizTestField Kᶜ ψ₂ := isHorizTestField_smul (contDiff_const.sub hχ_cd) hφ.1
    (HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun p hp ↦
      subset_tsupport φ fun h0 ↦ hp (by dsimp only [ψ₂]; simp [h0]))
    (fun p hp (hK' : p ∈ K) ↦ (notMem_tsupport_iff_eventuallyEq.mpr ((hχ_one p hK').mono fun q hq ↦
      by change (1 - χ q) • φ q = 0; rw [hq, sub_self, zero_smul])) hp)
    (fun p ↦ ⟨sub_nonneg.mpr (hχ_rng ⟨p, rfl⟩).2, by linarith [(hχ_rng ⟨p, rfl⟩).1]⟩) hφ.2.2.2
  have hint1 : ∫ p in E, horizDiv ψ₁ p ∂volume = 0 := by
    rw [← integral_indicator hE.measurableSet, show E.indicator (horizDiv ψ₁) = horizDiv ψ₁ from by
      ext p; by_cases hp : p ∈ E
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp, hψ₁.horizDiv_eq_zero_of_notMem hp]]
    exact hψ₁.integral_horizDiv_eq_zero
  rw [setIntegral_congr_fun hE.measurableSet (g := fun p ↦ horizDiv ψ₁ p + horizDiv ψ₂ p) fun p _ ↦
      by rw [show φ = fun q ↦ ψ₁ q + ψ₂ q from funext fun q ↦ by
          dsimp only [ψ₁, ψ₂]; rw [← add_smul, add_sub_cancel, one_smul]]
         exact horizDiv_add (hψ₁.1.differentiable one_ne_zero p)
           (hψ₂.1.differentiable one_ne_zero p),
    integral_add hψ₁.integrable_horizDiv.integrableOn hψ₂.integrable_horizDiv.integrableOn,
    hint1, zero_add]
  exact ofReal_setIntegral_le_horizPerim hE.measurableSet.nullMeasurableSet hψ₂

/-- **Exact horizontal perimeter of the Pansu annulus** `B_P^{2 R} \ closure B_P^R`:
`P_ℍ(B_P^{2 R} \ closure B_P^R) = 9 π² R³ / 2` for `R > 0`. -/
theorem horizPerim_pansuAnnulus {R : ℝ} (hR : 0 < R) :
    horizPerim (pansuBall (2 * R) \ closure (pansuBall R)) univ =
      ENNReal.ofReal (9 * π ^ 2 * R ^ 3 / 2) := by
  let B₁ := pansuBall R; let B_mid := pansuBall (3 * R / 2); let B₂ := pansuBall (2 * R)
  let A := B₂ \ closure B₁
  have hsub1 := closure_pansuBall_subset_pansuBall hR (by linarith : R < 3 * R / 2)
  have hsub2 := closure_pansuBall_subset_pansuBall (by positivity) (by linarith : 3 * R / 2 < 2 * R)
  have hcl_ae : volume (closure B₁ ∆ B₁) = 0 := by
    rw [show closure B₁ ∆ B₁ = frontier B₁ by
      ext p; rw [Set.mem_symmDiff, (isOpen_pansuBall R).frontier_eq, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim id fun ⟨hb, hnc⟩ ↦ absurd (subset_closure hb) hnc, Or.inl⟩]
    exact volume_frontier_pansuBall hR
  have hupper : horizPerim A univ ≤ horizPerim B₂ univ + horizPerim B₁ univ := by
    have h1 := horizPerim_sdiff_le isOpen_univ
      (isOpen_pansuBall (2 * R)).measurableSet.nullMeasurableSet
      (isClosed_closure (s := B₁)).measurableSet.nullMeasurableSet
    rwa [horizPerim_congr_ae MeasurableSet.univ
      (by rwa [inter_univ] : volume ((closure B₁ ∆ B₁) ∩ univ) = 0)] at h1
  have hlower : horizPerim B₁ univ + horizPerim B₂ univ ≤ horizPerim A univ := by
    let U₁ := B_mid; let U₂ := (closure B_mid)ᶜ
    have hU₁ : IsOpen U₁ := isOpen_pansuBall (3 * R / 2)
    have hU₂ : IsOpen U₂ := isClosed_closure.isOpen_compl
    have hA_U₁ : horizPerim A U₁ = horizPerim B₁ U₁ := by
      rw [horizPerim_congr_ae hU₁.measurableSet (F := (closure B₁)ᶜ) (by
            rw [show (A ∆ (closure B₁)ᶜ) ∩ U₁ = ∅ by
              ext p; simp only [A, U₁, mem_inter_iff, Set.mem_symmDiff, Set.mem_sdiff,
                mem_compl_iff, mem_empty_iff_false, iff_false]
              rintro ⟨⟨⟨_, hn1⟩, h1⟩ | ⟨hn1, hn2⟩, hm⟩
              · exact h1 hn1
              · exact hn2 ⟨hsub2 (subset_closure hm), hn1⟩, measure_empty]),
        horizPerim_congr_ae hU₁.measurableSet (F := B₁ᶜ)
          (measure_mono_null inter_subset_left (by rwa [compl_symmDiff_compl])),
        horizPerim_compl (isOpen_pansuBall R).measurableSet.nullMeasurableSet U₁]
    have hA_U₂ : horizPerim A U₂ = horizPerim B₂ U₂ := horizPerim_congr_ae hU₂.measurableSet (by
      rw [show (A ∆ B₂) ∩ U₂ = ∅ by
        ext p; simp only [A, U₂, mem_inter_iff, Set.mem_symmDiff, Set.mem_sdiff, mem_compl_iff,
          mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨h2, _⟩, hn2⟩ | ⟨h2, hn⟩, hnm⟩
        · exact hn2 h2
        · exact hn ⟨h2, fun h1 ↦ hnm (subset_closure (hsub1 h1))⟩, measure_empty])
    refine (add_le_add
      (hA_U₁ ▸ horizPerim_le_of_closure_subset (isOpen_pansuBall R) (isBounded_pansuBall R)
        hU₁ hsub1)
      (hA_U₂ ▸ horizPerim_le_of_compact_subset (isOpen_pansuBall (2 * R))
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure
          (isBounded_pansuBall (3 * R / 2)).closure) hsub2)).trans ?_
    rw [← horizPerim_union_of_disjoint A hU₁ hU₂ (disjoint_compl_right.mono_left subset_closure)]
    exact horizPerim_mono_open (subset_univ _)
  have hsum : horizPerim B₂ univ + horizPerim B₁ univ = ENNReal.ofReal (9 * π ^ 2 * R ^ 3 / 2) := by
    rw [horizPerim_pansuBall (by positivity : 0 < 2 * R), horizPerim_pansuBall hR,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact le_antisymm (hupper.trans_eq hsum)
    (((add_comm (horizPerim B₂ univ) (horizPerim B₁ univ)).symm.trans hsum).symm.trans_le hlower)

/-- Every Pansu annulus `B_P^{2 R} \ closure B_P^R` (`R > 0`) is an `ℍ`-Caccioppoli set. -/
theorem isCaccioppoliSet_pansuAnnulus {R : ℝ} (hR : 0 < R) :
    IsCaccioppoliSet (pansuBall (2 * R) \ closure (pansuBall R)) :=
  ⟨((isOpen_pansuBall (2 * R)).measurableSet.diff isClosed_closure.measurableSet).nullMeasurableSet,
    (measure_mono sdiff_subset).trans_lt (isCaccioppoliSet_pansuBall (by positivity)).2.1,
    by rw [horizPerim_pansuAnnulus hR]; exact ENNReal.ofReal_lt_top⟩

/-- **Negative witness for outward minimality**: for every `R > 0`, the Pansu annulus
`B_P^{2 R} \ closure B_P^R` is an `ℍ`-Caccioppoli set that is not outward minimizing in
`ℝ × ℝ × ℝ`, because filling its interior cavity produces `B_P^{2 R}` with strictly smaller
horizontal perimeter `4 π² R³ < 9 π² R³ / 2`. -/
theorem not_isOutwardMinimizing_pansuAnnulus {R : ℝ} (hR : 0 < R) :
    ¬ IsOutwardMinimizing (pansuBall (2 * R) \ closure (pansuBall R)) univ := fun hOM ↦ by
  have hle := hOM.2.2 (pansuBall (2 * R)) (isCaccioppoliSet_pansuBall (by positivity))
    sdiff_subset (subset_univ _)
  rw [horizPerim_pansuAnnulus hR, horizPerim_pansuBall (by positivity)] at hle
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle,
    show 0 < π ^ 2 * R ^ 3 by positivity]

end PansuPerimeter

end Heisenberg
