module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Rough Kernels on $\mathbb{R}^n$: Homogeneity, Spherical $L^s$ Norms, and Polar Integration

This module provides reusable harmonic-analysis foundations for degree-zero homogeneous rough
kernels on `EuclideanSpace ℝ (Fin n)`:

1. **Degree-zero homogeneity, spherical cancellation, and $L^s(S^{n-1})$ norms**
   (`IsHomogeneousDegZero`, `HasSphereZeroMean`, `eSphereLpNorm`, `sphereLpNorm`, `MemSphereLp`).
2. **Measurability transfer and polar-coordinate ball / radial-shell integration**
   (`IsHomogeneousDegZero.aestronglyMeasurable_volume`, `setLIntegral_ball_sub_enorm_rpow_eq`,
   `eLpNorm_ball_sub_eq`, `setLIntegral_radialShell_enorm_rpow_le`).
3. **Canonical coordinate rough kernel witness** (`coordRoughKernel`), proving degree-zero
   homogeneity, vanishing spherical mean, membership in $L^s(S^{n-1})$, and strict positivity of
   its spherical $L^s$ norm.

## Main declarations

* `MeasureTheory.IsHomogeneousDegZero`, `MeasureTheory.HasSphereZeroMean`,
  `MeasureTheory.eSphereLpNorm`, `MeasureTheory.sphereLpNorm`, `MeasureTheory.MemSphereLp`:
  rough-kernel predicates and spherical $L^s(S^{n-1})$ seminorms on `EuclideanSpace ℝ (Fin n)`.
* `MeasureTheory.IsHomogeneousDegZero.aestronglyMeasurable_volume`,
  `MeasureTheory.MemSphereLp.aestronglyMeasurable_volume`,
  `MeasureTheory.setLIntegral_ball_sub_enorm_rpow_eq`, `MeasureTheory.eLpNorm_ball_sub_eq`,
  `MeasureTheory.setLIntegral_radialShell_enorm_rpow_le`: measurability transfer and polar
  integration identities and bounds for degree-zero homogeneous kernels.
* `MeasureTheory.coordRoughKernel`, `MeasureTheory.isHomogeneousDegZero_coordRoughKernel`,
  `MeasureTheory.hasSphereZeroMean_coordRoughKernel`,
  `MeasureTheory.memSphereLp_coordRoughKernel`,
  `MeasureTheory.sphereLpNorm_coordRoughKernel_pos`,
  `MeasureTheory.one_half_le_coordRoughKernel`: canonical coordinate rough kernel witness.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Degree-Zero Homogeneous Kernels and `Lˢ(Sⁿ⁻¹)` Norms -/

section RoughKernels

/-- Positive homogeneity of degree zero on `EuclideanSpace ℝ (Fin n)`:
`Ω (r • x) = Ω x` for all `r > 0` and `x ∈ ℝⁿ`. -/
def IsHomogeneousDegZero {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 < r → ∀ x : EuclideanSpace ℝ (Fin n), Ω (r • x) = Ω x

/-- Vanishing spherical mean on `Sⁿ⁻¹` with respect to surface measure
`(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere`. -/
def HasSphereZeroMean {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Ω u
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0

/-- Extended `Lˢ(Sⁿ⁻¹)` seminorm (`ℝ≥0∞`-valued) of `Ω` on the unit sphere `Sⁿ⁻¹`. -/
noncomputable def eSphereLpNorm {n : ℕ} (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u) (ENNReal.ofReal s)
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Real-valued `Lˢ(Sⁿ⁻¹)` seminorm `(eSphereLpNorm s Ω).toReal` on the unit sphere `Sⁿ⁻¹`. -/
noncomputable def sphereLpNorm {n : ℕ} (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (eSphereLpNorm s Ω).toReal

/-- Membership of `Ω` in `Lˢ(Sⁿ⁻¹)`: `toSphere`-a.e. strong measurability and finite seminorm. -/
def MemSphereLp {n : ℕ} (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∧ eSphereLpNorm s Ω < ⊤

section BasicAPI

variable {n : ℕ}

theorem isHomogeneousDegZero_def (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHomogeneousDegZero Ω =
      (∀ ⦃r : ℝ⦄, 0 < r → ∀ x : EuclideanSpace ℝ (Fin n), Ω (r • x) = Ω x) := rfl

@[grind =] theorem isHomogeneousDegZero_iff {Ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsHomogeneousDegZero Ω ↔
      ∀ ⦃r : ℝ⦄, 0 < r → ∀ x : EuclideanSpace ℝ (Fin n), Ω (r • x) = Ω x := Iff.rfl

theorem IsHomogeneousDegZero.apply_smul {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsHomogeneousDegZero Ω) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n)) :
    Ω (r • x) = Ω x := hΩ hr x

/-- A degree-zero homogeneous function agrees on `x ≠ 0` with its value at `‖x‖⁻¹ • x`. -/
theorem IsHomogeneousDegZero.apply_norm_inv_smul {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsHomogeneousDegZero Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Ω (‖x‖⁻¹ • x) = Ω x := hΩ (inv_pos.mpr (norm_pos_iff.mpr hx)) x

@[simp] theorem isHomogeneousDegZero_const (c : ℝ) :
    IsHomogeneousDegZero (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := fun _ _ _ ↦ rfl

@[simp] theorem isHomogeneousDegZero_zero :
    IsHomogeneousDegZero (0 : EuclideanSpace ℝ (Fin n) → ℝ) := fun _ _ _ ↦ rfl

theorem IsHomogeneousDegZero.neg {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsHomogeneousDegZero Ω) : IsHomogeneousDegZero (-Ω) :=
  fun _ hr x ↦ congrArg Neg.neg (hΩ hr x)

theorem IsHomogeneousDegZero.abs {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsHomogeneousDegZero Ω) : IsHomogeneousDegZero (fun x ↦ |Ω x|) :=
  fun _ hr x ↦ by dsimp only; rw [hΩ hr x]

theorem hasSphereZeroMean_def (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasSphereZeroMean Ω = (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Ω u
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) := rfl

@[grind =] theorem hasSphereZeroMean_iff {Ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasSphereZeroMean Ω ↔ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Ω u
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := Iff.rfl

@[simp] theorem hasSphereZeroMean_zero : HasSphereZeroMean (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
  simp [hasSphereZeroMean_def]

theorem HasSphereZeroMean.neg {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : HasSphereZeroMean Ω) : HasSphereZeroMean (-Ω) := by
  rw [hasSphereZeroMean_iff] at hΩ ⊢; simpa [Pi.neg_apply, integral_neg] using hΩ

theorem eSphereLpNorm_def (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    eSphereLpNorm s Ω =
      eLpNorm (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u) (ENNReal.ofReal s)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

@[simp, grind =] theorem eSphereLpNorm_zero (s : ℝ) :
    eSphereLpNorm s (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by simp [eSphereLpNorm_def]

@[simp, grind =] theorem eSphereLpNorm_neg (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    eSphereLpNorm s (-Ω) = eSphereLpNorm s Ω :=
  eLpNorm_neg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u) _ _

theorem eSphereLpNorm_const_smul (s c : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    eSphereLpNorm s (c • Ω) = ‖c‖ₑ * eSphereLpNorm s Ω :=
  eLpNorm_const_smul c (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u) _ _

/-- Express `eSphereLpNorm s Ω` via the spherical `lintegral` when `0 < s`. -/
theorem eSphereLpNorm_eq_lintegral_rpow {s : ℝ} (hs : 0 < s) {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmeas : AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    eSphereLpNorm s Ω =
      (∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Ω u‖ₑ ^ s
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ^ (1 / s) := by
  rw [eSphereLpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hs.le]

theorem sphereLpNorm_def (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    sphereLpNorm s Ω = (eSphereLpNorm s Ω).toReal := rfl

@[simp, grind =] theorem sphereLpNorm_zero (s : ℝ) :
    sphereLpNorm s (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by simp [sphereLpNorm_def]

@[simp, grind =] theorem sphereLpNorm_neg (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    sphereLpNorm s (-Ω) = sphereLpNorm s Ω := by simp [sphereLpNorm_def]

theorem sphereLpNorm_nonneg (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ sphereLpNorm s Ω := ENNReal.toReal_nonneg

theorem ofReal_sphereLpNorm {s : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : eSphereLpNorm s Ω < ⊤) : ENNReal.ofReal (sphereLpNorm s Ω) = eSphereLpNorm s Ω :=
  ENNReal.ofReal_toReal h.ne

theorem memSphereLp_def (s : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemSphereLp s Ω =
      (AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∧ eSphereLpNorm s Ω < ⊤) := rfl

@[simp, grind =] theorem memSphereLp_iff {s : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemSphereLp s Ω ↔
      AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∧ eSphereLpNorm s Ω < ⊤ := Iff.rfl

theorem MemSphereLp.aestronglyMeasurable {s : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemSphereLp s Ω) :
    AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := h.1

theorem MemSphereLp.eSphereLpNorm_lt_top {s : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemSphereLp s Ω) : eSphereLpNorm s Ω < ⊤ := h.2

theorem MemSphereLp.eSphereLpNorm_ne_top {s : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemSphereLp s Ω) : eSphereLpNorm s Ω ≠ ⊤ := h.2.ne

theorem MemSphereLp.ofReal_sphereLpNorm {s : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemSphereLp s Ω) : ENNReal.ofReal (sphereLpNorm s Ω) = eSphereLpNorm s Ω :=
  MeasureTheory.ofReal_sphereLpNorm h.2

/-- The zero function belongs to `MemSphereLp s` for every `s : ℝ`. -/
theorem MemSphereLp.zero (s : ℝ) : MemSphereLp s (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

theorem MemSphereLp.neg {s : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemSphereLp s Ω) :
    MemSphereLp s (-Ω) := ⟨h.1.neg, by simpa using h.2⟩

/-- Convert an `eLpNorm` upper bound into a real Bochner-integral `Lˢ` power bound. -/
theorem rpow_integral_abs_rpow_eq_toReal_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : ℝ} (hs : 0 < s) {g : α → ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_lt : eLpNorm g (ENNReal.ofReal s) μ < ⊤) :
    (∫ y, |g y| ^ s ∂μ) ^ (1 / s) = (eLpNorm g (ENNReal.ofReal s) μ).toReal := by
  have hp0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hlint_lt : ∫⁻ y, ‖g y‖ₑ ^ s ∂μ < ⊤ := by
    simpa [ENNReal.toReal_ofReal hs.le] using
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top hg_lt
  have h_ofReal : ∀ y, ENNReal.ofReal (|g y| ^ s) = ‖g y‖ₑ ^ s := fun y ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]
  have hg_abs_meas : AEStronglyMeasurable (fun y ↦ |g y| ^ s) μ :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hs.le).comp_aestronglyMeasurable hg_meas
  have hint : Integrable (fun y ↦ |g y| ^ s) μ := by
    refine ⟨hg_abs_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have heq : ∀ y, ‖|g y| ^ s‖ₑ = ‖g y‖ₑ ^ s := fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), h_ofReal]
    simpa only [heq] using hlint_lt
  have h_int_eq : ∫ y, |g y| ^ s ∂μ = (∫⁻ y, ‖g y‖ₑ ^ s ∂μ).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun y ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun y ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    simp_rw [h_ofReal]
  rw [h_int_eq, ENNReal.toReal_rpow,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg_meas,
    ENNReal.toReal_ofReal hs.le]

/-- Real-valued Bochner integral representation of `sphereLpNorm s Ω` when `0 < s`. -/
theorem MemSphereLp.sphereLpNorm_eq_integral_rpow {s : ℝ} (hs : 0 < s)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hMem : MemSphereLp s Ω) :
    sphereLpNorm s Ω =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |Ω u| ^ s
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ^ (1 / s) :=
  (rpow_integral_abs_rpow_eq_toReal_eLpNorm hs hMem.1 hMem.2).symm

end BasicAPI

/-! ### 2. Measurability Transfer and Polar Integration -/

section PolarAndMeasurability

variable {n : ℕ} [NeZero n]

private lemma nontrivial_euclideanSpace : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)

/-- Measurability transfer from `Sⁿ⁻¹` to Lebesgue measure on `ℝⁿ` (`n ≥ 1`) for degree-zero
homogeneous kernels. -/
theorem IsHomogeneousDegZero.aestronglyMeasurable_volume {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    AEStronglyMeasurable Ω (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  let μ : Measure E := volume
  have hprod : AEStronglyMeasurable (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ Ω (p.1 : E))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :=
    hmeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hcomap : AEStronglyMeasurable (Ω ∘ (Subtype.val : ({0}ᶜ : Set E) → E))
      (μ.comap Subtype.val) := by
    refine (hprod.comp_quasiMeasurePreserving
      μ.measurePreserving_homeomorphUnitSphereProd.quasiMeasurePreserving).congr
      (ae_of_all _ fun x ↦ ?_)
    have hrad := TauCeti.homeomorphUnitSphereProd_snd_smul_fst x
    simpa only [Function.comp_apply, hrad] using
      (hΩ (homeomorphUnitSphereProd E x).2.2 ((homeomorphUnitSphereProd E x).1 : E)).symm
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  have hmap := hemb.aestronglyMeasurable_map_iff.mpr hcomap
  simpa only [hemb.map_comap, Subtype.range_coe, restrict_compl_singleton, μ] using hmap

/-- Every degree-zero homogeneous `Ω ∈ Lˢ(Sⁿ⁻¹)` is Lebesgue-a.e. strongly measurable on `ℝⁿ`. -/
theorem MemSphereLp.aestronglyMeasurable_volume {s : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hMem : MemSphereLp s Ω) (hΩ : IsHomogeneousDegZero Ω) :
    AEStronglyMeasurable Ω (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  hΩ.aestronglyMeasurable_volume hMem.1

private lemma setLIntegral_radial_enorm_rpow_eq {I : Set ℝ} (hI : MeasurableSet I) (s : ℝ)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫⁻ u in {u : EuclideanSpace ℝ (Fin n) | ‖u‖ ∈ I}, ‖Ω u‖ₑ ^ s =
      (Measure.volumeIoiPow (n - 1) ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' I)) *
        ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Ω θ‖ₑ ^ s
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  let μ : Measure E := volume
  let S : Set E := {u : E | ‖u‖ ∈ I}
  have hS : MeasurableSet S := hI.preimage continuous_norm.measurable
  let F : E → ℝ≥0∞ := S.indicator (fun u ↦ ‖Ω u‖ₑ ^ s)
  have h1 : ∫⁻ u in S, ‖Ω u‖ₑ ^ s ∂μ = ∫⁻ u : ({0}ᶜ : Set E), F u ∂(μ.comap Subtype.val) := by
    rw [← lintegral_indicator hS, lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl,
      restrict_compl_singleton]
  have h2 : ∫⁻ u : ({0}ᶜ : Set E), F u ∂(μ.comap Subtype.val) =
      ∫⁻ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ),
        (‖Ω (p.1 : E)‖ₑ ^ s) * (((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' I).indicator 1 p.2)
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      (homeomorphUnitSphereProd E).measurableEmbedding]
    refine lintegral_congr fun x ↦ ?_
    have hrad := TauCeti.homeomorphUnitSphereProd_snd_smul_fst x
    set p := homeomorphUnitSphereProd E x
    have hp_pos : 0 < (p.2 : ℝ) := p.2.2
    have hnorm : ‖(x : E)‖ = (p.2 : ℝ) := by
      rw [← hrad, norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_of_nonneg hp_pos.le]
    have hval : Ω (x : E) = Ω (p.1 : E) := by rw [← hrad, hΩ hp_pos (p.1 : E)]
    by_cases hmem : (p.2 : ℝ) ∈ I
    · have hxS : (x : E) ∈ S := by simpa [S, hnorm] using hmem
      simp [F, hxS, (show p.2 ∈ (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' I from hmem), hval]
    · have hxS : (x : E) ∉ S := by simpa [S, hnorm] using hmem
      simp [F, hxS, (show p.2 ∉ (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' I from hmem)]
  have hf₁ : AEMeasurable (fun θ : Metric.sphere (0 : E) 1 ↦ ‖Ω θ‖ₑ ^ s) μ.toSphere :=
    hmeas.eNorm.pow_const s
  have hf₂ : AEMeasurable
      (((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' I).indicator (1 : Ioi (0 : ℝ) → ℝ≥0∞))
      (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
    (measurable_one.indicator (hI.preimage measurable_subtype_coe)).aemeasurable
  rw [show (volume : Measure E) = μ from rfl, h1, h2, lintegral_prod_mul hf₁ hf₂,
    lintegral_indicator_one (hI.preimage measurable_subtype_coe), finrank_euclideanSpace_fin,
    mul_comm]

/-- Translated polar-coordinate `lintegral` formula on `Metric.ball x R` (`R > 0`) for
`y ↦ ‖Ω (x - y)‖ₑ ^ s` when `Ω` is positively homogeneous of degree zero on `ℝⁿ` (`n ≥ 1`). -/
theorem setLIntegral_ball_sub_enorm_rpow_eq (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (s : ℝ) {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫⁻ y in Metric.ball x R, ‖Ω (x - y)‖ₑ ^ s =
      ENNReal.ofReal (R ^ n / n) *
        ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Ω u‖ₑ ^ s
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun u ↦ ‖Ω u‖ₑ ^ s)
  have hsub : ∫⁻ y in Metric.ball x R, ‖Ω (x - y)‖ₑ ^ s = ∫⁻ y, g (x - y) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    have hmem : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ↔ y ∈ Metric.ball x R := by
      rw [mem_ball_zero_iff, Metric.mem_ball, dist_comm, dist_eq_norm]
    by_cases hy : y ∈ Metric.ball x R <;> simp [g, hy, hmem]
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R =
      {u : EuclideanSpace ℝ (Fin n) | ‖u‖ ∈ Iio R} := by ext u; simp
  have hpre : (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Iio R = Iio ⟨R, hR⟩ := rfl
  have hn : 1 ≤ n := NeZero.pos n
  rw [hsub, lintegral_sub_left_eq_self g x, lintegral_indicator measurableSet_ball, hball,
    setLIntegral_radial_enorm_rpow_eq measurableSet_Iio s hΩ hmeas, hpre,
    Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one,
    sub_add_cancel]

/-- Exact `eLpNorm` identity on `Metric.ball x R` (`R > 0`, `s > 0`) for `y ↦ Ω (x - y)`. -/
theorem eLpNorm_ball_sub_eq (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : 0 < s) {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    eLpNorm (fun y ↦ Ω (x - y)) (ENNReal.ofReal s) (volume.restrict (Metric.ball x R)) =
      ENNReal.ofReal ((R ^ n / n) ^ (1 / s)) * eSphereLpNorm s Ω := by
  have hp0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hΩ_sub : AEStronglyMeasurable (fun y ↦ Ω (x - y)) volume :=
    (hΩ.aestronglyMeasurable_volume hmeas).comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hΩ_sub.restrict,
    ENNReal.toReal_ofReal hs.le, setLIntegral_ball_sub_enorm_rpow_eq x hR s hΩ hmeas,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ R ^ n / (n : ℝ)) (by positivity),
    eSphereLpNorm_eq_lintegral_rpow hs hmeas]

/-- Centered radial-shell `lintegral` bound around `0` for `0 ≤ r₁ ≤ r₂` and degree-zero
homogeneous `Ω` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`). -/
theorem setLIntegral_radialShell_enorm_rpow_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (s : ℝ)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω θ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫⁻ u in {u : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ r₂}, ‖Ω u‖ₑ ^ s ≤
      ENNReal.ofReal (r₂ ^ (n - 1) * (r₂ - r₁)) *
        ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Ω θ‖ₑ ^ s
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  change ∫⁻ u in {u : EuclideanSpace ℝ (Fin n) | ‖u‖ ∈ Icc r₁ r₂}, ‖Ω u‖ₑ ^ s ≤ _
  rw [setLIntegral_radial_enorm_rpow_eq measurableSet_Icc s hΩ hmeas]
  gcongr
  let J : Set (Ioi (0 : ℝ)) := (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Icc r₁ r₂
  have hJ : MeasurableSet J := measurableSet_Icc.preimage measurable_subtype_coe
  have hind : J.indicator (1 : Ioi (0 : ℝ) → ℝ≥0∞) =
      fun r : Ioi (0 : ℝ) ↦ (Icc r₁ r₂).indicator 1 (r : ℝ) := rfl
  have hrad_eq : Measure.volumeIoiPow (n - 1) J =
      ∫⁻ r in Ioi (0 : ℝ), (Icc r₁ r₂).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1))) r := by
    rw [← lintegral_indicator_one hJ, hind, TauCeti.lintegral_volumeIoiPow]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    by_cases hmem : r ∈ Icc r₁ r₂ <;> simp [hmem]
  have hrad_le : ∫⁻ r in Ioi (0 : ℝ),
        (Icc r₁ r₂).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1))) r ≤
      ∫⁻ r, (Icc r₁ r₂).indicator (fun _ : ℝ ↦ ENNReal.ofReal (r₂ ^ (n - 1))) r := by
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun r ↦ ?_)
    by_cases hmem : r ∈ Icc r₁ r₂
    · simp only [indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hr₁.trans hmem.1) hmem.2 (n - 1))
    · simp [indicator_of_notMem hmem]
  calc Measure.volumeIoiPow (n - 1) J
    _ ≤ ∫⁻ r, (Icc r₁ r₂).indicator (fun _ : ℝ ↦ ENNReal.ofReal (r₂ ^ (n - 1))) r :=
        hrad_eq.trans_le hrad_le
    _ = ENNReal.ofReal (r₂ ^ (n - 1)) * volume (Icc r₁ r₂) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    _ = ENNReal.ofReal (r₂ ^ (n - 1) * (r₂ - r₁)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (pow_nonneg (hr₁.trans hr) _)]

end PolarAndMeasurability

end RoughKernels

/-! ### 3. Canonical Benchmark Rough Kernel -/

section BenchmarkRoughKernel

/-- The `i`-th normalized coordinate rough kernel `x ↦ x i / ‖x‖` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordRoughKernel (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x i / ‖x‖

theorem coordRoughKernel_def (n : ℕ) (i : Fin n) :
    coordRoughKernel n i = fun x ↦ x i / ‖x‖ := rfl

@[simp, grind =] theorem coordRoughKernel_apply (n : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordRoughKernel n i x = x i / ‖x‖ := rfl

/-- `coordRoughKernel n i` vanishes at the origin. -/
theorem coordRoughKernel_zero (n : ℕ) (i : Fin n) : coordRoughKernel n i 0 = 0 := by simp

/-- `coordRoughKernel n i` is odd on `ℝⁿ`. -/
theorem coordRoughKernel_neg (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordRoughKernel n i (-x) = -coordRoughKernel n i x := by simp [neg_div]

/-- Pointwise bound `|coordRoughKernel n i x| ≤ 1` for all `x ∈ ℝⁿ`. -/
theorem abs_coordRoughKernel_le_one (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    |coordRoughKernel n i x| ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [coordRoughKernel_apply, abs_div, abs_of_pos (norm_pos_iff.mpr hx),
      div_le_one (norm_pos_iff.mpr hx)]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- `coordRoughKernel n i` is positively homogeneous of degree zero on `ℝⁿ`. -/
theorem isHomogeneousDegZero_coordRoughKernel (n : ℕ) (i : Fin n) :
    IsHomogeneousDegZero (coordRoughKernel n i) := fun r hr x ↦ by
  simp only [coordRoughKernel_apply, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr.le, mul_div_mul_left _ _ hr.ne']

/-- `coordRoughKernel n i` has zero mean on `Sⁿ⁻¹` by antipodal invariance of `toSphere`. -/
theorem hasSphereZeroMean_coordRoughKernel (n : ℕ) (i : Fin n) :
    HasSphereZeroMean (coordRoughKernel n i) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let negIso : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map negIso fun x hx ↦ by simpa using hx
  have hg_inv : Function.LeftInverse g g := fun u ↦ Subtype.ext (neg_neg u.1)
  have hg_emb : MeasurableEmbedding g :=
    (negIso.continuous.measurable.subtype_map _).measurableEmbedding hg_inv.injective
  have hmp : MeasurePreserving g μ.toSphere μ.toSphere :=
    ⟨negIso.continuous.measurable.subtype_map _,
      (negIso.map_toSphere μ).trans (congrArg Measure.toSphere (Measure.map_neg_eq_self μ))⟩
  let f : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ coordRoughKernel n i u
  have hint_eq : ∫ u, f u ∂μ.toSphere = -∫ u, f u ∂μ.toSphere :=
    calc ∫ u, f u ∂μ.toSphere
      _ = ∫ u, f (g u) ∂μ.toSphere := (hmp.integral_comp hg_emb f).symm
      _ = ∫ u, -f u ∂μ.toSphere :=
          integral_congr_ae (ae_of_all _ fun u ↦ coordRoughKernel_neg n i u.1)
      _ = -∫ u, f u ∂μ.toSphere := integral_neg f
  rw [hasSphereZeroMean_iff]; linarith

private lemma continuous_coordRoughKernel_sphere (n : ℕ) (i : Fin n) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      coordRoughKernel n i u) := by
  have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ coordRoughKernel n i u) =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ∘ Subtype.val := by
    ext u; simp [coordRoughKernel_apply, norm_eq_of_mem_sphere u]
  rw [heq]; exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_subtype_val

/-- `coordRoughKernel n i` belongs to `Lˢ(Sⁿ⁻¹)` for every `s : ℝ` (in particular for `0 < s`). -/
theorem memSphereLp_coordRoughKernel (n : ℕ) (i : Fin n) (s : ℝ) :
    MemSphereLp s (coordRoughKernel n i) := by
  have hmeas : AEStronglyMeasurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ coordRoughKernel n i u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    (continuous_coordRoughKernel_sphere n i).aestronglyMeasurable
  exact ⟨hmeas, (MemLp.of_bound hmeas 1 (ae_of_all _ fun u ↦ by
    simpa only [Real.norm_eq_abs] using abs_coordRoughKernel_le_one n i u)).eLpNorm_lt_top⟩

/-- Lower bound `1 / 2 ≤ coordRoughKernel n i x` on `{x ≠ 0 : (1 / 2) * ‖x‖ ≤ x i}`. -/
theorem one_half_le_coordRoughKernel {n : ℕ} (i : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx_cone : (1 / 2 : ℝ) * ‖x‖ ≤ x i) (hx0 : x ≠ 0) :
    (1 / 2 : ℝ) ≤ coordRoughKernel n i x := by
  rwa [coordRoughKernel_apply, le_div_iff₀ (norm_pos_iff.mpr hx0)]

/-- For `0 < s`, the spherical `Lˢ(Sⁿ⁻¹)` norm of `coordRoughKernel n i` is strictly positive. -/
theorem sphereLpNorm_coordRoughKernel_pos {n : ℕ} (i : Fin n) {s : ℝ} (hs : 0 < s) :
    0 < sphereLpNorm s (coordRoughKernel n i) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let e : E := EuclideanSpace.basisFun (Fin n) ℝ i
  have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
  let u₀ : Metric.sphere (0 : E) 1 := ⟨e, by simp [he_norm]⟩
  let U : Set (Metric.sphere (0 : E) 1) := Metric.ball u₀ (1 / 2)
  have hU_pos : 0 < μ.toSphere U :=
    Metric.isOpen_ball.measure_pos μ.toSphere (Metric.nonempty_ball.mpr (by norm_num))
  have hU_lower : ∀ u ∈ U, ENNReal.ofReal ((1 / 2 : ℝ) ^ s) ≤ ‖coordRoughKernel n i u‖ₑ ^ s := by
    intro u hu
    have hdist : ‖(u : E) - e‖ < 1 / 2 := by
      simpa [U, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, u₀] using hu
    have hinner : inner ℝ e ((u : E) - e) = (u : E) i - 1 := by
      rw [inner_sub_right, EuclideanSpace.basisFun_inner, real_inner_self_eq_norm_sq, he_norm,
        one_pow]
    have hcs : |(u : E) i - 1| ≤ ‖(u : E) - e‖ := by
      simpa only [hinner, he_norm, one_mul] using abs_real_inner_le_norm e ((u : E) - e)
    have hui : (1 / 2 : ℝ) ≤ (u : E) i := by linarith [(abs_lt.mp (hcs.trans_lt hdist)).1]
    have hval : (1 / 2 : ℝ) ≤ coordRoughKernel n i u := by
      simpa [coordRoughKernel_apply, norm_eq_of_mem_sphere u] using hui
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hval.trans (le_abs_self _))) hs.le
  have hlint_pos : 0 < ∫⁻ u : Metric.sphere (0 : E) 1, ‖coordRoughKernel n i u‖ₑ ^ s ∂μ.toSphere :=
    calc 0 < ENNReal.ofReal ((1 / 2 : ℝ) ^ s) * μ.toSphere U :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hU_pos.ne'
      _ = ∫⁻ _ in U, ENNReal.ofReal ((1 / 2 : ℝ) ^ s) ∂μ.toSphere := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in U, ‖coordRoughKernel n i u‖ₑ ^ s ∂μ.toSphere :=
          setLIntegral_mono' measurableSet_ball hU_lower
      _ ≤ ∫⁻ u, ‖coordRoughKernel n i u‖ₑ ^ s ∂μ.toSphere := setLIntegral_le_lintegral _ _
  have heLp_pos : 0 < eSphereLpNorm s (coordRoughKernel n i) := by
    rw [eSphereLpNorm_eq_lintegral_rpow hs (memSphereLp_coordRoughKernel n i s).1]
    exact ENNReal.rpow_pos_of_nonneg hlint_pos (by positivity)
  exact ENNReal.toReal_pos heLp_pos.ne' (memSphereLp_coordRoughKernel n i s).2.ne

end BenchmarkRoughKernel

end MeasureTheory
