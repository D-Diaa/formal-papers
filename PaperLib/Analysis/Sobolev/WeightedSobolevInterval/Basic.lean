module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Space $H^2(a, b) \cap H_0^1(a, b)$ on Bounded Intervals

This module builds the canonical Hilbert-Sobolev space $H^2(a, b) \cap H_0^1(a, b)$ on a real
interval `(a, b)`, its projections, continuous representatives, Poincaré estimates, weak
integration by parts with `C¹` compositions, classical `C²` constructors, and Dirichlet sine
modes.

## Main declarations

* `PaperLib.WeightedSobolevInterval.h2CapH01Submodule`,
  `PaperLib.WeightedSobolevInterval.H2CapH01`: the closed subspace $H^2(a, b) \cap H_0^1(a, b)$
  inside `Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2` and its submodule carrier type.
* `PaperLib.WeightedSobolevInterval.H2CapH01.subtypeL`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.lowerOrderL`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.valL`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.deriv1L`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.deriv1L1`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.deriv2L`:
  canonical continuous linear projections into `W^{2,2}`, `H_0^1`, `L^2`, and `L^1`.
* `PaperLib.WeightedSobolevInterval.H2CapH01.valRepresentativeL`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.deriv1RepresentativeL`:
  continuous representatives on `[a, b]` with endpoint vanishing and classical differentiability.
* `PaperLib.WeightedSobolevInterval.H2CapH01.ext`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.ext_val`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.ext_deriv1`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.ext_deriv2`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.norm_sq_eq`:
  extensionality and the exact
  squared-norm decomposition `‖u‖² = ‖valL u‖² + ‖deriv1L u‖² + ‖deriv2L u‖²`.
* `PaperLib.WeightedSobolevInterval.H2CapH01.norm_lowerOrderL_le`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.norm_deriv1L_le`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.norm_valL_le`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.norm_le_mul_norm_deriv2L`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.deriv2L_injective`: Poincaré inequalities and
  injectivity of `deriv2L`.
* `PaperLib.WeightedSobolevInterval.intervalIntegral_eq_setIntegral_Ioo`,
  `PaperLib.WeightedSobolevInterval.W1p.integral_gradient_mul_value_eq_neg`,
  `PaperLib.WeightedSobolevInterval.W1p.exists_value_gradient_ae_eq_contDiffComp_of_boundedDeriv`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.integral_deriv_comp_mul_val_eq_neg`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.intervalIntegral_deriv_comp_mul_val_eq_neg`: weak
  integration by parts and `C¹` chain rule without vanishing at zero.
* `PaperLib.WeightedSobolevInterval.H2CapH01.ofContDiffOn`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.sinMode`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.linearIndependent_sinMode`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.not_finiteDimensional`:
  classical `C²` constructor and Dirichlet sine modes witnessing infinite dimensionality.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib

namespace WeightedSobolevInterval

/-! ### Section 1: The closed subspace `H²(a, b) ∩ H₀¹(a, b)` -/

section Subspace

/-- The closed `ℝ`-submodule `H²(a, b) ∩ H₀¹(a, b)` inside `W^{2,2}(a, b)`, defined as the
preimage of `W^{1,2}_0(a, b)` under the continuous lower-order projection `Wkp.lowerOrderL 1`. -/
def h2CapH01Submodule (a b : ℝ) : ClosedSubmodule ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :=
  (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).comap
    (Wkp.lowerOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1)

/-- Definitional expansion of `PaperLib.WeightedSobolevInterval.h2CapH01Submodule`. -/
theorem h2CapH01Submodule_def (a b : ℝ) :
    h2CapH01Submodule a b =
      (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).comap
        (Wkp.lowerOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1) := by rfl

/-- Membership in `PaperLib.WeightedSobolevInterval.h2CapH01Submodule` is membership of the
first-order part in `W^{1,2}_0(a, b)`. -/
@[grind =]
theorem mem_h2CapH01Submodule_iff {a b : ℝ} (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    u ∈ h2CapH01Submodule a b ↔
      Wkp.lowerOrder 1 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
  rw [h2CapH01Submodule_def, ← Wkp.lowerOrderL_apply]
  rfl

/-- The Sobolev space `H²(a, b) ∩ H₀¹(a, b)` on an open interval `(a, b)`. -/
abbrev H2CapH01 (a b : ℝ) := (h2CapH01Submodule a b).toSubmodule

namespace H2CapH01

/-- Shortcut normed additive group instance on `PaperLib.WeightedSobolevInterval.H2CapH01`. -/
instance instNormedAddCommGroup (a b : ℝ) : NormedAddCommGroup (H2CapH01 a b) := inferInstance

/-- Shortcut normed `ℝ`-vector space instance on `PaperLib.WeightedSobolevInterval.H2CapH01`. -/
instance instNormedSpace (a b : ℝ) : NormedSpace ℝ (H2CapH01 a b) := inferInstance

/-- Completeness of `PaperLib.WeightedSobolevInterval.H2CapH01`, inherited as a closed subspace
of `W^{2,2}(a, b)`. -/
instance instCompleteSpace (a b : ℝ) : CompleteSpace (H2CapH01 a b) :=
  (h2CapH01Submodule a b).isClosed.completeSpace_coe

/-- `PaperLib.WeightedSobolevInterval.H2CapH01` is nonempty, containing the zero function. -/
instance instNonempty (a b : ℝ) : Nonempty (H2CapH01 a b) := ⟨0⟩

end H2CapH01

end Subspace

/-! ### Section 2: Projections, representatives, extensionality, and Poincaré bounds -/

namespace H2CapH01

section Projections

variable {a b : ℝ}

/-- The norm on `PaperLib.WeightedSobolevInterval.H2CapH01` agrees with the `W^{2,2}(a, b)` norm
of its coercion. -/
@[simp]
theorem norm_coe (u : H2CapH01 a b) :
    ‖(u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)‖ = ‖u‖ := by rfl

/-- Continuous linear inclusion of `H²(a, b) ∩ H₀¹(a, b)` into `W^{2,2}(a, b)`. -/
def subtypeL : H2CapH01 a b →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 :=
  (h2CapH01Submodule a b).toSubmodule.subtypeL

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.subtypeL`. -/
theorem subtypeL_def :
    subtypeL (a := a) (b := b) = (h2CapH01Submodule a b).toSubmodule.subtypeL := by rfl

@[grind =]
theorem subtypeL_apply (u : H2CapH01 a b) :
    subtypeL u = (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) := by
  rw [subtypeL_def, Submodule.subtypeL_apply]

/-- Continuous linear projection from `H²(a, b) ∩ H₀¹(a, b)` to `W^{1,2}_0(a, b)`. -/
def lowerOrderL : H2CapH01 a b →L[ℝ] W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  ((Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1).comp
      subtypeL).codRestrict (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule
    fun u ↦ by
      rw [ContinuousLinearMap.comp_apply, subtypeL_apply, Wkp.firstOrderL_apply,
        Wkp.firstOrder_one]
      exact (mem_h2CapH01Submodule_iff _).1 u.2

@[grind =]
theorem coe_lowerOrderL (u : H2CapH01 a b) :
    (lowerOrderL u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) := by
  change (Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1)
    (subtypeL u) = _
  rw [subtypeL_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_one]

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.lowerOrderL`. -/
theorem lowerOrderL_def (u : H2CapH01 a b) :
    lowerOrderL u =
      ⟨Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2),
        (mem_h2CapH01Submodule_iff _).1 u.2⟩ :=
  Subtype.ext (coe_lowerOrderL u)

/-- Continuous linear projection to the `L²(a, b)` value component. -/
def valL : H2CapH01 a b →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (Wkp.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 2).comp subtypeL

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.valL`. -/
theorem valL_def :
    valL (a := a) (b := b) =
      (Wkp.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 2).comp
        subtypeL := by rfl

@[grind =]
theorem valL_apply (u : H2CapH01 a b) :
    valL u = Wkp.value 2 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) := by
  rw [valL_def, ContinuousLinearMap.comp_apply, subtypeL_apply, Wkp.valueL_apply]

/-- Continuous linear projection to the `L²(a, b)` weak first derivative. -/
def deriv1L : H2CapH01 a b →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  W1p.gradientL.comp
    ((Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1).comp
      subtypeL)

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.deriv1L`. -/
theorem deriv1L_def :
    deriv1L (a := a) (b := b) =
      W1p.gradientL.comp
        ((Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1).comp
          subtypeL) := by rfl

@[grind =]
theorem deriv1L_apply (u : H2CapH01 a b) :
    deriv1L u = W1p.gradient (Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)) := by
  rw [deriv1L_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, subtypeL_apply,
    Wkp.firstOrderL_apply, W1p.gradientL_apply, Wkp.firstOrder_one]

private lemma measureUniv_rpow_half_eq_sqrt (a b : ℝ) :
    ((volume.restrict (Ioo a b) univ) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      √(max (b - a) 0) := by
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rcases le_or_gt a b with hab | hba
  · rw [Real.volume_Ioo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
      max_eq_left (sub_nonneg.2 hab)]
  · rw [Ioo_eq_empty_of_le hba.le, measure_empty, ENNReal.zero_rpow_of_pos (by norm_num),
      ENNReal.toReal_zero, max_eq_right (sub_nonpos.2 hba.le), Real.zero_rpow (by norm_num)]

private def lpTwoToLpOneL (a b : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo a b)) :=
  let _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.1, Lp.antitone (by norm_num) f.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (√(max (b - a) 0))
    fun f ↦ by
      change ‖(⟨f.1, Lp.antitone (by norm_num) f.2⟩ : Lp ℝ 1 (volume.restrict (Ioo a b)))‖ ≤ _
      have h1 : ‖(⟨f.1, Lp.antitone (by norm_num) f.2⟩ : Lp ℝ 1 (volume.restrict (Ioo a b)))‖ =
          ∫ x in Ioo a b, ‖f x‖ := L1.norm_eq_integral_norm _
      have h2 := Lp.integral_norm_le_mul_norm f
      rw [h1]
      exact h2.trans_eq (by rw [measureUniv_rpow_half_eq_sqrt])

/-- Continuous linear projection sending the weak first derivative to `L¹(a, b)`. -/
def deriv1L1 : H2CapH01 a b →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo a b)) :=
  (lpTwoToLpOneL a b).comp deriv1L

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.deriv1L1`. -/
theorem deriv1L1_def (u : H2CapH01 a b) :
    deriv1L1 u =
      let _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
      ⟨(deriv1L u).1, Lp.antitone (by norm_num) (deriv1L u).2⟩ := by rfl

/-- Almost everywhere on `(a, b)`, `deriv1L1 u` agrees with `deriv1L u`. -/
theorem deriv1L1_ae_eq_deriv1L (u : H2CapH01 a b) :
    (deriv1L1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv1L u := by rw [deriv1L1_def]

/-- The `L¹(a, b)` norm of `deriv1L1 u` equals `∫ x in Ioo a b, |deriv1L u x|`. -/
theorem norm_deriv1L1_eq_integral_abs (u : H2CapH01 a b) :
    ‖deriv1L1 u‖ = ∫ x in Ioo a b, |deriv1L u x| := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [deriv1L1_ae_eq_deriv1L u] with x hx
  rw [hx, Real.norm_eq_abs]

/-- Hölder bound `‖deriv1L1 u‖ ≤ √(max (b - a) 0) * ‖deriv1L u‖`. -/
theorem norm_deriv1L1_le (u : H2CapH01 a b) :
    ‖deriv1L1 u‖ ≤ √(max (b - a) 0) * ‖deriv1L u‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  rw [norm_deriv1L1_eq_integral_abs]
  simpa only [Real.norm_eq_abs, measureUniv_rpow_half_eq_sqrt] using
    Lp.integral_norm_le_mul_norm (deriv1L u)

/-- Continuous linear projection to the `L²(a, b)` weak second derivative. -/
def deriv2L : H2CapH01 a b →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo a b))).comp
    ((Wkp.iteratedGradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1).comp
      subtypeL)

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.deriv2L`. -/
theorem deriv2L_def :
    deriv2L (a := a) (b := b) =
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo a b))).comp
        ((Wkp.iteratedGradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1).comp
          subtypeL) := by rfl

@[grind =]
theorem deriv2L_apply (u : H2CapH01 a b) :
    deriv2L u =
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo a b))
        (Wkp.iteratedGradient 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)) := by
  rw [deriv2L_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, subtypeL_apply,
    Wkp.iteratedGradientL_apply]

/-- Almost everywhere on `(a, b)`, `deriv2L u` equals `x ↦ Wkp.iteratedGradient 1 u.1 x 1`. -/
theorem deriv2L_ae_eq (u : H2CapH01 a b) :
    (deriv2L u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) x 1 := by
  rw [deriv2L_apply]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL _

/-- The `L²(a, b)` norm of `deriv2L u` equals the `L²(a, b; ℝ →L[ℝ] ℝ)` norm of the weak
second derivative `Wkp.iteratedGradient 1 u.1`. -/
theorem norm_deriv2L_eq (u : H2CapH01 a b) :
    ‖deriv2L u‖ = ‖Wkp.iteratedGradient 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)‖ := by
  have hnorm_pt : ∀ A : ℝ →L[ℝ] ℝ, ‖A 1‖ = ‖A‖ := fun A ↦ by
    refine le_antisymm (by simpa using A.le_opNorm (1 : ℝ)) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv : A v = v • A 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul A v (1 : ℝ)
    rw [hv, norm_smul, mul_comm]
  have hsq : ‖deriv2L u‖ ^ 2 =
      ‖Wkp.iteratedGradient 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [deriv2L_ae_eq u] with x hx
    rw [hx, hnorm_pt]
  nlinarith [norm_nonneg (deriv2L u),
    norm_nonneg (Wkp.iteratedGradient 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2))]

end Projections

section Representatives

variable {a b : ℝ}

/-- Continuous linear map sending `u ∈ H²(a, b) ∩ H₀¹(a, b)` to its continuous representative on
`[a, b]`, vanishing at both endpoints. -/
def valRepresentativeL (hab : a < b) : H2CapH01 a b →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL (p := 2) hab).comp
    ((Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1).comp subtypeL)

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.valRepresentativeL`. -/
theorem valRepresentativeL_def (hab : a < b) :
    valRepresentativeL (a := a) (b := b) hab =
      (W1p.intervalRepresentativeL (p := 2) hab).comp
        ((Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1).comp
          subtypeL) := by rfl

/-- Evaluation formula for `PaperLib.WeightedSobolevInterval.H2CapH01.valRepresentativeL`. -/
@[grind =]
theorem valRepresentativeL_apply (hab : a < b) (u : H2CapH01 a b) :
    valRepresentativeL hab u =
      W1p.intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)) := by
  rw [valRepresentativeL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    subtypeL_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_one]

/-- Every element of `H²(a, b) ∩ H₀¹(a, b)` vanishes at the left endpoint `a`. -/
@[grind =]
theorem valRepresentativeL_left (hab : a < b) (u : H2CapH01 a b) :
    valRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
  rw [valRepresentativeL_apply, ← coe_lowerOrderL]
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (lowerOrderL u).2
  rw [W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.fst htr

/-- Every element of `H²(a, b) ∩ H₀¹(a, b)` vanishes at the right endpoint `b`. -/
@[grind =]
theorem valRepresentativeL_right (hab : a < b) (u : H2CapH01 a b) :
    valRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  rw [valRepresentativeL_apply, ← coe_lowerOrderL]
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (lowerOrderL u).2
  rw [W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.snd htr

/-- Almost everywhere on `(a, b)`, `valL u` agrees with the continuous representative
`valRepresentativeL hab u`. -/
theorem valL_ae_eq_valRepresentativeL (hab : a < b) (u : H2CapH01 a b) :
    (valL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ valRepresentativeL hab u (projIcc a b hab.le t) := by
  rw [valL_apply, ← Wkp.value_lowerOrder_one, valRepresentativeL_apply]
  exact W1p.value_ae_eq_intervalRepresentativeL hab _

/-- Continuous linear map sending `u ∈ H²(a, b) ∩ H₀¹(a, b)` to the continuous representative on
`[a, b]` of its weak first derivative. -/
def deriv1RepresentativeL (hab : a < b) : H2CapH01 a b →L[ℝ] C(Icc a b, ℝ) :=
  (Wkp.derivIntervalRepresentativeL (p := 2) hab).comp subtypeL

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.deriv1RepresentativeL`. -/
theorem deriv1RepresentativeL_def (hab : a < b) :
    deriv1RepresentativeL (a := a) (b := b) hab =
      (Wkp.derivIntervalRepresentativeL (p := 2) hab).comp subtypeL := by rfl

@[grind =]
theorem deriv1RepresentativeL_apply (hab : a < b) (u : H2CapH01 a b) :
    deriv1RepresentativeL hab u =
      Wkp.derivIntervalRepresentativeL hab (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) := by
  rw [deriv1RepresentativeL_def, ContinuousLinearMap.comp_apply, subtypeL_apply]

/-- Almost everywhere on `(a, b)`, `deriv1L u` agrees with the continuous representative
`deriv1RepresentativeL hab u`. -/
theorem deriv1L_ae_eq_deriv1RepresentativeL (hab : a < b) (u : H2CapH01 a b) :
    (deriv1L u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ deriv1RepresentativeL hab u (projIcc a b hab.le t) := by
  rw [deriv1L_apply, deriv1RepresentativeL_apply]
  exact Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL (p := 2) hab _

/-- At every interior point `x ∈ (a, b)`, the canonical representative `valRepresentativeL hab u`
is classically differentiable with derivative `deriv1RepresentativeL hab u x`. -/
theorem hasDerivAt_valRepresentativeL (hab : a < b) (u : H2CapH01 a b) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt
      (fun t ↦ valRepresentativeL hab u (projIcc a b hab.le t))
      (deriv1RepresentativeL hab u ⟨x, Ioo_subset_Icc_self hx⟩) x := by
  have h := Wkp.hasDerivAt_intervalRepresentativeL (p := 2) hab
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) hx
  rw [← valRepresentativeL_apply hab u, ← deriv1RepresentativeL_apply hab u] at h
  exact h

end Representatives

section ExtAndPoincare

variable {a b : ℝ}

/-- Two elements of `H²(a, b) ∩ H₀¹(a, b)` are equal when their underlying `W^{2,2}` functions
are equal. -/
@[ext]
theorem ext {u v : H2CapH01 a b}
    (h : (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) = v) : u = v :=
  Subtype.ext h

/-- Two elements of `H²(a, b) ∩ H₀¹(a, b)` are equal when their `L²` values are equal. -/
theorem ext_val {u v : H2CapH01 a b} (h : valL u = valL v) : u = v := by
  apply ext
  apply Wkp.ext 2
  rw [← valL_apply u, ← valL_apply v]
  exact h

/-- Two elements of `H²(a, b) ∩ H₀¹(a, b)` are equal when their weak first derivatives are
equal. -/
theorem ext_deriv1 {u v : H2CapH01 a b} (h : deriv1L u = deriv1L v) : u = v := by
  apply ext_val
  rw [← sub_eq_zero, ← map_sub]
  apply Lp.ext
  have hg0 : (W1p.gradient (lowerOrderL (u - v) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] 0 := by
    have h0 : deriv1L (u - v) = 0 := by rw [map_sub, h, sub_self]
    rw [coe_lowerOrderL, ← deriv1L_apply (u - v), h0]
    exact Lp.coeFn_zero ℝ 2 _
  rw [valL_apply, ← Wkp.value_lowerOrder_one, ← coe_lowerOrderL]
  filter_upwards [W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule
      (lowerOrderL (u - v)).2,
    ae_restrict_mem measurableSet_Ioo, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))]
    with t ht htI hzt
  rw [ht, hzt, Pi.zero_apply, intervalIntegral.integral_of_le htI.1.le,
    integral_Ioc_eq_integral_Ioo]
  have hsub : (W1p.gradient (lowerOrderL (u - v) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo a t)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htI.2.le) hg0
  rw [integral_congr_ae hsub]
  simp

/-- Exact squared-norm decomposition on `H²(a, b) ∩ H₀¹(a, b)`. -/
theorem norm_sq_eq (u : H2CapH01 a b) :
    ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖deriv1L u‖ ^ 2 + ‖deriv2L u‖ ^ 2 := by
  rw [← norm_coe u,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1
      (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2),
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)),
    Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, Wkp.value_lowerOrder_one,
    ← valL_apply u, ← deriv1L_apply u, ← norm_deriv2L_eq u]

/-- Poincaré control of the `W^{1,2}_0(a, b)` part by the weak second derivative. -/
theorem norm_lowerOrderL_le (hab : a < b) (u : H2CapH01 a b) :
    ‖lowerOrderL u‖ ≤ (2 * (b - a) + 2 * (b - a) ^ 2) * ‖deriv2L u‖ := by
  have hnorm : ‖lowerOrderL u‖ =
      ‖Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)‖ := by
    rw [← coe_lowerOrderL]
    exact (Submodule.norm_coe (lowerOrderL u)).symm
  rw [hnorm, norm_deriv2L_eq]
  exact Wkp.norm_lowerOrder_le_of_mem_w1p0Submodule hab _
    ((mem_h2CapH01Submodule_iff _).1 u.2)

/-- Poincaré control of the `L²(a, b)` weak first derivative by the weak second derivative. -/
theorem norm_deriv1L_le (hab : a < b) (u : H2CapH01 a b) :
    ‖deriv1L u‖ ≤ (2 * (b - a) + 2 * (b - a) ^ 2) * ‖deriv2L u‖ := by
  rw [deriv1L_apply, ← coe_lowerOrderL]
  exact (W1p.norm_gradient_le _).trans (by
    simpa only [Submodule.norm_coe] using norm_lowerOrderL_le hab u)

/-- Poincaré control of the `L²(a, b)` value by the weak second derivative. -/
theorem norm_valL_le (hab : a < b) (u : H2CapH01 a b) :
    ‖valL u‖ ≤ (2 * (b - a) + 2 * (b - a) ^ 2) * ‖deriv2L u‖ := by
  rw [valL_apply, ← Wkp.value_lowerOrder_one, ← coe_lowerOrderL]
  exact (W1p.norm_value_le _).trans (by
    simpa only [Submodule.norm_coe] using norm_lowerOrderL_le hab u)

/-- Full `H²(a, b) ∩ H₀¹(a, b)` norm control by the `L²(a, b)` norm of the weak second
derivative. -/
theorem norm_le_mul_norm_deriv2L (hab : a < b) (u : H2CapH01 a b) :
    ‖u‖ ≤ (2 * (b - a) + 2 * (b - a) ^ 2 + 1) * ‖deriv2L u‖ := by
  have h1 : ‖u‖ ≤ ‖lowerOrderL u‖ + ‖deriv2L u‖ := by
    have hnorm : ‖lowerOrderL u‖ =
        ‖Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)‖ := by
      rw [← coe_lowerOrderL]
      exact (Submodule.norm_coe (lowerOrderL u)).symm
    rw [← norm_coe u, hnorm, norm_deriv2L_eq]
    exact Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 _
  linarith [norm_lowerOrderL_le hab u]

/-- Two elements of `H²(a, b) ∩ H₀¹(a, b)` are equal when their weak second derivatives are
equal. -/
theorem ext_deriv2 {u v : H2CapH01 a b} (h : deriv2L u = deriv2L v) : u = v := by
  rcases lt_or_ge a b with hab | hba
  · rw [← sub_eq_zero, ← norm_eq_zero]
    have hd : deriv2L (u - v) = 0 := by rw [map_sub, h, sub_self]
    have hle := norm_le_mul_norm_deriv2L hab (u - v)
    rw [hd, norm_zero, mul_zero] at hle
    exact le_antisymm hle (norm_nonneg _)
  · apply ext_val
    apply Lp.ext
    have h0 : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty_of_le hba]
    exact (ae_eq_bot.2 h0).symm ▸ Filter.eventually_bot

/-- On `(a, b)` with `a < b`, the weak second-derivative map `deriv2L` is injective. -/
theorem deriv2L_injective (hab : a < b) : Function.Injective (deriv2L (a := a) (b := b)) := by
  intro u v h
  rw [← sub_eq_zero, ← norm_eq_zero]
  have hle := norm_le_mul_norm_deriv2L hab (u - v)
  rw [map_sub, h, sub_self, norm_zero, mul_zero] at hle
  exact le_antisymm hle (norm_nonneg _)

end ExtAndPoincare

end H2CapH01

/-! ### Section 3: Weak integration by parts and `C¹` chain rule -/

section IntegrationByParts

/-- On `[a, b]` with `a ≤ b`, the interval integral equals the set integral over `(a, b)`. -/
theorem intervalIntegral_eq_setIntegral_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → F) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma l2_inner_eq_setIntegral_mul {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Weak integration by parts on `(a, b)` for `g ∈ H¹(a, b)` and `w ∈ H₀¹(a, b)`**:
`∫ x in Ioo a b, g' x * w x = - ∫ x in Ioo a b, g x * w' x`. -/
theorem W1p.integral_gradient_mul_value_eq_neg {a b : ℝ}
    (g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (w : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, W1p.gradient g x * W1p.value (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) x =
      -∫ x in Ioo a b,
        W1p.value g x * W1p.gradient (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) x := by
  let S : Set (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    {u | ⟪W1p.gradient g, W1p.valueL u⟫_ℝ = -⟪W1p.value g, W1p.gradientL u⟫_ℝ}
  have hS : IsClosed S := isClosed_eq
    ((innerSL ℝ (W1p.gradient g)).continuous.comp W1p.valueL.continuous)
    ((innerSL ℝ (W1p.value g)).continuous.comp W1p.gradientL.continuous).neg
  have hmem : (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∈ S := by
    refine w1p0Submodule_subset_of_isClosed hS (fun phi ↦ ?_) w.2
    simp only [S, mem_ofPred_eq, W1p.valueL_apply, W1p.gradientL_apply,
      W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ]
    rw [l2_inner_eq_setIntegral_mul, l2_inner_eq_setIntegral_mul]
    have hL : (∫ x in Ioo a b, W1p.gradient g x * testFunctionLp (mu := volume) 2 phi x) =
        ∫ x, (phi : ℝ → ℝ) x * W1p.gradient g x := by
      have hset := setIntegral_smul_eq_integral_smul (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
        (w := (W1p.gradient g : ℝ → ℝ)) phi
      simp only [Opens.coe_mk, smul_eq_mul] at hset
      rw [← hset]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) 2 phi]
        with x hx
      rw [hx, mul_comm]
    have hR : (∫ x in Ioo a b, W1p.value g x * gradientTestFunctionLp (mu := volume) 2 phi x) =
        ∫ x, lineDeriv ℝ (phi : ℝ → ℝ) x 1 * W1p.value g x := by
      have hset := setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
        (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (w := (W1p.value g : ℝ → ℝ)) phi 1
      simp only [Opens.coe_mk, smul_eq_mul] at hset
      rw [← hset]
      refine integral_congr_ae ?_
      filter_upwards
        [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) 2 phi]
        with x hx
      have hgrad : _root_.gradient (phi : ℝ → ℝ) x = lineDeriv ℝ (phi : ℝ → ℝ) x 1 := by
        have hd : DifferentiableAt ℝ (phi : ℝ → ℝ) x := (phi.contDiff.differentiable (by simp)) x
        rw [hd.lineDeriv_eq_fderiv, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ))
          (y := fderiv ℝ (phi : ℝ → ℝ) x)]
        simp [_root_.gradient]
      rw [hx, hgrad, mul_comm]
    have hibp :=
      ((W1p.hasWeakFDerivOn g).hasWeakLineDerivOn 1).integral_lineDeriv_smul_eq_neg_integral_smul
        phi
    have hpt : ∀ x, innerSL ℝ (W1p.gradient g x) (1 : ℝ) = W1p.gradient g x := fun x ↦ by simp
    simp only [hpt, smul_eq_mul] at hibp
    rw [hL, hR]
    linarith
  change ⟪W1p.gradient g, W1p.valueL (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ =
      -⟪W1p.value g, W1p.gradientL (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ at hmem
  rw [W1p.valueL_apply, W1p.gradientL_apply, l2_inner_eq_setIntegral_mul,
    l2_inner_eq_setIntegral_mul] at hmem
  exact hmem

/-- **Bounded-derivative `C¹` chain rule on `(a, b)` without requiring `F 0 = 0`**:
on the finite-measure bounded open interval `(a, b)`, composing `g ∈ H¹(a, b)` with a `C¹`
function `F : ℝ → ℝ` of uniformly bounded derivative yields `Fg ∈ H¹(a, b)` with value `F ∘ g`
and weak derivative `(F' ∘ g) * g'`. -/
theorem W1p.exists_value_gradient_ae_eq_contDiffComp_of_boundedDeriv {a b : ℝ}
    {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∃ Fg : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      W1p.value Fg =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ F (W1p.value g x)) ∧
        W1p.gradient Fg =ᵐ[volume.restrict (Ioo a b)]
          (fun x ↦ deriv F (W1p.value g x) * W1p.gradient g x) := by
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  let F₀ : ℝ → ℝ := fun t ↦ F t - F 0
  have hF₀ : ContDiff ℝ 1 F₀ := hF.sub contDiff_const
  have hM₀ : ∀ t, ‖deriv F₀ t‖₊ ≤ M := fun t ↦ by
    simpa [F₀, deriv_sub_const] using hM t
  let g₀ := W1p.contDiffComp (p := 2) (by norm_num) hF₀ hM₀ (sub_self (F 0)) g
  refine ⟨g₀ + W1p.const (F 0), ?_, ?_⟩
  · filter_upwards [W1p.value_add_const_ae g₀ (F 0),
      W1p.value_contDiffComp_ae (p := 2) (by norm_num) hF₀ hM₀ (sub_self (F 0)) g] with x hx1 hx2
    rw [hx1, hx2]
    dsimp [F₀]
    ring
  · rw [W1p.gradient_add_const]
    filter_upwards [W1p.gradient_contDiffComp_ae (p := 2) (by norm_num) hF₀ hM₀ (sub_self (F 0)) g]
      with x hx
    rw [hx]
    simp [F₀, deriv_sub_const, smul_eq_mul]

/-- **Integration by parts against `C¹` compositions on `H²(a, b) ∩ H₀¹(a, b)`** (set-integral
form over `(a, b)`). -/
theorem H2CapH01.integral_deriv_comp_mul_val_eq_neg {a b : ℝ} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (w : H2CapH01 a b) :
    ∫ x in Ioo a b, deriv F (W1p.value g x) * W1p.gradient g x * H2CapH01.valL w x =
      -∫ x in Ioo a b, F (W1p.value g x) * H2CapH01.deriv1L w x := by
  obtain ⟨Fg, hFg_val, hFg_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_contDiffComp_of_boundedDeriv hF hM g
  have hibp := W1p.integral_gradient_mul_value_eq_neg Fg (H2CapH01.lowerOrderL w)
  have hval_w : W1p.value (H2CapH01.lowerOrderL w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      H2CapH01.valL w := by
    rw [H2CapH01.coe_lowerOrderL, Wkp.value_lowerOrder_one, H2CapH01.valL_apply]
  have hgrad_w : W1p.gradient (H2CapH01.lowerOrderL w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      H2CapH01.deriv1L w := by
    rw [H2CapH01.coe_lowerOrderL, H2CapH01.deriv1L_apply]
  rw [hval_w, hgrad_w] at hibp
  have hL : (∫ x in Ioo a b, W1p.gradient Fg x * H2CapH01.valL w x) =
      ∫ x in Ioo a b, deriv F (W1p.value g x) * W1p.gradient g x * H2CapH01.valL w x := by
    refine integral_congr_ae ?_
    filter_upwards [hFg_grad] with x hx
    rw [hx]
  have hR : (∫ x in Ioo a b, W1p.value Fg x * H2CapH01.deriv1L w x) =
      ∫ x in Ioo a b, F (W1p.value g x) * H2CapH01.deriv1L w x := by
    refine integral_congr_ae ?_
    filter_upwards [hFg_val] with x hx
    rw [hx]
  rw [← hL, ← hR, hibp]

/-- **Integration by parts against `C¹` compositions on `H²(a, b) ∩ H₀¹(a, b)`**
(interval-integral form over `a..b` for `a < b`). -/
theorem H2CapH01.intervalIntegral_deriv_comp_mul_val_eq_neg {a b : ℝ} (hab : a < b)
    {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (w : H2CapH01 a b) :
    ∫ x in a..b, deriv F (W1p.value g x) * W1p.gradient g x * H2CapH01.valL w x =
      -∫ x in a..b, F (W1p.value g x) * H2CapH01.deriv1L w x := by
  rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
  exact H2CapH01.integral_deriv_comp_mul_val_eq_neg hF hM g w

end IntegrationByParts

/-! ### Section 4: Classical `C²` constructors and Dirichlet sine modes -/

namespace H2CapH01

section Constructors

private lemma exists_ofContDiffOn {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc a b)) (ha : u a = 0) (hb : u b = 0)
    (hu : ContDiffOn ℝ 2 u (Ioo a b))
    (h0 : MemLp u 2 (volume.restrict (Ioo a b)))
    (h1 : MemLp (deriv u) 2 (volume.restrict (Ioo a b)))
    (h2 : MemLp (iteratedDeriv 2 u) 2 (volume.restrict (Ioo a b))) :
    ∃ w : H2CapH01 a b,
      (valL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u ∧
      (deriv1L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv u ∧
      (deriv2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 2 u := by
  obtain ⟨w₀, hw0, hw1, hw2⟩ := Wkp.exists_two_of_contDiffOn hu h0 h1 h2
  have hmem : w₀ ∈ h2CapH01Submodule a b := by
    rw [mem_h2CapH01Submodule_iff]
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      (by simpa using Metric.isBounded_Ioo a b) (g := u)
      (by simpa [closure_Ioo hab.ne] using hcont) (fun t ht ↦ ?_)
      (by rwa [Wkp.value_lowerOrder_one])
    simp only [Opens.coe_mk, frontier_Ioo hab, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ha
    · exact hb
  let w : H2CapH01 a b := ⟨w₀, hmem⟩
  refine ⟨w, ?_, ?_, (deriv2L_ae_eq w).trans hw2⟩
  · rw [valL_apply]
    exact hw0
  · rw [deriv1L_apply]
    exact hw1

/-- Lift a function `u : ℝ → ℝ` that is continuous on `[a, b]`, vanishes at `a` and `b`, and is
`C²` on `(a, b)` with `u, u', u'' ∈ L²(a, b)` into `H²(a, b) ∩ H₀¹(a, b)`. -/
def ofContDiffOn {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc a b)) (ha : u a = 0) (hb : u b = 0)
    (hu : ContDiffOn ℝ 2 u (Ioo a b))
    (h0 : MemLp u 2 (volume.restrict (Ioo a b)))
    (h1 : MemLp (deriv u) 2 (volume.restrict (Ioo a b)))
    (h2 : MemLp (iteratedDeriv 2 u) 2 (volume.restrict (Ioo a b))) : H2CapH01 a b :=
  (exists_ofContDiffOn hab hcont ha hb hu h0 h1 h2).choose

/-- Almost everywhere on `(a, b)`, `valL (ofContDiffOn ...)` equals `u`. -/
theorem valL_ofContDiffOn_ae {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc a b)) (ha : u a = 0) (hb : u b = 0)
    (hu : ContDiffOn ℝ 2 u (Ioo a b))
    (h0 : MemLp u 2 (volume.restrict (Ioo a b)))
    (h1 : MemLp (deriv u) 2 (volume.restrict (Ioo a b)))
    (h2 : MemLp (iteratedDeriv 2 u) 2 (volume.restrict (Ioo a b))) :
    (valL (ofContDiffOn hab hcont ha hb hu h0 h1 h2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u :=
  (exists_ofContDiffOn hab hcont ha hb hu h0 h1 h2).choose_spec.1

/-- Almost everywhere on `(a, b)`, `deriv1L (ofContDiffOn ...)` equals `deriv u`. -/
theorem deriv1L_ofContDiffOn_ae {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc a b)) (ha : u a = 0) (hb : u b = 0)
    (hu : ContDiffOn ℝ 2 u (Ioo a b))
    (h0 : MemLp u 2 (volume.restrict (Ioo a b)))
    (h1 : MemLp (deriv u) 2 (volume.restrict (Ioo a b)))
    (h2 : MemLp (iteratedDeriv 2 u) 2 (volume.restrict (Ioo a b))) :
    (deriv1L (ofContDiffOn hab hcont ha hb hu h0 h1 h2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      deriv u :=
  (exists_ofContDiffOn hab hcont ha hb hu h0 h1 h2).choose_spec.2.1

/-- Almost everywhere on `(a, b)`, `deriv2L (ofContDiffOn ...)` equals `iteratedDeriv 2 u`. -/
theorem deriv2L_ofContDiffOn_ae {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc a b)) (ha : u a = 0) (hb : u b = 0)
    (hu : ContDiffOn ℝ 2 u (Ioo a b))
    (h0 : MemLp u 2 (volume.restrict (Ioo a b)))
    (h1 : MemLp (deriv u) 2 (volume.restrict (Ioo a b)))
    (h2 : MemLp (iteratedDeriv 2 u) 2 (volume.restrict (Ioo a b))) :
    (deriv2L (ofContDiffOn hab hcont ha hb hu h0 h1 h2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      iteratedDeriv 2 u :=
  (exists_ofContDiffOn hab hcont ha hb hu h0 h1 h2).choose_spec.2.2

/-- Everywhere on `[a, b]`, the continuous representative of `ofContDiffOn ...` equals `u`. -/
theorem valRepresentativeL_ofContDiffOn {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc a b)) (ha : u a = 0) (hb : u b = 0)
    (hu : ContDiffOn ℝ 2 u (Ioo a b))
    (h0 : MemLp u 2 (volume.restrict (Ioo a b)))
    (h1 : MemLp (deriv u) 2 (volume.restrict (Ioo a b)))
    (h2 : MemLp (iteratedDeriv 2 u) 2 (volume.restrict (Ioo a b))) (t : Icc a b) :
    valRepresentativeL hab (ofContDiffOn hab hcont ha hb hu h0 h1 h2) t = u t.1 := by
  have hae : (fun s ↦ valRepresentativeL hab (ofContDiffOn hab hcont ha hb hu h0 h1 h2)
      (projIcc a b hab.le s)) =ᵐ[volume.restrict (Icc a b)] u := by
    rw [restrict_Ioo_eq_restrict_Icc.symm]
    exact (valL_ae_eq_valRepresentativeL hab _).symm.trans
      (valL_ofContDiffOn_ae hab hcont ha hb hu h0 h1 h2)
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae
    ((valRepresentativeL hab _).continuous.comp continuous_projIcc).continuousOn hcont
  simpa only [projIcc_of_mem hab.le t.2] using heq t.2

end Constructors

section SinModes

private def sinFun (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * (x - a) / (b - a))

private lemma contDiff_sinFun (a b : ℝ) (n : ℕ) : ContDiff ℝ 2 (sinFun a b n) := by
  unfold sinFun
  fun_prop

private lemma hasDerivAt_sinArg (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi * (t - a) / (b - a))
      ((n : ℝ) * Real.pi / (b - a)) x := by
  convert (((hasDerivAt_id' x).sub_const a).const_mul ((n : ℝ) * Real.pi)).div_const (b - a)
    using 1
  simp [mul_div_assoc]

private lemma deriv_sinFun (a b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (sinFun a b n) x =
      ((n : ℝ) * Real.pi / (b - a)) * Real.cos ((n : ℝ) * Real.pi * (x - a) / (b - a)) := by
  have hsin := (Real.hasDerivAt_sin _).comp x (hasDerivAt_sinArg a b n x)
  change deriv (Real.sin ∘ fun t : ℝ ↦ (n : ℝ) * Real.pi * (t - a) / (b - a)) x = _
  rw [hsin.deriv, mul_comm]

private lemma iteratedDeriv_two_sinFun (a b : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (sinFun a b n) x =
      -(((n : ℝ) * Real.pi / (b - a)) ^ 2 *
        Real.sin ((n : ℝ) * Real.pi * (x - a) / (b - a))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (sinFun a b n) = fun t ↦
    ((n : ℝ) * Real.pi / (b - a)) * Real.cos ((n : ℝ) * Real.pi * (t - a) / (b - a)) from
    funext (deriv_sinFun a b n)]
  have hcos := ((Real.hasDerivAt_cos _).comp x (hasDerivAt_sinArg a b n x)).const_mul
    ((n : ℝ) * Real.pi / (b - a))
  change deriv (fun y ↦ ((n : ℝ) * Real.pi / (b - a)) *
    (Real.cos ∘ fun t : ℝ ↦ (n : ℝ) * Real.pi * (t - a) / (b - a)) y) x = _
  rw [hcos.deriv]
  ring

private lemma memLp_sinFun {a b : ℝ} (n : ℕ) :
    MemLp (sinFun a b n) 2 (volume.restrict (Ioo a b)) :=
  (contDiff_sinFun a b n).continuous.continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma memLp_deriv_sinFun {a b : ℝ} (n : ℕ) :
    MemLp (deriv (sinFun a b n)) 2 (volume.restrict (Ioo a b)) :=
  ((contDiff_sinFun a b n).continuous_deriv
      (by norm_num)).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma memLp_iteratedDeriv_two_sinFun {a b : ℝ} (n : ℕ) :
    MemLp (iteratedDeriv 2 (sinFun a b n)) 2 (volume.restrict (Ioo a b)) := by
  have heq : iteratedDeriv 2 (sinFun a b n) = fun x ↦
      -(((n : ℝ) * Real.pi / (b - a)) ^ 2 *
        Real.sin ((n : ℝ) * Real.pi * (x - a) / (b - a))) :=
    funext (iteratedDeriv_two_sinFun a b n)
  rw [heq]
  have hc : Continuous fun x ↦ -(((n : ℝ) * Real.pi / (b - a)) ^ 2 *
      Real.sin ((n : ℝ) * Real.pi * (x - a) / (b - a))) := by fun_prop
  exact hc.continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- The `n`-th Dirichlet sine mode `x ↦ sin (n π (x - a) / (b - a))` as an element of
`H²(a, b) ∩ H₀¹(a, b)`. -/
def sinMode {a b : ℝ} (hab : a < b) (n : ℕ) : H2CapH01 a b :=
  ofContDiffOn hab (contDiff_sinFun a b n).continuous.continuousOn
    (by simp [sinFun])
    (by
      have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
      simp [sinFun, mul_div_cancel_right₀ _ hL, Real.sin_nat_mul_pi])
    (contDiff_sinFun a b n).contDiffOn
    (memLp_sinFun n) (memLp_deriv_sinFun n) (memLp_iteratedDeriv_two_sinFun n)

/-- Almost everywhere on `(a, b)`, `valL (sinMode hab n)` equals
`x ↦ sin (n π (x - a) / (b - a))`. -/
theorem valL_sinMode_ae {a b : ℝ} (hab : a < b) (n : ℕ) :
    (valL (sinMode hab n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Real.sin ((n : ℝ) * Real.pi * (x - a) / (b - a)) :=
  valL_ofContDiffOn_ae hab _ _ _ _ _ _ _

/-- Almost everywhere on `(a, b)`, `deriv1L (sinMode hab n)` equals
`x ↦ (n π / (b - a)) * cos (n π (x - a) / (b - a))`. -/
theorem deriv1L_sinMode_ae {a b : ℝ} (hab : a < b) (n : ℕ) :
    (deriv1L (sinMode hab n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ((n : ℝ) * Real.pi / (b - a)) *
        Real.cos ((n : ℝ) * Real.pi * (x - a) / (b - a)) := by
  rw [sinMode]
  filter_upwards [deriv1L_ofContDiffOn_ae hab _ _ _ _ _ _ _] with x hx
  rwa [deriv_sinFun] at hx

/-- Almost everywhere on `(a, b)`, `deriv2L (sinMode hab n)` equals
`x ↦ -((n π / (b - a)) ^ 2 * sin (n π (x - a) / (b - a)))`. -/
theorem deriv2L_sinMode_ae {a b : ℝ} (hab : a < b) (n : ℕ) :
    (deriv2L (sinMode hab n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ -(((n : ℝ) * Real.pi / (b - a)) ^ 2 *
        Real.sin ((n : ℝ) * Real.pi * (x - a) / (b - a))) := by
  rw [sinMode]
  filter_upwards [deriv2L_ofContDiffOn_ae hab _ _ _ _ _ _ _] with x hx
  rwa [iteratedDeriv_two_sinFun] at hx

/-- Everywhere on `[a, b]`, the continuous representative of `sinMode hab n` equals
`t ↦ sin (n π (t - a) / (b - a))`. -/
theorem valRepresentativeL_sinMode {a b : ℝ} (hab : a < b) (n : ℕ) (t : Icc a b) :
    valRepresentativeL hab (sinMode hab n) t =
      Real.sin ((n : ℝ) * Real.pi * (t.1 - a) / (b - a)) :=
  valRepresentativeL_ofContDiffOn hab _ _ _ _ _ _ _ t

/-- The `0`-th Dirichlet sine mode is zero. -/
@[simp]
theorem sinMode_zero {a b : ℝ} (hab : a < b) : sinMode hab 0 = 0 := by
  apply ext_val
  apply Lp.ext
  rw [map_zero]
  filter_upwards [valL_sinMode_ae hab 0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hx hz
  rw [hx, hz, Pi.zero_apply]
  simp

private lemma sinMode_peak_mem_Icc {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    a + (b - a) / (2 * n) ∈ Icc a b := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hx1 : 0 ≤ (b - a) / (2 * n : ℝ) := by positivity
  have hx2 : (b - a) / (2 * n : ℝ) ≤ b - a := by
    rw [div_le_iff₀ (by positivity)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Every Dirichlet sine mode `sinMode hab n` with `n ≥ 1` is nonzero. -/
theorem sinMode_ne_zero {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) : sinMode hab n ≠ 0 := by
  intro hzero
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
  let x : ℝ := a + (b - a) / (2 * n)
  have hval := congrArg
    (fun u : H2CapH01 a b ↦ valRepresentativeL hab u ⟨x, sinMode_peak_mem_Icc hab hn⟩) hzero
  rw [map_zero, ContinuousMap.zero_apply, valRepresentativeL_sinMode] at hval
  have harg : (n : ℝ) * Real.pi * (x - a) / (b - a) = Real.pi / 2 := by
    simp only [x, add_sub_cancel_left]; field_simp [hn0, hL]
  rw [harg, Real.sin_pi_div_two] at hval
  exact one_ne_zero hval

/-- Distinct positive Dirichlet sine modes are distinct in `H²(a, b) ∩ H₀¹(a, b)`. -/
theorem sinMode_inj {a b : ℝ} (hab : a < b) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : sinMode hab m = sinMode hab n) : m = n := by
  by_contra hne
  wlog hmn : m < n generalizing m n
  · exact this hn hm h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hmn) (Ne.symm hne))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
  let x : ℝ := a + (b - a) / (2 * n)
  have hev := congrArg
    (fun u : H2CapH01 a b ↦ valRepresentativeL hab u ⟨x, sinMode_peak_mem_Icc hab hn⟩) h
  rw [valRepresentativeL_sinMode, valRepresentativeL_sinMode] at hev
  have harg_n : (n : ℝ) * Real.pi * (x - a) / (b - a) = Real.pi / 2 := by
    simp only [x, add_sub_cancel_left]; field_simp [hn0, hL]
  have harg_m : (m : ℝ) * Real.pi * (x - a) / (b - a) = (m : ℝ) * Real.pi / (2 * n) := by
    simp only [x, add_sub_cancel_left]; field_simp [hn0, hL]
  rw [harg_m, harg_n, Real.sin_pi_div_two] at hev
  have hlt : (m : ℝ) * Real.pi / (2 * n) < Real.pi / 2 := by
    have hmnr : (m : ℝ) < n := by exact_mod_cast hmn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have h0 : 0 ≤ (m : ℝ) * Real.pi / (2 * n) := by positivity
  have hsin_lt := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hlt.le⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
  rw [Real.sin_pi_div_two] at hsin_lt
  linarith

/-- The first two Dirichlet sine modes are distinct in `H²(a, b) ∩ H₀¹(a, b)`. -/
theorem sinMode_one_ne_sinMode_two {a b : ℝ} (hab : a < b) :
    sinMode hab 1 ≠ sinMode hab 2 :=
  fun h ↦ absurd (sinMode_inj hab (by norm_num) (by norm_num) h) (by norm_num)

private lemma inner_deriv2L_valL_eq_neg_inner_deriv1L {a b : ℝ} (u v : H2CapH01 a b) :
    ⟪deriv2L u, valL v⟫_ℝ = -⟪deriv1L u, deriv1L v⟫_ℝ := by
  let g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    Wkp.derivW1pL a b 2 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
  have hibp := W1p.integral_gradient_mul_value_eq_neg g (lowerOrderL v)
  have hvg : W1p.value g = deriv1L u := by rw [Wkp.value_derivW1pL, deriv1L_apply]
  have hgg : (W1p.gradient g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv2L u :=
    (Wkp.gradient_derivW1pL_ae _).trans (deriv2L_ae_eq u).symm
  have hvw : W1p.value (lowerOrderL v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) = valL v := by
    rw [coe_lowerOrderL, Wkp.value_lowerOrder_one, valL_apply]
  have hgw : W1p.gradient (lowerOrderL v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) = deriv1L v := by
    rw [coe_lowerOrderL, deriv1L_apply]
  rw [hvg, hvw, hgw] at hibp
  have hL : ⟪deriv2L u, valL v⟫_ℝ = ∫ x in Ioo a b, W1p.gradient g x * valL v x := by
    rw [l2_inner_eq_setIntegral_mul]
    exact integral_congr_ae (hgg.mono fun x hx ↦ by simp [hx])
  rw [hL, l2_inner_eq_setIntegral_mul, hibp]

private lemma inner_valL_sinMode_eq_zero {a b : ℝ} (hab : a < b) {m n : ℕ} (hmn : m ≠ n) :
    ⟪valL (sinMode hab m), valL (sinMode hab n)⟫_ℝ = 0 := by
  have hsym : ⟪deriv2L (sinMode hab m), valL (sinMode hab n)⟫_ℝ =
      ⟪valL (sinMode hab m), deriv2L (sinMode hab n)⟫_ℝ := by
    rw [inner_deriv2L_valL_eq_neg_inner_deriv1L, real_inner_comm (deriv1L _),
      ← inner_deriv2L_valL_eq_neg_inner_deriv1L, real_inner_comm]
  have heig : ∀ k v, ⟪deriv2L (sinMode hab k), valL v⟫_ℝ =
      -((k : ℝ) * Real.pi / (b - a)) ^ 2 * ⟪valL (sinMode hab k), valL v⟫_ℝ := fun k v ↦ by
    rw [l2_inner_eq_setIntegral_mul, l2_inner_eq_setIntegral_mul,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [deriv2L_sinMode_ae hab k, valL_sinMode_ae hab k] with x h2 h0
    rw [h2, ← h0]; ring
  have hsym' : -((m : ℝ) * Real.pi / (b - a)) ^ 2 * ⟪valL (sinMode hab m), valL (sinMode hab n)⟫_ℝ =
      -((n : ℝ) * Real.pi / (b - a)) ^ 2 * ⟪valL (sinMode hab m), valL (sinMode hab n)⟫_ℝ := by
    calc _ = ⟪deriv2L (sinMode hab m), valL (sinMode hab n)⟫_ℝ := (heig m _).symm
      _ = ⟪valL (sinMode hab m), deriv2L (sinMode hab n)⟫_ℝ := hsym
      _ = ⟪deriv2L (sinMode hab n), valL (sinMode hab m)⟫_ℝ := real_inner_comm _ _
      _ = -((n : ℝ) * Real.pi / (b - a)) ^ 2 * ⟪valL (sinMode hab n), valL (sinMode hab m)⟫_ℝ :=
        heig n _
      _ = _ := by rw [real_inner_comm]
  have hne : ((m : ℝ) * Real.pi / (b - a)) ^ 2 ≠ ((n : ℝ) * Real.pi / (b - a)) ^ 2 := by
    intro heq
    have hlin := (sq_eq_sq₀ (by positivity) (by positivity)).1 heq
    have hc : Real.pi / (b - a) ≠ 0 := div_ne_zero Real.pi_pos.ne' (sub_pos.2 hab).ne'
    exact hmn (Nat.cast_injective (mul_right_cancel₀ hc (by simpa [mul_div_assoc] using hlin)))
  have hdiff : (((n : ℝ) * Real.pi / (b - a)) ^ 2 - ((m : ℝ) * Real.pi / (b - a)) ^ 2) *
      ⟪valL (sinMode hab m), valL (sinMode hab n)⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.1 hdiff).resolve_left (sub_ne_zero.2 hne.symm)

/-- The positive Dirichlet sine modes `(sinMode hab (n + 1))_{n ∈ ℕ}` are linearly independent in
`H²(a, b) ∩ H₀¹(a, b)`. -/
theorem linearIndependent_sinMode {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ (fun n : ℕ ↦ sinMode hab (n + 1)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hval : ⟪∑ j ∈ s, g j • valL (sinMode hab (j + 1)), valL (sinMode hab (i + 1))⟫_ℝ = 0 := by
    have h0 : valL (∑ j ∈ s, g j • sinMode hab (j + 1)) = 0 := by rw [hg, map_zero]
    rw [show ∑ j ∈ s, g j • valL (sinMode hab (j + 1)) = 0 by
      simpa only [map_sum, map_smul] using h0, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single i] at hval
  · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at hval
    have hnz : ‖valL (sinMode hab (i + 1))‖ ^ 2 ≠ 0 := by
      rw [ne_eq, sq_eq_zero_iff, norm_eq_zero]
      intro h0
      exact sinMode_ne_zero hab (Nat.succ_pos i) (ext_val (h0.trans (map_zero valL).symm))
    exact (mul_eq_zero.1 hval).resolve_right hnz
  · intro j _ hji
    rw [inner_smul_left, conj_trivial,
      inner_valL_sinMode_eq_zero hab (by omega : j + 1 ≠ i + 1), mul_zero]
  · intro hni
    exact absurd hi hni

/-- The Sobolev space `H²(a, b) ∩ H₀¹(a, b)` is infinite-dimensional whenever `a < b`. -/
theorem not_finiteDimensional {a b : ℝ} (hab : a < b) :
    ¬FiniteDimensional ℝ (H2CapH01 a b) := by
  intro hfin
  let n := Module.finrank ℝ (H2CapH01 a b)
  have hli : LinearIndependent ℝ (fun i : Fin (n + 1) ↦ sinMode hab (i.1 + 1)) :=
    (linearIndependent_sinMode hab).comp Fin.val Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

end SinModes

end H2CapH01

end WeightedSobolevInterval

end PaperLib

end
