/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FlowVariational
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Control-Affine Action Functionals, Feedback Linearization, and Variational Lower Bounds

Develops the $L^2$ control energy and control-affine action functional for finite-horizon transfers
$\gamma'(t) = f(\gamma(t)) + g(\gamma(t))\,u(t)$ on general real normed and Banach spaces,
derives explicit upper bounds via feedback linearization along straight-line interpolation (both
for abstract right inverses and uniformly elliptic matrix-valued diffusions on Euclidean spaces),
establishes quantitative lower bounds via Alekseev's nonlinear variation-of-parameters formula and
the Coppel--Lozinskii flow sensitivity functional, and certifies non-vacuity and sharpness through
explicit two-dimensional and scalar witnesses.

## Main declarations

* `Dynamics.controlEnergyL2`, `Dynamics.controlEnergyL2_def`, `Dynamics.controlEnergyL2_zero`,
  `Dynamics.controlEnergyL2_nonneg`: finite-horizon $L^2$ control energy functional.
* `Dynamics.IsAdmissibleControlTransfer`, `Dynamics.isAdmissibleControlTransfer_def`,
  `Dynamics.isAdmissibleControlTransfer_iff`, and dot-notation projections (`nonneg_horizon`,
  `init`, `terminal`, `absolutelyContinuousOnInterval`, `aestronglyMeasurable`,
  `integrableOn_norm_sq`, `integrableOn_rhs`, `ae_hasDerivAt`, `nonneg_controlEnergyL2`,
  `eq_add_intervalIntegral`): admissible Carathéodory control-affine transfers.
* `Dynamics.controlAffineActionENN`, `Dynamics.controlAffineActionENN_def`,
  `Dynamics.controlAffineAction`, `Dynamics.controlAffineAction_def`,
  `Dynamics.controlAffineAction_nonneg`, `Dynamics.controlAffineActionENN_le_of_isAdmissible`,
  `Dynamics.controlAffineActionENN_ne_top_of_exists`,
  `Dynamics.controlAffineActionENN_eq_top_of_not_exists`,
  `Dynamics.controlAffineAction_eq_toReal_controlAffineActionENN`,
  `Dynamics.controlAffineAction_le_of_isAdmissible`, `Dynamics.le_controlAffineActionENN`,
  `Dynamics.le_controlAffineAction_of_exists`: extended-real and real control-affine action.
* `Dynamics.linePath`, `Dynamics.linePath_def`, `Dynamics.linePath_apply`,
  `Dynamics.linePath_zero`, `Dynamics.linePath_self`, `Dynamics.continuous_linePath`,
  `Dynamics.hasDerivAt_linePath`, `Dynamics.absolutelyContinuousOnInterval_linePath`:
  straight-line path and regularity API.
* `Dynamics.isAdmissibleControlTransfer_linePath`,
  `Dynamics.controlAffineAction_le_integral_linePath`,
  `Dynamics.controlAffineAction_le_inv_mul_integral_linePath`: feedback-linearization upper bounds.
* `Dynamics.posDef_mul_transpose_of_le_inner`, `Dynamics.isUnit_of_le_inner_mul_transpose`,
  `Dynamics.toEuclideanCLM_apply_inv_of_isUnit`,
  `Dynamics.norm_toEuclideanCLM_inv_sq_le_of_le_inner`,
  `Dynamics.measurable_matrix_inv`, `Dynamics.exists_isAdmissibleControlTransfer_of_elliptic`,
  `Dynamics.controlAffineAction_le_of_elliptic`: Euclidean matrix specialization for elliptic
  upper bounds.
* `Dynamics.norm_sub_autFlow_sq_le_of_isAdmissibleControlTransfer`,
  `Dynamics.div_le_controlAffineActionENN`, `Dynamics.div_le_controlAffineAction_of_exists`,
  `Dynamics.div_exp_le_controlAffineAction_of_exists`,
  `Dynamics.norm_toEuclideanCLM_sq_le_of_inner_le`,
  `Dynamics.div_le_controlAffineAction_of_elliptic`,
  `Dynamics.div_exp_le_controlAffineAction_of_elliptic`: Alekseev variational lower bounds and
  elliptic Euclidean specializations.
* `Dynamics.controlAffineAction_zero_drift_eye`,
  `Dynamics.controlAffineAction_planarSkewMatrix_sandwich`,
  `Dynamics.controlAffineAction_neg_id_sandwich`,
  `Dynamics.not_exists_isAdmissibleControlTransfer_zero_diffusion`: exact zero-drift,
  skew/contraction two-sided witnesses on `EuclideanSpace ℝ (Fin 2)`, and infeasibility
  sharpness counterexample.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Real Set
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Dynamics

/-! ### 1. Control Energy, Admissible Transfers, and Action Functionals -/

section Energy

variable {F : Type*} [NormedAddCommGroup F]

/-- **Control $L^2$ energy** `(1 / 2) * ∫ t in 0..T, ‖u t‖ ^ 2` of a control curve `u : ℝ → F`
over `[0, T]`. -/
noncomputable def controlEnergyL2 (T : ℝ) (u : ℝ → F) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2

/-- Defining equality for `Dynamics.controlEnergyL2`. -/
theorem controlEnergyL2_def (T : ℝ) (u : ℝ → F) :
    controlEnergyL2 T u = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := rfl

@[simp, grind =]
theorem controlEnergyL2_zero (u : ℝ → F) : controlEnergyL2 0 u = 0 := by
  simp [controlEnergyL2_def]

/-- Nonnegativity of `Dynamics.controlEnergyL2 T u` for `0 ≤ T`. -/
theorem controlEnergyL2_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ → F) :
    0 ≤ controlEnergyL2 T u := by
  rw [controlEnergyL2_def]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

end Energy

section Admissible

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- **Admissible control-affine transfer** from `x` to `y` on `[0, T]`: `0 ≤ T`, `γ 0 = x`,
`γ T = y`, `γ` is absolutely continuous on `[0, T]`, `u` is a.e. strongly measurable with
`‖u‖ ^ 2 ∈ L¹([0, T])`, `t ↦ f (γ t) + g (γ t) (u t)` is integrable on `[0, T]`, and
`γ'(t) = f (γ t) + g (γ t) (u t)` almost everywhere on `[0, T]`. -/
def IsAdmissibleControlTransfer (f : E → E) (g : E → F → E) (T : ℝ) (x y : E)
    (u : ℝ → F) (γ : ℝ → E) : Prop :=
  0 ≤ T ∧ γ 0 = x ∧ γ T = y ∧ AbsolutelyContinuousOnInterval γ 0 T ∧
    AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) ∧
    IntegrableOn (fun t ↦ f (γ t) + g (γ t) (u t)) (Icc 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t) + g (γ t) (u t)) t

/-- Defining equality for `Dynamics.IsAdmissibleControlTransfer`. -/
theorem isAdmissibleControlTransfer_def (f : E → E) (g : E → F → E) (T : ℝ) (x y : E)
    (u : ℝ → F) (γ : ℝ → E) :
    IsAdmissibleControlTransfer f g T x y u γ =
      (0 ≤ T ∧ γ 0 = x ∧ γ T = y ∧ AbsolutelyContinuousOnInterval γ 0 T ∧
        AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) ∧
        IntegrableOn (fun t ↦ f (γ t) + g (γ t) (u t)) (Icc 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t) + g (γ t) (u t)) t) := rfl

@[grind =]
theorem isAdmissibleControlTransfer_iff (f : E → E) (g : E → F → E) (T : ℝ) (x y : E)
    (u : ℝ → F) (γ : ℝ → E) :
    IsAdmissibleControlTransfer f g T x y u γ ↔
      0 ≤ T ∧ γ 0 = x ∧ γ T = y ∧ AbsolutelyContinuousOnInterval γ 0 T ∧
        AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) ∧
        IntegrableOn (fun t ↦ f (γ t) + g (γ t) (u t)) (Icc 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t) + g (γ t) (u t)) t := Iff.rfl

namespace IsAdmissibleControlTransfer

variable {f : E → E} {g : E → F → E} {T : ℝ} {x y : E} {u : ℝ → F} {γ : ℝ → E}

/-- Nonnegativity of the time horizon `T` for an admissible transfer. -/
theorem nonneg_horizon (h : IsAdmissibleControlTransfer f g T x y u γ) : 0 ≤ T := h.1

/-- Initial state `γ 0 = x` for an admissible transfer. -/
theorem init (h : IsAdmissibleControlTransfer f g T x y u γ) : γ 0 = x := h.2.1

/-- Terminal state `γ T = y` for an admissible transfer. -/
theorem terminal (h : IsAdmissibleControlTransfer f g T x y u γ) : γ T = y := h.2.2.1

/-- Absolute continuity of `γ` on `[0, T]` for an admissible transfer. -/
theorem absolutelyContinuousOnInterval (h : IsAdmissibleControlTransfer f g T x y u γ) :
    AbsolutelyContinuousOnInterval γ 0 T := h.2.2.2.1

/-- Strong measurability of `u` on `[0, T]` for an admissible transfer. -/
theorem aestronglyMeasurable (h : IsAdmissibleControlTransfer f g T x y u γ) :
    AEStronglyMeasurable u (volume.restrict (Icc 0 T)) := h.2.2.2.2.1

/-- Squared-norm integrability of `u` on `[0, T]` for an admissible transfer. -/
theorem integrableOn_norm_sq (h : IsAdmissibleControlTransfer f g T x y u γ) :
    IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) := h.2.2.2.2.2.1

/-- Integrability of the vector field `t ↦ f (γ t) + g (γ t) (u t)` on `[0, T]`. -/
theorem integrableOn_rhs (h : IsAdmissibleControlTransfer f g T x y u γ) :
    IntegrableOn (fun t ↦ f (γ t) + g (γ t) (u t)) (Icc 0 T) := h.2.2.2.2.2.2.1

/-- Almost-everywhere differential equation `HasDerivAt γ (f (γ t) + g (γ t) (u t)) t` on
`[0, T]`. -/
theorem ae_hasDerivAt (h : IsAdmissibleControlTransfer f g T x y u γ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t) + g (γ t) (u t)) t := h.2.2.2.2.2.2.2

/-- Nonnegativity of the control energy `controlEnergyL2 T u` for an admissible transfer. -/
theorem nonneg_controlEnergyL2 (h : IsAdmissibleControlTransfer f g T x y u γ) :
    0 ≤ controlEnergyL2 T u :=
  controlEnergyL2_nonneg h.nonneg_horizon u

/-- Integral representation `γ t = x + ∫ s in 0..t, (f (γ s) + g (γ s) (u s))` on `[0, T]`
when `E` is complete. -/
theorem eq_add_intervalIntegral [CompleteSpace E]
    (h : IsAdmissibleControlTransfer f g T x y u γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ t = x + ∫ s in (0 : ℝ)..t, (f (γ s) + g (γ s) (u s)) := by
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h.nonneg_horizon h.integrableOn_rhs).mp ⟨h.absolutelyContinuousOnInterval, h.ae_hasDerivAt⟩ t ht
  rwa [h.init] at heq

end IsAdmissibleControlTransfer

/-- **Extended-real control-affine action functional** (`⊤` when infeasible) from `x` to `y` over
horizon `T`. -/
noncomputable def controlAffineActionENN (f : E → E) (g : E → F → E) (T : ℝ) (x y : E) : ℝ≥0∞ :=
  ⨅ (u : ℝ → F) (_ : ∃ γ, IsAdmissibleControlTransfer f g T x y u γ),
    ENNReal.ofReal (controlEnergyL2 T u)

/-- Defining equality for `Dynamics.controlAffineActionENN`. -/
theorem controlAffineActionENN_def (f : E → E) (g : E → F → E) (T : ℝ) (x y : E) :
    controlAffineActionENN f g T x y =
      ⨅ (u : ℝ → F) (_ : ∃ γ, IsAdmissibleControlTransfer f g T x y u γ),
        ENNReal.ofReal (controlEnergyL2 T u) := rfl

/-- **Real-valued control-affine action functional** (`0` when infeasible by Mathlib `sInf`
convention; prefer `Dynamics.controlAffineActionENN` or guard with feasibility). -/
noncomputable def controlAffineAction (f : E → E) (g : E → F → E) (T : ℝ) (x y : E) : ℝ :=
  sInf (controlEnergyL2 T '' {u : ℝ → F | ∃ γ, IsAdmissibleControlTransfer f g T x y u γ})

/-- Defining equality for `Dynamics.controlAffineAction`. -/
theorem controlAffineAction_def (f : E → E) (g : E → F → E) (T : ℝ) (x y : E) :
    controlAffineAction f g T x y =
      sInf (controlEnergyL2 T '' {u : ℝ → F | ∃ γ, IsAdmissibleControlTransfer f g T x y u γ}) :=
  rfl

/-- Unconditional nonnegativity of `Dynamics.controlAffineAction`. -/
theorem controlAffineAction_nonneg (f : E → E) (g : E → F → E) (T : ℝ) (x y : E) :
    0 ≤ controlAffineAction f g T x y := by
  rw [controlAffineAction_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, ⟨γ, hγ⟩, rfl⟩
  exact hγ.nonneg_controlEnergyL2

/-- Any admissible transfer bounds `Dynamics.controlAffineActionENN` above by its energy. -/
theorem controlAffineActionENN_le_of_isAdmissible {f : E → E} {g : E → F → E} {T : ℝ}
    {x y : E} {u : ℝ → F} {γ : ℝ → E} (h : IsAdmissibleControlTransfer f g T x y u γ) :
    controlAffineActionENN f g T x y ≤ ENNReal.ofReal (controlEnergyL2 T u) := by
  rw [controlAffineActionENN_def]
  exact iInf₂_le u ⟨γ, h⟩

/-- Feasibility implies finiteness of `Dynamics.controlAffineActionENN`. -/
theorem controlAffineActionENN_ne_top_of_exists {f : E → E} {g : E → F → E} {T : ℝ}
    {x y : E} (hfe : ∃ u γ, IsAdmissibleControlTransfer f g T x y u γ) :
    controlAffineActionENN f g T x y ≠ ⊤ := by
  obtain ⟨u, γ, hγ⟩ := hfe
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (controlAffineActionENN_le_of_isAdmissible hγ)

/-- Infeasibility implies `Dynamics.controlAffineActionENN f g T x y = ⊤`. -/
theorem controlAffineActionENN_eq_top_of_not_exists {f : E → E} {g : E → F → E} {T : ℝ}
    {x y : E} (hinfe : ¬ ∃ u γ, IsAdmissibleControlTransfer f g T x y u γ) :
    controlAffineActionENN f g T x y = ⊤ := by
  rw [controlAffineActionENN_def]
  simp only [iInf_eq_top]
  intro u ⟨γ, hγ⟩
  exact absurd ⟨u, γ, hγ⟩ hinfe

/-- Unconditional agreement between `Dynamics.controlAffineAction` and
`(Dynamics.controlAffineActionENN ...).toReal` (including infeasible pairs, where both are `0`). -/
theorem controlAffineAction_eq_toReal_controlAffineActionENN
    (f : E → E) (g : E → F → E) (T : ℝ) (x y : E) :
    controlAffineAction f g T x y = (controlAffineActionENN f g T x y).toReal := by
  by_cases hfe : ∃ u γ, IsAdmissibleControlTransfer f g T x y u γ
  · obtain ⟨u₀, γ₀, h₀⟩ := hfe
    set S : Set ℝ :=
      controlEnergyL2 T '' {u : ℝ → F | ∃ γ, IsAdmissibleControlTransfer f g T x y u γ}
    have hS_ne : S.Nonempty := ⟨controlEnergyL2 T u₀, u₀, ⟨γ₀, h₀⟩, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨u, ⟨γ, hγ⟩, rfl⟩; exact hγ.nonneg_controlEnergyL2⟩
    have hS_nn : 0 ≤ sInf S := Real.sInf_nonneg fun _ ⟨u, ⟨γ, hγ⟩, hu⟩ ↦
      hu ▸ hγ.nonneg_controlEnergyL2
    have hne_top : controlAffineActionENN f g T x y ≠ ⊤ :=
      controlAffineActionENN_ne_top_of_exists ⟨u₀, γ₀, h₀⟩
    have h_le : sInf S ≤ (controlAffineActionENN f g T x y).toReal := by
      have hENN : ENNReal.ofReal (sInf S) ≤ controlAffineActionENN f g T x y := by
        rw [controlAffineActionENN_def]
        refine le_iInf₂ fun u ⟨γ, hγ⟩ ↦ ENNReal.ofReal_le_ofReal ?_
        exact csInf_le hS_bdd ⟨u, ⟨γ, hγ⟩, rfl⟩
      have htoReal := ENNReal.toReal_mono hne_top hENN
      rwa [ENNReal.toReal_ofReal hS_nn] at htoReal
    have h_ge : (controlAffineActionENN f g T x y).toReal ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨u, ⟨γ, hγ⟩, rfl⟩
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (controlAffineActionENN_le_of_isAdmissible hγ)
      rwa [ENNReal.toReal_ofReal hγ.nonneg_controlEnergyL2] at htoReal
    exact le_antisymm h_le h_ge
  · have hS_empty :
        {u : ℝ → F | ∃ γ, IsAdmissibleControlTransfer f g T x y u γ} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨γ, hγ⟩; exact hfe ⟨u, γ, hγ⟩
    rw [controlAffineAction_def, hS_empty, Set.image_empty, Real.sInf_empty,
      controlAffineActionENN_eq_top_of_not_exists hfe, ENNReal.toReal_top]

/-- Any admissible transfer bounds `Dynamics.controlAffineAction` above by its energy. -/
theorem controlAffineAction_le_of_isAdmissible {f : E → E} {g : E → F → E} {T : ℝ}
    {x y : E} {u : ℝ → F} {γ : ℝ → E} (h : IsAdmissibleControlTransfer f g T x y u γ) :
    controlAffineAction f g T x y ≤ controlEnergyL2 T u := by
  rw [controlAffineAction_def]
  exact csInf_le ⟨0, by rintro _ ⟨v, ⟨δ, hδ⟩, rfl⟩; exact hδ.nonneg_controlEnergyL2⟩
    ⟨u, ⟨γ, h⟩, rfl⟩

/-- Lower bound criterion for `Dynamics.controlAffineActionENN` without a feasibility hypothesis. -/
theorem le_controlAffineActionENN {f : E → E} {g : E → F → E} {T : ℝ} {x y : E} {c : ℝ≥0∞}
    (hc : ∀ u γ, IsAdmissibleControlTransfer f g T x y u γ →
      c ≤ ENNReal.ofReal (controlEnergyL2 T u)) :
    c ≤ controlAffineActionENN f g T x y := by
  rw [controlAffineActionENN_def]
  exact le_iInf₂ fun u ⟨γ, hγ⟩ ↦ hc u γ hγ

/-- Lower bound criterion for `Dynamics.controlAffineAction` guarded by feasibility `hfe`. -/
theorem le_controlAffineAction_of_exists {f : E → E} {g : E → F → E} {T : ℝ} {x y : E} {c : ℝ}
    (hfe : ∃ u γ, IsAdmissibleControlTransfer f g T x y u γ)
    (hc : ∀ u γ, IsAdmissibleControlTransfer f g T x y u γ → c ≤ controlEnergyL2 T u) :
    c ≤ controlAffineAction f g T x y := by
  obtain ⟨u₀, γ₀, h₀⟩ := hfe
  rw [controlAffineAction_def]
  refine le_csInf ⟨controlEnergyL2 T u₀, u₀, ⟨γ₀, h₀⟩, rfl⟩ ?_
  rintro _ ⟨u, ⟨γ, hγ⟩, rfl⟩
  exact hc u γ hγ

end Admissible

/-! ### 2. Upper Bound via Feedback Linearization -/

section FeedbackLinearization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- Straight-line interpolation path `t ↦ x + (t / T) • (y - x)` from `x` to `y` over horizon `T`.
-/
noncomputable def linePath (T : ℝ) (x y : E) (t : ℝ) : E := x + (t / T) • (y - x)

/-- Defining equality for `Dynamics.linePath`. -/
theorem linePath_def (T : ℝ) (x y : E) :
    linePath T x y = fun t ↦ x + (t / T) • (y - x) := rfl

@[simp, grind =]
theorem linePath_apply (T : ℝ) (x y : E) (t : ℝ) :
    linePath T x y t = x + (t / T) • (y - x) := rfl

/-- Initial value `Dynamics.linePath T x y 0 = x`. -/
theorem linePath_zero (T : ℝ) (x y : E) : linePath T x y 0 = x := by
  simp [linePath_apply]

/-- Terminal value `Dynamics.linePath T x y T = y` when `T ≠ 0`. -/
theorem linePath_self {T : ℝ} (hT : T ≠ 0) (x y : E) : linePath T x y T = y := by
  simp [linePath_apply, div_self hT]

/-- Continuity of `Dynamics.linePath T x y` on `ℝ`. -/
theorem continuous_linePath (T : ℝ) (x y : E) : Continuous (linePath T x y) := by
  unfold linePath
  fun_prop

/-- Derivative of `Dynamics.linePath T x y` at every `t : ℝ` is `T⁻¹ • (y - x)`. -/
theorem hasDerivAt_linePath (T : ℝ) (x y : E) (t : ℝ) :
    HasDerivAt (linePath T x y) (T⁻¹ • (y - x)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s / T) • (y - x)) (T⁻¹ • (y - x)) t := by
    simpa only [id_eq, one_div] using ((hasDerivAt_id t).div_const T).smul_const (y - x)
  rw [linePath_def]
  exact h1.const_add x

/-- Absolute continuity of `Dynamics.linePath T x y` on `[0, T]` (and `uIcc 0 T`). -/
theorem absolutelyContinuousOnInterval_linePath (T : ℝ) (x y : E) :
    AbsolutelyContinuousOnInterval (linePath T x y) 0 T :=
  ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (continuous_linePath T x y).continuousOn (s := (∅ : Set ℝ)) countable_empty
    (fun t _ ↦ hasDerivAt_linePath T x y t) intervalIntegrable_const

/-- Admissibility of the feedback-linearized control along `Dynamics.linePath` using a right
inverse `k` of `g`. -/
theorem isAdmissibleControlTransfer_linePath {f : E → E} {g : E → F → E} {k : E → E → F}
    {T : ℝ} {x y : E} (hT : 0 < T) (hk_inv : ∀ z v, g z (k z v) = v)
    (hk_meas : AEStronglyMeasurable
      (fun t ↦ k (linePath T x y t) (T⁻¹ • (y - x) - f (linePath T x y t)))
      (volume.restrict (Icc 0 T)))
    (hk_int : IntegrableOn
      (fun t ↦ ‖k (linePath T x y t) (T⁻¹ • (y - x) - f (linePath T x y t))‖ ^ 2)
      (Icc 0 T)) :
    IsAdmissibleControlTransfer f g T x y
      (fun t ↦ k (linePath T x y t) (T⁻¹ • (y - x) - f (linePath T x y t)))
      (linePath T x y) := by
  have hrhs : ∀ t : ℝ, f (linePath T x y t) +
      g (linePath T x y t) (k (linePath T x y t) (T⁻¹ • (y - x) - f (linePath T x y t))) =
      T⁻¹ • (y - x) := fun t ↦ by
    rw [hk_inv]; abel
  refine ⟨hT.le, linePath_zero T x y, linePath_self hT.ne' x y,
    absolutelyContinuousOnInterval_linePath T x y, hk_meas, hk_int, ?_, ?_⟩
  · simp_rw [hrhs]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  · filter_upwards with t
    rw [hrhs t]
    exact hasDerivAt_linePath T x y t

/-- General feedback-linearization upper bound on `Dynamics.controlAffineAction` along
`Dynamics.linePath`. -/
theorem controlAffineAction_le_integral_linePath {f : E → E} {g : E → F → E} {k : E → E → F}
    {T : ℝ} {x y : E} (hT : 0 < T) (hk_inv : ∀ z v, g z (k z v) = v)
    (hk_meas : AEStronglyMeasurable
      (fun t ↦ k (linePath T x y t) (T⁻¹ • (y - x) - f (linePath T x y t)))
      (volume.restrict (Icc 0 T)))
    (hk_int : IntegrableOn
      (fun t ↦ ‖k (linePath T x y t) (T⁻¹ • (y - x) - f (linePath T x y t))‖ ^ 2)
      (Icc 0 T)) :
    controlAffineAction f g T x y ≤
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        ‖k (linePath T x y t) (T⁻¹ • (y - x) - f (linePath T x y t))‖ ^ 2 :=
  controlAffineAction_le_of_isAdmissible
    (isAdmissibleControlTransfer_linePath hT hk_inv hk_meas hk_int)

/-- Feedback-linearization feasibility and action upper bound under a quadratic right-inverse norm
estimate `‖k z v‖ ^ 2 ≤ lam0⁻¹ * ‖v‖ ^ 2` and continuity of `f`. -/
theorem controlAffineAction_le_inv_mul_integral_linePath {f : E → E} {g : E → F → E}
    {k : E → E → F} {T lam0 : ℝ} {x y : E} (hT : 0 < T) (hf : Continuous f) (hlam0 : 0 < lam0)
    (hk_inv : ∀ z v, g z (k z v) = v) (hk_bd : ∀ z v, ‖k z v‖ ^ 2 ≤ lam0⁻¹ * ‖v‖ ^ 2)
    (hk_meas : AEStronglyMeasurable
      (fun t ↦ k (linePath T x y t) (T⁻¹ • (y - x) - f (linePath T x y t)))
      (volume.restrict (Icc 0 T))) :
    (∃ u γ, IsAdmissibleControlTransfer f g T x y u γ) ∧
      controlAffineAction f g T x y ≤
        (2 * lam0)⁻¹ * ∫ t in (0 : ℝ)..T, ‖T⁻¹ • (y - x) - f (linePath T x y t)‖ ^ 2 := by
  let res : ℝ → E := fun t ↦ T⁻¹ • (y - x) - f (linePath T x y t)
  let u : ℝ → F := fun t ↦ k (linePath T x y t) (res t)
  have hres_cont : Continuous res :=
    continuous_const.sub (hf.comp (continuous_linePath T x y))
  have hres_sq_cont : Continuous fun t ↦ ‖res t‖ ^ 2 := hres_cont.norm.pow 2
  have hdom_int : IntegrableOn (fun t ↦ lam0⁻¹ * ‖res t‖ ^ 2) (Icc 0 T) :=
    hres_sq_cont.continuousOn.integrableOn_Icc.const_mul lam0⁻¹
  have hu_sq_meas : AEStronglyMeasurable (fun t ↦ ‖u t‖ ^ 2) (volume.restrict (Icc 0 T)) :=
    (continuous_pow 2).comp_aestronglyMeasurable hk_meas.norm
  have hu_sq_int : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) := by
    refine hdom_int.mono' hu_sq_meas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hk_bd (linePath T x y t) (res t)
  have hadm := isAdmissibleControlTransfer_linePath hT hk_inv hk_meas hu_sq_int
  refine ⟨⟨u, linePath T x y, hadm⟩, ?_⟩
  have hle := controlAffineAction_le_of_isAdmissible hadm
  rw [controlEnergyL2_def] at hle
  have hint_le : ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, lam0⁻¹ * ‖res t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hu_sq_int)
      ((continuous_const.mul hres_sq_cont).intervalIntegrable 0 T)
      fun t _ ↦ hk_bd (linePath T x y t) (res t)
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hcoef : (1 / 2 : ℝ) * lam0⁻¹ = (2 * lam0)⁻¹ := by
    field_simp [hlam0.ne']
  calc controlAffineAction f g T x y
    _ ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := hle
    _ ≤ (1 / 2 : ℝ) * (lam0⁻¹ * ∫ t in (0 : ℝ)..T, ‖res t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 * lam0)⁻¹ * ∫ t in (0 : ℝ)..T, ‖res t‖ ^ 2 := by
        rw [← mul_assoc, hcoef]

end FeedbackLinearization

section EuclideanMatrixUpper

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_mul_transpose_toEuclideanCLM_eq_norm_sq
    (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) w⟫_ℝ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ w‖ ^ 2 := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← Matrix.conjTranspose_eq_transpose_of_trivial A, ← Matrix.adjoint_toEuclideanCLM,
    ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

private lemma norm_toEuclideanCLM_eq_transpose (A : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A, ← Matrix.adjoint_toEuclideanCLM,
    LinearIsometryEquiv.norm_map]

/-- Uniform lower ellipticity of `A * Aᵀ` implies positive definiteness `(A * Aᵀ).PosDef`. -/
theorem posDef_mul_transpose_of_le_inner {A : Matrix ι ι ℝ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hA : ∀ w : EuclideanSpace ℝ ι,
      lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) w⟫_ℝ) :
    (A * Aᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self A
  · let w : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hw : w ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
    have hw_pos : 0 < lam0 * ‖w‖ ^ 2 := mul_pos hlam0 (sq_pos_of_pos (norm_pos_iff.mpr hw))
    have hquad : lam0 * ‖w‖ ^ 2 ≤ star x ⬝ᵥ (A * Aᵀ) *ᵥ x := by
      simpa only [Matrix.inner_toEuclideanCLM, star_trivial] using hA w
    exact hw_pos.trans_le hquad

/-- Uniform lower ellipticity of `A * Aᵀ` implies invertibility `IsUnit A`. -/
theorem isUnit_of_le_inner_mul_transpose {A : Matrix ι ι ℝ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hA : ∀ w : EuclideanSpace ℝ ι,
      lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) w⟫_ℝ) :
    IsUnit A := by
  have hdet_pos : 0 < (A * Aᵀ).det := (posDef_mul_transpose_of_le_inner hlam0 hA).det_pos
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet_pos
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (sq_pos_iff.mp hdet_pos))

/-- Right-inverse cancellation
`Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v) = v` for invertible
`A`. -/
theorem toEuclideanCLM_apply_inv_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v) = v :=
  Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)) v

/-- Elliptic inverse operator bound:
`lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) w⟫_ℝ` with `0 < lam0` implies
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v‖ ^ 2 ≤ lam0⁻¹ * ‖v‖ ^ 2`. -/
theorem norm_toEuclideanCLM_inv_sq_le_of_le_inner {A : Matrix ι ι ℝ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hA : ∀ w : EuclideanSpace ℝ ι,
      lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) w⟫_ℝ)
    (v : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v‖ ^ 2 ≤ lam0⁻¹ * ‖v‖ ^ 2 := by
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_le_inner_mul_transpose hlam0 hA)
  have hinvT_pt : ∀ y : EuclideanSpace ℝ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)ᵀ y‖ ≤ Real.sqrt lam0⁻¹ * ‖y‖ := fun y ↦ by
    have happ : Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)ᵀ y) = y :=
      by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one, map_one,
        one_apply_eq_self]
    have hsq : lam0 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)ᵀ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      simpa only [inner_mul_transpose_toEuclideanCLM_eq_norm_sq, happ] using
        hA (Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)ᵀ y)
    have hsq' :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)ᵀ y‖ ^ 2 ≤ (Real.sqrt lam0⁻¹ * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hlam0.le)]
      exact (le_inv_mul_iff₀ hlam0).mpr hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ Real.sqrt lam0⁻¹ := by
    rw [norm_toEuclideanCLM_eq_transpose]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hinvT_pt
  have hv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v‖ ≤ Real.sqrt lam0⁻¹ * ‖v‖ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v‖ ^ 2
    _ ≤ (Real.sqrt lam0⁻¹ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    _ = lam0⁻¹ * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hlam0.le)]

/-- Measurability of matrix inversion `M ↦ M⁻¹` on `Matrix ι ι ℝ` via
`M⁻¹ = M.det⁻¹ • M.adjugate`. -/
theorem measurable_matrix_inv : Measurable (fun M : Matrix ι ι ℝ ↦ M⁻¹) := by
  have hinv_eq : (fun M : Matrix ι ι ℝ ↦ M⁻¹) = fun M ↦ M.det⁻¹ • M.adjugate := by
    ext M i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv_eq]
  exact continuous_smul.measurable.comp
    ((continuous_id.matrix_det.measurable.inv).prodMk continuous_id.matrix_adjugate.measurable)

private lemma aestronglyMeasurable_inv_linePath {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {T : ℝ} {x y : EuclideanSpace ℝ ι}
    (hf : Continuous f) (hg_meas : Measurable g) :
    AEStronglyMeasurable
      (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g (linePath T x y t))⁻¹
        (T⁻¹ • (y - x) - f (linePath T x y t)))
      (volume.restrict (Icc 0 T)) := by
  have hline : Measurable (linePath T x y) := (continuous_linePath T x y).measurable
  have hginv : Measurable fun t ↦ (g (linePath T x y t))⁻¹ :=
    measurable_matrix_inv.comp (hg_meas.comp hline)
  have hres_cont : Continuous fun t ↦ T⁻¹ • (y - x) - f (linePath T x y t) :=
    continuous_const.sub (hf.comp (continuous_linePath T x y))
  have heq : (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g (linePath T x y t))⁻¹
        (T⁻¹ • (y - x) - f (linePath T x y t))) =
      fun t ↦ WithLp.toLp 2 (fun i : ι ↦
        ∑ j : ι, (g (linePath T x y t))⁻¹ i j *
          (T⁻¹ • (y - x) - f (linePath T x y t)).ofLp j) := by
    ext t i
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [heq]
  have happ : Measurable fun t ↦ WithLp.toLp 2 (fun i : ι ↦
      ∑ j : ι, (g (linePath T x y t))⁻¹ i j *
        (T⁻¹ • (y - x) - f (linePath T x y t)).ofLp j) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (hginv.eval_matrix (i := i) (j := j)).mul
          ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable.comp hres_cont.measurable))
  exact happ.aestronglyMeasurable

private lemma elliptic_feedback_bound
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {T lam0 : ℝ} {x y : EuclideanSpace ℝ ι}
    (hT : 0 < T) (hf : Continuous f) (hg_meas : Measurable g) (hlam0 : 0 < lam0)
    (hg_ell : ∀ z w, lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g z * (g z)ᵀ) w⟫_ℝ) :
    (∃ u γ, IsAdmissibleControlTransfer f (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x
      y u γ) ∧
      controlAffineAction f (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y ≤
        (1 / (2 * lam0)) * ∫ t in (0 : ℝ)..T, ‖T⁻¹ • (y - x) - f (linePath T x y t)‖ ^ 2 := by
  simpa only [one_div] using controlAffineAction_le_inv_mul_integral_linePath
    (f := f) (g := fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u)
    (k := fun z v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z)⁻¹ v) hT hf hlam0
    (fun z v ↦ toEuclideanCLM_apply_inv_of_isUnit
      (isUnit_of_le_inner_mul_transpose hlam0 (hg_ell z)) v)
    (fun z v ↦ norm_toEuclideanCLM_inv_sq_le_of_le_inner hlam0 (hg_ell z) v)
    (aestronglyMeasurable_inv_linePath hf hg_meas)

/-- Existence of an admissible control transfer under uniform lower ellipticity on
`EuclideanSpace ℝ ι`. -/
theorem exists_isAdmissibleControlTransfer_of_elliptic
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {T lam0 : ℝ} {x y : EuclideanSpace ℝ ι}
    (hT : 0 < T) (hf : Continuous f) (hg_meas : Measurable g) (hlam0 : 0 < lam0)
    (hg_ell : ∀ z w, lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g z * (g z)ᵀ) w⟫_ℝ) :
    ∃ u γ, IsAdmissibleControlTransfer f (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y u
      γ :=
  (elliptic_feedback_bound hT hf hg_meas hlam0 hg_ell).1

/-- Elliptic feedback-linearization upper bound on `Dynamics.controlAffineAction` on
`EuclideanSpace ℝ ι`. -/
theorem controlAffineAction_le_of_elliptic
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {T lam0 : ℝ} {x y : EuclideanSpace ℝ ι}
    (hT : 0 < T) (hf : Continuous f) (hg_meas : Measurable g) (hlam0 : 0 < lam0)
    (hg_ell : ∀ z w, lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g z * (g z)ᵀ) w⟫_ℝ) :
    controlAffineAction f (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y ≤
      (1 / (2 * lam0)) * ∫ t in (0 : ℝ)..T, ‖T⁻¹ • (y - x) - f (linePath T x y t)‖ ^ 2 :=
  (elliptic_feedback_bound hT hf hg_meas hlam0 hg_ell).2

end EuclideanMatrixUpper

/-! ### 3. Lower Bound via Alekseev Nonlinear Variation of Parameters -/

section AlekseevLower

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F]

/-- Alekseev squared-distance bound for any admissible control transfer:
`‖y - ODE.autFlow f T x‖ ^ 2 ≤ 2 * lam1 * ODE.flowSensitivity T f * controlEnergyL2 T u`. -/
theorem norm_sub_autFlow_sq_le_of_isAdmissibleControlTransfer
    {f : E → E} {g : E → F → E} {Kf : ℝ≥0} {T lam1 : ℝ} {x y : E} {u : ℝ → F} {γ : ℝ → E}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f)
    (hg_bd : ∀ z w, ‖g z w‖ ^ 2 ≤ lam1 * ‖w‖ ^ 2)
    (hγ : IsAdmissibleControlTransfer f g T x y u γ) :
    ‖y - ODE.autFlow f T x‖ ^ 2 ≤
      2 * lam1 * ODE.flowSensitivity T f * controlEnergyL2 T u := by
  have hT : 0 ≤ T := hγ.nonneg_horizon
  let γ' : ℝ → E := fun t ↦ f (γ t) + g (γ t) (u t)
  have hγ_cont : ContinuousOn γ (Icc 0 T) :=
    uIcc_of_le hT ▸ hγ.absolutelyContinuousOnInterval.continuousOn
  have hfγ_cont : ContinuousOn (fun t ↦ f (γ t)) (Icc 0 T) :=
    hf_lip.continuous.comp_continuousOn hγ_cont
  have hres_pt : ∀ t : ℝ, γ' t - f (γ t) = g (γ t) (u t) := fun t ↦ by
    simp [γ']
  have hres_meas : AEStronglyMeasurable (fun t ↦ γ' t - f (γ t)) (volume.restrict (Icc 0 T)) :=
    hγ.integrableOn_rhs.aestronglyMeasurable.sub
      (hfγ_cont.aestronglyMeasurable measurableSet_Icc)
  have hres_sq_int : IntegrableOn (fun t ↦ ‖γ' t - f (γ t)‖ ^ 2) (Icc 0 T) := by
    refine (hγ.integrableOn_norm_sq.const_mul |lam1|).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hres_meas.norm)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hres_pt t]
    calc ‖g (γ t) (u t)‖ ^ 2
      _ ≤ lam1 * ‖u t‖ ^ 2 := hg_bd (γ t) (u t)
      _ ≤ |lam1| * ‖u t‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self lam1) (sq_nonneg _)
  have halek := ODE.norm_sub_autFlow_sq_le_flowSensitivity_mul hf_smooth hf_lip hT
    hγ.absolutelyContinuousOnInterval hγ.integrableOn_rhs hγ.ae_hasDerivAt hres_sq_int
  rw [hγ.terminal, hγ.init] at halek
  have hint_le : ∫ t in (0 : ℝ)..T, ‖γ' t - f (γ t)‖ ^ 2 ≤
      lam1 * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hres_sq_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (hγ.integrableOn_norm_sq.const_mul lam1))
      fun t _ ↦ by rw [hres_pt t]; exact hg_bd (γ t) (u t)
  calc ‖y - ODE.autFlow f T x‖ ^ 2
    _ ≤ ODE.flowSensitivity T f * ∫ t in (0 : ℝ)..T, ‖γ' t - f (γ t)‖ ^ 2 := halek
    _ ≤ ODE.flowSensitivity T f * (lam1 * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (ODE.flowSensitivity_nonneg hT f)
    _ = 2 * lam1 * ODE.flowSensitivity T f * controlEnergyL2 T u := by
        rw [controlEnergyL2_def]; ring

/-- Unconditional extended-real lower bound on `Dynamics.controlAffineActionENN` via Alekseev's
nonlinear variation-of-parameters formula (no feasibility or `[Nontrivial E]` assumption). -/
theorem div_le_controlAffineActionENN
    {f : E → E} {g : E → F → E} {Kf : ℝ≥0} {T lam1 : ℝ} {x y : E}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f)
    (hT : 0 < T) (hlam1 : 0 < lam1)
    (hg_bd : ∀ z w, ‖g z w‖ ^ 2 ≤ lam1 * ‖w‖ ^ 2) :
    ENNReal.ofReal (‖y - ODE.autFlow f T x‖ ^ 2 / (2 * lam1 * ODE.flowSensitivity T f)) ≤
      controlAffineActionENN f g T x y := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hy : y = ODE.autFlow f T x := Subsingleton.elim y (ODE.autFlow f T x)
    simp [hy]
  · have hS_pos : 0 < ODE.flowSensitivity T f := ODE.flowSensitivity_pos hT hf_smooth hf_lip
    have hden_pos : 0 < 2 * lam1 * ODE.flowSensitivity T f := by positivity
    refine le_controlAffineActionENN fun u γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hden_pos]
    exact (norm_sub_autFlow_sq_le_of_isAdmissibleControlTransfer hf_smooth hf_lip hg_bd hγ).trans_eq
      (mul_comm _ _)

/-- Real-valued lower bound on `Dynamics.controlAffineAction` guarded by feasibility `hfe`. -/
theorem div_le_controlAffineAction_of_exists
    {f : E → E} {g : E → F → E} {Kf : ℝ≥0} {T lam1 : ℝ} {x y : E}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f)
    (hT : 0 < T) (hlam1 : 0 < lam1)
    (hg_bd : ∀ z w, ‖g z w‖ ^ 2 ≤ lam1 * ‖w‖ ^ 2)
    (hfe : ∃ u γ, IsAdmissibleControlTransfer f g T x y u γ) :
    ‖y - ODE.autFlow f T x‖ ^ 2 / (2 * lam1 * ODE.flowSensitivity T f) ≤
      controlAffineAction f g T x y := by
  have hle := div_le_controlAffineActionENN (x := x) (y := y) hf_smooth hf_lip hT hlam1 hg_bd
  have htoReal := ENNReal.toReal_mono (controlAffineActionENN_ne_top_of_exists hfe) hle
  rw [← controlAffineAction_eq_toReal_controlAffineActionENN] at htoReal
  have hS_nn : 0 ≤ ODE.flowSensitivity T f := ODE.flowSensitivity_nonneg hT.le f
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- Quantitative exponential logarithmic-norm lower bound on `Dynamics.controlAffineAction`
combining Alekseev's stability estimate with `ODE.flowSensitivity_le_piecewise`. -/
theorem div_exp_le_controlAffineAction_of_exists
    {f : E → E} {g : E → F → E} {Kf : ℝ≥0} {T lam1 M : ℝ} {x y : E}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f)
    (hT : 0 < T) (hlam1 : 0 < lam1)
    (hg_bd : ∀ z w, ‖g z w‖ ^ 2 ≤ lam1 * ‖w‖ ^ 2)
    (hM : ∀ z : E, (fderiv ℝ f z).logNorm ≤ M)
    (hfe : ∃ u γ, IsAdmissibleControlTransfer f g T x y u γ) :
    ‖y - ODE.autFlow f T x‖ ^ 2 /
        (2 * lam1 * (if M = 0 then T else (2 * |M|)⁻¹ * Real.exp (2 * max M 0 * T))) ≤
      controlAffineAction f g T x y := by
  set B : ℝ := if M = 0 then T else (2 * |M|)⁻¹ * Real.exp (2 * max M 0 * T)
  have hB_pos : 0 < B := by
    dsimp only [B]
    split_ifs with hM0
    · exact hT
    · exact mul_pos (inv_pos.mpr (mul_pos two_pos (abs_pos.mpr hM0))) (Real.exp_pos _)
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hy : y = ODE.autFlow f T x := Subsingleton.elim y (ODE.autFlow f T x)
    rw [hy, sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
    exact controlAffineAction_nonneg f g T x (ODE.autFlow f T x)
  · have hS_pos : 0 < ODE.flowSensitivity T f := ODE.flowSensitivity_pos hT hf_smooth hf_lip
    have hS_le : ODE.flowSensitivity T f ≤ B :=
      ODE.flowSensitivity_le_piecewise hT.le hf_smooth hf_lip hM
    have hden_le : 2 * lam1 * ODE.flowSensitivity T f ≤ 2 * lam1 * B :=
      mul_le_mul_of_nonneg_left hS_le (by positivity)
    have hdiv : ‖y - ODE.autFlow f T x‖ ^ 2 / (2 * lam1 * B) ≤
        ‖y - ODE.autFlow f T x‖ ^ 2 / (2 * lam1 * ODE.flowSensitivity T f) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
    exact hdiv.trans (div_le_controlAffineAction_of_exists hf_smooth hf_lip hT hlam1 hg_bd hfe)

end AlekseevLower

section EuclideanMatrixLower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper ellipticity `⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) w⟫_ℝ ≤ lam1 * ‖w‖ ^ 2` with
`0 ≤ lam1` implies `‖Matrix.toEuclideanCLM (𝕜 := ℝ) A u‖ ^ 2 ≤ lam1 * ‖u‖ ^ 2`. -/
theorem norm_toEuclideanCLM_sq_le_of_inner_le {A : Matrix ι ι ℝ} {lam1 : ℝ} (hlam1 : 0 ≤ lam1)
    (hA : ∀ w : EuclideanSpace ℝ ι,
      ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) w⟫_ℝ ≤ lam1 * ‖w‖ ^ 2)
    (u : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A u‖ ^ 2 ≤ lam1 * ‖u‖ ^ 2 := by
  have hT_pt : ∀ w : EuclideanSpace ℝ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ w‖ ≤ Real.sqrt lam1 * ‖w‖ := fun w ↦ by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ w‖ ^ 2 ≤ (Real.sqrt lam1 * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlam1]
      simpa only [inner_mul_transpose_toEuclideanCLM_eq_norm_sq] using hA w
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Real.sqrt lam1 := by
    rw [norm_toEuclideanCLM_eq_transpose]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hT_pt
  have hu : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A u‖ ≤ Real.sqrt lam1 * ‖u‖ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg u))
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A u‖ ^ 2
    _ ≤ (Real.sqrt lam1 * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    _ = lam1 * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam1]

/-- Elliptic Euclidean Alekseev lower bound on `Dynamics.controlAffineAction` with automatic
transfer feasibility from lower ellipticity `0 < lam0`. -/
theorem div_le_controlAffineAction_of_elliptic
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {Kf : ℝ≥0} {T lam0 lam1 : ℝ} {x y : EuclideanSpace ℝ ι}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f)
    (hT : 0 < T) (hg_meas : Measurable g) (hlam0 : 0 < lam0) (hlam1 : 0 < lam1)
    (hg_lo : ∀ z w, lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g z * (g z)ᵀ) w⟫_ℝ)
    (hg_hi : ∀ z w, ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g z * (g z)ᵀ) w⟫_ℝ ≤ lam1 * ‖w‖ ^ 2) :
    ‖y - ODE.autFlow f T x‖ ^ 2 / (2 * lam1 * ODE.flowSensitivity T f) ≤
      controlAffineAction f (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y :=
  div_le_controlAffineAction_of_exists hf_smooth hf_lip hT hlam1
    (fun z u ↦ norm_toEuclideanCLM_sq_le_of_inner_le hlam1.le (hg_hi z) u)
    (exists_isAdmissibleControlTransfer_of_elliptic hT hf_lip.continuous hg_meas hlam0 hg_lo)

/-- Elliptic Euclidean exponential logarithmic-norm lower bound on `Dynamics.controlAffineAction`
with automatic transfer feasibility from lower ellipticity `0 < lam0`. -/
theorem div_exp_le_controlAffineAction_of_elliptic
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {Kf : ℝ≥0} {T lam0 lam1 M : ℝ} {x y : EuclideanSpace ℝ ι}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f)
    (hT : 0 < T) (hg_meas : Measurable g) (hlam0 : 0 < lam0) (hlam1 : 0 < lam1)
    (hg_lo : ∀ z w, lam0 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g z * (g z)ᵀ) w⟫_ℝ)
    (hg_hi : ∀ z w, ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g z * (g z)ᵀ) w⟫_ℝ ≤ lam1 * ‖w‖ ^ 2)
    (hM : ∀ z : EuclideanSpace ℝ ι, (fderiv ℝ f z).logNorm ≤ M) :
    ‖y - ODE.autFlow f T x‖ ^ 2 /
        (2 * lam1 * (if M = 0 then T else (2 * |M|)⁻¹ * Real.exp (2 * max M 0 * T))) ≤
      controlAffineAction f (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g z) u) T x y :=
  div_exp_le_controlAffineAction_of_exists hf_smooth hf_lip hT hlam1
    (fun z u ↦ norm_toEuclideanCLM_sq_le_of_inner_le hlam1.le (hg_hi z) u) hM
    (exists_isAdmissibleControlTransfer_of_elliptic hT hf_lip.continuous hg_meas hlam0 hg_lo)

end EuclideanMatrixLower

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma lipschitzWith_planarSkew :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.toLpCLM 2 Matrix.planarSkewMatrix y) := by
  let J := Matrix.toLpCLM 2 Matrix.planarSkewMatrix
  have hJ1 : ‖J‖₊ = 1 :=
    NNReal.coe_injective (by simpa using Matrix.norm_toLpCLM_two_planarSkewMatrix)
  exact hJ1 ▸ J.lipschitzWith

private lemma inner_diag_one_two_mul_transpose (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal ![(1 : ℝ), 2] * (Matrix.diagonal ![(1 : ℝ), 2])ᵀ) w⟫_ℝ =
      ‖w.ofLp 0‖ ^ 2 + 4 * ‖w.ofLp 1‖ ^ 2 := by
  have hsq : Matrix.diagonal ![(1 : ℝ), 2] * (Matrix.diagonal ![(1 : ℝ), 2])ᵀ =
      Matrix.diagonal ![(1 : ℝ), 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [hsq, Matrix.inner_toEuclideanCLM]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Real.norm_eq_abs]
  ring

private lemma diag_one_two_elliptic_bounds (w : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖w‖ ^ 2 ≤
        ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal ![(1 : ℝ), 2] * (Matrix.diagonal ![(1 : ℝ), 2])ᵀ) w⟫_ℝ ∧
      ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal ![(1 : ℝ), 2] * (Matrix.diagonal ![(1 : ℝ), 2])ᵀ) w⟫_ℝ ≤
        4 * ‖w‖ ^ 2 := by
  rw [inner_diag_one_two_mul_transpose, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  constructor <;> nlinarith [sq_nonneg ‖w.ofLp 0‖, sq_nonneg ‖w.ofLp 1‖]

/-- **Exact zero-drift action witness on `EuclideanSpace ℝ (Fin 2)`**: for `f = 0`, `g = 1`, and
`0 < T`, `Dynamics.controlAffineAction` equals `‖y - x‖ ^ 2 / (2 * T)`. -/
theorem controlAffineAction_zero_drift_eye {T : ℝ} (hT : 0 < T)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    controlAffineAction (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) u) T x y =
      ‖y - x‖ ^ 2 / (2 * T) := by
  let f0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  let g1 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hflow : ODE.autFlow f0 T x = x := by
    refine (ODE.eq_autFlow_of_hasDerivAt (K := 0)
      (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 2))) (γ := fun _ ↦ x) rfl
      (fun t ↦ by simpa [f0] using hasDerivAt_const t x) T).symm
  have hell : ∀ z w : EuclideanSpace ℝ (Fin 2),
      1 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g1 z * (g1 z)ᵀ) w⟫_ℝ := fun z w ↦ by
    simp [g1]
  have hell_hi : ∀ z w : EuclideanSpace ℝ (Fin 2),
      ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (g1 z * (g1 z)ᵀ) w⟫_ℝ ≤ 1 * ‖w‖ ^ 2 := fun z w ↦ by
    simp [g1]
  have hup := controlAffineAction_le_of_elliptic hT continuous_zero measurable_const one_pos hell
    (x := x) (y := y)
  have hint : ∫ _t in (0 : ℝ)..T, ‖T⁻¹ • (y - x) - f0 (linePath T x y _t)‖ ^ 2 =
      ‖y - x‖ ^ 2 / T := by
    simp only [f0, Pi.zero_apply, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hT), intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hT.ne']
  rw [hint] at hup
  have hup' : controlAffineAction f0 (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g1 z) u) T x y ≤
      ‖y - x‖ ^ 2 / (2 * T) := by
    refine hup.trans_eq ?_
    ring
  have hM : ∀ z : EuclideanSpace ℝ (Fin 2), (fderiv ℝ f0 z).logNorm ≤ 0 := fun z ↦ by
    simp [f0]
  have hlo := div_exp_le_controlAffineAction_of_elliptic (Kf := 0)
    (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin 2))))
    (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 2))) hT measurable_const one_pos one_pos
    hell hell_hi hM (x := x) (y := y)
  have hlo' : ‖y - ODE.autFlow f0 T x‖ ^ 2 / (2 * 1 * if (0 : ℝ) = 0 then T else
      (2 * |(0 : ℝ)|)⁻¹ * Real.exp (2 * max 0 0 * T)) ≤
      controlAffineAction f0 (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g1 z) u) T x y := hlo
  rw [hflow] at hlo'
  simp only [ite_true, mul_one] at hlo'
  exact le_antisymm hup' hlo'

/-- **Non-trivial skew-rotation witness on `EuclideanSpace ℝ (Fin 2)`**: for
`f = Matrix.toLpCLM 2 Matrix.planarSkewMatrix` and `g = diagonal ![1, 2]` (`lam0 = 1`, `lam1 = 4`),
transferring from `0` to `e₀ = EuclideanSpace.single 0 1` over `T > 0` satisfies the two-sided
strictly positive action sandwich `1 / (8 * T) ≤ controlAffineAction ≤ (T⁻¹ + T / 3) / 2`. -/
theorem controlAffineAction_planarSkewMatrix_sandwich {T : ℝ} (hT : 0 < T) :
    let J := Matrix.toLpCLM 2 Matrix.planarSkewMatrix
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![(1 : ℝ), 2]) u
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (0 : ℝ) < 1 / (8 * T) ∧
      1 / (8 * T) ≤ controlAffineAction (fun y ↦ J y) G T 0 e0 ∧
      controlAffineAction (fun y ↦ J y) G T 0 e0 ≤ (T⁻¹ + T / 3) / 2 := by
  dsimp only
  let J := Matrix.toLpCLM 2 Matrix.planarSkewMatrix
  let gMat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.diagonal ![(1 : ℝ), 2]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hJe0 : J e0 = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [J, e0, Matrix.toLpCLM_apply, Matrix.planarSkewMatrix_apply]
  have hflow0 : ODE.autFlow (fun y ↦ J y) T 0 = 0 := by
    rw [ODE.autFlow_planarSkewMatrix, map_zero]
  have hM : ∀ z : EuclideanSpace ℝ (Fin 2), (fderiv ℝ (fun y ↦ J y) z).logNorm ≤ 0 := fun z ↦ by
    rw [J.fderiv, ← Matrix.lpLogNorm_def, Matrix.lpLogNorm_two_planarSkewMatrix]
  have hlo := div_exp_le_controlAffineAction_of_elliptic (f := fun y ↦ J y) (g := gMat)
    J.contDiff lipschitzWith_planarSkew hT measurable_const one_pos (by norm_num : (0 : ℝ) < 4)
    (fun _ w ↦ (diag_one_two_elliptic_bounds w).1)
    (fun _ w ↦ (diag_one_two_elliptic_bounds w).2) hM (x := 0) (y := e0)
  rw [hflow0, sub_zero, he0_norm, one_pow] at hlo
  simp only [ite_true] at hlo
  have hlo' : 1 / (8 * T) ≤ controlAffineAction (fun y ↦ J y)
      (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (gMat z) u) T 0 e0 := by
    refine hlo.trans_eq' ?_
    ring
  have hup := controlAffineAction_le_of_elliptic (f := fun y ↦ J y) (g := gMat)
    hT J.continuous measurable_const one_pos
    (fun _ w ↦ (diag_one_two_elliptic_bounds w).1) (x := 0) (y := e0)
  have hnorm_sq : ∀ t : ℝ,
      ‖T⁻¹ • (e0 - 0) - J (linePath T 0 e0 t)‖ ^ 2 = T⁻¹ ^ 2 + (t / T) ^ 2 := fun t ↦ by
    have hline : linePath T 0 e0 t = (t / T) • e0 := by simp [linePath_apply]
    have hj : J (linePath T 0 e0 t) = (t / T) • EuclideanSpace.single 1 (1 : ℝ) := by
      rw [hline, map_smul, hJe0]
    rw [sub_zero, hj, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e0, div_pow]
  have hint : ∫ t in (0 : ℝ)..T, ‖T⁻¹ • (e0 - 0) - J (linePath T 0 e0 t)‖ ^ 2 =
      T⁻¹ + T / 3 := by
    simp_rw [hnorm_sq]
    rw [intervalIntegral.integral_add (f := fun _ ↦ T⁻¹ ^ 2) (g := fun t ↦ (t / T) ^ 2)
      intervalIntegrable_const ((continuous_id.div_const T).pow 2 |>.intervalIntegrable 0 T)]
    have h1 : ∫ _t in (0 : ℝ)..T, T⁻¹ ^ 2 = T⁻¹ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hT.ne']
    have h2 : ∫ t in (0 : ℝ)..T, (t / T) ^ 2 = T / 3 := by
      have heq : (fun t : ℝ ↦ (t / T) ^ 2) = fun t ↦ (T ^ 2)⁻¹ * t ^ 2 := by
        ext t; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_pow]
      field_simp [hT.ne']
      ring
    rw [h1, h2]
  rw [hint] at hup
  have hup' : controlAffineAction (fun y ↦ J y)
      (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (gMat z) u) T 0 e0 ≤
        (T⁻¹ + T / 3) / 2 := by
    refine hup.trans_eq ?_
    ring
  exact ⟨by positivity, hlo', hup'⟩

/-- **Negative-logNorm contraction witness on `EuclideanSpace ℝ (Fin 2)`**: for `f x = -x`
(`M = -1 < 0`) and `g = diagonal ![1, 2]` (`lam0 = 1`, `lam1 = 4`), transferring from `0` to
`e₀ = EuclideanSpace.single 0 1` over `T > 0` satisfies the strictly positive lower bound
`1 / 4 ≤ controlAffineAction` (matching the asymptotic sensitivity `1 / 2` for `M = -1`). -/
theorem controlAffineAction_neg_id_sandwich {T : ℝ} (hT : 0 < T) :
    let fNeg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ -y
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![(1 : ℝ), 2]) u
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (1 / 4 : ℝ) ≤ controlAffineAction fNeg G T 0 e0 ∧
      controlAffineAction fNeg G T 0 e0 ≤ (T⁻¹ + 1 + T / 3) / 2 := by
  dsimp only
  let fNeg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ -y
  let gMat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.diagonal ![(1 : ℝ), 2]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hsmooth : ContDiff ℝ 1 fNeg := contDiff_id.neg
  have hlip : LipschitzWith 1 fNeg := LipschitzWith.id.neg
  have hflow0 : ODE.autFlow fNeg T 0 = 0 := by
    refine (ODE.eq_autFlow_of_hasDerivAt hlip (γ := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) rfl
      (fun t ↦ by simpa [fNeg] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))) T).symm
  have hM : ∀ z : EuclideanSpace ℝ (Fin 2), (fderiv ℝ fNeg z).logNorm ≤ -1 := fun z ↦ by
    have hfd : fderiv ℝ fNeg z =
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt (x := z)).fderiv
    have hsm : (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
        (-1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      ext v
      simp
    rw [hfd, hsm, ContinuousLinearMap.logNorm_smul_one]
  have hlo := div_exp_le_controlAffineAction_of_elliptic (f := fNeg) (g := gMat)
    hsmooth hlip hT measurable_const one_pos (by norm_num : (0 : ℝ) < 4)
    (fun _ w ↦ (diag_one_two_elliptic_bounds w).1)
    (fun _ w ↦ (diag_one_two_elliptic_bounds w).2) hM (x := 0) (y := e0)
  rw [hflow0, sub_zero, he0_norm, one_pow] at hlo
  have hlo_simp : (1 : ℝ) / (2 * 4 * (if (-1 : ℝ) = 0 then T else
      (2 * |-1|)⁻¹ * Real.exp (2 * max (-1) 0 * T))) = 1 / 4 := by
    norm_num
  rw [hlo_simp] at hlo
  have hup := controlAffineAction_le_of_elliptic (f := fNeg) (g := gMat)
    hT hlip.continuous measurable_const one_pos
    (fun _ w ↦ (diag_one_two_elliptic_bounds w).1) (x := 0) (y := e0)
  have hnorm_sq : ∀ t : ℝ,
      ‖T⁻¹ • (e0 - 0) - fNeg (linePath T 0 e0 t)‖ ^ 2 = (T⁻¹ + t / T) ^ 2 := fun t ↦ by
    have hline : linePath T 0 e0 t = (t / T) • e0 := by simp [linePath_apply]
    have hsub : T⁻¹ • (e0 - 0) - fNeg (linePath T 0 e0 t) = (T⁻¹ + t / T) • e0 := by
      rw [sub_zero, hline]
      simp [fNeg, add_smul]
    rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hint : ∫ t in (0 : ℝ)..T, ‖T⁻¹ • (e0 - 0) - fNeg (linePath T 0 e0 t)‖ ^ 2 =
      T⁻¹ + 1 + T / 3 := by
    simp_rw [hnorm_sq]
    have heq : (fun t : ℝ ↦ (T⁻¹ + t / T) ^ 2) =
        fun t ↦ T⁻¹ ^ 2 + (2 * T⁻¹ ^ 2) * t + (T⁻¹ ^ 2) * t ^ 2 := by
      ext t; ring
    rw [heq]
    have hi1 : IntervalIntegrable (fun _t : ℝ ↦ T⁻¹ ^ 2) volume 0 T := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (2 * T⁻¹ ^ 2) * t) volume 0 T :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 T
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ (T⁻¹ ^ 2) * t ^ 2) volume 0 T :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow,
      show (∫ t in (0 : ℝ)..T, t) = T ^ 2 / 2 by simp]
    simp only [sub_zero, zero_pow (show (3 : ℕ) ≠ 0 by norm_num), smul_eq_mul, inv_pow]
    field_simp [hT.ne']
    ring
  rw [hint] at hup
  have hup' : controlAffineAction fNeg
      (fun z u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (gMat z) u) T 0 e0 ≤
      (T⁻¹ + 1 + T / 3) / 2 := by
    refine hup.trans_eq ?_
    ring
  exact ⟨hlo, hup'⟩

/-- **Infeasibility and ellipticity-sharpness counterexample on `ℝ`**: with zero diffusion `g = 0`
and zero drift `f = 0`, no admissible control can transfer `0` to `1` in time `T = 1`; thus
`Dynamics.controlAffineActionENN = ⊤` while the totalized real `sInf` collapses to `0 < 1 / 2`. -/
theorem not_exists_isAdmissibleControlTransfer_zero_diffusion :
    (¬ ∃ u γ, IsAdmissibleControlTransfer (0 : ℝ → ℝ) (fun _ (_ : ℝ) ↦ (0 : ℝ)) 1 0 1 u γ) ∧
      controlAffineActionENN (0 : ℝ → ℝ) (fun _ (_ : ℝ) ↦ (0 : ℝ)) 1 0 1 = ⊤ ∧
      controlAffineAction (0 : ℝ → ℝ) (fun _ (_ : ℝ) ↦ (0 : ℝ)) 1 0 1 = 0 ∧
      controlAffineAction (0 : ℝ → ℝ) (fun _ (_ : ℝ) ↦ (0 : ℝ)) 1 0 1 < (1 / 2 : ℝ) := by
  have hinfe :
      ¬ ∃ u γ, IsAdmissibleControlTransfer (0 : ℝ → ℝ) (fun _ (_ : ℝ) ↦ (0 : ℝ)) 1 0 1 u γ := by
    rintro ⟨u, γ, hγ⟩
    have h1 := hγ.eq_add_intervalIntegral (right_mem_Icc.mpr hγ.nonneg_horizon)
    simp only [Pi.zero_apply, add_zero, intervalIntegral.integral_zero, hγ.terminal] at h1
    norm_num at h1
  have henn := controlAffineActionENN_eq_top_of_not_exists hinfe
  have hreal : controlAffineAction (0 : ℝ → ℝ) (fun _ (_ : ℝ) ↦ (0 : ℝ)) 1 0 1 = 0 := by
    rw [controlAffineAction_eq_toReal_controlAffineActionENN, henn, ENNReal.toReal_top]
  exact ⟨hinfe, henn, hreal, by rw [hreal]; norm_num⟩

end Witnesses

end Dynamics
