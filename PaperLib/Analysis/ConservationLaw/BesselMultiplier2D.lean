/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich

/-!
# Two-Dimensional Bessel-Potential `L²` Fourier Multipliers

This module defines the three self-adjoint bounded $L^2(\mathbb{R}^2, \mathbb{C})$ Fourier
multipliers $T_0, T_1, T_2$ with symbols $(1 + \|\xi\|^2)^{-1/2}$, $\xi_0 (1 + \|\xi\|^2)^{-1/2}$,
and $\xi_1 (1 + \|\xi\|^2)^{-1/2}$, proves their algebraic identity $T_0^2 + T_1^2 + T_2^2 = I$
and commutativity $T_1 T_2 = T_2 T_1$, relates them to the Bessel potential $J^{-1}$ on tempered
distributions, and establishes Rellich compactness for $T_0$ on uniformly $L^2$-bounded compactly
supported sequences converging weakly in $L^2(\mathbb{R}^2, \mathbb{C})$.

## Main declarations

* `ConservationLaw.besselMultiplier0`, `ConservationLaw.besselMultiplier1`,
  `ConservationLaw.besselMultiplier2`: the bounded $L^2(\mathbb{R}^2, \mathbb{C})$ Fourier
  multipliers $T_0, T_1, T_2$.
* `ConservationLaw.inner_besselMultiplier0_left`, `ConservationLaw.inner_besselMultiplier1_left`,
  `ConservationLaw.inner_besselMultiplier2_left`: self-adjointness on
  $L^2(\mathbb{R}^2, \mathbb{C})$.
* `ConservationLaw.besselMultiplier1_besselMultiplier2_comm`: commutativity $T_1 T_2 = T_2 T_1$.
* `ConservationLaw.besselMultiplier0_sq_add_besselMultiplier1_sq_add_besselMultiplier2_sq`:
  the resolution identity $T_0^2 + T_1^2 + T_2^2 = I$.
* `ConservationLaw.toTemperedDistribution_besselMultiplier0`,
  `ConservationLaw.toTemperedDistribution_besselMultiplier1`,
  `ConservationLaw.toTemperedDistribution_besselMultiplier2`: distributional characterization of
  $T_0 = J^{-1}$, $2\pi i T_1 = J^{-1} \partial_0$, and $2\pi i T_2 = J^{-1} \partial_1$.
* `ConservationLaw.tendsto_besselMultiplier0_strong_of_compact_support`: Rellich compactness for
  $T_0$ on compactly supported weakly convergent sequences in $L^2(\mathbb{R}^2, \mathbb{C})$.
-/

public section

noncomputable section

namespace ConservationLaw

open Filter MeasureTheory Metric Set Topology
open scoped BesselPotentialSpace ComplexConjugate ContDiff ENNReal InnerProductSpace LineDeriv
  Real SchwartzMap
open TauCeti TemperedDistribution

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : E2 := EuclideanSpace.single 0 1

private abbrev e1 : E2 := EuclideanSpace.single 1 1

/-! ### Bounded `L²` Bessel-Potential Fourier Multipliers -/

private lemma norm_sq_eq_e0_e1 (ξ : E2) :
    ‖ξ‖ ^ 2 = (inner ℝ ξ e0) ^ 2 + (inner ℝ ξ e1) ^ 2 := by
  simp only [e0, e1, EuclideanSpace.inner_single_right, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, one_mul, sq_abs, conj_trivial]

private def sym0Fun (ξ : E2) : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

private def symVFun (v ξ : E2) : ℂ := ((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

private lemma continuous_one_add_norm_sq_rpow (r : ℝ) :
    Continuous (fun ξ : E2 ↦ (1 + ‖ξ‖ ^ 2) ^ r) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inl (by dsimp; positivity)

private lemma memLp_sym0Fun : MemLp sym0Fun ∞ (volume : Measure E2) := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      (continuous_one_add_norm_sq_rpow (-1 / 2))).aestronglyMeasurable
    1 (.of_forall fun ξ ↦ ?_)
  rw [sym0Fun, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)

private lemma memLp_symVFun (v : E2) : MemLp (symVFun v) ∞ (volume : Measure E2) := by
  have hcont : Continuous (fun ξ : E2 ↦ inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) :=
    (continuous_id.inner continuous_const).mul (continuous_one_add_norm_sq_rpow (-1 / 2))
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable ‖v‖
    (.of_forall fun ξ ↦ ?_)
  rw [symVFun, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1 : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
  have h2 : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
    have hpos : 0 < (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by positivity
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, div_le_one hpos, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq (norm_nonneg ξ)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  calc |inner ℝ ξ v| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)
      ≤ (‖ξ‖ * ‖v‖) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) := by gcongr
    _ = ‖v‖ * (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
    _ ≤ ‖v‖ * 1 := by gcongr
    _ = ‖v‖ := mul_one _

/-- The bounded $L^2(\mathbb{R}^2, \mathbb{C})$ Fourier multiplier with symbol
$(1 + \|\xi\|^2)^{-1/2}$. -/
def besselMultiplier0 :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Lp.fourierMultiplierCLM ℂ (memLp_sym0Fun.toLp sym0Fun)

/-- The bounded $L^2(\mathbb{R}^2, \mathbb{C})$ Fourier multiplier with symbol
$\xi_0 (1 + \|\xi\|^2)^{-1/2}$. -/
def besselMultiplier1 :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Lp.fourierMultiplierCLM ℂ ((memLp_symVFun e0).toLp (symVFun e0))

/-- The bounded $L^2(\mathbb{R}^2, \mathbb{C})$ Fourier multiplier with symbol
$\xi_1 (1 + \|\xi\|^2)^{-1/2}$. -/
def besselMultiplier2 :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Lp.fourierMultiplierCLM ℂ ((memLp_symVFun e1).toLp (symVFun e1))

private lemma adjoint_fourierMultiplierCLM_ofReal {g : E2 → ℝ}
    (hg : MemLp (fun ξ ↦ (g ξ : ℂ)) ∞ (volume : Measure E2)) :
    ContinuousLinearMap.adjoint (Lp.fourierMultiplierCLM ℂ (hg.toLp _)) =
      Lp.fourierMultiplierCLM ℂ (hg.toLp _) := by
  set m := hg.toLp (fun ξ ↦ (g ξ : ℂ))
  have hstar : star m = m := Lp.ext <| by
    filter_upwards [Lp.coeFn_star m, hg.coeFn_toLp] with ξ h1 h2; simp [h1, m, h2]
  rw [Lp.adjoint_fourierMultiplierCLM, hstar]

private lemma selfAdjoint_fourierMultiplierCLM_ofReal {g : E2 → ℝ}
    (hg : MemLp (fun ξ ↦ (g ξ : ℂ)) ∞ (volume : Measure E2))
    (f h : Lp ℂ 2 (volume : Measure E2)) :
    inner ℂ (Lp.fourierMultiplierCLM ℂ (hg.toLp _) f) h =
      inner ℂ f (Lp.fourierMultiplierCLM ℂ (hg.toLp _) h) := by
  simpa only [adjoint_fourierMultiplierCLM_ofReal hg] using
    (ContinuousLinearMap.adjoint_inner_right (Lp.fourierMultiplierCLM ℂ (hg.toLp _)) f h).symm

/-- `besselMultiplier0` is self-adjoint (`adjoint besselMultiplier0 = besselMultiplier0`). -/
@[simp]
theorem adjoint_besselMultiplier0 :
    ContinuousLinearMap.adjoint besselMultiplier0 = besselMultiplier0 :=
  adjoint_fourierMultiplierCLM_ofReal memLp_sym0Fun

/-- `besselMultiplier1` is self-adjoint (`adjoint besselMultiplier1 = besselMultiplier1`). -/
@[simp]
theorem adjoint_besselMultiplier1 :
    ContinuousLinearMap.adjoint besselMultiplier1 = besselMultiplier1 :=
  adjoint_fourierMultiplierCLM_ofReal (memLp_symVFun e0)

/-- `besselMultiplier2` is self-adjoint (`adjoint besselMultiplier2 = besselMultiplier2`). -/
@[simp]
theorem adjoint_besselMultiplier2 :
    ContinuousLinearMap.adjoint besselMultiplier2 = besselMultiplier2 :=
  adjoint_fourierMultiplierCLM_ofReal (memLp_symVFun e1)

/-- `besselMultiplier0` is self-adjoint on `L²(ℝ², ℂ)`. -/
theorem inner_besselMultiplier0_left (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    inner ℂ (besselMultiplier0 f) g = inner ℂ f (besselMultiplier0 g) :=
  selfAdjoint_fourierMultiplierCLM_ofReal memLp_sym0Fun f g

/-- `besselMultiplier1` is self-adjoint on `L²(ℝ², ℂ)`. -/
theorem inner_besselMultiplier1_left (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    inner ℂ (besselMultiplier1 f) g = inner ℂ f (besselMultiplier1 g) :=
  selfAdjoint_fourierMultiplierCLM_ofReal (memLp_symVFun e0) f g

/-- `besselMultiplier2` is self-adjoint on `L²(ℝ², ℂ)`. -/
theorem inner_besselMultiplier2_left (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    inner ℂ (besselMultiplier2 f) g = inner ℂ f (besselMultiplier2 g) :=
  selfAdjoint_fourierMultiplierCLM_ofReal (memLp_symVFun e1) f g

/-- `besselMultiplier1` and `besselMultiplier2` commute on `L²(ℝ², ℂ)`. -/
theorem besselMultiplier1_besselMultiplier2_comm
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    besselMultiplier1 (besselMultiplier2 f) = besselMultiplier2 (besselMultiplier1 f) := by
  rw [besselMultiplier1, besselMultiplier2, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  set m1 := (memLp_symVFun e0).toLp (symVFun e0)
  set m2 := (memLp_symVFun e1).toLp (symVFun e1)
  have hsym : (m1 • m2 : Lp ℂ ∞ (volume : Measure E2)) = m2 • m1 := Lp.ext <| by
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) m1 m2, Lp.coeFn_lpSMul (r := ∞) m2 m1] with ξ h1 h2
    simp [h1, h2, mul_comm]
  rw [hsym]

/-- The Bessel-potential Fourier multipliers satisfy `T₀² + T₁² + T₂² = I` on `L²(ℝ², ℂ)`. -/
theorem besselMultiplier0_sq_add_besselMultiplier1_sq_add_besselMultiplier2_sq
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    besselMultiplier0 (besselMultiplier0 f) + besselMultiplier1 (besselMultiplier1 f) +
      besselMultiplier2 (besselMultiplier2 f) = f := by
  set m0 := memLp_sym0Fun.toLp sym0Fun
  set m1 := (memLp_symVFun e0).toLp (symVFun e0)
  set m2 := (memLp_symVFun e1).toLp (symVFun e1)
  have hsum : besselMultiplier0 (besselMultiplier0 f) + besselMultiplier1 (besselMultiplier1 f) +
      besselMultiplier2 (besselMultiplier2 f) =
      Lp.fourierMultiplierCLM ℂ
        ((m0 • m0 : Lp ℂ ∞ (volume : Measure E2)) + m1 • m1 + m2 • m2) f := by
    simp [besselMultiplier0, besselMultiplier1, besselMultiplier2, m0, m1, m2,
      Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, Lp.fourierMultiplierCLM_add]
  have hone : ((m0 • m0 : Lp ℂ ∞ (volume : Measure E2)) + m1 • m1 + m2 • m2) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_add (m0 • m0 + m1 • m1) (m2 • m2),
      Lp.coeFn_add (m0 • m0) (m1 • m1), Lp.coeFn_lpSMul (r := ∞) m0 m0,
      Lp.coeFn_lpSMul (r := ∞) m1 m1, Lp.coeFn_lpSMul (r := ∞) m2 m2,
      memLp_sym0Fun.coeFn_toLp, (memLp_symVFun e0).coeFn_toLp, (memLp_symVFun e1).coeFn_toLp]
      with ξ ha1 ha2 hs0 hs1 hs2 h0 h1 h2
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hrpow : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) = (1 + ‖ξ‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_add hpos, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    have hreal :
        (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) +
          inner ℝ ξ e0 * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) *
            (inner ℝ ξ e0 * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) +
          inner ℝ ξ e1 * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) *
            (inner ℝ ξ e1 * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) = 1 := by
      calc _ = (1 + (inner ℝ ξ e0) ^ 2 + (inner ℝ ξ e1) ^ 2) *
              ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
        _ = (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2)⁻¹ := by rw [hrpow, norm_sq_eq_e0_e1 ξ]; ring
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    have hval : ((m0 • m0 + m1 • m1 + m2 • m2 : Lp ℂ ∞ (volume : Measure E2)) : E2 → ℂ) ξ =
        sym0Fun ξ * sym0Fun ξ + symVFun e0 ξ * symVFun e0 ξ + symVFun e1 ξ * symVFun e1 ξ := by
      simp only [ha1, ha2, Pi.add_apply, hs0, hs1, hs2, Pi.smul_apply', smul_eq_mul, m0, m1, m2,
        h0, h1, h2]
    rw [hval]; simpa [sym0Fun, symVFun] using congrArg Complex.ofReal hreal
  rw [hsum, Lp.fourierMultiplierCLM_of_ae_eq_const hone]; simp

/-- `besselMultiplier0` acts on tempered distributions as the Bessel potential $J^{-1}$. -/
theorem toTemperedDistribution_besselMultiplier0
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ((besselMultiplier0 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
        𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) =
      besselPotential (EuclideanSpace ℝ (Fin 2)) ℂ (-1)
        (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) := by
  have htg : sym0Fun.HasTemperateGrowth := by
    change (fun ξ : E2 ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth; fun_prop
  rw [besselMultiplier0, ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq (f := f) htg
    memLp_sym0Fun, besselPotential]
  rfl

private lemma toTemperedDistribution_TV (v : E2) (f : Lp ℂ 2 (volume : Measure E2)) :
    (2 * π * Complex.I) •
        ((Lp.fourierMultiplierCLM ℂ ((memLp_symVFun v).toLp (symVFun v)) f :
          Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) =
      besselPotential E2 ℂ (-1) (∂_{v} (f : 𝓢'(E2, ℂ))) := by
  have htg : (symVFun v).HasTemperateGrowth := by
    change (fun ξ : E2 ↦ ((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth
    fun_prop
  rw [← Lp.fourierMultiplierCLM_toTemperedDistribution_eq (f := f) htg (memLp_symVFun v),
    besselPotential_neg_one_lineDerivOp_eq]
  rfl

/-- `2πi • besselMultiplier1` acts on tempered distributions as $J^{-1} \partial_0$. -/
theorem toTemperedDistribution_besselMultiplier1
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (2 * π * Complex.I) •
        ((besselMultiplier1 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
          𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) =
      besselPotential (EuclideanSpace ℝ (Fin 2)) ℂ (-1)
        (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
          (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))) :=
  toTemperedDistribution_TV e0 f

/-- `2πi • besselMultiplier2` acts on tempered distributions as $J^{-1} \partial_1$. -/
theorem toTemperedDistribution_besselMultiplier2
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (2 * π * Complex.I) •
        ((besselMultiplier2 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
          𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) =
      besselPotential (EuclideanSpace ℝ (Fin 2)) ℂ (-1)
        (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
          (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))) :=
  toTemperedDistribution_TV e1 f

/-- The Bessel potential $J^{-1}$ commutes with directional distributional differentiation. -/
theorem besselPotential_neg_one_comm_lineDerivOp (v : EuclideanSpace ℝ (Fin 2))
    (T : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) :
    besselPotential (EuclideanSpace ℝ (Fin 2)) ℂ (-1) (∂_{v} T) =
      ∂_{v} (besselPotential (EuclideanSpace ℝ (Fin 2)) ℂ (-1) T) := by
  rw [besselPotential_neg_one_lineDerivOp_eq, lineDeriv_eq_fourierMultiplierCLM, besselPotential,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  refine congrArg (fun m ↦ (2 * π * Complex.I) • fourierMultiplierCLM ℂ m T) (funext fun ξ ↦ ?_)
  simp [Complex.ofReal_mul, mul_comm]

/-- Rellich compactness for `besselMultiplier0`: a uniformly `L²`-bounded sequence supported in a
common compact set `K ⊆ ℝ²` converging weakly in `L²(ℝ², ℂ)` has `besselMultiplier0 (f r)`
converging strongly in `L²(ℝ², ℂ)`. -/
theorem tendsto_besselMultiplier0_strong_of_compact_support {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) {C : ℝ} {f : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    {f₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    (hf_bdd : ∀ r, ‖f r‖ ≤ C)
    (hf_supp : ∀ r, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ K → f r x = 0)
    (hf_weak : ∀ z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun r ↦ inner ℂ z (f r)) atTop (𝓝 (inner ℂ z f₀))) :
    Tendsto (fun r ↦ besselMultiplier0 (f r)) atTop (𝓝 (besselMultiplier0 f₀)) := by
  obtain ⟨χfun, -, hχ_smooth, -, hχ_one, hχ_cs, -, -, -, -⟩ :=
    hK.exists_contDiff_cutoff_with_bounds isOpen_univ (subset_univ K)
  set χS : 𝓢(E2, ℂ) := (hχ_cs.toSchwartzMap hχ_smooth).postcompCLM Complex.ofRealCLM
  let u : ℕ → H^{0}(E2, ℂ) := fun r ↦ BesselPotentialSpace.ofLp 0 (f r)
  have hu_bdd : Bornology.IsBounded (range u) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨max C 0, by
      rintro _ ⟨r, rfl⟩
      rw [mem_closedBall_zero_iff, ← BesselPotentialSpace.norm_toLp_eq,
        BesselPotentialSpace.toLp_ofLp]
      exact (hf_bdd r).trans (le_max_left _ _)⟩
  have hu_smul : ∀ v ∈ range u, BesselPotentialSpace.smulLeftCLM 0 χS v = v := by
    rintro _ ⟨r, rfl⟩
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, BesselPotentialSpace.toDistr_ofLp,
      neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply]
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ((hf_supp r).mono fun x hsupp ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply χS.hasTemperateGrowth]
    by_cases hx : x ∈ K
    · have h1 : χfun x = 1 := interior_subset (hχ_one hx)
      simp [χS, hχ_cs.toSchwartzMap_toFun, h1]
    · simp [hsupp hx]
  have hcomp : IsCompact (closure (BesselPotentialSpace.inclusion (E := E2) (G := ℂ)
      (by norm_num : (-1 : ℝ) ≤ 0) '' range u)) :=
    BesselPotentialSpace.isCompact_closure_image_inclusion_of_smulLeftCLM_eq
      (by norm_num : (-1 : ℝ) < 0) hu_bdd hu_smul
  have hinj := LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure E2)) (p := 2))
  have htoLp : ∀ r, (BesselPotentialSpace.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (u r)).toLp =
      besselMultiplier0 (f r) := fun r ↦ hinj <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      toTemperedDistribution_besselMultiplier0]
    have h1 : besselPotential E2 ℂ (-(-1 : ℝ))
        (((BesselPotentialSpace.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (u r)).toLp :
          Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) = (f r : 𝓢'(E2, ℂ)) := by
      rw [BesselPotentialSpace.besselPotential_neg_toLp_eq, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_ofLp, neg_zero, besselPotential_zero,
        ContinuousLinearMap.id_apply]
    have h2 := congrArg (besselPotential E2 ℂ (-1)) h1
    simpa only [besselPotential_besselPotential_apply, neg_neg, add_neg_cancel,
      besselPotential_zero, ContinuousLinearMap.id_apply] using h2
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨v, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq fun k ↦
    subset_closure (mem_image_of_mem _ (mem_range_self (ns k)))
  have hstrong : Tendsto (fun k ↦ besselMultiplier0 (f (ns (φ k)))) atTop (𝓝 v.toLp) := by
    simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply, htoLp] using
      ((BesselPotentialSpace.toLpₗᵢ E2 ℂ (-1) 2).continuous.tendsto v).comp hφ_lim
  have hv_eq : v.toLp = besselMultiplier0 f₀ := by
    have hinner : ∀ z : Lp ℂ 2 (volume : Measure E2),
        inner ℂ z v.toLp = inner ℂ z (besselMultiplier0 f₀) := fun z ↦ by
      have h1 : Tendsto (fun k ↦ inner ℂ z (besselMultiplier0 (f (ns (φ k))))) atTop
          (𝓝 (inner ℂ z v.toLp)) :=
        ((continuous_const.inner continuous_id).tendsto v.toLp).comp hstrong
      have h2 : Tendsto (fun k ↦ inner ℂ z (besselMultiplier0 (f (ns (φ k))))) atTop
          (𝓝 (inner ℂ z (besselMultiplier0 f₀))) := by
        simpa only [Function.comp_def, ← inner_besselMultiplier0_left] using
          (hf_weak (besselMultiplier0 z)).comp (hns.comp hφ_mono.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    have h0 : inner ℂ (v.toLp - besselMultiplier0 f₀) (v.toLp - besselMultiplier0 f₀) = 0 := by
      rw [inner_sub_right, hinner, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  exact ⟨φ, hv_eq ▸ hstrong⟩

end ConservationLaw
