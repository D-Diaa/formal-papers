/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Restriction
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Divergence-Form Energy Bilinear Forms with Drift and Power Caccioppoli Inequalities

This module develops the weak-form energy bilinear form for second-order divergence-form uniformly
elliptic operators with both non-divergence drift `b` and divergence-form drift `d`,
`a_drift(u, v) = ∫_Ω (⟨a ∇u, ∇v⟩ + ⟪b, ∇u⟫ v + u ⟪d, ∇v⟫) dμ` (formally
`L u = -div(a ∇u + u d) + ⟪b, ∇u⟫`), and proves scale-invariant Caccioppoli inequalities for weak
supersolutions (`p < 1`, logarithmic/BMO `p = 0`) and nonnegative weak subsolutions (`γ ≥ 0` via
globally `C¹` truncated powers `truncPowerG`, `truncPowerW`).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace EllipticPDE

/-! ### Divergence-form energy form with both drift terms -/

section DriftEnergyForm

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega U : Opens (EuclideanSpace ℝ ι)}

/-- The divergence-form energy bilinear form on `H¹(Ω) = W^{1,2}(Ω)` with non-divergence drift `b`
and divergence-form drift `d`:
`a_drift(u, v) = ∫_Ω (⟨a ∇u, ∇v⟩ + ⟪b, ∇u⟫ v + u ⟪d, ∇v⟫) dμ`. -/
def driftEnergyForm (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u v : W1p mu Omega 2) : ℝ :=
  ∫ x in Omega,
    (TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x)
      + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x
      + W1p.value u x * ⟪d x, W1p.gradient v x⟫_ℝ) ∂mu

/-- Unfolding formula for `driftEnergyForm`. -/
theorem driftEnergyForm_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u v : W1p mu Omega 2) :
    driftEnergyForm a b d u v =
      ∫ x in Omega,
        (TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x)
          + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x
          + W1p.value u x * ⟪d x, W1p.gradient v x⟫_ℝ) ∂mu := by
  unfold driftEnergyForm; rfl

/-- When `d = 0`, `driftEnergyForm` coincides with `TauCeti.PDE.energyFormH1 a b 0`. -/
@[simp]
theorem driftEnergyForm_zero_divDrift (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u v : W1p mu Omega 2) :
    driftEnergyForm a b 0 u v = TauCeti.PDE.energyFormH1 a b 0 u v := by
  rw [driftEnergyForm_def, TauCeti.PDE.energyFormH1_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.driftForm_apply,
    TauCeti.PDE.massForm_apply, TauCeti.PDE.jetField_apply, mul_comm]

private theorem value_zero_ae : W1p.value (0 : W1p mu Omega 2) =ᵐ[mu.restrict Omega] 0 := by
  rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 (mu.restrict Omega)

private theorem gradient_zero_ae : W1p.gradient (0 : W1p mu Omega 2) =ᵐ[mu.restrict Omega] 0 := by
  rw [← W1p.gradientL_apply, map_zero]
  exact Lp.coeFn_zero (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)

private theorem gradient_smul_ae (r : ℝ) (u : W1p mu Omega 2) :
    W1p.gradient (r • u) =ᵐ[mu.restrict Omega] fun x ↦ r • W1p.gradient u x := by
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]; exact Lp.coeFn_smul r (W1p.gradient u)

private theorem gradient_add_ae (u w : W1p mu Omega 2) :
    W1p.gradient (u + w) =ᵐ[mu.restrict Omega] fun x ↦ W1p.gradient u x + W1p.gradient w x := by
  rw [W1p.gradient_add]; exact Lp.coeFn_add (W1p.gradient u) (W1p.gradient w)

/-- `driftEnergyForm` vanishes when its left argument is zero. -/
@[simp] theorem driftEnergyForm_zero_left (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (v : W1p mu Omega 2) :
    driftEnergyForm a b d 0 v = 0 := by
  rw [driftEnergyForm_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [value_zero_ae (mu := mu) (Omega := Omega),
    gradient_zero_ae (mu := mu) (Omega := Omega)] with x hv hg; rw [hv, hg]; simp

/-- `driftEnergyForm` vanishes when its right argument is zero. -/
@[simp] theorem driftEnergyForm_zero_right (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : W1p mu Omega 2) :
    driftEnergyForm a b d u 0 = 0 := by
  rw [driftEnergyForm_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [value_zero_ae (mu := mu) (Omega := Omega),
    gradient_zero_ae (mu := mu) (Omega := Omega)] with x hv hg; rw [hv, hg]; simp

/-- Homogeneity of `driftEnergyForm` in its left argument. -/
@[simp] theorem driftEnergyForm_smul_left (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (r : ℝ) (u v : W1p mu Omega 2) :
    driftEnergyForm a b d (r • u) v = r * driftEnergyForm a b d u v := by
  rw [driftEnergyForm_def, driftEnergyForm_def, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [W1p.value_smul_ae r u, gradient_smul_ae r u] with x hv hg
  rw [hv, hg, Pi.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, real_inner_smul_right]; ring

/-- Homogeneity of `driftEnergyForm` in its right argument. -/
@[simp] theorem driftEnergyForm_smul_right (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (r : ℝ) (u v : W1p mu Omega 2) :
    driftEnergyForm a b d u (r • v) = r * driftEnergyForm a b d u v := by
  rw [driftEnergyForm_def, driftEnergyForm_def, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [W1p.value_smul_ae r v, gradient_smul_ae r v] with x hv hg
  rw [hv, hg, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    real_inner_smul_right]; ring

/-- `driftEnergyForm` changes sign under negation of its left argument. -/
@[simp] theorem driftEnergyForm_neg_left (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u v : W1p mu Omega 2) :
    driftEnergyForm a b d (-u) v = -driftEnergyForm a b d u v := by
  rw [← neg_one_smul ℝ u, driftEnergyForm_smul_left, neg_one_mul]

/-- `driftEnergyForm` changes sign under negation of its right argument. -/
@[simp] theorem driftEnergyForm_neg_right (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u v : W1p mu Omega 2) :
    driftEnergyForm a b d u (-v) = -driftEnergyForm a b d u v := by
  rw [← neg_one_smul ℝ v, driftEnergyForm_smul_right, neg_one_mul]

/-- **Restriction identity for `driftEnergyForm`.** For `U ⊆ Ω`, pairing `u|_U` against `v ∈ H¹₀(U)`
on `U` equals pairing `u` against the zero extension of `v` on `Ω`. -/
theorem driftEnergyForm_restrictL (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hU : U ≤ Omega) (u : W1p mu Omega 2) (v : W1p0 mu U 2) :
    driftEnergyForm a b d (W1p.restrictL hU u) (v : W1p mu U 2) =
      driftEnergyForm a b d u (W1p0.extendByZeroL hU v : W1p mu Omega 2) := by
  have hUm := U.isOpen.measurableSet
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  rw [driftEnergyForm_def, driftEnergyForm_def]
  calc _ = ∫ x in U,
        (TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient (v : W1p mu U 2) x) (W1p.gradient u x)
          + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu U 2) x
          + W1p.value u x * ⟪d x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_restrictL_ae hU u, W1p.gradient_restrictL_ae hU u] with x hv hg
        rw [hv, hg]
    _ = ∫ x in Omega, (U : Set (EuclideanSpace ℝ ι)).indicator (fun x ↦
          TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient (v : W1p mu U 2) x) (W1p.gradient u x)
            + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu U 2) x
            + W1p.value u x * ⟪d x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ) x ∂mu := by
        rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_eq_left.2 hUO]
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hUm.nullMeasurableSet hUO
            (W1p.value (v : W1p mu U 2)),
          coeFn_extendByZeroLpₗᵢ ℝ hUm.nullMeasurableSet hUO
            (W1p.gradient (v : W1p mu U 2))] with x hx hy
        rw [W1p0.value_extendByZeroL, W1p0.gradient_extendByZeroL, hx, hy]
        by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι)) <;> simp [hxU]

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- Additivity of `driftEnergyForm` in its left argument when both summands are integrable. -/
theorem driftEnergyForm_add_left {u w v : W1p mu Omega 2}
    (hu : Integrable (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x)
        + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x
        + W1p.value u x * ⟪d x, W1p.gradient v x⟫_ℝ) (mu.restrict Omega))
    (hw : Integrable (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient w x)
        + ⟪b x, W1p.gradient w x⟫_ℝ * W1p.value v x
        + W1p.value w x * ⟪d x, W1p.gradient v x⟫_ℝ) (mu.restrict Omega)) :
    driftEnergyForm a b d (u + w) v = driftEnergyForm a b d u v + driftEnergyForm a b d w v := by
  rw [driftEnergyForm_def, driftEnergyForm_def, driftEnergyForm_def, ← integral_add hu hw]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_add_ae u w, gradient_add_ae u w] with x hv hg
  rw [hv, hg, Pi.add_apply, map_add, inner_add_right]; ring

/-- Additivity of `driftEnergyForm` in its right argument when both summands are integrable. -/
theorem driftEnergyForm_add_right {u v w : W1p mu Omega 2}
    (hv : Integrable (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x)
        + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x
        + W1p.value u x * ⟪d x, W1p.gradient v x⟫_ℝ) (mu.restrict Omega))
    (hw : Integrable (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x)
        + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value w x
        + W1p.value u x * ⟪d x, W1p.gradient w x⟫_ℝ) (mu.restrict Omega)) :
    driftEnergyForm a b d u (v + w) = driftEnergyForm a b d u v + driftEnergyForm a b d u w := by
  rw [driftEnergyForm_def, driftEnergyForm_def, driftEnergyForm_def, ← integral_add hv hw]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_add_ae v w, gradient_add_ae v w] with x hval hgrad
  rw [hval, hgrad, Pi.add_apply, map_add, add_apply, inner_add_right]; ring

/-- Weak supersolutions of `driftEnergyForm` restrict to smaller open sets. -/
theorem driftEnergyForm_restrictL_nonneg (hU : U ≤ Omega) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2))
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ driftEnergyForm a b d (W1p.restrictL hU u) (v : W1p mu U 2) := by
  have hUm := U.isOpen.measurableSet
  rw [driftEnergyForm_restrictL]; refine hu _ ?_; rw [W1p0.value_extendByZeroL]
  filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hUm.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU)
      (W1p.value (v : W1p mu U 2)),
    ae_restrict_of_ae ((ae_restrict_iff' hUm).1 hv)] with x hx hxv
  rw [hx]; by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
  · rw [indicator_of_mem hxU]; exact hxv hxU
  · rw [indicator_of_notMem hxU]

/-- Weak subsolutions of `driftEnergyForm` restrict to smaller open sets. -/
theorem driftEnergyForm_restrictL_nonpos (hU : U ≤ Omega) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        driftEnergyForm a b d u (v : W1p mu Omega 2) ≤ 0)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    driftEnergyForm a b d (W1p.restrictL hU u) (v : W1p mu U 2) ≤ 0 := by
  have hneg := driftEnergyForm_restrictL_nonneg hU (u := -u)
    (fun w hw ↦ by rw [driftEnergyForm_neg_left]; linarith [hu w hw]) v hv
  rw [map_neg, driftEnergyForm_neg_left] at hneg; linarith

/-- Weak solutions of `driftEnergyForm` restrict to smaller open sets. -/
theorem driftEnergyForm_restrictL_zero (hU : U ≤ Omega) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, driftEnergyForm a b d u (v : W1p mu Omega 2) = 0)
    (v : W1p0 mu U 2) :
    driftEnergyForm a b d (W1p.restrictL hU u) (v : W1p mu U 2) = 0 := by
  rw [driftEnergyForm_restrictL]; exact hu _

/-- Integrability of the `driftEnergyForm` integrand under uniform ellipticity of `a` and bounded
measurability of the drifts `b` and `d`. -/
theorem driftEnergyForm_integrable [DecidableEq ι] {lam Lam beta delta : ℝ}
    (h : TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : AEStronglyMeasurable d (mu.restrict Omega))
    (hb_bound : ∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) (hd_bound : ∀ x ∈ ↑Omega, ‖d x‖ ≤ delta)
    (u v : W1p mu Omega 2) :
    Integrable (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x)
        + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x
        + W1p.value u x * ⟪d x, W1p.gradient v x⟫_ℝ) (mu.restrict Omega) := by
  have h1 : Integrable (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x)
        + ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x) (mu.restrict Omega) := by
    refine (h.integrable_energyIntegrand_jetField (b := b) (c := 0) (beta := beta) (gamma := 0)
      ha hb aestronglyMeasurable_const hb_bound (fun _ _ ↦ by simp) u v).congr ?_
    filter_upwards with x
    simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.driftForm_apply,
      TauCeti.PDE.massForm_apply, TauCeti.PDE.jetField_apply]
  have h2 : Integrable (fun x ↦ W1p.value u x * ⟪d x, W1p.gradient v x⟫_ℝ) (mu.restrict Omega) := by
    refine (((Lp.memLp (W1p.value u)).norm.integrable_mul
      (Lp.memLp (W1p.gradient v)).norm).const_mul (max delta 0)).mono'
      ((Lp.aestronglyMeasurable (W1p.value u)).mul
        (hd.inner (Lp.aestronglyMeasurable (W1p.gradient v)))) ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (W1p.value u x)]
    calc ‖W1p.value u x‖ * |⟪d x, W1p.gradient v x⟫_ℝ|
        ≤ ‖W1p.value u x‖ * (‖d x‖ * ‖W1p.gradient v x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ ‖W1p.value u x‖ * (max delta 0 * ‖W1p.gradient v x‖) := by
          gcongr; exact (hd_bound x hx).trans (le_max_left _ _)
      _ = max delta 0 * (‖W1p.value u x‖ * ‖W1p.gradient v x‖) := by ring
  exact h1.add h2

end DriftEnergyForm

/-! ### Unified pointwise absorption and integration helpers -/

section Helpers

private theorem neg_young_of_abs_le {x a b ε : ℝ} (hε : 0 < ε) (h : |x| ≤ 2 * a * b) :
    -x ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 :=
  (neg_le_abs x).trans (h.trans (two_mul_le_add_mul_sq hε))

/-- Unified pointwise absorption covering both supersolutions (`σ = -(1 - p)⁻¹`, `c₁ = (1 - p)⁻¹`,
`c₂ = 1`) and nonnegative subsolutions (`σ = 1`, `c₁ = 1`, `c₂ = κ ≥ 1`). -/
private theorem pointwise_caccioppoli_drift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {B D G q : EuclideanSpace ℝ ι}
    {lam Lam beta delta σ U g dg w dw c₁ c₂ z : ℝ} (hlam : 0 < lam)
    (hlower : lam * ‖G‖ ^ 2 ≤ A.toQuadraticForm' G)
    (hupper : |q ⬝ᵥ (A *ᵥ G)| ≤ Lam * ‖q‖ * ‖G‖) (hB : ‖B‖ ≤ beta) (hD : ‖D‖ ≤ delta)
    (hU : 0 ≤ U) (hw : 0 ≤ w) (hdw : 0 ≤ dw) (hc₁ : 0 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hdg : dw ^ 2 = σ * dg) (hg_le : |σ * g| ≤ c₁ * (dw * w)) (hUdw : U * dw ≤ c₂ * w) :
    let vVal := z ^ 2 * g
    let vGrad := (z ^ 2 * dg) • G + (2 * z * g) • q
    let E := TauCeti.PDE.matrixBilinearForm A vGrad G + ⟪B, G⟫_ℝ * vVal + U * ⟪D, vGrad⟫_ℝ
    lam * (z ^ 2 * (dw ^ 2 * ‖G‖ ^ 2)) ≤
      σ * E + lam / 2 * (z ^ 2 * (dw ^ 2 * ‖G‖ ^ 2))
        + (4 * c₁ ^ 2 * Lam ^ 2 / lam + lam / 2) * (‖q‖ ^ 2 * w ^ 2)
        + (2 * c₁ ^ 2 + 2) * c₂ ^ 2 * ((beta ^ 2 + delta ^ 2) / lam) * (z ^ 2 * w ^ 2) := by
  intro vVal vGrad E
  have hbeta0 : 0 ≤ beta := (norm_nonneg B).trans hB
  have hdelta0 : 0 ≤ delta := (norm_nonneg D).trans hD
  have hsdg0 : 0 ≤ σ * dg := by rw [← hdg]; positivity
  have hL : 0 ≤ Lam * ‖q‖ * ‖G‖ := (abs_nonneg _).trans hupper
  have hE : σ * E = z ^ 2 * (σ * dg) * A.toQuadraticForm' G + 2 * z * (σ * g) * (q ⬝ᵥ (A *ᵥ G))
      + z ^ 2 * (σ * g) * ⟪B, G⟫_ℝ + z ^ 2 * U * (σ * dg) * ⟪D, G⟫_ℝ
      + 2 * z * U * (σ * g) * ⟪D, q⟫_ℝ := by
    simp only [E, vVal, vGrad, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      TauCeti.PDE.matrixBilinearForm_self, TauCeti.PDE.matrixBilinearForm_apply,
      inner_add_right, real_inner_smul_right]; ring
  set aX := |z| * dw * ‖G‖; set aY := ‖q‖ * w; set aZ := |z| * w
  have haX2 : aX ^ 2 = z ^ 2 * (dw ^ 2 * ‖G‖ ^ 2) := by simp only [aX, mul_pow, sq_abs]; ring
  have haY2 : aY ^ 2 = ‖q‖ ^ 2 * w ^ 2 := by simp only [aY, mul_pow]
  have haZ2 : aZ ^ 2 = z ^ 2 * w ^ 2 := by simp only [aZ, mul_pow, sq_abs]
  have hquad : lam * aX ^ 2 ≤ z ^ 2 * (σ * dg) * A.toQuadraticForm' G := by
    rw [haX2, hdg]
    calc lam * (z ^ 2 * (σ * dg * ‖G‖ ^ 2)) = (z ^ 2 * (σ * dg)) * (lam * ‖G‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)
  have hT1 : -(2 * z * (σ * g) * (q ⬝ᵥ (A *ᵥ G))) ≤
      lam / 4 * aX ^ 2 + 4 * c₁ ^ 2 * Lam ^ 2 / lam * aY ^ 2 :=
    (neg_young_of_abs_le (a := aX) (b := c₁ * Lam * aY) (ε := lam / 4) (by linarith) <| by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      calc 2 * |z| * |σ * g| * |q ⬝ᵥ (A *ᵥ G)| ≤ 2 * |z| * (c₁ * (dw * w)) * (Lam * ‖q‖ * ‖G‖) := by
            gcongr
        _ = 2 * aX * (c₁ * Lam * aY) := by simp only [aX, aY]; ring).trans_eq (by field_simp)
  have hT2 : -(z ^ 2 * (σ * g) * ⟪B, G⟫_ℝ) ≤
      lam / 8 * aX ^ 2 + 2 * c₁ ^ 2 * beta ^ 2 / lam * aZ ^ 2 :=
    (neg_young_of_abs_le (a := aX) (b := c₁ * beta / 2 * aZ) (ε := lam / 8) (by linarith) <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z)]
      calc z ^ 2 * |σ * g| * |⟪B, G⟫_ℝ| ≤ z ^ 2 * (c₁ * (dw * w)) * (beta * ‖G‖) := by
            gcongr; exact (abs_real_inner_le_norm B G).trans (by gcongr)
        _ = 2 * aX * (c₁ * beta / 2 * aZ) := by simp only [aX, aZ, ← sq_abs z]; ring).trans_eq
      (by field_simp; ring)
  have hT3 : -(z ^ 2 * U * (σ * dg) * ⟪D, G⟫_ℝ) ≤
      lam / 8 * aX ^ 2 + 2 * c₂ ^ 2 * delta ^ 2 / lam * aZ ^ 2 :=
    (neg_young_of_abs_le (a := aX) (b := c₂ * delta / 2 * aZ) (ε := lam / 8) (by linarith) <| by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_nonneg hU,
        abs_of_nonneg hsdg0, ← hdg]
      calc z ^ 2 * U * dw ^ 2 * |⟪D, G⟫_ℝ| = z ^ 2 * (U * dw) * dw * |⟪D, G⟫_ℝ| := by ring
        _ ≤ z ^ 2 * (c₂ * w) * dw * (delta * ‖G‖) := by
            gcongr; exact (abs_real_inner_le_norm D G).trans (by gcongr)
        _ = 2 * aX * (c₂ * delta / 2 * aZ) := by simp only [aX, aZ, ← sq_abs z]; ring).trans_eq
      (by field_simp; ring)
  have hT4 : -(2 * z * U * (σ * g) * ⟪D, q⟫_ℝ) ≤
      lam / 2 * aY ^ 2 + 2 * c₁ ^ 2 * c₂ ^ 2 * delta ^ 2 / lam * aZ ^ 2 :=
    (neg_young_of_abs_le (a := aY) (b := c₁ * c₂ * delta * aZ) (ε := lam / 2) (by linarith) <| by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hU]
      have hUg : U * |σ * g| ≤ c₁ * c₂ * w ^ 2 := by
        calc U * |σ * g| ≤ U * (c₁ * (dw * w)) := mul_le_mul_of_nonneg_left hg_le hU
          _ = c₁ * (U * dw) * w := by ring
          _ ≤ c₁ * (c₂ * w) * w := by gcongr
          _ = c₁ * c₂ * w ^ 2 := by ring
      calc 2 * |z| * U * |σ * g| * |⟪D, q⟫_ℝ| = 2 * |z| * (U * |σ * g|) * |⟪D, q⟫_ℝ| := by ring
        _ ≤ 2 * |z| * (c₁ * c₂ * w ^ 2) * (delta * ‖q‖) := by
            gcongr; exact (abs_real_inner_le_norm D q).trans (by gcongr)
        _ = 2 * aY * (c₁ * c₂ * delta * aZ) := by simp only [aY, aZ]; ring).trans_eq (by field_simp)
  have hZdiff : 0 ≤ (2 * c₁ ^ 2 * (c₂ ^ 2 - 1) + 2 * c₂ ^ 2) * (beta ^ 2 / lam) * aZ ^ 2 := by
    have : 0 ≤ c₂ ^ 2 - 1 := by nlinarith
    positivity
  have hZeq : (2 * c₁ ^ 2 + 2) * c₂ ^ 2 * ((beta ^ 2 + delta ^ 2) / lam) * aZ ^ 2 =
      2 * c₁ ^ 2 * beta ^ 2 / lam * aZ ^ 2 + 2 * c₂ ^ 2 * delta ^ 2 / lam * aZ ^ 2
      + 2 * c₁ ^ 2 * c₂ ^ 2 * delta ^ 2 / lam * aZ ^ 2
      + (2 * c₁ ^ 2 * (c₂ ^ 2 - 1) + 2 * c₂ ^ 2) * (beta ^ 2 / lam) * aZ ^ 2 := by
    field_simp; ring
  rw [← haX2, ← haY2, ← haZ2, hZeq]; linarith

private theorem integrate_caccioppoli_drift {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {lam A B : ℝ} {e fX fY fZ : α → ℝ} (hlam : 0 < lam)
    (he : Integrable e ν) (hX : Integrable fX ν) (hY : Integrable fY ν) (hZ : Integrable fZ ν)
    (he0 : ∫ x, e x ∂ν ≤ 0)
    (hpt : ∀ᵐ x ∂ν, lam * fX x ≤ e x + lam / 2 * fX x + A * fY x + B * fZ x) :
    ∫ x, fX x ∂ν ≤ (2 / lam * A) * ∫ x, fY x ∂ν + (2 / lam * B) * ∫ x, fZ x ∂ν := by
  have h1 : Integrable (fun x ↦ e x + lam / 2 * fX x) ν := he.add (hX.const_mul (lam / 2))
  have h2 : Integrable (fun x ↦ e x + lam / 2 * fX x + A * fY x) ν := h1.add (hY.const_mul A)
  have hI : ∫ x, lam * fX x ∂ν ≤ ∫ x, (e x + lam / 2 * fX x + A * fY x + B * fZ x) ∂ν :=
    integral_mono_ae (hX.const_mul lam) (h2.add (hZ.const_mul B)) hpt
  rw [integral_const_mul, integral_add h2 (hZ.const_mul B), integral_add h1 (hY.const_mul A),
    integral_add he (hX.const_mul (lam / 2)), integral_const_mul, integral_const_mul,
    integral_const_mul] at hI
  have hhalf : lam / 2 * ∫ x, fX x ∂ν ≤ A * ∫ x, fY x ∂ν + B * ∫ x, fZ x ∂ν := by linarith
  calc ∫ x, fX x ∂ν = 2 / lam * (lam / 2 * ∫ x, fX x ∂ν) := by field_simp
    _ ≤ 2 / lam * (A * ∫ x, fY x ∂ν + B * ∫ x, fZ x ∂ν) := by gcongr
    _ = (2 / lam * A) * ∫ x, fY x ∂ν + (2 / lam * B) * ∫ x, fZ x ∂ν := by ring

private theorem integrable_cutoff_mul_sq {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {ν : Measure α} {f g : α → ℝ} (hf : Continuous f) {K : ℝ}
    (hfK : ∀ x, |f x| ≤ K) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x ^ 2 * g x) ν :=
  hg.bdd_mul ((continuous_pow 2).comp hf).aestronglyMeasurable (c := K ^ 2)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfK x) 2)

private theorem exists_w1p0_sq_mul {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} (f : W1p mu Omega 2)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ↑Omega) :
    ∃ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (v : W1p mu Omega 2) x = ψ x ^ 2 * W1p.value f x) ∧
      ∀ᵐ x ∂mu.restrict Omega, W1p.gradient (v : W1p mu Omega 2) x =
        ψ x ^ 2 • W1p.gradient f x + (2 * ψ x * W1p.value f x) • ∇ ψ x := by
  obtain ⟨K, hK, hψK, hgradK⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hψK' : ∀ x ∈ Omega, |ψ x| ≤ K := fun x _ ↦ hψK x
  have hgradK' : ∀ x ∈ Omega, ‖∇ ψ x‖ ≤ K := fun x _ ↦ hgradK x
  set z := W1p.contDiffSMul ψ hψ hK hψK' hgradK' f
  set v := W1p.contDiffSMul ψ hψ hK hψK' hgradK' z
  refine ⟨⟨v, W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hψ hK hψK'
    hgradK' hcpt hts z⟩, ?_, ?_⟩
  · filter_upwards [W1p.value_contDiffSMul_ae hψ hK hψK' hgradK' z,
      W1p.value_contDiffSMul_ae hψ hK hψK' hgradK' f] with x h1 h2
    rw [h1, h2, smul_eq_mul, smul_eq_mul]; ring
  · filter_upwards [W1p.gradient_contDiffSMul_ae hψ hK hψK' hgradK' z,
      W1p.gradient_contDiffSMul_ae hψ hK hψK' hgradK' f,
      W1p.value_contDiffSMul_ae hψ hK hψK' hgradK' f] with x hg1 hg2 hv2
    rw [hg1, hg2, hv2]; simp only [smul_eq_mul]; module

end Helpers

/-! ### Power Caccioppoli inequality for shifted nonnegative weak supersolutions -/

section PowerCaccioppoli

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

private theorem integrable_sq_mul_rpow_mul_norm_gradient_sq {w : W1p mu Omega 2} {ε : ℝ}
    (hε : 0 < ε) (hεw : ∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x) {p : ℝ} (hp : p < 1)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : Continuous ψ) {M : ℝ} (hψM : ∀ x, |ψ x| ≤ M) :
    Integrable (fun x ↦ ψ x ^ 2 * (W1p.value w x ^ (p - 2) * ‖W1p.gradient w x‖ ^ 2))
      (mu.restrict Omega) := by
  have hgw_sq := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp (W1p.gradient w)).aestronglyMeasurable).1 (Lp.memLp (W1p.gradient w))
  refine (hgw_sq.const_mul (M ^ 2 * ε ^ (p - 2))).mono'
    (((continuous_pow 2).comp hψ).aestronglyMeasurable.mul
      (((Lp.aestronglyMeasurable (W1p.value w)).aemeasurable.pow_const _).mul
        ((Lp.aestronglyMeasurable (W1p.gradient w)).aemeasurable.norm.pow_const 2)
        ).aestronglyMeasurable) ?_
  filter_upwards [hεw] with x hx
  have hW : 0 < W1p.value w x := hε.trans_le hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (sq_le_sq' (abs_le.1 (hψM x)).1 (abs_le.1 (hψM x)).2)
    (Real.rpow_le_rpow_of_nonpos hε hx (by linarith)) (by positivity) (by positivity))
    (by positivity)

private theorem integrable_sq_mul_rpow {w : W1p mu Omega 2} {ε : ℝ}
    (hε : 0 < ε) (hεw : ∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x) {p : ℝ} (hp : p < 1)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) {M : ℝ} (hfM : ∀ x, |f x| ≤ M) :
    Integrable (fun x ↦ f x ^ 2 * W1p.value w x ^ p) (mu.restrict Omega) := by
  obtain ⟨r, hrv, -⟩ := W1p.exists_value_gradient_ae_eq_rpow (by simp) hε
    (by linarith : p / 2 ≤ 1) hεw
  refine (integrable_cutoff_mul_sq hf hfM (Lp.memLp (W1p.value r)).integrable_sq).congr ?_
  filter_upwards [hrv, hεw] with x hx hwx
  rw [hx, ← Real.rpow_mul_natCast (hε.le.trans hwx)]; norm_num

variable [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam beta delta : ℝ}

/-- **Power Caccioppoli inequality for shifted nonnegative weak supersolutions with drift.**
For uniformly elliptic `a` (`0 < λ ≤ Λ`), bounded drifts `‖b‖ ≤ β`, `‖d‖ ≤ δ`, a nonnegative weak
supersolution `u ≥ 0` of `driftEnergyForm a b d`, and `w ∈ H¹(Ω)` with `0 < ε ≤ w`, `u ≤ w`, and
`∇w = ∇u` a.e., every `p < 1` and compactly supported smooth `ψ` in `Ω` satisfy
`∫_Ω ψ² w^{p-2} ‖∇w‖² ≤ (8(Λ/λ)²/(1-p)² + 1) ∫_Ω ‖∇ψ‖² w^p`
`+ (4/(1-p)² + 4)((β/λ)² + (δ/λ)²) ∫_Ω ψ² w^p`. -/
theorem setIntegral_sq_mul_rpow_mul_norm_gradient_sq_le_drift
    (h : TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : AEStronglyMeasurable d (mu.restrict Omega))
    (hb_bound : ∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) (hd_bound : ∀ x ∈ ↑Omega, ‖d x‖ ≤ delta)
    {u w : W1p mu Omega 2} (hu_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x)
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2))
    {ε : ℝ} (hε : 0 < ε) (hεw : ∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x)
    (huw : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ W1p.value w x)
    (hgw : W1p.gradient w =ᵐ[mu.restrict Omega] W1p.gradient u) {p : ℝ} (hp : p < 1)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ↑Omega) :
    ∫ x in Omega, ψ x ^ 2 * (W1p.value w x ^ (p - 2) * ‖W1p.gradient w x‖ ^ 2) ∂mu ≤
      (8 * (Lam / lam) ^ 2 / (1 - p) ^ 2 + 1) *
        ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ p ∂mu
      + (4 / (1 - p) ^ 2 + 4) * ((beta / lam) ^ 2 + (delta / lam) ^ 2) *
        ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ p ∂mu := by
  have hlam := h.pos; have h1p : 0 < 1 - p := by linarith
  obtain ⟨r, hrv, hrg⟩ := W1p.exists_value_gradient_ae_eq_rpow (by simp) hε
    (by linarith : p - 1 ≤ 1) hεw
  obtain ⟨v, hvv0, hvg0⟩ := exists_w1p0_sq_mul r hψ hcpt hts
  have hvv : ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (v : W1p mu Omega 2) x = ψ x ^ 2 * W1p.value w x ^ (p - 1) := by
    filter_upwards [hvv0, hrv] with x h1 h2; rw [h1, h2]
  have hvg : ∀ᵐ x ∂mu.restrict Omega, W1p.gradient (v : W1p mu Omega 2) x =
      (ψ x ^ 2 * ((p - 1) * W1p.value w x ^ (p - 2))) • W1p.gradient w x +
        (2 * ψ x * W1p.value w x ^ (p - 1)) • ∇ ψ x := by
    filter_upwards [hvg0, hrv, hrg] with x h1 h2 h3
    rw [h1, h2, h3, smul_smul, show p - 1 - 1 = p - 2 by ring]
  have hpos : 0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2) := hu v (by
    filter_upwards [hvv, hεw] with x h1 h2
    rw [h1]; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hε.le.trans h2) _))
  rw [driftEnergyForm_def] at hpos
  obtain ⟨M, -, hψM, hgradM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hres := integrate_caccioppoli_drift hlam
    ((driftEnergyForm_integrable h ha hb hd hb_bound hd_bound u (v : W1p mu Omega 2)).const_mul
      (-(1 - p)⁻¹))
    (integrable_sq_mul_rpow_mul_norm_gradient_sq hε hεw hp hψ.continuous hψM)
    (integrable_sq_mul_rpow (f := fun x ↦ ‖∇ ψ x‖) hε hεw hp
      (ContDiff.continuous_gradient hψ (by simp)).norm (fun x ↦ by rw [abs_norm]; exact hgradM x))
    (integrable_sq_mul_rpow hε hεw hp hψ.continuous hψM)
    (by rw [integral_const_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (inv_nonneg.2 h1p.le)) hpos)
    (by filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hu_nonneg, hεw, huw, hgw,
          hvv, hvg] with x hx hu0 hwx huwx hgwx hvvx hvgx
        have hW : 0 < W1p.value w x := hε.trans_le hwx
        have hdw2 : (W1p.value w x ^ (p / 2 - 1)) ^ 2 = W1p.value w x ^ (p - 2) := by
          rw [← Real.rpow_mul_natCast hW.le]; ring_nf
        have hw2 : (W1p.value w x ^ (p / 2)) ^ 2 = W1p.value w x ^ p := by
          rw [← Real.rpow_mul_natCast hW.le]; ring_nf
        have hpt := pointwise_caccioppoli_drift hlam (h.lower_bound hx (W1p.gradient w x))
          (h.upper_bound hx (∇ ψ x) (W1p.gradient w x)) (hb_bound x hx) (hd_bound x hx) hu0
          (w := W1p.value w x ^ (p / 2)) (dw := W1p.value w x ^ (p / 2 - 1))
          (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg hW.le _) (inv_nonneg.2 h1p.le) le_rfl
          (σ := -(1 - p)⁻¹) (g := W1p.value w x ^ (p - 1)) (dg := (p - 1) * W1p.value w x ^ (p - 2))
          (z := ψ x) (by rw [hdw2]; field_simp; ring)
          (by rw [neg_mul, abs_neg, abs_of_pos (by positivity), ← Real.rpow_add hW]
              exact le_of_eq (by ring_nf))
          (by rw [one_mul]
              calc W1p.value u x * W1p.value w x ^ (p / 2 - 1)
                  ≤ W1p.value w x * W1p.value w x ^ (p / 2 - 1) := by gcongr
                _ = W1p.value w x ^ (p / 2) := by
                    nth_rw 1 [← Real.rpow_one (W1p.value w x)]; rw [← Real.rpow_add hW]; ring_nf)
        rw [hvvx, hvgx, ← hgwx]; rwa [hdw2, hw2] at hpt)
  refine hres.trans_eq ?_
  have h1 : 2 / lam * (4 * (1 - p)⁻¹ ^ 2 * Lam ^ 2 / lam + lam / 2) =
      8 * (Lam / lam) ^ 2 / (1 - p) ^ 2 + 1 := by field_simp; ring
  have h2 : 2 / lam * ((2 * (1 - p)⁻¹ ^ 2 + 2) * 1 ^ 2 * ((beta ^ 2 + delta ^ 2) / lam)) =
      (4 / (1 - p) ^ 2 + 4) * ((beta / lam) ^ 2 + (delta / lam) ^ 2) := by field_simp; ring
  rw [h1, h2]

/-- **Power Caccioppoli inequality for a nonnegative weak supersolution shifted by `k > 0`.**
On a finite-measure open set `Ω`, `w = u + k` satisfies the shifted-supersolution hypotheses with
no assumption on `div d`. -/
theorem setIntegral_sq_mul_rpow_mul_norm_gradient_sq_le_drift_add_const
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    (h : TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : AEStronglyMeasurable d (mu.restrict Omega))
    (hb_bound : ∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) (hd_bound : ∀ x ∈ ↑Omega, ‖d x‖ ≤ delta)
    {u : W1p mu Omega 2} (hu_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x)
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2))
    {k : ℝ} (hk : 0 < k) {p : ℝ} (hp : p < 1)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ↑Omega) :
    let w := u + W1p.const k
    ∫ x in Omega, ψ x ^ 2 * (W1p.value w x ^ (p - 2) * ‖W1p.gradient w x‖ ^ 2) ∂mu ≤
      (8 * (Lam / lam) ^ 2 / (1 - p) ^ 2 + 1) *
        ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ p ∂mu
      + (4 / (1 - p) ^ 2 + 4) * ((beta / lam) ^ 2 + (delta / lam) ^ 2) *
        ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ p ∂mu := by
  refine setIntegral_sq_mul_rpow_mul_norm_gradient_sq_le_drift h ha hb hd hb_bound hd_bound
    hu_nonneg hu hk ?_ ?_ (by rw [W1p.gradient_add_const]) hp hψ hcpt hts
  · filter_upwards [W1p.value_add_const_ae u k, hu_nonneg] with x hx hu0; linarith
  · filter_upwards [W1p.value_add_const_ae u k] with x hx; linarith

/-- **Power Caccioppoli inequality phrased for `v = w^{p/2}`.** Under the hypotheses of
`setIntegral_sq_mul_rpow_mul_norm_gradient_sq_le_drift`, if `v ∈ H¹(Ω)` represents `w^{p/2}`, then
its gradient energy is controlled by `‖∇ψ‖² v²` and `ψ² v²`. -/
theorem setIntegral_sq_mul_norm_gradient_sq_le_drift_of_ae_eq_rpow
    (h : TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : AEStronglyMeasurable d (mu.restrict Omega))
    (hb_bound : ∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) (hd_bound : ∀ x ∈ ↑Omega, ‖d x‖ ≤ delta)
    {u w : W1p mu Omega 2} (hu_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x)
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2))
    {ε : ℝ} (hε : 0 < ε) (hεw : ∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x)
    (huw : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ W1p.value w x)
    (hgw : W1p.gradient w =ᵐ[mu.restrict Omega] W1p.gradient u) {p : ℝ} (hp : p < 1)
    {v : W1p mu Omega 2}
    (hvv : W1p.value v =ᵐ[mu.restrict Omega] fun x ↦ W1p.value w x ^ (p / 2))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ↑Omega) :
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient v x‖ ^ 2 ∂mu ≤
      (p / 2) ^ 2 * (8 * (Lam / lam) ^ 2 / (1 - p) ^ 2 + 1) *
        ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value v x ^ 2 ∂mu
      + (p / 2) ^ 2 * (4 / (1 - p) ^ 2 + 4) * ((beta / lam) ^ 2 + (delta / lam) ^ 2) *
        ∫ x in Omega, ψ x ^ 2 * W1p.value v x ^ 2 ∂mu := by
  have hc := setIntegral_sq_mul_rpow_mul_norm_gradient_sq_le_drift
    h ha hb hd hb_bound hd_bound hu_nonneg hu hε hεw huw hgw hp hψ hcpt hts
  have hvg : W1p.gradient v =ᵐ[mu.restrict Omega]
      fun x ↦ (p / 2 * W1p.value w x ^ (p / 2 - 1)) • W1p.gradient w x := by
    obtain ⟨v', hv'v, hv'g⟩ := W1p.exists_value_gradient_ae_eq_rpow (by simp) hε
      (by linarith : p / 2 ≤ 1) hεw
    simpa only [W1p.ext_value (Lp.ext (hvv.trans hv'v.symm))] using hv'g
  have hl : ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient v x‖ ^ 2 ∂mu = (p / 2) ^ 2 *
      ∫ x in Omega, ψ x ^ 2 * (W1p.value w x ^ (p - 2) * ‖W1p.gradient w x‖ ^ 2) ∂mu := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hvg, hεw] with x hx hwx
    rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, abs_mul, mul_pow, sq_abs, sq_abs,
      ← Real.rpow_mul_natCast (hε.le.trans hwx)]; push_cast; ring_nf
  have hr : ∀ f : EuclideanSpace ℝ ι → ℝ, ∫ x in Omega, f x * W1p.value v x ^ 2 ∂mu =
      ∫ x in Omega, f x * W1p.value w x ^ p ∂mu := fun f ↦ integral_congr_ae <| by
    filter_upwards [hvv, hεw] with x hx hwx
    rw [hx, ← Real.rpow_mul_natCast (hε.le.trans hwx)]; norm_num
  rw [hl, hr, hr]; linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (p / 2))]

end PowerCaccioppoli

/-! ### Logarithmic Caccioppoli inequality and BMO bound for `log w` -/

section LogarithmicBMO

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam beta delta : ℝ}

/-- **Logarithmic Caccioppoli inequality with both drifts (`p = 0`).** Specializing the power
Caccioppoli inequality to `p = 0` bounds `∫_Ω ψ² (‖∇w‖ / w)²` purely in terms of the cutoff and
the dimensionless ratios `Λ/λ`, `β/λ`, `δ/λ`. -/
theorem setIntegral_sq_mul_norm_gradient_div_value_sq_le_drift
    (h : TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : AEStronglyMeasurable d (mu.restrict Omega))
    (hb_bound : ∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) (hd_bound : ∀ x ∈ ↑Omega, ‖d x‖ ≤ delta)
    {u w : W1p mu Omega 2} (hu_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x)
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2))
    {ε : ℝ} (hε : 0 < ε) (hεw : ∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x)
    (huw : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ W1p.value w x)
    (hgw : W1p.gradient w =ᵐ[mu.restrict Omega] W1p.gradient u)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ↑Omega) :
    ∫ x in Omega, ψ x ^ 2 * (‖W1p.gradient w x‖ / W1p.value w x) ^ 2 ∂mu ≤
      (8 * (Lam / lam) ^ 2 + 1) * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 ∂mu
      + 8 * ((beta / lam) ^ 2 + (delta / lam) ^ 2) * ∫ x in Omega, ψ x ^ 2 ∂mu := by
  have hc := setIntegral_sq_mul_rpow_mul_norm_gradient_sq_le_drift
    h ha hb hd hb_bound hd_bound hu_nonneg hu hε hεw huw hgw (p := 0) zero_lt_one hψ hcpt hts
  rw [show 8 * (Lam / lam) ^ 2 / (1 - (0 : ℝ)) ^ 2 + 1 = 8 * (Lam / lam) ^ 2 + 1 by norm_num,
    show (4 / (1 - (0 : ℝ)) ^ 2 + 4 : ℝ) = 8 by norm_num] at hc
  convert hc using 1
  · refine integral_congr_ae ?_
    filter_upwards [hεw] with x hx
    rw [zero_sub, Real.rpow_neg (hε.le.trans hx), div_pow, Real.rpow_two]; ring
  · simp only [Real.rpow_zero, mul_one]

/-- **Gradient bound for `log w` on concentric balls with drift.** There is a dimensional constant
`C ≥ 0` such that on every ball with `B(x₀, 2r) ⊆ Ω`,
`∫_{B(x₀, r)} (‖∇w‖ / w)² ≤ C ((Λ/λ)² + ((β/λ)² + (δ/λ)²) r²) |B(x₀, r)| / r²`. -/
theorem exists_setIntegral_ball_norm_gradient_div_value_sq_le_drift :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam beta delta : ℝ}
      {u w : W1p mu Omega 2} {ε : ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable d (mu.restrict Omega) →
      (∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) → (∀ x ∈ ↑Omega, ‖d x‖ ≤ delta) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      (∀ v : W1p0 mu Omega 2, (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2)) →
      0 < ε → (∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x) →
      (∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ W1p.value w x) →
      W1p.gradient w =ᵐ[mu.restrict Omega] W1p.gradient u →
      0 < r → Metric.ball x₀ (2 * r) ⊆ ↑Omega →
      ∫ x in Metric.ball x₀ r, (‖W1p.gradient w x‖ / W1p.value w x) ^ 2 ∂mu ≤
        C * ((Lam / lam) ^ 2 + ((beta / lam) ^ 2 + (delta / lam) ^ 2) * r ^ 2) *
          mu.real (Metric.ball x₀ r) / r ^ 2 := by
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ ι)
  refine ⟨max (36 * c ^ 2) 8 * (3 / 2) ^ Fintype.card ι, by positivity, ?_⟩
  intro mu _ Omega a b d lam Lam beta delta u w ε x₀ r h ha hb hd hb_bound hd_bound
    hu_nonneg hu hε hεw huw hgw hr hball
  have hlam := h.pos
  obtain ⟨ψ, hψ, hψr, hψ1, hψts, hψg, -⟩ := hcut x₀ hr.le (by linarith : r < 3 * r / 2)
  rw [show 3 * r / 2 - r = r / 2 by ring] at hψg
  have hclosed : Metric.closedBall x₀ (3 * r / 2) ⊆ ↑Omega :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcpt : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x₀ (3 * r / 2)) ((subset_tsupport ψ).trans hψts)
  have hcacc := setIntegral_sq_mul_norm_gradient_div_value_sq_le_drift
    h ha hb hd hb_bound hd_bound hu_nonneg hu hε hεw huw hgw hψ hcpt (hψts.trans hclosed)
  have hgrad : ∫ x in Omega, ‖∇ ψ x‖ ^ 2 ∂mu ≤
      (2 * c / r) ^ 2 * mu.real (Metric.closedBall x₀ (3 * r / 2)) :=
    setIntegral_norm_gradient_sq_le_of_tsupport_subset_closedBall hψts fun x _ ↦ by
      have := hψg x; rwa [div_div_eq_mul_div, mul_comm c 2] at this
  have hpsi2 : ∫ x in Omega, ψ x ^ 2 ∂mu ≤ mu.real (Metric.closedBall x₀ (3 * r / 2)) := by
    have hind : Integrable
        ((Metric.closedBall x₀ (3 * r / 2)).indicator (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)))
        (mu.restrict Omega) :=
      ((integrableOn_const (μ := mu) (s := Metric.closedBall x₀ (3 * r / 2)) (C := (1 : ℝ))
        (measure_closedBall_lt_top (μ := mu)).ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet).restrict
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hind
      (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
    · by_cases hx : x ∈ Metric.closedBall x₀ (3 * r / 2)
      · rw [indicator_of_mem hx]; obtain ⟨h0, h1⟩ := hψr (mem_range_self x); nlinarith
      · rw [indicator_of_notMem hx,
          image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hψts hmem))]; norm_num
    · rw [setIntegral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
        smul_eq_mul, mul_one, inter_eq_right.2 hclosed]
  have hleft : ∫ x in Metric.ball x₀ r, (‖W1p.gradient w x‖ / W1p.value w x) ^ 2 ∂mu ≤
      ∫ x in Omega, ψ x ^ 2 * (‖W1p.gradient w x‖ / W1p.value w x) ^ 2 ∂mu := by
    have hweighted := integrable_cutoff_mul_sq hψ.continuous (fun x ↦ by
        obtain ⟨h0, h1⟩ := hψr (mem_range_self x); rw [abs_of_nonneg h0]; exact h1)
      (W1p.integrable_norm_gradient_div_value_sq hε hεw)
    calc ∫ x in Metric.ball x₀ r, (‖W1p.gradient w x‖ / W1p.value w x) ^ 2 ∂mu
        = ∫ x in Metric.ball x₀ r, ψ x ^ 2 * (‖W1p.gradient w x‖ / W1p.value w x) ^ 2 ∂mu :=
          setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
            rw [hψ1 (Metric.ball_subset_closedBall hx)]; simp
      _ ≤ _ := setIntegral_mono_set hweighted (Eventually.of_forall fun _ ↦ by positivity)
            ((Metric.ball_subset_ball (by linarith)).trans hball).eventuallySubset
  have hvol : mu.real (Metric.closedBall x₀ (3 * r / 2)) =
      (3 / 2) ^ Fintype.card ι * mu.real (Metric.ball x₀ r) := by
    rw [show 3 * r / 2 = 3 / 2 * r by ring,
      mu.addHaar_real_closedBall_mul_eq_pow_mul_addHaar_real_ball x₀ (by norm_num) hr,
      finrank_euclideanSpace]
  have hone_le : 1 ≤ (Lam / lam) ^ 2 := by
    have : 1 ≤ Lam / lam := (one_le_div hlam).2 h.le; nlinarith
  have hK1 : (8 * (Lam / lam) ^ 2 + 1) * (2 * c) ^ 2 ≤ max (36 * c ^ 2) 8 * (Lam / lam) ^ 2 :=
    (by nlinarith [sq_nonneg c] : (8 * (Lam / lam) ^ 2 + 1) * (2 * c) ^ 2 ≤
      36 * c ^ 2 * (Lam / lam) ^ 2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hK2 : (8 : ℝ) ≤ max (36 * c ^ 2) 8 := le_max_right _ _
  have hBnonneg : 0 ≤ mu.real (Metric.ball x₀ r) := measureReal_nonneg
  calc ∫ x in Metric.ball x₀ r, (‖W1p.gradient w x‖ / W1p.value w x) ^ 2 ∂mu
      ≤ (8 * (Lam / lam) ^ 2 + 1) * ((2 * c / r) ^ 2 * mu.real (Metric.closedBall x₀ (3 * r / 2)))
        + 8 * ((beta / lam) ^ 2 + (delta / lam) ^ 2) *
            mu.real (Metric.closedBall x₀ (3 * r / 2)) :=
        hleft.trans (hcacc.trans (add_le_add (mul_le_mul_of_nonneg_left hgrad (by positivity))
          (mul_le_mul_of_nonneg_left hpsi2 (by positivity))))
    _ = ((8 * (Lam / lam) ^ 2 + 1) * (2 * c) ^ 2
          + 8 * (((beta / lam) ^ 2 + (delta / lam) ^ 2) * r ^ 2)) *
          ((3 / 2) ^ Fintype.card ι * mu.real (Metric.ball x₀ r)) / r ^ 2 := by
        rw [hvol]; field_simp
    _ ≤ (max (36 * c ^ 2) 8 * (Lam / lam) ^ 2
          + max (36 * c ^ 2) 8 * (((beta / lam) ^ 2 + (delta / lam) ^ 2) * r ^ 2)) *
          ((3 / 2) ^ Fintype.card ι * mu.real (Metric.ball x₀ r)) / r ^ 2 := by gcongr
    _ = max (36 * c ^ 2) 8 * (3 / 2) ^ Fintype.card ι *
          ((Lam / lam) ^ 2 + ((beta / lam) ^ 2 + (delta / lam) ^ 2) * r ^ 2) *
          mu.real (Metric.ball x₀ r) / r ^ 2 := by ring

/-- **BMO bound for `log w` with both drift terms.** There is a dimensional constant `C ≥ 0` such
that for every shifted nonnegative weak supersolution `w` on `Ω` and every ball with
`B(x₀, 2r) ⊆ Ω`, `⨍_{B(x₀, r)} |log w - ⨍_{B(x₀, r)} log w| ≤ C (Λ/λ + (β + δ) r / λ)`. -/
theorem exists_setAverage_abs_log_sub_setAverage_le_drift :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam beta delta : ℝ}
      {u w : W1p mu Omega 2} {ε : ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable d (mu.restrict Omega) →
      (∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) → (∀ x ∈ ↑Omega, ‖d x‖ ≤ delta) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      (∀ v : W1p0 mu Omega 2, (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2)) →
      0 < ε → (∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x) →
      (∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ W1p.value w x) →
      W1p.gradient w =ᵐ[mu.restrict Omega] W1p.gradient u →
      0 < r → Metric.ball x₀ (2 * r) ⊆ ↑Omega →
      ⨍ x in Metric.ball x₀ r, |Real.log (W1p.value w x) -
          ⨍ y in Metric.ball x₀ r, Real.log (W1p.value w y) ∂mu| ∂mu ≤
        C * (Lam / lam + (beta + delta) * r / lam) := by
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_ball_norm_gradient_div_value_sq_le_drift (ι := ι)
  refine ⟨2 ^ (Fintype.card ι + 1) * √C, by positivity, ?_⟩
  intro mu _ Omega a b d lam Lam beta delta u w ε x₀ r h ha hb hd hb_bound hd_bound
    hu_nonneg hu hε hεw huw hgw hr hball
  have hBsub : Metric.ball x₀ r ⊆ ↑Omega := (Metric.ball_subset_ball (by linarith)).trans hball
  have hx₀ : x₀ ∈ (Omega : Set (EuclideanSpace ℝ ι)) := hball (Metric.mem_ball_self (by linarith))
  have hbeta0 : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ hx₀)
  have hdelta0 : 0 ≤ delta := (norm_nonneg _).trans (hd_bound x₀ hx₀)
  have hlam := h.pos; have hLam0 := h.upper_nonneg
  set f : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.log (W1p.value w x)
  set m := ⨍ y in Metric.ball x₀ r, f y ∂mu
  have hB0 : mu (Metric.ball x₀ r) ≠ 0 := (Metric.measure_ball_pos mu x₀ hr).ne'
  have hBtop : mu (Metric.ball x₀ r) ≠ (⊤ : ℝ≥0∞) := (measure_ball_lt_top (μ := mu)).ne
  have hBpos : 0 < mu.real (Metric.ball x₀ r) := ENNReal.toReal_pos hB0 hBtop
  have : IsFiniteMeasure (mu.restrict (Metric.ball x₀ r)) := isFiniteMeasure_restrict.2 hBtop
  obtain ⟨v, hvv, hvg⟩ := W1p.exists_value_gradient_ae_eq_log (by simp) hε hεw
  have hvvB : W1p.value v =ᵐ[mu.restrict (Metric.ball x₀ r)] f :=
    ae_restrict_of_ae_restrict_of_subset hBsub hvv
  have hP : ∫ x in Metric.ball x₀ r, (f x - m) ^ 2 ∂mu ≤
      (2 ^ (Fintype.card ι + 1) * r) ^ 2 *
        ∫ x in Metric.ball x₀ r, (‖W1p.gradient w x‖ / W1p.value w x) ^ 2 ∂mu := by
    have hP0 := W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset hBsub v
    rw [average_congr hvvB, finrank_euclideanSpace] at hP0
    refine ((integral_congr_ae (hvvB.mono fun x hx ↦ by simp only [hx, m])).symm.trans_le
      hP0).trans_eq ?_
    congr 1; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBsub hvg,
      ae_restrict_of_ae_restrict_of_subset hBsub hεw] with x h1 h2
    rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hε.trans_le h2), inv_mul_eq_div]
  have hmem : MemLp (fun x ↦ f x - m) 2 (mu.restrict (Metric.ball x₀ r)) :=
    (W1p.memLp_log_value (by simp) hε hεw hBsub).sub (memLp_const m)
  have hJ : (⨍ x in Metric.ball x₀ r, |f x - m| ∂mu) ^ 2 ≤
      (mu.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, (f x - m) ^ 2 ∂mu := by
    have := ConvexOn.map_set_average_le (convexOn_pow 2) (continuous_pow 2).continuousOn
      isClosed_Ici hB0 hBtop (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hmem.integrable one_le_two).abs
      (by simpa only [IntegrableOn, Function.comp_def, sq_abs] using hmem.integrable_sq)
    simpa [setAverage_eq, sq_abs] using this
  have hsq : (Lam / lam) ^ 2 + ((beta / lam) ^ 2 + (delta / lam) ^ 2) * r ^ 2 ≤
      (Lam / lam + (beta + delta) * r / lam) ^ 2 := by
    have h4 : (Lam / lam + (beta + delta) * r / lam) ^ 2 =
        (Lam / lam) ^ 2 + ((beta / lam) ^ 2 + (delta / lam) ^ 2) * r ^ 2
        + 2 * (Lam / lam) * (beta * r / lam + delta * r / lam)
        + 2 * (beta * r / lam) * (delta * r / lam) := by field_simp; ring
    have : 0 ≤ 2 * (Lam / lam) * (beta * r / lam + delta * r / lam)
        + 2 * (beta * r / lam) * (delta * r / lam) := by positivity
    linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hJ.trans ?_)
  calc (mu.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, (f x - m) ^ 2 ∂mu
      ≤ (mu.real (Metric.ball x₀ r))⁻¹ * ((2 ^ (Fintype.card ι + 1) * r) ^ 2 *
          (C * ((Lam / lam) ^ 2 + ((beta / lam) ^ 2 + (delta / lam) ^ 2) * r ^ 2) *
            mu.real (Metric.ball x₀ r) / r ^ 2)) := by
        gcongr
        exact hP.trans (by
          gcongr; exact hC mu h ha hb hd hb_bound hd_bound hu_nonneg hu hε hεw huw hgw hr hball)
    _ = (2 ^ (Fintype.card ι + 1) * √C) ^ 2 *
          ((Lam / lam) ^ 2 + ((beta / lam) ^ 2 + (delta / lam) ^ 2) * r ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC0]; field_simp
    _ ≤ (2 ^ (Fintype.card ι + 1) * √C) ^ 2 * (Lam / lam + (beta + delta) * r / lam) ^ 2 := by
        gcongr
    _ = (2 ^ (Fintype.card ι + 1) * √C * (Lam / lam + (beta + delta) * r / lam)) ^ 2 := by ring

end LogarithmicBMO

/-! ### Smooth truncated power functions and subsolution Caccioppoli inequalities -/

section TruncatedPowers

/-- Globally `C¹` truncated power test profile `g_{γ, M}(t)`: `0` on `(-∞, 0]`, `t^{γ+1}` on
`[0, M]`, and linear with slope `(γ + 1) M^γ` on `[M, ∞)`. -/
def truncPowerG (γ M t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ M then t ^ (γ + 1) else M ^ (γ + 1) + (γ + 1) * M ^ γ * (t - M)

/-- Globally `C¹` truncated amplitude `w_{γ, M}(t)` satisfying `(w'_{γ, M})² = g'_{γ, M}` on `ℝ`:
`0` on `(-∞, 0]`, `(√(γ + 1) / (γ/2 + 1)) t^{γ/2 + 1}` on `[0, M]`, and linear on `[M, ∞)`. -/
def truncPowerW (γ M t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ M then (Real.sqrt (γ + 1) / (γ / 2 + 1)) * t ^ (γ / 2 + 1)
  else (Real.sqrt (γ + 1) / (γ / 2 + 1)) * M ^ (γ / 2 + 1) +
    Real.sqrt (γ + 1) * M ^ (γ / 2) * (t - M)

/-- Unfolding formula for `truncPowerG`. -/
theorem truncPowerG_def (γ M t : ℝ) :
    truncPowerG γ M t = if t ≤ 0 then 0 else if t ≤ M then t ^ (γ + 1)
      else M ^ (γ + 1) + (γ + 1) * M ^ γ * (t - M) := by unfold truncPowerG; rfl

/-- Unfolding formula for `truncPowerW`. -/
theorem truncPowerW_def (γ M t : ℝ) :
    truncPowerW γ M t = if t ≤ 0 then 0
      else if t ≤ M then (Real.sqrt (γ + 1) / (γ / 2 + 1)) * t ^ (γ / 2 + 1)
      else (Real.sqrt (γ + 1) / (γ / 2 + 1)) * M ^ (γ / 2 + 1) +
        Real.sqrt (γ + 1) * M ^ (γ / 2) * (t - M) := by unfold truncPowerW; rfl

/-- `truncPowerG` vanishes at `0`. -/
@[simp] theorem truncPowerG_zero (γ M : ℝ) : truncPowerG γ M 0 = 0 := by simp [truncPowerG]

/-- `truncPowerW` vanishes at `0`. -/
@[simp] theorem truncPowerW_zero (γ M : ℝ) : truncPowerW γ M 0 = 0 := by simp [truncPowerW]

/-- `truncPowerG` vanishes on `(-∞, 0]`. -/
theorem truncPowerG_of_nonpos {γ M t : ℝ} (ht : t ≤ 0) : truncPowerG γ M t = 0 := by
  simp [truncPowerG, ht]

/-- `truncPowerW` vanishes on `(-∞, 0]`. -/
theorem truncPowerW_of_nonpos {γ M t : ℝ} (ht : t ≤ 0) : truncPowerW γ M t = 0 := by
  simp [truncPowerW, ht]

/-- On `[0, M]`, `truncPowerG γ M t = t ^ (γ + 1)` when `0 < γ`. -/
theorem truncPowerG_of_le {γ M t : ℝ} (hγ : 0 < γ) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    truncPowerG γ M t = t ^ (γ + 1) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [truncPowerG_zero, Real.zero_rpow (by linarith)]
  · simp [truncPowerG, not_le.2 htpos, htM]

/-- On `[0, M]`, `truncPowerW γ M t = (√(γ + 1) / (γ/2 + 1)) * t ^ (γ/2 + 1)` when `0 < γ`. -/
theorem truncPowerW_of_le {γ M t : ℝ} (hγ : 0 < γ) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    truncPowerW γ M t = (Real.sqrt (γ + 1) / (γ / 2 + 1)) * t ^ (γ / 2 + 1) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [truncPowerW_zero, Real.zero_rpow (by linarith), mul_zero]
  · simp [truncPowerW, not_le.2 htpos, htM]

/-- `truncPowerG` is nonnegative everywhere when `0 < γ` and `0 < M`. -/
theorem truncPowerG_nonneg {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    0 ≤ truncPowerG γ M t := by
  unfold truncPowerG; split_ifs with h1 h2
  · exact le_rfl
  · exact Real.rpow_nonneg (le_of_not_ge h1) _
  · have : 0 ≤ t - M := sub_nonneg.2 (le_of_not_ge h2); positivity

/-- `truncPowerW` is nonnegative everywhere when `0 < γ` and `0 < M`. -/
theorem truncPowerW_nonneg {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    0 ≤ truncPowerW γ M t := by
  unfold truncPowerW; split_ifs with h1 h2
  · exact le_rfl
  · have : 0 ≤ t := le_of_not_ge h1; positivity
  · have : 0 ≤ t - M := sub_nonneg.2 (le_of_not_ge h2); positivity

private theorem continuous_truncPowerSlope (c : ℝ) {α : ℝ} (hα : 0 < α) (M : ℝ) :
    Continuous fun s : ℝ ↦ c * (max (min s M) 0) ^ α :=
  continuous_const.mul
    (((continuous_id.min continuous_const).max continuous_const).rpow_const fun _ ↦ Or.inr hα.le)

private theorem truncPower_integral_eq {c α M : ℝ} (hα : 0 < α) (hM : 0 < M) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, c * (max (min s M) 0) ^ α) =
      if t ≤ 0 then 0 else if t ≤ M then (c / (α + 1)) * t ^ (α + 1)
      else (c / (α + 1)) * M ^ (α + 1) + c * M ^ α * (t - M) := by
  have hcont := continuous_truncPowerSlope c hα M
  have hmid : ∀ {a : ℝ}, 0 ≤ a → a ≤ M →
      (∫ s in (0 : ℝ)..a, c * (max (min s M) 0) ^ α) = (c / (α + 1)) * a ^ (α + 1) :=
    fun {a} ha0 haM ↦ by
      rw [intervalIntegral.integral_congr (g := fun s ↦ c * s ^ α) fun s hs ↦ by
            rw [Set.uIcc_of_le ha0] at hs; simp [min_eq_left (hs.2.trans haM), max_eq_left hs.1],
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α)),
        Real.zero_rpow (by linarith), sub_zero]; ring
  rcases le_or_gt t 0 with ht0 | ht0
  · simp only [ht0, ↓reduceIte]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
          rw [Set.uIcc_of_ge ht0] at hs
          simp [max_eq_right ((min_le_left s M).trans hs.2), Real.zero_rpow hα.ne'],
      intervalIntegral.integral_zero]
  · simp only [not_le.2 ht0, ↓reduceIte]
    rcases le_or_gt t M with htM | htM
    · simp only [htM, ↓reduceIte, hmid ht0.le htM]
    · simp only [not_le.2 htM, ↓reduceIte]
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := M) (c := t)
          (μ := volume) (hcont.intervalIntegrable 0 M) (hcont.intervalIntegrable M t),
        hmid hM.le le_rfl,
        intervalIntegral.integral_congr (g := fun _ ↦ c * M ^ α) fun s hs ↦ by
          rw [Set.uIcc_of_le htM.le] at hs; simp [min_eq_right hs.1, max_eq_left hM.le],
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - M)]

private theorem truncPowerG_eq_integral {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    truncPowerG γ M t = ∫ s in (0 : ℝ)..t, (γ + 1) * (max (min s M) 0) ^ γ := by
  rw [truncPower_integral_eq hγ hM t, truncPowerG_def]
  simp only [div_self (by linarith : γ + 1 ≠ 0), one_mul]

private theorem truncPowerW_eq_integral {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    truncPowerW γ M t = ∫ s in (0 : ℝ)..t, Real.sqrt (γ + 1) * (max (min s M) 0) ^ (γ / 2) := by
  rw [truncPower_integral_eq (by linarith : 0 < γ / 2) hM t, truncPowerW_def]

private theorem hasDerivAt_of_eq_slope_integral {f : ℝ → ℝ} {c α M : ℝ} (hα : 0 < α)
    (hf : ∀ x, f x = ∫ s in (0 : ℝ)..x, c * (max (min s M) 0) ^ α) (t : ℝ) :
    HasDerivAt f (c * (max (min t M) 0) ^ α) t := by
  have hcont := continuous_truncPowerSlope c hα M
  rw [show f = fun x ↦ ∫ s in (0 : ℝ)..x, c * (max (min s M) 0) ^ α from funext hf]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Exact derivative formula for `truncPowerG γ M` when `0 < γ` and `0 < M`. -/
theorem deriv_truncPowerG {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    deriv (truncPowerG γ M) t = (γ + 1) * (max (min t M) 0) ^ γ :=
  (hasDerivAt_of_eq_slope_integral hγ (truncPowerG_eq_integral hγ hM) t).deriv

/-- Exact derivative formula for `truncPowerW γ M` when `0 < γ` and `0 < M`. -/
theorem deriv_truncPowerW {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    deriv (truncPowerW γ M) t = Real.sqrt (γ + 1) * (max (min t M) 0) ^ (γ / 2) :=
  (hasDerivAt_of_eq_slope_integral (by linarith) (truncPowerW_eq_integral hγ hM) t).deriv

/-- `truncPowerG γ M` is globally `C¹` on `ℝ` when `0 < γ` and `0 < M`. -/
theorem contDiff_truncPowerG {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) :
    ContDiff ℝ 1 (truncPowerG γ M) :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦
    (hasDerivAt_of_eq_slope_integral hγ (truncPowerG_eq_integral hγ hM) t).differentiableAt,
    by rw [funext (deriv_truncPowerG hγ hM)]; exact continuous_truncPowerSlope (γ + 1) hγ M⟩

/-- `truncPowerW γ M` is globally `C¹` on `ℝ` when `0 < γ` and `0 < M`. -/
theorem contDiff_truncPowerW {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) :
    ContDiff ℝ 1 (truncPowerW γ M) :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦
    (hasDerivAt_of_eq_slope_integral (by linarith)
      (truncPowerW_eq_integral hγ hM) t).differentiableAt,
    by rw [funext (deriv_truncPowerW hγ hM)]
       exact continuous_truncPowerSlope (Real.sqrt (γ + 1)) (by linarith) M⟩

/-- Uniform `C¹` derivative bound `‖g'_{γ, M}(t)‖₊ ≤ (γ + 1) M^γ`. -/
theorem nnnorm_deriv_truncPowerG_le {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    ‖deriv (truncPowerG γ M) t‖₊ ≤ ((γ + 1) * M ^ γ).toNNReal := by
  rw [deriv_truncPowerG hγ hM, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.coe_toNNReal _ (by positivity), Real.norm_of_nonneg (by positivity)]
  have hle : max (min t M) 0 ≤ M := max_le (min_le_right t M) hM.le; gcongr

/-- Uniform `C¹` derivative bound `‖w'_{γ, M}(t)‖₊ ≤ √(γ + 1) M^{γ/2}`. -/
theorem nnnorm_deriv_truncPowerW_le {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    ‖deriv (truncPowerW γ M) t‖₊ ≤ (Real.sqrt (γ + 1) * M ^ (γ / 2)).toNNReal := by
  rw [deriv_truncPowerW hγ hM, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.coe_toNNReal _ (by positivity), Real.norm_of_nonneg (by positivity)]
  have hle : max (min t M) 0 ≤ M := max_le (min_le_right t M) hM.le; gcongr

/-- Fundamental Moser identity `(w'_{γ, M}(t))² = g'_{γ, M}(t)` everywhere on `ℝ`. -/
theorem deriv_truncPowerW_sq {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (t : ℝ) :
    (deriv (truncPowerW γ M) t) ^ 2 = deriv (truncPowerG γ M) t := by
  rw [deriv_truncPowerW hγ hM, deriv_truncPowerG hγ hM, mul_pow,
    Real.sq_sqrt (by linarith), ← Real.rpow_mul_natCast (le_max_right _ _)]; norm_num

/-- Pointwise comparison `g_{γ, M}(t) ≤ w'_{γ, M}(t) * w_{γ, M}(t)` for all `t ≥ 0`. -/
theorem truncPowerG_le_deriv_truncPowerW_mul_truncPowerW {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M)
    {t : ℝ} (ht : 0 ≤ t) :
    truncPowerG γ M t ≤ deriv (truncPowerW γ M) t * truncPowerW γ M t := by
  rw [deriv_truncPowerW hγ hM]
  have h1 : 1 ≤ (γ + 1) / (γ / 2 + 1) := (one_le_div (by linarith)).2 (by linarith)
  have hsq : Real.sqrt (γ + 1) * Real.sqrt (γ + 1) = γ + 1 := Real.mul_self_sqrt (by linarith)
  rcases le_or_gt t M with htM | htM
  · rw [truncPowerG_of_le hγ ht htM, truncPowerW_of_le hγ ht htM, min_eq_left htM, max_eq_left ht]
    have hexp : t ^ (γ / 2) * t ^ (γ / 2 + 1) = t ^ (γ + 1) := by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp [Real.zero_rpow (by linarith : γ / 2 ≠ 0), Real.zero_rpow (by linarith : γ + 1 ≠ 0)]
      · rw [← Real.rpow_add htpos]; ring_nf
    calc t ^ (γ + 1) ≤ (γ + 1) / (γ / 2 + 1) * t ^ (γ + 1) :=
          le_mul_of_one_le_left (Real.rpow_nonneg ht _) h1
      _ = (Real.sqrt (γ + 1) * Real.sqrt (γ + 1)) / (γ / 2 + 1) *
            (t ^ (γ / 2) * t ^ (γ / 2 + 1)) := by rw [hsq, hexp]
      _ = _ := by ring
  · have hexp1 : M ^ (γ / 2) * M ^ (γ / 2 + 1) = M ^ (γ + 1) := by rw [← Real.rpow_add hM]; ring_nf
    have hexp2 : M ^ (γ / 2) * M ^ (γ / 2) = M ^ γ := by rw [← Real.rpow_add hM]; ring_nf
    simp only [truncPowerG, truncPowerW, not_le.2 (hM.trans htM), not_le.2 htM, ↓reduceIte,
      min_eq_right htM.le, max_eq_left hM.le]
    have hprod : Real.sqrt (γ + 1) * M ^ (γ / 2) *
        (Real.sqrt (γ + 1) / (γ / 2 + 1) * M ^ (γ / 2 + 1) +
          Real.sqrt (γ + 1) * M ^ (γ / 2) * (t - M)) =
        (γ + 1) / (γ / 2 + 1) * M ^ (γ + 1) + (γ + 1) * M ^ γ * (t - M) := by
      calc _ = (Real.sqrt (γ + 1) * Real.sqrt (γ + 1)) / (γ / 2 + 1) *
              (M ^ (γ / 2) * M ^ (γ / 2 + 1))
            + (Real.sqrt (γ + 1) * Real.sqrt (γ + 1)) * (M ^ (γ / 2) * M ^ (γ / 2)) * (t - M) := by
              ring
        _ = _ := by rw [hsq, hexp1, hexp2]
    rw [hprod]; linarith [le_mul_of_one_le_left (Real.rpow_nonneg hM.le (γ + 1)) h1]

/-- Pointwise comparison `t * w'_{γ, M}(t) ≤ (γ/2 + 1) * w_{γ, M}(t)` for all `t ≥ 0`. -/
theorem mul_deriv_truncPowerW_le {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    t * deriv (truncPowerW γ M) t ≤ (γ / 2 + 1) * truncPowerW γ M t := by
  rw [deriv_truncPowerW hγ hM]; have hne : γ / 2 + 1 ≠ 0 := by linarith
  rcases le_or_gt t M with htM | htM
  · rw [truncPowerW_of_le hγ ht htM, min_eq_left htM, max_eq_left ht]
    have hexp : t * t ^ (γ / 2) = t ^ (γ / 2 + 1) := by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · rw [zero_mul, Real.zero_rpow (by linarith)]
      · nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add htpos]; ring_nf
    exact le_of_eq (by rw [← mul_assoc, mul_comm t, mul_assoc, hexp]; field_simp)
  · have hexp : M * M ^ (γ / 2) = M ^ (γ / 2 + 1) := by
      nth_rw 1 [← Real.rpow_one M]; rw [← Real.rpow_add hM]; ring_nf
    simp only [truncPowerW, not_le.2 (hM.trans htM), not_le.2 htM, ↓reduceIte,
      min_eq_right htM.le, max_eq_left hM.le]
    have hdiff : (γ / 2 + 1) * (Real.sqrt (γ + 1) / (γ / 2 + 1) * M ^ (γ / 2 + 1) +
        Real.sqrt (γ + 1) * M ^ (γ / 2) * (t - M)) -
        t * (Real.sqrt (γ + 1) * M ^ (γ / 2)) =
        (γ / 2) * Real.sqrt (γ + 1) * M ^ (γ / 2) * (t - M) := by rw [← hexp]; field_simp; ring
    have : 0 ≤ t - M := sub_nonneg.2 htM.le
    linarith [show 0 ≤ (γ / 2) * Real.sqrt (γ + 1) * M ^ (γ / 2) * (t - M) by positivity]

/-- Upper domination `w_{γ, M}(t) ≤ (√(γ + 1) / (γ/2 + 1)) * t^{γ/2 + 1}` for all `t ≥ 0`. -/
theorem truncPowerW_le_rpow {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    truncPowerW γ M t ≤ (Real.sqrt (γ + 1) / (γ / 2 + 1)) * t ^ (γ / 2 + 1) := by
  rw [truncPowerW_eq_integral hγ hM]
  have hcont2 : Continuous (fun s : ℝ ↦ Real.sqrt (γ + 1) * s ^ (γ / 2)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  refine (intervalIntegral.integral_mono_on ht
    ((continuous_truncPowerSlope _ (by linarith) M).intervalIntegrable 0 t)
    (hcont2.intervalIntegrable 0 t) fun s hs ↦ ?_).trans_eq ?_
  · have : max (min s M) 0 ≤ s := max_le (min_le_left s M) hs.1; gcongr
  · rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ / 2)),
      Real.zero_rpow (by linarith), sub_zero]; ring

/-- Monotonicity of `truncPowerW γ M t` with respect to the truncation height `M`. -/
theorem truncPowerW_mono_cutoff {γ M₁ M₂ : ℝ} (hγ : 0 < γ) (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂)
    {t : ℝ} (ht : 0 ≤ t) :
    truncPowerW γ M₁ t ≤ truncPowerW γ M₂ t := by
  rw [truncPowerW_eq_integral hγ hM₁, truncPowerW_eq_integral hγ (hM₁.trans_le hM)]
  refine intervalIntegral.integral_mono_on ht
    ((continuous_truncPowerSlope _ (by linarith) M₁).intervalIntegrable 0 t)
    ((continuous_truncPowerSlope _ (by linarith) M₂).intervalIntegrable 0 t) fun _ _ ↦ by gcongr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam beta delta : ℝ}

private theorem subsolution_caccioppoli_of_profile {κ : ℝ}
    (h : TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : AEStronglyMeasurable d (mu.restrict Omega))
    (hb_bound : ∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) (hd_bound : ∀ x ∈ ↑Omega, ‖d x‖ ≤ delta)
    {u gu w : W1p mu Omega 2} (hκ : 1 ≤ κ)
    (hu_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x)
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        driftEnergyForm a b d u (v : W1p mu Omega 2) ≤ 0)
    (hgu_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value gu x)
    (hprofile : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x →
      ∃ dg dw : ℝ, 0 ≤ W1p.value w x ∧ 0 ≤ dw ∧ dw ^ 2 = dg ∧
        W1p.value gu x ≤ dw * W1p.value w x ∧ W1p.value u x * dw ≤ κ * W1p.value w x ∧
        W1p.gradient gu x = dg • W1p.gradient u x ∧ W1p.gradient w x = dw • W1p.gradient u x)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ↑Omega) :
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu ≤
      (8 * (Lam / lam) ^ 2 + 1) * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu
      + 8 * κ ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2) *
        ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu := by
  have hlam := h.pos
  obtain ⟨v, hvv, hvg⟩ := exists_w1p0_sq_mul gu hψ hcpt hts
  have hsub : driftEnergyForm a b d u (v : W1p mu Omega 2) ≤ 0 := hu v (by
    filter_upwards [hvv, hgu_nonneg] with x hx hgu0; rw [hx]; exact mul_nonneg (sq_nonneg _) hgu0)
  rw [driftEnergyForm_def] at hsub
  obtain ⟨K, -, hψK, hgradK⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hgw_sq := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp (W1p.gradient w)).aestronglyMeasurable).1 (Lp.memLp (W1p.gradient w))
  have hres := integrate_caccioppoli_drift hlam
    (driftEnergyForm_integrable h ha hb hd hb_bound hd_bound u (v : W1p mu Omega 2))
    (integrable_cutoff_mul_sq hψ.continuous hψK hgw_sq)
    (integrable_cutoff_mul_sq (ContDiff.continuous_gradient hψ (by simp)).norm
      (fun x ↦ by rw [abs_norm]; exact hgradK x) (Lp.memLp (W1p.value w)).integrable_sq)
    (integrable_cutoff_mul_sq hψ.continuous hψK (Lp.memLp (W1p.value w)).integrable_sq) hsub (by
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hu_nonneg, hgu_nonneg,
        hvv, hvg, hprofile] with x hx hu0 hgu0 hvvx hvgx hprof
      obtain ⟨dg, dw, hw0, hdw0, hdg, hg_le, htdw, hgg, hgw⟩ := hprof hu0
      have hpt := pointwise_caccioppoli_drift hlam (h.lower_bound hx (W1p.gradient u x))
        (h.upper_bound hx (∇ ψ x) (W1p.gradient u x)) (hb_bound x hx) (hd_bound x hx) hu0 hw0
        hdw0 zero_le_one hκ (σ := 1) (g := W1p.value gu x) (dg := dg) (z := ψ x)
        (by rw [one_mul, hdg]) (by rw [one_mul, abs_of_nonneg hgu0, one_mul]; exact hg_le) htdw
      rw [hvvx, hvgx, hgg, smul_smul, hgw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simpa only [one_mul, one_pow, mul_one] using hpt)
  refine hres.trans_eq ?_
  have h1 : 2 / lam * (4 * Lam ^ 2 / lam + lam / 2) = 8 * (Lam / lam) ^ 2 + 1 := by
    field_simp; ring
  have h2 : 2 / lam * ((2 + 2) * κ ^ 2 * ((beta ^ 2 + delta ^ 2) / lam)) =
      8 * κ ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2) := by field_simp; ring
  rw [h1, h2]

/-- **Truncated power Caccioppoli inequality for nonnegative weak subsolutions (`γ > 0`).**
For a nonnegative weak subsolution `u ∈ H¹(Ω)` of `driftEnergyForm a b d`, `γ > 0`, `M > 0`,
`w = truncPowerW γ M ∘ u ∈ H¹(Ω)`, and smooth compactly supported `ψ` in `Ω`,
`∫_Ω ψ² ‖∇w‖² ≤ (8(Λ/λ)² + 1) ∫_Ω ‖∇ψ‖² w² + 8(γ/2 + 1)²((β/λ)² + (δ/λ)²) ∫_Ω ψ² w²`. -/
theorem setIntegral_sq_mul_norm_gradient_truncPowerW_sq_le_drift
    (h : TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : AEStronglyMeasurable d (mu.restrict Omega))
    (hb_bound : ∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) (hd_bound : ∀ x ∈ ↑Omega, ‖d x‖ ≤ delta)
    {u : W1p mu Omega 2} (hu_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x)
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        driftEnergyForm a b d u (v : W1p mu Omega 2) ≤ 0)
    {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ↑Omega) :
    let w := W1p.contDiffComp (by norm_num) (contDiff_truncPowerW hγ hM)
      (nnnorm_deriv_truncPowerW_le hγ hM) (truncPowerW_zero γ M) u
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu ≤
      (8 * (Lam / lam) ^ 2 + 1) * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu
      + 8 * (γ / 2 + 1) ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2) *
        ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu := by
  dsimp only
  have hgC := contDiff_truncPowerG hγ hM; have hgB := nnnorm_deriv_truncPowerG_le hγ hM
  have hwC := contDiff_truncPowerW hγ hM; have hwB := nnnorm_deriv_truncPowerW_le hγ hM
  set w := W1p.contDiffComp (by norm_num) hwC hwB (truncPowerW_zero γ M) u
  set gu := W1p.contDiffComp (by norm_num) hgC hgB (truncPowerG_zero γ M) u
  refine subsolution_caccioppoli_of_profile h ha hb hd hb_bound hd_bound (gu := gu) (w := w)
    (κ := γ / 2 + 1) (by linarith) hu_nonneg hu ?_ ?_ hψ hcpt hts
  · filter_upwards [W1p.value_contDiffComp_ae (by norm_num) hgC hgB (truncPowerG_zero γ M) u]
      with x hx; rw [hx]; exact truncPowerG_nonneg hγ hM _
  · filter_upwards [W1p.value_contDiffComp_ae (by norm_num) hgC hgB (truncPowerG_zero γ M) u,
      W1p.gradient_contDiffComp_ae (by norm_num) hgC hgB (truncPowerG_zero γ M) u,
      W1p.value_contDiffComp_ae (by norm_num) hwC hwB (truncPowerW_zero γ M) u,
      W1p.gradient_contDiffComp_ae (by norm_num) hwC hwB (truncPowerW_zero γ M) u]
      with x hgv hgg hwv hwg hu0
    refine ⟨deriv (truncPowerG γ M) (W1p.value u x), deriv (truncPowerW γ M) (W1p.value u x),
      by rw [hwv]; exact truncPowerW_nonneg hγ hM _,
      by rw [deriv_truncPowerW hγ hM]; positivity, deriv_truncPowerW_sq hγ hM _,
      by rw [hgv, hwv]; exact truncPowerG_le_deriv_truncPowerW_mul_truncPowerW hγ hM hu0,
      by rw [hwv]; exact mul_deriv_truncPowerW_le hγ hM hu0, hgg, hwg⟩

/-- **Base (`γ = 0`) Caccioppoli inequality for nonnegative weak subsolutions with both drifts.**
Testing `driftEnergyForm a b d u (ψ² u) ≤ 0` directly for a nonnegative weak subsolution
`u ∈ H¹(Ω)` yields
`∫_Ω ψ² ‖∇u‖² ≤ (8(Λ/λ)² + 1) ∫_Ω ‖∇ψ‖² u² + 8((β/λ)² + (δ/λ)²) ∫_Ω ψ² u²`. -/
theorem setIntegral_sq_mul_norm_gradient_sq_le_drift_of_nonpos
    (h : TauCeti.PDE.UniformlyEllipticOn ↑Omega a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : AEStronglyMeasurable d (mu.restrict Omega))
    (hb_bound : ∀ x ∈ ↑Omega, ‖b x‖ ≤ beta) (hd_bound : ∀ x ∈ ↑Omega, ‖d x‖ ≤ delta)
    {u : W1p mu Omega 2} (hu_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x)
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        driftEnergyForm a b d u (v : W1p mu Omega 2) ≤ 0)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ↑Omega) :
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu ≤
      (8 * (Lam / lam) ^ 2 + 1) * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2 ∂mu
      + 8 * ((beta / lam) ^ 2 + (delta / lam) ^ 2) *
        ∫ x in Omega, ψ x ^ 2 * W1p.value u x ^ 2 ∂mu := by
  simpa using subsolution_caccioppoli_of_profile h ha hb hd hb_bound hd_bound (gu := u) (w := u)
    (κ := 1) le_rfl hu_nonneg hu hu_nonneg
    (Eventually.of_forall fun x hu0 ↦
      ⟨1, 1, hu0, zero_le_one, by norm_num, by linarith, by linarith,
        (one_smul ℝ _).symm, (one_smul ℝ _).symm⟩)
    hψ hcpt hts

end TruncatedPowers

end EllipticPDE
