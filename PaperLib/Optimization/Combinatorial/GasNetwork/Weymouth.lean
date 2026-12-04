module

public import PaperLib.Analysis.PDE.IsothermalFlow.Basic
public import PaperLib.Analysis.PDE.IsothermalFlow.Compression

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Steady-State Gas Pipeline Weymouth Physics, Binary Blending, and Compression

Domain-agnostic optimization infrastructure, proved under standard Lean axioms, for steady-state
compressible gas blend transport in pipeline networks:

1. **Binary component blending (`blendValue`, `blendSoundSpeedSq`)**: convex mixture rules for
   acoustic wave-speed squared $V(\gamma) = \gamma a_1^2 + (1 - \gamma) a_2^2$, specific heat
   ratios, specific gravities, and calorific values, with bounds and strict monotonicity on
   `[0, 1]`.
2. **Steady-state Weymouth equation (`weymouthPipeCoeff`, `weymouthCircularCoeff`,
   `weymouthFrictionTerm`, `IsWeymouthEdge`, `IsWeymouthFlow`, `weymouthFlowOfPressureSq`)**:
   Darcy–Weisbach squared-pressure drop $p_{\mathrm{from}}^2 - p_{\mathrm{to}}^2 =
   (\lambda L / (D A^2)) V_{\mathrm{eff}} \phi |\phi|$ built on `PaperLib.IsothermalFlow.signedSq`
   and `PaperLib.IsothermalFlow.pipeArea`, unique square-root inversion via
   `PaperLib.IsothermalFlow.signedSqrt`, flow-sign characterizations, blend-induced downstream
   pressure drop, and exact acoustic non-dimensionalization (`isWeymouthFlow_nondim_iff`).
3. **Adiabatic compressor stations (`IsCompressorBoost`, `compressorPower`)**: multiplicative
   squared-pressure boost $p_{\mathrm{to}}^2 = \alpha^2 p_{\mathrm{from}}^2$ and compression power
   $(C T / (G \, m(\kappa))) (\alpha^{m(\kappa)} - 1) |\phi|$ using
   `PaperLib.AdiabaticCompression.isentropicExp`, with positivity, boost-ratio monotonicity, and
   monotone sensitivity to lower specific gravity `G` and higher heat-capacity ratio `κ`.

## Main definitions

- `PaperLib.GasNetwork.blendValue`, `PaperLib.GasNetwork.blendSoundSpeedSq`: linear mixture
  interpolation and effective squared sound speed of a binary gas blend.
- `PaperLib.GasNetwork.weymouthPipeCoeff`, `PaperLib.GasNetwork.weymouthCircularCoeff`,
  `PaperLib.GasNetwork.weymouthFrictionTerm`, `PaperLib.GasNetwork.IsWeymouthEdge`,
  `PaperLib.GasNetwork.IsWeymouthFlow`, `PaperLib.GasNetwork.weymouthFlowOfPressureSq`:
  Weymouth pipe coefficients, friction term, balance predicates, and square-root flow inversion.
- `PaperLib.GasNetwork.IsCompressorBoost`, `PaperLib.GasNetwork.compressorPower`: compressor
  squared-pressure boost relation and steady-state adiabatic compressor shaft power.

## Main results

- `PaperLib.GasNetwork.blendValue_mem_Icc`, `PaperLib.GasNetwork.blendSoundSpeedSq_pos`,
  `PaperLib.GasNetwork.strictMono_blendSoundSpeedSq_of_lt`.
- `PaperLib.GasNetwork.weymouthCircularCoeff_eq`,
  `PaperLib.GasNetwork.weymouthCircularCoeff_pos`,
  `PaperLib.GasNetwork.isWeymouthEdge_iff_eq_weymouthFlowOfPressureSq`,
  `PaperLib.GasNetwork.isWeymouthEdge_pressure_drop_iff`,
  `PaperLib.GasNetwork.isWeymouthEdge_zero_flow_iff`,
  `PaperLib.GasNetwork.isWeymouthEdge_downstream_lt_of_vEff_lt`,
  `PaperLib.GasNetwork.isWeymouthFlow_nondim_iff`.
- `PaperLib.GasNetwork.isCompressorBoost_iff_eq_mul`,
  `PaperLib.GasNetwork.compressorPower_pos`,
  `PaperLib.GasNetwork.strictMonoOn_compressorPower_ratio`,
  `PaperLib.GasNetwork.compressorPower_le_of_gravity_heatRatio`,
  `PaperLib.GasNetwork.compressorPower_lt_of_gravity_heatRatio`.

## References

- D. De Wolf and Y. Smeers, "The Gas Transmission Problem Solved by an Extension of the Simplex
  Algorithm", *Management Science* 46(11) (2000), 1454–1465, doi:10.1287/mnsc.46.11.1454.12087.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002, doi:10.1007/978-1-4757-3532-1.
-/

public section

namespace PaperLib.GasNetwork

open PaperLib Set

/-! ### 1. Binary Mixture Blending Rules -/

section BlendProperties

/-- Linear mixture value `γ * v₁ + (1 - γ) * v₂`, assigning weight `γ` to component `v₁` and
weight `1 - γ` to component `v₂`. -/
@[expose] noncomputable def blendValue (v₁ v₂ γ : ℝ) : ℝ := γ * v₁ + (1 - γ) * v₂

theorem blendValue_def (v₁ v₂ γ : ℝ) :
    blendValue v₁ v₂ γ = γ * v₁ + (1 - γ) * v₂ := rfl

@[simp, grind =]
theorem blendValue_zero (v₁ v₂ : ℝ) : blendValue v₁ v₂ 0 = v₂ := by
  simp [blendValue_def]

@[simp, grind =]
theorem blendValue_one (v₁ v₂ : ℝ) : blendValue v₁ v₂ 1 = v₁ := by
  simp [blendValue_def]

@[simp, grind =]
theorem blendValue_self (v γ : ℝ) : blendValue v v γ = v := by
  rw [blendValue_def]
  ring

/-- Affine expansion `blendValue v₁ v₂ γ = v₂ + γ * (v₁ - v₂)`. -/
theorem blendValue_eq_add_sub (v₁ v₂ γ : ℝ) :
    blendValue v₁ v₂ γ = v₂ + γ * (v₁ - v₂) := by
  rw [blendValue_def]
  ring

/-- Pointwise nonnegativity of `blendValue` on `γ ∈ [0, 1]` when `0 ≤ v₁` and `0 ≤ v₂`. -/
theorem blendValue_nonneg {v₁ v₂ γ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : 0 ≤ blendValue v₁ v₂ γ := by
  rw [blendValue_def]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  exact add_nonneg (mul_nonneg hγ₀ hv₁) (mul_nonneg h1γ hv₂)

/-- Strict positivity of `blendValue` on `γ ∈ [0, 1]` when `0 < v₁` and `0 < v₂`. -/
theorem blendValue_pos {v₁ v₂ γ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : 0 < blendValue v₁ v₂ γ := by
  rw [blendValue_def]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  rcases hγ₀.eq_or_lt with rfl | hpos
  · simp [hv₂]
  · have h1 : 0 < γ * v₁ := mul_pos hpos hv₁
    have h2 : 0 ≤ (1 - γ) * v₂ := mul_nonneg h1γ hv₂.le
    linarith

/-- Convex-combination enclosure `blendValue v₁ v₂ γ ∈ [min v₁ v₂, max v₁ v₂]` for
`γ ∈ [0, 1]`. -/
theorem blendValue_mem_Icc {v₁ v₂ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    blendValue v₁ v₂ γ ∈ Icc (min v₁ v₂) (max v₁ v₂) := by
  rw [blendValue_def, mem_Icc]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  have hlo₁ : min v₁ v₂ ≤ v₁ := min_le_left v₁ v₂
  have hlo₂ : min v₁ v₂ ≤ v₂ := min_le_right v₁ v₂
  have hhi₁ : v₁ ≤ max v₁ v₂ := le_max_left v₁ v₂
  have hhi₂ : v₂ ≤ max v₁ v₂ := le_max_right v₁ v₂
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlo₁ hγ₀, mul_le_mul_of_nonneg_left hlo₂ h1γ]
  · linarith [mul_le_mul_of_nonneg_left hhi₁ hγ₀, mul_le_mul_of_nonneg_left hhi₂ h1γ]

/-- When `v₂ < v₁`, `blendValue v₁ v₂` is strictly increasing on `ℝ`. -/
theorem strictMono_blendValue_of_lt {v₁ v₂ : ℝ} (hlt : v₂ < v₁) :
    StrictMono (blendValue v₁ v₂) := by
  intro γ₁ γ₂ hγ
  rw [blendValue_eq_add_sub, blendValue_eq_add_sub]
  linarith [mul_lt_mul_of_pos_right hγ (sub_pos.mpr hlt)]

/-- When `v₁ < v₂`, `blendValue v₁ v₂` is strictly decreasing on `ℝ`. -/
theorem strictAnti_blendValue_of_lt {v₁ v₂ : ℝ} (hlt : v₁ < v₂) :
    StrictAnti (blendValue v₁ v₂) := by
  intro γ₁ γ₂ hγ
  rw [blendValue_eq_add_sub, blendValue_eq_add_sub]
  have hneg : v₁ - v₂ < 0 := sub_neg.mpr hlt
  linarith [mul_lt_mul_of_neg_right hγ hneg]

/-- Squared sound speed `V(γ) = γ * a₁ ^ 2 + (1 - γ) * a₂ ^ 2` of a binary gas blend with
constituent sound speeds `a₁` (at `γ = 1`) and `a₂` (at `γ = 0`). -/
@[expose] noncomputable def blendSoundSpeedSq (a₁ a₂ γ : ℝ) : ℝ := blendValue (a₁ ^ 2) (a₂ ^ 2) γ

theorem blendSoundSpeedSq_def (a₁ a₂ γ : ℝ) :
    blendSoundSpeedSq a₁ a₂ γ = γ * a₁ ^ 2 + (1 - γ) * a₂ ^ 2 := rfl

@[simp, grind =]
theorem blendSoundSpeedSq_zero (a₁ a₂ : ℝ) : blendSoundSpeedSq a₁ a₂ 0 = a₂ ^ 2 := by
  simp [blendSoundSpeedSq]

@[simp, grind =]
theorem blendSoundSpeedSq_one (a₁ a₂ : ℝ) : blendSoundSpeedSq a₁ a₂ 1 = a₁ ^ 2 := by
  simp [blendSoundSpeedSq]

@[simp, grind =]
theorem blendSoundSpeedSq_self (a γ : ℝ) : blendSoundSpeedSq a a γ = a ^ 2 := by
  simp [blendSoundSpeedSq]

/-- Strict positivity of `blendSoundSpeedSq` for `γ ∈ [0, 1]` and nonzero constituent sound
speeds. -/
theorem blendSoundSpeedSq_pos {a₁ a₂ γ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : 0 < blendSoundSpeedSq a₁ a₂ γ :=
  blendValue_pos (sq_pos_of_ne_zero ha₁) (sq_pos_of_ne_zero ha₂) hγ₀ hγ₁

/-- Enclosure `a₂ ^ 2 ≤ blendSoundSpeedSq a₁ a₂ γ ≤ a₁ ^ 2` when `a₂ ^ 2 ≤ a₁ ^ 2` and
`γ ∈ [0, 1]`. -/
theorem blendSoundSpeedSq_mem_Icc {a₁ a₂ γ : ℝ} (ha : a₂ ^ 2 ≤ a₁ ^ 2)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    blendSoundSpeedSq a₁ a₂ γ ∈ Icc (a₂ ^ 2) (a₁ ^ 2) := by
  have h := blendValue_mem_Icc (v₁ := a₁ ^ 2) (v₂ := a₂ ^ 2) hγ₀ hγ₁
  rwa [min_eq_right ha, max_eq_left ha] at h

/-- When `a₂ ^ 2 < a₁ ^ 2`, `blendSoundSpeedSq a₁ a₂` is strictly increasing in `γ`. -/
theorem strictMono_blendSoundSpeedSq_of_lt {a₁ a₂ : ℝ} (ha : a₂ ^ 2 < a₁ ^ 2) :
    StrictMono (blendSoundSpeedSq a₁ a₂) :=
  strictMono_blendValue_of_lt ha

end BlendProperties

/-! ### 2. Steady-State Weymouth Equation and Non-Dimensionalization -/

section WeymouthEquation

/-- Geometric-frictional Weymouth pipe coefficient `λ * L / (D * A ^ 2)`. -/
@[expose] noncomputable def weymouthPipeCoeff (lam L D A : ℝ) : ℝ := lam * L / (D * A ^ 2)

theorem weymouthPipeCoeff_def (lam L D A : ℝ) :
    weymouthPipeCoeff lam L D A = lam * L / (D * A ^ 2) := rfl

/-- Positivity of `weymouthPipeCoeff` for `λ, L, D > 0` and `A ≠ 0`. -/
theorem weymouthPipeCoeff_pos {lam L D A : ℝ} (hlam : 0 < lam) (hL : 0 < L)
    (hD : 0 < D) (hA : A ≠ 0) : 0 < weymouthPipeCoeff lam L D A := by
  rw [weymouthPipeCoeff_def]
  positivity

/-- Nonnegativity of `weymouthPipeCoeff` for `0 ≤ λ, L` and `0 ≤ D`. -/
theorem weymouthPipeCoeff_nonneg {lam L D A : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 ≤ weymouthPipeCoeff lam L D A := by
  rw [weymouthPipeCoeff_def]
  positivity

/-- Circular cross-section specialization of `weymouthPipeCoeff` using
`IsothermalFlow.pipeArea D`. -/
@[expose] noncomputable def weymouthCircularCoeff (lam L D : ℝ) : ℝ :=
  weymouthPipeCoeff lam L D (IsothermalFlow.pipeArea D)

theorem weymouthCircularCoeff_def (lam L D : ℝ) :
    weymouthCircularCoeff lam L D = weymouthPipeCoeff lam L D (IsothermalFlow.pipeArea D) := rfl

/-- Explicit fifth-power diameter formula `16 * λ * L / (π ^ 2 * D ^ 5)` for a circular pipe. -/
theorem weymouthCircularCoeff_eq (lam L D : ℝ) :
    weymouthCircularCoeff lam L D = 16 * lam * L / (Real.pi ^ 2 * D ^ 5) := by
  rw [weymouthCircularCoeff_def, weymouthPipeCoeff_def, IsothermalFlow.pipeArea_def]
  ring

/-- Positivity of `weymouthCircularCoeff` for `λ, L, D > 0`. -/
theorem weymouthCircularCoeff_pos {lam L D : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hD : 0 < D) :
    0 < weymouthCircularCoeff lam L D :=
  weymouthPipeCoeff_pos hlam hL hD (IsothermalFlow.pipeArea_pos hD.ne').ne'

/-- Signed Weymouth friction drop term `coeff * vEff * (ϕ * |ϕ|)`. -/
@[expose] noncomputable def weymouthFrictionTerm (coeff vEff ϕ : ℝ) : ℝ :=
  coeff * vEff * IsothermalFlow.signedSq ϕ

theorem weymouthFrictionTerm_def (coeff vEff ϕ : ℝ) :
    weymouthFrictionTerm coeff vEff ϕ = coeff * vEff * IsothermalFlow.signedSq ϕ := rfl

@[simp, grind =]
theorem weymouthFrictionTerm_zero (coeff vEff : ℝ) :
    weymouthFrictionTerm coeff vEff 0 = 0 := by
  simp [weymouthFrictionTerm_def]

@[simp, grind =]
theorem weymouthFrictionTerm_zero_coeff (vEff ϕ : ℝ) :
    weymouthFrictionTerm 0 vEff ϕ = 0 := by
  simp [weymouthFrictionTerm_def]

@[simp, grind =]
theorem weymouthFrictionTerm_zero_vel (coeff ϕ : ℝ) :
    weymouthFrictionTerm coeff 0 ϕ = 0 := by
  simp [weymouthFrictionTerm_def]

@[simp, grind =]
theorem weymouthFrictionTerm_neg (coeff vEff ϕ : ℝ) :
    weymouthFrictionTerm coeff vEff (-ϕ) = -weymouthFrictionTerm coeff vEff ϕ := by
  simp [weymouthFrictionTerm_def]

/-- Scaling mass flow by `c ≥ 0` scales `weymouthFrictionTerm` by `c ^ 2`. -/
theorem weymouthFrictionTerm_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (coeff vEff ϕ : ℝ) :
    weymouthFrictionTerm coeff vEff (c * ϕ) = c ^ 2 * weymouthFrictionTerm coeff vEff ϕ := by
  rw [weymouthFrictionTerm_def, weymouthFrictionTerm_def, IsothermalFlow.signedSq_mul_nonneg hc]
  ring

/-- Positivity characterization of `weymouthFrictionTerm` for `coeff > 0` and `vEff > 0`. -/
theorem weymouthFrictionTerm_pos_iff {coeff vEff ϕ : ℝ} (hc : 0 < coeff) (hv : 0 < vEff) :
    0 < weymouthFrictionTerm coeff vEff ϕ ↔ 0 < ϕ := by
  rw [weymouthFrictionTerm_def, mul_pos_iff_of_pos_left (mul_pos hc hv),
    IsothermalFlow.signedSq_pos_iff]

/-- `weymouthFrictionTerm coeff vEff` is strictly increasing in mass flow `ϕ` when `coeff > 0`
and `vEff > 0`. -/
theorem weymouthFrictionTerm_strictMono_flow {coeff vEff : ℝ} (hc : 0 < coeff) (hv : 0 < vEff) :
    StrictMono (weymouthFrictionTerm coeff vEff) := fun _ _ hϕ ↦
  mul_lt_mul_of_pos_left (IsothermalFlow.strictMono_signedSq hϕ) (mul_pos hc hv)

/-- `weymouthFrictionTerm` is strictly increasing in effective squared sound speed `vEff` for
positive `coeff` and positive forward flow `ϕ > 0`. -/
theorem weymouthFrictionTerm_strictMono_vEff {coeff ϕ : ℝ} (hc : 0 < coeff) (hϕ : 0 < ϕ) :
    StrictMono (fun vEff ↦ weymouthFrictionTerm coeff vEff ϕ) := by
  intro v₁ v₂ hv
  dsimp only
  rw [weymouthFrictionTerm_def, weymouthFrictionTerm_def]
  have hsq : 0 < IsothermalFlow.signedSq ϕ := (IsothermalFlow.signedSq_pos_iff ϕ).mpr hϕ
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hv hc) hsq

/-- Steady-state Weymouth pipe balance `pFrom ^ 2 - pTo ^ 2 = coeff * vEff * (ϕ * |ϕ|)`. -/
@[expose] def IsWeymouthEdge (pFrom pTo coeff vEff ϕ : ℝ) : Prop :=
  pFrom ^ 2 - pTo ^ 2 = weymouthFrictionTerm coeff vEff ϕ

theorem isWeymouthEdge_def (pFrom pTo coeff vEff ϕ : ℝ) :
    IsWeymouthEdge pFrom pTo coeff vEff ϕ =
      (pFrom ^ 2 - pTo ^ 2 = weymouthFrictionTerm coeff vEff ϕ) := rfl

@[grind =]
theorem isWeymouthEdge_iff (pFrom pTo coeff vEff ϕ : ℝ) :
    IsWeymouthEdge pFrom pTo coeff vEff ϕ ↔
      pFrom ^ 2 - pTo ^ 2 = weymouthFrictionTerm coeff vEff ϕ := Iff.rfl

/-- Geometric Weymouth flow relation `p₁ ^ 2 - p₂ ^ 2 = (λ L / (D A ^ 2)) * vEff * ϕ * |ϕ|`. -/
@[expose] def IsWeymouthFlow (p₁ p₂ lam L D A vEff ϕ : ℝ) : Prop :=
  IsWeymouthEdge p₁ p₂ (weymouthPipeCoeff lam L D A) vEff ϕ

theorem isWeymouthFlow_def (p₁ p₂ lam L D A vEff ϕ : ℝ) :
    IsWeymouthFlow p₁ p₂ lam L D A vEff ϕ =
      IsWeymouthEdge p₁ p₂ (weymouthPipeCoeff lam L D A) vEff ϕ := rfl

@[grind =]
theorem isWeymouthFlow_iff (p₁ p₂ lam L D A vEff ϕ : ℝ) :
    IsWeymouthFlow p₁ p₂ lam L D A vEff ϕ ↔
      p₁ ^ 2 - p₂ ^ 2 = weymouthFrictionTerm (weymouthPipeCoeff lam L D A) vEff ϕ := Iff.rfl

/-- Explicit mass flow rate inverted from endpoint pressures `(p₁, p₂)`, pipe coefficient `coeff`,
and effective squared sound speed `vEff`. -/
@[expose] noncomputable def weymouthFlowOfPressureSq (coeff vEff p₁ p₂ : ℝ) : ℝ :=
  IsothermalFlow.signedSqrt ((p₁ ^ 2 - p₂ ^ 2) / (coeff * vEff))

theorem weymouthFlowOfPressureSq_def (coeff vEff p₁ p₂ : ℝ) :
    weymouthFlowOfPressureSq coeff vEff p₁ p₂ =
      IsothermalFlow.signedSqrt ((p₁ ^ 2 - p₂ ^ 2) / (coeff * vEff)) := rfl

@[simp, grind =]
theorem weymouthFlowOfPressureSq_self (coeff vEff p : ℝ) :
    weymouthFlowOfPressureSq coeff vEff p p = 0 := by
  simp [weymouthFlowOfPressureSq_def]

/-- Reversing endpoint pressures negates `weymouthFlowOfPressureSq`. -/
theorem weymouthFlowOfPressureSq_swap (coeff vEff p₁ p₂ : ℝ) :
    weymouthFlowOfPressureSq coeff vEff p₂ p₁ = -weymouthFlowOfPressureSq coeff vEff p₁ p₂ := by
  rw [weymouthFlowOfPressureSq_def, weymouthFlowOfPressureSq_def,
    ← IsothermalFlow.signedSqrt_neg]
  congr 1
  ring

/-- Unique flow inversion: for `coeff ≠ 0` and `vEff ≠ 0`, `IsWeymouthEdge` holds iff
`ϕ = weymouthFlowOfPressureSq coeff vEff pFrom pTo`. -/
theorem isWeymouthEdge_iff_eq_weymouthFlowOfPressureSq {pFrom pTo coeff vEff ϕ : ℝ}
    (hc : coeff ≠ 0) (hv : vEff ≠ 0) :
    IsWeymouthEdge pFrom pTo coeff vEff ϕ ↔
      ϕ = weymouthFlowOfPressureSq coeff vEff pFrom pTo := by
  have hcv : coeff * vEff ≠ 0 := mul_ne_zero hc hv
  rw [isWeymouthEdge_iff, weymouthFrictionTerm_def, weymouthFlowOfPressureSq_def]
  constructor
  · intro h
    have hdiv : (pFrom ^ 2 - pTo ^ 2) / (coeff * vEff) = IsothermalFlow.signedSq ϕ := by
      rw [h, mul_div_cancel_left₀ _ hcv]
    rw [hdiv, IsothermalFlow.signedSqrt_signedSq]
  · intro h
    rw [h, IsothermalFlow.signedSq_signedSqrt, mul_div_cancel₀ _ hcv]

/-- Flow-direction pressure-drop criterion: for `coeff > 0`, `vEff > 0`, and nonnegative pressures
`pFrom, pTo ≥ 0` satisfying `IsWeymouthEdge`, forward flow `0 < ϕ` holds iff `pTo < pFrom`. -/
theorem isWeymouthEdge_pressure_drop_iff {pFrom pTo coeff vEff ϕ : ℝ}
    (hwe : IsWeymouthEdge pFrom pTo coeff vEff ϕ) (hc : 0 < coeff) (hv : 0 < vEff)
    (hp₁ : 0 ≤ pFrom) (hp₂ : 0 ≤ pTo) :
    0 < ϕ ↔ pTo < pFrom := by
  rw [← weymouthFrictionTerm_pos_iff hc hv, ← (isWeymouthEdge_iff _ _ _ _ _).mp hwe, sub_pos]
  exact ⟨fun hsq ↦ by nlinarith, fun hlt ↦ sq_lt_sq' (by linarith) hlt⟩

/-- Zero-flow pressure equality: for `coeff > 0`, `vEff > 0`, and nonnegative pressures
`pFrom, pTo ≥ 0` satisfying `IsWeymouthEdge`, `ϕ = 0` iff `pFrom = pTo`. -/
theorem isWeymouthEdge_zero_flow_iff {pFrom pTo coeff vEff ϕ : ℝ}
    (hwe : IsWeymouthEdge pFrom pTo coeff vEff ϕ) (hc : 0 < coeff) (hv : 0 < vEff)
    (hp₁ : 0 ≤ pFrom) (hp₂ : 0 ≤ pTo) :
    ϕ = 0 ↔ pFrom = pTo := by
  rw [isWeymouthEdge_iff, weymouthFrictionTerm_def] at hwe
  constructor
  · intro hϕ
    subst hϕ
    simp only [IsothermalFlow.signedSq_zero, mul_zero, sub_eq_zero] at hwe
    nlinarith
  · intro hp
    subst hp
    simp only [sub_self, zero_eq_mul, mul_eq_zero, hc.ne', hv.ne', false_or,
      IsothermalFlow.signedSq_eq_zero_iff] at hwe
    exact hwe

/-- Higher squared sound speed `vEff₁ < vEff₂` at fixed upstream pressure `pFrom` and positive
forward flow `0 < ϕ` forces strictly lower downstream pressure `pTo₂ < pTo₁`. -/
theorem isWeymouthEdge_downstream_lt_of_vEff_lt {pFrom pTo₁ pTo₂ coeff vEff₁ vEff₂ ϕ : ℝ}
    (h₁ : IsWeymouthEdge pFrom pTo₁ coeff vEff₁ ϕ)
    (h₂ : IsWeymouthEdge pFrom pTo₂ coeff vEff₂ ϕ)
    (hc : 0 < coeff) (hϕ : 0 < ϕ) (hp₂ : 0 ≤ pTo₂) (hp₁ : 0 ≤ pTo₁)
    (hv : vEff₁ < vEff₂) : pTo₂ < pTo₁ := by
  have hdrop : weymouthFrictionTerm coeff vEff₁ ϕ < weymouthFrictionTerm coeff vEff₂ ϕ :=
    weymouthFrictionTerm_strictMono_vEff hc hϕ hv
  have hsq : pTo₂ ^ 2 < pTo₁ ^ 2 := by
    linarith [(isWeymouthEdge_iff _ _ _ _ _).mp h₁, (isWeymouthEdge_iff _ _ _ _ _).mp h₂]
  nlinarith

/-- Non-dimensional scaling identity for `weymouthFrictionTerm`: under `ρ₀ = P₀ / a₀ ^ 2` and
`ϕ₀ = ρ₀ * u₀ * A₀`, dimensional friction drop factors as `P₀ ^ 2` times the dimensionless drop. -/
theorem weymouthFrictionTerm_nondim {P₀ l₀ d₀ A₀ a₀ u₀ : ℝ}
    (hd₀ : 0 < d₀) (hA₀ : 0 < A₀) (ha₀ : 0 < a₀) (hu₀ : 0 ≤ u₀)
    (hρ₀ : 0 ≤ P₀) (lam lBar dBar aBar vBar phiBar : ℝ) :
    weymouthFrictionTerm (weymouthPipeCoeff lam (l₀ * lBar) (d₀ * dBar) (A₀ * aBar))
      (a₀ ^ 2 * vBar) (IsothermalFlow.refDensity P₀ a₀ * u₀ * A₀ * phiBar) =
      P₀ ^ 2 * (weymouthPipeCoeff lam lBar dBar aBar * vBar * IsothermalFlow.signedSq phiBar *
        ((l₀ / d₀) * (u₀ ^ 2 / a₀ ^ 2))) := by
  have hϕ₀ : 0 ≤ IsothermalFlow.refDensity P₀ a₀ * u₀ * A₀ := by
    rw [IsothermalFlow.refDensity_def]
    positivity
  rw [weymouthFrictionTerm_def, weymouthPipeCoeff_def, weymouthPipeCoeff_def,
    IsothermalFlow.signedSq_mul_nonneg hϕ₀, IsothermalFlow.refDensity_def]
  field_simp [hd₀.ne', hA₀.ne', ha₀.ne']

/-- Exact equivalence between the dimensional Weymouth pipe relation and its non-dimensionalized
form when `L = l₀ * lBar`, `D = l₀ * dBar` (shared length scale `l₀`), `A = A₀ * aBar`,
`vEff = a₀ ^ 2 * vBar`, `P = P₀ * pBar`, `ϕ = (P₀ / a₀ ^ 2) * u₀ * A₀ * phiBar`. -/
theorem isWeymouthFlow_nondim_iff {P₀ l₀ A₀ a₀ u₀ : ℝ}
    (hP₀ : 0 < P₀) (hl₀ : 0 < l₀) (hA₀ : 0 < A₀) (ha₀ : 0 < a₀) (hu₀ : 0 < u₀)
    (pBar₁ pBar₂ lam lBar dBar aBar vBar phiBar : ℝ) :
    IsWeymouthFlow (P₀ * pBar₁) (P₀ * pBar₂) lam (l₀ * lBar) (l₀ * dBar) (A₀ * aBar)
      (a₀ ^ 2 * vBar) (IsothermalFlow.refDensity P₀ a₀ * u₀ * A₀ * phiBar) ↔
      pBar₁ ^ 2 - pBar₂ ^ 2 =
        weymouthFrictionTerm (weymouthPipeCoeff lam lBar dBar aBar) vBar phiBar *
          (u₀ ^ 2 / a₀ ^ 2) := by
  rw [isWeymouthFlow_iff, weymouthFrictionTerm_nondim hl₀ hA₀ ha₀ hu₀.le hP₀.le
    lam lBar dBar aBar vBar phiBar, weymouthFrictionTerm_def]
  have hP0sq : P₀ ^ 2 ≠ 0 := pow_ne_zero 2 hP₀.ne'
  have hl_div : l₀ / l₀ = 1 := div_self hl₀.ne'
  have hleft : (P₀ * pBar₁) ^ 2 - (P₀ * pBar₂) ^ 2 = P₀ ^ 2 * (pBar₁ ^ 2 - pBar₂ ^ 2) := by ring
  rw [hleft, hl_div, one_mul, mul_right_inj' hP0sq]

end WeymouthEquation

/-! ### 3. Compressor Pressure Boost and Adiabatic Compression Power -/

section CompressorStation

/-- Squared-pressure boost relation `pTo ^ 2 = α ^ 2 * pFrom ^ 2` across a compressor station. -/
@[expose] def IsCompressorBoost (pFrom pTo α : ℝ) : Prop :=
  pTo ^ 2 = α ^ 2 * pFrom ^ 2

theorem isCompressorBoost_def (pFrom pTo α : ℝ) :
    IsCompressorBoost pFrom pTo α = (pTo ^ 2 = α ^ 2 * pFrom ^ 2) := rfl

@[grind =]
theorem isCompressorBoost_iff (pFrom pTo α : ℝ) :
    IsCompressorBoost pFrom pTo α ↔ pTo ^ 2 = α ^ 2 * pFrom ^ 2 := Iff.rfl

/-- For nonnegative pressures and boost ratio `α ≥ 0`, `IsCompressorBoost` is equivalent to the
linear boost equation `pTo = α * pFrom`. -/
theorem isCompressorBoost_iff_eq_mul {pFrom pTo α : ℝ} (hp₁ : 0 ≤ pFrom) (hp₂ : 0 ≤ pTo)
    (hα : 0 ≤ α) : IsCompressorBoost pFrom pTo α ↔ pTo = α * pFrom := by
  rw [isCompressorBoost_iff]
  constructor
  · intro h
    nlinarith [mul_nonneg hα hp₁]
  · intro h
    rw [h]
    ring

/-- Under `1 ≤ α` and nonnegative pressures, compressor discharge pressure satisfies
`pFrom ≤ pTo`. -/
theorem IsCompressorBoost.le_to {pFrom pTo α : ℝ} (h : IsCompressorBoost pFrom pTo α)
    (hα : 1 ≤ α) (hp₁ : 0 ≤ pFrom) (hp₂ : 0 ≤ pTo) : pFrom ≤ pTo := by
  have hmul := (isCompressorBoost_iff_eq_mul hp₁ hp₂ (by linarith)).mp h
  rw [hmul]
  exact le_mul_of_one_le_left hp₁ hα

/-- Under strict boost `1 < α` and `0 < pFrom`, discharge pressure strictly exceeds suction
pressure (`pFrom < pTo`). -/
theorem IsCompressorBoost.lt_to {pFrom pTo α : ℝ} (h : IsCompressorBoost pFrom pTo α)
    (hα : 1 < α) (hp₁ : 0 < pFrom) (hp₂ : 0 ≤ pTo) : pFrom < pTo := by
  have hmul := (isCompressorBoost_iff_eq_mul hp₁.le hp₂ (by linarith)).mp h
  rw [hmul]
  exact lt_mul_of_one_lt_left hp₁ hα

/-- Steady-state adiabatic compressor shaft power
`(C * T / (G * m(κ))) * (α ^ m(κ) - 1) * |ϕ|`, where `m(κ) = (κ - 1) / κ` is
`AdiabaticCompression.isentropicExp κ`. -/
@[expose] noncomputable def compressorPower (C κ G T α ϕ : ℝ) : ℝ :=
  (C * T / (G * AdiabaticCompression.isentropicExp κ)) *
    (α ^ AdiabaticCompression.isentropicExp κ - 1) * |ϕ|

theorem compressorPower_def (C κ G T α ϕ : ℝ) :
    compressorPower C κ G T α ϕ =
      (C * T / (G * AdiabaticCompression.isentropicExp κ)) *
        (α ^ AdiabaticCompression.isentropicExp κ - 1) * |ϕ| := rfl

@[simp, grind =]
theorem compressorPower_one (C κ G T ϕ : ℝ) : compressorPower C κ G T 1 ϕ = 0 := by
  simp [compressorPower_def]

@[simp, grind =]
theorem compressorPower_zero_flow (C κ G T α : ℝ) : compressorPower C κ G T α 0 = 0 := by
  simp [compressorPower_def]

@[simp, grind =]
theorem compressorPower_zero_temp (C κ G α ϕ : ℝ) : compressorPower C κ G 0 α ϕ = 0 := by
  simp [compressorPower_def]

@[simp, grind =]
theorem compressorPower_zero_const (κ G T α ϕ : ℝ) : compressorPower 0 κ G T α ϕ = 0 := by
  simp [compressorPower_def]

@[simp, grind =]
theorem compressorPower_neg_flow (C κ G T α ϕ : ℝ) :
    compressorPower C κ G T α (-ϕ) = compressorPower C κ G T α ϕ := by
  simp [compressorPower_def]

/-- Nonnegativity of `compressorPower` for `C ≥ 0`, `κ > 1`, `G > 0`, `T ≥ 0`, `α ≥ 1`. -/
theorem compressorPower_nonneg {C κ G T α ϕ : ℝ} (hC : 0 ≤ C) (hκ : 1 < κ)
    (hG : 0 < G) (hT : 0 ≤ T) (hα : 1 ≤ α) :
    0 ≤ compressorPower C κ G T α ϕ := by
  rw [compressorPower_def]
  have hm : 0 ≤ AdiabaticCompression.isentropicExp κ :=
    (AdiabaticCompression.isentropicExp_pos hκ).le
  have hpow : 0 ≤ α ^ AdiabaticCompression.isentropicExp κ - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow hα hm)
  positivity

/-- Strict positivity of `compressorPower` for `C > 0`, `κ > 1`, `G > 0`, `T > 0`, `α > 1`,
and `ϕ ≠ 0`. -/
theorem compressorPower_pos {C κ G T α ϕ : ℝ} (hC : 0 < C) (hκ : 1 < κ)
    (hG : 0 < G) (hT : 0 < T) (hα : 1 < α) (hϕ : ϕ ≠ 0) :
    0 < compressorPower C κ G T α ϕ := by
  rw [compressorPower_def]
  have hm : 0 < AdiabaticCompression.isentropicExp κ :=
    AdiabaticCompression.isentropicExp_pos hκ
  have hpow : 0 < α ^ AdiabaticCompression.isentropicExp κ - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hα hm)
  have hcoeff : 0 < C * T / (G * AdiabaticCompression.isentropicExp κ) := by positivity
  have habs : 0 < |ϕ| := abs_pos.mpr hϕ
  exact mul_pos (mul_pos hcoeff hpow) habs

/-- `compressorPower` is strictly increasing in boost ratio `α` on `[1, ∞)` when `C, T, G > 0`,
`κ > 1`, and `ϕ ≠ 0`. -/
theorem strictMonoOn_compressorPower_ratio {C κ G T ϕ : ℝ} (hC : 0 < C) (hκ : 1 < κ)
    (hG : 0 < G) (hT : 0 < T) (hϕ : ϕ ≠ 0) :
    StrictMonoOn (fun α ↦ compressorPower C κ G T α ϕ) (Ici 1) := by
  intro α₁ hα₁ α₂ _ hlt
  dsimp only
  rw [compressorPower_def, compressorPower_def]
  have hm : 0 < AdiabaticCompression.isentropicExp κ :=
    AdiabaticCompression.isentropicExp_pos hκ
  have hrpow : α₁ ^ AdiabaticCompression.isentropicExp κ - 1 <
      α₂ ^ AdiabaticCompression.isentropicExp κ - 1 :=
    sub_lt_sub_right (Real.rpow_lt_rpow (by linarith [mem_Ici.mp hα₁]) hlt hm) 1
  have hcoeff : 0 < C * T / (G * AdiabaticCompression.isentropicExp κ) := by positivity
  have habs : 0 < |ϕ| := abs_pos.mpr hϕ
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrpow hcoeff) habs

private lemma rpow_sub_one_div_le_of_le {α m₁ m₂ : ℝ} (hα : 1 ≤ α) (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂) :
    (α ^ m₁ - 1) / m₁ ≤ (α ^ m₂ - 1) / m₂ := by
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hm
  have hα_pos : 0 < α := by linarith
  have hlog : 0 ≤ Real.log α := Real.log_nonneg hα
  have hr1 : (α ^ m₁ - 1) / m₁ =
      Real.log α * IsothermalFlow.expRelSlope (Real.log α * m₁) := by
    rw [Real.rpow_def_of_pos hα_pos, ← IsothermalFlow.mul_expRelSlope, mul_comm (Real.log α) m₁]
    field_simp [hm₁.ne']
  have hr2 : (α ^ m₂ - 1) / m₂ =
      Real.log α * IsothermalFlow.expRelSlope (Real.log α * m₂) := by
    rw [Real.rpow_def_of_pos hα_pos, ← IsothermalFlow.mul_expRelSlope, mul_comm (Real.log α) m₂]
    field_simp [hm₂.ne']
  rw [hr1, hr2]
  exact mul_le_mul_of_nonneg_left
    (IsothermalFlow.strictMono_expRelSlope.monotone (mul_le_mul_of_nonneg_left hm hlog)) hlog

/-- Monotone gas-property comparison: lowering specific gravity (`0 < G₂ ≤ G₁`) and raising
heat-capacity ratio (`1 < κ₁ ≤ κ₂`) increases `compressorPower` for fixed `α ≥ 1`, `C, T ≥ 0`. -/
theorem compressorPower_le_of_gravity_heatRatio {C κ₁ κ₂ G₁ G₂ T α ϕ : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hG₂ : 0 < G₂) (hG : G₂ ≤ G₁)
    (hκ₁ : 1 < κ₁) (hκ : κ₁ ≤ κ₂) (hα : 1 ≤ α) :
    compressorPower C κ₁ G₁ T α ϕ ≤ compressorPower C κ₂ G₂ T α ϕ := by
  rw [compressorPower_def, compressorPower_def]
  set m₁ := AdiabaticCompression.isentropicExp κ₁
  set m₂ := AdiabaticCompression.isentropicExp κ₂
  have hm_mono : m₁ ≤ m₂ :=
    AdiabaticCompression.strictMonoOn_isentropicExp_Ioi.monotoneOn
      (by linarith : (0 : ℝ) < κ₁) (by linarith : (0 : ℝ) < κ₂) hκ
  have hm₁ : 0 < m₁ := AdiabaticCompression.isentropicExp_pos hκ₁
  have hrewrite : ∀ G m, (C * T / (G * m)) * (α ^ m - 1) * |ϕ| =
      (C * T / G) * ((α ^ m - 1) / m) * |ϕ| := fun G m ↦ by ring
  rw [hrewrite G₁ m₁, hrewrite G₂ m₂]
  have hG_le : C * T / G₁ ≤ C * T / G₂ :=
    div_le_div_of_nonneg_left (mul_nonneg hC hT) hG₂ hG
  have hr_le : (α ^ m₁ - 1) / m₁ ≤ (α ^ m₂ - 1) / m₂ :=
    rpow_sub_one_div_le_of_le hα hm₁ hm_mono
  have hr1_nonneg : 0 ≤ (α ^ m₁ - 1) / m₁ :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hα hm₁.le)) hm₁.le
  have hCG₂_nonneg : 0 ≤ C * T / G₂ := div_nonneg (mul_nonneg hC hT) hG₂.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul hG_le hr_le hr1_nonneg hCG₂_nonneg) (abs_nonneg ϕ)

/-- Strict gas-property comparison: when `C, T > 0`, `1 < α`, `ϕ ≠ 0`, `0 < G₂ < G₁`, and
`1 < κ₁ ≤ κ₂`, compression power is strictly higher for the lighter/higher-`κ` gas. -/
theorem compressorPower_lt_of_gravity_heatRatio {C κ₁ κ₂ G₁ G₂ T α ϕ : ℝ}
    (hC : 0 < C) (hT : 0 < T) (hG₂ : 0 < G₂) (hG : G₂ < G₁)
    (hκ₁ : 1 < κ₁) (hκ : κ₁ ≤ κ₂) (hα : 1 < α) (hϕ : ϕ ≠ 0) :
    compressorPower C κ₁ G₁ T α ϕ < compressorPower C κ₂ G₂ T α ϕ := by
  rw [compressorPower_def, compressorPower_def]
  set m₁ := AdiabaticCompression.isentropicExp κ₁
  set m₂ := AdiabaticCompression.isentropicExp κ₂
  have hm_mono : m₁ ≤ m₂ :=
    AdiabaticCompression.strictMonoOn_isentropicExp_Ioi.monotoneOn
      (by linarith : (0 : ℝ) < κ₁) (by linarith : (0 : ℝ) < κ₂) hκ
  have hm₁ : 0 < m₁ := AdiabaticCompression.isentropicExp_pos hκ₁
  have hrewrite : ∀ G m, (C * T / (G * m)) * (α ^ m - 1) * |ϕ| =
      (C * T / G) * ((α ^ m - 1) / m) * |ϕ| := fun G m ↦ by ring
  rw [hrewrite G₁ m₁, hrewrite G₂ m₂]
  have hG_lt : C * T / G₁ < C * T / G₂ :=
    div_lt_div_of_pos_left (mul_pos hC hT) hG₂ hG
  have hr_le : (α ^ m₁ - 1) / m₁ ≤ (α ^ m₂ - 1) / m₂ :=
    rpow_sub_one_div_le_of_le hα.le hm₁ hm_mono
  have hr1_pos : 0 < (α ^ m₁ - 1) / m₁ :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow hα hm₁)) hm₁
  have hCG₂_nonneg : 0 ≤ C * T / G₂ := (div_pos (mul_pos hC hT) hG₂).le
  have hmul_lt : (C * T / G₁) * ((α ^ m₁ - 1) / m₁) < (C * T / G₂) * ((α ^ m₂ - 1) / m₂) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hG_lt hr1_pos)
      (mul_le_mul_of_nonneg_left hr_le hCG₂_nonneg)
  exact mul_lt_mul_of_pos_right hmul_lt (abs_pos.mpr hϕ)

end CompressorStation

section Witnesses

-- Positive forward-flow witness for `IsWeymouthFlow`.
example :
    ∃ p₁ p₂ lam L D A vEff ϕ : ℝ,
      0 < p₂ ∧ p₂ < p₁ ∧ 0 < lam ∧ 0 < L ∧ 0 < D ∧ 0 < A ∧ 0 < vEff ∧ 0 < ϕ ∧
      IsWeymouthFlow p₁ p₂ lam L D A vEff ϕ := by
  refine ⟨5, 3, 1, 1, 1, 1, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [isWeymouthFlow_iff, weymouthPipeCoeff_def, weymouthFrictionTerm_def,
    IsothermalFlow.signedSq_of_nonneg (by norm_num)]
  norm_num

-- Positive reverse-flow witness for `IsWeymouthFlow`.
example :
    ∃ p₁ p₂ lam L D A vEff ϕ : ℝ,
      0 < p₁ ∧ p₁ < p₂ ∧ 0 < lam ∧ 0 < L ∧ 0 < D ∧ 0 < A ∧ 0 < vEff ∧ ϕ < 0 ∧
      IsWeymouthFlow p₁ p₂ lam L D A vEff ϕ := by
  refine ⟨3, 5, 1, 1, 1, 1, 4, -2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [isWeymouthFlow_iff, weymouthPipeCoeff_def, weymouthFrictionTerm_def,
    IsothermalFlow.signedSq_of_nonpos (by norm_num)]
  norm_num

-- Negative non-tautology witness: equal endpoint pressures with positive flow violate
-- `IsWeymouthEdge`.
example :
    ∃ p coeff vEff ϕ : ℝ, 0 < coeff ∧ 0 < vEff ∧ 0 < ϕ ∧ ¬ IsWeymouthEdge p p coeff vEff ϕ := by
  refine ⟨5, 1, 4, 2, by norm_num, by norm_num, by norm_num, fun h ↦ ?_⟩
  rw [isWeymouthEdge_iff, weymouthFrictionTerm_def,
    IsothermalFlow.signedSq_of_nonneg (by norm_num)] at h
  norm_num at h

-- Positive witness for `IsCompressorBoost`.
example :
    ∃ pFrom pTo α : ℝ, 0 < pFrom ∧ 1 < α ∧ IsCompressorBoost pFrom pTo α :=
  ⟨5, 7, 7 / 5, by norm_num, by norm_num, by rw [isCompressorBoost_iff]; norm_num⟩

-- Negative witness for `IsCompressorBoost`.
example :
    ∃ pFrom pTo α : ℝ, 0 < pFrom ∧ 0 ≤ pTo ∧ 1 ≤ α ∧ pTo < pFrom ∧
      ¬ IsCompressorBoost pFrom pTo α := by
  refine ⟨5, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, fun h ↦ ?_⟩
  have hle := h.le_to le_rfl (by norm_num) (by norm_num)
  linarith

end Witnesses

end PaperLib.GasNetwork
