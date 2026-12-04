/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.CalderonNormability
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import PaperLib.MeasureTheory.Function.MaximalRearrangement
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Finite-Measure Maximal Lorentz Norms and Rearrangement Integral Estimates

This module develops finite-measure Lorentz $L^{l,1}$ maximal-norm theory and weighted
rearrangement integral estimates for quasilinear elliptic gradient bounds:

1. **Finite-measure maximal Lorentz $L^{l,1}$ norm**:
   `PaperLib.MeasureTheory.eLorentzMaximalNormFinite` and its real-valued projection
   `PaperLib.MeasureTheory.lorentzMaximalNorm`, integrating
   `τ ^ (-(l / (l - 1))⁻¹) * μ.maximalRearrangement (fun x ↦ ‖v x‖ₑ) τ` over
   `(0, μ.real Set.univ)`. For finite measures and `1 < l`, this functional is sandwiched between
   `MeasureTheory.eLorentzNorm v (ENNReal.ofReal l) 1 μ` and
   `MeasureTheory.eMaximalLorentzNorm v (ENNReal.ofReal l) 1 μ`, pairs against `L^{l'}` via
   O'Neil's inequality, and admits an explicit upper bound for essentially bounded functions.
2. **Hardy–Littlewood inequality on `(0, M)` for antitone weights**:
   `PaperLib.MeasureTheory.lintegral_antitone_mul_le_decreasingRearrangement` bounds the weighted
   integral `∫⁻ r in Ioo 0 M, w r * g r` by the corresponding weighted integral of the decreasing
   rearrangement of `g` on `(0, M)` for any weight `w` that is antitone on `(0, M)`.
3. **Higher-dimensional (`N ≥ 3`) Cianchi–Maz'ya rearrangement bounds**:
   `PaperLib.MeasureTheory.lintegral_rpow_mul_le_eLorentzMaximalNormFinite_of_submajorizes_sq`
   bounds `∫⁻ r in Ioo 0 M, r ^ (-1 / N') * φ r` under $L^2$-submajorization
   `∫₀ˢ (φ*)² ≤ ∫₀ˢ (f*)²` with explicit constant
   `PaperLib.MeasureTheory.cianchiMazyaPhiConst N = 1 / (2 ^ (1/2 - 1/N) - 1)`,
   and `PaperLib.MeasureTheory.lintegral_rpow_mul_lintegral_sq_le_eLorentzMaximalNormFinite_sq`
   bounds `∫⁻ r in Ioo 0 M, r ^ (-2 / N') * ∫₀ʳ (f*)²` with explicit constant
   `PaperLib.MeasureTheory.cianchiMazyaDoubleConst N = 1 / (N - 2)`.
4. **Two-dimensional `L^q` (`q > 2`) estimates**: Hölder bounds on `∫₀ʳ (f*)²`, the embedding
   `L^q ↪ L^{2,1}` (`PaperLib.MeasureTheory.eLorentzMaximalNormFinite_two_le_eLpNorm`), and the
   `N = 2` analogues `PaperLib.MeasureTheory.lintegral_rpow_neg_half_mul_le_eLpNorm` and
   `PaperLib.MeasureTheory.lintegral_inv_mul_lintegral_sq_le_eLpNorm_sq`.
5. **Unified boundary curvature integral bound (`N ≥ 2`, `θ > N - 1`)**:
   `PaperLib.MeasureTheory.lintegral_maximalRearrangement_boundary_le` bounds
   `∫₀ˢ k**(c * r ^ (1 / N')) * r ^ (-1 / N') dr` in terms of `eLorentzMaximalNormFinite ν θ k`.

## Main declarations

* `PaperLib.MeasureTheory.eLorentzMaximalNormFinite`,
  `PaperLib.MeasureTheory.lorentzMaximalNorm`,
  `PaperLib.MeasureTheory.decreasingRearrangement_eq_zero_of_measureReal_le`,
  `PaperLib.MeasureTheory.eLorentzNorm_one_le_eLorentzMaximalNormFinite`,
  `PaperLib.MeasureTheory.eLorentzMaximalNormFinite_le_eMaximalLorentzNorm`,
  `PaperLib.MeasureTheory.eLorentzMaximalNormFinite_lt_top_of_memLorentz`,
  `PaperLib.MeasureTheory.lintegral_enorm_mul_le_eLorentzMaximalNormFinite_mul_eLpNorm`,
  `PaperLib.MeasureTheory.eLorentzMaximalNormFinite_le_of_ae_le`.
* `PaperLib.MeasureTheory.lintegral_antitone_mul_le_decreasingRearrangement`.
* `PaperLib.MeasureTheory.cianchiMazyaPhiConst`,
  `PaperLib.MeasureTheory.cianchiMazyaDoubleConst`,
  `PaperLib.MeasureTheory.lintegral_rpow_mul_le_eLorentzMaximalNormFinite_of_submajorizes_sq`,
  `PaperLib.MeasureTheory.lintegral_rpow_mul_lintegral_sq_le_eLorentzMaximalNormFinite_sq`.
* `PaperLib.MeasureTheory.lintegral_sq_decreasingRearrangement_le_eLpNorm_sq`,
  `PaperLib.MeasureTheory.eLorentzMaximalNormFinite_two_le_eLpNorm`,
  `PaperLib.MeasureTheory.lintegral_rpow_neg_half_mul_le_eLpNorm`,
  `PaperLib.MeasureTheory.lintegral_inv_mul_lintegral_sq_le_eLpNorm_sq`.
* `PaperLib.MeasureTheory.lintegral_maximalRearrangement_boundary_le`.

## References

* A. Cianchi and V. G. Maz'ya, *Global Lipschitz regularity for a class of quasilinear elliptic
  equations*, Comm. Partial Differential Equations **36** (2011), 100–133, Section 3,
  doi:10.1080/03605301003657843.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, Boston, MA, 1988,
  doi:10.1016/s0079-8169(08)x6053-2.
-/

public noncomputable section

open Filter Set Topology _root_.MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-! ### Finite-Measure Maximal Lorentz $L^{l,1}$ Norm -/

section FiniteMaximalLorentz

/-- The **finite-measure maximal Lorentz $L^{l,1}$ functional**, integrating
`τ ^ (-(l / (l - 1))⁻¹) * μ.maximalRearrangement (fun x ↦ ‖v x‖ₑ) τ` over `(0, μ.real Set.univ)`. -/
def eLorentzMaximalNormFinite {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (l : ℝ) (v : α → E) : ℝ≥0∞ :=
  ∫⁻ τ in Set.Ioo (0 : ℝ) (μ.real Set.univ),
    ENNReal.ofReal (τ ^ (-(l / (l - 1))⁻¹)) * μ.maximalRearrangement (fun x ↦ ‖v x‖ₑ) τ

/-- The real-valued projection of `PaperLib.MeasureTheory.eLorentzMaximalNormFinite`. -/
def lorentzMaximalNorm {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (l : ℝ) (v : α → E) : ℝ :=
  (eLorentzMaximalNormFinite μ l v).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.eLorentzMaximalNormFinite`. -/
theorem eLorentzMaximalNormFinite_def {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (l : ℝ) (v : α → E) :
    eLorentzMaximalNormFinite μ l v =
      ∫⁻ τ in Set.Ioo (0 : ℝ) (μ.real Set.univ),
        ENNReal.ofReal (τ ^ (-(l / (l - 1))⁻¹)) * μ.maximalRearrangement (fun x ↦ ‖v x‖ₑ) τ :=
  (rfl)

/-- Definitional unfolding of `PaperLib.MeasureTheory.lorentzMaximalNorm`. -/
theorem lorentzMaximalNorm_def {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (l : ℝ) (v : α → E) :
    lorentzMaximalNorm μ l v = (eLorentzMaximalNormFinite μ l v).toReal :=
  (rfl)

/-- Nonnegativity of `PaperLib.MeasureTheory.lorentzMaximalNorm`. -/
theorem lorentzMaximalNorm_nonneg {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (l : ℝ) (v : α → E) :
    0 ≤ lorentzMaximalNorm μ l v :=
  ENNReal.toReal_nonneg

/-- `PaperLib.MeasureTheory.eLorentzMaximalNormFinite` vanishes on the zero function. -/
@[simp, grind =]
theorem eLorentzMaximalNormFinite_zero {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ESeminormedAddMonoid E] (μ : Measure α) (l : ℝ) :
    eLorentzMaximalNormFinite μ l (0 : α → E) = 0 := by
  have hzero : (fun x : α ↦ ‖(0 : α → E) x‖ₑ) = (0 : α → ℝ≥0∞) := by ext; simp
  rw [eLorentzMaximalNormFinite_def, hzero]
  simp

/-- `PaperLib.MeasureTheory.lorentzMaximalNorm` vanishes on the zero function. -/
@[simp, grind =]
theorem lorentzMaximalNorm_zero {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ESeminormedAddMonoid E] (μ : Measure α) (l : ℝ) :
    lorentzMaximalNorm μ l (0 : α → E) = 0 := by
  simp [lorentzMaximalNorm_def]

/-- Almost-everywhere equal functions have identical `eLorentzMaximalNormFinite`. -/
theorem eLorentzMaximalNormFinite_congr_ae {α E : Type*} [MeasurableSpace α] [ENorm E]
    {μ : Measure α} {l : ℝ} {v w : α → E} (h : v =ᵐ[μ] w) :
    eLorentzMaximalNormFinite μ l v = eLorentzMaximalNormFinite μ l w := by
  have hnorm : (fun x ↦ ‖v x‖ₑ) =ᵐ[μ] (fun x ↦ ‖w x‖ₑ) := h.mono fun _ hx ↦ congrArg eNorm hx
  simp only [eLorentzMaximalNormFinite_def, μ.maximalRearrangement_congr_ae hnorm]

/-- Almost-everywhere equal functions have identical `lorentzMaximalNorm`. -/
theorem lorentzMaximalNorm_congr_ae {α E : Type*} [MeasurableSpace α] [ENorm E]
    {μ : Measure α} {l : ℝ} {v w : α → E} (h : v =ᵐ[μ] w) :
    lorentzMaximalNorm μ l v = lorentzMaximalNorm μ l w := by
  simp only [lorentzMaximalNorm_def, eLorentzMaximalNormFinite_congr_ae h]

/-- Positive homogeneity of `PaperLib.MeasureTheory.eLorentzMaximalNormFinite` under scalar
multiplication over a normed field. -/
theorem eLorentzMaximalNormFinite_const_smul {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : Measure α) (l : ℝ) (c : 𝕜) (v : α → E) :
    eLorentzMaximalNormFinite μ l (c • v) = ‖c‖ₑ * eLorentzMaximalNormFinite μ l v := by
  have hsmul : (fun x ↦ ‖(c • v) x‖ₑ) = fun x ↦ ‖c‖ₑ * ‖v x‖ₑ := by
    ext x; simp [eNorm_smul]
  rw [eLorentzMaximalNormFinite_def, eLorentzMaximalNormFinite_def, hsmul]
  simp_rw [μ.maximalRearrangement_const_mul, mul_left_comm _ ‖c‖ₑ]
  exact lintegral_const_mul ‖c‖ₑ (by fun_prop)

/-- Positive homogeneity of `PaperLib.MeasureTheory.lorentzMaximalNorm` under scalar
multiplication over a normed field. -/
theorem lorentzMaximalNorm_const_smul {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : Measure α) (l : ℝ) (c : 𝕜) (v : α → E) :
    lorentzMaximalNorm μ l (c • v) = ‖c‖ * lorentzMaximalNorm μ l v := by
  rw [lorentzMaximalNorm_def, lorentzMaximalNorm_def, eLorentzMaximalNormFinite_const_smul,
    ENNReal.toReal_mul, toReal_eNorm]

/-- Almost-everywhere norm monotonicity of `PaperLib.MeasureTheory.eLorentzMaximalNormFinite`. -/
theorem eLorentzMaximalNormFinite_mono_ae {α E₁ E₂ : Type*} [MeasurableSpace α]
    [ENorm E₁] [ENorm E₂] {μ : Measure α} {l : ℝ} {v : α → E₁} {w : α → E₂}
    (h : ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ ‖w x‖ₑ) :
    eLorentzMaximalNormFinite μ l v ≤ eLorentzMaximalNormFinite μ l w := by
  rw [eLorentzMaximalNormFinite_def, eLorentzMaximalNormFinite_def]
  exact lintegral_mono fun τ ↦ mul_le_mul_right (μ.maximalRearrangement_mono_ae h τ) _

/-- For a finite measure `μ`, the decreasing rearrangement of any `f : α → ℝ≥0∞` vanishes at all
points `s ≥ μ.real Set.univ`. -/
theorem decreasingRearrangement_eq_zero_of_measureReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ≥0∞) {s : ℝ} (hs : μ.real Set.univ ≤ s) :
    μ.decreasingRearrangement f s = 0 := by
  refine le_antisymm ?_ zero_le
  rw [μ.decreasingRearrangement_le_iff]
  calc μ {y | 0 < f y} ≤ μ Set.univ := measure_mono (subset_univ _)
    _ = ENNReal.ofReal (μ.real Set.univ) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
    _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hs

private lemma neg_inv_div_sub_one {l : ℝ} (hl : 1 < l) :
    -(l / (l - 1))⁻¹ = l⁻¹ - 1 := by
  have hl0 : l ≠ 0 := (zero_lt_one.trans hl).ne'
  field_simp; ring

private lemma ofReal_rpow_inv_mul_inv_eq {l s : ℝ} (hl : 1 < l) (hs : 0 < s) :
    ENNReal.ofReal s ^ ((ENNReal.ofReal l)⁻¹).toReal * (ENNReal.ofReal s)⁻¹ =
      ENNReal.ofReal (s ^ (-(l / (l - 1))⁻¹)) := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hl0.le, ENNReal.ofReal_rpow_of_pos hs,
    ← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
    ← Real.rpow_neg_one s, ← Real.rpow_add hs, neg_inv_div_sub_one hl, sub_eq_add_neg]

/-- On a finite measure space with `1 < l`, the standard Lorentz `L^{l,1}` functional is bounded
above by `PaperLib.MeasureTheory.eLorentzMaximalNormFinite`. -/
theorem eLorentzNorm_one_le_eLorentzMaximalNormFinite {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) [IsFiniteMeasure μ] {l : ℝ} (hl : 1 < l) (v : α → E) :
    eLorentzNorm v (ENNReal.ofReal l) 1 μ ≤ eLorentzMaximalNormFinite μ l v := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hp0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl0).ne'
  rw [eLorentzNorm_eq_lintegral_rpow v hp0 one_ne_zero ENNReal.one_ne_top μ,
    eLorentzMaximalNormFinite_def]
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one]
  set M := μ.real Set.univ
  have hsplit : Ioi (0 : ℝ) = Ioo 0 M ∪ (Ioi 0 ∩ Ici M) := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_inter_iff, mem_Ici]
    exact ⟨fun hs ↦ (lt_or_ge s M).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ ⟨hs, h⟩),
      fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) M) (Ioi 0 ∩ Ici M) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2.2
  rw [hsplit, lintegral_union (measurableSet_Ioi.inter measurableSet_Ici) hdisj]
  have htail : ∫⁻ s in Ioi (0 : ℝ) ∩ Ici M,
      ENNReal.ofReal s ^ ((ENNReal.ofReal l)⁻¹).toReal *
        μ.decreasingRearrangement (fun x ↦ ‖v x‖ₑ) s * (ENNReal.ofReal s)⁻¹ = 0 := by
    refine (setLIntegral_congr_fun (measurableSet_Ioi.inter measurableSet_Ici) (g := fun _ ↦ 0)
      fun s hs ↦ ?_).trans lintegral_zero
    rw [decreasingRearrangement_eq_zero_of_measureReal_le _ hs.2, mul_zero, zero_mul]
  rw [htail, add_zero]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  rw [mul_right_comm, ofReal_rpow_inv_mul_inv_eq hl hs.1]
  exact mul_le_mul_right (μ.decreasingRearrangement_le_maximalRearrangement _ s) _

/-- For `1 < l`, `PaperLib.MeasureTheory.eLorentzMaximalNormFinite` is bounded above by the
Calderón maximal Lorentz functional `MeasureTheory.eMaximalLorentzNorm` at `(l, 1)`. -/
theorem eLorentzMaximalNormFinite_le_eMaximalLorentzNorm {α E : Type*} [MeasurableSpace α]
    [ENorm E] (μ : Measure α) {l : ℝ} (hl : 1 < l) (v : α → E) :
    eLorentzMaximalNormFinite μ l v ≤ eMaximalLorentzNorm v (ENNReal.ofReal l) 1 μ := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hp0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl0).ne'
  rw [eLorentzMaximalNormFinite_def,
    eMaximalLorentzNorm_eq_lintegral_rpow v hp0 one_ne_zero ENNReal.one_ne_top μ]
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one]
  refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).le.trans
    (lintegral_mono_set Ioo_subset_Ioi_self)
  rw [mul_right_comm, ofReal_rpow_inv_mul_inv_eq hl hs.1]

/-- For `1 < l`, membership in `L^{l,1}(μ)` guarantees finiteness of
`PaperLib.MeasureTheory.eLorentzMaximalNormFinite`. -/
theorem eLorentzMaximalNormFinite_lt_top_of_memLorentz {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ENorm E] {μ : Measure α} {l : ℝ} (hl : 1 < l) {v : α → E}
    (hv : MemLorentz v (ENNReal.ofReal l) 1 μ) :
    eLorentzMaximalNormFinite μ l v < ∞ := by
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal l := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hl)).2 hl
  have hcal := eMaximalLorentzNorm_le_const_mul_eLorentzNorm hp1 le_rfl v μ
  have hconst_lt : (if ENNReal.ofReal l = ∞ then (1 : ℝ≥0∞)
      else ENNReal.ofReal ((ENNReal.ofReal l).toReal / ((ENNReal.ofReal l).toReal - 1))) < ∞ := by
    rw [ite_eq_right_iff.2 fun h ↦ (ENNReal.ofReal_ne_top h).elim]
    exact ENNReal.ofReal_lt_top
  exact ((eLorentzMaximalNormFinite_le_eMaximalLorentzNorm μ hl v).trans hcal).trans_lt
    (ENNReal.mul_lt_top hconst_lt (memLorentz_iff.1 hv).2)

/-- **O'Neil pairing against `L^{l'}`.** On a finite measure space with `1 < l`, the pairing of
`f` and `u` is bounded by `eLorentzMaximalNormFinite μ l f` times the `L^{l'}` seminorm of `u`. -/
theorem lintegral_enorm_mul_le_eLorentzMaximalNormFinite_mul_eLpNorm
    {α E₁ E₂ : Type*} [MeasurableSpace α] [TopologicalSpace E₁] [ContinuousENorm E₁]
    [TopologicalSpace E₂] [ContinuousENorm E₂] {μ : Measure α} [IsFiniteMeasure μ]
    {l : ℝ} (hl : 1 < l) {f : α → E₁} {u : α → E₂}
    (hf : AEStronglyMeasurable f μ) (hu : AEStronglyMeasurable u μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖u x‖ₑ ∂μ ≤
      eLorentzMaximalNormFinite μ l f * eLpNorm u (ENNReal.ofReal (l / (l - 1))) μ := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hl1 : 0 < l - 1 := sub_pos.2 hl
  have hconj_real : l.HolderConjugate (l / (l - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hl, ?_⟩
    field_simp; ring
  have hconj : (ENNReal.ofReal l).HolderConjugate (ENNReal.ofReal (l / (l - 1))) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hl0,
      ← ENNReal.ofReal_inv_of_pos (div_pos hl0 hl1),
      ← ENNReal.ofReal_add (inv_nonneg.2 hl0.le) (inv_nonneg.2 (div_pos hl0 hl1).le),
      hconj_real.inv_add_inv_eq_one, ENNReal.ofReal_one]
  calc ∫⁻ x, ‖f x‖ₑ * ‖u x‖ₑ ∂μ
      ≤ eLorentzNorm f (ENNReal.ofReal l) 1 μ *
          eLorentzNorm u (ENNReal.ofReal (l / (l - 1))) ∞ μ :=
        lintegral_enorm_mul_le_eLorentzNorm_mul (p₁ := ENNReal.ofReal l)
          (p₂ := ENNReal.ofReal (l / (l - 1))) (q₁ := 1) (q₂ := ∞) hf hu
    _ ≤ eLorentzMaximalNormFinite μ l f *
          eLorentzNorm u (ENNReal.ofReal (l / (l - 1))) (ENNReal.ofReal (l / (l - 1))) μ :=
        mul_le_mul' (eLorentzNorm_one_le_eLorentzMaximalNormFinite μ hl f)
          (eLorentzNorm_top_right_le_same u _ μ)
    _ = eLorentzMaximalNormFinite μ l f * eLpNorm u (ENNReal.ofReal (l / (l - 1))) μ := by
        rw [eLorentzNorm_same_eq_eLpNorm hu]

/-- Upper bound on `PaperLib.MeasureTheory.eLorentzMaximalNormFinite` for an essentially bounded
function: if `1 < l` and `‖f x‖ₑ ≤ ENNReal.ofReal C` a.e., then
`eLorentzMaximalNormFinite μ l f ≤ ENNReal.ofReal (l * C * (μ.real Set.univ) ^ (1 / l))`. -/
theorem eLorentzMaximalNormFinite_le_of_ae_le {α E : Type*} [MeasurableSpace α] [ENorm E]
    {μ : Measure α} {l C : ℝ} (hl : 1 < l) {f : α → E}
    (hf : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal C) :
    eLorentzMaximalNormFinite μ l f ≤ ENNReal.ofReal (l * C * (μ.real Set.univ) ^ (1 / l)) := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hexp : -(l / (l - 1))⁻¹ = l⁻¹ - 1 := neg_inv_div_sub_one hl
  have hgt : -1 < -(l / (l - 1))⁻¹ := by rw [hexp]; linarith [inv_pos.2 hl0]
  have hadd : -(l / (l - 1))⁻¹ + 1 = 1 / l := by rw [hexp, one_div]; ring
  have hess : essSup (fun x ↦ ‖f x‖ₑ) μ ≤ ENNReal.ofReal C := essSup_le_of_ae_le _ hf
  calc eLorentzMaximalNormFinite μ l f
      ≤ ∫⁻ τ in Ioo (0 : ℝ) (μ.real Set.univ),
          ENNReal.ofReal (τ ^ (-(l / (l - 1))⁻¹)) * ENNReal.ofReal C :=
        lintegral_mono fun τ ↦
          mul_le_mul_right ((μ.maximalRearrangement_le_essSup _ τ).trans hess) _
    _ = (∫⁻ τ in Ioo (0 : ℝ) (μ.real Set.univ), ENNReal.ofReal (τ ^ (-(l / (l - 1))⁻¹))) *
          ENNReal.ofReal C :=
        lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal ((μ.real Set.univ) ^ (1 / l) / (1 / l)) * ENNReal.ofReal C := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioo hgt measureReal_nonneg, hadd]
    _ = ENNReal.ofReal (l * C * (μ.real Set.univ) ^ (1 / l)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

end FiniteMaximalLorentz

/-! ### Hardy–Littlewood Inequality on `(0, M)` for Antitone Weights -/

section HardyLittlewoodAntitone

private lemma superlevel_antitoneOn_Ioo {M : ℝ} {w : ℝ → ℝ≥0∞} (hw : AntitoneOn w (Ioo 0 M))
    (c : ℝ≥0∞) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ max M 0 ∧
      ({r ∈ Ioo 0 M | c < w r} = Ioo 0 a ∨ {r ∈ Ioo 0 M | c < w r} = Ioc 0 a) := by
  set S := {r ∈ Ioo 0 M | c < w r}
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := ⟨M, fun r hr ↦ hr.1.2.le⟩
    set a := sSup S
    have ha0 : 0 ≤ a := by
      obtain ⟨r, hr⟩ := hne; exact hr.1.1.le.trans (le_csSup hbdd hr)
    have haM : a ≤ max M 0 := (csSup_le hne fun r hr ↦ hr.1.2.le).trans (le_max_left M 0)
    have hsub1 : Ioo 0 a ⊆ S := fun x ⟨hx0, hxa⟩ ↦ by
      obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup hne hxa
      have hxIoo : x ∈ Ioo 0 M := ⟨hx0, hxy.trans hyS.1.2⟩
      exact ⟨hxIoo, hyS.2.trans_le (hw hxIoo hyS.1 hxy.le)⟩
    have hsub2 : S ⊆ Ioc 0 a := fun x hx ↦ ⟨hx.1.1, le_csSup hbdd hx⟩
    refine ⟨a, ha0, haM, ?_⟩
    by_cases haS : a ∈ S
    · refine Or.inr (Subset.antisymm hsub2 fun x ⟨hx0, hxa⟩ ↦ ?_)
      rcases hxa.eq_or_lt with rfl | hlt
      · exact haS
      · exact hsub1 ⟨hx0, hlt⟩
    · refine Or.inl (Subset.antisymm (fun x hx ↦ ?_) hsub1)
      have hxIoc := hsub2 hx
      refine ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 ?_⟩
      rintro rfl; exact haS hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, le_max_right M 0, Or.inl (by simp [hne])⟩

private lemma measurable_indicator_Ioo_of_antitoneOn {M : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : AntitoneOn w (Ioo 0 M)) :
    Measurable ((Ioo 0 M).indicator w) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hpre : (Ioo 0 M).indicator w ⁻¹' Ioi c = {r ∈ Ioo 0 M | c < w r} := by
    ext r
    by_cases hr : r ∈ Ioo 0 M
    · simp only [mem_preimage, mem_Ioi, indicator_of_mem hr, mem_ofPred_eq, hr, true_and]
    · simp only [mem_preimage, mem_Ioi, indicator_of_notMem hr, not_lt_zero, mem_ofPred_eq, hr,
        false_and]
  rw [hpre]
  obtain ⟨a, _, _, h | h⟩ := superlevel_antitoneOn_Ioo hw c
  · rw [h]; exact measurableSet_Ioo
  · rw [h]; exact measurableSet_Ioc

private lemma setLIntegral_Ioo_le_decreasingRearrangement {M a : ℝ} (haM : a ≤ M)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r in Ioo 0 a, g r ≤
      ∫⁻ r in Ioc 0 a, (volume.restrict (Ioo 0 M)).decreasingRearrangement g r := by
  set ν := volume.restrict (Ioo 0 M)
  rw [ν.lintegral_decreasingRearrangement_eq_iInf_lintegral_sub hg.aemeasurable a]
  refine le_iInf fun c ↦ ?_
  calc ∫⁻ r in Ioo 0 a, g r
      ≤ ∫⁻ r in Ioo 0 a, ((g r - c) + c) := lintegral_mono fun _ ↦ le_tsub_add
    _ = (∫⁻ r in Ioo 0 a, (g r - c)) + ENNReal.ofReal a * c := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo, sub_zero,
          mul_comm]
    _ ≤ (∫⁻ r in Ioo 0 M, (g r - c)) + ENNReal.ofReal a * c := by
        gcongr

/-- **Hardy–Littlewood inequality on `(0, M)` for antitone weights.** For any weight
`w : ℝ → ℝ≥0∞` that is antitone on `Set.Ioo 0 M` and any measurable `g : ℝ → ℝ≥0∞`, the
weighted integral `∫⁻ r in Set.Ioo 0 M, w r * g r` is bounded above by the corresponding weighted
integral of `(volume.restrict (Set.Ioo 0 M)).decreasingRearrangement g`. -/
theorem lintegral_antitone_mul_le_decreasingRearrangement {M : ℝ}
    {w g : ℝ → ℝ≥0∞} (hw : AntitoneOn w (Ioo 0 M)) (hg : Measurable g) :
    ∫⁻ r in Ioo 0 M, w r * g r ≤
      ∫⁻ r in Ioo 0 M, w r * (volume.restrict (Ioo 0 M)).decreasingRearrangement g r := by
  rcases le_or_gt M 0 with hM | hM
  · rw [Ioo_eq_empty_of_le hM, Measure.restrict_empty, lintegral_zero_measure,
      lintegral_zero_measure]
  set ν := volume.restrict (Ioo 0 M)
  set W := (Ioo 0 M).indicator w
  have hW : Measurable W := measurable_indicator_Ioo_of_antitoneOn hw
  have hlayer : ∀ F : ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ r, w r * F r ∂ν =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in {r ∈ Ioo 0 M | ENNReal.ofReal t < w r}, F r ∂ν := by
    intro F hF
    have hcongr : ∫⁻ r, w r * F r ∂ν = ∫⁻ r, W r * F r ∂ν :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by simp [W, hr]
    rw [hcongr]
    have hdens : ∫⁻ r, W r * F r ∂ν = ∫⁻ r, W r ∂(ν.withDensity F) := by
      rw [lintegral_withDensity_eq_lintegral_mul ν hF hW]
      exact lintegral_congr fun r ↦ mul_comm _ _
    rw [hdens]
    have hcake := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (ν.withDensity F)
      hW.aemeasurable one_pos
    simp only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, sub_self, Real.rpow_zero,
      mul_one] at hcake
    rw [hcake]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hset : {r | ENNReal.ofReal t < W r} = {r ∈ Ioo 0 M | ENNReal.ofReal t < w r} := by
      ext r
      by_cases hr : r ∈ Ioo 0 M
      · simp only [W, mem_ofPred_eq, indicator_of_mem hr, hr, true_and]
      · simp only [W, mem_ofPred_eq, indicator_of_notMem hr, not_lt_zero, hr, false_and]
    rw [withDensity_apply _ (measurableSet_lt measurable_const hW), hset]
  rw [hlayer g hg, hlayer (ν.decreasingRearrangement g) (ν.measurable_decreasingRearrangement g)]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  obtain ⟨a, _, haM, hS | hS⟩ := superlevel_antitoneOn_Ioo hw (ENNReal.ofReal t)
  · rw [max_eq_left hM.le] at haM
    rw [hS, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right haM)]
    calc ∫⁻ r in Ioo 0 a, g r
        ≤ ∫⁻ r in Ioc 0 a, ν.decreasingRearrangement g r :=
          setLIntegral_Ioo_le_decreasingRearrangement haM hg
      _ = ∫⁻ r in Ioo 0 a, ν.decreasingRearrangement g r := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  · rw [max_eq_left hM.le] at haM
    rw [hS, Measure.restrict_restrict measurableSet_Ioc]
    have hae : Ioc 0 a ∩ Ioo 0 M =ᵐ[volume] Ioo 0 a := by
      have h1 : Ioo 0 a ⊆ Ioc 0 a ∩ Ioo 0 M :=
        subset_inter Ioo_subset_Ioc_self (Ioo_subset_Ioo_right haM)
      have h2 : Ioc 0 a ∩ Ioo 0 M ⊆ Ioc 0 a := inter_subset_left
      have hnull1 : volume ((Ioc 0 a ∩ Ioo 0 M) \ Ioo 0 a) = 0 :=
        measure_mono_null (Set.sdiff_subset_sdiff_left h2) (ae_subset.1 Ioo_ae_eq_Ioc.symm.subset)
      have hnull2 : volume (Ioo 0 a \ (Ioc 0 a ∩ Ioo 0 M)) = 0 := by
        simp [Set.sdiff_eq_empty.2 h1]
      exact (ae_subset.2 hnull1).antisymm (ae_subset.2 hnull2)
    rw [Measure.restrict_congr_set hae]
    calc ∫⁻ r in Ioo 0 a, g r
        ≤ ∫⁻ r in Ioc 0 a, ν.decreasingRearrangement g r :=
          setLIntegral_Ioo_le_decreasingRearrangement haM hg
      _ = ∫⁻ r in Ioo 0 a, ν.decreasingRearrangement g r := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

end HardyLittlewoodAntitone

/-! ### Higher-Dimensional (`N ≥ 3`) Cianchi–Maz'ya Rearrangement Bounds -/

section CianchiMazyaHigherDim

/-- Explicit geometric-series constant `1 / (2 ^ (1 / 2 - 1 / N) - 1)` in the Cianchi–Maz'ya
$L^2$-submajorization rearrangement bound for `N ≥ 3`. -/
def cianchiMazyaPhiConst (N : ℕ) : ℝ :=
  1 / (2 ^ ((1 : ℝ) / 2 - 1 / (N : ℝ)) - 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.cianchiMazyaPhiConst`. -/
theorem cianchiMazyaPhiConst_def (N : ℕ) :
    cianchiMazyaPhiConst N = 1 / (2 ^ ((1 : ℝ) / 2 - 1 / (N : ℝ)) - 1) :=
  (rfl)

/-- Positivity of `PaperLib.MeasureTheory.cianchiMazyaPhiConst N` for `3 ≤ N`. -/
theorem cianchiMazyaPhiConst_pos {N : ℕ} (hN : 3 ≤ N) : 0 < cianchiMazyaPhiConst N := by
  rw [cianchiMazyaPhiConst_def]
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : 0 < (1 : ℝ) / 2 - 1 / (N : ℝ) := by
    have : 1 / (N : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hNreal
    linarith
  exact one_div_pos.2 (sub_pos.2 (Real.one_lt_rpow one_lt_two hexp))

/-- Explicit constant `1 / (N - 2)` in the Cianchi–Maz'ya double-integral rearrangement bound
for `N ≥ 3`. -/
def cianchiMazyaDoubleConst (N : ℕ) : ℝ :=
  1 / ((N : ℝ) - 2)

/-- Definitional unfolding of `PaperLib.MeasureTheory.cianchiMazyaDoubleConst`. -/
theorem cianchiMazyaDoubleConst_def (N : ℕ) :
    cianchiMazyaDoubleConst N = 1 / ((N : ℝ) - 2) :=
  (rfl)

/-- Positivity of `PaperLib.MeasureTheory.cianchiMazyaDoubleConst N` for `3 ≤ N`. -/
theorem cianchiMazyaDoubleConst_pos {N : ℕ} (hN : 3 ≤ N) : 0 < cianchiMazyaDoubleConst N := by
  rw [cianchiMazyaDoubleConst_def]
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact one_div_pos.2 (by linarith)

private lemma ennreal_tsum_rpow_le_tsum_rpow (a : ℕ → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' k : ℕ, a k) ^ p ≤ ∑' k : ℕ, a k ^ p := by
  have hfin : ∀ n : ℕ, (∑ k ∈ Finset.range n, a k) ^ p ≤ ∑ k ∈ Finset.range n, a k ^ p := by
    intro n
    induction n with
    | zero => simp [ENNReal.zero_rpow_of_pos hp0]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add ih le_rfl)
  exact le_of_tendsto_of_tendsto
    ((ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_nat_tsum a))
    (ENNReal.tendsto_nat_tsum (fun k ↦ a k ^ p))
    (Eventually.of_forall hfin)

private lemma setLIntegral_Ioo_eq_tsum_dyadic {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in Ioo 0 r, g ρ =
      ∑' k : ℕ, ∫⁻ ρ in Ioc (r / (2 : ℝ) ^ (k + 1)) (r / (2 : ℝ) ^ k), g ρ := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hunion : Ioc (0 : ℝ) r = ⋃ k : ℕ, Ioc (r / (2 : ℝ) ^ (k + 1)) (r / (2 : ℝ) ^ k) := by
    ext ρ
    simp only [mem_Ioc, mem_iUnion]
    constructor
    · rintro ⟨hρ0, hρr⟩
      have hex : ∃ n : ℕ, r / (2 : ℝ) ^ n < ρ := by
        have htend : Tendsto (fun n : ℕ ↦ r * ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 (r * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
        rw [mul_zero] at htend
        obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hρ0)).exists
        exact ⟨n, by simpa [div_eq_mul_inv, inv_pow] using hn⟩
      classical
      let m := Nat.find hex
      have hm : r / (2 : ℝ) ^ m < ρ := Nat.find_spec hex
      have hm0 : m ≠ 0 := by
        intro h0; rw [h0, pow_zero, div_one] at hm; exact hm.not_ge hρr
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      refine ⟨k, by simpa [hk] using hm, not_lt.1 (Nat.find_min hex ?_)⟩
      omega
    · rintro ⟨k, h1, h2⟩
      exact ⟨(by positivity : (0 : ℝ) < r / (2 : ℝ) ^ (k + 1)).trans h1,
        h2.trans (div_le_self hr.le (one_le_pow₀ (by norm_num)))⟩
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint (Ioc (r / (2 : ℝ) ^ (i + 1)) (r / (2 : ℝ) ^ i))
        (Ioc (r / (2 : ℝ) ^ (j + 1)) (r / (2 : ℝ) ^ j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    have hdiv : r / (2 : ℝ) ^ j ≤ r / (2 : ℝ) ^ (i + 1) :=
      div_le_div_of_nonneg_left hr.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt))
    exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ (hx2.2.trans hdiv).not_gt hx1.1
  rw [hunion, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]

private lemma antitone_le_inv_mul_lintegral_sq_rpow_half {g : ℝ → ℝ≥0∞} (hg : Antitone g)
    {r : ℝ} (hr : 0 < r) :
    g r ≤ ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) *
      (∫⁻ ρ in Ioo 0 r, g ρ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have h1 : ENNReal.ofReal r * g r ^ (2 : ℝ) ≤ ∫⁻ ρ in Ioo 0 r, g ρ ^ (2 : ℝ) := by
    calc ENNReal.ofReal r * g r ^ (2 : ℝ)
        = ∫⁻ _ in Ioo 0 r, g r ^ (2 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
      _ ≤ ∫⁻ ρ in Ioo 0 r, g ρ ^ (2 : ℝ) :=
          setLIntegral_mono' measurableSet_Ioo fun _ hρ ↦
            ENNReal.rpow_le_rpow (hg hρ.2.le) (by norm_num)
  have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h2
  have hmul := mul_le_mul_right h2 (ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)))
  rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hr, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

private lemma rpow_half_lintegral_sq_antitone_le_tsum {g : ℝ → ℝ≥0∞} (hg : Antitone g)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ ρ in Ioo 0 r, g ρ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      ∑' k : ℕ, ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 2)) *
        g (r / (2 : ℝ) ^ (k + 1)) := by
  have hdyad : ∫⁻ ρ in Ioo 0 r, g ρ ^ (2 : ℝ) ≤
      ∑' k : ℕ, ENNReal.ofReal (r / (2 : ℝ) ^ (k + 1)) *
        g (r / (2 : ℝ) ^ (k + 1)) ^ (2 : ℝ) := by
    rw [setLIntegral_Ioo_eq_tsum_dyadic hr]
    refine tsum_le_tsum fun k ↦ ?_
    calc ∫⁻ ρ in Ioc (r / (2 : ℝ) ^ (k + 1)) (r / (2 : ℝ) ^ k), g ρ ^ (2 : ℝ)
        ≤ ∫⁻ _ in Ioc (r / (2 : ℝ) ^ (k + 1)) (r / (2 : ℝ) ^ k),
            g (r / (2 : ℝ) ^ (k + 1)) ^ (2 : ℝ) :=
          setLIntegral_mono' measurableSet_Ioc fun _ hρ ↦
            ENNReal.rpow_le_rpow (hg hρ.1.le) (by norm_num)
      _ = ENNReal.ofReal (r / (2 : ℝ) ^ (k + 1)) * g (r / (2 : ℝ) ^ (k + 1)) ^ (2 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
          congr 2; rw [pow_succ]; ring
  refine (ENNReal.rpow_le_rpow hdyad (by norm_num)).trans
    ((ennreal_tsum_rpow_le_tsum_rpow _ (by norm_num) (by norm_num)).trans ?_)
  refine tsum_le_tsum fun k ↦ le_of_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

private lemma setLIntegral_swap_Ioo {M : ℝ} {u v : ℝ → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ r in Ioo 0 M, u r * ∫⁻ ρ in Ioo 0 r, v ρ =
      ∫⁻ ρ in Ioo 0 M, v ρ * ∫⁻ r in Ioo ρ M, u r := by
  set ν := volume.restrict (Ioo (0 : ℝ) M)
  have hK : Measurable fun p : ℝ × ℝ ↦ if p.2 < p.1 then u p.1 * v p.2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hu.comp measurable_fst).mul (hv.comp measurable_snd)) measurable_const
  have hlhs : ∫⁻ r in Ioo 0 M, u r * ∫⁻ ρ in Ioo 0 r, v ρ =
      ∫⁻ r, ∫⁻ ρ, (if ρ < r then u r * v ρ else 0) ∂ν ∂ν := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [← lintegral_const_mul _ hv]
    have hset : Ioo 0 r = Iio r ∩ Ioo 0 M := by
      ext ρ; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, ⟨h0, h1.trans hr.2⟩⟩, fun ⟨h1, ⟨h0, _⟩⟩ ↦ ⟨h0, h1⟩⟩
    rw [hset, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    exact setLIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ by simp [Set.indicator_apply]
  have hrhs : ∫⁻ ρ in Ioo 0 M, v ρ * ∫⁻ r in Ioo ρ M, u r =
      ∫⁻ ρ, ∫⁻ r, (if ρ < r then u r * v ρ else 0) ∂ν ∂ν := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    rw [← lintegral_const_mul _ hu]
    have hset : Ioo ρ M = Ioi ρ ∩ Ioo 0 M := by
      ext r; simp only [mem_Ioo, mem_inter_iff, mem_Ioi]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, ⟨hρ.1.trans h0, h1⟩⟩, fun ⟨h0, ⟨_, h1⟩⟩ ↦ ⟨h0, h1⟩⟩
    rw [hset, ← Measure.restrict_restrict measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
      simp [Set.indicator_apply, mul_comm]
  rw [hlhs, hrhs]
  exact lintegral_lintegral_swap hK.aemeasurable

/-- **Cianchi–Maz'ya $L^2$-submajorization rearrangement bound (`N ≥ 3`).**
If `φ : ℝ → ℝ≥0∞` is measurable and its decreasing rearrangement on `(0, M)` (with
`M := μ.real Set.univ`) satisfies `∫⁻ r in Ioo 0 s, (φ* r) ^ 2 ≤ ∫⁻ r in Ioo 0 s, (f* r) ^ 2`
for all `s ∈ Ioo 0 M`, then `∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (-((N : ℝ) / (N - 1))⁻¹)) * φ r`
is bounded by `ENNReal.ofReal (cianchiMazyaPhiConst N) * eLorentzMaximalNormFinite μ N f`. -/
theorem lintegral_rpow_mul_le_eLorentzMaximalNormFinite_of_submajorizes_sq
    {α E : Type*} [MeasurableSpace α] [ENorm E] {μ : Measure α}
    {N : ℕ} (hN : 3 ≤ N) (f : α → E) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hsub : ∀ s ∈ Ioo (0 : ℝ) (μ.real Set.univ),
      ∫⁻ r in Ioo 0 s,
        ((volume.restrict (Ioo 0 (μ.real Set.univ))).decreasingRearrangement φ r) ^ (2 : ℝ) ≤
      ∫⁻ r in Ioo 0 s,
        (μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) r) ^ (2 : ℝ)) :
    ∫⁻ r in Ioo (0 : ℝ) (μ.real Set.univ),
        ENNReal.ofReal (r ^ (-((N : ℝ) / ((N : ℝ) - 1))⁻¹)) * φ r ≤
      ENNReal.ofReal (cianchiMazyaPhiConst N) * eLorentzMaximalNormFinite μ N f := by
  set M := μ.real Set.univ
  set ν := volume.restrict (Ioo (0 : ℝ) M)
  set φs := ν.decreasingRearrangement φ
  set fs := μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)
  set αN : ℝ := -((N : ℝ) / ((N : ℝ) - 1))⁻¹
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  have hαN : αN = (N : ℝ)⁻¹ - 1 := neg_inv_div_sub_one hN1
  have hαN_neg : αN ≤ 0 := by rw [hαN]; linarith [inv_le_one_of_one_le₀ hN1.le]
  have hw_anti : AntitoneOn (fun r : ℝ ↦ ENNReal.ofReal (r ^ αN)) (Ioo 0 M) :=
    fun r₁ hr₁ _ _ hle ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr₁.1 hle hαN_neg)
  have hpt : ∀ r ∈ Ioo 0 M,
      ENNReal.ofReal (r ^ αN) * φs r ≤
        ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ ^ ((1 : ℝ) / 2)) *
          (fs (((2 : ℝ) ^ (k + 1))⁻¹ * r) * ENNReal.ofReal (r ^ αN)) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have h1 : φs r ≤ ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) *
        ∑' k : ℕ, ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 2)) *
          fs (r / (2 : ℝ) ^ (k + 1)) :=
      (antitone_le_inv_mul_lintegral_sq_rpow_half (ν.antitone_decreasingRearrangement φ) hr0).trans
        (mul_le_mul_right
          ((ENNReal.rpow_le_rpow (hsub r hr) (by norm_num)).trans
            (rpow_half_lintegral_sq_antitone_le_tsum (μ.antitone_decreasingRearrangement _) hr0)) _)
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hdiv : r / (2 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (k + 1))⁻¹ * r := by ring
    rw [hdiv, Real.mul_rpow (by positivity) hr0.le, ENNReal.ofReal_mul (by positivity)]
    have hcancel : ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) *
        ENNReal.ofReal (r ^ ((1 : ℝ) / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr0,
        show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    calc ENNReal.ofReal (r ^ αN) * ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) *
          (ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ ^ ((1 : ℝ) / 2)) *
            ENNReal.ofReal (r ^ ((1 : ℝ) / 2)) * fs (((2 : ℝ) ^ (k + 1))⁻¹ * r))
        = ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ ^ ((1 : ℝ) / 2)) *
            (fs (((2 : ℝ) ^ (k + 1))⁻¹ * r) * ENNReal.ofReal (r ^ αN)) *
            (ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) * ENNReal.ofReal (r ^ ((1 : ℝ) / 2))) := by ring
      _ = _ := by rw [hcancel, mul_one]
  set q : ℝ := 2 ^ (-((1 : ℝ) / 2 - 1 / (N : ℝ)))
  have hterm : ∀ k : ℕ,
      ∫⁻ r in Ioo 0 M,
          ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ ^ ((1 : ℝ) / 2)) *
            (fs (((2 : ℝ) ^ (k + 1))⁻¹ * r) * ENNReal.ofReal (r ^ αN)) ≤
        ENNReal.ofReal (q ^ (k + 1)) * eLorentzMaximalNormFinite μ N f := fun k ↦ by
    set c : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    rw [lintegral_const_mul _ (by fun_prop)]
    have hdil := TauCeti.setLIntegral_comp_mul_left_mul_rpow fs hc0 measurableSet_Ioo
      (S := Ioo 0 (c * M)) (T := Ioo 0 M)
      (fun s ↦ by
        simp only [mem_Ioo]
        exact ⟨fun ⟨h0, hM⟩ ↦ ⟨mul_pos hc0 h0, mul_lt_mul_of_pos_left hM hc0⟩,
          fun ⟨h0, hM⟩ ↦ ⟨pos_of_mul_pos_right h0 hc0.le, (mul_lt_mul_iff_right₀ hc0).1 hM⟩⟩)
      (fun s hs ↦ hs.1.le) αN
    rw [hdil, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hexp_eq : c ^ ((1 : ℝ) / 2) * c ^ (-(αN + 1)) = q ^ (k + 1) := by
      have hα1 : -(αN + 1) = -(1 / (N : ℝ)) := by rw [hαN, one_div]; ring
      rw [hα1, ← Real.rpow_add hc0,
        show (1 : ℝ) / 2 + -(1 / (N : ℝ)) = (1 : ℝ) / 2 - 1 / (N : ℝ) by ring]
      dsimp [c, q]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast (2 ^ (-((1 : ℝ) / 2 - 1 / (N : ℝ)))) (k + 1),
        ← Real.rpow_mul two_pos.le, mul_comm]
    rw [hexp_eq]
    refine mul_le_mul_right ?_ _
    refine (lintegral_mono_set (Ioo_subset_Ioo_right
      (mul_le_of_le_one_left measureReal_nonneg hc1))).trans ?_
    rw [eLorentzMaximalNormFinite_def]
    exact lintegral_mono fun t ↦ mul_comm _ (fs t) ▸
      mul_le_mul_right (μ.decreasingRearrangement_le_maximalRearrangement _ t) _
  have hq0 : 0 ≤ q := Real.rpow_nonneg two_pos.le _
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two <| neg_lt_zero.2 <| by
    have : 1 / (N : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hNreal
    linarith
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (q ^ (k + 1)) =
      ENNReal.ofReal (cianchiMazyaPhiConst N) := by
    have hsum : Summable (fun k : ℕ ↦ q ^ (k + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one hq0 hq1).mul_left q
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq0 _) hsum]
    congr 1
    calc ∑' k : ℕ, q ^ (k + 1) = q * ∑' k : ℕ, q ^ k := by simp_rw [pow_succ', tsum_mul_left]
      _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
      _ = 1 / (q⁻¹ - 1) := by have : 1 - q ≠ 0 := (sub_pos.2 hq1).ne'; field_simp [hq_pos.ne']
      _ = cianchiMazyaPhiConst N := by
          rw [cianchiMazyaPhiConst_def]; congr 2; dsimp [q]
          rw [← Real.rpow_neg two_pos.le, neg_neg]
  calc ∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ αN) * φ r
      ≤ ∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ αN) * φs r :=
        lintegral_antitone_mul_le_decreasingRearrangement hw_anti hφ
    _ ≤ ∫⁻ r in Ioo 0 M,
          ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ ^ ((1 : ℝ) / 2)) *
            (fs (((2 : ℝ) ^ (k + 1))⁻¹ * r) * ENNReal.ofReal (r ^ αN)) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = ∑' k : ℕ, ∫⁻ r in Ioo 0 M,
          ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ ^ ((1 : ℝ) / 2)) *
            (fs (((2 : ℝ) ^ (k + 1))⁻¹ * r) * ENNReal.ofReal (r ^ αN)) :=
        lintegral_tsum fun _ ↦ (by fun_prop : Measurable _).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (q ^ (k + 1)) * eLorentzMaximalNormFinite μ N f :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (cianchiMazyaPhiConst N) * eLorentzMaximalNormFinite μ N f := by
        rw [ENNReal.tsum_mul_right, hgeom]

/-- **Cianchi–Maz'ya double-integral rearrangement bound (`N ≥ 3`).**
With `M := μ.real Set.univ`, the double integral
`∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (-2 * ((N : ℝ) / (N - 1))⁻¹)) * ∫⁻ ρ in Ioo 0 r, (f* ρ) ^ 2`
is bounded by `ENNReal.ofReal (cianchiMazyaDoubleConst N) * eLorentzMaximalNormFinite μ N f ^ 2`. -/
theorem lintegral_rpow_mul_lintegral_sq_le_eLorentzMaximalNormFinite_sq
    {α E : Type*} [MeasurableSpace α] [ENorm E] (μ : Measure α)
    {N : ℕ} (hN : 3 ≤ N) (f : α → E) :
    ∫⁻ r in Ioo (0 : ℝ) (μ.real Set.univ),
        ENNReal.ofReal (r ^ (-2 * ((N : ℝ) / ((N : ℝ) - 1))⁻¹)) *
          ∫⁻ ρ in Ioo 0 r, (μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) ρ) ^ (2 : ℝ) ≤
      ENNReal.ofReal (cianchiMazyaDoubleConst N) * (eLorentzMaximalNormFinite μ N f) ^ (2 : ℕ) := by
  set M := μ.real Set.univ
  set fs := μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)
  set αN : ℝ := -((N : ℝ) / ((N : ℝ) - 1))⁻¹
  set βN : ℝ := -2 * ((N : ℝ) / ((N : ℝ) - 1))⁻¹
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hαN : αN = (N : ℝ)⁻¹ - 1 := neg_inv_div_sub_one hN1
  have hβN : βN = 2 / (N : ℝ) - 2 := by
    have : βN = 2 * αN := by dsimp [αN, βN]; ring
    rw [this, hαN]; ring
  have hβ_lt : βN < -1 := by
    rw [hβN]
    have : 2 / (N : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hNreal
    linarith
  have hβ1 : βN + 1 = -(((N : ℝ) - 2) / (N : ℝ)) := by rw [hβN]; field_simp; ring
  have hsup : ∀ ρ ∈ Ioo 0 M,
      ENNReal.ofReal (ρ ^ (1 / (N : ℝ))) * fs ρ ≤
        ENNReal.ofReal ((N : ℝ)⁻¹) * eLorentzMaximalNormFinite μ N f := fun ρ hρ ↦ by
    have hα_gt : -1 < αN := by rw [hαN]; linarith [inv_pos.2 hNpos]
    have hα_add : αN + 1 = 1 / (N : ℝ) := by rw [hαN, one_div]; ring
    have hint : ∫⁻ τ in Ioo 0 ρ, ENNReal.ofReal (τ ^ αN) =
        ENNReal.ofReal ((N : ℝ) * ρ ^ (1 / (N : ℝ))) := by
      rw [TauCeti.lintegral_ofReal_rpow_Ioo hα_gt hρ.1.le, hα_add]
      congr 1; field_simp
    have hlow : ENNReal.ofReal ((N : ℝ) * ρ ^ (1 / (N : ℝ))) * fs ρ ≤
        eLorentzMaximalNormFinite μ N f := by
      calc ENNReal.ofReal ((N : ℝ) * ρ ^ (1 / (N : ℝ))) * fs ρ
          = ∫⁻ τ in Ioo 0 ρ, ENNReal.ofReal (τ ^ αN) * fs ρ := by
            rw [← hint, lintegral_mul_const _ (by fun_prop)]
        _ ≤ ∫⁻ τ in Ioo 0 ρ, ENNReal.ofReal (τ ^ αN) * fs τ :=
            setLIntegral_mono' measurableSet_Ioo fun _ hτ ↦
              mul_le_mul_right (μ.antitone_decreasingRearrangement _ hτ.2.le) _
        _ ≤ ∫⁻ τ in Ioo 0 M, ENNReal.ofReal (τ ^ αN) * fs τ :=
            lintegral_mono_set (Ioo_subset_Ioo_right hρ.2.le)
        _ ≤ eLorentzMaximalNormFinite μ N f := by
            rw [eLorentzMaximalNormFinite_def]
            exact lintegral_mono fun τ ↦
              mul_le_mul_right (μ.decreasingRearrangement_le_maximalRearrangement _ τ) _
    have hmul := mul_le_mul_right hlow (ENNReal.ofReal (N : ℝ)⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      inv_mul_cancel₀ hNpos.ne', one_mul] at hmul
  rw [setLIntegral_swap_Ioo (by fun_prop) (by fun_prop)]
  have hinner : ∀ ρ ∈ Ioo 0 M,
      fs ρ ^ (2 : ℝ) * ∫⁻ r in Ioo ρ M, ENNReal.ofReal (r ^ βN) ≤
        ENNReal.ofReal (cianchiMazyaDoubleConst N) * eLorentzMaximalNormFinite μ N f *
          (ENNReal.ofReal (ρ ^ αN) * fs ρ) := fun ρ hρ ↦ by
    have hρ0 : 0 < ρ := hρ.1
    have htail : ∫⁻ r in Ioo ρ M, ENNReal.ofReal (r ^ βN) ≤
        ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 2) * ρ ^ (2 / (N : ℝ) - 1)) := by
      refine (lintegral_mono_set Ioo_subset_Ioi_self).trans_eq ?_
      rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hβ_lt hρ0]
      congr 1
      have hexp : βN + 1 = 2 / (N : ℝ) - 1 := by rw [hβN]; ring
      rw [show -(ρ ^ (βN + 1)) / (βN + 1) =
          -(ρ ^ (2 / (N : ℝ) - 1)) / (-(((N : ℝ) - 2) / (N : ℝ))) by rw [← hexp, ← hβ1]]
      field_simp [hN2.ne', hNpos.ne']
    have hpow_split : ENNReal.ofReal (ρ ^ (2 / (N : ℝ) - 1)) =
        ENNReal.ofReal (ρ ^ (1 / (N : ℝ))) * ENNReal.ofReal (ρ ^ αN) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hρ0, hαN]; congr 2; ring
    have hsq : fs ρ ^ (2 : ℝ) = fs ρ * fs ρ := by rw [ENNReal.rpow_two, sq]
    have hconst_prod : ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 2)) * ENNReal.ofReal (N : ℝ)⁻¹ =
        ENNReal.ofReal (cianchiMazyaDoubleConst N) := by
      rw [← ENNReal.ofReal_mul (by positivity), cianchiMazyaDoubleConst_def]; congr 1; field_simp
    calc fs ρ ^ (2 : ℝ) * ∫⁻ r in Ioo ρ M, ENNReal.ofReal (r ^ βN)
        ≤ fs ρ ^ (2 : ℝ) * ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 2) * ρ ^ (2 / (N : ℝ) - 1)) :=
          mul_le_mul_right htail _
      _ = ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 2)) *
            (ENNReal.ofReal (ρ ^ (1 / (N : ℝ))) * fs ρ) *
            (ENNReal.ofReal (ρ ^ αN) * fs ρ) := by
          rw [ENNReal.ofReal_mul (by positivity), hpow_split, hsq]; ring
      _ ≤ ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 2)) *
            (ENNReal.ofReal (N : ℝ)⁻¹ * eLorentzMaximalNormFinite μ N f) *
            (ENNReal.ofReal (ρ ^ αN) * fs ρ) :=
          mul_le_mul_left (mul_le_mul_right (hsup ρ hρ) _) _
      _ = ENNReal.ofReal (cianchiMazyaDoubleConst N) * eLorentzMaximalNormFinite μ N f *
            (ENNReal.ofReal (ρ ^ αN) * fs ρ) := by
          rw [← mul_assoc (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 2))), hconst_prod]
  calc ∫⁻ ρ in Ioo 0 M, fs ρ ^ (2 : ℝ) * ∫⁻ r in Ioo ρ M, ENNReal.ofReal (r ^ βN)
      ≤ ∫⁻ ρ in Ioo 0 M,
          ENNReal.ofReal (cianchiMazyaDoubleConst N) * eLorentzMaximalNormFinite μ N f *
            (ENNReal.ofReal (ρ ^ αN) * fs ρ) :=
        setLIntegral_mono' measurableSet_Ioo hinner
    _ = ENNReal.ofReal (cianchiMazyaDoubleConst N) * eLorentzMaximalNormFinite μ N f *
          ∫⁻ ρ in Ioo 0 M, ENNReal.ofReal (ρ ^ αN) * fs ρ :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (cianchiMazyaDoubleConst N) * eLorentzMaximalNormFinite μ N f *
          eLorentzMaximalNormFinite μ N f := by
        refine mul_le_mul_right ?_ _
        rw [eLorentzMaximalNormFinite_def]
        exact lintegral_mono fun ρ ↦
          mul_le_mul_right (μ.decreasingRearrangement_le_maximalRearrangement _ ρ) _
    _ = ENNReal.ofReal (cianchiMazyaDoubleConst N) *
          (eLorentzMaximalNormFinite μ N f) ^ (2 : ℕ) := by
        rw [sq, mul_assoc]

end CianchiMazyaHigherDim

/-! ### Two-Dimensional `L^q` (`q > 2`) Estimates -/

section TwoDimLqEstimates

private lemma lintegral_Ioi_decreasingRearrangement_rpow_eq_eLpNorm_rpow
    {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure α} {q : ℝ} (hq0 : 0 < q) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ τ in Ioi (0 : ℝ), (μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) τ) ^ q =
      eLpNorm f (ENNReal.ofReal q) μ ^ q := by
  rw [μ.lintegral_rpow_decreasingRearrangement hf.eNorm hq0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

/-- **Hölder bound on cumulative `L^2` integrals of `f*`.** For `2 < q`, `0 ≤ r`, and
`AEStronglyMeasurable f μ`, `∫⁻ τ in Ioo 0 r, (f* τ) ^ 2` is bounded by
`eLpNorm f (ENNReal.ofReal q) μ ^ 2 * ENNReal.ofReal (r ^ (1 - 2 / q))`. -/
theorem lintegral_sq_decreasingRearrangement_le_eLpNorm_sq
    {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure α} {q r : ℝ} (hq : 2 < q) (hr : 0 ≤ r) {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ τ in Ioo 0 r, (μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) τ) ^ (2 : ℝ) ≤
      eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) * ENNReal.ofReal (r ^ (1 - 2 / q)) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 1 ≤ q / 2 := (one_le_div (by norm_num)).2 hq.le
  set fs := μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)
  have hholder := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Ioo (0 : ℝ) r)) (u := fun τ ↦ fs τ ^ (2 : ℝ)) hq2
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at hholder
  have hinner : ∫⁻ τ in Ioo 0 r, (fs τ ^ (2 : ℝ)) ^ (q / 2) ≤
      eLpNorm f (ENNReal.ofReal q) μ ^ q := by
    have hpow : (fun τ ↦ (fs τ ^ (2 : ℝ)) ^ (q / 2)) = fun τ ↦ fs τ ^ q := by
      ext τ; rw [← ENNReal.rpow_mul]; congr 1; ring
    rw [hpow, ← lintegral_Ioi_decreasingRearrangement_rpow_eq_eLpNorm_rpow hq0 hf]
    exact lintegral_mono_set Ioo_subset_Ioi_self
  have hroot := ENNReal.rpow_le_rpow (hholder.trans (mul_le_mul_right hinner _))
    (show (0 : ℝ) ≤ 2 / q by positivity)
  rw [← ENNReal.rpow_mul, show q / 2 * (2 / q) = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (q / 2 - 1) * (2 / q) = 1 - 2 / q by field_simp,
    show q * (2 / q) = 2 by field_simp, ENNReal.rpow_two,
    ENNReal.ofReal_rpow_of_nonneg hr (sub_nonneg.2 ((div_le_one hq0).2 hq.le)),
    mul_comm] at hroot
  exact hroot

/-- **Two-dimensional embedding `L^q ↪ L^{2,1}` (`q > 2`).** For `2 < q` and
`AEStronglyMeasurable f μ`, `eLorentzMaximalNormFinite μ 2 f` is bounded by
`ENNReal.ofReal ((μ.real Set.univ) ^ (1 / 2 - 1 / q) / (1 / 2 - 1 / q))` times
`eLpNorm f (ENNReal.ofReal q) μ`. -/
theorem eLorentzMaximalNormFinite_two_le_eLpNorm
    {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure α} {q : ℝ} (hq : 2 < q) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLorentzMaximalNormFinite μ 2 f ≤
      ENNReal.ofReal ((μ.real Set.univ) ^ ((1 : ℝ) / 2 - 1 / q) / ((1 : ℝ) / 2 - 1 / q)) *
        eLpNorm f (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  set fs := μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)
  have hmax : ∀ τ : ℝ, 0 < τ →
      μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) τ ≤
        ENNReal.ofReal (τ ^ (-1 / q)) * eLpNorm f (ENNReal.ofReal q) μ := fun τ hτ ↦ by
    rw [μ.maximalRearrangement_of_pos _ hτ]
    have hholder := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
      (μ := volume.restrict (Ioc (0 : ℝ) τ)) (u := fs) hq1
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hholder
    have hq_int : ∫⁻ s in Ioc 0 τ, fs s ^ q ≤ eLpNorm f (ENNReal.ofReal q) μ ^ q := by
      rw [← lintegral_Ioi_decreasingRearrangement_rpow_eq_eLpNorm_rpow hq0 hf]
      exact lintegral_mono_set Ioc_subset_Ioi_self
    have hroot := ENNReal.rpow_le_rpow (hholder.trans (mul_le_mul_right hq_int _))
      (show (0 : ℝ) ≤ 1 / q by positivity)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hroot
    refine (mul_le_mul_right hroot _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hτ, ENNReal.ofReal_rpow_of_pos hτ,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hτ.le), ← Real.rpow_neg_one τ, ← Real.rpow_add hτ]
    congr 3; field_simp; ring
  have hexp_gt : -1 < -((1 : ℝ) / 2) + -1 / q := by
    have : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hq
    rw [neg_div]; linarith
  have hexp_add : -((1 : ℝ) / 2) + -1 / q + 1 = (1 : ℝ) / 2 - 1 / q := by ring
  rw [eLorentzMaximalNormFinite_def]
  calc ∫⁻ τ in Ioo (0 : ℝ) (μ.real Set.univ),
          ENNReal.ofReal (τ ^ (-((2 : ℝ) / ((2 : ℝ) - 1))⁻¹)) *
            μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) τ
      ≤ ∫⁻ τ in Ioo (0 : ℝ) (μ.real Set.univ),
          ENNReal.ofReal (τ ^ (-((1 : ℝ) / 2) + -1 / q)) * eLpNorm f (ENNReal.ofReal q) μ := by
        refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
        rw [show -((2 : ℝ) / ((2 : ℝ) - 1))⁻¹ = -((1 : ℝ) / 2) by norm_num]
        refine (mul_le_mul_right (hmax τ hτ.1) _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hτ.1.le _), ← Real.rpow_add hτ.1]
    _ = (∫⁻ τ in Ioo (0 : ℝ) (μ.real Set.univ), ENNReal.ofReal (τ ^ (-((1 : ℝ) / 2) + -1 / q))) *
          eLpNorm f (ENNReal.ofReal q) μ :=
        lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal ((μ.real Set.univ) ^ ((1 : ℝ) / 2 - 1 / q) / ((1 : ℝ) / 2 - 1 / q)) *
          eLpNorm f (ENNReal.ofReal q) μ := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioo hexp_gt measureReal_nonneg, hexp_add]

/-- **Two-dimensional $L^2$-submajorization rearrangement bound (`q > 2`).**
If `2 < q`, `AEStronglyMeasurable f μ`, `Measurable φ`, and `φ*` is $L^2$-submajorized by `f*`
on `(0, M)` (with `M := μ.real Set.univ`), then the weighted integral
`∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (-1 / 2)) * φ r` is bounded by
`ENNReal.ofReal (M ^ (1 / 2 - 1 / q) / (1 / 2 - 1 / q)) * eLpNorm f (ENNReal.ofReal q) μ`. -/
theorem lintegral_rpow_neg_half_mul_le_eLpNorm
    {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure α} {q : ℝ} (hq : 2 < q) {f : α → E} (hf : AEStronglyMeasurable f μ)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hsub : ∀ s ∈ Ioo (0 : ℝ) (μ.real Set.univ),
      ∫⁻ r in Ioo 0 s,
        ((volume.restrict (Ioo 0 (μ.real Set.univ))).decreasingRearrangement φ r) ^ (2 : ℝ) ≤
      ∫⁻ r in Ioo 0 s,
        (μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) r) ^ (2 : ℝ)) :
    ∫⁻ r in Ioo (0 : ℝ) (μ.real Set.univ), ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) * φ r ≤
      ENNReal.ofReal ((μ.real Set.univ) ^ ((1 : ℝ) / 2 - 1 / q) / ((1 : ℝ) / 2 - 1 / q)) *
        eLpNorm f (ENNReal.ofReal q) μ := by
  set M := μ.real Set.univ
  set ν := volume.restrict (Ioo (0 : ℝ) M)
  set φs := ν.decreasingRearrangement φ
  have hw_anti : AntitoneOn (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(1 : ℝ) / 2))) (Ioo 0 M) :=
    fun r₁ hr₁ _ _ hle ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr₁.1 hle (by norm_num))
  have hexp_gt : -1 < -((1 : ℝ) / 2) - 1 / q := by
    have : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hq
    linarith
  have hexp_add : -((1 : ℝ) / 2) - 1 / q + 1 = (1 : ℝ) / 2 - 1 / q := by ring
  calc ∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) * φ r
      ≤ ∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) * φs r :=
        lintegral_antitone_mul_le_decreasingRearrangement hw_anti hφ
    _ ≤ ∫⁻ r in Ioo 0 M,
          ENNReal.ofReal (r ^ (-((1 : ℝ) / 2) - 1 / q)) * eLpNorm f (ENNReal.ofReal q) μ := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
        have hr0 : 0 < r := hr.1
        have hstep1 : φs r ≤ ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) *
            (eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) *
              ENNReal.ofReal (r ^ (1 - 2 / q))) ^ ((1 : ℝ) / 2) :=
          (antitone_le_inv_mul_lintegral_sq_rpow_half
            (ν.antitone_decreasingRearrangement φ) hr0).trans
            (mul_le_mul_right (ENNReal.rpow_le_rpow
              ((hsub r hr).trans
                (lintegral_sq_decreasingRearrangement_le_eLpNorm_sq hq hr0.le hf))
              (by norm_num)) _)
        refine (mul_le_mul_right hstep1 _).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hr0.le]
        calc ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) *
              (ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) *
                (eLpNorm f (ENNReal.ofReal q) μ *
                  ENNReal.ofReal (r ^ ((1 - 2 / q) * ((1 : ℝ) / 2)))))
            = (ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) * ENNReal.ofReal (r ^ (-(1 : ℝ) / 2)) *
                ENNReal.ofReal (r ^ ((1 - 2 / q) * ((1 : ℝ) / 2)))) *
                eLpNorm f (ENNReal.ofReal q) μ := by ring
          _ = ENNReal.ofReal (r ^ (-((1 : ℝ) / 2) - 1 / q)) * eLpNorm f (ENNReal.ofReal q) μ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← Real.rpow_add hr0, ← Real.rpow_add hr0]
              congr 3; field_simp; ring
    _ = (∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (-((1 : ℝ) / 2) - 1 / q))) *
          eLpNorm f (ENNReal.ofReal q) μ :=
        lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal (M ^ ((1 : ℝ) / 2 - 1 / q) / ((1 : ℝ) / 2 - 1 / q)) *
          eLpNorm f (ENNReal.ofReal q) μ := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioo hexp_gt measureReal_nonneg, hexp_add]

/-- **Two-dimensional double-integral rearrangement bound (`q > 2`).** For `2 < q` and
`AEStronglyMeasurable f μ`, with `M := μ.real Set.univ`, the double integral
`∫⁻ r in Ioo 0 M, ENNReal.ofReal (r ^ (-1 : ℝ)) * ∫⁻ ρ in Ioo 0 r, (f* ρ) ^ 2` is bounded by
`ENNReal.ofReal (q / (q - 2) * M ^ ((q - 2) / q)) * eLpNorm f (ENNReal.ofReal q) μ ^ 2`. -/
theorem lintegral_inv_mul_lintegral_sq_le_eLpNorm_sq
    {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure α} {q : ℝ} (hq : 2 < q) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ r in Ioo (0 : ℝ) (μ.real Set.univ),
        ENNReal.ofReal (r ^ (-1 : ℝ)) *
          ∫⁻ ρ in Ioo 0 r, (μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) ρ) ^ (2 : ℝ) ≤
      ENNReal.ofReal (q / (q - 2) * (μ.real Set.univ) ^ ((q - 2) / q)) *
        eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := sub_pos.2 hq
  have hexp_gt : -1 < -2 / q := by
    have : 2 / q < 1 := (div_lt_one hq0).2 hq
    rw [neg_div]; linarith
  have hexp_add : -2 / q + 1 = (q - 2) / q := by field_simp; ring
  calc ∫⁻ r in Ioo (0 : ℝ) (μ.real Set.univ),
          ENNReal.ofReal (r ^ (-1 : ℝ)) *
            ∫⁻ ρ in Ioo 0 r, (μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) ρ) ^ (2 : ℝ)
      ≤ ∫⁻ r in Ioo (0 : ℝ) (μ.real Set.univ),
          ENNReal.ofReal (r ^ (-2 / q)) * eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
        have hstep := lintegral_sq_decreasingRearrangement_le_eLpNorm_sq hq hr.1.le hf
        refine (mul_le_mul_right hstep _).trans_eq ?_
        calc ENNReal.ofReal (r ^ (-1 : ℝ)) *
              (eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) * ENNReal.ofReal (r ^ (1 - 2 / q)))
            = (ENNReal.ofReal (r ^ (-1 : ℝ)) * ENNReal.ofReal (r ^ (1 - 2 / q))) *
                eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) := by ring
          _ = ENNReal.ofReal (r ^ (-2 / q)) * eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1]
              congr 3; ring
    _ = (∫⁻ r in Ioo (0 : ℝ) (μ.real Set.univ), ENNReal.ofReal (r ^ (-2 / q))) *
          eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) :=
        lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal (q / (q - 2) * (μ.real Set.univ) ^ ((q - 2) / q)) *
          eLpNorm f (ENNReal.ofReal q) μ ^ (2 : ℕ) := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioo hexp_gt measureReal_nonneg, hexp_add]
        congr 2; field_simp [hq0.ne', hq2.ne']

end TwoDimLqEstimates

/-! ### Unified Boundary Curvature Integral Bound (`N ≥ 2`, `θ > N - 1`) -/

section BoundaryCurvatureIntegral

/-- **Unified boundary curvature integral bound (`N ≥ 2`, `θ > N - 1`).**
For `2 ≤ N`, `(N - 1 : ℝ) < θ`, `0 < c`, `0 ≤ s`, and `c * s ^ (1 / N') ≤ ν.real Set.univ`
(where `N' = N / (N - 1)`), the boundary integral of `k**(c * r ^ (1 / N')) * r ^ (-1 / N')` over
`(0, s)` is bounded by `c ^ (-1 / θ) * N' * s ^ ((θ - (N - 1)) / (θ * N))` times
`eLorentzMaximalNormFinite ν θ k`. -/
theorem lintegral_maximalRearrangement_boundary_le
    {β E : Type*} [MeasurableSpace β] [ENorm E] {ν : Measure β}
    {N : ℕ} (hN : 2 ≤ N) {θ c s : ℝ} (hθ : (N - 1 : ℝ) < θ) (hc : 0 < c) (hs : 0 ≤ s)
    (hcs : c * s ^ (((N : ℝ) / ((N : ℝ) - 1))⁻¹) ≤ ν.real Set.univ) (k : β → E) :
    ∫⁻ r in Ioo 0 s,
        ν.maximalRearrangement (fun x ↦ ‖k x‖ₑ) (c * r ^ (((N : ℝ) / ((N : ℝ) - 1))⁻¹)) *
          ENNReal.ofReal (r ^ (-((N : ℝ) / ((N : ℝ) - 1))⁻¹)) ≤
      ENNReal.ofReal
        (c ^ (-1 / θ) * ((N : ℝ) / ((N : ℝ) - 1)) *
          s ^ ((θ - ((N : ℝ) - 1)) / (θ * (N : ℝ)))) *
        eLorentzMaximalNormFinite ν θ k := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  set Np : ℝ := (N : ℝ) / ((N : ℝ) - 1)
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNp_pos : 0 < Np := div_pos hNpos hNm1_pos
  have hNpinv_pos : 0 < Np⁻¹ := inv_pos.2 hNp_pos
  have hθ1 : 1 < θ := by linarith
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  set ψ : ℝ → ℝ := fun r ↦ c * r ^ Np⁻¹
  set ψ' : ℝ → ℝ := fun r ↦ c * (Np⁻¹ * r ^ (Np⁻¹ - 1))
  have hderiv : ∀ r ∈ Ioo 0 s, HasDerivWithinAt ψ (ψ' r) (Ioo 0 s) r := fun r hr ↦
    ((Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).const_mul c).hasDerivWithinAt
  have hinj : InjOn ψ (Ioo 0 s) := fun r₁ hr₁ r₂ hr₂ hEq ↦ by
    have hpow : r₁ ^ Np⁻¹ = r₂ ^ Np⁻¹ := mul_left_cancel₀ hc.ne' hEq
    have := congrArg (fun t : ℝ ↦ t ^ Np) hpow
    rwa [← Real.rpow_mul hr₁.1.le, ← Real.rpow_mul hr₂.1.le, inv_mul_cancel₀ hNp_pos.ne',
      Real.rpow_one, Real.rpow_one] at this
  have himage : ψ '' Ioo 0 s = Ioo 0 (c * s ^ Np⁻¹) := by
    ext τ; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨r, ⟨hr0, hrs⟩, rfl⟩
      exact ⟨mul_pos hc (Real.rpow_pos_of_pos hr0 _),
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr0.le hrs hNpinv_pos) hc⟩
    · rintro ⟨hτ0, hτs⟩
      set r := (τ / c) ^ Np
      have hrc : 0 < τ / c := div_pos hτ0 hc
      have hrs : r < s := by
        have hdiv : τ / c < s ^ Np⁻¹ := (div_lt_iff₀ hc).2 (by simpa [mul_comm] using hτs)
        have hpow := Real.rpow_lt_rpow hrc.le hdiv hNp_pos
        rwa [← Real.rpow_mul hs_pos.le, inv_mul_cancel₀ hNp_pos.ne', Real.rpow_one] at hpow
      refine ⟨r, ⟨Real.rpow_pos_of_pos hrc _, hrs⟩, ?_⟩
      dsimp [ψ, r]
      rw [← Real.rpow_mul hrc.le, mul_inv_cancel₀ hNp_pos.ne', Real.rpow_one,
        mul_div_cancel₀ _ hc.ne']
  set g : ℝ → ℝ≥0∞ := fun τ ↦
    ν.maximalRearrangement (fun x ↦ ‖k x‖ₑ) τ * ENNReal.ofReal (τ ^ (Np - 2))
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj g
  rw [himage] at hcov
  have hcov_eq : ∫⁻ r in Ioo 0 s,
        ν.maximalRearrangement (fun x ↦ ‖k x‖ₑ) (ψ r) * ENNReal.ofReal (r ^ (-Np⁻¹)) =
      ENNReal.ofReal (Np * c ^ (1 - Np)) * ∫⁻ τ in Ioo 0 (c * s ^ Np⁻¹), g τ := by
    have hmeas_int : Measurable fun x : ℝ ↦ ENNReal.ofReal |ψ' x| * g (ψ x) := by
      dsimp only [ψ, ψ', g]; fun_prop
    rw [hcov, ← lintegral_const_mul _ hmeas_int]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hψ'pos : 0 < ψ' r := mul_pos hc (mul_pos hNpinv_pos (Real.rpow_pos_of_pos hr0 _))
    dsimp [g]
    have hreals : r ^ (-Np⁻¹) = Np * c ^ (1 - Np) * ψ' r * ψ r ^ (Np - 2) := by
      dsimp [ψ, ψ']
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le]
      have hrexp : Np⁻¹ - 1 + Np⁻¹ * (Np - 2) = -Np⁻¹ := by field_simp [hNp_pos.ne']; ring
      have hc1 : c ^ (1 - Np) * c * c ^ (Np - 2) = 1 := by
        calc c ^ (1 - Np) * c * c ^ (Np - 2)
            = c ^ (1 - Np) * c ^ (1 : ℝ) * c ^ (Np - 2) := by rw [Real.rpow_one]
          _ = c ^ ((1 - Np) + 1 + (Np - 2)) := by rw [← Real.rpow_add hc, ← Real.rpow_add hc]
          _ = 1 := by rw [show (1 - Np) + 1 + (Np - 2) = 0 by ring, Real.rpow_zero]
      calc r ^ (-Np⁻¹)
          = (Np * Np⁻¹) * (c ^ (1 - Np) * c * c ^ (Np - 2)) *
              (r ^ (Np⁻¹ - 1) * r ^ (Np⁻¹ * (Np - 2))) := by
            rw [mul_inv_cancel₀ hNp_pos.ne', hc1, one_mul, one_mul, ← Real.rpow_add hr0, hrexp]
        _ = Np * c ^ (1 - Np) * (c * (Np⁻¹ * r ^ (Np⁻¹ - 1))) *
              (c ^ (Np - 2) * r ^ (Np⁻¹ * (Np - 2))) := by ring
    rw [abs_of_pos hψ'pos, hreals, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    ring
  set α : ℝ := (θ - ((N : ℝ) - 1)) / (θ * ((N : ℝ) - 1))
  have hα_pos : 0 < α := div_pos (sub_pos.2 hθ) (mul_pos hθ0 hNm1_pos)
  have hα_eq : Np - 2 = α + -(θ / (θ - 1))⁻¹ := by
    rw [neg_inv_div_sub_one hθ1]; dsimp [Np, α]; field_simp [hNm1_pos.ne', hθ0.ne']; ring
  have hbound_g : ∀ τ ∈ Ioo 0 (c * s ^ Np⁻¹),
      g τ ≤ ENNReal.ofReal ((c * s ^ Np⁻¹) ^ α) *
        (ENNReal.ofReal (τ ^ (-(θ / (θ - 1))⁻¹)) *
          ν.maximalRearrangement (fun x ↦ ‖k x‖ₑ) τ) := fun τ hτ ↦ by
    dsimp [g]
    have hpow_le : τ ^ (Np - 2) ≤ (c * s ^ Np⁻¹) ^ α * τ ^ (-(θ / (θ - 1))⁻¹) := by
      rw [hα_eq, Real.rpow_add hτ.1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hτ.1.le hτ.2.le hα_pos.le) (Real.rpow_nonneg hτ.1.le _)
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow_le) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]; ring
  have hconst_eq : Np * c ^ (1 - Np) * (c * s ^ Np⁻¹) ^ α =
      c ^ (-1 / θ) * Np * s ^ ((θ - ((N : ℝ) - 1)) / (θ * (N : ℝ))) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hs_pos.le]
    have hcexp : 1 - Np + α = -1 / θ := by
      dsimp [Np, α]; field_simp [hNm1_pos.ne', hθ0.ne']; ring
    have hsexp : Np⁻¹ * α = (θ - ((N : ℝ) - 1)) / (θ * (N : ℝ)) := by
      dsimp [Np, α]; field_simp [hNm1_pos.ne', hNpos.ne', hθ0.ne']
    calc Np * c ^ (1 - Np) * (c ^ α * s ^ (Np⁻¹ * α))
        = (c ^ (1 - Np) * c ^ α) * Np * s ^ (Np⁻¹ * α) := by ring
      _ = c ^ (-1 / θ) * Np * s ^ ((θ - ((N : ℝ) - 1)) / (θ * (N : ℝ))) := by
          rw [← Real.rpow_add hc, hcexp, hsexp]
  rw [hcov_eq]
  calc ENNReal.ofReal (Np * c ^ (1 - Np)) * ∫⁻ τ in Ioo 0 (c * s ^ Np⁻¹), g τ
      ≤ ENNReal.ofReal (Np * c ^ (1 - Np)) *
          ∫⁻ τ in Ioo 0 (c * s ^ Np⁻¹),
            ENNReal.ofReal ((c * s ^ Np⁻¹) ^ α) *
              (ENNReal.ofReal (τ ^ (-(θ / (θ - 1))⁻¹)) *
                ν.maximalRearrangement (fun x ↦ ‖k x‖ₑ) τ) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hbound_g) _
    _ = ENNReal.ofReal (Np * c ^ (1 - Np) * (c * s ^ Np⁻¹) ^ α) *
          ∫⁻ τ in Ioo 0 (c * s ^ Np⁻¹),
            ENNReal.ofReal (τ ^ (-(θ / (θ - 1))⁻¹)) *
              ν.maximalRearrangement (fun x ↦ ‖k x‖ₑ) τ := by
        rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (c ^ (-1 / θ) * Np * s ^ ((θ - ((N : ℝ) - 1)) / (θ * (N : ℝ)))) *
          eLorentzMaximalNormFinite ν θ k := by
        rw [hconst_eq, eLorentzMaximalNormFinite_def]
        exact mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right hcs)) _

end BoundaryCurvatureIntegral

end PaperLib.MeasureTheory
