module

public import PaperLib.MeasureTheory.Function.RearrangementInterop.LorentzRearrangementBridge
public import PaperLib.MeasureTheory.Function.LorentzConvolution
public import PaperLib.Analysis.PDE.OrliczElliptic.DomainSpace
public import PaperLib.MeasureTheory.Function.OrliczBanach

import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Lorentz Exponent Embeddings, O'Neil Hölder–Young Bridges, and Orlicz–Luxemburg Inclusions

This module constructs the cross-stack Banach and functional-analytic embedding layer unifying
`PaperLib`'s Lorentz spaces (`Lorentz`, `MemLorentz`, `eLorentzNorm`, `eMaximalLorentzNorm`),
O'Neil's generalized Hölder product and Young convolution theories (`LorentzConvolution`), and
Orlicz–Luxemburg spaces (`OrliczLp`, `OrliczSpace`, `W1Phi`, `powerYoung`, `expYoung`,
`IsNFunction`, `HasScalingBounds`).

## Main declarations

1. **Lorentz Second-Index Staircase (`L^{p,q₁} ↪ L^{p,q₂}`) and Finite-Measure Garling CLMs**:
   - `MeasureTheory.RearrangementInterop.lorentz_second_exponent_mono_bridge` unifies quasinorm
     monotonicity, `MemLorentz` inclusion, and Calderón maximal norm bounds across
     `0 < q₁ ≤ q₂ ≤ ∞`.
   - `MeasureTheory.RearrangementInterop.lorentzSecondExponentCLM` and
     `MeasureTheory.RearrangementInterop.lorentzPrimaryFiniteMeasureCLM` bundle secondary-index
     monotonicity and finite-measure Garling inclusions (`p₁ < p₂`) as injective continuous linear
     maps between Banach `Lorentz` spaces, with identity and composition functoriality.
2. **O'Neil's Generalized Hölder Product, Dual Pairing, and Young Convolution Bridges**:
   - `MeasureTheory.RearrangementInterop.eLorentzNorm_bilinear_exact_le` and
     `MeasureTheory.RearrangementInterop.eLorentzNorm_bilinear_le` prove O'Neil's generalized
     Hölder inequality for arbitrary continuous bilinear maps `L : E₁ →L[𝕜] E₂ →L[𝕜] F` across
     `p⁻¹ = p₁⁻¹ + p₂⁻¹` and `q⁻¹ ≤ q₁⁻¹ + q₂⁻¹`, bundled at the Banach level as
     `MeasureTheory.RearrangementInterop.lorentzHolderBilinearCLM`.
   - `MeasureTheory.RearrangementInterop.oneil_holder_lorentz_duality` proves `L¹` integrability
     and Bochner dual pairing bounds `‖∫ x, L (f x) (g x) ∂μ‖ ≤ ‖L‖ * ‖f‖ * ‖g‖` for conjugate
     exponents `p₁.HolderConjugate p₂` and `q₁.HolderConjugate q₂`.
   - `MeasureTheory.RearrangementInterop.lorentzWeakConvolutionCLM` lifts O'Neil's endpoint
     convolution estimate `L^{q,∞} ⋆ L¹ → L^{q,∞}` (`1 < q < ∞`) to a continuous bilinear operator
     on Banach `Lorentz` and `Lp` spaces.
3. **Power and Barrier Orlicz–Luxemburg Specializations**
   **(`OrliczLp`, `OrliczSpace` ↔ `Lp` ↔ `Lorentz`)**:
   - `MeasureTheory.RearrangementInterop.powerNFunction` (`t ↦ |t| ^ p`, `1 < p < ∞`) bridges
     $N$-function `OrliczSpace` directly to `powerYoung p`.
   - `MeasureTheory.RearrangementInterop.orlicz_luxemburg_lp_specialization`,
     `MeasureTheory.RearrangementInterop.orliczLpPowerLinearIsometryEquiv`,
     `MeasureTheory.RearrangementInterop.orliczLpBarrierLinearIsometryEquiv`,
     `MeasureTheory.RearrangementInterop.orliczSpacePowerLinearIsometryEquiv`, and
     `MeasureTheory.RearrangementInterop.orliczSpacePowerEquivLorentz` establish isometric linear
     equivalences with `Lp` and continuous linear equivalences with `Lorentz E p p μ`.
4. **Finite-Measure Exponential and Simonenko Orlicz ↔ Lorentz Inclusions**:
   - `MeasureTheory.RearrangementInterop.eLpNorm_nat_le_eLuxemburgNorm_expYoung` and
     `MeasureTheory.RearrangementInterop.memLorentz_of_memOrlicz_expYoung` embed exponential
     Orlicz spaces `L^{expYoung}(μ)` into `L^n(μ)` (`n ≥ 1`) on arbitrary measure spaces and into
     every `L^{p,q}(μ)` (`0 < p < ∞`, `0 < q ≤ ∞`) on finite measure spaces, bundled as
     `MeasureTheory.RearrangementInterop.orliczLpExpToLorentzCLM`.
   - `MeasureTheory.RearrangementInterop.finiteMeasure_lorentz_orlicz_inclusion` and
     `MeasureTheory.RearrangementInterop.w1Phi_value_gradient_memLorentz` establish bidirectional
     finite-measure embeddings `L^{p₂,q₂}(μ) ↪ L^Φ(μ) ↪ L^{p₁,q₁}(μ)` under `HasScalingBounds Φ ℓ m`
     (`p₁ < ℓ ≤ m < p₂`) and Lorentz regularity of `W1Phi` Sobolev–Orlicz domains.

All results are proved under standard Lean axioms.
-/

public noncomputable section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Convolution

namespace MeasureTheory.RearrangementInterop

/-! ### Section 1: Lorentz Second-Index Staircase and Finite-Measure Garling CLMs -/

section LorentzExponentCLMs

variable {α 𝕜 E : Type*} [MeasurableSpace α]

/-- **Unified Lorentz second-exponent monotonicity bridge (`L^{p,q₁}(μ) ↪ L^{p,q₂}(μ)`).**
Combines the rearrangement quasinorm bound, `MemLorentz` inclusion (`0 < p < ∞`,
`0 < q₁ ≤ q₂ ≤ ∞`), and the Banach Calderón maximal norm bound (`1 < p < ∞`, `1 ≤ q₁ ≤ q₂ ≤ ∞`). -/
theorem lorentz_second_exponent_mono_bridge [TopologicalSpace E] [ENorm E]
    (f : α → E) {p q₁ q₂ : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hq₁1 : 1 ≤ q₁) (hle : q₁ ≤ q₂) (μ : Measure α) :
    let C := (q₁.toReal / p.toReal) ^ ((q₁⁻¹).toReal - (q₂⁻¹).toReal)
    eLorentzNorm f p q₂ μ ≤ ENNReal.ofReal C * eLorentzNorm f p q₁ μ ∧
      (MemLorentz f p q₁ μ → MemLorentz f p q₂ μ) ∧
      eMaximalLorentzNorm f p q₂ μ ≤
        ENNReal.ofReal (p.toReal / (p.toReal - 1) * C) * eMaximalLorentzNorm f p q₁ μ := by
  intro C
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁1).ne'
  have hq₂1 : 1 ≤ q₂ := hq₁1.trans hle
  have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _
  have hp_nn : 0 ≤ p.toReal / (p.toReal - 1) := div_nonneg (by linarith) (by linarith)
  refine ⟨eLorentzNorm_le_of_exponent_le f hp0 hptop hq₁0 hle μ,
    fun hf ↦ hf.mono_exponent hp0 hptop hq₁0 hle, ?_⟩
  calc eMaximalLorentzNorm f p q₂ μ
      ≤ (if p = ∞ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1))) *
          eLorentzNorm f p q₂ μ :=
        eMaximalLorentzNorm_le_const_mul_eLorentzNorm hp1 hq₂1 f μ
    _ = ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLorentzNorm f p q₂ μ := by simp [hptop]
    _ ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
          (ENNReal.ofReal C * eLorentzNorm f p q₁ μ) :=
        mul_le_mul_right (eLorentzNorm_le_of_exponent_le f hp0 hptop hq₁0 hle μ) _
    _ ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
          (ENNReal.ofReal C * eMaximalLorentzNorm f p q₁ μ) :=
        mul_le_mul_right (mul_le_mul_right (eLorentzNorm_le_eMaximalLorentzNorm f p q₁ μ) _) _
    _ = ENNReal.ofReal (p.toReal / (p.toReal - 1) * C) * eMaximalLorentzNorm f p q₁ μ := by
        rw [ENNReal.ofReal_mul hp_nn, mul_assoc]

/-- **Continuous linear second-index Lorentz embedding**
`L^{p,q₁}(μ; E) →L[𝕜] L^{p,q₂}(μ; E)` for `1 < p < ∞` and `1 ≤ q₁ ≤ q₂ ≤ ∞`. -/
def lorentzSecondExponentCLM (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q₁ q₂ : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hptop : p ≠ ∞) (hle : q₁ ≤ q₂) (μ : Measure α) :
    Lorentz E p q₁ μ →L[𝕜] Lorentz E p q₂ μ :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p)).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q₁)).ne'
  have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 Fact.out
  let K : ℝ := p.toReal / (p.toReal - 1) *
    (q₁.toReal / p.toReal) ^ ((q₁⁻¹).toReal - (q₂⁻¹).toReal)
  have hK_nn : 0 ≤ K := mul_nonneg (div_nonneg (by linarith) (by linarith))
    (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.1, by
        rw [Lorentz.mem_Lorentz_iff_memLorentz]
        exact (Lorentz.memLorentz u).mono_exponent hp0 hptop hq₁0 hle⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    K fun u ↦ by
      rw [Lorentz.norm_def, Lorentz.norm_def]
      change (eMaximalLorentzNorm (⇑u) p q₂ μ).toReal ≤ K * (eMaximalLorentzNorm (⇑u) p q₁ μ).toReal
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK_nn ENNReal.toReal_nonneg) ?_
      rw [ENNReal.ofReal_mul hK_nn, ENNReal.ofReal_toReal (Lorentz.eMaximalLorentzNorm_ne_top u)]
      exact (lorentz_second_exponent_mono_bridge u Fact.out hptop Fact.out hle μ).2.2

/-- Underlying `AEEqFun` coercion of `lorentzSecondExponentCLM`. -/
theorem coeFn_lorentzSecondExponentCLM [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q₁ q₂ : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hptop : p ≠ ∞) (hle : q₁ ≤ q₂) (μ : Measure α) (u : Lorentz E p q₁ μ) :
    ⇑(lorentzSecondExponentCLM 𝕜 E hptop hle μ u) = ⇑u := by
  rfl

/-- `lorentzSecondExponentCLM` is injective. -/
theorem injective_lorentzSecondExponentCLM [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q₁ q₂ : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hptop : p ≠ ∞) (hle : q₁ ≤ q₂) (μ : Measure α) :
    Function.Injective (lorentzSecondExponentCLM 𝕜 E hptop hle μ) := fun _ _ h ↦
  Lorentz.ext (Eventually.of_forall
    (congrFun (congrArg (fun w : Lorentz E p q₂ μ ↦ (⇑w : α → E)) h)))

/-- Reflexivity of `lorentzSecondExponentCLM` at `q₁ = q₂`. -/
@[simp]
theorem lorentzSecondExponentCLM_refl [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q)] (hptop : p ≠ ∞) (μ : Measure α) :
    lorentzSecondExponentCLM 𝕜 E hptop (le_rfl : q ≤ q) μ =
      ContinuousLinearMap.id 𝕜 (Lorentz E p q μ) := by
  ext1 u; rfl

/-- Transitive functoriality of `lorentzSecondExponentCLM` across `q₁ ≤ q₂ ≤ q₃`. -/
theorem lorentzSecondExponentCLM_comp [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q₁ q₂ q₃ : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q₃)]
    (hptop : p ≠ ∞) (h₁₂ : q₁ ≤ q₂) (h₂₃ : q₂ ≤ q₃) (μ : Measure α) :
    (lorentzSecondExponentCLM 𝕜 E hptop h₂₃ μ).comp
        (lorentzSecondExponentCLM 𝕜 E hptop h₁₂ μ) =
      lorentzSecondExponentCLM 𝕜 E hptop (h₁₂.trans h₂₃) μ := by
  ext1 u; rfl

/-- **Finite-measure Garling continuous linear embedding**
`L^{p₂,q₂}(μ; E) →L[𝕜] L^{p₁,q₁}(μ; E)` for `1 < p₁ < p₂ ≤ ∞` and `1 ≤ q₁, q₂ ≤ ∞` whenever
`μ univ ≠ ∞`. -/
def lorentzPrimaryFiniteMeasureCLM (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p₁ p₂ q₁ q₂ : ℝ≥0∞} [Fact (1 < p₁)] [Fact (1 < p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp₁₂ : p₁ < p₂) {μ : Measure α} (hμ : μ univ ≠ ∞) :
    Lorentz E p₂ q₂ μ →L[𝕜] Lorentz E p₁ q₁ μ :=
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p₁)).ne'
  have hp₁top : p₁ ≠ ∞ := (hp₁₂.trans_le le_top).ne
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q₁)).ne'
  have hq₂0 : q₂ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q₂)).ne'
  have hp₁_real : 1 < p₁.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁top).2 Fact.out
  let Cg : ℝ≥0∞ := garlingEmbeddingConst p₁ p₂ q₁ q₂ (μ univ)
  have hCg_lt : Cg < ∞ := garlingEmbeddingConst_lt_top hp₁0 hp₁₂ hμ
  let K : ℝ := p₁.toReal / (p₁.toReal - 1) * Cg.toReal
  have hK_nn : 0 ≤ K := mul_nonneg (div_nonneg (by linarith) (by linarith)) ENNReal.toReal_nonneg
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.1, by
        rw [Lorentz.mem_Lorentz_iff_memLorentz]
        exact (Lorentz.memLorentz u).mono_primary hμ hp₁0 hp₁₂ hq₁0 hq₂0⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    K fun u ↦ by
      rw [Lorentz.norm_def, Lorentz.norm_def]
      change (eMaximalLorentzNorm (⇑u) p₁ q₁ μ).toReal ≤
        K * (eMaximalLorentzNorm (⇑u) p₂ q₂ μ).toReal
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK_nn ENNReal.toReal_nonneg) ?_
      rw [ENNReal.ofReal_mul hK_nn, ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)),
        ENNReal.ofReal_toReal hCg_lt.ne,
        ENNReal.ofReal_toReal (Lorentz.eMaximalLorentzNorm_ne_top u), mul_assoc]
      calc eMaximalLorentzNorm (⇑u) p₁ q₁ μ
          ≤ (if p₁ = ∞ then 1 else ENNReal.ofReal (p₁.toReal / (p₁.toReal - 1))) *
              eLorentzNorm (⇑u) p₁ q₁ μ :=
            eMaximalLorentzNorm_le_const_mul_eLorentzNorm Fact.out Fact.out u μ
        _ = ENNReal.ofReal (p₁.toReal / (p₁.toReal - 1)) * eLorentzNorm (⇑u) p₁ q₁ μ := by
            simp [hp₁top]
        _ ≤ ENNReal.ofReal (p₁.toReal / (p₁.toReal - 1)) *
              (Cg * eLorentzNorm (⇑u) p₂ q₂ μ) :=
            mul_le_mul_right (eLorentzNorm_le_of_primary_lt u hp₁0 hp₁₂ hq₁0 hq₂0 hμ) _
        _ ≤ ENNReal.ofReal (p₁.toReal / (p₁.toReal - 1)) *
              (Cg * eMaximalLorentzNorm (⇑u) p₂ q₂ μ) :=
            mul_le_mul_right
              (mul_le_mul_right (eLorentzNorm_le_eMaximalLorentzNorm u p₂ q₂ μ) _) _

/-- Coercion identity for `lorentzPrimaryFiniteMeasureCLM`. -/
theorem coeFn_lorentzPrimaryFiniteMeasureCLM [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p₁ p₂ q₁ q₂ : ℝ≥0∞} [Fact (1 < p₁)] [Fact (1 < p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp₁₂ : p₁ < p₂) {μ : Measure α} (hμ : μ univ ≠ ∞) (u : Lorentz E p₂ q₂ μ) :
    ⇑(lorentzPrimaryFiniteMeasureCLM 𝕜 E (q₁ := q₁) hp₁₂ hμ u) = ⇑u := by
  rfl

/-- `lorentzPrimaryFiniteMeasureCLM` is injective. -/
theorem injective_lorentzPrimaryFiniteMeasureCLM [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p₁ p₂ q₁ q₂ : ℝ≥0∞} [Fact (1 < p₁)] [Fact (1 < p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp₁₂ : p₁ < p₂) {μ : Measure α} (hμ : μ univ ≠ ∞) :
    Function.Injective (lorentzPrimaryFiniteMeasureCLM 𝕜 E (q₁ := q₁) (q₂ := q₂) hp₁₂ hμ) :=
  fun _ _ h ↦ Lorentz.ext (Eventually.of_forall
    (congrFun (congrArg (fun w : Lorentz E p₁ q₁ μ ↦ (⇑w : α → E)) h)))

end LorentzExponentCLMs

/-! ### Section 2: O'Neil's Generalized Hölder Product, Dual Pairing, and Young Convolution -/

section ONeilHolderAndConvolution

variable {α 𝕜 E₁ E₂ F : Type*} [MeasurableSpace α]

/-- **O'Neil's generalized Hölder product inequality (exact secondary exponent
`q₀⁻¹ = q₁⁻¹ + q₂⁻¹`).** For any continuous bilinear map `L : E₁ →L[𝕜] E₂ →L[𝕜] F` and exponents
`p₁, p₂, p, q₁, q₂, q₀ ≠ 0` satisfying `p⁻¹ = p₁⁻¹ + p₂⁻¹` and `q₀⁻¹ = q₁⁻¹ + q₂⁻¹`,
`eLorentzNorm (fun x ↦ L (f x) (g x)) p q₀ μ ≤`
`2^(1/p) * ‖L‖ₑ * ‖f‖_{L^{p₁,q₁}} * ‖g‖_{L^{p₂,q₂}}`. -/
theorem eLorentzNorm_bilinear_exact_le
    [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) (f : α → E₁) (g : α → E₂)
    {p₁ p₂ p q₁ q₂ q₀ : ℝ≥0∞}
    (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0) (hp0 : p ≠ 0) (hp_sum : p⁻¹ = p₁⁻¹ + p₂⁻¹)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hq₀0 : q₀ ≠ 0) (hq_sum : q₀⁻¹ = q₁⁻¹ + q₂⁻¹)
    (μ : Measure α) :
    eLorentzNorm (fun x ↦ L (f x) (g x)) p q₀ μ ≤
      ENNReal.ofReal (2 ^ (p⁻¹).toReal) * ‖L‖ₑ *
        eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ := by
  have hp_real : (p⁻¹).toReal = (p₁⁻¹).toReal + (p₂⁻¹).toReal := by
    rw [hp_sum, ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp₁0) (ENNReal.inv_ne_top.2 hp₂0)]
  set Fp : ℝ → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal v ^ (p₁⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) v
  set Gp : ℝ → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal v ^ (p₂⁻¹).toReal * μ.decreasingRearrangement (‖g ·‖ₑ) v
  have hFp_meas : Measurable Fp :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
  have hGp_meas : Measurable Gp :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
  let K : ℝ≥0∞ := ENNReal.ofReal (2 ^ (p⁻¹).toReal) * ‖L‖ₑ
  have hpt : ∀ u : ℝ, 0 < u →
      ENNReal.ofReal u ^ (p⁻¹).toReal *
        μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u ≤
      K * (Fp (2⁻¹ * u) * Gp (2⁻¹ * u)) := fun u hu ↦ by
    have hu2 : 0 < 2⁻¹ * u := by positivity
    have hL_pt : ∀ x, ‖L (f x) (g x)‖ₑ ≤ ‖L‖ₑ * (‖f x‖ₑ * ‖g x‖ₑ) := fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by simpa [mul_assoc] using L.le_opNorm₂ (f x) (g x))
    have hrearr : μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u ≤
        ‖L‖ₑ * (μ.decreasingRearrangement (‖f ·‖ₑ) (2⁻¹ * u) *
          μ.decreasingRearrangement (‖g ·‖ₑ) (2⁻¹ * u)) := by
      have hu_eq : u = 2⁻¹ * u + 2⁻¹ * u := by ring
      calc μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u
          ≤ μ.decreasingRearrangement (fun x ↦ ‖L‖ₑ * (‖f x‖ₑ * ‖g x‖ₑ)) u :=
            μ.decreasingRearrangement_mono hL_pt u
        _ = ‖L‖ₑ * μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) (2⁻¹ * u + 2⁻¹ * u) := by
            rw [← hu_eq, μ.decreasingRearrangement_const_mul]
        _ ≤ _ := mul_le_mul_right
            (μ.decreasingRearrangement_mul_le _ _ hu2.le hu2.le) ‖L‖ₑ
    have hpow : ENNReal.ofReal u ^ (p⁻¹).toReal =
        ENNReal.ofReal (2 ^ (p⁻¹).toReal) *
          (ENNReal.ofReal (2⁻¹ * u) ^ (p₁⁻¹).toReal *
            ENNReal.ofReal (2⁻¹ * u) ^ (p₂⁻¹).toReal) := by
      rw [ENNReal.ofReal_rpow_of_pos hu, ENNReal.ofReal_rpow_of_pos hu2,
        ENNReal.ofReal_rpow_of_pos hu2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_add hu2, ← hp_real, ← Real.mul_rpow two_pos.le hu2.le,
        mul_inv_cancel_left₀ two_ne_zero]
    refine (mul_le_mul_right hrearr _).trans_eq ?_
    rw [hpow]; dsimp [K, Fp, Gp]; ring
  rcases eq_or_ne q₁ ∞ with rfl | hq₁top
  · rcases eq_or_ne q₂ ∞ with rfl | hq₂top
    · have hq₀top : q₀ = ∞ := ENNReal.inv_eq_zero.1 (by simpa using hq_sum)
      subst hq₀top
      rw [eLorentzNorm_top_right _ hp0 μ, eLorentzNorm_top_right f hp₁0 μ,
        eLorentzNorm_top_right g hp₂0 μ]
      refine iSup₂_le fun u (hu : 0 < u) ↦ (hpt u hu).trans ?_
      have hu2 : 2⁻¹ * u ∈ Ioi (0 : ℝ) := mul_pos (by norm_num) hu
      rw [mul_assoc K]
      exact mul_le_mul_right
        (mul_le_mul'
          (le_biSup (fun s ↦ ENNReal.ofReal s ^ (p₁⁻¹).toReal *
            μ.decreasingRearrangement (‖f ·‖ₑ) s) hu2)
          (le_biSup (fun s ↦ ENNReal.ofReal s ^ (p₂⁻¹).toReal *
            μ.decreasingRearrangement (‖g ·‖ₑ) s) hu2)) K
    · have hq₀_eq : q₀ = q₂ := by simpa using congrArg Inv.inv hq_sum
      subst hq₀_eq
      have hq₀ : 0 < q₀.toReal := ENNReal.toReal_pos hq₀0 hq₂top
      rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq₀0 hq₂top μ,
        eLorentzNorm_top_right f hp₁0 μ,
        eLorentzNorm_eq_lintegral_rpow g hp₂0 hq₀0 hq₂top μ]
      set M₁ := ⨆ s ∈ Ioi (0 : ℝ), Fp s
      have hmeas_G : Measurable fun u : ℝ ↦ Gp (2⁻¹ * u) ^ q₀.toReal * (ENNReal.ofReal u)⁻¹ :=
        ((hGp_meas.comp (measurable_id.const_mul 2⁻¹)).pow_const _).mul
          ENNReal.measurable_ofReal.fun_inv
      have hint : ∫⁻ u in Ioi (0 : ℝ),
          (ENNReal.ofReal u ^ (p⁻¹).toReal *
            μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u) ^ q₀.toReal *
            (ENNReal.ofReal u)⁻¹ ≤
          (K * M₁) ^ q₀.toReal *
            ∫⁻ v in Ioi (0 : ℝ), Gp v ^ q₀.toReal * (ENNReal.ofReal v)⁻¹ := by
        rw [← setLIntegral_Ioi_comp_mul_left_mul_inv (fun v ↦ Gp v ^ q₀.toReal) (c := 2⁻¹)
          (by positivity), ← lintegral_const_mul _ hmeas_G]
        refine setLIntegral_mono (hmeas_G.const_mul _) fun u (hu : 0 < u) ↦ ?_
        have hu2 : 0 < 2⁻¹ * u := by positivity
        have h1 : ENNReal.ofReal u ^ (p⁻¹).toReal *
            μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u ≤
            (K * M₁) * Gp (2⁻¹ * u) :=
          (hpt u hu).trans (by
            rw [← mul_assoc]
            exact mul_le_mul' (mul_le_mul' le_rfl (le_iSup₂_of_le (2⁻¹ * u) hu2 le_rfl)) le_rfl)
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
        exact mul_le_mul' (ENNReal.rpow_le_rpow h1 hq₀.le) le_rfl
      have hr := ENNReal.rpow_le_rpow hint (ENNReal.toReal_nonneg (a := q₀⁻¹))
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q₀⁻¹)),
        ← ENNReal.rpow_mul, ENNReal.toReal_inv q₀, mul_inv_cancel₀ hq₀.ne', ENNReal.rpow_one,
        ← ENNReal.toReal_inv q₀] at hr
  · rcases eq_or_ne q₂ ∞ with rfl | hq₂top
    · have hq₀_eq : q₀ = q₁ := by simpa using congrArg Inv.inv hq_sum
      subst hq₀_eq
      have hq₀ : 0 < q₀.toReal := ENNReal.toReal_pos hq₀0 hq₁top
      rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq₀0 hq₁top μ,
        eLorentzNorm_eq_lintegral_rpow f hp₁0 hq₀0 hq₁top μ,
        eLorentzNorm_top_right g hp₂0 μ]
      set M₂ := ⨆ s ∈ Ioi (0 : ℝ), Gp s
      have hmeas_F : Measurable fun u : ℝ ↦ Fp (2⁻¹ * u) ^ q₀.toReal * (ENNReal.ofReal u)⁻¹ :=
        ((hFp_meas.comp (measurable_id.const_mul 2⁻¹)).pow_const _).mul
          ENNReal.measurable_ofReal.fun_inv
      have hint : ∫⁻ u in Ioi (0 : ℝ),
          (ENNReal.ofReal u ^ (p⁻¹).toReal *
            μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u) ^ q₀.toReal *
            (ENNReal.ofReal u)⁻¹ ≤
          (K * M₂) ^ q₀.toReal *
            ∫⁻ v in Ioi (0 : ℝ), Fp v ^ q₀.toReal * (ENNReal.ofReal v)⁻¹ := by
        rw [← setLIntegral_Ioi_comp_mul_left_mul_inv (fun v ↦ Fp v ^ q₀.toReal) (c := 2⁻¹)
          (by positivity), ← lintegral_const_mul _ hmeas_F]
        refine setLIntegral_mono (hmeas_F.const_mul _) fun u (hu : 0 < u) ↦ ?_
        have hu2 : 0 < 2⁻¹ * u := by positivity
        have h1 : ENNReal.ofReal u ^ (p⁻¹).toReal *
            μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u ≤
            (K * M₂) * Fp (2⁻¹ * u) :=
          (hpt u hu).trans (by
            rw [mul_comm (Fp (2⁻¹ * u)), ← mul_assoc]
            exact mul_le_mul' (mul_le_mul' le_rfl (le_iSup₂_of_le (2⁻¹ * u) hu2 le_rfl)) le_rfl)
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
        exact mul_le_mul' (ENNReal.rpow_le_rpow h1 hq₀.le) le_rfl
      have hr := ENNReal.rpow_le_rpow hint (ENNReal.toReal_nonneg (a := q₀⁻¹))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q₀⁻¹)),
        ← ENNReal.rpow_mul, ENNReal.toReal_inv q₀, mul_inv_cancel₀ hq₀.ne', ENNReal.rpow_one,
        ← ENNReal.toReal_inv q₀] at hr
      exact hr.trans_eq (by dsimp only [K]; ring)
    · have hq₀top : q₀ ≠ ∞ := by
        intro htop
        have h0 : q₁⁻¹ + q₂⁻¹ = 0 := by simpa [htop] using hq_sum.symm
        exact ENNReal.inv_ne_zero.2 hq₁top (add_eq_zero.1 h0).1
      have hq₁ : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 hq₁top
      have hq₂ : 0 < q₂.toReal := ENNReal.toReal_pos hq₂0 hq₂top
      have hq₀ : 0 < q₀.toReal := ENNReal.toReal_pos hq₀0 hq₀top
      have hq_inv_real : (q₀⁻¹).toReal = (q₁⁻¹).toReal + (q₂⁻¹).toReal := by
        rw [hq_sum, ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq₁0) (ENNReal.inv_ne_top.2 hq₂0)]
      let r₁ : ℝ := q₁.toReal / q₀.toReal
      let r₂ : ℝ := q₂.toReal / q₀.toReal
      have hr_conj : r₁.HolderConjugate r₂ := by
        rw [Real.holderConjugate_iff]
        have hsum1 : r₁⁻¹ + r₂⁻¹ = 1 := by
          dsimp only [r₁, r₂]
          rw [inv_div, inv_div, div_eq_mul_inv, div_eq_mul_inv, ← mul_add,
            ← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← hq_inv_real, ENNReal.toReal_inv,
            mul_inv_cancel₀ hq₀.ne']
        have hr₂_pos : 0 < r₂⁻¹ := inv_pos.2 (div_pos hq₂ hq₀)
        have hr₁_inv_lt : r₁⁻¹ < 1 := by linarith
        refine ⟨(one_lt_div hq₀).2 ?_, hsum1⟩
        dsimp only [r₁] at hr₁_inv_lt
        rw [inv_div] at hr₁_inv_lt
        exact (div_lt_one hq₁).1 hr₁_inv_lt
      rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq₀0 hq₀top μ,
        eLorentzNorm_eq_lintegral_rpow f hp₁0 hq₁0 hq₁top μ,
        eLorentzNorm_eq_lintegral_rpow g hp₂0 hq₂0 hq₂top μ]
      have hmeas_FG : Measurable fun u : ℝ ↦
          (Fp (2⁻¹ * u) ^ q₀.toReal * Gp (2⁻¹ * u) ^ q₀.toReal) * (ENNReal.ofReal u)⁻¹ :=
        ((((hFp_meas.comp (measurable_id.const_mul 2⁻¹)).pow_const _).mul
          ((hGp_meas.comp (measurable_id.const_mul 2⁻¹)).pow_const _))).mul
          ENNReal.measurable_ofReal.fun_inv
      have hint1 : ∫⁻ u in Ioi (0 : ℝ),
          (ENNReal.ofReal u ^ (p⁻¹).toReal *
            μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u) ^ q₀.toReal *
            (ENNReal.ofReal u)⁻¹ ≤
          K ^ q₀.toReal *
            ∫⁻ v in Ioi (0 : ℝ),
              (Fp v ^ q₀.toReal * Gp v ^ q₀.toReal) * (ENNReal.ofReal v)⁻¹ := by
        rw [← setLIntegral_Ioi_comp_mul_left_mul_inv
          (fun v ↦ Fp v ^ q₀.toReal * Gp v ^ q₀.toReal) (c := 2⁻¹) (by positivity),
          ← lintegral_const_mul _ hmeas_FG]
        refine setLIntegral_mono (hmeas_FG.const_mul _) fun u (hu : 0 < u) ↦ ?_
        have h1 : (ENNReal.ofReal u ^ (p⁻¹).toReal *
            μ.decreasingRearrangement (fun x ↦ ‖L (f x) (g x)‖ₑ) u) ^ q₀.toReal ≤
            K ^ q₀.toReal * (Fp (2⁻¹ * u) ^ q₀.toReal * Gp (2⁻¹ * u) ^ q₀.toReal) := by
          refine (ENNReal.rpow_le_rpow (hpt u hu) hq₀.le).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg K _ hq₀.le,
            ENNReal.mul_rpow_of_nonneg (Fp (2⁻¹ * u)) (Gp (2⁻¹ * u)) hq₀.le]
        exact (mul_le_mul' h1 le_rfl).trans_eq (mul_assoc _ _ _)
      have hhold : ∫⁻ v in Ioi (0 : ℝ),
          (Fp v ^ q₀.toReal * Gp v ^ q₀.toReal) * (ENNReal.ofReal v)⁻¹ ≤
          (∫⁻ v in Ioi (0 : ℝ), Fp v ^ q₁.toReal * (ENNReal.ofReal v)⁻¹) ^ (1 / r₁) *
            (∫⁻ v in Ioi (0 : ℝ), Gp v ^ q₂.toReal * (ENNReal.ofReal v)⁻¹) ^ (1 / r₂) := by
        have hF_r : (fun v ↦ (Fp v ^ q₀.toReal) ^ r₁) = fun v ↦ Fp v ^ q₁.toReal := by
          ext v; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq₀.ne']
        have hG_r : (fun v ↦ (Gp v ^ q₀.toReal) ^ r₂) = fun v ↦ Gp v ^ q₂.toReal := by
          ext v; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq₀.ne']
        rw [← lintegral_multHaar_eq (fun v ↦ Fp v ^ q₀.toReal * Gp v ^ q₀.toReal)
            ((hFp_meas.pow_const _).mul (hGp_meas.pow_const _)),
          ← lintegral_multHaar_eq (fun v ↦ Fp v ^ q₁.toReal) (hFp_meas.pow_const _),
          ← lintegral_multHaar_eq (fun v ↦ Gp v ^ q₂.toReal) (hGp_meas.pow_const _),
          ← hF_r, ← hG_r]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hr_conj
          (hFp_meas.pow_const _).aemeasurable (hGp_meas.pow_const _).aemeasurable
      have hr := ENNReal.rpow_le_rpow (hint1.trans (mul_le_mul_right hhold _))
        (ENNReal.toReal_nonneg (a := q₀⁻¹))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q₀⁻¹)),
        ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q₀⁻¹)),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hr
      have he0 : q₀.toReal * (q₀⁻¹).toReal = 1 := by
        rw [ENNReal.toReal_inv]; exact mul_inv_cancel₀ hq₀.ne'
      have he1 : 1 / r₁ * (q₀⁻¹).toReal = (q₁⁻¹).toReal := by
        dsimp [r₁]; rw [one_div_div, ENNReal.toReal_inv, ENNReal.toReal_inv]; field_simp
      have he2 : 1 / r₂ * (q₀⁻¹).toReal = (q₂⁻¹).toReal := by
        dsimp [r₂]; rw [one_div_div, ENNReal.toReal_inv, ENNReal.toReal_inv]; field_simp
      rw [he0, ENNReal.rpow_one, he1, he2, ← mul_assoc] at hr
      exact hr

/-- **O'Neil's generalized Hölder inequality (`p⁻¹ = p₁⁻¹ + p₂⁻¹`, `q⁻¹ ≤ q₁⁻¹ + q₂⁻¹`).**
Whenever `0 < p < ∞`, `p⁻¹ = p₁⁻¹ + p₂⁻¹`, and `q⁻¹ ≤ q₁⁻¹ + q₂⁻¹` (`q₁, q₂ ≠ 0`), there exists
an explicit finite constant `C : ℝ≥0∞` (`C ≠ ∞`, depending only on the exponents) bounding
`eLorentzNorm (fun x ↦ L (f x) (g x)) p q μ ≤ C * ‖L‖ₑ * ‖f‖_{L^{p₁,q₁}} * ‖g‖_{L^{p₂,q₂}}`. -/
theorem eLorentzNorm_bilinear_le
    [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F)
    {p₁ p₂ p q₁ q₂ q : ℝ≥0∞}
    (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0) (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hp_sum : p⁻¹ = p₁⁻¹ + p₂⁻¹)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hq_le : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹)
    (μ : Measure α) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : α → E₁) (g : α → E₂),
      eLorentzNorm (fun x ↦ L (f x) (g x)) p q μ ≤
        C * ‖L‖ₑ * eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ := by
  let q₀ : ℝ≥0∞ := (q₁⁻¹ + q₂⁻¹)⁻¹
  have hq₀_inv : q₀⁻¹ = q₁⁻¹ + q₂⁻¹ := inv_inv _
  have hq₀0 : q₀ ≠ 0 := ENNReal.inv_ne_zero.2
    (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hq₁0, ENNReal.inv_ne_top.2 hq₂0⟩)
  have hq₀_le_q : q₀ ≤ q := ENNReal.inv_le_inv.1 (hq₀_inv ▸ hq_le)
  let C₁ : ℝ≥0∞ := ENNReal.ofReal ((q₀.toReal / p.toReal) ^ ((q₀⁻¹).toReal - (q⁻¹).toReal))
  let C₂ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (p⁻¹).toReal)
  refine ⟨C₁ * C₂, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun f g ↦ ?_⟩
  calc eLorentzNorm (fun x ↦ L (f x) (g x)) p q μ
      ≤ C₁ * eLorentzNorm (fun x ↦ L (f x) (g x)) p q₀ μ :=
        eLorentzNorm_le_of_exponent_le _ hp0 hptop hq₀0 hq₀_le_q μ
    _ ≤ C₁ * (C₂ * ‖L‖ₑ * eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ) :=
        mul_le_mul_right
          (eLorentzNorm_bilinear_exact_le L f g hp₁0 hp₂0 hp0 hp_sum hq₁0 hq₂0 hq₀0 hq₀_inv μ) _
    _ = (C₁ * C₂) * ‖L‖ₑ * eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ := by ring

/-- **Closure of `MemLorentz` under continuous bilinear maps (`p⁻¹ = p₁⁻¹ + p₂⁻¹`,
`q⁻¹ ≤ q₁⁻¹ + q₂⁻¹`).** -/
theorem memLorentz_bilinear_of_memLorentz [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E₁ →L[𝕜] E₂ →L[𝕜] F)
    {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0) (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hp_sum : p⁻¹ = p₁⁻¹ + p₂⁻¹) (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hq_le : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹) {μ : Measure α} {f : α → E₁} {g : α → E₂}
    (hf : MemLorentz f p₁ q₁ μ) (hg : MemLorentz g p₂ q₂ μ) :
    MemLorentz (fun x ↦ L (f x) (g x)) p q μ := by
  rcases memLorentz_iff.1 hf with ⟨hfm, hfn⟩; rcases memLorentz_iff.1 hg with ⟨hgm, hgn⟩
  obtain ⟨C, hC, hbound⟩ := eLorentzNorm_bilinear_le L hp₁0 hp₂0 hp0 hptop hp_sum
    hq₁0 hq₂0 hq_le μ
  refine memLorentz_iff.2 ⟨L.continuous₂.comp_aestronglyMeasurable₂ hfm hgm,
    (hbound f g).trans_lt ?_⟩
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top eNorm_lt_top) hfn) hgn

/-- **Banach continuous bilinear O'Neil–Hölder operator**
`L^{p₁,q₁}(μ; E₁) →L[𝕜] L^{p₂,q₂}(μ; E₂) →L[𝕜] L^{p,q}(μ; F)` (`1 < p < ∞`, `1 ≤ q ≤ ∞`). -/
def lorentzHolderBilinearCLM [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E₁ →L[𝕜] E₂ →L[𝕜] F)
    {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [Fact (1 < p₁)] [Fact (1 < p₂)] [Fact (1 < p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
    (hptop : p ≠ ∞) (hp_sum : p⁻¹ = p₁⁻¹ + p₂⁻¹) (hq_le : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹)
    (μ : Measure α) :
    Lorentz E₁ p₁ q₁ μ →L[𝕜] Lorentz E₂ p₂ q₂ μ →L[𝕜] Lorentz F p q μ :=
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p₁)).ne'
  have hp₂0 : p₂ ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p₂)).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p)).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q₁)).ne'
  have hq₂0 : q₂ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q₂)).ne'
  let q₀ : ℝ≥0∞ := (q₁⁻¹ + q₂⁻¹)⁻¹
  have hq₀_inv : q₀⁻¹ = q₁⁻¹ + q₂⁻¹ := inv_inv _
  have hq₀0 : q₀ ≠ 0 := ENNReal.inv_ne_zero.2
    (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hq₁0, ENNReal.inv_ne_top.2 hq₂0⟩)
  have hq₀_le_q : q₀ ≤ q := ENNReal.inv_le_inv.1 (hq₀_inv ▸ hq_le)
  have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 Fact.out
  let C_cal : ℝ := p.toReal / (p.toReal - 1)
  let C_st : ℝ := (q₀.toReal / p.toReal) ^ ((q₀⁻¹).toReal - (q⁻¹).toReal)
  let C_two : ℝ := 2 ^ (p⁻¹).toReal
  let K : ℝ := C_cal * C_st * C_two * ‖L‖
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
    (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))
    (Real.rpow_nonneg two_pos.le _)) (norm_nonneg L)
  let hOut (u : Lorentz E₁ p₁ q₁ μ) (v : Lorentz E₂ p₂ q₂ μ) :
      MemLorentz (fun x ↦ L (u x) (v x)) p q μ :=
    memLorentz_bilinear_of_memLorentz L hp₁0 hp₂0 hp0 hptop hp_sum hq₁0 hq₂0 hq_le
      (Lorentz.memLorentz u) (Lorentz.memLorentz v)
  let toOut (u : Lorentz E₁ p₁ q₁ μ) (v : Lorentz E₂ p₂ q₂ μ) : Lorentz F p q μ :=
    (hOut u v).toLorentz (fun x ↦ L (u x) (v x))
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 toOut
      (fun u₁ u₂ v ↦ Lorentz.ext <| by
        filter_upwards [(hOut (u₁ + u₂) v).coeFn_toLorentz,
          Lorentz.coeFn_add (toOut u₁ v) (toOut u₂ v),
          (hOut u₁ v).coeFn_toLorentz, (hOut u₂ v).coeFn_toLorentz, Lorentz.coeFn_add u₁ u₂]
          with x h1 h2 h3 h4 hu
        dsimp only [toOut, Pi.add_apply] at h1 h2 h3 h4 hu ⊢
        rw [h1, h2, h3, h4, hu, L.map_add₂])
      (fun c u v ↦ Lorentz.ext <| by
        filter_upwards [(hOut (c • u) v).coeFn_toLorentz, Lorentz.coeFn_smul c (toOut u v),
          (hOut u v).coeFn_toLorentz, Lorentz.coeFn_smul c u] with x h1 h2 h3 hu
        dsimp only [toOut, Pi.smul_apply] at h1 h2 h3 hu ⊢
        rw [h1, h2, h3, hu, L.map_smul₂])
      (fun u v₁ v₂ ↦ Lorentz.ext <| by
        filter_upwards [(hOut u (v₁ + v₂)).coeFn_toLorentz,
          Lorentz.coeFn_add (toOut u v₁) (toOut u v₂),
          (hOut u v₁).coeFn_toLorentz, (hOut u v₂).coeFn_toLorentz, Lorentz.coeFn_add v₁ v₂]
          with x h1 h2 h3 h4 hv
        dsimp only [toOut, Pi.add_apply] at h1 h2 h3 h4 hv ⊢
        rw [h1, h2, h3, h4, hv, (L (u x)).map_add])
      (fun c u v ↦ Lorentz.ext <| by
        filter_upwards [(hOut u (c • v)).coeFn_toLorentz, Lorentz.coeFn_smul c (toOut u v),
          (hOut u v).coeFn_toLorentz, Lorentz.coeFn_smul c v] with x h1 h2 h3 hv
        dsimp only [toOut, Pi.smul_apply] at h1 h2 h3 hv ⊢
        rw [h1, h2, h3, hv, (L (u x)).map_smul]))
    K fun u v ↦ by
      dsimp only [LinearMap.mk₂_apply, toOut]
      rw [Lorentz.norm_toLorentz, Lorentz.norm_def, Lorentz.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg hK_nn ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ?_
      have hcal_nn : 0 ≤ C_cal := div_nonneg (by linarith) (by linarith)
      have hst_nn : 0 ≤ C_st :=
        Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _
      have htwo_nn : 0 ≤ C_two := Real.rpow_nonneg two_pos.le _
      rw [ENNReal.ofReal_mul (mul_nonneg hK_nn ENNReal.toReal_nonneg), ENNReal.ofReal_mul hK_nn,
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hcal_nn hst_nn) htwo_nn),
        ENNReal.ofReal_mul (mul_nonneg hcal_nn hst_nn), ENNReal.ofReal_mul hcal_nn, ofReal_norm,
        ENNReal.ofReal_toReal (Lorentz.eMaximalLorentzNorm_ne_top u),
        ENNReal.ofReal_toReal (Lorentz.eMaximalLorentzNorm_ne_top v)]
      calc eMaximalLorentzNorm (fun x ↦ L (u x) (v x)) p q μ
          ≤ ENNReal.ofReal C_cal * eLorentzNorm (fun x ↦ L (u x) (v x)) p q μ := by
            simpa [hptop, C_cal] using eMaximalLorentzNorm_le_const_mul_eLorentzNorm
              (Fact.out : 1 < p) (Fact.out : 1 ≤ q) (fun x ↦ L (u x) (v x)) μ
        _ ≤ ENNReal.ofReal C_cal *
              (ENNReal.ofReal C_st * eLorentzNorm (fun x ↦ L (u x) (v x)) p q₀ μ) :=
            mul_le_mul_right (eLorentzNorm_le_of_exponent_le _ hp0 hptop hq₀0 hq₀_le_q μ) _
        _ ≤ ENNReal.ofReal C_cal * (ENNReal.ofReal C_st *
              (ENNReal.ofReal C_two * ‖L‖ₑ * eLorentzNorm u p₁ q₁ μ * eLorentzNorm v p₂ q₂ μ)) :=
            mul_le_mul_right (mul_le_mul_right (eLorentzNorm_bilinear_exact_le L u v hp₁0 hp₂0 hp0
              hp_sum hq₁0 hq₂0 hq₀0 hq₀_inv μ) _) _
        _ ≤ ENNReal.ofReal C_cal * (ENNReal.ofReal C_st *
              (ENNReal.ofReal C_two * ‖L‖ₑ * eMaximalLorentzNorm u p₁ q₁ μ *
                eMaximalLorentzNorm v p₂ q₂ μ)) := by
            gcongr
            · exact eLorentzNorm_le_eMaximalLorentzNorm u p₁ q₁ μ
            · exact eLorentzNorm_le_eMaximalLorentzNorm v p₂ q₂ μ
        _ = _ := by ring

/-- Almost-everywhere representative of `lorentzHolderBilinearCLM`. -/
theorem coeFn_lorentzHolderBilinearCLM [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E₁ →L[𝕜] E₂ →L[𝕜] F)
    {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [Fact (1 < p₁)] [Fact (1 < p₂)] [Fact (1 < p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
    (hptop : p ≠ ∞) (hp_sum : p⁻¹ = p₁⁻¹ + p₂⁻¹) (hq_le : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹)
    (μ : Measure α) (u : Lorentz E₁ p₁ q₁ μ) (v : Lorentz E₂ p₂ q₂ μ) :
    ⇑(lorentzHolderBilinearCLM L hptop hp_sum hq_le μ u v) =ᵐ[μ] fun x ↦ L (u x) (v x) := by
  dsimp only [lorentzHolderBilinearCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
  exact (memLorentz_bilinear_of_memLorentz L
    (zero_lt_one.trans (Fact.out : 1 < p₁)).ne'
    (zero_lt_one.trans (Fact.out : 1 < p₂)).ne'
    (zero_lt_one.trans (Fact.out : 1 < p)).ne'
    hptop hp_sum
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q₁)).ne'
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q₂)).ne'
    hq_le (Lorentz.memLorentz u) (Lorentz.memLorentz v)).coeFn_toLorentz

/-- **O'Neil's Lorentz–Hölder duality pairing (`p₁.HolderConjugate p₂`, `q₁.HolderConjugate q₂`).**
For any continuous bilinear map `L : E₁ →L[𝕜] E₂ →L[𝕜] F` into a real-normed space `F` and any
`f ∈ L^{p₁,q₁}(μ)` and `g ∈ L^{p₂,q₂}(μ)`, `x ↦ L (f x) (g x)` is Bochner integrable with
sharp constant-`1` quasinorm bound. -/
theorem oneil_holder_lorentz_duality [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] (L : E₁ →L[𝕜] E₂ →L[𝕜] F)
    {p₁ p₂ q₁ q₂ : ℝ≥0∞} [p₁.HolderConjugate p₂] [q₁.HolderConjugate q₂]
    {μ : Measure α} {f : α → E₁} {g : α → E₂}
    (hf : MemLorentz f p₁ q₁ μ) (hg : MemLorentz g p₂ q₂ μ) :
    Integrable (fun x ↦ L (f x) (g x)) μ ∧
      (∫⁻ x, ‖L (f x) (g x)‖ₑ ∂μ) ≤
        ‖L‖ₑ * eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ ∧
      ‖∫ x, L (f x) (g x) ∂μ‖ ≤
        ‖L‖ * (eLorentzNorm f p₁ q₁ μ).toReal * (eLorentzNorm g p₂ q₂ μ).toReal := by
  rcases memLorentz_iff.1 hf with ⟨hfm, hfn⟩; rcases memLorentz_iff.1 hg with ⟨hgm, hgn⟩
  have hlint : (∫⁻ x, ‖L (f x) (g x)‖ₑ ∂μ) ≤
      ‖L‖ₑ * eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ := by
    calc (∫⁻ x, ‖L (f x) (g x)‖ₑ ∂μ)
        ≤ ∫⁻ x, ‖L‖ₑ * (‖f x‖ₑ * ‖g x‖ₑ) ∂μ := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by simpa [mul_assoc] using L.le_opNorm₂ (f x) (g x))
      _ = ‖L‖ₑ * ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := lintegral_const_mul' _ _ eNorm_ne_top
      _ ≤ ‖L‖ₑ * (eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ) :=
          mul_le_mul_right (lintegral_enorm_mul_le_eLorentzNorm_mul hfm hgm) _
      _ = ‖L‖ₑ * eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ := by ring
  have hfin : (∫⁻ x, ‖L (f x) (g x)‖ₑ ∂μ) < ∞ :=
    hlint.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hfn) hgn)
  have hint : Integrable (fun x ↦ L (f x) (g x)) μ :=
    ⟨L.continuous₂.comp_aestronglyMeasurable₂ hfm hgm, hfin⟩
  refine ⟨hint, hlint, ?_⟩
  calc ‖∫ x, L (f x) (g x) ∂μ‖
      ≤ ∫ x, ‖L (f x) (g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖L (f x) (g x)‖ₑ ∂μ).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint.aestronglyMeasurable.norm]
        congr 1; exact lintegral_congr fun _ ↦ by rw [ofReal_norm]
    _ ≤ (‖L‖ₑ * eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hfn.ne) hgn.ne) hlint
    _ = ‖L‖ * (eLorentzNorm f p₁ q₁ μ).toReal * (eLorentzNorm g p₂ q₂ μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm]

end ONeilHolderAndConvolution

section ONeilWeakConvolution

variable {G 𝕜 E₁ E₂ F : Type*}

private lemma ae_lt_top_of_eLorentzNorm_top_lt_top [MeasurableSpace G]
    {μ : Measure G} {F₀ : G → ℝ≥0∞} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (hfin : eLorentzNorm F₀ q ∞ μ < ∞) : ∀ᵐ x ∂μ, F₀ x < ∞ := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  lift eLorentzNorm F₀ q ∞ μ to ℝ≥0 using hfin.ne with M hM
  have hcheb := (eLorentzNorm_top_le_iff_enormDistribution_le F₀ hq0 hqtop μ M).1 hM.symm.le
  simp_rw [enormDistribution_apply] at hcheb
  have hbound : ∀ n : ℕ,
      μ {x | F₀ x = ∞} ≤ ENNReal.ofReal (((M : ℝ) / ((n : ℝ) + 1)) ^ q.toReal) := by
    intro n; have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hsub : {x | F₀ x = ∞} ⊆ {x | ENNReal.ofReal ((n : ℝ) + 1) < ‖F₀ x‖ₑ} := fun x hx ↦ by
      simp only [mem_ofPred_eq, eNorm_eq_self] at hx ⊢; rw [hx]; exact ENNReal.ofReal_lt_top
    refine (measure_mono hsub).trans ((hcheb ((n : ℝ) + 1) hn_pos).trans_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos hn_pos,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg M.coe_nonneg hn_pos.le) hq.le]
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((M : ℝ) / ((n : ℝ) + 1)) ^ q.toReal))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (M : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow : Tendsto (fun n : ℕ ↦ ((M : ℝ) / ((n : ℝ) + 1)) ^ q.toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hq.ne'] using
        (Real.continuousAt_rpow_const 0 q.toReal (Or.inr hq.le)).tendsto.comp hdiv
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrpow
  have hzero : μ {x | F₀ x = ∞} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound) zero_le
  exact ae_iff.2 (by simpa only [not_lt_top_iff] using hzero)

private lemma ae_convolutionExistsAt_weak_l1 [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (u : Lorentz E₁ q ∞ μ) (v : Lp E₂ 1 μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt (⇑u) (⇑v) x L μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  let F₀ : G → ℝ≥0∞ := (fun t ↦ ‖u t‖ₑ) ⋆ₗ[μ] (fun t ↦ ‖v t‖ₑ)
  have hu_en : eLorentzNorm (fun t ↦ ‖u t‖ₑ) q ∞ μ = eLorentzNorm u q ∞ μ :=
    (equimeasurableENorm_iff.2 fun _ ↦ by simp).eLorentzNorm_eq q ∞
  have hv_en : eLpNorm (fun t ↦ ‖v t‖ₑ) 1 μ = eLpNorm v 1 μ :=
    eLpNorm_eNorm v (Lp.aestronglyMeasurable v)
  have hF₀_lt : eLorentzNorm F₀ q ∞ μ < ∞ := by
    refine (eLorentzNorm_lconvolution_top_right_le (μ := μ) hq1 hqtop
      (Lorentz.aestronglyMeasurable u).eNorm (Lp.aestronglyMeasurable v).eNorm).trans_lt ?_
    rw [hu_en, hv_en]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lorentz.eLorentzNorm_lt_top u))
      (Lp.eLpNorm_lt_top v)
  filter_upwards [ae_lt_top_of_eLorentzNorm_top_lt_top hq0 hqtop hF₀_lt] with x hx
  refine ⟨L.aestronglyMeasurable_comp₂ (Lorentz.aestronglyMeasurable u)
    ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving), ?_⟩
  have hle : (∫⁻ t, ‖L (u t) (v (x - t))‖ₑ ∂μ) ≤ ‖L‖ₑ * F₀ x := by
    rw [show F₀ x = ∫⁻ t, ‖u t‖ₑ * ‖v (-t + x)‖ₑ ∂μ from rfl,
      ← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun t ↦ ?_
    rw [neg_add_eq_sub, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [mul_assoc] using L.le_opNorm₂ (u t) (v (x - t)))
  exact hle.trans_lt (ENNReal.mul_lt_top eNorm_lt_top hx)

private lemma convolution_congr_ae_both [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) {f₁ f₂ : G → E₁} {g₁ g₂ : G → E₂}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) (x : G) :
    (f₁ ⋆[L, μ] g₁) x = (f₂ ⋆[L, μ] g₂) x := by
  have hg_sub : (fun t ↦ g₁ (x - t)) =ᵐ[μ] fun t ↦ g₂ (x - t) :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae_eq_comp hg
  exact integral_congr_ae
    (hf.mp (hg_sub.mono fun t hgt hft ↦ by dsimp only at hgt hft ⊢; rw [hft, hgt]))

/-- **Banach continuous bilinear O'Neil weak-`L^q` convolution operator**
`L^{q,∞}(μ; E₁) →L[𝕜] L¹(μ; E₂) →L[𝕜] L^{q,∞}(μ; F)` (`1 < q < ∞`). -/
def lorentzWeakConvolutionCLM [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) {q : ℝ≥0∞} [Fact (1 < q)] (hqtop : q ≠ ∞) :
    Lorentz E₁ q ∞ μ →L[𝕜] Lp E₂ 1 μ →L[𝕜] Lorentz F q ∞ μ :=
  have hq_real : 1 < q.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop).2 Fact.out
  let C_cal : ℝ := q.toReal / (q.toReal - 1)
  let C_conv : ℝ := 2 * q.toReal / (q.toReal - 1)
  let K : ℝ := C_cal * C_conv * ‖L‖
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith))) (norm_nonneg L)
  let hConv (u : Lorentz E₁ q ∞ μ) (v : Lp E₂ 1 μ) :
      MemLorentz (⇑u ⋆[L, μ] ⇑v) q ∞ μ :=
    memLorentz_convolution_top_right_of_memLp_one L Fact.out hqtop
      (Lorentz.memLorentz u) (Lp.memLp v)
  let toConv (u : Lorentz E₁ q ∞ μ) (v : Lp E₂ 1 μ) : Lorentz F q ∞ μ :=
    (hConv u v).toLorentz (⇑u ⋆[L, μ] ⇑v)
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 toConv
      (fun u₁ u₂ v ↦ Lorentz.ext <| by
        filter_upwards [(hConv (u₁ + u₂) v).coeFn_toLorentz,
          Lorentz.coeFn_add (toConv u₁ v) (toConv u₂ v),
          (hConv u₁ v).coeFn_toLorentz, (hConv u₂ v).coeFn_toLorentz,
          ae_convolutionExistsAt_weak_l1 L Fact.out hqtop u₁ v,
          ae_convolutionExistsAt_weak_l1 L Fact.out hqtop u₂ v] with x h1 h2 h3 h4 hc1 hc2
        dsimp only [toConv, Pi.add_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4,
          convolution_congr_ae_both L (Lorentz.coeFn_add u₁ u₂) ae_eq_rfl x, hc1.add_distrib hc2])
      (fun c u v ↦ Lorentz.ext <| by
        filter_upwards [(hConv (c • u) v).coeFn_toLorentz, Lorentz.coeFn_smul c (toConv u v),
          (hConv u v).coeFn_toLorentz] with x h1 h2 h3
        dsimp only [toConv, Pi.smul_apply] at h1 h2 h3 ⊢
        rw [h1, h2, h3,
          convolution_congr_ae_both L (Lorentz.coeFn_smul c u) ae_eq_rfl x,
          smul_convolution, Pi.smul_apply])
      (fun u v₁ v₂ ↦ Lorentz.ext <| by
        filter_upwards [(hConv u (v₁ + v₂)).coeFn_toLorentz,
          Lorentz.coeFn_add (toConv u v₁) (toConv u v₂),
          (hConv u v₁).coeFn_toLorentz, (hConv u v₂).coeFn_toLorentz,
          ae_convolutionExistsAt_weak_l1 L Fact.out hqtop u v₁,
          ae_convolutionExistsAt_weak_l1 L Fact.out hqtop u v₂] with x h1 h2 h3 h4 hc1 hc2
        dsimp only [toConv, Pi.add_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4,
          convolution_congr_ae_both L ae_eq_rfl (Lp.coeFn_add v₁ v₂) x, hc1.distrib_add hc2])
      (fun c u v ↦ Lorentz.ext <| by
        filter_upwards [(hConv u (c • v)).coeFn_toLorentz, Lorentz.coeFn_smul c (toConv u v),
          (hConv u v).coeFn_toLorentz] with x h1 h2 h3
        dsimp only [toConv, Pi.smul_apply] at h1 h2 h3 ⊢
        rw [h1, h2, h3,
          convolution_congr_ae_both L ae_eq_rfl (Lp.coeFn_smul c v) x,
          convolution_smul, Pi.smul_apply]))
    K fun u v ↦ by
      dsimp only [LinearMap.mk₂_apply, toConv]
      rw [Lorentz.norm_toLorentz, Lorentz.norm_def, Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg hK_nn ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ?_
      have hcal_nn : 0 ≤ C_cal := div_nonneg (by linarith) (by linarith)
      have hconv_nn : 0 ≤ C_conv := div_nonneg (by linarith) (by linarith)
      rw [ENNReal.ofReal_mul (mul_nonneg hK_nn ENNReal.toReal_nonneg), ENNReal.ofReal_mul hK_nn,
        ENNReal.ofReal_mul (mul_nonneg hcal_nn hconv_nn), ENNReal.ofReal_mul hcal_nn, ofReal_norm,
        ENNReal.ofReal_toReal (Lorentz.eMaximalLorentzNorm_ne_top u),
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)]
      calc eMaximalLorentzNorm (⇑u ⋆[L, μ] ⇑v) q ∞ μ
          ≤ ENNReal.ofReal C_cal * eLorentzNorm (⇑u ⋆[L, μ] ⇑v) q ∞ μ := by
            simpa [hqtop, C_cal] using eMaximalLorentzNorm_le_const_mul_eLorentzNorm
              (Fact.out : 1 < q) (le_top : (1 : ℝ≥0∞) ≤ ∞) (⇑u ⋆[L, μ] ⇑v) μ
        _ ≤ ENNReal.ofReal C_cal *
              (ENNReal.ofReal C_conv * ‖L‖ₑ * eLorentzNorm u q ∞ μ * eLpNorm v 1 μ) :=
            mul_le_mul_right (eLorentzNorm_convolution_top_right_le L Fact.out hqtop
              (Lorentz.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)) _
        _ ≤ ENNReal.ofReal C_cal *
              (ENNReal.ofReal C_conv * ‖L‖ₑ * eMaximalLorentzNorm u q ∞ μ * eLpNorm v 1 μ) := by
            gcongr; exact eLorentzNorm_le_eMaximalLorentzNorm u q ∞ μ
        _ = _ := by ring

/-- Almost-everywhere representative of `lorentzWeakConvolutionCLM`. -/
theorem coeFn_lorentzWeakConvolutionCLM [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) {q : ℝ≥0∞} [Fact (1 < q)] (hqtop : q ≠ ∞)
    (u : Lorentz E₁ q ∞ μ) (v : Lp E₂ 1 μ) :
    ⇑(lorentzWeakConvolutionCLM L hqtop u v) =ᵐ[μ] (⇑u ⋆[L, μ] ⇑v) := by
  dsimp only [lorentzWeakConvolutionCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
  exact (memLorentz_convolution_top_right_of_memLp_one L Fact.out hqtop
    (Lorentz.memLorentz u) (Lp.memLp v)).coeFn_toLorentz

end ONeilWeakConvolution

/-! ### Section 3: Power and Barrier Orlicz–Luxemburg Specializations -/

section PowerNFunction

/-- Real-valued **power $N$-function** `t ↦ |t| ^ p` (`1 < p < ∞`), whose associated Young
function `toYoungFunction (powerNFunction p)` coincides identically with `powerYoung p`. -/
def powerNFunction (p : ℝ) (t : ℝ) : ℝ := |t| ^ p

/-- Definitional unfolding of `MeasureTheory.RearrangementInterop.powerNFunction`. -/
theorem powerNFunction_def (p : ℝ) : powerNFunction p = fun t : ℝ ↦ |t| ^ p := (rfl)

/-- Pointwise evaluation of `MeasureTheory.RearrangementInterop.powerNFunction`. -/
@[simp, grind =]
theorem powerNFunction_apply (p : ℝ) (t : ℝ) : powerNFunction p t = |t| ^ p := (rfl)

/-- For every `1 < p < ∞`, `powerNFunction p` (`t ↦ |t| ^ p`) is an $N$-function. -/
theorem isNFunction_powerNFunction {p : ℝ} (hp : 1 < p) : IsNFunction (powerNFunction p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hdiv : IsNFunction (fun t : ℝ ↦ |t| ^ p / p) := isNFunction_rpow_div hp
  have heq : powerNFunction p = fun t : ℝ ↦ p * (|t| ^ p / p) := by
    ext t; simp [powerNFunction, mul_div_cancel₀ _ hp0.ne']
  have hrat : (fun t : ℝ ↦ powerNFunction p t / t) = fun t : ℝ ↦ p * ((|t| ^ p / p) / t) := by
    ext t; rw [heq, mul_div_assoc]
  refine isNFunction_iff.2 ⟨fun t ↦ by simp [powerNFunction], ?_, fun t ↦ ?_, ?_, ?_⟩
  · exact (hdiv.convexOn.smul hp0.le).congr fun t _ ↦ by
      simp [powerNFunction, smul_eq_mul, mul_div_cancel₀ _ hp0.ne']
  · simp [powerNFunction, Real.rpow_eq_zero (abs_nonneg t) hp0.ne']
  · rw [hrat]; simpa using (tendsto_const_nhds (x := p)).mul hdiv.tendsto_div_nhdsWithin_zero
  · rw [hrat]; exact Filter.Tendsto.const_mul_atTop hp0 hdiv.tendsto_div_atTop

/-- Typeclass wrapper supplying `Fact (IsNFunction (powerNFunction p))`
whenever `[Fact (1 < p)]`. -/
instance fact_isNFunction_powerNFunction (p : ℝ) [hp : Fact (1 < p)] :
    Fact (IsNFunction (powerNFunction p)) := ⟨isNFunction_powerNFunction hp.out⟩

/-- `powerNFunction p` satisfies exact Fukagai–Narukawa scaling bounds `ℓ = m = p`. -/
theorem hasScalingBounds_powerNFunction (p : ℝ) :
    HasScalingBounds (powerNFunction p) p p :=
  hasScalingBounds_iff.2 fun _ hρ t ht ↦ by
    simp only [simonenkoLower_def, simonenkoUpper_def, min_self, max_self, powerNFunction_apply,
      abs_of_nonneg hρ, abs_of_nonneg (mul_nonneg hρ ht), Real.mul_rpow hρ ht, mul_comm (t ^ p)]
    exact ⟨le_rfl, le_rfl⟩

/-- Exact bridge `toYoungFunction (powerNFunction p) = powerYoung p` for all `0 ≤ p`. -/
@[simp]
theorem toYoungFunction_powerNFunction {p : ℝ} (hp : 0 ≤ p) :
    toYoungFunction (powerNFunction p) = powerYoung p := by
  ext t
  rw [toYoungFunction_apply, powerNFunction_apply, abs_of_nonneg t.coe_nonneg, powerYoung_apply,
    ← ENNReal.coe_rpow_of_nonneg t hp, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]

end PowerNFunction

section OrliczPowerSpecializations

variable {α 𝕜 E : Type*} [MeasurableSpace α]

/-- Exact `lpNorm` specialization of `luxemburgNorm (powerNFunction p)` (`1 ≤ p < ∞`). -/
theorem luxemburgNorm_powerNFunction [NormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p)
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    luxemburgNorm (powerNFunction p) f μ = lpNorm f (ENNReal.ofReal p) μ := by
  rw [luxemburgNorm_def, toYoungFunction_powerNFunction (zero_le_one.trans hp),
    eLuxemburgNorm_powerYoung hp hf, toReal_eLpNorm]

/-- **Unified Orlicz–Luxemburg specialization to `L^p(μ)`, `L^{p,p}(μ)`, and `L^∞(μ)`.** -/
theorem orlicz_luxemburg_lp_specialization [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm (powerYoung p) f μ = eLpNorm f (ENNReal.ofReal p) μ ∧
      eLuxemburgNorm (powerYoung p) f μ =
        eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal p) μ ∧
      (MemOrlicz (powerYoung p) f μ ↔ MemLp f (ENNReal.ofReal p) μ) ∧
      (MemOrlicz (powerYoung p) f μ ↔
        MemLorentz f (ENNReal.ofReal p) (ENNReal.ofReal p) μ) ∧
      eLuxemburgNorm barrierYoung f μ = eLpNorm f ∞ μ ∧
      (MemOrlicz barrierYoung f μ ↔ MemLp f ∞ μ) :=
  ⟨eLuxemburgNorm_powerYoung hp hf,
    (eLuxemburgNorm_powerYoung hp hf).trans (eLorentzNorm_same_eq_eLpNorm hf _).symm,
    memOrlicz_powerYoung_iff hp,
    (memOrlicz_powerYoung_iff hp).trans (memLorentz_same_iff_memLp f _ μ).symm,
    eLuxemburgNorm_barrierYoung_eq_eLpNorm_top hf, memOrlicz_barrierYoung_iff⟩

/-- **Linear isometric equivalence `OrliczLp E (powerYoung p) ≃ₗᵢ[𝕜] Lp E p`** (`1 ≤ p < ∞`). -/
def orliczLpPowerLinearIsometryEquiv (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (μ : Measure α) :
    OrliczLp E (powerYoung p) (isYoungFunction_powerYoung hp) μ ≃ₗᵢ[𝕜]
      Lp E (ENNReal.ofReal p) μ where
  toFun f := ⟨(f : α →ₘ[μ] E), by
    rw [Lp.mem_Lp_iff_eLpNorm_lt_top,
      ← eLuxemburgNorm_powerYoung hp (OrliczLp.aestronglyMeasurable f)]
    exact OrliczLp.eLuxemburgNorm_lt_top f⟩
  invFun g := ⟨(g : α →ₘ[μ] E), by
    rw [OrliczLp.mem_iff, eLuxemburgNorm_powerYoung hp (Lp.aestronglyMeasurable g)]
    exact Lp.eLpNorm_lt_top g⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' f := by
    rw [Lp.norm_def, OrliczLp.norm_def]
    change (eLpNorm (⇑(f : α →ₘ[μ] E)) (ENNReal.ofReal p) μ).toReal =
      (eLuxemburgNorm (powerYoung p) (⇑(f : α →ₘ[μ] E)) μ).toReal
    rw [eLuxemburgNorm_powerYoung hp (OrliczLp.aestronglyMeasurable f)]

/-- **Linear isometric equivalence `OrliczLp E barrierYoung ≃ₗᵢ[𝕜] Lp E ∞`.** -/
def orliczLpBarrierLinearIsometryEquiv (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : Measure α) :
    OrliczLp E barrierYoung isYoungFunction_barrierYoung μ ≃ₗᵢ[𝕜] Lp E ∞ μ where
  toFun f := ⟨(f : α →ₘ[μ] E), by
    rw [Lp.mem_Lp_iff_eLpNorm_lt_top,
      ← eLuxemburgNorm_barrierYoung_eq_eLpNorm_top (OrliczLp.aestronglyMeasurable f)]
    exact OrliczLp.eLuxemburgNorm_lt_top f⟩
  invFun g := ⟨(g : α →ₘ[μ] E), by
    rw [OrliczLp.mem_iff, eLuxemburgNorm_barrierYoung_eq_eLpNorm_top (Lp.aestronglyMeasurable g)]
    exact Lp.eLpNorm_lt_top g⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' f := by
    rw [Lp.norm_def, OrliczLp.norm_def]
    change (eLpNorm (⇑(f : α →ₘ[μ] E)) ∞ μ).toReal =
      (eLuxemburgNorm barrierYoung (⇑(f : α →ₘ[μ] E)) μ).toReal
    rw [eLuxemburgNorm_barrierYoung_eq_eLpNorm_top (OrliczLp.aestronglyMeasurable f)]

/-- **Linear isometric equivalence `OrliczSpace E (powerNFunction p) μ ≃ₗᵢ[𝕜] Lp E p μ`**
(`1 < p < ∞`). -/
def orliczSpacePowerLinearIsometryEquiv (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ) [hp : Fact (1 < p)] [Fact (1 ≤ ENNReal.ofReal p)] (μ : Measure α) :
    OrliczSpace E (powerNFunction p) μ ≃ₗᵢ[𝕜] Lp E (ENNReal.ofReal p) μ where
  toFun f := ⟨(f : α →ₘ[μ] E), by
    rw [Lp.mem_Lp_iff_eLpNorm_lt_top,
      ← eLuxemburgNorm_powerYoung hp.out.le (OrliczSpace.aestronglyMeasurable f),
      ← toYoungFunction_powerNFunction (zero_le_one.trans hp.out.le)]
    exact OrliczSpace.eLuxemburgNorm_lt_top f⟩
  invFun g := ⟨(g : α →ₘ[μ] E), by
    rw [OrliczSpace.mem_iff, toYoungFunction_powerNFunction (zero_le_one.trans hp.out.le),
      eLuxemburgNorm_powerYoung hp.out.le (Lp.aestronglyMeasurable g)]
    exact Lp.eLpNorm_lt_top g⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' f := by
    rw [Lp.norm_def, OrliczSpace.norm_def, luxemburgNorm_def]
    change (eLpNorm (⇑(f : α →ₘ[μ] E)) (ENNReal.ofReal p) μ).toReal =
      (eLuxemburgNorm (toYoungFunction (powerNFunction p)) (⇑(f : α →ₘ[μ] E)) μ).toReal
    rw [toYoungFunction_powerNFunction (zero_le_one.trans hp.out.le),
      eLuxemburgNorm_powerYoung hp.out.le (OrliczSpace.aestronglyMeasurable f)]

/-- **Continuous linear equivalence `OrliczSpace E (powerNFunction p) μ ≃L[𝕜] Lorentz E p p μ`**
(`1 < p < ∞`). -/
def orliczSpacePowerEquivLorentz (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ) [Fact (1 < p)] [Fact (1 < ENNReal.ofReal p)] (μ : Measure α) :
    OrliczSpace E (powerNFunction p) μ ≃L[𝕜]
      Lorentz E (ENNReal.ofReal p) (ENNReal.ofReal p) μ :=
  (orliczSpacePowerLinearIsometryEquiv 𝕜 E p μ).toContinuousLinearEquiv.trans
    (Lorentz.equivLp 𝕜 E (ENNReal.ofReal p) μ).symm

end OrliczPowerSpecializations

/-! ### Section 4: Finite-Measure Exponential and Simonenko Orlicz ↔ Lorentz Inclusions -/

section OrliczLorentzInclusions

private lemma pow_div_factorial_le_exp_sub_one {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    u ^ n / (n.factorial : ℝ) ≤ Real.exp u - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg hu (n + 1)
  rw [Finset.sum_range_succ'] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.2 (Nat.sub_lt hn zero_lt_one)
  have hterm : u ^ n / (n.factorial : ℝ) ≤
      ∑ k ∈ Finset.range n, u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [show u ^ n / (n.factorial : ℝ) = u ^ ((n - 1) + 1) / (((n - 1) + 1).factorial : ℝ) by
      rw [Nat.sub_add_cancel hn]]
    exact Finset.single_le_sum (f := fun k : ℕ ↦ u ^ (k + 1) / ((k + 1).factorial : ℝ))
      (fun k _ ↦ by positivity) hmem
  linarith

/-- **Moment domination of `L^n(μ)` by `expYoung` on arbitrary measure spaces (`n ≥ 1`).** -/
theorem eLpNorm_nat_le_eLuxemburgNorm_expYoung {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {n : ℕ} (hn : 1 ≤ n) {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (n : ℝ≥0∞) μ ≤
      ((n.factorial : ℝ≥0∞) ^ (1 / (n : ℝ))) * eLuxemburgNorm expYoung f μ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans_le hn)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans_le hn).ne'
  have hfac_pos : (0 : ℝ≥0∞) < (n.factorial : ℝ≥0∞) ^ (1 / (n : ℝ)) :=
    ENNReal.rpow_pos (Nat.cast_pos.2 (Nat.factorial_pos n)) (ENNReal.natCast_ne_top _)
  rcases eq_or_ne (eLuxemburgNorm expYoung f μ) 0 with h0 | hne0
  · have hae : (fun x ↦ ‖f x‖ₑ ^ (n : ℝ)) =ᵐ[μ] 0 :=
      ((eLuxemburgNorm_eq_zero_iff isYoungFunction_expYoung hf).1 h0).mono fun x hx ↦ by
        dsimp only [Pi.zero_apply] at hx ⊢
        rw [← ofReal_norm, hx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hn_pos]
    rw [h0, mul_zero, eLpNorm_eq_lintegral_rpow_eNorm_toReal hn0 (ENNReal.natCast_ne_top n) hf,
      ENNReal.toReal_natCast, lintegral_congr_ae hae]
    simp [zero_lt_one.trans_le hn]
  rcases eq_or_ne (eLuxemburgNorm expYoung f μ) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top hfac_pos.ne']; exact le_top
  set c : ℝ≥0 := (eLuxemburgNorm expYoung f μ).toNNReal
  have hc_coe : (c : ℝ≥0∞) = eLuxemburgNorm expYoung f μ := ENNReal.coe_toNNReal hfin
  have hc0 : 0 < c := ENNReal.coe_pos.1 (hc_coe.symm ▸ pos_iff_ne_zero.2 hne0)
  have hint : ∫⁻ x, expYoung (‖f x‖₊ / c) ∂μ ≤ 1 :=
    lintegral_div_eLuxemburgNorm_le_one isYoungFunction_expYoung hf hne0 hfin
  have hpt : ∀ x, ((‖f x‖ₑ / (c : ℝ≥0∞)) ^ (n : ℝ)) / (n.factorial : ℝ≥0∞) ≤
      expYoung (‖f x‖₊ / c) := fun x ↦ by
    have hreal := pow_div_factorial_le_exp_sub_one (‖f x‖₊ / c : ℝ≥0).coe_nonneg hn
    rw [expYoung_apply]
    refine (?_ : _ = ENNReal.ofReal (((‖f x‖₊ / c : ℝ≥0) : ℝ) ^ n / n.factorial)).trans_le
      (ENNReal.ofReal_le_ofReal hreal)
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (Nat.factorial_pos n)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_div hc0.ne',
      eNorm_eq_nnNorm, ENNReal.rpow_natCast]
  have hcp_ne0 : ((c : ℝ≥0∞) ^ (n : ℝ) * (n.factorial : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc0) ENNReal.coe_ne_top).ne'
      (Nat.cast_pos.2 (Nat.factorial_pos n)).ne'
  have hcp_top : ((c : ℝ≥0∞) ^ (n : ℝ) * (n.factorial : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hn_pos.le ENNReal.coe_ne_top)
      (ENNReal.natCast_ne_top _)
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (n : ℝ) ∂μ ≤ (n.factorial : ℝ≥0∞) * (c : ℝ≥0∞) ^ (n : ℝ) := by
    have h1 :
        (((c : ℝ≥0∞) ^ (n : ℝ) * (n.factorial : ℝ≥0∞))⁻¹) * ∫⁻ x, ‖f x‖ₑ ^ (n : ℝ) ∂μ ≤ 1 := by
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hcp_ne0)]
      refine (lintegral_mono fun x ↦ ?_).trans hint
      refine (?_ : _ = ((‖f x‖ₑ / (c : ℝ≥0∞)) ^ (n : ℝ)) / (n.factorial : ℝ≥0∞)).trans_le (hpt x)
      rw [ENNReal.div_rpow_of_nonneg _ _ hn_pos.le, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc0) ENNReal.coe_ne_top).ne')
          (Or.inl (ENNReal.rpow_ne_top_of_nonneg hn_pos.le ENNReal.coe_ne_top)),
        mul_comm, mul_assoc]
    rwa [ENNReal.inv_mul_le_iff hcp_ne0 hcp_top, mul_one, mul_comm] at h1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hn0 (ENNReal.natCast_ne_top n) hf,
    ENNReal.toReal_natCast, ← hc_coe]
  have hr := ENNReal.rpow_le_rpow hlint (one_div_pos.2 hn_pos).le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hn_pos).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hn_pos.ne', ENNReal.rpow_one] at hr

/-- **Finite-measure exponential Orlicz inclusion `MemOrlicz expYoung ↪ MemLorentz · p q`**
for all `0 < p < ∞` and `0 < q ≤ ∞`. -/
theorem memLorentz_of_memOrlicz_expYoung {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {μ : Measure α} (hμ : μ univ ≠ ∞)
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0)
    {f : α → E} (hf : MemOrlicz expYoung f μ) : MemLorentz f p q μ := by
  obtain ⟨hfm, hflt⟩ := memOrlicz_iff.1 hf
  let N : ℕ := Nat.floor p.toReal + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans_le hN1).ne'
  have hp_lt_N : p < (N : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hptop, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.2 (zero_lt_one.trans_le hN1))).2
      (by dsimp [N]; push_cast; exact Nat.lt_floor_add_one p.toReal)
  have hmemN : MemLorentz f N N μ := memLorentz_iff.2 ⟨hfm, by
    rw [eLorentzNorm_same_eq_eLpNorm hfm N]
    exact (eLpNorm_nat_le_eLuxemburgNorm_expYoung hN1 hfm).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)) hflt)⟩
  exact hmemN.mono_primary hμ hp0 hp_lt_N hq0 hN0

/-- **Continuous linear embedding `OrliczLp E expYoung ↪ Lorentz E p q μ`** on any finite
measure space (`1 < p < ∞`, `1 ≤ q ≤ ∞`, `μ univ ≠ ∞`). -/
def orliczLpExpToLorentzCLM {α : Type*} (𝕜 E : Type*) [MeasurableSpace α]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q)] (hptop : p ≠ ∞)
    {μ : Measure α} (hμ : μ univ ≠ ∞) :
    OrliczLp E expYoung isYoungFunction_expYoung μ →L[𝕜] Lorentz E p q μ :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 Fact.out
  let N : ℕ := Nat.floor p.toReal + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans_le hN1).ne'
  have hp_lt_N : p < (N : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hptop, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.2 (zero_lt_one.trans_le hN1))).2
      (by dsimp [N]; push_cast; exact Nat.lt_floor_add_one p.toReal)
  let Cg : ℝ≥0∞ := garlingEmbeddingConst p N q N (μ univ)
  have hCg_lt : Cg < ∞ := garlingEmbeddingConst_lt_top hp0 hp_lt_N hμ
  let Cfac : ℝ := (N.factorial : ℝ) ^ (1 / (N : ℝ))
  let K : ℝ := p.toReal / (p.toReal - 1) * Cg.toReal * Cfac
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
    ENNReal.toReal_nonneg) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.1, by
        rw [Lorentz.mem_Lorentz_iff_memLorentz]
        exact memLorentz_of_memOrlicz_expYoung hμ hp0 hptop hq0 (OrliczLp.memOrlicz u)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    K fun u ↦ by
      rw [Lorentz.norm_def, OrliczLp.norm_def]
      change (eMaximalLorentzNorm (⇑u) p q μ).toReal ≤ K * (eLuxemburgNorm expYoung (⇑u) μ).toReal
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK_nn ENNReal.toReal_nonneg) ?_
      have hcal_nn : 0 ≤ p.toReal / (p.toReal - 1) := div_nonneg (by linarith) (by linarith)
      have hfac_eq : ENNReal.ofReal Cfac = (N.factorial : ℝ≥0∞) ^ (1 / (N : ℝ)) := by
        dsimp [Cfac]
        rw [← ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.2 (Nat.factorial_pos N)),
          ENNReal.ofReal_natCast]
      rw [ENNReal.ofReal_mul hK_nn,
        ENNReal.ofReal_mul (mul_nonneg hcal_nn ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul hcal_nn, ENNReal.ofReal_toReal hCg_lt.ne, hfac_eq,
        ENNReal.ofReal_toReal (OrliczLp.eLuxemburgNorm_ne_top u)]
      calc eMaximalLorentzNorm (⇑u) p q μ
          ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLorentzNorm (⇑u) p q μ := by
            simpa [hptop] using eMaximalLorentzNorm_le_const_mul_eLorentzNorm
              (Fact.out : 1 < p) (Fact.out : 1 ≤ q) (⇑u) μ
        _ ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) * (Cg * eLorentzNorm (⇑u) N N μ) :=
            mul_le_mul_right (eLorentzNorm_le_of_primary_lt u hp0 hp_lt_N hq0 hN0 hμ) _
        _ = ENNReal.ofReal (p.toReal / (p.toReal - 1)) * (Cg * eLpNorm (⇑u) N μ) := by
            rw [eLorentzNorm_same_eq_eLpNorm (OrliczLp.aestronglyMeasurable u) N]
        _ ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
              (Cg * (((N.factorial : ℝ≥0∞) ^ (1 / (N : ℝ))) * eLuxemburgNorm expYoung (⇑u) μ)) :=
            mul_le_mul_right (mul_le_mul_right
              (eLpNorm_nat_le_eLuxemburgNorm_expYoung hN1 (OrliczLp.aestronglyMeasurable u)) _) _
        _ = _ := by ring

/-- **Lower Simonenko scaling embedding `L^Φ(μ) ↪ L^ℓ(μ)` on finite measure spaces.** -/
theorem eLpNorm_le_const_mul_eLuxemburgNorm_of_scaling {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m)
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal ℓ) μ ≤
      (((ENNReal.ofReal (Φ 1))⁻¹ + μ univ) ^ (1 / ℓ)) *
        eLuxemburgNorm (toYoungFunction Φ) f μ := by
  have hΦ1_pos : 0 < Φ 1 := hΦ.pos_of_ne_zero one_ne_zero
  have hΦ1_en_pos : 0 < ENNReal.ofReal (Φ 1) := ENNReal.ofReal_pos.2 hΦ1_pos
  have hK_pos : 0 < ((ENNReal.ofReal (Φ 1))⁻¹ + μ univ) ^ (1 / ℓ) := by
    have hinv_pos : 0 < (ENNReal.ofReal (Φ 1))⁻¹ := ENNReal.inv_pos.2 ENNReal.ofReal_ne_top
    by_cases htop : (ENNReal.ofReal (Φ 1))⁻¹ + μ univ = ∞
    · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hℓ)]; exact ENNReal.zero_lt_top
    · exact ENNReal.rpow_pos (lt_of_lt_of_le hinv_pos le_self_add) htop
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Φ) f μ) 0 with h0 | hne0
  · have hae : (fun x ↦ ‖f x‖ₑ ^ ℓ) =ᵐ[μ] 0 :=
      ((eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hf).1 h0).mono fun x hx ↦ by
        dsimp only [Pi.zero_apply] at hx ⊢
        rw [← ofReal_norm, hx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hℓ]
    rw [h0, mul_zero, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hℓ).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hℓ.le, lintegral_congr_ae hae]
    simp [hℓ]
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Φ) f μ) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top hK_pos.ne']; exact le_top
  set c : ℝ≥0 := (eLuxemburgNorm (toYoungFunction Φ) f μ).toNNReal
  have hc_coe : (c : ℝ≥0∞) = eLuxemburgNorm (toYoungFunction Φ) f μ := ENNReal.coe_toNNReal hfin
  have hc0 : 0 < c := ENNReal.coe_pos.1 (hc_coe.symm ▸ pos_iff_ne_zero.2 hne0)
  have hint : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ ≤ 1 :=
    lintegral_div_eLuxemburgNorm_le_one hΦ.isYoungFunction hf hne0 hfin
  have hpt : ∀ u : ℝ, 0 ≤ u → Φ 1 * u ^ ℓ ≤ Φ u + Φ 1 := fun u hu ↦ by
    rcases le_or_gt 1 u with hu1 | hu1
    · have h1 := (hasScalingBounds_iff.1 hsc 1 zero_le_one u hu).1
      rw [one_mul, simonenkoLower_of_one_le hℓm hu1, mul_comm] at h1; linarith [hΦ1_pos]
    · have h1 : u ^ ℓ ≤ 1 := Real.rpow_le_one hu hu1.le hℓ.le; nlinarith [hΦ.nonneg u, hΦ1_pos]
  have hcp0 : (c : ℝ≥0∞) ^ ℓ ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc0) ENNReal.coe_ne_top).ne'
  have hcp_top : (c : ℝ≥0∞) ^ ℓ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hℓ.le ENNReal.coe_ne_top
  have hlint_u : ENNReal.ofReal (Φ 1) * ((c : ℝ≥0∞) ^ ℓ)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ ℓ ∂μ ≤
      1 + ENNReal.ofReal (Φ 1) * μ univ := by
    rw [← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hcp0))]
    have hsum : (∫⁻ x, (toYoungFunction Φ (‖f x‖₊ / c) + ENNReal.ofReal (Φ 1)) ∂μ) ≤
        1 + ENNReal.ofReal (Φ 1) * μ univ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const]; exact add_le_add_left hint _
    refine (lintegral_mono fun x ↦ ?_).trans hsum
    have hu_le := ENNReal.ofReal_le_ofReal (hpt ((‖f x‖₊ / c : ℝ≥0) : ℝ) (NNReal.coe_nonneg _))
    rw [ENNReal.ofReal_add (hΦ.nonneg _) hΦ1_pos.le, ← toYoungFunction_apply,
      ENNReal.ofReal_mul hΦ1_pos.le, ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hℓ.le,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_div hc0.ne', ← eNorm_eq_nnNorm,
      ENNReal.div_rpow_of_nonneg _ _ hℓ.le, div_eq_mul_inv] at hu_le
    exact hu_le.trans_eq' (by ring)
  have hlint_f : ∫⁻ x, ‖f x‖ₑ ^ ℓ ∂μ ≤
      ((ENNReal.ofReal (Φ 1))⁻¹ + μ univ) * (c : ℝ≥0∞) ^ ℓ := by
    have h1 := mul_le_mul_right hlint_u (ENNReal.ofReal (Φ 1))⁻¹
    rw [← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel hΦ1_en_pos.ne' ENNReal.ofReal_ne_top, one_mul,
      mul_add, mul_one, ← mul_assoc (ENNReal.ofReal (Φ 1))⁻¹,
      ENNReal.inv_mul_cancel hΦ1_en_pos.ne' ENNReal.ofReal_ne_top, one_mul] at h1
    rwa [ENNReal.inv_mul_le_iff hcp0 hcp_top, mul_comm] at h1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hℓ).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hℓ.le, ← hc_coe]
  have hr := ENNReal.rpow_le_rpow hlint_f (one_div_pos.2 hℓ).le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hℓ).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hℓ.ne', ENNReal.rpow_one] at hr

/-- **Upper Simonenko scaling embedding `L^m(μ) ↪ L^Φ(μ)` on finite measure spaces.** -/
theorem eLuxemburgNorm_le_const_mul_eLpNorm_of_scaling {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m)
    {μ : Measure α} (hμ : μ univ ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, AEStronglyMeasurable f μ →
      eLuxemburgNorm (toYoungFunction Φ) f μ ≤ C * eLpNorm f (ENNReal.ofReal m) μ := by
  have hm : 0 < m := lt_of_lt_of_le hℓ hℓm
  have hΦ1_pos : 0 < Φ 1 := hΦ.pos_of_ne_zero one_ne_zero
  let θ : ℝ := min 1 (1 / (2 * (Φ 1 * (μ univ).toReal + 1)))
  have hθ_pos : 0 < θ := lt_min zero_lt_one (by positivity)
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  let B : ℝ := max 1 ((2 * θ * Φ 1) ^ (1 / m))
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let K : ℝ≥0 := ⟨B / θ, div_nonneg hB_pos.le hθ_pos.le⟩
  have hK_pos : 0 < K := div_pos hB_pos hθ_pos
  refine ⟨(K : ℝ≥0∞), ENNReal.coe_ne_top, fun f hf ↦ ?_⟩
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal m) μ) 0 with h0 | hne0
  · have hae : (fun x ↦ ‖f x‖) =ᵐ[μ] 0 := by
      have hae_en : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := by
        have hlint0 : ∫⁻ x, ‖f x‖ₑ ^ m ∂μ = 0 := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hm).ne'
            ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hm.le, ENNReal.rpow_eq_zero_iff] at h0
          rcases h0 with ⟨h0, _⟩ | ⟨_, hneg⟩
          · exact h0
          · linarith [one_div_pos.2 hm]
        filter_upwards [(lintegral_eq_zero_iff' (hf.eNorm.pow_const m)).1 hlint0] with x hx
        rcases ENNReal.rpow_eq_zero_iff.1 hx with ⟨hx0, _⟩ | ⟨_, hneg⟩
        · exact hx0
        · linarith [hm]
      filter_upwards [hae_en] with x hx; rw [← toReal_eNorm, hx, ENNReal.toReal_zero]; rfl
    rw [h0, mul_zero, (eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hf).2 hae]
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal m) μ) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.coe_pos.2 hK_pos).ne']; exact le_top
  lift eLpNorm f (ENNReal.ofReal m) μ to ℝ≥0 using hfin with s hs
  have hs0 : 0 < s := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hne0)
  let c : ℝ≥0 := K * s; have hc0 : 0 < c := mul_pos hK_pos hs0
  rw [← ENNReal.coe_mul]
  refine (eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hf hc0).2 ?_
  have hpt_θ : ∀ v : ℝ, 0 ≤ v → Φ (θ * v) ≤ θ * Φ 1 * v ^ m + θ * Φ 1 := fun v hv ↦ by
    have hconv : Φ (θ * v) ≤ θ * Φ v := by
      rcases eq_or_lt_of_le hv with rfl | hv_pos
      · simp [hΦ.map_zero]
      · have h := hΦ.le_div_mul_of_le (mul_nonneg hθ_pos.le hv)
          (mul_le_of_le_one_left hv hθ_le1) hv_pos
        rwa [mul_div_cancel_right₀ _ hv_pos.ne'] at h
    have hv_up : Φ v ≤ Φ 1 * v ^ m + Φ 1 := by
      rcases le_or_gt 1 v with hv1 | hv1
      · have h1 := (hasScalingBounds_iff.1 hsc 1 zero_le_one v hv).2
        rw [one_mul, simonenkoUpper_of_one_le hℓm hv1, mul_comm] at h1; linarith [hΦ1_pos]
      · have h1 := hΦ.strictMonoOn_Ici.monotoneOn hv zero_le_one hv1.le
        linarith [mul_nonneg hΦ1_pos.le (Real.rpow_nonneg hv m)]
    nlinarith [hθ_pos]
  have hBM : 2 * θ * Φ 1 ≤ B ^ m := by
    have hp := Real.rpow_le_rpow (by positivity) (le_max_right _ _ : (2 * θ * Φ 1) ^ (1 / m) ≤ B)
      hm.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hm.ne', Real.rpow_one] at hp
  have hterm2 : ENNReal.ofReal (θ * Φ 1) * μ univ ≤ ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_toReal hμ, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hθ_b : θ ≤ 1 / (2 * (Φ 1 * (μ univ).toReal + 1)) := min_le_right _ _
    have hden_pos : 0 < 2 * (Φ 1 * (μ univ).toReal + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hθ_b
      (mul_nonneg hΦ1_pos.le (ENNReal.toReal_nonneg : 0 ≤ (μ univ).toReal))
    refine (by ring : θ * Φ 1 * (μ univ).toReal = θ * (Φ 1 * (μ univ).toReal)).trans_le
      (hmul.trans ?_)
    rw [one_div_mul_eq_div, div_le_div_iff₀ hden_pos two_pos]; linarith
  have hlint_s : ∫⁻ x, ‖f x‖ₑ ^ m ∂μ = (s : ℝ≥0∞) ^ m := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hm).ne'
      ENNReal.ofReal_ne_top hf
    rw [← hs, ENNReal.toReal_ofReal hm.le] at he
    have hr := (congrArg (fun z : ℝ≥0∞ ↦ z ^ m) he).symm
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hm.ne', ENNReal.rpow_one] at hr
  have hrew : ∀ x, toYoungFunction Φ (‖f x‖₊ / c) ≤
      ENNReal.ofReal (θ * Φ 1 / (B ^ m * (s : ℝ) ^ m)) * ‖f x‖ₑ ^ m +
        ENNReal.ofReal (θ * Φ 1) := fun x ↦ by
    have hdiv_eq : ((‖f x‖₊ / c : ℝ≥0) : ℝ) = θ * (‖f x‖ / (B * (s : ℝ))) := by
      have hc_eq : (c : ℝ) = B / θ * (s : ℝ) := NNReal.coe_mul K s
      rw [NNReal.coe_div, coe_nnNorm, hc_eq]
      field_simp [hB_pos.ne', hθ_pos.ne', (NNReal.coe_pos.2 hs0).ne']
    rw [toYoungFunction_apply, hdiv_eq]
    refine (ENNReal.ofReal_le_ofReal
      (hpt_θ (‖f x‖ / (B * s)) (div_nonneg (norm_nonneg _) (by positivity)))).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      Real.div_rpow (norm_nonneg _) (by positivity), Real.mul_rpow hB_pos.le s.coe_nonneg,
      mul_div_assoc', ← div_mul_eq_mul_div, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hm.le, ofReal_norm]
  refine (lintegral_mono hrew).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlint_s]
  have hterm1 : ENNReal.ofReal (θ * Φ 1 / (B ^ m * (s : ℝ) ^ m)) * (s : ℝ≥0∞) ^ m ≤
      ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := s),
      ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.2 hs0), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsp : (s : ℝ) ^ m ≠ 0 := (Real.rpow_pos_of_pos (NNReal.coe_pos.2 hs0) m).ne'
    have hBp : 0 < B ^ m := Real.rpow_pos_of_pos hB_pos m
    calc θ * Φ 1 / (B ^ m * (s : ℝ) ^ m) * (s : ℝ) ^ m
        = θ * Φ 1 / B ^ m := by field_simp [hsp, hBp.ne']
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hBp two_pos]; linarith
  refine (add_le_add hterm1 hterm2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num

/-- **Bidirectional finite-measure Lorentz ↔ Orlicz inclusion under Simonenko scaling bounds.** -/
theorem finiteMeasure_lorentz_orlicz_inclusion {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m)
    {μ : Measure α} (hμ : μ univ ≠ ∞) (f : α → E) :
    (∀ {p₂ q₂ : ℝ≥0∞}, ENNReal.ofReal m < p₂ → q₂ ≠ 0 →
      MemLorentz f p₂ q₂ μ → MemOrlicz (toYoungFunction Φ) f μ) ∧
    (∀ {p₁ q₁ : ℝ≥0∞}, p₁ ≠ 0 → p₁ < ENNReal.ofReal ℓ → q₁ ≠ 0 →
      MemOrlicz (toYoungFunction Φ) f μ → MemLorentz f p₁ q₁ μ) := by
  have hm : 0 < m := lt_of_lt_of_le hℓ hℓm
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  have hℓ0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.2 hℓ).ne'
  refine ⟨fun {p₂ q₂} hp₂ hq₂ hf ↦ ?_, fun {p₁ q₁} hp₁0 hp₁ hq₁0 hf ↦ ?_⟩
  · have hmem_m : MemLorentz f (ENNReal.ofReal m) (ENNReal.ofReal m) μ :=
      hf.mono_primary hμ hm0 hp₂ hm0 hq₂
    have hlp_m : MemLp f (ENNReal.ofReal m) μ := (memLorentz_same_iff_memLp f _ μ).1 hmem_m
    obtain ⟨C, hC, hbound⟩ :=
      eLuxemburgNorm_le_const_mul_eLpNorm_of_scaling (E := E) hΦ hℓ hℓm hsc hμ
    exact memOrlicz_iff.2 ⟨hlp_m.aestronglyMeasurable,
      (hbound f hlp_m.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top hC.lt_top hlp_m.eLpNorm_lt_top)⟩
  · obtain ⟨hfm, hflt⟩ := memOrlicz_iff.1 hf
    have hmem_ℓ : MemLorentz f (ENNReal.ofReal ℓ) (ENNReal.ofReal ℓ) μ := memLorentz_iff.2 ⟨hfm, by
      rw [eLorentzNorm_same_eq_eLpNorm hfm _]
      exact (eLpNorm_le_const_mul_eLuxemburgNorm_of_scaling hΦ hℓ hℓm hsc hfm).trans_lt <|
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.2 hℓ).le
          (ENNReal.add_ne_top.2
            ⟨ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (hΦ.pos_of_ne_zero one_ne_zero)).ne', hμ⟩))
          hflt⟩
    exact hmem_ℓ.mono_primary hμ hp₁0 hp₁ hq₁0 hℓ0

/-- **Lorentz regularity of `W1Phi` Orlicz–Sobolev domains on bounded open sets.** -/
theorem w1Phi_value_gradient_memLorentz
    {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [BorelSpace V] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {μ : Measure V} [μ.IsAddHaarMeasure] {Ω : Opens V} (hΩ : Bornology.IsBounded (Ω : Set V))
    (u : PaperLib.MeasureTheory.W1Phi V Φ μ Ω) :
    (∀ {q : ℝ≥0∞}, 1 ≤ q →
      MemLorentz u.value 1 q (μ.restrict Ω) ∧ MemLorentz u.gradient 1 q (μ.restrict Ω)) ∧
    (∀ {ℓ m : ℝ}, 0 < ℓ → ℓ ≤ m → HasScalingBounds Φ ℓ m →
      ∀ {p q : ℝ≥0∞}, p ≠ 0 → p < ENNReal.ofReal ℓ → q ≠ 0 →
        MemLorentz u.value p q (μ.restrict Ω) ∧ MemLorentz u.gradient p q (μ.restrict Ω)) := by
  have hμ_fin : (μ.restrict (Ω : Set V)) univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top.ne
  refine ⟨fun {q} hq ↦ ?_, fun {ℓ m} hℓ hℓm hsc {p q} hp0 hp hq0 ↦ ?_⟩
  · have hv1 : MemLorentz u.value 1 1 (μ.restrict Ω) :=
      (memLorentz_same_iff_memLp _ 1 _).2
        (PaperLib.MeasureTheory.W1Phi.memLp_one_restrict_self hΩ u.value)
    have hg1 : MemLorentz u.gradient 1 1 (μ.restrict Ω) :=
      (memLorentz_same_iff_memLp _ 1 _).2
        (PaperLib.MeasureTheory.W1Phi.memLp_one_restrict_self hΩ u.gradient)
    exact ⟨hv1.mono_exponent one_ne_zero ENNReal.one_ne_top one_ne_zero hq,
      hg1.mono_exponent one_ne_zero ENNReal.one_ne_top one_ne_zero hq⟩
  · exact ⟨(finiteMeasure_lorentz_orlicz_inclusion hΦ.out hℓ hℓm hsc hμ_fin u.value).2
        hp0 hp hq0 (OrliczSpace.memOrlicz u.value),
      (finiteMeasure_lorentz_orlicz_inclusion hΦ.out hℓ hℓm hsc hμ_fin u.gradient).2
        hp0 hp hq0 (OrliczSpace.memOrlicz u.gradient)⟩

end OrliczLorentzInclusions

/-! ### Section 5: Non-Vacuity Witness for the Exponential Orlicz–Lorentz Hierarchy -/

section Witnesses

/-- **Exponential Orlicz–Lorentz hierarchy witness on `((0, 1), dx)`.** -/
theorem exists_expOrlicz_lorentz_hierarchy_witness :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    ¬ SatisfiesDelta2 expYoung ∧
      ∃ f : ℝ → ℝ, MemOrlicz expYoung f μ ∧ orliczModular expYoung ((2 : ℝ) • f) μ = ∞ ∧
        ∀ (p q : ℝ≥0∞), p ≠ 0 → p ≠ ∞ → q ≠ 0 → MemLorentz f p q μ := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ : μ univ ≠ ∞ := by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp
  refine ⟨not_satisfiesDelta2_expYoung, expSeparationProfile,
    memOrlicz_expYoung_expSeparationProfile,
    orliczModular_expYoung_two_smul_expSeparationProfile_eq_top,
    fun p q hp0 hptop hq0 ↦
      memLorentz_of_memOrlicz_expYoung hμ hp0 hptop hq0 memOrlicz_expYoung_expSeparationProfile⟩

end Witnesses

end MeasureTheory.RearrangementInterop
