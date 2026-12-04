module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Factorization
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import PaperLib.Analysis.BanachLocalTheory.ComplexDvoretzky
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Pietsch Domination, Canonical Factorization, and Hilbert–Schmidt Coincidence

Structural theory of absolutely `p`-summing operators (`1 ≤ p ≤ ∞`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`)
(`\label{sec:pietsch_factorization}`):
1. Banach operator ideal `Π_p(E, F)` (`IsAbsolutelyPSumming`), monotonicity, ideal stability,
   and completeness.
2. Weak-star dual unit ball Pietsch domination (`pietsch_domination_probabilityMeasure_ofReal` and
   `pietsch_domination_probabilityMeasure`) and canonical Hahn–Banach factorization
   `E →ₗᵢ[𝕜] C(B_{E*}, 𝕜) →L[𝕜] Lp 𝕜 p ν →L[𝕜] F` (`pietsch_factorization_continuousMap_lp`).
3. Hilbert–Schmidt coincidence `Π_2(H₁, H₂) ≃ₗᵢ[𝕜] HS(H₁, H₂)` (`hilbertSchmidt_eq_twoSumming`)
   and the Dvoretzky–Rogers theorem (`dvoretzkyRogers_id_summing_iff_finiteDimensional`), plus
   separating positive and negative witnesses.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators ENNReal InnerProductSpace NNReal lp

namespace Analysis.SchauderPietschType

/-! ### 1. Banach Operator Ideal `Π_p(E, F)` -/

section Ideal

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- An operator `T : E →L[𝕜] F` is absolutely `p`-summing (`1 ≤ p ≤ ∞`) when it lies in
`TauCeti.absolutelySummingOperators 𝕜 p E F`. -/
def IsAbsolutelyPSumming (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) : Prop :=
  T ∈ TauCeti.absolutelySummingOperators 𝕜 p E F

/-- Definitional unfolding of `IsAbsolutelyPSumming`. -/
theorem isAbsolutelyPSumming_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T ↔ T ∈ TauCeti.absolutelySummingOperators 𝕜 p E F := Iff.rfl

/-- An operator is `p`-summing iff its `p`-summing extended norm is finite. -/
theorem isAbsolutelyPSumming_iff_summingENorm_lt_top (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : E →L[𝕜] F) : IsAbsolutelyPSumming p T ↔ T.summingENorm p < ∞ :=
  TauCeti.mem_absolutelySummingOperators

/-- Finite-tuple inequality characterization of `IsAbsolutelyPSumming`. -/
theorem isAbsolutelyPSumming_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp p (fun i ↦ T (x i))‖ ≤ C * TauCeti.weakLpNorm (𝕜 := 𝕜) p x :=
  TauCeti.mem_absolutelySummingOperators_iff

/-- Real-power characterization of `IsAbsolutelyPSumming` for finite `p < ∞`. -/
theorem isAbsolutelyPSumming_iff_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
      (∑ i : Fin n, ‖T (x i)‖ ^ p.toReal) ^ (1 / p.toReal) ≤
        C * TauCeti.weakLpNorm (𝕜 := 𝕜) p x := by
  have hp_pos : 0 < p.toReal := (ENNReal.toReal_pos_iff_ne_top p).2 hp
  rw [isAbsolutelyPSumming_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall₂_congr fun n x ↦ ?_
  rw [PiLp.norm_eq_sum hp_pos, one_div]

/-- The zero operator is absolutely `p`-summing. -/
@[simp]
theorem isAbsolutelyPSumming_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsAbsolutelyPSumming p (0 : E →L[𝕜] F) :=
  (TauCeti.absolutelySummingOperators 𝕜 p E F).zero_mem

/-- Sum of two absolutely `p`-summing operators is `p`-summing. -/
theorem IsAbsolutelyPSumming.add {p : ℝ≥0∞} [Fact (1 ≤ p)] {S T : E →L[𝕜] F}
    (hS : IsAbsolutelyPSumming p S) (hT : IsAbsolutelyPSumming p T) :
    IsAbsolutelyPSumming p (S + T) :=
  (TauCeti.absolutelySummingOperators 𝕜 p E F).add_mem hS hT

/-- Scalar multiple of an absolutely `p`-summing operator is `p`-summing. -/
theorem IsAbsolutelyPSumming.smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : 𝕜) {T : E →L[𝕜] F}
    (hT : IsAbsolutelyPSumming p T) : IsAbsolutelyPSumming p (c • T) :=
  (TauCeti.absolutelySummingOperators 𝕜 p E F).smul_mem c hT

/-- Left-ideal property: post-composing a `p`-summing operator preserves `p`-summingness. -/
theorem IsAbsolutelyPSumming.comp_left {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[𝕜] F}
    (hT : IsAbsolutelyPSumming p T) (A : F →L[𝕜] G) : IsAbsolutelyPSumming p (A ∘L T) :=
  TauCeti.comp_left_mem_absolutelySummingOperators A hT

/-- Right-ideal property: pre-composing a `p`-summing operator preserves `p`-summingness. -/
theorem IsAbsolutelyPSumming.comp_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : F →L[𝕜] G}
    (hT : IsAbsolutelyPSumming p T) (B : E →L[𝕜] F) : IsAbsolutelyPSumming p (T ∘L B) :=
  TauCeti.comp_right_mem_absolutelySummingOperators hT B

/-- Every rank-one operator `f.smulRight y` is absolutely `p`-summing. -/
@[simp]
theorem isAbsolutelyPSumming_smulRight (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : StrongDual 𝕜 E) (y : F) : IsAbsolutelyPSumming p (f.smulRight y) :=
  TauCeti.smulRight_mem_absolutelySummingOperators f y

private theorem summingENorm_smulRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).summingENorm p = ‖f‖ₑ * ‖y‖ₑ :=
  ContinuousLinearMap.summingENorm_smulRight f y

end Ideal

/-- `TauCeti.AbsolutelySumming 𝕜 p E F` is a Banach space when `F` is complete. -/
theorem absolutelySummingIdeal_complete {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (TauCeti.AbsolutelySumming 𝕜 p E F) :=
  inferInstance

section IdealRCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Monotonicity of `IsAbsolutelyPSumming` in the exponent (`p ≤ q`). -/
theorem IsAbsolutelyPSumming.mono_exponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {T : E →L[𝕜] F} (hT : IsAbsolutelyPSumming p T) : IsAbsolutelyPSumming q T :=
  TauCeti.absolutelySummingOperators_le_of_exponent_le hpq hT

/-- Characterization of `1`-summing operators as unconditionally-to-absolutely summing maps. -/
theorem isAbsolutelyPSumming_one_iff_summable (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming 1 T ↔ ∀ x : ℕ → E, Summable x → Summable fun n ↦ ‖T (x n)‖ :=
  TauCeti.mem_absolutelySummingOperators_one_iff

end IdealRCLike

section IdealInclusion

/-- Contractive inclusion map `Π_p(E, F) →L[𝕜] Π_q(E, F)` for `p ≤ q`. -/
def absolutelySummingInclusion {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    TauCeti.AbsolutelySumming 𝕜 p E F →L[𝕜] TauCeti.AbsolutelySumming 𝕜 q E F :=
  TauCeti.AbsolutelySumming.inclusion 𝕜 E F hpq

/-- Compatibility of `absolutelySummingInclusion` with the underlying continuous linear map. -/
@[simp]
theorem absolutelySummingInclusion_toContinuousLinearMap {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (T : TauCeti.AbsolutelySumming 𝕜 p E F) :
    (absolutelySummingInclusion (𝕜 := 𝕜) (E := E) (F := F) hpq T).toContinuousLinearMap =
      T.toContinuousLinearMap :=
  TauCeti.AbsolutelySumming.toContinuousLinearMap_inclusion hpq T

/-- `absolutelySummingInclusion` has operator norm at most `1`. -/
theorem norm_absolutelySummingInclusion_le {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖absolutelySummingInclusion (𝕜 := 𝕜) (E := E) (F := F) hpq‖ ≤ 1 :=
  TauCeti.AbsolutelySumming.norm_inclusion_le hpq

end IdealInclusion

/-! ### 2. Pietsch Domination and Canonical `C(B_{E*}) → L^p(ν)` Factorization -/

section PietschAndFactorization

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- By Hahn–Banach, evaluation on the weak-star closed dual unit ball `B_{E*}` is an isometry. -/
theorem norm_weakDual_evalClosedBall_one (x : E) :
    ‖WeakDual.evalClosedBall (𝕜 := 𝕜) 1 x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact ((WeakDual.evalClosedBall (𝕜 := 𝕜) 1).le_opNorm x).trans <| by
      simpa using mul_le_mul_of_nonneg_right
        (WeakDual.norm_evalClosedBall_le (𝕜 := 𝕜) (E := E) zero_le_one) (norm_nonneg x)
  · by_cases hx : ‖x‖ = 0
    · simp [hx]
    · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector 𝕜 x hx
      let φ : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1 :=
        ⟨StrongDual.toWeakDual g, by simpa [Metric.mem_closedBall,
          dist_zero_right] using hg_norm.le⟩
      calc ‖x‖ = ‖(‖x‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_norm]
        _ = ‖g x‖ := by rw [hgx]
        _ = ‖WeakDual.evalClosedBall (𝕜 := 𝕜) 1 x φ‖ := by simp [φ]
        _ ≤ ‖WeakDual.evalClosedBall (𝕜 := 𝕜) 1 x‖ := ContinuousMap.norm_coe_le_norm _ φ

end PietschAndFactorization

section WeakDualEval

/-- Canonical linear isometric embedding `E →ₗᵢ[𝕜] C(B_{E*}, 𝕜)`. -/
def weakDualEvalIsometry (𝕜 E : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    E →ₗᵢ[𝕜] C(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1, 𝕜) where
  toLinearMap := (WeakDual.evalClosedBall (𝕜 := 𝕜) 1).toLinearMap
  norm_map' := norm_weakDual_evalClosedBall_one

/-- Pointwise evaluation of `weakDualEvalIsometry`. -/
@[simp]
theorem weakDualEvalIsometry_apply {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E)
    (φ : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1) :
    weakDualEvalIsometry 𝕜 E x φ = (φ : WeakDual 𝕜 E) x := by
  change WeakDual.evalClosedBall (𝕜 := 𝕜) 1 x φ = (φ : WeakDual 𝕜 E) x
  exact WeakDual.evalClosedBall_apply_apply 1 x φ

/-- The underlying continuous linear map of `weakDualEvalIsometry` is `WeakDual.evalClosedBall`. -/
@[simp]
theorem weakDualEvalIsometry_toContinuousLinearMap {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (weakDualEvalIsometry 𝕜 E).toContinuousLinearMap = WeakDual.evalClosedBall (𝕜 := 𝕜) 1 := by
  ext x φ; change weakDualEvalIsometry 𝕜 E x φ = WeakDual.evalClosedBall (𝕜 := 𝕜) 1 x φ
  rw [weakDualEvalIsometry_apply, WeakDual.evalClosedBall_apply_apply]

end WeakDualEval

section PietschDomination

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace (WeakDual 𝕜 E)] [BorelSpace (WeakDual 𝕜 E)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Pietsch domination theorem** with prescribed constant `C ≥ 0`. -/
theorem pietsch_domination_probabilityMeasure_ofReal
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hp : p ≠ ∞) {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    T.summingENorm p ≤ ENNReal.ofReal C ↔
      ∃ ν : Measure (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1),
        IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ x : E,
          ‖T x‖ ≤ C * (∫ f, ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
  ContinuousLinearMap.summingENorm_le_ofReal_iff_exists_isProbabilityMeasure hp hC

/-- **Pietsch domination theorem**: for `1 ≤ p < ∞`, `T` is absolutely `p`-summing iff it is
dominated by an `L^p(ν)` norm for some regular probability measure `ν` on `B_{E*}`. -/
theorem pietsch_domination_probabilityMeasure
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hp : p ≠ ∞) (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T ↔
      ∃ (ν : Measure (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1))
        (_ : IsProbabilityMeasure ν) (C : ℝ), ν.Regular ∧ 0 ≤ C ∧ ∀ x : E,
          ‖T x‖ ≤ C * (∫ f, ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
  refine (isAbsolutelyPSumming_iff_summingENorm_lt_top p T).trans ⟨fun hT ↦ ?_, ?_⟩
  · obtain ⟨ν, hν, hreg, hbound⟩ :=
      ContinuousLinearMap.exists_isProbabilityMeasure_of_summingENorm_ne_top hp hT.ne
    exact ⟨ν, hν, (T.summingENorm p).toReal, hreg, ENNReal.toReal_nonneg, hbound⟩
  · rintro ⟨ν, hν, C, _, hC, hbound⟩
    exact ((pietsch_domination_probabilityMeasure_ofReal hp hC).2
      ⟨ν, hν, inferInstance, hbound⟩).trans_lt ENNReal.ofReal_lt_top

end PietschDomination

private lemma comp_weakDualEvalIsometry_eq_evalLp {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace (WeakDual 𝕜 E)]
    [BorelSpace (WeakDual 𝕜 E)] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ν : Measure (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1))
    [IsFiniteMeasure ν] :
    (ContinuousMap.toLp p ν 𝕜).comp (weakDualEvalIsometry 𝕜 E).toContinuousLinearMap =
      WeakDual.evalLp p ν := by
  ext x : 1; apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (μ := ν) (𝕜 := 𝕜)
    (weakDualEvalIsometry 𝕜 E x), WeakDual.coeFn_evalLp (p := p) (ν := ν) x] with φ h₁ h₂
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    h₁, weakDualEvalIsometry_apply, h₂]

private lemma exists_factorization_congr {𝕜 E F G : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {A₁ A₂ : E →L[𝕜] G} (hA : A₁ = A₂) {T : E →L[𝕜] F} {C : ℝ} :
    (∃ S : (LinearMap.range (A₁ : E →ₗ[𝕜] G)).topologicalClosure →L[𝕜] F,
      ‖S‖ ≤ C ∧ T = S.comp (A₁.codRestrict _ fun x ↦
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))) →
    (∃ S : (LinearMap.range (A₂ : E →ₗ[𝕜] G)).topologicalClosure →L[𝕜] F,
      ‖S‖ ≤ C ∧ T = S.comp (A₂.codRestrict _ fun x ↦
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))) := by
  subst hA; exact id

section PietschFactorization

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace (WeakDual 𝕜 E)] [BorelSpace (WeakDual 𝕜 E)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Pietsch factorization theorem** (gauge bound `π_p(T) ≤ C`). -/
theorem pietsch_factorization_continuousMap_lp_ofReal
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hp : p ≠ ∞) {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    T.summingENorm p ≤ ENNReal.ofReal C ↔
      ∃ (ν : Measure (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1))
        (_ : IsProbabilityMeasure ν), ν.Regular ∧
          ∃ S : (LinearMap.range (((ContinuousMap.toLp p ν 𝕜).comp
              (weakDualEvalIsometry 𝕜 E).toContinuousLinearMap) :
                E →ₗ[𝕜] Lp 𝕜 p ν)).topologicalClosure →L[𝕜] F,
            ‖S‖ ≤ C ∧ T = S.comp ((((ContinuousMap.toLp p ν 𝕜).comp
              (weakDualEvalIsometry 𝕜 E).toContinuousLinearMap)).codRestrict _ fun x ↦
                Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)) := by
  have hiff :=
    ContinuousLinearMap.summingENorm_le_ofReal_iff_exists_eq_comp_codRestrict_topologicalClosure
      (T := T) hp hC
  refine hiff.trans ⟨?_, ?_⟩
  · rintro ⟨ν, hν, hreg, S, hSC, hfac⟩
    exact ⟨ν, hν, hreg,
      exists_factorization_congr (comp_weakDualEvalIsometry_eq_evalLp p ν).symm ⟨S, hSC, hfac⟩⟩
  · rintro ⟨ν, hν, hreg, S, hSC, hfac⟩
    exact ⟨ν, hν, hreg,
      exists_factorization_congr (comp_weakDualEvalIsometry_eq_evalLp p ν) ⟨S, hSC, hfac⟩⟩

/-- **Pietsch factorization theorem**: for `1 ≤ p < ∞` and Banach `F`, `T` is absolutely
`p`-summing iff it factors through `E →ₗᵢ[𝕜] C(B_{E*}, 𝕜) →L[𝕜] Lp 𝕜 p ν`. -/
theorem pietsch_factorization_continuousMap_lp
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hp : p ≠ ∞) (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T ↔
      ∃ (ν : Measure (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1))
        (_ : IsProbabilityMeasure ν), ν.Regular ∧
          ∃ S : (LinearMap.range (((ContinuousMap.toLp p ν 𝕜).comp
              (weakDualEvalIsometry 𝕜 E).toContinuousLinearMap) :
                E →ₗ[𝕜] Lp 𝕜 p ν)).topologicalClosure →L[𝕜] F,
            T = S.comp ((((ContinuousMap.toLp p ν 𝕜).comp
              (weakDualEvalIsometry 𝕜 E).toContinuousLinearMap)).codRestrict _ fun x ↦
                Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)) := by
  refine (isAbsolutelyPSumming_iff_summingENorm_lt_top p T).trans ⟨fun hT ↦ ?_, ?_⟩
  · have hle : T.summingENorm p ≤ ENNReal.ofReal (T.summingENorm p).toReal :=
      (ENNReal.ofReal_toReal hT.ne).ge
    have hfac :=
      (pietsch_factorization_continuousMap_lp_ofReal hp (T := T) ENNReal.toReal_nonneg).1 hle
    rcases hfac with ⟨ν, hν, hreg, S, _, hEq⟩
    exact ⟨ν, hν, hreg, S, hEq⟩
  · rintro ⟨ν, hν, hreg, S, hfac⟩
    have hle : T.summingENorm p ≤ ENNReal.ofReal ‖S‖ :=
      (pietsch_factorization_continuousMap_lp_ofReal hp (T := T) (norm_nonneg S)).2
        ⟨ν, hν, hreg, S, le_rfl, hfac⟩
    exact hle.trans_lt ENNReal.ofReal_lt_top

end PietschFactorization

/-! ### 3. Hilbert–Schmidt Coincidence and Dvoretzky–Rogers -/

section HilbertSchmidtAndDvoretzkyRogers

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Exact norm coincidence at `p = 2` between Hilbert spaces: `π₂(T) = ‖T‖_{HS}`. -/
theorem summingENorm_two_eq_hilbertSchmidt_gauge (T : H₁ →L[𝕜] H₂) :
    T.summingENorm 2 = (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 H₁; obtain ⟨_, u, -⟩ := exists_hilbertBasis 𝕜 H₂
  rw [TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt T b]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (T.hilbertSchmidtEnergy b) ∞ with htop | hfin
    · rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]; exact le_top
    have hTadj_fin : (ContinuousLinearMap.adjoint T).hilbertSchmidtEnergy u ≠ ∞ := by
      rwa [T.hilbertSchmidtEnergy_adjoint b u]
    set C : ℝ := (T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ)).toReal
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin),
      ContinuousLinearMap.summingENorm_le_ofReal_iff ENNReal.toReal_nonneg]
    intro n x
    have hsq : ‖WithLp.toLp 2 (fun k ↦ T (x k))‖ ^ 2 ≤
        C ^ 2 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp_rw [fun k : Fin n ↦ (u.tsum_norm_sq_inner (T (x k))).symm]
      have hsumm (k : Fin n) := u.summable_norm_sq_inner (T (x k))
      rw [← Summable.tsum_finsetSum fun k _ ↦ hsumm k]
      have hterm (j) : (∑ k : Fin n, ‖⟪u j, T (x k)⟫_𝕜‖ ^ 2) ≤
          ‖ContinuousLinearMap.adjoint T (u j)‖ ^ 2 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ^ 2 := by
        set f : StrongDual 𝕜 H₁ := innerSL 𝕜 (ContinuousLinearMap.adjoint T (u j))
        simp_rw [show ∀ k : Fin n, ‖⟪u j, T (x k)⟫_𝕜‖ = ‖f (x k)‖ from fun k ↦ by
          simp [f, ContinuousLinearMap.adjoint_inner_left]]
        have hw := TauCeti.sum_norm_eval_rpow_le_weakLpNorm (p := 2) (by norm_num) x f
        simp only [ENNReal.toReal_ofNat, Real.rpow_two,
          show ‖f‖ = ‖ContinuousLinearMap.adjoint T (u j)‖ by simp [f], mul_pow] at hw
        linarith
      calc ∑' j, ∑ k : Fin n, ‖⟪u j, T (x k)⟫_𝕜‖ ^ 2
          ≤ ∑' j, ‖ContinuousLinearMap.adjoint T (u j)‖ ^ 2 *
              TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ^ 2 :=
            Summable.tsum_le_tsum hterm (summable_sum fun k _ ↦ hsumm k)
              ((((ContinuousLinearMap.adjoint T).hilbertSchmidtEnergy_ne_top_iff_summable u).1
                hTadj_fin).mul_right _)
        _ = C ^ 2 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ^ 2 := by
            rw [tsum_mul_right]; congr 1; dsimp [C]
            rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
              show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
              ← T.hilbertSchmidtEnergy_adjoint b u, ContinuousLinearMap.hilbertSchmidtEnergy_def,
              ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top]
            exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_pow, toReal_eNorm]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg ENNReal.toReal_nonneg (apply_nonneg _ _)) two_ne_zero).1 (by rwa [mul_pow])
  · rcases eq_or_ne (T.summingENorm 2) ∞ with htop | hfin
    · simp [htop]
    have hE_le : T.hilbertSchmidtEnergy b ≤ T.summingENorm 2 ^ 2 := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
      refine iSup_le fun S ↦ ?_; let x : S → H₁ := fun i ↦ b i.1
      have hweak : TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ≤ 1 := by
        rw [TauCeti.weakLpNorm_le_iff_unitBall]; intro φ hφ
        let y : H₁ := (InnerProductSpace.toDual 𝕜 H₁).symm φ
        have hy_norm : ‖y‖ ≤ 1 := by simpa [y, LinearIsometryEquiv.norm_map] using hφ
        have heq : ∑ i : S, ‖φ (x i)‖ ^ 2 = ∑ i ∈ S, ‖⟪b i, y⟫_𝕜‖ ^ 2 := by
          rw [← Finset.sum_coe_sort S fun i ↦ ‖⟪b i, y⟫_𝕜‖ ^ 2]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [show φ (x i) = ⟪y, b i.1⟫_𝕜 from by simp [y, x], norm_inner_symm]
        rw [PiLp.norm_eq_of_L2, Real.sqrt_le_one, heq]
        exact ((b.summable_norm_sq_inner y).sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans
          ((b.tsum_norm_sq_inner y).symm ▸ pow_le_one₀ (norm_nonneg y) hy_norm)
      have hnorm : √(∑ i ∈ S, ‖T (b i)‖ ^ 2) ≤ (T.summingENorm 2).toReal := by
        calc √(∑ i ∈ S, ‖T (b i)‖ ^ 2) = ‖WithLp.toLp 2 (fun i : S ↦ T (x i))‖ := by
              rw [PiLp.norm_eq_of_L2, Finset.sum_coe_sort S fun i ↦ ‖T (b i)‖ ^ 2]
          _ ≤ (T.summingENorm 2).toReal * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x :=
              T.norm_toLp_le_toReal_summingENorm_mul hfin x
          _ ≤ (T.summingENorm 2).toReal :=
              (mul_le_mul_of_nonneg_left hweak ENNReal.toReal_nonneg).trans_eq (mul_one _)
      have hsq_real : ∑ i ∈ S, ‖T (b i)‖ ^ 2 ≤ (T.summingENorm 2).toReal ^ 2 := by
        have hnn : 0 ≤ ∑ i ∈ S, ‖T (b i)‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (‖T (b i)‖)
        nlinarith [Real.sqrt_nonneg (∑ i ∈ S, ‖T (b i)‖ ^ 2), Real.sq_sqrt hnn]
      calc ∑ i ∈ S, ‖T (b i)‖ₑ ^ 2 = ENNReal.ofReal (∑ i ∈ S, ‖T (b i)‖ ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        _ ≤ ENNReal.ofReal ((T.summingENorm 2).toReal ^ 2) := ENNReal.ofReal_le_ofReal hsq_real
        _ = T.summingENorm 2 ^ 2 := by
            rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    calc T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≤ (T.summingENorm 2 ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hE_le (by positivity)
      _ = T.summingENorm 2 := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- Submodule coincidence `Π₂(H₁, H₂) = HS(H₁, H₂)`. -/
theorem hilbertSchmidt_eq_twoSumming :
    TauCeti.absolutelySummingOperators 𝕜 2 H₁ H₂ =
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge H₁ H₂).finiteSubmodule := by
  ext T; simp [summingENorm_two_eq_hilbertSchmidt_gauge]

/-- An operator between Hilbert spaces is `2`-summing iff it is Hilbert–Schmidt. -/
theorem isAbsolutelyPSumming_two_iff_mem_hilbertSchmidt (T : H₁ →L[𝕜] H₂) :
    IsAbsolutelyPSumming 2 T ↔
      T ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge H₁ H₂).finiteSubmodule := by
  rw [isAbsolutelyPSumming_def, hilbertSchmidt_eq_twoSumming]

/-- Isometric equivalence `Π₂(H₁, H₂) ≃ₗᵢ[𝕜] HS(H₁, H₂)`. -/
def twoSummingEquivHilbertSchmidt :
    TauCeti.AbsolutelySumming 𝕜 2 H₁ H₂ ≃ₗᵢ[𝕜]
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge H₁ H₂).Carrier where
  toFun T := ⟨T.toContinuousLinearMap, by
    simpa [← hilbertSchmidt_eq_twoSumming] using T.toContinuousLinearMap_mem⟩
  invFun S := ⟨S.toContinuousLinearMap, by
    simpa [hilbertSchmidt_eq_twoSumming] using S.mem_finiteSubmodule⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' T := by
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.AbsolutelySumming.norm_def,
      TauCeti.OperatorIdealFamily.operatorGauge_apply, summingENorm_two_eq_hilbertSchmidt_gauge]
    rfl

/-- `twoSummingEquivHilbertSchmidt` preserves the underlying continuous linear map. -/
@[simp]
theorem twoSummingEquivHilbertSchmidt_toContinuousLinearMap
    (T : TauCeti.AbsolutelySumming 𝕜 2 H₁ H₂) :
    (twoSummingEquivHilbertSchmidt T).toContinuousLinearMap = T.toContinuousLinearMap := by
  rw [twoSummingEquivHilbertSchmidt]; rfl

/-- `twoSummingEquivHilbertSchmidt.symm` preserves the underlying continuous linear map. -/
@[simp]
theorem twoSummingEquivHilbertSchmidt_symm_toContinuousLinearMap
    (S : ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge H₁ H₂).Carrier) :
    (twoSummingEquivHilbertSchmidt.symm S).toContinuousLinearMap = S.toContinuousLinearMap := by
  rw [twoSummingEquivHilbertSchmidt]; rfl

end HilbertSchmidtAndDvoretzkyRogers

section DvoretzkyRogers

private lemma weakLpNorm_euclideanBasis_le {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    TauCeti.weakLpNorm (𝕜 := 𝕜) p (fun i : Fin m ↦ EuclideanSpace.single i (1 : 𝕜)) ≤
      max 1 ((m : ℝ) ^ (1 / p.toReal - 1 / 2)) := by
  have hp_pos : 0 < p.toReal := (ENNReal.toReal_pos_iff_ne_top p).2 hp
  rw [TauCeti.weakLpNorm_le_iff_unitBall]; intro φ hφ
  have hsq : ∑ i : Fin m, ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 ≤ 1 := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin m) 𝕜).sum_sq_norm_apply_eq_norm_sq φ).le.trans
        (pow_le_one₀ (norm_nonneg _) hφ)
  rw [PiLp.norm_eq_sum hp_pos, one_div]
  rcases le_or_gt 2 p.toReal with hp2 | hp2
  · refine le_trans (Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans hsq) (by positivity)) (le_max_left _ _)
    have hnorm1 : ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ≤ 1 := by
      have hi : ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖φ (EuclideanSpace.single j (1 : 𝕜))‖)
          (Finset.mem_univ i)).trans hsq
      nlinarith [norm_nonneg (φ (EuclideanSpace.single i (1 : 𝕜)))]
    simpa [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hnorm1 (by norm_num) hp2
  · refine le_trans ?_ (le_max_right _ _)
    set r := 2 / p.toReal; have hr : 1 < r := (one_lt_div hp_pos).2 hp2; set q := r / (r - 1)
    have hrq : r.HolderConjugate q := Real.holderConjugate_iff.2
      ⟨hr, by dsimp [q]; field_simp [show r - 1 ≠ 0 by linarith]; ring⟩
    have hhold := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i : Fin m ↦ ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ p.toReal)
      (fun _ : Fin m ↦ (1 : ℝ)) hrq
    simp only [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_one, mul_one, one_rpow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hhold
    have hsum_le : ∑ i : Fin m, ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ p.toReal ≤
        (m : ℝ) ^ (1 / q) := by
      calc ∑ i : Fin m, ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ p.toReal
          ≤ (∑ i : Fin m, (‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ p.toReal) ^ r) ^ (1 / r) *
            (m : ℝ) ^ (1 / q) := hhold
        _ = (∑ i : Fin m, ‖φ (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2) ^ (1 / r) *
            (m : ℝ) ^ (1 / q) := by
          congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Real.rpow_mul (norm_nonneg _),
              show p.toReal * r = 2 by dsimp [r]; field_simp [hp_pos.ne'], Real.rpow_two]
        _ ≤ (m : ℝ) ^ (1 / q) :=
          (mul_le_mul_of_nonneg_right (Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            hsq (by positivity)) (by positivity)).trans_eq (one_mul _)
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1
    dsimp [q, r]; field_simp [hp_pos.ne', show (2 : ℝ) - p.toReal ≠ 0 by linarith]

/-- **Dvoretzky–Rogers theorem**: for `1 ≤ p < ∞`, `id_E` is absolutely `p`-summing iff `E` is
finite-dimensional. -/
theorem dvoretzkyRogers_id_summing_iff_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsAbsolutelyPSumming p (ContinuousLinearMap.id 𝕜 E) ↔ FiniteDimensional 𝕜 E := by
  constructor
  · intro hid; by_contra hnot
    obtain ⟨C, hC0, hC⟩ := (isAbsolutelyPSumming_iff_rpow hp (ContinuousLinearMap.id 𝕜 E)).1 hid
    have hp_pos : 0 < p.toReal := (ENNReal.toReal_pos_iff_ne_top p).2 hp
    have hstep (m : ℕ) : ((m : ℝ) ^ (1 / p.toReal)) * (1 / 2) ≤
        (3 / 2 : ℝ) * C * max 1 ((m : ℝ) ^ (1 / p.toReal - 1 / 2)) := by
      obtain ⟨T, hT⟩ := TauCeti.exists_almost_euclidean_embedding_rclike (𝕜 := 𝕜) hnot m
        (by norm_num : (0 : ℝ) < 1 / 2)
      have hT_norm : ‖T‖ ≤ 3 / 2 := T.opNorm_le_bound (by norm_num) fun a ↦ by linarith [(hT a).2]
      let e : Fin m → EuclideanSpace 𝕜 (Fin m) := fun i ↦ EuclideanSpace.single i (1 : 𝕜)
      have hlhs : ((m : ℝ) ^ (1 / p.toReal)) * (1 / 2) ≤
          (∑ i : Fin m, ‖T (e i)‖ ^ p.toReal) ^ (1 / p.toReal) := by
        have hge (i : Fin m) : (1 / 2 : ℝ) ≤ ‖T (e i)‖ := by
          have h1 := (hT (e i)).1; rw [show ‖e i‖ = 1 by simp [e]] at h1; linarith
        rw [show ((m : ℝ) ^ (1 / p.toReal)) * (1 / 2) =
            (∑ _i : Fin m, (1 / 2 : ℝ) ^ p.toReal) ^ (1 / p.toReal) by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Real.mul_rpow (Nat.cast_nonneg m) (by positivity), ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel hp_pos.ne', Real.rpow_one]]
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (by norm_num) (hge i) hp_pos.le)
          (by positivity)
      have hid_m := hC m (T ∘ e)
      simp only [ContinuousLinearMap.id_apply, Function.comp_apply] at hid_m
      have hw : TauCeti.weakLpNorm (𝕜 := 𝕜) p (T ∘ e) ≤
          (3 / 2 : ℝ) * max 1 ((m : ℝ) ^ (1 / p.toReal - 1 / 2)) :=
        (TauCeti.weakLpNorm_comp_le p T e).trans <|
          (mul_le_mul_of_nonneg_right hT_norm (apply_nonneg _ _)).trans <|
            mul_le_mul_of_nonneg_left (weakLpNorm_euclideanBasis_le m hp) (by norm_num)
      linarith [hlhs.trans (hid_m.trans (mul_le_mul_of_nonneg_left hw hC0))]
    rcases le_or_gt 2 p.toReal with hp2 | hp2
    · obtain ⟨N, hN⟩ := exists_nat_gt ((3 * C) ^ p.toReal)
      set m := max 1 N; have hm1 : 1 ≤ m := le_max_left _ _
      have hmax : max 1 ((m : ℝ) ^ (1 / p.toReal - 1 / 2)) = 1 :=
        max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hm1)
          (by linarith [one_div_le_one_div_of_le two_pos hp2]))
      have hbound := hstep m; rw [hmax, mul_one] at hbound
      have hm_lt : (m : ℝ) ≤ (3 * C) ^ p.toReal := by
        calc (m : ℝ) = ((m : ℝ) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← Real.rpow_mul (Nat.cast_nonneg m), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ (3 * C) ^ p.toReal := Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le
      linarith [show (N : ℝ) ≤ m from Nat.cast_le.2 (le_max_right 1 N)]
    · obtain ⟨N, hN⟩ := exists_nat_gt ((3 * C) ^ 2)
      set m := max 1 N; have hm1 : 1 ≤ m := le_max_left _ _
      have hmax : max 1 ((m : ℝ) ^ (1 / p.toReal - 1 / 2)) = (m : ℝ) ^ (1 / p.toReal - 1 / 2) :=
        max_eq_right (Real.one_le_rpow (Nat.one_le_cast.2 hm1)
          (by linarith [one_div_le_one_div_of_le hp_pos hp2.le]))
      have hbound := hstep m; rw [hmax] at hbound
      have hsplit : (m : ℝ) ^ (1 / p.toReal) =
          (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / p.toReal - 1 / 2) := by
        rw [← Real.rpow_add (Nat.cast_pos.2 hm1)]; congr 1; ring
      have hfac_pos : 0 < (m : ℝ) ^ (1 / p.toReal - 1 / 2) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.2 hm1) _
      rw [hsplit, mul_assoc, mul_comm ((m : ℝ) ^ (1 / p.toReal - 1 / 2)) (1 / 2),
        ← mul_assoc] at hbound
      have hsqrt_le : (m : ℝ) ^ (1 / 2 : ℝ) ≤ 3 * C := by
        linarith [le_of_mul_le_mul_right hbound hfac_pos]
      have hm_le : (m : ℝ) ≤ (3 * C) ^ 2 := by
        have h := Real.rpow_le_rpow (by positivity) hsqrt_le (by norm_num : (0 : ℝ) ≤ 2)
        rw [← Real.rpow_mul (Nat.cast_nonneg m), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          Real.rpow_one] at h
        simpa [Real.rpow_two] using h
      linarith [show (N : ℝ) ≤ m from Nat.cast_le.2 (le_max_right 1 N)]
  · intro _; let b := Module.finBasis 𝕜 E
    let f : Fin (Module.finrank 𝕜 E) → StrongDual 𝕜 E := fun i ↦
      ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
    have hid_eq : ContinuousLinearMap.id 𝕜 E = ∑ i, (f i).smulRight (b i) := by
      ext x; simp only [ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_mk', f]
      exact (b.sum_repr x).symm
    have hid1 : IsAbsolutelyPSumming 1 (ContinuousLinearMap.id 𝕜 E) := by
      rw [isAbsolutelyPSumming_def, hid_eq]
      exact Submodule.sum_mem _ fun i _ ↦ TauCeti.smulRight_mem_absolutelySummingOperators (f i)
        (b i)
    exact hid1.mono_exponent (Fact.out : 1 ≤ p)

end DvoretzkyRogers

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `id ℝ` is absolutely `1`-summing. -/
theorem isAbsolutelyPSumming_id_real_one : IsAbsolutelyPSumming 1 (ContinuousLinearMap.id ℝ ℝ) :=
  (dvoretzkyRogers_id_summing_iff_finiteDimensional (𝕜 := ℝ) (E := ℝ)
    ENNReal.one_ne_top).2 inferInstance

/-- Negative witness: `id` on `ℓ²(ℕ, ℝ)` is not `p`-summing for any finite `1 ≤ p < ∞`. -/
theorem not_isAbsolutelyPSumming_id_lp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬IsAbsolutelyPSumming p (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rw [dvoretzkyRogers_id_summing_iff_finiteDimensional hp]; intro hfin
  let evalLM (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
    (v := fun i : ℕ ↦ lp.single 2 i (1 : ℝ)) (linearIndependent_iff'.2 fun s g hg i hi ↦ ?_)
  have hi_eval := congrArg (evalLM i) hg; rw [map_sum, map_zero] at hi_eval
  have hterm (j) (_ : j ∈ s) :
      evalLM i (g j • lp.single 2 j (1 : ℝ)) = if i = j then g j else 0 := by
    change g j * (Pi.single j (1 : ℝ) : ℕ → ℝ) i = if i = j then g j else 0
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [Pi.single_eq_of_ne hij, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  rwa [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i g,
    ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hi_eval

/-- Positive rank-one witness: `f.smulRight y` is `p`-summing with gauge `‖f‖ₑ * ‖y‖ₑ`. -/
theorem smulRight_summing_witness {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : StrongDual 𝕜 E) (y : F) :
    IsAbsolutelyPSumming p (f.smulRight y) ∧ (f.smulRight y).summingENorm p = ‖f‖ₑ * ‖y‖ₑ :=
  ⟨isAbsolutelyPSumming_smulRight p f y, summingENorm_smulRight p f y⟩

/-- Separating diagonal `ℓ²(ℕ, ℂ)` witness: `D₂` is `2`-summing without being trace class,
whereas `D₃` is compact without being `2`-summing. -/
theorem exists_diagonalCLM_twoSumming_witness :
    ∃ D₂ D₃ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), D₂ ≠ 0 ∧ IsAbsolutelyPSumming 2 D₂ ∧
      D₂ ∉ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule ∧
      IsCompactOperator D₃ ∧ ¬IsAbsolutelyPSumming 2 D₃ := by
  let c₂ : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n + 1 : ℕ) : ℝ), by positivity⟩
  let c₃ : ℕ → ℝ≥0 := fun n ↦ ⟨1 / √((n + 1 : ℕ) : ℝ), by positivity⟩
  obtain ⟨d₂, hd₂⟩ := lp.exists_singularValue_diagonalCLM_eq (p := 2) (𝕜 := ℂ) (c := c₂)
    fun _ _ _ ↦ by change (1 : ℝ) / ((_ + 1 : ℕ) : ℝ) ≤ 1 / ((_ + 1 : ℕ) : ℝ); gcongr
  obtain ⟨d₃, hd₃⟩ := lp.exists_singularValue_diagonalCLM_eq (p := 2) (𝕜 := ℂ) (c := c₃)
    fun _ _ _ ↦ by change (1 : ℝ) / √((_ + 1 : ℕ) : ℝ) ≤ 1 / √((_ + 1 : ℕ) : ℝ); gcongr
  let D₂ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM d₂
  let D₃ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM d₃
  have hsumm_sq : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hnot_summ_one : ¬Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) :=
    mt (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1 Real.not_summable_one_div_natCast
  have hD₂_ne : D₂ ≠ 0 := fun h0 ↦ by
    have h := congrArg NNReal.toReal (congrFun hd₂ 0)
    rw [show lp.diagonalCLM (p := 2) d₂ = 0 from h0, ContinuousLinearMap.zero_singularValue] at h
    linarith [NNReal.coe_zero, show (c₂ 0 : ℝ) = 1 by change 1 / ((0 + 1 : ℕ) : ℝ) = 1; norm_num]
  have hD₂_S2 : D₂ ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
      ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule := by
    rw [← TauCeti.OperatorIdealFamily.schatten_two,
      TauCeti.OperatorIdealFamily.mem_finiteSubmodule_schatten_iff,
      show D₂.singularValue = c₂ from hd₂, ← NNReal.summable_coe]
    exact hsumm_sq.congr fun n ↦ by
      rw [NNReal.coe_rpow, Real.rpow_two]
      change 1 / ((n + 1 : ℕ) : ℝ) ^ 2 = (1 / ((n + 1 : ℕ) : ℝ)) ^ 2; ring
  have hD₃_compact : IsCompactOperator D₃ := by
    rw [ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue,
      show D₃.singularValue = c₃ from hd₃, ← NNReal.tendsto_coe]
    exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).congr fun n ↦ by
        change ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / √((n + 1 : ℕ) : ℝ)
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  have hD₃_not_S2 : D₃ ∉ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
      ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule := by
    rw [← TauCeti.OperatorIdealFamily.schatten_two,
      TauCeti.OperatorIdealFamily.mem_finiteSubmodule_schatten_iff,
      show D₃.singularValue = c₃ from hd₃, ← NNReal.summable_coe]
    refine fun h ↦ hnot_summ_one (h.congr fun n ↦ ?_)
    rw [NNReal.coe_rpow, Real.rpow_two]; change (1 / √((n + 1 : ℕ) : ℝ)) ^ 2 = 1 / ((n + 1 : ℕ) : ℝ)
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  refine ⟨D₂, D₃, hD₂_ne, (isAbsolutelyPSumming_two_iff_mem_hilbertSchmidt D₂).2 hD₂_S2, ?_,
    hD₃_compact, fun h ↦ hD₃_not_S2 ((isAbsolutelyPSumming_two_iff_mem_hilbertSchmidt D₃).1 h)⟩
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff, hd₂, ← NNReal.summable_coe]
  exact hnot_summ_one

end Witnesses

end Analysis.SchauderPietschType

end
