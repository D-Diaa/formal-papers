module

public import PaperLib.Analysis.OperatorIdeal.Factorable
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# $p$-Integral Linear Operators

Develops Pietsch's extended $p$-integral gauge `ContinuousLinearMap.integralOpENorm` ($i_p(T)$ for
$1 \le p \le \infty$, Pietsch §19.2), defined via factorizations of $\kappa_F \circ T$ through
the canonical inclusion $J_{\infty, p} : L^\infty(\mu) \to L^p(\mu)$ on a probability space
$(\Omega, \mu)$.

## Main declarations

- `ContinuousLinearMap.integralOpENorm`: extended $p$-integral gauge $i_p(T) \in [0, \infty]$.
- `ContinuousLinearMap.factorableENorm_le_integralOpENorm`,
  `ContinuousLinearMap.enorm_le_integralOpENorm`, `ContinuousLinearMap.integralOpENorm_anti`:
  comparison $\gamma_p(T) \le i_p(T)$, operator-norm domination $\|T\|_e \le i_p(T)$, and
  exponent antitonicity $i_q(T) \le i_p(T)$ for $p \le q$.
- `ContinuousLinearMap.summingENorm_le_integralOpENorm`: domination of the $p$-summing gauge
  $\pi_p(T) \le i_p(T)$ for $1 \le p < \infty$.
- `ContinuousLinearMap.integralOpENorm_add_le`: subadditivity of $i_p$ via convex disjoint-sum
  probability measures.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

universe u v w

namespace ContinuousLinearMap

section IntegralOperator

private lemma le_mul_sInf_of_forall_le' {X c : ℝ≥0∞} {M : Set ℝ≥0∞}
    (h0 : c = 0 → X = 0) (htop : c ≠ ∞) (h : ∀ m ∈ M, X ≤ c * m) :
    X ≤ c * sInf M := by
  by_cases hc : c = 0
  · simp [h0 hc, hc]
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have hlt : sInf M < c⁻¹ * r := by
      by_contra! hge
      have hmul : r ≤ c * sInf M := by
        calc
          r = (c * c⁻¹) * r := by rw [ENNReal.mul_inv_cancel hc htop, one_mul]
          _ = c * (c⁻¹ * r) := mul_assoc _ _ _
          _ ≤ c * sInf M := by gcongr
      exact hr.not_ge hmul
    obtain ⟨m, hmM, hmr⟩ := sInf_lt_iff.mp hlt
    calc
      X ≤ c * m := h m hmM
      _ ≤ c * (c⁻¹ * r) := by gcongr
      _ = (c * c⁻¹) * r := (mul_assoc _ _ _).symm
      _ = r := by rw [ENNReal.mul_inv_cancel hc htop, one_mul]

private def bidualMap' {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) :
    StrongDual 𝕜 (StrongDual 𝕜 F) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F₀) :=
  let preA : StrongDual 𝕜 F₀ →L[𝕜] StrongDual 𝕜 F :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦ ψ.comp A
        map_add' := fun ψ₁ ψ₂ ↦ by ext x; simp
        map_smul' := fun c ψ ↦ by ext x; simp }
      ‖A‖
      (fun ψ ↦ by rw [mul_comm]; exact ψ.opNorm_comp_le A)
  have hpre : ‖preA‖ ≤ ‖A‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  LinearMap.mkContinuous
    { toFun := fun (Φ : StrongDual 𝕜 (StrongDual 𝕜 F)) ↦ Φ.comp preA
      map_add' := fun Φ₁ Φ₂ ↦ by ext ψ; simp
      map_smul' := fun c Φ ↦ by ext ψ; simp }
    ‖A‖
    (fun Φ ↦ by
      calc
        ‖Φ.comp preA‖ ≤ ‖Φ‖ * ‖preA‖ := Φ.opNorm_comp_le preA
        _ ≤ ‖Φ‖ * ‖A‖ := by gcongr
        _ = ‖A‖ * ‖Φ‖ := mul_comm _ _)

private lemma enorm_bidualMap'_le {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) : ‖bidualMap' A‖ₑ ≤ ‖A‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((bidualMap' A).opNorm_le_bound (norm_nonneg A) fun Φ ↦ ?_)
  let preA : StrongDual 𝕜 F₀ →L[𝕜] StrongDual 𝕜 F :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦ ψ.comp A
        map_add' := fun ψ₁ ψ₂ ↦ by ext x; simp
        map_smul' := fun c ψ ↦ by ext x; simp }
      ‖A‖
      (fun ψ ↦ by rw [mul_comm]; exact ψ.opNorm_comp_le A)
  have hpre : ‖preA‖ ≤ ‖A‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  change ‖Φ.comp preA‖ ≤ ‖A‖ * ‖Φ‖
  calc
    ‖Φ.comp preA‖ ≤ ‖Φ‖ * ‖preA‖ := Φ.opNorm_comp_le preA
    _ ≤ ‖Φ‖ * ‖A‖ := by gcongr
    _ = ‖A‖ * ‖Φ‖ := mul_comm _ _

private lemma bidualMap'_comp_inclusion {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) :
    (bidualMap' A).comp (NormedSpace.inclusionInDoubleDual 𝕜 F) =
      (NormedSpace.inclusionInDoubleDual 𝕜 F₀).comp A := by
  ext x ψ; rfl

/-- Extended $p$-integral gauge $i_p(T) \in [0, \infty]$ (Pietsch §19.2): the infimum of
$\|S\|_e \|R\|_e$ over all probability spaces $(\Omega, \mu)$ and bounded factorizations
$\kappa_F \circ T = R \circ J_{\infty, p} \circ S$ with $S : E \to L^\infty(\mu)$ and
$R : L^p(\mu) \to F^{**}$. -/
def integralOpENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (S : E →L[𝕜] Lp 𝕜 ∞ μ)
    (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)),
    (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T =
      R.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S) ∧ c = ‖S‖ₑ * ‖R‖ₑ}

theorem integralOpENorm_def {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    T.integralOpENorm p =
      sInf {c : ℝ≥0∞ | ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (S : E →L[𝕜] Lp 𝕜 ∞ μ)
        (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)),
        (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T =
          R.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S) ∧ c = ‖S‖ₑ * ‖R‖ₑ} := by
  rfl

/-- Any concrete $p$-integral factorization $\kappa_F \circ T = R \circ J_{\infty, p} \circ S$ on
a probability space $(\Omega, \mu)$ in $\mathrm{Type}(\max u\, v\, w)$ bounds
`T.integralOpENorm p` by `‖S‖ₑ * ‖R‖ₑ`. -/
theorem integralOpENorm_le_of_factorization {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    {Ω : Type (max u v w)} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : E →L[𝕜] Lp 𝕜 ∞ μ) (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F))
    (hfac : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T =
      R.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S)) :
    T.integralOpENorm p ≤ ‖S‖ₑ * ‖R‖ₑ :=
  sInf_le ⟨Ω, inferInstance, μ, inferInstance, S, R, hfac, rfl⟩

/-- The extended $p$-integral gauge dominates the $p$-factorable gauge: $\gamma_p(T) \le i_p(T)$.
-/
theorem factorableENorm_le_integralOpENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    T.factorableENorm p ≤ T.integralOpENorm p := by
  refine le_sInf ?_
  rintro _ ⟨Ω, ms, μ, hprob, S, R, hfac, rfl⟩
  let S' : E →L[𝕜] Lp 𝕜 p μ := (MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S
  have hS' : ‖S'‖ₑ ≤ ‖S‖ₑ := by
    calc
      ‖S'‖ₑ ≤ ‖MeasureTheory.Lp.inftyToLp 𝕜 p μ‖ₑ * ‖S‖ₑ := opENorm_comp_le _ _
      _ ≤ 1 * ‖S‖ₑ := by gcongr; exact MeasureTheory.Lp.enorm_inftyToLp_le μ
      _ = ‖S‖ₑ := one_mul _
  exact (factorableENorm_le_of_factorization p T μ S' R hfac).trans (mul_le_mul' hS' le_rfl)

/-- The extended $p$-integral gauge dominates the extended operator norm. -/
theorem enorm_le_integralOpENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    ‖T‖ₑ ≤ T.integralOpENorm p :=
  (enorm_le_factorableENorm p T).trans (factorableENorm_le_integralOpENorm p T)

@[simp]
theorem integralOpENorm_zero {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    (0 : E →L[𝕜] F).integralOpENorm p = 0 := by
  let Ω : Type (max u v w) := ULift.{max u v w} PUnit
  let _ : MeasurableSpace Ω := ⊤
  let _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let μ : Measure Ω := Measure.dirac ⟨PUnit.unit⟩
  have : IsProbabilityMeasure μ := MeasureTheory.Measure.dirac.isProbabilityMeasure
  refine le_antisymm ?_ bot_le
  simpa using integralOpENorm_le_of_factorization p (0 : E →L[𝕜] F) μ 0 0 (by ext; simp)

private lemma integralOpENorm_smul_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).integralOpENorm p ≤ ‖c‖ₑ * T.integralOpENorm p := by
  refine le_mul_sInf_of_forall_le'
    (fun hc ↦ by rw [eNorm_eq_zero.mp hc, zero_smul, integralOpENorm_zero])
    eNorm_ne_top ?_
  rintro _ ⟨Ω, ms, μ, hprob, S, R, hfac, rfl⟩
  have hfac' : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp (c • T) =
      (c • R).comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S) := by
    ext x ψ; simpa using congrArg (c • ·) (DFunLike.congr_fun (DFunLike.congr_fun hfac x) ψ)
  calc
    (c • T).integralOpENorm p ≤ ‖S‖ₑ * ‖c • R‖ₑ :=
      integralOpENorm_le_of_factorization p (c • T) μ S (c • R) hfac'
    _ = ‖c‖ₑ * (‖S‖ₑ * ‖R‖ₑ) := by rw [eNorm_smul, mul_left_comm]

@[simp]
theorem integralOpENorm_smul {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).integralOpENorm p = ‖c‖ₑ * T.integralOpENorm p := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm (integralOpENorm_smul_le p c T) ?_
    calc
      ‖c‖ₑ * T.integralOpENorm p = ‖c‖ₑ * (c⁻¹ • (c • T)).integralOpENorm p := by
        rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * (c • T).integralOpENorm p) := by
        gcongr; exact integralOpENorm_smul_le p c⁻¹ (c • T)
      _ = (‖c‖ₑ * ‖c⁻¹‖ₑ) * (c • T).integralOpENorm p := (mul_assoc _ _ _).symm
      _ = (c • T).integralOpENorm p := by
        rw [← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

@[simp]
theorem integralOpENorm_neg {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    (-T).integralOpENorm p = T.integralOpENorm p := by
  simpa using integralOpENorm_smul p (-1 : 𝕜) T

@[simp]
theorem integralOpENorm_eq_zero_iff {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : E →L[𝕜] F} :
    T.integralOpENorm p = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ integralOpENorm_zero p⟩
  exact eNorm_eq_zero.mp (le_antisymm (h ▸ enorm_le_integralOpENorm p T) bot_le)

/-- Left composition bound for the $p$-integral gauge. -/
theorem integralOpENorm_comp_left_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F F₀ : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) :
    (A.comp T).integralOpENorm p ≤ ‖A‖ₑ * T.integralOpENorm p := by
  refine le_mul_sInf_of_forall_le'
    (fun hA ↦ by rw [eNorm_eq_zero.mp hA, zero_comp, integralOpENorm_zero])
    eNorm_ne_top ?_
  rintro _ ⟨Ω, ms, μ, hprob, S, R, hfac, rfl⟩
  have hfac' : (NormedSpace.inclusionInDoubleDual 𝕜 F₀).comp (A.comp T) =
      ((bidualMap' A).comp R).comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S) := by
    rw [← comp_assoc, ← bidualMap'_comp_inclusion A, comp_assoc, hfac, comp_assoc]
  have hR : ‖(bidualMap' A).comp R‖ₑ ≤ ‖A‖ₑ * ‖R‖ₑ :=
    (opENorm_comp_le (bidualMap' A) R).trans (by gcongr; exact enorm_bidualMap'_le A)
  calc
    (A.comp T).integralOpENorm p ≤ ‖S‖ₑ * ‖(bidualMap' A).comp R‖ₑ :=
      integralOpENorm_le_of_factorization p (A.comp T) μ S ((bidualMap' A).comp R) hfac'
    _ ≤ ‖S‖ₑ * (‖A‖ₑ * ‖R‖ₑ) := by gcongr
    _ = ‖A‖ₑ * (‖S‖ₑ * ‖R‖ₑ) := mul_left_comm _ _ _

/-- Right composition bound for the $p$-integral gauge. -/
theorem integralOpENorm_comp_right_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E₀ E : Type v} {F : Type w} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    (T.comp B).integralOpENorm p ≤ T.integralOpENorm p * ‖B‖ₑ := by
  rw [mul_comm]
  refine le_mul_sInf_of_forall_le'
    (fun hB ↦ by rw [eNorm_eq_zero.mp hB, comp_zero, integralOpENorm_zero])
    eNorm_ne_top ?_
  rintro _ ⟨Ω, ms, μ, hprob, S, R, hfac, rfl⟩
  have hfac' : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp (T.comp B) =
      R.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp (S.comp B)) := by
    rw [← comp_assoc, hfac, comp_assoc, comp_assoc]
  calc
    (T.comp B).integralOpENorm p ≤ ‖S.comp B‖ₑ * ‖R‖ₑ :=
      integralOpENorm_le_of_factorization p (T.comp B) μ (S.comp B) R hfac'
    _ ≤ (‖S‖ₑ * ‖B‖ₑ) * ‖R‖ₑ := by gcongr; exact opENorm_comp_le S B
    _ = ‖B‖ₑ * (‖S‖ₑ * ‖R‖ₑ) := by ring

/-- Two-sided composition bound for the $p$-integral gauge. -/
theorem integralOpENorm_comp_comp_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E₀ E : Type v} {F F₀ : Type w}
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    (A.comp (T.comp B)).integralOpENorm p ≤ ‖A‖ₑ * T.integralOpENorm p * ‖B‖ₑ :=
  (integralOpENorm_comp_left_le p A (T.comp B)).trans <| by
    calc
      ‖A‖ₑ * (T.comp B).integralOpENorm p
          ≤ ‖A‖ₑ * (T.integralOpENorm p * ‖B‖ₑ) := by
            gcongr; exact integralOpENorm_comp_right_le p T B
      _ = ‖A‖ₑ * T.integralOpENorm p * ‖B‖ₑ := (mul_assoc _ _ _).symm

/-- Exact cross-norm identity $i_p(\varphi \otimes y) = \|\varphi\|_e \|y\|_e$ on rank-one
operators. -/
@[simp]
theorem integralOpENorm_smulRight {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (φ : StrongDual 𝕜 E) (y : F) :
    (φ.smulRight y).integralOpENorm p = ‖φ‖ₑ * ‖y‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine le_antisymm ?_ ?_
  · let Ω : Type (max u v w) := ULift.{max u v w} PUnit
    let _ : MeasurableSpace Ω := ⊤
    have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
    let pt : Ω := ⟨PUnit.unit⟩
    let μ : Measure Ω := Measure.dirac pt
    have : IsProbabilityMeasure μ := MeasureTheory.Measure.dirac.isProbabilityMeasure
    have ae_dirac {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) : P pt := by
      rw [ae_iff, Measure.dirac_apply' _ (MeasurableSet.of_discrete)] at hP
      by_contra h
      have hmem : pt ∈ ({ω | ¬P ω} : Set Ω) := h
      rw [Set.indicator_of_mem hmem] at hP; simp at hP
    let S : E →L[𝕜] Lp 𝕜 ∞ μ :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ (memLp_const (μ := μ) (φ x)).toLp (fun _ ↦ φ x)
          map_add' := fun x₁ x₂ ↦ by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (φ (x₁ + x₂))),
              MemLp.coeFn_toLp (memLp_const (μ := μ) (φ x₁)),
              MemLp.coeFn_toLp (memLp_const (μ := μ) (φ x₂)),
              Lp.coeFn_add ((memLp_const (μ := μ) (φ x₁)).toLp (fun _ ↦ φ x₁))
                ((memLp_const (μ := μ) (φ x₂)).toLp (fun _ ↦ φ x₂))] with ω h0 h1 h2 hsum
            simp only [Pi.add_apply] at hsum; rw [h0, hsum, h1, h2, map_add]
          map_smul' := fun c x ↦ by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (φ (c • x))),
              MemLp.coeFn_toLp (memLp_const (μ := μ) (φ x)),
              Lp.coeFn_smul c ((memLp_const (μ := μ) (φ x)).toLp (fun _ ↦ φ x))] with ω h0 h1 hsm
            simp only [Pi.smul_apply, RingHom.id_apply] at hsm ⊢; rw [h0, hsm, h1, map_smul] }
        ‖φ‖
        (fun x ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          have he : ‖((memLp_const (μ := μ) (φ x)).toLp (fun _ : Ω ↦ φ x) : Lp 𝕜 ∞ μ)‖ₑ =
              ‖φ x‖ₑ := by rw [Lp.eNorm_toLp, eLpNorm_dirac _ pt ENNReal.top_ne_zero]
          have hn : ‖((memLp_const (μ := μ) (φ x)).toLp (fun _ : Ω ↦ φ x) : Lp 𝕜 ∞ μ)‖ =
              ‖φ x‖ := by simpa [← toReal_eNorm] using congrArg ENNReal.toReal he
          exact hn.trans_le (φ.le_opNorm x))
    let R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ (f pt) • NormedSpace.inclusionInDoubleDual 𝕜 F y
          map_add' := fun f₁ f₂ ↦ by
            have hadd : (f₁ + f₂ : Lp 𝕜 p μ) pt = f₁ pt + f₂ pt := ae_dirac (Lp.coeFn_add f₁ f₂)
            rw [hadd, add_smul]
          map_smul' := fun c f ↦ by
            have hsm : (c • f : Lp 𝕜 p μ) pt = c • f pt := ae_dirac (Lp.coeFn_smul c f)
            simp [hsm, mul_smul] }
        ‖y‖
        (fun f ↦ by
          have he : ‖f pt‖ₑ = ‖f‖ₑ := by
            rw [Lp.eNorm_def, ← eLpNorm_dirac (f : Ω → 𝕜) pt hp0]
          have hn : ‖f pt‖ = ‖f‖ := by simpa [← toReal_eNorm] using congrArg ENNReal.toReal he
          calc
            ‖(f pt) • NormedSpace.inclusionInDoubleDual 𝕜 F y‖
                = ‖f pt‖ * ‖NormedSpace.inclusionInDoubleDual 𝕜 F y‖ := norm_smul _ _
            _ ≤ ‖f pt‖ * ‖y‖ := by gcongr; exact NormedSpace.double_dual_bound 𝕜 F y
            _ = ‖y‖ * ‖f‖ := by rw [hn, mul_comm])
    have hfac : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp (φ.smulRight y) =
        R.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S) := by
      ext x ψ
      have hS : ((MeasureTheory.Lp.inftyToLp 𝕜 p μ (S x) : Lp 𝕜 p μ) pt) = φ x := by
        have h1 : (MeasureTheory.Lp.inftyToLp 𝕜 p μ (S x) : Lp 𝕜 p μ) pt = (S x : Lp 𝕜 ∞ μ) pt :=
          ae_dirac (MeasureTheory.Lp.coeFn_inftyToLp μ (S x))
        have h2 : (S x : Lp 𝕜 ∞ μ) pt = φ x :=
          ae_dirac (MemLp.coeFn_toLp (memLp_const (μ := μ) (φ x)))
        exact h1.trans h2
      simp [R, hS]
    have hS_le : ‖S‖ₑ ≤ ‖φ‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _)
    have hR_le : ‖R‖ₑ ≤ ‖y‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _)
    exact (integralOpENorm_le_of_factorization p (φ.smulRight y) μ S R hfac).trans
      (mul_le_mul' hS_le hR_le)
  · calc
      ‖φ‖ₑ * ‖y‖ₑ = ‖φ.smulRight y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg φ), norm_smulRight_apply]
      _ ≤ (φ.smulRight y).integralOpENorm p := enorm_le_integralOpENorm p (φ.smulRight y)

/-- Exponent antitonicity of the $p$-integral gauge: $i_q(T) \le i_p(T)$ for $1 \le p \le q$. -/
theorem integralOpENorm_anti {𝕜 : Type u} [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    T.integralOpENorm q ≤ T.integralOpENorm p := by
  refine le_sInf ?_
  rintro _ ⟨Ω, ms, μ, hprob, S, R, hfac, rfl⟩
  let R' : Lp 𝕜 q μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) :=
    R.comp (MeasureTheory.Lp.lpToLp 𝕜 hpq μ)
  have hfac' : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T =
      R'.comp ((MeasureTheory.Lp.inftyToLp 𝕜 q μ).comp S) := by
    rw [hfac]
    change R.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S) =
      (R.comp (MeasureTheory.Lp.lpToLp 𝕜 hpq μ)).comp
        ((MeasureTheory.Lp.inftyToLp 𝕜 q μ).comp S)
    rw [comp_assoc, ← comp_assoc (MeasureTheory.Lp.lpToLp 𝕜 hpq μ),
      MeasureTheory.Lp.lpToLp_comp_inftyToLp]
  have hR' : ‖R'‖ₑ ≤ ‖R‖ₑ := by
    calc
      ‖R'‖ₑ ≤ ‖R‖ₑ * ‖MeasureTheory.Lp.lpToLp 𝕜 hpq μ‖ₑ := opENorm_comp_le _ _
      _ ≤ ‖R‖ₑ * 1 := by gcongr; exact MeasureTheory.Lp.enorm_lpToLp_le hpq μ
      _ = ‖R‖ₑ := mul_one _
  exact (integralOpENorm_le_of_factorization q T μ S R' hfac').trans (mul_le_mul' le_rfl hR')

private lemma summingENorm_inftyToLp_le_one {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (MeasureTheory.Lp.inftyToLp 𝕜 p μ).summingENorm p ≤ 1 := by
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp
  rw [← ENNReal.ofReal_one, ContinuousLinearMap.summingENorm_le_ofReal_iff zero_le_one]
  intro n u
  rw [one_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : WithLp.toLp p (fun i : Fin 0 ↦ MeasureTheory.Lp.inftyToLp 𝕜 p μ (u i)) = 0 := by
      ext i; exact Fin.elim0 i
    rw [h0, norm_zero]
    exact apply_nonneg (TauCeti.weakLpNorm p) u
  let u₀ : Fin n → Ω → 𝕜 := fun i ↦ (Lp.aestronglyMeasurable (u i)).mk (u i : Ω → 𝕜)
  have hu₀_sm (i : Fin n) : StronglyMeasurable (u₀ i) :=
    (Lp.aestronglyMeasurable (u i)).stronglyMeasurable_mk
  have hu₀_ae (i : Fin n) : (u i : Ω → 𝕜) =ᵐ[μ] u₀ i :=
    (Lp.aestronglyMeasurable (u i)).ae_eq_mk
  let g : Ω → ℝ := fun ω ↦ ∑ i : Fin n, ‖u₀ i ω‖ ^ p.toReal
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hu₀_mem (i : Fin n) : MemLp (u₀ i) p μ :=
    ((Lp.memLp (u i)).mono_exponent le_top).ae_eq (hu₀_ae i)
  have hg_int : Integrable g μ := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact (hu₀_mem i).integrable_norm_rpow hp_ne0 hp
  have hnorm_p : ‖WithLp.toLp p (fun i : Fin n ↦ MeasureTheory.Lp.inftyToLp 𝕜 p μ (u i))‖ ^
      p.toReal = ∫ ω, g ω ∂μ := by
    have hpow := congrArg (· ^ p.toReal) (PiLp.norm_eq_sum hp_pos
      (WithLp.toLp p (fun i : Fin n ↦ MeasureTheory.Lp.inftyToLp 𝕜 p μ (u i))))
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    rw [hpow]
    have hterm (i : Fin n) :
        ‖MeasureTheory.Lp.inftyToLp 𝕜 p μ (u i)‖ ^ p.toReal =
          ∫ ω, ‖u₀ i ω‖ ^ p.toReal ∂μ := by
      have h_eq : (MeasureTheory.Lp.inftyToLp 𝕜 p μ (u i) : Ω → 𝕜) =ᵐ[μ] u₀ i :=
        (MeasureTheory.Lp.coeFn_inftyToLp μ (u i)).trans (hu₀_ae i)
      have h_enorm : ‖MeasureTheory.Lp.inftyToLp 𝕜 p μ (u i)‖ₑ = eLpNorm (u₀ i) p μ := by
        rw [Lp.eNorm_def]; exact eLpNorm_congr_ae h_eq
      have h_lint : ∫⁻ ω, ‖u₀ i ω‖ₑ ^ p.toReal ∂μ =
          ENNReal.ofReal (‖MeasureTheory.Lp.inftyToLp 𝕜 p μ (u i)‖ ^ p.toReal) := by
        have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) hp_ne0 hp
          (hu₀_sm i).aestronglyMeasurable
        rw [← h_enorm] at h1
        have h2 := congrArg (· ^ p.toReal) h1
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h2
        rw [← h2, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      have hint : Integrable (fun ω ↦ ‖u₀ i ω‖ ^ p.toReal) μ := by
        simpa using (hu₀_mem i).integrable_norm_rpow hp_ne0 hp
      have hlint_eq := ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      have h_integrand : (fun ω ↦ ENNReal.ofReal (‖u₀ i ω‖ ^ p.toReal)) =
          fun ω ↦ ‖u₀ i ω‖ₑ ^ p.toReal := by
        ext ω; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      have h_ofReal : ENNReal.ofReal (∫ ω, ‖u₀ i ω‖ ^ p.toReal ∂μ) =
          ENNReal.ofReal (‖MeasureTheory.Lp.inftyToLp 𝕜 p μ (u i)‖ ^ p.toReal) := by
        rw [hlint_eq, h_integrand, h_lint]
      exact ((ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)).mp h_ofReal).symm
    simp_rw [hterm]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      (hu₀_mem i).integrable_norm_rpow hp_ne0 hp).symm
  let M : ℝ := 1 + ∑ i : Fin n, ‖u i‖
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, ‖u i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hu_ae : ∀ᵐ ω ∂μ, ∀ i : Fin n, ‖u₀ i ω‖ ≤ M := by
    rw [ae_all_iff]
    intro i
    have hi_le : eLpNorm (u i : Ω → 𝕜) ∞ μ ≤ ENNReal.ofReal M := by
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal <| by
        calc ‖u i‖ ≤ ∑ j : Fin n, ‖u j‖ :=
              Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
          _ ≤ M := by simp [M]
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (u i))] at hi_le
    have hae : ∀ᵐ ω ∂μ, (‖(u i : Ω → 𝕜) ω‖ₑ : ℝ≥0∞) ≤ ENNReal.ofReal M := by
      filter_upwards [ae_le_eLpNormEssSup (f := (u i : Ω → 𝕜)) (μ := μ)] with ω hω
      exact hω.trans hi_le
    filter_upwards [hae, hu₀_ae i] with ω hω heq
    rw [← heq, ← ofReal_norm] at *
    exact (ENNReal.ofReal_le_ofReal_iff hM_pos.le).mp hω
  have htarget :
      ∀ ε : ℝ, 0 < ε →
        ∫ ω, g ω ∂μ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p u ^ p.toReal + ε := by
    intro ε hε
    let K : Set (Fin n → 𝕜) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : 𝕜) M
    have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 M
    let F_val : (Fin n → 𝕜) → ℝ := fun v ↦ ∑ i : Fin n, ‖v i‖ ^ p.toReal
    have hF_cont : Continuous F_val := by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact (continuous_norm.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr hp_pos.le
    have hF_uc : UniformContinuousOn F_val K :=
      hK_cpt.uniformContinuousOn_of_continuous hF_cont.continuousOn
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hF_uc (ε / 3) (by positivity)
    let η : ℝ := δ / 2
    have hη_pos : 0 < η := half_pos hδ_pos
    have hcover : K ⊆ ⋃ v ∈ K, Metric.ball v η := fun v hv ↦
      Set.mem_biUnion hv (Metric.mem_ball_self hη_pos)
    obtain ⟨t, htK, hsub⟩ := hK_cpt.elim_finite_subcover_image
      (fun v _ ↦ Metric.isOpen_ball) hcover
    let m : ℝ := ∫ ω, g ω ∂μ
    let f_u : Ω → Fin n → 𝕜 := fun ω i ↦ u₀ i ω
    have hf_u_meas : Measurable f_u := Measurable.of_eval fun i ↦ (hu₀_sm i).measurable
    have hm_sub : ∃ v ∈ t,
        (μ {ω | f_u ω ∈ Metric.ball v η ∩ K} > 0) ∧
        ¬(∀ᵐ ω ∂μ.restrict {ω | f_u ω ∈ Metric.ball v η ∩ K},
          g ω ≤ m - ε / 3) := by
      by_contra! hnone
      have hle_ae : ∀ᵐ ω ∂μ, g ω ≤ m - ε / 3 := by
        have hbad : ∀ v ∈ t,
            ∀ᵐ ω ∂μ, f_u ω ∈ Metric.ball v η ∩ K → g ω ≤ m - ε / 3 := by
          intro v hv
          by_cases hμv : μ {ω | f_u ω ∈ Metric.ball v η ∩ K} = 0
          · rw [ae_iff]
            have hsub_null : {ω | ¬(f_u ω ∈ Metric.ball v η ∩ K → g ω ≤ m - ε / 3)} ⊆
                {ω | f_u ω ∈ Metric.ball v η ∩ K} := fun ω hω ↦ by push Not at hω; exact hω.1
            exact measure_mono_null hsub_null hμv
          · have hpos : 0 < μ {ω | f_u ω ∈ Metric.ball v η ∩ K} := pos_iff_ne_zero.mpr hμv
            have hae_res := hnone v hv hpos
            have hmeas_B : MeasurableSet (f_u ⁻¹' (Metric.ball v η ∩ K)) :=
              (Metric.isOpen_ball.measurableSet.inter hK_cpt.isClosed.measurableSet).preimage
                hf_u_meas
            exact (ae_restrict_iff' hmeas_B).mp hae_res
        have h_all_t : ∀ᵐ ω ∂μ, ∀ v ∈ t,
            f_u ω ∈ Metric.ball v η ∩ K → g ω ≤ m - ε / 3 :=
          (ae_ball_iff hsub.1.countable).mpr hbad
        filter_upwards [hu_ae, h_all_t] with ω hω_u hω_t
        have hmemK : f_u ω ∈ K := fun i _ ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hω_u i
        obtain ⟨v, hvt, hv_ball⟩ := Set.mem_iUnion₂.mp (hsub.2 hmemK)
        exact hω_t v hvt ⟨hv_ball, hmemK⟩
      have hint_le : ∫ ω, g ω ∂μ ≤ ∫ _ : Ω, (m - ε / 3) ∂μ :=
        integral_mono_ae hg_int (integrable_const _) hle_ae
      have huniv_real : μ.real Set.univ = 1 := by simp [Measure.real]
      rw [integral_const, smul_eq_mul, huniv_real, one_mul] at hint_le
      linarith
    obtain ⟨v₀, hv₀t, hμB_pos, hB_not_le⟩ := hm_sub
    have hv₀K : v₀ ∈ K := htK hv₀t
    let B : Set Ω := f_u ⁻¹' (Metric.ball v₀ η ∩ K)
    have hB_meas : MeasurableSet B :=
      (Metric.isOpen_ball.measurableSet.inter hK_cpt.isClosed.measurableSet).preimage hf_u_meas
    have hB_ne_top : μ B ≠ ∞ := measure_ne_top μ B
    have hμB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hμB_pos.ne' hB_ne_top
    have h_u_int (i : Fin n) : IntegrableOn (u₀ i) B μ :=
      ((hu₀_mem i).integrable (Fact.out : 1 ≤ p)).integrableOn
    let ψ_lin : Lp 𝕜 ∞ μ →ₗ[𝕜] 𝕜 :=
      { toFun := fun f ↦ (μ.real B)⁻¹ • ∫ ω in B, (f : Ω → 𝕜) ω ∂μ
        map_add' := fun f₁ f₂ ↦ by
          have hint1 : IntegrableOn (fun ω ↦ (f₁ : Ω → 𝕜) ω) B μ :=
            ((Lp.memLp f₁).integrable le_top).integrableOn
          have hint2 : IntegrableOn (fun ω ↦ (f₂ : Ω → 𝕜) ω) B μ :=
            ((Lp.memLp f₂).integrable le_top).integrableOn
          have hcongr : ∫ ω in B, ((f₁ + f₂ : Lp 𝕜 ∞ μ) : Ω → 𝕜) ω ∂μ =
              ∫ ω in B, ((f₁ : Ω → 𝕜) ω + (f₂ : Ω → 𝕜) ω) ∂μ :=
            setIntegral_congr_ae hB_meas (by
              filter_upwards [Lp.coeFn_add f₁ f₂] with ω hω _
              simpa [Pi.add_apply] using hω)
          rw [hcongr, integral_add hint1 hint2, smul_add]
        map_smul' := fun c f ↦ by
          have hcongr : ∫ ω in B, ((c • f : Lp 𝕜 ∞ μ) : Ω → 𝕜) ω ∂μ =
              ∫ ω in B, c • (f : Ω → 𝕜) ω ∂μ :=
            setIntegral_congr_ae hB_meas (by
              filter_upwards [Lp.coeFn_smul c f] with ω hω _
              simpa [Pi.smul_apply] using hω)
          rw [hcongr, integral_smul, RingHom.id_apply, smul_comm] }
    let ψ : StrongDual 𝕜 (Lp 𝕜 ∞ μ) :=
      LinearMap.mkContinuous ψ_lin 1 fun f ↦ by
        rw [one_mul]
        change ‖(μ.real B)⁻¹ • ∫ ω in B, (f : Ω → 𝕜) ω ∂μ‖ ≤ ‖f‖
        have hnorm_f : eLpNormEssSup (f : Ω → 𝕜) μ = ‖f‖ₑ := by
          rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f), ← Lp.eNorm_def]
        have hae : ∀ᵐ ω ∂μ.restrict B, ‖(f : Ω → 𝕜) ω‖ ≤ ‖f‖ := by
          refine ae_restrict_of_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := (f : Ω → 𝕜)) (μ := μ)] with ω hω
          rw [hnorm_f, ← ofReal_norm, ← ofReal_norm] at hω
          exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)).mp hω
        have hnorm_int : ‖∫ ω in B, (f : Ω → 𝕜) ω ∂μ‖ ≤ ‖f‖ * μ.real B :=
          norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ B) hae
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμB_real_pos)]
        calc
          (μ.real B)⁻¹ * ‖∫ ω in B, (f : Ω → 𝕜) ω ∂μ‖
              ≤ (μ.real B)⁻¹ * (‖f‖ * μ.real B) := by gcongr
          _ = ‖f‖ := by rw [mul_comm, mul_assoc, mul_inv_cancel₀ hμB_real_pos.ne', mul_one]
    have hψ_norm : ‖ψ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hψ_u (i : Fin n) : ψ (u i) = (μ.real B)⁻¹ • ∫ ω in B, u₀ i ω ∂μ := by
      change (μ.real B)⁻¹ • ∫ ω in B, (u i : Ω → 𝕜) ω ∂μ = _
      congr 1
      exact setIntegral_congr_ae hB_meas (by
        filter_upwards [hu₀_ae i] with ω hω _; exact hω)
    let v_avg : Fin n → 𝕜 := fun i ↦ ψ (u i)
    have h_avg_K : v_avg ∈ K := by
      intro i _
      rw [Metric.mem_closedBall, dist_zero_right]
      have hint_le : ‖∫ ω in B, u₀ i ω ∂μ‖ ≤ M * μ.real B :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top μ B) fun ω hω ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hω.2 i (Set.mem_univ i)
      dsimp only [v_avg]
      rw [hψ_u i, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμB_real_pos)]
      calc
        (μ.real B)⁻¹ * ‖∫ ω in B, u₀ i ω ∂μ‖
            ≤ (μ.real B)⁻¹ * (M * μ.real B) := by gcongr
        _ = M := by rw [mul_comm, mul_assoc, mul_inv_cancel₀ hμB_real_pos.ne', mul_one]
    have h_avg_dist : dist v_avg v₀ < δ := by
      rw [dist_pi_lt_iff hδ_pos]
      intro i
      have hconst : ∫ _ in B, v₀ i ∂μ = (μ.real B) • v₀ i := setIntegral_const _
      have hψ_sub : ψ (u i) - v₀ i = (μ.real B)⁻¹ • ∫ ω in B, (u₀ i ω - v₀ i) ∂μ := by
        rw [hψ_u i]
        have hsub : ∫ ω in B, (u₀ i ω - v₀ i) ∂μ =
            (∫ ω in B, u₀ i ω ∂μ) - (∫ _ in B, v₀ i ∂μ) :=
          integral_sub (h_u_int i) (integrableOn_const hB_ne_top)
        rw [hsub, hconst, smul_sub, ← smul_assoc, smul_eq_mul,
          inv_mul_cancel₀ hμB_real_pos.ne', one_smul]
      rw [dist_eq_norm, hψ_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hμB_real_pos)]
      have hint_le : ‖∫ ω in B, (u₀ i ω - v₀ i) ∂μ‖ ≤ η * μ.real B :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top μ B) fun ω hω ↦ by
          have hball := hω.1
          rw [Metric.mem_ball, dist_pi_lt_iff hη_pos] at hball
          exact le_of_lt (by simpa [dist_eq_norm] using hball i)
      calc
        (μ.real B)⁻¹ * ‖∫ ω in B, (u₀ i ω - v₀ i) ∂μ‖
            ≤ (μ.real B)⁻¹ * (η * μ.real B) := by gcongr
        _ = η := by rw [mul_comm, mul_assoc, mul_inv_cancel₀ hμB_real_pos.ne', mul_one]
        _ < δ := half_lt_self hδ_pos
    have hex_ω0 : ∃ ω₀ ∈ B, m - ε / 3 < g ω₀ := by
      by_contra! h_all
      exact hB_not_le (ae_restrict_of_forall_mem hB_meas h_all)
    obtain ⟨ω₀, hω₀B, hg_ω0⟩ := hex_ω0
    have h_v0_ω0 : dist (f_u ω₀) v₀ < δ := by
      have hball := hω₀B.1
      rw [dist_pi_lt_iff hδ_pos]
      intro i
      rw [Metric.mem_ball, dist_pi_lt_iff hη_pos] at hball
      exact (hball i).trans (half_lt_self hδ_pos)
    have hω₀K : f_u ω₀ ∈ K := hω₀B.2
    have hdiff1 : |F_val (f_u ω₀) - F_val v₀| < ε / 3 := by
      simpa [Real.dist_eq] using hδ_uc _ hω₀K _ hv₀K h_v0_ω0
    have hdiff2 : |F_val v_avg - F_val v₀| < ε / 3 := by
      simpa [Real.dist_eq] using hδ_uc _ h_avg_K _ hv₀K h_avg_dist
    have hF_avg_le : F_val v_avg ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p u ^ p.toReal := by
      have hw := TauCeti.sum_norm_eval_rpow_le_weakLpNorm (𝕜 := 𝕜) (p := p) hp u ψ
      calc
        F_val v_avg = ∑ i : Fin n, ‖ψ (u i)‖ ^ p.toReal := rfl
        _ ≤ (TauCeti.weakLpNorm (𝕜 := 𝕜) p u * ‖ψ‖) ^ p.toReal := hw
        _ ≤ (TauCeti.weakLpNorm (𝕜 := 𝕜) p u * 1) ^ p.toReal := by
          refine Real.rpow_le_rpow (by positivity) ?_ hp_pos.le
          exact mul_le_mul_of_nonneg_left hψ_norm (apply_nonneg (TauCeti.weakLpNorm p) u)
        _ = TauCeti.weakLpNorm (𝕜 := 𝕜) p u ^ p.toReal := by rw [mul_one]
    have hF_lt_1 : F_val (f_u ω₀) - F_val v₀ < ε / 3 := (abs_lt.mp hdiff1).2
    have hF_lt_2 : F_val v₀ - F_val v_avg < ε / 3 := by
      have h2 := (abs_lt.mp hdiff2).1
      linarith
    have hg_eq : g ω₀ = F_val (f_u ω₀) := rfl
    have hm_val : m = ∫ ω, g ω ∂μ := rfl
    rw [hg_eq] at hg_ω0
    rw [← hm_val]
    linarith [hF_avg_le, hF_lt_1, hF_lt_2, hg_ω0]
  have hint_le : ∫ ω, g ω ∂μ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p u ^ p.toReal :=
    le_of_forall_pos_le_add htarget
  rw [← hnorm_p] at hint_le
  exact (Real.rpow_le_rpow_iff (norm_nonneg _)
    (apply_nonneg (TauCeti.weakLpNorm p) u) hp_pos).mp hint_le

/-- Domination of the $p$-summing gauge by the $p$-integral gauge: $\pi_p(T) \le i_p(T)$ for
$1 \le p < \infty$. -/
theorem summingENorm_le_integralOpENorm {𝕜 : Type u} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    T.summingENorm p ≤ T.integralOpENorm p := by
  refine le_sInf ?_
  rintro _ ⟨Ω, ms, μ, hprob, S, R, hfac, rfl⟩
  have hcomp : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T =
      R.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S) := hfac
  have hsum_eq : ((NormedSpace.inclusionInDoubleDual 𝕜 F).comp T).summingENorm p =
      T.summingENorm p := by
    have h_norm_eq (n : ℕ) (x : Fin n → E) :
        ‖WithLp.toLp p (fun i : Fin n ↦
            ((NormedSpace.inclusionInDoubleDual 𝕜 F).comp T) (x i))‖ₑ =
          ‖WithLp.toLp p (fun i : Fin n ↦ T (x i))‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      rw [← PiLp.norm_norm (WithLp.toLp p (fun i : Fin n ↦
          ((NormedSpace.inclusionInDoubleDual 𝕜 F).comp T) (x i))),
        ← PiLp.norm_norm (WithLp.toLp p (fun i : Fin n ↦ T (x i)))]
      congr 2
      ext i
      exact (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map (T (x i))
    refine le_antisymm ?_ ?_
    · rw [ContinuousLinearMap.summingENorm_def]
      refine iSup_le fun n ↦ iSup_le fun x ↦ ?_
      rw [h_norm_eq n x]
      exact ContinuousLinearMap.enorm_toLp_div_le_summingENorm T x
    · rw [ContinuousLinearMap.summingENorm_def]
      refine iSup_le fun n ↦ iSup_le fun x ↦ ?_
      rw [← h_norm_eq n x]
      exact ContinuousLinearMap.enorm_toLp_div_le_summingENorm
        ((NormedSpace.inclusionInDoubleDual 𝕜 F).comp T) x
  calc
    T.summingENorm p
        = ((NormedSpace.inclusionInDoubleDual 𝕜 F).comp T).summingENorm p := hsum_eq.symm
    _ = (R.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S)).summingENorm p := by rw [hcomp]
    _ ≤ ‖R‖ₑ * (MeasureTheory.Lp.inftyToLp 𝕜 p μ).summingENorm p * ‖S‖ₑ :=
        ContinuousLinearMap.summingENorm_comp_comp_le R (MeasureTheory.Lp.inftyToLp 𝕜 p μ) S
    _ ≤ ‖R‖ₑ * 1 * ‖S‖ₑ := by gcongr; exact summingENorm_inftyToLp_le_one hp μ
    _ = ‖S‖ₑ * ‖R‖ₑ := by ring

private lemma sumElimLp_memLp {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {w₁ w₂ : ℝ≥0∞}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (S₁ : E →L[𝕜] Lp 𝕜 ∞ μ₁) (S₂ : E →L[𝕜] Lp 𝕜 ∞ μ₂)
    (hS₁ : ‖S₁‖ ≤ 1) (hS₂ : ‖S₂‖ ≤ 1) (x : E) :
    MemLp (Sum.elim (S₁ x : Ω₁ → 𝕜) (S₂ x : Ω₂ → 𝕜)) ∞
      (w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr) ∧
    eLpNorm (Sum.elim (S₁ x : Ω₁ → 𝕜) (S₂ x : Ω₂ → 𝕜)) ∞
      (w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr) ≤ ENNReal.ofReal ‖x‖ := by
  let μ : Measure (Ω₁ ⊕ Ω₂) := w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr
  let φ := Sum.elim (S₁ x : Ω₁ → 𝕜) (S₂ x : Ω₂ → 𝕜)
  let g₁ := (Lp.aestronglyMeasurable (S₁ x)).mk (S₁ x : Ω₁ → 𝕜)
  let g₂ := (Lp.aestronglyMeasurable (S₂ x)).mk (S₂ x : Ω₂ → 𝕜)
  have hg₁_sm : StronglyMeasurable g₁ := (Lp.aestronglyMeasurable (S₁ x)).stronglyMeasurable_mk
  have hg₂_sm : StronglyMeasurable g₂ := (Lp.aestronglyMeasurable (S₂ x)).stronglyMeasurable_mk
  have hg₁_ae : (S₁ x : Ω₁ → 𝕜) =ᵐ[μ₁] g₁ := (Lp.aestronglyMeasurable (S₁ x)).ae_eq_mk
  have hg₂_ae : (S₂ x : Ω₂ → 𝕜) =ᵐ[μ₂] g₂ := (Lp.aestronglyMeasurable (S₂ x)).ae_eq_mk
  let ψ := Sum.elim g₁ g₂
  have hψ_meas : Measurable ψ := hg₁_sm.measurable.sumElim hg₂_sm.measurable
  have hψ_sm : StronglyMeasurable ψ := hψ_meas.stronglyMeasurable
  have hφ_ae : φ =ᵐ[μ] ψ := by
    change ∀ᵐ ω ∂(w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr), φ ω = ψ ω
    rw [ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hw₁,
      Measure.ae_ennreal_smul_measure_iff hw₂,
      MeasurableEmbedding.inl.ae_map_iff, MeasurableEmbedding.inr.ae_map_iff]
    exact ⟨hg₁_ae, hg₂_ae⟩
  have hmeas : AEStronglyMeasurable φ μ := hψ_sm.aestronglyMeasurable.congr hφ_ae.symm
  have heLp : eLpNorm φ ∞ μ ≤ ENNReal.ofReal ‖x‖ := by
    rw [eLpNorm_exponent_top hmeas]
    refine essSup_le_of_ae_le _ ?_
    change ∀ᵐ ω ∂(w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr), ‖φ ω‖ₑ ≤ ENNReal.ofReal ‖x‖
    rw [ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · rw [Measure.ae_ennreal_smul_measure_iff hw₁]
      refine MeasurableEmbedding.inl.ae_map_iff.mpr ?_
      filter_upwards [ae_le_eLpNormEssSup (f := (S₁ x : Ω₁ → 𝕜)) (μ := μ₁)] with ω₁ hω₁
      have hS1x : ‖S₁ x‖ ≤ ‖x‖ := (S₁.le_opNorm x).trans <| by
        calc ‖S₁‖ * ‖x‖ ≤ 1 * ‖x‖ := by gcongr
          _ = ‖x‖ := one_mul _
      have hS1_eq : eLpNormEssSup (S₁ x : Ω₁ → 𝕜) μ₁ = ENNReal.ofReal ‖S₁ x‖ := by
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (S₁ x)), ← Lp.eNorm_def, ofReal_norm]
      rw [hS1_eq] at hω₁
      exact hω₁.trans (ENNReal.ofReal_le_ofReal hS1x)
    · rw [Measure.ae_ennreal_smul_measure_iff hw₂]
      refine MeasurableEmbedding.inr.ae_map_iff.mpr ?_
      filter_upwards [ae_le_eLpNormEssSup (f := (S₂ x : Ω₂ → 𝕜)) (μ := μ₂)] with ω₂ hω₂
      have hS2x : ‖S₂ x‖ ≤ ‖x‖ := (S₂.le_opNorm x).trans <| by
        calc ‖S₂‖ * ‖x‖ ≤ 1 * ‖x‖ := by gcongr
          _ = ‖x‖ := one_mul _
      have hS2_eq : eLpNormEssSup (S₂ x : Ω₂ → 𝕜) μ₂ = ENNReal.ofReal ‖S₂ x‖ := by
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (S₂ x)), ← Lp.eNorm_def, ofReal_norm]
      rw [hS2_eq] at hω₂
      exact hω₂.trans (ENNReal.ofReal_le_ofReal hS2x)
  exact ⟨heLp.trans_lt ENNReal.ofReal_lt_top, heLp⟩

private def sumElimLp {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {w₁ w₂ : ℝ≥0∞}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (S₁ : E →L[𝕜] Lp 𝕜 ∞ μ₁) (S₂ : E →L[𝕜] Lp 𝕜 ∞ μ₂)
    (hS₁ : ‖S₁‖ ≤ 1) (hS₂ : ‖S₂‖ ≤ 1) :
    E →L[𝕜] Lp 𝕜 ∞ (w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr) :=
  let μ : Measure (Ω₁ ⊕ Ω₂) := w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr
  LinearMap.mkContinuous
    { toFun := fun x ↦ (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x).1.toLp
        (Sum.elim (S₁ x : Ω₁ → 𝕜) (S₂ x : Ω₂ → 𝕜))
      map_add' := fun x₁ x₂ ↦ by
        apply Lp.ext
        have h1 : (S₁ (x₁ + x₂) : Ω₁ → 𝕜) =ᵐ[μ₁] (S₁ x₁ : Ω₁ → 𝕜) + (S₁ x₂ : Ω₁ → 𝕜) := by
          rw [map_add]; exact Lp.coeFn_add (S₁ x₁) (S₁ x₂)
        have h2 : (S₂ (x₁ + x₂) : Ω₂ → 𝕜) =ᵐ[μ₂] (S₂ x₁ : Ω₂ → 𝕜) + (S₂ x₂ : Ω₂ → 𝕜) := by
          rw [map_add]; exact Lp.coeFn_add (S₂ x₁) (S₂ x₂)
        have h_elim : Sum.elim (S₁ (x₁ + x₂) : Ω₁ → 𝕜) (S₂ (x₁ + x₂) : Ω₂ → 𝕜) =ᵐ[μ]
            Sum.elim (S₁ x₁ : Ω₁ → 𝕜) (S₂ x₁ : Ω₂ → 𝕜) +
              Sum.elim (S₁ x₂ : Ω₁ → 𝕜) (S₂ x₂ : Ω₂ → 𝕜) := by
          change ∀ᵐ ω ∂(w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr),
            Sum.elim (S₁ (x₁ + x₂) : Ω₁ → 𝕜) (S₂ (x₁ + x₂) : Ω₂ → 𝕜) ω =
              (Sum.elim (S₁ x₁ : Ω₁ → 𝕜) (S₂ x₁ : Ω₂ → 𝕜) +
                Sum.elim (S₁ x₂ : Ω₁ → 𝕜) (S₂ x₂ : Ω₂ → 𝕜)) ω
          rw [ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hw₁,
            Measure.ae_ennreal_smul_measure_iff hw₂,
            MeasurableEmbedding.inl.ae_map_iff, MeasurableEmbedding.inr.ae_map_iff]
          exact ⟨h1, h2⟩
        filter_upwards [MemLp.coeFn_toLp (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ (x₁ + x₂)).1,
          MemLp.coeFn_toLp (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x₁).1,
          MemLp.coeFn_toLp (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x₂).1,
          Lp.coeFn_add ((sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x₁).1.toLp _)
            ((sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x₂).1.toLp _), h_elim] with
            ω h0 hA hB hadd heq
        simp only [Pi.add_apply] at hadd heq
        rw [h0, hadd, hA, hB, heq]
      map_smul' := fun c x ↦ by
        apply Lp.ext
        have h1 : (S₁ (c • x) : Ω₁ → 𝕜) =ᵐ[μ₁] c • (S₁ x : Ω₁ → 𝕜) := by
          rw [map_smul]; exact Lp.coeFn_smul c (S₁ x)
        have h2 : (S₂ (c • x) : Ω₂ → 𝕜) =ᵐ[μ₂] c • (S₂ x : Ω₂ → 𝕜) := by
          rw [map_smul]; exact Lp.coeFn_smul c (S₂ x)
        have h_elim : Sum.elim (S₁ (c • x) : Ω₁ → 𝕜) (S₂ (c • x) : Ω₂ → 𝕜) =ᵐ[μ]
            c • Sum.elim (S₁ x : Ω₁ → 𝕜) (S₂ x : Ω₂ → 𝕜) := by
          change ∀ᵐ ω ∂(w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr),
            Sum.elim (S₁ (c • x) : Ω₁ → 𝕜) (S₂ (c • x) : Ω₂ → 𝕜) ω =
              (c • Sum.elim (S₁ x : Ω₁ → 𝕜) (S₂ x : Ω₂ → 𝕜)) ω
          rw [ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hw₁,
            Measure.ae_ennreal_smul_measure_iff hw₂,
            MeasurableEmbedding.inl.ae_map_iff, MeasurableEmbedding.inr.ae_map_iff]
          exact ⟨h1, h2⟩
        filter_upwards [MemLp.coeFn_toLp (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ (c • x)).1,
          MemLp.coeFn_toLp (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x).1,
          Lp.coeFn_smul c ((sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x).1.toLp _),
          h_elim] with ω h0 hA hsm heq
        simp only [Pi.smul_apply, RingHom.id_apply] at hsm heq ⊢
        rw [h0, hsm, hA, heq] }
    1
    (fun x ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, ← toReal_eNorm, Lp.eNorm_toLp]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x).2
      rwa [ENNReal.toReal_ofReal (norm_nonneg x)] at hle)

private lemma enorm_sumElimLp_le_one {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {w₁ w₂ : ℝ≥0∞}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (S₁ : E →L[𝕜] Lp 𝕜 ∞ μ₁) (S₂ : E →L[𝕜] Lp 𝕜 ∞ μ₂)
    (hS₁ : ‖S₁‖ ≤ 1) (hS₂ : ‖S₂‖ ≤ 1) :
    ‖sumElimLp hw₁ hw₂ S₁ S₂ hS₁ hS₂‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_one.mpr ((sumElimLp hw₁ hw₂ S₁ S₂ hS₁ hS₂).opNorm_le_bound zero_le_one
    fun x ↦ ?_)
  rw [one_mul, ← toReal_eNorm]
  change ENNReal.toReal ‖(sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x).1.toLp _‖ₑ ≤ ‖x‖
  rw [Lp.eNorm_toLp]
  have hle :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x).2
  rwa [ENNReal.toReal_ofReal (norm_nonneg x)] at hle

private lemma sumElimLp_coeFn {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {w₁ w₂ : ℝ≥0∞}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (S₁ : E →L[𝕜] Lp 𝕜 ∞ μ₁) (S₂ : E →L[𝕜] Lp 𝕜 ∞ μ₂)
    (hS₁ : ‖S₁‖ ≤ 1) (hS₂ : ‖S₂‖ ≤ 1) (x : E) :
    ((sumElimLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x : Lp 𝕜 ∞
        (w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr)) : Ω₁ ⊕ Ω₂ → 𝕜) =ᵐ[
        w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr]
      Sum.elim (S₁ x : Ω₁ → 𝕜) (S₂ x : Ω₂ → 𝕜) :=
  MemLp.coeFn_toLp (sumElimLp_memLp hw₁ hw₂ S₁ S₂ hS₁ hS₂ x).1

private lemma pullEmb_memLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {μ : Measure Ω} {w : ℝ≥0∞} (hw : w ≠ 0)
    {emb : α → Ω} (hemb : MeasurableEmbedding emb) (hle : w • ν.map emb ≤ μ)
    (f : Lp 𝕜 p μ) :
    MemLp (fun a ↦ (f : Ω → 𝕜) (emb a)) p ν ∧
    eLpNorm (f : Ω → 𝕜) p (w • ν.map emb) =
      w ^ (1 / p.toReal) * eLpNorm (fun a ↦ (f : Ω → 𝕜) (emb a)) p ν := by
  let g := (Lp.aestronglyMeasurable f).mk (f : Ω → 𝕜)
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hg_ae : (f : Ω → 𝕜) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hmap_ae : (f : Ω → 𝕜) =ᵐ[ν.map emb] g := by
    have h1 : ∀ᵐ ω ∂(w • ν.map emb), (f : Ω → 𝕜) ω = g ω := ae_mono hle hg_ae
    rwa [Measure.ae_ennreal_smul_measure_iff hw] at h1
  have heLp_eq : eLpNorm (f : Ω → 𝕜) p (w • ν.map emb) =
      w ^ (1 / p.toReal) * eLpNorm (fun a ↦ (f : Ω → 𝕜) (emb a)) p ν := by
    rw [eLpNorm_smul_measure_of_ne_zero hw, one_div, ENNReal.toReal_inv, ← one_div]
    congr 1
    exact (eLpNorm_map_measure (hg_sm.aestronglyMeasurable.congr hmap_ae.symm)
      hemb.measurable.aemeasurable)
  have heLp_le : w ^ (1 / p.toReal) * eLpNorm (fun a ↦ (f : Ω → 𝕜) (emb a)) p ν ≤ ‖f‖ₑ := by
    rw [← heLp_eq, Lp.eNorm_def]
    exact eLpNorm_mono_measure (f : Ω → 𝕜) hle
  have hfin : eLpNorm (fun a ↦ (f : Ω → 𝕜) (emb a)) p ν < ∞ := by
    by_contra! htop
    have hinf : eLpNorm (fun a ↦ (f : Ω → 𝕜) (emb a)) p ν = ∞ := top_unique htop
    rw [hinf] at heLp_le
    have hw_rpow_pos : w ^ (1 / p.toReal) ≠ 0 := by simp [hw]
    rw [ENNReal.mul_top hw_rpow_pos] at heLp_le
    exact eNorm_lt_top.not_ge heLp_le
  exact ⟨hfin, heLp_eq⟩

private def pullEmbLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {μ : Measure Ω} {w : ℝ≥0∞} (hw : w ≠ 0)
    {emb : α → Ω} (hemb : MeasurableEmbedding emb) (hle : w • ν.map emb ≤ μ) :
    Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 p ν where
  toFun f := (pullEmb_memLp hw hemb hle f).1.toLp (fun a ↦ (f : Ω → 𝕜) (emb a))
  map_add' f₁ f₂ := by
    apply Lp.ext
    have hadd_emb : (fun a ↦ ((f₁ + f₂ : Lp 𝕜 p μ) : Ω → 𝕜) (emb a)) =ᵐ[ν]
        fun a ↦ (f₁ : Ω → 𝕜) (emb a) + (f₂ : Ω → 𝕜) (emb a) := by
      have h1 : ∀ᵐ ω ∂(w • ν.map emb),
          ((f₁ + f₂ : Lp 𝕜 p μ) : Ω → 𝕜) ω = (f₁ : Ω → 𝕜) ω + (f₂ : Ω → 𝕜) ω :=
        ae_mono hle (Lp.coeFn_add f₁ f₂)
      rw [Measure.ae_ennreal_smul_measure_iff hw] at h1
      exact hemb.ae_map_iff.mp h1
    filter_upwards [MemLp.coeFn_toLp (pullEmb_memLp hw hemb hle (f₁ + f₂)).1,
      MemLp.coeFn_toLp (pullEmb_memLp hw hemb hle f₁).1,
      MemLp.coeFn_toLp (pullEmb_memLp hw hemb hle f₂).1,
      Lp.coeFn_add ((pullEmb_memLp hw hemb hle f₁).1.toLp _)
        ((pullEmb_memLp hw hemb hle f₂).1.toLp _), hadd_emb] with a h0 hA hB hsum heq
    simp only [Pi.add_apply] at hsum heq
    rw [h0, hsum, hA, hB, heq]
  map_smul' c f := by
    apply Lp.ext
    have hsm_emb : (fun a ↦ ((c • f : Lp 𝕜 p μ) : Ω → 𝕜) (emb a)) =ᵐ[ν]
        fun a ↦ c • (f : Ω → 𝕜) (emb a) := by
      have h1 : ∀ᵐ ω ∂(w • ν.map emb),
          ((c • f : Lp 𝕜 p μ) : Ω → 𝕜) ω = c • (f : Ω → 𝕜) ω :=
        ae_mono hle (Lp.coeFn_smul c f)
      rw [Measure.ae_ennreal_smul_measure_iff hw] at h1
      exact hemb.ae_map_iff.mp h1
    filter_upwards [MemLp.coeFn_toLp (pullEmb_memLp hw hemb hle (c • f)).1,
      MemLp.coeFn_toLp (pullEmb_memLp hw hemb hle f).1,
      Lp.coeFn_smul c ((pullEmb_memLp hw hemb hle f).1.toLp _), hsm_emb] with a h0 hA hsm heq
    simp only [Pi.smul_apply, RingHom.id_apply] at hsm heq ⊢
    rw [h0, hsm, hA, heq]

private lemma pullEmbLp_coeFn {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {μ : Measure Ω} {w : ℝ≥0∞} (hw : w ≠ 0)
    {emb : α → Ω} (hemb : MeasurableEmbedding emb) (hle : w • ν.map emb ≤ μ)
    (f : Lp 𝕜 p μ) :
    (pullEmbLp hw hemb hle f : α → 𝕜) =ᵐ[ν] fun a ↦ (f : Ω → 𝕜) (emb a) :=
  MemLp.coeFn_toLp (pullEmb_memLp hw hemb hle f).1

private lemma pullEmbLp_weighted_enorm {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {μ : Measure Ω} {w : ℝ≥0∞} (hw : w ≠ 0)
    {emb : α → Ω} (hemb : MeasurableEmbedding emb) (hle : w • ν.map emb ≤ μ)
    (f : Lp 𝕜 p μ) :
    w ^ (1 / p.toReal) * ‖pullEmbLp hw hemb hle f‖ₑ =
      eLpNorm (f : Ω → 𝕜) p (w • ν.map emb) := by
  have h1 : ‖pullEmbLp hw hemb hle f‖ₑ = eLpNorm (fun a ↦ (f : Ω → 𝕜) (emb a)) p ν := by
    change ‖(pullEmb_memLp hw hemb hle f).1.toLp _‖ₑ = _
    exact Lp.eNorm_toLp _
  rw [h1, (pullEmb_memLp hw hemb hle f).2]

private lemma convex_weighted_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {𝕜 Ω₁ Ω₂ : Type*} [RCLike 𝕜] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : Lp 𝕜 p
      (ENNReal.ofReal (a / (a + b)) • μ₁.map Sum.inl +
        ENNReal.ofReal (b / (a + b)) • μ₂.map Sum.inr)) :
    let hab := a + b
    let w₁ := ENNReal.ofReal (a / hab)
    let w₂ := ENNReal.ofReal (b / hab)
    let hw₁ : w₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos ha (add_pos ha hb))).ne'
    let hw₂ : w₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hb (add_pos ha hb))).ne'
    let P₁ :=
      pullEmbLp (𝕜 := 𝕜) (p := p) hw₁ MeasurableEmbedding.inl (Measure.le_add_right le_rfl)
    let P₂ :=
      pullEmbLp (𝕜 := 𝕜) (p := p) hw₂ MeasurableEmbedding.inr (Measure.le_add_left le_rfl)
    a * ‖P₁ f‖ + b * ‖P₂ f‖ ≤ (a + b) * ‖f‖ := by
  intro hab w₁ w₂ hw₁ hw₂ P₁ P₂
  let μ := w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr
  have hab_pos : 0 < hab := add_pos ha hb
  have hw₁_ne_top : w₁ ≠ ∞ := ENNReal.ofReal_ne_top
  have hw₂_ne_top : w₂ ≠ ∞ := ENNReal.ofReal_ne_top
  have hw₁_le : w₁ • μ₁.map Sum.inl ≤ μ := Measure.le_add_right le_rfl
  have hw₂_le : w₂ • μ₂.map Sum.inr ≤ μ := Measure.le_add_left le_rfl
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_ne p ∞ with rfl | hp_ne_top
  · have hP1 : ‖P₁ f‖ ≤ ‖f‖ := by
      have h1 : ‖P₁ f‖ₑ ≤ ‖f‖ₑ := by
        have h := pullEmbLp_weighted_enorm hw₁ MeasurableEmbedding.inl hw₁_le f
        simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, one_mul] at h
        rw [h, Lp.eNorm_def]
        exact eLpNorm_mono_measure (f : Ω₁ ⊕ Ω₂ → 𝕜) hw₁_le
      rw [← toReal_eNorm, ← toReal_eNorm]
      exact ENNReal.toReal_mono eNorm_ne_top h1
    have hP2 : ‖P₂ f‖ ≤ ‖f‖ := by
      have h2 : ‖P₂ f‖ₑ ≤ ‖f‖ₑ := by
        have h := pullEmbLp_weighted_enorm hw₂ MeasurableEmbedding.inr hw₂_le f
        simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, one_mul] at h
        rw [h, Lp.eNorm_def]
        exact eLpNorm_mono_measure (f : Ω₁ ⊕ Ω₂ → 𝕜) hw₂_le
      rw [← toReal_eNorm, ← toReal_eNorm]
      exact ENNReal.toReal_mono eNorm_ne_top h2
    calc a * ‖P₁ f‖ + b * ‖P₂ f‖ ≤ a * ‖f‖ + b * ‖f‖ := by gcongr
      _ = (a + b) * ‖f‖ := (add_mul a b ‖f‖).symm
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_ne_top
    have hp_ge : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_ne_top).mpr (Fact.out : 1 ≤ p)
    have hsum_eLp : eLpNorm (f : Ω₁ ⊕ Ω₂ → 𝕜) p (w₁ • μ₁.map Sum.inl) ^ p.toReal +
        eLpNorm (f : Ω₁ ⊕ Ω₂ → 𝕜) p (w₂ • μ₂.map Sum.inr) ^ p.toReal ≤ ‖f‖ₑ ^ p.toReal := by
      let g := (Lp.aestronglyMeasurable f).mk (f : Ω₁ ⊕ Ω₂ → 𝕜)
      have hg_ae : (f : Ω₁ ⊕ Ω₂ → 𝕜) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
      have h_lint_add :
          ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂(w₁ • μ₁.map Sum.inl) +
          ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂(w₂ • μ₂.map Sum.inr) =
          ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂μ := by
        have hg₁ : (f : Ω₁ ⊕ Ω₂ → 𝕜) =ᵐ[w₁ • μ₁.map Sum.inl] g := ae_mono hw₁_le hg_ae
        have hg₂ : (f : Ω₁ ⊕ Ω₂ → 𝕜) =ᵐ[w₂ • μ₂.map Sum.inr] g := ae_mono hw₂_le hg_ae
        have h1 : ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂(w₁ • μ₁.map Sum.inl) =
            ∫⁻ ω, ‖g ω‖ₑ ^ p.toReal ∂(w₁ • μ₁.map Sum.inl) :=
          lintegral_congr_ae (hg₁.mono fun ω hω ↦ by dsimp only; rw [hω])
        have h2 : ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂(w₂ • μ₂.map Sum.inr) =
            ∫⁻ ω, ‖g ω‖ₑ ^ p.toReal ∂(w₂ • μ₂.map Sum.inr) :=
          lintegral_congr_ae (hg₂.mono fun ω hω ↦ by dsimp only; rw [hω])
        have h3 : ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂μ =
            ∫⁻ ω, ‖g ω‖ₑ ^ p.toReal ∂μ :=
          lintegral_congr_ae (hg_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
        rw [h1, h2, h3]
        exact (lintegral_add_measure (fun ω ↦ ‖g ω‖ₑ ^ p.toReal)
          (w₁ • μ₁.map Sum.inl) (w₂ • μ₂.map Sum.inr)).symm
      have hae₁ : AEStronglyMeasurable (f : Ω₁ ⊕ Ω₂ → 𝕜) (w₁ • μ₁.map Sum.inl) :=
        (Lp.aestronglyMeasurable f).mono_measure hw₁_le
      have hae₂ : AEStronglyMeasurable (f : Ω₁ ⊕ Ω₂ → 𝕜) (w₂ • μ₂.map Sum.inr) :=
        (Lp.aestronglyMeasurable f).mono_measure hw₂_le
      have h_e1 : eLpNorm (f : Ω₁ ⊕ Ω₂ → 𝕜) p (w₁ • μ₁.map Sum.inl) ^ p.toReal =
          ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂(w₁ • μ₁.map Sum.inl) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hae₁,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      have h_e2 : eLpNorm (f : Ω₁ ⊕ Ω₂ → 𝕜) p (w₂ • μ₂.map Sum.inr) ^ p.toReal =
          ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂(w₂ • μ₂.map Sum.inr) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hae₂,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      have h_ef : ‖f‖ₑ ^ p.toReal = ∫⁻ ω, ‖(f : Ω₁ ⊕ Ω₂ → 𝕜) ω‖ₑ ^ p.toReal ∂μ := by
        rw [Lp.eNorm_def,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top (Lp.aestronglyMeasurable f),
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      rw [h_e1, h_e2, h_ef, h_lint_add]
    have h_left₁ : eLpNorm (f : Ω₁ ⊕ Ω₂ → 𝕜) p (w₁ • μ₁.map Sum.inl) ^ p.toReal =
        w₁ * ‖P₁ f‖ₑ ^ p.toReal := by
      rw [← pullEmbLp_weighted_enorm hw₁ MeasurableEmbedding.inl hw₁_le f,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have h_left₂ : eLpNorm (f : Ω₁ ⊕ Ω₂ → 𝕜) p (w₂ • μ₂.map Sum.inr) ^ p.toReal =
        w₂ * ‖P₂ f‖ₑ ^ p.toReal := by
      rw [← pullEmbLp_weighted_enorm hw₂ MeasurableEmbedding.inr hw₂_le f,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [h_left₁, h_left₂] at hsum_eLp
    have h_real := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_ne_top)
      hsum_eLp
    have hw1_nn : 0 ≤ a / hab := div_nonneg ha.le hab_pos.le
    have hw2_nn : 0 ≤ b / hab := div_nonneg hb.le hab_pos.le
    rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top hw₁_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_ne_top))
        (ENNReal.mul_ne_top hw₂_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_ne_top)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw1_nn,
      ENNReal.toReal_ofReal hw2_nn, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow, toReal_eNorm, toReal_eNorm, toReal_eNorm] at h_real
    have hconv : (a / hab * ‖P₁ f‖ + b / hab * ‖P₂ f‖) ^ p.toReal ≤
        a / hab * ‖P₁ f‖ ^ p.toReal + b / hab * ‖P₂ f‖ ^ p.toReal := by
      have hcvx := (convexOn_rpow hp_ge).2 (Set.mem_Ici.mpr (norm_nonneg (P₁ f)))
        (Set.mem_Ici.mpr (norm_nonneg (P₂ f))) hw1_nn hw2_nn
        (by rw [← add_div, div_self hab_pos.ne'])
      simpa [smul_eq_mul] using hcvx
    have h_norm_div : a / hab * ‖P₁ f‖ + b / hab * ‖P₂ f‖ ≤ ‖f‖ :=
      (Real.rpow_le_rpow_iff (by positivity) (norm_nonneg f) hp_pos).mp (hconv.trans h_real)
    have h_mul := mul_le_mul_of_nonneg_left h_norm_div hab_pos.le
    calc a * ‖P₁ f‖ + b * ‖P₂ f‖
        = hab * (a / hab * ‖P₁ f‖ + b / hab * ‖P₂ f‖) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hab_pos.ne',
            ← mul_assoc, mul_div_cancel₀ _ hab_pos.ne']
      _ ≤ hab * ‖f‖ := h_mul
      _ = (a + b) * ‖f‖ := rfl

private lemma integralOpENorm_add_le_aux {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (S T : E →L[𝕜] F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hS : S.integralOpENorm p < ENNReal.ofReal a)
    (hT : T.integralOpENorm p < ENNReal.ofReal b) :
    (S + T).integralOpENorm p ≤ ENNReal.ofReal (a + b) := by
  obtain ⟨_, ⟨Ω₁, ms₁, μ₁, hprob₁, S₁, R₁, hfac₁, rfl⟩, hSR₁⟩ := sInf_lt_iff.mp hS
  obtain ⟨_, ⟨Ω₂, ms₂, μ₂, hprob₂, S₂, R₂, hfac₂, rfl⟩, hSR₂⟩ := sInf_lt_iff.mp hT
  have hS_zero (h0 : ‖S₁‖ = 0) : S = 0 := by
    rw [norm_eq_zero.mp h0, comp_zero, comp_zero] at hfac₁
    ext x
    have hn : ‖S x‖ = 0 := by
      rw [← (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map]
      change ‖((NormedSpace.inclusionInDoubleDual 𝕜 F).comp S) x‖ = 0
      rw [hfac₁]; simp
    exact norm_eq_zero.mp hn
  have hT_zero (h0 : ‖S₂‖ = 0) : T = 0 := by
    rw [norm_eq_zero.mp h0, comp_zero, comp_zero] at hfac₂
    ext x
    have hn : ‖T x‖ = 0 := by
      rw [← (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map]
      change ‖((NormedSpace.inclusionInDoubleDual 𝕜 F).comp T) x‖ = 0
      rw [hfac₂]; simp
    exact norm_eq_zero.mp hn
  by_cases h0₁ : ‖S₁‖ = 0
  · rw [hS_zero h0₁, zero_add]
    exact hT.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  by_cases h0₂ : ‖S₂‖ = 0
  · rw [hT_zero h0₂, add_zero]
    exact hS.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hprod₁ : ‖S₁‖ * ‖R₁‖ < a := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg S₁)] at hSR₁
    exact (ENNReal.ofReal_lt_ofReal_iff ha).mp hSR₁
  have hprod₂ : ‖S₂‖ * ‖R₂‖ < b := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg S₂)] at hSR₂
    exact (ENNReal.ofReal_lt_ofReal_iff hb).mp hSR₂
  let S₁' : E →L[𝕜] Lp 𝕜 ∞ μ₁ := (RCLike.ofReal ‖S₁‖⁻¹ : 𝕜) • S₁
  let R₁' : Lp 𝕜 p μ₁ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) := (RCLike.ofReal ‖S₁‖ : 𝕜) • R₁
  let S₂' : E →L[𝕜] Lp 𝕜 ∞ μ₂ := (RCLike.ofReal ‖S₂‖⁻¹ : 𝕜) • S₂
  let R₂' : Lp 𝕜 p μ₂ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) := (RCLike.ofReal ‖S₂‖ : 𝕜) • R₂
  have hS₁'_norm : ‖S₁'‖ ≤ 1 := by
    simp only [S₁', norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg S₁)), inv_mul_cancel₀ h0₁, le_refl]
  have hS₂'_norm : ‖S₂'‖ ≤ 1 := by
    simp only [S₂', norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg S₂)), inv_mul_cancel₀ h0₂, le_refl]
  have hR₁'_norm : ‖R₁'‖ ≤ a := by
    simp only [R₁', norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg S₁)]
    exact hprod₁.le
  have hR₂'_norm : ‖R₂'‖ ≤ b := by
    simp only [R₂', norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg S₂)]
    exact hprod₂.le
  have hfac₁' : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp S =
      R₁'.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ₁).comp S₁') := by
    ext x ψ
    have hcd : (RCLike.ofReal ‖S₁‖⁻¹ : 𝕜) * (RCLike.ofReal ‖S₁‖ : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ h0₁, RCLike.ofReal_one]
    have hbase := DFunLike.congr_fun (DFunLike.congr_fun hfac₁ x) ψ
    simp only [comp_apply, smul_apply, S₁', R₁', map_smul] at hbase ⊢
    rw [smul_smul, hcd, one_smul]
    exact hbase
  have hfac₂' : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T =
      R₂'.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ₂).comp S₂') := by
    ext x ψ
    have hcd : (RCLike.ofReal ‖S₂‖⁻¹ : 𝕜) * (RCLike.ofReal ‖S₂‖ : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ h0₂, RCLike.ofReal_one]
    have hbase := DFunLike.congr_fun (DFunLike.congr_fun hfac₂ x) ψ
    simp only [comp_apply, smul_apply, S₂', R₂', map_smul] at hbase ⊢
    rw [smul_smul, hcd, one_smul]
    exact hbase
  let hab : ℝ := a + b
  have hab_pos : 0 < hab := add_pos ha hb
  let w₁ : ℝ≥0∞ := ENNReal.ofReal (a / hab)
  let w₂ : ℝ≥0∞ := ENNReal.ofReal (b / hab)
  have hw₁_pos : 0 < w₁ := ENNReal.ofReal_pos.mpr (div_pos ha hab_pos)
  have hw₂_pos : 0 < w₂ := ENNReal.ofReal_pos.mpr (div_pos hb hab_pos)
  have hw_sum : w₁ + w₂ = 1 := by
    rw [← ENNReal.ofReal_add (div_nonneg ha.le hab_pos.le) (div_nonneg hb.le hab_pos.le),
      ← add_div, div_self hab_pos.ne', ENNReal.ofReal_one]
  let Ω : Type (max u v w) := Ω₁ ⊕ Ω₂
  let μ : Measure Ω := w₁ • μ₁.map Sum.inl + w₂ • μ₂.map Sum.inr
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply MeasurableEmbedding.inl.measurable MeasurableSet.univ,
      Measure.map_apply MeasurableEmbedding.inr.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
    exact hw_sum
  have hw₁_le : w₁ • μ₁.map Sum.inl ≤ μ := Measure.le_add_right le_rfl
  have hw₂_le : w₂ • μ₂.map Sum.inr ≤ μ := Measure.le_add_left le_rfl
  let S_sum : E →L[𝕜] Lp 𝕜 ∞ μ :=
    sumElimLp hw₁_pos.ne' hw₂_pos.ne' S₁' S₂' hS₁'_norm hS₂'_norm
  have hS_sum_norm : ‖S_sum‖ₑ ≤ 1 :=
    enorm_sumElimLp_le_one hw₁_pos.ne' hw₂_pos.ne' S₁' S₂' hS₁'_norm hS₂'_norm
  let P₁ := pullEmbLp (𝕜 := 𝕜) (p := p) hw₁_pos.ne' MeasurableEmbedding.inl hw₁_le
  let P₂ := pullEmbLp (𝕜 := 𝕜) (p := p) hw₂_pos.ne' MeasurableEmbedding.inr hw₂_le
  let R_sum : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ R₁' (P₁ f) + R₂' (P₂ f)
        map_add' := fun f₁ f₂ ↦ by simp only [map_add]; abel
        map_smul' := fun c f ↦ by simp only [map_smul, RingHom.id_apply, smul_add] }
      (a + b)
      (fun f ↦ by
        calc ‖R₁' (P₁ f) + R₂' (P₂ f)‖ ≤ ‖R₁' (P₁ f)‖ + ‖R₂' (P₂ f)‖ := norm_add_le _ _
          _ ≤ ‖R₁'‖ * ‖P₁ f‖ + ‖R₂'‖ * ‖P₂ f‖ := add_le_add (R₁'.le_opNorm _) (R₂'.le_opNorm _)
          _ ≤ a * ‖P₁ f‖ + b * ‖P₂ f‖ := by gcongr
          _ ≤ (a + b) * ‖f‖ := convex_weighted_norm_le ha hb f)
  have hR_sum_norm : ‖R_sum‖ₑ ≤ ENNReal.ofReal (a + b) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le _ hab_pos.le _)
  have hfac_sum : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp (S + T) =
      R_sum.comp ((MeasureTheory.Lp.inftyToLp 𝕜 p μ).comp S_sum) := by
    ext x ψ
    have hP1 : P₁ (MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x)) =
        MeasureTheory.Lp.inftyToLp 𝕜 p μ₁ (S₁' x) := by
      apply Lp.ext
      have h_inf := MeasureTheory.Lp.coeFn_inftyToLp (p := p) μ (S_sum x)
      have h_S := sumElimLp_coeFn hw₁_pos.ne' hw₂_pos.ne' S₁' S₂' hS₁'_norm hS₂'_norm x
      have h_comb : (fun ω₁ ↦ ((MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x) : Lp 𝕜 p μ) : Ω → 𝕜)
          (Sum.inl ω₁)) =ᵐ[μ₁] (S₁' x : Ω₁ → 𝕜) := by
        have h1 : ∀ᵐ ω ∂(w₁ • μ₁.map Sum.inl),
            ((MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x) : Lp 𝕜 p μ) : Ω → 𝕜) ω =
              Sum.elim (S₁' x : Ω₁ → 𝕜) (S₂' x : Ω₂ → 𝕜) ω :=
          ae_mono hw₁_le (h_inf.trans h_S)
        rw [Measure.ae_ennreal_smul_measure_iff hw₁_pos.ne'] at h1
        exact MeasurableEmbedding.inl.ae_map_iff.mp h1
      filter_upwards
        [pullEmbLp_coeFn hw₁_pos.ne' MeasurableEmbedding.inl hw₁_le
            (MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x)),
          h_comb, (MeasureTheory.Lp.coeFn_inftyToLp (p := p) μ₁ (S₁' x)).symm] with ω₁ hA hB hC
      exact hA.trans (hB.trans hC)
    have hP2 : P₂ (MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x)) =
        MeasureTheory.Lp.inftyToLp 𝕜 p μ₂ (S₂' x) := by
      apply Lp.ext
      have h_inf := MeasureTheory.Lp.coeFn_inftyToLp (p := p) μ (S_sum x)
      have h_S := sumElimLp_coeFn hw₁_pos.ne' hw₂_pos.ne' S₁' S₂' hS₁'_norm hS₂'_norm x
      have h_comb : (fun ω₂ ↦ ((MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x) : Lp 𝕜 p μ) : Ω → 𝕜)
          (Sum.inr ω₂)) =ᵐ[μ₂] (S₂' x : Ω₂ → 𝕜) := by
        have h2 : ∀ᵐ ω ∂(w₂ • μ₂.map Sum.inr),
            ((MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x) : Lp 𝕜 p μ) : Ω → 𝕜) ω =
              Sum.elim (S₁' x : Ω₁ → 𝕜) (S₂' x : Ω₂ → 𝕜) ω :=
          ae_mono hw₂_le (h_inf.trans h_S)
        rw [Measure.ae_ennreal_smul_measure_iff hw₂_pos.ne'] at h2
        exact MeasurableEmbedding.inr.ae_map_iff.mp h2
      filter_upwards
        [pullEmbLp_coeFn hw₂_pos.ne' MeasurableEmbedding.inr hw₂_le
            (MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x)),
          h_comb, (MeasureTheory.Lp.coeFn_inftyToLp (p := p) μ₂ (S₂' x)).symm] with ω₂ hA hB hC
      exact hA.trans (hB.trans hC)
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun hfac₁' x) ψ
    have h2 := DFunLike.congr_fun (DFunLike.congr_fun hfac₂' x) ψ
    simp only [comp_apply, map_add, add_apply] at h1 h2 ⊢
    change (NormedSpace.inclusionInDoubleDual 𝕜 F) (S x) ψ +
        (NormedSpace.inclusionInDoubleDual 𝕜 F) (T x) ψ =
      (R₁' (P₁ (MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x))) +
        R₂' (P₂ (MeasureTheory.Lp.inftyToLp 𝕜 p μ (S_sum x)))) ψ
    rw [hP1, hP2, add_apply, h1, h2]
  calc
    (S + T).integralOpENorm p ≤ ‖S_sum‖ₑ * ‖R_sum‖ₑ :=
      integralOpENorm_le_of_factorization p (S + T) μ S_sum R_sum hfac_sum
    _ ≤ 1 * ENNReal.ofReal (a + b) := mul_le_mul' hS_sum_norm hR_sum_norm
    _ = ENNReal.ofReal (a + b) := one_mul _

/-- Subadditivity of the $p$-integral gauge ($1 \le p \le \infty$). -/
theorem integralOpENorm_add_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (S T : E →L[𝕜] F) :
    (S + T).integralOpENorm p ≤ S.integralOpENorm p + T.integralOpENorm p := by
  by_cases hS : S.integralOpENorm p = ∞; · simp [hS]
  by_cases hT : T.integralOpENorm p = ∞; · simp [hT]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  by_cases hr_top : r = ∞
  · simp [hr_top]
  have hr_ne_top : r ≠ ∞ := hr_top
  let a₀ : ℝ := (S.integralOpENorm p).toReal
  let b₀ : ℝ := (T.integralOpENorm p).toReal
  have hsum_real : a₀ + b₀ < r.toReal := by
    have h1 := ENNReal.toReal_strict_mono hr_ne_top hr
    rwa [ENNReal.toReal_add hS hT] at h1
  let δ : ℝ := (r.toReal - (a₀ + b₀)) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hsum_real)
  have ha_pos : 0 < a₀ + δ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ_pos
  have hb_pos : 0 < b₀ + δ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ_pos
  have hSa : S.integralOpENorm p < ENNReal.ofReal (a₀ + δ) := by
    rw [← ENNReal.ofReal_toReal hS]
    exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (lt_add_of_pos_right _ hδ_pos)
  have hTb : T.integralOpENorm p < ENNReal.ofReal (b₀ + δ) := by
    rw [← ENNReal.ofReal_toReal hT]
    exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr (lt_add_of_pos_right _ hδ_pos)
  calc
    (S + T).integralOpENorm p ≤ ENNReal.ofReal ((a₀ + δ) + (b₀ + δ)) :=
      integralOpENorm_add_le_aux p S T ha_pos hb_pos hSa hTb
    _ = ENNReal.ofReal r.toReal := by congr 1; dsimp [δ]; ring
    _ ≤ r := ENNReal.ofReal_toReal_le

end IntegralOperator

end ContinuousLinearMap
