module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.ChartAdaptedNorms

/-!
# Single-Step Hyperbolic Flow Shadowing Estimates

This module bundles the quantitative parameter setup (`ShadowParam`) and establishes the core
forward/backward flow-box linearization (`ShadowParam.core`) and single-step transverse transition
contraction estimates (`ShadowParam.step_props`) used by `FlowShadowing`.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section ShadowingStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Internal parameter bundle for the single-step Poincaré transition estimates. -/
public structure ShadowParam
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (t₀ t₁ : ℝ) where
  ht₀ : 0 < t₀
  ht₀₁ : t₀ ≤ t₁
  /-- Adapted-metric decay rate `μ`. -/
  μ : ℝ
  /-- Adapted-metric integration window `T`. -/
  T : ℝ
  /-- Uniform chart-splitting bound `BCh`. -/
  BCh : ℝ
  /-- Uniform `chartFlowDeriv` norm bound `KA`. -/
  KA : ℝ
  /-- Lower adapted-to-Euclidean norm constant `cE`. -/
  cE : ℝ
  /-- Upper adapted-to-Euclidean norm constant `CE`. -/
  CE : ℝ
  /-- Base exponential contraction `exp (-μ * t₀)`. -/
  lam0 : ℝ
  /-- Margin contraction factor `θ = (1 + lam0) / 2`. -/
  θ : ℝ
  /-- Contraction margin `gap = θ - lam0`. -/
  gap : ℝ
  /-- Shifted derivative bound `KA + 1`. -/
  KA1 : ℝ
  /-- Adapted-norm continuity tolerance `εAd`. -/
  εAd : ℝ
  /-- Splitting continuity tolerance `εSp`. -/
  εSp : ℝ
  /-- Combined single-step linearization tolerance `εStep`. -/
  εStep : ℝ
  /-- Chart flow derivative tolerance `εFlow`. -/
  εFlow : ℝ
  /-- Flow-box derivative tolerance `ηBox`. -/
  ηBox : ℝ
  /-- Uniform flow-box radius `rBox`. -/
  rBox : ℝ
  /-- Flow derivative closeness radius `ρFlow`. -/
  ρFlow : ℝ
  /-- Adapted-norm continuity radius `δAd`. -/
  δAd : ℝ
  /-- Splitting continuity radius `δSp`. -/
  δSp : ℝ
  /-- Local-maximality isolating neighborhood `Uiso`. -/
  Uiso : Set M
  /-- Metric thickening radius inside `Uiso`. -/
  εIso : ℝ
  /-- Initial closeness radius preserving `εIso` over `[0, 2 * t₁]`. -/
  ε₀ : ℝ
  /-- Upper splitting bound `max BCh 1`. -/
  B1 : ℝ
  /-- Domain expansion constant `Mdom`. -/
  Mdom : ℝ
  /-- Time-shift Lipschitz bound `Cs`. -/
  Cs : ℝ
  /-- Euclidean transverse shadowing radius `ρEcap`. -/
  ρEcap : ℝ
  /-- Adapted-norm transverse shadowing radius `ρH`. -/
  ρH : ℝ
  /-- Pseudo-orbit jump tolerance `δSh`. -/
  δSh : ℝ
  /-- Expanded Euclidean domain radius `ρDom`. -/
  ρDom : ℝ
  hμ_pos : 0 < μ
  hT_pos : 0 < T
  hBCh_pos : 0 < BCh
  hKA_pos : 0 < KA
  hcE_pos : 0 < cE
  hCE_pos : 0 < CE
  hcE_le_CE : cE ≤ CE
  hlam0_eq : lam0 = Real.exp (-μ * t₀)
  hlam0_pos : 0 < lam0
  hlam0_lt1 : lam0 < 1
  hθ_pos : 0 < θ
  hθ_lt1 : θ < 1
  hgap_eq : gap = θ - lam0
  hgap_pos : 0 < gap
  hKA1_eq : KA1 = KA + 1
  hKA1_pos : 0 < KA1
  hεAd_pos : 0 < εAd
  hεAd_le : εAd ≤ gap * cE / (4 * KA1)
  hεSp_pos : 0 < εSp
  hεSp_le : εSp ≤ 1 / (4 * KA1 * KA1)
  hεStep_pos : 0 < εStep
  hεStep_le1 : εStep ≤ gap * cE / (4 * CE)
  hεStep_le2 : εStep ≤ 1 / (4 * KA1 * B1)
  hεFlow_pos : 0 < εFlow
  hεFlow_le1 : εFlow ≤ εStep / 2
  hεFlow_le2 : εFlow ≤ 1
  hηBox_pos : 0 < ηBox
  hηBox_le : ηBox ≤ 1 / 4
  hηBox_err : (ηBox / (1 - ηBox)) * KA1 ≤ εStep / 2
  hrBox_pos : 0 < rBox
  hrBox_le : rBox ≤ 𝒜.rCh
  hρFlow_pos : 0 < ρFlow
  hB1_pos : 0 < B1
  h1_le_B1 : 1 ≤ B1
  hBCh_le_B1 : BCh ≤ B1
  hMdom_eq : Mdom = 8 * B1 * B1 * KA1 * KA1 + 8
  hMdom_pos : 0 < Mdom
  hCs_eq : Cs = 2 * B1 * KA1 / 𝒜.cDist + 2 * B1 * KA1
  hCs_pos : 0 < Cs
  hρEcap_pos : 0 < ρEcap
  hρH_eq : ρH = cE * ρEcap
  hρH_pos : 0 < ρH
  hδSh_pos : 0 < δSh
  hρDom_eq : ρDom = 4 * B1 * KA1 * ρEcap
  hρE_rBox : ρEcap ≤ rBox / (4 * Mdom)
  hρE_ρFlow : ρEcap ≤ ρFlow / (2 * Mdom)
  hρE_t₀ : ρEcap ≤ t₀ / (8 * Cs)
  hρE_ε₀ : ρEcap ≤ ε₀ / (2 * 𝒜.CNorm)
  hρE_rCh : ρEcap ≤ 𝒜.rCh / 4
  hδ_δAt : δSh < 𝒜.δAt
  hδ_δAd : δSh ≤ δAd
  hδ_δSp : δSh ≤ δSp
  hδ_cDist : δSh / 𝒜.cDist ≤ ρEcap / 2
  hδ_t₀ : δSh ≤ t₀ / (8 * Cs)
  hδ_selfmap : (2 * CE * KA1 / 𝒜.cDist) * δSh ≤ (1 - θ) * ρH
  hS_contr : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
    adaptedNormS φ gRiem μ T (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
      Real.exp (-μ * t) * adaptedNormS φ gRiem μ T x v
  hU_contr : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
    adaptedNormU φ gRiem μ T (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v) ≤
      Real.exp (-μ * t) * adaptedNormU φ gRiem μ T x v
  hBCh : ∀ (a : Fin 𝒜.L) (x : M), x ∈ Λ → x ∈ 𝒜.outerSet a →
    ‖chartProjS h 𝒜 a x‖ ≤ BCh ∧ ‖chartProjU h 𝒜 a x‖ ≤ BCh ∧
    ‖chartProjH h 𝒜 a x‖ ≤ BCh ∧ ‖chartTimeForm h 𝒜 a x‖ ≤ BCh ∧
    ‖chartX 𝒜 X a x‖ ≤ BCh
  hKA : ∀ (a b : Fin 𝒜.L) (t : ℝ), t ∈ Set.Icc (-t₁) t₁ →
    ∀ x ∈ Λ, x ∈ 𝒜.outerSet a → φ t x ∈ 𝒜.outerSet b →
      ‖chartFlowDeriv 𝒜 φ a b t x‖ ≤ KA
  hnorm_bounds : ∀ (a : Fin 𝒜.L) (x : M), x ∈ Λ → x ∈ 𝒜.outerSet a →
    (∀ w : E, chartTimeForm h 𝒜 a x w = 0 → cE * ‖w‖ ≤ chartAdapH h 𝒜 μ T a x w) ∧
    (∀ w : E, chartAdapH h 𝒜 μ T a x w ≤ CE * ‖w‖) ∧
    ‖chartProjS h 𝒜 a x‖ ≤ BCh ∧ ‖chartProjU h 𝒜 a x‖ ≤ BCh ∧
    ‖chartProjH h 𝒜 a x‖ ≤ BCh ∧ ‖chartTimeForm h 𝒜 a x‖ ≤ BCh ∧
    ‖chartX 𝒜 X a x‖ ≤ BCh
  hbox : ∀ (a : Fin 𝒜.L) (x : M), x ∈ Λ → x ∈ 𝒜.midSet a →
    ∀ w ∈ Metric.closedBall (0 : E) rBox,
      flowBox h 𝒜 a x w ∈ (𝒜.chart a).source ∧
      DifferentiableAt ℝ (flowBoxChart h 𝒜 a x) w ∧
      ‖fderiv ℝ (flowBoxChart h 𝒜 a x) w - ContinuousLinearMap.id ℝ E‖ ≤ ηBox
  hflow : ∀ (a b : Fin 𝒜.L) (t : ℝ), t ∈ Set.Icc (-t₁) t₁ →
    ∀ x ∈ Λ, x ∈ 𝒜.innerSet a → φ t x ∈ 𝒜.midSet b →
      ∀ u₁ ∈ Metric.closedBall (𝒜.chart a x) ρFlow,
      ∀ u₂ ∈ Metric.closedBall (𝒜.chart a x) ρFlow,
        φ t ((𝒜.chart a).symm u₁) ∈ (𝒜.chart b).source ∧
        ‖(𝒜.chart b (φ t ((𝒜.chart a).symm u₁)) - 𝒜.chart b (φ t ((𝒜.chart a).symm u₂))) -
          chartFlowDeriv 𝒜 φ a b t x (u₁ - u₂)‖ ≤ εFlow * ‖u₁ - u₂‖
  hδAd : ∀ (a : Fin 𝒜.L) (x y : M),
    x ∈ Λ → x ∈ 𝒜.midSet a → y ∈ Λ → y ∈ 𝒜.midSet a → dist x y ≤ δAd →
    ∀ w : E,
      |chartAdapS h 𝒜 μ T a x w - chartAdapS h 𝒜 μ T a y w| ≤ εAd * ‖w‖ ∧
      |chartAdapU h 𝒜 μ T a x w - chartAdapU h 𝒜 μ T a y w| ≤ εAd * ‖w‖
  hδSp : ∀ (a : Fin 𝒜.L) (x y : M),
    x ∈ Λ → x ∈ 𝒜.midSet a → y ∈ Λ → y ∈ 𝒜.midSet a → dist x y ≤ δSp →
    ‖chartProjS h 𝒜 a x - chartProjS h 𝒜 a y‖ ≤ εSp ∧
    ‖chartProjU h 𝒜 a x - chartProjU h 𝒜 a y‖ ≤ εSp ∧
    ‖chartProjH h 𝒜 a x - chartProjH h 𝒜 a y‖ ≤ εSp ∧
    ‖chartTimeForm h 𝒜 a x - chartTimeForm h 𝒜 a y‖ ≤ εSp ∧
    ‖chartX 𝒜 X a x - chartX 𝒜 X a y‖ ≤ εSp
  hUiso_max : (⋂ t : ℝ, (fun y : M ↦ φ t y) '' closure Uiso) = Λ
  hεIso : ∀ x ∈ Λ, ∀ y : M, dist y x ≤ εIso → y ∈ Uiso
  hε₀ : ∀ x ∈ Λ, ∀ y : M, dist y x ≤ ε₀ →
    ∀ s ∈ Set.Icc (0 : ℝ) (2 * t₁), dist (φ s y) (φ s x) ≤ εIso

/-- Derived auxiliary inequalities for `ShadowParam`. -/
public lemma ShadowParam.derived_bounds
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (S : ShadowParam h 𝒜 t₀ t₁) :
    1 ≤ S.KA1 ∧
    S.Mdom * S.ρEcap ≤ S.rBox / 4 ∧
    S.Mdom * S.ρEcap ≤ S.ρFlow / 2 ∧
    (1 - S.ηBox)⁻¹ ≤ 2 ∧
    S.rBox / 4 ≤ ((1 - S.ηBox) / (1 + S.ηBox)) * S.rBox ∧
    S.rBox / 4 ≤ (1 - S.ηBox) * S.rBox ∧
    S.ρEcap ≤ S.ρDom ∧
    S.ρDom ≤ S.Mdom * S.ρEcap ∧
    S.KA1 * S.ρDom + S.ρEcap / 2 ≤ S.Mdom * S.ρEcap := by
  have h1KA1 : 1 ≤ S.KA1 := by linarith [S.hKA1_eq, S.hKA_pos]
  have hMrBox : S.Mdom * S.ρEcap ≤ S.rBox / 4 := by
    calc S.Mdom * S.ρEcap ≤ S.Mdom * (S.rBox / (4 * S.Mdom)) :=
          mul_le_mul_of_nonneg_left S.hρE_rBox S.hMdom_pos.le
      _ = S.rBox / 4 := by field_simp [S.hMdom_pos.ne']
  have hMρFlow : S.Mdom * S.ρEcap ≤ S.ρFlow / 2 := by
    calc S.Mdom * S.ρEcap ≤ S.Mdom * (S.ρFlow / (2 * S.Mdom)) :=
          mul_le_mul_of_nonneg_left S.hρE_ρFlow S.hMdom_pos.le
      _ = S.ρFlow / 2 := by field_simp [S.hMdom_pos.ne']
  have hinv2 : (1 - S.ηBox)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [S.hηBox_le]) (by norm_num)]
    linarith [S.hηBox_le]
  have hfrac : S.rBox / 4 ≤ ((1 - S.ηBox) / (1 + S.ηBox)) * S.rBox := by
    have h1 : (1 : ℝ) / 4 ≤ (1 - S.ηBox) / (1 + S.ηBox) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [S.hηBox_pos])]
      linarith [S.hηBox_le]
    have := mul_le_mul_of_nonneg_right h1 S.hrBox_pos.le
    linarith
  have hrBox4 : S.rBox / 4 ≤ (1 - S.ηBox) * S.rBox := by nlinarith [S.hrBox_pos, S.hηBox_le]
  have hρE_ρDom : S.ρEcap ≤ S.ρDom := by
    have h1 : 1 ≤ 4 * S.B1 * S.KA1 := by nlinarith [S.h1_le_B1, h1KA1]
    rw [S.hρDom_eq]; nlinarith [S.hρEcap_pos]
  have hB1_sq : S.B1 ≤ S.B1 * S.B1 := by nlinarith [S.h1_le_B1]
  have hKA1_sq : S.KA1 ≤ S.KA1 * S.KA1 := by nlinarith [h1KA1]
  have hρDom_M : S.ρDom ≤ S.Mdom * S.ρEcap := by
    have hcoef : 4 * S.B1 * S.KA1 ≤ S.Mdom := by
      rw [S.hMdom_eq]
      have h1 : S.B1 * S.KA1 ≤ (S.B1 * S.B1) * (S.KA1 * S.KA1) :=
        mul_le_mul hB1_sq hKA1_sq S.hKA1_pos.le (mul_nonneg S.hB1_pos.le S.hB1_pos.le)
      have h2 : S.B1 * S.KA1 ≤ S.B1 * S.B1 * S.KA1 * S.KA1 := by linarith [show
        (S.B1 * S.B1) * (S.KA1 * S.KA1) = S.B1 * S.B1 * S.KA1 * S.KA1 by ring]
      nlinarith [mul_nonneg S.hB1_pos.le S.hKA1_pos.le]
    rw [S.hρDom_eq]; exact mul_le_mul_of_nonneg_right hcoef S.hρEcap_pos.le
  have hKA1_ρDom : S.KA1 * S.ρDom + S.ρEcap / 2 ≤ S.Mdom * S.ρEcap := by
    have hcoef : 4 * S.B1 * S.KA1 * S.KA1 + 1 / 2 ≤ S.Mdom := by
      rw [S.hMdom_eq]
      have h1 : S.B1 * (S.KA1 * S.KA1) ≤ (S.B1 * S.B1) * (S.KA1 * S.KA1) :=
        mul_le_mul_of_nonneg_right hB1_sq (mul_nonneg S.hKA1_pos.le S.hKA1_pos.le)
      have h2 : S.B1 * S.KA1 * S.KA1 ≤ S.B1 * S.B1 * S.KA1 * S.KA1 := by
        linarith [show S.B1 * (S.KA1 * S.KA1) = S.B1 * S.KA1 * S.KA1 by ring,
          show (S.B1 * S.B1) * (S.KA1 * S.KA1) = S.B1 * S.B1 * S.KA1 * S.KA1 by ring]
      nlinarith [mul_nonneg S.hB1_pos.le (mul_nonneg S.hKA1_pos.le S.hKA1_pos.le)]
    calc S.KA1 * S.ρDom + S.ρEcap / 2 = (4 * S.B1 * S.KA1 * S.KA1 + 1 / 2) * S.ρEcap := by
          rw [S.hρDom_eq]; ring
      _ ≤ S.Mdom * S.ρEcap := mul_le_mul_of_nonneg_right hcoef S.hρEcap_pos.le
  exact ⟨h1KA1, hMrBox, hMρFlow, hinv2, hfrac, hrBox4, hρE_ρDom, hρDom_M, hKA1_ρDom⟩

/-- Core forward and backward flow-box linearization estimates for `transStep`. -/
public lemma ShadowParam.core
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (S : ShadowParam h 𝒜 t₀ t₁)
    (a b : Fin 𝒜.L) (x z : M) (t : ℝ)
    (hxΛ : x ∈ Λ) (ha : Metric.ball x 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hzΛ : z ∈ Λ) (hb : Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet b)
    (ht : t ∈ Set.Icc t₀ t₁) (hjump : dist (φ t x) z ≤ S.δSh) :
    let y := φ t x
    (∀ v : E, chartTimeForm h 𝒜 a x v = 0 → ‖v‖ ≤ S.ρDom →
      φ t (flowBox h 𝒜 a x v) ∈ (𝒜.chart b).source ∧
      ‖𝒜.chart b (φ t (flowBox h 𝒜 a x v)) - 𝒜.chart b z‖ ≤
        S.KA1 * ‖v‖ + dist y z / 𝒜.cDist ∧
      𝒜.chart b (φ t (flowBox h 𝒜 a x v)) ∈
        Metric.closedBall (𝒜.chart b z) ((1 - S.ηBox) * S.rBox)) ∧
    (∀ v₁ v₂ : E, chartTimeForm h 𝒜 a x v₁ = 0 → ‖v₁‖ ≤ S.ρDom →
      chartTimeForm h 𝒜 a x v₂ = 0 → ‖v₂‖ ≤ S.ρDom →
      ‖(flowBoxInv h 𝒜 b z S.rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v₁))) -
        flowBoxInv h 𝒜 b z S.rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v₂)))) -
        chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖ ≤ S.εStep * ‖v₁ - v₂‖) ∧
    (∀ u : E, chartTimeForm h 𝒜 b z u = 0 → ‖u‖ ≤ S.ρEcap →
      φ (-t) (flowBox h 𝒜 b z u) ∈ (𝒜.chart a).source ∧
      ‖𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u)) - 𝒜.chart a x‖ ≤
        S.KA1 * (‖u‖ + dist y z / 𝒜.cDist) ∧
      𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u)) ∈
        Metric.closedBall (𝒜.chart a x) ((1 - S.ηBox) * S.rBox) ∧
      ‖transStep h 𝒜 S.rBox b a z x (-t) u‖ ≤ S.ρDom) ∧
    (∀ u₁ u₂ : E, chartTimeForm h 𝒜 b z u₁ = 0 → ‖u₁‖ ≤ S.ρEcap →
      chartTimeForm h 𝒜 b z u₂ = 0 → ‖u₂‖ ≤ S.ρEcap →
      ‖(flowBoxInv h 𝒜 a x S.rBox (𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u₁))) -
        flowBoxInv h 𝒜 a x S.rBox (𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u₂)))) -
        chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖ ≤ S.εStep * ‖u₁ - u₂‖) := by
  dsimp only
  obtain ⟨h1KA1, hMrBox, hMρFlow, hinv2, _, hrBox4, _, hρDom_M, hKA1_ρDom⟩ := S.derived_bounds
  let y : M := φ t x
  have hx_in : x ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hz_in : z ∈ 𝒜.innerSet b := hb (Metric.mem_ball_self 𝒜.δAt_pos)
  have hy_in : y ∈ 𝒜.innerSet b := hb (by rw [Metric.mem_ball]; exact hjump.trans_lt S.hδ_δAt)
  have hx_mid : x ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hx_in
  have hz_mid : z ∈ 𝒜.midSet b := 𝒜.innerSet_sub_midSet b hz_in
  have hy_mid : y ∈ 𝒜.midSet b := 𝒜.innerSet_sub_midSet b hy_in
  have hxsrc : x ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hx_mid
  have hzsrc : z ∈ (𝒜.chart b).source := 𝒜.midSet_sub_source b hz_mid
  have hysrc : y ∈ (𝒜.chart b).source := 𝒜.midSet_sub_source b hy_mid
  have hyΛ : y ∈ Λ := h.mem_of_flow t hxΛ
  have ht_icc : t ∈ Set.Icc (-t₁) t₁ := ⟨by linarith [ht.1, S.ht₀, S.ht₀₁], ht.2⟩
  have hnt_icc : -t ∈ Set.Icc (-t₁) t₁ := ⟨by linarith [ht.2], by linarith [ht.1, S.ht₀, S.ht₀₁]⟩
  have hKA_fwd : ‖chartFlowDeriv 𝒜 φ a b t x‖ ≤ S.KA :=
    S.hKA a b t ht_icc x hxΛ (𝒜.midSet_sub_outerSet a hx_mid) (𝒜.midSet_sub_outerSet b hy_mid)
  have hφnt_y : φ (-t) y = x := by
    dsimp only [y]; rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
  have hKA_bwd : ‖chartFlowDeriv 𝒜 φ b a (-t) y‖ ≤ S.KA := by
    refine S.hKA b a (-t) hnt_icc y hyΛ (𝒜.midSet_sub_outerSet b hy_mid) ?_
    rw [hφnt_y]; exact 𝒜.midSet_sub_outerSet a hx_mid
  have hyz_ch : ‖𝒜.chart b y - 𝒜.chart b z‖ ≤ dist y z / 𝒜.cDist :=
    (le_div_iff₀' 𝒜.cDist_pos).mpr (𝒜.dist_bounds_pts hy_mid hz_mid).1
  have hdist_div : dist y z / 𝒜.cDist ≤ S.ρEcap / 2 :=
    (div_le_div_of_nonneg_right hjump 𝒜.cDist_pos.le).trans S.hδ_cDist
  have hKA_εFlow : S.KA + S.εFlow ≤ S.KA1 := by linarith [S.hKA1_eq, S.hεFlow_le2]
  have hfwd_basic : ∀ v : E, chartTimeForm h 𝒜 a x v = 0 → ‖v‖ ≤ S.ρDom →
      φ t (flowBox h 𝒜 a x v) ∈ (𝒜.chart b).source ∧
      ‖𝒜.chart b (φ t (flowBox h 𝒜 a x v)) - 𝒜.chart b z‖ ≤
        S.KA1 * ‖v‖ + dist y z / 𝒜.cDist ∧
      𝒜.chart b (φ t (flowBox h 𝒜 a x v)) ∈
        Metric.closedBall (𝒜.chart b z) ((1 - S.ηBox) * S.rBox) := by
    intro v hv0 hvnorm
    have hv_ball : 𝒜.chart a x + v ∈ Metric.closedBall (𝒜.chart a x) S.ρFlow := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hvnorm.trans (hρDom_M.trans (hMρFlow.trans (by linarith [S.hρFlow_pos])))
    have hfl := S.hflow a b t ht_icc x hxΛ hx_in hy_mid (𝒜.chart a x + v) hv_ball
      (𝒜.chart a x) (Metric.mem_closedBall_self S.hρFlow_pos.le)
    rw [add_sub_cancel_left, (𝒜.chart a).left_inv hxsrc] at hfl
    rw [flowBox_of_timeForm_zero h 𝒜 hxΛ hxsrc hv0]
    have hdiff_y : ‖𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b y‖ ≤
        S.KA1 * ‖v‖ := by
      have htri : ‖𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b y‖ ≤
          ‖𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b y -
            chartFlowDeriv 𝒜 φ a b t x v‖ + ‖chartFlowDeriv 𝒜 φ a b t x v‖ := by
        have := norm_add_le
          (𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b y -
            chartFlowDeriv 𝒜 φ a b t x v) (chartFlowDeriv 𝒜 φ a b t x v)
        rwa [sub_add_cancel] at this
      have hAv : ‖chartFlowDeriv 𝒜 φ a b t x v‖ ≤ S.KA * ‖v‖ :=
        ((chartFlowDeriv 𝒜 φ a b t x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hKA_fwd (norm_nonneg v))
      calc ‖𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b y‖
          ≤ S.εFlow * ‖v‖ + S.KA * ‖v‖ := htri.trans (add_le_add hfl.2 hAv)
        _ = (S.KA + S.εFlow) * ‖v‖ := by ring
        _ ≤ S.KA1 * ‖v‖ := mul_le_mul_of_nonneg_right hKA_εFlow (norm_nonneg v)
    have hdiff_z : ‖𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b z‖ ≤
        S.KA1 * ‖v‖ + dist y z / 𝒜.cDist := by
      have htri : ‖𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b z‖ ≤
          ‖𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b y‖ +
            ‖𝒜.chart b y - 𝒜.chart b z‖ := by
        have := norm_add_le
          (𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b y)
          (𝒜.chart b y - 𝒜.chart b z)
        rwa [sub_add_sub_cancel] at this
      exact htri.trans (add_le_add hdiff_y hyz_ch)
    refine ⟨hfl.1, hdiff_z, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖𝒜.chart b (φ t ((𝒜.chart a).symm (𝒜.chart a x + v))) - 𝒜.chart b z‖
        ≤ S.KA1 * S.ρDom + S.ρEcap / 2 :=
          hdiff_z.trans (add_le_add (mul_le_mul_of_nonneg_left hvnorm S.hKA1_pos.le) hdist_div)
      _ ≤ S.Mdom * S.ρEcap := hKA1_ρDom
      _ ≤ S.rBox / 4 := hMrBox
      _ ≤ (1 - S.ηBox) * S.rBox := hrBox4
  have hfwd_lin : ∀ v₁ v₂ : E, chartTimeForm h 𝒜 a x v₁ = 0 → ‖v₁‖ ≤ S.ρDom →
      chartTimeForm h 𝒜 a x v₂ = 0 → ‖v₂‖ ≤ S.ρDom →
      ‖(flowBoxInv h 𝒜 b z S.rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v₁))) -
        flowBoxInv h 𝒜 b z S.rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v₂)))) -
        chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖ ≤ S.εStep * ‖v₁ - v₂‖ := by
    intro v₁ v₂ hv₁ hv₁n hv₂ hv₂n
    let y₁ : E := 𝒜.chart b (φ t (flowBox h 𝒜 a x v₁))
    let y₂ : E := 𝒜.chart b (φ t (flowBox h 𝒜 a x v₂))
    have hy₁_in := (hfwd_basic v₁ hv₁ hv₁n).2.2
    have hy₂_in := (hfwd_basic v₂ hv₂ hv₂n).2.2
    have hv₁_ball : 𝒜.chart a x + v₁ ∈ Metric.closedBall (𝒜.chart a x) S.ρFlow := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hv₁n.trans (hρDom_M.trans (hMρFlow.trans (by linarith [S.hρFlow_pos])))
    have hv₂_ball : 𝒜.chart a x + v₂ ∈ Metric.closedBall (𝒜.chart a x) S.ρFlow := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hv₂n.trans (hρDom_M.trans (hMρFlow.trans (by linarith [S.hρFlow_pos])))
    have hfl := (S.hflow a b t ht_icc x hxΛ hx_in hy_mid (𝒜.chart a x + v₁) hv₁_ball
      (𝒜.chart a x + v₂) hv₂_ball).2
    rw [show (𝒜.chart a x + v₁) - (𝒜.chart a x + v₂) = v₁ - v₂ by abel] at hfl
    have hfl' : ‖(y₁ - y₂) - chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖ ≤ S.εFlow * ‖v₁ - v₂‖ := by
      simpa only [y₁, y₂, flowBox_of_timeForm_zero h 𝒜 hxΛ hxsrc hv₁,
        flowBox_of_timeForm_zero h 𝒜 hxΛ hxsrc hv₂] using hfl
    have hy12_norm : ‖y₁ - y₂‖ ≤ S.KA1 * ‖v₁ - v₂‖ := by
      have htri : ‖y₁ - y₂‖ ≤ ‖(y₁ - y₂) - chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖ +
          ‖chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖ := by
        have := norm_add_le ((y₁ - y₂) - chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂))
          (chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂))
        rwa [sub_add_cancel] at this
      have hAv : ‖chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖ ≤ S.KA * ‖v₁ - v₂‖ :=
        ((chartFlowDeriv 𝒜 φ a b t x).le_opNorm (v₁ - v₂)).trans
          (mul_le_mul_of_nonneg_right hKA_fwd (norm_nonneg _))
      calc ‖y₁ - y₂‖ ≤ (S.KA + S.εFlow) * ‖v₁ - v₂‖ := by linarith
        _ ≤ S.KA1 * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hKA_εFlow (norm_nonneg _)
    have hinv := (banachInv_bounds (flowBoxChart_zero h 𝒜 hzsrc) S.hrBox_pos S.hηBox_pos.le
      (by linarith [S.hηBox_le]) (fun u hu ↦ (S.hbox b z hzΛ hz_mid u hu).2.1)
      (fun u hu ↦ (S.hbox b z hzΛ hz_mid u hu).2.2) hy₁_in hy₂_in).2
    have htri : ‖(flowBoxInv h 𝒜 b z S.rBox y₁ - flowBoxInv h 𝒜 b z S.rBox y₂) -
          chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖ ≤
        ‖(flowBoxInv h 𝒜 b z S.rBox y₁ - flowBoxInv h 𝒜 b z S.rBox y₂) - (y₁ - y₂)‖ +
        ‖(y₁ - y₂) - chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖ := by
      have := norm_add_le
        ((flowBoxInv h 𝒜 b z S.rBox y₁ - flowBoxInv h 𝒜 b z S.rBox y₂) - (y₁ - y₂))
        ((y₁ - y₂) - chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂))
      rwa [sub_add_sub_cancel] at this
    have hη_nn : 0 ≤ S.ηBox / (1 - S.ηBox) := div_nonneg S.hηBox_pos.le (by linarith [S.hηBox_le])
    calc ‖(flowBoxInv h 𝒜 b z S.rBox y₁ - flowBoxInv h 𝒜 b z S.rBox y₂) -
            chartFlowDeriv 𝒜 φ a b t x (v₁ - v₂)‖
        ≤ (S.ηBox / (1 - S.ηBox)) * ‖y₁ - y₂‖ + S.εFlow * ‖v₁ - v₂‖ :=
          htri.trans (add_le_add hinv hfl')
      _ ≤ (S.ηBox / (1 - S.ηBox)) * (S.KA1 * ‖v₁ - v₂‖) + (S.εStep / 2) * ‖v₁ - v₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hy12_norm hη_nn)
            (mul_le_mul_of_nonneg_right S.hεFlow_le1 (norm_nonneg _))
      _ = ((S.ηBox / (1 - S.ηBox)) * S.KA1 + S.εStep / 2) * ‖v₁ - v₂‖ := by ring
      _ ≤ (S.εStep / 2 + S.εStep / 2) * ‖v₁ - v₂‖ :=
          mul_le_mul_of_nonneg_right (add_le_add S.hηBox_err le_rfl) (norm_nonneg _)
      _ = S.εStep * ‖v₁ - v₂‖ := by ring
  have hbwd_ball : ∀ u : E, ‖u‖ ≤ S.ρEcap →
      𝒜.chart b z + u ∈ Metric.closedBall (𝒜.chart b y) S.ρFlow := fun u hun ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖(𝒜.chart b z + u) - 𝒜.chart b y‖ ≤ ‖𝒜.chart b y - 𝒜.chart b z‖ + ‖u‖ := by
      have := norm_add_le (𝒜.chart b z - 𝒜.chart b y) u
      rw [sub_add_eq_add_sub, norm_sub_rev (𝒜.chart b z) (𝒜.chart b y)] at this
      exact this
    have h2 : S.ρEcap / 2 + S.ρEcap ≤ S.Mdom * S.ρEcap := by
      have : (3 : ℝ) / 2 ≤ S.Mdom := by
        rw [S.hMdom_eq]
        have : 0 ≤ 8 * S.B1 * S.B1 * S.KA1 * S.KA1 := by
          have hB := S.hB1_pos.le; have hK := S.hKA1_pos.le; positivity
        linarith
      nlinarith [S.hρEcap_pos]
    calc ‖(𝒜.chart b z + u) - 𝒜.chart b y‖
        ≤ dist y z / 𝒜.cDist + ‖u‖ := htri.trans (add_le_add hyz_ch le_rfl)
      _ ≤ S.ρEcap / 2 + S.ρEcap := add_le_add hdist_div hun
      _ ≤ S.Mdom * S.ρEcap := h2
      _ ≤ S.ρFlow / 2 := hMρFlow
      _ ≤ S.ρFlow := by linarith [S.hρFlow_pos]
  have hbwd_basic : ∀ u : E, chartTimeForm h 𝒜 b z u = 0 → ‖u‖ ≤ S.ρEcap →
      φ (-t) (flowBox h 𝒜 b z u) ∈ (𝒜.chart a).source ∧
      ‖𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u)) - 𝒜.chart a x‖ ≤
        S.KA1 * (‖u‖ + dist y z / 𝒜.cDist) ∧
      𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u)) ∈
        Metric.closedBall (𝒜.chart a x) ((1 - S.ηBox) * S.rBox) ∧
      ‖transStep h 𝒜 S.rBox b a z x (-t) u‖ ≤ S.ρDom := by
    intro u hu0 hun
    have hx_mid' : φ (-t) y ∈ 𝒜.midSet a := by rwa [hφnt_y]
    have hfl := S.hflow b a (-t) hnt_icc y hyΛ hy_in hx_mid' (𝒜.chart b z + u) (hbwd_ball u hun)
      (𝒜.chart b y) (Metric.mem_closedBall_self S.hρFlow_pos.le)
    rw [(𝒜.chart b).left_inv hysrc, hφnt_y] at hfl
    rw [flowBox_of_timeForm_zero h 𝒜 hzΛ hzsrc hu0]
    have hzu_norm : ‖(𝒜.chart b z + u) - 𝒜.chart b y‖ ≤ ‖u‖ + dist y z / 𝒜.cDist := by
      have htri : ‖(𝒜.chart b z + u) - 𝒜.chart b y‖ ≤ ‖𝒜.chart b y - 𝒜.chart b z‖ + ‖u‖ := by
        have := norm_add_le (𝒜.chart b z - 𝒜.chart b y) u
        rw [sub_add_eq_add_sub, norm_sub_rev (𝒜.chart b z) (𝒜.chart b y)] at this
        exact this
      linarith
    have hdiff_x : ‖𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u))) - 𝒜.chart a x‖ ≤
        S.KA1 * (‖u‖ + dist y z / 𝒜.cDist) := by
      have htri : ‖𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u))) - 𝒜.chart a x‖ ≤
          ‖𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u))) - 𝒜.chart a x -
            chartFlowDeriv 𝒜 φ b a (-t) y ((𝒜.chart b z + u) - 𝒜.chart b y)‖ +
          ‖chartFlowDeriv 𝒜 φ b a (-t) y ((𝒜.chart b z + u) - 𝒜.chart b y)‖ := by
        have := norm_add_le
          (𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u))) - 𝒜.chart a x -
            chartFlowDeriv 𝒜 φ b a (-t) y ((𝒜.chart b z + u) - 𝒜.chart b y))
          (chartFlowDeriv 𝒜 φ b a (-t) y ((𝒜.chart b z + u) - 𝒜.chart b y))
        rwa [sub_add_cancel] at this
      have hBu : ‖chartFlowDeriv 𝒜 φ b a (-t) y ((𝒜.chart b z + u) - 𝒜.chart b y)‖ ≤
          S.KA * ‖(𝒜.chart b z + u) - 𝒜.chart b y‖ :=
        ((chartFlowDeriv 𝒜 φ b a (-t) y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hKA_bwd (norm_nonneg _))
      calc ‖𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u))) - 𝒜.chart a x‖
          ≤ (S.KA + S.εFlow) * ‖(𝒜.chart b z + u) - 𝒜.chart b y‖ := by linarith [hfl.2, hBu]
        _ ≤ S.KA1 * (‖u‖ + dist y z / 𝒜.cDist) :=
            mul_le_mul hKA_εFlow hzu_norm (norm_nonneg _) S.hKA1_pos.le
    have hinA : 𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u))) ∈
        Metric.closedBall (𝒜.chart a x) ((1 - S.ηBox) * S.rBox) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hcoef : 3 / 2 * S.KA1 ≤ S.Mdom := by
        rw [S.hMdom_eq]
        have hB1_sq : 1 ≤ S.B1 * S.B1 := by nlinarith [S.h1_le_B1]
        have hKA1_sq : S.KA1 ≤ S.KA1 * S.KA1 := by nlinarith [h1KA1]
        have hprod : S.KA1 ≤ S.B1 * S.B1 * S.KA1 * S.KA1 := by
          have := mul_le_mul hB1_sq hKA1_sq S.hKA1_pos.le (by positivity)
          linarith [show (S.B1 * S.B1) * (S.KA1 * S.KA1) = S.B1 * S.B1 * S.KA1 * S.KA1 by ring]
        nlinarith [S.hKA1_pos]
      calc ‖𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u))) - 𝒜.chart a x‖
          ≤ S.KA1 * (S.ρEcap + S.ρEcap / 2) :=
            hdiff_x.trans (mul_le_mul_of_nonneg_left (add_le_add hun hdist_div) S.hKA1_pos.le)
        _ = (3 / 2 * S.KA1) * S.ρEcap := by ring
        _ ≤ S.Mdom * S.ρEcap := mul_le_mul_of_nonneg_right hcoef S.hρEcap_pos.le
        _ ≤ S.rBox / 4 := hMrBox
        _ ≤ (1 - S.ηBox) * S.rBox := hrBox4
    refine ⟨hfl.1, hdiff_x, hinA, ?_⟩
    have h0A := flowBoxChart_zero h 𝒜 hxsrc
    have hinv0 := banachInv_center h0A S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
      (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.1) (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.2)
    have hinv_bd := (banachInv_bounds h0A S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
      (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.1) (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.2)
      hinA (Metric.mem_closedBall_self (by nlinarith [S.hrBox_pos, S.hηBox_le]))).1
    rw [hinv0, sub_zero] at hinv_bd
    have hHbd : ‖chartProjH h 𝒜 a x‖ ≤ S.B1 :=
      (S.hBCh a x hxΛ (𝒜.midSet_sub_outerSet a hx_mid)).2.2.1.trans S.hBCh_le_B1
    rw [transStep_eq, flowBox_of_timeForm_zero h 𝒜 hzΛ hzsrc hu0]
    calc ‖chartProjH h 𝒜 a x (flowBoxInv h 𝒜 a x S.rBox
            (𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u)))))‖
        ≤ S.B1 * ‖flowBoxInv h 𝒜 a x S.rBox
            (𝒜.chart a (φ (-t) ((𝒜.chart b).symm (𝒜.chart b z + u))))‖ :=
          ((chartProjH h 𝒜 a x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hHbd (norm_nonneg _))
      _ ≤ S.B1 * (2 * (S.KA1 * (S.ρEcap + S.ρEcap / 2))) :=
          mul_le_mul_of_nonneg_left
            (hinv_bd.trans (mul_le_mul hinv2
              (hdiff_x.trans (mul_le_mul_of_nonneg_left (add_le_add hun hdist_div) S.hKA1_pos.le))
              (norm_nonneg _) (by norm_num))) S.hB1_pos.le
      _ ≤ S.ρDom := by
          rw [S.hρDom_eq]; nlinarith [mul_nonneg S.hB1_pos.le S.hKA1_pos.le, S.hρEcap_pos]
  have hbwd_lin : ∀ u₁ u₂ : E, chartTimeForm h 𝒜 b z u₁ = 0 → ‖u₁‖ ≤ S.ρEcap →
      chartTimeForm h 𝒜 b z u₂ = 0 → ‖u₂‖ ≤ S.ρEcap →
      ‖(flowBoxInv h 𝒜 a x S.rBox (𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u₁))) -
        flowBoxInv h 𝒜 a x S.rBox (𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u₂)))) -
        chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖ ≤ S.εStep * ‖u₁ - u₂‖ := by
    intro u₁ u₂ hu₁ hu₁n hu₂ hu₂n
    let w₁ : E := 𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u₁))
    let w₂ : E := 𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u₂))
    have hw₁_in := (hbwd_basic u₁ hu₁ hu₁n).2.2.1
    have hw₂_in := (hbwd_basic u₂ hu₂ hu₂n).2.2.1
    have hx_mid' : φ (-t) y ∈ 𝒜.midSet a := by rwa [hφnt_y]
    have hfl := (S.hflow b a (-t) hnt_icc y hyΛ hy_in hx_mid'
      (𝒜.chart b z + u₁) (hbwd_ball u₁ hu₁n) (𝒜.chart b z + u₂) (hbwd_ball u₂ hu₂n)).2
    rw [show (𝒜.chart b z + u₁) - (𝒜.chart b z + u₂) = u₁ - u₂ by abel] at hfl
    have hfl' : ‖(w₁ - w₂) - chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖ ≤ S.εFlow * ‖u₁ - u₂‖ := by
      simpa only [w₁, w₂, flowBox_of_timeForm_zero h 𝒜 hzΛ hzsrc hu₁,
        flowBox_of_timeForm_zero h 𝒜 hzΛ hzsrc hu₂] using hfl
    have hw12_norm : ‖w₁ - w₂‖ ≤ S.KA1 * ‖u₁ - u₂‖ := by
      have htri : ‖w₁ - w₂‖ ≤ ‖(w₁ - w₂) - chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖ +
          ‖chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖ := by
        have := norm_add_le ((w₁ - w₂) - chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂))
          (chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂))
        rwa [sub_add_cancel] at this
      have hBu : ‖chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖ ≤ S.KA * ‖u₁ - u₂‖ :=
        ((chartFlowDeriv 𝒜 φ b a (-t) y).le_opNorm (u₁ - u₂)).trans
          (mul_le_mul_of_nonneg_right hKA_bwd (norm_nonneg _))
      calc ‖w₁ - w₂‖ ≤ (S.KA + S.εFlow) * ‖u₁ - u₂‖ := by linarith
        _ ≤ S.KA1 * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hKA_εFlow (norm_nonneg _)
    have hinv := (banachInv_bounds (flowBoxChart_zero h 𝒜 hxsrc) S.hrBox_pos S.hηBox_pos.le
      (by linarith [S.hηBox_le]) (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.1)
      (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.2) hw₁_in hw₂_in).2
    have htri : ‖(flowBoxInv h 𝒜 a x S.rBox w₁ - flowBoxInv h 𝒜 a x S.rBox w₂) -
          chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖ ≤
        ‖(flowBoxInv h 𝒜 a x S.rBox w₁ - flowBoxInv h 𝒜 a x S.rBox w₂) - (w₁ - w₂)‖ +
        ‖(w₁ - w₂) - chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖ := by
      have := norm_add_le
        ((flowBoxInv h 𝒜 a x S.rBox w₁ - flowBoxInv h 𝒜 a x S.rBox w₂) - (w₁ - w₂))
        ((w₁ - w₂) - chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂))
      rwa [sub_add_sub_cancel] at this
    have hη_nn : 0 ≤ S.ηBox / (1 - S.ηBox) := div_nonneg S.hηBox_pos.le (by linarith [S.hηBox_le])
    calc ‖(flowBoxInv h 𝒜 a x S.rBox w₁ - flowBoxInv h 𝒜 a x S.rBox w₂) -
            chartFlowDeriv 𝒜 φ b a (-t) y (u₁ - u₂)‖
        ≤ (S.ηBox / (1 - S.ηBox)) * ‖w₁ - w₂‖ + S.εFlow * ‖u₁ - u₂‖ :=
          htri.trans (add_le_add hinv hfl')
      _ ≤ (S.ηBox / (1 - S.ηBox)) * (S.KA1 * ‖u₁ - u₂‖) + (S.εStep / 2) * ‖u₁ - u₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hw12_norm hη_nn)
            (mul_le_mul_of_nonneg_right S.hεFlow_le1 (norm_nonneg _))
      _ = ((S.ηBox / (1 - S.ηBox)) * S.KA1 + S.εStep / 2) * ‖u₁ - u₂‖ := by ring
      _ ≤ (S.εStep / 2 + S.εStep / 2) * ‖u₁ - u₂‖ :=
          mul_le_mul_of_nonneg_right (add_le_add S.hηBox_err le_rfl) (norm_nonneg _)
      _ = S.εStep * ‖u₁ - u₂‖ := by ring
  exact ⟨hfwd_basic, hfwd_lin, hbwd_basic, hbwd_lin⟩

/-- Forward/backward orbit, inversion, and time-shift bounds for `transStep`. -/
private lemma ShadowParam.step_props_inv
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (S : ShadowParam h 𝒜 t₀ t₁)
    (a b : Fin 𝒜.L) (x z : M) (t : ℝ)
    (hxΛ : x ∈ Λ) (ha : Metric.ball x 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hzΛ : z ∈ Λ) (hb : Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet b)
    (ht : t ∈ Set.Icc t₀ t₁) (hjump : dist (φ t x) z ≤ S.δSh) :
    (∀ v : E, chartTimeForm h 𝒜 a x v = 0 → chartAdapH h 𝒜 S.μ S.T a x v ≤ S.ρH →
      flowBox h 𝒜 b z (transStep h 𝒜 S.rBox a b x z t v) =
        φ (t - transTimeShift h 𝒜 S.rBox a b x z t v) (flowBox h 𝒜 a x v) ∧
      transStep h 𝒜 S.rBox b a z x (-t) (transStep h 𝒜 S.rBox a b x z t v) = v ∧
      |transTimeShift h 𝒜 S.rBox a b x z t v| ≤ S.Cs * (‖v‖ + dist (φ t x) z) ∧
      |transTimeShift h 𝒜 S.rBox a b x z t v| ≤ t₀ / 2) ∧
    (∀ u : E, chartTimeForm h 𝒜 b z u = 0 → chartAdapH h 𝒜 S.μ S.T b z u ≤ S.ρH →
      transStep h 𝒜 S.rBox a b x z t (transStep h 𝒜 S.rBox b a z x (-t) u) = u) := by
  obtain ⟨h1KA1, hMrBox, _, hinv2, hfrac, _, hρE_ρDom, _, _⟩ := S.derived_bounds
  have hc := S.core a b x z t hxΛ ha hzΛ hb ht hjump
  dsimp only at hc
  let y : M := φ t x
  have hx_in : x ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hz_in : z ∈ 𝒜.innerSet b := hb (Metric.mem_ball_self 𝒜.δAt_pos)
  have hx_mid : x ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hx_in
  have hz_mid : z ∈ 𝒜.midSet b := 𝒜.innerSet_sub_midSet b hz_in
  have hxO : x ∈ 𝒜.outerSet a := 𝒜.midSet_sub_outerSet a hx_mid
  have hzO : z ∈ 𝒜.outerSet b := 𝒜.midSet_sub_outerSet b hz_mid
  have hxsrc : x ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hx_mid
  have hzsrc : z ∈ (𝒜.chart b).source := 𝒜.midSet_sub_source b hz_mid
  have hnorm_v : ∀ v : E, chartTimeForm h 𝒜 a x v = 0 → chartAdapH h 𝒜 S.μ S.T a x v ≤ S.ρH →
      ‖v‖ ≤ S.ρEcap := fun v hv0 hvH ↦
    le_of_mul_le_mul_left (((S.hnorm_bounds a x hxΛ hxO).1 v hv0).trans (hvH.trans_eq S.hρH_eq))
      S.hcE_pos
  have hnorm_u : ∀ u : E, chartTimeForm h 𝒜 b z u = 0 → chartAdapH h 𝒜 S.μ S.T b z u ≤ S.ρH →
      ‖u‖ ≤ S.ρEcap := fun u hu0 huH ↦
    le_of_mul_le_mul_left (((S.hnorm_bounds b z hzΛ hzO).1 u hu0).trans (huH.trans_eq S.hρH_eq))
      S.hcE_pos
  have hdist_div : dist y z / 𝒜.cDist ≤ S.ρEcap / 2 :=
    (div_le_div_of_nonneg_right hjump 𝒜.cDist_pos.le).trans S.hδ_cDist
  have hcoef_M : 1 + 3 * S.B1 * S.B1 * S.KA1 ≤ S.Mdom := by
    rw [S.hMdom_eq]
    have hKA1_sq : S.KA1 ≤ S.KA1 * S.KA1 := by nlinarith [h1KA1]
    have hprod : S.B1 * S.B1 * S.KA1 ≤ S.B1 * S.B1 * S.KA1 * S.KA1 := by
      have := mul_le_mul_of_nonneg_left hKA1_sq (mul_nonneg S.hB1_pos.le S.hB1_pos.le)
      linarith [show (S.B1 * S.B1) * (S.KA1 * S.KA1) = S.B1 * S.B1 * S.KA1 * S.KA1 by ring,
        show (S.B1 * S.B1) * S.KA1 = S.B1 * S.B1 * S.KA1 by ring]
    have hnn : 0 ≤ S.B1 * S.B1 * S.KA1 :=
      mul_nonneg (mul_nonneg S.hB1_pos.le S.hB1_pos.le) S.hKA1_pos.le
    linarith
  refine ⟨?_, ?_⟩
  · intro v hv0 hvH
    have hvn : ‖v‖ ≤ S.ρEcap := hnorm_v v hv0 hvH
    have hfb := hc.1 v hv0 (hvn.trans hρE_ρDom)
    have horb := flowBox_transStep_eq h 𝒜 S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
      hzΛ hzsrc (S.hbox b z hzΛ hz_mid) hfb.1 hfb.2.2
    have h0B := flowBoxChart_zero h 𝒜 hzsrc
    have hinv0 := banachInv_center h0B S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
      (fun w hw ↦ (S.hbox b z hzΛ hz_mid w hw).2.1) (fun w hw ↦ (S.hbox b z hzΛ hz_mid w hw).2.2)
    have hinv_bd := (banachInv_bounds h0B S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
      (fun w hw ↦ (S.hbox b z hzΛ hz_mid w hw).2.1) (fun w hw ↦ (S.hbox b z hzΛ hz_mid w hw).2.2)
      hfb.2.2 (Metric.mem_closedBall_self (by nlinarith [S.hrBox_pos, S.hηBox_le]))).1
    rw [hinv0, sub_zero] at hinv_bd
    have hα_bd : ‖chartTimeForm h 𝒜 b z‖ ≤ S.B1 :=
      (S.hBCh b z hzΛ hzO).2.2.2.1.trans S.hBCh_le_B1
    have hs_bd1 : |transTimeShift h 𝒜 S.rBox a b x z t v| ≤
        2 * S.B1 * (S.KA1 * ‖v‖ + dist y z / 𝒜.cDist) := by
      rw [transTimeShift_eq, ← Real.norm_eq_abs]
      calc ‖chartTimeForm h 𝒜 b z
              (flowBoxInv h 𝒜 b z S.rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v))))‖
          ≤ S.B1 * ‖flowBoxInv h 𝒜 b z S.rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v)))‖ :=
            ((chartTimeForm h 𝒜 b z).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hα_bd (norm_nonneg _))
        _ ≤ S.B1 * (2 * (S.KA1 * ‖v‖ + dist y z / 𝒜.cDist)) :=
            mul_le_mul_of_nonneg_left
              (hinv_bd.trans (mul_le_mul hinv2 hfb.2.1 (norm_nonneg _) (by norm_num))) S.hB1_pos.le
        _ = 2 * S.B1 * (S.KA1 * ‖v‖ + dist y z / 𝒜.cDist) := by ring
    have hs_Cs : |transTimeShift h 𝒜 S.rBox a b x z t v| ≤ S.Cs * (‖v‖ + dist y z) := by
      have h1 : 2 * S.B1 * S.KA1 ≤ S.Cs := by
        rw [S.hCs_eq]
        have := div_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) S.hB1_pos) S.hKA1_pos)
          𝒜.cDist_pos
        linarith
      have h2 : 2 * S.B1 / 𝒜.cDist ≤ S.Cs := by
        have h2a : 2 * S.B1 / 𝒜.cDist ≤ 2 * S.B1 * S.KA1 / 𝒜.cDist :=
          div_le_div_of_nonneg_right (by nlinarith [S.hB1_pos, h1KA1]) 𝒜.cDist_pos.le
        rw [S.hCs_eq]
        linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) S.hB1_pos) S.hKA1_pos]
      calc |transTimeShift h 𝒜 S.rBox a b x z t v|
          ≤ (2 * S.B1 * S.KA1) * ‖v‖ + (2 * S.B1 / 𝒜.cDist) * dist y z := by
            linarith [hs_bd1, show 2 * S.B1 * (S.KA1 * ‖v‖ + dist y z / 𝒜.cDist) =
              (2 * S.B1 * S.KA1) * ‖v‖ + (2 * S.B1 / 𝒜.cDist) * dist y z by ring]
        _ ≤ S.Cs * ‖v‖ + S.Cs * dist y z :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
              (mul_le_mul_of_nonneg_right h2 dist_nonneg)
        _ = S.Cs * (‖v‖ + dist y z) := by ring
    have hs_t₀ : |transTimeShift h 𝒜 S.rBox a b x z t v| ≤ t₀ / 2 := by
      calc |transTimeShift h 𝒜 S.rBox a b x z t v|
          ≤ S.Cs * (S.ρEcap + S.δSh) := hs_Cs.trans
            (mul_le_mul_of_nonneg_left (add_le_add hvn hjump) S.hCs_pos.le)
        _ ≤ S.Cs * (t₀ / (8 * S.Cs) + t₀ / (8 * S.Cs)) :=
            mul_le_mul_of_nonneg_left (add_le_add S.hρE_t₀ S.hδ_t₀) S.hCs_pos.le
        _ = t₀ / 4 := by field_simp [S.hCs_pos.ne']; ring
        _ ≤ t₀ / 2 := by linarith [S.ht₀]
    have hwb_mem : v + (-transTimeShift h 𝒜 S.rBox a b x z t v) • chartX 𝒜 X a x ∈
        Metric.closedBall (0 : E) (((1 - S.ηBox) / (1 + S.ηBox)) * S.rBox) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hXbd : ‖chartX 𝒜 X a x‖ ≤ S.B1 := (S.hBCh a x hxΛ hxO).2.2.2.2.trans S.hBCh_le_B1
      have hs_ρ : |transTimeShift h 𝒜 S.rBox a b x z t v| ≤ 3 * S.B1 * S.KA1 * S.ρEcap := by
        calc |transTimeShift h 𝒜 S.rBox a b x z t v|
            ≤ 2 * S.B1 * (S.KA1 * S.ρEcap + S.ρEcap / 2) :=
              hs_bd1.trans (mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left hvn S.hKA1_pos.le) hdist_div)
                (mul_nonneg (by norm_num) S.hB1_pos.le))
          _ = (2 * S.KA1 + 1) * (S.B1 * S.ρEcap) := by ring
          _ ≤ (3 * S.KA1) * (S.B1 * S.ρEcap) :=
              mul_le_mul_of_nonneg_right (by linarith [h1KA1])
                (mul_nonneg S.hB1_pos.le S.hρEcap_pos.le)
          _ = 3 * S.B1 * S.KA1 * S.ρEcap := by ring
      calc ‖v + (-transTimeShift h 𝒜 S.rBox a b x z t v) • chartX 𝒜 X a x‖
          ≤ ‖v‖ + |transTimeShift h 𝒜 S.rBox a b x z t v| * ‖chartX 𝒜 X a x‖ := by
            have := norm_add_le v ((-transTimeShift h 𝒜 S.rBox a b x z t v) • chartX 𝒜 X a x)
            rwa [norm_smul, Real.norm_eq_abs, abs_neg] at this
        _ ≤ S.ρEcap + (3 * S.B1 * S.KA1 * S.ρEcap) * S.B1 :=
            add_le_add hvn (mul_le_mul hs_ρ hXbd (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) S.hB1_pos.le) S.hKA1_pos.le)
                S.hρEcap_pos.le))
        _ = (1 + 3 * S.B1 * S.B1 * S.KA1) * S.ρEcap := by ring
        _ ≤ S.Mdom * S.ρEcap := mul_le_mul_of_nonneg_right hcoef_M S.hρEcap_pos.le
        _ ≤ S.rBox / 4 := hMrBox
        _ ≤ ((1 - S.ηBox) / (1 + S.ηBox)) * S.rBox := hfrac
    have hinv_id := transStep_comp_neg_eq h 𝒜 S.hrBox_pos S.hηBox_pos.le
      (by linarith [S.hηBox_le]) hxΛ hxsrc hzΛ hzsrc (S.hbox a x hxΛ hx_mid)
      (S.hbox b z hzΛ hz_mid) hv0 hfb.1 hfb.2.2 hwb_mem
    exact ⟨horb, hinv_id, hs_Cs, hs_t₀⟩
  · intro u hu0 huH
    have hun : ‖u‖ ≤ S.ρEcap := hnorm_u u hu0 huH
    have hbb := hc.2.2.1 u hu0 hun
    have h0A := flowBoxChart_zero h 𝒜 hxsrc
    have hinv0 := banachInv_center h0A S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
      (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.1) (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.2)
    have hinv_bd := (banachInv_bounds h0A S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
      (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.1) (fun w hw ↦ (S.hbox a x hxΛ hx_mid w hw).2.2)
      hbb.2.2.1 (Metric.mem_closedBall_self (by nlinarith [S.hrBox_pos, S.hηBox_le]))).1
    rw [hinv0, sub_zero] at hinv_bd
    have hα_bd : ‖chartTimeForm h 𝒜 a x‖ ≤ S.B1 := (S.hBCh a x hxΛ hxO).2.2.2.1.trans S.hBCh_le_B1
    have hs'_ρ : |transTimeShift h 𝒜 S.rBox b a z x (-t) u| ≤ 3 * S.B1 * S.KA1 * S.ρEcap := by
      rw [transTimeShift_eq, ← Real.norm_eq_abs]
      calc ‖chartTimeForm h 𝒜 a x
              (flowBoxInv h 𝒜 a x S.rBox (𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u))))‖
          ≤ S.B1 * ‖flowBoxInv h 𝒜 a x S.rBox (𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u)))‖ :=
            ((chartTimeForm h 𝒜 a x).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hα_bd (norm_nonneg _))
        _ ≤ S.B1 * (2 * (S.KA1 * (S.ρEcap + S.ρEcap / 2))) :=
            mul_le_mul_of_nonneg_left
              (hinv_bd.trans (mul_le_mul hinv2
                (hbb.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add hun hdist_div)
                  S.hKA1_pos.le)) (norm_nonneg _) (by norm_num))) S.hB1_pos.le
        _ = 3 * S.B1 * S.KA1 * S.ρEcap := by ring
    have hwb_mem : u + (-transTimeShift h 𝒜 S.rBox b a z x (-t) u) • chartX 𝒜 X b z ∈
        Metric.closedBall (0 : E) (((1 - S.ηBox) / (1 + S.ηBox)) * S.rBox) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hXbd : ‖chartX 𝒜 X b z‖ ≤ S.B1 := (S.hBCh b z hzΛ hzO).2.2.2.2.trans S.hBCh_le_B1
      calc ‖u + (-transTimeShift h 𝒜 S.rBox b a z x (-t) u) • chartX 𝒜 X b z‖
          ≤ ‖u‖ + |transTimeShift h 𝒜 S.rBox b a z x (-t) u| * ‖chartX 𝒜 X b z‖ := by
            have := norm_add_le u ((-transTimeShift h 𝒜 S.rBox b a z x (-t) u) • chartX 𝒜 X b z)
            rwa [norm_smul, Real.norm_eq_abs, abs_neg] at this
        _ ≤ S.ρEcap + (3 * S.B1 * S.KA1 * S.ρEcap) * S.B1 :=
            add_le_add hun (mul_le_mul hs'_ρ hXbd (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) S.hB1_pos.le) S.hKA1_pos.le)
                S.hρEcap_pos.le))
        _ = (1 + 3 * S.B1 * S.B1 * S.KA1) * S.ρEcap := by ring
        _ ≤ S.Mdom * S.ρEcap := mul_le_mul_of_nonneg_right hcoef_M S.hρEcap_pos.le
        _ ≤ S.rBox / 4 := hMrBox
        _ ≤ ((1 - S.ηBox) / (1 + S.ηBox)) * S.rBox := hfrac
    simpa only [neg_neg] using transStep_comp_neg_eq h 𝒜 S.hrBox_pos S.hηBox_pos.le
      (by linarith [S.hηBox_le]) hzΛ hzsrc hxΛ hxsrc (S.hbox b z hzΛ hz_mid)
      (S.hbox a x hxΛ hx_mid) hu0 hbb.1 hbb.2.2.1 hwb_mem

/-- Forward stable and backward unstable adapted-norm contraction for `transStep`. -/
private lemma ShadowParam.step_props_contr
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (S : ShadowParam h 𝒜 t₀ t₁)
    (a b : Fin 𝒜.L) (x z : M) (t : ℝ)
    (hxΛ : x ∈ Λ) (ha : Metric.ball x 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hzΛ : z ∈ Λ) (hb : Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet b)
    (ht : t ∈ Set.Icc t₀ t₁) (hjump : dist (φ t x) z ≤ S.δSh) :
    (∀ v₁ v₂ : E, chartTimeForm h 𝒜 a x v₁ = 0 → chartAdapH h 𝒜 S.μ S.T a x v₁ ≤ S.ρH →
      chartTimeForm h 𝒜 a x v₂ = 0 → chartAdapH h 𝒜 S.μ S.T a x v₂ ≤ S.ρH →
      chartAdapS h 𝒜 S.μ S.T b z
        (transStep h 𝒜 S.rBox a b x z t v₁ - transStep h 𝒜 S.rBox a b x z t v₂) ≤
        S.θ * chartAdapH h 𝒜 S.μ S.T a x (v₁ - v₂)) ∧
    (∀ u₁ u₂ : E, chartTimeForm h 𝒜 b z u₁ = 0 → chartAdapH h 𝒜 S.μ S.T b z u₁ ≤ S.ρH →
      chartTimeForm h 𝒜 b z u₂ = 0 → chartAdapH h 𝒜 S.μ S.T b z u₂ ≤ S.ρH →
      chartAdapU h 𝒜 S.μ S.T a x
        (transStep h 𝒜 S.rBox b a z x (-t) u₁ - transStep h 𝒜 S.rBox b a z x (-t) u₂) ≤
        S.θ * chartAdapH h 𝒜 S.μ S.T b z (u₁ - u₂)) := by
  obtain ⟨h1KA1, _, _, _, _, _, hρE_ρDom, _, _⟩ := S.derived_bounds
  have hc := S.core a b x z t hxΛ ha hzΛ hb ht hjump
  dsimp only at hc
  let y : M := φ t x
  have hx_in : x ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hz_in : z ∈ 𝒜.innerSet b := hb (Metric.mem_ball_self 𝒜.δAt_pos)
  have hy_in : y ∈ 𝒜.innerSet b := hb (by rw [Metric.mem_ball]; exact hjump.trans_lt S.hδ_δAt)
  have hx_mid : x ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hx_in
  have hz_mid : z ∈ 𝒜.midSet b := 𝒜.innerSet_sub_midSet b hz_in
  have hy_mid : y ∈ 𝒜.midSet b := 𝒜.innerSet_sub_midSet b hy_in
  have hxO : x ∈ 𝒜.outerSet a := 𝒜.midSet_sub_outerSet a hx_mid
  have hzO : z ∈ 𝒜.outerSet b := 𝒜.midSet_sub_outerSet b hz_mid
  have hyO : y ∈ 𝒜.outerSet b := 𝒜.midSet_sub_outerSet b hy_mid
  have hxsrc : x ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hx_mid
  have hzsrc : z ∈ (𝒜.chart b).source := 𝒜.midSet_sub_source b hz_mid
  have hysrc : y ∈ (𝒜.chart b).source := 𝒜.midSet_sub_source b hy_mid
  have hyΛ : y ∈ Λ := h.mem_of_flow t hxΛ
  have ht_icc : t ∈ Set.Icc (-t₁) t₁ := ⟨by linarith [ht.1, S.ht₀, S.ht₀₁], ht.2⟩
  have hKA_fwd : ‖chartFlowDeriv 𝒜 φ a b t x‖ ≤ S.KA := S.hKA a b t ht_icc x hxΛ hxO hyO
  have hφnt_y : φ (-t) y = x := by
    dsimp only [y]; rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
  have hnorm_v : ∀ v : E, chartTimeForm h 𝒜 a x v = 0 → chartAdapH h 𝒜 S.μ S.T a x v ≤ S.ρH →
      ‖v‖ ≤ S.ρEcap := fun v hv0 hvH ↦
    le_of_mul_le_mul_left (((S.hnorm_bounds a x hxΛ hxO).1 v hv0).trans (hvH.trans_eq S.hρH_eq))
      S.hcE_pos
  have hnorm_u : ∀ u : E, chartTimeForm h 𝒜 b z u = 0 → chartAdapH h 𝒜 S.μ S.T b z u ≤ S.ρH →
      ‖u‖ ≤ S.ρEcap := fun u hu0 huH ↦
    le_of_mul_le_mul_left (((S.hnorm_bounds b z hzΛ hzO).1 u hu0).trans (huH.trans_eq S.hρH_eq))
      S.hcE_pos
  have hbud_CE : S.CE * S.εStep ≤ S.gap * S.cE / 4 := by
    have h2 := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) S.hCE_pos)).mp S.hεStep_le1
    linarith
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ hv₁ hv₁H hv₂ hv₂H
    have hv₁n := (hnorm_v v₁ hv₁ hv₁H).trans hρE_ρDom
    have hv₂n := (hnorm_v v₂ hv₂ hv₂H).trans hρE_ρDom
    let w₁ : E := flowBoxInv h 𝒜 b z S.rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v₁)))
    let w₂ : E := flowBoxInv h 𝒜 b z S.rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v₂)))
    let dv : E := v₁ - v₂
    have hdv0 : chartTimeForm h 𝒜 a x dv = 0 := by
      simp only [dv, map_sub, hv₁, hv₂, sub_self]
    have hdv_norm : S.cE * ‖dv‖ ≤ chartAdapH h 𝒜 S.μ S.T a x dv :=
      (S.hnorm_bounds a x hxΛ hxO).1 dv hdv0
    have hlin := hc.2.1 v₁ v₂ hv₁ hv₁n hv₂ hv₂n
    have hA_contr : chartAdapS h 𝒜 S.μ S.T b y (chartFlowDeriv 𝒜 φ a b t x dv) ≤
        S.lam0 * chartAdapS h 𝒜 S.μ S.T a x dv := by
      have hstep := chartAdapS_chartFlowDeriv_le h 𝒜 S.hS_contr (by linarith [ht.1, S.ht₀])
        hxΛ hxsrc hysrc dv
      have hexp : Real.exp (-S.μ * t) ≤ S.lam0 := by
        rw [S.hlam0_eq]; exact Real.exp_le_exp.mpr (by nlinarith [S.hμ_pos, ht.1])
      exact hstep.trans (mul_le_mul_of_nonneg_right hexp
        (chartAdapS_nonneg h 𝒜 S.μ S.hT_pos.le a x dv))
    have hAd_sw := (S.hδAd b z y hzΛ hz_mid hyΛ hy_mid
      (by rw [dist_comm]; exact hjump.trans S.hδ_δAd) (chartFlowDeriv 𝒜 φ a b t x dv)).1
    have hA_dv : ‖chartFlowDeriv 𝒜 φ a b t x dv‖ ≤ S.KA * ‖dv‖ :=
      ((chartFlowDeriv 𝒜 φ a b t x).le_opNorm dv).trans
        (mul_le_mul_of_nonneg_right hKA_fwd (norm_nonneg dv))
    have hP_eq : transStep h 𝒜 S.rBox a b x z t v₁ - transStep h 𝒜 S.rBox a b x z t v₂ =
        chartProjH h 𝒜 b z (w₁ - w₂) := by
      simp only [transStep_eq, w₁, w₂, map_sub]
    rw [hP_eq, chartAdapS_projH h 𝒜 S.μ S.T hzΛ hzsrc]
    have herr_S : chartAdapS h 𝒜 S.μ S.T b z ((w₁ - w₂) - chartFlowDeriv 𝒜 φ a b t x dv) ≤
        S.CE * (S.εStep * ‖dv‖) :=
      ((le_max_left _ _).trans ((S.hnorm_bounds b z hzΛ hzO).2.1 _)).trans
        (mul_le_mul_of_nonneg_left hlin S.hCE_pos.le)
    have hsplit : chartAdapS h 𝒜 S.μ S.T b z (w₁ - w₂) ≤
        chartAdapS h 𝒜 S.μ S.T b z (chartFlowDeriv 𝒜 φ a b t x dv) +
        chartAdapS h 𝒜 S.μ S.T b z ((w₁ - w₂) - chartFlowDeriv 𝒜 φ a b t x dv) := by
      have := chartAdapS_add_le h 𝒜 S.μ S.hT_pos.le b z (chartFlowDeriv 𝒜 φ a b t x dv)
        ((w₁ - w₂) - chartFlowDeriv 𝒜 φ a b t x dv)
      rwa [add_sub_cancel] at this
    have hbud1 : S.εAd * S.KA ≤ S.gap * S.cE / 4 := by
      have h2 := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) S.hKA1_pos)).mp S.hεAd_le
      nlinarith [S.hεAd_pos, S.hKA1_eq]
    have herr_tot : (S.εAd * S.KA + S.CE * S.εStep) * ‖dv‖ ≤
        S.gap * chartAdapH h 𝒜 S.μ S.T a x dv := by
      calc (S.εAd * S.KA + S.CE * S.εStep) * ‖dv‖
          ≤ (S.gap * S.cE) * ‖dv‖ :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [S.hgap_pos, S.hcE_pos, hbud1, hbud_CE]) (norm_nonneg dv)
        _ = S.gap * (S.cE * ‖dv‖) := by ring
        _ ≤ S.gap * chartAdapH h 𝒜 S.μ S.T a x dv :=
            mul_le_mul_of_nonneg_left hdv_norm S.hgap_pos.le
    have hsz_le : chartAdapS h 𝒜 S.μ S.T b z (chartFlowDeriv 𝒜 φ a b t x dv) ≤
        S.lam0 * chartAdapH h 𝒜 S.μ S.T a x dv + S.εAd * S.KA * ‖dv‖ := by
      have h1 : chartAdapS h 𝒜 S.μ S.T b z (chartFlowDeriv 𝒜 φ a b t x dv) ≤
          chartAdapS h 𝒜 S.μ S.T b y (chartFlowDeriv 𝒜 φ a b t x dv) +
          S.εAd * ‖chartFlowDeriv 𝒜 φ a b t x dv‖ := by linarith [(abs_le.mp hAd_sw).2]
      have h2 : S.lam0 * chartAdapS h 𝒜 S.μ S.T a x dv ≤
          S.lam0 * chartAdapH h 𝒜 S.μ S.T a x dv :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) S.hlam0_pos.le
      have h3 : S.εAd * ‖chartFlowDeriv 𝒜 φ a b t x dv‖ ≤ S.εAd * (S.KA * ‖dv‖) :=
        mul_le_mul_of_nonneg_left hA_dv S.hεAd_pos.le
      linarith
    calc chartAdapS h 𝒜 S.μ S.T b z (w₁ - w₂)
        ≤ S.lam0 * chartAdapH h 𝒜 S.μ S.T a x dv + (S.εAd * S.KA + S.CE * S.εStep) * ‖dv‖ := by
          linarith
      _ ≤ S.lam0 * chartAdapH h 𝒜 S.μ S.T a x dv + S.gap * chartAdapH h 𝒜 S.μ S.T a x dv := by
          linarith
      _ = S.θ * chartAdapH h 𝒜 S.μ S.T a x dv := by rw [S.hgap_eq]; ring
  · intro u₁ u₂ hu₁ hu₁H hu₂ hu₂H
    have hu₁n := hnorm_u u₁ hu₁ hu₁H
    have hu₂n := hnorm_u u₂ hu₂ hu₂H
    let w₁ : E := flowBoxInv h 𝒜 a x S.rBox (𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u₁)))
    let w₂ : E := flowBoxInv h 𝒜 a x S.rBox (𝒜.chart a (φ (-t) (flowBox h 𝒜 b z u₂)))
    let du : E := u₁ - u₂
    have hdu0 : chartTimeForm h 𝒜 b z du = 0 := by
      simp only [du, map_sub, hu₁, hu₂, sub_self]
    have hdu_norm : S.cE * ‖du‖ ≤ chartAdapH h 𝒜 S.μ S.T b z du :=
      (S.hnorm_bounds b z hzΛ hzO).1 du hdu0
    have hlin := hc.2.2.2 u₁ u₂ hu₁ hu₁n hu₂ hu₂n
    have hB_contr : chartAdapU h 𝒜 S.μ S.T a x (chartFlowDeriv 𝒜 φ b a (-t) y du) ≤
        S.lam0 * chartAdapU h 𝒜 S.μ S.T b y du := by
      have hφxsrc : φ (-t) y ∈ (𝒜.chart a).source := by rwa [hφnt_y]
      have hstep := chartAdapU_chartFlowDeriv_neg_le h 𝒜 S.hU_contr (by linarith [ht.1, S.ht₀])
        hyΛ hysrc hφxsrc du
      rw [hφnt_y] at hstep
      have hexp : Real.exp (-S.μ * t) ≤ S.lam0 := by
        rw [S.hlam0_eq]; exact Real.exp_le_exp.mpr (by nlinarith [S.hμ_pos, ht.1])
      exact hstep.trans (mul_le_mul_of_nonneg_right hexp
        (chartAdapU_nonneg h 𝒜 S.μ S.hT_pos.le b y du))
    have hAd_sw := (S.hδAd b y z hyΛ hy_mid hzΛ hz_mid (hjump.trans S.hδ_δAd) du).2
    have hQ_eq : transStep h 𝒜 S.rBox b a z x (-t) u₁ - transStep h 𝒜 S.rBox b a z x (-t) u₂ =
        chartProjH h 𝒜 a x (w₁ - w₂) := by
      simp only [transStep_eq, w₁, w₂, map_sub]
    rw [hQ_eq, chartAdapU_projH h 𝒜 S.μ S.T hxΛ hxsrc]
    have herr_U : chartAdapU h 𝒜 S.μ S.T a x ((w₁ - w₂) - chartFlowDeriv 𝒜 φ b a (-t) y du) ≤
        S.CE * (S.εStep * ‖du‖) :=
      ((le_max_right _ _).trans ((S.hnorm_bounds a x hxΛ hxO).2.1 _)).trans
        (mul_le_mul_of_nonneg_left hlin S.hCE_pos.le)
    have hsplit : chartAdapU h 𝒜 S.μ S.T a x (w₁ - w₂) ≤
        chartAdapU h 𝒜 S.μ S.T a x (chartFlowDeriv 𝒜 φ b a (-t) y du) +
        chartAdapU h 𝒜 S.μ S.T a x ((w₁ - w₂) - chartFlowDeriv 𝒜 φ b a (-t) y du) := by
      have := chartAdapU_add_le h 𝒜 S.μ S.hT_pos.le a x (chartFlowDeriv 𝒜 φ b a (-t) y du)
        ((w₁ - w₂) - chartFlowDeriv 𝒜 φ b a (-t) y du)
      rwa [add_sub_cancel] at this
    have hbud1 : S.εAd ≤ S.gap * S.cE / 4 := by
      have h2 := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) S.hKA1_pos)).mp S.hεAd_le
      have h3 : S.εAd * 4 ≤ S.εAd * (4 * S.KA1) :=
        mul_le_mul_of_nonneg_left (by linarith [h1KA1]) S.hεAd_pos.le
      linarith
    have herr_tot : (S.εAd + S.CE * S.εStep) * ‖du‖ ≤ S.gap * chartAdapH h 𝒜 S.μ S.T b z du := by
      calc (S.εAd + S.CE * S.εStep) * ‖du‖
          ≤ (S.gap * S.cE) * ‖du‖ :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [S.hgap_pos, S.hcE_pos, hbud1, hbud_CE]) (norm_nonneg du)
        _ = S.gap * (S.cE * ‖du‖) := by ring
        _ ≤ S.gap * chartAdapH h 𝒜 S.μ S.T b z du :=
            mul_le_mul_of_nonneg_left hdu_norm S.hgap_pos.le
    have hby_le : S.lam0 * chartAdapU h 𝒜 S.μ S.T b y du ≤
        S.lam0 * chartAdapH h 𝒜 S.μ S.T b z du + S.εAd * ‖du‖ := by
      have h1 : chartAdapU h 𝒜 S.μ S.T b y du ≤ chartAdapU h 𝒜 S.μ S.T b z du + S.εAd * ‖du‖ := by
        linarith [(abs_le.mp hAd_sw).2]
      have h2 : chartAdapU h 𝒜 S.μ S.T b z du ≤ chartAdapH h 𝒜 S.μ S.T b z du := le_max_right _ _
      calc S.lam0 * chartAdapU h 𝒜 S.μ S.T b y du
          ≤ S.lam0 * (chartAdapH h 𝒜 S.μ S.T b z du + S.εAd * ‖du‖) :=
            mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) S.hlam0_pos.le
        _ = S.lam0 * chartAdapH h 𝒜 S.μ S.T b z du + S.lam0 * (S.εAd * ‖du‖) := by ring
        _ ≤ S.lam0 * chartAdapH h 𝒜 S.μ S.T b z du + 1 * (S.εAd * ‖du‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right S.hlam0_lt1.le
              (mul_nonneg S.hεAd_pos.le (norm_nonneg du)))
        _ = S.lam0 * chartAdapH h 𝒜 S.μ S.T b z du + S.εAd * ‖du‖ := by ring
    calc chartAdapU h 𝒜 S.μ S.T a x (w₁ - w₂)
        ≤ S.lam0 * chartAdapH h 𝒜 S.μ S.T b z du + (S.εAd + S.CE * S.εStep) * ‖du‖ := by linarith
      _ ≤ S.lam0 * chartAdapH h 𝒜 S.μ S.T b z du + S.gap * chartAdapH h 𝒜 S.μ S.T b z du := by
          linarith
      _ = S.θ * chartAdapH h 𝒜 S.μ S.T b z du := by rw [S.hgap_eq]; ring

/-- Single-step orbit, inversion, time-shift, and adapted-norm contraction properties. -/
public lemma ShadowParam.step_props
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (S : ShadowParam h 𝒜 t₀ t₁)
    (a b : Fin 𝒜.L) (x z : M) (t : ℝ)
    (hxΛ : x ∈ Λ) (ha : Metric.ball x 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hzΛ : z ∈ Λ) (hb : Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet b)
    (ht : t ∈ Set.Icc t₀ t₁) (hjump : dist (φ t x) z ≤ S.δSh) :
    (∀ v : E, chartTimeForm h 𝒜 a x v = 0 → chartAdapH h 𝒜 S.μ S.T a x v ≤ S.ρH →
      flowBox h 𝒜 b z (transStep h 𝒜 S.rBox a b x z t v) =
        φ (t - transTimeShift h 𝒜 S.rBox a b x z t v) (flowBox h 𝒜 a x v) ∧
      transStep h 𝒜 S.rBox b a z x (-t) (transStep h 𝒜 S.rBox a b x z t v) = v ∧
      |transTimeShift h 𝒜 S.rBox a b x z t v| ≤ S.Cs * (‖v‖ + dist (φ t x) z) ∧
      |transTimeShift h 𝒜 S.rBox a b x z t v| ≤ t₀ / 2) ∧
    (∀ u : E, chartTimeForm h 𝒜 b z u = 0 → chartAdapH h 𝒜 S.μ S.T b z u ≤ S.ρH →
      transStep h 𝒜 S.rBox a b x z t (transStep h 𝒜 S.rBox b a z x (-t) u) = u) ∧
    (∀ v₁ v₂ : E, chartTimeForm h 𝒜 a x v₁ = 0 → chartAdapH h 𝒜 S.μ S.T a x v₁ ≤ S.ρH →
      chartTimeForm h 𝒜 a x v₂ = 0 → chartAdapH h 𝒜 S.μ S.T a x v₂ ≤ S.ρH →
      chartAdapS h 𝒜 S.μ S.T b z
        (transStep h 𝒜 S.rBox a b x z t v₁ - transStep h 𝒜 S.rBox a b x z t v₂) ≤
        S.θ * chartAdapH h 𝒜 S.μ S.T a x (v₁ - v₂)) ∧
    (∀ u₁ u₂ : E, chartTimeForm h 𝒜 b z u₁ = 0 → chartAdapH h 𝒜 S.μ S.T b z u₁ ≤ S.ρH →
      chartTimeForm h 𝒜 b z u₂ = 0 → chartAdapH h 𝒜 S.μ S.T b z u₂ ≤ S.ρH →
      chartAdapU h 𝒜 S.μ S.T a x
        (transStep h 𝒜 S.rBox b a z x (-t) u₁ - transStep h 𝒜 S.rBox b a z x (-t) u₂) ≤
        S.θ * chartAdapH h 𝒜 S.μ S.T b z (u₁ - u₂)) :=
  let h1 := S.step_props_inv a b x z t hxΛ ha hzΛ hb ht hjump
  let h2 := S.step_props_contr a b x z t hxΛ ha hzΛ hb ht hjump
  ⟨h1.1, h1.2, h2.1, h2.2⟩

end ShadowingStep

end Dynamics
