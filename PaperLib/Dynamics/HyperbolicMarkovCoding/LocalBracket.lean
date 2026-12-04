module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowProjection

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Hyperbolic Local Flow Bracket

This module constructs and characterizes the hyperbolic local flow bracket `flowBracket P a p x y`
on a hyperbolic basic set `Λ` using unit-step bi-infinite shadowing
(`FlowShadowingParams h 𝒜 1 1`):

- `[x, y] := flowBracket P a p x y` lies in `transDisk h 𝒜 a p (P.rBox / 4) ∩ Λ`, shadows `x`
  forward (`[x, y] ∈ W^s(x)`) and `y` backward (`[x, y] ∈ W^u(y)`) with exponentially decaying
  distance and convergent constant time shifts `s⁺, s⁻`.
- Exact uniqueness from forward/backward asymptoticity (`FlowBracketParams.eq_flowBracket_of_asymp`)
  yields self-bracket (`[x, x] = projToDisk a p x`), flow invariance
  (`[φ τ₁ x, φ τ₂ y] = [x, y]`), associativity (`[[x, y], z] = [x, z]`,
  `[x, [y, z]] = [x, z]`), holonomy equivariance
  (`projToDisk b q (φ t [x, y]_{a,p}) = [φ t x, φ t y]_{b,q}`), and uniform continuity.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section FlowBracketDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Bi-infinite unit-step spliced pseudo-orbit following `x` forward, `p` at `0`,
and `y` backward. -/
@[expose] public noncomputable def bracketOrbit
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)) (p x y : M) (n : ℤ) : M :=
  if 0 < n then φ (n : ℝ) x else if n = 0 then p else φ (n : ℝ) y

/-- Chart indices along `bracketOrbit φ p x y`, pinned to `a` at index `0`. -/
@[expose] public noncomputable def bracketCharts (𝒜 : FlowAtlas gRiem Λ)
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (a : Fin 𝒜.L) (p x y : M) (n : ℤ) : Fin 𝒜.L :=
  if n = 0 then a else atlasChartOf 𝒜 a (bracketOrbit φ p x y n)

/-- Transverse flow-box coordinate of the local flow bracket `[x, y]` at `(a, p)`. -/
@[expose] public noncomputable def flowBracketCoord
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} (P : FlowShadowingParams h 𝒜 1 1)
    (a : Fin 𝒜.L) (p x y : M) : E :=
  let z := bracketOrbit φ p x y
  let aSeq := bracketCharts 𝒜 φ a p x y
  @dite _ (∃ v : ℤ → E,
      (∀ n, chartTimeForm h 𝒜 (aSeq n) (z n) (v n) = 0 ∧
        chartAdapH h 𝒜 P.μ P.T (aSeq n) (z n) (v n) ≤ P.ρH) ∧
      (∀ n, transStep h 𝒜 P.rBox (aSeq n) (aSeq (n + 1)) (z n) (z (n + 1)) 1 (v n) =
        v (n + 1)))
    (Classical.propDecidable _)
    (fun hex ↦ Classical.choose hex 0)
    (fun _ ↦ 0)

/-- Hyperbolic local flow bracket `[x, y]_{a,p} ∈ transDisk a p (P.rBox / 4) ∩ Λ`,
shadowing `x` forward and `y` backward. -/
@[expose] public noncomputable def flowBracket
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} (P : FlowShadowingParams h 𝒜 1 1)
    (a : Fin 𝒜.L) (p x y : M) : M :=
  flowBox h 𝒜 a p (flowBracketCoord P a p x y)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
@[simp] public lemma bracketOrbit_zero
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)) (p x y : M) :
    bracketOrbit φ p x y 0 = p := by
  simp [bracketOrbit]

omit [FiniteDimensional ℝ E] in
@[simp] public lemma bracketCharts_zero (𝒜 : FlowAtlas gRiem Λ)
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)) (a : Fin 𝒜.L) (p x y : M) :
    bracketCharts 𝒜 φ a p x y 0 = a := by
  simp [bracketCharts]

@[simp] public lemma flowBracket_eq
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} (P : FlowShadowingParams h 𝒜 1 1)
    (a : Fin 𝒜.L) (p x y : M) :
    flowBracket P a p x y = flowBox h 𝒜 a p (flowBracketCoord P a p x y) := rfl

/-- Quantitative parameter bundle for the local flow bracket `flowBracket P`. -/
public structure FlowBracketParams
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} (P : FlowShadowingParams h 𝒜 1 1) where
  /-- Uniform spatial Lipschitz constant for `φ t` on `Λ` over `t ∈ [-1, 1]`,
  with `Lsp ≥ 1`. -/
  Lsp : ℝ
  /-- Global time-Lipschitz constant for `φ` on `Λ`. -/
  Ltm : ℝ
  /-- Windowed shadowing spatial separation threshold. -/
  δSep : ℝ
  /-- Windowed shadowing step-time discrepancy threshold. -/
  δT : ℝ
  /-- Flow-box projection ball radius. -/
  δProj : ℝ
  /-- Linear Euclidean coordinate bound constant for `flowBracketCoord`. -/
  CbrE : ℝ
  /-- Linear metric distance bound constant for `flowBracket`. -/
  Cbr : ℝ
  /-- Linear bound constant for asymptotic forward/backward time shifts. -/
  Cbshift : ℝ
  /-- Exponential decay prefactor for forward/backward asymptoticity. -/
  Cbexp : ℝ
  /-- Outer radius of the bracket domain `closedBall p ρBr ∩ Λ`. -/
  ρBr : ℝ
  /-- Inner radius closed under bracket composition and `[-1, 1]` holonomy. -/
  ρBrInner : ℝ
  /-- Time radius for exact flow invariance `[φ τ₁ x, φ τ₂ y] = [x, y]`. -/
  τBr : ℝ
  Lsp_pos : 0 < Lsp
  Lsp_ge_one : 1 ≤ Lsp
  Ltm_pos : 0 < Ltm
  δSep_eq : δSep = min (min (𝒜.δAt / 4)
    (𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1)))
    (𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1))
  δT_eq : δT = P.rBox / (8 * max P.BCh 1)
  δProj_eq : δProj = min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))
  δSep_pos : 0 < δSep
  δT_pos : 0 < δT
  δProj_pos : 0 < δProj
  CbrE_pos : 0 < CbrE
  Cbr_pos : 0 < Cbr
  Cbshift_pos : 0 < Cbshift
  Cbexp_pos : 0 < Cbexp
  ρBr_pos : 0 < ρBr
  ρBrInner_pos : 0 < ρBrInner
  ρBrInner_le : ρBrInner ≤ ρBr
  τBr_pos : 0 < τBr
  ρBr_δProj : ρBr ≤ δProj / 4
  ρBr_shift : Cbshift * ρBr ≤ min (δT / 8) (1 / 8)
  ρBr_exp : Lsp * Cbexp * ρBr ≤ δSep / 8
  ρBr_dist : (1 + Cbr) * ρBr ≤ δSep / 8
  ρBr_projTime : (2 * P.BCh / 𝒜.cDist) * ρBr ≤ min (δT / 8) (P.rBox / 8)
  ρBr_projDist : (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * ρBr ≤ δSep / 8
  ρBrInner_br : Cbr * ρBrInner ≤ ρBr
  ρBrInner_hol : (2 * Lsp * (Cbr + 1) + 1) * ρBrInner ≤ min (δProj / 2) (ρBr / 2)
  ρBrInner_holTime :
    (2 * P.BCh / 𝒜.cDist) * (2 * Lsp * (Cbr + 1) + 1) * ρBrInner ≤ min (δT / 8) (1 / 8)
  ρBrInner_holDist : Lsp * Cbexp * ρBrInner ≤ δSep / 8
  τBr_shift : τBr ≤ min (δT / 8) (1 / 8)
  τBr_move : Ltm * τBr ≤ ρBr / 2
  flow_space_lip : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Λ, ∀ y ∈ Λ,
    dist (φ t x) (φ t y) ≤ Lsp * dist x y
  flow_time_lip : ∀ x ∈ Λ, ∀ t₁ t₂ : ℝ,
    dist (φ t₁ x) (φ t₂ x) ≤ Ltm * |t₁ - t₂|
  bracket_mem : ∀ {a : Fin 𝒜.L} {p x y : M},
    p ∈ Λ → Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a →
    x ∈ Λ → y ∈ Λ → dist x p ≤ ρBr → dist y p ≤ ρBr →
    flowBracket P a p x y ∈ Λ ∧
    flowBracket P a p x y ∈ transDisk h 𝒜 a p (P.rBox / 4) ∧
    ‖flowBracketCoord P a p x y‖ ≤ CbrE * max (dist x p) (dist y p) ∧
    dist (flowBracket P a p x y) p ≤ Cbr * max (dist x p) (dist y p)
  bracket_asymp : ∀ {a : Fin 𝒜.L} {p x y : M},
    p ∈ Λ → Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a →
    x ∈ Λ → y ∈ Λ → dist x p ≤ ρBr → dist y p ≤ ρBr →
    ∃ sPos sNeg : ℝ,
      |sPos| ≤ Cbshift * max (dist x p) (dist y p) ∧
      |sNeg| ≤ Cbshift * max (dist x p) (dist y p) ∧
      (∀ t : ℝ, 0 ≤ t →
        dist (φ (t + sPos) (flowBracket P a p x y)) (φ t x) ≤
          Cbexp * P.θ ^ ⌊t⌋₊ * max (dist x p) (dist y p)) ∧
      (∀ t : ℝ, 0 ≤ t →
        dist (φ (-t + sNeg) (flowBracket P a p x y)) (φ (-t) y) ≤
          Cbexp * P.θ ^ ⌊t⌋₊ * max (dist x p) (dist y p))

end FlowBracketDefs

/-! ### Construction of `FlowBracketParams` -/

section BuildFlowBracketParams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

private lemma bracket_coord_decay
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} (P : FlowShadowingParams h 𝒜 1 1)
    {Lsp : ℝ} (hLsp1 : 1 ≤ Lsp)
    (hLipSp : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Λ, ∀ y ∈ Λ,
      dist (φ t x) (φ t y) ≤ Lsp * dist x y)
    {a : Fin 𝒜.L} {p x y : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hxp : dist x p ≤ min (P.δSh / (2 * Lsp))
      (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1)) / (2 * Lsp)))
    (hyp : dist y p ≤ min (P.δSh / (2 * Lsp))
      (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1)) / (2 * Lsp))) :
    let C0 : ℝ := P.CE * (2 * P.BCh / 𝒜.cDist) * Lsp
    let CbrE : ℝ := C0 / (P.cE * (1 - P.θ))
    let d : ℝ := max (dist x p) (dist y p)
    let z : ℤ → M := bracketOrbit φ p x y
    let aSeq : ℤ → Fin 𝒜.L := bracketCharts 𝒜 φ a p x y
    ∃ v : ℤ → E,
      flowBracketCoord P a p x y = v 0 ∧
      (∀ n : ℤ, chartTimeForm h 𝒜 (aSeq n) (z n) (v n) = 0 ∧
        chartAdapH h 𝒜 P.μ P.T (aSeq n) (z n) (v n) ≤ P.ρH) ∧
      (∀ n : ℤ, transStep h 𝒜 P.rBox (aSeq n) (aSeq (n + 1)) (z n) (z (n + 1)) 1 (v n) =
        v (n + 1)) ∧
      (∀ n : ℤ, flowBox h 𝒜 (aSeq n) (z n) (v n) ∈ Λ) ∧
      (∀ n : ℤ, z n ∈ Λ) ∧
      (∀ n : ℤ, Metric.ball (z n) 𝒜.δAt ⊆ 𝒜.innerSet (aSeq n)) ∧
      (∀ n : ℤ, dist (φ 1 (z n)) (z (n + 1)) ≤
        if n = 0 then Lsp * dist x p else if n = -1 then dist y p else 0) ∧
      (∀ n : ℤ, dist (φ 1 (z n)) (z (n + 1)) ≤ P.δSh) ∧
      ‖v 0‖ ≤ CbrE * d ∧
      (∀ k : ℕ, ‖v (k + 1)‖ ≤ CbrE * P.θ ^ k * d) ∧
      (∀ k : ℕ, ‖v (-((k + 1 : ℕ) : ℤ))‖ ≤ CbrE * P.θ ^ k * d) := by
  intro C0 CbrE d z aSeq
  have hLsp_pos : 0 < Lsp := lt_of_lt_of_le one_pos hLsp1
  have hCE_pos : 0 < P.CE := P.cE_pos.trans_le P.cE_le_CE
  have h1θ_pos : 0 < 1 - P.θ := by linarith [P.θ_lt_one]
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let δProj : ℝ := min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))
  have hδProj_pos : 0 < δProj :=
    lt_min (half_pos 𝒜.δAt_pos) (div_pos (mul_pos 𝒜.cDist_pos P.rBox_pos) (by positivity))
  have hd_nn : 0 ≤ d := le_trans dist_nonneg (le_max_left _ _)
  have hd_le_δSh : Lsp * d ≤ P.δSh / 2 := by
    have hd1 : d ≤ P.δSh / (2 * Lsp) :=
      max_le (hxp.trans (min_le_left _ _)) (hyp.trans (min_le_left _ _))
    calc Lsp * d ≤ Lsp * (P.δSh / (2 * Lsp)) := mul_le_mul_of_nonneg_left hd1 hLsp_pos.le
      _ = P.δSh / 2 := by field_simp [hLsp_pos.ne']
  have hd_le_δProj : Lsp * d ≤ δProj / 2 := by
    have hd2 : d ≤ δProj / (2 * Lsp) :=
      max_le (hxp.trans (min_le_right _ _)) (hyp.trans (min_le_right _ _))
    calc Lsp * d ≤ Lsp * (δProj / (2 * Lsp)) := mul_le_mul_of_nonneg_left hd2 hLsp_pos.le
      _ = δProj / 2 := by field_simp [hLsp_pos.ne']
  have hC0_pos : 0 < C0 := by
    dsimp only [C0]; positivity [hCE_pos, P.BCh_pos, 𝒜.cDist_pos, hLsp_pos]
  have hzΛ : ∀ n : ℤ, z n ∈ Λ := fun n ↦ by
    dsimp only [z, bracketOrbit]
    split_ifs
    · exact h.mem_of_flow _ hx
    · exact hp
    · exact h.mem_of_flow _ hy
  have haSeq : ∀ n : ℤ, Metric.ball (z n) 𝒜.δAt ⊆ 𝒜.innerSet (aSeq n) := fun n ↦ by
    dsimp only [aSeq, bracketCharts]
    split_ifs with hn
    · subst hn; simpa only [z, bracketOrbit_zero] using ha
    · exact atlasChartOf_spec 𝒜 a (hzΛ n)
  have hjump_bd : ∀ n : ℤ,
      dist (φ 1 (z n)) (z (n + 1)) ≤
        if n = 0 then Lsp * dist x p else if n = -1 then dist y p else 0 := by
    intro n
    by_cases h0 : n = 0
    · subst h0
      simp only [z, bracketOrbit, lt_self_iff_false, ↓reduceIte, zero_add, zero_lt_one,
        Int.cast_one]
      rw [dist_comm]
      exact hLipSp 1 ⟨by norm_num, le_rfl⟩ x hx p hp
    · by_cases hm1 : n = -1
      · subst hm1
        simp only [z, bracketOrbit, show ¬ ((0 : ℤ) < -1) by omega, ↓reduceIte,
          show (-1 : ℤ) ≠ 0 by omega, neg_add_cancel, lt_self_iff_false, Int.cast_neg,
          Int.cast_one]
        rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
      · simp only [h0, hm1, ↓reduceIte]
        by_cases hpos : 0 < n
        · have hpos1 : 0 < n + 1 := by omega
          simp only [z, bracketOrbit, hpos, hpos1, ↓reduceIte, Int.cast_add, Int.cast_one]
          rw [← h.1.add_apply, add_comm (1 : ℝ), dist_self]
        · have hneg : ¬ (0 < n + 1) := by omega
          have hne : n + 1 ≠ 0 := by omega
          simp only [z, bracketOrbit, hpos, h0, hneg, hne, ↓reduceIte, Int.cast_add, Int.cast_one]
          rw [← h.1.add_apply, add_comm (1 : ℝ), dist_self]
  have hjump : ∀ n : ℤ, dist (φ 1 (z n)) (z (n + 1)) ≤ P.δSh := fun n ↦ by
    have hb := hjump_bd n
    split_ifs at hb with h0 hm1
    · exact hb.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) hLsp_pos.le).trans
        (hd_le_δSh.trans (half_le_self P.δSh_pos.le)))
    · exact hb.trans ((le_max_right _ _).trans ((le_mul_of_one_le_left hd_nn hLsp1).trans
        (hd_le_δSh.trans (half_le_self P.δSh_pos.le))))
    · exact hb.trans P.δSh_pos.le
  have hex : ∃ v : ℤ → E,
      (∀ n, chartTimeForm h 𝒜 (aSeq n) (z n) (v n) = 0 ∧
        chartAdapH h 𝒜 P.μ P.T (aSeq n) (z n) (v n) ≤ P.ρH) ∧
      (∀ n, transStep h 𝒜 P.rBox (aSeq n) (aSeq (n + 1)) (z n) (z (n + 1)) 1 (v n) =
        v (n + 1)) :=
    (P.shadowing z aSeq (fun _ ↦ 1) hzΛ haSeq (fun _ ↦ ⟨le_rfl, le_rfl⟩) hjump).exists
  let v : ℤ → E := Classical.choose hex
  have hv_spec : (∀ n, chartTimeForm h 𝒜 (aSeq n) (z n) (v n) = 0 ∧
        chartAdapH h 𝒜 P.μ P.T (aSeq n) (z n) (v n) ≤ P.ρH) ∧
      (∀ n, transStep h 𝒜 P.rBox (aSeq n) (aSeq (n + 1)) (z n) (z (n + 1)) 1 (v n) =
        v (n + 1)) :=
    Classical.choose_spec hex
  have hv0_eq : flowBracketCoord P a p x y = v 0 := by
    simp only [flowBracketCoord, z, aSeq, hex, ↓reduceDIte, v]
  have hv_mem := hv_spec.1
  have hv_step := hv_spec.2
  have hv_Λ : ∀ n : ℤ, flowBox h 𝒜 (aSeq n) (z n) (v n) ∈ Λ :=
    P.shadow_mem_Lambda z aSeq (fun _ ↦ 1) v hzΛ haSeq
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) hjump hv_mem hv_step
  have hmid : ∀ n : ℤ, z n ∈ 𝒜.midSet (aSeq n) := fun n ↦
    𝒜.innerSet_sub_midSet (aSeq n) (haSeq n (Metric.mem_ball_self 𝒜.δAt_pos))
  have hsrc : ∀ n : ℤ, z n ∈ (𝒜.chart (aSeq n)).source := fun n ↦
    𝒜.midSet_sub_source (aSeq n) (hmid n)
  have hO : ∀ n : ℤ, z n ∈ 𝒜.outerSet (aSeq n) := fun n ↦
    𝒜.midSet_sub_outerSet (aSeq n) (hmid n)
  -- Helper: self diskCoord = 0
  have hself : ∀ n : ℤ, diskCoord h 𝒜 P.rBox (aSeq n) (z n) (z n) = 0 := fun n ↦ by
    have hpr := (projToDisk_flow_flowBox P (hzΛ n) (haSeq n) (v := 0) (map_zero _)
      (by rw [norm_zero]; positivity [P.rBox_pos]) (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])).1
    rwa [flowBox_zero h 𝒜 (hsrc n), h.1.zero_apply] at hpr
  -- Zero-step exactness for `k ≥ 1` and `k ≤ -2`
  have h0_step_pos : ∀ k : ℕ,
      transStep h 𝒜 P.rBox (aSeq (k + 1)) (aSeq (k + 2)) (z (k + 1)) (z (k + 2)) 1 0 = 0 := by
    intro k
    have h1 : φ 1 (z (k + 1)) = z (k + 2) := by
      have hb := hjump_bd (k + 1)
      simp only [show ((k : ℤ) + 1) ≠ 0 by omega,
        show ((k : ℤ) + 1) ≠ -1 by omega, ↓reduceIte] at hb
      have heq : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by omega
      rw [heq] at hb
      exact dist_eq_zero.mp (le_antisymm hb dist_nonneg)
    rw [transStep_eq, flowBox_zero h 𝒜 (hsrc (k + 1)), h1, ← diskCoord_eq, hself (k + 2)]
  have h0_step_neg : ∀ k : ℕ,
      transStep h 𝒜 P.rBox (aSeq (-((k + 2 : ℕ) : ℤ))) (aSeq (-((k + 1 : ℕ) : ℤ)))
        (z (-((k + 2 : ℕ) : ℤ))) (z (-((k + 1 : ℕ) : ℤ))) 1 0 = 0 := by
    intro k
    have h1 : φ 1 (z (-((k + 2 : ℕ) : ℤ))) = z (-((k + 1 : ℕ) : ℤ)) := by
      have hb := hjump_bd (-((k + 2 : ℕ) : ℤ))
      simp only [show -((k + 2 : ℕ) : ℤ) ≠ 0 by omega,
        show -((k + 2 : ℕ) : ℤ) ≠ -1 by omega, ↓reduceIte] at hb
      have heq : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
      rw [heq] at hb
      exact dist_eq_zero.mp (le_antisymm hb dist_nonneg)
    rw [transStep_eq, flowBox_zero h 𝒜 (hsrc (-((k + 2 : ℕ) : ℤ))), h1, ← diskCoord_eq,
      hself (-((k + 1 : ℕ) : ℤ))]
  -- Forward decay on `k ≥ 1`: `u(v 1) ≤ s(v 1)` and `H(v (k + 1)) ≤ θ^k * s(v 1)`
  have hfwd := Dynamics.forward_exp_decay P.θ_pos.le P.θ_lt_one
    (s := fun k : ℕ ↦ chartAdapS h 𝒜 P.μ P.T (aSeq (k + 1)) (z (k + 1)) (v (k + 1)))
    (u := fun k : ℕ ↦ chartAdapU h 𝒜 P.μ P.T (aSeq (k + 1)) (z (k + 1)) (v (k + 1)))
    (M := P.ρH)
    (fun k ↦ chartAdapS_nonneg h 𝒜 P.μ P.T_pos.le _ _ _)
    (fun k ↦ by
      have hsp := P.step_props (aSeq (k + 1)) (aSeq (k + 2)) (z (k + 1)) (z (k + 2)) 1
        (hzΛ _) (haSeq _) (hzΛ _) (haSeq _) ⟨le_rfl, le_rfl⟩ (by
          have heq : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by omega
          rw [← heq]; exact hjump (k + 1))
      have hvst : transStep h 𝒜 P.rBox (aSeq (k + 1)) (aSeq (k + 2)) (z (k + 1)) (z (k + 2)) 1
          (v (k + 1)) = v (k + 2) := by
        have heq : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by omega
        rw [← heq]; exact hv_step (k + 1)
      have h0mem : chartTimeForm h 𝒜 (aSeq (k + 1)) (z (k + 1)) 0 = 0 ∧
          chartAdapH h 𝒜 P.μ P.T (aSeq (k + 1)) (z (k + 1)) 0 ≤ P.ρH :=
        ⟨map_zero _, by simp [P.ρH_pos.le]⟩
      have h0mem2 : chartTimeForm h 𝒜 (aSeq (k + 2)) (z (k + 2)) 0 = 0 ∧
          chartAdapH h 𝒜 P.μ P.T (aSeq (k + 2)) (z (k + 2)) 0 ≤ P.ρH :=
        ⟨map_zero _, by simp [P.ρH_pos.le]⟩
      have hback_v : transStep h 𝒜 P.rBox (aSeq (k + 2)) (aSeq (k + 1))
          (z (k + 2)) (z (k + 1)) (-1) (v (k + 2)) = v (k + 1) := by
        rw [← hvst]; exact (hsp.1 (v (k + 1)) (hv_mem _).1 (hv_mem _).2).2.1
      have hback_0 : transStep h 𝒜 P.rBox (aSeq (k + 2)) (aSeq (k + 1))
          (z (k + 2)) (z (k + 1)) (-1) 0 = 0 := by
        conv_lhs => rw [← h0_step_pos k]
        exact (hsp.1 0 h0mem.1 h0mem.2).2.1
      have h1 := hsp.2.2.1 (v (k + 1)) 0 (hv_mem _).1 (hv_mem _).2 h0mem.1 h0mem.2
      rw [hvst, h0_step_pos k, sub_zero, sub_zero] at h1
      have h2 := hsp.2.2.2 (v (k + 2)) 0 (hv_mem _).1 (hv_mem _).2 h0mem2.1 h0mem2.2
      rw [hback_v, hback_0, sub_zero, sub_zero] at h2
      have hk2 : (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 := by push_cast; ring
      rw [hk2]
      exact ⟨h1, h2⟩)
    (fun k ↦ (hv_mem (k + 1)).2)
  -- Backward decay on `k ≤ -1`: `s(v (-1)) ≤ u(v (-1))`, `H(v (-(k+1))) ≤ θ^k * u(v (-1))`
  have hbwd := Dynamics.forward_exp_decay P.θ_pos.le P.θ_lt_one
    (s := fun k : ℕ ↦
      chartAdapU h 𝒜 P.μ P.T (aSeq (-((k + 1 : ℕ) : ℤ))) (z (-((k + 1 : ℕ) : ℤ)))
        (v (-((k + 1 : ℕ) : ℤ))))
    (u := fun k : ℕ ↦
      chartAdapS h 𝒜 P.μ P.T (aSeq (-((k + 1 : ℕ) : ℤ))) (z (-((k + 1 : ℕ) : ℤ)))
        (v (-((k + 1 : ℕ) : ℤ))))
    (M := P.ρH)
    (fun k ↦ chartAdapU_nonneg h 𝒜 P.μ P.T_pos.le _ _ _)
    (fun k ↦ by
      have hsp := P.step_props (aSeq (-((k + 2 : ℕ) : ℤ))) (aSeq (-((k + 1 : ℕ) : ℤ)))
        (z (-((k + 2 : ℕ) : ℤ))) (z (-((k + 1 : ℕ) : ℤ))) 1
        (hzΛ _) (haSeq _) (hzΛ _) (haSeq _) ⟨le_rfl, le_rfl⟩ (by
          have heq : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
          rw [← heq]; exact hjump (-((k + 2 : ℕ) : ℤ)))
      have hvst : transStep h 𝒜 P.rBox (aSeq (-((k + 2 : ℕ) : ℤ)))
          (aSeq (-((k + 1 : ℕ) : ℤ))) (z (-((k + 2 : ℕ) : ℤ)))
          (z (-((k + 1 : ℕ) : ℤ))) 1 (v (-((k + 2 : ℕ) : ℤ))) =
          v (-((k + 1 : ℕ) : ℤ)) := by
        have heq : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
        rw [← heq]; exact hv_step (-((k + 2 : ℕ) : ℤ))
      have h0mem2 : chartTimeForm h 𝒜 (aSeq (-((k + 2 : ℕ) : ℤ)))
            (z (-((k + 2 : ℕ) : ℤ))) 0 = 0 ∧
          chartAdapH h 𝒜 P.μ P.T (aSeq (-((k + 2 : ℕ) : ℤ)))
            (z (-((k + 2 : ℕ) : ℤ))) 0 ≤ P.ρH :=
        ⟨map_zero _, by simp [P.ρH_pos.le]⟩
      have h0mem1 : chartTimeForm h 𝒜 (aSeq (-((k + 1 : ℕ) : ℤ)))
            (z (-((k + 1 : ℕ) : ℤ))) 0 = 0 ∧
          chartAdapH h 𝒜 P.μ P.T (aSeq (-((k + 1 : ℕ) : ℤ)))
            (z (-((k + 1 : ℕ) : ℤ))) 0 ≤ P.ρH :=
        ⟨map_zero _, by simp [P.ρH_pos.le]⟩
      have hback_v : transStep h 𝒜 P.rBox (aSeq (-((k + 1 : ℕ) : ℤ)))
          (aSeq (-((k + 2 : ℕ) : ℤ))) (z (-((k + 1 : ℕ) : ℤ)))
          (z (-((k + 2 : ℕ) : ℤ))) (-1) (v (-((k + 1 : ℕ) : ℤ))) =
          v (-((k + 2 : ℕ) : ℤ)) := by
        rw [← hvst]; exact (hsp.1 _ (hv_mem _).1 (hv_mem _).2).2.1
      have hback_0 : transStep h 𝒜 P.rBox (aSeq (-((k + 1 : ℕ) : ℤ)))
          (aSeq (-((k + 2 : ℕ) : ℤ))) (z (-((k + 1 : ℕ) : ℤ)))
          (z (-((k + 2 : ℕ) : ℤ))) (-1) 0 = 0 := by
        conv_lhs => rw [← h0_step_neg k]
        exact (hsp.1 0 h0mem2.1 h0mem2.2).2.1
      have h1 := hsp.2.2.1 (v (-((k + 2 : ℕ) : ℤ))) 0
        (hv_mem _).1 (hv_mem _).2 h0mem2.1 h0mem2.2
      rw [hvst, h0_step_neg k, sub_zero, sub_zero, chartAdapH_eq, max_comm] at h1
      have h2 := hsp.2.2.2 (v (-((k + 1 : ℕ) : ℤ))) 0
        (hv_mem _).1 (hv_mem _).2 h0mem1.1 h0mem1.2
      rw [hback_v, hback_0, sub_zero, sub_zero, chartAdapH_eq, max_comm] at h2
      exact ⟨h2, h1⟩)
    (fun k ↦ by
      have hm := (hv_mem (-((k + 1 : ℕ) : ℤ))).2
      rwa [chartAdapH_eq, max_comm] at hm)
  -- Bounds on the 4 zero-transition terms at steps `0 → 1` and `-1 → 0`
  have hP0_bd : chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1)
      (transStep h 𝒜 P.rBox (aSeq 0) (aSeq 1) (z 0) (z 1) 1 0) ≤ C0 * d := by
    have hdist : dist (φ 1 (z 0)) (z 1) ≤ Lsp * d :=
      (hjump_bd 0).trans (by
        simp only [↓reduceIte]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hLsp_pos.le)
    have hlip := (projToDisk_lipschitz_on_ball P (hzΛ 1) (haSeq 1)
      (by rw [Metric.mem_ball]
          exact hdist.trans_lt (hd_le_δProj.trans_lt (half_lt_self hδProj_pos)))
      (Metric.mem_ball_self hδProj_pos)).1
    rw [hself 1, sub_zero] at hlip
    have hts : transStep h 𝒜 P.rBox (aSeq 0) (aSeq 1) (z 0) (z 1) 1 0 =
        diskCoord h 𝒜 P.rBox (aSeq 1) (z 1) (φ 1 (z 0)) := by
      rw [transStep_eq, flowBox_zero h 𝒜 (hsrc 0), diskCoord_eq]
    rw [hts]
    calc chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) _
        ≤ P.CE * ‖diskCoord h 𝒜 P.rBox (aSeq 1) (z 1) (φ 1 (z 0))‖ :=
          (le_max_left _ _).trans ((P.norm_bounds (aSeq 1) (z 1) (hzΛ 1) (hO 1)).2.1 _)
      _ ≤ P.CE * ((2 * P.BCh / 𝒜.cDist) * (Lsp * d)) :=
          mul_le_mul_of_nonneg_left
            (hlip.trans
              (mul_le_mul_of_nonneg_left hdist (by positivity [P.BCh_pos, 𝒜.cDist_pos])))
            hCE_pos.le
      _ = C0 * d := by dsimp only [C0]; ring
  have hQ0_bd : chartAdapU h 𝒜 P.μ P.T (aSeq 0) (z 0)
      (transStep h 𝒜 P.rBox (aSeq 1) (aSeq 0) (z 1) (z 0) (-1) 0) ≤ C0 * d := by
    have hφ1 : φ (-1) (z 1) = x := by
      simp only [z, bracketOrbit, zero_lt_one, ↓reduceIte, Int.cast_one]
      rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
    have hdist : dist (φ (-1) (z 1)) (z 0) ≤ d := by
      rw [hφ1, show z 0 = p from bracketOrbit_zero φ p x y]; exact le_max_left _ _
    have hlip := (projToDisk_lipschitz_on_ball P (hzΛ 0) (haSeq 0)
      (by
        rw [Metric.mem_ball]
        exact (hdist.trans (le_mul_of_one_le_left hd_nn hLsp1)).trans_lt
          (hd_le_δProj.trans_lt (half_lt_self hδProj_pos)))
      (Metric.mem_ball_self hδProj_pos)).1
    rw [hself 0, sub_zero] at hlip
    have hts : transStep h 𝒜 P.rBox (aSeq 1) (aSeq 0) (z 1) (z 0) (-1) 0 =
        diskCoord h 𝒜 P.rBox (aSeq 0) (z 0) (φ (-1) (z 1)) := by
      rw [transStep_eq, flowBox_zero h 𝒜 (hsrc 1), diskCoord_eq]
    rw [hts]
    calc chartAdapU h 𝒜 P.μ P.T (aSeq 0) (z 0) _
        ≤ P.CE * ‖diskCoord h 𝒜 P.rBox (aSeq 0) (z 0) (φ (-1) (z 1))‖ :=
          (le_max_right _ _).trans ((P.norm_bounds (aSeq 0) (z 0) (hzΛ 0) (hO 0)).2.1 _)
      _ ≤ P.CE * ((2 * P.BCh / 𝒜.cDist) * (Lsp * d)) :=
          mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left
            (hdist.trans (le_mul_of_one_le_left hd_nn hLsp1))
            (by positivity [P.BCh_pos, 𝒜.cDist_pos]))) hCE_pos.le
      _ = C0 * d := by dsimp only [C0]; ring
  have hPm1_bd : chartAdapS h 𝒜 P.μ P.T (aSeq 0) (z 0)
      (transStep h 𝒜 P.rBox (aSeq (-1)) (aSeq 0) (z (-1)) (z 0) 1 0) ≤ C0 * d := by
    have hdist : dist (φ 1 (z (-1))) (z 0) ≤ d := by
      have hb := hjump_bd (-1)
      simp only [show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte, neg_add_cancel] at hb
      exact hb.trans (le_max_right _ _)
    have hlip := (projToDisk_lipschitz_on_ball P (hzΛ 0) (haSeq 0)
      (by
        rw [Metric.mem_ball]
        exact (hdist.trans (le_mul_of_one_le_left hd_nn hLsp1)).trans_lt
          (hd_le_δProj.trans_lt (half_lt_self hδProj_pos)))
      (Metric.mem_ball_self hδProj_pos)).1
    rw [hself 0, sub_zero] at hlip
    have hts : transStep h 𝒜 P.rBox (aSeq (-1)) (aSeq 0) (z (-1)) (z 0) 1 0 =
        diskCoord h 𝒜 P.rBox (aSeq 0) (z 0) (φ 1 (z (-1))) := by
      rw [transStep_eq, flowBox_zero h 𝒜 (hsrc (-1)), diskCoord_eq]
    rw [hts]
    calc chartAdapS h 𝒜 P.μ P.T (aSeq 0) (z 0) _
        ≤ P.CE * ‖diskCoord h 𝒜 P.rBox (aSeq 0) (z 0) (φ 1 (z (-1)))‖ :=
          (le_max_left _ _).trans ((P.norm_bounds (aSeq 0) (z 0) (hzΛ 0) (hO 0)).2.1 _)
      _ ≤ P.CE * ((2 * P.BCh / 𝒜.cDist) * (Lsp * d)) :=
          mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left
            (hdist.trans (le_mul_of_one_le_left hd_nn hLsp1))
            (by positivity [P.BCh_pos, 𝒜.cDist_pos]))) hCE_pos.le
      _ = C0 * d := by dsimp only [C0]; ring
  have hQm1_bd : chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1))
      (transStep h 𝒜 P.rBox (aSeq 0) (aSeq (-1)) (z 0) (z (-1)) (-1) 0) ≤ C0 * d := by
    have hdist : dist (φ (-1) (z 0)) (z (-1)) ≤ Lsp * d := by
      simp only [z, bracketOrbit, lt_self_iff_false, ↓reduceIte,
        show ¬ ((0 : ℤ) < -1) by omega, show (-1 : ℤ) ≠ 0 by omega, Int.cast_neg,
        Int.cast_one]
      rw [dist_comm]
      exact (hLipSp (-1) ⟨le_rfl, by norm_num⟩ y hy p hp).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hLsp_pos.le)
    have hlip := (projToDisk_lipschitz_on_ball P (hzΛ (-1)) (haSeq (-1))
      (by rw [Metric.mem_ball]
          exact hdist.trans_lt (hd_le_δProj.trans_lt (half_lt_self hδProj_pos)))
      (Metric.mem_ball_self hδProj_pos)).1
    rw [hself (-1), sub_zero] at hlip
    have hts : transStep h 𝒜 P.rBox (aSeq 0) (aSeq (-1)) (z 0) (z (-1)) (-1) 0 =
        diskCoord h 𝒜 P.rBox (aSeq (-1)) (z (-1)) (φ (-1) (z 0)) := by
      rw [transStep_eq, flowBox_zero h 𝒜 (hsrc 0), diskCoord_eq]
    rw [hts]
    calc chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) _
        ≤ P.CE * ‖diskCoord h 𝒜 P.rBox (aSeq (-1)) (z (-1)) (φ (-1) (z 0))‖ :=
          (le_max_right _ _).trans
            ((P.norm_bounds (aSeq (-1)) (z (-1)) (hzΛ (-1)) (hO (-1))).2.1 _)
      _ ≤ P.CE * ((2 * P.BCh / 𝒜.cDist) * (Lsp * d)) :=
          mul_le_mul_of_nonneg_left
            (hlip.trans
              (mul_le_mul_of_nonneg_left hdist (by positivity [P.BCh_pos, 𝒜.cDist_pos])))
            hCE_pos.le
      _ = C0 * d := by dsimp only [C0]; ring
  -- Coupled contraction at `0 ↔ 1` and `-1 ↔ 0`
  have hsp0 := P.step_props (aSeq 0) (aSeq 1) (z 0) (z 1) 1
    (hzΛ 0) (haSeq 0) (hzΛ 1) (haSeq 1) ⟨le_rfl, le_rfl⟩ (by simpa using hjump 0)
  have hspm1 := P.step_props (aSeq (-1)) (aSeq 0) (z (-1)) (z 0) 1
    (hzΛ (-1)) (haSeq (-1)) (hzΛ 0) (haSeq 0) ⟨le_rfl, le_rfl⟩ (by simpa using hjump (-1))
  have hS1_le : chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) (v 1) ≤
      P.θ * chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) + C0 * d := by
    let P00 := transStep h 𝒜 P.rBox (aSeq 0) (aSeq 1) (z 0) (z 1) 1 0
    have htri : chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) (v 1) ≤
        chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) (v 1 - P00) +
        chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) P00 := by
      have := chartAdapS_add_le h 𝒜 P.μ P.T_pos.le (aSeq 1) (z 1) (v 1 - P00) P00
      rwa [sub_add_cancel] at this
    have hc := hsp0.2.2.1 (v 0) 0 (hv_mem 0).1 (hv_mem 0).2 (map_zero _) (by simp [P.ρH_pos.le])
    rw [show transStep h 𝒜 P.rBox (aSeq 0) (aSeq 1) (z 0) (z 1) 1 (v 0) = v 1 from
      by simpa using hv_step 0, sub_zero] at hc
    linarith [hP0_bd]
  have hU0_le : chartAdapU h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤
      P.θ * chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) (v 1) + C0 * d := by
    let Q00 := transStep h 𝒜 P.rBox (aSeq 1) (aSeq 0) (z 1) (z 0) (-1) 0
    have htri : chartAdapU h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤
        chartAdapU h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0 - Q00) +
        chartAdapU h 𝒜 P.μ P.T (aSeq 0) (z 0) Q00 := by
      have := chartAdapU_add_le h 𝒜 P.μ P.T_pos.le (aSeq 0) (z 0) (v 0 - Q00) Q00
      rwa [sub_add_cancel] at this
    have hbv : transStep h 𝒜 P.rBox (aSeq 1) (aSeq 0) (z 1) (z 0) (-1) (v 1) = v 0 := by
      have hstep0 : transStep h 𝒜 P.rBox (aSeq 0) (aSeq 1) (z 0) (z 1) 1 (v 0) = v 1 := by
        simpa using hv_step 0
      rw [← hstep0]
      exact (hsp0.1 (v 0) (hv_mem 0).1 (hv_mem 0).2).2.1
    have hc := hsp0.2.2.2 (v 1) 0 (hv_mem 1).1 (hv_mem 1).2 (map_zero _) (by simp [P.ρH_pos.le])
    rw [hbv, sub_zero] at hc
    have hH1 : chartAdapH h 𝒜 P.μ P.T (aSeq 1) (z 1) (v 1) =
        chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) (v 1) :=
      max_eq_left (by simpa using (hfwd 0).1)
    rw [hH1] at hc
    linarith [hQ0_bd]
  have hUm1_le : chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) (v (-1)) ≤
      P.θ * chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) + C0 * d := by
    let Qm0 := transStep h 𝒜 P.rBox (aSeq 0) (aSeq (-1)) (z 0) (z (-1)) (-1) 0
    have htri : chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) (v (-1)) ≤
        chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) (v (-1) - Qm0) +
        chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) Qm0 := by
      have := chartAdapU_add_le h 𝒜 P.μ P.T_pos.le (aSeq (-1)) (z (-1)) (v (-1) - Qm0) Qm0
      rwa [sub_add_cancel] at this
    have hbv : transStep h 𝒜 P.rBox (aSeq 0) (aSeq (-1)) (z 0) (z (-1)) (-1) (v 0) = v (-1) := by
      have hstepm1 :
          transStep h 𝒜 P.rBox (aSeq (-1)) (aSeq 0) (z (-1)) (z 0) 1 (v (-1)) = v 0 := by
        simpa using hv_step (-1)
      rw [← hstepm1]
      exact (hspm1.1 (v (-1)) (hv_mem (-1)).1 (hv_mem (-1)).2).2.1
    have hc := hspm1.2.2.2 (v 0) 0 (hv_mem 0).1 (hv_mem 0).2 (map_zero _) (by simp [P.ρH_pos.le])
    rw [hbv, sub_zero] at hc
    linarith [hQm1_bd]
  have hS0_le : chartAdapS h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤
      P.θ * chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) (v (-1)) + C0 * d := by
    let Pm0 := transStep h 𝒜 P.rBox (aSeq (-1)) (aSeq 0) (z (-1)) (z 0) 1 0
    have htri : chartAdapS h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤
        chartAdapS h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0 - Pm0) +
        chartAdapS h 𝒜 P.μ P.T (aSeq 0) (z 0) Pm0 := by
      have := chartAdapS_add_le h 𝒜 P.μ P.T_pos.le (aSeq 0) (z 0) (v 0 - Pm0) Pm0
      rwa [sub_add_cancel] at this
    have hc := hspm1.2.2.1 (v (-1)) 0 (hv_mem (-1)).1 (hv_mem (-1)).2
      (map_zero _) (by simp [P.ρH_pos.le])
    rw [show transStep h 𝒜 P.rBox (aSeq (-1)) (aSeq 0) (z (-1)) (z 0) 1 (v (-1)) = v 0 from
      by simpa using hv_step (-1), sub_zero] at hc
    have hHm1 : chartAdapH h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) (v (-1)) =
        chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) (v (-1)) :=
      max_eq_right (by simpa using (hbwd 0).1)
    rw [hHm1] at hc
    linarith [hPm1_bd]
  -- Close the coupled inequality for `H(v 0)`, `S(v 1)`, `U(v (-1))`
  have hH0_bd : chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤ (C0 / (1 - P.θ)) * d := by
    have hU0' : chartAdapU h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤
        P.θ ^ 2 * chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) + (P.θ + 1) * (C0 * d) := by
      nlinarith [P.θ_pos]
    have hS0' : chartAdapS h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤
        P.θ ^ 2 * chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) + (P.θ + 1) * (C0 * d) := by
      nlinarith [P.θ_pos]
    have hH : chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤
        P.θ ^ 2 * chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) + (P.θ + 1) * (C0 * d) :=
      max_le hS0' hU0'
    have hfac : (1 - P.θ) * (P.θ + 1) = 1 - P.θ ^ 2 := by ring
    have hθp1 : 0 < P.θ + 1 := by linarith [P.θ_pos]
    have hmul : (1 - P.θ) * chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) ≤ C0 * d := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀' h1θ_pos]
    exact hmul
  have hS1_bd : chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) (v 1) ≤ (C0 / (1 - P.θ)) * d := by
    calc chartAdapS h 𝒜 P.μ P.T (aSeq 1) (z 1) (v 1)
        ≤ P.θ * ((C0 / (1 - P.θ)) * d) + C0 * d := by nlinarith [P.θ_pos]
      _ = (C0 / (1 - P.θ)) * d := by field_simp [h1θ_pos.ne']; ring
  have hUm1_bd :
      chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) (v (-1)) ≤ (C0 / (1 - P.θ)) * d := by
    calc chartAdapU h 𝒜 P.μ P.T (aSeq (-1)) (z (-1)) (v (-1))
        ≤ P.θ * ((C0 / (1 - P.θ)) * d) + C0 * d := by nlinarith [P.θ_pos]
      _ = (C0 / (1 - P.θ)) * d := by field_simp [h1θ_pos.ne']; ring
  -- Euclidean bounds on `v 0`, `v (k + 1)`, `v (-(k + 1))`
  have hv_norm_of_H : ∀ n : ℤ,
      ‖v n‖ ≤ chartAdapH h 𝒜 P.μ P.T (aSeq n) (z n) (v n) / P.cE :=
    fun n ↦ (le_div_iff₀' P.cE_pos).mpr
      ((P.norm_bounds (aSeq n) (z n) (hzΛ n) (hO n)).1 (v n) (hv_mem n).1)
  have hv0_norm : ‖v 0‖ ≤ CbrE * d := by
    calc ‖v 0‖ ≤ chartAdapH h 𝒜 P.μ P.T (aSeq 0) (z 0) (v 0) / P.cE := hv_norm_of_H 0
      _ ≤ ((C0 / (1 - P.θ)) * d) / P.cE := div_le_div_of_nonneg_right hH0_bd P.cE_pos.le
      _ = CbrE * d := by dsimp only [CbrE]; field_simp [P.cE_pos.ne', h1θ_pos.ne']
  have hv_pos_norm : ∀ k : ℕ, ‖v (k + 1)‖ ≤ CbrE * P.θ ^ k * d := fun k ↦ by
    have hHk : chartAdapH h 𝒜 P.μ P.T (aSeq (k + 1)) (z (k + 1)) (v (k + 1)) ≤
        P.θ ^ k * ((C0 / (1 - P.θ)) * d) := by
      have h1 := (hfwd k).2
      simp only [Nat.cast_zero, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hS1_bd (pow_nonneg P.θ_pos.le k))
    calc ‖v (k + 1)‖
        ≤ chartAdapH h 𝒜 P.μ P.T (aSeq (k + 1)) (z (k + 1)) (v (k + 1)) / P.cE :=
          hv_norm_of_H (k + 1)
      _ ≤ (P.θ ^ k * ((C0 / (1 - P.θ)) * d)) / P.cE :=
          div_le_div_of_nonneg_right hHk P.cE_pos.le
      _ = CbrE * P.θ ^ k * d := by dsimp only [CbrE]; field_simp [P.cE_pos.ne', h1θ_pos.ne']
  have hv_neg_norm : ∀ k : ℕ,
      ‖v (-((k + 1 : ℕ) : ℤ))‖ ≤ CbrE * P.θ ^ k * d := fun k ↦ by
    have hHk :
        chartAdapH h 𝒜 P.μ P.T (aSeq (-((k + 1 : ℕ) : ℤ))) (z (-((k + 1 : ℕ) : ℤ)))
          (v (-((k + 1 : ℕ) : ℤ))) ≤ P.θ ^ k * ((C0 / (1 - P.θ)) * d) := by
      have h1 := (hbwd k).2
      rw [max_comm] at h1
      simp only [zero_add, Nat.cast_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hUm1_bd (pow_nonneg P.θ_pos.le k))
    calc ‖v (-((k + 1 : ℕ) : ℤ))‖
        ≤ chartAdapH h 𝒜 P.μ P.T (aSeq (-((k + 1 : ℕ) : ℤ)))
            (z (-((k + 1 : ℕ) : ℤ))) (v (-((k + 1 : ℕ) : ℤ))) / P.cE :=
          hv_norm_of_H (-((k + 1 : ℕ) : ℤ))
      _ ≤ (P.θ ^ k * ((C0 / (1 - P.θ)) * d)) / P.cE :=
          div_le_div_of_nonneg_right hHk P.cE_pos.le
      _ = CbrE * P.θ ^ k * d := by dsimp only [CbrE]; field_simp [P.cE_pos.ne', h1θ_pos.ne']
  exact ⟨v, hv0_eq, hv_mem, hv_step, hv_Λ, hzΛ, haSeq, hjump_bd, hjump, hv0_norm,
    hv_pos_norm, hv_neg_norm⟩

private lemma tsum_geom_tail_le {f : ℕ → ℝ} {θ B : ℝ}
    (hsum : Summable f) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hterm : ∀ j : ℕ, |f j| ≤ B * θ ^ j) :
    |∑' j : ℕ, f j| ≤ B * (1 - θ)⁻¹ := by
  have hgeom : Summable (fun j : ℕ ↦ B * θ ^ j) :=
    (summable_geometric_of_lt_one hθ0.le hθ1).mul_left B
  have h1 : ‖∑' j : ℕ, f j‖ ≤ ∑' j : ℕ, ‖f j‖ := norm_tsum_le_tsum_norm hsum.norm
  have h2 : ∑' j : ℕ, ‖f j‖ ≤ ∑' j : ℕ, B * θ ^ j :=
    hsum.norm.tsum_le_tsum (fun j ↦ by simpa only [Real.norm_eq_abs] using hterm j) hgeom
  rw [Real.norm_eq_abs] at h1
  rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1] at h2
  exact h1.trans h2

omit [FiniteDimensional ℝ E] in
private lemma bracket_interp_exp
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {Lsp θ M0 d s dir : ℝ} {w x : M}
    (hLsp_pos : 0 < Lsp) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM_nn : 0 ≤ M0) (hd_nn : 0 ≤ d)
    (hdir : dir = 1 ∨ dir = -1) (hwΛ : w ∈ Λ) (hxΛ : x ∈ Λ)
    (hLipSp : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ a ∈ Λ, ∀ b ∈ Λ,
      dist (φ t a) (φ t b) ≤ Lsp * dist a b)
    (h0 : dist (φ s w) x ≤ M0 * d)
    (hsucc : ∀ m : ℕ, dist (φ (dir * ((m + 1 : ℕ) : ℝ) + s) w)
      (φ (dir * ((m + 1 : ℕ) : ℝ)) x) ≤ M0 * θ ^ m * d) :
    ∀ t : ℝ, 0 ≤ t →
      dist (φ (dir * t + s) w) (φ (dir * t) x) ≤ (Lsp / θ * M0) * θ ^ ⌊t⌋₊ * d := by
  intro t ht
  let k : ℕ := ⌊t⌋₊
  let u : ℝ := dir * (t - (k : ℝ))
  have hu_icc : u ∈ Set.Icc (-1 : ℝ) 1 := by
    have hlo : (k : ℝ) ≤ t := Nat.floor_le ht
    have hhi : t ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    rcases hdir with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> dsimp only [u] <;> linarith
  have hsplit_u : dist (φ (dir * t + s) w) (φ (dir * t) x) ≤
      Lsp * dist (φ (dir * (k : ℝ) + s) w) (φ (dir * (k : ℝ)) x) := by
    have h1 : φ (dir * t + s) w = φ u (φ (dir * (k : ℝ) + s) w) := by
      rw [show dir * t + s = u + (dir * (k : ℝ) + s) by dsimp only [u]; ring, h.1.add_apply]
    have h2 : φ (dir * t) x = φ u (φ (dir * (k : ℝ)) x) := by
      rw [show dir * t = u + dir * (k : ℝ) by dsimp only [u]; ring, h.1.add_apply]
    rw [h1, h2]
    exact hLipSp u hu_icc _ (h.mem_of_flow _ hwΛ) _ (h.mem_of_flow _ hxΛ)
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hk0' : (k : ℝ) = 0 := by exact_mod_cast hk0
    rw [hk0', mul_zero, zero_add, h.1.zero_apply] at hsplit_u
    calc dist (φ (dir * t + s) w) (φ (dir * t) x)
        ≤ Lsp * (M0 * d) := hsplit_u.trans (mul_le_mul_of_nonneg_left h0 hLsp_pos.le)
      _ ≤ (Lsp / θ) * (M0 * d) := by
          have hL : Lsp ≤ Lsp / θ := by rw [le_div_iff₀ hθ0]; nlinarith
          exact mul_le_mul_of_nonneg_right hL (mul_nonneg hM_nn hd_nn)
      _ = (Lsp / θ * M0) * θ ^ ⌊t⌋₊ * d := by
          change (Lsp / θ) * (M0 * d) = (Lsp / θ * M0) * θ ^ k * d
          rw [hk0, pow_zero, mul_one]; ring
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    calc dist (φ (dir * t + s) w) (φ (dir * t) x)
        ≤ Lsp * (M0 * θ ^ m * d) := by
          refine hsplit_u.trans (mul_le_mul_of_nonneg_left ?_ hLsp_pos.le)
          rw [hm]; exact hsucc m
      _ = (Lsp / θ * M0) * θ ^ ⌊t⌋₊ * d := by
          change Lsp * (M0 * θ ^ m * d) = (Lsp / θ * M0) * θ ^ k * d
          rw [hm, pow_succ]; field_simp [hθ0.ne']

private lemma bracket_core_estimates
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} (P : FlowShadowingParams h 𝒜 1 1)
    {Lsp Ltm : ℝ} (hLsp1 : 1 ≤ Lsp) (hLtm_pos : 0 < Ltm)
    (hLipSp : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Λ, ∀ y ∈ Λ,
      dist (φ t x) (φ t y) ≤ Lsp * dist x y)
    (hLipTm : ∀ x ∈ Λ, ∀ t₁ t₂ : ℝ,
      dist (φ t₁ x) (φ t₂ x) ≤ Ltm * |t₁ - t₂|)
    {a : Fin 𝒜.L} {p x y : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hxp : dist x p ≤ min (P.δSh / (2 * Lsp))
      (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1)) / (2 * Lsp)))
    (hyp : dist y p ≤ min (P.δSh / (2 * Lsp))
      (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1)) / (2 * Lsp))) :
    let C0 : ℝ := P.CE * (2 * P.BCh / 𝒜.cDist) * Lsp
    let CbrE : ℝ := C0 / (P.cE * (1 - P.θ))
    let Cbr : ℝ := 𝒜.CNorm * CbrE
    let Cbshift : ℝ := P.Cs * (CbrE + Lsp) * (1 + (1 - P.θ)⁻¹)
    let Cbexp : ℝ := (Lsp / P.θ) * (Ltm * Cbshift + Cbr + 1)
    let d : ℝ := max (dist x p) (dist y p)
    flowBracket P a p x y ∈ Λ ∧
    flowBracket P a p x y ∈ transDisk h 𝒜 a p (P.rBox / 4) ∧
    ‖flowBracketCoord P a p x y‖ ≤ CbrE * d ∧
    dist (flowBracket P a p x y) p ≤ Cbr * d ∧
    ∃ sPos sNeg : ℝ,
      |sPos| ≤ Cbshift * d ∧ |sNeg| ≤ Cbshift * d ∧
      (∀ t : ℝ, 0 ≤ t →
        dist (φ (t + sPos) (flowBracket P a p x y)) (φ t x) ≤ Cbexp * P.θ ^ ⌊t⌋₊ * d) ∧
      (∀ t : ℝ, 0 ≤ t →
        dist (φ (-t + sNeg) (flowBracket P a p x y)) (φ (-t) y) ≤
          Cbexp * P.θ ^ ⌊t⌋₊ * d) := by
  intro C0 CbrE Cbr Cbshift Cbexp d
  have hLsp_pos : 0 < Lsp := lt_of_lt_of_le one_pos hLsp1
  have hCE_pos : 0 < P.CE := P.cE_pos.trans_le P.cE_le_CE
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have h1θ_pos : 0 < 1 - P.θ := by linarith [P.θ_lt_one]
  have hd_nn : 0 ≤ d := le_trans dist_nonneg (le_max_left _ _)
  have hC0_pos : 0 < C0 := by
    dsimp only [C0]; positivity [hCE_pos, P.BCh_pos, 𝒜.cDist_pos, hLsp_pos]
  have hCbrE_pos : 0 < CbrE := div_pos hC0_pos (mul_pos P.cE_pos h1θ_pos)
  have hCbr_pos : 0 < Cbr := mul_pos hCNorm_pos hCbrE_pos
  have hCbshift_pos : 0 < Cbshift :=
    mul_pos (mul_pos P.Cs_pos (add_pos hCbrE_pos hLsp_pos)) (add_pos one_pos (inv_pos.mpr h1θ_pos))
  let z : ℤ → M := bracketOrbit φ p x y
  let aSeq : ℤ → Fin 𝒜.L := bracketCharts 𝒜 φ a p x y
  obtain ⟨v, hv0_eq, hv_mem, hv_step, hv_Λ, hzΛ, haSeq, hjump_bd, hjump, hv0_norm,
    hv_pos_norm, hv_neg_norm⟩ :=
    bracket_coord_decay P hLsp1 hLipSp hp ha hx hy hxp hyp
  have hmid : ∀ n : ℤ, z n ∈ 𝒜.midSet (aSeq n) := fun n ↦
    𝒜.innerSet_sub_midSet (aSeq n) (haSeq n (Metric.mem_ball_self 𝒜.δAt_pos))
  have hsrc : ∀ n : ℤ, z n ∈ (𝒜.chart (aSeq n)).source := fun n ↦
    𝒜.midSet_sub_source (aSeq n) (hmid n)
  have hO : ∀ n : ℤ, z n ∈ 𝒜.outerSet (aSeq n) := fun n ↦
    𝒜.midSet_sub_outerSet (aSeq n) (hmid n)
  have hv_norm_of_H : ∀ n : ℤ,
      ‖v n‖ ≤ chartAdapH h 𝒜 P.μ P.T (aSeq n) (z n) (v n) / P.cE :=
    fun n ↦ (le_div_iff₀' P.cE_pos).mpr
      ((P.norm_bounds (aSeq n) (z n) (hzΛ n) (hO n)).1 (v n) (hv_mem n).1)
  -- Distance of `flowBox (aSeq n) (z n) (v n)` to `z n`
  have hdist_vn : ∀ n : ℤ,
      dist (flowBox h 𝒜 (aSeq n) (z n) (v n)) (z n) ≤ 𝒜.CNorm * ‖v n‖ := fun n ↦ by
    have hvn_rCh : ‖v n‖ ≤ 𝒜.rCh := by
      have h1 : ‖v n‖ ≤ P.ρH / P.cE :=
        (hv_norm_of_H n).trans (div_le_div_of_nonneg_right (hv_mem n).2 P.cE_pos.le)
      exact h1.trans (P.ρE_le_rBox.trans (by linarith [P.rBox_pos, P.rBox_le_rCh]))
    have hzn_in : z n ∈ 𝒜.innerSet (aSeq n) := haSeq n (Metric.mem_ball_self 𝒜.δAt_pos)
    have hv_mid : flowBox h 𝒜 (aSeq n) (z n) (v n) ∈ 𝒜.midSet (aSeq n) := by
      rw [flowBox_of_timeForm_zero h 𝒜 (hzΛ n) (hsrc n) (hv_mem n).1]
      exact ⟨𝒜.chart (aSeq n) (z n) + v n, 𝒜.add_mem_mid_of_inner hzn_in hvn_rCh, rfl⟩
    have hch : 𝒜.chart (aSeq n) (flowBox h 𝒜 (aSeq n) (z n) (v n)) =
        𝒜.chart (aSeq n) (z n) + v n := by
      rw [flowBox_of_timeForm_zero h 𝒜 (hzΛ n) (hsrc n) (hv_mem n).1]
      exact (𝒜.chart (aSeq n)).right_inv
        (𝒜.closedBall_two_sub_target (aSeq n) (𝒜.add_mem_mid_of_inner hzn_in hvn_rCh))
    have hb := (𝒜.dist_bounds_pts hv_mid (hmid n)).2
    rwa [hch, add_sub_cancel_left] at hb
  -- Basic membership and linear bounds at `n = 0`
  have hw_eq : flowBracket P a p x y = flowBox h 𝒜 (aSeq 0) (z 0) (v 0) := by
    simp only [flowBracket_eq, hv0_eq, aSeq, bracketCharts_zero, z, bracketOrbit_zero]
  have hw_Λ : flowBracket P a p x y ∈ Λ := by rw [hw_eq]; exact hv_Λ 0
  have hw_D : flowBracket P a p x y ∈ transDisk h 𝒜 a p (P.rBox / 4) := by
    rw [flowBracket_eq, hv0_eq]
    refine (mem_transDisk_iff_flowBox h 𝒜 hp (by simpa [aSeq, z] using hsrc 0)).mpr
      ⟨v 0, by simpa [aSeq, z] using (hv_mem 0).1, ?_, rfl⟩
    exact ((hv_norm_of_H 0).trans
      (div_le_div_of_nonneg_right (hv_mem 0).2 P.cE_pos.le)).trans P.ρE_le_rBox
  have hw_dist : dist (flowBracket P a p x y) p ≤ Cbr * d := by
    rw [hw_eq, show p = z 0 from (bracketOrbit_zero φ p x y).symm]
    calc dist (flowBox h 𝒜 (aSeq 0) (z 0) (v 0)) (z 0) ≤ 𝒜.CNorm * ‖v 0‖ := hdist_vn 0
      _ ≤ 𝒜.CNorm * (CbrE * d) := mul_le_mul_of_nonneg_left hv0_norm hCNorm_pos.le
      _ = Cbr * d := by dsimp only [Cbr]; ring
  -- Time shifts along the shadowing orbit
  let sh : ℤ → ℝ := fun n ↦
    -transTimeShift h 𝒜 P.rBox (aSeq n) (aSeq (n + 1)) (z n) (z (n + 1)) 1 (v n)
  let dt : ℤ → ℝ := fun n ↦ 1 + sh n
  have hstep_orb : ∀ n : ℤ, flowBox h 𝒜 (aSeq (n + 1)) (z (n + 1)) (v (n + 1)) =
      φ (dt n) (flowBox h 𝒜 (aSeq n) (z n) (v n)) := fun n ↦ by
    have hsp := P.step_props (aSeq n) (aSeq (n + 1)) (z n) (z (n + 1)) 1
      (hzΛ n) (haSeq n) (hzΛ (n + 1)) (haSeq (n + 1)) ⟨le_rfl, le_rfl⟩ (hjump n)
    rw [← hv_step n]
    simpa only [dt, sh, sub_eq_add_neg] using (hsp.1 (v n) (hv_mem n).1 (hv_mem n).2).1
  have hsh_bd : ∀ n : ℤ,
      |sh n| ≤ P.Cs * (‖v n‖ + dist (φ 1 (z n)) (z (n + 1))) := fun n ↦ by
    have hsp := P.step_props (aSeq n) (aSeq (n + 1)) (z n) (z (n + 1)) 1
      (hzΛ n) (haSeq n) (hzΛ (n + 1)) (haSeq (n + 1)) ⟨le_rfl, le_rfl⟩ (hjump n)
    simpa only [sh, abs_neg] using (hsp.1 (v n) (hv_mem n).1 (hv_mem n).2).2.2.1
  have hsh0_bd : |sh 0| ≤ P.Cs * (CbrE + Lsp) * d := by
    have hj : dist (φ 1 (z 0)) (z 1) ≤ Lsp * d :=
      (hjump_bd 0).trans (by
        simp only [↓reduceIte]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hLsp_pos.le)
    calc |sh 0| ≤ P.Cs * (‖v 0‖ + dist (φ 1 (z 0)) (z 1)) := hsh_bd 0
      _ ≤ P.Cs * (CbrE * d + Lsp * d) :=
          mul_le_mul_of_nonneg_left (add_le_add hv0_norm hj) P.Cs_pos.le
      _ = P.Cs * (CbrE + Lsp) * d := by ring
  have hsh_pos_bd : ∀ k : ℕ, |sh (k + 1)| ≤ P.Cs * (CbrE + Lsp) * d * P.θ ^ k := fun k ↦ by
    have hj : dist (φ 1 (z (k + 1))) (z ((k + 1 : ℤ) + 1)) ≤ 0 := by
      have hb := hjump_bd (k + 1)
      simp only [show ((k : ℤ) + 1) ≠ 0 by omega,
        show ((k : ℤ) + 1) ≠ -1 by omega, ↓reduceIte] at hb
      exact hb
    calc |sh (k + 1)| ≤ P.Cs * (‖v (k + 1)‖ + 0) :=
          (hsh_bd (k + 1)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) P.Cs_pos.le)
      _ ≤ P.Cs * (CbrE * P.θ ^ k * d) := by
          rw [add_zero]; exact mul_le_mul_of_nonneg_left (hv_pos_norm k) P.Cs_pos.le
      _ ≤ P.Cs * (CbrE + Lsp) * d * P.θ ^ k := by
          have h1 : 0 ≤ P.Cs * Lsp * d * P.θ ^ k :=
            mul_nonneg (mul_nonneg (mul_nonneg P.Cs_pos.le hLsp_pos.le) hd_nn)
              (pow_nonneg P.θ_pos.le k)
          nlinarith
  have hsh_m1_bd : |sh (-1)| ≤ P.Cs * (CbrE + Lsp) * d := by
    have hj : dist (φ 1 (z (-1))) (z ((-1 : ℤ) + 1)) ≤ Lsp * d := by
      have hb := hjump_bd (-1)
      simp only [show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte] at hb
      exact hb.trans ((le_max_right _ _).trans (le_mul_of_one_le_left hd_nn hLsp1))
    have hvm1 : ‖v (-1)‖ ≤ CbrE * d := by simpa using hv_neg_norm 0
    calc |sh (-1)|
        ≤ P.Cs * (‖v (-1)‖ + dist (φ 1 (z (-1))) (z ((-1 : ℤ) + 1))) := hsh_bd (-1)
      _ ≤ P.Cs * (CbrE * d + Lsp * d) :=
          mul_le_mul_of_nonneg_left (add_le_add hvm1 hj) P.Cs_pos.le
      _ = P.Cs * (CbrE + Lsp) * d := by ring
  have hsh_neg_bd : ∀ k : ℕ,
      |sh (-((k + 2 : ℕ) : ℤ))| ≤ P.Cs * (CbrE + Lsp) * d * P.θ ^ k := fun k ↦ by
    have hj : dist (φ 1 (z (-((k + 2 : ℕ) : ℤ)))) (z (-((k + 2 : ℕ) : ℤ) + 1)) ≤ 0 := by
      have hb := hjump_bd (-((k + 2 : ℕ) : ℤ))
      simp only [show -((k + 2 : ℕ) : ℤ) ≠ 0 by omega,
        show -((k + 2 : ℕ) : ℤ) ≠ -1 by omega, ↓reduceIte] at hb
      exact hb
    have hvk : ‖v (-((k + 2 : ℕ) : ℤ))‖ ≤ CbrE * P.θ ^ k * d := by
      have h1 := hv_neg_norm (k + 1)
      have h2 : P.θ ^ (k + 1) ≤ P.θ ^ k := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg P.θ_pos.le k) P.θ_lt_one.le
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCbrE_pos.le) hd_nn)
    calc |sh (-((k + 2 : ℕ) : ℤ))| ≤ P.Cs * (‖v (-((k + 2 : ℕ) : ℤ))‖ + 0) :=
          (hsh_bd _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) P.Cs_pos.le)
      _ ≤ P.Cs * (CbrE * P.θ ^ k * d) := by
          rw [add_zero]; exact mul_le_mul_of_nonneg_left hvk P.Cs_pos.le
      _ ≤ P.Cs * (CbrE + Lsp) * d * P.θ ^ k := by
          have h1 : 0 ≤ P.Cs * Lsp * d * P.θ ^ k :=
            mul_nonneg (mul_nonneg (mul_nonneg P.Cs_pos.le hLsp_pos.le) hd_nn)
              (pow_nonneg P.θ_pos.le k)
          nlinarith
  -- Convergent constant time shifts `sPos` and `sNeg`
  let A : ℝ := P.Cs * (CbrE + Lsp) * d
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg P.Cs_pos.le (add_pos hCbrE_pos hLsp_pos).le) hd_nn
  have hgeom : Summable (fun k : ℕ ↦ A * P.θ ^ k) :=
    (summable_geometric_of_lt_one P.θ_pos.le P.θ_lt_one).mul_left A
  have hsum_pos1 : Summable (fun k : ℕ ↦ sh ((k : ℤ) + 1)) :=
    Summable.of_norm_bounded hgeom fun k ↦ by simpa only [Real.norm_eq_abs] using hsh_pos_bd k
  have hsum_pos : Summable (fun n : ℕ ↦ sh (n : ℤ)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add] using hsum_pos1)
  have hsum_neg2 : Summable (fun k : ℕ ↦ sh (-((k + 2 : ℕ) : ℤ))) :=
    Summable.of_norm_bounded hgeom fun k ↦ by simpa only [Real.norm_eq_abs] using hsh_neg_bd k
  have hsum_neg : Summable (fun k : ℕ ↦ sh (-((k + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mp (by simpa [add_assoc] using hsum_neg2)
  let sPos : ℝ := ∑' n : ℕ, sh (n : ℤ)
  let sNeg : ℝ := -∑' k : ℕ, sh (-((k + 1 : ℕ) : ℤ))
  have hsPos_bd : |sPos| ≤ Cbshift * d := by
    have hsplit : sPos = sh 0 + ∑' k : ℕ, sh ((k : ℤ) + 1) := by
      have h1 := hsum_pos.tsum_eq_zero_add
      simpa only [sPos, Nat.cast_zero, Nat.cast_add, Nat.cast_one] using h1
    have htail : |∑' k : ℕ, sh ((k : ℤ) + 1)| ≤ A * (1 - P.θ)⁻¹ :=
      tsum_geom_tail_le hsum_pos1 P.θ_pos P.θ_lt_one hsh_pos_bd
    calc |sPos| ≤ |sh 0| + |∑' k : ℕ, sh ((k : ℤ) + 1)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ A + A * (1 - P.θ)⁻¹ := add_le_add hsh0_bd htail
      _ = Cbshift * d := by dsimp only [Cbshift, A]; ring
  have hsNeg_bd : |sNeg| ≤ Cbshift * d := by
    rw [show |sNeg| = |∑' k : ℕ, sh (-((k + 1 : ℕ) : ℤ))| from abs_neg _]
    have hsplit : (∑' k : ℕ, sh (-((k + 1 : ℕ) : ℤ))) =
        sh (-1) + ∑' k : ℕ, sh (-((k + 2 : ℕ) : ℤ)) := by
      have h1 := hsum_neg.tsum_eq_zero_add
      simpa only [zero_add, Nat.cast_one, add_assoc] using h1
    have htail : |∑' k : ℕ, sh (-((k + 2 : ℕ) : ℤ))| ≤ A * (1 - P.θ)⁻¹ :=
      tsum_geom_tail_le hsum_neg2 P.θ_pos P.θ_lt_one hsh_neg_bd
    calc |∑' k : ℕ, sh (-((k + 1 : ℕ) : ℤ))|
        ≤ |sh (-1)| + |∑' k : ℕ, sh (-((k + 2 : ℕ) : ℤ))| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ A + A * (1 - P.θ)⁻¹ := add_le_add hsh_m1_bd htail
      _ = Cbshift * d := by dsimp only [Cbshift, A]; ring
  -- Forward and backward orbit times
  have hφ_pos : ∀ k : ℕ, φ (∑ j ∈ Finset.range k, dt (j : ℤ)) (flowBracket P a p x y) =
      flowBox h 𝒜 (aSeq k) (z k) (v k) := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, h.1.zero_apply, Nat.cast_zero, hw_eq]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_comm, h.1.add_apply, ih, ← hstep_orb (k : ℤ),
        Nat.cast_succ]
  have hφ_neg : ∀ k : ℕ,
      φ (-∑ j ∈ Finset.range k, dt (-((j + 1 : ℕ) : ℤ))) (flowBracket P a p x y) =
      flowBox h 𝒜 (aSeq (-(k : ℤ))) (z (-(k : ℤ))) (v (-(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero, h.1.zero_apply, Nat.cast_zero,
        hw_eq]
    | succ k ih =>
      rw [Finset.sum_range_succ, neg_add, add_comm, h.1.add_apply, ih]
      have h1 := hstep_orb (-((k + 1 : ℕ) : ℤ))
      have heq : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      rw [heq] at h1
      have h2 := congrArg (φ (-dt (-((k + 1 : ℕ) : ℤ)))) h1
      rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at h2
      exact h2
  let M0 : ℝ := Ltm * Cbshift + Cbr + 1
  have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity [hLtm_pos, hCbshift_pos, hCbr_pos]
  have hA_le : A * (1 - P.θ)⁻¹ ≤ Cbshift * d := by
    dsimp only [A, Cbshift]
    have hnn : 0 ≤ P.Cs * (CbrE + Lsp) * d := hA_nn
    nlinarith
  have hdist_zero : ∀ s : ℝ, |s| ≤ Cbshift * d → ∀ q : M, dist p q ≤ d →
      dist (φ s (flowBracket P a p x y)) q ≤ M0 * d := fun s hs q hq ↦ by
    have h1 : dist (φ s (flowBracket P a p x y)) (flowBracket P a p x y) ≤ Ltm * |s| := by
      simpa only [h.1.zero_apply, sub_zero] using hLipTm _ hw_Λ s 0
    have htri1 := dist_triangle (φ s (flowBracket P a p x y)) (flowBracket P a p x y) q
    have htri2 := dist_triangle (flowBracket P a p x y) p q
    dsimp only [M0]
    nlinarith [hLtm_pos, hw_dist]
  -- Forward asymptotic bound for all `t ≥ 0`
  have hasymp_pos : ∀ t : ℝ, 0 ≤ t →
      dist (φ (t + sPos) (flowBracket P a p x y)) (φ t x) ≤ Cbexp * P.θ ^ ⌊t⌋₊ * d := by
    have h0 : dist (φ sPos (flowBracket P a p x y)) x ≤ M0 * d :=
      hdist_zero sPos hsPos_bd x (by rw [dist_comm]; exact le_max_left _ _)
    have hsucc : ∀ m : ℕ,
        dist (φ (1 * ((m + 1 : ℕ) : ℝ) + sPos) (flowBracket P a p x y))
          (φ (1 * ((m + 1 : ℕ) : ℝ)) x) ≤ M0 * P.θ ^ m * d := by
      intro m
      rw [one_mul]
      let k : ℕ := m + 1
      have hzk : z (k : ℤ) = φ (k : ℝ) x := by
        simp only [z, bracketOrbit, show (0 : ℤ) < (k : ℤ) by omega, ↓reduceIte,
          Int.cast_natCast]
      let σk : ℝ := ∑ j ∈ Finset.range k, dt (j : ℤ)
      have hdiff_σ : ((k : ℝ) + sPos) - σk = ∑' j : ℕ, sh ((j + k : ℕ) : ℤ) := by
        have hsum_dt : σk = (k : ℝ) + ∑ j ∈ Finset.range k, sh (j : ℤ) := by
          simp only [σk, dt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
        have htail := hsum_pos.sum_add_tsum_nat_add k
        dsimp only [sPos]; rw [hsum_dt]; linarith
      have htail_bd : |((k : ℝ) + sPos) - σk| ≤ A * (1 - P.θ)⁻¹ * P.θ ^ m := by
        rw [hdiff_σ]
        have h1 := tsum_geom_tail_le (f := fun j : ℕ ↦ sh ((j + k : ℕ) : ℤ))
          (B := A * P.θ ^ m) ((summable_nat_add_iff k).mpr hsum_pos) P.θ_pos P.θ_lt_one
          (fun j ↦ by
            rw [show ((j + k : ℕ) : ℤ) = (((j + m : ℕ) : ℤ) + 1) by omega]
            have hb := hsh_pos_bd (j + m)
            rw [pow_add, mul_comm (P.θ ^ j) (P.θ ^ m)] at hb
            dsimp only [A]; linarith)
        linarith [show (A * P.θ ^ m) * (1 - P.θ)⁻¹ = A * (1 - P.θ)⁻¹ * P.θ ^ m by ring]
      have hvk_d :
          dist (φ σk (flowBracket P a p x y)) (φ (k : ℝ) x) ≤ Cbr * P.θ ^ m * d := by
        rw [hφ_pos k, ← hzk]
        have h2 : ‖v (k : ℤ)‖ ≤ CbrE * P.θ ^ m * d := by
          simpa [k, Nat.cast_add] using hv_pos_norm m
        calc dist (flowBox h 𝒜 (aSeq k) (z k) (v k)) (z k)
            ≤ 𝒜.CNorm * ‖v k‖ := hdist_vn (k : ℤ)
          _ ≤ 𝒜.CNorm * (CbrE * P.θ ^ m * d) := mul_le_mul_of_nonneg_left h2 hCNorm_pos.le
          _ = Cbr * P.θ ^ m * d := by dsimp only [Cbr]; ring
      have htri := dist_triangle (φ ((k : ℝ) + sPos) (flowBracket P a p x y))
        (φ σk (flowBracket P a p x y)) (φ (k : ℝ) x)
      have htl := hLipTm (flowBracket P a p x y) hw_Λ ((k : ℝ) + sPos) σk
      have hnn : 0 ≤ P.θ ^ m * d := mul_nonneg (pow_nonneg P.θ_pos.le m) hd_nn
      have h1 : Ltm * |((k : ℝ) + sPos) - σk| ≤ Ltm * (Cbshift * d * P.θ ^ m) := by
        have h2 : A * (1 - P.θ)⁻¹ * P.θ ^ m ≤ Cbshift * d * P.θ ^ m :=
          mul_le_mul_of_nonneg_right hA_le (pow_nonneg P.θ_pos.le m)
        exact mul_le_mul_of_nonneg_left (htail_bd.trans h2) hLtm_pos.le
      have hM0_eq : M0 * P.θ ^ m * d =
          Ltm * (Cbshift * d * P.θ ^ m) + Cbr * P.θ ^ m * d + P.θ ^ m * d := by
        dsimp only [M0]; ring
      linarith
    intro t ht
    simpa only [one_mul, Cbexp, M0] using
      bracket_interp_exp h hLsp_pos P.θ_pos P.θ_lt_one hM0_nn hd_nn (Or.inl rfl)
        hw_Λ hx hLipSp h0 hsucc t ht
  -- Backward asymptotic bound for all `t ≥ 0`
  have hasymp_neg : ∀ t : ℝ, 0 ≤ t →
      dist (φ (-t + sNeg) (flowBracket P a p x y)) (φ (-t) y) ≤
        Cbexp * P.θ ^ ⌊t⌋₊ * d := by
    have h0 : dist (φ sNeg (flowBracket P a p x y)) y ≤ M0 * d :=
      hdist_zero sNeg hsNeg_bd y (by rw [dist_comm]; exact le_max_right _ _)
    have hsucc : ∀ m : ℕ,
        dist (φ ((-1) * ((m + 1 : ℕ) : ℝ) + sNeg) (flowBracket P a p x y))
          (φ ((-1) * ((m + 1 : ℕ) : ℝ)) y) ≤ M0 * P.θ ^ m * d := by
      intro m
      rw [neg_one_mul]
      let k : ℕ := m + 1
      have hzk : z (-(k : ℤ)) = φ (-(k : ℝ)) y := by
        simp only [z, bracketOrbit, show ¬ ((0 : ℤ) < -(k : ℤ)) by omega,
          show -(k : ℤ) ≠ 0 by omega, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
      let σk : ℝ := -∑ j ∈ Finset.range k, dt (-((j + 1 : ℕ) : ℤ))
      have hdiff_σ :
          (-(k : ℝ) + sNeg) - σk = -∑' j : ℕ, sh (-((j + k + 1 : ℕ) : ℤ)) := by
        have hsum_dt :
            σk = -(k : ℝ) - ∑ j ∈ Finset.range k, sh (-((j + 1 : ℕ) : ℤ)) := by
          simp only [σk, dt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
          ring
        have htail := hsum_neg.sum_add_tsum_nat_add k
        dsimp only [sNeg]; rw [hsum_dt]; linarith
      have htail_bd : |(-(k : ℝ) + sNeg) - σk| ≤ A * (1 - P.θ)⁻¹ * P.θ ^ m := by
        rw [hdiff_σ, abs_neg]
        have h1 := tsum_geom_tail_le (f := fun j : ℕ ↦ sh (-((j + k + 1 : ℕ) : ℤ)))
          (B := A * P.θ ^ m) ((summable_nat_add_iff k).mpr hsum_neg) P.θ_pos P.θ_lt_one
          (fun j ↦ by
            rw [show -((j + k + 1 : ℕ) : ℤ) = -(((j + m) + 2 : ℕ) : ℤ) by omega]
            have hb := hsh_neg_bd (j + m)
            rw [pow_add, mul_comm (P.θ ^ j) (P.θ ^ m)] at hb
            dsimp only [A]; linarith)
        linarith [show (A * P.θ ^ m) * (1 - P.θ)⁻¹ = A * (1 - P.θ)⁻¹ * P.θ ^ m by ring]
      have hvk_d :
          dist (φ σk (flowBracket P a p x y)) (φ (-(k : ℝ)) y) ≤ Cbr * P.θ ^ m * d := by
        rw [hφ_neg k, ← hzk]
        have h2 : ‖v (-(k : ℤ))‖ ≤ CbrE * P.θ ^ m * d := hv_neg_norm m
        calc dist (flowBox h 𝒜 (aSeq (-(k : ℤ))) (z (-(k : ℤ))) (v (-(k : ℤ))))
              (z (-(k : ℤ)))
            ≤ 𝒜.CNorm * ‖v (-(k : ℤ))‖ := hdist_vn (-(k : ℤ))
          _ ≤ 𝒜.CNorm * (CbrE * P.θ ^ m * d) := mul_le_mul_of_nonneg_left h2 hCNorm_pos.le
          _ = Cbr * P.θ ^ m * d := by dsimp only [Cbr]; ring
      have htri := dist_triangle (φ (-(k : ℝ) + sNeg) (flowBracket P a p x y))
        (φ σk (flowBracket P a p x y)) (φ (-(k : ℝ)) y)
      have htl := hLipTm (flowBracket P a p x y) hw_Λ (-(k : ℝ) + sNeg) σk
      have hnn : 0 ≤ P.θ ^ m * d := mul_nonneg (pow_nonneg P.θ_pos.le m) hd_nn
      have h1 : Ltm * |(-(k : ℝ) + sNeg) - σk| ≤ Ltm * (Cbshift * d * P.θ ^ m) := by
        have h2 : A * (1 - P.θ)⁻¹ * P.θ ^ m ≤ Cbshift * d * P.θ ^ m :=
          mul_le_mul_of_nonneg_right hA_le (pow_nonneg P.θ_pos.le m)
        exact mul_le_mul_of_nonneg_left (htail_bd.trans h2) hLtm_pos.le
      have hM0_eq : M0 * P.θ ^ m * d =
          Ltm * (Cbshift * d * P.θ ^ m) + Cbr * P.θ ^ m * d + P.θ ^ m * d := by
        dsimp only [M0]; ring
      linarith
    intro t ht
    simpa only [neg_one_mul, Cbexp, M0] using
      bracket_interp_exp h hLsp_pos P.θ_pos P.θ_lt_one hM0_nn hd_nn (Or.inr rfl)
        hw_Λ hy hLipSp h0 hsucc t ht
  exact ⟨hw_Λ, hw_D, by rwa [hv0_eq], hw_dist,
    sPos, sNeg, hsPos_bd, hsNeg_bd, hasymp_pos, hasymp_neg⟩

/-- Existence of `FlowBracketParams P` for any unit-step shadowing parameter package `P`. -/
public theorem exists_flowBracket_params
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} (P : FlowShadowingParams h 𝒜 1 1) :
    Nonempty (FlowBracketParams P) := by
  obtain ⟨_, Lsp0, Ltm, _, hLsp0_pos, hLtm_pos, _, hLipSp0, hLipTm⟩ :=
    exists_flow_lipschitz h 𝒜 (T := 1) zero_le_one
  let Lsp : ℝ := max Lsp0 1
  have hLsp1 : 1 ≤ Lsp := le_max_right _ _
  have hLsp_pos : 0 < Lsp := lt_of_lt_of_le one_pos hLsp1
  have hLipSp : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Λ, ∀ y ∈ Λ,
      dist (φ t x) (φ t y) ≤ Lsp * dist x y :=
    fun t ht x hx y hy ↦ (hLipSp0 t ht x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCE_pos : 0 < P.CE := P.cE_pos.trans_le P.cE_le_CE
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have h1θ_pos : 0 < 1 - P.θ := by linarith [P.θ_lt_one]
  let δSep : ℝ := min (min (𝒜.δAt / 4)
    (𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1)))
    (𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1))
  let δT : ℝ := P.rBox / (8 * max P.BCh 1)
  let δProj : ℝ := min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))
  have hδSep_pos : 0 < δSep :=
    lt_min (lt_min (div_pos 𝒜.δAt_pos (by norm_num))
      (div_pos (mul_pos 𝒜.cDist_pos P.rBox_pos) (by positivity)))
      (div_pos (mul_pos 𝒜.cDist_pos P.ρH_pos) (by positivity))
  have hδT_pos : 0 < δT := div_pos P.rBox_pos (by positivity)
  have hδProj_pos : 0 < δProj :=
    lt_min (half_pos 𝒜.δAt_pos) (div_pos (mul_pos 𝒜.cDist_pos P.rBox_pos) (by positivity))
  let C0 : ℝ := P.CE * (2 * P.BCh / 𝒜.cDist) * Lsp
  let CbrE : ℝ := C0 / (P.cE * (1 - P.θ))
  let Cbr : ℝ := 𝒜.CNorm * CbrE
  let Cbshift : ℝ := P.Cs * (CbrE + Lsp) * (1 + (1 - P.θ)⁻¹)
  let Cbexp : ℝ := (Lsp / P.θ) * (Ltm * Cbshift + Cbr + 1)
  have hC0_pos : 0 < C0 := by
    dsimp only [C0]; positivity [hCE_pos, P.BCh_pos, 𝒜.cDist_pos, hLsp_pos]
  have hCbrE_pos : 0 < CbrE := div_pos hC0_pos (mul_pos P.cE_pos h1θ_pos)
  have hCbr_pos : 0 < Cbr := mul_pos hCNorm_pos hCbrE_pos
  have hCbshift_pos : 0 < Cbshift :=
    mul_pos (mul_pos P.Cs_pos (add_pos hCbrE_pos hLsp_pos)) (add_pos one_pos (inv_pos.mpr h1θ_pos))
  have hCbexp_pos : 0 < Cbexp :=
    mul_pos (div_pos hLsp_pos P.θ_pos) (by positivity [hLtm_pos, hCbshift_pos, hCbr_pos])
  let ρBr : ℝ := min (min (P.δSh / (2 * Lsp)) (δProj / (4 * Lsp)))
    (min (min (min (δT / 8) (1 / 8) / Cbshift)
      (min (δSep / (8 * Lsp * Cbexp)) (δSep / (8 * (1 + Cbr)))))
      (min (min (δT / 8) (P.rBox / 8) / (2 * P.BCh / 𝒜.cDist))
        (δSep / (8 * (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist)))))
  have hρBr_pos : 0 < ρBr :=
    lt_min (lt_min (div_pos P.δSh_pos (by positivity)) (div_pos hδProj_pos (by positivity)))
      (lt_min (lt_min (div_pos (lt_min (div_pos hδT_pos (by norm_num)) (by norm_num)) hCbshift_pos)
        (lt_min (div_pos hδSep_pos (by positivity)) (div_pos hδSep_pos (by positivity))))
        (lt_min (div_pos (lt_min (div_pos hδT_pos (by norm_num))
            (div_pos P.rBox_pos (by norm_num)))
          (by positivity [P.BCh_pos, 𝒜.cDist_pos]))
          (div_pos hδSep_pos (by positivity [hCNorm_pos, P.BCh_pos, 𝒜.cDist_pos]))))
  let Mhol : ℝ := 2 * Lsp * (Cbr + 1) + 1
  have hMhol_pos : 0 < Mhol := by dsimp only [Mhol]; positivity [hLsp_pos, hCbr_pos]
  let ρBrInner : ℝ := min (min ρBr (ρBr / Cbr))
    (min (min (δProj / 2) (ρBr / 2) / Mhol)
      (min (min (δT / 8) (1 / 8) / ((2 * P.BCh / 𝒜.cDist) * Mhol))
        (δSep / (8 * Lsp * Cbexp))))
  have hρBrInner_pos : 0 < ρBrInner :=
    lt_min (lt_min hρBr_pos (div_pos hρBr_pos hCbr_pos))
      (lt_min (div_pos (lt_min (half_pos hδProj_pos) (half_pos hρBr_pos)) hMhol_pos)
        (lt_min (div_pos (lt_min (div_pos hδT_pos (by norm_num)) (by norm_num))
          (mul_pos (div_pos (mul_pos two_pos P.BCh_pos) 𝒜.cDist_pos) hMhol_pos))
          (div_pos hδSep_pos (by positivity))))
  let τBr : ℝ := min (min (δT / 8) (1 / 8)) (ρBr / (2 * Ltm))
  have hτBr_pos : 0 < τBr :=
    lt_min (lt_min (div_pos hδT_pos (by norm_num)) (by norm_num))
      (div_pos hρBr_pos (by positivity))
  have hρBr_raw : ρBr ≤ min (P.δSh / (2 * Lsp)) (δProj / (2 * Lsp)) := by
    refine le_min ((min_le_left _ _).trans (min_le_left _ _)) ?_
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans
      (div_le_div_of_nonneg_left hδProj_pos.le (by positivity) (by linarith))
  refine ⟨{
    Lsp := Lsp, Ltm := Ltm, δSep := δSep, δT := δT, δProj := δProj
    CbrE := CbrE, Cbr := Cbr, Cbshift := Cbshift, Cbexp := Cbexp
    ρBr := ρBr, ρBrInner := ρBrInner, τBr := τBr
    Lsp_pos := hLsp_pos, Lsp_ge_one := hLsp1, Ltm_pos := hLtm_pos
    δSep_eq := rfl, δT_eq := rfl, δProj_eq := rfl
    δSep_pos := hδSep_pos, δT_pos := hδT_pos, δProj_pos := hδProj_pos
    CbrE_pos := hCbrE_pos, Cbr_pos := hCbr_pos, Cbshift_pos := hCbshift_pos, Cbexp_pos := hCbexp_pos
    ρBr_pos := hρBr_pos, ρBrInner_pos := hρBrInner_pos
    ρBrInner_le := (min_le_left _ _).trans (min_le_left _ _)
    τBr_pos := hτBr_pos
    ρBr_δProj := ((min_le_left _ _).trans (min_le_right _ _)).trans
      (div_le_div_of_nonneg_left hδProj_pos.le (by norm_num) (by linarith))
    ρBr_shift := by
      have h1 : ρBr ≤ min (δT / 8) (1 / 8) / Cbshift :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      exact (le_div_iff₀' hCbshift_pos).mp h1
    ρBr_exp := by
      have h1 : ρBr ≤ δSep / (8 * Lsp * Cbexp) :=
        (min_le_right _ _).trans ((min_le_left _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := (le_div_iff₀ (by positivity)).mp h1
      linarith
    ρBr_dist := by
      have h1 : ρBr ≤ δSep / (8 * (1 + Cbr)) :=
        (min_le_right _ _).trans ((min_le_left _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 := (le_div_iff₀ (by positivity)).mp h1
      linarith
    ρBr_projTime := by
      have h1 : ρBr ≤ min (δT / 8) (P.rBox / 8) / (2 * P.BCh / 𝒜.cDist) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (le_div_iff₀' (by positivity [P.BCh_pos, 𝒜.cDist_pos])).mp h1
    ρBr_projDist := by
      have h1 : ρBr ≤ δSep / (8 * (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (by positivity [hCNorm_pos, P.BCh_pos, 𝒜.cDist_pos])).mp h1
      linarith
    ρBrInner_br := (le_div_iff₀' hCbr_pos).mp ((min_le_left _ _).trans (min_le_right _ _))
    ρBrInner_hol := (le_div_iff₀' hMhol_pos).mp ((min_le_right _ _).trans (min_le_left _ _))
    ρBrInner_holTime := by
      have h1 : ρBrInner ≤ min (δT / 8) (1 / 8) / ((2 * P.BCh / 𝒜.cDist) * Mhol) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hpos : 0 < (2 * P.BCh / 𝒜.cDist) * Mhol :=
        mul_pos (div_pos (mul_pos two_pos P.BCh_pos) 𝒜.cDist_pos) hMhol_pos
      simpa [Mhol, mul_assoc] using (le_div_iff₀' hpos).mp h1
    ρBrInner_holDist := by
      have h1 : ρBrInner ≤ δSep / (8 * Lsp * Cbexp) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (by positivity)).mp h1
      linarith
    τBr_shift := min_le_left _ _
    τBr_move := by
      have h1 : τBr ≤ ρBr / (2 * Ltm) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity)).mp h1
      linarith
    flow_space_lip := hLipSp
    flow_time_lip := hLipTm
    bracket_mem := fun hp ha hx hy hxp hyp ↦ by
      have hc := bracket_core_estimates P hLsp1 hLtm_pos hLipSp hLipTm hp ha hx hy
        (hxp.trans hρBr_raw) (hyp.trans hρBr_raw)
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    bracket_asymp := fun hp ha hx hy hxp hyp ↦ by
      have hc := bracket_core_estimates P hLsp1 hLtm_pos hLipSp hLipTm hp ha hx hy
        (hxp.trans hρBr_raw) (hyp.trans hρBr_raw)
      exact hc.2.2.2.2
  }⟩

end BuildFlowBracketParams

end Dynamics
