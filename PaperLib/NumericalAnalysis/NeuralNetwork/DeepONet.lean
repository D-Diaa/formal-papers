module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Sigmoidal Universal Approximation for Functions, Functionals, and Operators

Universal approximation theory (under standard Lean axioms) for sigmoidal neural networks,
sigmoidal functionals, and DeepONet operators:
- Activation predicates `IsSigmoidal` / `IsBoundedSigmoidal` and concrete activations
  (`Real.sigmoid`, rescaled `Real.tanh`, rescaled `Real.arctan`).
- Architectures `SigmoidalNet`, `SigmoidalFunctional`, and `DeepONet` (`ofProductFamily`, `evalLp`).
- 1D and multi-D Cybenko density (`exists_sigmoidalNet_one_approx_Icc`,
  `topologicalClosure_span_sigmoidal_eq_top`, `exists_sigmoidalNet_approx_compact`).
- Chen–Chen theorems (`chenChen_function_approx`, `chenChen_functional_approx`,
  `chenChen_operator_approx_continuous`, `chenChen_operator_approx_lp`, and `C^∞` mollification
  density `exists_contDiff_hasCompactSupport_lp_dist_lt`).
- Positive (`Real.sigmoid`) and negative (`fun _ ↦ 0`) witnesses.

## Main declarations

- `NeuralNetwork.IsSigmoidal`, `NeuralNetwork.IsBoundedSigmoidal`,
  `NeuralNetwork.IsSigmoidal.isBoundedSigmoidal`, `NeuralNetwork.isSigmoidal_sigmoid`,
  `NeuralNetwork.isSigmoidal_tanh_rescaled`, `NeuralNetwork.isSigmoidal_arctan_rescaled`.
- `NeuralNetwork.SigmoidalNet`, `NeuralNetwork.SigmoidalFunctional`, `NeuralNetwork.DeepONet`,
  `NeuralNetwork.DeepONet.ofProductFamily`, `NeuralNetwork.DeepONet.evalLp`.
- `NeuralNetwork.exists_sigmoidalNet_one_approx_Icc`, `NeuralNetwork.sigmoidalSpan`,
  `NeuralNetwork.topologicalClosure_span_sigmoidal_eq_top`,
  `NeuralNetwork.exists_sigmoidalNet_approx_compact`.
- `NeuralNetwork.chenChen_function_approx`, `NeuralNetwork.chenChen_functional_approx`,
  `NeuralNetwork.exists_contDiff_hasCompactSupport_lp_dist_lt`,
  `NeuralNetwork.chenChen_operator_approx_continuous`, `NeuralNetwork.chenChen_operator_approx_lp`.
- `NeuralNetwork.isBoundedSigmoidal_sigmoid`,
  `NeuralNetwork.topologicalClosure_span_sigmoid_unitInterval_eq_top`,
  `NeuralNetwork.not_isBoundedSigmoidal_const_zero`,
  `NeuralNetwork.topologicalClosure_span_const_zero_ne_top`,
  `NeuralNetwork.exists_not_approx_const_zero`.
-/

open scoped BigOperators Convolution ENNReal InnerProductSpace NNReal Topology
open Filter MeasureTheory

namespace NeuralNetwork
/-! ### Elementary Analytic Helpers -/

section Helpers
private lemma mul_div_add_one_lt {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    a * (ε / (a + 1)) < ε :=
  (mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))).trans_eq
    (mul_div_cancel₀ ε (by linarith))

private lemma tendsto_atTop_abs_sub_lt {σ : ℝ → ℝ} (h : Tendsto σ atTop (𝓝 1))
    {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, ∀ u, R ≤ u → |σ u - 1| < η := by
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp h η hη
  exact ⟨R, fun u hu ↦ by simpa [Real.dist_eq] using hR u hu⟩

private lemma tendsto_atBot_abs_lt {σ : ℝ → ℝ} (h : Tendsto σ atBot (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, ∀ u, u ≤ R → |σ u| < η := by
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (h.comp tendsto_neg_atTop_atBot) η hη
  exact ⟨-R, fun u hu ↦ by simpa [Function.comp_apply, Real.dist_eq] using hR (-u) (by linarith)⟩

private lemma norm_sum_smul_sub_lt_of_convex {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (ψ : ι → ℝ) (hψ_nn : ∀ r ∈ s, 0 ≤ ψ r)
    (hψ_sum : ∑ r ∈ s, ψ r = 1) (a : ι → E) (b : E) (ε : ℝ)
    (hnear : ∀ r ∈ s, 0 < ψ r → ‖a r - b‖ < ε) : ‖∑ r ∈ s, ψ r • a r - b‖ < ε := by
  have hr₀_ex : ∃ r₀ ∈ s, 0 < ψ r₀ := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_eq_zero fun r hr ↦ le_antisymm (hnone r hr) (hψ_nn r hr)]
  obtain ⟨r₀, hr₀s, hr₀⟩ := hr₀_ex
  rw [show b = ∑ r ∈ s, ψ r • b by rw [← Finset.sum_smul, hψ_sum, one_smul],
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc ∑ r ∈ s, ‖ψ r • a r - ψ r • b‖
      < ∑ r ∈ s, ψ r * ε := Finset.sum_lt_sum (fun r hr ↦ by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn r hr)]
          by_cases hpos : 0 < ψ r
          · exact mul_le_mul_of_nonneg_left (hnear r hr hpos).le (hψ_nn r hr)
          · simp [le_antisymm (not_lt.mp hpos) (hψ_nn r hr)])
        ⟨r₀, hr₀s, by rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn r₀ hr₀s)]
                      exact mul_lt_mul_of_pos_left (hnear r₀ hr₀s hr₀) hr₀⟩
    _ = ε := by rw [← Finset.sum_mul, hψ_sum, one_mul]

private lemma abs_sum_mul_sub_lt_of_convex {ι : Type*} (s : Finset ι) (ψ : ι → ℝ)
    (hψ_nn : ∀ r ∈ s, 0 ≤ ψ r) (hψ_sum : ∑ r ∈ s, ψ r = 1) (a : ι → ℝ) (b ε : ℝ)
    (hnear : ∀ r ∈ s, 0 < ψ r → |a r - b| < ε) : |∑ r ∈ s, ψ r * a r - b| < ε := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    norm_sum_smul_sub_lt_of_convex s ψ hψ_nn hψ_sum a b ε hnear

private lemma exists_finset_ball_cover {α : Type*} [PseudoMetricSpace α]
    {K : Set α} (hK : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (_ : 0 < R) (x : Fin R → K), ∀ y ∈ K, ∃ r : Fin R, dist y (x r).1 < δ := by
  obtain ⟨T, hTK, hTfin, hTcov⟩ := finite_cover_balls_of_compact hK hδ
  let S : Finset α := hTfin.toFinset
  have hSne : S.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hKne; have hy₀' := hTcov hy₀
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hy₀'
    obtain ⟨z, hzT, _⟩ := hy₀'; exact ⟨z, hTfin.mem_toFinset.mpr hzT⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, Finset.card_pos.mpr hSne, fun r ↦ ⟨(e r).1, hTK (hTfin.mem_toFinset.mp (e r).2)⟩,
    fun y hy ↦ ?_⟩
  have hy' := hTcov hy; simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hy'
  obtain ⟨z, hzT, hdist⟩ := hy'; exact ⟨e.symm ⟨z, hTfin.mem_toFinset.mpr hzT⟩, by simpa [e]⟩

private lemma uniformContinuousOn_of_continuousOn_compact_metric {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {K : Set α} (hK : IsCompact K)
    {f : α → β} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < η → dist (f x) (f y) < ε :=
  Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf) ε hε

private lemma volume_lt_top_of_isBounded {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) : volume Ω < ⊤ := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  exact (measure_mono hR).trans_lt measure_closedBall_lt_top
end Helpers
end NeuralNetwork

@[expose] public section

namespace NeuralNetwork

/-! ### Sigmoidal Activation Predicates and Concrete Activations -/

section SigmoidalPredicates
/-- A scalar activation `σ : ℝ → ℝ` is *sigmoidal* if it is strictly monotone, everywhere
differentiable, tends to `1` at `+∞`, and tends to `0` at `-∞`. -/
def IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  StrictMono σ ∧ Differentiable ℝ σ ∧ Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0)

theorem isSigmoidal_def (σ : ℝ → ℝ) : IsSigmoidal σ ↔
    StrictMono σ ∧ Differentiable ℝ σ ∧ Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0) := Iff.rfl

theorem isSigmoidal_iff (σ : ℝ → ℝ) : IsSigmoidal σ ↔
    StrictMono σ ∧ Differentiable ℝ σ ∧ Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0) := Iff.rfl

theorem IsSigmoidal.strictMono {σ : ℝ → ℝ} (h : IsSigmoidal σ) : StrictMono σ := h.1

theorem IsSigmoidal.differentiable {σ : ℝ → ℝ} (h : IsSigmoidal σ) : Differentiable ℝ σ := h.2.1

theorem IsSigmoidal.continuous {σ : ℝ → ℝ} (h : IsSigmoidal σ) : Continuous σ :=
  h.differentiable.continuous

theorem IsSigmoidal.tendsto_atTop {σ : ℝ → ℝ} (h : IsSigmoidal σ) : Tendsto σ atTop (𝓝 1) := h.2.2.1

theorem IsSigmoidal.tendsto_atBot {σ : ℝ → ℝ} (h : IsSigmoidal σ) : Tendsto σ atBot (𝓝 0) := h.2.2.2

/-- A scalar activation `σ : ℝ → ℝ` is *bounded sigmoidal* if it is continuous, bounded above and
below on `ℝ`, tends to `1` at `+∞`, and tends to `0` at `-∞`. -/
def IsBoundedSigmoidal (σ : ℝ → ℝ) : Prop :=
  Continuous σ ∧ BddAbove (Set.range σ) ∧ BddBelow (Set.range σ) ∧
    Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0)

theorem isBoundedSigmoidal_def (σ : ℝ → ℝ) : IsBoundedSigmoidal σ ↔
    Continuous σ ∧ BddAbove (Set.range σ) ∧ BddBelow (Set.range σ) ∧
      Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0) := Iff.rfl

theorem isBoundedSigmoidal_iff (σ : ℝ → ℝ) : IsBoundedSigmoidal σ ↔
    Continuous σ ∧ BddAbove (Set.range σ) ∧ BddBelow (Set.range σ) ∧
      Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0) := Iff.rfl

theorem IsBoundedSigmoidal.continuous {σ : ℝ → ℝ} (h : IsBoundedSigmoidal σ) : Continuous σ := h.1

theorem IsBoundedSigmoidal.bddAbove {σ : ℝ → ℝ} (h : IsBoundedSigmoidal σ) :
    BddAbove (Set.range σ) := h.2.1

theorem IsBoundedSigmoidal.bddBelow {σ : ℝ → ℝ} (h : IsBoundedSigmoidal σ) :
    BddBelow (Set.range σ) := h.2.2.1

theorem IsBoundedSigmoidal.tendsto_atTop {σ : ℝ → ℝ} (h : IsBoundedSigmoidal σ) :
    Tendsto σ atTop (𝓝 1) := h.2.2.2.1

theorem IsBoundedSigmoidal.tendsto_atBot {σ : ℝ → ℝ} (h : IsBoundedSigmoidal σ) :
    Tendsto σ atBot (𝓝 0) := h.2.2.2.2

/-- Every bounded sigmoidal activation admits a uniform bound `1 ≤ B` with `|σ u| ≤ B`. -/
theorem IsBoundedSigmoidal.exists_abs_le {σ : ℝ → ℝ} (h : IsBoundedSigmoidal σ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u : ℝ, |σ u| ≤ B := by
  obtain ⟨M₁, hM₁⟩ := h.bddAbove; obtain ⟨M₀, hM₀⟩ := h.bddBelow
  refine ⟨max 1 (max |M₁| |M₀|), le_max_left _ _, fun u ↦ ?_⟩
  have hle := hM₁ (Set.mem_range_self u); have hge := hM₀ (Set.mem_range_self u)
  have hhi : |M₁| ≤ max 1 (max |M₁| |M₀|) := le_trans (le_max_left |M₁| |M₀|) (le_max_right 1 _)
  have hlo : |M₀| ≤ max 1 (max |M₁| |M₀|) := le_trans (le_max_right |M₁| |M₀|) (le_max_right 1 _)
  rw [abs_le]; exact ⟨by linarith [neg_le_abs M₀], le_trans hle (le_trans (le_abs_self M₁) hhi)⟩

/-- Every sigmoidal activation is bounded sigmoidal, with values in `[0, 1]`. -/
theorem IsSigmoidal.isBoundedSigmoidal {σ : ℝ → ℝ} (h : IsSigmoidal σ) : IsBoundedSigmoidal σ :=
  ⟨h.continuous, ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ h.strictMono.monotone.ge_of_tendsto h.tendsto_atTop x⟩,
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ h.strictMono.monotone.le_of_tendsto h.tendsto_atBot x⟩,
    h.tendsto_atTop, h.tendsto_atBot⟩

/-- The standard logistic sigmoid `Real.sigmoid` is sigmoidal. -/
theorem isSigmoidal_sigmoid : IsSigmoidal Real.sigmoid :=
  ⟨Real.sigmoid_strictMono, differentiable_sigmoid,
    Real.tendsto_sigmoid_atTop, Real.tendsto_sigmoid_atBot⟩

private lemma tanh_rescaled_eq_sigmoid (t : ℝ) :
    (Real.tanh t + 1) / 2 = Real.sigmoid (2 * t) := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have hexp_pos : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos t) (Real.exp_pos (-t))
  have hden : 1 + Real.exp (-(2 * t)) ≠ 0 := by positivity
  rw [show -(2 * t) = -t + -t by ring, Real.exp_add]
  field_simp [hexp_pos.ne', hden]
  have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [h1]

/-- The rescaled hyperbolic tangent `t ↦ (Real.tanh t + 1) / 2` is sigmoidal. -/
theorem isSigmoidal_tanh_rescaled : IsSigmoidal (fun t ↦ (Real.tanh t + 1) / 2) := by
  rw [show (fun t ↦ (Real.tanh t + 1) / 2) = fun t ↦ Real.sigmoid (2 * t) from
    funext tanh_rescaled_eq_sigmoid]
  exact ⟨Real.sigmoid_strictMono.comp (strictMono_mul_left_of_pos two_pos),
    differentiable_sigmoid.comp ((differentiable_const (2 : ℝ)).mul differentiable_id),
    Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atTop two_pos),
    Real.tendsto_sigmoid_atBot.comp (tendsto_id.const_mul_atBot two_pos)⟩

/-- The rescaled arctangent `t ↦ Real.arctan t / Real.pi + 1 / 2` is sigmoidal. -/
theorem isSigmoidal_arctan_rescaled : IsSigmoidal (fun t ↦ Real.arctan t / Real.pi + 1 / 2) := by
  refine ⟨fun _ _ hab ↦ by
      linarith [div_lt_div_of_pos_right (Real.arctan_strictMono hab) Real.pi_pos],
    (Real.differentiable_arctan.div_const Real.pi).add_const (1 / 2), ?_, ?_⟩
  · convert ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const
      Real.pi).add_const (1 / 2); field_simp [Real.pi_ne_zero]; ring
  · convert ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const
      Real.pi).add_const (1 / 2); field_simp [Real.pi_ne_zero]; ring
end SigmoidalPredicates

/-! ### Architectural Structures: SigmoidalNet, SigmoidalFunctional, and DeepONet -/

section Architectures
/-- Single-hidden-layer feedforward network on `EuclideanSpace ℝ (Fin n)` with `N_j` neurons. -/
@[ext] structure SigmoidalNet (n N_j : ℕ) where
  /-- Outer linear readout weights `c ∈ ℝ^{N_j}`. -/
  c : Fin N_j → ℝ
  /-- Hidden-layer weight vectors `w_j ∈ ℝ^n`. -/
  w : Fin N_j → EuclideanSpace ℝ (Fin n)
  /-- Hidden-layer biases `ζ ∈ ℝ^{N_j}`. -/
  ζ : Fin N_j → ℝ

namespace SigmoidalNet
/-- Number of scalar parameters `N_j * (n + 2)` of a `SigmoidalNet n N_j`. -/
def paramCount {n N_j : ℕ} (_ : SigmoidalNet n N_j) : ℕ := N_j * (n + 2)

theorem paramCount_def {n N_j : ℕ} (net : SigmoidalNet n N_j) :
    net.paramCount = N_j * (n + 2) := rfl

@[simp, grind =] theorem paramCount_eq {n N_j : ℕ} (net : SigmoidalNet n N_j) :
    net.paramCount = N_j * (n + 2) := rfl

/-- Evaluation of a `SigmoidalNet` at `t : EuclideanSpace ℝ (Fin n)` with activation `σ`. -/
noncomputable def eval {n N_j : ℕ} (net : SigmoidalNet n N_j) (σ : ℝ → ℝ)
    (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin N_j, net.c j * σ (⟪net.w j, t⟫_ℝ + net.ζ j)

theorem eval_def {n N_j : ℕ} (net : SigmoidalNet n N_j) (σ : ℝ → ℝ) :
    net.eval σ = fun t ↦ ∑ j : Fin N_j, net.c j * σ (⟪net.w j, t⟫_ℝ + net.ζ j) := rfl

@[simp, grind =] theorem eval_apply {n N_j : ℕ} (net : SigmoidalNet n N_j) (σ : ℝ → ℝ)
    (t : EuclideanSpace ℝ (Fin n)) :
    net.eval σ t = ∑ j : Fin N_j, net.c j * σ (⟪net.w j, t⟫_ℝ + net.ζ j) := rfl

/-- Continuity of `net.eval σ` when `σ` is continuous. -/
theorem continuous_eval {n N_j : ℕ} (net : SigmoidalNet n N_j) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (net.eval σ) := by unfold eval; fun_prop

/-- Restriction of `net.eval σ` to `K : Set (EuclideanSpace ℝ (Fin n))` as `C(K, ℝ)`. -/
noncomputable def toContinuousMapOn {n N_j : ℕ} (net : SigmoidalNet n N_j)
    (K : Set (EuclideanSpace ℝ (Fin n))) {σ : ℝ → ℝ} (hσ : Continuous σ) : C(K, ℝ) :=
  ⟨fun t ↦ net.eval σ t.1, (net.continuous_eval hσ).comp continuous_subtype_val⟩

theorem toContinuousMapOn_def {n N_j : ℕ} (net : SigmoidalNet n N_j)
    (K : Set (EuclideanSpace ℝ (Fin n))) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    (net.toContinuousMapOn K hσ : K → ℝ) = fun t ↦ net.eval σ t.1 := rfl

@[simp, grind =] theorem toContinuousMapOn_apply {n N_j : ℕ} (net : SigmoidalNet n N_j)
    (K : Set (EuclideanSpace ℝ (Fin n))) {σ : ℝ → ℝ} (hσ : Continuous σ) (t : K) :
    net.toContinuousMapOn K hσ t = net.eval σ t.1 := rfl

/-- Concatenate two `SigmoidalNet`s of widths `N₁` and `N₂` into a sum network of width
`N₁ + N₂`. -/
def add {n N₁ N₂ : ℕ} (net₁ : SigmoidalNet n N₁) (net₂ : SigmoidalNet n N₂) :
    SigmoidalNet n (N₁ + N₂) where
  c := Fin.addCases net₁.c net₂.c; w := Fin.addCases net₁.w net₂.w; ζ := Fin.addCases net₁.ζ net₂.ζ

@[grind =] theorem eval_add {n N₁ N₂ : ℕ} (net₁ : SigmoidalNet n N₁)
    (net₂ : SigmoidalNet n N₂) (σ : ℝ → ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    (net₁.add net₂).eval σ t = net₁.eval σ t + net₂.eval σ t := by
  simp [eval, add, Fin.sum_univ_add]
end SigmoidalNet

/-- Single-hidden-layer sigmoidal functional on `E → ℝ` sampling at `N_l` sensors with `N_k`
hidden neurons. -/
@[ext] structure SigmoidalFunctional (E : Type*) (N_k N_l : ℕ) where
  /-- Outer readout weights `C ∈ ℝ^{N_k}`. -/
  C : Fin N_k → ℝ
  /-- Branch weights `w ∈ ℝ^{N_k × N_l}`. -/
  w : Fin N_k → Fin N_l → ℝ
  /-- Hidden-layer biases `θ ∈ ℝ^{N_k}`. -/
  θ : Fin N_k → ℝ
  /-- Sensor locations `s : Fin N_l → E`. -/
  s : Fin N_l → E

namespace SigmoidalFunctional
/-- Number of scalar weight/bias parameters `N_k * (N_l + 2)` of a `SigmoidalFunctional`. -/
def paramCount {E : Type*} {N_k N_l : ℕ} (_ : SigmoidalFunctional E N_k N_l) : ℕ :=
  N_k * (N_l + 2)

theorem paramCount_def {E : Type*} {N_k N_l : ℕ} (G : SigmoidalFunctional E N_k N_l) :
    G.paramCount = N_k * (N_l + 2) := rfl

@[simp, grind =] theorem paramCount_eq {E : Type*} {N_k N_l : ℕ}
    (G : SigmoidalFunctional E N_k N_l) : G.paramCount = N_k * (N_l + 2) := rfl

/-- Evaluation of a `SigmoidalFunctional` at `x : E → ℝ` with activation `σ`. -/
def eval {E : Type*} {N_k N_l : ℕ} (G : SigmoidalFunctional E N_k N_l) (σ : ℝ → ℝ) (x : E → ℝ) :
    ℝ := ∑ k : Fin N_k, G.C k * σ (∑ l : Fin N_l, G.w k l * x (G.s l) + G.θ k)

theorem eval_def {E : Type*} {N_k N_l : ℕ} (G : SigmoidalFunctional E N_k N_l) (σ : ℝ → ℝ) :
    G.eval σ = fun x ↦ ∑ k : Fin N_k, G.C k * σ (∑ l : Fin N_l, G.w k l * x (G.s l) + G.θ k) :=
  rfl

@[simp, grind =] theorem eval_apply {E : Type*} {N_k N_l : ℕ}
    (G : SigmoidalFunctional E N_k N_l) (σ : ℝ → ℝ) (x : E → ℝ) :
    G.eval σ x = ∑ k : Fin N_k, G.C k * σ (∑ l : Fin N_l, G.w k l * x (G.s l) + G.θ k) := rfl

/-- Continuity of `x ↦ G.eval σ (fun e ↦ x (ι e))` on `C(K, ℝ)` when `σ` is continuous. -/
theorem continuous_eval_continuousMap {E K : Type*} [TopologicalSpace K] {N_k N_l : ℕ}
    (G : SigmoidalFunctional E N_k N_l) {σ : ℝ → ℝ} (hσ : Continuous σ) (ι : E → K) :
    Continuous (fun x : C(K, ℝ) ↦ G.eval σ (fun e ↦ x (ι e))) := by unfold eval; fun_prop
end SigmoidalFunctional

/-- Deep operator network (DeepONet) combining `N_j` branch-trunk pairs with branch width `N_k`,
`N_l` shared sensor locations in `E_X`, and `n`-dimensional Euclidean trunk inputs. -/
@[ext] structure DeepONet (E_X : Type*) (n N_j N_k N_l : ℕ) where
  /-- Outer coupling coefficients `α ∈ ℝ^{N_j × N_k}`. -/
  α : Fin N_j → Fin N_k → ℝ
  /-- Branch weights `wBranch ∈ ℝ^{N_j × N_k × N_l}`. -/
  wBranch : Fin N_j → Fin N_k → Fin N_l → ℝ
  /-- Trunk weight vectors `wTrunk_j ∈ ℝ^n`. -/
  wTrunk : Fin N_j → EuclideanSpace ℝ (Fin n)
  /-- Branch biases `θ ∈ ℝ^{N_j × N_k}`. -/
  θ : Fin N_j → Fin N_k → ℝ
  /-- Sensor locations `s : Fin N_l → E_X`. -/
  s : Fin N_l → E_X
  /-- Trunk biases `ζ ∈ ℝ^{N_j}`. -/
  ζ : Fin N_j → ℝ

namespace DeepONet
/-- Number of scalar weight/bias parameters `N_j * (N_k * (N_l + 2) + n + 1)` of a `DeepONet`. -/
def paramCount {E_X : Type*} {n N_j N_k N_l : ℕ} (_ : DeepONet E_X n N_j N_k N_l) : ℕ :=
  N_j * (N_k * (N_l + 2) + n + 1)

theorem paramCount_def {E_X : Type*} {n N_j N_k N_l : ℕ} (D : DeepONet E_X n N_j N_k N_l) :
    D.paramCount = N_j * (N_k * (N_l + 2) + n + 1) := rfl

@[simp, grind =] theorem paramCount_eq {E_X : Type*} {n N_j N_k N_l : ℕ}
    (D : DeepONet E_X n N_j N_k N_l) : D.paramCount = N_j * (N_k * (N_l + 2) + n + 1) := rfl

/-- Evaluation of a `DeepONet` at input function `x : E_X → ℝ` and query `t : ℝ^n`. -/
noncomputable def eval {E_X : Type*} {n N_j N_k N_l : ℕ} (D : DeepONet E_X n N_j N_k N_l)
    (σ : ℝ → ℝ) (x : E_X → ℝ) (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin N_j, ∑ k : Fin N_k,
    D.α j k * σ (∑ l : Fin N_l, D.wBranch j k l * x (D.s l) + D.θ j k) *
      σ (⟪D.wTrunk j, t⟫_ℝ + D.ζ j)

theorem eval_def {E_X : Type*} {n N_j N_k N_l : ℕ} (D : DeepONet E_X n N_j N_k N_l)
    (σ : ℝ → ℝ) (x : E_X → ℝ) :
    D.eval σ x = fun t ↦ ∑ j : Fin N_j, ∑ k : Fin N_k, D.α j k *
      σ (∑ l : Fin N_l, D.wBranch j k l * x (D.s l) + D.θ j k) * σ (⟪D.wTrunk j, t⟫_ℝ + D.ζ j) :=
  rfl

@[simp, grind =] theorem eval_apply {E_X : Type*} {n N_j N_k N_l : ℕ}
    (D : DeepONet E_X n N_j N_k N_l) (σ : ℝ → ℝ) (x : E_X → ℝ)
    (t : EuclideanSpace ℝ (Fin n)) :
    D.eval σ x t = ∑ j : Fin N_j, ∑ k : Fin N_k, D.α j k *
      σ (∑ l : Fin N_l, D.wBranch j k l * x (D.s l) + D.θ j k) * σ (⟪D.wTrunk j, t⟫_ℝ + D.ζ j) :=
  rfl

/-- For fixed `x : E_X → ℝ` and continuous `σ`, `t ↦ D.eval σ x t` is continuous. -/
theorem continuous_eval_snd {E_X : Type*} {n N_j N_k N_l : ℕ} (D : DeepONet E_X n N_j N_k N_l)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (x : E_X → ℝ) : Continuous (D.eval σ x) := by
  unfold eval; fun_prop

/-- Combine `M` branch functionals `f j : SigmoidalFunctional E_X (K j) (L j)` and trunk
weights/biases `(wTrunk, ζ)` into a single `DeepONet` with unified branch width
`N_k := Finset.univ.sup K` and unified sensor count `N_l := ∑ j, L j`. -/
def ofProductFamily {E_X : Type*} {n M : ℕ} {K L : Fin M → ℕ}
    (f : ∀ j : Fin M, SigmoidalFunctional E_X (K j) (L j))
    (wTrunk : Fin M → EuclideanSpace ℝ (Fin n)) (ζ : Fin M → ℝ) :
    DeepONet E_X n M (Finset.univ.sup K) (∑ j : Fin M, L j) where
  α j k := if hk : k.1 < K j then (f j).C ⟨k.1, hk⟩ else 0
  wBranch j k p := let q := finSigmaFinEquiv.symm p
    if hk : k.1 < K j then if hj : q.1 = j then (f j).w ⟨k.1, hk⟩ (hj ▸ q.2) else 0 else 0
  wTrunk := wTrunk
  θ j k := if hk : k.1 < K j then (f j).θ ⟨k.1, hk⟩ else 0
  s p := let q := finSigmaFinEquiv.symm p; (f q.1).s q.2
  ζ := ζ

private lemma ofProductFamily_inner {E_X : Type*} {n M : ℕ} {K L : Fin M → ℕ}
    (f : ∀ j : Fin M, SigmoidalFunctional E_X (K j) (L j))
    (wTrunk : Fin M → EuclideanSpace ℝ (Fin n)) (ζ : Fin M → ℝ)
    (x : E_X → ℝ) (j : Fin M) (k : Fin (Finset.univ.sup K)) (hk : k.1 < K j) :
    (∑ p : Fin (∑ i : Fin M, L i),
      (ofProductFamily f wTrunk ζ).wBranch j k p * x ((ofProductFamily f wTrunk ζ).s p)) =
      ∑ l : Fin (L j), (f j).w ⟨k.1, hk⟩ l * x ((f j).s l) := by
  classical
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [ofProductFamily]
    generalize hq : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, l⟩) = q
    have hq' : q = ⟨j, l⟩ := hq.symm.trans (finSigmaFinEquiv.symm_apply_apply _)
    subst hq'; simp [hk]
  · intro i _ hi; refine Finset.sum_eq_zero fun l _ ↦ ?_; dsimp only [ofProductFamily]
    generalize hq : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩) = q
    have hq' : q = ⟨i, l⟩ := hq.symm.trans (finSigmaFinEquiv.symm_apply_apply _)
    subst hq'; simp [hk, hi]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Evaluating `DeepONet.ofProductFamily f wTrunk ζ` computes the branch-trunk inner product
`∑ j, (f j).eval σ x * σ (⟪wTrunk j, t⟫_ℝ + ζ j)`. -/
@[grind =] theorem eval_ofProductFamily {E_X : Type*} {n M : ℕ} {K L : Fin M → ℕ}
    (f : ∀ j : Fin M, SigmoidalFunctional E_X (K j) (L j))
    (wTrunk : Fin M → EuclideanSpace ℝ (Fin n)) (ζ : Fin M → ℝ)
    (σ : ℝ → ℝ) (x : E_X → ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    (ofProductFamily f wTrunk ζ).eval σ x t =
      ∑ j : Fin M, (f j).eval σ x * σ (⟪wTrunk j, t⟫_ℝ + ζ j) := by
  classical
  simp only [eval_apply, SigmoidalFunctional.eval_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : (ofProductFamily f wTrunk ζ).wTrunk j = wTrunk j := rfl
  have hζ : (ofProductFamily f wTrunk ζ).ζ j = ζ j := rfl
  simp only [hw, hζ]
  have hK : K j ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ j)
  let N_k := Finset.univ.sup K
  let term : ℕ → ℝ := fun k ↦ if hk : k < K j then (f j).C ⟨k, hk⟩ *
    σ (∑ l : Fin (L j), (f j).w ⟨k, hk⟩ l * x ((f j).s l) + (f j).θ ⟨k, hk⟩) *
    σ (⟪wTrunk j, t⟫_ℝ + ζ j) else 0
  have h_eq : (∑ k : Fin N_k, (ofProductFamily f wTrunk ζ).α j k *
      σ (∑ p, (ofProductFamily f wTrunk ζ).wBranch j k p * x ((ofProductFamily f wTrunk ζ).s p) +
        (ofProductFamily f wTrunk ζ).θ j k) * σ (⟪wTrunk j, t⟫_ℝ + ζ j)) =
      ∑ k ∈ Finset.range N_k, term k := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 < K j
    · simp only [term, hk, ↓reduceDIte]; rw [ofProductFamily_inner f wTrunk ζ x j k hk]
      simp [ofProductFamily, hk]
    · simp [term, ofProductFamily, hk]
  rw [h_eq, show N_k = K j + (N_k - K j) from (Nat.add_sub_of_le hK).symm, Finset.sum_range_add]
  have hzero : (∑ k ∈ Finset.range (N_k - K j), term (K j + k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [term]
  rw [hzero, add_zero, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [term, k.isLt]

private lemma memLp_of_continuous_of_isBounded {n : ℕ}
    {Ω_Y : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω_Y)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) : MemLp g 2 (volume.restrict Ω_Y) := by
  have hfin_inst : IsFiniteMeasure (volume.restrict (closure Ω_Y)) :=
    ⟨by simpa using volume_lt_top_of_isBounded hΩ.closure⟩
  obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact (MemLp.of_bound hg.aestronglyMeasurable B (by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with t ht
    exact hB t ht)).mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- Membership of `D.eval σ x` in `L²` on any bounded set `Ω_Y ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem memLp_eval {E_X : Type*} {n N_j N_k N_l : ℕ} (D : DeepONet E_X n N_j N_k N_l)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (x : E_X → ℝ)
    {Ω_Y : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω_Y) :
    MemLp (D.eval σ x) 2 (volume.restrict Ω_Y) :=
  memLp_of_continuous_of_isBounded hΩ (D.continuous_eval_snd hσ x)

/-- Coerce `D.eval σ x` to `Lp ℝ 2 (volume.restrict Ω_Y)` for bounded `Ω_Y`. -/
noncomputable def evalLp {E_X : Type*} {n N_j N_k N_l : ℕ} (D : DeepONet E_X n N_j N_k N_l)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (x : E_X → ℝ) {Ω_Y : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω_Y) : Lp ℝ 2 (volume.restrict Ω_Y) :=
  (D.memLp_eval hσ x hΩ).toLp (D.eval σ x)

theorem evalLp_def {E_X : Type*} {n N_j N_k N_l : ℕ} (D : DeepONet E_X n N_j N_k N_l)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (x : E_X → ℝ) {Ω_Y : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω_Y) : D.evalLp hσ x hΩ = (D.memLp_eval hσ x hΩ).toLp (D.eval σ x) :=
  rfl

theorem ae_eq_evalLp {E_X : Type*} {n N_j N_k N_l : ℕ} (D : DeepONet E_X n N_j N_k N_l)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (x : E_X → ℝ) {Ω_Y : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω_Y) : D.evalLp hσ x hΩ =ᵐ[volume.restrict Ω_Y] D.eval σ x :=
  MemLp.coeFn_toLp (D.memLp_eval hσ x hΩ)
end DeepONet
end Architectures

/-! ### One-Dimensional Sigmoidal Universal Approximation -/

section OneDimApprox
private lemma inner_finOne (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma sigmoidalNet_one_const_offset {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ)
    (a val ε : ℝ) (hε : 0 < ε) : ∃ net : SigmoidalNet 1 1, ∀ t : ℝ, a ≤ t →
      |net.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - val| < ε := by
  obtain ⟨R₀, hR₀⟩ :=
    tendsto_atTop_abs_sub_lt hσ.tendsto_atTop (div_pos hε (by positivity : 0 < |val| + 1))
  let M₀ : ℝ := max R₀ 1
  let net : SigmoidalNet 1 1 :=
    { c := fun _ ↦ val, w := fun _ ↦ WithLp.toLp 2 (fun _ ↦ M₀), ζ := fun _ ↦ M₀ * (1 - a) }
  refine ⟨net, fun t hat ↦ ?_⟩
  have harg : R₀ ≤ M₀ * (t - a + 1) :=
    le_trans (le_max_left _ _) (le_mul_of_one_le_right (by positivity) (by linarith))
  have heval : net.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) = val * σ (M₀ * (t - a + 1)) := by
    simp only [net, SigmoidalNet.eval_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, inner_finOne]; change val * σ (M₀ * t + M₀ * (1 - a)) = _; ring_nf
  rw [heval, show val * σ (M₀ * (t - a + 1)) - val = val * (σ (M₀ * (t - a + 1)) - 1) by ring,
    abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hR₀ _ harg).le (abs_nonneg _))
    (mul_div_add_one_lt (abs_nonneg _) hε)

private lemma exists_sigmoidalNet_one_approx_Icc_lt {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) {ε : ℝ}
    (hε : 0 < ε) : ∃ (N_j : ℕ) (net : SigmoidalNet 1 N_j), ∀ t : ℝ, t ∈ Set.Icc a b →
      |net.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - g t| < ε := by
  obtain ⟨B, _, hB⟩ := hσ.exists_abs_le
  obtain ⟨net₀, hnet₀⟩ := sigmoidalNet_one_const_offset hσ a (g a) (ε / 4) (by positivity)
  let ε₁ : ℝ := ε / (8 * (B + 1)); have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε₁ hε₁
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((b - a) / δ)
  let K : ℕ := K₀ + 1; have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let h : ℝ := (b - a) / (K : ℝ); have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hK_pos
  have hh_lt : h < δ := (div_lt_iff₀ hK_pos).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hK₀ (by exact_mod_cast K₀.le_succ)))
  let tGrid : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have htGrid_mem : ∀ k ≤ K, tGrid k ∈ Set.Icc a b := fun k hk ↦
    ⟨by dsimp [tGrid]; nlinarith [hh_pos], by
      dsimp [tGrid]; have hk' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      calc a + (k : ℝ) * h ≤ a + (K : ℝ) * h := by gcongr
        _ = b := by dsimp [h]; field_simp [hK_pos.ne']; ring⟩
  let d : Fin K → ℝ := fun j ↦ g (tGrid (j.1 + 1)) - g (tGrid j.1)
  have hd_bd : ∀ j : Fin K, |d j| < ε₁ := fun j ↦ by
    apply hδ _ (htGrid_mem (j.1 + 1) j.isLt) _ (htGrid_mem j.1 j.isLt.le)
    rw [Real.dist_eq, show tGrid (j.1 + 1) - tGrid j.1 = h by dsimp [tGrid]; push_cast; ring,
      abs_of_pos hh_pos]; exact hh_lt
  let η : ℝ := (ε / 8) / ((K : ℝ) * ε₁ + 1); have hη_pos : 0 < η := by positivity
  obtain ⟨R₁, hR₁⟩ := tendsto_atTop_abs_sub_lt hσ.tendsto_atTop hη_pos
  obtain ⟨R₂, hR₂⟩ := tendsto_atBot_abs_lt hσ.tendsto_atBot hη_pos
  let M : ℝ := max 1 (max (2 * R₁ / h) (-(2 * R₂) / h))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_top : R₁ ≤ M * (h / 2) := by
    linarith [(div_le_iff₀ hh_pos).mp (le_trans (le_max_left (2 * R₁ / h) (-(2 * R₂) / h))
      (le_max_right 1 _))]
  have hM_bot : -(M * (h / 2)) ≤ R₂ := by
    linarith [(div_le_iff₀ hh_pos).mp (le_trans (le_max_right (2 * R₁ / h) (-(2 * R₂) / h))
      (le_max_right 1 _))]
  let xMid : Fin K → ℝ := fun j ↦ tGrid j.1 + h / 2
  let net₁ : SigmoidalNet 1 K :=
    { c := d, w := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ M), ζ := fun j ↦ -(M * xMid j) }
  refine ⟨1 + K, net₀.add net₁, fun t ht ↦ ?_⟩
  obtain ⟨m, hm_lo, hm_hi⟩ : ∃ m : Fin K, tGrid m.1 ≤ t ∧ t ≤ tGrid (m.1 + 1) := by
    let k := Nat.floor ((t - a) / h)
    have hnonneg : 0 ≤ (t - a) / h := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
    by_cases hk : k < K
    · exact ⟨⟨k, hk⟩,
        by have := (le_div_iff₀ hh_pos).mp (Nat.floor_le hnonneg); dsimp [tGrid]; linarith,
        by have := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((t - a) / h))
           dsimp [tGrid]; push_cast; linarith⟩
    · have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt hk
      have hfl := (le_div_iff₀ hh_pos).mp (le_trans hk_ge (Nat.floor_le hnonneg))
      have hKb : (K : ℝ) * h = b - a := by dsimp [h]; field_simp [hK_pos.ne']
      have htb : t = b := by linarith [ht.2, hfl, hKb]
      refine ⟨⟨K - 1, Nat.sub_lt (by omega) zero_lt_one⟩,
        by linarith [(htGrid_mem (K - 1) (Nat.sub_le K 1)).2, htb], ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
      have hK_eq : tGrid K = b := by dsimp [tGrid]; linarith
      linarith [htb, hK_eq]
  have htele : g (tGrid m.1) = g a + ∑ j : Fin K, if j < m then d j else 0 := by
    have h1 : (∑ j : Fin K, if j < m then d j else 0) =
        ∑ j ∈ Finset.range m.1, (g (tGrid (j + 1)) - g (tGrid j)) := by
      rw [show (∑ j : Fin K, if j < m then d j else 0) = ∑ j ∈ Finset.range K,
          if j < m.1 then g (tGrid (j + 1)) - g (tGrid j) else 0 from by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ rfl,
        ← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hj ↦ hj.2, fun hj ↦ ⟨lt_trans hj m.isLt, hj⟩⟩
    rw [h1, Finset.sum_range_sub (fun k ↦ g (tGrid k)) m.1, show tGrid 0 = a by simp [tGrid]]; ring
  have hgm_err : |g (tGrid m.1) - g t| < ε₁ := by
    apply hδ _ (htGrid_mem m.1 m.isLt.le) _ ht
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm_lo)]
    have hdiff : tGrid (m.1 + 1) - tGrid m.1 = h := by dsimp [tGrid]; push_cast; ring
    linarith [hm_hi, hh_lt]
  have hnet₁_eval : net₁.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) =
      ∑ j : Fin K, d j * σ (M * (t - xMid j)) := by
    simp only [net₁, SigmoidalNet.eval_apply, inner_finOne]
    exact Finset.sum_congr rfl fun j _ ↦ by change d j * σ (M * t + -(M * xMid j)) = _; ring_nf
  have hsum_err : |net₁.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) -
      ∑ j : Fin K, (if j < m then d j else 0)| ≤ (K : ℝ) * (ε₁ * η) + ε₁ * B := by
    rw [hnet₁_eval, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin K, |d j * σ (M * (t - xMid j)) - (if j < m then d j else 0)| ≤
        (if j = m then ε₁ * B else ε₁ * η) := fun j ↦ by
      rcases lt_trichotomy j m with hjm | rfl | hmj
      · simp only [hjm, ↓reduceIte, ne_of_lt hjm]
        have hgrid : tGrid (j.1 + 1) ≤ tGrid m.1 := by dsimp [tGrid]; gcongr; exact hjm
        have hge : h / 2 ≤ t - xMid j := by
          have hstep : xMid j + h / 2 = tGrid (j.1 + 1) := by dsimp [xMid, tGrid]; push_cast; ring
          linarith
        have hsig :=
          hR₁ (M * (t - xMid j)) (le_trans hM_top (mul_le_mul_of_nonneg_left hge hM_pos.le))
        rw [show d j * σ (M * (t - xMid j)) - d j = d j * (σ (M * (t - xMid j)) - 1) by ring,
          abs_mul]; exact mul_le_mul (hd_bd j).le hsig.le (abs_nonneg _) hε₁.le
      · simp only [lt_self_iff_false, ↓reduceIte, sub_zero, abs_mul]
        exact mul_le_mul (hd_bd j).le (hB _) (abs_nonneg _) hε₁.le
      · have hnot : ¬ j < m := not_lt.mpr hmj.le
        simp only [hnot, ↓reduceIte, ne_of_gt hmj, sub_zero, abs_mul]
        have hgrid : tGrid (m.1 + 1) ≤ tGrid j.1 := by dsimp [tGrid]; gcongr; exact hmj
        have hle : t - xMid j ≤ -(h / 2) := by dsimp [xMid]; linarith
        have hsig := hR₂ (M * (t - xMid j))
          (le_trans (mul_le_mul_of_nonneg_left hle hM_pos.le) (by linarith [hM_bot]))
        exact mul_le_mul (hd_bd j).le hsig.le (abs_nonneg _) hε₁.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
    calc ∑ j : Fin K, (if j = m then ε₁ * B else ε₁ * η)
        ≤ ∑ j : Fin K, (ε₁ * η + if j = m then ε₁ * B else 0) := Finset.sum_le_sum fun j _ ↦ by
          split_ifs <;> linarith [mul_nonneg hε₁.le hη_pos.le,
            mul_nonneg hε₁.le (by positivity : 0 ≤ B)]
      _ = (K : ℝ) * (ε₁ * η) + ε₁ * B := by rw [Finset.sum_add_distrib]; simp [nsmul_eq_mul]
  have hKη : (K : ℝ) * (ε₁ * η) < ε / 8 := by
    rw [show (K : ℝ) * (ε₁ * η) = ((K : ℝ) * ε₁) * ((ε / 8) / ((K : ℝ) * ε₁ + 1)) from by
      dsimp [η]; ring]; exact mul_div_add_one_lt (mul_nonneg hK_pos.le hε₁.le) (by positivity)
  have hB_err : ε₁ * B < ε / 8 := by
    dsimp [ε₁]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hε₁_lt : ε₁ < ε / 8 := by dsimp [ε₁]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [SigmoidalNet.eval_add]
  have h1 := abs_add_le ((net₀.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - g a) +
    (net₁.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - ∑ j : Fin K, if j < m then d j else 0))
    (g (tGrid m.1) - g t)
  have h2 := abs_add_le (net₀.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - g a)
    (net₁.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - ∑ j : Fin K, if j < m then d j else 0)
  rw [show (net₀.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - g a) +
      (net₁.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - ∑ j : Fin K, if j < m then d j else 0) +
      (g (tGrid m.1) - g t) = net₀.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) +
      net₁.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - g t by rw [htele]; ring_nf] at h1
  linarith [h1, h2, hnet₀ t ht.1, hsum_err, hgm_err]

/-- One-dimensional uniform approximation on any compact interval `[a, b]` (`a ≤ b`): every
function continuous on `[a, b]` can be uniformly approximated within `ε > 0` by a 1D
`SigmoidalNet` with any bounded sigmoidal activation `σ`. -/
theorem exists_sigmoidalNet_one_approx_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_j : ℕ) (net : SigmoidalNet 1 N_j),
      ∀ t : ℝ, t ∈ Set.Icc a b →
        |net.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - g t| < ε := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨net₀, hnet₀⟩ := sigmoidalNet_one_const_offset hσ a (g a) ε hε
    exact ⟨1, net₀, fun t ht ↦ by rw [le_antisymm ht.2 ht.1]; exact hnet₀ a le_rfl⟩
  · exact exists_sigmoidalNet_one_approx_Icc_lt hab_lt hg hσ hε
end OneDimApprox

/-! ### Multi-Dimensional Cybenko Density via Stone–Weierstrass -/

section MultiDimCybenko
/-- Single sigmoidal neuron `t ↦ σ (⟪w, t⟫_ℝ + ζ)` viewed as a continuous map on `K`. -/
noncomputable def sigmoidalNeuronMap {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (σ : ℝ → ℝ) (hσ : Continuous σ) (w : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) : C(K, ℝ) :=
  ⟨fun t ↦ σ (⟪w, t.1⟫_ℝ + ζ),
    hσ.comp ((continuous_const.inner continuous_subtype_val).add continuous_const)⟩

theorem sigmoidalNeuronMap_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (σ : ℝ → ℝ) (hσ : Continuous σ) (w : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    (sigmoidalNeuronMap K σ hσ w ζ : K → ℝ) = fun t ↦ σ (⟪w, t.1⟫_ℝ + ζ) := rfl

@[simp, grind =] theorem sigmoidalNeuronMap_apply {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (σ : ℝ → ℝ) (hσ : Continuous σ) (w : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) (t : K) :
    sigmoidalNeuronMap K σ hσ w ζ t = σ (⟪w, t.1⟫_ℝ + ζ) := rfl

/-- Real linear span of single sigmoidal neurons `t ↦ σ (⟪w, t⟫_ℝ + ζ)` inside `C(K, ℝ)`. -/
noncomputable def sigmoidalSpan {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (σ : ℝ → ℝ) (hσ : Continuous σ) : Submodule ℝ C(K, ℝ) :=
  Submodule.span ℝ (Set.range fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
    sigmoidalNeuronMap K σ hσ p.1 p.2)

theorem sigmoidalSpan_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (σ : ℝ → ℝ) (hσ : Continuous σ) :
    sigmoidalSpan K σ hσ = Submodule.span ℝ (Set.range fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      sigmoidalNeuronMap K σ hσ p.1 p.2) := rfl

/-- Every `SigmoidalNet` realization on `K` lies in `sigmoidalSpan K σ hσ`. -/
theorem toContinuousMapOn_mem_sigmoidalSpan {n N_j : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (net : SigmoidalNet n N_j) : net.toContinuousMapOn K hσ ∈ sigmoidalSpan K σ hσ := by
  rw [show net.toContinuousMapOn K hσ = ∑ j : Fin N_j,
      net.c j • sigmoidalNeuronMap K σ hσ (net.w j) (net.ζ j) by
    ext t; simp [SigmoidalNet.eval_apply]]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(net.w j, net.ζ j), rfl⟩)

/-- Characterization of `sigmoidalSpan`: an element of `C(K, ℝ)` belongs to `sigmoidalSpan`
iff it is the restriction of a finite-width `SigmoidalNet`. -/
theorem mem_sigmoidalSpan_iff_exists_sigmoidalNet {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) {σ : ℝ → ℝ} (hσ : Continuous σ) (f : C(K, ℝ)) :
    f ∈ sigmoidalSpan K σ hσ ↔
      ∃ (N_j : ℕ) (net : SigmoidalNet n N_j), f = net.toContinuousMapOn K hσ := by
  constructor
  · intro hf; rw [sigmoidalSpan_def] at hf
    induction hf using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨⟨w, ζ⟩, rfl⟩ := hg; exact ⟨1, ⟨fun _ ↦ 1, fun _ ↦ w, fun _ ↦ ζ⟩, by ext t; simp⟩
    | zero => exact ⟨0, ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩, by ext t; simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨N₁, net₁, rfl⟩ := ih₁; obtain ⟨N₂, net₂, rfl⟩ := ih₂
      exact ⟨N₁ + N₂, net₁.add net₂, by ext t; simp only [ContinuousMap.add_apply,
        SigmoidalNet.toContinuousMapOn_apply, SigmoidalNet.eval_add]⟩
    | smul a _ _ ih =>
      obtain ⟨N₁, net₁, rfl⟩ := ih
      exact ⟨N₁, ⟨fun j ↦ a * net₁.c j, net₁.w, net₁.ζ⟩,
        by ext t; simp [SigmoidalNet.eval_apply, Finset.mul_sum, mul_assoc]⟩
  · rintro ⟨N_j, net, rfl⟩; exact toContinuousMapOn_mem_sigmoidalSpan K hσ net

private noncomputable def cosNeuronMap {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) : C(K, ℝ) :=
  ⟨fun t ↦ Real.cos (⟪w, t.1⟫_ℝ + ζ),
    Real.continuous_cos.comp ((continuous_const.inner continuous_subtype_val).add continuous_const)⟩

private noncomputable def cosSpan {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ C(K, ℝ) :=
  Submodule.span ℝ (Set.range fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ cosNeuronMap K p.1 p.2)

private noncomputable def cosSubalgebra {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Subalgebra ℝ C(K, ℝ) where
  carrier := (cosSpan K : Set C(K, ℝ))
  add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  one_mem' := by
    rw [SetLike.mem_coe, show (1 : C(K, ℝ)) = cosNeuronMap K 0 0 from by ext t; simp [cosNeuronMap]]
    exact Submodule.subset_span ⟨(0, 0), rfl⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, SetLike.mem_coe,
      show (1 : C(K, ℝ)) = cosNeuronMap K 0 0 from by ext t; simp [cosNeuronMap]]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(0, 0), rfl⟩)
  mul_mem' := by
    intro f g hf hg
    change f ∈ cosSpan K at hf; change g ∈ cosSpan K at hg; change f * g ∈ cosSpan K
    induction hf using Submodule.span_induction generalizing g with
    | mem _ hu =>
      obtain ⟨⟨w₁, ζ₁⟩, rfl⟩ := hu
      induction hg using Submodule.span_induction with
      | mem _ hv =>
        obtain ⟨⟨w₂, ζ₂⟩, rfl⟩ := hv
        have hprod : cosNeuronMap K w₁ ζ₁ * cosNeuronMap K w₂ ζ₂ =
            (1 / 2 : ℝ) • cosNeuronMap K (w₁ + w₂) (ζ₁ + ζ₂) +
              (1 / 2 : ℝ) • cosNeuronMap K (w₁ - w₂) (ζ₁ - ζ₂) := by
          ext t; simp only [ContinuousMap.coe_mul, ContinuousMap.coe_add, ContinuousMap.coe_smul,
            Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cosNeuronMap,
            ContinuousMap.coe_mk]; rw [inner_add_left, inner_sub_left]
          have hadd := Real.cos_add (⟪w₁, t.1⟫_ℝ + ζ₁) (⟪w₂, t.1⟫_ℝ + ζ₂)
          have hsub := Real.cos_sub (⟪w₁, t.1⟫_ℝ + ζ₁) (⟪w₂, t.1⟫_ℝ + ζ₂)
          rw [show ⟪w₁, t.1⟫_ℝ + ⟪w₂, t.1⟫_ℝ + (ζ₁ + ζ₂) = (⟪w₁, t.1⟫_ℝ + ζ₁) + (⟪w₂, t.1⟫_ℝ + ζ₂)
                by ring, show ⟪w₁, t.1⟫_ℝ - ⟪w₂, t.1⟫_ℝ + (ζ₁ - ζ₂) =
                (⟪w₁, t.1⟫_ℝ + ζ₁) - (⟪w₂, t.1⟫_ℝ + ζ₂) by ring]; linarith
        rw [hprod]; exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩))
      | zero => simp
      | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul a _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ (hx hg) (hy hg)
    | smul a _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a (hx hg)

private lemma cosSubalgebra_separatesPoints {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    (cosSubalgebra K).SeparatesPoints := by
  intro x y hxy
  have hnorm : ‖x.1 - y.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy))
  let w : EuclideanSpace ℝ (Fin n) := (Real.pi / ‖x.1 - y.1‖ ^ 2) • (x.1 - y.1)
  let ζ : ℝ := -⟪w, y.1⟫_ℝ
  have hmem : cosNeuronMap K w ζ ∈ cosSubalgebra K := by
    change cosNeuronMap K w ζ ∈ cosSpan K; exact Submodule.subset_span ⟨(w, ζ), rfl⟩
  refine ⟨cosNeuronMap K w ζ, ⟨cosNeuronMap K w ζ, hmem, rfl⟩, ?_⟩
  change Real.cos (⟪w, x.1⟫_ℝ + (-⟪w, y.1⟫_ℝ)) ≠ Real.cos (⟪w, y.1⟫_ℝ + (-⟪w, y.1⟫_ℝ))
  have hy : ⟪w, y.1⟫_ℝ + (-⟪w, y.1⟫_ℝ) = 0 := add_neg_cancel _
  have hx : ⟪w, x.1⟫_ℝ + (-⟪w, y.1⟫_ℝ) = Real.pi := by
    rw [← sub_eq_add_neg, ← inner_sub_right]; dsimp [w]
    rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp only [conj_trivial]; field_simp [hnorm]
  rw [hx, hy, Real.cos_pi, Real.cos_zero]; norm_num

private lemma cosNeuronMap_mem_topologicalClosure_sigmoidalSpan {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) (w : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    cosNeuronMap K w ζ ∈ (sigmoidalSpan K σ hσ.continuous).topologicalClosure := by
  have hcomp_sp : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  have hcont : ContinuousOn (fun t : EuclideanSpace ℝ (Fin n) ↦ ⟪w, t⟫_ℝ + ζ) K :=
    ((continuous_const.inner continuous_id).add continuous_const).continuousOn
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ K, |⟪w, t⟫_ℝ + ζ| ≤ R := by
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
    · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
      exact ⟨max 0 C, le_max_left _ _, fun t ht ↦ le_trans (hC t ht) (le_max_right _ _)⟩
  obtain ⟨N_j, net₁, hnet₁⟩ := exists_sigmoidalNet_one_approx_Icc (a := -R) (b := R)
    (by linarith [hR.1]) Real.continuous_cos.continuousOn hσ hε
  let net : SigmoidalNet n N_j :=
    { c := net₁.c, w := fun j ↦ (net₁.w j 0) • w, ζ := fun j ↦ net₁.w j 0 * ζ + net₁.ζ j }
  refine ⟨net.toContinuousMapOn K hσ.continuous, toContinuousMapOn_mem_sigmoidalSpan K _ net, ?_⟩
  rw [dist_comm, ContinuousMap.dist_lt_iff hε]; intro t
  have heval : net.toContinuousMapOn K hσ.continuous t =
      net₁.eval σ (WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟪w, t.1⟫_ℝ + ζ)) := by
    simp only [SigmoidalNet.toContinuousMapOn_apply, SigmoidalNet.eval_apply, net,
      inner_finOne, inner_smul_left, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
  rw [Real.dist_eq, heval]; exact hnet₁ (⟪w, t.1⟫_ℝ + ζ) (abs_le.mp (hR.2 t.1 t.2))

/-- Multi-dimensional Cybenko density theorem: for any compact subset
`K ⊆ EuclideanSpace ℝ (Fin n)` and any bounded sigmoidal activation `σ`, the linear span of
single sigmoidal neurons `t ↦ σ (⟪w, t⟫_ℝ + ζ)` is dense in `C(K, ℝ)`. -/
theorem topologicalClosure_span_sigmoidal_eq_top {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) :
    (sigmoidalSpan K σ hσ.continuous).topologicalClosure = ⊤ := by
  have hcomp_sp : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcos_top : (cosSubalgebra K).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (cosSubalgebra K) (cosSubalgebra_separatesPoints K)
  have hle : cosSpan K ≤ (sigmoidalSpan K σ hσ.continuous).topologicalClosure := by
    rw [cosSpan, Submodule.span_le]; rintro _ ⟨⟨w, ζ⟩, rfl⟩
    exact cosNeuronMap_mem_topologicalClosure_sigmoidalSpan hK hσ w ζ
  have hcl := Submodule.topologicalClosure_minimal (cosSpan K) hle
    (Submodule.isClosed_topologicalClosure _)
  rw [← top_le_iff]; refine le_trans ?_ hcl
  have hcoe : ((cosSpan K).topologicalClosure : Set C(K, ℝ)) = Set.univ := by
    rw [Submodule.topologicalClosure_coe,
      show (cosSpan K : Set C(K, ℝ)) = (cosSubalgebra K : Set C(K, ℝ)) from rfl,
      ← Subalgebra.topologicalClosure_coe, hcos_top]; rfl
  intro f _; rw [← SetLike.mem_coe, hcoe]; trivial

/-- Epsilon-delta Cybenko approximation on a compact subset `K ⊆ EuclideanSpace ℝ (Fin n)`:
every `f : C(K, ℝ)` is uniformly approximated within `ε > 0` by a finite-width
`SigmoidalNet n N_j`. -/
theorem exists_sigmoidalNet_approx_compact {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (f : C(K, ℝ)) {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_j : ℕ) (net : SigmoidalNet n N_j), ∀ t : K, |net.eval σ t.1 - f t| < ε := by
  have hcomp_sp : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hmem : f ∈ (sigmoidalSpan K σ hσ.continuous).topologicalClosure := by
    rw [topologicalClosure_span_sigmoidal_eq_top hK hσ]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨g, hg, hdist⟩ := hmem ε hε
  obtain ⟨N_j, net, rfl⟩ := (mem_sigmoidalSpan_iff_exists_sigmoidalNet K _ g).mp hg
  refine ⟨N_j, net, fun t ↦ ?_⟩
  have hle :=
    ContinuousMap.dist_apply_le_dist (f := f) (g := net.toContinuousMapOn K hσ.continuous) t
  rw [dist_comm, Real.dist_eq] at hle; exact lt_of_le_of_lt hle hdist
end MultiDimCybenko

/-! ### Chen–Chen Universal Approximation for Function Families and Functionals -/

section ChenChenFunctionFunctional
private lemma exists_continuous_partition_of_unity_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {K : Set α} (hK : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (_ : 0 < R) (x : Fin R → K) (ψ : Fin R → K → ℝ),
      (∀ r, Continuous (ψ r)) ∧ (∀ r y, 0 ≤ ψ r y) ∧
      (∀ y, ∑ r : Fin R, ψ r y = 1) ∧ (∀ r y, 0 < ψ r y → dist y.1 (x r).1 < δ) := by
  obtain ⟨R, hR, x, hxcov⟩ := exists_finset_ball_cover hK hKne hδ
  let φ : Fin R → K → ℝ := fun r y ↦ max 0 (δ - dist y.1 (x r).1)
  have hφ_cont : ∀ r, Continuous (φ r) := fun r ↦
    continuous_const.max (continuous_const.sub (continuous_subtype_val.dist continuous_const))
  have hφ_nonneg : ∀ r y, 0 ≤ φ r y := fun r _ ↦ le_max_left _ _
  have hφ_pos_iff : ∀ r y, 0 < φ r y ↔ dist y.1 (x r).1 < δ := fun r y ↦ by
    dsimp [φ]; rw [lt_max_iff]; simp only [lt_self_iff_false, false_or, sub_pos]
  have hsum_pos : ∀ y : K, 0 < ∑ r : Fin R, φ r y := fun y ↦ by
    obtain ⟨r₀, hr₀⟩ := hxcov y.1 y.2
    exact Finset.sum_pos' (fun r _ ↦ hφ_nonneg r y)
      ⟨r₀, Finset.mem_univ _, (hφ_pos_iff r₀ y).mpr hr₀⟩
  have hsum_cont : Continuous (fun y : K ↦ ∑ k : Fin R, φ k y) :=
    continuous_finsetSum _ fun k _ ↦ hφ_cont k
  let ψ : Fin R → K → ℝ := fun r y ↦ φ r y / ∑ k : Fin R, φ k y
  refine ⟨R, hR, x, ψ, fun r ↦ (hφ_cont r).div hsum_cont fun y ↦ (hsum_pos y).ne',
    fun r y ↦ div_nonneg (hφ_nonneg r y) (hsum_pos y).le,
    fun y ↦ by dsimp [ψ]; rw [← Finset.sum_div, div_self (hsum_pos y).ne'],
    fun r y hψ ↦ (hφ_pos_iff r y).mp ((div_pos_iff_of_pos_right (hsum_pos y)).mp hψ)⟩

private lemma exists_delta_equicontinuous_of_isCompact {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {K : Set C(X, ℝ)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ f ∈ K, ∀ a b : X, dist a b < δ → |f a - f b| < η := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hf ↦ False.elim hf⟩
  · obtain ⟨R, hR, gNet, hcov⟩ := exists_finset_ball_cover hK hKne (by positivity : 0 < η / 3)
    have huc : ∀ r : Fin R, ∃ δ > 0, ∀ a b : X, dist a b < δ →
        |(gNet r).1 a - (gNet r).1 b| < η / 3 := fun r ↦ by
      simpa only [Real.dist_eq] using Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (gNet r).1.continuous) (η / 3) (by positivity)
    choose δr hδr_pos hδr using huc
    let δ : ℝ := (Finset.univ.image δr).min'
      (Finset.image_nonempty.mpr ⟨⟨0, hR⟩, Finset.mem_univ _⟩)
    refine ⟨δ, (Finset.lt_min'_iff _ _).mpr fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩; exact hδr_pos r, fun f hf a b hab ↦ ?_⟩
    obtain ⟨r, hdist⟩ := hcov f hf
    have hδ_le : δ ≤ δr r := Finset.min'_le _ _ (Finset.mem_image_of_mem δr (Finset.mem_univ r))
    have hga : |f a - (gNet r).1 a| < η / 3 :=
      lt_of_le_of_lt (by simpa [Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := f) (g := (gNet r).1) a) hdist
    have hgb : |(gNet r).1 b - f b| < η / 3 := by
      have := ContinuousMap.dist_apply_le_dist (f := (gNet r).1) (g := f) b
      rw [Real.dist_eq, dist_comm (gNet r).1 f] at this; exact lt_of_le_of_lt this hdist
    have hgab : |(gNet r).1 a - (gNet r).1 b| < η / 3 := hδr r a b (lt_of_lt_of_le hab hδ_le)
    have h1 := abs_add_le (f a - (gNet r).1 a) ((gNet r).1 a - (gNet r).1 b)
    have h2 := abs_add_le (f a - (gNet r).1 b) ((gNet r).1 b - f b)
    rw [sub_add_sub_cancel] at h1 h2; linarith [h1, h2, hga, hgab, hgb]

/-- Chen–Chen function approximation theorem: for compact `K ⊆ EuclideanSpace ℝ (Fin n)`,
compact `V ⊆ C(K, ℝ)`, bounded sigmoidal `σ`, and `ε > 0`, there exist `N_j`, shared weights
`w : Fin N_j → EuclideanSpace ℝ (Fin n)`, biases `ζ : Fin N_j → ℝ`, and continuous outer
coefficients `c : V → Fin N_j → ℝ` uniformly approximating every `y ∈ V` on `K` within `ε`. -/
theorem chenChen_function_approx {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {V : Set C(K, ℝ)} (hV : IsCompact V)
    {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_j : ℕ) (w : Fin N_j → EuclideanSpace ℝ (Fin n)) (ζ : Fin N_j → ℝ)
      (c : V → Fin N_j → ℝ), Continuous c ∧
        ∀ (y : V) (t : K), |(SigmoidalNet.mk (c y) w ζ).eval σ t.1 - y.1 t| < ε := by
  classical
  have hcomp_sp : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · exact ⟨0, Fin.elim0, Fin.elim0, fun _ ↦ Fin.elim0, continuous_const, fun y ↦ False.elim y.2⟩
  · obtain ⟨R, _, yNet, ψ, hψ_cont, hψ_nonneg, hψ_sum, hψ_supp⟩ :=
      exists_continuous_partition_of_unity_of_isCompact hV hVne (half_pos hε)
    choose N_r net_r hnet_r using fun r : Fin R ↦
      exists_sigmoidalNet_approx_compact hK (yNet r).1 hσ (half_pos hε)
    let N_j : ℕ := ∑ r : Fin R, N_r r
    let w : Fin N_j → EuclideanSpace ℝ (Fin n) := fun j ↦
      (net_r (finSigmaFinEquiv.symm j).1).w (finSigmaFinEquiv.symm j).2
    let ζ : Fin N_j → ℝ := fun j ↦
      (net_r (finSigmaFinEquiv.symm j).1).ζ (finSigmaFinEquiv.symm j).2
    let cBase : Fin R → Fin N_j → ℝ := fun r j ↦
      let q := finSigmaFinEquiv.symm j; if hq : q.1 = r then (net_r r).c (hq ▸ q.2) else 0
    let c : V → Fin N_j → ℝ := fun y j ↦ ∑ r : Fin R, ψ r y * cBase r j
    refine ⟨N_j, w, ζ, c, continuous_pi fun j ↦ by fun_prop, fun y t ↦ ?_⟩
    have hsum_eval : (SigmoidalNet.mk (c y) w ζ).eval σ t.1 =
        ∑ r : Fin R, ψ r y * (net_r r).eval σ t.1 := by
      simp only [SigmoidalNet.eval_apply, c, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [cBase, w, ζ]
        generalize hq : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨r, i⟩) = q
        have hq' : q = ⟨r, i⟩ := hq.symm.trans (finSigmaFinEquiv.symm_apply_apply _)
        subst hq'; simp
      · intro r' _ hr'; refine Finset.sum_eq_zero fun i _ ↦ ?_; dsimp only [cBase]
        generalize hq : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨r', i⟩) = q
        have hq' : q = ⟨r', i⟩ := hq.symm.trans (finSigmaFinEquiv.symm_apply_apply _)
        subst hq'; simp [hr']
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hsum_eval]
    refine abs_sum_mul_sub_lt_of_convex Finset.univ (fun r ↦ ψ r y)
      (fun r _ ↦ hψ_nonneg r y) (hψ_sum y) (fun r ↦ (net_r r).eval σ t.1) (y.1 t) ε
      fun r _ hpos ↦ ?_
    have hy_diff : |(yNet r).1 t - y.1 t| < ε / 2 := lt_of_le_of_lt (by
      simpa [Real.dist_eq, abs_sub_comm] using
        ContinuousMap.dist_apply_le_dist (f := y.1) (g := (yNet r).1) t) (hψ_supp r y hpos)
    have h1 := abs_add_le ((net_r r).eval σ t.1 - (yNet r).1 t) ((yNet r).1 t - y.1 t)
    rw [sub_add_sub_cancel] at h1; linarith [h1, hnet_r r t, hy_diff]

private lemma chenChen_function_approx_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {V : Set C(K, ℝ)} (hV : IsCompact V)
    {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_j : ℕ) (_ : 0 < N_j) (w : Fin N_j → EuclideanSpace ℝ (Fin n)) (ζ : Fin N_j → ℝ)
      (c : V → Fin N_j → ℝ), Continuous c ∧
        ∀ (y : V) (t : K), |(SigmoidalNet.mk (c y) w ζ).eval σ t.1 - y.1 t| < ε := by
  obtain ⟨N_j0, w0, ζ0, c0, hc0_cont, hc0⟩ := chenChen_function_approx hK hV hσ hε
  let N_j : ℕ := max 1 N_j0
  let w : Fin N_j → EuclideanSpace ℝ (Fin n) := fun j ↦ if hj : j.1 < N_j0 then w0 ⟨j.1, hj⟩ else 0
  let ζ : Fin N_j → ℝ := fun j ↦ if hj : j.1 < N_j0 then ζ0 ⟨j.1, hj⟩ else 0
  let c : V → Fin N_j → ℝ := fun y j ↦ if hj : j.1 < N_j0 then c0 y ⟨j.1, hj⟩ else 0
  refine ⟨N_j, lt_of_lt_of_le zero_lt_one (le_max_left _ _), w, ζ, c, continuous_pi fun j ↦ by
    by_cases hj : j.1 < N_j0
    · simp only [c, hj, ↓reduceDIte]; exact (continuous_apply ⟨j.1, hj⟩).comp hc0_cont
    · simp only [c, hj, ↓reduceDIte]; exact continuous_const, fun y t ↦ ?_⟩
  have heq : (SigmoidalNet.mk (c y) w ζ).eval σ t.1 =
      (SigmoidalNet.mk (c0 y) w0 ζ0).eval σ t.1 := by
    simp only [SigmoidalNet.eval_apply]
    by_cases h0 : N_j0 = 0
    · subst h0; simp [N_j, c]
    · have hN : N_j = N_j0 :=
        le_antisymm (max_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)) le_rfl) (le_max_right _ _)
      refine Fintype.sum_equiv (finCongr hN) _ _ fun j ↦ ?_
      have hj : j.1 < N_j0 := hN ▸ j.isLt; simp only [c, w, ζ, hj, ↓reduceDIte]; rfl
  rw [heq]; exact hc0 y t

/-- Chen–Chen functional approximation theorem: for any bounded subset
`Ω_X ⊆ EuclideanSpace ℝ (Fin m)`, compact `K ⊆ C(closure Ω_X, ℝ)`, functional
`f : C(closure Ω_X, ℝ) → ℝ` continuous on `K`, bounded sigmoidal `σ`, and `ε > 0`, there exist
`N_k`, `N_l` (with `N_l = 0` when `Ω_X = ∅` and `1 ≤ N_l` when `Ω_X.Nonempty`) and
`G : SigmoidalFunctional Ω_X N_k N_l` uniformly approximating `f` on `K` within `ε`. -/
theorem chenChen_functional_approx {m : ℕ}
    {Ω_X : Set (EuclideanSpace ℝ (Fin m))} (hΩ_bdd : Bornology.IsBounded Ω_X)
    {K : Set C(closure Ω_X, ℝ)} (hK : IsCompact K)
    {f : C(closure Ω_X, ℝ) → ℝ} (hf : ContinuousOn f K)
    {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_k N_l : ℕ) (G : SigmoidalFunctional Ω_X N_k N_l),
      (Ω_X = ∅ → N_l = 0) ∧ (Ω_X.Nonempty → 1 ≤ N_l) ∧
      ∀ x ∈ K, |G.eval σ (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) - f x| < ε := by
  classical
  have hcomp_cl : IsCompact (closure Ω_X) := hΩ_bdd.isCompact_closure
  have hcomp_sp : CompactSpace (closure Ω_X) := isCompact_iff_compactSpace.mp hcomp_cl
  rcases Ω_X.eq_empty_or_nonempty with rfl | hΩne
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, 0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩, fun _ ↦ rfl,
        fun h ↦ absurd h Set.not_nonempty_empty, fun _ hx ↦ False.elim hx⟩
    · obtain ⟨x₀, _⟩ := hKne
      obtain ⟨M, hM⟩ :=
        tendsto_atTop_abs_sub_lt hσ.tendsto_atTop (div_pos hε (by positivity : 0 < |f x₀| + 1))
      refine ⟨1, 0, ⟨fun _ ↦ f x₀, fun _ ↦ Fin.elim0, fun _ ↦ M, Fin.elim0⟩,
        fun _ ↦ rfl, fun h ↦ absurd h Set.not_nonempty_empty, fun x _ ↦ ?_⟩
      have hx_eq : x = x₀ := by ext ⟨_, hp⟩; rw [closure_empty] at hp; exact False.elim hp
      rw [hx_eq]
      simp only [SigmoidalFunctional.eval_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rw [show f x₀ * σ M - f x₀ = f x₀ * (σ M - 1) by ring, abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM M le_rfl).le (abs_nonneg _))
        (mul_div_add_one_lt (abs_nonneg _) hε)
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · obtain ⟨p₀, hp₀⟩ := hΩne
      exact ⟨0, 1, ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun _ ↦ ⟨p₀, hp₀⟩⟩,
        fun h ↦ absurd (h ▸ hp₀) (Set.notMem_empty p₀), fun _ ↦ le_rfl, fun _ hx ↦ False.elim hx⟩
    · obtain ⟨η, hη_pos, hη⟩ :=
        uniformContinuousOn_of_continuousOn_compact_metric hK hf (half_pos hε)
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        exists_delta_equicontinuous_of_isCompact hK (by positivity : 0 < η / 4)
      obtain ⟨T_s, hTs_cov⟩ := hcomp_cl.elim_finite_subcover
        (fun x : Ω_X ↦ Metric.ball x.1 δ) (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
          let ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx _ hδ_pos; Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
      have hTs_ne : T_s.Nonempty := by
        obtain ⟨p₀, hp₀⟩ := hΩne; have hp₀' := hTs_cov (subset_closure hp₀)
        simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hp₀'
        obtain ⟨z, hzT, _⟩ := hp₀'; exact ⟨z, hzT⟩
      let N_l : ℕ := T_s.card; have hNl_pos : 0 < N_l := Finset.card_pos.mpr hTs_ne
      have hNl_ne : (Finset.univ : Finset (Fin N_l)).Nonempty := ⟨⟨0, hNl_pos⟩, Finset.mem_univ _⟩
      let eS : Fin N_l ≃ T_s := T_s.equivFin.symm; let s : Fin N_l → Ω_X := fun l ↦ (eS l).1
      have hs_cov : ∀ a : closure Ω_X, ∃ l : Fin N_l, dist a.1 (s l).1 < δ := fun a ↦ by
        have ha := hTs_cov a.2; simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at ha
        obtain ⟨z, hzT, hdist⟩ := ha; exact ⟨eS.symm ⟨z, hzT⟩, by simpa [s, eS] using hdist⟩
      obtain ⟨R, _, xNet, hTKcov⟩ := exists_finset_ball_cover hK hKne (by positivity : 0 < η / 8)
      let evalS : C(closure Ω_X, ℝ) → EuclideanSpace ℝ (Fin N_l) := fun x ↦
        WithLp.toLp 2 (fun l ↦ x ⟨(s l).1, subset_closure (s l).2⟩)
      let dInf : EuclideanSpace ℝ (Fin N_l) → EuclideanSpace ℝ (Fin N_l) → ℝ := fun u v ↦
        Finset.univ.sup' hNl_ne (fun l ↦ |u l - v l|)
      have hdInf_cont : ∀ v₀ : EuclideanSpace ℝ (Fin N_l), Continuous (fun u ↦ dInf u v₀) :=
        fun v₀ ↦ Continuous.finset_sup'_apply hNl_ne fun l _ ↦
          ((PiLp.continuous_apply 2 _ l).sub continuous_const).abs
      let φ : Fin R → EuclideanSpace ℝ (Fin N_l) → ℝ := fun r v ↦
        max 0 (η / 4 - dInf v (evalS (xNet r).1))
      have hφ_cont : ∀ r, Continuous (φ r) := fun r ↦
        continuous_const.max (continuous_const.sub (hdInf_cont (evalS (xNet r).1)))
      let g : EuclideanSpace ℝ (Fin N_l) → ℝ := fun v ↦
        (∑ r : Fin R, φ r v * f (xNet r).1) / max (∑ r : Fin R, φ r v) (η / 8)
      have hg_cont : Continuous g :=
        (continuous_finsetSum _ fun r _ ↦ (hφ_cont r).mul continuous_const).div
          ((continuous_finsetSum _ fun r _ ↦ hφ_cont r).max continuous_const) fun v ↦
            ne_of_gt (lt_of_lt_of_le (by positivity : 0 < η / 8) (le_max_right _ _))
      have hg_approx : ∀ x ∈ K, |g (evalS x) - f x| < ε / 2 := by
        intro x hx
        have hsum_gt : η / 8 < ∑ r : Fin R, φ r (evalS x) := by
          obtain ⟨r₀, hdist⟩ := hTKcov x hx
          have hd_lt : dInf (evalS x) (evalS (xNet r₀).1) < η / 8 := by
            refine (Finset.sup'_lt_iff hNl_ne).mpr fun l _ ↦ lt_of_le_of_lt ?_ hdist
            simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := x) (g := (xNet r₀).1)
              ⟨(s l).1, subset_closure (s l).2⟩
          exact lt_of_lt_of_le (lt_max_of_lt_right (by
            change η / 8 < η / 4 - dInf (evalS x) (evalS (xNet r₀).1); linarith))
            (Finset.single_le_sum (fun r _ ↦ (le_max_left 0 _ : 0 ≤ φ r (evalS x)))
              (Finset.mem_univ r₀))
        have hsum_pos : 0 < ∑ r : Fin R, φ r (evalS x) := lt_trans (by positivity) hsum_gt
        have hden : max (∑ r : Fin R, φ r (evalS x)) (η / 8) = ∑ r : Fin R, φ r (evalS x) :=
          max_eq_left hsum_gt.le
        have hnear : ∀ r ∈ Finset.univ, 0 < φ r (evalS x) / ∑ k : Fin R, φ k (evalS x) →
            |f (xNet r).1 - f x| < ε / 2 := by
          intro r _ hψr
          have hd_lt : dInf (evalS x) (evalS (xNet r).1) < η / 4 := by
            have hφr := (div_pos_iff_of_pos_right hsum_pos).mp hψr; dsimp [φ] at hφr
            rcases lt_max_iff.mp hφr with h0 | _
            · exact absurd h0 (lt_irrefl 0)
            · linarith
          have hdist_x : dist (xNet r).1 x < η := by
            rw [ContinuousMap.dist_lt_iff hη_pos]; intro a; obtain ⟨l, hl⟩ := hs_cov a
            have hl_mem : (s l).1 ∈ closure Ω_X := subset_closure (s l).2
            have hx1 := hδ x hx a ⟨(s l).1, hl_mem⟩ hl
            have hx2 := hδ (xNet r).1 (xNet r).2 ⟨(s l).1, hl_mem⟩ a (by rwa [dist_comm])
            have hs_pt : |x ⟨(s l).1, hl_mem⟩ - (xNet r).1 ⟨(s l).1, hl_mem⟩| < η / 4 :=
              lt_of_le_of_lt (Finset.le_sup' (f := fun l' ↦ |evalS x l' - evalS (xNet r).1 l'|)
                (Finset.mem_univ l)) hd_lt
            rw [Real.dist_eq]
            have h1 := abs_add_le ((xNet r).1 a - (xNet r).1 ⟨(s l).1, hl_mem⟩)
              ((xNet r).1 ⟨(s l).1, hl_mem⟩ - x ⟨(s l).1, hl_mem⟩)
            have h2 := abs_add_le ((xNet r).1 a - x ⟨(s l).1, hl_mem⟩) (x ⟨(s l).1, hl_mem⟩ - x a)
            rw [sub_add_sub_cancel] at h1 h2; rw [abs_sub_comm (x ⟨(s l).1, hl_mem⟩) _] at hs_pt
            rw [abs_sub_comm (x a) _] at hx1
            rw [abs_sub_comm ((xNet r).1 ⟨(s l).1, hl_mem⟩) _] at hx2
            linarith [h1, h2, hx1, hx2, hs_pt]
          rw [← Real.dist_eq]; exact hη (xNet r).1 (xNet r).2 x hx hdist_x
        have hg_eq : g (evalS x) =
            ∑ r : Fin R, (φ r (evalS x) / ∑ k : Fin R, φ k (evalS x)) * f (xNet r).1 := by
          dsimp [g]; rw [hden, Finset.sum_div]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hg_eq]
        exact abs_sum_mul_sub_lt_of_convex Finset.univ (fun r ↦ φ r (evalS x) / ∑ k, φ k (evalS x))
          (fun r _ ↦ div_nonneg (le_max_left _ _) hsum_pos.le)
          (by rw [← Finset.sum_div, div_self hsum_pos.ne']) (fun r ↦ f (xNet r).1) (f x) (ε / 2)
          hnear
      obtain ⟨M_K, hMK⟩ := hK.isBounded.subset_closedBall (0 : C(closure Ω_X, ℝ))
      let M : ℝ := max 0 M_K
      let cube : Set (EuclideanSpace ℝ (Fin N_l)) :=
        (WithLp.equiv 2 (Fin N_l → ℝ)).symm '' (Set.univ.pi (fun _ ↦ Set.Icc (-M) M))
      have hcube_comp : IsCompact cube :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ ↦ ℝ))
      have hevalS_mem : ∀ x ∈ K, evalS x ∈ cube := fun x hx ↦
        ⟨fun l ↦ x ⟨(s l).1, subset_closure (s l).2⟩, fun l _ ↦ by
          rw [Set.mem_Icc, ← abs_le]
          have hle := ContinuousMap.norm_coe_le_norm x ⟨(s l).1, subset_closure (s l).2⟩
          have hx' := hMK hx; rw [Metric.mem_closedBall, dist_zero_right] at hx'
          rw [Real.norm_eq_abs] at hle; exact le_trans hle (le_trans hx' (le_max_right _ _)), rfl⟩
      let gMap : C(cube, ℝ) := ⟨fun v ↦ g v.1, hg_cont.comp continuous_subtype_val⟩
      obtain ⟨N_k, net, hnet⟩ := exists_sigmoidalNet_approx_compact hcube_comp gMap hσ (half_pos hε)
      let G : SigmoidalFunctional Ω_X N_k N_l :=
        { C := net.c, w := fun k l ↦ net.w k l, θ := net.ζ, s := s }
      refine ⟨N_k, N_l, G, fun h ↦ by rw [h] at hΩne; exact absurd hΩne Set.not_nonempty_empty,
        fun _ ↦ hNl_pos, fun x hx ↦ ?_⟩
      have hG_eq : G.eval σ (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) = net.eval σ (evalS x) := by
        simp only [G, SigmoidalFunctional.eval_apply, SigmoidalNet.eval_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hinn : (∑ l : Fin N_l, (net.w k) l * x ⟨(s l).1, subset_closure (s l).2⟩) =
            ⟪net.w k, evalS x⟫_ℝ := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          change (net.w k) l * x ⟨(s l).1, subset_closure (s l).2⟩ =
            inner ℝ ((net.w k) l) ((evalS x) l); rw [Real.inner_apply]
        rw [hinn]
      rw [hG_eq]; have h1 := hnet ⟨evalS x, hevalS_mem x hx⟩
      change |net.eval σ (evalS x) - g (evalS x)| < ε / 2 at h1
      have htri := abs_add_le (net.eval σ (evalS x) - g (evalS x)) (g (evalS x) - f x)
      rw [sub_add_sub_cancel] at htri; linarith [htri, h1, hg_approx x hx]
end ChenChenFunctionFunctional

/-! ### Smooth Mollification Density and DeepONet Operator Universal Approximation -/

section ChenChenOperator
private lemma lp_norm_toLp_sub_le_of_bound {n : ℕ}
    {Ω_Y : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω_Y)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict Ω_Y))
    (hg : MemLp g 2 (volume.restrict Ω_Y)) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ t ∂(volume.restrict Ω_Y), |f t - g t| ≤ C) : ‖hf.toLp f - hg.toLp g‖ ≤
      ((measureUnivNNReal (volume.restrict Ω_Y) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0) : ℝ) * C := by
  have hfin_inst : IsFiniteMeasure (volume.restrict Ω_Y) :=
    ⟨by simpa using volume_lt_top_of_isBounded hΩ⟩
  refine Lp.norm_le_of_ae_bound hC ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp, hbd]
    with t hsub hf_ae hg_ae hbd_t
  rw [hsub, Pi.sub_apply, hf_ae, hg_ae, Real.norm_eq_abs]; exact hbd_t

/-- Density of `C^∞` compactly supported functions in `L²(Ω_Y)` for any bounded subset
`Ω_Y ⊆ EuclideanSpace ℝ (Fin n)` via `ContinuousMapDense` and smooth bump-function convolution. -/
theorem exists_contDiff_hasCompactSupport_lp_dist_lt {n : ℕ}
    {Ω_Y : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω_Y)
    (u : Lp ℝ 2 (volume.restrict Ω_Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      ∃ hg : MemLp g 2 (volume.restrict Ω_Y), ‖hg.toLp g - u‖ < ε := by
  have hfin := volume_lt_top_of_isBounded hΩ
  have hfin_inst : IsFiniteMeasure (volume.restrict Ω_Y) := ⟨by simpa using hfin⟩
  have hreg : (volume.restrict Ω_Y).Regular := Measure.Regular.restrict_of_measure_ne_top hfin.ne
  let Mvol : ℝ := ((measureUnivNNReal (volume.restrict Ω_Y) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0) : ℝ)
  have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨h, hh_supp, hh_elp, hh_cont, hh_mem⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hhalf_pos.ne'
  have hh_dist_le : ‖hh_mem.toLp h - u‖ ≤ ε / 2 := by
    rw [norm_sub_rev, Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub u (hh_mem.toLp h)).trans
      (ae_eq_rfl.sub hh_mem.coeFn_toLp))]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hh_elp
  let η : ℝ := (ε / 3) / (Mvol + 1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (hh_supp.uniformContinuous_of_continuous hh_cont) η (by positivity)
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := δ / 2, rOut := δ, rIn_pos := half_pos hδ_pos, rIn_lt_rOut := half_lt_self hδ_pos }
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hh_cont.locallyIntegrable
  have hg_mem : MemLp g 2 (volume.restrict Ω_Y) :=
    DeepONet.memLp_of_continuous_of_isBounded hΩ hg_smooth.continuous
  refine ⟨g, hg_smooth, φ.hasCompactSupport_normed.convolution _ hh_supp, hg_mem, ?_⟩
  have hg_lp_le : ‖hg_mem.toLp g - hh_mem.toLp h‖ ≤ Mvol * η :=
    lp_norm_toLp_sub_le_of_bound hΩ hg_mem hh_mem (by positivity) (Eventually.of_forall fun t ↦ by
      rw [← Real.dist_eq]; exact φ.dist_normed_convolution_le hh_cont.aestronglyMeasurable
        fun y hy ↦ (hδ (by simpa [dist_comm] using hy)).le)
  have hMη : Mvol * η < ε / 2 :=
    (mul_div_add_one_lt (NNReal.coe_nonneg _) (by positivity : 0 < ε / 3)).trans (by linarith)
  rw [← sub_add_sub_cancel (hg_mem.toLp g) (hh_mem.toLp h) u]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add_of_lt_of_le (lt_of_le_of_lt hg_lp_le hMη) hh_dist_le).trans_eq (add_halves ε))

private lemma lp_sum_smul_toLp_eq {n N : ℕ} {Ω_Y : Set (EuclideanSpace ℝ (Fin n))}
    (coeff : Fin N → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ∀ j, MemLp (φ j) 2 (volume.restrict Ω_Y))
    {fn : EuclideanSpace ℝ (Fin n) → ℝ} (hfn_eq : ∀ t, fn t = ∑ j, coeff j * φ j t)
    (hfn : MemLp fn 2 (volume.restrict Ω_Y)) :
    (∑ j : Fin N, coeff j • (hφ j).toLp (φ j)) = hfn.toLp fn := by
  refine Lp.ext ?_
  have h1 := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin N))
    (fun j ↦ coeff j • (hφ j).toLp (φ j))
  have hae : ∀ᵐ t ∂(volume.restrict Ω_Y), ∀ j : Fin N,
      (coeff j • (hφ j).toLp (φ j)) t = coeff j * φ j t := by
    rw [ae_all_iff]; intro j
    filter_upwards [Lp.coeFn_smul (coeff j) ((hφ j).toLp (φ j)), (hφ j).coeFn_toLp]
      with t hsm ht; rw [hsm, Pi.smul_apply, smul_eq_mul]; exact congrArg (_ * ·) ht
  refine h1.trans (EventuallyEq.trans ?_ hfn.coeFn_toLp.symm)
  filter_upwards [hae] with t ht; rw [hfn_eq t]; exact Finset.sum_congr rfl fun j _ ↦ ht j

private lemma deepONet_empty_witness {m n : ℕ} (Ω_X : Set (EuclideanSpace ℝ (Fin m))) :
    ∃ (N_j N_k N_l : ℕ) (_ : DeepONet Ω_X n N_j N_k N_l),
      (Ω_X = ∅ → N_l = 0) ∧ (Ω_X.Nonempty → 1 ≤ N_l) := by
  rcases Ω_X.eq_empty_or_nonempty with rfl | hΩXne
  · exact ⟨0, 0, 0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩,
      fun _ ↦ rfl, fun h ↦ absurd h Set.not_nonempty_empty⟩
  · obtain ⟨p₀, hp₀⟩ := hΩXne
    exact ⟨0, 0, 1, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ ↦ ⟨p₀, hp₀⟩, Fin.elim0⟩,
      fun h ↦ absurd (h ▸ hp₀) (Set.notMem_empty p₀), fun _ ↦ le_rfl⟩

private lemma deepONet_branch_family_approx {m N_j : ℕ} (hNj : 0 < N_j)
    {Ω_X : Set (EuclideanSpace ℝ (Fin m))} (hΩX_bdd : Bornology.IsBounded Ω_X)
    {K : Set C(closure Ω_X, ℝ)} (hK : IsCompact K) (f : Fin N_j → C(closure Ω_X, ℝ) → ℝ)
    (hf : ∀ j, ContinuousOn (f j) K) {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) {ε_br : ℝ}
    (hε : 0 < ε_br) : ∃ (N_k N_l : ℕ) (K_j L_j : Fin N_j → ℕ)
      (b_j : ∀ j, SigmoidalFunctional Ω_X (K_j j) (L_j j)),
      N_k = Finset.univ.sup K_j ∧ N_l = ∑ j, L_j j ∧ (Ω_X = ∅ → N_l = 0) ∧
      (Ω_X.Nonempty → 1 ≤ N_l) ∧ ∀ j, ∀ x ∈ K,
        |(b_j j).eval σ (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) - f j x| < ε_br := by
  choose K_j L_j b_j hb_empty hb_ne hb_err using fun j : Fin N_j ↦
    chenChen_functional_approx hΩX_bdd hK (hf j) hσ hε
  exact ⟨Finset.univ.sup K_j, ∑ j, L_j j, K_j, L_j, b_j, rfl, rfl,
    fun h ↦ Finset.sum_eq_zero fun j _ ↦ hb_empty j h,
    fun h ↦ le_trans (hb_ne ⟨0, hNj⟩ h) (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (L_j j))
      (Finset.mem_univ (⟨0, hNj⟩ : Fin N_j))), hb_err⟩

private lemma norm_sum_sub_smul_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {a b : Fin N → ℝ} {τ : Fin N → E} {M_τ ε_br δ : ℝ}
    (ha : ∀ j, |a j - b j| < ε_br) (hτ : ∀ j, ‖τ j‖ ≤ M_τ)
    (hbd : (N : ℝ) * (ε_br * M_τ) < δ) (hε : 0 < ε_br) :
    ‖∑ j : Fin N, a j • τ j - ∑ j : Fin N, b j • τ j‖ < δ := by
  rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans_lt ?_
  calc ∑ j : Fin N, ‖a j • τ j - b j • τ j‖
      ≤ ∑ _j : Fin N, ε_br * M_τ := Finset.sum_le_sum fun j _ ↦ by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (ha j).le (hτ j) (norm_nonneg _) hε.le
    _ = (N : ℝ) * (ε_br * M_τ) := by simp
    _ < δ := hbd

/-- Chen–Chen universal approximation for continuous operators into `C(closure Ω_Y, ℝ)`:
every continuous operator `G : K → C(closure Ω_Y, ℝ)` on a compact set `K ⊆ C(closure Ω_X, ℝ)`
is uniformly approximated within `ε > 0` by a `DeepONet Ω_X n N_j N_k N_l` with sensor locations
inside `Ω_X`. -/
theorem chenChen_operator_approx_continuous {m n : ℕ}
    {Ω_X : Set (EuclideanSpace ℝ (Fin m))} (hΩX_bdd : Bornology.IsBounded Ω_X)
    {Ω_Y : Set (EuclideanSpace ℝ (Fin n))} (hΩY_bdd : Bornology.IsBounded Ω_Y)
    {K : Set C(closure Ω_X, ℝ)} (hK : IsCompact K)
    {G : C(closure Ω_X, ℝ) → C(closure Ω_Y, ℝ)} (hG : ContinuousOn G K)
    {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_j N_k N_l : ℕ) (D : DeepONet Ω_X n N_j N_k N_l),
      (Ω_X = ∅ → N_l = 0) ∧ (Ω_X.Nonempty → 1 ≤ N_l) ∧ ∀ x ∈ K, ∀ t : closure Ω_Y,
        |D.eval σ (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) t.1 - G x t| < ε := by
  classical
  have hcomp_Y : IsCompact (closure Ω_Y) := hΩY_bdd.isCompact_closure
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · obtain ⟨N_j, N_k, N_l, D, he, hne⟩ := deepONet_empty_witness (n := n) Ω_X
    exact ⟨N_j, N_k, N_l, D, he, hne, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨N_j, hNj_pos, wTrunk, ζ, c, hc_cont, hc_approx⟩ :=
      chenChen_function_approx_pos hcomp_Y (hK.image_of_continuousOn hG) hσ (half_pos hε)
    obtain ⟨B, _, hB⟩ := hσ.exists_abs_le
    let f : Fin N_j → C(closure Ω_X, ℝ) → ℝ := fun j x ↦
      if hx : x ∈ K then c ⟨G x, Set.mem_image_of_mem G hx⟩ j else 0
    have hf_cont : ∀ j : Fin N_j, ContinuousOn (f j) K := fun j ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [show K.domRestrict (f j) = fun x : K ↦ c ⟨G x.1, Set.mem_image_of_mem G x.2⟩ j by
        ext x; simp [f]]
      exact (continuous_apply j).comp (hc_cont.comp
        (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hG) _))
    let ε_br : ℝ := (ε / 2) / ((N_j : ℝ) * B + 1)
    obtain ⟨_, _, K_j, L_j, b_j, rfl, rfl, h_empty, h_ne, hb_err⟩ :=
      deepONet_branch_family_approx hNj_pos hΩX_bdd hK f hf_cont hσ (by positivity : 0 < ε_br)
    refine ⟨N_j, Finset.univ.sup K_j, ∑ j, L_j j, DeepONet.ofProductFamily b_j wTrunk ζ,
      h_empty, h_ne, fun x hx t ↦ ?_⟩
    rw [DeepONet.eval_ofProductFamily]
    let y : G '' K := ⟨G x, Set.mem_image_of_mem G hx⟩
    have h1 : |∑ j : Fin N_j, (b_j j).eval σ (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) *
          σ (⟪wTrunk j, t.1⟫_ℝ + ζ j) -
        ∑ j : Fin N_j, f j x * σ (⟪wTrunk j, t.1⟫_ℝ + ζ j)| < ε / 2 := by
      simpa only [Real.norm_eq_abs, smul_eq_mul] using
        norm_sum_sub_smul_lt (E := ℝ) (fun j ↦ hb_err j x hx) (fun j ↦ by
          rw [Real.norm_eq_abs]; exact hB _)
          (by rw [show (N_j : ℝ) * (ε_br * B) = ((N_j : ℝ) * B) * ((ε / 2) / ((N_j : ℝ) * B + 1))
                from by dsimp [ε_br]; ring]; exact mul_div_add_one_lt (by positivity) (half_pos hε))
          (by positivity)
    have htrunk : (SigmoidalNet.mk (c y) wTrunk ζ).eval σ t.1 =
        ∑ j : Fin N_j, f j x * σ (⟪wTrunk j, t.1⟫_ℝ + ζ j) := by
      simp only [SigmoidalNet.eval_apply, f, hx, dite_true, y]
    have h2 := hc_approx y t; rw [htrunk] at h2
    have htri := abs_add_le (∑ j : Fin N_j, (b_j j).eval σ
        (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) * σ (⟪wTrunk j, t.1⟫_ℝ + ζ j) -
        ∑ j : Fin N_j, f j x * σ (⟪wTrunk j, t.1⟫_ℝ + ζ j))
      (∑ j : Fin N_j, f j x * σ (⟪wTrunk j, t.1⟫_ℝ + ζ j) - G x t)
    rw [sub_add_sub_cancel] at htri; linarith [htri, h1, h2]

/-- Chen–Chen universal approximation for continuous operators into `Lp ℝ 2 (volume.restrict Ω_Y)`:
every continuous operator `G : K → Lp ℝ 2 (volume.restrict Ω_Y)` on a compact set
`K ⊆ C(closure Ω_X, ℝ)` (for bounded `Ω_X` and `Ω_Y`) is uniformly approximated within `ε > 0`
in `L²(Ω_Y)` by a `DeepONet Ω_X n N_j N_k N_l` with sensor locations inside `Ω_X`. -/
theorem chenChen_operator_approx_lp {m n : ℕ}
    {Ω_X : Set (EuclideanSpace ℝ (Fin m))} (hΩX_bdd : Bornology.IsBounded Ω_X)
    {Ω_Y : Set (EuclideanSpace ℝ (Fin n))} (hΩY_bdd : Bornology.IsBounded Ω_Y)
    {K : Set C(closure Ω_X, ℝ)} (hK : IsCompact K)
    {G : C(closure Ω_X, ℝ) → Lp ℝ 2 (volume.restrict Ω_Y)} (hG : ContinuousOn G K)
    {σ : ℝ → ℝ} (hσ : IsBoundedSigmoidal σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_j N_k N_l : ℕ) (D : DeepONet Ω_X n N_j N_k N_l),
      (Ω_X = ∅ → N_l = 0) ∧ (Ω_X.Nonempty → 1 ≤ N_l) ∧
      ∀ x ∈ K, ‖D.evalLp hσ.continuous
        (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) hΩY_bdd - G x‖ < ε := by
  classical
  have hcomp_X : CompactSpace (closure Ω_X) :=
    isCompact_iff_compactSpace.mp hΩX_bdd.isCompact_closure
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · obtain ⟨N_j, N_k, N_l, D, he, hne⟩ := deepONet_empty_witness (n := n) Ω_X
    exact ⟨N_j, N_k, N_l, D, he, hne, fun _ hx ↦ False.elim hx⟩
  · have hcomp_Y : IsCompact (closure Ω_Y) := hΩY_bdd.isCompact_closure
    have hfin_inst : IsFiniteMeasure (volume.restrict Ω_Y) :=
      ⟨by simpa using volume_lt_top_of_isBounded hΩY_bdd⟩
    let Mvol : ℝ := ((measureUnivNNReal (volume.restrict Ω_Y) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0) : ℝ)
    obtain ⟨δ_K, hδK_pos, hδK⟩ :=
      uniformContinuousOn_of_continuousOn_compact_metric hK hG (by positivity : 0 < ε / 4)
    obtain ⟨R, _, xNet, ψ, hψ_cont, hψ_nonneg, hψ_sum, hψ_supp⟩ :=
      exists_continuous_partition_of_unity_of_isCompact hK hKne hδK_pos
    choose gSmooth hg_smooth _ hg_mem hg_dist using fun r : Fin R ↦
      exists_contDiff_hasCompactSupport_lp_dist_lt hΩY_bdd (G (xNet r).1)
        (by positivity : 0 < ε / 4)
    let gMap : Fin R → C(closure Ω_Y, ℝ) := fun r ↦
      ⟨fun t ↦ gSmooth r t.1, (hg_smooth r).continuous.comp continuous_subtype_val⟩
    let η_Y : ℝ := (ε / 4) / (Mvol + 1)
    obtain ⟨N_j, hNj_pos, wTrunk, ζ, c, _, hc_approx⟩ :=
      chenChen_function_approx_pos hcomp_Y (Set.finite_range gMap).isCompact hσ
        (by positivity : 0 < η_Y)
    obtain ⟨B, _, hB⟩ := hσ.exists_abs_le
    let f : Fin N_j → C(closure Ω_X, ℝ) → ℝ := fun j x ↦
      if hx : x ∈ K then ∑ r : Fin R, ψ r ⟨x, hx⟩ * c ⟨gMap r, Set.mem_range_self r⟩ j else 0
    have hf_cont : ∀ j : Fin N_j, ContinuousOn (f j) K := fun j ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : K.domRestrict (f j) = fun x : K ↦
          ∑ r : Fin R, ψ r x * c ⟨gMap r, Set.mem_range_self r⟩ j := by ext x; simp [f]
      rw [hres]; fun_prop
    let ε_br : ℝ := (ε / 4) / ((N_j : ℝ) * (Mvol * B) + 1)
    obtain ⟨_, _, K_j, L_j, b_j, rfl, rfl, h_empty, h_ne, hb_err⟩ :=
      deepONet_branch_family_approx hNj_pos hΩX_bdd hK f hf_cont hσ (by positivity : 0 < ε_br)
    let D := DeepONet.ofProductFamily b_j wTrunk ζ
    let φTrunk : Fin N_j → EuclideanSpace ℝ (Fin n) → ℝ := fun j t ↦ σ (⟪wTrunk j, t⟫_ℝ + ζ j)
    have hτ_mem : ∀ j : Fin N_j, MemLp (φTrunk j) 2 (volume.restrict Ω_Y) := fun j ↦
      DeepONet.memLp_of_continuous_of_isBounded hΩY_bdd
        (hσ.continuous.comp ((continuous_const.inner continuous_id).add continuous_const))
    let τ : Fin N_j → Lp ℝ 2 (volume.restrict Ω_Y) := fun j ↦ (hτ_mem j).toLp (φTrunk j)
    have hτ_norm : ∀ j : Fin N_j, ‖τ j‖ ≤ Mvol * B := fun j ↦
      Lp.norm_le_of_ae_bound (by positivity : 0 ≤ B) (by
        filter_upwards [(hτ_mem j).coeFn_toLp] with t ht; rw [ht, Real.norm_eq_abs]; exact hB _)
    refine ⟨N_j, Finset.univ.sup K_j, ∑ j, L_j j, D, h_empty, h_ne, fun x hx ↦ ?_⟩
    have hD_lp : D.evalLp hσ.continuous
        (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) hΩY_bdd =
        ∑ j : Fin N_j, (b_j j).eval σ (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) • τ j :=
      (lp_sum_smul_toLp_eq _ φTrunk hτ_mem (fun t ↦ by
        dsimp only [D]; rw [DeepONet.eval_ofProductFamily])
        (D.memLp_eval hσ.continuous _ hΩY_bdd)).symm
    let U_x : Lp ℝ 2 (volume.restrict Ω_Y) := ∑ j : Fin N_j, f j x • τ j
    have hDU_lt : ‖D.evalLp hσ.continuous
        (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) hΩY_bdd - U_x‖ < ε / 4 := by
      rw [hD_lp]; exact norm_sum_sub_smul_lt (fun j ↦ hb_err j x hx) hτ_norm (by
        rw [show (N_j : ℝ) * (ε_br * (Mvol * B)) = ((N_j : ℝ) * (Mvol * B)) *
          ((ε / 4) / ((N_j : ℝ) * (Mvol * B) + 1)) from by dsimp [ε_br]; ring]
        exact mul_div_add_one_lt (by positivity) (by positivity)) (by positivity)
    let approx : Fin R → Lp ℝ 2 (volume.restrict Ω_Y) := fun r ↦
      ∑ j : Fin N_j, c ⟨gMap r, Set.mem_range_self r⟩ j • τ j
    have hU_eq : U_x = ∑ r : Fin R, ψ r ⟨x, hx⟩ • approx r := by
      dsimp [U_x, approx]; simp_rw [f, hx, dite_true, Finset.sum_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    have happrox_g : ∀ r : Fin R, ‖approx r - (hg_mem r).toLp (gSmooth r)‖ < ε / 4 := fun r ↦ by
      let fn_r : EuclideanSpace ℝ (Fin n) → ℝ := fun t ↦
        ∑ j : Fin N_j, c ⟨gMap r, Set.mem_range_self r⟩ j * φTrunk j t
      have hfn_mem : MemLp fn_r 2 (volume.restrict Ω_Y) := DeepONet.memLp_of_continuous_of_isBounded
        hΩY_bdd (by dsimp [fn_r, φTrunk]; have hσc := hσ.continuous; fun_prop)
      dsimp only [approx]; rw [lp_sum_smul_toLp_eq _ φTrunk hτ_mem (fun _ ↦ rfl) hfn_mem]
      calc ‖hfn_mem.toLp fn_r - (hg_mem r).toLp (gSmooth r)‖
          ≤ Mvol * η_Y := lp_norm_toLp_sub_le_of_bound hΩY_bdd hfn_mem (hg_mem r) (by positivity)
              (ae_mono (Measure.restrict_mono subset_closure le_rfl) (by
                filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with t ht
                exact (hc_approx ⟨gMap r, Set.mem_range_self r⟩ ⟨t, ht⟩).le))
        _ < ε / 4 := mul_div_add_one_lt (NNReal.coe_nonneg _) (by positivity)
    have hUG_lt : ‖U_x - G x‖ < 3 * ε / 4 := by
      rw [hU_eq]; refine norm_sum_smul_sub_lt_of_convex Finset.univ (fun r ↦ ψ r ⟨x, hx⟩)
        (fun r _ ↦ hψ_nonneg r ⟨x, hx⟩) (hψ_sum ⟨x, hx⟩) approx (G x) (3 * ε / 4)
        fun r _ hpos ↦ ?_
      have hn1 := norm_add_le (approx r - (hg_mem r).toLp (gSmooth r))
        ((hg_mem r).toLp (gSmooth r) - G (xNet r).1)
      have hn2 := norm_add_le (approx r - G (xNet r).1) (G (xNet r).1 - G x)
      rw [sub_add_sub_cancel] at hn1 hn2
      linarith [hn1, hn2, happrox_g r, hg_dist r, show ‖G (xNet r).1 - G x‖ < ε / 4 by
        rw [← dist_eq_norm, dist_comm]
        exact hδK x hx (xNet r).1 (xNet r).2 (hψ_supp r ⟨x, hx⟩ hpos)]
    have htri := norm_add_le (D.evalLp hσ.continuous
      (fun p : Ω_X ↦ x ⟨p.1, subset_closure p.2⟩) hΩY_bdd - U_x) (U_x - G x)
    rw [sub_add_sub_cancel] at htri; linarith [htri, hDU_lt, hUG_lt]
end ChenChenOperator

/-! ### Positive and Negative Witnesses -/

section Witnesses
private lemma isCompact_unitIntervalEuclid :
    IsCompact ((fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u)) '' Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id))

/-- Positive witness: `Real.sigmoid` satisfies `IsBoundedSigmoidal`. -/
theorem isBoundedSigmoidal_sigmoid : IsBoundedSigmoidal Real.sigmoid :=
  isSigmoidal_sigmoid.isBoundedSigmoidal

/-- Positive witness: single-hidden-layer `Real.sigmoid` networks are dense in `C([0, 1], ℝ)`. -/
theorem topologicalClosure_span_sigmoid_unitInterval_eq_top :
    let K₁ := (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u)) '' Set.Icc (0 : ℝ) 1
    (sigmoidalSpan K₁ Real.sigmoid isSigmoidal_sigmoid.continuous).topologicalClosure = ⊤ := by
  intro K₁; exact topologicalClosure_span_sigmoidal_eq_top isCompact_unitIntervalEuclid
    isBoundedSigmoidal_sigmoid

/-- Negative witness: the constant zero activation fails `IsBoundedSigmoidal`. -/
theorem not_isBoundedSigmoidal_const_zero : ¬ IsBoundedSigmoidal (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦ by
  have h1 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop; norm_num at h1

/-- Negative witness: the linear span of `σ = fun _ ↦ 0` neurons is not dense in
`C([0, 1], ℝ)`. -/
theorem topologicalClosure_span_const_zero_ne_top :
    let K₁ := (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u)) '' Set.Icc (0 : ℝ) 1
    (sigmoidalSpan K₁ (fun _ : ℝ ↦ (0 : ℝ)) continuous_const).topologicalClosure ≠ ⊤ := by
  intro K₁ htop
  have hcomp_sp : CompactSpace K₁ := isCompact_iff_compactSpace.mp isCompact_unitIntervalEuclid
  let z : ℝ → ℝ := fun _ ↦ 0; have hz : Continuous z := continuous_const
  have h1_mem : (1 : C(K₁, ℝ)) ∈ (sigmoidalSpan K₁ z hz).topologicalClosure := by rw [htop]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at h1_mem
  obtain ⟨g, hg, hdist⟩ := h1_mem (1 / 2) (by norm_num)
  obtain ⟨N_j, net, rfl⟩ := (mem_sigmoidalSpan_iff_exists_sigmoidalNet K₁ hz g).mp hg
  have hdist0 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := (1 : C(K₁, ℝ)))
    (g := net.toContinuousMapOn K₁ hz) ⟨0, ⟨0, Set.left_mem_Icc.mpr zero_le_one,
      by ext i; fin_cases i; rfl⟩⟩) hdist
  simp [z] at hdist0; norm_num at hdist0

/-- Direct approximation failure witness for `σ = fun _ ↦ 0` on `[0, 1]`. -/
theorem exists_not_approx_const_zero :
    let K₁ := (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u)) '' Set.Icc (0 : ℝ) 1
    ∃ f : C(K₁, ℝ), ∃ ε > 0, ∀ (N_j : ℕ) (net : SigmoidalNet 1 N_j),
      ∃ t : K₁, ε ≤ |net.eval (fun _ ↦ 0) t.1 - f t| := by
  intro K₁
  refine ⟨1, 1 / 2, by norm_num, fun N_j net ↦ ⟨⟨0, ⟨0, Set.left_mem_Icc.mpr zero_le_one,
    by ext i; fin_cases i; rfl⟩⟩, ?_⟩⟩
  simp [SigmoidalNet.eval_apply]; norm_num
end Witnesses
end NeuralNetwork
