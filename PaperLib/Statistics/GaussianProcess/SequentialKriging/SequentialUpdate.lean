module

public import PaperLib.Statistics.GaussianProcess.SequentialKriging.OneStepUpdate

import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Recursive Sequential Kriging Along Adaptive Observation Sequences

This module develops recursive multi-step sequential Gaussian process conditioning (kriging)
along adaptive observation sequences and identifies the recursive conditional moments with batch
kriging predictors under standard Lean axioms:

1. **Named Family Step Updates**: `ProbabilityTheory.krigingStepMean`,
   `ProbabilityTheory.krigingStepCov`, `ProbabilityTheory.IsCondIndepGaussianFamily.snoc_obs_step`,
   continuity and covariance-kernel preservation, and batch step identification
   `ProbabilityTheory.IsCondIndepGaussianFamily.snoc_obs_with_gpKriging`.
2. **Adaptive Observation Filtration and Recursive Conditional Moments**:
   `ProbabilityTheory.seqObsFiltration`, `ProbabilityTheory.seqCondCov`,
   `ProbabilityTheory.seqCondMean`, continuity and kernel preservation along the horizon `n`, and
   inductive conditional Gaussianity `ProbabilityTheory.isCondIndepGaussianFamily_seqCond`.
3. **Batch Kriging Identification**: `ProbabilityTheory.seqObsCount`,
   `ProbabilityTheory.seqObsSubIdx`, `ProbabilityTheory.seqObsSites`,
   `ProbabilityTheory.seqObsVals`, `ProbabilityTheory.seqCondCov_eq_gpKrigingCov`, and
   `ProbabilityTheory.seqCondMean_ae_eq_gpKrigingMean`.

## Main declarations

* `ProbabilityTheory.krigingStepMean`, `ProbabilityTheory.krigingStepCov`,
  `ProbabilityTheory.IsCondIndepGaussianFamily.snoc_obs_step`,
  `ProbabilityTheory.IsCondIndepGaussianFamily.snoc_obs_with_gpKriging`.
* `ProbabilityTheory.seqObsFiltration`, `ProbabilityTheory.seqCondCov`,
  `ProbabilityTheory.seqCondMean`, `ProbabilityTheory.isCondIndepGaussianFamily_seqCond`.
* `ProbabilityTheory.seqObsCount`, `ProbabilityTheory.seqObsSubIdx`,
  `ProbabilityTheory.seqObsSites`, `ProbabilityTheory.seqObsVals`,
  `ProbabilityTheory.seqCondCov_eq_gpKrigingCov`,
  `ProbabilityTheory.seqCondMean_ae_eq_gpKrigingMean`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Recursive sequential kriging along adaptive observation sequences -/

section SequentialSequence

/-- One-step family conditional mean update when component `k₀` is observed at random site
`Z : Ω → T k₀` with observed value `Y : Ω → ℝ`. -/
@[expose] noncomputable def krigingStepMean {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ : ∀ k : α, Ω → T k → ℝ) (K : ∀ k : α, Ω → T k → T k → ℝ)
    (k₀ : α) (Z : Ω → T k₀) (Y : Ω → ℝ) (k : α) (ω : Ω) (s : T k) : ℝ :=
  if hk : k = k₀ then
    krigingUpdateMean (μ k₀ ω) (K k₀ ω) (Z ω) (Y ω) (hk ▸ s)
  else μ k ω s

/-- Definitional expansion of `ProbabilityTheory.krigingStepMean`. -/
theorem krigingStepMean_def {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ : ∀ k : α, Ω → T k → ℝ) (K : ∀ k : α, Ω → T k → T k → ℝ)
    (k₀ : α) (Z : Ω → T k₀) (Y : Ω → ℝ) :
    krigingStepMean μ K k₀ Z Y = fun k ω s ↦
      if hk : k = k₀ then
        krigingUpdateMean (μ k₀ ω) (K k₀ ω) (Z ω) (Y ω) (hk ▸ s)
      else μ k ω s := rfl

/-- Evaluation of `ProbabilityTheory.krigingStepMean` on the observed component `k₀`. -/
@[simp, grind =]
theorem krigingStepMean_self {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ : ∀ k : α, Ω → T k → ℝ) (K : ∀ k : α, Ω → T k → T k → ℝ)
    (k₀ : α) (Z : Ω → T k₀) (Y : Ω → ℝ) (ω : Ω) (s : T k₀) :
    krigingStepMean μ K k₀ Z Y k₀ ω s =
      krigingUpdateMean (μ k₀ ω) (K k₀ ω) (Z ω) (Y ω) s := by
  simp [krigingStepMean]

/-- Evaluation of `ProbabilityTheory.krigingStepMean` on an unobserved component `k ≠ k₀`. -/
@[simp, grind =]
theorem krigingStepMean_of_ne {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ : ∀ k : α, Ω → T k → ℝ) (K : ∀ k : α, Ω → T k → T k → ℝ)
    {k k₀ : α} (hk : k ≠ k₀) (Z : Ω → T k₀) (Y : Ω → ℝ) (ω : Ω) (s : T k) :
    krigingStepMean μ K k₀ Z Y k ω s = μ k ω s := by
  simp [krigingStepMean, hk]

/-- One-step family conditional covariance update when component `k₀` is observed at random site
`Z : Ω → T k₀`. -/
@[expose] noncomputable def krigingStepCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K : ∀ k : α, Ω → T k → T k → ℝ)
    (k₀ : α) (Z : Ω → T k₀) (k : α) (ω : Ω) (s t : T k) : ℝ :=
  if hk : k = k₀ then
    krigingUpdateCov (K k₀ ω) (Z ω) (hk ▸ s) (hk ▸ t)
  else K k ω s t

/-- Definitional expansion of `ProbabilityTheory.krigingStepCov`. -/
theorem krigingStepCov_def {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K : ∀ k : α, Ω → T k → T k → ℝ) (k₀ : α) (Z : Ω → T k₀) :
    krigingStepCov K k₀ Z = fun k ω s t ↦
      if hk : k = k₀ then
        krigingUpdateCov (K k₀ ω) (Z ω) (hk ▸ s) (hk ▸ t)
      else K k ω s t := rfl

/-- Evaluation of `ProbabilityTheory.krigingStepCov` on the observed component `k₀`. -/
@[simp, grind =]
theorem krigingStepCov_self {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K : ∀ k : α, Ω → T k → T k → ℝ)
    (k₀ : α) (Z : Ω → T k₀) (ω : Ω) (s t : T k₀) :
    krigingStepCov K k₀ Z k₀ ω s t =
      krigingUpdateCov (K k₀ ω) (Z ω) s t := by
  simp [krigingStepCov]

/-- Evaluation of `ProbabilityTheory.krigingStepCov` on an unobserved component `k ≠ k₀`. -/
@[simp, grind =]
theorem krigingStepCov_of_ne {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K : ∀ k : α, Ω → T k → T k → ℝ)
    {k k₀ : α} (hk : k ≠ k₀) (Z : Ω → T k₀) (ω : Ω) (s t : T k) :
    krigingStepCov K k₀ Z k ω s t = K k ω s t := by
  simp [krigingStepCov, hk]

/-- Named-operator form of `IsCondIndepGaussianFamily.snoc_obs`. -/
theorem IsCondIndepGaussianFamily.snoc_obs_step {α Ω : Type*} [Fintype α] [DecidableEq α]
    {T : α → Type*} {mΩ m : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    (k₀ : α) [PseudoMetricSpace (T k₀)] [SecondCountableTopology (T k₀)]
    [MeasurableSpace (T k₀)] [BorelSpace (T k₀)]
    (hf_cont : ∀ ω, Continuous (f k₀ · ω))
    (hμ_cont : ∀ ω, Continuous (μ_cond k₀ ω))
    (hK_cont : ∀ ω, Continuous (Function.uncurry (K_cond k₀ ω)))
    {Z : Ω → T k₀} (hZ : Measurable[m] Z)
    {Y : Ω → ℝ} (hY_eq : ∀ ω, Y ω = f k₀ (Z ω) ω) (hY_meas : Measurable[mΩ] Y) :
    IsCondIndepGaussianFamily (m ⊔ MeasurableSpace.comap Y inferInstance) f
      (krigingStepMean μ_cond K_cond k₀ Z Y) (krigingStepCov K_cond k₀ Z) P :=
  h.snoc_obs k₀ hf_cont hμ_cont hK_cont hZ hY_eq hY_meas

/-- Continuity preservation for `krigingStepMean`. -/
theorem continuous_krigingStepMean {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    [∀ k, TopologicalSpace (T k)]
    {μ : ∀ k : α, Ω → T k → ℝ} {K : ∀ k : α, Ω → T k → T k → ℝ}
    (hμ_cont : ∀ k ω, Continuous (μ k ω))
    (k₀ : α) (hK_cont : ∀ ω, Continuous (Function.uncurry (K k₀ ω)))
    (Z : Ω → T k₀) (Y : Ω → ℝ) (k : α) (ω : Ω) :
    Continuous (krigingStepMean μ K k₀ Z Y k ω) := by
  by_cases hk : k = k₀
  · subst hk
    have heq : krigingStepMean μ K k Z Y k ω =
        krigingUpdateMean (μ k ω) (K k ω) (Z ω) (Y ω) := by
      ext s; exact krigingStepMean_self μ K k Z Y ω s
    rw [heq]
    exact continuous_krigingUpdateMean (hμ_cont k ω) (hK_cont ω) (Z ω) (Y ω)
  · have heq : krigingStepMean μ K k₀ Z Y k ω = μ k ω := by
      ext s; exact krigingStepMean_of_ne μ K hk Z Y ω s
    rw [heq]
    exact hμ_cont k ω

/-- Joint continuity preservation for `krigingStepCov`. -/
theorem continuous_krigingStepCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    [∀ k, TopologicalSpace (T k)]
    {K : ∀ k : α, Ω → T k → T k → ℝ}
    (hK_cont : ∀ k ω, Continuous (Function.uncurry (K k ω)))
    (k₀ : α) (Z : Ω → T k₀) (k : α) (ω : Ω) :
    Continuous (Function.uncurry (krigingStepCov K k₀ Z k ω)) := by
  by_cases hk : k = k₀
  · subst hk
    have heq : krigingStepCov K k Z k ω = krigingUpdateCov (K k ω) (Z ω) := by
      ext s t; exact krigingStepCov_self K k Z ω s t
    rw [heq]
    exact continuous_krigingUpdateCov (hK_cont k ω) (Z ω)
  · have heq : krigingStepCov K k₀ Z k ω = K k ω := by
      ext s t; exact krigingStepCov_of_ne K hk Z ω s t
    rw [heq]
    exact hK_cont k ω

/-- Covariance-kernel preservation for `krigingStepCov`. -/
theorem isCovarianceKernel_krigingStepCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K : ∀ k : α, Ω → T k → T k → ℝ}
    (hK_cov : ∀ k ω, IsCovarianceKernel (K k ω))
    (k₀ : α) (Z : Ω → T k₀) (k : α) (ω : Ω) :
    IsCovarianceKernel (krigingStepCov K k₀ Z k ω) := by
  by_cases hk : k = k₀
  · subst hk
    have heq : krigingStepCov K k Z k ω = krigingUpdateCov (K k ω) (Z ω) := by
      ext s t; exact krigingStepCov_self K k Z ω s t
    rw [heq]
    exact isCovarianceKernel_krigingUpdateCov (hK_cov k ω) (Z ω)
  · have heq : krigingStepCov K k₀ Z k ω = K k ω := by
      ext s t; exact krigingStepCov_of_ne K hk Z ω s t
    rw [heq]
    exact hK_cov k ω

/-- Pointwise agreement of `krigingStepCov` with `gpKrigingCov` under `Fin.snoc` whenever `K_cond`
agrees with `gpKrigingCov` on `x ω`. -/
theorem krigingStepCov_eq_gpKrigingCov_of_eq {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (k₀ : α) (Z : Ω → T k₀)
    {N : ℕ} {K₀ : T k₀ → T k₀ → ℝ} (hK₀ : IsCovarianceKernel K₀)
    (x : Ω → Fin N → T k₀)
    (hK_eq : ∀ ω, K_cond k₀ ω = gpKrigingCov K₀ (x ω)) (ω : Ω) (s t : T k₀) :
    krigingStepCov K_cond k₀ Z k₀ ω s t = gpKrigingCov K₀ (Fin.snoc (x ω) (Z ω)) s t := by
  rw [krigingStepCov_self, hK_eq ω, krigingUpdateCov_gpKrigingCov hK₀ (x ω) (Z ω) s t]

/-- Almost-sure and pointwise identification of one-step sequential kriging updates with batch
kriging predictors `gpKrigingCov` and `gpKrigingMean` under `Fin.snoc`, using degenerate conditional
variance collapse (`ae_eq_mean_of_condCov_eq_zero`) at `Z ω`. -/
theorem IsCondIndepGaussianFamily.snoc_obs_with_gpKriging {α Ω : Type*} [Fintype α] [DecidableEq α]
    {T : α → Type*} {mΩ m : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    (k₀ : α) [PseudoMetricSpace (T k₀)] [SecondCountableTopology (T k₀)]
    [MeasurableSpace (T k₀)] [BorelSpace (T k₀)]
    (hf_cont : ∀ ω, Continuous (f k₀ · ω))
    (hμ_cont : ∀ ω, Continuous (μ_cond k₀ ω))
    (hK_cont : ∀ ω, Continuous (Function.uncurry (K_cond k₀ ω)))
    {Z : Ω → T k₀} (hZ : Measurable[m] Z)
    {Y : Ω → ℝ} (hY_eq : ∀ ω, Y ω = f k₀ (Z ω) ω)
    {N : ℕ} {m₀ : T k₀ → ℝ} {K₀ : T k₀ → T k₀ → ℝ} (hK₀ : IsCovarianceKernel K₀)
    (x : Ω → Fin N → T k₀) (y : Ω → Fin N → ℝ)
    (hμ_eq : ∀ᵐ ω ∂P, μ_cond k₀ ω = gpKrigingMean m₀ K₀ (x ω) (y ω))
    (hK_eq : ∀ᵐ ω ∂P, K_cond k₀ ω = gpKrigingCov K₀ (x ω)) :
    (∀ᵐ ω ∂P, ∀ s t,
      krigingStepCov K_cond k₀ Z k₀ ω s t = gpKrigingCov K₀ (Fin.snoc (x ω) (Z ω)) s t) ∧
    (∀ᵐ ω ∂P, ∀ s,
      krigingStepMean μ_cond K_cond k₀ Z Y k₀ ω s =
        gpKrigingMean m₀ K₀ (Fin.snoc (x ω) (Z ω)) (Fin.snoc (y ω) (Y ω)) s) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hK_eq] with ω hKω s t
    rw [krigingStepCov_self, hKω, krigingUpdateCov_gpKrigingCov hK₀ (x ω) (Z ω) s t]
  · have hdeg := h.ae_eq_mean_of_condCov_eq_zero k₀ hf_cont hμ_cont hK_cont hZ
    filter_upwards [hμ_eq, hK_eq, hdeg] with ω hμω hKω h0 s
    have hcons : gpKrigingCov K₀ (x ω) (Z ω) (Z ω) = 0 →
        Y ω = gpKrigingMean m₀ K₀ (x ω) (y ω) (Z ω) := by
      intro hcov0
      rw [hY_eq ω, ← congrFun hμω (Z ω)]
      exact h0 (by rw [hKω]; exact hcov0)
    rw [krigingStepMean_self, hμω, hKω,
      krigingUpdateMean_gpKrigingMean m₀ hK₀ (x ω) (Z ω) (y ω) (Y ω) hcons s]

/-- Filtration generated by an initial σ-algebra `m₀` and a sequence of real-valued observations
`obsVal : ℕ → Ω → ℝ`. -/
@[instance_reducible, expose] def seqObsFiltration {Ω : Type*} (m₀ : MeasurableSpace Ω)
    (obsVal : ℕ → Ω → ℝ) : ℕ → MeasurableSpace Ω
  | 0 => m₀
  | n + 1 => seqObsFiltration m₀ obsVal n ⊔ MeasurableSpace.comap (obsVal n) inferInstance

/-- Base step of `ProbabilityTheory.seqObsFiltration`. -/
@[simp, grind =]
theorem seqObsFiltration_zero {Ω : Type*} (m₀ : MeasurableSpace Ω) (obsVal : ℕ → Ω → ℝ) :
    seqObsFiltration m₀ obsVal 0 = m₀ := rfl

/-- Recursive step of `ProbabilityTheory.seqObsFiltration`. -/
@[simp, grind =]
theorem seqObsFiltration_succ {Ω : Type*} (m₀ : MeasurableSpace Ω) (obsVal : ℕ → Ω → ℝ)
    (n : ℕ) :
    seqObsFiltration m₀ obsVal (n + 1) =
      seqObsFiltration m₀ obsVal n ⊔ MeasurableSpace.comap (obsVal n) inferInstance := rfl

/-- Monotonicity of `seqObsFiltration m₀ obsVal` in the observation horizon `n : ℕ`. -/
theorem seqObsFiltration_mono {Ω : Type*} (m₀ : MeasurableSpace Ω) (obsVal : ℕ → Ω → ℝ) :
    Monotone (seqObsFiltration m₀ obsVal) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

/-- Upper bound `seqObsFiltration m₀ obsVal n ≤ mΩ` when `m₀ ≤ mΩ` and every `obsVal n` is
`mΩ`-measurable. -/
theorem seqObsFiltration_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ mΩ) {obsVal : ℕ → Ω → ℝ} (hY : ∀ n, Measurable[mΩ] (obsVal n)) (n : ℕ) :
    seqObsFiltration m₀ obsVal n ≤ mΩ := by
  induction n with
  | zero => exact hm₀
  | succ n ih => exact sup_le ih (hY n).comap_le

/-- Recursive sequential kriging conditional covariance along a sequence of component indices
`obsIdx : ℕ → α` and observation sites `obsSite : ∀ n, Ω → T (obsIdx n)`. -/
@[expose] noncomputable def seqCondCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, Ω → T k → T k → ℝ)
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) :
    ℕ → ∀ k : α, Ω → T k → T k → ℝ
  | 0 => K₀
  | n + 1 =>
    krigingStepCov (seqCondCov K₀ obsIdx obsSite n) (obsIdx n) (obsSite n)

/-- Recursive sequential kriging conditional mean along a sequence of component indices
`obsIdx : ℕ → α`, observation sites `obsSite : ∀ n, Ω → T (obsIdx n)`, and observation values
`obsVal : ℕ → Ω → ℝ`. -/
@[expose] noncomputable def seqCondMean {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ₀ : ∀ k : α, Ω → T k → ℝ) (K₀ : ∀ k : α, Ω → T k → T k → ℝ)
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (obsVal : ℕ → Ω → ℝ) : ℕ → ∀ k : α, Ω → T k → ℝ
  | 0 => μ₀
  | n + 1 =>
    krigingStepMean (seqCondMean μ₀ K₀ obsIdx obsSite obsVal n)
      (seqCondCov K₀ obsIdx obsSite n) (obsIdx n) (obsSite n) (obsVal n)

/-- Base step of `ProbabilityTheory.seqCondMean`. -/
@[simp, grind =]
theorem seqCondMean_zero {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ₀ : ∀ k : α, Ω → T k → ℝ) (K₀ : ∀ k : α, Ω → T k → T k → ℝ)
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ) :
    seqCondMean μ₀ K₀ obsIdx obsSite obsVal 0 = μ₀ := rfl

/-- Recursive step of `ProbabilityTheory.seqCondMean`. -/
@[simp, grind =]
theorem seqCondMean_succ {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ₀ : ∀ k : α, Ω → T k → ℝ) (K₀ : ∀ k : α, Ω → T k → T k → ℝ)
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ) (n : ℕ) :
    seqCondMean μ₀ K₀ obsIdx obsSite obsVal (n + 1) =
      krigingStepMean (seqCondMean μ₀ K₀ obsIdx obsSite obsVal n)
        (seqCondCov K₀ obsIdx obsSite n) (obsIdx n) (obsSite n) (obsVal n) := rfl

/-- Base step of `ProbabilityTheory.seqCondCov`. -/
@[simp, grind =]
theorem seqCondCov_zero {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, Ω → T k → T k → ℝ)
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) :
    seqCondCov K₀ obsIdx obsSite 0 = K₀ := rfl

/-- Recursive step of `ProbabilityTheory.seqCondCov`. -/
@[simp, grind =]
theorem seqCondCov_succ {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, Ω → T k → T k → ℝ)
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (n : ℕ) :
    seqCondCov K₀ obsIdx obsSite (n + 1) =
      krigingStepCov (seqCondCov K₀ obsIdx obsSite n) (obsIdx n) (obsSite n) := rfl

/-- Joint continuity preservation along `seqCondCov`. -/
theorem continuous_seqCondCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    [∀ k, TopologicalSpace (T k)]
    {K₀ : ∀ k : α, Ω → T k → T k → ℝ}
    (hK₀ : ∀ k ω, Continuous (Function.uncurry (K₀ k ω)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (n : ℕ) (k : α) (ω : Ω) :
    Continuous (Function.uncurry (seqCondCov K₀ obsIdx obsSite n k ω)) := by
  induction n generalizing k ω with
  | zero => exact hK₀ k ω
  | succ n ih => exact continuous_krigingStepCov ih (obsIdx n) (obsSite n) k ω

/-- Pathwise continuity preservation along `seqCondMean`. -/
theorem continuous_seqCondMean {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    [∀ k, TopologicalSpace (T k)]
    {μ₀ : ∀ k : α, Ω → T k → ℝ} {K₀ : ∀ k : α, Ω → T k → T k → ℝ}
    (hμ₀ : ∀ k ω, Continuous (μ₀ k ω))
    (hK₀ : ∀ k ω, Continuous (Function.uncurry (K₀ k ω)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ)
    (n : ℕ) (k : α) (ω : Ω) :
    Continuous (seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω) := by
  induction n generalizing k ω with
  | zero => exact hμ₀ k ω
  | succ n ih =>
    exact continuous_krigingStepMean ih (obsIdx n)
      (continuous_seqCondCov hK₀ obsIdx obsSite n (obsIdx n))
      (obsSite n) (obsVal n) k ω

/-- Covariance-kernel preservation along `seqCondCov`. -/
theorem isCovarianceKernel_seqCondCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, Ω → T k → T k → ℝ}
    (hK₀ : ∀ k ω, IsCovarianceKernel (K₀ k ω))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (n : ℕ) (k : α) (ω : Ω) :
    IsCovarianceKernel (seqCondCov K₀ obsIdx obsSite n k ω) := by
  induction n generalizing k ω with
  | zero => exact hK₀ k ω
  | succ n ih => exact isCovarianceKernel_krigingStepCov ih (obsIdx n) (obsSite n) k ω

/-- **Inductive sequential Gaussian conditioning along adaptive observations**: starting from an
`m₀`-conditionally independent Gaussian process family `h₀`, if at each step `n` the site
`obsSite n` is measurable with respect to `seqObsFiltration m₀ obsVal n` and `obsVal n` equals
`f (obsIdx n) (obsSite n ω) ω`, then at every horizon `n` the family `f` remains conditionally
independent Gaussian given `seqObsFiltration m₀ obsVal n` with conditional mean `seqCondMean` and
conditional covariance `seqCondCov`. -/
theorem isCondIndepGaussianFamily_seqCond {α Ω : Type*} [Fintype α] [DecidableEq α]
    {T : α → Type*} {mΩ m₀ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ₀ : ∀ k : α, Ω → T k → ℝ}
    {K₀ : ∀ k : α, Ω → T k → T k → ℝ}
    (h₀ : IsCondIndepGaussianFamily m₀ f μ₀ K₀ P)
    [∀ k, PseudoMetricSpace (T k)] [∀ k, SecondCountableTopology (T k)]
    [∀ k, MeasurableSpace (T k)] [∀ k, BorelSpace (T k)]
    (hf_cont : ∀ k ω, Continuous (f k · ω))
    (hμ₀_cont : ∀ k ω, Continuous (μ₀ k ω))
    (hK₀_cont : ∀ k ω, Continuous (Function.uncurry (K₀ k ω)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ)
    (hZ : ∀ n, Measurable[seqObsFiltration m₀ obsVal n] (obsSite n))
    (hY_eq : ∀ n ω, obsVal n ω = f (obsIdx n) (obsSite n ω) ω)
    (hY_meas : ∀ n, Measurable[mΩ] (obsVal n)) (n : ℕ) :
    IsCondIndepGaussianFamily (seqObsFiltration m₀ obsVal n) f
      (seqCondMean μ₀ K₀ obsIdx obsSite obsVal n)
      (seqCondCov K₀ obsIdx obsSite n) P := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    exact ih.snoc_obs_step (obsIdx n) (hf_cont (obsIdx n))
      (continuous_seqCondMean hμ₀_cont hK₀_cont obsIdx obsSite obsVal n (obsIdx n))
      (continuous_seqCondCov hK₀_cont obsIdx obsSite n (obsIdx n))
      (hZ n) (hY_eq n) (hY_meas n)

/-- Number of observations assigned to component `k` among the first `n` steps. -/
def seqObsCount {α : Type*} [DecidableEq α] (obsIdx : ℕ → α) (k : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if obsIdx n = k then seqObsCount obsIdx k n + 1 else seqObsCount obsIdx k n

/-- Subsequence of step indices `i < n` where `obsIdx i = k`. -/
def seqObsSubIdx {α : Type*} [DecidableEq α] (obsIdx : ℕ → α) (k : α) :
    (n : ℕ) → Fin (seqObsCount obsIdx k n) → { i : Fin n // obsIdx i = k }
  | 0 => Fin.elim0
  | n + 1 =>
    if hk : obsIdx n = k then
      fun j ↦
        (Fin.snoc (α := fun _ ↦ { i : Fin (n + 1) // obsIdx i = k })
          (fun i : Fin (seqObsCount obsIdx k n) ↦
            ⟨(seqObsSubIdx obsIdx k n i).1.castSucc, (seqObsSubIdx obsIdx k n i).2⟩)
          ⟨Fin.last n, hk⟩)
          (j.cast (by simp [seqObsCount, hk]))
    else
      fun j ↦
        let i := j.cast (by simp [seqObsCount, hk])
        ⟨(seqObsSubIdx obsIdx k n i).1.castSucc, (seqObsSubIdx obsIdx k n i).2⟩

/-- Tuple of observation sites on component `k` collected up to step `n`. -/
def seqObsSites {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (n : ℕ) (ω : Ω) :
    Fin (seqObsCount obsIdx k n) → T k :=
  fun j ↦ (seqObsSubIdx obsIdx k n j).2 ▸ obsSite (seqObsSubIdx obsIdx k n j).1 ω

/-- Tuple of observed scalar values on component `k` collected up to step `n`. -/
def seqObsVals {α Ω : Type*} [DecidableEq α]
    (obsIdx : ℕ → α) (obsVal : ℕ → Ω → ℝ) (k : α) (n : ℕ) (ω : Ω) :
    Fin (seqObsCount obsIdx k n) → ℝ :=
  fun j ↦ obsVal (seqObsSubIdx obsIdx k n j).1 ω

private lemma gpKrigingCov_finCast {T : Type*} {m₁ m₂ : ℕ} (h : m₁ = m₂) (K : T → T → ℝ)
    (x : Fin m₂ → T) (s t : T) :
    gpKrigingCov K (fun i : Fin m₁ ↦ x (i.cast h)) s t = gpKrigingCov K x s t := by
  subst h; rfl

private lemma gpKrigingMean_finCast {T : Type*} {m₁ m₂ : ℕ} (h : m₁ = m₂) (m : T → ℝ)
    (K : T → T → ℝ) (x : Fin m₂ → T) (y : Fin m₂ → ℝ) (s : T) :
    gpKrigingMean m K (fun i : Fin m₁ ↦ x (i.cast h)) (fun i : Fin m₁ ↦ y (i.cast h)) s =
      gpKrigingMean m K x y s := by
  subst h; rfl

private lemma cast_site_eq {α Ω : Type*} {T : α → Type*} {n : ℕ} {k : α}
    (obsIdx : ℕ → α) (obsSite : ∀ i, Ω → T (obsIdx i))
    (a : { i : Fin n // obsIdx i = k }) {j : ℕ} (hj : obsIdx j = k)
    (h : (a.1 : ℕ) = j) (ω : Ω) :
    (a.2 ▸ obsSite a.1 ω : T k) = (hj ▸ obsSite j ω : T k) := by
  rcases a with ⟨⟨ia, _⟩, ha⟩
  dsimp at h
  subst h
  rfl

private lemma seqObsSubIdx_succ_of_eq {α : Type*} [DecidableEq α]
    (obsIdx : ℕ → α) (k : α) (n : ℕ) (hk : obsIdx n = k)
    (hc : seqObsCount obsIdx k (n + 1) = seqObsCount obsIdx k n + 1)
    (j : Fin (seqObsCount obsIdx k (n + 1))) :
    seqObsSubIdx obsIdx k (n + 1) j =
      Fin.snoc (α := fun _ ↦ { i : Fin (n + 1) // obsIdx i = k })
        (fun i : Fin (seqObsCount obsIdx k n) ↦
          ⟨(seqObsSubIdx obsIdx k n i).1.castSucc, (seqObsSubIdx obsIdx k n i).2⟩)
        ⟨Fin.last n, hk⟩ (j.cast hc) := by
  rw [seqObsSubIdx]
  split_ifs
  rfl

private lemma seqObsSubIdx_succ_of_ne {α : Type*} [DecidableEq α]
    (obsIdx : ℕ → α) (k : α) (n : ℕ) (hk : obsIdx n ≠ k)
    (hc : seqObsCount obsIdx k (n + 1) = seqObsCount obsIdx k n)
    (j : Fin (seqObsCount obsIdx k (n + 1))) :
    seqObsSubIdx obsIdx k (n + 1) j =
      ⟨(seqObsSubIdx obsIdx k n (j.cast hc)).1.castSucc,
        (seqObsSubIdx obsIdx k n (j.cast hc)).2⟩ := by
  rw [seqObsSubIdx]
  split_ifs with h
  · exact absurd h hk
  · rfl

private lemma seqObsSites_succ_of_eq {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (n : ℕ)
    (hk : obsIdx n = k) (ω : Ω) (hc : seqObsCount obsIdx k (n + 1) = seqObsCount obsIdx k n + 1) :
    seqObsSites obsIdx obsSite k (n + 1) ω =
      fun j : Fin (seqObsCount obsIdx k (n + 1)) ↦
        Fin.snoc (α := fun _ ↦ T k) (seqObsSites obsIdx obsSite k n ω)
          (hk ▸ obsSite n ω) (j.cast hc) := by
  ext j
  dsimp only [seqObsSites]
  have hsub := seqObsSubIdx_succ_of_eq obsIdx k n hk hc j
  induction hi : j.cast hc using Fin.lastCases with
  | last =>
    rw [hi, Fin.snoc_last] at hsub
    rw [Fin.snoc_last]
    refine cast_site_eq obsIdx obsSite _ hk ?_ ω
    rw [hsub]
    rfl
  | cast q =>
    rw [hi, Fin.snoc_castSucc] at hsub
    rw [Fin.snoc_castSucc]
    refine cast_site_eq obsIdx obsSite _ (seqObsSubIdx obsIdx k n q).2 ?_ ω
    rw [hsub]
    rfl

private lemma seqObsVals_succ_of_eq {α Ω : Type*} [DecidableEq α]
    (obsIdx : ℕ → α) (obsVal : ℕ → Ω → ℝ) (k : α) (n : ℕ)
    (hk : obsIdx n = k) (ω : Ω) (hc : seqObsCount obsIdx k (n + 1) = seqObsCount obsIdx k n + 1) :
    seqObsVals obsIdx obsVal k (n + 1) ω =
      fun j : Fin (seqObsCount obsIdx k (n + 1)) ↦
        Fin.snoc (α := fun _ ↦ ℝ) (seqObsVals obsIdx obsVal k n ω)
          (obsVal n ω) (j.cast hc) := by
  ext j
  dsimp only [seqObsVals]
  have hsub := seqObsSubIdx_succ_of_eq obsIdx k n hk hc j
  induction hi : j.cast hc using Fin.lastCases with
  | last =>
    rw [hi, Fin.snoc_last] at hsub
    rw [Fin.snoc_last, hsub]
    rfl
  | cast q =>
    rw [hi, Fin.snoc_castSucc] at hsub
    rw [Fin.snoc_castSucc, hsub]
    rfl

private lemma seqObsSites_succ_of_ne {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (n : ℕ)
    (hk : obsIdx n ≠ k) (ω : Ω) (hc : seqObsCount obsIdx k (n + 1) = seqObsCount obsIdx k n) :
    seqObsSites obsIdx obsSite k (n + 1) ω =
      fun j : Fin (seqObsCount obsIdx k (n + 1)) ↦
        seqObsSites obsIdx obsSite k n ω (j.cast hc) := by
  ext j
  dsimp only [seqObsSites]
  refine cast_site_eq obsIdx obsSite _ (seqObsSubIdx obsIdx k n (j.cast hc)).2 ?_ ω
  rw [seqObsSubIdx_succ_of_ne obsIdx k n hk hc j]
  rfl

private lemma seqObsVals_succ_of_ne {α Ω : Type*} [DecidableEq α]
    (obsIdx : ℕ → α) (obsVal : ℕ → Ω → ℝ) (k : α) (n : ℕ)
    (hk : obsIdx n ≠ k) (ω : Ω) (hc : seqObsCount obsIdx k (n + 1) = seqObsCount obsIdx k n) :
    seqObsVals obsIdx obsVal k (n + 1) ω =
      fun j : Fin (seqObsCount obsIdx k (n + 1)) ↦
        seqObsVals obsIdx obsVal k n ω (j.cast hc) := by
  ext j
  dsimp only [seqObsVals]
  rw [seqObsSubIdx_succ_of_ne obsIdx k n hk hc j]
  rfl

/-- **Pointwise identification of `seqCondCov` with batch `gpKrigingCov`**: starting from prior
covariance kernels `K₀ : ∀ k, T k → T k → ℝ`, at every step `n` and every `ω : Ω`, the recursive
conditional covariance `seqCondCov` on component `k` equals `gpKrigingCov` on the subsequence of
observation sites assigned to component `k`. -/
theorem seqCondCov_eq_gpKrigingCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (n : ℕ) (k : α) (ω : Ω) :
    seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω =
      gpKrigingCov (K₀ k) (seqObsSites obsIdx obsSite k n ω) := by
  induction n with
  | zero =>
    have hempty : IsEmpty (Fin (seqObsCount obsIdx k 0)) := by simp [seqObsCount]
    ext s t
    rw [seqCondCov_zero, gpKrigingCov_isEmpty]
  | succ n ih =>
    by_cases hk : obsIdx n = k
    · subst hk
      have hcount : seqObsCount obsIdx (obsIdx n) (n + 1) =
          seqObsCount obsIdx (obsIdx n) n + 1 := by simp [seqObsCount]
      ext s t
      rw [seqCondCov_succ, krigingStepCov_self, ih, krigingUpdateCov_gpKrigingCov (hK₀ _),
        seqObsSites_succ_of_eq obsIdx obsSite (obsIdx n) n rfl ω hcount,
        gpKrigingCov_finCast hcount]
    · have hne : k ≠ obsIdx n := Ne.symm hk
      have hcount : seqObsCount obsIdx k (n + 1) = seqObsCount obsIdx k n := by
        simp [seqObsCount, hk]
      ext s t
      rw [seqCondCov_succ, krigingStepCov_of_ne _ hne, ih,
        seqObsSites_succ_of_ne obsIdx obsSite k n hk ω hcount, gpKrigingCov_finCast hcount]

/-- **Almost-sure identification of `seqCondMean` with batch `gpKrigingMean`**: starting from an
`m₀`-conditionally independent Gaussian process family with continuous prior means `m₀_fn` and
jointly continuous prior covariances `K₀`, at every step `n` and component `k`, `seqCondMean`
agrees `P`-almost everywhere with `gpKrigingMean` on the subsequence of observations assigned to
component `k`. -/
theorem seqCondMean_ae_eq_gpKrigingMean {α Ω : Type*} [Fintype α] [DecidableEq α]
    {T : α → Type*} {mΩ m₀ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {m₀_fn : ∀ k : α, T k → ℝ}
    {K₀ : ∀ k : α, T k → T k → ℝ}
    (h₀ : IsCondIndepGaussianFamily m₀ f (fun k _ ↦ m₀_fn k) (fun k _ ↦ K₀ k) P)
    [∀ k, PseudoMetricSpace (T k)] [∀ k, SecondCountableTopology (T k)]
    [∀ k, MeasurableSpace (T k)] [∀ k, BorelSpace (T k)]
    (hf_cont : ∀ k ω, Continuous (f k · ω))
    (hm₀_cont : ∀ k, Continuous (m₀_fn k))
    (hK₀_cont : ∀ k, Continuous (Function.uncurry (K₀ k)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ)
    (hZ : ∀ n, Measurable[seqObsFiltration m₀ obsVal n] (obsSite n))
    (hY_eq : ∀ n ω, obsVal n ω = f (obsIdx n) (obsSite n ω) ω)
    (hY_meas : ∀ n, Measurable[mΩ] (obsVal n))
    (n : ℕ) (k : α) :
    ∀ᵐ ω ∂P,
      seqCondMean (fun j _ ↦ m₀_fn j) (fun j _ ↦ K₀ j) obsIdx obsSite obsVal n k ω =
        gpKrigingMean (m₀_fn k) (K₀ k) (seqObsSites obsIdx obsSite k n ω)
          (seqObsVals obsIdx obsVal k n ω) := by
  by_cases hΩ : IsEmpty Ω
  · exact Eventually.of_forall fun ω ↦ hΩ.elim ω
  obtain ⟨ω₀⟩ := not_isEmpty_iff.mp hΩ
  have hK₀_cov (j : α) : IsCovarianceKernel (K₀ j) := h₀.isCovarianceKernel ω₀ j
  have hfam (m : ℕ) :
      IsCondIndepGaussianFamily (seqObsFiltration m₀ obsVal m) f
        (seqCondMean (fun j _ ↦ m₀_fn j) (fun j _ ↦ K₀ j) obsIdx obsSite obsVal m)
        (seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite m) P :=
    isCondIndepGaussianFamily_seqCond h₀ hf_cont (fun j _ ↦ hm₀_cont j)
      (fun j _ ↦ hK₀_cont j) obsIdx obsSite obsVal hZ hY_eq hY_meas m
  induction n with
  | zero =>
    refine Eventually.of_forall fun ω ↦ ?_
    have hempty : IsEmpty (Fin (seqObsCount obsIdx k 0)) := by simp [seqObsCount]
    ext s
    rw [seqCondMean_zero, gpKrigingMean_isEmpty]
  | succ n ih =>
    by_cases hk : obsIdx n = k
    · subst hk
      have hcount : seqObsCount obsIdx (obsIdx n) (n + 1) =
          seqObsCount obsIdx (obsIdx n) n + 1 := by simp [seqObsCount]
      have hK_ae : ∀ᵐ ω ∂P,
          seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n (obsIdx n) ω =
            gpKrigingCov (K₀ (obsIdx n)) (seqObsSites obsIdx obsSite (obsIdx n) n ω) :=
        Eventually.of_forall fun ω ↦
          seqCondCov_eq_gpKrigingCov hK₀_cov obsIdx obsSite n (obsIdx n) ω
      have hstep := ((hfam n).snoc_obs_with_gpKriging (obsIdx n) (hf_cont (obsIdx n))
        (continuous_seqCondMean (fun j _ ↦ hm₀_cont j) (fun j _ ↦ hK₀_cont j)
          obsIdx obsSite obsVal n (obsIdx n))
        (continuous_seqCondCov (fun j _ ↦ hK₀_cont j) obsIdx obsSite n (obsIdx n))
        (hZ n) (hY_eq n) (hK₀_cov (obsIdx n))
        (seqObsSites obsIdx obsSite (obsIdx n) n)
        (seqObsVals obsIdx obsVal (obsIdx n) n) ih hK_ae).2
      filter_upwards [hstep] with ω hω
      ext s
      rw [seqCondMean_succ, hω s,
        seqObsSites_succ_of_eq obsIdx obsSite (obsIdx n) n rfl ω hcount,
        seqObsVals_succ_of_eq obsIdx obsVal (obsIdx n) n rfl ω hcount,
        gpKrigingMean_finCast hcount]
    · have hne : k ≠ obsIdx n := Ne.symm hk
      have hcount : seqObsCount obsIdx k (n + 1) = seqObsCount obsIdx k n := by
        simp [seqObsCount, hk]
      filter_upwards [ih] with ω hω
      ext s
      rw [seqCondMean_succ, krigingStepMean_of_ne _ _ hne, hω,
        seqObsSites_succ_of_ne obsIdx obsSite k n hk ω hcount,
        seqObsVals_succ_of_ne obsIdx obsVal k n hk ω hcount,
        gpKrigingMean_finCast hcount]

end SequentialSequence

end ProbabilityTheory
