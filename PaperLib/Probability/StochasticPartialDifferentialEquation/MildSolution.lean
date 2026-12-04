module

public import PaperLib.Probability.MarkovProcess.FellerStrongMarkov
public import PaperLib.Probability.StochasticPartialDifferentialEquation.SpectralDamping
public import PaperLib.Probability.VariationalSPDE.Solution
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Mild Stochastic Convolutions, Weak Mild Solutions, Continuous Path Laws, and Exit Times

Separability of Hilbert spaces with countable orthonormal bases, continuous Banach-subspace
spectral embeddings and basis-symmetric linear operators, uniformly right-invertible diffusion and
local Hölder / linear-growth / state-Lipschitz coefficient predicates, Hilbert-space damped and
singular mild stochastic convolutions, weak mild solutions of spectral parabolic and Burgers-type
stochastic partial differential equations, continuous-path laws and finite-horizon uniqueness
criteria, extended-real first exit times, and positive and sharpness witnesses under standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.separableSpace_of_hilbertBasis`,
  `ProbabilityTheory.secondCountableTopology_of_hilbertBasis`: separability and second
  countability of real inner product spaces admitting a countable Hilbert basis.
- `ProbabilityTheory.IsSpectralEmbedding`, `ProbabilityTheory.IsSymmetricOnBasis`: continuous
  Banach-subspace spectral embedding predicate and symmetry of bounded linear operators on a
  lifted orthonormal basis, with vector-space closure lemmas (`isSymmetricOnBasis_zero`,
  `IsSymmetricOnBasis.add`, `IsSymmetricOnBasis.sub`, `IsSymmetricOnBasis.smul`,
  `IsSymmetricOnBasis.sum`).
- `ProbabilityTheory.IsRightInvertibleDiffusion`, `ProbabilityTheory.IsLocallyHolderOn`,
  `ProbabilityTheory.HasLinearGrowth`, `ProbabilityTheory.IsGloballyLipschitzInState`: uniform
  bounded measurable right-invertibility (`IsRightInvertibleDiffusion.mono`) and state-regularity
  predicates (`IsLocallyHolderOn.uniformContinuous_at_time`,
  `IsLocallyHolderOn.continuous_at_time`, `IsGloballyLipschitzInState.isLocallyHolderOn`).
- `ProbabilityTheory.IsMildStochasticConv`, `ProbabilityTheory.IsSingularMildStochasticConv`:
  damped and Da Prato–Zabczyk singular mild stochastic convolutions against cylindrical Brownian
  motion, with zero and subtraction linearity (`isMildStochasticConv_zero`,
  `isMildStochasticConv_sub`).
- `ProbabilityTheory.IsFeedbackBurgersMildSolution`,
  `ProbabilityTheory.IsBurgersWeakMildSolution`, `ProbabilityTheory.IsWeakMildSolution`,
  `ProbabilityTheory.isWeakMildSolution_iff_burgers_zero`: feedback Burgers, Burgers, and
  parabolic weak mild solution predicates and zero-nonlinearity equivalence.
- `ProbabilityTheory.pathLaw`, `ProbabilityTheory.pathLawOn`, `ProbabilityTheory.HasSamePathLaw`,
  `ProbabilityTheory.pathLawOn_eq_of_forall_integral_eq`,
  `ProbabilityTheory.pathLaw_eq_of_forall_map_pathRestrict_eq`,
  `ProbabilityTheory.hasSamePathLaw_of_forall_pathLawOn_eq`: continuous-path laws on `C(ℝ≥0, S)`
  and `C(Set.Icc 0 T, S)` and finite-horizon uniqueness criteria.
- `ProbabilityTheory.nnrealExitTime`, `ProbabilityTheory.nnrealExitTime_gt_of_forall_mem_Icc`:
  extended-real first exit time from a state-space subset `K` and strict lower bound from compact
  time-interval containment.
- `ProbabilityTheory.isSpectralEmbedding_dirichlet_l2`,
  `ProbabilityTheory.exists_isWeakMildSolution_zero_noise`,
  `ProbabilityTheory.not_isRightInvertibleDiffusion_zero`,
  `ProbabilityTheory.not_hasLinearGrowth_sq_real`,
  `ProbabilityTheory.not_isLocallyHolderOn_zero_exponent`: positive and hypothesis-sharpness
  witnesses under standard Lean axioms.
-/

public section

open Filter Topology MeasureTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### 1. Hilbert-Basis Separability, Spectral Embeddings, and Coefficient Predicates -/

section SeparabilityFromBasis

/-- Any real inner product space admitting a countable Hilbert basis `b : HilbertBasis ℕ ℝ H` is
separable, spanned topologically by finite rational linear combinations of `b`. -/
theorem separableSpace_of_hilbertBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) :
    TopologicalSpace.SeparableSpace H := by
  let φ : (Σ N : ℕ, Fin N → ℚ) → H := fun p ↦ ∑ i : Fin p.1, (p.2 i : ℝ) • b i.val
  refine ⟨⟨Set.range φ, Set.countable_range φ, Metric.dense_iff.mpr fun x ε hε ↦ ?_⟩⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (b.tendsto_galerkinProj x) (ε / 2) (half_pos hε)
  have hgal : ‖b.galerkinProj N x - x‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hrat : ∀ i : Fin N, ∃ q : ℚ, |(q : ℝ) - b.repr x i.val| < δ := fun i ↦ by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn
      (show b.repr x i.val - δ < b.repr x i.val + δ by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  refine ⟨φ ⟨N, q⟩, ?_, Set.mem_range_self _⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff :
      φ ⟨N, q⟩ - b.galerkinProj N x = ∑ i : Fin N, ((q i : ℝ) - b.repr x i.val) • b i.val := by
    dsimp [φ]
    rw [b.galerkinProj_eq_sum, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  have hclose : ‖φ ⟨N, q⟩ - b.galerkinProj N x‖ ≤ ε / 2 := by
    rw [hdiff]
    calc ‖∑ i : Fin N, ((q i : ℝ) - b.repr x i.val) • b i.val‖
        ≤ ∑ i : Fin N, ‖((q i : ℝ) - b.repr x i.val) • b i.val‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin N, δ := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i.val, mul_one]
            exact (hq i).le
      _ = (N : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 2 := by
            dsimp [δ]
            have hp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            field_simp [hp.ne']
  have htri : ‖φ ⟨N, q⟩ - x‖ ≤ ‖φ ⟨N, q⟩ - b.galerkinProj N x‖ + ‖b.galerkinProj N x - x‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (φ ⟨N, q⟩ - b.galerkinProj N x) (b.galerkinProj N x - x)
  linarith

/-- Any real inner product space admitting a countable Hilbert basis `b : HilbertBasis ℕ ℝ H`
has a second-countable topology. -/
theorem secondCountableTopology_of_hilbertBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) :
    SecondCountableTopology H := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  exact UniformSpace.secondCountable_of_separable H

end SeparabilityFromBasis

section SpectralAndSymmetry

variable {H H₀ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-- Continuous Banach-subspace spectral embedding: `ev` satisfies
`HasSpectralSummabilityGap ev c η₀`, `ι : H₀ →L[ℝ] H` is injective, and the orthonormal basis `b`
lifts along `ι` to `e₀ : ℕ → H₀` with uniform norm bound `‖e₀ k‖ ≤ M₀` (`0 < M₀`). -/
def IsSpectralEmbedding (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (c η₀ : ℝ)
    (ι : H₀ →L[ℝ] H) (e₀ : ℕ → H₀) (M₀ : ℝ) : Prop :=
  HasSpectralSummabilityGap ev c η₀ ∧ Function.Injective ι ∧ 0 < M₀ ∧
    (∀ k, ι (e₀ k) = b k) ∧ (∀ k, ‖e₀ k‖ ≤ M₀)

/-- Unapplied unfolding equation for `IsSpectralEmbedding`. -/
theorem isSpectralEmbedding_def (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (c η₀ : ℝ)
    (ι : H₀ →L[ℝ] H) (e₀ : ℕ → H₀) (M₀ : ℝ) :
    IsSpectralEmbedding b ev c η₀ ι e₀ M₀ =
      (HasSpectralSummabilityGap ev c η₀ ∧ Function.Injective ι ∧ 0 < M₀ ∧
        (∀ k, ι (e₀ k) = b k) ∧ (∀ k, ‖e₀ k‖ ≤ M₀)) := by rfl

/-- Logical characterization of `IsSpectralEmbedding`. -/
@[simp, grind =]
theorem isSpectralEmbedding_iff {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ : ℝ}
    {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀} {M₀ : ℝ} :
    IsSpectralEmbedding b ev c η₀ ι e₀ M₀ ↔
      HasSpectralSummabilityGap ev c η₀ ∧ Function.Injective ι ∧ 0 < M₀ ∧
        (∀ k, ι (e₀ k) = b k) ∧ (∀ k, ‖e₀ k‖ ≤ M₀) := by rfl

/-- Symmetry of a continuous linear operator `Φ : H₀ →L[ℝ] H` on the lifted orthonormal basis
`(b, e₀)`: `⟪Φ (e₀ j), b k⟫_ℝ = ⟪b j, Φ (e₀ k)⟫_ℝ` for all `j, k : ℕ`. -/
def IsSymmetricOnBasis (b : HilbertBasis ℕ ℝ H) (e₀ : ℕ → H₀) (Φ : H₀ →L[ℝ] H) : Prop :=
  ∀ j k : ℕ, ⟪Φ (e₀ j), b k⟫_ℝ = ⟪b j, Φ (e₀ k)⟫_ℝ

/-- Unapplied unfolding equation for `IsSymmetricOnBasis`. -/
theorem isSymmetricOnBasis_def (b : HilbertBasis ℕ ℝ H) (e₀ : ℕ → H₀) (Φ : H₀ →L[ℝ] H) :
    IsSymmetricOnBasis b e₀ Φ = (∀ j k : ℕ, ⟪Φ (e₀ j), b k⟫_ℝ = ⟪b j, Φ (e₀ k)⟫_ℝ) := by rfl

/-- Logical characterization of `IsSymmetricOnBasis`. -/
@[simp, grind =]
theorem isSymmetricOnBasis_iff {b : HilbertBasis ℕ ℝ H} {e₀ : ℕ → H₀} {Φ : H₀ →L[ℝ] H} :
    IsSymmetricOnBasis b e₀ Φ ↔ ∀ j k : ℕ, ⟪Φ (e₀ j), b k⟫_ℝ = ⟪b j, Φ (e₀ k)⟫_ℝ := by rfl

/-- The zero operator is symmetric on every lifted basis `(b, e₀)`. -/
theorem isSymmetricOnBasis_zero (b : HilbertBasis ℕ ℝ H) (e₀ : ℕ → H₀) :
    IsSymmetricOnBasis b e₀ (0 : H₀ →L[ℝ] H) := by
  intro j k; simp

/-- Sum of two basis-symmetric operators is basis-symmetric. -/
theorem IsSymmetricOnBasis.add {b : HilbertBasis ℕ ℝ H} {e₀ : ℕ → H₀} {Φ₁ Φ₂ : H₀ →L[ℝ] H}
    (h₁ : IsSymmetricOnBasis b e₀ Φ₁) (h₂ : IsSymmetricOnBasis b e₀ Φ₂) :
    IsSymmetricOnBasis b e₀ (Φ₁ + Φ₂) := by
  intro j k
  simp only [add_apply, inner_add_left, inner_add_right]
  rw [h₁ j k, h₂ j k]

/-- Difference of two basis-symmetric operators is basis-symmetric. -/
theorem IsSymmetricOnBasis.sub {b : HilbertBasis ℕ ℝ H} {e₀ : ℕ → H₀} {Φ₁ Φ₂ : H₀ →L[ℝ] H}
    (h₁ : IsSymmetricOnBasis b e₀ Φ₁) (h₂ : IsSymmetricOnBasis b e₀ Φ₂) :
    IsSymmetricOnBasis b e₀ (Φ₁ - Φ₂) := by
  intro j k
  simp only [sub_apply, inner_sub_left, inner_sub_right]
  rw [h₁ j k, h₂ j k]

/-- Scalar multiple of a basis-symmetric operator is basis-symmetric. -/
theorem IsSymmetricOnBasis.smul {b : HilbertBasis ℕ ℝ H} {e₀ : ℕ → H₀} {Φ : H₀ →L[ℝ] H}
    (c : ℝ) (h : IsSymmetricOnBasis b e₀ Φ) :
    IsSymmetricOnBasis b e₀ (c • Φ) := by
  intro j k
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [h j k]

/-- Finite sum of basis-symmetric operators is basis-symmetric. -/
theorem IsSymmetricOnBasis.sum {ι : Type*} {b : HilbertBasis ℕ ℝ H} {e₀ : ℕ → H₀}
    (s : Finset ι) {Φ : ι → H₀ →L[ℝ] H} (h : ∀ i ∈ s, IsSymmetricOnBasis b e₀ (Φ i)) :
    IsSymmetricOnBasis b e₀ (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isSymmetricOnBasis_zero b e₀
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end SpectralAndSymmetry

section NonDegeneracyPredicates

variable {H H₀ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-- Uniform bounded measurable right-invertibility of `σ : ℝ → H → (H₀ →L[ℝ] H)` relative to `ι`
with strict operator-norm threshold `C_inv > 0`: there exist `0 < c_bound < C_inv` and a jointly
measurable family `σ_inv : ℝ → H → (H →L[ℝ] H)` bounded in operator norm by `c_bound` for `t > 0`
such that `σ t x` extends linearly and symmetrically to a subspace `H_ext ⊆ H` containing `ι(H₀)`
and `σ_inv t x(H)` as a right inverse. -/
def IsRightInvertibleDiffusion (ι : H₀ →L[ℝ] H)
    (σ : ℝ → H → (H₀ →L[ℝ] H)) (C_inv : ℝ) : Prop :=
  0 < C_inv ∧ ∃ (c_bound : ℝ) (σ_inv : ℝ → H → (H →L[ℝ] H)),
    0 < c_bound ∧ c_bound < C_inv ∧
    Measurable (fun p : ℝ × H × H ↦ σ_inv p.1 p.2.1 p.2.2) ∧
    ∀ t > 0, ∀ x : H, ‖σ_inv t x‖ ≤ c_bound ∧
      ∃ (H_ext : Submodule ℝ H) (σ_ext : H_ext →ₗ[ℝ] H),
        (∀ u : H₀, ∃ hu : ι u ∈ H_ext, σ_ext ⟨ι u, hu⟩ = σ t x u) ∧
        (∀ u : H, ∃ hu : σ_inv t x u ∈ H_ext, σ_ext ⟨σ_inv t x u, hu⟩ = u) ∧
        (∀ v w : H_ext, ⟪σ_ext v, (w : H)⟫_ℝ = ⟪(v : H), σ_ext w⟫_ℝ)

/-- Unapplied unfolding equation for `IsRightInvertibleDiffusion`. -/
theorem isRightInvertibleDiffusion_def (ι : H₀ →L[ℝ] H)
    (σ : ℝ → H → (H₀ →L[ℝ] H)) (C_inv : ℝ) :
    IsRightInvertibleDiffusion ι σ C_inv =
      (0 < C_inv ∧ ∃ (c_bound : ℝ) (σ_inv : ℝ → H → (H →L[ℝ] H)),
        0 < c_bound ∧ c_bound < C_inv ∧
        Measurable (fun p : ℝ × H × H ↦ σ_inv p.1 p.2.1 p.2.2) ∧
        ∀ t > 0, ∀ x : H, ‖σ_inv t x‖ ≤ c_bound ∧
          ∃ (H_ext : Submodule ℝ H) (σ_ext : H_ext →ₗ[ℝ] H),
            (∀ u : H₀, ∃ hu : ι u ∈ H_ext, σ_ext ⟨ι u, hu⟩ = σ t x u) ∧
            (∀ u : H, ∃ hu : σ_inv t x u ∈ H_ext, σ_ext ⟨σ_inv t x u, hu⟩ = u) ∧
            (∀ v w : H_ext, ⟪σ_ext v, (w : H)⟫_ℝ = ⟪(v : H), σ_ext w⟫_ℝ)) := by rfl

/-- Logical characterization of `IsRightInvertibleDiffusion`. -/
@[simp, grind =]
theorem isRightInvertibleDiffusion_iff {ι : H₀ →L[ℝ] H}
    {σ : ℝ → H → (H₀ →L[ℝ] H)} {C_inv : ℝ} :
    IsRightInvertibleDiffusion ι σ C_inv ↔
      0 < C_inv ∧ ∃ (c_bound : ℝ) (σ_inv : ℝ → H → (H →L[ℝ] H)),
        0 < c_bound ∧ c_bound < C_inv ∧
        Measurable (fun p : ℝ × H × H ↦ σ_inv p.1 p.2.1 p.2.2) ∧
        ∀ t > 0, ∀ x : H, ‖σ_inv t x‖ ≤ c_bound ∧
          ∃ (H_ext : Submodule ℝ H) (σ_ext : H_ext →ₗ[ℝ] H),
            (∀ u : H₀, ∃ hu : ι u ∈ H_ext, σ_ext ⟨ι u, hu⟩ = σ t x u) ∧
            (∀ u : H, ∃ hu : σ_inv t x u ∈ H_ext, σ_ext ⟨σ_inv t x u, hu⟩ = u) ∧
            (∀ v w : H_ext, ⟪σ_ext v, (w : H)⟫_ℝ = ⟪(v : H), σ_ext w⟫_ℝ) := by rfl

/-- Monotonicity of `IsRightInvertibleDiffusion` in the strict upper threshold `C_inv`. -/
theorem IsRightInvertibleDiffusion.mono {ι : H₀ →L[ℝ] H}
    {σ : ℝ → H → (H₀ →L[ℝ] H)} {C₁ C₂ : ℝ}
    (h : IsRightInvertibleDiffusion ι σ C₁) (hC : C₁ ≤ C₂) :
    IsRightInvertibleDiffusion ι σ C₂ := by
  obtain ⟨hC₁, c_bound, σ_inv, hc0, hc1, hmeas, hprop⟩ := h
  exact ⟨hC₁.trans_le hC, c_bound, σ_inv, hc0, hc1.trans_le hC, hmeas, hprop⟩

end NonDegeneracyPredicates

section HolderGrowthLipschitz

variable {H E : Type*} [NormedAddCommGroup H] [NormedAddCommGroup E]

/-- Uniform unit-ball `α`-Hölder continuity in state for `t > 0`, with `M > 0` and
`α ∈ (0, 1]`. -/
def IsLocallyHolderOn (M α : ℝ) (f : ℝ → H → E) : Prop :=
  0 < M ∧ α ∈ Ioc (0 : ℝ) 1 ∧
    ∀ t > 0, ∀ x y : H, ‖x - y‖ ≤ 1 → ‖f t x - f t y‖ ≤ M * ‖x - y‖ ^ α

/-- Unapplied unfolding equation for `IsLocallyHolderOn`. -/
theorem isLocallyHolderOn_def (M α : ℝ) (f : ℝ → H → E) :
    IsLocallyHolderOn M α f =
      (0 < M ∧ α ∈ Ioc (0 : ℝ) 1 ∧
        ∀ t > 0, ∀ x y : H, ‖x - y‖ ≤ 1 → ‖f t x - f t y‖ ≤ M * ‖x - y‖ ^ α) := by rfl

/-- Logical characterization of `IsLocallyHolderOn`. -/
@[simp, grind =]
theorem isLocallyHolderOn_iff {M α : ℝ} {f : ℝ → H → E} :
    IsLocallyHolderOn M α f ↔
      0 < M ∧ α ∈ Ioc (0 : ℝ) 1 ∧
        ∀ t > 0, ∀ x y : H, ‖x - y‖ ≤ 1 → ‖f t x - f t y‖ ≤ M * ‖x - y‖ ^ α := by rfl

/-- Any map satisfying `IsLocallyHolderOn M α f` is uniformly continuous in state at every
positive time `t > 0`. -/
theorem IsLocallyHolderOn.uniformContinuous_at_time {M α : ℝ} {f : ℝ → H → E}
    (hf : IsLocallyHolderOn M α f) {t : ℝ} (ht : 0 < t) :
    UniformContinuous (f t) := by
  obtain ⟨hM, ⟨hα0, _⟩, hhold⟩ := hf
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let δ : ℝ := min 1 ((ε / (M + 1)) ^ (1 / α))
  have hεM : 0 < ε / (M + 1) := by positivity
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos hεM _)
  refine ⟨δ, hδ_pos, fun {x y} hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  have hle1 : ‖x - y‖ ≤ 1 := hxy.le.trans (min_le_left _ _)
  have hle2 : ‖x - y‖ ≤ (ε / (M + 1)) ^ (1 / α) := hxy.le.trans (min_le_right _ _)
  calc ‖f t x - f t y‖
      ≤ M * ‖x - y‖ ^ α := hhold t ht x y hle1
    _ ≤ M * (((ε / (M + 1)) ^ (1 / α)) ^ α) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hle2 hα0.le) hM.le
    _ = M * (ε / (M + 1)) := by
          rw [← Real.rpow_mul hεM.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_right (by linarith) hεM
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Any map satisfying `IsLocallyHolderOn M α f` is continuous in state at every positive time
`t > 0`. -/
theorem IsLocallyHolderOn.continuous_at_time {M α : ℝ} {f : ℝ → H → E}
    (hf : IsLocallyHolderOn M α f) {t : ℝ} (ht : 0 < t) :
    Continuous (f t) :=
  (hf.uniformContinuous_at_time ht).continuous

/-- Uniform linear growth in state for `t > 0`: `‖f t x‖ ≤ M * (1 + ‖x‖)` with `M > 0`. -/
def HasLinearGrowth (M : ℝ) (f : ℝ → H → E) : Prop :=
  0 < M ∧ ∀ t > 0, ∀ x : H, ‖f t x‖ ≤ M * (1 + ‖x‖)

/-- Unapplied unfolding equation for `HasLinearGrowth`. -/
theorem hasLinearGrowth_def (M : ℝ) (f : ℝ → H → E) :
    HasLinearGrowth M f = (0 < M ∧ ∀ t > 0, ∀ x : H, ‖f t x‖ ≤ M * (1 + ‖x‖)) := by rfl

/-- Logical characterization of `HasLinearGrowth`. -/
@[simp, grind =]
theorem hasLinearGrowth_iff {M : ℝ} {f : ℝ → H → E} :
    HasLinearGrowth M f ↔ 0 < M ∧ ∀ t > 0, ∀ x : H, ‖f t x‖ ≤ M * (1 + ‖x‖) := by rfl

/-- Global Lipschitz continuity in state uniformly over `t > 0`. -/
def IsGloballyLipschitzInState (L : ℝ) (f : ℝ → H → E) : Prop :=
  0 ≤ L ∧ ∀ t > 0, ∀ x y : H, ‖f t x - f t y‖ ≤ L * ‖x - y‖

/-- Unapplied unfolding equation for `IsGloballyLipschitzInState`. -/
theorem isGloballyLipschitzInState_def (L : ℝ) (f : ℝ → H → E) :
    IsGloballyLipschitzInState L f =
      (0 ≤ L ∧ ∀ t > 0, ∀ x y : H, ‖f t x - f t y‖ ≤ L * ‖x - y‖) := by rfl

/-- Logical characterization of `IsGloballyLipschitzInState`. -/
@[simp, grind =]
theorem isGloballyLipschitzInState_iff {L : ℝ} {f : ℝ → H → E} :
    IsGloballyLipschitzInState L f ↔
      0 ≤ L ∧ ∀ t > 0, ∀ x y : H, ‖f t x - f t y‖ ≤ L * ‖x - y‖ := by rfl

/-- Global Lipschitz continuity in state implies `IsLocallyHolderOn (max L 1) 1 f`. -/
theorem IsGloballyLipschitzInState.isLocallyHolderOn {L : ℝ} {f : ℝ → H → E}
    (hf : IsGloballyLipschitzInState L f) : IsLocallyHolderOn (max L 1) 1 f := by
  refine ⟨zero_lt_one.trans_le (le_max_right L 1), ⟨zero_lt_one, le_rfl⟩, fun t ht x y _ ↦ ?_⟩
  rw [Real.rpow_one]
  exact (hf.2 t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))

end HolderGrowthLipschitz

/-! ### 2. Mild Convolutions, Weak Mild Solutions, Continuous Path Laws, and Exit Times -/

section MildConvolutionsAndSolutions

variable {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-- Mild stochastic convolution
$I(t) = \int_0^t e^{-\lambda(t - s)} S(t - s) \Phi(s)\,\mathrm{d}W_s$, characterized
coordinatewise against `b k` via rank-one cylindrical Hilbert–Schmidt Wiener integrals. -/
def IsMildStochasticConv (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (e₀ : ℕ → H₀) (lam : ℝ) (Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)) (I : ℝ≥0 → Ω → H) : Prop :=
  StronglyAdapted ℱ I ∧ (∀ ω, Continuous (fun t : ℝ≥0 ↦ I t ω)) ∧ (∀ ω, I 0 ω = 0) ∧
    ∀ (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦
          Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) • innerSL ℝ (Φ s ω (e₀ k))) J ∧
      (∀ᵐ ω ∂P, ⟪I t ω, b k⟫_ℝ = J t ω)

/-- Unapplied unfolding equation for `IsMildStochasticConv`. -/
theorem isMildStochasticConv_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (e₀ : ℕ → H₀) (lam : ℝ) (Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)) (I : ℝ≥0 → Ω → H) :
    IsMildStochasticConv ℱ P β b ev e₀ lam Φ I =
      (StronglyAdapted ℱ I ∧ (∀ ω, Continuous (fun t : ℝ≥0 ↦ I t ω)) ∧ (∀ ω, I 0 ω = 0) ∧
        ∀ (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
          IsCylindricalHSWienerIntegral ℱ P β b t
            (fun s ω ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) •
              innerSL ℝ (Φ s ω (e₀ k))) J ∧ (∀ᵐ ω ∂P, ⟪I t ω, b k⟫_ℝ = J t ω)) := by rfl

/-- Singular mild stochastic convolution
$Z_\alpha(t) = \int_0^t (t - s)^{-\alpha} e^{-\lambda(t - s)} S(t - s) \Phi(s)\,\mathrm{d}W_s$
for Da Prato–Zabczyk stochastic factorization ($\alpha \in (0, 1/2)$). -/
def IsSingularMildStochasticConv (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (e₀ : ℕ → H₀) (α lam : ℝ) (Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)) (Z : ℝ≥0 → Ω → H) : Prop :=
  StronglyAdapted ℱ Z ∧ (∀ ω, Z 0 ω = 0) ∧
    ∀ (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ if s < t then
          (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))) •
            innerSL ℝ (Φ s ω (e₀ k)) else 0) J ∧ (∀ᵐ ω ∂P, ⟪Z t ω, b k⟫_ℝ = J t ω)

/-- Unapplied unfolding equation for `IsSingularMildStochasticConv`. -/
theorem isSingularMildStochasticConv_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (e₀ : ℕ → H₀) (α lam : ℝ) (Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)) (Z : ℝ≥0 → Ω → H) :
    IsSingularMildStochasticConv ℱ P β b ev e₀ α lam Φ Z =
      (StronglyAdapted ℱ Z ∧ (∀ ω, Z 0 ω = 0) ∧
        ∀ (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
          IsCylindricalHSWienerIntegral ℱ P β b t
            (fun s ω ↦ if s < t then
              (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))) •
                innerSL ℝ (Φ s ω (e₀ k)) else 0) J ∧ (∀ᵐ ω ∂P, ⟪Z t ω, b k⟫_ℝ = J t ω)) := by rfl

section ConvAPI

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {e₀ : ℕ → H₀}

/-- Logical characterization of `IsMildStochasticConv`. -/
@[simp, grind =]
theorem isMildStochasticConv_iff {lam : ℝ} {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {I : ℝ≥0 → Ω → H} :
    IsMildStochasticConv ℱ P β b ev e₀ lam Φ I ↔
      StronglyAdapted ℱ I ∧ (∀ ω, Continuous (fun t : ℝ≥0 ↦ I t ω)) ∧ (∀ ω, I 0 ω = 0) ∧
        ∀ (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
          IsCylindricalHSWienerIntegral ℱ P β b t
            (fun s ω ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) •
              innerSL ℝ (Φ s ω (e₀ k))) J ∧ (∀ᵐ ω ∂P, ⟪I t ω, b k⟫_ℝ = J t ω) := by rfl

/-- Logical characterization of `IsSingularMildStochasticConv`. -/
@[simp, grind =]
theorem isSingularMildStochasticConv_iff {α lam : ℝ} {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)}
    {Z : ℝ≥0 → Ω → H} :
    IsSingularMildStochasticConv ℱ P β b ev e₀ α lam Φ Z ↔
      StronglyAdapted ℱ Z ∧ (∀ ω, Z 0 ω = 0) ∧
        ∀ (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
          IsCylindricalHSWienerIntegral ℱ P β b t
            (fun s ω ↦ if s < t then
              (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))) •
                innerSL ℝ (Φ s ω (e₀ k)) else 0) J ∧ (∀ᵐ ω ∂P, ⟪Z t ω, b k⟫_ℝ = J t ω) := by rfl

/-- The zero process is the mild stochastic convolution of the zero integrand. -/
theorem isMildStochasticConv_zero (hβ : IsNormalCylindricalBrownian ℱ β P)
    (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (e₀ : ℕ → H₀) (lam : ℝ) :
    IsMildStochasticConv ℱ P β b ev e₀ lam
      (0 : ℝ≥0 → Ω → (H₀ →L[ℝ] H)) (0 : ℝ≥0 → Ω → H) := by
  refine ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ continuous_const, fun _ ↦ rfl, fun t k ↦ ?_⟩
  refine ⟨0, ?_, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  have hz := isCylindricalHSWienerIntegral_zero (H := ℝ) hβ.isCylindricalPreBrownian b t
  exact hz.congr_integrand fun s _ ω ↦ by simp

/-- Linearity under subtraction: the difference of two mild stochastic convolutions is a mild
stochastic convolution of the difference of their integrands. -/
theorem isMildStochasticConv_sub (hβ : IsNormalCylindricalBrownian ℱ β P) {lam : ℝ}
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (h₁ : IsMildStochasticConv ℱ P β b ev e₀ lam Φ₁ I₁)
    (h₂ : IsMildStochasticConv ℱ P β b ev e₀ lam Φ₂ I₂) :
    IsMildStochasticConv ℱ P β b ev e₀ lam
      (fun s ω ↦ Φ₁ s ω - Φ₂ s ω) (fun t ω ↦ I₁ t ω - I₂ t ω) := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  refine ⟨fun t ↦ (h₁.1 t).sub (h₂.1 t), fun ω ↦ (h₁.2.1 ω).sub (h₂.2.1 ω),
    fun ω ↦ by simp [h₁.2.2.1 ω, h₂.2.2.1 ω], fun t k ↦ ?_⟩
  obtain ⟨J₁, hJ₁, hae₁⟩ := h₁.2.2.2 t k
  obtain ⟨J₂, hJ₂, hae₂⟩ := h₂.2.2.2 t k
  refine ⟨fun s ω ↦ J₁ s ω - J₂ s ω, (hJ₁.wSub hβ hJ₂).congr_integrand fun s _ ω ↦ by
    simp only [sub_apply, map_sub, smul_sub], ?_⟩
  filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
  rw [inner_sub_left, hω₁, hω₂]

end ConvAPI

/-- Perturbed / feedback mild Burgers SPDE solution with adapted drift perturbation `h`:
$\mathrm{d}Y_t = A Y_t\,\mathrm{d}t + (b(t, Y_t) + h_t)\,\mathrm{d}t +
(-A)^\vartheta F(t, Y_t)\,\mathrm{d}t + \sigma(t, Y_t)\,\mathrm{d}W_t$. -/
def IsFeedbackBurgersMildSolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (ϑ : ℝ) (bDrift FDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H))
    (h : ℝ≥0 → Ω → H) (x₀ : H) (Y : ℝ≥0 → Ω → H) : Prop :=
  IsNormalCylindricalBrownian ℱ β P ∧ StronglyAdapted ℱ Y ∧
    (∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) ∧
    ∃ I : ℝ≥0 → Ω → H,
      IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y s ω)) I ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
        Y t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
          (∫ s in Ioo (0 : ℝ) (t : ℝ),
            b.spectralSemigroupOp ev hev ((t : ℝ) - s)
              (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) +
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω)) (t : ℝ) + I t ω

/-- Unapplied unfolding equation for `IsFeedbackBurgersMildSolution`. -/
theorem isFeedbackBurgersMildSolution_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (ϑ : ℝ) (bDrift FDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H))
    (h : ℝ≥0 → Ω → H) (x₀ : H) (Y : ℝ≥0 → Ω → H) :
    IsFeedbackBurgersMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ h x₀ Y =
      (IsNormalCylindricalBrownian ℱ β P ∧ StronglyAdapted ℱ Y ∧
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) ∧
        ∃ I : ℝ≥0 → Ω → H,
          IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y s ω)) I ∧
          ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
            Y t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
              (∫ s in Ioo (0 : ℝ) (t : ℝ),
                b.spectralSemigroupOp ev hev ((t : ℝ) - s)
                  (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) +
              burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω)) (t : ℝ) +
              I t ω) := by rfl

/-- Weak mild solution of a spectral Burgers-type SPDE (`h = 0`). -/
def IsBurgersWeakMildSolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (ϑ : ℝ) (bDrift FDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H))
    (x₀ : H) (X : ℝ≥0 → Ω → H) : Prop :=
  IsFeedbackBurgersMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ 0 x₀ X

/-- Unapplied unfolding equation for `IsBurgersWeakMildSolution`. -/
theorem isBurgersWeakMildSolution_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (ϑ : ℝ) (bDrift FDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H))
    (x₀ : H) (X : ℝ≥0 → Ω → H) :
    IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ x₀ X =
      IsFeedbackBurgersMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ 0 x₀ X := by rfl

/-- Weak mild solution of a spectral parabolic SPDE ($\mathrm{d}X_t = AX_t\,\mathrm{d}t +
b(t,X_t)\,\mathrm{d}t + \sigma(t,X_t)\,\mathrm{d}W_t$). -/
def IsWeakMildSolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (bDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H))
    (x₀ : H) (X : ℝ≥0 → Ω → H) : Prop :=
  IsBurgersWeakMildSolution ℱ P β b ev hev e₀ (1 / 2) bDrift 0 σ x₀ X

/-- Unapplied unfolding equation for `IsWeakMildSolution`. -/
theorem isWeakMildSolution_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (bDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H))
    (x₀ : H) (X : ℝ≥0 → Ω → H) :
    IsWeakMildSolution ℱ P β b ev hev e₀ bDrift σ x₀ X =
      IsBurgersWeakMildSolution ℱ P β b ev hev e₀ (1 / 2) bDrift 0 σ x₀ X := by rfl

section MildSolutionAPI

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k} {e₀ : ℕ → H₀}
  {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)} {x₀ : H}

/-- Logical characterization of `IsFeedbackBurgersMildSolution`. -/
@[simp, grind =]
theorem isFeedbackBurgersMildSolution_iff {ϑ : ℝ} {h : ℝ≥0 → Ω → H} {Y : ℝ≥0 → Ω → H} :
    IsFeedbackBurgersMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ h x₀ Y ↔
      IsNormalCylindricalBrownian ℱ β P ∧ StronglyAdapted ℱ Y ∧
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) ∧
        ∃ I : ℝ≥0 → Ω → H,
          IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y s ω)) I ∧
          ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
            Y t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
              (∫ s in Ioo (0 : ℝ) (t : ℝ),
                b.spectralSemigroupOp ev hev ((t : ℝ) - s)
                  (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) +
              burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω)) (t : ℝ) +
              I t ω := by rfl

/-- Logical characterization of `IsBurgersWeakMildSolution`. -/
@[simp, grind =]
theorem isBurgersWeakMildSolution_iff {ϑ : ℝ} {X : ℝ≥0 → Ω → H} :
    IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ x₀ X ↔
      IsNormalCylindricalBrownian ℱ β P ∧ StronglyAdapted ℱ X ∧
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
        ∃ I : ℝ≥0 → Ω → H,
          IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (X s ω)) I ∧
          ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
            X t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
              (∫ s in Ioo (0 : ℝ) (t : ℝ),
                b.spectralSemigroupOp ev hev ((t : ℝ) - s) (bDrift s (X s.toNNReal ω))) +
              burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) (t : ℝ) +
              I t ω := by
  simp only [IsBurgersWeakMildSolution, isFeedbackBurgersMildSolution_iff, Pi.zero_apply,
    add_zero]

/-- Logical characterization of `IsWeakMildSolution`. -/
@[simp, grind =]
theorem isWeakMildSolution_iff {X : ℝ≥0 → Ω → H} :
    IsWeakMildSolution ℱ P β b ev hev e₀ bDrift σ x₀ X ↔
      IsNormalCylindricalBrownian ℱ β P ∧ StronglyAdapted ℱ X ∧
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
        ∃ I : ℝ≥0 → Ω → H,
          IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (X s ω)) I ∧
          ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
            X t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
              (∫ s in Ioo (0 : ℝ) (t : ℝ),
                b.spectralSemigroupOp ev hev ((t : ℝ) - s) (bDrift s (X s.toNNReal ω))) +
              I t ω := by
  simp only [IsWeakMildSolution, isBurgersWeakMildSolution_iff, Pi.zero_apply]
  have hzero : ∀ t : ℝ≥0, burgersConvOp b ev hev (1 / 2) 0 (fun _ ↦ (0 : H)) (t : ℝ) = 0 :=
    fun t ↦ by simpa [Pi.zero_def] using burgersConvOp_zero_fun b ev hev (1 / 2) 0 (t : ℝ)
  simp only [hzero, add_zero]

/-- `IsWeakMildSolution` coincides with `IsBurgersWeakMildSolution` at zero Burgers nonlinearity
`FDrift = 0` for any fractional exponent `ϑ : ℝ`. -/
theorem isWeakMildSolution_iff_burgers_zero (ϑ : ℝ) {X : ℝ≥0 → Ω → H} :
    IsWeakMildSolution ℱ P β b ev hev e₀ bDrift σ x₀ X ↔
      IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bDrift 0 σ x₀ X := by
  simp only [isWeakMildSolution_iff, isBurgersWeakMildSolution_iff, Pi.zero_apply]
  have hzero : ∀ t : ℝ≥0, burgersConvOp b ev hev ϑ 0 (fun _ ↦ (0 : H)) (t : ℝ) = 0 :=
    fun t ↦ by simpa [Pi.zero_def] using burgersConvOp_zero_fun b ev hev ϑ 0 (t : ℝ)
  simp only [hzero, add_zero]

end MildSolutionAPI

end MildConvolutionsAndSolutions

section PathLawsAndExitTimes

variable {S : Type*} [TopologicalSpace S]

/-- Continuous-path law `P.map (ω ↦ (t ↦ X t ω))` on `C(ℝ≥0, S)`. -/
noncomputable def pathLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) : Measure C(ℝ≥0, S) :=
  P.map (fun ω ↦ (⟨fun t ↦ X t ω, hcont ω⟩ : C(ℝ≥0, S)))

/-- Unapplied unfolding equation for `pathLaw`. -/
theorem pathLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    pathLaw P X hcont = P.map (fun ω ↦ (⟨fun t ↦ X t ω, hcont ω⟩ : C(ℝ≥0, S))) := by rfl

/-- Finite-horizon continuous-path law on `C(Set.Icc (0 : ℝ) T, S)` via `pathRestrict T`. -/
noncomputable def pathLawOn {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → S) (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    Measure C(Set.Icc (0 : ℝ) T, S) :=
  (pathLaw P X hcont).map (pathRestrict T)

/-- Unapplied unfolding equation for `pathLawOn`. -/
theorem pathLawOn_def {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    pathLawOn T P X hcont = (pathLaw P X hcont).map (pathRestrict T) := by rfl

/-- Equality in path law on `C(ℝ≥0, S)` for two continuous processes `(P₁, X₁)` and `(P₂, X₂)`. -/
def HasSamePathLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : ℝ≥0 → Ω₁ → S) (hcont₁ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₁ t ω))
    (P₂ : Measure Ω₂) (X₂ : ℝ≥0 → Ω₂ → S) (hcont₂ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₂ t ω)) :
    Prop :=
  pathLaw P₁ X₁ hcont₁ = pathLaw P₂ X₂ hcont₂

/-- Unapplied unfolding equation for `HasSamePathLaw`. -/
theorem hasSamePathLaw_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : ℝ≥0 → Ω₁ → S) (hcont₁ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₁ t ω))
    (P₂ : Measure Ω₂) (X₂ : ℝ≥0 → Ω₂ → S) (hcont₂ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₂ t ω)) :
    HasSamePathLaw P₁ X₁ hcont₁ P₂ X₂ hcont₂ =
      (pathLaw P₁ X₁ hcont₁ = pathLaw P₂ X₂ hcont₂) := by rfl

/-- Logical characterization of `HasSamePathLaw`. -/
@[simp, grind =]
theorem hasSamePathLaw_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {X₁ : ℝ≥0 → Ω₁ → S} {hcont₁ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₁ t ω)}
    {P₂ : Measure Ω₂} {X₂ : ℝ≥0 → Ω₂ → S} {hcont₂ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₂ t ω)} :
    HasSamePathLaw P₁ X₁ hcont₁ P₂ X₂ hcont₂ ↔
      pathLaw P₁ X₁ hcont₁ = pathLaw P₂ X₂ hcont₂ := by rfl

/-- Bounded continuous test-functional uniqueness criterion on `C(Icc 0 T, E)`. -/
theorem pathLawOn_eq_of_forall_integral_eq {E : Type*} [MetricSpace E] {T : ℝ}
    {μ ν : Measure C(Set.Icc (0 : ℝ) T, E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : BoundedContinuousFunction C(Set.Icc (0 : ℝ) T, E) ℝ,
      ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure h

/-- Finite-horizon determination of full continuous-path laws on `C(ℝ≥0, E)` for a separable
metric state space `E`. -/
theorem pathLaw_eq_of_forall_map_pathRestrict_eq {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] {μ ν : Measure C(ℝ≥0, E)} [IsProbabilityMeasure μ]
    (hT : ∀ T > 0, μ.map (pathRestrict T) = ν.map (pathRestrict T)) : μ = ν := by
  let mE : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
  intro I
  let T : ℝ := (I.sup id : ℝ≥0) + 1
  have hTpos : 0 < T := by dsimp [T]; positivity
  let πT : C(Set.Icc (0 : ℝ) T, E) → (I → E) := fun γ t ↦
    γ ⟨(t.1 : ℝ), NNReal.coe_nonneg t.1, by
      have hle : (t.1 : ℝ) ≤ (I.sup id : ℝ≥0) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := id) t.2)
      dsimp [T]; linarith⟩
  have hπT : Measurable πT := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have hcomp : ContinuousMap.evalFinset I = πT ∘ pathRestrict T := by
    ext ω t; simp [πT, pathRestrict_apply, ContinuousMap.evalFinset_apply]
  rw [hcomp, ← Measure.map_map hπT (measurable_pathRestrict T), hT T hTpos,
    Measure.map_map hπT (measurable_pathRestrict T)]

/-- Finite-horizon uniqueness bridge for `HasSamePathLaw`. -/
theorem hasSamePathLaw_of_forall_pathLawOn_eq {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MetricSpace E] [SecondCountableTopology E]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    {X₁ : ℝ≥0 → Ω₁ → E} {X₂ : ℝ≥0 → Ω₂ → E}
    (hcont₁ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₁ t ω))
    (hcont₂ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₂ t ω))
    (hmeas₁ : Measurable (fun ω ↦ (⟨fun t ↦ X₁ t ω, hcont₁ ω⟩ : C(ℝ≥0, E))))
    (hT : ∀ T > 0, pathLawOn T P₁ X₁ hcont₁ = pathLawOn T P₂ X₂ hcont₂) :
    HasSamePathLaw P₁ X₁ hcont₁ P₂ X₂ hcont₂ := by
  have : IsProbabilityMeasure (pathLaw P₁ X₁ hcont₁) :=
    ⟨by rw [pathLaw_def, Measure.map_apply hmeas₁ MeasurableSet.univ]; simp⟩
  exact pathLaw_eq_of_forall_map_pathRestrict_eq hT

/-- Extended-real first exit time `inf {t ∈ ℝ≥0 | X t ω ∉ K}` in `ℝ≥0∞` (evaluating to `⊤` when
`X · ω` never leaves `K`). -/
noncomputable def nnrealExitTime {Ω E : Type*} (K : Set E) (X : ℝ≥0 → Ω → E) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : X t ω ∉ K), (t : ℝ≥0∞)

/-- Unapplied unfolding equation for `nnrealExitTime`. -/
theorem nnrealExitTime_def {Ω E : Type*} (K : Set E) (X : ℝ≥0 → Ω → E) :
    nnrealExitTime K X = fun ω ↦ ⨅ (t : ℝ≥0) (_ : X t ω ∉ K), (t : ℝ≥0∞) := by rfl

/-- Evaluation of `nnrealExitTime` at a sample point `ω`. -/
@[simp, grind =]
theorem nnrealExitTime_apply {Ω E : Type*} (K : Set E) (X : ℝ≥0 → Ω → E) (ω : Ω) :
    nnrealExitTime K X ω = ⨅ (t : ℝ≥0) (_ : X t ω ∉ K), (t : ℝ≥0∞) := by rfl

/-- If a trajectory stays inside `K` on `[0, T + 1]` (`0 ≤ T`), then its first exit time strictly
exceeds `ENNReal.ofReal T`. -/
theorem nnrealExitTime_gt_of_forall_mem_Icc {Ω E : Type*} {K : Set E} {X : ℝ≥0 → Ω → E}
    {ω : Ω} {T : ℝ} (hT : 0 ≤ T) (hmem : ∀ t : ℝ≥0, (t : ℝ) ≤ T + 1 → X t ω ∈ K) :
    ENNReal.ofReal T < nnrealExitTime K X ω := by
  have hlt : ENNReal.ofReal T < ENNReal.ofReal (T + 1) :=
    ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  refine hlt.trans_le (le_iInf₂ fun t ht ↦ ?_)
  have hgt : T + 1 < (t : ℝ) := by
    by_contra hle
    push Not at hle
    exact ht (hmem t hle)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hgt.le

end PathLawsAndExitTimes

/-! ### 3. Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Positive witness: $\ell^2(\mathbb{N}, \mathbb{R})$ with Dirichlet Laplacian eigenvalues
$\lambda_k = ((k + 1)\pi)^2$ and the identity embedding satisfies `IsSpectralEmbedding`. -/
theorem isSpectralEmbedding_dirichlet_l2 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H),
      IsSpectralEmbedding b (fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2) (Real.pi ^ 2) (1 / 2)
        (ContinuousLinearMap.id ℝ H) (fun k ↦ b k) 1 := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨b 0, 0, fun h ↦ by
    have hn := congrArg norm h; simp [b.orthonormal.1 0] at hn⟩
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance, hnt, b,
    hasSpectralSummabilityGap_dirichletLaplacian, Function.injective_id, zero_lt_one,
    fun _ ↦ rfl, fun k ↦ ?_⟩
  rw [b.orthonormal.1 k]

/-- Base-case witness: for `bDrift = 0` and `σ = 0`, the deterministic spectral semigroup orbit
`t ↦ b.spectralSemigroupOp ev hev t x₀` is a weak mild solution on a nontrivial filtered
probability space. -/
theorem exists_isWeakMildSolution_zero_noise {H H₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) (e₀ : ℕ → H₀) (x₀ : H) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ),
      @IsWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev hev e₀ 0 0 x₀
        (fun t _ ↦ b.spectralSemigroupOp ev hev (t : ℝ) x₀) := by
  obtain ⟨Ω, mΩ, hnt, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian ℕ
  refine ⟨Ω, mΩ, hnt, ℱ, P, β, ?_⟩
  rw [isWeakMildSolution_iff]
  refine ⟨hβ, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ b.continuous_spectralSemigroupOp_apply ev hev x₀, 0,
    isMildStochasticConv_zero hβ b ev e₀ 0,
    fun t ↦ Filter.Eventually.of_forall fun _ ↦ by simp⟩

/-- Sharpness counterexample for non-degeneracy: on any nontrivial real inner product space `H`
with surjective embedding `ι : H₀ →L[ℝ] H`, `σ = 0` fails
`IsRightInvertibleDiffusion ι 0 C_inv`. -/
theorem not_isRightInvertibleDiffusion_zero {H H₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    [Nontrivial H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ι : H₀ →L[ℝ] H} (hι : Function.Surjective ι) (C_inv : ℝ) :
    ¬ IsRightInvertibleDiffusion ι (0 : ℝ → H → (H₀ →L[ℝ] H)) C_inv := by
  rintro ⟨_, _, σ_inv, _, _, _, h⟩
  obtain ⟨_, H_ext, σ_ext, hzero, hright, _⟩ := h 1 zero_lt_one 0
  obtain ⟨u, hu0⟩ := exists_ne (0 : H)
  obtain ⟨huH, heq⟩ := hright u
  obtain ⟨v, hv⟩ := hι (σ_inv 1 0 u)
  obtain ⟨hvH, hv0⟩ := hzero v
  have hsub : (⟨σ_inv 1 0 u, huH⟩ : H_ext) = ⟨ι v, hvH⟩ := Subtype.ext hv.symm
  rw [hsub, hv0] at heq
  exact hu0 heq.symm

/-- Sharpness counterexample for linear growth: the quadratic map `x ↦ x ^ 2` on `ℝ` fails
`HasLinearGrowth M` for every `M : ℝ`. -/
theorem not_hasLinearGrowth_sq_real (M : ℝ) :
    ¬ HasLinearGrowth M (fun _ (x : ℝ) ↦ x ^ 2) := by
  intro ⟨hM, hbound⟩
  let x : ℝ := max (2 * M) 2
  have hx0 : 0 < x := by positivity
  have hx1 : 2 ≤ x := le_max_right _ _
  have hxM : 2 * M ≤ x := le_max_left _ _
  have h1 := hbound 1 zero_lt_one x
  rw [Real.norm_of_nonneg (sq_nonneg x), Real.norm_of_nonneg hx0.le] at h1
  nlinarith

/-- Sharpness counterexample for Hölder exponent positivity: no map satisfies
`IsLocallyHolderOn M 0 f`. -/
theorem not_isLocallyHolderOn_zero_exponent {H E : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup E] (M : ℝ) (f : ℝ → H → E) :
    ¬ IsLocallyHolderOn M 0 f := by
  intro ⟨_, hα, _⟩
  exact lt_irrefl (0 : ℝ) hα.1

end Witnesses

end ProbabilityTheory
