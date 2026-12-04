module

public import PaperLib.Probability.MarkovProcess.Lumpability
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Reversible Finite-State Negative Generators, Discrete Elliptic BVPs, and Square-Root Rates

Finite-state reversible negative Markov generators `Lstar` (so `Q = -Lstar` is a conservative
Markov generator in detailed balance with a strictly positive weight vector `π : I → ℝ`), discrete
`ℓ²(π)` Dirichlet forms and spectral orthogonality, maximum principles and unique solvability for
discrete Dirichlet boundary-value problems (governing discrete mean holding times and forward
committors), and the Lie--Fackeldey--Weber square-root Boltzmann discretization on finite simple
graphs.

## Main declarations

* `PaperLib.ProbabilityTheory.piWeightedInner`: discrete `π`-weighted inner product on `I → ℝ`,
  with `piWeightedInner_def`, `piWeightedInner_apply`, `piWeightedInner_comm`, linearity, and
  positivity (`piWeightedInner_self_nonneg`, `piWeightedInner_self_pos_iff`).
* `PaperLib.ProbabilityTheory.IsReversibleNegGenerator`: `π`-reversibility of a negative Markov
  generator `Lstar : Matrix I I ℝ`, with `isReversibleNegGenerator_def`,
  `isReversibleNegGenerator_iff`, projections, `IsReversibleNegGenerator.mulVec_const_eq_zero`,
  `IsReversibleNegGenerator.vecMul_neg_eq_zero`, `IsReversibleNegGenerator.vecMul_eq_zero`,
  Dirichlet-form symmetry (`IsReversibleNegGenerator.piWeightedInner_mulVec_eq`,
  `IsReversibleNegGenerator.piWeightedInner_mulVec_comm`,
  `IsReversibleNegGenerator.piWeightedInner_mulVec_self_nonneg`), and eigenfunction properties
  (`IsReversibleNegGenerator.sum_pi_mul_eq_zero_of_mulVec_eq_smul`,
  `IsReversibleNegGenerator.piWeightedInner_one_eq_zero_of_mulVec_eq_smul`,
  `IsReversibleNegGenerator.pos_of_mulVec_eq_smul`).
* `PaperLib.ProbabilityTheory.boltzmannWeight`, `PaperLib.ProbabilityTheory.sqrtNegGenerator`:
  Boltzmann weights and square-root negative generators on finite simple graphs, with
  `isReversibleNegGenerator_sqrtNegGenerator`, `canReachCompl_sqrtNegGenerator_of_connected`,
  `isStochasticMatrix_exp_neg_smul_sqrtNegGenerator`, and
  `detailedBalance_exp_neg_smul_sqrtNegGenerator`.
* `PaperLib.ProbabilityTheory.CanReachCompl`,
  `PaperLib.ProbabilityTheory.le_of_mulVec_nonpos_on_of_canReachCompl`,
  `PaperLib.ProbabilityTheory.ge_of_mulVec_nonneg_on_of_canReachCompl`,
  `PaperLib.ProbabilityTheory.eq_of_mulVec_eq_on_of_canReachCompl`,
  `PaperLib.ProbabilityTheory.existsUnique_discreteDirichletBVP`: discrete maximum/minimum
  principles, comparison, and unique solvability of the discrete Dirichlet boundary-value problem.
* `PaperLib.ProbabilityTheory.discreteMeanHoldingTime`,
  `PaperLib.ProbabilityTheory.discreteForwardCommittor`: canonical discrete mean holding times and
  forward committor functions with `_spec`, `_eq_iff`, positivity, domain monotonicity, and
  `[0, 1]` bounds.
* `PaperLib.ProbabilityTheory.directedCycleNegGeneratorFinThree`,
  `PaperLib.ProbabilityTheory.not_isReversibleNegGenerator_directedCycleFinThree`,
  `PaperLib.ProbabilityTheory.not_canReachCompl_zero_fin_two`: concrete `Fin 3` and `Fin 2`
  counterexamples for reversibility and complement reachability.
-/

public section

open scoped BigOperators Matrix

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Weighted inner product, reversible negative generators, and Boltzmann weights -/

section WeightedInner

variable {I : Type*} [Fintype I]

/-- The discrete `π`-weighted inner product `∑ i, π i * u i * v i` on `I → ℝ`. -/
def piWeightedInner (π u v : I → ℝ) : ℝ := ∑ i : I, π i * u i * v i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
theorem piWeightedInner_def (π : I → ℝ) :
    piWeightedInner π = fun u v ↦ ∑ i : I, π i * u i * v i := by
  ext u v; rw [piWeightedInner]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
@[grind =]
theorem piWeightedInner_apply (π u v : I → ℝ) :
    piWeightedInner π u v = ∑ i : I, π i * u i * v i := by
  rw [piWeightedInner]

/-- Symmetry of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
theorem piWeightedInner_comm (π u v : I → ℝ) :
    piWeightedInner π u v = piWeightedInner π v u := by
  simp only [piWeightedInner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left vanishing of `PaperLib.ProbabilityTheory.piWeightedInner` at zero. -/
theorem piWeightedInner_zero_left (π v : I → ℝ) : piWeightedInner π 0 v = 0 := by
  simp [piWeightedInner_apply]

/-- Right vanishing of `PaperLib.ProbabilityTheory.piWeightedInner` at zero. -/
theorem piWeightedInner_zero_right (π u : I → ℝ) : piWeightedInner π u 0 = 0 := by
  simp [piWeightedInner_apply]

/-- Left additivity of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
theorem piWeightedInner_add_left (π u₁ u₂ v : I → ℝ) :
    piWeightedInner π (u₁ + u₂) v = piWeightedInner π u₁ v + piWeightedInner π u₂ v := by
  simp only [piWeightedInner_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right additivity of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
theorem piWeightedInner_add_right (π u v₁ v₂ : I → ℝ) :
    piWeightedInner π u (v₁ + v₂) = piWeightedInner π u v₁ + piWeightedInner π u v₂ := by
  rw [piWeightedInner_comm, piWeightedInner_add_left, piWeightedInner_comm π v₁,
    piWeightedInner_comm π v₂]

/-- Left subtractivity of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
theorem piWeightedInner_sub_left (π u₁ u₂ v : I → ℝ) :
    piWeightedInner π (u₁ - u₂) v = piWeightedInner π u₁ v - piWeightedInner π u₂ v := by
  simp only [piWeightedInner_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right subtractivity of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
theorem piWeightedInner_sub_right (π u v₁ v₂ : I → ℝ) :
    piWeightedInner π u (v₁ - v₂) = piWeightedInner π u v₁ - piWeightedInner π u v₂ := by
  rw [piWeightedInner_comm, piWeightedInner_sub_left, piWeightedInner_comm π v₁,
    piWeightedInner_comm π v₂]

/-- Left scalar homogeneity of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
theorem piWeightedInner_smul_left (π : I → ℝ) (c : ℝ) (u v : I → ℝ) :
    piWeightedInner π (c • u) v = c * piWeightedInner π u v := by
  simp only [piWeightedInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar homogeneity of `PaperLib.ProbabilityTheory.piWeightedInner`. -/
theorem piWeightedInner_smul_right (π : I → ℝ) (c : ℝ) (u v : I → ℝ) :
    piWeightedInner π u (c • v) = c * piWeightedInner π u v := by
  rw [piWeightedInner_comm, piWeightedInner_smul_left, piWeightedInner_comm]

/-- Self inner product expressed as a `π`-weighted sum of squares. -/
theorem piWeightedInner_self_eq_sum_sq (π u : I → ℝ) :
    piWeightedInner π u u = ∑ i : I, π i * u i ^ 2 := by
  simp only [piWeightedInner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `piWeightedInner π u u` for nonnegative weights `π`. -/
theorem piWeightedInner_self_nonneg {π : I → ℝ} (hπ : ∀ i, 0 ≤ π i) (u : I → ℝ) :
    0 ≤ piWeightedInner π u u := by
  rw [piWeightedInner_self_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ i) (sq_nonneg _)

/-- Strict positivity characterization of `piWeightedInner π u u` for strictly positive weights
`π`. -/
theorem piWeightedInner_self_pos_iff {π : I → ℝ} (hπ : ∀ i, 0 < π i) (u : I → ℝ) :
    0 < piWeightedInner π u u ↔ u ≠ 0 := by
  rw [piWeightedInner_self_eq_sum_sq]
  refine ⟨fun h hu ↦ ?_, fun hne ↦ ?_⟩
  · subst hu
    simp at h
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ π i * u i ^ 2 := fun i _ ↦
      mul_nonneg (hπ i).le (sq_nonneg _)
    have hterm : 0 < π i₀ * u i₀ ^ 2 := mul_pos (hπ i₀) (sq_pos_iff.mpr hi₀)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

end WeightedInner

section ReversibleNegGenerator

variable {I : Type*} [Fintype I]

/-- A matrix `Lstar : Matrix I I ℝ` is a **`π`-reversible negative Markov generator** if `π` is
strictly positive everywhere, `Q = -Lstar` is a conservative Markov generator, and detailed balance
`π i * Lstar i j = π j * Lstar j i` holds for all `i, j : I`. -/
def IsReversibleNegGenerator (π : I → ℝ) (Lstar : Matrix I I ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ (-Lstar).IsMarkovGenerator ∧ ∀ i j, π i * Lstar i j = π j * Lstar j i

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsReversibleNegGenerator`. -/
theorem isReversibleNegGenerator_def (π : I → ℝ) (Lstar : Matrix I I ℝ) :
    IsReversibleNegGenerator π Lstar ↔
      (∀ i, 0 < π i) ∧ (-Lstar).IsMarkovGenerator ∧ ∀ i j, π i * Lstar i j = π j * Lstar j i := by
  rw [IsReversibleNegGenerator]

/-- Characterization of `PaperLib.ProbabilityTheory.IsReversibleNegGenerator`. -/
@[grind =]
theorem isReversibleNegGenerator_iff {π : I → ℝ} {Lstar : Matrix I I ℝ} :
    IsReversibleNegGenerator π Lstar ↔
      (∀ i, 0 < π i) ∧ (-Lstar).IsMarkovGenerator ∧ ∀ i j, π i * Lstar i j = π j * Lstar j i := by
  rw [IsReversibleNegGenerator]

/-- Strict positivity of the weight vector `π` from `IsReversibleNegGenerator π Lstar`. -/
theorem IsReversibleNegGenerator.pi_pos {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) : ∀ i, 0 < π i :=
  h.1

/-- The associated rate matrix `-Lstar` is a `Matrix.IsMarkovGenerator`. -/
theorem IsReversibleNegGenerator.isMarkovGenerator_neg {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) : (-Lstar).IsMarkovGenerator :=
  h.2.1

/-- Detailed balance `π i * Lstar i j = π j * Lstar j i` for a reversible negative generator. -/
theorem IsReversibleNegGenerator.detailed_balance {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) (i j : I) : π i * Lstar i j = π j * Lstar j i :=
  h.2.2 i j

/-- A reversible negative generator annihilates constant vectors on the right. -/
theorem IsReversibleNegGenerator.mulVec_const_eq_zero {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) (c : ℝ) : Lstar *ᵥ (fun _ ↦ c) = 0 := by
  have hneg : (-Lstar) *ᵥ (fun _ ↦ c) = 0 := h.isMarkovGenerator_neg.mulVec_const c
  rw [Matrix.neg_mulVec, neg_eq_zero] at hneg
  exact hneg

/-- A reversible negative generator annihilates the all-ones vector `1 : I → ℝ`. -/
theorem IsReversibleNegGenerator.mulVec_one_eq_zero {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) : Lstar *ᵥ (1 : I → ℝ) = 0 :=
  h.mulVec_const_eq_zero 1

end ReversibleNegGenerator

section BoltzmannAndSqrt

variable {I : Type*}

/-- Unnormalized Boltzmann weight `exp (-β * V i)` at potential `V` and inverse temperature `β`. -/
noncomputable def boltzmannWeight (V : I → ℝ) (β : ℝ) (i : I) : ℝ :=
  Real.exp (-β * V i)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.boltzmannWeight`. -/
theorem boltzmannWeight_def (V : I → ℝ) (β : ℝ) :
    boltzmannWeight V β = fun i ↦ Real.exp (-β * V i) := by
  ext i; rw [boltzmannWeight]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.boltzmannWeight`. -/
@[grind =]
theorem boltzmannWeight_apply (V : I → ℝ) (β : ℝ) (i : I) :
    boltzmannWeight V β i = Real.exp (-β * V i) := by
  rw [boltzmannWeight]

/-- Every Boltzmann weight is strictly positive. -/
theorem boltzmannWeight_pos (V : I → ℝ) (β : ℝ) (i : I) :
    0 < boltzmannWeight V β i :=
  Real.exp_pos _

/-- Lie--Fackeldey--Weber square-root negative generator on a finite simple graph `G`,
defined as `-stdRateMatrix (fun i j ↦ if G.Adj i j then √(π j / π i) else 0)` for
`π = boltzmannWeight V β`. -/
noncomputable def sqrtNegGenerator [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (V : I → ℝ) (β : ℝ) : Matrix I I ℝ :=
  -stdRateMatrix
    (fun i j ↦ if G.Adj i j then √(boltzmannWeight V β j / boltzmannWeight V β i) else 0)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.sqrtNegGenerator`. -/
theorem sqrtNegGenerator_def [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (V : I → ℝ) (β : ℝ) :
    sqrtNegGenerator G V β =
      -stdRateMatrix
        (fun i j ↦ if G.Adj i j then √(boltzmannWeight V β j / boltzmannWeight V β i) else 0) := by
  rw [sqrtNegGenerator]

/-- Adjacent off-diagonal entries of `PaperLib.ProbabilityTheory.sqrtNegGenerator`. -/
theorem sqrtNegGenerator_of_adj [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (V : I → ℝ) (β : ℝ) {i j : I} (hij : G.Adj i j) :
    sqrtNegGenerator G V β i j = -√(boltzmannWeight V β j / boltzmannWeight V β i) := by
  rw [sqrtNegGenerator_def, Matrix.neg_apply, stdRateMatrix_of_ne _ (G.ne_of_adj hij),
    ite_eq_left hij]

/-- Non-adjacent off-diagonal entries of `PaperLib.ProbabilityTheory.sqrtNegGenerator` vanish. -/
theorem sqrtNegGenerator_of_not_adj [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (V : I → ℝ) (β : ℝ) {i j : I} (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    sqrtNegGenerator G V β i j = 0 := by
  rw [sqrtNegGenerator_def, Matrix.neg_apply, stdRateMatrix_of_ne _ hne, ite_eq_right hnadj,
    neg_zero]

/-- Diagonal entries of `PaperLib.ProbabilityTheory.sqrtNegGenerator` equal the sum of square-root
edge ratios over neighbors. -/
theorem sqrtNegGenerator_diag [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (V : I → ℝ) (β : ℝ) (i : I) :
    sqrtNegGenerator G V β i i =
      ∑ j : I, if G.Adj i j then √(boltzmannWeight V β j / boltzmannWeight V β i) else 0 := by
  rw [sqrtNegGenerator_def, Matrix.neg_apply, stdRateMatrix_diag, neg_neg,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_right G.irrefl, zero_add]

end BoltzmannAndSqrt

/-! ### 2. Stationarity, Dirichlet form, and spectral properties -/

section DirichletAndSpectral

variable {I : Type*} [Fintype I]

/-- Stationarity of `π` for the rate matrix `-Lstar`: `π ᵥ* (-Lstar) = 0`. -/
theorem IsReversibleNegGenerator.vecMul_neg_eq_zero {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) : π ᵥ* (-Lstar) = 0 := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  have hdb : ∀ i : I, π i * (-Lstar) i j = π j * (-Lstar) j i := fun i ↦ by
    rw [Matrix.neg_apply, Matrix.neg_apply]
    linear_combination -(h.detailed_balance i j)
  rw [Finset.sum_congr rfl fun i _ ↦ hdb i, ← Finset.mul_sum, h.isMarkovGenerator_neg.row_sum j,
    mul_zero]

/-- Stationarity of `π` for the negative generator `Lstar`: `π ᵥ* Lstar = 0`. -/
theorem IsReversibleNegGenerator.vecMul_eq_zero {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) : π ᵥ* Lstar = 0 := by
  have hneg := h.vecMul_neg_eq_zero
  rw [Matrix.vecMul_neg, neg_eq_zero] at hneg
  exact hneg

/-- Self-adjointness of `Lstar` in `piWeightedInner π`:
`⟨u, Lstar *ᵥ v⟩_π = ⟨Lstar *ᵥ u, v⟩_π`. -/
theorem IsReversibleNegGenerator.piWeightedInner_mulVec_comm {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) (u v : I → ℝ) :
    piWeightedInner π u (Lstar *ᵥ v) = piWeightedInner π (Lstar *ᵥ u) v := by
  simp only [piWeightedInner_apply, Matrix.mulVec, dotProduct]
  calc
    ∑ i : I, π i * u i * ∑ j : I, Lstar i j * v j
        = ∑ i : I, ∑ j : I, (π i * Lstar i j) * (u i * v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : I, ∑ i : I, (π j * v j) * (Lstar j i * u i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h.detailed_balance i j]
          ring
    _ = ∑ j : I, π j * (∑ i : I, Lstar j i * u i) * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          ring

/-- Discrete `ℓ²(π)` Dirichlet form identity for a `π`-reversible negative Markov generator. -/
theorem IsReversibleNegGenerator.piWeightedInner_mulVec_eq {π : I → ℝ} {Lstar : Matrix I I ℝ}
    (h : IsReversibleNegGenerator π Lstar) (u v : I → ℝ) :
    piWeightedInner π u (Lstar *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : I, ∑ j : I, π i * (-Lstar i j) * (u i - u j) * (v i - v j) := by
  have hrow : ∀ i : I, ∑ j : I, -Lstar i j = 0 := fun i ↦ by
    simpa [Matrix.neg_apply] using h.isMarkovGenerator_neg.row_sum i
  have hcol : ∀ j : I, ∑ i : I, π i * -Lstar i j = 0 := fun j ↦ by
    simpa [Matrix.vecMul, dotProduct, Matrix.neg_apply] using congr_fun h.vecMul_neg_eq_zero j
  have hsplit : ∀ i j : I,
      π i * (-Lstar i j) * (u i - u j) * (v i - v j) =
        (u i * v i * (π i * -Lstar i j) + u j * v j * (π i * -Lstar i j)) +
          (π i * u i * (Lstar i j * v j) + π j * u j * (Lstar j i * v i)) := by
    intro i j
    have hdb := h.detailed_balance i j
    calc
      π i * (-Lstar i j) * (u i - u j) * (v i - v j)
          = (u i * v i * (π i * -Lstar i j) + u j * v j * (π i * -Lstar i j)) +
              (π i * u i * (Lstar i j * v j) + (π i * Lstar i j) * u j * v i) := by ring
      _ = (u i * v i * (π i * -Lstar i j) + u j * v j * (π i * -Lstar i j)) +
              (π i * u i * (Lstar i j * v j) + (π j * Lstar j i) * u j * v i) := by rw [hdb]
      _ = (u i * v i * (π i * -Lstar i j) + u j * v j * (π i * -Lstar i j)) +
              (π i * u i * (Lstar i j * v j) + π j * u j * (Lstar j i * v i)) := by ring
  have h1 : ∑ i : I, ∑ j : I, u i * v i * (π i * -Lstar i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpt : ∀ j : I, u i * v i * (π i * -Lstar i j) = (u i * v i * π i) * (-Lstar i j) :=
      fun _ ↦ by ring
    simp_rw [hpt, ← Finset.mul_sum, hrow i, mul_zero]
  have h2 : ∑ i : I, ∑ j : I, u j * v j * (π i * -Lstar i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, hcol j, mul_zero]
  have h3 : ∑ i : I, ∑ j : I, π i * u i * (Lstar i j * v j) = piWeightedInner π u (Lstar *ᵥ v) := by
    simp only [piWeightedInner_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
  have h4 : ∑ i : I, ∑ j : I, π j * u j * (Lstar j i * v i) = piWeightedInner π u (Lstar *ᵥ v) := by
    rw [Finset.sum_comm]
    simp only [piWeightedInner_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  have hdouble :
      ∑ i : I, ∑ j : I, π i * (-Lstar i j) * (u i - u j) * (v i - v j) =
        (∑ i : I, ∑ j : I, u i * v i * (π i * -Lstar i j) +
          ∑ i : I, ∑ j : I, u j * v j * (π i * -Lstar i j)) +
          (∑ i : I, ∑ j : I, π i * u i * (Lstar i j * v j) +
          ∑ i : I, ∑ j : I, π j * u j * (Lstar j i * v i)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
  rw [hdouble, h1, h2, h3, h4]
  ring

/-- Nonnegativity of the discrete Dirichlet energy `piWeightedInner π u (Lstar *ᵥ u)`. -/
theorem IsReversibleNegGenerator.piWeightedInner_mulVec_self_nonneg {π : I → ℝ}
    {Lstar : Matrix I I ℝ} (h : IsReversibleNegGenerator π Lstar) (u : I → ℝ) :
    0 ≤ piWeightedInner π u (Lstar *ᵥ u) := by
  rw [h.piWeightedInner_mulVec_eq u u]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hq : 0 ≤ -Lstar i j := by
      simpa only [Matrix.neg_apply] using h.isMarkovGenerator_neg.offDiag hij
    have h1 : 0 ≤ π i * (-Lstar i j) := mul_nonneg (h.pi_pos i).le hq
    nlinarith [mul_self_nonneg (u i - u j)]

/-- Any eigenfunction `f` of `Lstar` with nonzero eigenvalue `ε ≠ 0` is `π`-orthogonal to
constant vectors (`piWeightedInner π 1 f = 0`). -/
theorem IsReversibleNegGenerator.piWeightedInner_one_eq_zero_of_mulVec_eq_smul
    {π : I → ℝ} {Lstar : Matrix I I ℝ} (h : IsReversibleNegGenerator π Lstar)
    {f : I → ℝ} {ε : ℝ} (hf : Lstar *ᵥ f = ε • f) (hε : ε ≠ 0) :
    piWeightedInner π 1 f = 0 := by
  have hmul : ε * piWeightedInner π 1 f = 0 := by
    calc
      ε * piWeightedInner π 1 f
          = piWeightedInner π 1 (ε • f) := (piWeightedInner_smul_right π ε 1 f).symm
      _ = piWeightedInner π 1 (Lstar *ᵥ f) := by rw [hf]
      _ = piWeightedInner π (Lstar *ᵥ 1) f := h.piWeightedInner_mulVec_comm 1 f
      _ = piWeightedInner π 0 f := by rw [h.mulVec_one_eq_zero]
      _ = 0 := piWeightedInner_zero_left π f
  exact (mul_eq_zero.mp hmul).resolve_left hε

/-- Any eigenfunction `f` of `Lstar` with nonzero eigenvalue `ε ≠ 0` satisfies `∑ i, π i * f i = 0`.
-/
theorem IsReversibleNegGenerator.sum_pi_mul_eq_zero_of_mulVec_eq_smul
    {π : I → ℝ} {Lstar : Matrix I I ℝ} (h : IsReversibleNegGenerator π Lstar)
    {f : I → ℝ} {ε : ℝ} (hf : Lstar *ᵥ f = ε • f) (hε : ε ≠ 0) :
    ∑ i : I, π i * f i = 0 := by
  simpa [piWeightedInner_apply] using h.piWeightedInner_one_eq_zero_of_mulVec_eq_smul hf hε

/-- Every nonzero eigenvalue `ε ≠ 0` of a `π`-reversible negative Markov generator is strictly
positive (`0 < ε`). -/
theorem IsReversibleNegGenerator.pos_of_mulVec_eq_smul
    {π : I → ℝ} {Lstar : Matrix I I ℝ} (h : IsReversibleNegGenerator π Lstar)
    {f : I → ℝ} {ε : ℝ} (hf : Lstar *ᵥ f = ε • f) (hf0 : f ≠ 0) (hε : ε ≠ 0) :
    0 < ε := by
  have hnorm : 0 < piWeightedInner π f f := (piWeightedInner_self_pos_iff h.pi_pos f).mpr hf0
  have hnonneg : 0 ≤ ε * piWeightedInner π f f := by
    rw [← piWeightedInner_smul_right, ← hf]
    exact h.piWeightedInner_mulVec_self_nonneg f
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnonneg hnorm) hε.symm

private lemma detailedBalance_pow [DecidableEq I] {π : I → ℝ} {M : Matrix I I ℝ}
    (hdb : ∀ i j, π i * M i j = π j * M j i) (n : ℕ) (i j : I) :
    π i * (M ^ n) i j = π j * (M ^ n) j i := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; rfl
    · simp [pow_zero, hij, Ne.symm hij]
  | succ n ih =>
    conv_lhs => rw [pow_succ M n, Matrix.mul_apply]
    conv_rhs => rw [pow_succ' M n, Matrix.mul_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      π i * ((M ^ n) i k * M k j) = (π i * (M ^ n) i k) * M k j := (mul_assoc _ _ _).symm
      _ = (π k * (M ^ n) k i) * M k j := by rw [ih i k]
      _ = (π k * M k j) * (M ^ n) k i := by ring
      _ = (π j * M j k) * (M ^ n) k i := by rw [hdb k j]
      _ = π j * (M j k * (M ^ n) k i) := by ring

/-- Detailed balance of the continuous-time semigroup `NormedSpace.exp (-τ • Lstar)` with respect to
`π` for any `τ : ℝ`. -/
theorem IsReversibleNegGenerator.detailedBalance_exp_neg_smul [DecidableEq I]
    {π : I → ℝ} {Lstar : Matrix I I ℝ} (h : IsReversibleNegGenerator π Lstar) (τ : ℝ) (i j : I) :
    π i * NormedSpace.exp (-τ • Lstar) i j = π j * NormedSpace.exp (-τ • Lstar) j i := by
  have hdbM : ∀ a b : I, π a * (-τ • Lstar) a b = π b * (-τ • Lstar) b a := fun a b ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination (-τ) * h.detailed_balance a b
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • ((-τ • Lstar) ^ n))
      (NormedSpace.exp (-τ • Lstar)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-τ • Lstar)
  have heval (a b : I) :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) * ((-τ • Lstar) ^ n) a b)
        (NormedSpace.exp (-τ • Lstar) a b) :=
    let eval : Matrix I I ℝ →+ ℝ := ⟨⟨fun A ↦ A a b, rfl⟩, fun _ _ ↦ rfl⟩
    ((hsum.map eval (continuous_apply_apply a b)).congr_fun fun _ ↦ rfl)
  exact ((heval i j).mul_left (π i)).unique
    (((heval j i).mul_left (π j)).congr_fun fun n ↦ by
      have hp := detailedBalance_pow hdbM n i j
      linear_combination (n.factorial : ℝ)⁻¹ * hp)

/-- Stationarity of `π` under `NormedSpace.exp (-τ • Lstar)` for any `τ : ℝ`. -/
theorem IsReversibleNegGenerator.vecMul_exp_neg_smul [DecidableEq I]
    {π : I → ℝ} {Lstar : Matrix I I ℝ} (h : IsReversibleNegGenerator π Lstar) (τ : ℝ) :
    π ᵥ* NormedSpace.exp (-τ • Lstar) = π := by
  rw [show -τ • Lstar = τ • (-Lstar) by rw [smul_neg, neg_smul]]
  exact Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero h.vecMul_neg_eq_zero τ

end DirichletAndSpectral

/-! ### 3. Discrete Dirichlet BVP, mean holding time, and forward committor -/

section DiscreteDirichletBVP

variable {I : Type*}

/-- Every state in `S` can reach some state in `Sᶜ` along a finite sequence of strictly positive
transition rates of `Q`. -/
def CanReachCompl (Q : Matrix I I ℝ) (S : Set I) : Prop :=
  ∀ i ∈ S, ∃ j ∉ S, Relation.ReflTransGen (fun a b ↦ 0 < Q a b) i j

/-- Definitional expansion of `PaperLib.ProbabilityTheory.CanReachCompl`. -/
theorem canReachCompl_def (Q : Matrix I I ℝ) (S : Set I) :
    CanReachCompl Q S ↔
      ∀ i ∈ S, ∃ j ∉ S, Relation.ReflTransGen (fun a b ↦ 0 < Q a b) i j := by
  rw [CanReachCompl]

/-- Characterization of `PaperLib.ProbabilityTheory.CanReachCompl`. -/
@[grind =]
theorem canReachCompl_iff {Q : Matrix I I ℝ} {S : Set I} :
    CanReachCompl Q S ↔
      ∀ i ∈ S, ∃ j ∉ S, Relation.ReflTransGen (fun a b ↦ 0 < Q a b) i j := by
  rw [CanReachCompl]

variable [Fintype I]

/-- Discrete maximum principle: if `-Lstar` is a Markov generator, every state in `S` can reach
`Sᶜ` via positive rates of `-Lstar`, `(Lstar *ᵥ u) i ≤ 0` on `S`, and `u j ≤ M` on `Sᶜ`, then
`u i ≤ M` everywhere on `I`. -/
theorem le_of_mulVec_nonpos_on_of_canReachCompl {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S)
    {u : I → ℝ} {M : ℝ} (hsub : ∀ i ∈ S, (Lstar *ᵥ u) i ≤ 0) (hbd : ∀ j ∉ S, u j ≤ M) :
    ∀ i : I, u i ≤ M := by
  classical
  intro i₀
  by_contra! hlt
  let Mstar : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ u
  have hu_le : ∀ x : I, u x ≤ Mstar := fun x ↦ Finset.le_sup' u (Finset.mem_univ x)
  have hM_lt : M < Mstar := lt_of_lt_of_le hlt (hu_le i₀)
  have hstep : ∀ {a b : I}, a ∈ S → u a = Mstar → 0 < (-Lstar) a b → u b = Mstar := by
    intro a b haS haMax hab
    have hmul_eq : (Lstar *ᵥ u) a = ∑ y : I, (-Lstar) a y * (u a - u y) := by
      have hrow : ∑ y : I, (-Lstar) a y = 0 := hL.row_sum a
      calc
        (Lstar *ᵥ u) a = ∑ y : I, Lstar a y * u y := rfl
        _ = 0 * u a - ∑ y : I, (-Lstar) a y * u y := by
              simp [Matrix.neg_apply, Finset.sum_neg_distrib]
        _ = (∑ y : I, (-Lstar) a y) * u a - ∑ y : I, (-Lstar) a y * u y := by rw [hrow]
        _ = ∑ y : I, (-Lstar) a y * (u a - u y) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hterm_nonneg : ∀ y ∈ Finset.univ, 0 ≤ (-Lstar) a y * (u a - u y) := by
      intro y _
      rcases eq_or_ne a y with rfl | hay
      · simp
      · exact mul_nonneg (hL.offDiag hay) (sub_nonneg.mpr (haMax ▸ hu_le y))
    have hsum_nonneg : 0 ≤ ∑ y : I, (-Lstar) a y * (u a - u y) :=
      Finset.sum_nonneg hterm_nonneg
    have hsum_zero : ∑ y : I, (-Lstar) a y * (u a - u y) = 0 :=
      le_antisymm (hmul_eq ▸ hsub a haS) hsum_nonneg
    have hb_zero : (-Lstar) a b * (u a - u b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero b (Finset.mem_univ b)
    have hdiff : u a - u b = 0 := (mul_eq_zero.mp hb_zero).resolve_left hab.ne'
    linarith
  have hprop : ∀ {a b : I}, Relation.ReflTransGen (fun x y ↦ 0 < (-Lstar) x y) a b →
      u a = Mstar → u b = Mstar := by
    intro a b hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h ↦ h
    | @head x y hxy _ ih =>
      intro hx
      have hxS : x ∈ S := by
        by_contra hxnS
        exact not_le_of_gt hM_lt (hx ▸ hbd x hxnS)
      exact ih (hstep hxS hx hxy)
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ i₀⟩ u
  have ha₀_eq : u a₀ = Mstar := ha₀.symm
  have ha₀S : a₀ ∈ S := by
    by_contra ha₀nS
    exact not_le_of_gt hM_lt (ha₀_eq ▸ hbd a₀ ha₀nS)
  obtain ⟨j, hjS, hpath⟩ := hreach a₀ ha₀S
  exact not_le_of_gt hM_lt (hprop hpath ha₀_eq ▸ hbd j hjS)

/-- Discrete minimum principle: if `-Lstar` is a Markov generator, every state in `S` can reach
`Sᶜ` via positive rates of `-Lstar`, `0 ≤ (Lstar *ᵥ u) i` on `S`, and `m ≤ u j` on `Sᶜ`, then
`m ≤ u i` everywhere on `I`. -/
theorem ge_of_mulVec_nonneg_on_of_canReachCompl {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S)
    {u : I → ℝ} {m : ℝ} (hsup : ∀ i ∈ S, 0 ≤ (Lstar *ᵥ u) i) (hbd : ∀ j ∉ S, m ≤ u j) :
    ∀ i : I, m ≤ u i := by
  have hle := le_of_mulVec_nonpos_on_of_canReachCompl hL hreach (u := -u) (M := -m)
    (fun i hi ↦ by simpa [Matrix.mulVec_neg] using neg_nonpos.mpr (hsup i hi))
    (fun j hj ↦ neg_le_neg (hbd j hj))
  intro i
  have hi := hle i
  rw [Pi.neg_apply] at hi
  linarith

/-- Comparison principle for discrete elliptic operators on `S` with complement reachability. -/
theorem le_of_mulVec_le_on_of_canReachCompl {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S)
    {u₁ u₂ : I → ℝ} (hleS : ∀ i ∈ S, (Lstar *ᵥ u₁) i ≤ (Lstar *ᵥ u₂) i)
    (hleC : ∀ j ∉ S, u₁ j ≤ u₂ j) :
    ∀ i : I, u₁ i ≤ u₂ i := by
  have hle := le_of_mulVec_nonpos_on_of_canReachCompl hL hreach (u := u₁ - u₂) (M := 0)
    (fun i hi ↦ by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      exact sub_nonpos.mpr (hleS i hi))
    (fun j hj ↦ sub_nonpos.mpr (hleC j hj))
  intro i
  have hi := hle i
  rw [Pi.sub_apply] at hi
  linarith

/-- Uniqueness for the discrete Dirichlet boundary-value problem on `S`. -/
theorem eq_of_mulVec_eq_on_of_canReachCompl {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S)
    {u₁ u₂ : I → ℝ} (heqS : ∀ i ∈ S, (Lstar *ᵥ u₁) i = (Lstar *ᵥ u₂) i)
    (heqC : ∀ j ∉ S, u₁ j = u₂ j) :
    u₁ = u₂ := by
  have h12 := le_of_mulVec_le_on_of_canReachCompl hL hreach
    (fun i hi ↦ (heqS i hi).le) (fun j hj ↦ (heqC j hj).le)
  have h21 := le_of_mulVec_le_on_of_canReachCompl hL hreach
    (fun i hi ↦ (heqS i hi).ge) (fun j hj ↦ (heqC j hj).ge)
  exact funext fun i ↦ le_antisymm (h12 i) (h21 i)

/-- Existence and uniqueness for the discrete Dirichlet boundary-value problem: given source
`g` on `S` and boundary data `h` on `Sᶜ`, there exists a unique `u : I → ℝ` satisfying
`(Lstar *ᵥ u) i = g i` on `S` and `u j = h j` on `Sᶜ`. -/
theorem existsUnique_discreteDirichletBVP {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S)
    (g h : I → ℝ) :
    ∃! u : I → ℝ, (∀ i ∈ S, (Lstar *ᵥ u) i = g i) ∧ (∀ j ∉ S, u j = h j) := by
  classical
  let T : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun u i ↦ if i ∈ S then (Lstar *ᵥ u) i else u i
      map_add' := fun u v ↦ funext fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi, Matrix.mulVec_add]
        · simp [hi]
      map_smul' := fun c u ↦ funext fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi, Matrix.mulVec_smul]
        · simp [hi] }
  have hT_inj : Function.Injective T := by
    intro u₁ u₂ hu
    refine eq_of_mulVec_eq_on_of_canReachCompl hL hreach ?_ ?_
    · intro i hi
      have hcongr := congr_fun hu i
      simpa [T, hi] using hcongr
    · intro j hj
      have hcongr := congr_fun hu j
      simpa [T, hj] using hcongr
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  let rhs : I → ℝ := fun i ↦ if i ∈ S then g i else h i
  obtain ⟨u, hu⟩ := hT_surj rhs
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have hcongr := congr_fun hu i
    simpa [T, rhs, hi] using hcongr
  · intro j hj
    have hcongr := congr_fun hu j
    simpa [T, rhs, hj] using hcongr
  · intro v ⟨hvS, hvC⟩
    refine eq_of_mulVec_eq_on_of_canReachCompl hL hreach ?_ ?_
    · intro i hi
      have hcongr := congr_fun hu i
      have hu_i : (Lstar *ᵥ u) i = g i := by simpa [T, rhs, hi] using hcongr
      exact (hvS i hi).trans hu_i.symm
    · intro j hj
      have hcongr := congr_fun hu j
      have hu_j : u j = h j := by simpa [T, rhs, hj] using hcongr
      exact (hvC j hj).trans hu_j.symm

/-- Canonical discrete mean holding time `t_S : I → ℝ` solving `(Lstar *ᵥ t_S) i = 1` on `S` and
`t_S j = 0` on `Sᶜ` when `(-Lstar).IsMarkovGenerator` and `CanReachCompl (-Lstar) S`, and
defaulting to `0` otherwise. -/
noncomputable def discreteMeanHoldingTime (Lstar : Matrix I I ℝ) (S : Set I) : I → ℝ := by
  classical
  exact if h : (-Lstar).IsMarkovGenerator ∧ CanReachCompl (-Lstar) S then
    (existsUnique_discreteDirichletBVP h.1 h.2 (fun _ ↦ 1) (fun _ ↦ 0)).choose
  else 0

/-- Defining Dirichlet specification of `PaperLib.ProbabilityTheory.discreteMeanHoldingTime`. -/
theorem discreteMeanHoldingTime_spec {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S) :
    (∀ i ∈ S, (Lstar *ᵥ discreteMeanHoldingTime Lstar S) i = 1) ∧
      (∀ j ∉ S, discreteMeanHoldingTime Lstar S j = 0) := by
  classical
  dsimp only [discreteMeanHoldingTime]
  rw [dite_eq_left ⟨hL, hreach⟩]
  exact (existsUnique_discreteDirichletBVP hL hreach (fun _ ↦ 1) (fun _ ↦ 0)).choose_spec.1

/-- Uniqueness characterization of `PaperLib.ProbabilityTheory.discreteMeanHoldingTime`. -/
theorem discreteMeanHoldingTime_eq_iff {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S) {u : I → ℝ} :
    discreteMeanHoldingTime Lstar S = u ↔
      (∀ i ∈ S, (Lstar *ᵥ u) i = 1) ∧ (∀ j ∉ S, u j = 0) := by
  have hspec := discreteMeanHoldingTime_spec hL hreach
  refine ⟨fun h ↦ h ▸ hspec, fun ⟨huS, huC⟩ ↦ ?_⟩
  exact eq_of_mulVec_eq_on_of_canReachCompl hL hreach
    (fun i hi ↦ (hspec.1 i hi).trans (huS i hi).symm)
    (fun j hj ↦ (hspec.2 j hj).trans (huC j hj).symm)

/-- Nonnegativity of `PaperLib.ProbabilityTheory.discreteMeanHoldingTime` on all states. -/
theorem discreteMeanHoldingTime_nonneg {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S) (i : I) :
    0 ≤ discreteMeanHoldingTime Lstar S i := by
  have hspec := discreteMeanHoldingTime_spec hL hreach
  exact ge_of_mulVec_nonneg_on_of_canReachCompl hL hreach
    (fun k hk ↦ by rw [hspec.1 k hk]; exact zero_le_one)
    (fun j hj ↦ by rw [hspec.2 j hj]) i

/-- Strict positivity of `PaperLib.ProbabilityTheory.discreteMeanHoldingTime` at every state
`i ∈ S`. -/
theorem discreteMeanHoldingTime_pos_of_mem {Lstar : Matrix I I ℝ} {S : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hreach : CanReachCompl (-Lstar) S)
    {i : I} (hi : i ∈ S) :
    0 < discreteMeanHoldingTime Lstar S i := by
  have hnn : ∀ j : I, 0 ≤ discreteMeanHoldingTime Lstar S j :=
    discreteMeanHoldingTime_nonneg hL hreach
  refine lt_of_le_of_ne (hnn i) ?_
  intro hzero
  have hspec := discreteMeanHoldingTime_spec hL hreach
  have hmul : (Lstar *ᵥ discreteMeanHoldingTime Lstar S) i = 1 := hspec.1 i hi
  have hzero' : discreteMeanHoldingTime Lstar S i = 0 := hzero.symm
  have hnonpos : (Lstar *ᵥ discreteMeanHoldingTime Lstar S) i ≤ 0 := by
    have hsum_neg : (Lstar *ᵥ discreteMeanHoldingTime Lstar S) i =
        -∑ j : I, (-Lstar) i j * discreteMeanHoldingTime Lstar S j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
        neg_neg]
    rw [hsum_neg, neg_nonpos]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [hzero']
    · exact mul_nonneg (hL.offDiag hij) (hnn j)
  linarith

/-- Domain monotonicity of `PaperLib.ProbabilityTheory.discreteMeanHoldingTime`: `S₁ ⊆ S₂` implies
`discreteMeanHoldingTime Lstar S₁ i ≤ discreteMeanHoldingTime Lstar S₂ i` for all `i : I`. -/
theorem discreteMeanHoldingTime_mono {Lstar : Matrix I I ℝ} {S₁ S₂ : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (h12 : S₁ ⊆ S₂)
    (hreach₁ : CanReachCompl (-Lstar) S₁) (hreach₂ : CanReachCompl (-Lstar) S₂) (i : I) :
    discreteMeanHoldingTime Lstar S₁ i ≤ discreteMeanHoldingTime Lstar S₂ i := by
  have hspec₁ := discreteMeanHoldingTime_spec hL hreach₁
  have hspec₂ := discreteMeanHoldingTime_spec hL hreach₂
  refine le_of_mulVec_le_on_of_canReachCompl hL hreach₁ ?_ ?_ i
  · intro k hk
    rw [hspec₁.1 k hk, hspec₂.1 k (h12 hk)]
  · intro j hj
    rw [hspec₁.2 j hj]
    exact discreteMeanHoldingTime_nonneg hL hreach₂ j

/-- Canonical discrete forward committor `ξ : I → ℝ` solving `ξ = 1` on `A`, `ξ = 0` on `B`, and
`Lstar *ᵥ ξ = 0` on `(A ∪ B)ᶜ` when `(-Lstar).IsMarkovGenerator`, `Disjoint A B`, and
`CanReachCompl (-Lstar) (A ∪ B)ᶜ`, and defaulting to `0` otherwise. -/
noncomputable def discreteForwardCommittor (Lstar : Matrix I I ℝ) (A B : Set I) : I → ℝ := by
  classical
  exact if h : (-Lstar).IsMarkovGenerator ∧ Disjoint A B ∧ CanReachCompl (-Lstar) (A ∪ B)ᶜ then
    (existsUnique_discreteDirichletBVP h.1 h.2.2 0 (fun i ↦ if i ∈ A then 1 else 0)).choose
  else 0

/-- Defining boundary-value specification of
`PaperLib.ProbabilityTheory.discreteForwardCommittor`. -/
theorem discreteForwardCommittor_spec {Lstar : Matrix I I ℝ} {A B : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hAB : Disjoint A B)
    (hreach : CanReachCompl (-Lstar) (A ∪ B)ᶜ) :
    (∀ i ∈ A, discreteForwardCommittor Lstar A B i = 1) ∧
      (∀ j ∈ B, discreteForwardCommittor Lstar A B j = 0) ∧
      (∀ k ∈ (A ∪ B)ᶜ, (Lstar *ᵥ discreteForwardCommittor Lstar A B) k = 0) := by
  classical
  dsimp only [discreteForwardCommittor]
  rw [dite_eq_left ⟨hL, hAB, hreach⟩]
  have hsol :=
    (existsUnique_discreteDirichletBVP hL hreach 0 (fun i ↦ if i ∈ A then 1 else 0)).choose_spec.1
  refine ⟨fun i hiA ↦ ?_, fun j hjB ↦ ?_, fun k hk ↦ hsol.1 k hk⟩
  · have hiC : i ∉ (A ∪ B)ᶜ := by simp [hiA]
    simpa [hiA] using hsol.2 i hiC
  · have hjC : j ∉ (A ∪ B)ᶜ := by simp [hjB]
    have hjA : j ∉ A := Set.disjoint_right.mp hAB hjB
    simpa [hjA] using hsol.2 j hjC

/-- Uniqueness characterization of `PaperLib.ProbabilityTheory.discreteForwardCommittor`. -/
theorem discreteForwardCommittor_eq_iff {Lstar : Matrix I I ℝ} {A B : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hAB : Disjoint A B)
    (hreach : CanReachCompl (-Lstar) (A ∪ B)ᶜ) {ξ : I → ℝ} :
    discreteForwardCommittor Lstar A B = ξ ↔
      (∀ i ∈ A, ξ i = 1) ∧ (∀ j ∈ B, ξ j = 0) ∧ (∀ k ∈ (A ∪ B)ᶜ, (Lstar *ᵥ ξ) k = 0) := by
  have hspec := discreteForwardCommittor_spec hL hAB hreach
  refine ⟨fun h ↦ h ▸ hspec, fun ⟨hA, hB, hC⟩ ↦ ?_⟩
  refine eq_of_mulVec_eq_on_of_canReachCompl hL hreach ?_ ?_
  · intro k hk
    rw [hspec.2.2 k hk, hC k hk]
  · intro j hj
    have hjAB : j ∈ A ∪ B := Set.notMem_compl_iff.mp hj
    rcases hjAB with hjA | hjB
    · rw [hspec.1 j hjA, hA j hjA]
    · rw [hspec.2.1 j hjB, hB j hjB]

/-- Lower bound `0 ≤ discreteForwardCommittor Lstar A B i`. -/
theorem discreteForwardCommittor_nonneg {Lstar : Matrix I I ℝ} {A B : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hAB : Disjoint A B)
    (hreach : CanReachCompl (-Lstar) (A ∪ B)ᶜ) (i : I) :
    0 ≤ discreteForwardCommittor Lstar A B i := by
  have hspec := discreteForwardCommittor_spec hL hAB hreach
  refine ge_of_mulVec_nonneg_on_of_canReachCompl hL hreach
    (fun k hk ↦ (hspec.2.2 k hk).ge) (fun j hj ↦ ?_) i
  have hjAB : j ∈ A ∪ B := Set.notMem_compl_iff.mp hj
  rcases hjAB with hjA | hjB
  · rw [hspec.1 j hjA]; exact zero_le_one
  · rw [hspec.2.1 j hjB]

/-- Upper bound `discreteForwardCommittor Lstar A B i ≤ 1`. -/
theorem discreteForwardCommittor_le_one {Lstar : Matrix I I ℝ} {A B : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hAB : Disjoint A B)
    (hreach : CanReachCompl (-Lstar) (A ∪ B)ᶜ) (i : I) :
    discreteForwardCommittor Lstar A B i ≤ 1 := by
  have hspec := discreteForwardCommittor_spec hL hAB hreach
  refine le_of_mulVec_nonpos_on_of_canReachCompl hL hreach
    (fun k hk ↦ (hspec.2.2 k hk).le) (fun j hj ↦ ?_) i
  have hjAB : j ∈ A ∪ B := Set.notMem_compl_iff.mp hj
  rcases hjAB with hjA | hjB
  · rw [hspec.1 j hjA]
  · rw [hspec.2.1 j hjB]; exact zero_le_one

/-- Combined `[0, 1]` range bounds for
`PaperLib.ProbabilityTheory.discreteForwardCommittor`. -/
theorem discreteForwardCommittor_bounds {Lstar : Matrix I I ℝ} {A B : Set I}
    (hL : (-Lstar).IsMarkovGenerator) (hAB : Disjoint A B)
    (hreach : CanReachCompl (-Lstar) (A ∪ B)ᶜ) (i : I) :
    0 ≤ discreteForwardCommittor Lstar A B i ∧ discreteForwardCommittor Lstar A B i ≤ 1 :=
  ⟨discreteForwardCommittor_nonneg hL hAB hreach i,
    discreteForwardCommittor_le_one hL hAB hreach i⟩

end DiscreteDirichletBVP

/-! ### 4. Square-root discretization properties -/

section SqrtDiscretization

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The square-root negative generator `sqrtNegGenerator G V β` is a reversible negative Markov
generator with respect to `boltzmannWeight V β`. -/
theorem isReversibleNegGenerator_sqrtNegGenerator (G : SimpleGraph I) [DecidableRel G.Adj]
    (V : I → ℝ) (β : ℝ) :
    IsReversibleNegGenerator (boltzmannWeight V β) (sqrtNegGenerator G V β) := by
  refine ⟨boltzmannWeight_pos V β, ?_, fun i j ↦ ?_⟩
  · rw [sqrtNegGenerator_def, neg_neg]
    exact isMarkovGenerator_stdRateMatrix fun i j ↦ by split_ifs <;> positivity
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · by_cases hadj : G.Adj i j
      · have hadj' : G.Adj j i := hadj.symm
        rw [sqrtNegGenerator_of_adj G V β hadj, sqrtNegGenerator_of_adj G V β hadj']
        have hpi : 0 < boltzmannWeight V β i := boltzmannWeight_pos V β i
        have hpj : 0 < boltzmannWeight V β j := boltzmannWeight_pos V β j
        rw [Real.sqrt_div hpj.le, Real.sqrt_div hpi.le]
        have hsi : √(boltzmannWeight V β i) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
        have hsj : √(boltzmannWeight V β j) ≠ 0 := (Real.sqrt_pos.mpr hpj).ne'
        have hleft :
            boltzmannWeight V β i * -(√(boltzmannWeight V β j) / √(boltzmannWeight V β i)) =
              -(√(boltzmannWeight V β i) * √(boltzmannWeight V β j)) := by
          rw [mul_neg, neg_inj]
          field_simp [hsi]
          exact (Real.sq_sqrt hpi.le).symm
        have hright :
            boltzmannWeight V β j * -(√(boltzmannWeight V β i) / √(boltzmannWeight V β j)) =
              -(√(boltzmannWeight V β i) * √(boltzmannWeight V β j)) := by
          rw [mul_neg, neg_inj]
          field_simp [hsj]
          exact (Real.sq_sqrt hpj.le).symm
        exact hleft.trans hright.symm
      · have hnadj' : ¬G.Adj j i := fun hji ↦ hadj hji.symm
        rw [sqrtNegGenerator_of_not_adj G V β hij hadj,
          sqrtNegGenerator_of_not_adj G V β hij.symm hnadj', mul_zero, mul_zero]

/-- On a connected simple graph `G`, every proper subset `S` (`Sᶜ.Nonempty`) satisfies
`CanReachCompl (-sqrtNegGenerator G V β) S`. -/
theorem canReachCompl_sqrtNegGenerator_of_connected (G : SimpleGraph I) [DecidableRel G.Adj]
    (V : I → ℝ) (β : ℝ) (hG : G.Connected) {S : Set I} (hne : Sᶜ.Nonempty) :
    CanReachCompl (-sqrtNegGenerator G V β) S := by
  intro i _
  obtain ⟨j, hj⟩ := hne
  refine ⟨j, hj, ?_⟩
  have hreach : Relation.ReflTransGen G.Adj i j := (G.reachable_iff_reflTransGen i j).mp (hG i j)
  refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) i j hreach
  rw [Matrix.neg_apply, sqrtNegGenerator_of_adj G V β hab, neg_neg]
  exact Real.sqrt_pos.mpr (div_pos (boltzmannWeight_pos V β b) (boltzmannWeight_pos V β a))

/-- For every `τ ≥ 0`, `NormedSpace.exp (-τ • sqrtNegGenerator G V β)` is row-stochastic. -/
theorem isStochasticMatrix_exp_neg_smul_sqrtNegGenerator (G : SimpleGraph I) [DecidableRel G.Adj]
    (V : I → ℝ) (β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsStochasticMatrix (NormedSpace.exp (-τ • sqrtNegGenerator G V β)) := by
  rw [show -τ • sqrtNegGenerator G V β = τ • (-sqrtNegGenerator G V β) by rw [smul_neg, neg_smul]]
  exact Matrix.isStochasticMatrix_exp_smul
    (isReversibleNegGenerator_sqrtNegGenerator G V β).isMarkovGenerator_neg hτ

/-- For every `τ : ℝ`, `NormedSpace.exp (-τ • sqrtNegGenerator G V β)` satisfies detailed balance
with respect to `boltzmannWeight V β`. -/
theorem detailedBalance_exp_neg_smul_sqrtNegGenerator (G : SimpleGraph I) [DecidableRel G.Adj]
    (V : I → ℝ) (β τ : ℝ) (i j : I) :
    boltzmannWeight V β i * NormedSpace.exp (-τ • sqrtNegGenerator G V β) i j =
      boltzmannWeight V β j * NormedSpace.exp (-τ • sqrtNegGenerator G V β) j i :=
  (isReversibleNegGenerator_sqrtNegGenerator G V β).detailedBalance_exp_neg_smul τ i j

/-- For every `τ : ℝ`, `boltzmannWeight V β` is stationary for
`NormedSpace.exp (-τ • sqrtNegGenerator G V β)`. -/
theorem vecMul_exp_neg_smul_sqrtNegGenerator (G : SimpleGraph I) [DecidableRel G.Adj]
    (V : I → ℝ) (β τ : ℝ) :
    boltzmannWeight V β ᵥ* NormedSpace.exp (-τ • sqrtNegGenerator G V β) = boltzmannWeight V β :=
  (isReversibleNegGenerator_sqrtNegGenerator G V β).vecMul_exp_neg_smul τ

end SqrtDiscretization

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Three-state path graph `0 - 1 - 2` on `Fin 3`. -/
private def pathGraphFinThree : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

/-- Decidable adjacency for `pathGraphFinThree`. -/
private instance instDecidableRelPathGraphFinThreeAdj : DecidableRel pathGraphFinThree.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- `pathGraphFinThree` is connected. -/
private theorem pathGraphFinThree_connected : pathGraphFinThree.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Adj.reachable (by simp [pathGraphFinThree])
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (by simp [pathGraphFinThree])

/-- Symmetric barrier potential `![0, 1, 0]` on `Fin 3`. -/
private def symmPotFinThree : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0

/-- Positive witness on `Fin 3`: for `pathGraphFinThree` with symmetric barrier potential
`symmPotFinThree` and `β = 1`, `sqrtNegGenerator` is a nonzero `boltzmannWeight`-reversible
negative Markov generator, the holding time on `{0, 1}` is strictly positive, the forward
committor from `{0}` to `{2}` equals `1 / 2` at state `1`, and `exp (-L*)` is stochastic and
satisfies detailed balance. -/
private theorem sqrtNegGenerator_pathGraphFinThree_witness :
    let Lstar := sqrtNegGenerator pathGraphFinThree symmPotFinThree 1
    let π := boltzmannWeight symmPotFinThree 1
    IsReversibleNegGenerator π Lstar ∧
      Lstar ≠ 0 ∧
      CanReachCompl (-Lstar) ({0, 1} : Set (Fin 3)) ∧
      0 < discreteMeanHoldingTime Lstar ({0, 1} : Set (Fin 3)) 1 ∧
      discreteForwardCommittor Lstar ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) 1 = 1 / 2 ∧
      IsStochasticMatrix (NormedSpace.exp (-(1 : ℝ) • Lstar)) ∧
      (∀ i j, π i * NormedSpace.exp (-(1 : ℝ) • Lstar) i j =
        π j * NormedSpace.exp (-(1 : ℝ) • Lstar) j i) := by
  dsimp only
  set Lstar := sqrtNegGenerator pathGraphFinThree symmPotFinThree 1
  set π := boltzmannWeight symmPotFinThree 1
  have hrev := isReversibleNegGenerator_sqrtNegGenerator pathGraphFinThree symmPotFinThree 1
  have hne : Lstar ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 0) 1
    dsimp only [Lstar] at h01
    rw [sqrtNegGenerator_of_adj pathGraphFinThree symmPotFinThree 1
      (by simp [pathGraphFinThree])] at h01
    have hpos : 0 < √(π 1 / π 0) :=
      Real.sqrt_pos.mpr (div_pos (boltzmannWeight_pos _ _ _) (boltzmannWeight_pos _ _ _))
    simp only [Matrix.zero_apply, neg_eq_zero] at h01
    change √(π 1 / π 0) = 0 at h01
    linarith
  have hreachS : CanReachCompl (-Lstar) ({0, 1} : Set (Fin 3)) :=
    canReachCompl_sqrtNegGenerator_of_connected pathGraphFinThree symmPotFinThree 1
      pathGraphFinThree_connected ⟨2, by simp⟩
  have hhold : 0 < discreteMeanHoldingTime Lstar ({0, 1} : Set (Fin 3)) 1 :=
    discreteMeanHoldingTime_pos_of_mem hrev.isMarkovGenerator_neg hreachS (by simp)
  have hdisj : Disjoint ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) := by
    rw [Set.disjoint_singleton]
    decide
  have hreachAB : CanReachCompl (-Lstar) (({0} : Set (Fin 3)) ∪ {2})ᶜ :=
    canReachCompl_sqrtNegGenerator_of_connected pathGraphFinThree symmPotFinThree 1
      pathGraphFinThree_connected ⟨0, by simp⟩
  let ξ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 1 / 2 else 0
  have hξ_eq : discreteForwardCommittor Lstar ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) = ξ := by
    rw [discreteForwardCommittor_eq_iff hrev.isMarkovGenerator_neg hdisj hreachAB]
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [Set.mem_singleton_iff] at hi; subst hi; simp [ξ]
    · simp only [Set.mem_singleton_iff] at hj; subst hj; simp [ξ]
    · have hk1 : k = 1 := by
        fin_cases k <;> simp_all [Set.mem_compl_iff, Set.mem_singleton_iff]
      subst hk1
      have hadj10 : pathGraphFinThree.Adj 1 0 := by simp [pathGraphFinThree]
      have hnadj11 : ¬pathGraphFinThree.Adj 1 1 := pathGraphFinThree.loopless.irrefl 1
      have hadj12 : pathGraphFinThree.Adj 1 2 := by simp [pathGraphFinThree]
      have h02 : symmPotFinThree 0 = symmPotFinThree 2 := by simp [symmPotFinThree]
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        sqrtNegGenerator_of_adj pathGraphFinThree symmPotFinThree 1 hadj10,
        sqrtNegGenerator_diag pathGraphFinThree symmPotFinThree 1 1,
        sqrtNegGenerator_of_adj pathGraphFinThree symmPotFinThree 1 hadj12]
      simp only [Fin.sum_univ_three, ite_eq_left hadj10, ite_eq_right hnadj11,
        ite_eq_left hadj12, ξ]
      norm_num [boltzmannWeight_apply]
      rw [h02]
      ring
  refine ⟨hrev, hne, hreachS, hhold, by rw [hξ_eq]; simp [ξ],
    isStochasticMatrix_exp_neg_smul_sqrtNegGenerator
      pathGraphFinThree symmPotFinThree 1 zero_le_one,
    detailedBalance_exp_neg_smul_sqrtNegGenerator pathGraphFinThree symmPotFinThree 1 1⟩

/-- Non-reversible negative generator on `Fin 3` induced by the directed 3-cycle `0 → 1 → 2 → 0`.
-/
noncomputable def directedCycleNegGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  -stdRateMatrix fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

/-- Negative sharpness witness: `directedCycleNegGeneratorFinThree` satisfies
`(-Lstar).IsMarkovGenerator`, yet fails `IsReversibleNegGenerator π Lstar` for every weight
vector `π : Fin 3 → ℝ`. -/
theorem not_isReversibleNegGenerator_directedCycleFinThree :
    (-directedCycleNegGeneratorFinThree).IsMarkovGenerator ∧
      ∀ π : Fin 3 → ℝ, ¬IsReversibleNegGenerator π directedCycleNegGeneratorFinThree := by
  refine ⟨?_, fun π hrev ↦ ?_⟩
  · rw [directedCycleNegGeneratorFinThree, neg_neg]
    exact isMarkovGenerator_stdRateMatrix fun i j ↦ by split_ifs <;> norm_num
  · have hdb := hrev.detailed_balance 0 1
    have h01 : directedCycleNegGeneratorFinThree 0 1 = -1 := by
      rw [directedCycleNegGeneratorFinThree, Matrix.neg_apply,
        stdRateMatrix_of_ne _ (by decide)]
      norm_num
    have h10 : directedCycleNegGeneratorFinThree 1 0 = 0 := by
      rw [directedCycleNegGeneratorFinThree, Matrix.neg_apply,
        stdRateMatrix_of_ne _ (by decide)]
      norm_num
    rw [h01, h10, mul_zero, mul_neg_one, neg_eq_zero] at hdb
    exact (hrev.pi_pos 0).ne' hdb

/-- Sharpness witness for `CanReachCompl`: for the zero generator `0 : Matrix (Fin 2) (Fin 2) ℝ`,
`(-0).IsMarkovGenerator` holds, `CanReachCompl (-0) {0}` fails, and the homogeneous Dirichlet
problem on `{0}` has distinct solutions `0` and `fun i ↦ if i = 0 then 1 else 0`. -/
theorem not_canReachCompl_zero_fin_two :
    (-(0 : Matrix (Fin 2) (Fin 2) ℝ)).IsMarkovGenerator ∧
      ¬CanReachCompl (-(0 : Matrix (Fin 2) (Fin 2) ℝ)) ({0} : Set (Fin 2)) ∧
      ∃ u : Fin 2 → ℝ, u ≠ 0 ∧
        (∀ i ∈ ({0} : Set (Fin 2)), ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) i = 0) ∧
        (∀ j ∉ ({0} : Set (Fin 2)), u j = 0) := by
  refine ⟨by simp, fun hreach ↦ ?_,
    fun i ↦ if i = 0 then 1 else 0, fun h ↦ by simpa using congr_fun h 0,
    fun i _ ↦ by simp, fun j hj ↦ by simp only [Set.mem_singleton_iff] at hj; simp [hj]⟩
  obtain ⟨j, hj, hpath⟩ := hreach 0 (Set.mem_singleton 0)
  have hconst : ∀ a b : Fin 2,
      Relation.ReflTransGen (fun x y ↦ 0 < (-(0 : Matrix (Fin 2) (Fin 2) ℝ)) x y) a b →
        a = b := by
    intro a b hab_path
    induction hab_path using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head x y hxy _ _ =>
      simp only [neg_zero, Matrix.zero_apply, lt_self_iff_false] at hxy
  exact hj ((hconst 0 j hpath) ▸ Set.mem_singleton 0)

/-- Sharpness witness for nonzero eigenvalue hypotheses: on `pathGraphFinThree`, `1 : Fin 3 → ℝ` is
a nonzero eigenvector of `Lstar` with eigenvalue `0`, showing `ε ≠ 0` is essential for both
`π`-orthogonality to `1` and strict positivity `0 < ε`. -/
private theorem eigenvalue_zero_sharpness_witness :
    let Lstar := sqrtNegGenerator pathGraphFinThree symmPotFinThree 1
    let π := boltzmannWeight symmPotFinThree 1
    Lstar *ᵥ (1 : Fin 3 → ℝ) = (0 : ℝ) • (1 : Fin 3 → ℝ) ∧
      (1 : Fin 3 → ℝ) ≠ 0 ∧
      ∑ i : Fin 3, π i * (1 : Fin 3 → ℝ) i ≠ 0 := by
  dsimp only
  have hrev := isReversibleNegGenerator_sqrtNegGenerator pathGraphFinThree symmPotFinThree 1
  refine ⟨by rw [hrev.mulVec_one_eq_zero, zero_smul], fun h ↦ one_ne_zero (congr_fun h 0), ?_⟩
  have hpos : 0 < ∑ i : Fin 3, boltzmannWeight symmPotFinThree 1 i * (1 : Fin 3 → ℝ) i := by
    simp only [Pi.one_apply, mul_one]
    exact Finset.sum_pos (fun i _ ↦ boltzmannWeight_pos _ _ i) Finset.univ_nonempty
  exact hpos.ne'

end Witnesses

end PaperLib.ProbabilityTheory
