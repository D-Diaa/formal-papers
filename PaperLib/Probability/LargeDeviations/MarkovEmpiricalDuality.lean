module

public import PaperLib.Probability.LargeDeviations.MarkovEmpiricalPair
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Data.EReal.Operations

/-!
# Perron–Frobenius Contraction Duality and Observable Markov Empirical LDPs

Following Dembo and Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed. (Springer,
1998), Section 3.1 (Theorems 3.1.2 and 3.1.6), this module derives the Donsker–Varadhan empirical
measure LDP, the Perron–Frobenius Legendre–Fenchel empirical observable mean LDP, their full
contraction duality identities, finite-alphabet reindexing and sigma-marginal interfaces, and the
two-state golden-mean benchmark under standard Lean axioms:

1. **Contraction and Strong Duality**:
   `ProbabilityTheory.contractedRate_markovPairRate_eq_markovLegendreRate`,
   `ProbabilityTheory.markovLegendreRate_single_eq_markovDonskerVaradhanRate`,
   `ProbabilityTheory.contractedRate_rowMarginal_markovPairRate`,
   `ProbabilityTheory.contractedRate_markovDonskerVaradhanRate_eq_markovLegendreRate`, goodness
   and convexity of both contracted rates, and
   `ProbabilityTheory.markovDonskerVaradhanRate_eq_zero_iff`.
2. **Donsker–Varadhan and Observable Empirical Mean LDPs**:
   `ProbabilityTheory.hasLDP_markovLetterEmpirical` (Theorem 3.1.6) and
   `ProbabilityTheory.hasLDP_markovEmpiricalMean` (Theorem 3.1.2).
3. **Simplex, Reindexing, and Sigma-Projection Interfaces**:
   `ProbabilityTheory.markovDonskerVaradhanRate_reindex`,
   `ProbabilityTheory.markovLegendreRate_reindex`,
   `ProbabilityTheory.contractedRate_sigmaFst_markovDonskerVaradhanRate`, and
   `ProbabilityTheory.hasLDP_markovLetterEmpirical_comp_equiv`.
4. **Golden-Mean Markov Chain Benchmark**: `ProbabilityTheory.goldenMeanStochastic` and its
   zero, finite-positive, and infinite-rate Donsker–Varadhan regimes together with its empirical
   occupation LDP.

## Main declarations

- `ProbabilityTheory.ereal_markovLegendreRate_eq_iSup`,
  `ProbabilityTheory.markovLegendreRate_combo_le`,
  `ProbabilityTheory.markovDonskerVaradhanRate_combo_le`
- `ProbabilityTheory.contractedRate_markovPairRate_eq_markovLegendreRate`,
  `ProbabilityTheory.markovLegendreRate_single_eq_markovDonskerVaradhanRate`,
  `ProbabilityTheory.contractedRate_rowMarginal_markovPairRate`,
  `ProbabilityTheory.contractedRate_markovDonskerVaradhanRate_eq_markovLegendreRate`,
  `ProbabilityTheory.isGoodRateFunction_markovDonskerVaradhanRate`,
  `ProbabilityTheory.isGoodRateFunction_markovLegendreRate`,
  `ProbabilityTheory.markovDonskerVaradhanRate_eq_zero_iff`
- `ProbabilityTheory.hasLDP_markovLetterEmpirical`,
  `ProbabilityTheory.hasLDP_markovEmpiricalMean`
- `ProbabilityTheory.markovDonskerVaradhanRate_eq_top_of_notMem_stdSimplex`,
  `ProbabilityTheory.ereal_markovDonskerVaradhanRate_eq_iSup_of_mem_stdSimplex`,
  `ProbabilityTheory.markovDonskerVaradhanRate_reindex`,
  `ProbabilityTheory.markovLegendreRate_reindex`,
  `ProbabilityTheory.contractedRate_sigmaFst_markovDonskerVaradhanRate`,
  `ProbabilityTheory.hasLDP_markovLetterEmpirical_comp_equiv`
- `ProbabilityTheory.goldenMeanStochastic`,
  `ProbabilityTheory.goldenMeanStochastic_mem_rowStochastic`,
  `ProbabilityTheory.isIrreducible_goldenMeanStochastic`,
  `ProbabilityTheory.markovDonskerVaradhanRate_goldenMeanStochastic_stationary`,
  `ProbabilityTheory.markovDonskerVaradhanRate_goldenMeanStochastic_three_quarters`,
  `ProbabilityTheory.markovDonskerVaradhanRate_goldenMeanStochastic_three_quarters_pos_lt_top`,
  `ProbabilityTheory.markovDonskerVaradhanRate_goldenMeanStochastic_one_quarter`,
  `ProbabilityTheory.hasLDP_markovLetterEmpirical_goldenMeanStochastic`
-/

public section

namespace ProbabilityTheory

open Filter Matrix MeasureTheory TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Unrestricted EReal supremum, convexity, and strong contraction duality -/

section Duality

variable {α ι : Type*}

private lemma coe_ennreal_iSup_ofReal_eq' {κ : Type*} {φ : κ → ℝ} (h0 : ∃ u₀, 0 ≤ φ u₀) :
    ((⨆ u, ENNReal.ofReal (φ u) : ℝ≥0∞) : EReal) = ⨆ u, ((φ u : ℝ) : EReal) := by
  obtain ⟨u₀, hu₀⟩ := h0
  refine le_antisymm ?_ (iSup_le fun u ↦ ?_)
  · by_cases htop : (⨆ u, ((φ u : ℝ) : EReal)) = ⊤
    · rw [htop]; exact le_top
    have hnonneg : (0 : EReal) ≤ ⨆ u, ((φ u : ℝ) : EReal) :=
      (EReal.coe_nonneg.mpr hu₀).trans (le_iSup (fun v ↦ ((φ v : ℝ) : EReal)) u₀)
    have hbot : (⨆ u, ((φ u : ℝ) : EReal)) ≠ ⊥ := fun h ↦ by
      rw [h] at hnonneg; exact absurd hnonneg (by decide)
    set s : EReal := ⨆ u, ((φ u : ℝ) : EReal)
    have hs_nonneg : 0 ≤ s.toReal := EReal.toReal_nonneg hnonneg
    have hle_enn : (⨆ u, ENNReal.ofReal (φ u)) ≤ ENNReal.ofReal s.toReal :=
      iSup_le fun u ↦ ENNReal.ofReal_le_ofReal <| EReal.coe_le_coe_iff.mp <| by
        rw [EReal.coe_toReal htop hbot]; exact le_iSup (fun v ↦ ((φ v : ℝ) : EReal)) u
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_enn).trans_eq ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left hs_nonneg, EReal.coe_toReal htop hbot]
  · refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_iSup (fun v ↦ ENNReal.ofReal (φ v)) u))
    rw [EReal.coe_ennreal_ofReal]; exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)

private lemma markovTiltedMatrix_zero [Fintype ι] (P : Matrix α α ℝ) (f : α → (ι → ℝ)) :
    markovTiltedMatrix P f 0 = P := by
  ext i j
  simp

/-- For a row-stochastic matrix `P` on a nonempty finite state space, `markovLegendreRate P f z`
equals the unrestricted `EReal` Legendre–Fenchel supremum without `max 0` truncation. -/
theorem ereal_markovLegendreRate_eq_iSup [Fintype α] [Nonempty α] [DecidableEq α] [Fintype ι]
    {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (f : α → (ι → ℝ)) (z : ι → ℝ) :
    (markovLegendreRate P f z : EReal) =
      ⨆ y : ι → ℝ,
        (((∑ k : ι, y k * z k) -
          Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)) : ℝ) : EReal) := by
  rw [markovLegendreRate_def]
  refine coe_ennreal_iSup_ofReal_eq' ⟨0, ?_⟩
  rw [markovTiltedMatrix_zero, Matrix.perronRoot_eq_one_of_mem_rowStochastic hP]
  simp

/-- Convexity of `markovLegendreRate P f` on `ι → ℝ`. -/
theorem markovLegendreRate_combo_le [Fintype α] [Fintype ι] (P : Matrix α α ℝ) (f : α → (ι → ℝ))
    {t₁ t₂ : ℝ≥0} (ht : t₁ + t₂ = 1) (z₁ z₂ : ι → ℝ) :
    markovLegendreRate P f ((t₁ : ℝ) • z₁ + (t₂ : ℝ) • z₂) ≤
      (t₁ : ℝ≥0∞) * markovLegendreRate P f z₁ + (t₂ : ℝ≥0∞) * markovLegendreRate P f z₂ := by
  rw [markovLegendreRate_def P f ((t₁ : ℝ) • z₁ + (t₂ : ℝ) • z₂),
    markovLegendreRate_def P f z₁, markovLegendreRate_def P f z₂]
  refine iSup_le fun y ↦ ?_
  have htR : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
  set ρlog : ℝ := Real.log (Matrix.perronRoot (markovTiltedMatrix P f y))
  have hsum : ∑ k : ι, y k * (((t₁ : ℝ) • z₁ + (t₂ : ℝ) • z₂) k) =
      (t₁ : ℝ) * (∑ k : ι, y k * z₁ k) + (t₂ : ℝ) * (∑ k : ι, y k * z₂ k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
      (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hsplit : (∑ k : ι, y k * (((t₁ : ℝ) • z₁ + (t₂ : ℝ) • z₂) k)) - ρlog =
      (t₁ : ℝ) * ((∑ k : ι, y k * z₁ k) - ρlog) +
        (t₂ : ℝ) * ((∑ k : ι, y k * z₂ k) - ρlog) := by
    rw [hsum]
    linear_combination ρlog * htR
  calc ENNReal.ofReal ((∑ k : ι, y k * (((t₁ : ℝ) • z₁ + (t₂ : ℝ) • z₂) k)) - ρlog)
      ≤ ENNReal.ofReal ((t₁ : ℝ) * ((∑ k : ι, y k * z₁ k) - ρlog)) +
          ENNReal.ofReal ((t₂ : ℝ) * ((∑ k : ι, y k * z₂ k) - ρlog)) :=
        hsplit ▸ ENNReal.ofReal_add_le
    _ = (t₁ : ℝ≥0∞) * ENNReal.ofReal ((∑ k : ι, y k * z₁ k) - ρlog) +
          (t₂ : ℝ≥0∞) * ENNReal.ofReal ((∑ k : ι, y k * z₂ k) - ρlog) := by
        rw [ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_iSup (fun y' : ι → ℝ ↦ ENNReal.ofReal
          ((∑ k : ι, y' k * z₁ k) - Real.log (Matrix.perronRoot (markovTiltedMatrix P f y')))) y)
          bot_le)
        (mul_le_mul_of_nonneg_left (le_iSup (fun y' : ι → ℝ ↦ ENNReal.ofReal
          ((∑ k : ι, y' k * z₂ k) - Real.log (Matrix.perronRoot (markovTiltedMatrix P f y')))) y)
          bot_le)

/-- Convexity of `markovDonskerVaradhanRate P` on `α → ℝ`. -/
theorem markovDonskerVaradhanRate_combo_le [Fintype α] (P : Matrix α α ℝ) {t₁ t₂ : ℝ≥0}
    (ht : t₁ + t₂ = 1) (r₁ r₂ : α → ℝ) :
    markovDonskerVaradhanRate P ((t₁ : ℝ) • r₁ + (t₂ : ℝ) • r₂) ≤
      (t₁ : ℝ≥0∞) * markovDonskerVaradhanRate P r₁ +
        (t₂ : ℝ≥0∞) * markovDonskerVaradhanRate P r₂ := by
  rcases eq_or_lt_of_le t₁.2 with ht1 | ht1
  · have ht1' : t₁ = 0 := NNReal.coe_eq_zero.mp ht1.symm
    have ht2' : t₂ = 1 := by simpa [ht1'] using ht
    simp [ht1', ht2']
  rcases eq_or_lt_of_le t₂.2 with ht2 | ht2
  · have ht2' : t₂ = 0 := NNReal.coe_eq_zero.mp ht2.symm
    have ht1' : t₁ = 1 := by simpa [ht2'] using ht
    simp [ht1', ht2']
  by_cases hr1 : (∀ j, 0 ≤ r₁ j) ∧ ∑ j, r₁ j = 1
  swap
  · rw [markovDonskerVaradhanRate_eq_top_of_not_mem_simplex P hr1,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp ht1.ne')), top_add]
    exact le_top
  by_cases hr2 : (∀ j, 0 ≤ r₂ j) ∧ ∑ j, r₂ j = 1
  swap
  · rw [markovDonskerVaradhanRate_eq_top_of_not_mem_simplex P hr2,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp ht2.ne')), add_top]
    exact le_top
  have htR : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
  have hr_nonneg : ∀ j, 0 ≤ ((t₁ : ℝ) • r₁ + (t₂ : ℝ) • r₂) j := fun j ↦
    add_nonneg (mul_nonneg t₁.2 (hr1.1 j)) (mul_nonneg t₂.2 (hr2.1 j))
  have hr_sum : ∑ j, ((t₁ : ℝ) • r₁ + (t₂ : ℝ) • r₂) j = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hr1.2, hr2.2, mul_one, htR]
  rw [markovDonskerVaradhanRate_of_mem_simplex P hr_nonneg hr_sum,
    markovDonskerVaradhanRate_of_mem_simplex P hr1.1 hr1.2,
    markovDonskerVaradhanRate_of_mem_simplex P hr2.1 hr2.2]
  refine iSup_le fun u ↦ ?_
  have hsplit : ∑ j : α, ((t₁ : ℝ) • r₁ + (t₂ : ℝ) • r₂) j * Real.log (u.1 j / (u.1 ᵥ* P) j) =
      (t₁ : ℝ) * (∑ j : α, r₁ j * Real.log (u.1 j / (u.1 ᵥ* P) j)) +
        (t₂ : ℝ) * (∑ j : α, r₂ j * Real.log (u.1 j / (u.1 ᵥ* P) j)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
      (Finset.sum_congr rfl fun j _ ↦ by ring)
  calc ENNReal.ofReal (∑ j : α, ((t₁ : ℝ) • r₁ + (t₂ : ℝ) • r₂) j *
          Real.log (u.1 j / (u.1 ᵥ* P) j))
      ≤ ENNReal.ofReal ((t₁ : ℝ) * (∑ j : α, r₁ j * Real.log (u.1 j / (u.1 ᵥ* P) j))) +
          ENNReal.ofReal ((t₂ : ℝ) * (∑ j : α, r₂ j * Real.log (u.1 j / (u.1 ᵥ* P) j))) :=
        hsplit ▸ ENNReal.ofReal_add_le
    _ = (t₁ : ℝ≥0∞) * ENNReal.ofReal (∑ j : α, r₁ j * Real.log (u.1 j / (u.1 ᵥ* P) j)) +
          (t₂ : ℝ≥0∞) * ENNReal.ofReal (∑ j : α, r₂ j * Real.log (u.1 j / (u.1 ᵥ* P) j)) := by
        rw [ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ (t₁ : ℝ≥0∞) * (⨆ v : {v : α → ℝ // ∀ j, 0 < v j},
            ENNReal.ofReal (∑ j : α, r₁ j * Real.log (v.1 j / (v.1 ᵥ* P) j))) +
          (t₂ : ℝ≥0∞) * (⨆ v : {v : α → ℝ // ∀ j, 0 < v j},
            ENNReal.ofReal (∑ j : α, r₂ j * Real.log (v.1 j / (v.1 ᵥ* P) j))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_iSup (fun v : {v : α → ℝ // ∀ j, 0 < v j} ↦
            ENNReal.ofReal (∑ j : α, r₁ j * Real.log (v.1 j / (v.1 ᵥ* P) j))) u) bot_le)
          (mul_le_mul_of_nonneg_left (le_iSup (fun v : {v : α → ℝ // ∀ j, 0 < v j} ↦
            ENNReal.ofReal (∑ j : α, r₂ j * Real.log (v.1 j / (v.1 ᵥ* P) j))) u) bot_le)

private lemma markovLegendreRate_le_markovPairRate [Fintype α] [Nonempty α] [DecidableEq α]
    [Fintype ι] {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible)
    (f : α → (ι → ℝ)) {Q : α × α → ℝ} :
    markovLegendreRate P f (fun k ↦ ∑ a : α, (∑ b : α, Q (a, b)) * f a k) ≤
      markovPairRate P Q := by
  by_cases hmem : IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0
  swap
  · rw [markovPairRate_eq_top_of_not hmem]
    exact le_top
  obtain ⟨hQ_nonneg, hQ_sum, hQ_bal⟩ := isShiftBalancedPairProb_iff.mp hmem.1
  have hsupp := hmem.2
  let r : α → ℝ := fun a ↦ ∑ c : α, Q (a, c)
  have hr_sum : ∑ a : α, r a = 1 := by simpa [r, Fintype.sum_prod_type] using hQ_sum
  have hcol : ∀ b : α, ∑ a : α, Q (a, b) = r b := fun b ↦ (hQ_bal b).symm
  rw [markovPairRate_of_isShiftBalancedPairProb hmem.1 hsupp, markovLegendreRate_def]
  refine iSup_le fun y ↦ ?_
  set M : Matrix α α ℝ := markovTiltedMatrix P f y
  have hM_irr : M.IsIrreducible := isIrreducible_markovTiltedMatrix_iff.mpr hirr
  obtain ⟨ρ, u, _, hρ_pos, hu_pos, _, hMu, _, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hM_irr
  have hρ_eq : Matrix.perronRoot M = ρ :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr hρ_pos.le hu_pos hMu
  rw [hρ_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  let w : α × α → ℝ := fun q ↦ r q.1 * M q.1 q.2 * u q.2 / (ρ * u q.1)
  have hw_nonneg : ∀ q : α × α, 0 ≤ w q := fun q ↦ by
    dsimp [w, M]
    rw [markovTiltedMatrix_apply]
    exact div_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun c _ ↦ hQ_nonneg (q.1, c))
      (mul_nonneg (nonneg_of_mem_rowStochastic hP) (Real.exp_pos _).le)) (hu_pos q.2).le)
      (mul_pos hρ_pos (hu_pos q.1)).le
  have hw_sum : ∑ q : α × α, w q = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ a : α, ∑ b : α, r a * M a b * u b / (ρ * u a)
        = ∑ a : α, (r a / (ρ * u a)) * ∑ b : α, M a b * u b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : α, (r a / (ρ * u a)) * (ρ * u a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hrow := congrFun hMu a
          simp only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at hrow
          rw [hrow]
      _ = ∑ a : α, r a := Finset.sum_congr rfl fun a _ ↦
          div_mul_cancel₀ _ (mul_pos hρ_pos (hu_pos a)).ne'
      _ = 1 := hr_sum
  have hkl_ge : 0 ≤ ∑ q : α × α, if 0 < Q q then Q q * Real.log (Q q / w q) else 0 := by
    have hsum0 : ∑ q : α × α, (Q q - w q) = 0 := by
      rw [Finset.sum_sub_distrib, hQ_sum, hw_sum, sub_self]
    have hterm : ∀ q : α × α,
        Q q - w q ≤ if 0 < Q q then Q q * Real.log (Q q / w q) else 0 := fun q ↦ by
      rcases (hQ_nonneg q).eq_or_lt with hq0 | hq_pos
      · rw [← hq0, ite_eq_right (lt_irrefl (0 : ℝ)), zero_sub, neg_nonpos]
        exact hw_nonneg q
      · rw [ite_eq_left hq_pos]
        have hP_pos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hq_pos.ne' (hsupp q.1 q.2 hle)
        have hr_pos : 0 < r q.1 := hq_pos.trans_le
          (Finset.single_le_sum (fun c _ ↦ hQ_nonneg (q.1, c)) (Finset.mem_univ q.2))
        have hM_pos : 0 < M q.1 q.2 := by
          dsimp [M]; rw [markovTiltedMatrix_apply]; exact mul_pos hP_pos (Real.exp_pos _)
        have hw_pos : 0 < w q :=
          div_pos (mul_pos (mul_pos hr_pos hM_pos) (hu_pos q.2)) (mul_pos hρ_pos (hu_pos q.1))
        have hlog := Real.self_sub_one_le_mul_log (div_nonneg hq_pos.le hw_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hlog hw_pos.le
        have h1 : w q * (Q q / w q - 1) = Q q - w q := by field_simp [hw_pos.ne']
        have h2 : w q * (Q q / w q * Real.log (Q q / w q)) = Q q * Real.log (Q q / w q) := by
          field_simp [hw_pos.ne']
        linarith
    have hsum_le : ∑ q : α × α, (Q q - w q) ≤
        ∑ q : α × α, if 0 < Q q then Q q * Real.log (Q q / w q) else 0 :=
      Finset.sum_le_sum fun q _ ↦ hterm q
    linarith
  have hsum_eq :
      ∑ q : α × α, (if 0 < Q q then Q q * Real.log (Q q / w q) else 0) =
        (∑ q : α × α, if 0 < Q q then
            Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) +
          Real.log ρ - ∑ k : ι, y k * (∑ a : α, r a * f a k) := by
    have hsplit : ∀ q : α × α,
        (if 0 < Q q then Q q * Real.log (Q q / w q) else 0) =
          (if 0 < Q q then Q q * Real.log (Q q / (r q.1 * P q.1 q.2)) else 0) +
            Q q * Real.log ρ + Q q * (Real.log (u q.1) - Real.log (u q.2)) -
            Q q * (∑ k : ι, y k * f q.2 k) := fun q ↦ by
      rcases (hQ_nonneg q).eq_or_lt with hq0 | hq_pos
      · simp [← hq0]
      · have hP_pos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hq_pos.ne' (hsupp q.1 q.2 hle)
        have hr_pos : 0 < r q.1 := hq_pos.trans_le
          (Finset.single_le_sum (fun c _ ↦ hQ_nonneg (q.1, c)) (Finset.mem_univ q.2))
        have hM_pos : 0 < M q.1 q.2 := by
          dsimp [M]; rw [markovTiltedMatrix_apply]; exact mul_pos hP_pos (Real.exp_pos _)
        have hw_pos : 0 < w q :=
          div_pos (mul_pos (mul_pos hr_pos hM_pos) (hu_pos q.2)) (mul_pos hρ_pos (hu_pos q.1))
        have hrP_pos : 0 < r q.1 * P q.1 q.2 := mul_pos hr_pos hP_pos
        have hexp_pos : 0 < Real.exp (∑ k : ι, y k * f q.2 k) := Real.exp_pos _
        have hfac : Q q / w q = (Q q / (r q.1 * P q.1 q.2)) *
            (ρ * u q.1 / (u q.2 * Real.exp (∑ k : ι, y k * f q.2 k))) := by
          dsimp [w, M]
          rw [markovTiltedMatrix_apply]
          field_simp [hr_pos.ne', hP_pos.ne', (hu_pos q.1).ne', (hu_pos q.2).ne', hρ_pos.ne',
            hexp_pos.ne']
        rw [ite_eq_left hq_pos, ite_eq_left hq_pos, hfac,
          Real.log_mul (div_pos hq_pos hrP_pos).ne'
            (div_pos (mul_pos hρ_pos (hu_pos q.1)) (mul_pos (hu_pos q.2) hexp_pos)).ne',
          Real.log_div (mul_pos hρ_pos (hu_pos q.1)).ne' (mul_pos (hu_pos q.2) hexp_pos).ne',
          Real.log_mul hρ_pos.ne' (hu_pos q.1).ne', Real.log_mul (hu_pos q.2).ne' hexp_pos.ne',
          Real.log_exp]
        ring
    simp_rw [hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hlogρ : ∑ q : α × α, Q q * Real.log ρ = Real.log ρ := by
      rw [← Finset.sum_mul, hQ_sum, one_mul]
    have htele : ∑ q : α × α, Q q * (Real.log (u q.1) - Real.log (u q.2)) = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ a : α, ∑ b : α, Q (a, b) * Real.log (u a) = ∑ a : α, r a * Real.log (u a) :=
        Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul]
      have h2 : ∑ a : α, ∑ b : α, Q (a, b) * Real.log (u b) = ∑ b : α, r b * Real.log (u b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hcol b]
      rw [h1, h2, sub_self]
    have hfsum : ∑ q : α × α, Q q * (∑ k : ι, y k * f q.2 k) =
        ∑ k : ι, y k * (∑ a : α, r a * f a k) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ b : α, ∑ a : α, Q (a, b) * (∑ k : ι, y k * f b k)
          = ∑ b : α, r b * (∑ k : ι, y k * f b k) :=
            Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hcol b]
        _ = ∑ b : α, ∑ k : ι, y k * (r b * f b k) :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : ι, ∑ b : α, y k * (r b * f b k) := Finset.sum_comm
        _ = ∑ k : ι, y k * (∑ b : α, r b * f b k) :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hlogρ, htele, hfsum]
    ring
  linarith

private lemma exists_perron_pair_witness [Fintype α] [Nonempty α] [DecidableEq α] [Fintype ι]
    {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible)
    (f : α → (ι → ℝ)) (y : ι → ℝ) :
    ∃ Q : α × α → ℝ,
      IsShiftBalancedPairProb Q ∧ (∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) ∧
      markovPairRate P Q = ENNReal.ofReal
        ((∑ k : ι, y k * (∑ a : α, (∑ b : α, Q (a, b)) * f a k)) -
          Real.log (Matrix.perronRoot (markovTiltedMatrix P f y))) ∧
      0 ≤ (∑ k : ι, y k * (∑ a : α, (∑ b : α, Q (a, b)) * f a k)) -
        Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)) := by
  set M : Matrix α α ℝ := markovTiltedMatrix P f y
  have hM_irr : M.IsIrreducible := isIrreducible_markovTiltedMatrix_iff.mpr hirr
  obtain ⟨ρ, u, v, hρ_pos, hu_pos, hv_pos, hMu, hvM, hvu⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hM_irr
  have hρ_eq : Matrix.perronRoot M = ρ :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr hρ_pos.le hu_pos hMu
  let Q : α × α → ℝ := fun q ↦ v q.1 * M q.1 q.2 * u q.2 / ρ
  have hQ_nonneg : ∀ q : α × α, 0 ≤ Q q := fun q ↦ by
    dsimp [Q, M]
    rw [markovTiltedMatrix_apply]
    exact div_nonneg (mul_nonneg (mul_nonneg (hv_pos q.1).le
      (mul_nonneg (nonneg_of_mem_rowStochastic hP) (Real.exp_pos _).le)) (hu_pos q.2).le)
      hρ_pos.le
  have hQ_row : ∀ a : α, ∑ b : α, Q (a, b) = v a * u a := fun a ↦ by
    calc ∑ b : α, v a * M a b * u b / ρ
        = (v a / ρ) * ∑ b : α, M a b * u b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (v a / ρ) * (ρ * u a) := by
          have hrow := congrFun hMu a
          simp only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at hrow
          rw [hrow]
      _ = v a * u a := by field_simp [hρ_pos.ne']
  have hQ_col : ∀ b : α, ∑ a : α, Q (a, b) = v b * u b := fun b ↦ by
    calc ∑ a : α, v a * M a b * u b / ρ
        = (u b / ρ) * ∑ a : α, v a * M a b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = (u b / ρ) * (ρ * v b) := by
          have hcol := congrFun hvM b
          simp only [Matrix.vecMul_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at hcol
          rw [hcol]
      _ = v b * u b := by field_simp [hρ_pos.ne']
  have hQ_sum : ∑ q : α × α, Q q = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hQ_row]
    simpa [dotProduct] using hvu
  have hQ_bal : IsShiftBalancedPairProb Q :=
    isShiftBalancedPairProb_iff.mpr ⟨hQ_nonneg, hQ_sum, fun a ↦ by rw [hQ_row a, hQ_col a]⟩
  have hQ_supp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 := fun a b hle ↦ by
    have hP0 : P a b = 0 := le_antisymm hle (nonneg_of_mem_rowStochastic hP)
    simp [Q, M, hP0]
  have hkl_eq :
      (∑ q : α × α, if 0 < Q q then
          Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) =
        (∑ k : ι, y k * (∑ a : α, (∑ b : α, Q (a, b)) * f a k)) -
          Real.log (Matrix.perronRoot M) := by
    have hterm : ∀ q : α × α,
        (if 0 < Q q then
            Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) =
          Q q * (∑ k : ι, y k * f q.2 k) + Q q * (Real.log (u q.2) - Real.log (u q.1)) -
            Q q * Real.log ρ := fun q ↦ by
      rcases (hQ_nonneg q).eq_or_lt with hq0 | hq_pos
      · simp [← hq0]
      · have hP_pos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hq_pos.ne' (hQ_supp q.1 q.2 hle)
        have harg : Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2) =
            (Real.exp (∑ k : ι, y k * f q.2 k) * u q.2) / (ρ * u q.1) := by
          rw [hQ_row q.1]
          dsimp [Q, M]
          rw [markovTiltedMatrix_apply]
          field_simp [(hv_pos q.1).ne', (hu_pos q.1).ne', hP_pos.ne', hρ_pos.ne']
        have hexp_pos : 0 < Real.exp (∑ k : ι, y k * f q.2 k) := Real.exp_pos _
        rw [ite_eq_left hq_pos, harg,
          Real.log_div (mul_pos hexp_pos (hu_pos q.2)).ne' (mul_pos hρ_pos (hu_pos q.1)).ne',
          Real.log_mul hexp_pos.ne' (hu_pos q.2).ne', Real.log_mul hρ_pos.ne' (hu_pos q.1).ne',
          Real.log_exp]
        ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hfsum : ∑ q : α × α, Q q * (∑ k : ι, y k * f q.2 k) =
        ∑ k : ι, y k * (∑ a : α, (∑ b : α, Q (a, b)) * f a k) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ b : α, ∑ a : α, Q (a, b) * (∑ k : ι, y k * f b k)
          = ∑ b : α, (v b * u b) * (∑ k : ι, y k * f b k) :=
            Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hQ_col b]
        _ = ∑ b : α, ∑ k : ι, y k * ((∑ c : α, Q (b, c)) * f b k) :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [hQ_row b, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : ι, ∑ b : α, y k * ((∑ c : α, Q (b, c)) * f b k) := Finset.sum_comm
        _ = ∑ k : ι, y k * (∑ b : α, (∑ c : α, Q (b, c)) * f b k) :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    have htele : ∑ q : α × α, Q q * (Real.log (u q.2) - Real.log (u q.1)) = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ a : α, ∑ b : α, Q (a, b) * Real.log (u b) =
          ∑ b : α, (v b * u b) * Real.log (u b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hQ_col b]
      have h2 : ∑ a : α, ∑ b : α, Q (a, b) * Real.log (u a) =
          ∑ a : α, (v a * u a) * Real.log (u a) :=
        Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, hQ_row a]
      rw [h1, h2, sub_self]
    have hlogρ : ∑ q : α × α, Q q * Real.log ρ = Real.log ρ := by
      rw [← Finset.sum_mul, hQ_sum, one_mul]
    rw [hfsum, htele, hlogρ, hρ_eq]
    ring
  have hnonneg : 0 ≤ (∑ k : ι, y k * (∑ a : α, (∑ b : α, Q (a, b)) * f a k)) -
      Real.log (Matrix.perronRoot M) := by
    rw [← hkl_eq]
    have h0 : ∑ q : α × α, (Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2) = 0 := by
      rw [Finset.sum_sub_distrib, hQ_sum, Fintype.sum_prod_type]
      have hrow : ∑ a : α, ∑ b : α, (∑ c : α, Q (a, c)) * P a b = 1 := by
        calc ∑ a : α, ∑ b : α, (∑ c : α, Q (a, c)) * P a b
            = ∑ a : α, (∑ c : α, Q (a, c)) * ∑ b : α, P a b :=
              Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ a : α, ∑ c : α, Q (a, c) := Finset.sum_congr rfl fun a _ ↦ by
              rw [sum_row_of_mem_rowStochastic hP a, mul_one]
          _ = 1 := by simpa [Fintype.sum_prod_type] using hQ_sum
      rw [hrow, sub_self]
    have hle : ∑ q : α × α, (Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2) ≤
        ∑ q : α × α, if 0 < Q q then
          Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0 := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rcases (hQ_nonneg q).eq_or_lt with hq0 | hq_pos
      · rw [← hq0, ite_eq_right (lt_irrefl (0 : ℝ)), zero_sub, neg_nonpos]
        exact mul_nonneg (Finset.sum_nonneg fun c _ ↦ hQ_nonneg (q.1, c))
          (nonneg_of_mem_rowStochastic hP)
      · rw [ite_eq_left hq_pos]
        have hP_pos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hq_pos.ne' (hQ_supp q.1 q.2 hle)
        have hr_pos : 0 < ∑ c : α, Q (q.1, c) :=
          hq_pos.trans_le
            (Finset.single_le_sum (fun c _ ↦ hQ_nonneg (q.1, c)) (Finset.mem_univ q.2))
        set d : ℝ := (∑ c : α, Q (q.1, c)) * P q.1 q.2
        have hd_pos : 0 < d := mul_pos hr_pos hP_pos
        have hlog := Real.self_sub_one_le_mul_log (div_nonneg hq_pos.le hd_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hlog hd_pos.le
        have h1 : d * (Q q / d - 1) = Q q - d := by field_simp [hd_pos.ne']
        have h2 : d * (Q q / d * Real.log (Q q / d)) = Q q * Real.log (Q q / d) := by
          field_simp [hd_pos.ne']
        linarith
    linarith
  refine ⟨Q, hQ_bal, hQ_supp, ?_, hnonneg⟩
  rw [markovPairRate_of_isShiftBalancedPairProb hQ_bal hQ_supp, hkl_eq]

private lemma strongDual_prod_apply [Fintype ι] [DecidableEq ι] (L : StrongDual ℝ ((ι → ℝ) × ℝ))
    (z : ι → ℝ) (t : ℝ) :
    L (z, t) = (∑ k : ι, L (Pi.single k 1, 0) * z k) + L (0, 1) * t := by
  have hsum : ∀ s : Finset ι, (∑ k ∈ s, z k • (Pi.single k (1 : ℝ), (0 : ℝ))) =
      (∑ k ∈ s, z k • Pi.single k (1 : ℝ), (0 : ℝ)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp; rfl
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Prod.smul_mk, smul_zero,
          Prod.mk_add_mk, add_zero]
  have hz : (z, t) = (∑ k : ι, z k • (Pi.single k (1 : ℝ), (0 : ℝ))) +
      t • ((0 : ι → ℝ), (1 : ℝ)) := by
    rw [hsum Finset.univ]
    refine Prod.ext (funext fun k ↦ ?_) (by simp)
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_add, map_sum, map_smul, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ (mul_comm _ _)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **Contraction and strong duality (Dembo–Zeitouni Theorem 3.1.2/3.1.6 duality)**: contracting
the empirical pair rate functional `markovPairRate P` along the row-marginal observable evaluation
map `Q ↦ (k ↦ ∑ a, (∑ b, Q (a, b)) * f a k)` yields `markovLegendreRate P f`. -/
theorem contractedRate_markovPairRate_eq_markovLegendreRate [Fintype α] [Nonempty α]
    [DecidableEq α] [Fintype ι] {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α)
    (hirr : P.IsIrreducible) (f : α → (ι → ℝ)) (z : ι → ℝ) :
    contractedRate (fun Q : α × α → ℝ ↦ fun k : ι ↦ ∑ a : α, (∑ b : α, Q (a, b)) * f a k)
        (markovPairRate P) z =
      markovLegendreRate P f z := by
  let φ : (α × α → ℝ) → (ι → ℝ) := fun Q k ↦ ∑ a : α, (∑ b : α, Q (a, b)) * f a k
  let J : (ι → ℝ) → ℝ≥0∞ := contractedRate φ (markovPairRate P)
  have hφ_cont : Continuous φ :=
    continuous_pi fun k ↦ continuous_finsetSum _ fun a _ ↦
      (continuous_finsetSum _ fun b _ ↦ continuous_apply (a, b)).mul continuous_const
  have hφ_lin : ∀ (a b : ℝ) (Q₁ Q₂ : α × α → ℝ), φ (a • Q₁ + b • Q₂) = a • φ Q₁ + b • φ Q₂ := by
    intro a b Q₁ Q₂
    ext k
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hJ_good : IsGoodRateFunction J :=
    (isGoodRateFunction_markovPairRate P).contractedRate hφ_cont
  have hweak : markovLegendreRate P f z ≤ J z := by
    refine le_contractedRate_iff.mpr fun Q hQ ↦ ?_
    exact hQ ▸ markovLegendreRate_le_markovPairRate hP hirr f (Q := Q)
  have hstrong : J z ≤ markovLegendreRate P f z := by
    by_cases hJ0 : J z = 0
    · rw [hJ0]; exact bot_le
    have hJ_conv : ∀ {t₁ t₂ : ℝ≥0}, t₁ + t₂ = 1 → ∀ z₁ z₂ : ι → ℝ,
        J ((t₁ : ℝ) • z₁ + (t₂ : ℝ) • z₂) ≤ (t₁ : ℝ≥0∞) * J z₁ + (t₂ : ℝ≥0∞) * J z₂ := by
      intro t₁ t₂ ht z₁ z₂
      rcases eq_or_lt_of_le t₁.2 with ht1 | ht1
      · have ht1' : t₁ = 0 := NNReal.coe_eq_zero.mp ht1.symm
        have ht2' : t₂ = 1 := by simpa [ht1'] using ht
        simp [ht1', ht2']
      rcases eq_or_lt_of_le t₂.2 with ht2 | ht2
      · have ht2' : t₂ = 0 := NNReal.coe_eq_zero.mp ht2.symm
        have ht1' : t₁ = 1 := by simpa [ht2'] using ht
        simp [ht1', ht2']
      by_cases h1 : J z₁ = ∞
      · rw [h1, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp ht1.ne')), top_add]
        exact le_top
      by_cases h2 : J z₂ = ∞
      · rw [h2, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp ht2.ne')), add_top]
        exact le_top
      obtain ⟨Q₁, hQ₁φ, hQ₁J⟩ :=
        (isGoodRateFunction_markovPairRate P).exists_eq_contractedRate hφ_cont h1
      obtain ⟨Q₂, hQ₂φ, hQ₂J⟩ :=
        (isGoodRateFunction_markovPairRate P).exists_eq_contractedRate hφ_cont h2
      calc J ((t₁ : ℝ) • z₁ + (t₂ : ℝ) • z₂)
          = J (φ ((t₁ : ℝ) • Q₁ + (t₂ : ℝ) • Q₂)) := by rw [hφ_lin, hQ₁φ, hQ₂φ]
        _ ≤ markovPairRate P ((t₁ : ℝ) • Q₁ + (t₂ : ℝ) • Q₂) := contractedRate_le
        _ ≤ (t₁ : ℝ≥0∞) * markovPairRate P Q₁ + (t₂ : ℝ≥0∞) * markovPairRate P Q₂ :=
            markovPairRate_combo_le hP ht Q₁ Q₂
        _ = (t₁ : ℝ≥0∞) * J z₁ + (t₂ : ℝ≥0∞) * J z₂ := by rw [hQ₁J, hQ₂J]
    let E : Set ((ι → ℝ) × ℝ) := {p | (J p.1 : EReal) ≤ (p.2 : EReal)}
    have hE_conv : Convex ℝ E := by
      have hE_mem : ∀ p : (ι → ℝ) × ℝ, p ∈ E → 0 ≤ p.2 ∧ J p.1 ≤ ENNReal.ofReal p.2 := fun p hp ↦ by
        have hp_r : 0 ≤ p.2 := EReal.coe_nonneg.mp (le_trans (EReal.coe_ennreal_nonneg _) hp)
        refine ⟨hp_r, ?_⟩
        rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hp_r]
        exact hp
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      have hp₁_mem := hE_mem p₁ hp₁
      have hp₂_mem := hE_mem p₂ hp₂
      let t₁ : ℝ≥0 := ⟨a, ha⟩
      let t₂ : ℝ≥0 := ⟨b, hb⟩
      have ht : t₁ + t₂ = 1 := Subtype.ext (by exact_mod_cast hab)
      have hsum_nonneg : 0 ≤ a * p₁.2 + b * p₂.2 :=
        add_nonneg (mul_nonneg ha hp₁_mem.1) (mul_nonneg hb hp₂_mem.1)
      have hJ_le : J (a • p₁.1 + b • p₂.1) ≤ ENNReal.ofReal (a * p₁.2 + b * p₂.2) := by
        calc J ((t₁ : ℝ) • p₁.1 + (t₂ : ℝ) • p₂.1)
            ≤ (t₁ : ℝ≥0∞) * J p₁.1 + (t₂ : ℝ≥0∞) * J p₂.1 := hJ_conv ht p₁.1 p₂.1
          _ ≤ (t₁ : ℝ≥0∞) * ENNReal.ofReal p₁.2 + (t₂ : ℝ≥0∞) * ENNReal.ofReal p₂.2 := by
              gcongr <;> [exact hp₁_mem.2; exact hp₂_mem.2]
          _ = ENNReal.ofReal (a * p₁.2 + b * p₂.2) := by
              rw [← ENNReal.ofReal_coe_nnreal (p := t₁), ← ENNReal.ofReal_coe_nnreal (p := t₂),
                show (t₁ : ℝ) = a from rfl, show (t₂ : ℝ) = b from rfl,
                ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
                ← ENNReal.ofReal_add (mul_nonneg ha hp₁_mem.1) (mul_nonneg hb hp₂_mem.1)]
      change (J (a • p₁.1 + b • p₂.1) : EReal) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
      calc (J (a • p₁.1 + b • p₂.1) : EReal)
          ≤ (ENNReal.ofReal (a * p₁.2 + b * p₂.2) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hJ_le
        _ = ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hsum_nonneg]
    have hE_closed : IsClosed E := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨z₀, s₀⟩ hnot
      have hlt : (s₀ : EReal) < (J z₀ : EReal) := lt_of_not_ge hnot
      obtain ⟨c, hsc, hcJ⟩ := EReal.exists_between_coe_real hlt
      have hsc_r : s₀ < c := EReal.coe_lt_coe_iff.mp hsc
      rcases le_or_gt c 0 with hc0 | hc_pos
      · refine Filter.mem_of_superset
          (IsOpen.mem_nhds (isOpen_lt continuous_snd continuous_const) (hsc_r.trans_le hc0)) ?_
        rintro ⟨z', t'⟩ ht' hmem
        have h0 : (0 : EReal) ≤ (t' : EReal) := le_trans (EReal.coe_ennreal_nonneg _) hmem
        exact not_lt_of_ge (EReal.coe_nonneg.mp h0) ht'
      · have hcJ_enn : ENNReal.ofReal c < J z₀ := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
            max_eq_left hc_pos.le]
          exact hcJ
        have hopen1 : IsOpen {z' : ι → ℝ | ENNReal.ofReal c < J z'} :=
          hJ_good.lowerSemicontinuous.isOpen_preimage (ENNReal.ofReal c)
        have hopen2 : IsOpen {t' : ℝ | t' < c} := isOpen_Iio
        refine Filter.mem_of_superset (IsOpen.mem_nhds (hopen1.prod hopen2) ⟨hcJ_enn, hsc_r⟩) ?_
        rintro ⟨z', t'⟩ ⟨hz', ht'⟩ hmem
        have hmem' : (J z' : EReal) ≤ (t' : EReal) := hmem
        have h1 : (c : EReal) < (J z' : EReal) := by
          rw [← max_eq_left hc_pos.le, ← EReal.coe_ennreal_ofReal]
          exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hz'
        exact not_lt_of_ge hmem' ((EReal.coe_lt_coe_iff.mpr ht').trans h1)
    obtain ⟨π, ⟨hπ_pos, hπ_sum, hπP⟩, _⟩ :=
      Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hP hirr
    let QP : α × α → ℝ := fun q ↦ π q.1 * P q.1 q.2
    have hQP_zero : markovPairRate P QP = 0 :=
      (markovPairRate_eq_zero_iff hP hirr hπ_pos hπ_sum hπP QP).mpr fun _ _ ↦ rfl
    have hJ_QP : J (φ QP) = 0 := le_antisymm (hQP_zero ▸ contractedRate_le) bot_le
    by_contra! hlt_dual
    obtain ⟨m, hm1, hm2⟩ := exists_between hlt_dual
    have hm_ne_top : m ≠ ∞ := (hm2.trans_le le_top).ne
    obtain ⟨s, rfl⟩ : ∃ s : ℝ≥0, (s : ℝ≥0∞) = m := ⟨m.toNNReal, ENNReal.coe_toNNReal hm_ne_top⟩
    have hs_le : (s : ℝ≥0∞) ≤ markovLegendreRate P f z := by
      have hnot : (z, (s : ℝ)) ∉ E := by
        intro hmem
        have hs' : J z ≤ ENNReal.ofReal (s : ℝ) := by
          rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
            max_eq_left s.coe_nonneg]
          exact hmem
        rw [ENNReal.ofReal_coe_nnreal] at hs'
        exact not_le_of_gt hm2 hs'
      obtain ⟨L, c, hL_lt, hc_lt⟩ := geometric_hahn_banach_closed_point hE_conv hE_closed hnot
      classical
      let w : ι → ℝ := fun k ↦ L (Pi.single k 1, 0)
      let γ : ℝ := -L (0, 1)
      have hL_eq : ∀ z' t', L (z', t') = (∑ k : ι, w k * z' k) - γ * t' := fun z' t' ↦ by
        rw [strongDual_prod_apply]
        dsimp [w, γ]
        ring
      have hγ_nonneg : 0 ≤ γ := by
        by_contra! hγ_neg
        let t_big : ℝ := max 0 ((c + 1 - ∑ k : ι, w k * (φ QP) k) / (-γ))
        have ht_nonneg : 0 ≤ t_big := le_max_left _ _
        have hQP_mem : (φ QP, t_big) ∈ E := by
          change (J (φ QP) : EReal) ≤ (t_big : EReal)
          rw [hJ_QP]
          exact EReal.coe_ennreal_zero ▸ EReal.coe_nonneg.mpr ht_nonneg
        have hlt := hL_lt (φ QP, t_big) hQP_mem
        rw [hL_eq] at hlt
        have hneg_pos : 0 < -γ := neg_pos.mpr hγ_neg
        have hbound : (c + 1 - ∑ k : ι, w k * (φ QP) k) / (-γ) ≤ t_big := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left hbound hneg_pos.le
        rw [mul_div_cancel₀ _ hneg_pos.ne'] at hmul
        linarith
      rcases hγ_nonneg.eq_or_lt with hγ0 | hγ_pos
      · have hL_z0 : c < ∑ k : ι, w k * z k := by
          have h := hc_lt
          rw [hL_eq, ← hγ0, zero_mul, sub_zero] at h
          exact h
        set δ : ℝ := (∑ k : ι, w k * z k) - c
        have hδ_pos : 0 < δ := sub_pos.mpr hL_z0
        set M : ℝ := ((s : ℝ) + 1) / δ
        have hM_pos : 0 < M := div_pos (by positivity) hδ_pos
        let y : ι → ℝ := M • w
        obtain ⟨Qy, _, _, hQy_rate, hQy_nonneg⟩ := exists_perron_pair_witness hP hirr f y
        have hQy_mem : (φ Qy, (∑ k : ι, y k * (φ Qy) k) -
            Real.log (Matrix.perronRoot (markovTiltedMatrix P f y))) ∈ E := by
          change (J (φ Qy) : EReal) ≤ _
          rw [← max_eq_left hQy_nonneg, ← EReal.coe_ennreal_ofReal, ← hQy_rate]
          exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr contractedRate_le
        have hlt := hL_lt _ hQy_mem
        rw [hL_eq, ← hγ0, zero_mul, sub_zero] at hlt
        have hρ_le : Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)) ≤
            ∑ k : ι, y k * (φ Qy) k := sub_nonneg.mp hQy_nonneg
        have hy_sum : ∑ k : ι, y k * (φ Qy) k = M * ∑ k : ι, w k * (φ Qy) k := by
          simp only [y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hlog_le : Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)) ≤ M * c := by
          nlinarith [hρ_le, hy_sum, hlt]
        have hy_z : ∑ k : ι, y k * z k = M * ∑ k : ι, w k * z k := by
          simp only [y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hs_lt : (s : ℝ) ≤
            (∑ k : ι, y k * z k) - Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)) := by
          have hMδ : M * δ = (s : ℝ) + 1 := div_mul_cancel₀ _ hδ_pos.ne'
          nlinarith
        calc (s : ℝ≥0∞) = ENNReal.ofReal (s : ℝ) := ENNReal.ofReal_coe_nnreal.symm
          _ ≤ ENNReal.ofReal ((∑ k : ι, y k * z k) -
                Real.log (Matrix.perronRoot (markovTiltedMatrix P f y))) :=
              ENNReal.ofReal_le_ofReal hs_lt
          _ ≤ markovLegendreRate P f z := by
              rw [markovLegendreRate_def]
              exact le_iSup (fun y' ↦ ENNReal.ofReal ((∑ k : ι, y' k * z k) -
                Real.log (Matrix.perronRoot (markovTiltedMatrix P f y')))) y
      · let y : ι → ℝ := γ⁻¹ • w
        obtain ⟨Qy, _, _, hQy_rate, hQy_nonneg⟩ := exists_perron_pair_witness hP hirr f y
        have hQy_mem : (φ Qy, (∑ k : ι, y k * (φ Qy) k) -
            Real.log (Matrix.perronRoot (markovTiltedMatrix P f y))) ∈ E := by
          change (J (φ Qy) : EReal) ≤ _
          rw [← max_eq_left hQy_nonneg, ← EReal.coe_ennreal_ofReal, ← hQy_rate]
          exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr contractedRate_le
        have hlt_left := hL_lt _ hQy_mem
        rw [hL_eq] at hlt_left
        have hcancel : (∑ k : ι, w k * (φ Qy) k) -
            γ * ((∑ k : ι, y k * (φ Qy) k) -
              Real.log (Matrix.perronRoot (markovTiltedMatrix P f y))) =
            γ * Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)) := by
          have hy_sum : γ * ∑ k : ι, y k * (φ Qy) k = ∑ k : ι, w k * (φ Qy) k := by
            simp only [y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [hγ_pos.ne']
          nlinarith
        rw [hcancel] at hlt_left
        have hlt_right := hc_lt
        rw [hL_eq] at hlt_right
        have hzw : ∑ k : ι, w k * z k = γ * ∑ k : ι, y k * z k := by
          simp only [y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [hγ_pos.ne']
        rw [hzw] at hlt_right
        have hmul_lt : γ * (Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)) + s) <
            γ * (∑ k : ι, y k * z k) := by
          nlinarith [hlt_left, hlt_right]
        have hs_lt : (s : ℝ) ≤
            (∑ k : ι, y k * z k) - Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)) := by
          have hlt1 := lt_of_mul_lt_mul_left hmul_lt hγ_pos.le
          linarith
        calc (s : ℝ≥0∞) = ENNReal.ofReal (s : ℝ) := ENNReal.ofReal_coe_nnreal.symm
          _ ≤ ENNReal.ofReal ((∑ k : ι, y k * z k) -
                Real.log (Matrix.perronRoot (markovTiltedMatrix P f y))) :=
              ENNReal.ofReal_le_ofReal hs_lt
          _ ≤ markovLegendreRate P f z := by
              rw [markovLegendreRate_def]
              exact le_iSup (fun y' ↦ ENNReal.ofReal ((∑ k : ι, y' k * z k) -
                Real.log (Matrix.perronRoot (markovTiltedMatrix P f y')))) y
    exact not_le_of_gt hm1 hs_le
  exact le_antisymm hstrong hweak

private lemma rowMarginal_single_eq [Fintype α] [DecidableEq α] :
    (fun Q : α × α → ℝ ↦
        fun k : α ↦ ∑ a : α, (∑ b : α, Q (a, b)) * (Pi.single a (1 : ℝ) : α → ℝ) k) =
      fun Q : α × α → ℝ ↦ fun k : α ↦ ∑ b : α, Q (k, b) := by
  ext Q k
  rw [Finset.sum_eq_single k]
  · simp
  · intro a _ hak; simp [hak.symm]
  · simp

/-- Specializing `markovLegendreRate` to the coordinate basis observable
`fun a ↦ Pi.single a (1 : ℝ)` recovers `markovDonskerVaradhanRate` identically. -/
theorem markovLegendreRate_single_eq_markovDonskerVaradhanRate [Fintype α] [Nonempty α]
    [DecidableEq α] {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α)
    (hirr : P.IsIrreducible) (r : α → ℝ) :
    markovLegendreRate P (fun a ↦ Pi.single a (1 : ℝ)) r = markovDonskerVaradhanRate P r := by
  by_cases hr : (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1
  · rw [markovLegendreRate_def, markovDonskerVaradhanRate_of_mem_simplex P hr.1 hr.2]
    refine le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun u ↦ ?_)
    · set M : Matrix α α ℝ := markovTiltedMatrix P (fun a ↦ Pi.single a (1 : ℝ)) y
      have hM_irr : M.IsIrreducible := isIrreducible_markovTiltedMatrix_iff.mpr hirr
      obtain ⟨ρ, u, v, hρ_pos, hu_pos, hv_pos, hMu, hvM, _⟩ :=
        Matrix.exists_left_right_perron_eigenvectors hM_irr
      have hρ_eq : Matrix.perronRoot M = ρ :=
        Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr hρ_pos.le hu_pos hMu
      have hv_eq : ∀ j : α, (v ᵥ* P) j * Real.exp (y j) = ρ * v j := fun j ↦ by
        have hcol := congrFun hvM j
        simp only [Matrix.vecMul_apply_eq_sum, M, markovTiltedMatrix_apply, Pi.smul_apply,
          smul_eq_mul] at hcol
        have hexp : ∑ k : α, y k * (Pi.single j (1 : ℝ) : α → ℝ) k = y j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj.symm]
          · simp
        simp_rw [hexp, ← mul_assoc] at hcol
        rw [← Finset.sum_mul] at hcol
        simpa [Matrix.vecMul_apply_eq_sum] using hcol
      have hvP_pos : ∀ j : α, 0 < (v ᵥ* P) j := fun j ↦ by
        have hrhs : 0 < ρ * v j := mul_pos hρ_pos (hv_pos j)
        rw [← hv_eq j] at hrhs
        exact (mul_pos_iff_of_pos_right (Real.exp_pos (y j))).mp hrhs
      have hterm : ∑ j : α, r j * Real.log (v j / (v ᵥ* P) j) =
          (∑ k : α, y k * r k) - Real.log (Matrix.perronRoot M) := by
        rw [hρ_eq]
        have hlog : ∀ j : α, Real.log (v j / (v ᵥ* P) j) = y j - Real.log ρ := fun j ↦ by
          have hdiv : v j / (v ᵥ* P) j = Real.exp (y j) / ρ := by
            have h := hv_eq j
            field_simp [(hvP_pos j).ne', hρ_pos.ne']
            linarith
          rw [hdiv, Real.log_div (Real.exp_pos _).ne' hρ_pos.ne', Real.log_exp]
        calc ∑ j : α, r j * Real.log (v j / (v ᵥ* P) j)
            = ∑ j : α, (r j * y j - r j * Real.log ρ) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hlog j]; ring
          _ = (∑ j : α, r j * y j) - (∑ j : α, r j) * Real.log ρ := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = (∑ k : α, y k * r k) - Real.log ρ := by
              rw [hr.2, one_mul]
              congr 1
              exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [← hterm]
      exact le_iSup (fun w : {w : α → ℝ // ∀ j, 0 < w j} ↦
        ENNReal.ofReal (∑ j : α, r j * Real.log (w.1 j / (w.1 ᵥ* P) j))) ⟨v, hv_pos⟩
    · have huP_pos : ∀ j : α, 0 < (u.1 ᵥ* P) j := fun j ↦ by
        have htrans : Relation.TransGen P.supportDigraph.Adj j j :=
          (Matrix.isIrreducible_iff_forall_transGen
            (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)).mp hirr j j
        obtain ⟨i, hij⟩ : ∃ i : α, P.supportDigraph.Adj i j := by
          cases htrans with
          | single h => exact ⟨j, h⟩
          | tail _ h => exact ⟨_, h⟩
        have hPij : 0 < P i j := by simpa [Matrix.supportDigraph_adj] using hij
        have hterm : 0 < u.1 i * P i j := mul_pos (u.2 i) hPij
        rw [Matrix.vecMul_apply_eq_sum]
        exact hterm.trans_le (Finset.single_le_sum
          (fun k _ ↦ mul_nonneg (u.2 k).le (nonneg_of_mem_rowStochastic hP (i := k) (j := j)))
          (Finset.mem_univ i))
      let y : α → ℝ := fun j ↦ Real.log (u.1 j / (u.1 ᵥ* P) j)
      set M : Matrix α α ℝ := markovTiltedMatrix P (fun a ↦ Pi.single a (1 : ℝ)) y
      have hM_irr : M.IsIrreducible := isIrreducible_markovTiltedMatrix_iff.mpr hirr
      have huM : u.1 ᵥ* M = u.1 := by
        ext j
        rw [Matrix.vecMul_apply_eq_sum]
        have hexp : ∑ k : α, y k * (Pi.single j (1 : ℝ) : α → ℝ) k = y j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj.symm]
          · simp
        simp only [M, markovTiltedMatrix_apply, hexp, ← mul_assoc, ← Finset.sum_mul, y,
          Real.exp_log (div_pos (u.2 j) (huP_pos j))]
        rw [← Matrix.vecMul_apply_eq_sum]
        exact mul_div_cancel₀ _ (huP_pos j).ne'
      obtain ⟨ρ, w, _, hρ_pos, hw_pos, _, hMw, _, _⟩ :=
        Matrix.exists_left_right_perron_eigenvectors hM_irr
      have hρ_eq : Matrix.perronRoot M = ρ :=
        Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr hρ_pos.le hw_pos hMw
      have hρ_one : ρ = 1 := by
        have hdot : u.1 ⬝ᵥ w = ρ * (u.1 ⬝ᵥ w) := by
          calc u.1 ⬝ᵥ w = (u.1 ᵥ* M) ⬝ᵥ w := by rw [huM]
            _ = u.1 ⬝ᵥ (M *ᵥ w) := (Matrix.dotProduct_mulVec u.1 M w).symm
            _ = u.1 ⬝ᵥ (ρ • w) := by rw [hMw]
            _ = ρ * (u.1 ⬝ᵥ w) := by rw [dotProduct_smul, smul_eq_mul]
        have hpos_dot : 0 < u.1 ⬝ᵥ w := by
          obtain ⟨j₀⟩ := ‹Nonempty α›
          exact (mul_pos (u.2 j₀) (hw_pos j₀)).trans_le (Finset.single_le_sum
            (fun j _ ↦ mul_nonneg (u.2 j).le (hw_pos j).le) (Finset.mem_univ j₀))
        exact (mul_right_cancel₀ hpos_dot.ne'
          (show 1 * (u.1 ⬝ᵥ w) = ρ * (u.1 ⬝ᵥ w) by simpa using hdot)).symm
      have hterm : ∑ j : α, r j * Real.log (u.1 j / (u.1 ᵥ* P) j) =
          (∑ k : α, y k * r k) - Real.log (Matrix.perronRoot M) := by
        rw [hρ_eq, hρ_one, Real.log_one, sub_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [y, mul_comm]
      calc ENNReal.ofReal (∑ j : α, r j * Real.log (u.1 j / (u.1 ᵥ* P) j))
          = ENNReal.ofReal ((∑ k : α, y k * r k) - Real.log (Matrix.perronRoot M)) := by
            rw [hterm]
        _ ≤ ⨆ y' : α → ℝ, ENNReal.ofReal ((∑ k : α, y' k * r k) -
              Real.log (Matrix.perronRoot
                (markovTiltedMatrix P (fun a ↦ Pi.single a (1 : ℝ)) y'))) :=
            le_iSup (fun y' : α → ℝ ↦ ENNReal.ofReal ((∑ k : α, y' k * r k) -
              Real.log (Matrix.perronRoot
                (markovTiltedMatrix P (fun a ↦ Pi.single a (1 : ℝ)) y')))) y
  · rw [markovDonskerVaradhanRate_eq_top_of_not_mem_simplex P hr,
      ← contractedRate_markovPairRate_eq_markovLegendreRate hP hirr
        (fun a ↦ Pi.single a (1 : ℝ)) r, rowMarginal_single_eq]
    refine le_antisymm le_top (le_contractedRate_iff.mpr fun Q hQ ↦ ?_)
    have hnot : ¬ (IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) := by
      intro hmem
      have hbal_Q := isShiftBalancedPairProb_iff.mp hmem.1
      apply hr
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [← congrFun hQ j]
        exact Finset.sum_nonneg fun b _ ↦ hbal_Q.1 (j, b)
      · have hsum : (∑ j : α, ∑ b : α, Q (j, b)) = 1 := by
          simpa [Fintype.sum_prod_type] using hbal_Q.2.1
        simpa [congrFun hQ] using hsum
    rw [markovPairRate_eq_top_of_not hnot]

/-- Contracting `markovPairRate P` along the row-marginal projection `Q ↦ (a ↦ ∑ b, Q (a, b))`
equals `markovDonskerVaradhanRate P`. -/
theorem contractedRate_rowMarginal_markovPairRate [Fintype α] [Nonempty α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible) (r : α → ℝ) :
    contractedRate (fun Q : α × α → ℝ ↦ fun a : α ↦ ∑ b : α, Q (a, b)) (markovPairRate P) r =
      markovDonskerVaradhanRate P r := by
  rw [← rowMarginal_single_eq, contractedRate_markovPairRate_eq_markovLegendreRate hP hirr
      (fun a ↦ Pi.single a (1 : ℝ)) r,
    markovLegendreRate_single_eq_markovDonskerVaradhanRate hP hirr r]

private lemma contractedRate_comp {X Y Z : Type*} (g : Y → Z) (h : X → Y) (I : X → ℝ≥0∞)
    (z : Z) :
    contractedRate g (contractedRate h I) z = contractedRate (g ∘ h) I z := by
  refine le_antisymm ?_ ?_
  · rw [le_contractedRate_iff]
    intro x hx
    have h1 : contractedRate g (contractedRate h I) ((g ∘ h) x) ≤ contractedRate h I (h x) :=
      contractedRate_le
    have h2 : contractedRate h I (h x) ≤ I x := contractedRate_le
    rw [hx] at h1
    exact h1.trans h2
  · rw [le_contractedRate_iff]
    intro y hy
    rw [le_contractedRate_iff]
    intro x hx
    have h1 : contractedRate (g ∘ h) I ((g ∘ h) x) ≤ I x := contractedRate_le
    have hcomp : (g ∘ h) x = z := by simp [Function.comp_apply, hx, hy]
    rwa [hcomp] at h1

/-- Contracting `markovDonskerVaradhanRate P` along the linear observable map
`r ↦ (k ↦ ∑ a, r a * f a k)` equals `markovLegendreRate P f`. -/
theorem contractedRate_markovDonskerVaradhanRate_eq_markovLegendreRate [Fintype α] [Nonempty α]
    [DecidableEq α] [Fintype ι] {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α)
    (hirr : P.IsIrreducible) (f : α → (ι → ℝ)) (z : ι → ℝ) :
    contractedRate (fun r : α → ℝ ↦ fun k : ι ↦ ∑ a : α, r a * f a k)
        (markovDonskerVaradhanRate P) z =
      markovLegendreRate P f z := by
  have hfun : markovDonskerVaradhanRate P =
      contractedRate (fun Q : α × α → ℝ ↦ fun a : α ↦ ∑ b : α, Q (a, b)) (markovPairRate P) :=
    funext fun r ↦ (contractedRate_rowMarginal_markovPairRate hP hirr r).symm
  rw [hfun, contractedRate_comp]
  exact contractedRate_markovPairRate_eq_markovLegendreRate hP hirr f z

/-- `markovDonskerVaradhanRate P` is a good rate function on `α → ℝ`. -/
theorem isGoodRateFunction_markovDonskerVaradhanRate [Fintype α] [Nonempty α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible) :
    IsGoodRateFunction (markovDonskerVaradhanRate P) := by
  have hfun : markovDonskerVaradhanRate P =
      contractedRate (fun Q : α × α → ℝ ↦ fun a : α ↦ ∑ b : α, Q (a, b)) (markovPairRate P) :=
    funext fun r ↦ (contractedRate_rowMarginal_markovPairRate hP hirr r).symm
  rw [hfun]
  have hcont : Continuous (fun Q : α × α → ℝ ↦ fun a : α ↦ ∑ b : α, Q (a, b)) :=
    continuous_pi fun a ↦ continuous_finsetSum _ fun b _ ↦ continuous_apply (a, b)
  exact (isGoodRateFunction_markovPairRate P).contractedRate hcont

/-- `markovLegendreRate P f` is a good rate function on `ι → ℝ`. -/
theorem isGoodRateFunction_markovLegendreRate [Fintype α] [Nonempty α] [DecidableEq α] [Fintype ι]
    {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible)
    (f : α → (ι → ℝ)) :
    IsGoodRateFunction (markovLegendreRate P f) := by
  have hfun : markovLegendreRate P f =
      contractedRate (fun Q : α × α → ℝ ↦ fun k : ι ↦ ∑ a : α, (∑ b : α, Q (a, b)) * f a k)
        (markovPairRate P) :=
    funext fun z ↦ (contractedRate_markovPairRate_eq_markovLegendreRate hP hirr f z).symm
  rw [hfun]
  have hcont : Continuous
      (fun Q : α × α → ℝ ↦ fun k : ι ↦ ∑ a : α, (∑ b : α, Q (a, b)) * f a k) :=
    continuous_pi fun k ↦ continuous_finsetSum _ fun a _ ↦
      (continuous_finsetSum _ fun b _ ↦ continuous_apply (a, b)).mul continuous_const
  exact (isGoodRateFunction_markovPairRate P).contractedRate hcont

/-- Zero-locus characterization of `markovDonskerVaradhanRate P`:
`markovDonskerVaradhanRate P r = 0` if and only if `r` is the unique strictly positive stationary
distribution (`r ᵥ* P = r`). -/
theorem markovDonskerVaradhanRate_eq_zero_iff [Fintype α] [Nonempty α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible) (r : α → ℝ) :
    markovDonskerVaradhanRate P r = 0 ↔ (∀ j : α, 0 < r j) ∧ (∑ j : α, r j = 1) ∧ r ᵥ* P = r := by
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπP⟩, hπ_uniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hP hirr
  let M : (α × α → ℝ) → (α → ℝ) := fun Q a ↦ ∑ b : α, Q (a, b)
  have hM_cont : Continuous M :=
    continuous_pi fun a ↦ continuous_finsetSum _ fun b _ ↦ continuous_apply (a, b)
  constructor
  · intro hr0
    have hc_ne : contractedRate M (markovPairRate P) r ≠ ∞ := by
      rw [contractedRate_rowMarginal_markovPairRate hP hirr r, hr0]
      exact ENNReal.zero_ne_top
    obtain ⟨Q, hQM, hQrate⟩ :=
      (isGoodRateFunction_markovPairRate P).exists_eq_contractedRate hM_cont hc_ne
    have hQ0 : markovPairRate P Q = 0 := by
      rw [hQrate, contractedRate_rowMarginal_markovPairRate hP hirr r, hr0]
    have hQ_eq := (markovPairRate_eq_zero_iff hP hirr hπ_pos hπ_sum hπP Q).mp hQ0
    have hr_eq : r = π := by
      ext a
      rw [← congrFun hQM a]
      simp only [M, hQ_eq, ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP a, mul_one]
    rw [hr_eq]
    exact ⟨hπ_pos, hπ_sum, hπP⟩
  · rintro ⟨hr_pos, hr_sum, hrP⟩
    have hr_eq : r = π := hπ_uniq r ⟨hr_pos, hr_sum, hrP⟩
    rw [hr_eq, markovDonskerVaradhanRate_of_mem_simplex P (fun j ↦ (hπ_pos j).le) hπ_sum]
    refine le_antisymm (iSup_le fun u ↦ ?_) bot_le
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    let Q : α × α → ℝ := fun q ↦ π q.1 * P q.1 q.2
    have hQ0 : markovPairRate P Q = 0 :=
      (markovPairRate_eq_zero_iff hP hirr hπ_pos hπ_sum hπP Q).mpr fun _ _ ↦ rfl
    have hQM : M Q = π := by
      ext a
      simp [M, Q, ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP a]
    have hle : contractedRate M (markovPairRate P) π ≤ markovPairRate P Q := by
      rw [← hQM]
      exact contractedRate_le
    rw [contractedRate_rowMarginal_markovPairRate hP hirr π, hQ0,
      markovDonskerVaradhanRate_of_mem_simplex P (fun j ↦ (hπ_pos j).le) hπ_sum] at hle
    have hu_le : ENNReal.ofReal (∑ j : α, π j * Real.log (u.1 j / (u.1 ᵥ* P) j)) ≤ 0 :=
      (le_iSup (fun v : {v : α → ℝ // ∀ j, 0 < v j} ↦
        ENNReal.ofReal (∑ j : α, π j * Real.log (v.1 j / (v.1 ᵥ* P) j))) u).trans hle
    exact ENNReal.ofReal_eq_zero.mp (le_antisymm hu_le bot_le)

end Duality

/-! ### 2. Donsker–Varadhan and Markov additive empirical mean LDPs -/

section LDPs

variable {α ι : Type*}

/-- **Donsker–Varadhan empirical measure LDP (Dembo–Zeitouni Theorem 3.1.6)**: for any nonempty
finite discrete state space `α`, irreducible row-stochastic transition matrix `P`, and initial
probability measure `ν₀`, the empirical occupation distributions `markovLetterEmpirical n` satisfy
the full large deviation principle on `α → ℝ` along `atTop` at speed `(n + 1)⁻¹` with good rate
function `markovDonskerVaradhanRate P`. -/
theorem hasLDP_markovLetterEmpirical [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible)
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovLetterEmpirical n))
      (markovDonskerVaradhanRate P) := by
  let M : (α × α → ℝ) → (α → ℝ) := fun Q a ↦ ∑ b : α, Q (a, b)
  have hM_cont : Continuous M :=
    continuous_pi fun a ↦ continuous_finsetSum _ fun b _ ↦ continuous_apply (a, b)
  have hM_meas : Measurable M :=
    measurable_pi_iff.mpr fun a ↦ Finset.measurable_sum _ fun b _ ↦ measurable_pi_apply (a, b)
  have hldp := (hasLDP_markovPairEmpirical hP hirr ν₀).map (isGoodRateFunction_markovPairRate P)
    hM_cont
  have hmap : (fun n ↦ ((markovChainLaw ν₀ (markovTransitionKernel hP)).map
      (markovPairEmpirical n)).map M) =
      fun n ↦ (markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovLetterEmpirical n) := by
    ext1 n
    rw [Measure.map_map hM_meas (measurable_markovPairEmpirical n)]
    congr 1
    ext1 ω
    exact (markovLetterEmpirical_eq_sum_markovPairEmpirical n ω).symm
  have hrate : contractedRate M (markovPairRate P) = markovDonskerVaradhanRate P :=
    funext (contractedRate_rowMarginal_markovPairRate hP hirr)
  rwa [hmap, hrate] at hldp

/-- **Markov additive vector-observable empirical mean LDP (Dembo–Zeitouni Theorem 3.1.2)**: for
any nonempty finite discrete state space `α`, finite index type `ι`, irreducible row-stochastic
matrix `P`, observable `f : α → (ι → ℝ)`, and initial probability measure `ν₀`, the empirical
observable means `markovEmpiricalMean f n` satisfy the full large deviation principle on `ι → ℝ`
along `atTop` at speed `(n + 1)⁻¹` with good rate function `markovLegendreRate P f`. -/
theorem hasLDP_markovEmpiricalMean [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype ι] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible) (f : α → (ι → ℝ))
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovEmpiricalMean f n))
      (markovLegendreRate P f) := by
  let L : (α → ℝ) → (ι → ℝ) := fun r k ↦ ∑ a : α, r a * f a k
  have hL_cont : Continuous L :=
    continuous_pi fun k ↦ continuous_finsetSum _ fun a _ ↦
      (continuous_apply a).mul continuous_const
  have hL_meas : Measurable L :=
    measurable_pi_iff.mpr fun k ↦ Finset.measurable_sum _ fun a _ ↦
      (measurable_pi_apply a).mul_const _
  have hldp := (hasLDP_markovLetterEmpirical hP hirr ν₀).map
    (isGoodRateFunction_markovDonskerVaradhanRate hP hirr) hL_cont
  have hmap : (fun n ↦ ((markovChainLaw ν₀ (markovTransitionKernel hP)).map
      (markovLetterEmpirical n)).map L) =
      fun n ↦ (markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovEmpiricalMean f n) := by
    ext1 n
    rw [Measure.map_map hL_meas (measurable_markovLetterEmpirical n)]
    congr 1
    ext1 ω
    exact (markovEmpiricalMean_eq_sum_markovLetterEmpirical f n ω).symm
  have hrate : contractedRate L (markovDonskerVaradhanRate P) = markovLegendreRate P f :=
    funext (contractedRate_markovDonskerVaradhanRate_eq_markovLegendreRate hP hirr f)
  rwa [hmap, hrate] at hldp

end LDPs

/-! ### 3. Simplex, reindexing, and Sigma-marginal convenience APIs -/

section SimplexAndReindex

variable {α β ι : Type*}

/-- Outside the range of `Convexity.StdSimplex ℝ α`, `markovDonskerVaradhanRate P` takes the value
`∞`. -/
theorem markovDonskerVaradhanRate_eq_top_of_notMem_stdSimplex [Fintype α] (P : Matrix α α ℝ)
    {r : α → ℝ}
    (hr : r ∉ Set.range (fun t : Convexity.StdSimplex ℝ α ↦ (t.weights : α → ℝ))) :
    markovDonskerVaradhanRate P r = ∞ := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at hr
  exact markovDonskerVaradhanRate_eq_top_of_not_mem_simplex P (by simpa using hr)

/-- On the range of `Convexity.StdSimplex ℝ α`, `markovDonskerVaradhanRate P` equals the
unrestricted `EReal` variational supremum over strictly positive test vectors. -/
theorem ereal_markovDonskerVaradhanRate_eq_iSup_of_mem_stdSimplex [Fintype α] [Nonempty α]
    [DecidableEq α] {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α)
    (hirr : P.IsIrreducible) {r : α → ℝ}
    (hr : r ∈ Set.range (fun t : Convexity.StdSimplex ℝ α ↦ (t.weights : α → ℝ))) :
    (markovDonskerVaradhanRate P r : EReal) =
      ⨆ u : {u : α → ℝ // ∀ j, 0 < u j},
        ((∑ j : α, r j * Real.log (u.1 j / (u.1 ᵥ* P) j) : ℝ) : EReal) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at hr
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hr
  exact ereal_markovDonskerVaradhanRate_eq_iSup hP hirr hr.1 hr.2

/-- Reindexing states along an equivalence `e : α ≃ β` leaves `markovDonskerVaradhanRate`
invariant. -/
theorem markovDonskerVaradhanRate_reindex [Fintype α] [Fintype β] (e : α ≃ β)
    (P : Matrix α α ℝ) (r : α → ℝ) :
    markovDonskerVaradhanRate (P.reindex e e) (r ∘ e.symm) = markovDonskerVaradhanRate P r := by
  have hcond : ((∀ j : β, 0 ≤ (r ∘ e.symm) j) ∧ ∑ j : β, (r ∘ e.symm) j = 1) ↔
      ((∀ j : α, 0 ≤ r j) ∧ ∑ j : α, r j = 1) := by
    refine and_congr ⟨fun h i ↦ by simpa using h (e i), fun h j ↦ h (e.symm j)⟩ ?_
    rw [Fintype.sum_equiv e.symm (r ∘ e.symm) r fun _ ↦ rfl]
  by_cases hr : (∀ j : α, 0 ≤ r j) ∧ ∑ j : α, r j = 1
  · have hr' := hcond.mpr hr
    rw [markovDonskerVaradhanRate_of_mem_simplex (P.reindex e e) hr'.1 hr'.2,
      markovDonskerVaradhanRate_of_mem_simplex P hr.1 hr.2]
    refine le_antisymm (iSup_le fun v ↦ ?_) (iSup_le fun u ↦ ?_)
    · let u : {u : α → ℝ // ∀ j, 0 < u j} := ⟨v.1 ∘ e, fun j ↦ v.2 (e j)⟩
      have hvec : ∀ j : β, (v.1 ᵥ* P.reindex e e) j = (u.1 ᵥ* P) (e.symm j) := fun j ↦ by
        simp only [Matrix.vecMul_apply_eq_sum, Matrix.reindex_apply, Matrix.submatrix_apply, u]
        exact (Fintype.sum_equiv e (fun i ↦ v.1 (e i) * P i (e.symm j))
          (fun k ↦ v.1 k * P (e.symm k) (e.symm j)) fun i ↦ by simp).symm
      have hsum : ∑ j : β, (r ∘ e.symm) j * Real.log (v.1 j / (v.1 ᵥ* P.reindex e e) j) =
          ∑ i : α, r i * Real.log (u.1 i / (u.1 ᵥ* P) i) := by
        simp_rw [hvec]
        exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp [u]
      rw [hsum]
      exact le_iSup (fun u' : {u' : α → ℝ // ∀ j, 0 < u' j} ↦
        ENNReal.ofReal (∑ i : α, r i * Real.log (u'.1 i / (u'.1 ᵥ* P) i))) u
    · let v : {v : β → ℝ // ∀ j, 0 < v j} := ⟨u.1 ∘ e.symm, fun j ↦ u.2 (e.symm j)⟩
      have hvec : ∀ j : α, (u.1 ᵥ* P) j = (v.1 ᵥ* P.reindex e e) (e j) := fun j ↦ by
        simp only [Matrix.vecMul_apply_eq_sum, Matrix.reindex_apply, Matrix.submatrix_apply, v]
        exact Fintype.sum_equiv e (fun i ↦ u.1 i * P i j)
          (fun k ↦ u.1 (e.symm k) * P (e.symm k) (e.symm (e j))) fun i ↦ by simp
      have hsum : ∑ i : α, r i * Real.log (u.1 i / (u.1 ᵥ* P) i) =
          ∑ j : β, (r ∘ e.symm) j * Real.log (v.1 j / (v.1 ᵥ* P.reindex e e) j) := by
        simp_rw [hvec]
        exact Fintype.sum_equiv e _ _ fun i ↦ by simp [v]
      rw [hsum]
      exact le_iSup (fun v' : {v' : β → ℝ // ∀ j, 0 < v' j} ↦
        ENNReal.ofReal (∑ j : β, (r ∘ e.symm) j *
          Real.log (v'.1 j / (v'.1 ᵥ* P.reindex e e) j))) v
  · rw [markovDonskerVaradhanRate_eq_top_of_not_mem_simplex (P.reindex e e) (mt hcond.mp hr),
      markovDonskerVaradhanRate_eq_top_of_not_mem_simplex P hr]

private lemma perronRoot_reindex [Fintype α] [Fintype β] (e : α ≃ β) (A : Matrix α α ℝ) :
    Matrix.perronRoot (A.reindex e e) = Matrix.perronRoot A := by
  classical
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def]
  have hmap : (A.reindex e e).map Complex.ofReal =
      Matrix.reindexAlgEquiv ℂ ℂ e (A.map Complex.ofReal) := by
    ext i j
    simp [Matrix.coe_reindexAlgEquiv]
  have hspec : spectrum ℂ ((A.reindex e e).map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) := by
    rw [hmap, AlgEquiv.spectrum_eq]
  have hqspec : quasispectrum ℂ ((A.reindex e e).map Complex.ofReal) =
      quasispectrum ℂ (A.map Complex.ofReal) := by
    rw [quasispectrum_eq_spectrum_union_zero ℂ, quasispectrum_eq_spectrum_union_zero ℂ, hspec]
  simp only [spectralRadius, hqspec]

/-- Reindexing states along an equivalence `e : α ≃ β` leaves `markovLegendreRate` invariant. -/
theorem markovLegendreRate_reindex [Fintype α] [Fintype β] [Fintype ι] (e : α ≃ β)
    (P : Matrix α α ℝ) (f : α → (ι → ℝ)) (z : ι → ℝ) :
    markovLegendreRate (P.reindex e e) (f ∘ e.symm) z = markovLegendreRate P f z := by
  rw [markovLegendreRate_def, markovLegendreRate_def]
  refine iSup_congr fun y ↦ ?_
  have hmat : markovTiltedMatrix (P.reindex e e) (f ∘ e.symm) y =
      (markovTiltedMatrix P f y).reindex e e := by
    ext i j
    simp [markovTiltedMatrix_apply, Matrix.reindex_apply]
  rw [hmat, perronRoot_reindex e]

/-- Contracting `markovDonskerVaradhanRate` on a Sigma state space `Σ i, κ i` along the
first-coordinate marginal projection `r ↦ (i ↦ ∑ x, r ⟨i, x⟩)` yields
`markovLegendreRate P (fun p ↦ Pi.single p.1 1)`. -/
theorem contractedRate_sigmaFst_markovDonskerVaradhanRate {ι : Type*} {κ : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    [Nonempty (Σ i, κ i)] {P : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Σ i, κ i)) (hirr : P.IsIrreducible) (z : ι → ℝ) :
    contractedRate (fun r : (Σ i, κ i) → ℝ ↦ fun i : ι ↦ ∑ x : κ i, r ⟨i, x⟩)
        (markovDonskerVaradhanRate P) z =
      markovLegendreRate P (fun p ↦ Pi.single p.1 (1 : ℝ)) z := by
  have hlin : (fun r : (Σ i, κ i) → ℝ ↦ fun i : ι ↦ ∑ x : κ i, r ⟨i, x⟩) =
      fun r i ↦ ∑ p : Σ i, κ i, r p * (Pi.single p.1 (1 : ℝ) : ι → ℝ) i := by
    ext r i
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hji.symm]
    · simp
  rw [hlin]
  exact contractedRate_markovDonskerVaradhanRate_eq_markovLegendreRate hP hirr
    (fun p ↦ Pi.single p.1 (1 : ℝ)) z

/-- Transporting the Donsker–Varadhan empirical occupation LDP along a state bijection
`e : α ≃ β` yields the full LDP on `β → ℝ` with rate `markovDonskerVaradhanRate (P.reindex e e)`.
-/
theorem hasLDP_markovLetterEmpirical_comp_equiv [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype β] (e : α ≃ β)
    {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible)
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (markovChainLaw ν₀ (markovTransitionKernel hP)).map
        (fun ω b ↦ markovLetterEmpirical n ω (e.symm b)))
      (markovDonskerVaradhanRate (P.reindex e e)) := by
  let g : (α → ℝ) → (β → ℝ) := fun r b ↦ r (e.symm b)
  have hg_cont : Continuous g := continuous_pi fun b ↦ continuous_apply (e.symm b)
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (e.symm b)
  have hldp := (hasLDP_markovLetterEmpirical hP hirr ν₀).map
    (isGoodRateFunction_markovDonskerVaradhanRate hP hirr) hg_cont
  have hmap : (fun n ↦ ((markovChainLaw ν₀ (markovTransitionKernel hP)).map
      (markovLetterEmpirical n)).map g) =
      fun n ↦ (markovChainLaw ν₀ (markovTransitionKernel hP)).map
        (fun ω b ↦ markovLetterEmpirical n ω (e.symm b)) := by
    ext1 n
    exact Measure.map_map hg_meas (measurable_markovLetterEmpirical n)
  have hrate : contractedRate g (markovDonskerVaradhanRate P) =
      markovDonskerVaradhanRate (P.reindex e e) := by
    ext1 r'
    have hinj : Function.Injective g := fun r₁ r₂ h ↦ funext fun a ↦ by
      simpa [g] using congrFun h (e a)
    have hsurj : g (r' ∘ e) = r' := funext fun b ↦ by simp [g]
    have hcontract : contractedRate g (markovDonskerVaradhanRate P) (g (r' ∘ e)) =
        markovDonskerVaradhanRate P (r' ∘ e) := by
      rw [contractedRate_apply]
      have hpre : g ⁻¹' {g (r' ∘ e)} = {r' ∘ e} := by
        ext r
        exact hinj.eq_iff
      rw [hpre]
      simp
    rw [← hsurj, hcontract, ← markovDonskerVaradhanRate_reindex e P (r' ∘ e)]
    congr 1
  rwa [hmap, hrate] at hldp

end SimplexAndReindex

/-! ### 4. Golden-mean Markov chain benchmark -/

section GoldenMean

/-- Two-state golden-mean Markov transition matrix `[[1/2, 1/2], [1, 0]]` on `Fin 2`. -/
noncomputable def goldenMeanStochastic : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional expansion of `goldenMeanStochastic`. -/
theorem goldenMeanStochastic_def :
    goldenMeanStochastic = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 / 2 : ℝ)
      | 0, 1 => 1 / 2
      | 1, 0 => 1
      | 1, 1 => 0 := by
  rfl

@[simp]
theorem goldenMeanStochastic_apply (i j : Fin 2) :
    goldenMeanStochastic i j = match i, j with
      | 0, 0 => (1 / 2 : ℝ)
      | 0, 1 => 1 / 2
      | 1, 0 => 1
      | 1, 1 => 0 := by
  rfl

/-- `goldenMeanStochastic` is row-stochastic. -/
theorem goldenMeanStochastic_mem_rowStochastic :
    goldenMeanStochastic ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [goldenMeanStochastic_apply]
  · ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    fin_cases i <;> norm_num [goldenMeanStochastic_apply]

/-- `goldenMeanStochastic` is irreducible. -/
theorem isIrreducible_goldenMeanStochastic : goldenMeanStochastic.IsIrreducible := by
  have hnonneg : ∀ i j : Fin 2, 0 ≤ goldenMeanStochastic i j := fun i j ↦
    nonneg_of_mem_rowStochastic goldenMeanStochastic_mem_rowStochastic
  rw [Matrix.isIrreducible_iff_forall_transGen hnonneg]
  have h00 : goldenMeanStochastic.supportDigraph.Adj 0 0 := by
    simp [Matrix.supportDigraph_adj]
  have h01 : goldenMeanStochastic.supportDigraph.Adj 0 1 := by
    simp [Matrix.supportDigraph_adj]
  have h10 : goldenMeanStochastic.supportDigraph.Adj 1 0 := by
    simp [Matrix.supportDigraph_adj]
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.TransGen.single h00
  · exact Relation.TransGen.single h01
  · exact Relation.TransGen.single h10
  · exact Relation.TransGen.tail (Relation.TransGen.single h10) h01

/-- At its stationary distribution `(2 / 3, 1 / 3)`, the Donsker–Varadhan rate of
`goldenMeanStochastic` vanishes. -/
theorem markovDonskerVaradhanRate_goldenMeanStochastic_stationary :
    markovDonskerVaradhanRate goldenMeanStochastic
      (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 3) = 0 := by
  refine (markovDonskerVaradhanRate_eq_zero_iff goldenMeanStochastic_mem_rowStochastic
    isIrreducible_goldenMeanStochastic _).mpr ⟨fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · ext j
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
    fin_cases j <;> norm_num [goldenMeanStochastic_apply]

/-- At `(3 / 4, 1 / 4)`, the Donsker–Varadhan rate of `goldenMeanStochastic` equals
`ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (32 / 27))`. -/
theorem markovDonskerVaradhanRate_goldenMeanStochastic_three_quarters :
    markovDonskerVaradhanRate goldenMeanStochastic
        (fun i : Fin 2 ↦ if i = 0 then (3 / 4 : ℝ) else 1 / 4) =
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (32 / 27)) := by
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then (3 / 4 : ℝ) else 1 / 4
  let Q₀ : Fin 2 × Fin 2 → ℝ := fun q ↦ match q with
    | (0, 0) => 1 / 2
    | (0, 1) => 1 / 4
    | (1, 0) => 1 / 4
    | (1, 1) => 0
  have hQ₀_bal : IsShiftBalancedPairProb Q₀ := by
    refine isShiftBalancedPairProb_iff.mpr ⟨fun q ↦ ?_, ?_, fun a ↦ ?_⟩
    · rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> norm_num [Q₀]
    · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [Q₀]
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases a <;> norm_num [Q₀]
  have hQ₀_supp : ∀ a b : Fin 2, goldenMeanStochastic a b ≤ 0 → Q₀ (a, b) = 0 := by
    intro a b hab
    simp only [goldenMeanStochastic_apply] at hab
    fin_cases a <;> fin_cases b <;> norm_num at hab
    norm_num [Q₀]
  have hQ₀_marg : (fun a : Fin 2 ↦ ∑ b : Fin 2, Q₀ (a, b)) = r := by
    ext a
    rw [Fin.sum_univ_two]
    fin_cases a <;> norm_num [Q₀, r]
  have hQ₀_rate : markovPairRate goldenMeanStochastic Q₀ =
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (32 / 27)) := by
    rw [markovPairRate_of_isShiftBalancedPairProb hQ₀_bal hQ₀_supp]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    have h00_pos : (0 : ℝ) < Q₀ (0, 0) := by norm_num [Q₀]
    have h01_pos : (0 : ℝ) < Q₀ (0, 1) := by norm_num [Q₀]
    have h10_pos : (0 : ℝ) < Q₀ (1, 0) := by norm_num [Q₀]
    have h11_not : ¬ (0 : ℝ) < Q₀ (1, 1) := by norm_num [Q₀]
    rw [ite_eq_left h00_pos, ite_eq_left h01_pos, ite_eq_left h10_pos, ite_eq_right h11_not]
    simp only [Q₀, goldenMeanStochastic_apply]
    norm_num
    have h32 : (32 / 27 : ℝ) = (4 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) := by norm_num
    rw [h32, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  rw [← contractedRate_rowMarginal_markovPairRate goldenMeanStochastic_mem_rowStochastic
    isIrreducible_goldenMeanStochastic r]
  refine le_antisymm ?_ (le_contractedRate_iff.mpr fun Q hQ ↦ ?_)
  · calc contractedRate (fun Q : Fin 2 × Fin 2 → ℝ ↦ fun a : Fin 2 ↦ ∑ b, Q (a, b))
          (markovPairRate goldenMeanStochastic) r
        = contractedRate (fun Q : Fin 2 × Fin 2 → ℝ ↦ fun a : Fin 2 ↦ ∑ b, Q (a, b))
            (markovPairRate goldenMeanStochastic) (fun a : Fin 2 ↦ ∑ b, Q₀ (a, b)) := by
          rw [hQ₀_marg]
      _ ≤ markovPairRate goldenMeanStochastic Q₀ := contractedRate_le
      _ = ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (32 / 27)) := hQ₀_rate
  · by_cases hmem : IsShiftBalancedPairProb Q ∧
        ∀ a b : Fin 2, goldenMeanStochastic a b ≤ 0 → Q (a, b) = 0
    swap
    · rw [markovPairRate_eq_top_of_not hmem]; exact le_top
    have hbal := (isShiftBalancedPairProb_iff.mp hmem.1).2.2
    have hQ11 : Q (1, 1) = 0 := hmem.2 1 1 (by simp [goldenMeanStochastic_apply])
    have hr1 : Q (1, 0) + Q (1, 1) = 1 / 4 := by
      simpa [Fin.sum_univ_two, r] using congrFun hQ 1
    have hbal1 : Q (1, 0) + Q (1, 1) = Q (0, 1) + Q (1, 1) := by
      simpa [Fin.sum_univ_two] using hbal 1
    have hr0 : Q (0, 0) + Q (0, 1) = 3 / 4 := by
      simpa [Fin.sum_univ_two, r] using congrFun hQ 0
    have hQ10 : Q (1, 0) = 1 / 4 := by linarith
    have hQ01 : Q (0, 1) = 1 / 4 := by linarith
    have hQ00 : Q (0, 0) = 1 / 2 := by linarith
    have hQ_eq : Q = Q₀ := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · exact hQ00.trans (by norm_num [Q₀])
      · exact hQ01.trans (by norm_num [Q₀])
      · exact hQ10.trans (by norm_num [Q₀])
      · exact hQ11.trans (by norm_num [Q₀])
    rw [hQ_eq, hQ₀_rate]

/-- At `(3 / 4, 1 / 4)`, the Donsker–Varadhan rate of `goldenMeanStochastic` is strictly positive
and finite. -/
theorem markovDonskerVaradhanRate_goldenMeanStochastic_three_quarters_pos_lt_top :
    0 < markovDonskerVaradhanRate goldenMeanStochastic
        (fun i : Fin 2 ↦ if i = 0 then (3 / 4 : ℝ) else 1 / 4) ∧
      markovDonskerVaradhanRate goldenMeanStochastic
          (fun i : Fin 2 ↦ if i = 0 then (3 / 4 : ℝ) else 1 / 4) < ∞ := by
  rw [markovDonskerVaradhanRate_goldenMeanStochastic_three_quarters]
  refine ⟨ENNReal.ofReal_pos.mpr ?_, ENNReal.ofReal_lt_top⟩
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- At `(1 / 4, 3 / 4)`, the Donsker–Varadhan rate of `goldenMeanStochastic` equals `∞` because
every shift-balanced pair distribution with marginal `(1 / 4, 3 / 4)` violates `Q (1, 1) = 0`. -/
theorem markovDonskerVaradhanRate_goldenMeanStochastic_one_quarter :
    markovDonskerVaradhanRate goldenMeanStochastic
        (fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) else 3 / 4) = ∞ := by
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else 3 / 4
  rw [← contractedRate_rowMarginal_markovPairRate goldenMeanStochastic_mem_rowStochastic
    isIrreducible_goldenMeanStochastic r]
  refine le_antisymm le_top (le_contractedRate_iff.mpr fun Q hQ ↦ ?_)
  have hnot : ¬ (IsShiftBalancedPairProb Q ∧
      ∀ a b : Fin 2, goldenMeanStochastic a b ≤ 0 → Q (a, b) = 0) := by
    intro hmem
    have hnonneg := (isShiftBalancedPairProb_iff.mp hmem.1).1 (0, 0)
    have hbal := (isShiftBalancedPairProb_iff.mp hmem.1).2.2 1
    have hQ11 : Q (1, 1) = 0 := hmem.2 1 1 (by simp [goldenMeanStochastic_apply])
    have hr1 : Q (1, 0) + Q (1, 1) = 3 / 4 := by
      simpa [Fin.sum_univ_two, r] using congrFun hQ 1
    have hr0 : Q (0, 0) + Q (0, 1) = 1 / 4 := by
      simpa [Fin.sum_univ_two, r] using congrFun hQ 0
    have hbal1 : Q (1, 0) + Q (1, 1) = Q (0, 1) + Q (1, 1) := by
      simpa [Fin.sum_univ_two] using hbal
    linarith
  rw [markovPairRate_eq_top_of_not hnot]

/-- Empirical occupation large deviation principle for the two-state golden-mean Markov chain. -/
theorem hasLDP_markovLetterEmpirical_goldenMeanStochastic (ν₀ : Measure (Fin 2))
    [IsProbabilityMeasure ν₀] :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (markovChainLaw ν₀
        (markovTransitionKernel goldenMeanStochastic_mem_rowStochastic)).map
          (markovLetterEmpirical n))
      (markovDonskerVaradhanRate goldenMeanStochastic) :=
  hasLDP_markovLetterEmpirical goldenMeanStochastic_mem_rowStochastic
    isIrreducible_goldenMeanStochastic ν₀

end GoldenMean

end ProbabilityTheory
