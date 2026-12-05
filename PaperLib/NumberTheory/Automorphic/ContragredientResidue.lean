module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unfolded Whittaker Correlation Series and the Contragredient Residue Dichotomy

In the global Rankin–Selberg method of Jacquet–Piatetski-Shapiro–Shalika and Jacquet–Shalika,
unfolding the global zeta integral of a pair of generic cuspidal automorphic representations and
factoring out archimedean gamma factors isolates an arithmetic Dirichlet correlation series built
from Whittaker Fourier coefficients along `n + 1 ≥ 1`. Near `σ = Re(s) = 1`, the analytic behavior
of this unfolded series is governed by the mean value of `W₁(k) * conj(W₂(k))`.

This module develops the real-axis Dirichlet–Abel residue theory at `σ = 1⁺` and proves the sharp
dichotomy between a simple pole for positive-mean-square self-contragredient pairs and regularity
across `σ = 1` for asymptotically orthogonal pairs:

* **Unfolded Whittaker correlation series (`σ > 1`)**: `whittakerPairCoeff`,
  `whittakerCorrelationTerm`, `whittakerRankinReal`, and `IsRamanujanBounded`, proving subalgebra
  closure, `p`-series absolute summability on `1 < σ`, Hermitian conjugation symmetry,
  self-correlation real nonnegativity and positivity, and the Rankin–Selberg Cauchy–Schwarz bound.
* **Bounded-remainder mean-value asymptotics**: `partialSum`, `HasBoundedMeanRemainder`,
  `abelWeightDiff`, `abelDirichletTerm`, and `abelDirichletSeries`, proving `ℂ`-linearity,
  automatic Ramanujan boundedness, Cesàro convergence, and uniqueness of the mean density `κ`.
* **Zeta sandwich and Abel summation by parts**: mean-value telescoping bounds
  `(σ - 1)⁻¹ ≤ ∑' n, (n + 1) ^ (-σ) ≤ 1 + (σ - 1)⁻¹` yielding unit residue at `σ = 1⁺`, discrete
  Abel summation by parts, absolute convergence and continuity of `abelDirichletSeries` on `(0, ∞)`
  for zero-mean bounded-remainder sequences, and the general contragredient residue theorem.
* **Contragredient simple-pole dichotomy, periodic ground producers, and sharpness**:
  characterization `κ ≠ 0 ↔ ¬ Bounded` on `(1, ∞)`, blow-up `(whittakerRankinReal W W σ).re → ∞`
  at `σ = 1⁺` when `0 < κ`, bounded continuation across `σ = 1` for orthogonal pairs (`κ = 0`),
  general mod-`q` periodic ground producers instantiated on `{unitWhittaker, altWhittaker,
  modFourWhittaker}`, and sharpness counterexamples (`zeroWhittaker`, `singleWhittaker`, and
  `linearGrowthSeq` with pole shifted to `σ = 2⁺`).

## Main declarations

* `Automorphic.ContragredientResidue.whittakerCorrelationTerm`,
  `Automorphic.ContragredientResidue.whittakerRankinReal`,
  `Automorphic.ContragredientResidue.IsRamanujanBounded`
* `Automorphic.ContragredientResidue.summable_whittakerCorrelationTerm`,
  `Automorphic.ContragredientResidue.whittakerRankinReal_self_im`,
  `Automorphic.ContragredientResidue.whittakerRankinReal_self_re_nonneg`,
  `Automorphic.ContragredientResidue.norm_whittakerRankinReal_sq_le`
* `Automorphic.ContragredientResidue.HasBoundedMeanRemainder`,
  `Automorphic.ContragredientResidue.HasBoundedMeanRemainder.unique`,
  `Automorphic.ContragredientResidue.abelDirichletSeries`
* `Automorphic.ContragredientResidue.tendsto_sub_one_mul_tsum_rpow_neg`,
  `Automorphic.ContragredientResidue.tendsto_sub_one_mul_tsum_dirichlet_zero`,
  `Automorphic.ContragredientResidue.tendsto_sub_one_mul_tsum_dirichlet`
* `Automorphic.ContragredientResidue.tendsto_sub_one_mul_whittakerRankinReal_self`,
  `Automorphic.ContragredientResidue.tendsto_whittakerRankinReal_self_atTop`,
  `Automorphic.ContragredientResidue.contragredient_pole_dichotomy_iff`,
  `Automorphic.ContragredientResidue.self_contragredient_pole_iff_pos`
* `Automorphic.ContragredientResidue.hasBoundedMeanRemainder_of_periodic`,
  `Automorphic.ContragredientResidue.unitWhittaker`,
  `Automorphic.ContragredientResidue.altWhittaker`,
  `Automorphic.ContragredientResidue.modFourWhittaker`,
  `Automorphic.ContragredientResidue.linearGrowthSeq`

## References

* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I & II*, Amer. J. Math. **103** (1981), 499–558 and 777–815.
* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §3.6–§3.7.
-/

@[expose] public section

open Filter Topology BigOperators

namespace Automorphic.ContragredientResidue

/-! ### 1. Unfolded Whittaker Correlation Dirichlet Series on `σ > 1` -/

/-- Hermitian correlation coefficient `W₁ k * conj (W₂ k)` of two arithmetic Whittaker sequences. -/
noncomputable def whittakerPairCoeff (W₁ W₂ : ℕ → ℂ) (k : ℕ) : ℂ := W₁ k * starRingEnd ℂ (W₂ k)

@[scoped simp] theorem whittakerPairCoeff_apply (W₁ W₂ : ℕ → ℂ) (k : ℕ) :
    whittakerPairCoeff W₁ W₂ k = W₁ k * starRingEnd ℂ (W₂ k) := rfl

/-- Diagonal evaluation `whittakerPairCoeff W W k = ‖W k‖ ^ 2` as a complex-cast real. -/
theorem whittakerPairCoeff_self (W : ℕ → ℂ) (k : ℕ) :
    whittakerPairCoeff W W k = ((‖W k‖ ^ 2 : ℝ) : ℂ) := by
  rw [whittakerPairCoeff, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Hermitian conjugation symmetry of `whittakerPairCoeff`. -/
theorem whittakerPairCoeff_conj (W₁ W₂ : ℕ → ℂ) (k : ℕ) :
    starRingEnd ℂ (whittakerPairCoeff W₁ W₂ k) = whittakerPairCoeff W₂ W₁ k := by
  simp only [whittakerPairCoeff, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Unfolded `(n + 1)`-th Whittaker correlation term `W₁(n+1) * conj(W₂(n+1)) * (n+1)^(-σ)`. -/
noncomputable def whittakerCorrelationTerm (W₁ W₂ : ℕ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  W₁ (n + 1) * starRingEnd ℂ (W₂ (n + 1)) * ((n + 1 : ℝ) ^ (-σ) : ℝ)

@[scoped simp] theorem whittakerCorrelationTerm_apply (W₁ W₂ : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    whittakerCorrelationTerm W₁ W₂ σ n =
      W₁ (n + 1) * starRingEnd ℂ (W₂ (n + 1)) * ((n + 1 : ℝ) ^ (-σ) : ℝ) := rfl

/-- Factorization of `whittakerCorrelationTerm` through `whittakerPairCoeff`. -/
theorem whittakerCorrelationTerm_eq_pairCoeff (W₁ W₂ : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    whittakerCorrelationTerm W₁ W₂ σ n =
      whittakerPairCoeff W₁ W₂ (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) := rfl

/-- Unfolded Whittaker–Rankin–Selberg series `∑' n, whittakerCorrelationTerm W₁ W₂ σ n`. -/
noncomputable def whittakerRankinReal (W₁ W₂ : ℕ → ℂ) (σ : ℝ) : ℂ :=
  ∑' n : ℕ, whittakerCorrelationTerm W₁ W₂ σ n

theorem whittakerRankinReal_def (W₁ W₂ : ℕ → ℂ) (σ : ℝ) :
    whittakerRankinReal W₁ W₂ σ = ∑' n : ℕ, whittakerCorrelationTerm W₁ W₂ σ n := rfl

/-- Rewriting `whittakerRankinReal` as the Dirichlet series of `whittakerPairCoeff W₁ W₂`. -/
theorem whittakerRankinReal_eq_tsum_pairCoeff (W₁ W₂ : ℕ → ℂ) (σ : ℝ) :
    whittakerRankinReal W₁ W₂ σ =
      ∑' n : ℕ, whittakerPairCoeff W₁ W₂ (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) := rfl

/-- Uniform Ramanujan–Selberg coefficient boundedness on positive integers `n + 1 ≥ 1`. -/
def IsRamanujanBounded (W : ℕ → ℂ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖W (n + 1)‖ ≤ B

@[scoped simp] theorem isRamanujanBounded_iff (W : ℕ → ℂ) :
    IsRamanujanBounded W ↔ ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖W (n + 1)‖ ≤ B := Iff.rfl

/-- The identically zero Whittaker sequence is Ramanujan-bounded. -/
theorem IsRamanujanBounded.zero : IsRamanujanBounded (fun _ : ℕ ↦ (0 : ℂ)) :=
  ⟨0, le_rfl, fun _ ↦ by simp⟩

/-- Every constant Whittaker sequence is Ramanujan-bounded. -/
theorem IsRamanujanBounded.const (c : ℂ) : IsRamanujanBounded (fun _ : ℕ ↦ c) :=
  ⟨‖c‖, norm_nonneg c, fun _ ↦ le_rfl⟩

/-- Pointwise sum of Ramanujan-bounded sequences is Ramanujan-bounded. -/
theorem IsRamanujanBounded.add {W₁ W₂ : ℕ → ℂ} (h₁ : IsRamanujanBounded W₁)
    (h₂ : IsRamanujanBounded W₂) : IsRamanujanBounded (fun n ↦ W₁ n + W₂ n) := by
  rcases h₁ with ⟨B₁, hB₁, hW₁⟩
  rcases h₂ with ⟨B₂, hB₂, hW₂⟩
  exact ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun n ↦ (norm_add_le _ _).trans (add_le_add (hW₁ n) (hW₂ n))⟩

/-- Pointwise negation preserves `IsRamanujanBounded`. -/
theorem IsRamanujanBounded.neg {W : ℕ → ℂ} (hW : IsRamanujanBounded W) :
    IsRamanujanBounded (fun n ↦ -W n) := by
  rcases hW with ⟨B, hB, h⟩
  refine ⟨B, hB, fun n ↦ ?_⟩
  rw [norm_neg]
  exact h n

/-- Pointwise difference of Ramanujan-bounded sequences is Ramanujan-bounded. -/
theorem IsRamanujanBounded.sub {W₁ W₂ : ℕ → ℂ} (h₁ : IsRamanujanBounded W₁)
    (h₂ : IsRamanujanBounded W₂) : IsRamanujanBounded (fun n ↦ W₁ n - W₂ n) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Complex scalar multiplication preserves `IsRamanujanBounded`. -/
theorem IsRamanujanBounded.smul {W : ℕ → ℂ} (hW : IsRamanujanBounded W) (c : ℂ) :
    IsRamanujanBounded (fun n ↦ c * W n) := by
  rcases hW with ⟨B, hB, h⟩
  refine ⟨‖c‖ * B, mul_nonneg (norm_nonneg c) hB, fun n ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg c)

/-- Pointwise product of Ramanujan-bounded sequences is Ramanujan-bounded. -/
theorem IsRamanujanBounded.mul {W₁ W₂ : ℕ → ℂ} (h₁ : IsRamanujanBounded W₁)
    (h₂ : IsRamanujanBounded W₂) : IsRamanujanBounded (fun n ↦ W₁ n * W₂ n) := by
  rcases h₁ with ⟨B₁, hB₁, hW₁⟩
  rcases h₂ with ⟨B₂, hB₂, hW₂⟩
  refine ⟨B₁ * B₂, mul_nonneg hB₁ hB₂, fun n ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hW₁ n) (hW₂ n) (norm_nonneg _) hB₁

/-- Complex conjugation preserves `IsRamanujanBounded`. -/
theorem IsRamanujanBounded.conj {W : ℕ → ℂ} (hW : IsRamanujanBounded W) :
    IsRamanujanBounded (fun n ↦ starRingEnd ℂ (W n)) := by
  rcases hW with ⟨B, hB, h⟩
  refine ⟨B, hB, fun n ↦ ?_⟩
  rw [Complex.norm_conj]
  exact h n

/-- Correlation coefficients of Ramanujan-bounded sequences are Ramanujan-bounded. -/
theorem IsRamanujanBounded.pairCoeff {W₁ W₂ : ℕ → ℂ}
    (h₁ : IsRamanujanBounded W₁) (h₂ : IsRamanujanBounded W₂) :
    IsRamanujanBounded (whittakerPairCoeff W₁ W₂) := h₁.mul h₂.conj

/-- Congruence transfer of `IsRamanujanBounded` along sequences agreeing at `n + 1`. -/
theorem IsRamanujanBounded.congr {W₁ W₂ : ℕ → ℂ} (h₁ : IsRamanujanBounded W₁)
    (heq : ∀ n : ℕ, W₁ (n + 1) = W₂ (n + 1)) : IsRamanujanBounded W₂ := by
  rcases h₁ with ⟨B, hB, h⟩
  refine ⟨B, hB, fun n ↦ ?_⟩
  rw [← heq n]
  exact h n

private lemma nat_add_one_pos (n : ℕ) : (0 : ℝ) < (n + 1 : ℝ) := by positivity

private lemma rpow_neg_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ (n + 1 : ℝ) ^ (-σ) :=
  Real.rpow_nonneg (nat_add_one_pos n).le (-σ)

private lemma rpow_neg_pos (σ : ℝ) (n : ℕ) : 0 < (n + 1 : ℝ) ^ (-σ) :=
  Real.rpow_pos_of_pos (nat_add_one_pos n) (-σ)

/-- Shifted real `p`-series summability `∑' n : ℕ, (n + 1) ^ (-σ)` for `1 < σ`. -/
theorem summable_nat_add_one_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-σ)) := by
  have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
  refine hshift.congr fun n ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (nat_add_one_pos n).le]

/-- General Dirichlet-series summability on `1 < σ` for any Ramanujan-bounded `a : ℕ → ℂ`. -/
theorem summable_dirichlet_of_isRamanujanBounded {a : ℕ → ℂ} {σ : ℝ}
    (ha : IsRamanujanBounded a) (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ a (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
  rcases ha with ⟨B, _, hB⟩
  refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg hσ).mul_left B) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_neg_nonneg σ n)]
  exact mul_le_mul_of_nonneg_right (hB n) (rpow_neg_nonneg σ n)

/-- Pointwise norm identity for `whittakerCorrelationTerm`. -/
theorem norm_whittakerCorrelationTerm (W₁ W₂ : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    ‖whittakerCorrelationTerm W₁ W₂ σ n‖ = ‖W₁ (n + 1)‖ * ‖W₂ (n + 1)‖ * (n + 1 : ℝ) ^ (-σ) := by
  rw [whittakerCorrelationTerm, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (rpow_neg_nonneg σ n)]

/-- Summability of `whittakerCorrelationTerm W₁ W₂ σ` on `1 < σ` under `IsRamanujanBounded`. -/
theorem summable_whittakerCorrelationTerm {W₁ W₂ : ℕ → ℂ} {σ : ℝ}
    (hW₁ : IsRamanujanBounded W₁) (hW₂ : IsRamanujanBounded W₂) (hσ : 1 < σ) :
    Summable (whittakerCorrelationTerm W₁ W₂ σ) :=
  summable_dirichlet_of_isRamanujanBounded (hW₁.pairCoeff hW₂) hσ

/-- Termwise Hermitian symmetry `conj (T(W₁, W₂; σ, n)) = T(W₂, W₁; σ, n)`. -/
theorem whittakerCorrelationTerm_conj (W₁ W₂ : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    starRingEnd ℂ (whittakerCorrelationTerm W₁ W₂ σ n) = whittakerCorrelationTerm W₂ W₁ σ n := by
  simp only [whittakerCorrelationTerm, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Complex.conj_ofReal]
  ring

/-- Global Hermitian symmetry `conj (whittakerRankinReal W₁ W₂ σ) = whittakerRankinReal W₂ W₁ σ`. -/
theorem whittakerRankinReal_conj (W₁ W₂ : ℕ → ℂ) (σ : ℝ) :
    starRingEnd ℂ (whittakerRankinReal W₁ W₂ σ) = whittakerRankinReal W₂ W₁ σ := by
  rw [whittakerRankinReal, whittakerRankinReal, Complex.conj_tsum]
  exact tsum_congr (whittakerCorrelationTerm_conj W₁ W₂ σ)

@[scoped simp] theorem whittakerRankinReal_zero_left (W₂ : ℕ → ℂ) (σ : ℝ) :
    whittakerRankinReal (fun _ ↦ 0) W₂ σ = 0 := by
  simp [whittakerRankinReal, whittakerCorrelationTerm]

@[scoped simp] theorem whittakerRankinReal_zero_right (W₁ : ℕ → ℂ) (σ : ℝ) :
    whittakerRankinReal W₁ (fun _ ↦ 0) σ = 0 := by
  simp [whittakerRankinReal, whittakerCorrelationTerm]

/-- Left additivity of `whittakerRankinReal` on `1 < σ` under `IsRamanujanBounded`. -/
theorem whittakerRankinReal_add_left {W₁ W₂ W₃ : ℕ → ℂ} {σ : ℝ}
    (h₁ : IsRamanujanBounded W₁) (h₂ : IsRamanujanBounded W₂) (h₃ : IsRamanujanBounded W₃)
    (hσ : 1 < σ) :
    whittakerRankinReal (fun n ↦ W₁ n + W₂ n) W₃ σ =
      whittakerRankinReal W₁ W₃ σ + whittakerRankinReal W₂ W₃ σ := by
  have hs₁ := summable_whittakerCorrelationTerm h₁ h₃ hσ
  have hs₂ := summable_whittakerCorrelationTerm h₂ h₃ hσ
  rw [whittakerRankinReal, whittakerRankinReal, whittakerRankinReal, ← hs₁.tsum_add hs₂]
  refine tsum_congr fun n ↦ ?_
  simp only [whittakerCorrelationTerm]
  ring

/-- Right additivity of `whittakerRankinReal` on `1 < σ` under `IsRamanujanBounded`. -/
theorem whittakerRankinReal_add_right {W₁ W₂ W₃ : ℕ → ℂ} {σ : ℝ}
    (h₁ : IsRamanujanBounded W₁) (h₂ : IsRamanujanBounded W₂) (h₃ : IsRamanujanBounded W₃)
    (hσ : 1 < σ) :
    whittakerRankinReal W₁ (fun n ↦ W₂ n + W₃ n) σ =
      whittakerRankinReal W₁ W₂ σ + whittakerRankinReal W₁ W₃ σ := by
  have h := congrArg (starRingEnd ℂ) (whittakerRankinReal_add_left h₂ h₃ h₁ hσ)
  simpa only [map_add, whittakerRankinReal_conj] using h

/-- Left `ℂ`-homogeneity of `whittakerRankinReal`. -/
theorem whittakerRankinReal_smul_left (c : ℂ) (W₁ W₂ : ℕ → ℂ) (σ : ℝ) :
    whittakerRankinReal (fun n ↦ c * W₁ n) W₂ σ = c * whittakerRankinReal W₁ W₂ σ := by
  rw [whittakerRankinReal, whittakerRankinReal, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [whittakerCorrelationTerm]
  ring

/-- Right conjugate-homogeneity of `whittakerRankinReal`. -/
theorem whittakerRankinReal_smul_right (c : ℂ) (W₁ W₂ : ℕ → ℂ) (σ : ℝ) :
    whittakerRankinReal W₁ (fun n ↦ c * W₂ n) σ =
      starRingEnd ℂ c * whittakerRankinReal W₁ W₂ σ := by
  have h := congrArg (starRingEnd ℂ) (whittakerRankinReal_smul_left c W₂ W₁ σ)
  simpa only [map_mul, whittakerRankinReal_conj] using h

/-- Diagonal correlation term equals the nonnegative real `‖W (n + 1)‖ ^ 2 * (n + 1) ^ (-σ)`. -/
theorem whittakerCorrelationTerm_self (W : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    whittakerCorrelationTerm W W σ n = (((‖W (n + 1)‖ ^ 2 * (n + 1 : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
  rw [whittakerCorrelationTerm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

/-- Imaginary part of each diagonal correlation term vanishes. -/
theorem whittakerCorrelationTerm_self_im (W : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    (whittakerCorrelationTerm W W σ n).im = 0 := by
  rw [whittakerCorrelationTerm_self, Complex.ofReal_im]

/-- Real part of each diagonal correlation term equals `‖W (n + 1)‖ ^ 2 * (n + 1) ^ (-σ)`. -/
theorem whittakerCorrelationTerm_self_re (W : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    (whittakerCorrelationTerm W W σ n).re = ‖W (n + 1)‖ ^ 2 * (n + 1 : ℝ) ^ (-σ) := by
  rw [whittakerCorrelationTerm_self, Complex.ofReal_re]

/-- Self-correlation unfolded Whittaker series has vanishing imaginary part (`im = 0`). -/
theorem whittakerRankinReal_self_im (W : ℕ → ℂ) (σ : ℝ) : (whittakerRankinReal W W σ).im = 0 := by
  have him := congrArg Complex.im (whittakerRankinReal_conj W W σ)
  rw [Complex.conj_im] at him
  linarith

/-- Real part of `whittakerRankinReal W W σ` expressed as a real infinite series. -/
theorem whittakerRankinReal_self_re_eq_tsum (W : ℕ → ℂ) (σ : ℝ) : (whittakerRankinReal W W σ).re =
      ∑' n : ℕ, ‖W (n + 1)‖ ^ 2 * (n + 1 : ℝ) ^ (-σ) := by
  rw [whittakerRankinReal]
  simp_rw [whittakerCorrelationTerm_self]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Self-correlation unfolded Whittaker series has nonnegative real part (`0 ≤ re`). -/
theorem whittakerRankinReal_self_re_nonneg (W : ℕ → ℂ) (σ : ℝ) :
    0 ≤ (whittakerRankinReal W W σ).re := by
  rw [whittakerRankinReal_self_re_eq_tsum]
  exact tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (rpow_neg_nonneg σ n)

/-- Strict positivity `0 < (whittakerRankinReal W W σ).re` on `1 < σ` when `W (n₀ + 1) ≠ 0`. -/
theorem whittakerRankinReal_self_re_pos {W : ℕ → ℂ} {σ : ℝ}
    (hW : IsRamanujanBounded W) (hσ : 1 < σ) {n₀ : ℕ} (hn₀ : W (n₀ + 1) ≠ 0) :
    0 < (whittakerRankinReal W W σ).re := by
  rw [whittakerRankinReal_self_re_eq_tsum]
  have hs_r : Summable (fun n : ℕ ↦ ‖W (n + 1)‖ ^ 2 * (n + 1 : ℝ) ^ (-σ)) := by
    refine (Complex.reCLM.summable (summable_whittakerCorrelationTerm hW hW hσ)).congr fun n ↦ ?_
    simp only [Complex.reCLM_apply, whittakerCorrelationTerm_self_re]
  have hpos : 0 < ‖W (n₀ + 1)‖ ^ 2 * (n₀ + 1 : ℝ) ^ (-σ) :=
    mul_pos (pow_pos (norm_pos_iff.mpr hn₀) 2) (rpow_neg_pos σ n₀)
  exact lt_of_lt_of_le hpos (hs_r.le_tsum n₀ fun n _ ↦
    mul_nonneg (sq_nonneg _) (rpow_neg_nonneg σ n))

/-- Finite partial-sum Rankin–Selberg Cauchy–Schwarz inequality. -/
theorem norm_sum_whittakerCorrelationTerm_sq_le (W₁ W₂ : ℕ → ℂ) (σ : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, whittakerCorrelationTerm W₁ W₂ σ n‖ ^ 2 ≤
      (∑ n ∈ Finset.range N, (whittakerCorrelationTerm W₁ W₁ σ n).re) *
        (∑ n ∈ Finset.range N, (whittakerCorrelationTerm W₂ W₂ σ n).re) := by
  let u : ℕ → ℝ := fun n ↦ ‖W₁ (n + 1)‖ * (n + 1 : ℝ) ^ (-σ / 2)
  let v : ℕ → ℝ := fun n ↦ ‖W₂ (n + 1)‖ * (n + 1 : ℝ) ^ (-σ / 2)
  have hsplit : ∀ n : ℕ, (n + 1 : ℝ) ^ (-σ / 2) * (n + 1 : ℝ) ^ (-σ / 2) =
      (n + 1 : ℝ) ^ (-σ) := fun n ↦ by
    rw [← Real.rpow_add (nat_add_one_pos n)]
    ring_nf
  have hnorm_uv : ∀ n : ℕ, ‖whittakerCorrelationTerm W₁ W₂ σ n‖ = u n * v n := fun n ↦ by
    rw [norm_whittakerCorrelationTerm]
    dsimp only [u, v]
    rw [← hsplit n]
    ring
  have hu_sq : ∀ n : ℕ, u n ^ 2 = (whittakerCorrelationTerm W₁ W₁ σ n).re := fun n ↦ by
    rw [whittakerCorrelationTerm_self_re]
    dsimp only [u]
    rw [← hsplit n]
    ring
  have hv_sq : ∀ n : ℕ, v n ^ 2 = (whittakerCorrelationTerm W₂ W₂ σ n).re := fun n ↦ by
    rw [whittakerCorrelationTerm_self_re]
    dsimp only [v]
    rw [← hsplit n]
    ring
  have htri : ‖∑ n ∈ Finset.range N, whittakerCorrelationTerm W₁ W₂ σ n‖ ≤
      ∑ n ∈ Finset.range N, u n * v n :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ hnorm_uv n))
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  simpa only [hu_sq, hv_sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u v

/-- Global unfolded Whittaker–Rankin–Selberg Cauchy–Schwarz inequality on `1 < σ`. -/
theorem norm_whittakerRankinReal_sq_le {W₁ W₂ : ℕ → ℂ} {σ : ℝ}
    (hW₁ : IsRamanujanBounded W₁) (hW₂ : IsRamanujanBounded W₂) (hσ : 1 < σ) :
    ‖whittakerRankinReal W₁ W₂ σ‖ ^ 2 ≤
      (whittakerRankinReal W₁ W₁ σ).re * (whittakerRankinReal W₂ W₂ σ).re := by
  have hs₁₂ := (summable_whittakerCorrelationTerm hW₁ hW₂ hσ).hasSum.tendsto_sum_nat
  have hs₁₁ :=
    (Complex.reCLM.summable (summable_whittakerCorrelationTerm hW₁ hW₁ hσ)).hasSum.tendsto_sum_nat
  have hs₂₂ :=
    (Complex.reCLM.summable (summable_whittakerCorrelationTerm hW₂ hW₂ hσ)).hasSum.tendsto_sum_nat
  have hre₁ : Complex.reCLM (whittakerRankinReal W₁ W₁ σ) =
      ∑' n : ℕ, Complex.reCLM (whittakerCorrelationTerm W₁ W₁ σ n) :=
    Complex.reCLM.map_tsum (summable_whittakerCorrelationTerm hW₁ hW₁ hσ)
  have hre₂ : Complex.reCLM (whittakerRankinReal W₂ W₂ σ) =
      ∑' n : ℕ, Complex.reCLM (whittakerCorrelationTerm W₂ W₂ σ n) :=
    Complex.reCLM.map_tsum (summable_whittakerCorrelationTerm hW₂ hW₂ hσ)
  rw [← Complex.reCLM_apply, ← Complex.reCLM_apply, hre₁, hre₂]
  exact le_of_tendsto_of_tendsto ((hs₁₂.norm).pow 2) (hs₁₁.mul hs₂₂)
    (Eventually.of_forall (norm_sum_whittakerCorrelationTerm_sq_le W₁ W₂ σ))

/-- Square-root form of the unfolded Whittaker–Rankin–Selberg Cauchy–Schwarz inequality. -/
theorem norm_whittakerRankinReal_le_sqrt {W₁ W₂ : ℕ → ℂ} {σ : ℝ}
    (hW₁ : IsRamanujanBounded W₁) (hW₂ : IsRamanujanBounded W₂) (hσ : 1 < σ) :
    ‖whittakerRankinReal W₁ W₂ σ‖ ≤
      Real.sqrt (whittakerRankinReal W₁ W₁ σ).re * Real.sqrt (whittakerRankinReal W₂ W₂ σ).re := by
  rw [← Real.sqrt_mul (whittakerRankinReal_self_re_nonneg W₁ σ),
    ← Real.sqrt_sq (norm_nonneg (whittakerRankinReal W₁ W₂ σ))]
  exact Real.sqrt_le_sqrt (norm_whittakerRankinReal_sq_le hW₁ hW₂ hσ)

/-! ### 2. Bounded-Remainder Mean-Value Asymptotics & Uniqueness of Mean Density -/

/-- Arithmetic partial sum `S_a(N) = ∑_{k < N} a(k + 1)` over the first `N` positive integers. -/
noncomputable def partialSum (a : ℕ → ℂ) (N : ℕ) : ℂ := ∑ k ∈ Finset.range N, a (k + 1)

/-- Explicit finite-range sum formula for `partialSum`. -/
theorem partialSum_def (a : ℕ → ℂ) (N : ℕ) :
    partialSum a N = ∑ k ∈ Finset.range N, a (k + 1) := rfl

@[scoped simp] theorem partialSum_zero (a : ℕ → ℂ) : partialSum a 0 = 0 := by simp [partialSum]

/-- One-step recursion `partialSum a (N + 1) = partialSum a N + a (N + 1)`. -/
theorem partialSum_succ (a : ℕ → ℂ) (N : ℕ) : partialSum a (N + 1) = partialSum a N + a (N + 1) :=
  Finset.sum_range_succ (fun k ↦ a (k + 1)) N

/-- Bounded-remainder mean asymptotic `∑_{k < N} a(k + 1) = N * κ + O(1)` with density `κ`. -/
def HasBoundedMeanRemainder (a : ℕ → ℂ) (κ : ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖(∑ k ∈ Finset.range N, a (k + 1)) - (N : ℂ) * κ‖ ≤ C

theorem hasBoundedMeanRemainder_iff_partialSum (a : ℕ → ℂ) (κ : ℂ) : HasBoundedMeanRemainder a κ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖partialSum a N - (N : ℂ) * κ‖ ≤ C := Iff.rfl

/-- Abel weight increment `Δ_σ(n) = (n + 1) ^ (-σ) - (n + 2) ^ (-σ)`. -/
noncomputable def abelWeightDiff (σ : ℝ) (n : ℕ) : ℝ := (n + 1 : ℝ) ^ (-σ) - (n + 2 : ℝ) ^ (-σ)

@[scoped simp] theorem abelWeightDiff_apply (σ : ℝ) (n : ℕ) :
    abelWeightDiff σ n = (n + 1 : ℝ) ^ (-σ) - (n + 2 : ℝ) ^ (-σ) := rfl

/-- Summation-by-parts Abel Dirichlet term `partialSum b (n + 1) * Δ_σ(n)`. -/
noncomputable def abelDirichletTerm (b : ℕ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  partialSum b (n + 1) * (abelWeightDiff σ n : ℂ)

@[scoped simp] theorem abelDirichletTerm_apply (b : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    abelDirichletTerm b σ n = partialSum b (n + 1) * (abelWeightDiff σ n : ℂ) := rfl

/-- Summation-by-parts Abel continuation `∑' n : ℕ, partialSum b (n + 1) * Δ_σ(n)` on `σ > 0`. -/
noncomputable def abelDirichletSeries (b : ℕ → ℂ) (σ : ℝ) : ℂ := ∑' n : ℕ, abelDirichletTerm b σ n

theorem abelDirichletSeries_def (b : ℕ → ℂ) (σ : ℝ) :
    abelDirichletSeries b σ = ∑' n : ℕ, abelDirichletTerm b σ n := rfl

/-- The identically zero sequence has bounded mean remainder with density `0` and `C = 0`. -/
theorem hasBoundedMeanRemainder_zero : HasBoundedMeanRemainder (fun _ : ℕ ↦ (0 : ℂ)) 0 :=
  ⟨0, le_rfl, fun _ ↦ by simp⟩

/-- The constant-`1` sequence has bounded mean remainder with density `1` and `C = 0`. -/
theorem hasBoundedMeanRemainder_const_one : HasBoundedMeanRemainder (fun _ : ℕ ↦ (1 : ℂ)) 1 :=
  ⟨0, le_rfl, fun _ ↦ by simp⟩

/-- Every constant sequence `k ↦ c` has bounded mean remainder with density `c` and `C = 0`. -/
theorem hasBoundedMeanRemainder_const (c : ℂ) : HasBoundedMeanRemainder (fun _ : ℕ ↦ c) c := by
  refine ⟨0, le_rfl, fun N ↦ ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Congruence transfer of `HasBoundedMeanRemainder` along sequences agreeing at `k + 1`. -/
theorem HasBoundedMeanRemainder.congr {a₁ a₂ : ℕ → ℂ} {κ : ℂ}
    (ha : HasBoundedMeanRemainder a₁ κ) (heq : ∀ k : ℕ, a₁ (k + 1) = a₂ (k + 1)) :
    HasBoundedMeanRemainder a₂ κ := by
  rcases ha with ⟨C, hC, h⟩
  refine ⟨C, hC, fun N ↦ ?_⟩
  rw [Finset.sum_congr rfl fun k _ ↦ (heq k).symm]
  exact h N

/-- Additivity of `HasBoundedMeanRemainder`. -/
theorem HasBoundedMeanRemainder.add {a b : ℕ → ℂ} {κ₁ κ₂ : ℂ}
    (ha : HasBoundedMeanRemainder a κ₁) (hb : HasBoundedMeanRemainder b κ₂) :
    HasBoundedMeanRemainder (fun k ↦ a k + b k) (κ₁ + κ₂) := by
  rcases ha with ⟨C₁, hC₁, h₁⟩
  rcases hb with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun N ↦ ?_⟩
  have hsplit : (∑ k ∈ Finset.range N, (a (k + 1) + b (k + 1))) - (N : ℂ) * (κ₁ + κ₂) =
      ((∑ k ∈ Finset.range N, a (k + 1)) - (N : ℂ) * κ₁) +
        ((∑ k ∈ Finset.range N, b (k + 1)) - (N : ℂ) * κ₂) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (h₁ N) (h₂ N))

/-- Negation stability of `HasBoundedMeanRemainder`. -/
theorem HasBoundedMeanRemainder.neg {a : ℕ → ℂ} {κ : ℂ} (ha : HasBoundedMeanRemainder a κ) :
    HasBoundedMeanRemainder (fun k ↦ -a k) (-κ) := by
  rcases ha with ⟨C, hC, h⟩
  refine ⟨C, hC, fun N ↦ ?_⟩
  have hneg : (∑ k ∈ Finset.range N, -a (k + 1)) - (N : ℂ) * (-κ) =
      -((∑ k ∈ Finset.range N, a (k + 1)) - (N : ℂ) * κ) := by
    rw [Finset.sum_neg_distrib]
    ring
  rw [hneg, norm_neg]
  exact h N

/-- Subtraction stability of `HasBoundedMeanRemainder`. -/
theorem HasBoundedMeanRemainder.sub {a b : ℕ → ℂ} {κ₁ κ₂ : ℂ}
    (ha : HasBoundedMeanRemainder a κ₁) (hb : HasBoundedMeanRemainder b κ₂) :
    HasBoundedMeanRemainder (fun k ↦ a k - b k) (κ₁ - κ₂) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- Complex scalar homogeneity of `HasBoundedMeanRemainder`. -/
theorem HasBoundedMeanRemainder.smul {a : ℕ → ℂ} {κ : ℂ}
    (ha : HasBoundedMeanRemainder a κ) (c : ℂ) :
    HasBoundedMeanRemainder (fun k ↦ c * a k) (c * κ) := by
  rcases ha with ⟨C, hC, h⟩
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun N ↦ ?_⟩
  have hmul : (∑ k ∈ Finset.range N, c * a (k + 1)) - (N : ℂ) * (c * κ) =
      c * ((∑ k ∈ Finset.range N, a (k + 1)) - (N : ℂ) * κ) := by
    rw [← Finset.mul_sum]
    ring
  rw [hmul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h N) (norm_nonneg c)

/-- Complex conjugation symmetry of `HasBoundedMeanRemainder`. -/
theorem HasBoundedMeanRemainder.conj {a : ℕ → ℂ} {κ : ℂ} (ha : HasBoundedMeanRemainder a κ) :
    HasBoundedMeanRemainder (fun k ↦ starRingEnd ℂ (a k)) (starRingEnd ℂ κ) := by
  rcases ha with ⟨C, hC, h⟩
  refine ⟨C, hC, fun N ↦ ?_⟩
  have hconj : (∑ k ∈ Finset.range N, starRingEnd ℂ (a (k + 1))) -
      (N : ℂ) * starRingEnd ℂ κ =
      starRingEnd ℂ ((∑ k ∈ Finset.range N, a (k + 1)) - (N : ℂ) * κ) := by
    simp only [map_sub, map_sum, map_mul, map_natCast]
  rw [hconj, Complex.norm_conj]
  exact h N

/-- Every sequence admitting bounded mean remainder is automatically Ramanujan-bounded. -/
theorem HasBoundedMeanRemainder.isRamanujanBounded {a : ℕ → ℂ} {κ : ℂ}
    (ha : HasBoundedMeanRemainder a κ) : IsRamanujanBounded a := by
  rcases ha with ⟨C, hC, h⟩
  refine ⟨2 * C + ‖κ‖, by positivity, fun n ↦ ?_⟩
  have hdiff : a (n + 1) =
      ((∑ k ∈ Finset.range (n + 1), a (k + 1)) - ((n + 1 : ℕ) : ℂ) * κ) -
        ((∑ k ∈ Finset.range n, a (k + 1)) - (n : ℂ) * κ) + κ := by
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff]
  have h₁ := norm_add_le
    (((∑ k ∈ Finset.range (n + 1), a (k + 1)) - ((n + 1 : ℕ) : ℂ) * κ) -
      ((∑ k ∈ Finset.range n, a (k + 1)) - (n : ℂ) * κ)) κ
  have h₂ := norm_sub_le
    ((∑ k ∈ Finset.range (n + 1), a (k + 1)) - ((n + 1 : ℕ) : ℂ) * κ)
    ((∑ k ∈ Finset.range n, a (k + 1)) - (n : ℂ) * κ)
  linarith [h (n + 1), h n]

/-- Convergence of the arithmetic averages `N⁻¹ * ∑_{k < N} a(k + 1) → κ` as `N → ∞`. -/
theorem HasBoundedMeanRemainder.tendsto_cesaro {a : ℕ → ℂ} {κ : ℂ}
    (ha : HasBoundedMeanRemainder a κ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) atTop (𝓝 κ) := by
  rcases ha with ⟨C, _, h⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
  have hident : (N : ℂ)⁻¹ * (∑ k ∈ Finset.range N, a (k + 1)) - κ =
      (N : ℂ)⁻¹ * ((∑ k ∈ Finset.range N, a (k + 1)) - (N : ℂ) * κ) := by field_simp [hN_ne]
  rw [hident, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h N) (inv_nonneg.mpr hN_pos.le)

/-- Uniqueness of the asymptotic mean density `κ` under `HasBoundedMeanRemainder`. -/
theorem HasBoundedMeanRemainder.unique {a : ℕ → ℂ} {κ₁ κ₂ : ℂ}
    (h₁ : HasBoundedMeanRemainder a κ₁) (h₂ : HasBoundedMeanRemainder a κ₂) : κ₁ = κ₂ :=
  tendsto_nhds_unique h₁.tendsto_cesaro h₂.tendsto_cesaro

/-! ### 3. Hurwitz–Riemann Zeta Telescoping Sandwich & Unit Residue at `σ = 1⁺` -/

private lemma exists_rpow_mvt_c {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    ∃ c ∈ Set.Ioo x (x + 1), (x ^ (1 - σ) - (x + 1) ^ (1 - σ)) / (σ - 1) = c ^ (-σ) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - σ)) (Set.Icc x (x + 1)) := fun t ht ↦
    (Real.continuousAt_rpow_const t (1 - σ)
      (Or.inl (lt_of_lt_of_le hx ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun u : ℝ ↦ u ^ (1 - σ)) ((1 - σ) * t ^ (-σ)) t := fun t ht ↦ by
    have hd := Real.hasDerivAt_rpow_const (x := t) (p := 1 - σ) (Or.inl (lt_trans hx ht.1).ne')
    have hexp : 1 - σ - 1 = -σ := by ring
    rwa [hexp] at hd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - σ))
    (fun t : ℝ ↦ (1 - σ) * t ^ (-σ)) (by linarith) hcont hderiv
  have hσ_pos : 0 < σ - 1 := sub_pos.mpr hσ
  refine ⟨c, hc, ?_⟩
  have h1 : x + 1 - x = 1 := by ring
  rw [h1, div_one] at hslope
  rw [div_eq_iff hσ_pos.ne']
  linarith

/-- Mean-value upper bound `(x + 1)^(-σ) ≤ (x^(1 - σ) - (x + 1)^(1 - σ)) / (σ - 1)` (`1 < σ`). -/
theorem rpow_neg_le_telescoping_div {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    (x + 1) ^ (-σ) ≤ (x ^ (1 - σ) - (x + 1) ^ (1 - σ)) / (σ - 1) := by
  obtain ⟨c, hc, hc_eq⟩ := exists_rpow_mvt_c hx hσ
  rw [hc_eq]
  exact Real.rpow_le_rpow_of_nonpos (lt_trans hx hc.1) hc.2.le (by linarith)

/-- Mean-value lower bound `(x^(1 - σ) - (x + 1)^(1 - σ)) / (σ - 1) ≤ x^(-σ)` (`0 < x`, `1 < σ`). -/
theorem telescoping_div_le_rpow_neg {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    (x ^ (1 - σ) - (x + 1) ^ (1 - σ)) / (σ - 1) ≤ x ^ (-σ) := by
  obtain ⟨c, hc, hc_eq⟩ := exists_rpow_mvt_c hx hσ
  rw [hc_eq]
  exact Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)

private lemma tendsto_nat_add_one_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_sub_const_nhdsGT (a : ℝ) :
    Tendsto (fun σ : ℝ ↦ σ - a) (nhdsWithin a (Set.Ioi a)) (nhds 0) := by
  have hc : Tendsto (fun σ : ℝ ↦ σ - a) (𝓝 a) (𝓝 (a - a)) := tendsto_id.sub tendsto_const_nhds
  rw [sub_self] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-- Polar lower bound `(σ - 1)⁻¹ ≤ ∑' n : ℕ, (n + 1) ^ (-σ)` for `1 < σ`. -/
theorem inv_sub_one_le_tsum_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    (σ - 1)⁻¹ ≤ ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ) := by
  have hσ_pos : 0 < σ - 1 := sub_pos.mpr hσ
  have hsum := (summable_nat_add_one_rpow_neg hσ).hasSum.tendsto_sum_nat
  have hlow_N : ∀ N : ℕ, (1 - (N + 1 : ℝ) ^ (1 - σ)) / (σ - 1) ≤
      ∑ n ∈ Finset.range N, (n + 1 : ℝ) ^ (-σ) := fun N ↦ by
    have htele : ∑ n ∈ Finset.range N,
        (((n + 1 : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) + 1 : ℝ) ^ (1 - σ)) / (σ - 1)) =
        (1 - (N + 1 : ℝ) ^ (1 - σ)) / (σ - 1) := by
      rw [← Finset.sum_div]
      have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ (k + 1 : ℝ) ^ (1 - σ)) N
      simp only [Nat.cast_zero, zero_add, Real.one_rpow] at hsub
      rw [hsub]
    rw [← htele]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact telescoping_div_le_rpow_neg (nat_add_one_pos n) hσ
  have hr : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (1 - σ)) atTop (𝓝 0) := by
    have hexp : 1 - σ = -(σ - 1) := by ring
    rw [hexp]
    exact tendsto_nat_add_one_rpow_neg hσ_pos
  have hlim_low : Tendsto (fun N : ℕ ↦ (1 - (N + 1 : ℝ) ^ (1 - σ)) / (σ - 1))
      atTop (𝓝 (σ - 1)⁻¹) := by
    have hnum : Tendsto (fun N : ℕ ↦ (1 - (N + 1 : ℝ) ^ (1 - σ)) / (σ - 1))
        atTop (𝓝 ((1 - 0) / (σ - 1))) := (tendsto_const_nhds.sub hr).div_const (σ - 1)
    simpa only [sub_zero, one_div] using hnum
  exact le_of_tendsto_of_tendsto hlim_low hsum (Eventually.of_forall hlow_N)

/-- Polar upper bound `∑' n : ℕ, (n + 1) ^ (-σ) ≤ 1 + (σ - 1)⁻¹` for `1 < σ`. -/
theorem tsum_rpow_neg_le_one_add_inv_sub_one {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)) ≤ 1 + (σ - 1)⁻¹ := by
  have hσ_pos : 0 < σ - 1 := sub_pos.mpr hσ
  refine (summable_nat_add_one_rpow_neg hσ).tsum_le_of_sum_range_le fun N ↦ ?_
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ M _ =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have htele : ∑ k ∈ Finset.range M, ((k + 1 : ℝ) + 1) ^ (-σ) ≤
        (1 - (M + 1 : ℝ) ^ (1 - σ)) / (σ - 1) := by
      have hsum_eq : ∑ k ∈ Finset.range M,
          (((k + 1 : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) + 1 : ℝ) ^ (1 - σ)) / (σ - 1)) =
          (1 - (M + 1 : ℝ) ^ (1 - σ)) / (σ - 1) := by
        rw [← Finset.sum_div]
        have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ (k + 1 : ℝ) ^ (1 - σ)) M
        simp only [Nat.cast_zero, zero_add, Real.one_rpow] at hsub
        rw [hsub]
      rw [← hsum_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_one]
      exact rpow_neg_le_telescoping_div (nat_add_one_pos k) hσ
    have hdrop : (1 - (M + 1 : ℝ) ^ (1 - σ)) / (σ - 1) ≤ (σ - 1)⁻¹ := by
      rw [← one_div]
      refine div_le_div_of_nonneg_right ?_ hσ_pos.le
      linarith [Real.rpow_nonneg (nat_add_one_pos M).le (1 - σ)]
    have hconv : ∑ k ∈ Finset.range M, ((k + 1 : ℕ) + 1 : ℝ) ^ (-σ) =
        ∑ k ∈ Finset.range M, ((k + 1 : ℝ) + 1) ^ (-σ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, Nat.cast_one]
    rw [hconv]
    linarith

/-- Hurwitz–Riemann zeta unit residue `lim_{σ → 1⁺} (σ - 1) * ∑' n, (n + 1) ^ (-σ) = 1`. -/
theorem tendsto_sub_one_mul_tsum_rpow_neg :
    Tendsto (fun σ : ℝ ↦ (σ - 1) * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-σ) : ℝ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hpos : 0 < σ - 1 := sub_pos.mpr hσ
    calc (1 : ℝ) = (σ - 1) * (σ - 1)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ (σ - 1) * ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_left (inv_sub_one_le_tsum_rpow_neg hσ) hpos.le
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hpos : 0 < σ - 1 := sub_pos.mpr hσ
    calc (σ - 1) * ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)
        ≤ (σ - 1) * (1 + (σ - 1)⁻¹) :=
          mul_le_mul_of_nonneg_left (tsum_rpow_neg_le_one_add_inv_sub_one hσ) hpos.le
      _ = (σ - 1) + (σ - 1) * (σ - 1)⁻¹ := by ring
      _ = (σ - 1) + 1 := by rw [mul_inv_cancel₀ hpos.ne']
      _ = σ := by ring

/-- Divergence of the real zeta series `∑' n : ℕ, (n + 1) ^ (-σ) → +∞` as `σ → 1⁺`. -/
theorem tendsto_tsum_rpow_neg_atTop : Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ))
      (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  have hsub : Tendsto (fun σ : ℝ ↦ σ - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_sub_const_nhdsGT 1,
      by filter_upwards [self_mem_nhdsWithin] with σ hσ using sub_pos.mpr hσ⟩
  refine tendsto_atTop_mono' (nhdsWithin 1 (Set.Ioi 1)) ?_
    ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hsub)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact inv_sub_one_le_tsum_rpow_neg hσ

/-! ### 4. Abel Summation by Parts & the General Contragredient Residue Theorem -/

/-- Discrete Abel summation by parts for `∑_{n < N} b(n + 1) * (n + 1) ^ (-σ)`. -/
theorem sum_dirichlet_eq_abel_by_parts (b : ℕ → ℂ) (σ : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, b (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) =
      partialSum b N * (((N + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) +
        ∑ n ∈ Finset.range N, abelDirichletTerm b σ n := by
  induction N with
  | zero => simp [partialSum]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [abelDirichletTerm, abelWeightDiff, partialSum, Finset.sum_range_succ,
      Complex.ofReal_sub]
    have hcast : ((M + 1 : ℕ) + 1 : ℝ) = (M + 2 : ℝ) := by
      push_cast
      ring
    rw [hcast]
    ring

/-- Nonnegativity of `abelWeightDiff σ n` for `0 ≤ σ`. -/
theorem abelWeightDiff_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) : 0 ≤ abelWeightDiff σ n := by
  rw [abelWeightDiff, sub_nonneg]
  exact Real.rpow_le_rpow_of_nonpos (nat_add_one_pos n) (by linarith) (neg_nonpos.mpr hσ)

/-- Telescoping finite sum `∑_{n < N} abelWeightDiff σ n = 1 - (N + 1) ^ (-σ)`. -/
theorem sum_abelWeightDiff (σ : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, abelWeightDiff σ n = 1 - (N + 1 : ℝ) ^ (-σ) := by
  have hcongr : ∑ n ∈ Finset.range N, abelWeightDiff σ n =
      ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ (-σ) - ((n + 1 : ℕ) + 1 : ℝ) ^ (-σ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [abelWeightDiff, Nat.cast_add, Nat.cast_one]
    ring_nf
  rw [hcongr, Finset.sum_range_sub' (fun k : ℕ ↦ (k + 1 : ℝ) ^ (-σ)) N]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]

/-- Exact evaluation `HasSum (abelWeightDiff σ) 1` for every `0 < σ`. -/
theorem hasSum_abelWeightDiff {σ : ℝ} (hσ : 0 < σ) : HasSum (abelWeightDiff σ) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (abelWeightDiff_nonneg hσ.le) 1).mpr ?_
  simp_rw [sum_abelWeightDiff]
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_nat_add_one_rpow_neg hσ)

/-- Summability of `abelDirichletTerm b σ` on ALL `0 < σ` when `HasBoundedMeanRemainder b 0`. -/
theorem summable_abelDirichletTerm {b : ℕ → ℂ} {σ : ℝ}
    (hb : HasBoundedMeanRemainder b 0) (hσ : 0 < σ) : Summable (abelDirichletTerm b σ) := by
  rcases hb with ⟨C, _, hC⟩
  refine Summable.of_norm_bounded ((hasSum_abelWeightDiff hσ).summable.mul_left C) fun n ↦ ?_
  rw [abelDirichletTerm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (abelWeightDiff_nonneg hσ.le n)]
  have hbn : ‖partialSum b (n + 1)‖ ≤ C := by
    simpa only [partialSum, mul_zero, sub_zero] using hC (n + 1)
  exact mul_le_mul_of_nonneg_right hbn (abelWeightDiff_nonneg hσ.le n)

/-- Convergence of `∑_{n < N} b(n + 1) * (n + 1)^(-σ)` to `abelDirichletSeries b σ` on `0 < σ`. -/
theorem tendsto_partialSum_abelDirichletSeries {b : ℕ → ℂ} {σ : ℝ}
    (hb : HasBoundedMeanRemainder b 0) (hσ : 0 < σ) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ))
      atTop (𝓝 (abelDirichletSeries b σ)) := by
  have hs := (summable_abelDirichletTerm hb hσ).hasSum.tendsto_sum_nat
  rcases hb with ⟨C, _, hC⟩
  have htail : Tendsto (fun N : ℕ ↦ partialSum b N * (((N + 1 : ℝ) ^ (-σ) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_nat_add_one_rpow_neg hσ).const_mul C)
    rw [sub_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) (-σ))]
    have hbN : ‖partialSum b N‖ ≤ C := by
      simpa only [partialSum, mul_zero, sub_zero] using hC N
    exact mul_le_mul_of_nonneg_right hbN (Real.rpow_nonneg (by positivity) (-σ))
  simp_rw [sum_dirichlet_eq_abel_by_parts]
  simpa only [zero_add, abelDirichletSeries] using htail.add hs

/-- Identity `∑' n, b(n + 1) * (n + 1)^(-σ) = abelDirichletSeries b σ` on `1 < σ` (`κ = 0`). -/
theorem tsum_dirichlet_eq_abelDirichletSeries {b : ℕ → ℂ} {σ : ℝ}
    (hb : HasBoundedMeanRemainder b 0) (hσ : 1 < σ) :
    (∑' n : ℕ, b (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)) = abelDirichletSeries b σ := by
  have hsum := summable_dirichlet_of_isRamanujanBounded hb.isRamanujanBounded hσ
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
    (tendsto_partialSum_abelDirichletSeries hb (zero_lt_one.trans hσ))

/-- Uniform bound `‖abelDirichletSeries b σ‖ ≤ C` on `0 < σ` when `∀ N, ‖partialSum b N‖ ≤ C`. -/
theorem norm_abelDirichletSeries_le {b : ℕ → ℂ} {C σ : ℝ}
    (hC : ∀ N : ℕ, ‖partialSum b N‖ ≤ C) (hσ : 0 < σ) : ‖abelDirichletSeries b σ‖ ≤ C := by
  have hdom : ∀ n : ℕ, ‖abelDirichletTerm b σ n‖ ≤ C * abelWeightDiff σ n := fun n ↦ by
    rw [abelDirichletTerm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (abelWeightDiff_nonneg hσ.le n)]
    exact mul_le_mul_of_nonneg_right (hC (n + 1)) (abelWeightDiff_nonneg hσ.le n)
  have hw := hasSum_abelWeightDiff hσ
  have hs_norm : Summable (fun n : ℕ ↦ ‖abelDirichletTerm b σ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom (hw.summable.mul_left C)
  rw [abelDirichletSeries]
  refine (norm_tsum_le_tsum_norm hs_norm).trans ?_
  refine (hs_norm.tsum_le_tsum hdom (hw.summable.mul_left C)).trans ?_
  rw [tsum_mul_left, hw.tsum_eq, mul_one]

/-- Uniform bound `‖∑' n, b(n+1) * (n+1)^(-σ)‖ ≤ C` on `1 < σ` when `∀ N, ‖partialSum b N‖ ≤ C`. -/
theorem norm_tsum_dirichlet_le_of_zero_mean {b : ℕ → ℂ} {C σ : ℝ}
    (hC_nn : 0 ≤ C) (hC : ∀ N : ℕ, ‖partialSum b N‖ ≤ C) (hσ : 1 < σ) :
    ‖∑' n : ℕ, b (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤ C := by
  have hb : HasBoundedMeanRemainder b 0 := by
    refine ⟨C, hC_nn, fun N ↦ ?_⟩
    simpa only [partialSum, mul_zero, sub_zero] using hC N
  rw [tsum_dirichlet_eq_abelDirichletSeries hb hσ]
  exact norm_abelDirichletSeries_le hC (zero_lt_one.trans hσ)

/-- Mean-value upper estimate `abelWeightDiff σ n ≤ σ * (n + 1) ^ (-σ - 1)` for `0 < σ`. -/
theorem abelWeightDiff_le_mul_rpow {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    abelWeightDiff σ n ≤ σ * (n + 1 : ℝ) ^ (-σ - 1) := by
  have hx : (0 : ℝ) < (n + 1 : ℝ) := nat_add_one_pos n
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-σ)) (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-σ) (Or.inl (lt_of_lt_of_le hx ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (n + 1 : ℝ) (n + 2 : ℝ),
      HasDerivAt (fun u : ℝ ↦ u ^ (-σ)) ((-σ) * t ^ (-σ - 1)) t := fun _ ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_trans hx ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-σ))
    (fun t : ℝ ↦ (-σ) * t ^ (-σ - 1)) (by linarith) hcont hderiv
  have hdiff : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
  rw [hdiff, div_one] at hslope
  have heq : abelWeightDiff σ n = σ * c ^ (-σ - 1) := by
    rw [abelWeightDiff]
    linarith
  rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)) hσ.le

/-- Continuity of `abelDirichletSeries b` on the entire half-line `(0, ∞)` for zero-mean `b`. -/
theorem continuousOn_abelDirichletSeries {b : ℕ → ℂ} (hb : HasBoundedMeanRemainder b 0) :
    ContinuousOn (abelDirichletSeries b) (Set.Ioi 0) := by
  intro σ₀ hσ₀
  have hpos₀ : 0 < σ₀ := hσ₀
  let δ : ℝ := σ₀ / 2
  let R : ℝ := σ₀ + 1
  have hδ : 0 < δ := half_pos hpos₀
  rcases hb with ⟨C, hC_nn, hC⟩
  have hcont_Icc : ContinuousOn (abelDirichletSeries b) (Set.Icc δ R) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ C * (R * (n + 1 : ℝ) ^ (-(δ + 1)))) ?_ ?_ ?_
    · intro n
      refine ContinuousOn.mul continuousOn_const ?_
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.sub ?_ ?_
      · exact ((Real.continuous_const_rpow (nat_add_one_pos n).ne').comp
          continuous_neg).continuousOn
      · have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
        exact ((Real.continuous_const_rpow h2).comp continuous_neg).continuousOn
    · have h1 : 1 < δ + 1 := by linarith
      exact ((summable_nat_add_one_rpow_neg h1).mul_left R).mul_left C
    · intro n σ hσ_in
      have hσ_pos : 0 < σ := lt_of_lt_of_le hδ hσ_in.1
      rw [abelDirichletTerm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (abelWeightDiff_nonneg hσ_pos.le n)]
      have hbn : ‖partialSum b (n + 1)‖ ≤ C := by
        simpa only [partialSum, mul_zero, sub_zero] using hC (n + 1)
      refine (mul_le_mul_of_nonneg_right hbn (abelWeightDiff_nonneg hσ_pos.le n)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC_nn
      refine (abelWeightDiff_le_mul_rpow hσ_pos n).trans ?_
      have hrpow_le : (n + 1 : ℝ) ^ (-σ - 1) ≤ (n + 1 : ℝ) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [nat_add_one_pos n]) (by linarith [hσ_in.1])
      exact mul_le_mul hσ_in.2 hrpow_le (Real.rpow_nonneg (nat_add_one_pos n).le _) (by linarith)
  have hδ_lt : δ < σ₀ := half_lt_self hpos₀
  have hR_gt : σ₀ < R := lt_add_one σ₀
  exact (hcont_Icc.continuousAt (Icc_mem_nhds hδ_lt hR_gt)).continuousWithinAt

/-- Boundary limit `lim_{σ → 1⁺} ∑' n, b(n+1) * (n+1)^(-σ) = abelDirichletSeries b 1` (`κ = 0`). -/
theorem tendsto_tsum_dirichlet_abel_at_one {b : ℕ → ℂ} (hb : HasBoundedMeanRemainder b 0) :
    Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, b (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (abelDirichletSeries b 1)) := by
  have hcont_at : ContinuousAt (abelDirichletSeries b) 1 :=
    (continuousOn_abelDirichletSeries hb).continuousAt (Ioi_mem_nhds zero_lt_one)
  refine (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (tsum_dirichlet_eq_abelDirichletSeries hb hσ).symm

/-- Zero residue `lim_{σ → 1⁺} (σ - 1) * ∑' n, b(n+1) * (n+1)^(-σ) = 0` when `κ = 0`. -/
theorem tendsto_sub_one_mul_tsum_dirichlet_zero {b : ℕ → ℂ} (hb : HasBoundedMeanRemainder b 0) :
    Tendsto
      (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * ∑' n : ℕ, b (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hfactor : Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hc := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_sub_const_nhdsGT 1)
    rw [Complex.ofReal_zero] at hc
    exact hc.congr fun _ ↦ rfl
  simpa only [zero_mul] using hfactor.mul (tendsto_tsum_dirichlet_abel_at_one hb)

/-- Polar decomposition `∑' n, a(n+1)*(n+1)^(-σ) = κ * ζ(σ) + abelDirichletSeries (a - κ) σ`. -/
theorem tsum_dirichlet_eq_mean_zeta_add_abel {a : ℕ → ℂ} {κ : ℂ} {σ : ℝ}
    (ha : HasBoundedMeanRemainder a κ) (hσ : 1 < σ) :
    (∑' n : ℕ, a (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)) =
      κ * (((∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)) : ℝ) : ℂ) + abelDirichletSeries (fun k ↦ a k - κ) σ := by
  let b : ℕ → ℂ := fun k ↦ a k - κ
  have hb : HasBoundedMeanRemainder b 0 := by
    simpa only [sub_self] using ha.sub (hasBoundedMeanRemainder_const κ)
  have hs_const : Summable (fun n : ℕ ↦ κ * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)) :=
    summable_dirichlet_of_isRamanujanBounded (IsRamanujanBounded.const κ) hσ
  have hs_b : Summable (fun n : ℕ ↦ b (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)) :=
    summable_dirichlet_of_isRamanujanBounded hb.isRamanujanBounded hσ
  have hsplit : (fun n : ℕ ↦ a (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)) =
      fun n : ℕ ↦ κ * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) +
        b (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    funext n
    dsimp only [b]
    ring
  rw [hsplit, hs_const.tsum_add hs_b, tsum_mul_left, Complex.ofReal_tsum,
    tsum_dirichlet_eq_abelDirichletSeries hb hσ]

/-- Polar remainder bound `‖∑' n, a(n+1)*(n+1)^(-σ) - κ*(σ - 1)⁻¹‖ ≤ ‖κ‖ + C` on `1 < σ`. -/
theorem norm_tsum_dirichlet_sub_pole_le {a : ℕ → ℂ} {κ : ℂ} {C σ : ℝ}
    (hC_nn : 0 ≤ C) (hC : ∀ N : ℕ, ‖partialSum a N - (N : ℂ) * κ‖ ≤ C) (hσ : 1 < σ) :
    ‖(∑' n : ℕ, a (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)) -
        κ * (((σ - 1)⁻¹ : ℝ) : ℂ)‖ ≤ ‖κ‖ + C := by
  have ha : HasBoundedMeanRemainder a κ := ⟨C, hC_nn, hC⟩
  let b : ℕ → ℂ := fun k ↦ a k - κ
  have hbC : ∀ N : ℕ, ‖partialSum b N‖ ≤ C := fun N ↦ by
    have hpb : partialSum b N = partialSum a N - (N : ℂ) * κ := by
      simp only [partialSum, b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hpb]
    exact hC N
  rw [tsum_dirichlet_eq_mean_zeta_add_abel ha hσ]
  let ζ : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)
  have hζ_low : 0 ≤ ζ - (σ - 1)⁻¹ := sub_nonneg.mpr (inv_sub_one_le_tsum_rpow_neg hσ)
  have hζ_upp : ζ - (σ - 1)⁻¹ ≤ 1 := by
    have hu := tsum_rpow_neg_le_one_add_inv_sub_one hσ
    dsimp only [ζ]
    linarith
  have hrew : κ * (ζ : ℂ) + abelDirichletSeries b σ - κ * (((σ - 1)⁻¹ : ℝ) : ℂ) =
      κ * (((ζ - (σ - 1)⁻¹) : ℝ) : ℂ) + abelDirichletSeries b σ := by
    rw [Complex.ofReal_sub]
    ring
  rw [hrew]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (norm_abelDirichletSeries_le hbC (zero_lt_one.trans hσ)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hζ_low]
  exact mul_le_of_le_one_right (norm_nonneg κ) hζ_upp

/-- General contragredient residue theorem: `(σ - 1) * ∑' n, a(n+1) * (n+1)^(-σ) → κ` at `1⁺`. -/
theorem tendsto_sub_one_mul_tsum_dirichlet {a : ℕ → ℂ} {κ : ℂ} (ha : HasBoundedMeanRemainder a κ) :
    Tendsto
      (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * ∑' n : ℕ, a (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds κ) := by
  let b : ℕ → ℂ := fun k ↦ a k - κ
  have hb : HasBoundedMeanRemainder b 0 := by
    simpa only [sub_self] using ha.sub (hasBoundedMeanRemainder_const κ)
  have hzeta_c : Tendsto
      (fun σ : ℝ ↦ κ * ((((σ - 1) * ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds κ) := by
    have hc := (Complex.continuous_ofReal.tendsto 1).comp tendsto_sub_one_mul_tsum_rpow_neg
    have hm := hc.const_mul κ
    rw [Complex.ofReal_one, mul_one] at hm
    exact hm.congr fun _ ↦ rfl
  have hsum := hzeta_c.add (tendsto_sub_one_mul_tsum_dirichlet_zero hb)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [tsum_dirichlet_eq_mean_zeta_add_abel ha hσ,
    ← tsum_dirichlet_eq_abelDirichletSeries hb hσ, Complex.ofReal_mul]
  ring

/-- Regularized limit `∑' n, a(n+1)*(n+1)^(-σ) - κ * ζ(σ) → abelDirichletSeries (a - κ) 1`. -/
theorem tendsto_tsum_dirichlet_sub_mean_zeta {a : ℕ → ℂ} {κ : ℂ}
    (ha : HasBoundedMeanRemainder a κ) :
    Tendsto
      (fun σ : ℝ ↦ (∑' n : ℕ, a (n + 1) * (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ)) -
        κ * (((∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (abelDirichletSeries (fun k ↦ a k - κ) 1)) := by
  let b : ℕ → ℂ := fun k ↦ a k - κ
  have hb : HasBoundedMeanRemainder b 0 := by
    simpa only [sub_self] using ha.sub (hasBoundedMeanRemainder_const κ)
  refine (tendsto_tsum_dirichlet_abel_at_one hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [tsum_dirichlet_eq_mean_zeta_add_abel ha hσ,
    tsum_dirichlet_eq_abelDirichletSeries hb hσ, add_sub_cancel_left]

/-! ### 5. Contragredient Simple-Pole vs Holomorphy Dichotomy -/

/-- General unfolded Whittaker–Rankin–Selberg residue limit at `σ = 1⁺`: if
`HasBoundedMeanRemainder (fun k ↦ W₁ k * conj (W₂ k)) κ`, then
`lim_{σ → 1⁺} (σ - 1) * whittakerRankinReal W₁ W₂ σ = κ`. -/
theorem tendsto_sub_one_mul_whittakerRankinReal {W₁ W₂ : ℕ → ℂ} {κ : ℂ}
    (h : HasBoundedMeanRemainder (fun k ↦ W₁ k * starRingEnd ℂ (W₂ k)) κ) :
    Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * whittakerRankinReal W₁ W₂ σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds κ) :=
  (tendsto_sub_one_mul_tsum_dirichlet h).congr fun σ ↦ by
    simp only [whittakerRankinReal_eq_tsum_pairCoeff, whittakerPairCoeff]

/-- Any mean density `κ` of a self-correlation sequence `k ↦ W k * conj (W k)` has `κ.im = 0`. -/
theorem self_mean_im_eq_zero {W : ℕ → ℂ} {κ : ℂ}
    (h : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) κ) : κ.im = 0 := by
  have hconj : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) (starRingEnd ℂ κ) :=
    h.conj.congr fun k ↦ whittakerPairCoeff_conj W W (k + 1)
  have him := congrArg Complex.im (h.unique hconj)
  rw [Complex.conj_im] at him
  linarith

/-- Any mean density `κ` of a self-correlation sequence `k ↦ W k * conj (W k)` has `0 ≤ κ.re`. -/
theorem self_mean_re_nonneg {W : ℕ → ℂ} {κ : ℂ}
    (h : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) κ) : 0 ≤ κ.re := by
  have hre_tendsto : Tendsto
      (fun N : ℕ ↦ ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, W (k + 1) * starRingEnd ℂ (W (k + 1))).re)
      atTop (𝓝 κ.re) :=
    (Complex.continuous_re.tendsto κ).comp h.tendsto_cesaro
  refine ge_of_tendsto' hre_tendsto fun N ↦ ?_
  have hsum_real : (∑ k ∈ Finset.range N, W (k + 1) * starRingEnd ℂ (W (k + 1))) =
      (((∑ k ∈ Finset.range N, ‖W (k + 1)‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcast : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_inv]
  rw [hsum_real, hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Real self-correlation residue `(σ - 1) * (whittakerRankinReal W W σ).re → κ` as `σ → 1⁺`. -/
theorem tendsto_sub_one_mul_whittakerRankinReal_self {W : ℕ → ℂ} {κ : ℝ}
    (h : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) (κ : ℂ)) :
    Tendsto (fun σ : ℝ ↦ (σ - 1) * (whittakerRankinReal W W σ).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds κ) := by
  have hc :=
    (Complex.continuous_re.tendsto (κ : ℂ)).comp (tendsto_sub_one_mul_whittakerRankinReal h)
  rw [Complex.ofReal_re] at hc
  refine hc.congr fun σ ↦ ?_
  simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

/-- Self-contragredient simple pole: `(whittakerRankinReal W W σ).re → +∞` at `1⁺` when `0 < κ`. -/
theorem tendsto_whittakerRankinReal_self_atTop {W : ℕ → ℂ} {κ : ℝ}
    (h : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) (κ : ℂ)) (hκ : 0 < κ) :
    Tendsto (fun σ : ℝ ↦ (whittakerRankinReal W W σ).re) (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  rcases h with ⟨C, hC_nn, hC⟩
  have hpole : Tendsto (fun σ : ℝ ↦ κ * (∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)) - C)
      (nhdsWithin 1 (Set.Ioi 1)) atTop :=
    (tendsto_tsum_rpow_neg_atTop.const_mul_atTop hκ).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (nhdsWithin 1 (Set.Ioi 1)) ?_ hpole
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have ha : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) (κ : ℂ) := ⟨C, hC_nn, hC⟩
  let b : ℕ → ℂ := fun k ↦ W k * starRingEnd ℂ (W k) - (κ : ℂ)
  have hbC : ∀ N : ℕ, ‖partialSum b N‖ ≤ C := fun N ↦ by
    have hpb : partialSum b N =
        partialSum (fun k ↦ W k * starRingEnd ℂ (W k)) N - (N : ℂ) * (κ : ℂ) := by
      simp only [partialSum, b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hpb]
    exact hC N
  have hdecomp : whittakerRankinReal W W σ =
      (κ : ℂ) * (((∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)) : ℝ) : ℂ) + abelDirichletSeries b σ := by
    rw [whittakerRankinReal_eq_tsum_pairCoeff]
    exact tsum_dirichlet_eq_mean_zeta_add_abel ha hσ
  have hre : (whittakerRankinReal W W σ).re =
      κ * (∑' n : ℕ, (n + 1 : ℝ) ^ (-σ)) + (abelDirichletSeries b σ).re := by
    rw [hdecomp, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have habs : -C ≤ (abelDirichletSeries b σ).re := by
    have hnorm := norm_abelDirichletSeries_le hbC (zero_lt_one.trans hσ)
    have hle := Complex.abs_re_le_norm (abelDirichletSeries b σ)
    linarith [neg_abs_le (abelDirichletSeries b σ).re]
  linarith

/-- Unboundedness of `whittakerRankinReal W₁ W₂` on `(1, ∞)` whenever mean density `κ ≠ 0`. -/
theorem not_bounded_whittakerRankinReal_of_ne_zero {W₁ W₂ : ℕ → ℂ} {κ : ℂ}
    (h : HasBoundedMeanRemainder (fun k ↦ W₁ k * starRingEnd ℂ (W₂ k)) κ) (hκ : κ ≠ 0) :
    ¬ ∃ M : ℝ, ∀ σ : ℝ, 1 < σ → ‖whittakerRankinReal W₁ W₂ σ‖ ≤ M := by
  rintro ⟨M, hM⟩
  let B : ℝ := max M 0
  have hB : ∀ σ : ℝ, 1 < σ → ‖whittakerRankinReal W₁ W₂ σ‖ ≤ B :=
    fun σ hσ ↦ (hM σ hσ).trans (le_max_left M 0)
  have hzero : Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * whittakerRankinReal W₁ W₂ σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsub : Tendsto (fun σ : ℝ ↦ (σ - 1) * B) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      simpa only [zero_mul] using (tendsto_sub_const_nhdsGT 1).mul_const B
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsub
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hpos : 0 ≤ σ - 1 := (sub_pos.mpr hσ).le
    rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hB σ hσ) hpos
  have hneBot : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact hκ (tendsto_nhds_unique (tendsto_sub_one_mul_whittakerRankinReal h) hzero)

/-- Unboundedness on `(1, ∞)` for any positive-mean-square self-contragredient sequence `W`. -/
theorem not_bounded_whittakerRankinReal_self {W : ℕ → ℂ} {κ : ℝ}
    (h : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) (κ : ℂ)) (hκ : 0 < κ) :
    ¬ ∃ M : ℝ, ∀ σ : ℝ, 1 < σ → ‖whittakerRankinReal W W σ‖ ≤ M :=
  not_bounded_whittakerRankinReal_of_ne_zero h (Complex.ofReal_ne_zero.mpr hκ.ne')

/-- Orthogonal pair regularity: `whittakerRankinReal W₁ W₂` is bounded on `(1, ∞)` when `κ = 0`. -/
theorem exists_norm_whittakerRankinReal_le_orthog {W₁ W₂ : ℕ → ℂ}
    (h : HasBoundedMeanRemainder (fun k ↦ W₁ k * starRingEnd ℂ (W₂ k)) 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : ℝ, 1 < σ → ‖whittakerRankinReal W₁ W₂ σ‖ ≤ M := by
  rcases h with ⟨C, hC_nn, hC⟩
  refine ⟨C, hC_nn, fun σ hσ ↦ ?_⟩
  rw [whittakerRankinReal_eq_tsum_pairCoeff]
  refine norm_tsum_dirichlet_le_of_zero_mean hC_nn (fun N ↦ ?_) hσ
  simpa only [partialSum, whittakerPairCoeff, mul_zero, sub_zero] using hC N

/-- Orthogonal pair regularity: `whittakerRankinReal W₁ W₂ σ` has a finite limit as `σ → 1⁺`. -/
theorem tendsto_whittakerRankinReal_orthog {W₁ W₂ : ℕ → ℂ}
    (h : HasBoundedMeanRemainder (fun k ↦ W₁ k * starRingEnd ℂ (W₂ k)) 0) :
    Tendsto (whittakerRankinReal W₁ W₂) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (abelDirichletSeries (fun k ↦ W₁ k * starRingEnd ℂ (W₂ k)) 1)) :=
  (tendsto_tsum_dirichlet_abel_at_one h).congr fun σ ↦ by
    simp only [whittakerRankinReal_eq_tsum_pairCoeff, whittakerPairCoeff]

/-- Orthogonal pair regularity: `(σ - 1) * whittakerRankinReal W₁ W₂ σ → 0` as `σ → 1⁺`. -/
theorem tendsto_sub_one_whittakerRankinReal_orthog {W₁ W₂ : ℕ → ℂ}
    (h : HasBoundedMeanRemainder (fun k ↦ W₁ k * starRingEnd ℂ (W₂ k)) 0) :
    Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * whittakerRankinReal W₁ W₂ σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := tendsto_sub_one_mul_whittakerRankinReal h

/-- Sharp contragredient simple-pole dichotomy: for any Whittaker pair `(W₁, W₂)` whose
correlation coefficients admit bounded mean remainder with density `κ`, `κ ≠ 0` holds if and only
if `whittakerRankinReal W₁ W₂` is unbounded on `(1, ∞)`. -/
theorem contragredient_pole_dichotomy_iff {W₁ W₂ : ℕ → ℂ} {κ : ℂ}
    (h : HasBoundedMeanRemainder (fun k ↦ W₁ k * starRingEnd ℂ (W₂ k)) κ) :
    κ ≠ 0 ↔ ¬ ∃ M : ℝ, ∀ σ : ℝ, 1 < σ → ‖whittakerRankinReal W₁ W₂ σ‖ ≤ M := by
  refine ⟨not_bounded_whittakerRankinReal_of_ne_zero h, fun hunb hκ0 ↦ ?_⟩
  rw [hκ0] at h
  obtain ⟨M, _, hM⟩ := exists_norm_whittakerRankinReal_le_orthog h
  exact hunb ⟨M, hM⟩

/-- Self-contragredient pole iff `0 < κ`: `0 < κ ↔ (whittakerRankinReal W W σ).re → +∞` at `1⁺`. -/
theorem self_contragredient_pole_iff_pos {W : ℕ → ℂ} {κ : ℝ}
    (h : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) (κ : ℂ)) :
    0 < κ ↔ Tendsto (fun σ : ℝ ↦ (whittakerRankinReal W W σ).re)
      (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  refine ⟨tendsto_whittakerRankinReal_self_atTop h, fun hatTop ↦ ?_⟩
  have hnn : 0 ≤ κ := by simpa only [Complex.ofReal_re] using self_mean_re_nonneg h
  by_contra hnot
  have hκ0 : κ = 0 := le_antisymm (not_lt.mp hnot) hnn
  have h0 : HasBoundedMeanRemainder (fun k ↦ W k * starRingEnd ℂ (W k)) 0 := by
    simpa only [hκ0, Complex.ofReal_zero] using h
  obtain ⟨M, _, hM⟩ := exists_norm_whittakerRankinReal_le_orthog h0
  have hev : ∀ᶠ σ in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      M + 1 ≤ (whittakerRankinReal W W σ).re := hatTop.eventually_ge_atTop (M + 1)
  have hmem : ∀ᶠ σ in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      (whittakerRankinReal W W σ).re ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (Complex.re_le_norm _).trans (hM σ hσ)
  have hneBot : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨σ, h1, h2⟩ := (hev.and hmem).exists
  linarith

/-! ### 6. Concrete Periodic Ground Producers & Sharpness Counterexamples -/

private lemma periodic_shift_mul {f : ℕ → ℂ} {q : ℕ}
    (hper : ∀ n : ℕ, f (n + 1 + q) = f (n + 1)) (t r : ℕ) : f (t * q + r + 1) = f (r + 1) := by
  induction t with
  | zero => simp
  | succ t iht =>
    have hstep : (t + 1) * q + r + 1 = (t * q + r) + 1 + q := by ring
    rw [hstep, hper, iht]

private lemma sum_periodic_mul (f : ℕ → ℂ) {q : ℕ}
    (hper : ∀ n : ℕ, f (n + 1 + q) = f (n + 1)) (m : ℕ) :
    (∑ k ∈ Finset.range (m * q), f (k + 1)) = (m : ℂ) * ∑ r ∈ Finset.range q, f (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul m q, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ periodic_shift_mul hper m r

/-- Every `q`-periodic sequence (`q > 0`) on `ℤ_{≥ 1}` has bounded mean remainder with cycle-average
density `q⁻¹ * ∑_{r < q} f(r + 1)`. -/
theorem hasBoundedMeanRemainder_of_periodic {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hper : ∀ n : ℕ, f (n + 1 + q) = f (n + 1)) :
    HasBoundedMeanRemainder f ((q : ℂ)⁻¹ * ∑ r ∈ Finset.range q, f (r + 1)) := by
  let κ : ℂ := (q : ℂ)⁻¹ * ∑ r ∈ Finset.range q, f (r + 1)
  let g : ℕ → ℝ := fun j ↦ ‖(∑ k ∈ Finset.range j, f (k + 1)) - (j : ℂ) * κ‖
  refine ⟨∑ j ∈ Finset.range q, g j, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun N ↦ ?_⟩
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqκ : (q : ℂ) * κ = ∑ r ∈ Finset.range q, f (r + 1) := mul_inv_cancel_left₀ hq_ne _
  let m : ℕ := N / q
  let r : ℕ := N % q
  have hdiv : m * q + r = N := by
    dsimp only [m, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod N q
  have hsum_N : (∑ k ∈ Finset.range N, f (k + 1)) =
      (m : ℂ) * ((q : ℂ) * κ) + ∑ j ∈ Finset.range r, f (j + 1) := by
    rw [← hdiv, Finset.sum_range_add, sum_periodic_mul f hper m, hqκ]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ periodic_shift_mul hper m j
  have hrem_eq : (∑ k ∈ Finset.range N, f (k + 1)) - (N : ℂ) * κ =
      (∑ j ∈ Finset.range r, f (j + 1)) - (r : ℂ) * κ := by
    rw [hsum_N, ← hdiv]
    push_cast
    ring
  rw [hrem_eq]
  exact Finset.single_le_sum (f := g) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt N hq))

/-- Zero-sum `q`-periodic ground producer: if `f` has period `q > 0` on `ℤ_{≥ 1}` and zero cycle
sum `∑_{r < q} f(r + 1) = 0`, then `HasBoundedMeanRemainder f 0`. -/
theorem hasBoundedMeanRemainder_zero_of_periodic {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hper : ∀ n : ℕ, f (n + 1 + q) = f (n + 1))
    (hzero : ∑ r ∈ Finset.range q, f (r + 1) = 0) : HasBoundedMeanRemainder f 0 := by
  simpa only [hzero, mul_zero] using hasBoundedMeanRemainder_of_periodic hq hper

/-- Every `q`-periodic sequence (`q > 0`) on `ℤ_{≥ 1}` is Ramanujan-bounded. -/
theorem isRamanujanBounded_of_periodic {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hper : ∀ n : ℕ, f (n + 1 + q) = f (n + 1)) : IsRamanujanBounded f := by
  let g : ℕ → ℝ := fun r ↦ ‖f (r + 1)‖
  refine ⟨∑ r ∈ Finset.range q, g r, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun n ↦ ?_⟩
  let m : ℕ := n / q
  let r : ℕ := n % q
  have hdiv : m * q + r = n := by
    dsimp only [m, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n q
  have hval : f (n + 1) = f (r + 1) := by
    rw [← hdiv]
    exact periodic_shift_mul hper m r
  change ‖f (n + 1)‖ ≤ ∑ j ∈ Finset.range q, g j
  rw [hval]
  exact Finset.single_le_sum (f := g) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt n hq))

/-- Concrete ground producer 1: constant unit Whittaker sequence `unitWhittaker n = 1`. -/
def unitWhittaker (_ : ℕ) : ℂ := 1

@[scoped simp] theorem unitWhittaker_apply (n : ℕ) : unitWhittaker n = 1 := rfl

/-- Concrete ground producer 2: alternating Whittaker sequence `altWhittaker n = (-1) ^ n`. -/
def altWhittaker (n : ℕ) : ℂ := (-1 : ℂ) ^ n

@[scoped simp] theorem altWhittaker_apply (n : ℕ) : altWhittaker n = (-1 : ℂ) ^ n := rfl

/-- Concrete ground producer 3: primitive modulus-`4` Dirichlet character Whittaker sequence. -/
def modFourWhittaker (n : ℕ) : ℂ := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

/-- Pointwise evaluation formula for `modFourWhittaker`. -/
theorem modFourWhittaker_apply (n : ℕ) :
    modFourWhittaker n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := rfl

/-- `unitWhittaker` is Ramanujan-bounded (bound `1`). -/
theorem isRamanujanBounded_unitWhittaker : IsRamanujanBounded unitWhittaker :=
  IsRamanujanBounded.const 1

/-- `altWhittaker` is Ramanujan-bounded (bound `1`). -/
theorem isRamanujanBounded_altWhittaker : IsRamanujanBounded altWhittaker :=
  ⟨1, zero_le_one, fun _ ↦ by simp [altWhittaker]⟩

private lemma modFourWhittaker_periodic (n : ℕ) :
    modFourWhittaker (n + 1 + 4) = modFourWhittaker (n + 1) := by
  simp only [modFourWhittaker]
  have h2 : (n + 1 + 4) % 2 = (n + 1) % 2 := by omega
  have h4 : (n + 1 + 4) % 4 = (n + 1) % 4 := by omega
  rw [h2, h4]

/-- `modFourWhittaker` is Ramanujan-bounded. -/
theorem isRamanujanBounded_modFourWhittaker : IsRamanujanBounded modFourWhittaker :=
  isRamanujanBounded_of_periodic (by decide : 0 < 4) modFourWhittaker_periodic

/-- `unitWhittaker` has bounded mean remainder with density `1`. -/
theorem hasBoundedMeanRemainder_unitWhittaker : HasBoundedMeanRemainder unitWhittaker 1 :=
  hasBoundedMeanRemainder_const_one

/-- Sharp partial-sum bound `‖∑_{k < N} altWhittaker (k + 1)‖ ≤ 1` for all `N : ℕ`. -/
theorem norm_partialSum_altWhittaker_le_one (N : ℕ) :
    ‖∑ k ∈ Finset.range N, altWhittaker (k + 1)‖ ≤ 1 := by
  have hpair : ∀ m : ℕ, (∑ k ∈ Finset.range (2 * m), altWhittaker (k + 1)) = 0 ∧
      (∑ k ∈ Finset.range (2 * m + 1), altWhittaker (k + 1)) = -1 := by
    intro m
    induction m with
    | zero => simp [altWhittaker]
    | succ m ih =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have heven : altWhittaker (2 * m + 2) = 1 := by
        simp only [altWhittaker]
        have he : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [he, pow_mul]
        norm_num
      have hodd : altWhittaker (2 * (m + 1) + 1) = -1 := by
        simp only [altWhittaker, pow_add, pow_mul]
        norm_num
      refine ⟨?_, ?_⟩
      · rw [h1, Finset.sum_range_succ, ih.2]
        have heq : 2 * m + 1 + 1 = 2 * m + 2 := by omega
        rw [heq, heven]
        ring
      · rw [Finset.sum_range_succ, h1, Finset.sum_range_succ, ih.2]
        have heq1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
        have heq2 : 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 := by omega
        rw [heq1, heven, heq2, hodd]
        ring
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [(hpair m).1, norm_zero]
    exact zero_le_one
  · rw [(hpair m).2, norm_neg, norm_one]

/-- `altWhittaker` has bounded mean remainder with density `0` (witnessed by `C = 1`). -/
theorem hasBoundedMeanRemainder_altWhittaker : HasBoundedMeanRemainder altWhittaker 0 := by
  refine ⟨1, zero_le_one, fun N ↦ ?_⟩
  simpa only [mul_zero, sub_zero] using norm_partialSum_altWhittaker_le_one N

/-- Self-correlation of `altWhittaker` has positive mean density `1 > 0`. -/
theorem hasBoundedMeanRemainder_alt_self : HasBoundedMeanRemainder
      (fun k ↦ altWhittaker k * starRingEnd ℂ (altWhittaker k)) 1 := by
  refine hasBoundedMeanRemainder_const_one.congr fun k ↦ ?_
  simp only [altWhittaker, map_pow, map_neg, map_one, ← mul_pow]
  norm_num

/-- `modFourWhittaker` has bounded mean remainder with density `0`. -/
theorem hasBoundedMeanRemainder_modFourWhittaker : HasBoundedMeanRemainder modFourWhittaker 0 := by
  refine hasBoundedMeanRemainder_zero_of_periodic (by decide : 0 < 4) modFourWhittaker_periodic ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, modFourWhittaker]
  norm_num

/-- Self-correlation of `modFourWhittaker` has strictly positive Euler-depleted density `1 / 2`. -/
theorem hasBoundedMeanRemainder_modFour_self : HasBoundedMeanRemainder
      (fun k ↦ modFourWhittaker k * starRingEnd ℂ (modFourWhittaker k)) (1 / 2 : ℂ) := by
  let sqModFour : ℕ → ℂ := fun k ↦ modFourWhittaker k * starRingEnd ℂ (modFourWhittaker k)
  have hper2 : ∀ n : ℕ, sqModFour (n + 1 + 2) = sqModFour (n + 1) := by
    intro n
    dsimp only [sqModFour, modFourWhittaker]
    by_cases h2 : (n + 1) % 2 = 0
    · have h2' : (n + 1 + 2) % 2 = 0 := by omega
      simp [h2, h2']
    · have h2' : (n + 1 + 2) % 2 ≠ 0 := by omega
      by_cases h4 : (n + 1) % 4 = 1
      · have h4' : (n + 1 + 2) % 4 ≠ 1 := by omega
        simp only [h2, h2', h4, h4', ↓reduceIte]
        norm_num
      · have h4' : (n + 1 + 2) % 4 = 1 := by omega
        simp only [h2, h2', h4, h4', ↓reduceIte]
        norm_num
  have h := hasBoundedMeanRemainder_of_periodic (f := sqModFour) (by decide : 0 < 2) hper2
  have hsum : ((2 : ℕ) : ℂ)⁻¹ * ∑ r ∈ Finset.range 2, sqModFour (r + 1) = (1 / 2 : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sqModFour,
      modFourWhittaker]
    norm_num
  rwa [hsum] at h

/-- Asymptotic orthogonality (`κ = 0`) of `unitWhittaker` and `altWhittaker`. -/
theorem hasBoundedMeanRemainder_unit_alt_orthog :
    HasBoundedMeanRemainder (fun k ↦ unitWhittaker k * starRingEnd ℂ (altWhittaker k)) 0 := by
  refine hasBoundedMeanRemainder_altWhittaker.congr fun k ↦ ?_
  simp [unitWhittaker, altWhittaker]

/-- Asymptotic orthogonality (`κ = 0`) of `unitWhittaker` and `modFourWhittaker`. -/
theorem hasBoundedMeanRemainder_unit_modFour_orthog : HasBoundedMeanRemainder
      (fun k ↦ unitWhittaker k * starRingEnd ℂ (modFourWhittaker k)) 0 := by
  have hc : HasBoundedMeanRemainder (fun k ↦ starRingEnd ℂ (modFourWhittaker k)) 0 := by
    simpa only [map_zero] using hasBoundedMeanRemainder_modFourWhittaker.conj
  exact hc.congr fun k ↦ by simp [unitWhittaker]

/-- Asymptotic orthogonality (`κ = 0`) of `altWhittaker` and `modFourWhittaker`. -/
theorem hasBoundedMeanRemainder_alt_modFour_orthog : HasBoundedMeanRemainder
      (fun k ↦ altWhittaker k * starRingEnd ℂ (modFourWhittaker k)) 0 := by
  let cross : ℕ → ℂ := fun k ↦ altWhittaker k * starRingEnd ℂ (modFourWhittaker k)
  have hper4 : ∀ n : ℕ, cross (n + 1 + 4) = cross (n + 1) := by
    intro n
    dsimp only [cross]
    rw [modFourWhittaker_periodic]
    congr 1
    simp only [altWhittaker, pow_add]
    norm_num
  refine hasBoundedMeanRemainder_zero_of_periodic (f := cross) (by decide : 0 < 4) hper4 ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cross, altWhittaker,
    modFourWhittaker]
  norm_num

/-- Sharpness witness 1: identically zero Whittaker sequence `zeroWhittaker n = 0`. -/
def zeroWhittaker (_ : ℕ) : ℂ := 0

/-- Sharpness witness 2: nonzero finitely supported Whittaker sequence `1` at `n = 1`, else `0`. -/
def singleWhittaker (n : ℕ) : ℂ := if n = 1 then 1 else 0

/-- Sharpness witness 3: unbounded linear-growth sequence `linearGrowthSeq k = k`. -/
def linearGrowthSeq (k : ℕ) : ℂ := (k : ℂ)

/-- Identically zero unfolded Rankin–Selberg series for `zeroWhittaker` (`κ = 0`, no pole). -/
@[scoped simp] theorem whittakerRankinReal_zeroWhittaker (σ : ℝ) :
    whittakerRankinReal zeroWhittaker zeroWhittaker σ = 0 :=
  whittakerRankinReal_zero_left zeroWhittaker σ

/-- Nonzero `singleWhittaker` has self-correlation density `κ = 0`. -/
theorem hasBoundedMeanRemainder_single_self : HasBoundedMeanRemainder
      (fun k ↦ singleWhittaker k * starRingEnd ℂ (singleWhittaker k)) 0 := by
  refine ⟨1, zero_le_one, fun N ↦ ?_⟩
  rw [mul_zero, sub_zero]
  induction N with
  | zero => simp
  | succ M _ =>
    rw [Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range M,
        singleWhittaker (k + 1 + 1) * starRingEnd ℂ (singleWhittaker (k + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [singleWhittaker]
    rw [htail, zero_add]
    simp [singleWhittaker]

/-- `whittakerRankinReal singleWhittaker singleWhittaker σ = 1` for all `σ : ℝ` (strictly positive
yet pole-free across `σ = 1`). -/
theorem whittakerRankinReal_single_self (σ : ℝ) :
    whittakerRankinReal singleWhittaker singleWhittaker σ = 1 := by
  rw [whittakerRankinReal, tsum_eq_single 0]
  · simp [whittakerCorrelationTerm, singleWhittaker]
  · intro n hn
    have hne : n + 1 ≠ 1 := by omega
    simp only [whittakerCorrelationTerm, singleWhittaker, hne, ↓reduceIte, zero_mul]

/-- `linearGrowthSeq` is NOT Ramanujan-bounded. -/
theorem not_isRamanujanBounded_linearGrowthSeq : ¬ IsRamanujanBounded linearGrowthSeq := by
  rintro ⟨B, _, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hle := hB N
  rw [linearGrowthSeq, Complex.norm_natCast, Nat.cast_add, Nat.cast_one] at hle
  linarith

/-- `linearGrowthSeq` does NOT satisfy `HasBoundedMeanRemainder` for any `κ : ℂ`. -/
theorem not_hasBoundedMeanRemainder_linearGrowthSeq (κ : ℂ) :
    ¬ HasBoundedMeanRemainder linearGrowthSeq κ :=
  fun h ↦ not_isRamanujanBounded_linearGrowthSeq h.isRamanujanBounded

private lemma linearGrowthSeq_term_eq (σ : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ) = (n + 1 : ℝ) ^ (-(σ - 1)) := by
  have h1 : (n + 1 : ℝ) = (n + 1 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
  nth_rw 1 [h1]
  rw [← Real.rpow_add (nat_add_one_pos n)]
  ring_nf

/-- Divergence of the `linearGrowthSeq` series at `σ = 2` (pole shifted from `1` to `2`). -/
theorem not_summable_linearGrowthSeq_at_two :
    ¬ Summable (fun n : ℕ ↦ (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(2 : ℝ))) := by
  intro hs
  have hcongr : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
    refine hs.congr fun n ↦ ?_
    rw [linearGrowthSeq_term_eq 2 n]
    have hexp : -((2 : ℝ) - 1) = -1 := by ring
    rw [hexp, Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hcongr)

private lemma tendsto_sub_one_at_two :
    Tendsto (fun σ : ℝ ↦ σ - 1) (nhdsWithin 2 (Set.Ioi 2)) (nhdsWithin 1 (Set.Ioi 1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Tendsto (fun σ : ℝ ↦ σ - 1) (𝓝 2) (𝓝 (2 - 1)) :=
      tendsto_id.sub tendsto_const_nhds
    norm_num at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [Set.mem_Ioi] at hσ ⊢
    linarith

/-- Pole shift under linear growth: `lim_{σ → 2⁺} (σ - 2) * ∑' n, (n + 1) * (n + 1) ^ (-σ) = 1`. -/
theorem tendsto_sub_two_mul_tsum_linearGrowthSeq :
    Tendsto (fun σ : ℝ ↦ (σ - 2) * ∑' n : ℕ, (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds 1) := by
  refine (tendsto_sub_one_mul_tsum_rpow_neg.comp tendsto_sub_one_at_two).congr fun σ ↦ ?_
  simp only [Function.comp_apply]
  have hsub : σ - 1 - 1 = σ - 2 := by ring
  rw [hsub]
  congr 1
  exact tsum_congr (fun n ↦ (linearGrowthSeq_term_eq σ n).symm)

/-- Blow-up `lim_{σ → 2⁺} ∑' n, (n + 1) * (n + 1) ^ (-σ) = +∞` for `linearGrowthSeq`. -/
theorem tendsto_tsum_linearGrowthSeq_atTop :
    Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ))
      (nhdsWithin 2 (Set.Ioi 2)) atTop := by
  refine (tendsto_tsum_rpow_neg_atTop.comp tendsto_sub_one_at_two).congr fun σ ↦ ?_
  simp only [Function.comp_apply]
  exact tsum_congr (fun n ↦ (linearGrowthSeq_term_eq σ n).symm)

end Automorphic.ContragredientResidue
