module

public import PaperLib.Analysis.Approximation.SparseRecovery.MeasurementLowerBound
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import PaperLib.Statistics.HighDimensional.BernoulliDesign
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sharp Measurement Threshold Conjecture for Sparse Bernoulli Sensing Matrices

Formulations of the sharp phase-transition conjecture for the $\ell_1$ robust null space property
of random sparse Bernoulli sensing matrices
(`PaperLib.Matrix.BernoulliRobustNSPThresholdConjecture` with quantitative robustness scaling
$\tau = C_3 / (mp)$, together with the unquantified formulation
`PaperLib.Matrix.BernoulliNSPThresholdConjecture`), alongside unconditional obstruction and
probability upper bound results for i.i.d. $\mathrm{Bernoulli}(p)$ matrices:

1. **Quantitative conjecture statement**:
   `PaperLib.Matrix.BernoulliRobustNSPThresholdConjecture.{u}`, asserting that for every $C_2 > 1$
   and $\varepsilon \in (0, 1)$, once $m \ge \max(C_1 s \log(en/s), C_2 (\log n)/p)$ with
   $0 < p \le 1/2$, an i.i.d. $\mathrm{Bernoulli}(p)$ matrix $A \in \{0, 1\}^{m \times n}$
   satisfies the $\ell_1$ robust null space property of order $s$ with contraction constant $\rho$
   and quantitative robustness constant $\tau = C_3 / (m p)$ with probability at least
   $1 - \varepsilon$.
2. **Unquantified conjecture statement**: `PaperLib.Matrix.BernoulliNSPThresholdConjecture.{u}`,
   the weaker formulation quantifying $\tau > 0$ existentially inside the matrix parameters,
   implied by `PaperLib.Matrix.BernoulliRobustNSPThresholdConjecture.{u}`.
3. **All-zero column obstruction**: `PaperLib.Matrix.not_hasFiniteNullSpaceProperty_of_zero_col`,
   proving that any matrix with an all-zero column fails
   `PaperLib.Matrix.HasFiniteNullSpaceProperty s ρ` for $s \ge 1$ and every $\rho \in \mathbb{R}$.
4. **No-zero-column probability identity and upper bounds**:
   `PaperLib.Matrix.measureReal_noZeroCol_eq` computes the exact probability
   $(1 - (1 - p)^m)^n$ that an i.i.d. $\mathrm{Bernoulli}(p)$ matrix has no all-zero column,
   yielding `PaperLib.Matrix.measureReal_exists_hasFiniteNullSpaceProperty_le_one_sub_zero_col`
   (for arbitrary $\rho \in \mathbb{R}$) and
   `PaperLib.Matrix.measureReal_hasFiniteNullSpaceProperty_le_one_sub_zero_col`
   (for $0 \le \rho < 1$).
5. **Conditional finite-NSP consequence**:
   `PaperLib.Matrix.bernoulliNSPThresholdConjecture_implies_finiteNullSpaceProperty`, showing that
   `PaperLib.Matrix.BernoulliNSPThresholdConjecture` implies the corresponding high-probability
   bound for `PaperLib.Matrix.HasFiniteNullSpaceProperty`.

## Main definitions

* `PaperLib.Matrix.BernoulliRobustNSPThresholdConjecture`: quantitative sharp measurement
  threshold conjecture for the $\ell_1$ robust null space property of sparse i.i.d.
  $\mathrm{Bernoulli}(p)$ matrices with scaling $\tau = C_3 / (m p)$.
* `PaperLib.Matrix.BernoulliNSPThresholdConjecture`: weaker unquantified formulation with
  existential $\tau > 0$ depending on the matrix parameters.

## Main results

* `PaperLib.Matrix.bernoulliRobustNSPThresholdConjecture_implies_thresholdConjecture`:
  implication from the quantitative conjecture to the unquantified formulation.
* `PaperLib.Matrix.bernoulliNSPThresholdConjecture_def`,
  `PaperLib.Matrix.bernoulliNSPThresholdConjecture_iff`: definitional unfolding and equivalence for
  `PaperLib.Matrix.BernoulliNSPThresholdConjecture`.
* `PaperLib.Matrix.not_hasFiniteNullSpaceProperty_of_zero_col`: all-zero column obstruction to
  `PaperLib.Matrix.HasFiniteNullSpaceProperty`.
* `PaperLib.Matrix.measureReal_noZeroCol_eq`: exact probability $(1 - (1 - p)^m)^n$ that an i.i.d.
  $\mathrm{Bernoulli}(p)$ matrix has no all-zero column.
* `PaperLib.Matrix.measureReal_exists_hasFiniteNullSpaceProperty_le_one_sub_zero_col`: probability
  upper bound $(1 - (1 - p)^m)^n$ for `PaperLib.Matrix.HasFiniteNullSpaceProperty` over all
  $\rho \in \mathbb{R}$.
* `PaperLib.Matrix.measureReal_hasFiniteNullSpaceProperty_le_one_sub_zero_col`: specialization of
  the probability upper bound to $0 \le \rho < 1$.
* `PaperLib.Matrix.bernoulliNSPThresholdConjecture_implies_finiteNullSpaceProperty`: conditional
  high-probability `PaperLib.Matrix.HasFiniteNullSpaceProperty` bound from
  `PaperLib.Matrix.BernoulliNSPThresholdConjecture`.

## References

* P. Abdalla, *Robust Sparse Recovery with Sparse Bernoulli Matrices via Expanders*, 2021.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser / Springer (2013), `doi:10.1007/978-0-8176-4948-7`.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018),
  `doi:10.1017/9781108231596`.
* E. J. Candès and Y. Plan, *A Probabilistic and RIPless Theory of Compressed Sensing*, IEEE
  Transactions on Information Theory **57** (2011), no. 11, 7235–7254,
  `doi:10.1109/tit.2011.2161794`.
* E. J. Candès and T. Tao, *Decoding by Linear Programming*, IEEE Transactions on Information
  Theory **51** (2005), no. 12, 4203–4215, `doi:10.1109/tit.2005.858979`.
* R. A. DeVore, *Deterministic constructions of compressed sensing matrices*, Journal of Complexity
  **23** (2007), no. 4–6, 918–925, `doi:10.1016/j.jco.2007.04.002`.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace PaperLib.Matrix

open _root_.Matrix

/-- **Sharp Measurement Threshold Conjecture for Sparse Bernoulli Matrices**
(Pedro Abdalla, "Robust Sparse Recovery with Sparse Bernoulli Matrices via Expanders" (2021),
Conjecture 1).

For every $C_2 > 1$ and $\varepsilon \in (0, 1)$, there exist $C_1 > 0$, $\rho \in [0, 1)$, and
$N_0 \in \mathbb{N}$ such that for all $n \ge N_0$, $1 \le s \le n$, $p \in (0, 1/2]$, and
$m \ge \max(C_1 s \log(en/s), C_2 (\log n)/p)$, any $m \times n$ matrix $A$ with i.i.d.
$\mathrm{Bernoulli}(p)$ entries on a probability space $(\Omega, \mu)$ satisfies the $\ell_1$
robust null space property of order $s$ with constant $\rho$ and some $\tau > 0$ with probability
at least $1 - \varepsilon$. -/
@[expose] def BernoulliNSPThresholdConjecture.{u} : Prop :=
  ∀ C₂ : ℝ, 1 < C₂ → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n → ∀ s : ℕ, 1 ≤ s → s ≤ n →
        ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) ≤ 1 / 2 →
          ∀ m : ℕ,
            max (C₁ * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)))
              (C₂ * (Real.log (n : ℝ) / (p : ℝ))) ≤ (m : ℝ) →
            ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
              (A : Ω → Matrix (Fin m) (Fin n) ℝ),
              ProbabilityTheory.iIndepFun
                (fun ij : Fin m × Fin n ↦ fun ω ↦ A ω ij.1 ij.2) μ →
              (∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, p) μ) →
              ∃ τ : ℝ, 0 < τ ∧
                1 - ε ≤ μ.real {ω | ∀ S : Finset (Fin n), S.card ≤ s → ∀ v : Fin n → ℝ,
                  vecL1NormOn S v ≤ ρ * vecL1NormCompl S v + τ * vecL1Norm (A ω *ᵥ v)}

/-- Definitional unfolding of `PaperLib.Matrix.BernoulliNSPThresholdConjecture`. -/
theorem bernoulliNSPThresholdConjecture_def.{u} :
    BernoulliNSPThresholdConjecture.{u} =
      (∀ C₂ : ℝ, 1 < C₂ → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ N₀ : ℕ,
          ∀ n : ℕ, N₀ ≤ n → ∀ s : ℕ, 1 ≤ s → s ≤ n →
            ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) ≤ 1 / 2 →
              ∀ m : ℕ,
                max (C₁ * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)))
                  (C₂ * (Real.log (n : ℝ) / (p : ℝ))) ≤ (m : ℝ) →
                ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
                  (A : Ω → Matrix (Fin m) (Fin n) ℝ),
                  ProbabilityTheory.iIndepFun
                    (fun ij : Fin m × Fin n ↦ fun ω ↦ A ω ij.1 ij.2) μ →
                  (∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, p) μ) →
                  ∃ τ : ℝ, 0 < τ ∧
                    1 - ε ≤ μ.real {ω | ∀ S : Finset (Fin n), S.card ≤ s → ∀ v : Fin n → ℝ,
                      vecL1NormOn S v ≤ ρ * vecL1NormCompl S v + τ * vecL1Norm (A ω *ᵥ v)}) :=
  rfl

/-- Characterization of `PaperLib.Matrix.BernoulliNSPThresholdConjecture`. -/
theorem bernoulliNSPThresholdConjecture_iff.{u} :
    BernoulliNSPThresholdConjecture.{u} ↔
      ∀ C₂ : ℝ, 1 < C₂ → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ N₀ : ℕ,
          ∀ n : ℕ, N₀ ≤ n → ∀ s : ℕ, 1 ≤ s → s ≤ n →
            ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) ≤ 1 / 2 →
              ∀ m : ℕ,
                max (C₁ * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)))
                  (C₂ * (Real.log (n : ℝ) / (p : ℝ))) ≤ (m : ℝ) →
                ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
                  (A : Ω → Matrix (Fin m) (Fin n) ℝ),
                  ProbabilityTheory.iIndepFun
                    (fun ij : Fin m × Fin n ↦ fun ω ↦ A ω ij.1 ij.2) μ →
                  (∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, p) μ) →
                  ∃ τ : ℝ, 0 < τ ∧
                    1 - ε ≤ μ.real {ω | ∀ S : Finset (Fin n), S.card ≤ s → ∀ v : Fin n → ℝ,
                      vecL1NormOn S v ≤ ρ * vecL1NormCompl S v + τ * vecL1Norm (A ω *ᵥ v)} :=
  Iff.rfl

/-- **All-zero column obstruction under standard Lean axioms**: if `1 ≤ s` and column `j₀` of
`A : Matrix m n ℝ` vanishes identically, then `A` cannot satisfy
`PaperLib.Matrix.HasFiniteNullSpaceProperty` of order `s` for any constant `ρ : ℝ`. -/
theorem not_hasFiniteNullSpaceProperty_of_zero_col {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {ρ : ℝ} (hs : 1 ≤ s) {j₀ : n} (hj₀ : ∀ i : m, A i j₀ = 0) :
    ¬ HasFiniteNullSpaceProperty A s ρ := by
  intro hnsp
  rw [hasFiniteNullSpaceProperty_iff] at hnsp
  let v : n → ℝ := Pi.single j₀ (1 : ℝ)
  have hv_ker : A *ᵥ v = 0 := by
    ext i
    simp [v, mulVec, dotProduct_single, hj₀ i]
  have hcard : ({j₀} : Finset n).card ≤ s := by simpa using hs
  have h1 := hnsp v hv_ker {j₀} hcard
  have hS : vecL1NormOn ({j₀} : Finset n) v = 1 := by
    simp [v, vecL1NormOn_def]
  have hC : vecL1NormCompl ({j₀} : Finset n) v = 0 := by
    refine vecL1NormCompl_eq_zero_of_support_subset fun j hj ↦ ?_
    have hne : j ≠ j₀ := by simpa using hj
    simp [v, hne]
  rw [hS, hC, mul_zero] at h1
  linarith

/-- **Zero-column probability upper bound under standard Lean axioms**: for `1 ≤ s` and an i.i.d.
$\mathrm{Bernoulli}(p)$ matrix `A : Ω → Matrix (Fin m) (Fin n) ℝ`, the probability that `A ω`
satisfies `PaperLib.Matrix.HasFiniteNullSpaceProperty s ρ` for some `0 ≤ ρ < 1` is at most
`(1 - (1 - (p : ℝ)) ^ m) ^ n`, the probability that every column of `A ω` has a nonzero entry. -/
theorem measureReal_hasFiniteNullSpaceProperty_le_one_sub_zero_col {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n s : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {p : unitInterval}
    (hs : 1 ≤ s)
    (hA_indep : ProbabilityTheory.iIndepFun (fun ij : Fin m × Fin n ↦ fun ω ↦ A ω ij.1 ij.2) μ)
    (hA_law : ∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, p) μ) :
    μ.real {ω | ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ HasFiniteNullSpaceProperty (A ω) s ρ} ≤
      (1 - (1 - (p : ℝ)) ^ m) ^ n := by
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let Good : Set Ω := {ω | ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ HasFiniteNullSpaceProperty (A ω) s ρ}
  let NoZeroCol : Set Ω := {ω | ∀ j : Fin n, ∃ i : Fin m, A ω i j ≠ 0}
  have hsub : Good ⊆ NoZeroCol := by
    rintro ω ⟨ρ, _, _, hnsp⟩ j
    by_contra hzero
    push Not at hzero
    exact not_hasFiniteNullSpaceProperty_of_zero_col hs hzero hnsp
  have hmono : μ.real Good ≤ μ.real NoZeroCol := measureReal_mono hsub
  let A' : Fin m → Fin n → Ω → ℝ := fun i j ↦ (hA_law i j).aemeasurable.mk (fun ω ↦ A ω i j)
  have hA'_meas : ∀ i j, Measurable (A' i j) := fun i j ↦ (hA_law i j).aemeasurable.measurable_mk
  have hA_ae : ∀ i j, (fun ω ↦ A ω i j) =ᵐ[μ] A' i j :=
    fun i j ↦ (hA_law i j).aemeasurable.ae_eq_mk
  let NoZeroCol' : Set Ω := {ω | ∀ j : Fin n, ∃ i : Fin m, A' i j ω ≠ 0}
  have hae_set : NoZeroCol =ᵐ[μ] NoZeroCol' := by
    have hall : ∀ᵐ ω ∂μ, ∀ ij : Fin m × Fin n, A ω ij.1 ij.2 = A' ij.1 ij.2 ω :=
      ae_all_iff.mpr fun ij ↦ hA_ae ij.1 ij.2
    refine hall.mono fun ω hω ↦
      forall_congr' fun j ↦ exists_congr fun i ↦ by rw [hω (i, j)]
  have hcongr : μ.real NoZeroCol = μ.real NoZeroCol' := measureReal_congr hae_set
  have hA'_indep : ProbabilityTheory.iIndepFun (fun ij : Fin m × Fin n ↦ A' ij.1 ij.2) μ :=
    hA_indep.congr fun ij ↦ hA_ae ij.1 ij.2
  have hA'_law : ∀ i j, ProbabilityTheory.HasLaw (A' i j) Ber((1 : ℝ), 0, p) μ :=
    fun i j ↦ (hA_law i j).congr (hA_ae i j).symm
  let B : Fin n → Fin m → Ω → ℝ := fun j i ω ↦ A' i j ω
  have hB_indep : ProbabilityTheory.iIndepFun (Function.uncurry B) μ :=
    hA'_indep.precomp (g := Prod.swap) Prod.swap_injective
  let col' : Fin n → Ω → (Fin m → ℝ) := fun j ω i ↦ A' i j ω
  have hcol_indep : ProbabilityTheory.iIndepFun col' μ :=
    ProbabilityTheory.iIndepFun_row_of_entrywise hB_indep fun j i ↦ (hA'_meas i j).aemeasurable
  let S_nz : Set (Fin m → ℝ) := {x | ∃ i : Fin m, x i ≠ 0}
  have hS_nz_meas : MeasurableSet S_nz := by
    have hEq : S_nz = ⋃ i : Fin m, (fun x : Fin m → ℝ ↦ x i) ⁻¹' ({(0 : ℝ)}ᶜ) := by
      ext x; simp [S_nz]
    rw [hEq]
    exact MeasurableSet.iUnion fun i ↦
      (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_pi_apply i)
  have hNoZeroCol'_eq : NoZeroCol' = ⋂ j : Fin n, col' j ⁻¹' S_nz := by
    ext ω; simp [NoZeroCol', col', S_nz]
  have hmeas_inter :
      μ NoZeroCol' = ∏ j : Fin n, μ (col' j ⁻¹' S_nz) := by
    rw [hNoZeroCol'_eq]
    exact hcol_indep.meas_iInter fun j ↦ ⟨S_nz, hS_nz_meas, rfl⟩
  have hcol_prob : ∀ j : Fin n, μ.real (col' j ⁻¹' S_nz) = 1 - (1 - (p : ℝ)) ^ m := fun j ↦ by
    let Z : Set Ω := ⋂ i : Fin m, A' i j ⁻¹' {(0 : ℝ)}
    have hZ_meas : MeasurableSet Z :=
      MeasurableSet.iInter fun i ↦ (measurableSet_singleton (0 : ℝ)).preimage (hA'_meas i j)
    have hcompl : col' j ⁻¹' S_nz = Zᶜ := by
      ext ω; simp [col', S_nz, Z]
    rw [hcompl, probReal_compl_eq_one_sub hZ_meas]
    have hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ A' i j ω) μ :=
      ProbabilityTheory.iIndepFun_col_of_entrywise hA'_indep j
    have hZ_inter : μ Z = ∏ i : Fin m, μ (A' i j ⁻¹' {(0 : ℝ)}) := by
      exact hZ_indep.meas_iInter fun i ↦ ⟨{(0 : ℝ)}, measurableSet_singleton (0 : ℝ), rfl⟩
    have hZ_real : μ.real Z = ∏ i : Fin m, μ.real (A' i j ⁻¹' {(0 : ℝ)}) := by
      rw [measureReal_def, hZ_inter, ENNReal.toReal_prod]
      rfl
    have hsingle : ∀ i : Fin m, μ.real (A' i j ⁻¹' {(0 : ℝ)}) = 1 - (p : ℝ) := fun i ↦ by
      have hlaw := (hA'_law i j).measureReal_eq (p := fun x : ℝ ↦ x ∈ ({(0 : ℝ)} : Set ℝ))
        (measurableSet_singleton (0 : ℝ))
      have hpre : A' i j ⁻¹' {(0 : ℝ)} = {ω | A' i j ω ∈ ({(0 : ℝ)} : Set ℝ)} := rfl
      rw [hpre, hlaw]
      exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
        (measurableSet_singleton (0 : ℝ)) (by norm_num) (Set.mem_singleton (0 : ℝ))
    rw [hZ_real]
    simp [hsingle]
  have hreal_eq : μ.real NoZeroCol' = (1 - (1 - (p : ℝ)) ^ m) ^ n := by
    rw [measureReal_def, hmeas_inter, ENNReal.toReal_prod]
    have hprod_real : ∏ j : Fin n, μ.real (col' j ⁻¹' S_nz) =
        ∏ _j : Fin n, (1 - (1 - (p : ℝ)) ^ m) :=
      Finset.prod_congr rfl fun j _ ↦ hcol_prob j
    simpa [measureReal_def] using hprod_real.trans (Finset.prod_const _)
  exact hmono.trans (hcongr.trans hreal_eq).le

/-- **Conditional finite-NSP consequence under standard Lean axioms**: assuming
`PaperLib.Matrix.BernoulliNSPThresholdConjecture`, in the conjectured measurement regime an i.i.d.
$\mathrm{Bernoulli}(p)$ matrix satisfies `PaperLib.Matrix.HasFiniteNullSpaceProperty s ρ` with
probability at least `1 - ε`. -/
theorem bernoulliNSPThresholdConjecture_implies_finiteNullSpaceProperty.{u}
    (hconj : BernoulliNSPThresholdConjecture.{u})
    {C₂ : ℝ} (hC₂ : 1 < C₂) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n → ∀ s : ℕ, 1 ≤ s → s ≤ n →
        ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) ≤ 1 / 2 →
          ∀ m : ℕ,
            max (C₁ * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)))
              (C₂ * (Real.log (n : ℝ) / (p : ℝ))) ≤ (m : ℝ) →
            ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
              (A : Ω → Matrix (Fin m) (Fin n) ℝ),
              ProbabilityTheory.iIndepFun
                (fun ij : Fin m × Fin n ↦ fun ω ↦ A ω ij.1 ij.2) μ →
              (∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, p) μ) →
              1 - ε ≤ μ.real {ω | HasFiniteNullSpaceProperty (A ω) s ρ} := by
  obtain ⟨C₁, hC₁, ρ, hρ0, hρ1, N₀, hmain⟩ := hconj C₂ hC₂ ε hε0 hε1
  refine ⟨C₁, hC₁, ρ, hρ0, hρ1, N₀, ?_⟩
  intro n hn s hs1 hsn p hp0 hp1 m hm Ω _ μ _ A hA_indep hA_law
  obtain ⟨τ, _, hprob⟩ := hmain n hn s hs1 hsn p hp0 hp1 m hm μ A hA_indep hA_law
  refine hprob.trans (measureReal_mono ?_)
  intro ω hω
  change HasFiniteNullSpaceProperty (A ω) s ρ
  rw [hasFiniteNullSpaceProperty_iff]
  intro v hv S hS
  have h1 := hω S hS v
  have hAv : vecL1Norm (A ω *ᵥ v) = 0 := by rw [hv, vecL1Norm_zero]
  rwa [hAv, mul_zero, add_zero] at h1

end PaperLib.Matrix
