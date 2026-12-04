/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.AbelianAcceptableToppling
public import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.CompressibleDecomposition
public import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.HalaszAntiConcentration
public import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.OneDimFixation
public import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.SmallestSingularTail
public import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.SupercriticalActivity

/-!
# Discrete Random Matrix Smallest Singular Value Tail and Activated Random Walk Phase Transitions

This module unifies two unconditional foundation pillars proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `axiom`, and zero
`megatheorem` declarations:

## Main results

1. **Discrete random matrix smallest singular value tail** (Rudelson–Vershynin compressible /
   incompressible LCD decomposition refined via mean-shifted Halász anti-concentration):
   - `PaperLib.ProbabilityTheory.exists_smallestSingularValue_exp_tail_realBernoulliMeasure`
   - `PaperLib.ProbabilityTheory.exists_det_eq_zero_exp_tail_realBernoulliMeasure`
   specialize the general finitely supported exponential tail and singularity bounds to every
   non-degenerate Bernoulli measure `realBernoulliMeasure p` (`0 < p < 1`).
2. **Activated random walk (ARW) phase transitions** (Diaconis–Fulton abelian acceptable toppling,
   Rolla–Sidoravicius one-dimensional fixation, and all-dimension supercritical activity):
   - `PaperLib.ProbabilityTheory.arw_oneDim_phase_transition_bounds`
   - `PaperLib.ProbabilityTheory.arw_allDim_supercritical_phase`
   package the quantitative 1D critical density window
   `0 < lam / (1 + lam) ≤ arwCriticalDensity 1 lam ≤ 1`, subcritical i.i.d. Bernoulli local
   fixation, and all-dimension (`d ≥ 1`) supercritical sustained activity and non-fixation.

## References

* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Adv. Math. 218 (2008), 600–633.
* V. Jain, A. Sah, and M. Sawhney, *Singularity of discrete random matrices*, Geom. Funct. Anal.
  31 (2021), 1160–1218.
* P. Diaconis and W. Fulton, *A growth model, a game, an algebra, Lagrange inversion, and
  characteristic classes*, Rend. Sem. Mat. Univ. Politec. Torino 49 (1991), 95–119.
* L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative
  stochastic dynamics on `ℤ`*, Invent. Math. 188 (2012), 127–150.
* L. T. Rolla, V. Sidoravicius, and O. Zindy, *Universality and sharpness in absorbing-state
  phase transitions*, Ann. Henri Poincaré 20 (2019), 1823–1835.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Non-degenerate Bernoulli smallest singular value and singularity tails -/

section BernoulliSmallestSingularTail

/-- **Rudelson–Vershynin / Halász exponential smallest-singular-value tail for Bernoulli random
matrices**: for every `p ∈ (0, 1)`, there exist `c > 0`, `C > 0`, and `N ≥ 1` such that for every
probability space `(Ω, P)`, every `n ≥ N`, every `n × n` i.i.d. `realBernoulliMeasure p` random
matrix `M`, and every `t ≥ 0`,
`P.real {ω | (M ω).smallestSingularValue ≤ t / Real.sqrt n} ≤ C * t + Real.exp (-c * n)`. -/
theorem exists_smallestSingularValue_exp_tail_realBernoulliMeasure {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, N ≤ n →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M (realBernoulliMeasure p) →
          ∀ {t : ℝ}, 0 ≤ t →
            P.real {ω | (M ω).smallestSingularValue ≤ t / Real.sqrt n} ≤
              C * t + Real.exp (-c * (n : ℝ)) := by
  have : IsProbabilityMeasure (realBernoulliMeasure p) :=
    isProbabilityMeasure_realBernoulliMeasure hp0.le hp1.le
  have hlt : maxPointMass (realBernoulliMeasure p) < 1 := by
    rw [maxPointMass_realBernoulliMeasure hp0.le hp1.le]
    exact max_lt hp1 (by linarith)
  have hsupp : realBernoulliMeasure p (({0, 1} : Finset ℝ) : Set ℝ)ᶜ = 0 := by
    rw [show (({0, 1} : Finset ℝ) : Set ℝ) = {0, 1} by ext; simp]
    exact realBernoulliMeasure_compl_zero_one p
  exact exists_smallestSingularValue_exp_tail (realBernoulliMeasure p) hlt hsupp

/-- **Exponential singularity bound for Bernoulli random matrices**: for every `p ∈ (0, 1)`, there
exist `c > 0` and `N ≥ 1` such that for every `n ≥ N` and every `n × n` i.i.d.
`realBernoulliMeasure p` random matrix `M`, `P.real {ω | (M ω).det = 0} ≤ Real.exp (-c * n)`. -/
theorem exists_det_eq_zero_exp_tail_realBernoulliMeasure {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, N ≤ n →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M (realBernoulliMeasure p) →
          P.real {ω | (M ω).det = 0} ≤ Real.exp (-c * (n : ℝ)) := by
  have : IsProbabilityMeasure (realBernoulliMeasure p) :=
    isProbabilityMeasure_realBernoulliMeasure hp0.le hp1.le
  have hlt : maxPointMass (realBernoulliMeasure p) < 1 := by
    rw [maxPointMass_realBernoulliMeasure hp0.le hp1.le]
    exact max_lt hp1 (by linarith)
  have hsupp : realBernoulliMeasure p (({0, 1} : Finset ℝ) : Set ℝ)ᶜ = 0 := by
    rw [show (({0, 1} : Finset ℝ) : Set ℝ) = {0, 1} by ext; simp]
    exact realBernoulliMeasure_compl_zero_one p
  exact exists_det_eq_zero_exp_tail (realBernoulliMeasure p) hlt hsupp

end BernoulliSmallestSingularTail

/-! ### 2. Unified 1D and all-dimension Activated Random Walk phase transitions -/

section ARWPhaseTransitionSummary

/-- **Unified one-dimensional ARW phase transition**: for every positive sleep rate `lam > 0`,
`0 < lam / (1 + lam) ≤ arwCriticalDensity 1 lam ≤ 1`, every i.i.d. Bernoulli initial law of density
`p < lam / (1 + lam)` fixates locally almost surely, and every ergodic initial law of density
`ζ > arwCriticalDensity 1 lam` stays active almost surely and fails to fixate locally almost
surely. -/
theorem arw_oneDim_phase_transition_bounds {lam : ℝ} (hlam : 0 < lam) :
    0 < lam / (1 + lam) ∧
      lam / (1 + lam) ≤ arwCriticalDensity 1 lam ∧
      arwCriticalDensity 1 lam ≤ 1 ∧
      (∀ {p : unitInterval}, (p : ℝ) < lam / (1 + lam) →
        ∀ᵐ q ∂(bernoulliLatticeLaw 1 p).prod (arwStackMeasure (latticeNeighbors 1) lam),
          FixatesLocally 1 q.1 q.2) ∧
      (∀ {ν : Measure ((Fin 1 → ℤ) → ℕ)} {ζ : ℝ},
        IsErgodicInitialLawOfDensity 1 ν ζ → arwCriticalDensity 1 lam < ζ →
          (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors 1) lam), StaysActive 1 q.1 q.2) ∧
          (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors 1) lam), ¬ FixatesLocally 1 q.1 q.2)) :=
  ⟨div_pos hlam (by linarith), le_arwCriticalDensity_one hlam,
    arw_criticalDensity_le_one_all_dim 1 lam,
    fun hp ↦ fixatesLocally_ae_bernoulli_dim_one hlam hp,
    fun hν hζ ↦
      have hact := arw_supercritical_staysActive_all_dim 1 lam hν hζ
      ⟨hact, hact.mono fun q ha hf ↦ not_staysActive_and_fixatesLocally q.1 q.2 ⟨ha, hf⟩⟩⟩

/-- **Unified all-dimension supercritical ARW phase**: for every dimension `d ≥ 1` (`[NeZero d]`)
and every sleep rate `lam : ℝ`, `0 ≤ arwCriticalDensity d lam ≤ 1`, and every `ℤ^d`-ergodic initial
law of density `ζ > arwCriticalDensity d lam` stays active almost surely and fails to fixate locally
almost surely. -/
theorem arw_allDim_supercritical_phase (d : ℕ) [NeZero d] (lam : ℝ) :
    0 ≤ arwCriticalDensity d lam ∧
      arwCriticalDensity d lam ≤ 1 ∧
      ∀ {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ},
        IsErgodicInitialLawOfDensity d ν ζ → arwCriticalDensity d lam < ζ →
          (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2) ∧
          (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) :=
  ⟨arwCriticalDensity_nonneg d lam, arw_criticalDensity_le_one_all_dim d lam, fun hν hζ ↦
    have hact := arw_supercritical_staysActive_all_dim d lam hν hζ
    ⟨hact, hact.mono fun q ha hf ↦ not_staysActive_and_fixatesLocally q.1 q.2 ⟨ha, hf⟩⟩⟩

end ARWPhaseTransitionSummary

/-! ### 3. Joint non-degenerate positive and negative witnesses -/

section JointWitnesses

/-- **Joint positive witness**: simultaneously witnesses the exponential smallest-singular-value
tail for fair `{0, 1}`-Bernoulli matrices, the strict 1D ARW critical-density window
`1 / 2 ≤ arwCriticalDensity 1 1 ≤ 1` with subcritical local fixation at density `1 / 4`, and
supercritical sustained activity in dimension `3`. -/
private theorem exists_singularityARWCore_joint_witness :
    (∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ t ≥ 0,
        (iidMatrixMeasure n (realBernoulliMeasure (1 / 2))).real
          {ω | (iidMatrixVar n ω).smallestSingularValue ≤ t / Real.sqrt n} ≤
            C * t + Real.exp (-c * (n : ℝ))) ∧
      ((1 / 2 : ℝ) ≤ arwCriticalDensity 1 1 ∧ arwCriticalDensity 1 1 ≤ 1) ∧
      (∀ᵐ q ∂(bernoulliLatticeLaw 1 ⟨1 / 4, by norm_num⟩).prod
          (arwStackMeasure (latticeNeighbors 1) 1), FixatesLocally 1 q.1 q.2) ∧
      (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 3 → ℤ ↦ (2 : ℕ))).prod
          (arwStackMeasure (latticeNeighbors 3) 1), StaysActive 3 q.1 q.2) := by
  have : IsProbabilityMeasure (realBernoulliMeasure (1 / 2)) :=
    isProbabilityMeasure_realBernoulliMeasure (by norm_num) (by norm_num)
  obtain ⟨c, C, N, hc, hC, hN, htail⟩ :=
    exists_smallestSingularValue_exp_tail_realBernoulliMeasure (p := 1 / 2)
      (by norm_num) (by norm_num)
  have h1d := arw_oneDim_phase_transition_bounds (lam := 1) zero_lt_one
  have h3d := arw_allDim_supercritical_phase 3 1
  refine ⟨⟨c, C, N, hc, hC, hN, fun n hn t ht ↦
      htail (iidMatrixMeasure n (realBernoulliMeasure (1 / 2))) hn
        (isIIDMatrix_iidMatrixMeasure n (realBernoulliMeasure (1 / 2))) ht⟩,
    ⟨by have h := h1d.2.1; norm_num at h; exact h, h1d.2.2.1⟩,
    h1d.2.2.2.1 (p := ⟨1 / 4, by norm_num⟩) (by norm_num),
    (h3d.2.2 (isErgodicInitialLawOfDensity_dirac_const 3 2)
      (lt_of_le_of_lt h3d.2.1 (by norm_num))).1⟩

/-- **Joint negative / boundary witness**: the degenerate law `Measure.dirac 0` satisfies
`maxPointMass = 1` and fails exponential singularity decay (probability `1` of `det = 0` for all
`n ≥ 1`), while supercritical density `2` on `ℤ` fails local fixation almost surely. -/
private theorem not_singularityARWCore_degenerate_witness :
    maxPointMass (Measure.dirac (0 : ℝ)) = 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        (iidMatrixMeasure n (Measure.dirac (0 : ℝ))).real
          {ω | (iidMatrixVar n ω).det = 0} = 1) ∧
      ¬ (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 1 → ℤ ↦ (2 : ℕ))).prod
          (arwStackMeasure (latticeNeighbors 1) 1), FixatesLocally 1 q.1 q.2) := by
  have hact := arw_supercritical_staysActive_all_dim 1 1
    (isErgodicInitialLawOfDensity_dirac_const 1 2)
    (lt_of_le_of_lt (arw_criticalDensity_le_one_all_dim 1 1) (by norm_num))
  exact ⟨not_smallestSingularTail_dirac.1, not_smallestSingularTail_dirac.2.1,
    (staysActive_ae_iff_not_fixatesLocally_ae
      (isErgodicLatticeShift_dirac_const 1 (2 : ℕ)) 1).mp hact⟩

end JointWitnesses

end PaperLib.ProbabilityTheory
