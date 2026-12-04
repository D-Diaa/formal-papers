/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.ActivityCriterion

import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.PoissonComparison
import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.SupercriticalDensity
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Threshold Sharpness and Universality for Activated Random Walk on `ℤ^d`

This module formalizes the Rolla–Sidoravicius–Zindy universality and threshold-sharpness theory
for the absorbing-state phase transition of Activated Random Walk (ARW) on `ℤ^d` (`d ≥ 1`,
`[NeZero d]`) at positive sleep rate `lam > 0`, combining:
- one published `megatheorem` pillar (`rolla_sidoravicius_zindy_criticalDensity_bounds`),
- unconditional proofs under standard Lean axioms of universal subcritical local fixation below
  `arwCriticalDensity d lam` (discharged via `PoissonComparison`) and supercritical sustained
  activity and non-fixation above `arwCriticalDensity d lam` in every dimension `d ≥ 1` (discharged
  via `SupercriticalDensity`),
- unconditional off-criticality equivalences and unique-threshold characterizations proved under
  standard Lean axioms, and
- unconditional base-case and hypothesis-sharpness theorems proved under standard Lean axioms.

## Main results

All public declarations live in `namespace PaperLib.ProbabilityTheory`:

- **Published `megatheorem` pillar (`d ≥ 1`, `lam > 0`)**:
  - `rolla_sidoravicius_zindy_criticalDensity_bounds`: `0 < arwCriticalDensity d lam` and
    `arwCriticalDensity d lam ≤ 1` for every dimension `d ≥ 1` and sleep rate `lam > 0`.
- **Unconditional subcritical fixation & supercritical activity (`d ≥ 1`, `lam > 0`, standard Lean
  axioms)**:
  - `rolla_sidoravicius_zindy_subcritical_fixatesLocally`: every `ℤ^d`-ergodic initial law `ν` of
    density `ζ < arwCriticalDensity d lam` fixates locally almost surely under
    `ν.prod (arwStackMeasure (latticeNeighbors d) lam)`.
  - `rolla_sidoravicius_zindy_supercritical_staysActive`: every `ℤ^d`-ergodic initial law `ν` of
    density `ζ > arwCriticalDensity d lam` stays active almost surely under
    `ν.prod (arwStackMeasure (latticeNeighbors d) lam)`.
  - `rolla_sidoravicius_zindy_supercritical_not_fixatesLocally`: supercritical ergodic initial
    laws satisfy `¬ FixatesLocally d q.1 q.2` almost surely.
- **Unconditional threshold characterizations (`d ≥ 1`, `lam > 0`, standard Lean axioms)**:
  - `staysActive_ae_iff_arwCriticalDensity_lt_of_ne` and
    `fixatesLocally_ae_iff_lt_arwCriticalDensity_of_ne`: exact off-criticality equivalences for
    `ζ ≠ arwCriticalDensity d lam`.
  - `eq_arwCriticalDensity_of_ergodic_dichotomy` and `existsUnique_arwThresholdDensity`:
    `arwCriticalDensity d lam` is the unique real threshold separating subcritical almost-sure
    local fixation from supercritical almost-sure failure of local fixation across ergodic laws.
- **Unmarked base cases & hypothesis-sharpness witnesses under standard Lean axioms**:
  - `arwCriticalDensity_dim_le_two_bounds`: unconditional bounds
    `0 ≤ arwCriticalDensity d lam ∧ arwCriticalDensity d lam ≤ 1` for `1 ≤ d ≤ 2` and `lam : ℝ`.
  - `arwCriticalDensity_eq_zero_of_nonpos` and `staysActive_ae_of_nonpos_sleep_of_pos_density`:
    for `1 ≤ d ≤ 2` and `lam ≤ 0`, `arwCriticalDensity d lam = 0` and every positive-density
    ergodic law stays active almost surely, showing `0 < lam` cannot be dropped in
    `0 < arwCriticalDensity d lam`.
  - `exists_shiftInvariant_nonErgodic_mixed_fixation` and
    `exists_shiftInvariant_nonErgodic_mixed_fixation_of_pos_lt_three`: explicit shift-invariant
    non-ergodic convex combinations failing both almost-sure fixation and almost-sure
    non-fixation, showing ergodicity (`IsErgodicLatticeShift`) cannot be dropped.

## References

- L. T. Rolla, V. Sidoravicius, and O. Zindy (2019), "Universality and Sharpness in Activated
  Random Walks", *Annales Henri Poincaré* 20(6), 1823–1835, DOI: `10.1007/s00023-019-00797-0`,
  Theorem 1.
- A. Stauffer and L. Taggi (2018), "Critical density of activated random walks on transitive
  graphs", *The Annals of Probability* 46(4), 2190–2220, DOI: `10.1214/17-AOP1224`, Theorem 1.1.
- L. T. Rolla and V. Sidoravicius (2012), "Absorbing-state phase transition for driven-dissipative
  stochastic dynamics on `ℤ`", *Inventiones Mathematicae* 188(1), 127–150,
  DOI: `10.1007/s00222-011-0344-5`, Theorem 1 (published online 2011).
- V. Sidoravicius and A. Teixeira (2017), "Absorbing-state transition for Stochastic Sandpiles and
  Activated Random Walks", *Electronic Journal of Probability* 22, paper no. 33, 1–35,
  DOI: `10.1214/17-EJP50`, Theorem 1.1.
- L. T. Rolla (2020), "Activated Random Walks on `ℤ^d`", *Probability Surveys* 17, 478–544,
  DOI: `10.1214/19-PS339`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

private lemma not_ae_and_ae_not {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → Prop} (h₁ : ∀ᵐ q ∂P, A q) (h₂ : ∀ᵐ q ∂P, ¬ A q) :
    False := by
  have hbot : ∀ᵐ _ ∂P, False := (h₁.and h₂).mono fun _ h ↦ h.2 h.1
  simp [ae_iff] at hbot

/-! ### 1. Rolla–Sidoravicius–Zindy threshold sharpness and critical-density bounds -/

/-- **Non-triviality and universal upper bound of the ARW critical density on `ℤ^d`**
(L. T. Rolla, V. Sidoravicius, and O. Zindy (2019), "Universality and Sharpness in Activated
Random Walks", *Annales Henri Poincaré* 20(6), 1823–1835, DOI: `10.1007/s00023-019-00797-0`,
Theorem 1; A. Stauffer and L. Taggi (2018), "Critical density of activated random walks on
transitive graphs", *The Annals of Probability* 46(4), 2190–2220, DOI: `10.1214/17-AOP1224`,
Theorem 1.1; L. T. Rolla and V. Sidoravicius (2012), "Absorbing-state phase transition for
driven-dissipative stochastic dynamics on `ℤ`", *Inventiones Mathematicae* 188(1), 127–150,
DOI: `10.1007/s00222-011-0344-5`, Theorem 1; V. Sidoravicius and A. Teixeira (2017),
"Absorbing-state transition for Stochastic Sandpiles and Activated Random Walks", *Electronic
Journal of Probability* 22, paper no. 33, 1–35, DOI: `10.1214/17-EJP50`, Theorem 1.1): in every
dimension `d ≥ 1` and at every positive sleep rate `lam > 0`, the critical density
`arwCriticalDensity d lam` satisfies `0 < arwCriticalDensity d lam` and
`arwCriticalDensity d lam ≤ 1`. -/
megatheorem rolla_sidoravicius_zindy_criticalDensity_bounds (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) :
    0 < arwCriticalDensity d lam ∧ arwCriticalDensity d lam ≤ 1

/-- **Universal subcritical local fixation for Activated Random Walk on `ℤ^d`**
(proved unconditionally under standard Lean axioms via symmetric synchronous capacity-excess
Poisson comparison; L. T. Rolla, V. Sidoravicius, and O. Zindy (2019), "Universality and Sharpness
in Activated Random Walks", *Annales Henri Poincaré* 20(6), 1823–1835,
DOI: `10.1007/s00023-019-00797-0`, Theorem 1): in every dimension `d ≥ 1` and at every positive
sleep rate `lam > 0`, every `ℤ^d`-ergodic initial law `ν` of finite mean density
`ζ < arwCriticalDensity d lam` fixates locally almost surely under the joint product measure
`ν.prod (arwStackMeasure (latticeNeighbors d) lam)`. -/
theorem rolla_sidoravicius_zindy_subcritical_fixatesLocally (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : ζ < arwCriticalDensity d lam) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2 := by
  have _ := hlam
  exact fixatesLocally_ae_of_lt_arwCriticalDensity_all_dim d lam hν hζ

/-- **Universal supercritical sustained activity for Activated Random Walk on `ℤ^d`**
(proved unconditionally under standard Lean axioms via 1-hole-per-site freezing dynamics and
independent-walk second-moment coupling; cf. L. T. Rolla, V. Sidoravicius, and O. Zindy (2019),
"Universality and Sharpness in Activated Random Walks", *Annales Henri Poincaré* 20(6), 1823–1835,
DOI: `10.1007/s00023-019-00797-0`, Theorem 1): in every dimension `d ≥ 1` and at every positive
sleep rate `lam > 0`, every `ℤ^d`-ergodic initial law `ν` of finite mean density
`ζ > arwCriticalDensity d lam` stays active almost surely under the joint product measure
`ν.prod (arwStackMeasure (latticeNeighbors d) lam)`. -/
theorem rolla_sidoravicius_zindy_supercritical_staysActive (d : ℕ) [NeZero d]
    {lam : ℝ} (_hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : arwCriticalDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  staysActive_ae_of_arwCriticalDensity_lt_all_dim d lam hν hζ

/-! ### 2. Supercritical non-fixation and unique-threshold corollaries -/

section ThresholdCorollaries

/-- For `d ≥ 1` and `lam > 0`, every `ℤ^d`-ergodic initial law `ν` of supercritical density
`ζ > arwCriticalDensity d lam` fails to fixate locally almost surely (proved under standard Lean
axioms). -/
theorem rolla_sidoravicius_zindy_supercritical_not_fixatesLocally (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : arwCriticalDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2 :=
  (rolla_sidoravicius_zindy_supercritical_staysActive d hlam hν hζ).mono fun q hact hfix ↦
    not_staysActive_and_fixatesLocally q.1 q.2 ⟨hact, hfix⟩

/-- Off-criticality characterization of sustained activity (`ζ ≠ arwCriticalDensity d lam`, proved
under standard Lean axioms): an ergodic initial law of density `ζ` stays active almost surely if
and only if `arwCriticalDensity d lam < ζ`. -/
theorem staysActive_ae_iff_arwCriticalDensity_lt_of_ne (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hne : ζ ≠ arwCriticalDensity d lam) :
    (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2) ↔
      arwCriticalDensity d lam < ζ := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  refine ⟨fun hact ↦ ?_, rolla_sidoravicius_zindy_supercritical_staysActive d hlam hν⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact False.elim (not_ae_and_ae_not
      (rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν hlt)
      (hact.mono fun q ha hf ↦ not_staysActive_and_fixatesLocally q.1 q.2 ⟨ha, hf⟩))
  · exact hgt

/-- Off-criticality characterization of local fixation (`ζ ≠ arwCriticalDensity d lam`, proved
under standard Lean axioms): an ergodic initial law of density `ζ` fixates locally almost surely
if and only if `ζ < arwCriticalDensity d lam`. -/
theorem fixatesLocally_ae_iff_lt_arwCriticalDensity_of_ne (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hne : ζ ≠ arwCriticalDensity d lam) :
    (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ↔
      ζ < arwCriticalDensity d lam := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  refine ⟨fun hfix ↦ ?_, rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exact False.elim (not_ae_and_ae_not hfix
      (rolla_sidoravicius_zindy_supercritical_not_fixatesLocally d hlam hν hgt))

/-- **Uniqueness of the universal ARW critical density** (proved under standard Lean axioms): if
`c : ℝ` separates almost-sure local fixation below `c` from almost-sure failure of local fixation
above `c` across all `ℤ^d`-ergodic initial laws of finite density (`d ≥ 1`, `lam > 0`), then
`c = arwCriticalDensity d lam`. -/
theorem eq_arwCriticalDensity_of_ergodic_dichotomy (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    {c : ℝ}
    (hsub : ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
      ζ < c → ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2)
    (hsup : ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
      c < ζ →
        ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) :
    c = arwCriticalDensity d lam := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have hnn : 0 ≤ arwCriticalDensity d lam := arwCriticalDensity_nonneg d lam
  rcases lt_trichotomy c (arwCriticalDensity d lam) with hlt | heq | hgt
  · rcases lt_or_ge c 0 with hc_neg | hc_nn
    · have h0 : IsErgodicInitialLawOfDensity d (Measure.dirac (fun _ : Fin d → ℤ ↦ (0 : ℕ))) 0 := by
        simpa using isErgodicInitialLawOfDensity_dirac_const d 0
      exact False.elim (not_ae_and_ae_not (fixatesLocally_ae_of_density_zero h0 lam)
        (hsup _ 0 h0 hc_neg))
    · let ζ := (c + arwCriticalDensity d lam) / 2
      have hζ_nonneg : 0 ≤ ζ := by dsimp only [ζ]; linarith
      have hc_lt : c < ζ := by dsimp only [ζ]; linarith
      have hζ_lt : ζ < arwCriticalDensity d lam := by dsimp only [ζ]; linarith
      obtain ⟨ν, hν⟩ := exists_isErgodicInitialLawOfDensity_of_nonneg d hζ_nonneg
      have _ := hν.1.isProbabilityMeasure
      exact False.elim (not_ae_and_ae_not
        (rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν hζ_lt)
        (hsup ν ζ hν hc_lt))
  · exact heq
  · let ζ := (arwCriticalDensity d lam + c) / 2
    have hζ_nonneg : 0 ≤ ζ := by dsimp only [ζ]; linarith
    have hcrit_lt : arwCriticalDensity d lam < ζ := by dsimp only [ζ]; linarith
    have hζ_lt_c : ζ < c := by dsimp only [ζ]; linarith
    obtain ⟨ν, hν⟩ := exists_isErgodicInitialLawOfDensity_of_nonneg d hζ_nonneg
    have _ := hν.1.isProbabilityMeasure
    exact False.elim (not_ae_and_ae_not
      (hsub ν ζ hν hζ_lt_c)
      (rolla_sidoravicius_zindy_supercritical_not_fixatesLocally d hlam hν hcrit_lt))

/-- **Existence and uniqueness of the universal ARW threshold density** (`d ≥ 1`, `lam > 0`,
proved under standard Lean axioms): `arwCriticalDensity d lam` is the unique real number `ζ_c`
(`0 ≤ ζ_c`) such that every `ℤ^d`-ergodic initial law of density `ζ < ζ_c` fixates locally almost
surely while every `ℤ^d`-ergodic initial law of density `ζ > ζ_c` fails to fixate locally almost
surely. -/
theorem existsUnique_arwThresholdDensity (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    ∃! ζ_c : ℝ, 0 ≤ ζ_c ∧
      ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
        (ζ < ζ_c →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ∧
        (ζ_c < ζ →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) := by
  refine ⟨arwCriticalDensity d lam,
    ⟨arwCriticalDensity_nonneg d lam, fun ν ζ hν ↦
      ⟨rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν,
        rolla_sidoravicius_zindy_supercritical_not_fixatesLocally d hlam hν⟩⟩, ?_⟩
  rintro c ⟨_, hc⟩
  exact eq_arwCriticalDensity_of_ergodic_dichotomy d hlam
    (fun ν ζ hν hlt ↦ (hc ν ζ hν).1 hlt)
    (fun ν ζ hν hgt ↦ (hc ν ζ hν).2 hgt)

end ThresholdCorollaries

/-! ### 3. Unconditional base cases and hypothesis-sharpness witnesses (standard Lean axioms) -/

section BaseCaseAndSharpness

/-- **Unconditional critical-density bounds in dimensions `1 ≤ d ≤ 2`** (proved under standard
Lean axioms): for every `lam : ℝ`, `0 ≤ arwCriticalDensity d lam` and
`arwCriticalDensity d lam ≤ 1`. -/
theorem arwCriticalDensity_dim_le_two_bounds {d : ℕ} [NeZero d] (hd : d ≤ 2) (lam : ℝ) :
    0 ≤ arwCriticalDensity d lam ∧ arwCriticalDensity d lam ≤ 1 :=
  ⟨arwCriticalDensity_nonneg d lam, arwCriticalDensity_le_one hd lam⟩

private lemma sleepSuccessProb_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    sleepSuccessProb lam = 1 :=
  Subtype.ext (by
    change 1 / (1 + max lam 0) = (1 : ℝ)
    rw [max_eq_right hlam]
    norm_num)

private lemma ae_sleep_eq_zero_of_nonpos (d : ℕ) [NeZero d] {lam : ℝ} (hlam : lam ≤ 0)
    (x : Fin d → ℤ) (k : ℕ) :
    ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam, ω.sleep x k = 0 := by
  have hm : Measurable (fun ω : ARWStack (Fin d → ℤ) ↦ ω.sleep x k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_sleep)
  have hset : {ω : ARWStack (Fin d → ℤ) | ¬ ω.sleep x k = 0} =
      (fun ω ↦ ω.sleep x k) ⁻¹' ({0} : Set ℕ)ᶜ := by
    ext ω; simp
  rw [ae_iff, hset, ← Measure.map_apply hm (measurableSet_singleton (0 : ℕ)).compl,
    map_sleep_eval_arwStackMeasure (latticeNeighbors_nonempty d) lam x k,
    sleepSuccessProb_of_nonpos hlam, TauCeti.Probability.geometricMeasure_one]
  simp

private lemma totalSleepingCount_eq_zero_of_forall_sleep_zero {V : Type*} [DecidableEq V]
    (Λ : Finset V) (η₀ : V → ℕ) {ω : ARWStack V} (h0 : ∀ x ∈ Λ, ∀ k : ℕ, ω.sleep x k = 0) :
    totalSleepingCount Λ η₀ ω = 0 := by
  rw [totalSleepingCount_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hind0 : sleepInd ω.sleep x (moveOdometer Λ η₀ ω x) = 0 := by
    have hne1 : sleepInd ω.sleep x (moveOdometer Λ η₀ ω x) ≠ 1 := fun h1 ↦ by
      rw [sleepInd_eq_one_iff, h0 x hx (moveOdometer Λ η₀ ω x)] at h1
      exact Nat.lt_irrefl 0 h1
    have hle1 := sleepInd_le_one ω.sleep x (moveOdometer Λ η₀ ω x)
    omega
  have hsf := sleepField_le_sleepInd Λ η₀ ω x
  omega

/-- **Hypothesis-sharpness witness for `0 < lam`** (proved under standard Lean axioms): when
`1 ≤ d ≤ 2` and `lam ≤ 0`, sleep instructions never occur almost surely and
`arwCriticalDensity d lam = 0`, showing that `0 < lam` cannot be omitted from the strict
positivity bound `0 < arwCriticalDensity d lam`. -/
theorem arwCriticalDensity_eq_zero_of_nonpos {d : ℕ} [NeZero d] (hd : d ≤ 2)
    {lam : ℝ} (hlam : lam ≤ 0) :
    arwCriticalDensity d lam = 0 := by
  have hall (N : ℕ) : ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam,
      ∀ x ∈ latticeBox d N, ∀ k : ℕ, ω.sleep x k = 0 :=
    (ae_ball_iff (latticeBox d N).countable_toSet).mpr fun x _ ↦
      ae_all_iff.mpr fun k ↦ ae_sleep_eq_zero_of_nonpos d hlam x k
  have hle_pos : ∀ ρ : ℝ, 0 < ρ → arwCriticalDensity d lam ≤ ρ := fun ρ hρ ↦ by
    refine arwCriticalDensity_le_of_sleeping_density_lt hd lam hρ.le (b := fun _ ↦ 0)
      tendsto_const_nhds (Eventually.of_forall fun N η₀ ↦ ?_)
    have hcard_pos : (0 : ℝ) < ((latticeBox d N).card : ℝ) :=
      Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos
    have hρc_pos : 0 < ρ * ((latticeBox d N).card : ℝ) := mul_pos hρ hcard_pos
    have hzero_meas : arwStackMeasure (latticeNeighbors d) lam
        {ω | ρ * ((latticeBox d N).card : ℝ) ≤
          (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      refine (hall N).mono fun ω hω hge ↦ ?_
      change ρ * ((latticeBox d N).card : ℝ) ≤
          (totalSleepingCount (latticeBox d N) η₀ ω : ℝ) at hge
      rw [totalSleepingCount_eq_zero_of_forall_sleep_zero (latticeBox d N) η₀ hω,
        Nat.cast_zero] at hge
      linarith
    rw [measureReal_def, hzero_meas, ENNReal.toReal_zero]
  refine le_antisymm ?_ (arwCriticalDensity_nonneg d lam)
  by_contra hgt
  push Not at hgt
  have hmid := hle_pos (arwCriticalDensity d lam / 2) (half_pos hgt)
  linarith

/-- At nonpositive sleep rate `lam ≤ 0` in dimensions `1 ≤ d ≤ 2`, every `ℤ^d`-ergodic initial
law of strictly positive density `ζ > 0` stays active almost surely. -/
theorem staysActive_ae_of_nonpos_sleep_of_pos_density {d : ℕ} [NeZero d] (hd : d ≤ 2)
    {lam : ℝ} (hlam : lam ≤ 0) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : 0 < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  staysActive_ae_of_arwCriticalDensity_lt_dim hd lam hν
    (by rwa [arwCriticalDensity_eq_zero_of_nonpos hd hlam])

private noncomputable def mixedConstDirac (d k : ℕ) (p : ℝ) : Measure ((Fin d → ℤ) → ℕ) :=
  ENNReal.ofReal (1 - p) • Measure.dirac (fun _ : Fin d → ℤ ↦ 0) +
    ENNReal.ofReal p • Measure.dirac (fun _ : Fin d → ℤ ↦ k)

private lemma mixedConstDirac_props {d k : ℕ} [NeZero d] (hd : d ≤ 2) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (lam : ℝ) :
    let ν := mixedConstDirac d k p
    IsProbabilityMeasure ν ∧
      IsLatticeShiftInvariant d ν ∧
      Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ν ∧
      (∫ η, (η 0 : ℝ) ∂ν) = p * (k : ℝ) ∧
      ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ∧
      ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) := by
  let ν₀ : Measure ((Fin d → ℤ) → ℕ) := Measure.dirac (fun _ ↦ 0)
  let νk : Measure ((Fin d → ℤ) → ℕ) := Measure.dirac (fun _ ↦ k)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (1 - p)
  let ck : ℝ≥0∞ := ENNReal.ofReal p
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have hc₀_ne0 : c₀ ≠ 0 := ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1) |>.ne'
  have hck_ne0 : ck ≠ 0 := ENNReal.ofReal_pos.mpr hp0 |>.ne'
  have hc₀_lt : c₀ < ⊤ := ENNReal.ofReal_lt_top
  have hck_lt : ck < ⊤ := ENNReal.ofReal_lt_top
  have hprob : IsProbabilityMeasure (mixedConstDirac d k p) := ⟨by
    simp only [mixedConstDirac, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1.le) hp0.le]
    norm_num⟩
  have hshift : IsLatticeShiftInvariant d (mixedConstDirac d k p) := fun h ↦
    ⟨measurable_latticeShift h, Measure.ext fun s hs ↦ by
      have h0_pre :=
        ((isErgodicLatticeShift_dirac_const d 0).isLatticeShiftInvariant h).measure_preimage
          hs.nullMeasurableSet
      have hk_pre :=
        ((isErgodicLatticeShift_dirac_const d k).isLatticeShiftInvariant h).measure_preimage
          hs.nullMeasurableSet
      change (c₀ • ν₀ + ck • νk).map (latticeShift h) s = (c₀ • ν₀ + ck • νk) s
      rw [Measure.map_apply (measurable_latticeShift h) hs, add_apply, smul_apply, smul_apply,
        h0_pre, hk_pre, add_apply, smul_apply, smul_apply]⟩
  let eval0 : ((Fin d → ℤ) → ℕ) → ℝ := fun η ↦ (η 0 : ℝ)
  have heval_meas : StronglyMeasurable eval0 :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_pi_apply (0 : Fin d → ℤ)) |>.stronglyMeasurable
  have hint0 : Integrable eval0 (c₀ • ν₀) :=
    (integrable_smul_measure hc₀_ne0 hc₀_lt.ne).mpr (integrable_dirac (by simp [eval0]))
  have hintk : Integrable eval0 (ck • νk) :=
    (integrable_smul_measure hck_ne0 hck_lt.ne).mpr (integrable_dirac (by simp [eval0]))
  have hint : Integrable eval0 (mixedConstDirac d k p) :=
    integrable_add_measure.mpr ⟨hint0, hintk⟩
  have hint_eq : (∫ η, eval0 η ∂mixedConstDirac d k p) = p * (k : ℝ) := by
    change ∫ η, eval0 η ∂(c₀ • ν₀ + ck • νk) = p * (k : ℝ)
    rw [integral_add_measure hint0 hintk, integral_smul_measure, integral_smul_measure,
      integral_dirac' eval0 _ heval_meas, integral_dirac' eval0 _ heval_meas]
    simp only [eval0, c₀, ck, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le),
      ENNReal.toReal_ofReal hp0.le, smul_eq_mul, Nat.cast_zero, mul_zero, zero_add]
  have _ : IsFiniteMeasure (c₀ • ν₀) := ⟨by
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact hc₀_lt⟩
  have _ : IsFiniteMeasure (ck • νk) := ⟨by
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact hck_lt⟩
  have hprod_eq : (mixedConstDirac d k p).prod μ = c₀ • (ν₀.prod μ) + ck • (νk.prod μ) := by
    change (c₀ • ν₀ + ck • νk).prod μ = _
    rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]
  have hfix0 : ∀ᵐ q ∂ν₀.prod μ, FixatesLocally d q.1 q.2 :=
    fixatesLocally_ae_of_density_zero
      (by simpa using isErgodicInitialLawOfDensity_dirac_const d 0) lam
  have hnfix_k : ∀ᵐ q ∂νk.prod μ, ¬ FixatesLocally d q.1 q.2 :=
    (staysActive_ae_of_gt_one hd lam (isErgodicInitialLawOfDensity_dirac_const d k)
      (by exact_mod_cast hk)).mono fun q ha hf ↦
        not_staysActive_and_fixatesLocally q.1 q.2 ⟨ha, hf⟩
  have hae_smul {M : Measure (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ))} {c : ℝ≥0∞}
      (hc : c ≠ 0) {A : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) → Prop} :
      (∀ᵐ q ∂c • M, A q) ↔ ∀ᵐ q ∂M, A q := by
    rw [ae_iff, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  have hnot_fix : ¬ (∀ᵐ q ∂(mixedConstDirac d k p).prod μ, FixatesLocally d q.1 q.2) := by
    rw [hprod_eq, ae_add_measure_iff, hae_smul hc₀_ne0, hae_smul hck_ne0]
    exact fun ⟨_, hk_fix⟩ ↦ not_ae_and_ae_not hk_fix hnfix_k
  have hnot_nfix : ¬ (∀ᵐ q ∂(mixedConstDirac d k p).prod μ, ¬ FixatesLocally d q.1 q.2) := by
    rw [hprod_eq, ae_add_measure_iff, hae_smul hc₀_ne0, hae_smul hck_ne0]
    exact fun ⟨h0_nfix, _⟩ ↦ not_ae_and_ae_not hfix0 h0_nfix
  exact ⟨hprob, hshift, hint, hint_eq, hnot_fix, hnot_nfix⟩

/-- **Hypothesis-sharpness witness for ergodicity (`IsErgodicLatticeShift`)** (proved under
standard Lean axioms): on `ℤ^2` at sleep rate `lam = 1`, the `ℤ^2`-shift-invariant probability
measure `(1 / 2) • δ_0 + (1 / 2) • δ_2` of mean density `1` satisfies neither almost-sure local
fixation nor almost-sure failure of local fixation. -/
theorem exists_shiftInvariant_nonErgodic_mixed_fixation :
    ∃ ν : Measure ((Fin 2 → ℤ) → ℕ),
      IsProbabilityMeasure ν ∧
        IsLatticeShiftInvariant 2 ν ∧
        Integrable (fun η : (Fin 2 → ℤ) → ℕ ↦ (η 0 : ℝ)) ν ∧
        (∫ η, (η 0 : ℝ) ∂ν) = 1 ∧
        ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors 2) 1), FixatesLocally 2 q.1 q.2) ∧
        ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors 2) 1),
          ¬ FixatesLocally 2 q.1 q.2) := by
  have hp := mixedConstDirac_props (d := 2) (k := 2) (le_rfl) (le_rfl)
    (p := 1 / 2) (by norm_num) (by norm_num) 1
  refine ⟨mixedConstDirac 2 2 (1 / 2), hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  rw [hp.2.2.2.1]
  norm_num

/-- **Arbitrary-density non-ergodic sharpness witness** (proved under standard Lean axioms): in
dimensions `1 ≤ d ≤ 2`, for every `lam : ℝ` and every target density `ζ ∈ (0, 3)` (spanning both
strictly subcritical and strictly supercritical densities), there exists a `ℤ^d`-shift-invariant
probability measure `ν` of mean density `ζ` that violates both almost-sure local fixation and
almost-sure failure of local fixation. -/
theorem exists_shiftInvariant_nonErgodic_mixed_fixation_of_pos_lt_three
    {d : ℕ} [NeZero d] (hd : d ≤ 2) (lam : ℝ) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ3 : ζ < 3) :
    ∃ ν : Measure ((Fin d → ℤ) → ℕ),
      IsProbabilityMeasure ν ∧
        IsLatticeShiftInvariant d ν ∧
        Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ν ∧
        (∫ η, (η 0 : ℝ) ∂ν) = ζ ∧
        ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ∧
        ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
          ¬ FixatesLocally d q.1 q.2) := by
  have hp := mixedConstDirac_props (d := d) (k := 3) hd (by decide)
    (p := ζ / 3) (by linarith) (by linarith) lam
  refine ⟨mixedConstDirac d 3 (ζ / 3), hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  rw [hp.2.2.2.1]
  push_cast
  ring

end BaseCaseAndSharpness

end PaperLib.ProbabilityTheory
