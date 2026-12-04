/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.GameTheory.EndogenousSharingRule

import PaperLib.Optimization.GameTheory.SemicontinuousPayoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Endogenous Sharing Rule Examples and Sharpness Witnesses

This module constructs concrete two-player strategic-form game witnesses on $[0, 1]^2$ illustrating
the sharpness and non-vacuity of Simon and Zame's (1990) endogenous sharing rule framework under
standard Lean axioms:

- **Biased vs. symmetric tie-breaking games** (`PaperLib.GameTheory.biasedTieGame`,
  `PaperLib.GameTheory.symmetricTieRule`): a symmetric discontinuous game on $[0, 1]^2$ in which
  breaking ties at $(0, 0)$ with $(0, 0)$ yields no mixed-strategy Nash equilibrium
  (`PaperLib.GameTheory.not_exists_isNashEquilibrium_mixedExtension_biasedTieGame`), whereas
  breaking the tie with the symmetric limit payoff $(1/2, 1/2)$ yields a measurable sharing rule of
  `GameTheory.payoffCorrespondence biasedTieGame`
  (`PaperLib.GameTheory.isSharingRule_symmetricTieRule`) and a pure equilibrium at $(0, 0)$
  (`PaperLib.GameTheory.isMixedSharingRuleSolution_symmetricTieRule_diracZero`).
- **Existence corollary witness**
  (`PaperLib.GameTheory.exists_isMixedSharingRuleSolution_payoffCorrespondence_biasedTieGame`):
  direct instantiation of `GameTheory.exists_isMixedSharingRuleSolution_payoffCorrespondence` on
  `biasedTieGame`.

## Main definitions

- `PaperLib.GameTheory.biasedTieGame`: discontinuous symmetric tie-breaking payoff profile on
  $[0, 1]^2$.
- `PaperLib.GameTheory.symmetricTieRule`: endogenous sharing rule modifying `biasedTieGame` at
  $(0, 0)$ to $(1/2, 1/2)$.

## Main results

- `PaperLib.GameTheory.biasedTieGame_of_lt`, `PaperLib.GameTheory.biasedTieGame_of_gt`,
  `PaperLib.GameTheory.biasedTieGame_of_eq`, `PaperLib.GameTheory.abs_biasedTieGame_le`,
  `PaperLib.GameTheory.symmetricTieRule_of_eq_zero`,
  `PaperLib.GameTheory.symmetricTieRule_of_ne_zero`, `PaperLib.GameTheory.abs_symmetricTieRule_le`:
  pointwise evaluation and uniform bound laws for `biasedTieGame` and `symmetricTieRule`.
- `PaperLib.GameTheory.isSharingRule_biasedTieGame`,
  `PaperLib.GameTheory.isSharingRule_symmetricTieRule`: Borel measurability and fiberwise selection
  proofs for both rules.
- `PaperLib.GameTheory.not_exists_isNashEquilibrium_mixedExtension_biasedTieGame`: non-existence
  of mixed-strategy Nash equilibria under `biasedTieGame`.
- `PaperLib.GameTheory.isMixedSharingRuleSolution_symmetricTieRule_diracZero`: explicit mixed
  sharing-rule solution at the origin under `symmetricTieRule`.
- `PaperLib.GameTheory.exists_isMixedSharingRuleSolution_payoffCorrespondence_biasedTieGame`:
  non-vacuity witness for `GameTheory.exists_isMixedSharingRuleSolution_payoffCorrespondence`.

## References

* L. K. Simon and W. R. Zame, *Discontinuous Games and Endogenous Sharing Rules*, *Econometrica*
  **58** (1990), no. 4, 861--872.
* [P. Billingsley, *Convergence of probability measures*][billingsley1999], 2nd ed., John Wiley
  & Sons, Inc., New York, 1999, ISBN 0-471-19745-9, doi:10.1002/9780470316962, MR1700749.

## Tags

game theory, discontinuous game, endogenous sharing rule, Nash equilibrium
-/

public section

open Filter MeasureTheory Set Topology
open _root_.GameTheory

namespace PaperLib.GameTheory

section DefinitionsAndAPI

/-- Symmetric discontinuous tie-breaking game on $[0, 1]^2$: when $x_i < x_{1-i}$ player $i$
receives $\frac{3}{4}(1 - x_i)$ and player $1-i$ receives $\frac{1}{4}(1 - x_{1-i})$, while on the
diagonal $x_0 = x_1$ both receive $0$ (breaking the tie discontinuity at $(0, 0)$ in favor of
$(0, 0)$ rather than the symmetric limit $(1/2, 1/2)$). -/
noncomputable def biasedTieGame (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  let _ := Classical.propDecidable
  if (x i : ℝ) < (x (1 - i) : ℝ) then (3 / 4 : ℝ) * (1 - (x i : ℝ))
  else if (x (1 - i) : ℝ) < (x i : ℝ) then (1 - (x i : ℝ)) / 4
  else 0

/-- Definitional unfolding of `biasedTieGame`. -/
theorem biasedTieGame_def (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    biasedTieGame i x =
      let _ := Classical.propDecidable
      if (x i : ℝ) < (x (1 - i) : ℝ) then (3 / 4 : ℝ) * (1 - (x i : ℝ))
      else if (x (1 - i) : ℝ) < (x i : ℝ) then (1 - (x i : ℝ)) / 4
      else 0 := (rfl)

/-- On the strict lower region $x_i < x_{1-i}$, `biasedTieGame i x` equals
$\frac{3}{4}(1 - x_i)$. -/
theorem biasedTieGame_of_lt {i : Fin 2} {x : Fin 2 → Set.Icc (0 : ℝ) 1}
    (h : (x i : ℝ) < (x (1 - i) : ℝ)) :
    biasedTieGame i x = (3 / 4 : ℝ) * (1 - (x i : ℝ)) := by
  classical
  simp only [biasedTieGame_def, h, ↓reduceIte]

/-- On the strict upper region $x_{1-i} < x_i$, `biasedTieGame i x` equals
$\frac{1}{4}(1 - x_i)$. -/
theorem biasedTieGame_of_gt {i : Fin 2} {x : Fin 2 → Set.Icc (0 : ℝ) 1}
    (h : (x (1 - i) : ℝ) < (x i : ℝ)) :
    biasedTieGame i x = (1 - (x i : ℝ)) / 4 := by
  classical
  have hnot : ¬ (x i : ℝ) < (x (1 - i) : ℝ) := not_lt.mpr h.le
  simp only [biasedTieGame_def, hnot, h, ↓reduceIte]

/-- Along the diagonal $x_i = x_{1-i}$, `biasedTieGame i x` equals $0$. -/
theorem biasedTieGame_of_eq {i : Fin 2} {x : Fin 2 → Set.Icc (0 : ℝ) 1}
    (h : (x i : ℝ) = (x (1 - i) : ℝ)) :
    biasedTieGame i x = 0 := by
  classical
  simp only [biasedTieGame_def, h, lt_self_iff_false, ↓reduceIte]

/-- Uniform payoff bound $|u^{\mathrm{bias}}_i(x)| \le 1$ on $[0, 1]^2$. -/
theorem abs_biasedTieGame_le (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    |biasedTieGame i x| ≤ 1 := by
  classical
  simp only [biasedTieGame_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(x i).2.1, (x i).2.2]

/-- Endogenous symmetric sharing rule for `payoffCorrespondence biasedTieGame` modifying
`biasedTieGame` at the tie origin $(0, 0)$ to award the symmetric limit payoff $(1/2, 1/2)$. -/
noncomputable def symmetricTieRule (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  let _ := Classical.propDecidable
  if (x 0 : ℝ) = 0 ∧ (x 1 : ℝ) = 0 then (1 / 2 : ℝ) else biasedTieGame i x

/-- Definitional unfolding of `symmetricTieRule`. -/
theorem symmetricTieRule_def (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    symmetricTieRule i x =
      let _ := Classical.propDecidable
      if (x 0 : ℝ) = 0 ∧ (x 1 : ℝ) = 0 then (1 / 2 : ℝ) else biasedTieGame i x := (rfl)

/-- At the tie origin $(0, 0)$, `symmetricTieRule i x` awards $1 / 2$. -/
theorem symmetricTieRule_of_eq_zero (i : Fin 2) {x : Fin 2 → Set.Icc (0 : ℝ) 1}
    (h0 : (x 0 : ℝ) = 0) (h1 : (x 1 : ℝ) = 0) :
    symmetricTieRule i x = 1 / 2 := by
  classical
  simp only [symmetricTieRule_def, h0, h1, and_self, ↓reduceIte]

/-- Away from the tie origin $(0, 0)$, `symmetricTieRule i x` agrees with `biasedTieGame i x`. -/
theorem symmetricTieRule_of_ne_zero (i : Fin 2) {x : Fin 2 → Set.Icc (0 : ℝ) 1}
    (h : (x 0 : ℝ) ≠ 0 ∨ (x 1 : ℝ) ≠ 0) :
    symmetricTieRule i x = biasedTieGame i x := by
  classical
  have hne : ¬ ((x 0 : ℝ) = 0 ∧ (x 1 : ℝ) = 0) := fun ⟨h0, h1⟩ ↦ h.elim (· h0) (· h1)
  simp only [symmetricTieRule_def, hne, ↓reduceIte]

/-- Uniform payoff bound $|r^{\mathrm{sym}}_i(x)| \le 1$ on $[0, 1]^2$. -/
theorem abs_symmetricTieRule_le (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    |symmetricTieRule i x| ≤ 1 := by
  classical
  by_cases hx : (x 0 : ℝ) = 0 ∧ (x 1 : ℝ) = 0
  · rw [symmetricTieRule_of_eq_zero i hx.1 hx.2]; norm_num
  · rw [not_and_or] at hx
    rw [symmetricTieRule_of_ne_zero i hx]
    exact abs_biasedTieGame_le i x

end DefinitionsAndAPI

section SharingRules

private noncomputable def zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

private noncomputable def seqZero (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 : ℝ) / ((n : ℝ) + 2), by positivity, by rw [div_le_one (by positivity)]; linarith⟩

private lemma seqZero_pos (n : ℕ) : (0 : ℝ) < (seqZero n : ℝ) := by
  dsimp only [seqZero]; positivity

private lemma tendsto_seqZero_val :
    Tendsto (fun n : ℕ ↦ (seqZero n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_seqZero :
    Tendsto seqZero atTop (𝓝 zeroIcc) :=
  tendsto_subtype_rng.mpr tendsto_seqZero_val

/-- `biasedTieGame` is a Borel measurable sharing rule of `payoffCorrespondence biasedTieGame`. -/
theorem isSharingRule_biasedTieGame :
    IsSharingRule (payoffCorrespondence biasedTieGame) biasedTieGame := by
  classical
  rw [isSharingRule_iff]
  refine ⟨fun i ↦ ?_, fun x ↦ apply_mem_payoffCorrespondence biasedTieGame x⟩
  have hci : Continuous (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hco : Continuous (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x (1 - i) : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply (1 - i))
  have hf1 : Measurable (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (3 / 4 : ℝ) * (1 - (x i : ℝ))) :=
    measurable_const.mul (measurable_const.sub hci.measurable)
  have hf2 : Measurable (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (1 - (x i : ℝ)) / 4) :=
    (measurable_const.sub hci.measurable).div_const 4
  exact hf1.piecewise (isOpen_lt hci hco).measurableSet
    (hf2.piecewise (isOpen_lt hco hci).measurableSet measurable_const)

private lemma corner_mem_payoffCorrespondence_zero (k : Fin 2) :
    (fun i : Fin 2 ↦ if i = k then (3 / 4 : ℝ) else 1 / 4) ∈
      payoffCorrespondence biasedTieGame (fun _ ↦ zeroIcc) := by
  rw [mem_payoffCorrespondence_iff]
  refine subset_convexHull ℝ _ ?_
  let s : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1 := fun n j ↦ if j = k then zeroIcc else seqZero n
  have hs_tend : Tendsto s atTop (𝓝 fun _ ↦ zeroIcc) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hjk : j = k
    · simp [s, hjk]
    · simpa [s, hjk] using tendsto_seqZero
  have hne : 1 - k ≠ k := by fin_cases k <;> decide
  have hu_tend : Tendsto (fun n ↦ fun i ↦ biasedTieGame i (s n)) atTop
      (𝓝 fun i : Fin 2 ↦ if i = k then (3 / 4 : ℝ) else 1 / 4) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hik : i = k
    · subst hik
      have heq : (fun n ↦ biasedTieGame i (s n)) = fun _ ↦ (3 / 4 : ℝ) := by
        funext n
        have hlt : (s n i : ℝ) < (s n (1 - i) : ℝ) := by
          simpa [s, hne, zeroIcc] using seqZero_pos n
        rw [biasedTieGame_of_lt hlt]
        simp [s, zeroIcc]
      simp only [↓reduceIte]
      rw [heq]
      exact tendsto_const_nhds
    · have hi1 : 1 - i = k := by fin_cases k <;> fin_cases i <;> simp_all
      have heq : (fun n ↦ biasedTieGame i (s n)) = fun n ↦ (1 - (seqZero n : ℝ)) / 4 := by
        funext n
        have hgt : (s n (1 - i) : ℝ) < (s n i : ℝ) := by
          simpa [s, hi1, hik, zeroIcc] using seqZero_pos n
        rw [biasedTieGame_of_gt hgt]
        simp [s, hik]
      simp only [hik, ↓reduceIte]
      rw [heq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_seqZero_val).div_const 4
  exact ClusterPt.mono hu_tend.mapClusterPt
    (Filter.map_mono (m := fun x i ↦ biasedTieGame i x) hs_tend)

/-- `symmetricTieRule` is a Borel measurable sharing rule of
`payoffCorrespondence biasedTieGame`. -/
theorem isSharingRule_symmetricTieRule :
    IsSharingRule (payoffCorrespondence biasedTieGame) symmetricTieRule := by
  classical
  have hc0 : Continuous (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x 0 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 0)
  have hc1 : Continuous (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x 1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 1)
  have hmeas_diag :
      MeasurableSet {x : Fin 2 → Set.Icc (0 : ℝ) 1 | (x 0 : ℝ) = 0 ∧ (x 1 : ℝ) = 0} :=
    (isClosed_eq hc0 continuous_const).measurableSet.inter
      (isClosed_eq hc1 continuous_const).measurableSet
  rw [isSharingRule_iff]
  refine ⟨fun i ↦ measurable_const.piecewise hmeas_diag (isSharingRule_biasedTieGame.measurable i),
    fun x ↦ ?_⟩
  by_cases hx0 : (x 0 : ℝ) = 0 ∧ (x 1 : ℝ) = 0
  · have hx_eq : x = fun _ : Fin 2 ↦ zeroIcc := by
      ext j; fin_cases j
      · exact hx0.1
      · exact hx0.2
    subst hx_eq
    have hr_eq : (fun i ↦ symmetricTieRule i (fun _ ↦ zeroIcc)) =
        (1 / 2 : ℝ) • (fun i : Fin 2 ↦ if i = 0 then (3 / 4 : ℝ) else 1 / 4) +
        (1 / 2 : ℝ) • (fun i : Fin 2 ↦ if i = 1 then (3 / 4 : ℝ) else 1 / 4) := by
      ext i
      rw [symmetricTieRule_of_eq_zero i rfl rfl]
      fin_cases i <;> norm_num
    rw [hr_eq]
    exact (payoffCorrespondence_convex biasedTieGame _)
      (corner_mem_payoffCorrespondence_zero 0) (corner_mem_payoffCorrespondence_zero 1)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [not_and_or] at hx0
    have heq : (fun i ↦ symmetricTieRule i x) = fun i ↦ biasedTieGame i x :=
      funext fun i ↦ symmetricTieRule_of_ne_zero i hx0
    rw [heq]
    exact apply_mem_payoffCorrespondence biasedTieGame x

end SharingRules

section BiasedRuleNonexistence

private def oppEquiv2 (i : Fin 2) :
    opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i ≃ᵐ Set.Icc (0 : ℝ) 1 where
  toFun x_neg := x_neg ⟨1 - i, by fin_cases i <;> decide⟩
  invFun y _ := y
  left_inv x_neg := funext fun ⟨j, hji⟩ ↦ congrArg x_neg (Subtype.ext (by
    fin_cases i <;> fin_cases j <;> dsimp only at * <;> simp_all))
  right_inv _ := rfl
  measurable_toFun :=
    measurable_pi_apply (⟨1 - i, by fin_cases i <;> decide⟩ : {j : Fin 2 // j ≠ i})
  measurable_invFun := Measurable.of_eval fun _ ↦ measurable_id

private lemma measurePreserving_oppEquiv2 (i : Fin 2)
    (μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    MeasurePreserving (oppEquiv2 i)
      (opponentMixedMeasure i μ : Measure (opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i))
      (μ (1 - i) : Measure (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨(oppEquiv2 i).measurable, ?_⟩
  rw [opponentMixedMeasure_def, ProbabilityMeasure.toMeasure_pi]
  have hev : (oppEquiv2 i : opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i →
      Set.Icc (0 : ℝ) 1) = Function.eval ⟨1 - i, by fin_cases i <;> decide⟩ := by
    ext x_neg; rfl
  rw [hev]
  exact (measurePreserving_eval
    (fun j : {j : Fin 2 // j ≠ i} ↦ (μ j.1 : Measure (Set.Icc (0 : ℝ) 1)))
    ⟨1 - i, by fin_cases i <;> decide⟩).map_eq

private lemma combineStrategy_eq_update_oppEquiv2 (i : Fin 2) (y : Set.Icc (0 : ℝ) 1)
    (x_neg : opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i) :
    combineStrategy i y x_neg = Function.update (fun _ ↦ oppEquiv2 i x_neg) i y := by
  ext j; rcases eq_or_ne j i with rfl | hji
  · simp [combineStrategy_self]
  · rw [combineStrategy_of_ne (S := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) hji,
      Function.update_of_ne hji]
    have heq : (⟨j, hji⟩ : {k : Fin 2 // k ≠ i}) = ⟨1 - i, by fin_cases i <;> decide⟩ :=
      Subtype.ext (by fin_cases i <;> fin_cases j <;> dsimp only at * <;> simp_all)
    simpa [oppEquiv2] using congrArg (fun idx ↦ (x_neg idx : ℝ)) heq

private lemma mixedExtension_biasedTieGame_diracZero
    (μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (i : Fin 2) :
    mixedExtension biasedTieGame i (Function.update μ i (diracProba zeroIcc)) =
      (3 / 4 : ℝ) * (1 - ((μ (1 - i) : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal) := by
  have hmeas := isSharingRule_biasedTieGame.measurable
  rw [mixedExtension_update_diracProba_eq_integral (hmeas i) μ zeroIcc]
  have hmp := measurePreserving_oppEquiv2 i μ
  have hfun : ∀ x_neg, biasedTieGame i (combineStrategy i zeroIcc x_neg) =
      ({zeroIcc}ᶜ : Set (Set.Icc (0 : ℝ) 1)).indicator
        (fun _ ↦ (3 / 4 : ℝ)) (oppEquiv2 i x_neg) := by
    intro x_neg
    have hself : combineStrategy i zeroIcc x_neg i = zeroIcc :=
      combineStrategy_self i zeroIcc x_neg
    have hother : combineStrategy i zeroIcc x_neg (1 - i) = oppEquiv2 i x_neg := by
      have h := congrFun (combineStrategy_eq_update_oppEquiv2 i zeroIcc x_neg) (1 - i)
      rwa [Function.update_of_ne (by fin_cases i <;> decide)] at h
    by_cases hne : oppEquiv2 i x_neg = zeroIcc
    · have heq : (combineStrategy i zeroIcc x_neg i : ℝ) =
          (combineStrategy i zeroIcc x_neg (1 - i) : ℝ) := by
        rw [hself, hother, hne]
      rw [biasedTieGame_of_eq heq,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton_iff.mpr hne))]
    · have hpos : (zeroIcc : ℝ) < (oppEquiv2 i x_neg : ℝ) :=
        lt_of_le_of_ne (oppEquiv2 i x_neg).2.1 (fun h ↦ hne (Subtype.ext h.symm))
      have hlt : (combineStrategy i zeroIcc x_neg i : ℝ) <
          (combineStrategy i zeroIcc x_neg (1 - i) : ℝ) := by
        rwa [hself, hother]
      rw [biasedTieGame_of_lt hlt, hself,
        Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hne)]
      norm_num [zeroIcc]
  simp_rw [hfun]
  rw [hmp.integral_comp'
      (({zeroIcc}ᶜ : Set (Set.Icc (0 : ℝ) 1)).indicator fun _ ↦ (3 / 4 : ℝ)),
    integral_indicator (measurableSet_singleton zeroIcc).compl, integral_const,
    Measure.real, Measure.restrict_apply_univ,
    prob_compl_eq_one_sub (measurableSet_singleton zeroIcc),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, smul_eq_mul]
  ring

private lemma mixedExtension_eq_integral_diracProba
    (μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (i : Fin 2) :
    mixedExtension biasedTieGame i μ =
      ∫ y, mixedExtension biasedTieGame i (Function.update μ i (diracProba y))
        ∂(μ i : Measure (Set.Icc (0 : ℝ) 1)) := by
  have hmeas := isSharingRule_biasedTieGame.measurable
  have hint_joint : Integrable (biasedTieGame i)
      (ProbabilityMeasure.pi (Function.update μ i (μ i)) :
        Measure (Fin 2 → Set.Icc (0 : ℝ) 1)) :=
    integrable_of_bound_mixedExtension (hmeas i) (abs_biasedTieGame_le i) _
  conv_lhs => rw [← Function.update_eq_self i μ]
  exact mixedExtension_update_eq_integral (hmeas i) μ (μ i) hint_joint

private lemma ae_pure_eq_mixedExtension
    (μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (i : Fin 2)
    (hpure : ∀ y : Set.Icc (0 : ℝ) 1,
      mixedExtension biasedTieGame i (Function.update μ i (diracProba y)) ≤
        mixedExtension biasedTieGame i μ) :
    ∀ᵐ y ∂(μ i : Measure (Set.Icc (0 : ℝ) 1)),
      mixedExtension biasedTieGame i (Function.update μ i (diracProba y)) =
        mixedExtension biasedTieGame i μ := by
  have hmeas := isSharingRule_biasedTieGame.measurable
  have hbdd := abs_biasedTieGame_le
  have hU := mixedExtension_eq_integral_diracProba μ i
  have hmeas_pure : Measurable (fun y : Set.Icc (0 : ℝ) 1 ↦
      mixedExtension biasedTieGame i (Function.update μ i (diracProba y))) := by
    simp_rw [mixedExtension_update_diracProba_eq_integral (hmeas i) μ]
    have hsm : StronglyMeasurable
        (Function.uncurry fun y x_neg ↦ biasedTieGame i (combineStrategy i y x_neg)) := by
      change StronglyMeasurable
        (biasedTieGame i ∘ fun p : Set.Icc (0 : ℝ) 1 ×
          opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i ↦ combineStrategy i p.1 p.2)
      exact ((hmeas i).comp (continuous_combineStrategy i).measurable).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hint_pure : Integrable
      (fun y : Set.Icc (0 : ℝ) 1 ↦
        mixedExtension biasedTieGame i (Function.update μ i (diracProba y)))
      (μ i : Measure (Set.Icc (0 : ℝ) 1)) :=
    Integrable.of_bound hmeas_pure.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_mixedExtension_le (hbdd i) _)
  have hint_eq :
      ∫ y, mixedExtension biasedTieGame i (Function.update μ i (diracProba y))
          ∂(μ i : Measure (Set.Icc (0 : ℝ) 1)) =
        ∫ _ : Set.Icc (0 : ℝ) 1, mixedExtension biasedTieGame i μ
          ∂(μ i : Measure (Set.Icc (0 : ℝ) 1)) := by
    rw [← hU, integral_const]
    simp [Measure.real]
  exact (integral_eq_iff_of_ae_le hint_pure (integrable_const _)
    (Eventually.of_forall hpure)).mp hint_eq

private lemma atom_zero_lt_one_of_nash
    (μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (hpure : ∀ i : Fin 2, ∀ y : Set.Icc (0 : ℝ) 1,
      mixedExtension biasedTieGame i (Function.update μ i (diracProba y)) ≤
        mixedExtension biasedTieGame i μ)
    (i : Fin 2) :
    ((μ i : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal < 1 := by
  have hmeas := isSharingRule_biasedTieGame.measurable
  have hbdd := abs_biasedTieGame_le
  have hle1 : ((μ i : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (measure_mono (Set.subset_univ {zeroIcc})).trans_eq measure_univ)
  refine lt_of_le_of_ne hle1 fun hp1 ↦ ?_
  let k := 1 - i
  have hki : 1 - k = i := by fin_cases i <;> rfl
  have hnull_compl : (μ i : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}ᶜ = 0 := by
    have hsub_toReal : ((μ i : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}ᶜ).toReal = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton zeroIcc),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one, hp1, sub_self]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hsub_toReal, ENNReal.ofReal_zero]
  have hae_z0 : ∀ᵐ x_i ∂(μ i : Measure (Set.Icc (0 : ℝ) 1)), x_i = zeroIcc := by
    rw [ae_iff]; exact hnull_compl
  have hdev_y : ∀ y : Set.Icc (0 : ℝ) 1,
      mixedExtension biasedTieGame k (Function.update μ k (diracProba y)) =
        biasedTieGame k (Function.update (fun _ ↦ zeroIcc) k y) := by
    intro y
    rw [mixedExtension_update_diracProba_eq_integral (hmeas k) μ y]
    have hmp := measurePreserving_oppEquiv2 k μ
    rw [hki] at hmp
    have hfun_eq : (fun x_neg ↦ biasedTieGame k (combineStrategy k y x_neg)) =
        fun x_neg ↦ biasedTieGame k (Function.update (fun _ ↦ oppEquiv2 k x_neg) k y) :=
      funext fun x_neg ↦ by rw [combineStrategy_eq_update_oppEquiv2]
    rw [hfun_eq, hmp.integral_comp' (fun z ↦ biasedTieGame k (Function.update (fun _ ↦ z) k y))]
    have hae_const : ∀ᵐ z ∂(μ i : Measure (Set.Icc (0 : ℝ) 1)),
        biasedTieGame k (Function.update (fun _ ↦ z) k y) =
          biasedTieGame k (Function.update (fun _ ↦ zeroIcc) k y) :=
      hae_z0.mono fun z hz ↦ by rw [hz]
    rw [integral_congr_ae hae_const, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hUk := mixedExtension_eq_integral_diracProba μ k
  have hUk_lt : mixedExtension biasedTieGame k μ < 1 / 4 := by
    have hm_upd : Measurable (fun y : Set.Icc (0 : ℝ) 1 ↦ Function.update (fun _ ↦ zeroIcc) k y) :=
      Measurable.of_eval fun j ↦ by
        by_cases hjk : j = k
        · subst hjk
          change Measurable (fun y : Set.Icc (0 : ℝ) 1 ↦ Function.update (fun _ ↦ zeroIcc) k y k)
          simp_rw [Function.update_self]
          exact measurable_id
        · simp [hjk, measurable_const]
    have hint_pure : Integrable
        (fun y : Set.Icc (0 : ℝ) 1 ↦
          mixedExtension biasedTieGame k (Function.update μ k (diracProba y)))
        (μ k : Measure (Set.Icc (0 : ℝ) 1)) := by
      simp_rw [hdev_y]
      exact Integrable.of_bound ((hmeas k).comp hm_upd).aestronglyMeasurable
        1 (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hbdd k _)
    obtain ⟨y₀, hy₀⟩ := exists_integral_le hint_pure
    rw [← hUk, hdev_y y₀] at hy₀
    refine hy₀.trans_lt ?_
    have hik : i ≠ k := by fin_cases i <;> decide
    by_cases hy0_eq : (y₀ : ℝ) = 0
    · have heq : (Function.update (fun _ ↦ zeroIcc) k y₀ k : ℝ) =
          (Function.update (fun _ ↦ zeroIcc) k y₀ (1 - k) : ℝ) := by
        rw [Function.update_self, hki, Function.update_of_ne hik, hy0_eq]; rfl
      rw [biasedTieGame_of_eq heq]
      norm_num
    · have hy0_pos : (0 : ℝ) < (y₀ : ℝ) :=
        lt_of_le_of_ne y₀.2.1 (fun h ↦ hy0_eq h.symm)
      have hgt : (Function.update (fun _ ↦ zeroIcc) k y₀ (1 - k) : ℝ) <
          (Function.update (fun _ ↦ zeroIcc) k y₀ k : ℝ) := by
        rwa [Function.update_self, hki, Function.update_of_ne hik]
      rw [biasedTieGame_of_gt hgt, Function.update_self]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 : ℝ) / (1 - 4 * mixedExtension biasedTieGame k μ))
  have hyn_dev := hpure k (seqZero n)
  rw [hdev_y (seqZero n)] at hyn_dev
  have hik : i ≠ k := by fin_cases i <;> decide
  have hgt_n : (Function.update (fun _ ↦ zeroIcc) k (seqZero n) (1 - k) : ℝ) <
      (Function.update (fun _ ↦ zeroIcc) k (seqZero n) k : ℝ) := by
    rw [Function.update_self, hki, Function.update_of_ne hik]
    exact seqZero_pos n
  rw [biasedTieGame_of_gt hgt_n, Function.update_self] at hyn_dev
  have hden_pos : (0 : ℝ) < 1 - 4 * mixedExtension biasedTieGame k μ := by linarith
  have h1 := (div_lt_iff₀ hden_pos).mp hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h2 : (seqZero n : ℝ) < 1 - 4 * mixedExtension biasedTieGame k μ := by
    dsimp only [seqZero]
    rw [div_lt_iff₀ hn2_pos]; nlinarith
  linarith

private lemma atom_zero_pos_of_nash
    (μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (hpure : ∀ i : Fin 2, ∀ y : Set.Icc (0 : ℝ) 1,
      mixedExtension biasedTieGame i (Function.update μ i (diracProba y)) ≤
        mixedExtension biasedTieGame i μ)
    (hp_lt_one : ∀ i : Fin 2, ((μ i : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal < 1)
    (i : Fin 2) :
    0 < ((μ i : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal := by
  have hmeas := isSharingRule_biasedTieGame.measurable
  have hbdd := abs_biasedTieGame_le
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun hp0 ↦ ?_
  let k := 1 - i
  have hki : 1 - k = i := by fin_cases i <;> rfl
  have hUk_ge : 3 / 4 ≤ mixedExtension biasedTieGame k μ := by
    have h := hpure k zeroIcc
    rw [mixedExtension_biasedTieGame_diracZero μ k, hki, ← hp0] at h
    linarith
  have hae_eq := ae_pure_eq_mixedExtension μ k (hpure k)
  have hae_z0 : ∀ᵐ y ∂(μ k : Measure (Set.Icc (0 : ℝ) 1)), y = zeroIcc := by
    refine hae_eq.mono fun y hy ↦ ?_
    by_contra hne
    have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_le_of_ne y.2.1 (fun h ↦ hne (Subtype.ext h.symm))
    rw [mixedExtension_update_diracProba_eq_integral (hmeas k) μ y] at hy
    have hle_pt : ∀ x_neg,
        biasedTieGame k (combineStrategy k y x_neg) ≤ (3 / 4 : ℝ) * (1 - (y : ℝ)) := by
      intro x_neg
      rcases lt_trichotomy (combineStrategy k y x_neg k : ℝ)
          (combineStrategy k y x_neg (1 - k) : ℝ) with hlt | heq | hgt
      · rw [biasedTieGame_of_lt hlt, combineStrategy_self]
      · rw [biasedTieGame_of_eq heq]; linarith [y.2.2]
      · rw [biasedTieGame_of_gt hgt, combineStrategy_self]; linarith [y.2.2]
    have hmeas_slice :
        Measurable (fun x_neg ↦ biasedTieGame k (combineStrategy k y x_neg)) :=
      (hmeas k).comp
        (continuous_combineStrategy_right (S := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) k y).measurable
    have hint_neg : Integrable (fun x_neg ↦ biasedTieGame k (combineStrategy k y x_neg))
        (opponentMixedMeasure k μ :
          Measure (opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) k)) :=
      Integrable.of_bound hmeas_slice.aestronglyMeasurable
        1 (Eventually.of_forall fun x_neg ↦ by rw [Real.norm_eq_abs]; exact hbdd k _)
    have hint_le : ∫ x_neg, biasedTieGame k (combineStrategy k y x_neg)
        ∂(opponentMixedMeasure k μ :
          Measure (opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) k)) ≤
        (3 / 4 : ℝ) * (1 - (y : ℝ)) :=
      (integral_mono hint_neg (integrable_const _) hle_pt).trans_eq (by simp [integral_const])
    linarith
  have hk_one : ((μ k : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal = 1 := by
    have h0 : (μ k : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}ᶜ = 0 := by rwa [ae_iff] at hae_z0
    rw [prob_compl_eq_one_sub (measurableSet_singleton zeroIcc), tsub_eq_zero_iff_le] at h0
    have heq1 : (μ k : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc} = 1 :=
      le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) h0
    simp [heq1]
  linarith [hp_lt_one k]

/-- **Sharpness witness**: under the biased tie-breaking rule `biasedTieGame`, no mixed-strategy
Nash equilibrium exists on $[0, 1]^2$. -/
theorem not_exists_isNashEquilibrium_mixedExtension_biasedTieGame :
    ¬ ∃ μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      @IsNashEquilibrium (Fin 2) (fun _ ↦ ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) ℝ _ _
        (mixedExtension biasedTieGame) μ := by
  classical
  rintro ⟨μ, hμ⟩
  have hmeas := isSharingRule_biasedTieGame.measurable
  have hbdd := abs_biasedTieGame_le
  have hpure := (isNashEquilibrium_mixedExtension_iff_forall_pure hmeas hbdd).mp hμ
  -- Step 1: Neither player places full atom mass at `0`.
  have hp_lt_one : ∀ i : Fin 2, ((μ i : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal < 1 :=
    atom_zero_lt_one_of_nash μ hpure
  -- Step 2: Both players must place strictly positive atom mass at `0`.
  have hp_pos : ∀ i : Fin 2, 0 < ((μ i : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal :=
    atom_zero_pos_of_nash μ hpure hp_lt_one
  -- Step 3: Player `0` strictly improves on `δ_0` via `z_n → 0`, forcing `μ_0 {0} = 0`.
  have hmp0 : MeasurePreserving (oppEquiv2 0)
      (opponentMixedMeasure 0 μ : Measure (opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) 0))
      (μ 1 : Measure (Set.Icc (0 : ℝ) 1)) := measurePreserving_oppEquiv2 0 μ
  let limFn : Set.Icc (0 : ℝ) 1 → ℝ := fun x_1 ↦
    ({zeroIcc} : Set (Set.Icc (0 : ℝ) 1)).indicator (fun _ ↦ (1 / 4 : ℝ)) x_1 +
      ({zeroIcc}ᶜ : Set (Set.Icc (0 : ℝ) 1)).indicator (fun _ ↦ (3 / 4 : ℝ)) x_1
  have htend_dev : Tendsto
      (fun n : ℕ ↦ mixedExtension biasedTieGame 0 (Function.update μ 0 (diracProba (seqZero n))))
      atTop (𝓝 (∫ x_1, limFn x_1 ∂(μ 1 : Measure (Set.Icc (0 : ℝ) 1)))) := by
    have heq_n : ∀ n : ℕ,
        mixedExtension biasedTieGame 0 (Function.update μ 0 (diracProba (seqZero n))) =
          ∫ x_1, biasedTieGame 0 (Function.update (fun _ ↦ x_1) 0 (seqZero n))
            ∂(μ 1 : Measure (Set.Icc (0 : ℝ) 1)) := by
      intro n
      rw [mixedExtension_update_diracProba_eq_integral (hmeas 0) μ (seqZero n)]
      have hfun : (fun x_neg ↦ biasedTieGame 0 (combineStrategy 0 (seqZero n) x_neg)) =
          fun x_neg ↦ biasedTieGame 0 (Function.update (fun _ ↦ oppEquiv2 0 x_neg) 0 (seqZero n)) :=
        funext fun x_neg ↦ by rw [combineStrategy_eq_update_oppEquiv2]
      rw [hfun, hmp0.integral_comp'
        (fun x_1 ↦ biasedTieGame 0 (Function.update (fun _ ↦ x_1) 0 (seqZero n)))]
    simp_rw [heq_n]
    have hm_upd : ∀ n : ℕ, Measurable
        (fun x_1 : Set.Icc (0 : ℝ) 1 ↦ Function.update (fun _ : Fin 2 ↦ x_1) 0 (seqZero n)) :=
      fun n ↦ Measurable.of_eval fun j ↦ by
        by_cases hj0 : j = 0
        · subst hj0; simp [measurable_const]
        · simp only [Function.update_of_ne hj0]; exact measurable_id
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((hmeas 0).comp (hm_upd n)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun x_1 ↦ by rw [Real.norm_eq_abs]; exact hbdd 0 _)
      (Eventually.of_forall fun x_1 ↦ ?_)
    by_cases hx1 : x_1 = zeroIcc
    · subst hx1
      have hpt : (fun n : ℕ ↦ biasedTieGame 0 (Function.update (fun _ ↦ zeroIcc) 0 (seqZero n))) =
          fun n : ℕ ↦ (1 - (seqZero n : ℝ)) / 4 := by
        funext n
        have hgt : (Function.update (fun _ ↦ zeroIcc) 0 (seqZero n) (1 - 0) : ℝ) <
            (Function.update (fun _ ↦ zeroIcc) 0 (seqZero n) 0 : ℝ) := by
          simpa [show (1 : Fin 2) - 0 = 1 by decide, zeroIcc] using seqZero_pos n
        rw [biasedTieGame_of_gt hgt, Function.update_self]
      rw [hpt]
      simpa [limFn] using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_seqZero_val).div_const 4
    · have hx1_pos : (0 : ℝ) < (x_1 : ℝ) :=
        lt_of_le_of_ne x_1.2.1 (fun h ↦ hx1 (Subtype.ext h.symm))
      have hev : ∀ᶠ n : ℕ in atTop,
          biasedTieGame 0 (Function.update (fun _ ↦ x_1) 0 (seqZero n)) =
            (3 / 4 : ℝ) * (1 - (seqZero n : ℝ)) := by
        refine (tendsto_seqZero_val.eventually (gt_mem_nhds hx1_pos)).mono fun n hn ↦ ?_
        have hlt : (Function.update (fun _ ↦ x_1) 0 (seqZero n) 0 : ℝ) <
            (Function.update (fun _ ↦ x_1) 0 (seqZero n) (1 - 0) : ℝ) := by
          simpa [show (1 : Fin 2) - 0 = 1 by decide] using hn
        rw [biasedTieGame_of_lt hlt, Function.update_self]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      simpa [limFn, hx1] using
        (tendsto_const_nhds (x := (3 / 4 : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_seqZero_val)
  have hlim_val : ∫ x_1, limFn x_1 ∂(μ 1 : Measure (Set.Icc (0 : ℝ) 1)) =
      (3 / 4 : ℝ) * (1 - ((μ 1 : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal) +
        (1 / 4 : ℝ) * ((μ 1 : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal := by
    dsimp only [limFn]
    rw [integral_add
      ((integrable_const _).indicator (measurableSet_singleton zeroIcc))
      ((integrable_const _).indicator (measurableSet_singleton zeroIcc).compl),
      integral_indicator (measurableSet_singleton zeroIcc),
      integral_indicator (measurableSet_singleton zeroIcc).compl,
      integral_const, integral_const, Measure.real, Measure.real,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      prob_compl_eq_one_sub (measurableSet_singleton zeroIcc),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, smul_eq_mul, smul_eq_mul]
    ring
  have hU0_ge : ∫ x_1, limFn x_1 ∂(μ 1 : Measure (Set.Icc (0 : ℝ) 1)) ≤
      mixedExtension biasedTieGame 0 μ :=
    le_of_tendsto_of_tendsto htend_dev tendsto_const_nhds
      (Eventually.of_forall fun n ↦ hpure 0 (seqZero n))
  rw [hlim_val] at hU0_ge
  have hp1_pos := hp_pos 1
  have hstrict : mixedExtension biasedTieGame 0 (Function.update μ 0 (diracProba zeroIcc)) <
      mixedExtension biasedTieGame 0 μ := by
    rw [mixedExtension_biasedTieGame_diracZero μ 0]
    simp only [sub_zero]
    linarith
  have hae_eq0 := ae_pure_eq_mixedExtension μ 0 (hpure 0)
  have hp0_zero : ((μ 0 : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc}).toReal = 0 := by
    have h0 : (μ 0 : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc} = 0 := by
      by_contra hne
      have hnot_eq : ¬ (mixedExtension biasedTieGame 0 (Function.update μ 0 (diracProba zeroIcc)) =
          mixedExtension biasedTieGame 0 μ) := ne_of_lt hstrict
      have hsub_null : (μ 0 : Measure (Set.Icc (0 : ℝ) 1)) {zeroIcc} ≤
          (μ 0 : Measure (Set.Icc (0 : ℝ) 1))
            {y | ¬ mixedExtension biasedTieGame 0 (Function.update μ 0 (diracProba y)) =
              mixedExtension biasedTieGame 0 μ} :=
        measure_mono (Set.singleton_subset_iff.mpr hnot_eq)
      rw [ae_iff.mp hae_eq0] at hsub_null
      exact hne (le_antisymm hsub_null bot_le)
    simp [h0]
  linarith [hp_pos 0]

end BiasedRuleNonexistence

section SymmetricRuleSolution

/-- **Non-vacuity witness**: the endogenous symmetric sharing rule `symmetricTieRule` together with
the pure origin profile $(0, 0)$ is a mixed sharing-rule solution of
`payoffCorrespondence biasedTieGame`. -/
theorem isMixedSharingRuleSolution_symmetricTieRule_diracZero :
    IsMixedSharingRuleSolution (payoffCorrespondence biasedTieGame) symmetricTieRule
      (diracProfile fun _ : Fin 2 ↦ (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) := by
  classical
  rw [isMixedSharingRuleSolution_iff]
  refine ⟨isSharingRule_symmetricTieRule, ?_⟩
  have hmeas := isSharingRule_symmetricTieRule.measurable
  rw [isNashEquilibrium_mixedExtension_iff_forall_pure hmeas abs_symmetricTieRule_le]
  intro i y
  change mixedExtension symmetricTieRule i (Function.update (diracProfile fun _ ↦ zeroIcc) i
      (diracProba y)) ≤
    mixedExtension symmetricTieRule i (diracProfile fun _ ↦ zeroIcc)
  have hdiag : symmetricTieRule i (fun _ : Fin 2 ↦ zeroIcc) = 1 / 2 :=
    symmetricTieRule_of_eq_zero i rfl rfl
  rw [← diracProfile_update, mixedExtension_diracProfile (hmeas i),
    mixedExtension_diracProfile (hmeas i), hdiag]
  by_cases hy0 : y = zeroIcc
  · subst hy0; rw [Function.update_eq_self, hdiag]
  · have hne_other : 1 - i ≠ i := by fin_cases i <;> decide
    have hneq_zero : (Function.update (fun _ : Fin 2 ↦ zeroIcc) i y 0 : ℝ) ≠ 0 ∨
        (Function.update (fun _ : Fin 2 ↦ zeroIcc) i y 1 : ℝ) ≠ 0 := by
      have hy_val : (y : ℝ) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
      fin_cases i
      · exact Or.inl (by simpa [Function.update_self] using hy_val)
      · exact Or.inr (by simpa [Function.update_self] using hy_val)
    rw [symmetricTieRule_of_ne_zero i hneq_zero]
    have hgt : (Function.update (fun _ : Fin 2 ↦ zeroIcc) i y (1 - i) : ℝ) <
        (Function.update (fun _ : Fin 2 ↦ zeroIcc) i y i : ℝ) := by
      rw [Function.update_self, Function.update_of_ne hne_other]
      exact lt_of_le_of_ne y.2.1 (fun h ↦ hy0 (Subtype.ext h.symm))
    rw [biasedTieGame_of_gt hgt, Function.update_self]
    linarith [y.2.1]

/-- Non-vacuity witness applying `exists_isMixedSharingRuleSolution_payoffCorrespondence` to
`biasedTieGame` on $[0, 1]^2$. -/
theorem exists_isMixedSharingRuleSolution_payoffCorrespondence_biasedTieGame :
    ∃ (r : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 1) → ℝ)
      (μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
      IsMixedSharingRuleSolution (payoffCorrespondence biasedTieGame) r μ :=
  exists_isMixedSharingRuleSolution_payoffCorrespondence (M := 1) abs_biasedTieGame_le

end SymmetricRuleSolution

end PaperLib.GameTheory
