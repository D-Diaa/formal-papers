/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Coding.LTCodes.Basic
public import PaperLib.InformationTheory.Coding.LTCodes.Peeling
public import PaperLib.InformationTheory.Coding.LTCodes.Bounds
public import PaperLib.InformationTheory.Coding.LTCodes.Ensemble
public import PaperLib.InformationTheory.Coding.LTCodes.Coupling
public import PaperLib.InformationTheory.Coding.LTCodes.Coverage
public import PaperLib.InformationTheory.Coding.LTCodes.Concentration
public import PaperLib.InformationTheory.Coding.LTCodes.Recovery
public import Mathlib.Data.ZMod.Basic

/-!
# Luby's LT Codes: Robust Soliton Distribution and Peeling Decoder Recovery

This hub module re-exports the complete formalization of Michael Luby's *LT Codes* (FOCS 2002)
and establishes **Luby '02 Theorem 12** together with concrete non-vacuity witnesses:

1. **Ideal Soliton Distribution** (`LTCodes.Basic`): `idealSoliton`, `sum_idealSoliton_eq_one`,
   `idealSolitonPMF`, `expectedDegree_idealSoliton`, and Luby Proposition 9
   (`idealSoliton_release_prob_eq`).
2. **Robust Soliton Distribution** (`LTCodes.Basic`): `robustSolitonTau`, `robustSolitonNorm`,
   `robustSoliton`, `robustSolitonPMF`, `robustSoliton_overhead_le`, and
   `expectedDegree_robustSoliton_le_log`.
3. **Bipartite Peeling Decoder** (`LTCodes.Peeling`): `ltEncode`, `ltPeel`, `ltPeel_sound`,
   `ltPeel_complete_iff_ripple_nonempty`, `IsStoppingSet`, and
   `ltPeelComplete_iff_no_stoppingSet`.
4. **Luby '02 Theorem 12** (`lt_robustSoliton_recovery`, `lt_robustSoliton_recovery_peel`):
   for `N ≥ β * K` i.i.d. coded symbols drawn from `robustSolitonPMF` with uniform neighbor
   subsets, the peeling decoder `ltPeel` recovers all `K` input symbols with failure probability
   at most `δ`.
5. **Concrete Non-Vacuity Witnesses**:
   * `witness_idealSoliton_K4` (exact sum `1`, exact release `1/4` for `L = 1, 2, 3`, exact
     expected degree `1/4 + 1 + 1/2 + 1/3`).
   * `witness_ltPeel_K3` (3-symbol recovery verified by `decide` over `ZMod 2`, plus a 2-symbol
     stopping-set failure witness).
   * `witness_lt_robustSoliton_recovery_params` (explicit concrete `(K, R, δ, N)` witness with
     `δ = 1/4 < 1` and ~1.56% overhead instantiating `lt_robustSoliton_recovery` directly).

## References

* Michael Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of
  Computer Science (FOCS 2002), pp. 271–280. DOI: `10.1109/sfcs.2002.1181950`.
-/

public section

namespace PaperLib.InformationTheory.Coding.LTCodes

open scoped BigOperators ENNReal

/-! ### Part 4: Luby '02 Theorem 12 (End-to-End LT Code Recovery) -/

/-- **Luby '02 Theorem 12 (LT Code Recovery under the Robust Soliton Distribution)**:
drawing `N ≥ β * K` i.i.d. coded symbols from `robustSolitonPMF` with uniform neighbor subsets
yields a bipartite graph `G` on which `ltPeel` fails to recover all `K` input symbols with
probability at most `δ`. -/
theorem lt_robustSoliton_recovery {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (hR8 : 8 ≤ R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {G | ¬ ltPeelComplete G}).toReal ≤ δ := by
  rw [ltGraphPMF_peelFail_eq_abstractRippleFail hK]
  set L_final := ⌊R / (4 * Real.log (R / δ))⌋₊
  set P := abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)
  let Ev : Fin 2 → Set (RippleState K) := fun i =>
    match i with
    | ⟨0, _⟩ => {fin | ∃ s : Fin K, s.1 ≤ K - L_final ∧ ¬ (fin.histRipple s).Nonempty}
    | ⟨1, _⟩ => {fin | ∃ s : Fin K, K - L_final < s.1 ∧ ¬ (fin.histRipple s).Nonempty}
  have hsub : {fin : RippleState K | ∃ s : Fin K, ¬ (fin.histRipple s).Nonempty} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin 2)), Ev i := by
    intro fin ⟨s, hs⟩
    by_cases hle : s.1 ≤ K - L_final
    · exact Set.mem_biUnion (Finset.mem_univ (0 : Fin 2)) ⟨s, hle, hs⟩
    · exact Set.mem_biUnion (Finset.mem_univ (1 : Fin 2)) ⟨s, lt_of_not_ge hle, hs⟩
  have hsplit : (P.toOuterMeasure {fin | ∃ s : Fin K, ¬ (fin.histRipple s).Nonempty}).toReal ≤
      (P.toOuterMeasure (Ev 0)).toReal + (P.toOuterMeasure (Ev 1)).toReal := by
    have hle := (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
      (P.toOuterMeasure.mono hsub)).trans
      (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ Ev)
    rwa [Fin.sum_univ_two] at hle
  have hEarly :=
    abstractRippleFail_early_le (N := N) hK hδ hδR hR8 hlog hRK_log hR_quad hR_lad hN
  have hLate :=
    abstractRippleFail_late_le (N := N) hK hδ hδR hR8 hlog hRK_log hR_lad hN
  dsimp only at hEarly hLate
  linarith

/-- **Luby '02 Theorem 12 (Explicit Peeling Decoder Form)**: over any additive group
`[AddCommGroup F]` and input message `x : Fin K → F`, the random Robust Soliton LT code recovers
the exact input vector `x` via `ltPeel (ltEncode G x)` with failure probability at most `δ`. -/
theorem lt_robustSoliton_recovery_peel {K N : ℕ} {R δ : ℝ} {F : Type*} [AddCommGroup F]
    (x : Fin K → F)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (hR8 : 8 ≤ R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {G | ¬ ∀ i : Fin K, (ltPeel (ltEncode G x)).recovered i = some (x i)}).toReal ≤ δ := by
  have heq : {G : Fin N → Finset (Fin K) |
        ¬ ∀ i : Fin K, (ltPeel (ltEncode G x)).recovered i = some (x i)} =
      {G | ¬ ltPeelComplete G} := by
    ext G; simp only [Set.mem_ofPred_eq, not_iff_not]
    rw [← ltPeel_all_isSome_iff_ltPeelComplete G x]
    refine ⟨fun h i => by rw [h i]; rfl, fun h i => ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i)
    rw [hv, ltPeel_sound G x hv]
  rw [heq]
  exact lt_robustSoliton_recovery hK hδ hδR hR8 hlog hRK_log hR_quad hR_lad hN

/-! ### Part 5: Concrete Non-Vacuity Witnesses -/

/-- **Concrete Witness 1 (Ideal Soliton at `K = 4`)**: exact normalization `∑ ρ = 1`, exact Luby
Proposition 9 release probability `1 / 4` at `L = 1, 2, 3`, and exact expected degree
`1 / 4 + 1 + 1 / 2 + 1 / 3`. -/
theorem witness_idealSoliton_K4 :
    (∑ d ∈ Finset.Icc 1 4, idealSoliton 4 d) = 1 ∧
    ltReleaseProb 4 (idealSoliton 4) 1 = 1 / 4 ∧
    ltReleaseProb 4 (idealSoliton 4) 2 = 1 / 4 ∧
    ltReleaseProb 4 (idealSoliton 4) 3 = 1 / 4 ∧
    (∑ d ∈ Finset.Icc (1 : ℕ) 4, (d : ℝ) * idealSoliton 4 d) = 1 / 4 + 1 + 1 / 2 + 1 / 3 := by
  refine ⟨sum_idealSoliton_eq_one (by norm_num),
    by simpa using idealSoliton_release_prob_eq (K := 4) (L := 1) (by norm_num) (by norm_num),
    by simpa using idealSoliton_release_prob_eq (K := 4) (L := 2) (by norm_num) (by norm_num),
    by simpa using idealSoliton_release_prob_eq (K := 4) (L := 3) (by norm_num) (by norm_num), ?_⟩
  simp [Finset.sum_Icc_succ_top, idealSoliton]
  norm_num

/-- Concrete 3-symbol peeling-complete graph over `K = 3`: `{0}`, `{0, 1}`, `{1, 2}`. -/
@[expose] def ltWitnessGraphK3Good : Fin 3 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {1, 2}

/-- Concrete 2-symbol non-recoverable stopping-set graph over `K = 3`: `{0, 1}`, `{1, 2}`. -/
@[expose] def ltWitnessGraphK3Bad : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}

/-- **Concrete Witness 2 (Peeling Decoder at `K = 3` over `ZMod 2`)**:
3-symbol peeling recovery verified computationally by `decide` on `x = ![1, 0, 1]`, paired with a
2-symbol stopping-set failure example (`¬ ltPeelComplete` and `IsStoppingSet Finset.univ`). -/
theorem witness_ltPeel_K3 :
    let x : Fin 3 → ZMod 2 := ![1, 0, 1]
    ltPeelComplete ltWitnessGraphK3Good ∧
    (∀ i : Fin 3, (ltPeel (ltEncode ltWitnessGraphK3Good x)).recovered i = some (x i)) ∧
    ¬ ltPeelComplete ltWitnessGraphK3Bad ∧
    IsStoppingSet ltWitnessGraphK3Bad Finset.univ := by
  refine ⟨by unfold ltPeelComplete; decide, by decide, by unfold ltPeelComplete; decide, ?_⟩
  refine ⟨Finset.univ_nonempty, fun j => ?_⟩
  fin_cases j <;> decide

/-- Elementary bounds `1 / 2 ≤ log 2 ≤ 1` derived directly from `x + 1 ≤ exp x`. -/
private theorem log_two_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
  · have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h1

/-- **Concrete Witness 3 (Non-Vacuity of Luby '02 Theorem 12)**:
explicit concrete parameters `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4`, `N = 2 ^ 46 + 2 ^ 40`
(`~1.56%` overhead, `0 < δ < 1`) satisfy every hypothesis of `lt_robustSoliton_recovery` and
instantiate it to a genuine non-vacuous failure bound `≤ 1 / 4`. -/
theorem witness_lt_robustSoliton_recovery_params :
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    let N : ℕ := 2 ^ 46 + 2 ^ 40
    ∃ (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R),
      δ < 1 ∧
      8 ≤ R ∧
      8 ≤ Real.log (R / δ) ∧
      R * Real.log (R / δ) ≤ (K : ℝ) / 4 ∧
      20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2 ∧
      400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ∧
      robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ) ∧
      ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
        {G | ¬ ltPeelComplete G}).toReal ≤ δ := by
  intro K R δ N
  obtain ⟨hlog2_lo, hlog2_hi⟩ := log_two_bounds
  have hK : 1 ≤ K := by norm_num [K]
  have hδ : 0 < δ := by norm_num [δ]
  have hδR : δ < R := by norm_num [δ, R]
  have hR8 : 8 ≤ R := by norm_num [R]
  have hlogRδ : Real.log (R / δ) = 36 * Real.log 2 := by
    rw [show R / δ = (2 : ℝ) ^ (36 : ℕ) by norm_num [R, δ], Real.log_pow]; norm_num
  have hlogKδ : Real.log (4 * (K : ℝ) ^ 2 / δ) = 96 * Real.log 2 := by
    rw [show 4 * (K : ℝ) ^ 2 / δ = (2 : ℝ) ^ (96 : ℕ) by norm_num [K, δ], Real.log_pow]; norm_num
  have hlogKR : Real.log ((K : ℝ) / R) = 12 * Real.log 2 := by
    rw [show (K : ℝ) / R = (2 : ℝ) ^ (12 : ℕ) by norm_num [K, R], Real.log_pow]; norm_num
  have hlog : 8 ≤ Real.log (R / δ) := by rw [hlogRδ]; linarith
  have hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4 := by
    rw [hlogRδ]; dsimp [K, R]; nlinarith
  have hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2 := by
    rw [hlogKδ]; dsimp [K, R]; nlinarith
  have hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R := by
    rw [hlogRδ, hlogKδ]; dsimp [R]; nlinarith
  have hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ) := by
    have hov := robustSoliton_overhead_le hK hδ hδR (by norm_num [K, R] : R ≤ (K : ℝ))
    rw [hlogKR, hlogRδ] at hov
    have hK0 : (0 : ℝ) < (K : ℝ) := by norm_num [K]
    have hmul := mul_le_mul_of_nonneg_right hov hK0.le
    have hsimp : (1 + R / (K : ℝ) * (1 + 12 * Real.log 2 + 36 * Real.log 2)) * (K : ℝ) =
        (K : ℝ) + R * (1 + 48 * Real.log 2) := by field_simp [hK0.ne']; ring
    rw [hsimp] at hmul
    dsimp [K, R, N] at hmul ⊢; nlinarith
  exact ⟨hK, hδ, hδR, by norm_num [δ], hR8, hlog, hRK_log, hR_quad, hR_lad, hN,
    lt_robustSoliton_recovery hK hδ hδR hR8 hlog hRK_log hR_quad hR_lad hN⟩

end PaperLib.InformationTheory.Coding.LTCodes
