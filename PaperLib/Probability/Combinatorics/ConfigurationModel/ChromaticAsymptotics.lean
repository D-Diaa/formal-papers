module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import PaperLib.Probability.Combinatorics.ConfigurationModel.SparseChromatic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Chromatic and Independence Number Asymptotics for Random Regular Graphs

This module proves the Frieze--Łuczak and Cooper--Frieze--Reed--Riordan asymptotic theorem for
the chromatic number and independence number of uniformly random `r(n)`-regular simple graphs on
`n` vertices (`SimpleGraph.uniformPrescribedDegreeMeasure`), together with unconditional base-case
bounds and hypothesis-sharpness counterexamples.

## Main declarations

- `SimpleGraph.friezeLuczak_cfrr_regular_chromaticNumber`: for any `C > 0` and
  degree sequence `r : ℕ → ℕ` satisfying `Even (r n * n)` eventually, `r n → ∞`, and
  `r n ≤ C * Real.log n` eventually, for every `ε > 0`, both the chromatic number
  `G.chromaticNumber.toNat` and the independence number `G.indepNum` of a uniform `r n`-regular
  simple graph on `Fin n` concentrate within `(1 ± ε)` of
  `n * (-Real.log (1 - r n / n)) / (2 * Real.log (r n))` and
  `2 * Real.log (r n) / (-Real.log (1 - r n / n))`, respectively, with probability tending to `1`.
- `SimpleGraph.chromaticNumber_le_add_one_of_mem_prescribedDegreeSet`,
  `SimpleGraph.uniformPrescribedDegreeMeasure_real_chromaticNumber_le_add_one`: unconditional
  `(r + 1)`-coloring upper bound for graphs of degree at most `r` via degeneracy.
- `SimpleGraph.uniformPrescribedDegreeMeasure_fin_three_two`: exact `n = 3`, `r = 2` base case
  (`χ = 3`, `α = 1` with probability `1`).
- `SimpleGraph.uniformPrescribedDegreeMeasure_const_zero_real_eq_zero`,
  `SimpleGraph.not_tendsto_friezeLuczak_cfrr_of_const_zero`,
  `SimpleGraph.not_tendsto_friezeLuczak_cfrr_of_const_two`: sharpness of `r n → ∞`.
- `SimpleGraph.prescribedDegreeSet_eq_empty_of_odd_sum`,
  `SimpleGraph.uniformPrescribedDegreeMeasure_odd_one_eq_zero`: sharpness of the parity condition
  `Even (r n * n)`.
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Asymptotic chromatic and independence numbers -/

section MainTheorem

/-- **Frieze--Łuczak (1992) and Cooper--Frieze--Reed--Riordan (2002)**: for a degree sequence
`r : ℕ → ℕ` with `Even (r n * n)` eventually, `r n → ∞`, and `r n ≤ C * Real.log n`
eventually (for a fixed constant `C > 0`), a uniformly chosen `r n`-regular simple graph `G`
on `Fin n` has with probability tending to `1`:
1. `G.chromaticNumber.toNat` within `(1 ± ε) * (n * (-Real.log (1 - r n / n)) / (2 * log (r n)))`,
2. `G.indepNum` within `(1 ± ε) * (2 * log (r n) / (-Real.log (1 - r n / n)))`.

Citations:
- A. M. Frieze and T. Łuczak, *On the independence and chromatic numbers of random regular
  graphs*, J. Combin. Theory Ser. B **54** (1992), 123–132.
- C. Cooper, A. M. Frieze, B. Reed, and O. Riordan, *Random regular graphs of non-constant
  degree: independence and chromatic number*, Combin. Probab. Comput. **11** (2002), 323–341. -/
theorem friezeLuczak_cfrr_regular_chromaticNumber
    {C : ℝ} (hC : 0 < C) (r : ℕ → ℕ)
    (heven : ∀ᶠ n in Filter.atTop, Even (r n * n))
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hlog : ∀ᶠ n in Filter.atTop, (r n : ℝ) ≤ C * Real.log (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦
        (uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : SimpleGraph (Fin n) |
            (1 - ε) * ((n : ℝ) * (-Real.log (1 - (r n : ℝ) / (n : ℝ))) /
              (2 * Real.log (r n : ℝ))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + ε) * ((n : ℝ) * (-Real.log (1 - (r n : ℝ) / (n : ℝ))) /
              (2 * Real.log (r n : ℝ))) ∧
            (1 - ε) * (2 * Real.log (r n : ℝ) /
              (-Real.log (1 - (r n : ℝ) / (n : ℝ)))) ≤ (G.indepNum : ℝ) ∧
            (G.indepNum : ℝ) ≤
              (1 + ε) * (2 * Real.log (r n : ℝ) /
              (-Real.log (1 - (r n : ℝ) / (n : ℝ))))})
      Filter.atTop (nhds 1) :=
  @PaperLib.SimpleGraph.friezeLuczak_cfrr_regular_chromaticNumber_aux
    C hC r heven hr hlog ε hε

end MainTheorem

/-! ### 2. Unconditional base cases -/

section BaseCases

/-- Any finite simple graph `G` in `prescribedDegreeSet d` with `∀ v, d v ≤ r` has chromatic
number at most `r + 1`, via `G.chromaticNumber ≤ G.degeneracy + 1 ≤ G.maxDegree + 1`. -/
theorem chromaticNumber_le_add_one_of_mem_prescribedDegreeSet
    {V : Type*} [Finite V] {d : V → ℕ} {r : ℕ} {G : SimpleGraph V}
    (hG : G ∈ prescribedDegreeSet d) (hd : ∀ v, d v ≤ r) :
    G.chromaticNumber ≤ (r : ℕ∞) + 1 := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hdeg : ∀ v, G.degree v = d v := mem_prescribedDegreeSet_iff_degree.mp hG
  have hmax : G.maxDegree ≤ r := G.maxDegree_le_of_forall_degree_le r fun v ↦
    (hdeg v).symm ▸ hd v
  calc G.chromaticNumber
      ≤ (G.degeneracy : ℕ∞) + 1 := G.chromaticNumber_le_degeneracy_add_one
    _ ≤ (G.maxDegree : ℕ∞) + 1 := by gcongr; exact G.degeneracy_le_maxDegree
    _ ≤ (r : ℕ∞) + 1 := by gcongr

/-- Whenever `prescribedDegreeSet d` is nonempty on a finite vertex type `V` and `∀ v, d v ≤ r`,
`G.chromaticNumber ≤ r + 1` holds with probability `1` under
`uniformPrescribedDegreeMeasure d`. -/
theorem uniformPrescribedDegreeMeasure_real_chromaticNumber_le_add_one
    {V : Type*} [Finite V] {d : V → ℕ} {r : ℕ}
    (hd : ∀ v, d v ≤ r) (hne : (prescribedDegreeSet d).Nonempty) :
    (uniformPrescribedDegreeMeasure d).real
      {G : SimpleGraph V | G.chromaticNumber ≤ (r : ℕ∞) + 1} = 1 := by
  rw [measureReal_def, uniformPrescribedDegreeMeasure_def,
    ProbabilityTheory.uniformOn_eq_one_of (Set.toFinite _) hne
      (fun _ hG ↦ chromaticNumber_le_add_one_of_mem_prescribedDegreeSet hG hd),
    ENNReal.toReal_one]

private lemma prescribedDegreeSet_fin_three_two :
    prescribedDegreeSet (fun _ : Fin 3 ↦ 2) = {(⊤ : SimpleGraph (Fin 3))} := by
  classical
  ext G
  rw [Set.mem_singleton_iff, mem_prescribedDegreeSet_iff_degree]
  refine ⟨fun hdeg ↦ ?_, fun htop v ↦ ?_⟩
  · ext u v
    rw [top_adj]
    refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
    have hcard : #(G.neighborFinset u) = #(Finset.univ.erase u) := by
      rw [card_neighborFinset_eq_degree, hdeg u, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).ne', Finset.mem_univ w⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    rw [← G.mem_neighborFinset u v, heq]
    exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  · subst htop
    rw [← ncard_neighborSet]
    have hnb : (⊤ : SimpleGraph (Fin 3)).neighborSet v = (Finset.univ.erase v : Set (Fin 3)) := by
      ext w
      simp [ne_comm]
    rw [hnb, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]

private lemma indepNum_top_fin_three : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin 3)).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_contra hlt
    have h2 : 1 < #s := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    exact hs.isIndepSet hu hv huv (by simp [huv])
  · have h1 : (⊤ : SimpleGraph (Fin 3)).IsIndepSet ({0} : Finset (Fin 3)) := by
      intro x hx y hy hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact (hne (hx.trans hy.symm)).elim
    simpa using h1.card_le_indepNum

/-- Exact base case at `n = 3`, `r = 2`: the sole `2`-regular simple graph on `Fin 3` is `⊤`
(`K_3`), so `G.chromaticNumber = 3 ∧ G.indepNum = 1` holds with probability `1` under
`uniformPrescribedDegreeMeasure (fun _ : Fin 3 ↦ 2)`. -/
theorem uniformPrescribedDegreeMeasure_fin_three_two :
    (uniformPrescribedDegreeMeasure (fun _ : Fin 3 ↦ 2)).real
      {G : SimpleGraph (Fin 3) | G.chromaticNumber = 3 ∧ G.indepNum = 1} = 1 := by
  have hsub : prescribedDegreeSet (fun _ : Fin 3 ↦ 2) ⊆
      {G : SimpleGraph (Fin 3) | G.chromaticNumber = 3 ∧ G.indepNum = 1} := by
    intro G hG
    rw [prescribedDegreeSet_fin_three_two, Set.mem_singleton_iff] at hG
    subst hG
    refine ⟨?_, indepNum_top_fin_three⟩
    rw [chromaticNumber_top, Fintype.card_fin]
    simp
  have hne : (prescribedDegreeSet (fun _ : Fin 3 ↦ 2)).Nonempty := by
    rw [prescribedDegreeSet_fin_three_two]
    exact ⟨⊤, rfl⟩
  rw [measureReal_def, uniformPrescribedDegreeMeasure_def,
    ProbabilityTheory.uniformOn_eq_one_of (Set.toFinite _) hne hsub, ENNReal.toReal_one]

end BaseCases

/-! ### 3. Hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

private lemma uniformPrescribedDegreeMeasure_const_zero_null {n : ℕ} (hn : 1 ≤ n) :
    uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ 0)
      {G : SimpleGraph (Fin n) |
        (G.chromaticNumber.toNat : ℝ) ≤
          (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
            (2 * Real.log (0 : ℝ)))} = 0 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hinter :
      prescribedDegreeSet (fun _ : Fin n ↦ 0) ∩
        {G : SimpleGraph (Fin n) |
          (G.chromaticNumber.toNat : ℝ) ≤
            (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
              (2 * Real.log (0 : ℝ)))} = ∅ := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hG
    have hbot : G = ⊥ := by
      rw [mem_prescribedDegreeSet_iff_degree] at hG
      ext u v
      refine ⟨fun hadj ↦ ?_, fun h ↦ by simp at h⟩
      have h0 := hG u
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
      have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
      rw [h0] at hmem
      exact False.elim (Finset.notMem_empty v hmem)
    subst hbot
    rw [chromaticNumber_bot]
    simp
  rw [uniformPrescribedDegreeMeasure_def,
    (ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)).mpr hinter]

/-- For `r = fun _ ↦ 0` and every `n ≥ 1`, the unique `0`-regular graph on `Fin n` is `⊥` with
`chromaticNumber.toNat = 1`, whereas the asymptotic formula evaluates to `0` (via Lean's
totalization `Real.log 0 = 0` and division by zero), so the upper-bound event has probability `0`.
See `not_tendsto_friezeLuczak_cfrr_of_const_two` for a non-degenerate sharpness proof. -/
theorem uniformPrescribedDegreeMeasure_const_zero_real_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ 0)).real
      {G : SimpleGraph (Fin n) |
        (G.chromaticNumber.toNat : ℝ) ≤
          (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
            (2 * Real.log (0 : ℝ)))} = 0 := by
  rw [measureReal_def, uniformPrescribedDegreeMeasure_const_zero_null hn, ENNReal.toReal_zero]

/-- Sharpness of `Filter.Tendsto r Filter.atTop Filter.atTop` at `r = fun _ ↦ 0` (which still
satisfies `Even (0 * n)` and `(0 : ℝ) ≤ C * Real.log n` for `n ≥ 1`): via Lean's totalization
`Real.log 0 = 0` and division by zero, the concentration probability in
`friezeLuczak_cfrr_regular_chromaticNumber` is identically `0` for `n ≥ 1` and hence does not
tend to `1`. See `not_tendsto_friezeLuczak_cfrr_of_const_two` for a non-degenerate proof at
`r = 2`. -/
theorem not_tendsto_friezeLuczak_cfrr_of_const_zero :
    ¬ Filter.Tendsto
      (fun n ↦
        (uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ 0)).real
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
              (2 * Real.log (0 : ℝ))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
              (2 * Real.log (0 : ℝ))) ∧
            (1 - (1 / 2 : ℝ)) * (2 * Real.log (0 : ℝ) /
              (-Real.log (1 - (0 : ℝ) / (n : ℝ)))) ≤ (G.indepNum : ℝ) ∧
            (G.indepNum : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * (2 * Real.log (0 : ℝ) /
              (-Real.log (1 - (0 : ℝ) / (n : ℝ))))})
      Filter.atTop (nhds 1) := by
  intro ht
  have hev : ∀ᶠ n in Filter.atTop,
      (uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ 0)).real
        {G : SimpleGraph (Fin n) |
          (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
            (2 * Real.log (0 : ℝ))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤
            (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
            (2 * Real.log (0 : ℝ))) ∧
          (1 - (1 / 2 : ℝ)) * (2 * Real.log (0 : ℝ) /
            (-Real.log (1 - (0 : ℝ) / (n : ℝ)))) ≤ (G.indepNum : ℝ) ∧
          (G.indepNum : ℝ) ≤
            (1 + (1 / 2 : ℝ)) * (2 * Real.log (0 : ℝ) /
            (-Real.log (1 - (0 : ℝ) / (n : ℝ))))} = 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hnull :
        uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ 0)
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
              (2 * Real.log (0 : ℝ))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (0 : ℝ) / (n : ℝ))) /
              (2 * Real.log (0 : ℝ))) ∧
            (1 - (1 / 2 : ℝ)) * (2 * Real.log (0 : ℝ) /
              (-Real.log (1 - (0 : ℝ) / (n : ℝ)))) ≤ (G.indepNum : ℝ) ∧
            (G.indepNum : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * (2 * Real.log (0 : ℝ) /
              (-Real.log (1 - (0 : ℝ) / (n : ℝ))))} = 0 :=
      measure_mono_null (fun _ hG ↦ hG.2.1) (uniformPrescribedDegreeMeasure_const_zero_null hn)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have ht0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 1) :=
    ht.congr' hev
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) ht0)

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 8 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hpow : (Real.exp (2 / 3 : ℝ)) ^ 3 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp (2 / 3 : ℝ) < 2 := by
    by_contra hle
    push Not at hle
    have hcube : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := by gcongr
    rw [hpow] at hcube
    linarith
  rw [← Real.exp_lt_exp]
  simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hlt

/-- Non-degenerate sharpness of `Filter.Tendsto r Filter.atTop Filter.atTop` avoiding any
`log 0` or division-by-zero totalization: when `r = fun _ ↦ 2`, `Even (2 * n)` holds for all `n`
and `2 ≤ C * Real.log n` holds eventually, yet every `2`-regular graph on `n ≥ 20` vertices has
`2 ≤ G.chromaticNumber.toNat` while `(1 + 1/8) * (n * (-log (1 - 2 / n)) / (2 * log 2)) < 2`. -/
theorem not_tendsto_friezeLuczak_cfrr_of_const_two :
    ¬ Filter.Tendsto
      (fun n ↦
        (uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ 2)).real
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 8 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) /
              (2 * Real.log (2 : ℝ))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 8 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) /
              (2 * Real.log (2 : ℝ))) ∧
            (1 - (1 / 8 : ℝ)) * (2 * Real.log (2 : ℝ) /
              (-Real.log (1 - (2 : ℝ) / (n : ℝ)))) ≤ (G.indepNum : ℝ) ∧
            (G.indepNum : ℝ) ≤
              (1 + (1 / 8 : ℝ)) * (2 * Real.log (2 : ℝ) /
              (-Real.log (1 - (2 : ℝ) / (n : ℝ))))})
      Filter.atTop (nhds 1) := by
  intro ht
  have hev : ∀ᶠ n in Filter.atTop,
      (uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ 2)).real
        {G : SimpleGraph (Fin n) |
          (1 - (1 / 8 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) /
            (2 * Real.log (2 : ℝ))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤
            (1 + (1 / 8 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) /
            (2 * Real.log (2 : ℝ))) ∧
          (1 - (1 / 8 : ℝ)) * (2 * Real.log (2 : ℝ) /
            (-Real.log (1 - (2 : ℝ) / (n : ℝ)))) ≤ (G.indepNum : ℝ) ∧
          (G.indepNum : ℝ) ≤
            (1 + (1 / 8 : ℝ)) * (2 * Real.log (2 : ℝ) /
            (-Real.log (1 - (2 : ℝ) / (n : ℝ))))} = 0 := by
    refine Filter.eventually_atTop.mpr ⟨20, fun n hn ↦ ?_⟩
    have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 1 - (2 : ℝ) / (n : ℝ) := by
      have : (2 : ℝ) / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hneglog : -Real.log (1 - (2 : ℝ) / (n : ℝ)) ≤ 2 / ((n : ℝ) - 2) := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
      have hsub : (1 - (2 : ℝ) / (n : ℝ))⁻¹ - 1 = 2 / ((n : ℝ) - 2) := by
        field_simp [hn0, hn2]
        ring
      linarith
    have hnum : (n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) ≤ 20 / 9 := by
      have h1 : (n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) ≤
          (n : ℝ) * (2 / ((n : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left hneglog (by linarith)
      have h2 : (n : ℝ) * (2 / ((n : ℝ) - 2)) ≤ 20 / 9 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      exact h1.trans h2
    have hlog2 : (4 / 3 : ℝ) < 2 * Real.log 2 := by linarith [two_thirds_lt_log_two]
    have hrhs : (1 + (1 / 8 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) /
        (2 * Real.log (2 : ℝ))) < 2 := by
      have hdiv : (n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) / (2 * Real.log 2) <
          (20 / 9) / (4 / 3) := by
        have hlt_den : (20 / 9 : ℝ) / (2 * Real.log 2) < (20 / 9 : ℝ) / (4 / 3) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog2
        have hle_num : (n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) / (2 * Real.log 2) ≤
            (20 / 9 : ℝ) / (2 * Real.log 2) :=
          div_le_div_of_nonneg_right hnum (by linarith)
        exact hle_num.trans_lt hlt_den
      nlinarith
    have hinter :
        prescribedDegreeSet (fun _ : Fin n ↦ 2) ∩
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 8 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) /
              (2 * Real.log (2 : ℝ))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 8 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (2 : ℝ) / (n : ℝ))) /
              (2 * Real.log (2 : ℝ))) ∧
            (1 - (1 / 8 : ℝ)) * (2 * Real.log (2 : ℝ) /
              (-Real.log (1 - (2 : ℝ) / (n : ℝ)))) ≤ (G.indepNum : ℝ) ∧
            (G.indepNum : ℝ) ≤
              (1 + (1 / 8 : ℝ)) * (2 * Real.log (2 : ℝ) /
              (-Real.log (1 - (2 : ℝ) / (n : ℝ))))} = ∅ := by
      ext G
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hG _ hchi _ _
      classical
      have hdeg0 : G.degree ⟨0, by omega⟩ = 2 :=
        mem_prescribedDegreeSet_iff_degree.mp hG ⟨0, by omega⟩
      have hpos_deg : 0 < #(G.neighborFinset ⟨0, by omega⟩) := by
        rw [card_neighborFinset_eq_degree, hdeg0]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_deg
      have hadj : G.Adj ⟨0, by omega⟩ v := (G.mem_neighborFinset _ _).mp hv
      have hnot1 : ¬ G.Colorable 1 := by
        intro ⟨C⟩
        have hne := C.valid hadj
        exact hne (Subsingleton.elim _ _)
      have hnot_le1 : ¬ G.chromaticNumber ≤ (1 : ℕ∞) := fun h ↦
        hnot1 (chromaticNumber_le_iff_colorable.mp (by simpa using h))
      have hne_top : G.chromaticNumber ≠ ⊤ :=
        (G.colorable_of_fintype.chromaticNumber_le.trans_lt
          (by rw [Fintype.card_fin]; exact ENat.natCast_lt_top n)).ne
      have htoNat : 2 ≤ G.chromaticNumber.toNat := by
        by_contra hlt
        have hle1 : G.chromaticNumber.toNat ≤ 1 := by omega
        exact hnot_le1 (by rw [← ENat.natCast_toNat hne_top]; exact_mod_cast hle1)
      have htoNatR : (2 : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by exact_mod_cast htoNat
      linarith
    rw [measureReal_def, uniformPrescribedDegreeMeasure_def,
      (ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)).mpr hinter, ENNReal.toReal_zero]
  have ht0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 1) :=
    ht.congr' hev
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) ht0)

/-- By the handshaking lemma, any degree sequence on a finite vertex type with odd degree sum
admits no realizing simple graph: `prescribedDegreeSet d = ∅`. -/
theorem prescribedDegreeSet_eq_empty_of_odd_sum {V : Type*} [Fintype V] {d : V → ℕ}
    (hodd : Odd (∑ v : V, d v)) : prescribedDegreeSet d = ∅ := by
  classical
  ext G
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hG
  have hdeg : ∀ v, G.degree v = d v := mem_prescribedDegreeSet_iff_degree.mp hG
  have hsum : ∑ v : V, d v = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun v _ ↦ (hdeg v).symm
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Sharpness of the handshaking parity condition `Even (r n * n)`: when `r = fun _ ↦ 1` on an
odd number `2 * k + 1` of vertices, `uniformPrescribedDegreeMeasure (fun _ : Fin (2 * k + 1) ↦ 1)`
is the zero measure. -/
theorem uniformPrescribedDegreeMeasure_odd_one_eq_zero (k : ℕ) :
    uniformPrescribedDegreeMeasure (fun _ : Fin (2 * k + 1) ↦ 1) = 0 := by
  have hodd : Odd (∑ _ : Fin (2 * k + 1), 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact ⟨k, rfl⟩
  rw [uniformPrescribedDegreeMeasure_def, prescribedDegreeSet_eq_empty_of_odd_sum hodd,
    ProbabilityTheory.uniformOn_empty_meas]

end SharpnessCounterexamples

end SimpleGraph
