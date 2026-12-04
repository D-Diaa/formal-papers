module

public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Concentration.BernoulliRate

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.ColorabilityThreshold
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DeletionLimit
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.ImproperChromatic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseChromatic
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Chromatic Asymptotics, Improper Colorability, and Edge-Deletion Limits for Random Graphs

This module establishes the asymptotic theory of chromatic numbers, defective (improper)
chromatic numbers, sharp $k$-colorability thresholds, and $k$-colorability edge-deletion limits
for the binomial random graph `G(Fin n, p)` and the uniform `m`-edge Erdős–Rényi random graph
`SimpleGraph.uniformRandom (Fin n) m`.

All theorems in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Chromatic, improper chromatic, threshold, and edge-deletion pillars**:
   - `SimpleGraph.luczak_binomialRandom_chromaticNumber`: Bollobás–Matula–Kučera–Łuczak
     asymptotic concentration of `G.chromaticNumber` around
     `(n * (-log (1 - p n))) / (2 * log (n * p n))` for `p n ≤ 1 - c₀` and `n * p n → ∞`.
   - `SimpleGraph.kangMcDiarmid_binomialRandom_improperChromaticNumber`: Kang–McDiarmid asymptotic
     concentration of `G.improperChromaticNumber (t n)` around
     `n / (ProbabilityTheory.kappaRoot p τ * log n)` when `t n / log n → τ ≥ 0`.
   - `SimpleGraph.achlioptasFriedgut_colorability_threshold`: Achlioptas–Friedgut sharp threshold
     for `G.Colorable k` (`3 ≤ k`) in `G(Fin n, d / n)`.
   - `SimpleGraph.bayatiGamarnikTetali_deletionNumber_limit`: Bayati–Gamarnik–Tetali interpolation
     scaling limit for `(G.deletionNumber k : ℝ) / n` under `uniformRandom (Fin n) ⌊d * n / 2⌋₊`.
2. **Independence-number upper bound and sharpness counterexamples**:
   - `SimpleGraph.tendsto_binomialRandom_real_indepNum_le`: first-moment asymptotic upper bound
     on `G.indepNum` in `G(Fin n, p n)` for `p n ≤ 1 - c₀` and `n * p n → ∞`.
   - `SimpleGraph.not_tendsto_luczak_of_prob_one`,
     `SimpleGraph.not_tendsto_luczak_of_prob_zero`,
     `SimpleGraph.not_tendsto_luczak_of_tendsto_one`: hypothesis-sharpness counterexamples
     demonstrating failure of Łuczak's chromatic-number asymptotic when `p n ≤ 1 - c₀` or
     `n * p n → ∞` is dropped.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

namespace SimpleGraph

/-! ### 1. Published Chromatic, Threshold, and Edge-Deletion Pillars -/

section Pillars

/-- **Bollobás–Matula–Kučera–Łuczak chromatic-number asymptotic for `G(n, p)`**: for any
`0 < c₀ < 1`, if `p : ℕ → unitInterval` satisfies `p n ≤ 1 - c₀` eventually and
`n * p n → +∞`, then for every `ε > 0`, the `G(Fin n, p n)`-probability that `G.chromaticNumber`
lies within `(1 ± ε) * (n * (-log (1 - p n))) / (2 * log (n * p n))` converges to `1`.

Citation: B. Bollobás, *The chromatic number of random graphs*, Combinatorica **8**(1) (1988),
49–55; D. Matula and L. Kučera, *An expose-and-merge algorithm and the chromatic number of a
random graph*, in *Random Graphs '87* (Wiley, 1990), 175–187; T. Łuczak, *The chromatic number
of random graphs*, Combinatorica **11**(1) (1991), 45–54. -/
theorem luczak_binomialRandom_chromaticNumber :
    ∀ {c₀ : ℝ}, 0 < c₀ → c₀ < 1 →
    ∀ (p : ℕ → unitInterval),
      (∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ 1 - c₀) →
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop →
      ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun n ↦
          (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) |
              (1 - ε) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
                (2 * Real.log ((n : ℝ) * (p n : ℝ)))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
              (G.chromaticNumber.toNat : ℝ) ≤
                (1 + ε) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
                (2 * Real.log ((n : ℝ) * (p n : ℝ))))})
        Filter.atTop (nhds 1) :=
  PaperLib.SimpleGraph.luczak_binomialRandom_chromaticNumber_aux

/-- **Kang–McDiarmid asymptotic for the `t`-improper chromatic number of `G(n, p)`**: for fixed
`p ∈ (0, 1)`, `τ ≥ 0`, and `t : ℕ → ℕ` with `t n / log n → τ`, the `G(Fin n, p)`-probability
that `G.improperChromaticNumber (t n)` lies within
`(1 ± ε) * (n / (kappaRoot p τ * log n))` converges to `1` for every `ε > 0`.

Citation: R. J. Kang and C. McDiarmid, *The $t$-improper chromatic number of random graphs*,
Combin. Probab. Comput. **19**(1) (2010), 87–98, Theorem 2. -/
theorem kangMcDiarmid_binomialRandom_improperChromaticNumber :
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
    ∀ {τ : ℝ}, 0 ≤ τ →
    ∀ (t : ℕ → ℕ),
      Filter.Tendsto (fun n ↦ (t n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds τ) →
      ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun n ↦
          (G(Fin n, p)).real
            {G : SimpleGraph (Fin n) |
              (1 - ε) * ((n : ℝ) /
                (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ))) ≤
                ((G.improperChromaticNumber (t n)).toNat : ℝ) ∧
              ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
                (1 + ε) * ((n : ℝ) /
                (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ)))})
        Filter.atTop (nhds 1) :=
  PaperLib.SimpleGraph.kangMcDiarmid_binomialRandom_improperChromaticNumber_aux

/-- **Achlioptas–Friedgut sharp threshold for `k`-colorability**: for every `k ≥ 3`, there exists
a threshold sequence `d : ℕ → ℝ` eventually bounded in `[1, 2 * k * log k + 1]` such that for
every `η ∈ (0, 1)`, `G(Fin n, (d n - η) / n)` is asymptotically almost surely `k`-colorable while
`G(Fin n, (d n + η) / n)` is asymptotically almost surely not `k`-colorable.

Citation: D. Achlioptas and E. Friedgut, *A sharp threshold for $k$-colorability*, Random
Structures Algorithms **14**(1) (1999), 63–70, Theorem 1.1. -/
theorem achlioptasFriedgut_colorability_threshold :
    ∀ {k : ℕ}, 3 ≤ k →
      ∃ d : ℕ → ℝ,
        (∀ᶠ n in Filter.atTop,
          1 ≤ d n ∧ d n ≤ 2 * (k : ℝ) * Real.log (k : ℝ) + 1) ∧
        (∀ {η : ℝ}, 0 < η → η < 1 →
          Filter.Tendsto
            (fun n ↦
              (G(Fin n, Set.projIcc (0 : ℝ) 1 zero_le_one ((d n - η) / (n : ℝ)))).real
                {G : SimpleGraph (Fin n) | G.Colorable k})
            Filter.atTop (nhds 1) ∧
          Filter.Tendsto
            (fun n ↦
              (G(Fin n, Set.projIcc (0 : ℝ) 1 zero_le_one ((d n + η) / (n : ℝ)))).real
                {G : SimpleGraph (Fin n) | ¬ G.Colorable k})
            Filter.atTop (nhds 1)) :=
  fun hk ↦ PaperLib.SimpleGraph.achlioptasFriedgut_colorability_threshold_aux hk

/-- **Bayati–Gamarnik–Tetali scaling limit for the `k`-colorability edge-deletion number**: for
every `k ≥ 3`, there exist a continuous scaling function `ψ : ℝ → ℝ` on `(0, ∞)` and a critical
density `dStar > 0` with `ψ = 0` on `(0, dStar]` and `ψ > 0` on `(dStar, ∞)` such that under the
uniform random graph `uniformRandom (Fin n) ⌊d * n / 2⌋₊`, `(G.deletionNumber k : ℝ) / n`
converges in probability to `ψ d` for every `d > 0`.

Citation: M. Bayati, D. Gamarnik, and P. Tetali, *Combinatorial approach to the interpolation
method and scaling limits in sparse random graphs*, Ann. Probab. **41**(6) (2013), 4080–4115,
Theorem 1 and Corollary 1. -/
theorem bayatiGamarnikTetali_deletionNumber_limit :
    ∀ {k : ℕ}, 3 ≤ k →
      ∃ (ψ : ℝ → ℝ) (dStar : ℝ),
        0 < dStar ∧
        ContinuousOn ψ (Set.Ioi 0) ∧
        (∀ d ∈ Set.Ioc 0 dStar, ψ d = 0) ∧
        (∀ d ∈ Set.Ioi dStar, 0 < ψ d) ∧
        (∀ d ∈ Set.Ioi 0, ∀ {ε : ℝ}, 0 < ε →
          Filter.Tendsto
            (fun n ↦
              (uniformRandom (Fin n) ⌊d * (n : ℝ) / 2⌋₊).real
                {G : SimpleGraph (Fin n) |
                  |(G.deletionNumber k : ℝ) / (n : ℝ) - ψ d| ≤ ε})
            Filter.atTop (nhds 1)) :=
  fun hk ↦ PaperLib.SimpleGraph.bayatiGamarnikTetali_deletionNumber_limit_aux hk

end Pillars

/-! ### 2. First-Moment Upper Bound on the Independence Number of `G(n, p)` -/

section IndepNumUpper

private def cliqueGraphOn {V : Type*} (s : Finset V) : SimpleGraph V where
  Adj u v := u ∈ s ∧ v ∈ s ∧ u ≠ v
  symm := ⟨fun _ _ ⟨hu, hv, hne⟩ ↦ ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl⟩

private lemma cliqueGraphOn_edgeSet_finite {V : Type*} (s : Finset V) :
    (cliqueGraphOn s).edgeSet.Finite := by
  classical
  have hsub : (cliqueGraphOn s).edgeSet ⊆
      (Sym2.map Subtype.val) '' ((⊤ : SimpleGraph s).edgeFinset : Set (Sym2 s)) := by
    rintro e he
    induction e using Sym2.ind with | _ u v =>
    rcases (show u ∈ s ∧ v ∈ s ∧ u ≠ v from he) with ⟨hu, hv, hne⟩
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    simp only [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, top_adj, ne_eq, Subtype.mk.injEq]
    exact hne
  exact ((Finset.finite_toSet _).image _).subset hsub

private lemma edgeSet_ncard_cliqueGraphOn {V : Type*} (s : Finset V) :
    (cliqueGraphOn s).edgeSet.ncard = s.card.choose 2 := by
  classical
  have hfin : (cliqueGraphOn s).edgeSet.Finite := cliqueGraphOn_edgeSet_finite s
  have heq : hfin.toFinset =
      (⊤ : SimpleGraph s).edgeFinset.map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Set.Finite.mem_toFinset, mem_edgeSet, Finset.mem_map, Function.Embedding.coeFn_mk,
      mem_edgeFinset]
    have hadj : (cliqueGraphOn s).Adj u v ↔ u ∈ s ∧ v ∈ s ∧ u ≠ v := Iff.rfl
    rw [hadj]
    refine ⟨fun ⟨hu, hv, hne⟩ ↦ ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩, ?_⟩
    · simp only [mem_edgeSet, top_adj, ne_eq, Subtype.mk.injEq]
      exact hne
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      simp only [mem_edgeSet, top_adj, ne_eq] at he'
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine ⟨hx ▸ x.2, hy ▸ y.2, ?_⟩
        intro huv
        exact he' (Subtype.ext (hx.trans (huv.trans hy.symm)))
      · refine ⟨hy ▸ y.2, hx ▸ x.2, ?_⟩
        intro huv
        exact he' (Subtype.ext (hx.trans (huv.symm.trans hy.symm)))
  rw [Set.ncard_eq_toFinset_card _ hfin, heq, Finset.card_map,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private lemma disjoint_cliqueGraphOn_iff {V : Type*} (s : Finset V) (G : SimpleGraph V) :
    Disjoint (cliqueGraphOn s) G ↔ G.IsIndepSet (s : Set V) := by
  rw [disjoint_iff, SimpleGraph.ext_iff, funext_iff]
  simp only [funext_iff, inf_adj, bot_adj, eq_iff_iff, iff_false, not_and]
  have hadj_def : ∀ u v : V, (cliqueGraphOn s).Adj u v ↔ u ∈ s ∧ v ∈ s ∧ u ≠ v :=
    fun _ _ ↦ Iff.rfl
  constructor
  · intro h u hu v hv hne hadj
    exact h u v ((hadj_def u v).mpr ⟨hu, hv, hne⟩) hadj
  · intro h u v huv hadj
    rcases (hadj_def u v).mp huv with ⟨hu, hv, hne⟩
    exact h hu hv hne hadj

private lemma binomialRandom_real_isIndepSet_finset {V : Type*} [Countable V]
    (p : unitInterval) (s : Finset V) :
    (G(V, p)).real {G : SimpleGraph V | G.IsIndepSet (s : Set V)} =
      (1 - (p : ℝ)) ^ (s.card.choose 2) := by
  have heq : {G : SimpleGraph V | G.IsIndepSet (s : Set V)} =
      {G : SimpleGraph V | Disjoint (cliqueGraphOn s) G} := by
    ext G
    exact (disjoint_cliqueGraphOn_iff s G).symm
  rw [heq, binomialRandom_real_disjoint p (cliqueGraphOn_edgeSet_finite s),
    edgeSet_ncard_cliqueGraphOn]

private lemma binomialRandom_real_indepNum_ge_le {V : Type*} [Fintype V] (p : unitInterval)
    (k : ℕ) :
    (G(V, p)).real {G : SimpleGraph V | k ≤ G.indepNum} ≤
      ((Fintype.card V).choose k : ℝ) * (1 - (p : ℝ)) ^ (k.choose 2) := by
  classical
  let P : Finset (Finset V) := (Finset.univ : Finset V).powersetCard k
  have hsub : {G : SimpleGraph V | k ≤ G.indepNum} ⊆
      ⋃ s ∈ P, {G : SimpleGraph V | G.IsIndepSet (s : Set V)} := by
    intro G hG
    obtain ⟨t, ht_ind, ht_card⟩ := G.exists_isNIndepSet_indepNum
    have hk_le : k ≤ t.card := ht_card ▸ hG
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hk_le
    refine Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩,
      ?_⟩
    exact ht_ind.mono (Finset.coe_subset.mpr hs_sub)
  have hmono : (G(V, p)).real {G : SimpleGraph V | k ≤ G.indepNum} ≤
      (G(V, p)).real (⋃ s ∈ P, {G : SimpleGraph V | G.IsIndepSet (s : Set V)}) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hunion : (G(V, p)).real (⋃ s ∈ P, {G : SimpleGraph V | G.IsIndepSet (s : Set V)}) ≤
      ∑ s ∈ P, (G(V, p)).real {G : SimpleGraph V | G.IsIndepSet (s : Set V)} := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      (measure_biUnion_finset_le P _)).trans_eq ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  have hsum : ∑ s ∈ P, (G(V, p)).real {G : SimpleGraph V | G.IsIndepSet (s : Set V)} =
      ((Fintype.card V).choose k : ℝ) * (1 - (p : ℝ)) ^ (k.choose 2) := by
    have hcongr : ∑ s ∈ P, (G(V, p)).real {G : SimpleGraph V | G.IsIndepSet (s : Set V)} =
        ∑ _s ∈ P, (1 - (p : ℝ)) ^ (k.choose 2) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [binomialRandom_real_isIndepSet_finset, (Finset.mem_powersetCard.mp hs).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
  exact hmono.trans (hunion.trans_eq hsum)

private lemma choose_le_exp_mul_div_pow {n k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hstirl : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
    have h1 : (1 : ℝ) ≤ √(2 * Real.pi * (k : ℝ)) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.two_le_pi]
    have h2 : 0 ≤ ((k : ℝ) / Real.exp 1) ^ k := by positivity
    calc
      ((k : ℝ) / Real.exp 1) ^ k = 1 * ((k : ℝ) / Real.exp 1) ^ k := (one_mul _).symm
      _ ≤ √(2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (k.factorial : ℝ) := Stirling.le_factorial_stirling k
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc
    _ ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k := by gcongr
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
      rw [div_pow, div_pow, div_div_eq_mul_div, mul_pow, mul_comm ((n : ℝ) ^ k)]

/-- **First-moment asymptotic upper bound on `G.indepNum` in `G(n, p)`**: for any `0 < c₀ < 1`,
if `p : ℕ → unitInterval` satisfies `p n ≤ 1 - c₀` eventually and `n * p n → +∞`, then for
every `ε > 0`, the `G(Fin n, p n)`-probability that
`G.indepNum ≤ (1 + ε) * (2 * log (n * p n) / (-log (1 - p n)))` converges to `1`. -/
theorem tendsto_binomialRandom_real_indepNum_le {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1)
    (p : ℕ → unitInterval) (hp_ub : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ 1 - c₀)
    (hp_np : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) |
            (G.indepNum : ℝ) ≤
              (1 + ε) * (2 * Real.log ((n : ℝ) * (p n : ℝ)) / (-Real.log (1 - (p n : ℝ))))})
      Filter.atTop (nhds 1) := by
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) * (p n : ℝ)
  let L : ℕ → ℝ := fun n ↦ -Real.log (1 - (p n : ℝ))
  let u : ℕ → ℝ := fun n ↦ (1 + ε) * (2 * Real.log (M n) / L n)
  let k : ℕ → ℕ := fun n ↦ ⌊u n⌋₊ + 1
  have hlogM_top : Filter.Tendsto (fun n ↦ Real.log (M n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hp_np
  have hL_ub : ∀ᶠ n in Filter.atTop, L n ≤ -Real.log c₀ := by
    filter_upwards [hp_ub] with n hn
    have h1p_ge : c₀ ≤ 1 - (p n : ℝ) := by linarith
    exact neg_le_neg (Real.log_le_log hc₀ h1p_ge)
  let C : ℝ := Real.log (Real.exp 1 / (2 * (1 + ε) * c₀)) + (-Real.log c₀) / 2
  have hC_ev : ∀ᶠ n in Filter.atTop, C - ε * Real.log (M n) ≤ -1 := by
    have htop : Filter.Tendsto (fun n ↦ ε * Real.log (M n)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hε hlogM_top
    filter_upwards [htop.eventually_ge_atTop (C + 1)] with n hn
    linarith
  have hM_ev : ∀ᶠ n in Filter.atTop, Real.exp 1 ≤ M n :=
    hp_np.eventually_ge_atTop (Real.exp 1)
  have hk_top : Filter.Tendsto k Filter.atTop Filter.atTop := by
    have hLc_pos : 0 < -Real.log c₀ := neg_pos.mpr (Real.log_neg hc₀ hc₁)
    have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop := by
      have hscale : Filter.Tendsto
          (fun n ↦ (1 + ε) * (2 * Real.log (M n) / (-Real.log c₀))) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity)
          ((Filter.Tendsto.const_mul_atTop (by norm_num) hlogM_top).atTop_div_const hLc_pos)
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscale
      filter_upwards [hp_ub, hM_ev, hL_ub] with n hpub hM hLub
      have hM_pos : 0 < M n := (Real.exp_pos 1).trans_le hM
      have hn_pos : (0 : ℝ) < n := by
        by_contra! hn0
        have hn_eq : (n : ℝ) = 0 := le_antisymm hn0 (Nat.cast_nonneg n)
        simp [M, hn_eq] at hM_pos
      have hp_pos : (0 : ℝ) < (p n : ℝ) := by
        by_contra! hp0
        have hp_le0 : M n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hp0
        linarith
      have hp_lt1 : (p n : ℝ) < 1 := hpub.trans_lt (by linarith)
      have hL_pos : 0 < L n := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp_lt1) (by linarith))
      have hlogM_nn : 0 ≤ Real.log (M n) := by
        have h1 : (1 : ℝ) ≤ M n := (le_of_lt (by linarith [Real.add_one_lt_exp (one_ne_zero)] :
          (1 : ℝ) < Real.exp 1)).trans hM
        exact Real.log_nonneg h1
      dsimp only [u]
      gcongr
    have hfloor_top : Filter.Tendsto (fun n ↦ ⌊u n⌋₊) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun N ↦ by
        filter_upwards [hu_top.eventually_ge_atTop (N : ℝ)] with n hn
        exact Nat.le_floor hn
    exact Filter.tendsto_atTop_mono (fun n ↦ Nat.le_succ _) hfloor_top
  have hbad_le : ∀ᶠ n in Filter.atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)} ≤
        Real.exp (-(k n : ℝ)) := by
    filter_upwards [hp_ub, hM_ev, hL_ub, hC_ev] with n hpub hM hLub hC
    have hM_pos : 0 < M n := (Real.exp_pos 1).trans_le hM
    have hn_pos : (0 : ℝ) < n := by
      by_contra! hn0
      have hn_eq : (n : ℝ) = 0 := le_antisymm hn0 (Nat.cast_nonneg n)
      simp [M, hn_eq] at hM_pos
    have hp_pos : (0 : ℝ) < (p n : ℝ) := by
      by_contra! hp0
      have hp_le0 : M n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hp0
      linarith
    have hp_lt1 : (p n : ℝ) < 1 := hpub.trans_lt (by linarith)
    have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
    have hL_pos : 0 < L n := neg_pos.mpr (Real.log_neg h1p_pos (by linarith))
    have hlogM_ge1 : 1 ≤ Real.log (M n) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hM
    have hu_pos : 0 < u n := by dsimp only [u]; positivity
    have hsub_ev : {G : SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)} ⊆
        {G : SimpleGraph (Fin n) | k n ≤ G.indepNum} := by
      intro G hG
      change u n < (G.indepNum : ℝ) at hG
      exact (Nat.floor_lt hu_pos.le).mpr hG
    have hprob_le : (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)} ≤
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | k n ≤ G.indepNum} :=
      measureReal_mono hsub_ev
    have hfirst := binomialRandom_real_indepNum_ge_le (V := Fin n) (p n) (k n)
    rw [Fintype.card_fin] at hfirst
    have hchoose_le := choose_le_exp_mul_div_pow (n := n) (k := k n) (Nat.le_add_left 1 _)
    have h1p_exp : (1 - (p n : ℝ)) ^ ((k n).choose 2) =
        Real.exp (-(((k n).choose 2 : ℝ) * L n)) := by
      have h1p_eq : 1 - (p n : ℝ) = Real.exp (-L n) := by
        dsimp only [L]
        rw [neg_neg, Real.exp_log h1p_pos]
      rw [h1p_eq, ← Real.exp_nat_mul]
      congr 1
      ring
    have hpow_exp : (Real.exp 1 * (n : ℝ) / (k n : ℝ)) ^ (k n) =
        Real.exp ((k n : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hchoose2_real : (((k n).choose 2 : ℕ) : ℝ) = (k n : ℝ) * ((k n : ℝ) - 1) / 2 := by
      rw [Nat.cast_choose_two]
    have hL_le_p : L n ≤ (p n : ℝ) / c₀ := by
      have h1 : L n = Real.log ((1 - (p n : ℝ))⁻¹) := by
        dsimp only [L]
        rw [Real.log_inv]
      have h2 : Real.log ((1 - (p n : ℝ))⁻¹) ≤ (1 - (p n : ℝ))⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)
      have h3 : (1 - (p n : ℝ))⁻¹ - 1 = (p n : ℝ) / (1 - (p n : ℝ)) := by
        field_simp [h1p_pos.ne']
        ring
      have h4 : (p n : ℝ) / (1 - (p n : ℝ)) ≤ (p n : ℝ) / c₀ := by
        gcongr
        linarith
      linarith
    have hu_lt_k : u n < (k n : ℝ) := by
      simpa [k] using Nat.lt_floor_add_one (u n)
    have hfrac_le : Real.exp 1 * (n : ℝ) / (k n : ℝ) ≤
        (Real.exp 1 / (2 * (1 + ε) * c₀)) * M n := by
      have h1 : Real.exp 1 * (n : ℝ) / (k n : ℝ) ≤ Real.exp 1 * (n : ℝ) / u n :=
        div_le_div_of_nonneg_left (by positivity) hu_pos hu_lt_k.le
      have h2 : Real.exp 1 * (n : ℝ) / u n =
          Real.exp 1 * ((n : ℝ) * L n) / (2 * (1 + ε) * Real.log (M n)) := by
        dsimp only [u]
        field_simp [hL_pos.ne', hlogM_ge1.trans_lt' zero_lt_one |>.ne']
      have h3 : Real.exp 1 * ((n : ℝ) * L n) / (2 * (1 + ε) * Real.log (M n)) ≤
          Real.exp 1 * ((n : ℝ) * ((p n : ℝ) / c₀)) / (2 * (1 + ε) * 1) := by
        gcongr
      have h4 : Real.exp 1 * ((n : ℝ) * ((p n : ℝ) / c₀)) / (2 * (1 + ε) * 1) =
          (Real.exp 1 / (2 * (1 + ε) * c₀)) * M n := by
        dsimp only [M]
        field_simp [hc₀.ne', (by positivity : (2 : ℝ) * (1 + ε) ≠ 0)]
      linarith
    have hlog_frac_le : Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) ≤
        Real.log (Real.exp 1 / (2 * (1 + ε) * c₀)) + Real.log (M n) := by
      rw [← Real.log_mul (by positivity) hM_pos.ne']
      exact Real.log_le_log (by positivity) hfrac_le
    have hkl_ge : (1 + ε) * Real.log (M n) - (-Real.log c₀) / 2 ≤
        ((k n : ℝ) - 1) / 2 * L n := by
      have hk_ge_u : (1 + ε) * Real.log (M n) ≤ (k n : ℝ) / 2 * L n := by
        have hmul : u n * L n ≤ (k n : ℝ) * L n := mul_le_mul_of_nonneg_right hu_lt_k.le hL_pos.le
        have huL : u n * L n = 2 * ((1 + ε) * Real.log (M n)) := by
          dsimp only [u]
          field_simp [hL_pos.ne']
        linarith
      linarith
    have hinner : Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) - ((k n : ℝ) - 1) / 2 * L n ≤
        -1 := by
      dsimp only [C] at hC
      linarith
    have hexp_arg : (k n : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) -
        (((k n).choose 2 : ℕ) : ℝ) * L n ≤ -(k n : ℝ) := by
      rw [hchoose2_real]
      have heq : (k n : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) -
          (k n : ℝ) * ((k n : ℝ) - 1) / 2 * L n =
          (k n : ℝ) * (Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) -
            ((k n : ℝ) - 1) / 2 * L n) := by ring
      rw [heq]
      nlinarith
    calc
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)}
        ≤ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | k n ≤ G.indepNum} := hprob_le
      _ ≤ (n.choose (k n) : ℝ) * (1 - (p n : ℝ)) ^ ((k n).choose 2) := hfirst
      _ ≤ (Real.exp 1 * (n : ℝ) / (k n : ℝ)) ^ (k n) * (1 - (p n : ℝ)) ^ ((k n).choose 2) := by
          gcongr
      _ = Real.exp ((k n : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k n : ℝ)) -
            (((k n).choose 2 : ℕ) : ℝ) * L n) := by
          rw [hpow_exp, h1p_exp, ← Real.exp_add]
          congr 1
      _ ≤ Real.exp (-(k n : ℝ)) := Real.exp_le_exp.mpr hexp_arg
  have hexp_zero : Filter.Tendsto (fun n ↦ Real.exp (-(k n : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hk_top))
  have hbad_zero : Filter.Tendsto
      (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)})
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hbad_le
  have hcompl : (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (G.indepNum : ℝ) ≤ u n}) =
      fun n ↦ 1 - (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)} := by
    funext n
    have hset : ({G : SimpleGraph (Fin n) | u n < (G.indepNum : ℝ)}) =
        ({G : SimpleGraph (Fin n) | (G.indepNum : ℝ) ≤ u n})ᶜ := by
      ext G
      simp [not_le]
    rw [hset, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
    exact (sub_sub_cancel _ _).symm
  rw [hcompl]
  simpa using tendsto_const_nhds.sub hbad_zero

end IndepNumUpper

/-! ### 3. Hypothesis-Sharpness Counterexamples for Łuczak's Theorem -/

section Sharpness

/-- **Sharpness of `p n ≤ 1 - c₀` at `p = 1`**: when `p = fun _ ↦ 1`, `n * p n → ∞` holds,
yet for every `n ≥ 1`, `G(Fin n, 1) = dirac ⊤` has chromatic number `n ≥ 1` while the Łuczak
threshold expression evaluates to `0`, so the event has probability `0` and cannot converge to `1`.
-/
theorem not_tendsto_luczak_of_prob_one :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ((1 : unitInterval) : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 1 ≤ n →
        (G(Fin n, (1 : unitInterval))).real
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
              (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ)))) ≤
              (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
              (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ))))} = 0) ∧
      ¬ Filter.Tendsto
        (fun n ↦
          (G(Fin n, (1 : unitInterval))).real
            {G : SimpleGraph (Fin n) |
              (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
                (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ)))) ≤
                (G.chromaticNumber.toNat : ℝ) ∧
              (G.chromaticNumber.toNat : ℝ) ≤
                (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
                (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ))))})
        Filter.atTop (nhds 1) := by
  have hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ((1 : unitInterval) : ℝ))
      Filter.atTop Filter.atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have hzero : ∀ n : ℕ, 1 ≤ n →
      (G(Fin n, (1 : unitInterval))).real
        {G : SimpleGraph (Fin n) |
          (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
            (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ)))) ≤
            (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤
            (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
            (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ))))} = 0 := by
    intro n hn
    rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_one,
      measureReal_def, Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    have hnot : (⊤ : SimpleGraph (Fin n)) ∉
        {G : SimpleGraph (Fin n) |
          (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
            (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ)))) ≤
            (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤
            (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
            (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ))))} := by
      have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      simp only [Set.mem_ofPred_eq, h1, sub_self, Real.log_zero, neg_zero, mul_zero, zero_div,
        chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast, not_and, not_le]
      intro _
      exact Nat.cast_pos.mpr hn
    rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  refine ⟨hnp, hzero, fun htend ↦ ?_⟩
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦
        (G(Fin n, (1 : unitInterval))).real
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
              (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ)))) ≤
              (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((1 : unitInterval) : ℝ))) /
              (2 * Real.log ((n : ℝ) * ((1 : unitInterval) : ℝ))))})
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (hzero n hn).symm⟩)
  exact zero_ne_one (tendsto_nhds_unique hconst htend)

/-- **Sharpness of `n * p n → ∞` at `p = 0`**: when `p = fun _ ↦ 0`, `(p n : ℝ) ≤ 1 - 1/2`
holds everywhere, yet for every `n ≥ 1`, `G(Fin n, 0) = dirac ⊥` has chromatic number `1` while
the Łuczak threshold expression evaluates to `0`, so the event has probability `0` and cannot
converge to `1`. -/
theorem not_tendsto_luczak_of_prob_zero :
    (∀ _n : ℕ, ((0 : unitInterval) : ℝ) ≤ 1 - (1 / 2 : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (G(Fin n, (0 : unitInterval))).real
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
              (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ)))) ≤
              (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
              (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ))))} = 0) ∧
      ¬ Filter.Tendsto
        (fun n ↦
          (G(Fin n, (0 : unitInterval))).real
            {G : SimpleGraph (Fin n) |
              (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
                (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ)))) ≤
                (G.chromaticNumber.toNat : ℝ) ∧
              (G.chromaticNumber.toNat : ℝ) ≤
                (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
                (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ))))})
        Filter.atTop (nhds 1) := by
  have hub : ∀ n : ℕ, ((0 : unitInterval) : ℝ) ≤ 1 - (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hzero : ∀ n : ℕ, 1 ≤ n →
      (G(Fin n, (0 : unitInterval))).real
        {G : SimpleGraph (Fin n) |
          (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
            (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ)))) ≤
            (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤
            (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
            (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ))))} = 0 := by
    intro n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_zero,
      measureReal_def, Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    have hnot : (⊥ : SimpleGraph (Fin n)) ∉
        {G : SimpleGraph (Fin n) |
          (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
            (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ)))) ≤
            (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤
            (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
            (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ))))} := by
      have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
      simp only [Set.mem_ofPred_eq, h0, sub_zero, Real.log_one, neg_zero, mul_zero, zero_div,
        chromaticNumber_bot, ENat.toNat_one, Nat.cast_one, not_and, not_le]
      intro _
      norm_num
    rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  refine ⟨hub, hzero, fun htend ↦ ?_⟩
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦
        (G(Fin n, (0 : unitInterval))).real
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
              (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ)))) ≤
              (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - ((0 : unitInterval) : ℝ))) /
              (2 * Real.log ((n : ℝ) * ((0 : unitInterval) : ℝ))))})
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (hzero n hn).symm⟩)
  exact zero_ne_one (tendsto_nhds_unique hconst htend)

/-- **Interior sharpness of `p n ≤ 1 - c₀`**: for the strictly interior sequence
`p n = 1 - exp (-n ^ 2)` (`0 < p n < 1` and `n * p n → +∞`), for all `n ≥ 4`, the lower
threshold `(1 / 2) * (n * (-log (1 - p n)) / (2 * log (n * p n)))` exceeds `n`, whereas every
graph on `Fin n` has `G.chromaticNumber.toNat ≤ n`. Hence the event is empty and its probability
is `0`, showing that `p n ≤ 1 - c₀` cannot be dropped even when `p n ∈ (0, 1)`. -/
theorem not_tendsto_luczak_of_tendsto_one :
    let p : ℕ → unitInterval :=
      fun n ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (1 - Real.exp (-((n : ℝ) ^ 2)))
    (∀ n : ℕ, 1 ≤ n → 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 4 ≤ n →
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
              (2 * Real.log ((n : ℝ) * (p n : ℝ)))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
              (2 * Real.log ((n : ℝ) * (p n : ℝ))))} = 0) ∧
      ¬ Filter.Tendsto
        (fun n ↦
          (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) |
              (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
                (2 * Real.log ((n : ℝ) * (p n : ℝ)))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
              (G.chromaticNumber.toNat : ℝ) ≤
                (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
                (2 * Real.log ((n : ℝ) * (p n : ℝ))))})
        Filter.atTop (nhds 1) := by
  intro p
  have hp_val : ∀ n : ℕ, 1 ≤ n → (p n : ℝ) = 1 - Real.exp (-((n : ℝ) ^ 2)) := by
    intro n hn
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hneg : -((n : ℝ) ^ 2) < 0 := by nlinarith
    have hpos : Real.exp (-((n : ℝ) ^ 2)) < 1 := Real.exp_lt_one_iff.mpr hneg
    have hnn : 0 < Real.exp (-((n : ℝ) ^ 2)) := Real.exp_pos _
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
  have hp_mem : ∀ n : ℕ, 1 ≤ n → 0 < (p n : ℝ) ∧ (p n : ℝ) < 1 := by
    intro n hn
    rw [hp_val n hn]
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hneg : -((n : ℝ) ^ 2) < 0 := by nlinarith
    have hlt1 : Real.exp (-((n : ℝ) ^ 2)) < 1 := Real.exp_lt_one_iff.mpr hneg
    exact ⟨sub_pos.mpr hlt1, sub_lt_self 1 (Real.exp_pos _)⟩
  have hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop := by
    have hhalf : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hhalf
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    dsimp only
    rw [hp_val n hn]
    have hexp_le : Real.exp (-((n : ℝ) ^ 2)) ≤ 1 / 2 := by
      have h1 : -((n : ℝ) ^ 2) ≤ -1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      calc
        Real.exp (-((n : ℝ) ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ (2 : ℝ)⁻¹ := by
          gcongr
          linarith [Real.add_one_lt_exp (one_ne_zero)]
        _ = 1 / 2 := (one_div (2 : ℝ)).symm
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hzero : ∀ n : ℕ, 4 ≤ n →
      (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
            (2 * Real.log ((n : ℝ) * (p n : ℝ)))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤
            (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
            (2 * Real.log ((n : ℝ) * (p n : ℝ))))} = 0 := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hpn : (p n : ℝ) = 1 - Real.exp (-((n : ℝ) ^ 2)) := hp_val n hn1
    have hp01 := hp_mem n hn1
    have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log ((n : ℝ) * (p n : ℝ)) := by
      apply Real.log_pos
      have hexp_le : Real.exp (-((n : ℝ) ^ 2)) ≤ 1 / 2 := by
        calc
          Real.exp (-((n : ℝ) ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
          _ ≤ 1 / 2 := by
            rw [one_div]
            gcongr
            linarith [Real.add_one_lt_exp (one_ne_zero)]
      rw [hpn]
      nlinarith
    have hlog_le : Real.log ((n : ℝ) * (p n : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (mul_pos (by linarith) hp01.1)
        (mul_le_of_le_one_right (by linarith) hp01.2.le)
    have hlog_lt_n : Real.log (n : ℝ) < n := (Real.log_le_sub_one_of_pos (by linarith)).trans_lt
      (by linarith)
    have hlb : (n : ℝ) < (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
        (2 * Real.log ((n : ℝ) * (p n : ℝ)))) := by
      rw [hpn, sub_sub_cancel, Real.log_exp, neg_neg]
      have hden_lt : 4 * Real.log ((n : ℝ) * (1 - Real.exp (-((n : ℝ) ^ 2)))) < (n : ℝ) ^ 2 := by
        rw [← hpn]
        nlinarith
      rw [show (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (n : ℝ) ^ 2 /
          (2 * Real.log ((n : ℝ) * (1 - Real.exp (-((n : ℝ) ^ 2)))))) =
          (n : ℝ) * ((n : ℝ) ^ 2 /
            (4 * Real.log ((n : ℝ) * (1 - Real.exp (-((n : ℝ) ^ 2)))))) by ring]
      rw [lt_mul_iff_one_lt_right (by linarith),
        one_lt_div (by nlinarith [hpn ▸ hlog_pos])]
      exact hden_lt
    have hemp : {G : SimpleGraph (Fin n) |
        (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
          (2 * Real.log ((n : ℝ) * (p n : ℝ)))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤
          (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
          (2 * Real.log ((n : ℝ) * (p n : ℝ))))} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hge _
      have hchi : G.chromaticNumber.toNat ≤ n := by
        have hle : G.chromaticNumber ≤ (n : ℕ∞) := by
          simpa [Fintype.card_fin] using G.chromaticNumber_le_card
        exact ENat.toNat_le_of_le_natCast hle
      have hchi_r : (G.chromaticNumber.toNat : ℝ) ≤ n := by exact_mod_cast hchi
      linarith
    rw [hemp, measureReal_empty]
  refine ⟨hp_mem, hnp, hzero, fun htend ↦ ?_⟩
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) |
            (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
              (2 * Real.log ((n : ℝ) * (p n : ℝ)))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * ((n : ℝ) * (-Real.log (1 - (p n : ℝ))) /
              (2 * Real.log ((n : ℝ) * (p n : ℝ))))})
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ (hzero n hn).symm⟩)
  exact zero_ne_one (tendsto_nhds_unique hconst htend)

end Sharpness

end SimpleGraph
