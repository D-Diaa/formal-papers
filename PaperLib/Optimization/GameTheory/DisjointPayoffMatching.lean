module

public import PaperLib.Optimization.GameTheory.DiscontinuousGame
public import PaperLib.Optimization.GameTheory.SemicontinuousPayoff

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Disjoint Payoff Matching and Mixed-Strategy Nash Equilibrium Existence

This module formalizes the disjoint payoff matching theory of Allison & Lepore (*Economic Theory*
55, 2014, pp. 765–775) under standard Lean axioms.

## Main declarations

- `GameTheory.IsDisjointPayoffMatching`: Allison & Lepore's (2014) disjoint payoff matching
  condition on pure strategy profiles.
- `GameTheory.limsup_sliceDiscontinuitySet_eq_empty_iff`,
  `GameTheory.isDisjointPayoffMatching_iff_liminf`,
  `GameTheory.isDisjointPayoffMatching_of_continuous`,
  `GameTheory.IsDisjointPayoffMatching.isPayoffSecure`: sequential and continuity
  characterizations of disjoint payoff matching and implication of pure-strategy payoff security.
- `GameTheory.exists_deviation_compact_of_isDisjointPayoffMatching`: compact continuity-slice
  deviation lemma on compact metrizable Borel spaces.
- `GameTheory.isPayoffSecure_mixedExtension_of_isDisjointPayoffMatching`: Allison & Lepore's main
  theorem showing that the mixed extension of every bounded measurable game satisfying
  `IsDisjointPayoffMatching` is payoff secure in the product weak topology.
- `GameTheory.mixedExtension_sum`,
  `GameTheory.isReciprocallyUSC_mixedExtension_of_upperSemicontinuous_sum`,
  `GameTheory.isReciprocallyUSC_mixedExtension_of_continuous_sum`,
  `GameTheory.isReciprocallyUSC_mixedExtension_of_const_sum`,
  `GameTheory.isBetterReplySecure_mixedExtension_of_isDisjointPayoffMatching`,
  `GameTheory.exists_isNashEquilibrium_mixedExtension_of_isDisjointPayoffMatching`,
  `GameTheory.exists_isNashEquilibrium_mixedExtension_of_usc_sum_of_isDisjointPayoffMatching`,
  `GameTheory.exists_isNashEquilibrium_mixedExtension_of_const_sum_of_isDisjointPayoffMatching`:
  mixed-strategy Nash equilibrium existence corollaries under disjoint payoff matching.
- `GameTheory.isDisjointPayoffMatching_nonUniformPayoffSecurePayoff`,
  `GameTheory.not_isDisjointPayoffMatching_stepZeroSumPayoff`, `GameTheory.allPayAuctionPayoff`,
  `GameTheory.exists_isNashEquilibrium_mixedExtension_allPayAuctionPayoff`: continuum separation
  and application witnesses, including the symmetric two-player all-pay auction on $[0, 1]$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GameTheory

section DisjointPayoffMatching

/-- Pointwise characterization of $\limsup_{k \to \infty} D_i(x_i^k) = \varnothing$: every opponent
profile $x_{-i}$ belongs to $D_i(x_i^k)$ for at most finitely many $k$. -/
theorem limsup_sliceDiscontinuitySet_eq_empty_iff {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι} {seq : ℕ → S i} :
    Filter.limsup (fun k ↦ sliceDiscontinuitySet u i (seq k)) atTop = ∅ ↔
      ∀ x_neg : opponentSpace S i, ∀ᶠ k in atTop, x_neg ∉ sliceDiscontinuitySet u i (seq k) := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun x_neg ↦ ?_
  rw [mem_limsup_iff_frequently_mem, Filter.not_frequently]

/-- **Disjoint Payoff Matching** (Allison & Lepore 2014): for every player $i$ and pure strategy
$x_i \in S_i$, there exists a sequence $(x_i^k)_{k \in \mathbb{N}}$ in $S_i$ that asymptotically
matches or exceeds $u_i(x_i, x_{-i})$ against every opponent profile $x_{-i}$ while satisfying
$\limsup_{k \to \infty} D_i(x_i^k) = \varnothing$. -/
def IsDisjointPayoffMatching {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (u : ι → (∀ j, S j) → ℝ) : Prop :=
  ∀ (i : ι) (x_i : S i), ∃ seq : ℕ → S i,
    (∀ (x_neg : opponentSpace S i) (ε : ℝ), 0 < ε →
      ∀ᶠ k in atTop, u i (combineStrategy i x_i x_neg) - ε <
        u i (combineStrategy i (seq k) x_neg)) ∧
    Filter.limsup (fun k ↦ sliceDiscontinuitySet u i (seq k)) atTop = ∅

/-- Definitional unfolding of `IsDisjointPayoffMatching`. -/
theorem isDisjointPayoffMatching_def {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (u : ι → (∀ j, S j) → ℝ) :
    IsDisjointPayoffMatching u = (∀ (i : ι) (x_i : S i), ∃ seq : ℕ → S i,
      (∀ (x_neg : opponentSpace S i) (ε : ℝ), 0 < ε →
        ∀ᶠ k in atTop, u i (combineStrategy i x_i x_neg) - ε <
          u i (combineStrategy i (seq k) x_neg)) ∧
      Filter.limsup (fun k ↦ sliceDiscontinuitySet u i (seq k)) atTop = ∅) := (rfl)

theorem isDisjointPayoffMatching_iff {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {u : ι → (∀ j, S j) → ℝ} :
    IsDisjointPayoffMatching u ↔ ∀ (i : ι) (x_i : S i), ∃ seq : ℕ → S i,
      (∀ (x_neg : opponentSpace S i) (ε : ℝ), 0 < ε →
        ∀ᶠ k in atTop, u i (combineStrategy i x_i x_neg) - ε <
          u i (combineStrategy i (seq k) x_neg)) ∧
      Filter.limsup (fun k ↦ sliceDiscontinuitySet u i (seq k)) atTop = ∅ := (Iff.rfl)

/-- For bounded games, `IsDisjointPayoffMatching` is equivalent to the real `Filter.liminf`
formulation $u_i(x_i, x_{-i}) \le \liminf_{k \to \infty} u_i(x_i^k, x_{-i})$ with
$\limsup_{k \to \infty} D_i(x_i^k) = \varnothing$. -/
theorem isDisjointPayoffMatching_iff_liminf {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {M : ℝ}
    (hbdd : ∀ i x, |u i x| ≤ M) :
    IsDisjointPayoffMatching u ↔ ∀ (i : ι) (x_i : S i), ∃ seq : ℕ → S i,
      (∀ x_neg : opponentSpace S i, u i (combineStrategy i x_i x_neg) ≤
        Filter.liminf (fun k ↦ u i (combineStrategy i (seq k) x_neg)) atTop) ∧
      Filter.limsup (fun k ↦ sliceDiscontinuitySet u i (seq k)) atTop = ∅ := by
  refine forall₂_congr fun i x_i ↦ exists_congr fun seq ↦ and_congr_left fun _ ↦
    forall_congr' fun x_neg ↦ ?_
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ u i (combineStrategy i (seq k) x_neg)) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨M, Eventually.of_forall
      (p := fun k ↦ u i (combineStrategy i (seq k) x_neg) ≤ M) fun k ↦ le_of_abs_le (hbdd i _)⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun k ↦ u i (combineStrategy i (seq k) x_neg)) :=
    ⟨-M, Eventually.of_forall
      (p := fun k ↦ -M ≤ u i (combineStrategy i (seq k) x_neg)) fun k ↦ neg_le_of_abs_le (hbdd i _)⟩
  constructor
  · intro h
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    have hε : 0 < u i (combineStrategy i x_i x_neg) - r := sub_pos.mpr hr
    refine le_liminf_of_le hcobdd ?_
    exact (h _ hε).mono fun k hk ↦ by linarith
  · intro h ε hε
    exact eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith) h) hbdd_below

/-- Every game with continuous payoff functions satisfies `IsDisjointPayoffMatching` via constant
sequences. -/
theorem isDisjointPayoffMatching_of_continuous {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {u : ι → (∀ j, S j) → ℝ} (hcont : ∀ i, Continuous (u i)) :
    IsDisjointPayoffMatching u := by
  intro i x_i
  refine ⟨fun _ ↦ x_i, fun x_neg ε hε ↦ Eventually.of_forall fun _ ↦ by linarith, ?_⟩
  simp [sliceDiscontinuitySet_eq_empty_of_continuous (hcont i) x_i]

/-- Disjoint payoff matching implies pure-strategy payoff security on arbitrary topological
strategy spaces. -/
theorem IsDisjointPayoffMatching.isPayoffSecure {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {u : ι → (∀ j, S j) → ℝ} (hdpm : IsDisjointPayoffMatching u) :
    IsPayoffSecure u := by
  rw [isPayoffSecure_iff_nhds_others]
  intro i x ε hε
  obtain ⟨seq, hpay, hdisc⟩ := hdpm i (x i)
  let x_neg : opponentSpace S i := fun j ↦ x j.1
  have hev₁ := hpay x_neg (ε / 2) (half_pos hε)
  have hev₂ := limsup_sliceDiscontinuitySet_eq_empty_iff.mp hdisc x_neg
  obtain ⟨k, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
  rw [notMem_sliceDiscontinuitySet_iff] at hk₂
  have hlt : u i x - ε < u i (combineStrategy i (seq k) x_neg) := by
    have hx : combineStrategy i (x i) x_neg = x := by
      simpa only [x_neg, ← opponentProfile_def] using combineStrategy_self_opponentProfile i x
    linarith [hx ▸ hk₁]
  have hW : {y_neg : opponentSpace S i |
      u i x - ε < u i (combineStrategy i (seq k) y_neg)} ∈ 𝓝 x_neg :=
    hk₂.eventually (Ioi_mem_nhds hlt)
  refine ⟨seq k, {y_neg : opponentSpace S i |
      u i x - ε < u i (combineStrategy i (seq k) y_neg)}, hW, fun y hy ↦ ?_⟩
  have hupd : combineStrategy i (seq k) (fun j : {j : ι // j ≠ i} ↦ y j.1) =
      Function.update y i (seq k) := by
    simpa only [← opponentProfile_def] using combineStrategy_opponentProfile i y (seq k)
  exact le_of_lt (hupd ▸ hy)

/-- **Compact continuity-slice deviation lemma** (Allison & Lepore 2014): on compact metrizable
Borel strategy spaces, if $u$ satisfies `IsDisjointPayoffMatching` and each $u_j$ is measurable,
then for every pure strategy $x_i \in S_i$, opponent probability measure
$\nu \in \mathcal{P}(\prod_{j \ne i} S_j)$, and $\varepsilon > 0$, there exist a deviating
strategy $\tilde{x}_i \in S_i$ and a compact continuity set
$K \subseteq (D_i(\tilde{x}_i))^{\mathrm{c}}$ on which
$u_i(\tilde{x}_i, x_{-i}) > u_i(x_i, x_{-i}) - \varepsilon$ and
$\nu(K^{\mathrm{c}}) < \varepsilon$. -/
theorem exists_deviation_compact_of_isDisjointPayoffMatching
    {ι : Type*} [Finite ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.MetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ j, Measurable (u j))
    (hdpm : IsDisjointPayoffMatching u)
    (i : ι) (x_i : S i) (ν : ProbabilityMeasure (opponentSpace S i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x_tilde : S i) (K : Set (opponentSpace S i)),
      IsCompact K ∧ K ⊆ (sliceDiscontinuitySet u i x_tilde)ᶜ ∧
      (∀ x_neg ∈ K, u i (combineStrategy i x_i x_neg) - ε <
        u i (combineStrategy i x_tilde x_neg)) ∧
      ((ν : Measure (opponentSpace S i)) Kᶜ).toReal < ε := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let ρ : Measure (opponentSpace S i) := (ν : Measure (opponentSpace S i))
  obtain ⟨seq, hpay, hdisc⟩ := hdpm i x_i
  have hdisc' := limsup_sliceDiscontinuitySet_eq_empty_iff.mp hdisc
  let E : ℕ → Set (opponentSpace S i) := fun k ↦
    {x_neg | u i (combineStrategy i x_i x_neg) - ε < u i (combineStrategy i (seq k) x_neg)}
  let A : ℕ → Set (opponentSpace S i) := fun k ↦ E k ∩ (sliceDiscontinuitySet u i (seq k))ᶜ
  have hmeas_A : ∀ k, MeasurableSet (A k) := fun k ↦ by
    have hm1 : Measurable (fun x_neg ↦ u i (combineStrategy i x_i x_neg) - ε) :=
      ((hmeas i).comp (continuous_combineStrategy_right i x_i).measurable).sub measurable_const
    have hm2 : Measurable (fun x_neg ↦ u i (combineStrategy i (seq k) x_neg)) :=
      (hmeas i).comp (continuous_combineStrategy_right i (seq k)).measurable
    exact (measurableSet_lt hm1 hm2).inter (measurableSet_sliceDiscontinuitySet u i (seq k)).compl
  let F : ℕ → Set (opponentSpace S i) := fun n ↦ ⋃ (k : ℕ) (_ : n ≤ k), (A k)ᶜ
  have hmeas_F : ∀ n, MeasurableSet (F n) := fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ (hmeas_A k).compl
  have hant_F : Antitone F := fun m n hmn x hx ↦ by
    simp only [F, Set.mem_iUnion] at hx ⊢
    obtain ⟨k, hmk, hxk⟩ := hx
    exact ⟨k, hmn.trans hmk, hxk⟩
  have hiInter_F : (⋂ n, F n) = ∅ := by
    ext x_neg
    simp only [Set.mem_iInter, F, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_forall,
      not_exists]
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hpay x_neg ε hε).and (hdisc' x_neg))
    exact ⟨N, fun k hk hnot ↦ hnot ⟨(hN k hk).1, (hN k hk).2⟩⟩
  have htend : Tendsto (fun n ↦ ρ (F n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun n ↦ (hmeas_F n).nullMeasurableSet) hant_F
      ⟨0, measure_ne_top ρ _⟩
    rwa [hiInter_F, measure_empty] at h
  have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨N, hFN⟩ := (htend.eventually (Iio_mem_nhds hε2_pos)).exists
  have hAN_compl : ρ (A N)ᶜ < ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt (measure_mono ?_) hFN
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨N, le_rfl, hx⟩
  obtain ⟨K, hKA, hK_comp, hK_sdiff⟩ :=
    (hmeas_A N).exists_isCompact_sdiff_lt (measure_ne_top ρ _) hε2_pos.ne'
  refine ⟨seq N, K, hK_comp, fun x hx ↦ (hKA hx).2, fun x hx ↦ (hKA hx).1, ?_⟩
  have hcompl_sub : Kᶜ ⊆ (A N)ᶜ ∪ (A N \ K) := fun x hx ↦ by
    by_cases hxA : x ∈ A N
    · exact Or.inr ⟨hxA, hx⟩
    · exact Or.inl hxA
  have hlt_enn : ρ Kᶜ < ENNReal.ofReal ε := by
    calc ρ Kᶜ ≤ ρ ((A N)ᶜ ∪ (A N \ K)) := measure_mono hcompl_sub
      _ ≤ ρ (A N)ᶜ + ρ (A N \ K) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hAN_compl hK_sdiff
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact ENNReal.toReal_lt_of_lt_ofReal hlt_enn

/-- **Disjoint Payoff Matching Theorem** (Allison & Lepore 2014): on compact metrizable Borel
strategy spaces, the mixed extension of every bounded measurable game satisfying
`IsDisjointPayoffMatching` is payoff secure in the product weak topology. -/
theorem isPayoffSecure_mixedExtension_of_isDisjointPayoffMatching
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.MetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ j, Measurable (u j)) (hbdd : ∃ M : ℝ, ∀ j x, |u j x| ≤ M)
    (hdpm : IsDisjointPayoffMatching u) :
    IsPayoffSecure (mixedExtension u) := by
  rw [isPayoffSecure_iff]
  intro i μ ε hε
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM : ∀ x, |u i x| ≤ M := fun x ↦ (hM₀ i x).trans (le_max_left M₀ 1)
  obtain ⟨x_i, hx_i⟩ := exists_pure_ge_mixedExtension (hmeas i) hM μ
  let ν₀ : ProbabilityMeasure (opponentSpace S i) := opponentMixedMeasure i μ
  let ρ₀ : Measure (opponentSpace S i) := (ν₀ : Measure (opponentSpace S i))
  let δ : ℝ := min (ε / 4) (ε / (8 * M))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
  obtain ⟨x_tilde, K, hK_comp, hK_cont, hK_pay, hK_compl⟩ :=
    exists_deviation_compact_of_isDisjointPayoffMatching hmeas hdpm i x_i ν₀ hδ_pos
  let f : opponentSpace S i → ℝ := fun x_neg ↦ u i (combineStrategy i x_tilde x_neg)
  let g : opponentSpace S i → ℝ := lscRegularization f
  have hf_bdd : ∀ x_neg, |f x_neg| ≤ M := fun x_neg ↦ hM _
  have hbdd_below : ∃ m : ℝ, ∀ x_neg, m ≤ f x_neg :=
    ⟨-M, fun x_neg ↦ neg_le_of_abs_le (hf_bdd x_neg)⟩
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_lscRegularization hbdd_below
  have hg_bdd : ∀ x_neg, |g x_neg| ≤ M := abs_lscRegularization_le hf_bdd
  have hg_le_f : ∀ x_neg, g x_neg ≤ f x_neg := lscRegularization_le_self hbdd_below
  have hg_eq_on_K : ∀ x_neg ∈ K, g x_neg = f x_neg := fun x_neg hxK ↦
    lscRegularization_eq_self_of_continuousAt (notMem_sliceDiscontinuitySet_iff.mp (hK_cont hxK))
  let u₀ : opponentSpace S i → ℝ := fun x_neg ↦ u i (combineStrategy i x_i x_neg)
  have hpwise : ∀ x_neg,
      u₀ x_neg - δ - (2 * M) * Kᶜ.indicator (fun _ ↦ (1 : ℝ)) x_neg ≤ g x_neg := by
    intro x_neg
    by_cases hxK : x_neg ∈ K
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxK), mul_zero, sub_zero,
        hg_eq_on_K x_neg hxK]
      exact (hK_pay x_neg hxK).le
    · rw [Set.indicator_of_mem hxK, mul_one]
      have hu₀ : u₀ x_neg ≤ M := le_of_abs_le (hM _)
      have hg_low : -M ≤ g x_neg := neg_le_of_abs_le (hg_bdd x_neg)
      linarith
  have hint_u₀ : Integrable u₀ ρ₀ :=
    Integrable.of_bound
      ((hmeas i).comp (continuous_combineStrategy_right i x_i).measurable).aestronglyMeasurable
      M (Eventually.of_forall fun x_neg ↦ by simpa only [Real.norm_eq_abs] using hM _)
  have hK_meas : MeasurableSet Kᶜ := hK_comp.measurableSet.compl
  have hint_ind : Integrable
      (fun x_neg ↦ (2 * M) * Kᶜ.indicator (fun _ ↦ (1 : ℝ)) x_neg) ρ₀ :=
    ((integrable_indicator_iff hK_meas).mpr (integrable_const (1 : ℝ)).integrableOn).const_mul
      (2 * M)
  have hint_sub1 : Integrable (fun x_neg ↦ u₀ x_neg - δ) ρ₀ :=
    hint_u₀.sub (integrable_const δ)
  have hint_lhs : Integrable
      (fun x_neg ↦ u₀ x_neg - δ - (2 * M) * Kᶜ.indicator (fun _ ↦ (1 : ℝ)) x_neg) ρ₀ :=
    hint_sub1.sub hint_ind
  have hint_g₀ : Integrable g ρ₀ :=
    Integrable.of_bound hg_lsc.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x_neg ↦ by simpa only [Real.norm_eq_abs] using hg_bdd x_neg)
  have hint_ineq := integral_mono hint_lhs hint_g₀ hpwise
  rw [integral_sub hint_sub1 hint_ind,
    integral_sub hint_u₀ (integrable_const δ), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul,
    integral_indicator hK_meas, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ] at hint_ineq
  have h2Mδ : (2 * M) * (ρ₀ Kᶜ).toReal < ε / 4 := by
    calc (2 * M) * (ρ₀ Kᶜ).toReal < (2 * M) * δ :=
          mul_lt_mul_of_pos_left hK_compl (by positivity)
      _ ≤ (2 * M) * (ε / (8 * M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := by field_simp; ring
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  have hu₀_eq : ∫ x_neg, u₀ x_neg ∂ρ₀ = mixedExtension u i (Function.update μ i (diracProba x_i)) :=
    (mixedExtension_update_diracProba_eq_integral (hmeas i) μ x_i).symm
  have hg_gt : mixedExtension u i μ - ε < ∫ x_neg, g x_neg ∂ρ₀ := by linarith
  let Ψ : (∀ j, ProbabilityMeasure (S j)) → ℝ :=
    fun μ' ↦ ∫ x_neg, g x_neg ∂(opponentMixedMeasure i μ' : Measure (opponentSpace S i))
  have hΨ_lsc : LowerSemicontinuous Ψ := by
    intro μ' c hc
    exact (continuous_opponentMixedMeasure i).continuousAt.eventually
      (lowerSemicontinuous_integral_of_lowerSemicontinuous hg_lsc hg_bdd
        (opponentMixedMeasure i μ') c hc)
  refine ⟨diracProba x_tilde, {μ' | mixedExtension u i μ - ε < Ψ μ'},
    hΨ_lsc μ (mixedExtension u i μ - ε) hg_gt, fun μ' hμ' ↦ ?_⟩
  let ρ' : Measure (opponentSpace S i) :=
    (opponentMixedMeasure i μ' : Measure (opponentSpace S i))
  have hint_g' : Integrable g ρ' :=
    Integrable.of_bound hg_lsc.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x_neg ↦ by simpa only [Real.norm_eq_abs] using hg_bdd x_neg)
  have hint_f' : Integrable f ρ' :=
    Integrable.of_bound ((hmeas i).comp
      (continuous_combineStrategy_right i x_tilde).measurable).aestronglyMeasurable M
      (Eventually.of_forall fun x_neg ↦ by simpa only [Real.norm_eq_abs] using hf_bdd x_neg)
  have hle_int : Ψ μ' ≤ mixedExtension u i (Function.update μ' i (diracProba x_tilde)) := by
    rw [mixedExtension_update_diracProba_eq_integral (hmeas i) μ' x_tilde]
    exact integral_mono hint_g' hint_f' hg_le_f
  exact (le_of_lt hμ').trans hle_int

end DisjointPayoffMatching

section EquilibriumCorollaries

/-- Linearity of player-summed payoffs under `mixedExtension`: for bounded measurable payoffs,
$\sum_i U_i(\mu) = \int (\sum_i u_i(x))\,\mathrm{d}(\bigotimes_j \mu_j)(x)$. -/
theorem mixedExtension_sum {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ j, MeasurableSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {M : ℝ} (hmeas : ∀ i, Measurable (u i))
    (hbdd : ∀ i x, |u i x| ≤ M) (μ : ∀ j, ProbabilityMeasure (S j)) :
    ∑ i, mixedExtension u i μ =
      ∫ x, (∑ i, u i x) ∂(ProbabilityMeasure.pi μ : Measure (∀ j, S j)) := by
  classical
  simp only [mixedExtension_def]
  let ρ : Measure (∀ j, S j) := (ProbabilityMeasure.pi μ : Measure (∀ j, S j))
  have hint : ∀ i, Integrable (u i) ρ :=
    fun i ↦ integrable_of_bound_mixedExtension (hmeas i) (hbdd i) μ
  suffices h : ∀ s : Finset ι,
      Integrable (fun x ↦ ∑ i ∈ s, u i x) ρ ∧
      ∑ i ∈ s, ∫ x, u i x ∂ρ = ∫ x, (∑ i ∈ s, u i x) ∂ρ from (h Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, u i x) =
        fun x ↦ u a x + ∑ i ∈ s, u i x :=
      funext fun x ↦ Finset.sum_insert ha
    refine ⟨?_, ?_⟩
    · rw [hsum_eq]
      exact (hint a).add ih.1
    · rw [Finset.sum_insert ha, ih.2, hsum_eq, integral_add (hint a) ih.1]

/-- **Lifting upper-semicontinuous payoff sums to reciprocal u.s.c. of `mixedExtension`**: on
compact pseudo-metrizable Borel spaces, if $x \mapsto \sum_i u_i(x)$ is upper semicontinuous and
each $u_i$ is bounded and measurable, then `mixedExtension u` is reciprocally upper semicontinuous
in the product weak topology. -/
theorem isReciprocallyUSC_mixedExtension_of_upperSemicontinuous_sum
    {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ i, Measurable (u i)) (hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M)
    (husc : UpperSemicontinuous (fun x ↦ ∑ i, u i x)) :
    IsReciprocallyUSC (mixedExtension u) := by
  obtain ⟨M, hM⟩ := hbdd
  refine isReciprocallyUSC_of_upperSemicontinuous_sum ?_
  have hsum_bdd : ∀ x, |∑ i, u i x| ≤ Fintype.card ι * max M 0 := fun x ↦ by
    calc |∑ i, u i x| ≤ ∑ i : ι, |u i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, max M 0 := Finset.sum_le_sum fun i _ ↦ (hM i x).trans (le_max_left M 0)
      _ = Fintype.card ι * max M 0 := by simp
  have husc_int : UpperSemicontinuous
      (fun μ : ∀ j, ProbabilityMeasure (S j) ↦
        ∫ x, (∑ i, u i x) ∂(ProbabilityMeasure.pi μ : Measure (∀ j, S j))) := by
    intro μ c hc
    exact ProbabilityMeasure.continuous_pi.continuousAt.eventually
      (upperSemicontinuous_integral_of_upperSemicontinuous husc hsum_bdd
        (ProbabilityMeasure.pi μ) c hc)
  convert husc_int using 1
  ext μ
  exact mixedExtension_sum hmeas hM μ

/-- If $x \mapsto \sum_i u_i(x)$ is continuous on compact pseudo-metrizable Borel spaces and each
$u_i$ is bounded and measurable, then `mixedExtension u` is reciprocally upper semicontinuous. -/
theorem isReciprocallyUSC_mixedExtension_of_continuous_sum
    {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ i, Measurable (u i)) (hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M)
    (hcont : Continuous (fun x ↦ ∑ i, u i x)) :
    IsReciprocallyUSC (mixedExtension u) :=
  isReciprocallyUSC_mixedExtension_of_upperSemicontinuous_sum hmeas hbdd hcont.upperSemicontinuous

/-- Every constant-sum (in particular, zero-sum) bounded measurable game has a reciprocally upper
semicontinuous mixed extension. -/
theorem isReciprocallyUSC_mixedExtension_of_const_sum
    {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, MeasurableSpace (S j)]
    [∀ j, OpensMeasurableSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {c : ℝ} (hmeas : ∀ i, Measurable (u i))
    (hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M) (hsum : ∀ x, ∑ i, u i x = c) :
    IsReciprocallyUSC (mixedExtension u) := by
  obtain ⟨M, hM⟩ := hbdd
  refine isReciprocallyUSC_of_const_sum (c := c) fun μ ↦ ?_
  rw [mixedExtension_sum hmeas hM μ]
  simp [hsum, integral_const]

/-- Combining reciprocal upper semicontinuity of `mixedExtension u` with `IsDisjointPayoffMatching`
yields better-reply security of `mixedExtension u`. -/
theorem isBetterReplySecure_mixedExtension_of_isDisjointPayoffMatching
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.MetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ j, Measurable (u j)) (hbdd : ∃ M : ℝ, ∀ j x, |u j x| ≤ M)
    (husc : IsReciprocallyUSC (mixedExtension u)) (hdpm : IsDisjointPayoffMatching u) :
    IsBetterReplySecure (mixedExtension u) :=
  isBetterReplySecure_of_isReciprocallyUSC_of_isPayoffSecure husc
    (isPayoffSecure_mixedExtension_of_isDisjointPayoffMatching hmeas hbdd hdpm)

/-- **Mixed-strategy Nash equilibrium under disjoint payoff matching and reciprocal u.s.c.**
(Allison & Lepore 2014; Reny 1999): every bounded measurable game on nonempty compact metrizable
Borel strategy spaces satisfying `IsDisjointPayoffMatching` whose mixed extension is reciprocally
upper semicontinuous admits a mixed-strategy Nash equilibrium. -/
theorem exists_isNashEquilibrium_mixedExtension_of_isDisjointPayoffMatching
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.MetrizableSpace (S j)] [∀ j, Nonempty (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ j, Measurable (u j)) (hbdd : ∃ M : ℝ, ∀ j x, |u j x| ≤ M)
    (husc : IsReciprocallyUSC (mixedExtension u)) (hdpm : IsDisjointPayoffMatching u) :
    ∃ μ : ∀ i, ProbabilityMeasure (S i), IsNashEquilibrium (mixedExtension u) μ :=
  exists_isNashEquilibrium_mixedExtension_of_isReciprocallyUSC_of_isPayoffSecure hmeas hbdd husc
    (isPayoffSecure_mixedExtension_of_isDisjointPayoffMatching hmeas hbdd hdpm)

/-- **Mixed-strategy Nash equilibrium from pure-game conditions** (Allison & Lepore 2014): on
nonempty compact metrizable Borel spaces, if each $u_i$ is bounded and measurable,
$x \mapsto \sum_i u_i(x)$ is upper semicontinuous, and $u$ satisfies `IsDisjointPayoffMatching`,
then `mixedExtension u` admits a mixed-strategy Nash equilibrium. -/
theorem exists_isNashEquilibrium_mixedExtension_of_usc_sum_of_isDisjointPayoffMatching
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.MetrizableSpace (S j)] [∀ j, Nonempty (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ j, Measurable (u j)) (hbdd : ∃ M : ℝ, ∀ j x, |u j x| ≤ M)
    (husc : UpperSemicontinuous (fun x ↦ ∑ i, u i x)) (hdpm : IsDisjointPayoffMatching u) :
    ∃ μ : ∀ i, ProbabilityMeasure (S i), IsNashEquilibrium (mixedExtension u) μ :=
  exists_isNashEquilibrium_mixedExtension_of_isDisjointPayoffMatching hmeas hbdd
    (isReciprocallyUSC_mixedExtension_of_upperSemicontinuous_sum hmeas hbdd husc) hdpm

/-- Every constant-sum bounded measurable game on nonempty compact metrizable Borel spaces
satisfying `IsDisjointPayoffMatching` admits a mixed-strategy Nash equilibrium. -/
theorem exists_isNashEquilibrium_mixedExtension_of_const_sum_of_isDisjointPayoffMatching
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.MetrizableSpace (S j)] [∀ j, Nonempty (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {c : ℝ} (hmeas : ∀ j, Measurable (u j))
    (hbdd : ∃ M : ℝ, ∀ j x, |u j x| ≤ M) (hsum : ∀ x, ∑ i, u i x = c)
    (hdpm : IsDisjointPayoffMatching u) :
    ∃ μ : ∀ i, ProbabilityMeasure (S i), IsNashEquilibrium (mixedExtension u) μ :=
  exists_isNashEquilibrium_mixedExtension_of_isDisjointPayoffMatching hmeas hbdd
    (isReciprocallyUSC_mixedExtension_of_const_sum hmeas hbdd hsum) hdpm

end EquilibriumCorollaries

section Witnesses

private lemma measurable_nonUniformPayoffSecurePayoff (i : Fin 2) :
    Measurable (nonUniformPayoffSecurePayoff i) := by
  classical
  have hc0 : Measurable (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x 0 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hc1 : Measurable (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x 1 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply 1)
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · have hm_eq0 : MeasurableSet {x : Fin 2 → Set.Icc (0 : ℝ) 1 | (x 0 : ℝ) = 0} :=
      measurableSet_eq_fun hc0 measurable_const
    have hm_cond0 : MeasurableSet
        {x : Fin 2 → Set.Icc (0 : ℝ) 1 | (x 1 : ℝ) = 0 ∨ (1 / 2 : ℝ) ≤ (x 1 : ℝ)} :=
      (measurableSet_eq_fun hc1 measurable_const).union (measurableSet_le measurable_const hc1)
    have hm_cond1 : MeasurableSet
        {x : Fin 2 → Set.Icc (0 : ℝ) 1 | (x 1 : ℝ) = (1 + (x 0 : ℝ)) / 2} :=
      measurableSet_eq_fun hc1 ((measurable_const.add hc0).div_const 2)
    have hfun : nonUniformPayoffSecurePayoff 0 =
        fun x ↦ if (x 0 : ℝ) = 0 then (if (x 1 : ℝ) = 0 ∨ (1 / 2 : ℝ) ≤ (x 1 : ℝ) then 1 else 0)
          else (if (x 1 : ℝ) = (1 + (x 0 : ℝ)) / 2 then 0 else 1) := by
      ext x; simp [nonUniformPayoffSecurePayoff_def]
    rw [hfun]
    exact Measurable.piecewise hm_eq0
      (Measurable.piecewise hm_cond0 measurable_const measurable_const)
      (Measurable.piecewise hm_cond1 measurable_const measurable_const)
  · have hfun : nonUniformPayoffSecurePayoff 1 = fun _ ↦ 0 := by
      ext x; simp [nonUniformPayoffSecurePayoff_def]
    rw [hfun]; exact measurable_const

/-- Separation witness: `nonUniformPayoffSecurePayoff` satisfies `IsDisjointPayoffMatching` even
though it fails Monteiro & Page's `IsUniformlyPayoffSecure`
(`not_isUniformlyPayoffSecure_nonUniformPayoffSecurePayoff`). -/
theorem isDisjointPayoffMatching_nonUniformPayoffSecurePayoff :
    IsDisjointPayoffMatching nonUniformPayoffSecurePayoff := by
  classical
  intro i x_i
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨(1 : ℝ) / ((k : ℝ) + 2), by positivity, by
        rw [div_le_one (by positivity)]; linarith⟩
    have hseq_pos : ∀ k, (seq k : ℝ) ≠ 0 := fun k ↦ ne_of_gt (by positivity)
    have hev_ne : ∀ y : ℝ, ∀ᶠ k in atTop, y ≠ (1 + (seq k : ℝ)) / 2 := by
      intro y
      rw [eventually_atTop]
      by_cases hy : y ≤ 1 / 2
      · refine ⟨0, fun k _ hEq ↦ ?_⟩
        have hpos : (0 : ℝ) < (seq k : ℝ) := by positivity
        linarith
      · push Not at hy
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * y - 1))
        refine ⟨N, fun k hk hEq ↦ ?_⟩
        have hval : (seq k : ℝ) = 2 * y - 1 := by linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hlt : (seq k : ℝ) < 2 * y - 1 := by
          change (1 : ℝ) / ((k : ℝ) + 2) < 2 * y - 1
          rw [div_lt_iff₀ hk_pos]
          have hN' : 1 < (N : ℝ) * (2 * y - 1) := (div_lt_iff₀ (by linarith)).mp hN
          have hkN : (N : ℝ) < (k : ℝ) + 2 := by
            have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          nlinarith
        exact hlt.ne hval
    refine ⟨seq, ?_, ?_⟩
    · intro x_neg ε hε
      let j1 : {j : Fin 2 // j ≠ 0} := ⟨1, by decide⟩
      refine (hev_ne (x_neg j1 : ℝ)).mono fun k hne ↦ ?_
      have hle1 : nonUniformPayoffSecurePayoff 0 (combineStrategy 0 x_i x_neg) ≤ 1 := by
        simp only [nonUniformPayoffSecurePayoff_def, ite_true]
        split_ifs <;> norm_num
      have hval1 : nonUniformPayoffSecurePayoff 0 (combineStrategy 0 (seq k) x_neg) = 1 := by
        rw [nonUniformPayoffSecurePayoff_def]
        have hc0 : (combineStrategy 0 (seq k) x_neg 0 : ℝ) = (seq k : ℝ) := by simp
        have hc1 : (combineStrategy 0 (seq k) x_neg 1 : ℝ) = (x_neg j1 : ℝ) := by
          rw [combineStrategy_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        simp only [ite_true, hc0, hseq_pos k, ite_false, hc1, hne]
      linarith
    · rw [limsup_sliceDiscontinuitySet_eq_empty_iff]
      intro x_neg
      let j1 : {j : Fin 2 // j ≠ 0} := ⟨1, by decide⟩
      refine (hev_ne (x_neg j1 : ℝ)).mono fun k hne ↦ ?_
      rw [notMem_sliceDiscontinuitySet_iff]
      have hopen : IsOpen {y_neg : opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) 0 |
          (y_neg j1 : ℝ) ≠ (1 + (seq k : ℝ)) / 2} :=
        isOpen_ne.preimage (continuous_subtype_val.comp (continuous_apply j1))
      refine (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hne] with y_neg hy_neg
      rw [nonUniformPayoffSecurePayoff_def]
      have hc0 : (combineStrategy 0 (seq k) y_neg 0 : ℝ) = (seq k : ℝ) := by simp
      have hc1 : (combineStrategy 0 (seq k) y_neg 1 : ℝ) = (y_neg j1 : ℝ) := by
        rw [combineStrategy_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have hy_ne : (y_neg j1 : ℝ) ≠ (1 + (seq k : ℝ)) / 2 := hy_neg
      simp only [ite_true, hc0, hseq_pos k, ite_false, hc1, hy_ne]
  · refine ⟨fun _ ↦ x_i, fun _ ε hε ↦ Eventually.of_forall fun _ ↦ ?_, ?_⟩
    · simp only [nonUniformPayoffSecurePayoff_def, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      linarith
    · have hcont1 : Continuous (nonUniformPayoffSecurePayoff 1) := by
        have hfun : nonUniformPayoffSecurePayoff 1 = fun _ ↦ 0 := by
          ext x; simp [nonUniformPayoffSecurePayoff_def]
        rw [hfun]; exact continuous_const
      simp [sliceDiscontinuitySet_eq_empty_of_continuous hcont1 x_i]

/-- Consequence of `isPayoffSecure_mixedExtension_of_isDisjointPayoffMatching`: the mixed extension
of `nonUniformPayoffSecurePayoff` is payoff secure despite failing uniform payoff security. -/
theorem isPayoffSecure_mixedExtension_nonUniformPayoffSecurePayoff :
    IsPayoffSecure (mixedExtension nonUniformPayoffSecurePayoff) :=
  isPayoffSecure_mixedExtension_of_isDisjointPayoffMatching
    measurable_nonUniformPayoffSecurePayoff
    ⟨1, fun i x ↦ by
      classical
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · simp only [nonUniformPayoffSecurePayoff_def, ite_true]
        split_ifs <;> norm_num
      · simp [nonUniformPayoffSecurePayoff_def]⟩
    isDisjointPayoffMatching_nonUniformPayoffSecurePayoff

/-- Sharpness witness: `stepZeroSumPayoff` is reciprocally upper semicontinuous yet fails
`IsDisjointPayoffMatching`. -/
theorem not_isDisjointPayoffMatching_stepZeroSumPayoff :
    ¬ IsDisjointPayoffMatching stepZeroSumPayoff :=
  fun h ↦ not_isPayoffSecure_stepZeroSumPayoff h.isPayoffSecure

/-- Symmetric two-player **all-pay auction** on $[0, 1]$ with prize value $1$ and equal tie
splitting: player $i$ pays their bid $x_i$ unconditionally and wins $1$ if $x_{-i} < x_i$,
$1/2$ if $x_i = x_{-i}$, and $0$ if $x_i < x_{-i}$. -/
noncomputable def allPayAuctionPayoff (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  let _ := Classical.propDecidable
  let xi : ℝ := x i
  let xj : ℝ := x (1 - i)
  (if xj < xi then (1 : ℝ) else if xi = xj then 1 / 2 else 0) - xi

/-- Definitional unfolding of `allPayAuctionPayoff`. -/
theorem allPayAuctionPayoff_def (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    allPayAuctionPayoff i x =
      let _ := Classical.propDecidable
      (if (x (1 - i) : ℝ) < (x i : ℝ) then (1 : ℝ)
        else if (x i : ℝ) = (x (1 - i) : ℝ) then 1 / 2 else 0) - (x i : ℝ) := (rfl)

/-- Borel measurability of `allPayAuctionPayoff` on $[0, 1]^2$. -/
theorem measurable_allPayAuctionPayoff (i : Fin 2) : Measurable (allPayAuctionPayoff i) := by
  classical
  have hxi : Measurable (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hxj : Measurable (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x (1 - i) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply (1 - i))
  have hfun : allPayAuctionPayoff i = fun x ↦
      (if (x (1 - i) : ℝ) < (x i : ℝ) then (1 : ℝ)
        else if (x i : ℝ) = (x (1 - i) : ℝ) then 1 / 2 else 0) - (x i : ℝ) := by
    ext x; simp [allPayAuctionPayoff_def]
  rw [hfun]
  exact (Measurable.piecewise (measurableSet_lt hxj hxi) measurable_const
    (Measurable.piecewise (measurableSet_eq_fun hxi hxj) measurable_const measurable_const)).sub hxi

/-- Uniform bound $|u_i(x)| \le 1$ on `allPayAuctionPayoff`. -/
theorem abs_allPayAuctionPayoff_le (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    |allPayAuctionPayoff i x| ≤ 1 := by
  classical
  have h0 : 0 ≤ (x i : ℝ) := (x i).2.1
  have h1 : (x i : ℝ) ≤ 1 := (x i).2.2
  simp only [allPayAuctionPayoff_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Total payoff identity $u_0(x) + u_1(x) = 1 - x_0 - x_1$ for `allPayAuctionPayoff`: the prize
of value $1$ is always awarded in full across ties and strict wins. -/
theorem sum_allPayAuctionPayoff (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin 2, allPayAuctionPayoff i x = 1 - (x 0 : ℝ) - (x 1 : ℝ) := by
  classical
  rw [Fin.sum_univ_two, allPayAuctionPayoff_def, allPayAuctionPayoff_def]
  simp only [show (1 : Fin 2) - 0 = 1 by decide, show (1 : Fin 2) - 1 = 0 by decide]
  rcases lt_trichotomy (x 0 : ℝ) (x 1 : ℝ) with hlt | heq | hgt
  · have hnot_lt : ¬ ((x 1 : ℝ) < (x 0 : ℝ)) := not_lt.mpr hlt.le
    have hne : (x 0 : ℝ) ≠ (x 1 : ℝ) := hlt.ne
    simp [hlt, hnot_lt, hne]
    ring
  · simp [heq]
    ring
  · have hnot_lt : ¬ ((x 0 : ℝ) < (x 1 : ℝ)) := not_lt.mpr hgt.le
    have hne : (x 1 : ℝ) ≠ (x 0 : ℝ) := hgt.ne
    simp [hgt, hnot_lt, hne]
    ring

/-- Continuity of total surplus $x \mapsto \sum_i u_i(x)$ in `allPayAuctionPayoff`. -/
theorem continuous_sum_allPayAuctionPayoff :
    Continuous (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ ∑ i, allPayAuctionPayoff i x) := by
  simp_rw [sum_allPayAuctionPayoff]
  exact (continuous_const.sub (continuous_subtype_val.comp (continuous_apply 0))).sub
    (continuous_subtype_val.comp (continuous_apply 1))

/-- `allPayAuctionPayoff 0` is discontinuous along the tie-breaking diagonal (e.g. at $(0, 0)$). -/
theorem not_continuous_allPayAuctionPayoff : ¬ Continuous (allPayAuctionPayoff 0) := by
  classical
  intro hcont
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x0 : Fin 2 → Set.Icc (0 : ℝ) 1 := fun _ ↦ z0
  let seq : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1 := fun n j ↦
    if j = 0 then z0 else ⟨(1 : ℝ) / ((n : ℝ) + 2), by positivity, by
      rw [div_le_one (by positivity)]; linarith⟩
  have htend : Tendsto seq atTop (𝓝 x0) := by
    rw [tendsto_pi_nhds]
    intro j
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · simp [seq, x0]
    · simp only [seq, show (1 : Fin 2) ≠ 0 by decide, ite_false, x0, z0]
      rw [tendsto_subtype_rng]
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hval_lim : Tendsto (fun n ↦ allPayAuctionPayoff 0 (seq n)) atTop
      (𝓝 (allPayAuctionPayoff 0 x0)) :=
    (hcont.tendsto x0).comp htend
  have hx0 : allPayAuctionPayoff 0 x0 = 1 / 2 := by
    simp [allPayAuctionPayoff_def, x0, z0]
  have hseq : ∀ n, allPayAuctionPayoff 0 (seq n) = 0 := fun n ↦ by
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    rw [allPayAuctionPayoff_def]
    simp only [seq, ite_true, show (1 : Fin 2) - 0 = 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, z0]
    split_ifs <;> linarith
  simp_rw [hseq, hx0] at hval_lim
  have hEq := tendsto_nhds_unique hval_lim tendsto_const_nhds
  norm_num at hEq

/-- The two-player all-pay auction on $[0, 1]$ admits no pure-strategy Nash equilibrium. -/
theorem not_exists_isNashEquilibrium_allPayAuctionPayoff :
    ¬ ∃ x : Fin 2 → Set.Icc (0 : ℝ) 1, IsNashEquilibrium allPayAuctionPayoff x := by
  classical
  rintro ⟨x, hx⟩
  rw [isNashEquilibrium_iff] at hx
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  rcases lt_trichotomy (x 0 : ℝ) (x 1 : ℝ) with hlt | heq | hgt
  · by_cases hx0 : (x 0 : ℝ) = 0
    · have hx1_pos : 0 < (x 1 : ℝ) := by linarith
      let y1 : Set.Icc (0 : ℝ) 1 := ⟨(x 1 : ℝ) / 2, by linarith, by linarith [(x 1).2.2]⟩
      have hdev := hx 1 y1
      have hcur : allPayAuctionPayoff 1 x = 1 - (x 1 : ℝ) := by
        simp [allPayAuctionPayoff_def, hlt]
      have hnew : allPayAuctionPayoff 1 (Function.update x 1 y1) = 1 - (x 1 : ℝ) / 2 := by
        have hlt' : (x 0 : ℝ) < (y1 : ℝ) := by change (x 0 : ℝ) < (x 1 : ℝ) / 2; linarith
        simp [allPayAuctionPayoff_def, y1, hlt']
      linarith
    · have hx0_pos : 0 < (x 0 : ℝ) := lt_of_le_of_ne (x 0).2.1 (Ne.symm hx0)
      have hdev := hx 0 z0
      have hcur : allPayAuctionPayoff 0 x = -(x 0 : ℝ) := by
        have hnot : ¬ ((x 1 : ℝ) < (x 0 : ℝ)) := not_lt.mpr hlt.le
        simp [allPayAuctionPayoff_def, hnot, hlt.ne]
      have hnew : allPayAuctionPayoff 0 (Function.update x 0 z0) = 0 := by
        have hx1_pos : 0 < (x 1 : ℝ) := hx0_pos.trans hlt
        have hnot : ¬ ((x 1 : ℝ) < 0) := not_lt.mpr hx1_pos.le
        simp [allPayAuctionPayoff_def, z0, hnot, hx1_pos.ne]
      linarith
  · by_cases hx1 : (x 0 : ℝ) = 1
    · have hdev := hx 0 z0
      have hcur : allPayAuctionPayoff 0 x = -(1 / 2 : ℝ) := by
        simp [allPayAuctionPayoff_def, ← heq, hx1]; norm_num
      have hnew : allPayAuctionPayoff 0 (Function.update x 0 z0) = 0 := by
        have hx1' : (x 1 : ℝ) = 1 := heq.symm.trans hx1
        simp [allPayAuctionPayoff_def, z0, hx1']
      linarith
    · have hx_lt1 : (x 0 : ℝ) < 1 := lt_of_le_of_ne (x 0).2.2 hx1
      let δ : ℝ := min ((1 - (x 0 : ℝ)) / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      let y0 : Set.Icc (0 : ℝ) 1 := ⟨(x 0 : ℝ) + δ, by linarith [(x 0).2.1], by
        have : δ ≤ (1 - (x 0 : ℝ)) / 2 := min_le_left _ _
        linarith⟩
      have hdev := hx 0 y0
      have hcur : allPayAuctionPayoff 0 x = 1 / 2 - (x 0 : ℝ) := by
        simp [allPayAuctionPayoff_def, ← heq]
      have hnew : allPayAuctionPayoff 0 (Function.update x 0 y0) = 1 - ((x 0 : ℝ) + δ) := by
        have hlt' : (x 1 : ℝ) < (y0 : ℝ) := by change (x 1 : ℝ) < (x 0 : ℝ) + δ; linarith
        simp [allPayAuctionPayoff_def, y0, hlt']
      have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
      linarith
  · by_cases hx1 : (x 1 : ℝ) = 0
    · have hx0_pos : 0 < (x 0 : ℝ) := by linarith
      let y0 : Set.Icc (0 : ℝ) 1 := ⟨(x 0 : ℝ) / 2, by linarith, by linarith [(x 0).2.2]⟩
      have hdev := hx 0 y0
      have hcur : allPayAuctionPayoff 0 x = 1 - (x 0 : ℝ) := by
        simp [allPayAuctionPayoff_def, hgt]
      have hnew : allPayAuctionPayoff 0 (Function.update x 0 y0) = 1 - (x 0 : ℝ) / 2 := by
        have hlt' : (x 1 : ℝ) < (y0 : ℝ) := by change (x 1 : ℝ) < (x 0 : ℝ) / 2; linarith
        simp [allPayAuctionPayoff_def, y0, hlt']
      linarith
    · have hx1_pos : 0 < (x 1 : ℝ) := lt_of_le_of_ne (x 1).2.1 (Ne.symm hx1)
      have hdev := hx 1 z0
      have hcur : allPayAuctionPayoff 1 x = -(x 1 : ℝ) := by
        have hnot : ¬ ((x 0 : ℝ) < (x 1 : ℝ)) := not_lt.mpr hgt.le
        simp [allPayAuctionPayoff_def, hnot, hgt.ne]
      have hnew : allPayAuctionPayoff 1 (Function.update x 1 z0) = 0 := by
        have hx0_pos : 0 < (x 0 : ℝ) := hx1_pos.trans hgt
        have hnot : ¬ ((x 0 : ℝ) < 0) := not_lt.mpr hx0_pos.le
        simp [allPayAuctionPayoff_def, z0, hnot, hx0_pos.ne]
      linarith

private lemma continuousAt_allPayAuction_slice_of_ne (i : Fin 2) (z : Set.Icc (0 : ℝ) 1)
    (x_neg : opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i)
    (hij : 1 - i ≠ i) (hne : (x_neg ⟨1 - i, hij⟩ : ℝ) ≠ (z : ℝ)) :
    ContinuousAt (fun y_neg ↦ allPayAuctionPayoff i (combineStrategy i z y_neg)) x_neg := by
  classical
  let j_opp : {j : Fin 2 // j ≠ i} := ⟨1 - i, hij⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopen : IsOpen {y_neg : opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i |
        (y_neg j_opp : ℝ) < (z : ℝ)} :=
      isOpen_lt (continuous_subtype_val.comp (continuous_apply j_opp)) continuous_const
    refine (continuousAt_const (y := 1 - (z : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hlt] with y_neg hy_neg
    have hc_j : combineStrategy i z y_neg (1 - i) = y_neg j_opp :=
      combineStrategy_of_ne hij z y_neg
    have hy_lt : (y_neg j_opp : ℝ) < (z : ℝ) := hy_neg
    simp [allPayAuctionPayoff_def, hc_j, hy_lt]
  · have hopen : IsOpen {y_neg : opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i |
        (z : ℝ) < (y_neg j_opp : ℝ)} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply j_opp))
    refine (continuousAt_const (y := -(z : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hgt] with y_neg hy_neg
    have hc_j : combineStrategy i z y_neg (1 - i) = y_neg j_opp :=
      combineStrategy_of_ne hij z y_neg
    have hy_gt : (z : ℝ) < (y_neg j_opp : ℝ) := hy_neg
    have hnot : ¬ ((y_neg j_opp : ℝ) < (z : ℝ)) := not_lt.mpr hy_gt.le
    simp [allPayAuctionPayoff_def, hc_j, hnot, hy_gt.ne]

/-- **Disjoint payoff matching for the two-player all-pay auction**: strategies $x_i < 1$ are
matched from above via $x_i^k = x_i + (1 - x_i)/(k + 2) \downarrow x_i$, while $x_i = 1$ (whose
payoff is at most $0$) is matched via $x_i^k = 1/(k + 2) \downarrow 0$, with strictly injective
tie points so $\limsup_k D_i(x_i^k) = \varnothing$. -/
theorem isDisjointPayoffMatching_allPayAuctionPayoff :
    IsDisjointPayoffMatching allPayAuctionPayoff := by
  classical
  intro i x_i
  have hij : 1 - i ≠ i := by fin_cases i <;> decide
  let j_opp : {j : Fin 2 // j ≠ i} := ⟨1 - i, hij⟩
  by_cases hx1 : (x_i : ℝ) = 1
  · let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨(1 : ℝ) / ((k : ℝ) + 2), by positivity, by
        rw [div_le_one (by positivity)]; linarith⟩
    refine ⟨seq, ?_, ?_⟩
    · intro x_neg ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      rw [eventually_atTop]
      refine ⟨N, fun k hk ↦ ?_⟩
      have hcur_le : allPayAuctionPayoff i (combineStrategy i x_i x_neg) ≤ 0 := by
        have hc_i : (combineStrategy i x_i x_neg i : ℝ) = 1 := by simp [hx1]
        simp only [allPayAuctionPayoff_def, hc_i]
        split_ifs <;> linarith
      have hseq_ge : -(seq k : ℝ) ≤ allPayAuctionPayoff i (combineStrategy i (seq k) x_neg) := by
        have hc_i : combineStrategy i (seq k) x_neg i = seq k :=
          combineStrategy_self i (seq k) x_neg
        simp only [allPayAuctionPayoff_def, hc_i]
        split_ifs <;> linarith
      have hseq_lt : (seq k : ℝ) < ε := by
        change (1 : ℝ) / ((k : ℝ) + 2) < ε
        rw [div_lt_iff₀ (by positivity)]
        have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have hkN : (N : ℝ) < (k : ℝ) + 2 := by
          have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        nlinarith
      linarith
    · rw [limsup_sliceDiscontinuitySet_eq_empty_iff]
      intro x_neg
      by_cases hy0 : (x_neg j_opp : ℝ) ≤ 0
      · refine Eventually.of_forall fun k ↦ notMem_sliceDiscontinuitySet_iff.mpr ?_
        refine continuousAt_allPayAuction_slice_of_ne i (seq k) x_neg hij ?_
        have hpos : (0 : ℝ) < (seq k : ℝ) := by positivity
        linarith
      · push Not at hy0
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x_neg j_opp : ℝ))
        rw [eventually_atTop]
        refine ⟨N, fun k hk ↦ notMem_sliceDiscontinuitySet_iff.mpr ?_⟩
        refine continuousAt_allPayAuction_slice_of_ne i (seq k) x_neg hij ?_
        have hlt : (seq k : ℝ) < (x_neg j_opp : ℝ) := by
          change (1 : ℝ) / ((k : ℝ) + 2) < (x_neg j_opp : ℝ)
          rw [div_lt_iff₀ (by positivity)]
          have hN' : 1 < (N : ℝ) * (x_neg j_opp : ℝ) := (div_lt_iff₀ hy0).mp hN
          have hkN : (N : ℝ) < (k : ℝ) + 2 := by
            have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          nlinarith
        exact hlt.ne'
  · have hx_lt1 : (x_i : ℝ) < 1 := lt_of_le_of_ne x_i.2.2 hx1
    have hgap : 0 < 1 - (x_i : ℝ) := sub_pos.mpr hx_lt1
    let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨(x_i : ℝ) + (1 - (x_i : ℝ)) / ((k : ℝ) + 2), by
        have := x_i.2.1; positivity, by
        have hle : (1 - (x_i : ℝ)) / ((k : ℝ) + 2) ≤ 1 - (x_i : ℝ) :=
          div_le_self hgap.le (by linarith)
        linarith⟩
    refine ⟨seq, ?_, ?_⟩
    · intro x_neg ε hε
      by_cases hy_le : (x_neg j_opp : ℝ) ≤ (x_i : ℝ)
      · obtain ⟨N, hN⟩ := exists_nat_gt ((1 - (x_i : ℝ)) / ε)
        rw [eventually_atTop]
        refine ⟨N, fun k hk ↦ ?_⟩
        have hcur_le : allPayAuctionPayoff i (combineStrategy i x_i x_neg) ≤ 1 - (x_i : ℝ) := by
          have hc_i : combineStrategy i x_i x_neg i = x_i := combineStrategy_self i x_i x_neg
          simp only [allPayAuctionPayoff_def, hc_i]
          split_ifs <;> linarith
        have hylt_seq : (x_neg j_opp : ℝ) < (seq k : ℝ) := by
          have hpos : 0 < (1 - (x_i : ℝ)) / ((k : ℝ) + 2) := by positivity
          change (x_neg j_opp : ℝ) < (x_i : ℝ) + (1 - (x_i : ℝ)) / ((k : ℝ) + 2)
          linarith
        have hseq_val : allPayAuctionPayoff i (combineStrategy i (seq k) x_neg) =
            1 - (seq k : ℝ) := by
          have hc_j : combineStrategy i (seq k) x_neg (1 - i) = x_neg j_opp :=
            combineStrategy_of_ne hij (seq k) x_neg
          simp [allPayAuctionPayoff_def, hc_j, hylt_seq]
        have hdiff_lt : (1 - (x_i : ℝ)) / ((k : ℝ) + 2) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hN' : 1 - (x_i : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          have hkN : (N : ℝ) < (k : ℝ) + 2 := by
            have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          nlinarith
        change _ < allPayAuctionPayoff i (combineStrategy i (seq k) x_neg)
        rw [hseq_val]
        change _ < 1 - ((x_i : ℝ) + (1 - (x_i : ℝ)) / ((k : ℝ) + 2))
        linarith
      · push Not at hy_le
        let η : ℝ := min ε ((x_neg j_opp : ℝ) - (x_i : ℝ))
        have hη_pos : 0 < η := lt_min hε (sub_pos.mpr hy_le)
        obtain ⟨N, hN⟩ := exists_nat_gt ((1 - (x_i : ℝ)) / η)
        rw [eventually_atTop]
        refine ⟨N, fun k hk ↦ ?_⟩
        have hstep_lt : (1 - (x_i : ℝ)) / ((k : ℝ) + 2) < η := by
          rw [div_lt_iff₀ (by positivity)]
          have hN' : 1 - (x_i : ℝ) < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN
          have hkN : (N : ℝ) < (k : ℝ) + 2 := by
            have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          nlinarith
        have hcur_eq : allPayAuctionPayoff i (combineStrategy i x_i x_neg) = -(x_i : ℝ) := by
          have hc_j : combineStrategy i x_i x_neg (1 - i) = x_neg j_opp :=
            combineStrategy_of_ne hij x_i x_neg
          have hnot : ¬ ((x_neg j_opp : ℝ) < (x_i : ℝ)) := not_lt.mpr hy_le.le
          simp [allPayAuctionPayoff_def, hc_j, hnot, hy_le.ne]
        have hseq_lt_y : (seq k : ℝ) < (x_neg j_opp : ℝ) := by
          have hη2 : η ≤ (x_neg j_opp : ℝ) - (x_i : ℝ) := min_le_right _ _
          change (x_i : ℝ) + (1 - (x_i : ℝ)) / ((k : ℝ) + 2) < (x_neg j_opp : ℝ)
          linarith
        have hseq_eq : allPayAuctionPayoff i (combineStrategy i (seq k) x_neg) = -(seq k : ℝ) := by
          have hc_j : combineStrategy i (seq k) x_neg (1 - i) = x_neg j_opp :=
            combineStrategy_of_ne hij (seq k) x_neg
          have hnot : ¬ ((x_neg j_opp : ℝ) < (seq k : ℝ)) := not_lt.mpr hseq_lt_y.le
          simp [allPayAuctionPayoff_def, hc_j, hnot, hseq_lt_y.ne]
        have hη1 : η ≤ ε := min_le_left _ _
        rw [hcur_eq, hseq_eq]
        change -(x_i : ℝ) - ε < -((x_i : ℝ) + (1 - (x_i : ℝ)) / ((k : ℝ) + 2))
        linarith
    · rw [limsup_sliceDiscontinuitySet_eq_empty_iff]
      intro x_neg
      by_cases hy_le : (x_neg j_opp : ℝ) ≤ (x_i : ℝ)
      · refine Eventually.of_forall fun k ↦ notMem_sliceDiscontinuitySet_iff.mpr ?_
        refine continuousAt_allPayAuction_slice_of_ne i (seq k) x_neg hij ?_
        have hpos : 0 < (1 - (x_i : ℝ)) / ((k : ℝ) + 2) := by positivity
        change (x_neg j_opp : ℝ) ≠ (x_i : ℝ) + (1 - (x_i : ℝ)) / ((k : ℝ) + 2)
        linarith
      · push Not at hy_le
        obtain ⟨N, hN⟩ := exists_nat_gt ((1 - (x_i : ℝ)) / ((x_neg j_opp : ℝ) - (x_i : ℝ)))
        rw [eventually_atTop]
        refine ⟨N, fun k hk ↦ notMem_sliceDiscontinuitySet_iff.mpr ?_⟩
        refine continuousAt_allPayAuction_slice_of_ne i (seq k) x_neg hij ?_
        have hlt : (seq k : ℝ) < (x_neg j_opp : ℝ) := by
          change (x_i : ℝ) + (1 - (x_i : ℝ)) / ((k : ℝ) + 2) < (x_neg j_opp : ℝ)
          have hstep : (1 - (x_i : ℝ)) / ((k : ℝ) + 2) < (x_neg j_opp : ℝ) - (x_i : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]
            have hN' : 1 - (x_i : ℝ) < (N : ℝ) * ((x_neg j_opp : ℝ) - (x_i : ℝ)) :=
              (div_lt_iff₀ (sub_pos.mpr hy_le)).mp hN
            have hkN : (N : ℝ) < (k : ℝ) + 2 := by
              have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              linarith
            nlinarith
          linarith
        exact hlt.ne'

/-- The mixed extension of the two-player all-pay auction on $[0, 1]$ is payoff secure. -/
theorem isPayoffSecure_mixedExtension_allPayAuctionPayoff :
    IsPayoffSecure (mixedExtension allPayAuctionPayoff) :=
  isPayoffSecure_mixedExtension_of_isDisjointPayoffMatching
    measurable_allPayAuctionPayoff ⟨1, abs_allPayAuctionPayoff_le⟩
    isDisjointPayoffMatching_allPayAuctionPayoff

/-- Despite having discontinuous payoffs and no pure-strategy Nash equilibrium, the two-player
all-pay auction on $[0, 1]$ admits a mixed-strategy Nash equilibrium via disjoint payoff
matching. -/
theorem exists_isNashEquilibrium_mixedExtension_allPayAuctionPayoff :
    ∃ μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      IsNashEquilibrium (mixedExtension allPayAuctionPayoff) μ :=
  exists_isNashEquilibrium_mixedExtension_of_usc_sum_of_isDisjointPayoffMatching
    measurable_allPayAuctionPayoff ⟨1, abs_allPayAuctionPayoff_le⟩
    continuous_sum_allPayAuctionPayoff.upperSemicontinuous
    isDisjointPayoffMatching_allPayAuctionPayoff

end Witnesses

end GameTheory
