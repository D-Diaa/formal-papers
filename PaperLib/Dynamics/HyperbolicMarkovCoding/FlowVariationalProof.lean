module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteLowerBound
import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowEntropyBound
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Continuous-Time Variational Principle for Hyperbolic Flow Basic Sets

This module completes the pure-proof under standard Lean axioms of the Bowen–Ruelle
continuous-time variational principle
for $C^r$ ($r \ge 1$) flows on hyperbolic flow basic sets. Combining:
1. Finite topological entropy of $C^1$ maps and the continuous-to-discrete Bowen pressure bridge
   (`Dynamics.coverEntropy_lt_top_of_contMDiff_one`,
   `Dynamics.flowTopologicalPressure_eq_toReal_topologicalPressure`),
2. The discrete-time Walters upper bound and Misiurewicz lower bound
   (`Dynamics.kolmogorovSinaiEntropy_add_integral_le_topologicalPressure`,
   `Dynamics.exists_measurePreserving_freeEnergy_ge_sub`),
3. Time-averaging of time-`1`-invariant probability measures over `[0, 1]` via concavity of
   `Real.negMulLog` and dominated convergence, and
4. Subtype measure transfer between `↥Λ` and `M`,

we obtain
`flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ = flowMeasureVarPressure (fun t x ↦ φ t x) Λ ϕ`.

## Main declarations

- `Dynamics.bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure_proof`: complete proof in
  standard Lean axioms of
  `Dynamics.bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure`.
-/

@[expose] public section

open Bundle ENNReal Filter Finset Function Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Dynamics

/-! ### Part 1: Time-Averaging of Time-`1`-Invariant Probability Measures -/

section TimeAveraging

private lemma with_prob {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : Prop}
    (h : IsProbabilityMeasure μ) (hp : [IsProbabilityMeasure μ] → p) : p :=
  @hp h

private lemma isFinite_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : IsProbabilityMeasure μ) : IsFiniteMeasure μ :=
  ⟨by rw [@measure_univ α _ μ h]; exact ENNReal.one_lt_top⟩

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : IsProbabilityMeasure μ) (s : Set α) : μ.real s ≤ 1 := by
  rw [Measure.real, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ s)).trans_eq (@measure_univ α _ μ h))

private lemma measurableSet_of_mem_inf {X : Type*} [MeasurableSpace X]
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {C : Set X} (hC : C ∈ (P ⊓ Q).parts) : MeasurableSet C := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image] at hC
  rcases hC with ⟨_, ⟨A, B⟩, hAB, rfl⟩
  rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
  exact (hP A hA).inter (hQ B hB)

private noncomputable def bipartitionSet {X : Type*} (A : Set X) :
    Finpartition (Set.univ : Set X) := by
    classical
    refine Finpartition.ofErase ({A, Aᶜ} : Finset (Set X)) ?_ ?_
    · rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro S₁ h₁ S₂ h₂ hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact False.elim (hne rfl)
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact False.elim (hne rfl)
    · ext x
      simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_univ, iff_true]
      by_cases hx : x ∈ A
      · exact ⟨A, Or.inl rfl, hx⟩
      · exact ⟨Aᶜ, Or.inr rfl, hx⟩

private lemma parts_bipartitionSet_subset {X : Type*} (A : Set X) :
    (bipartitionSet A).parts ⊆ ({A, Aᶜ} : Finset (Set X)) := by
  classical
  dsimp [bipartitionSet, Finpartition.ofErase]
  exact Finset.erase_subset _ _

private lemma measurableSet_of_mem_bipartitionSet {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) {E : Set X} (hE : E ∈ (bipartitionSet A).parts) :
    MeasurableSet E := by
  have hmem := parts_bipartitionSet_subset A hE
  rcases Finset.mem_insert.mp hmem with rfl | hE'
  · exact hA
  · rw [Finset.mem_singleton.mp hE']; exact hA.compl

/-- Translation invariance of the Lebesgue integral over `[0, 1)` for a `1`-periodic measurable
function `f : ℝ → ℝ≥0∞`. -/
private lemma setLIntegral_Ico_add_of_periodic_one {f : ℝ → ℝ≥0∞}
    (hper : ∀ t : ℝ, f (t + 1) = f t) (s : ℝ) :
    ∫⁻ t in Set.Ico (0 : ℝ) 1, f (t + s) = ∫⁻ t in Set.Ico (0 : ℝ) 1, f t := by
  have hint_per : ∀ (m : ℤ) (t : ℝ), f (t + m) = f t := fun m ↦ by
    refine Int.induction_on m (fun t ↦ by simp) (fun n ih t ↦ ?_) (fun n ih t ↦ ?_)
    · rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
    · rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
      have h1 := hper (t + ((-n : ℤ) : ℝ) - 1)
      rw [sub_add_cancel] at h1
      rw [← h1, ih]
  let r : ℝ := Int.fract s
  have hr0 : 0 ≤ r := Int.fract_nonneg s
  have hr1 : r < 1 := Int.fract_lt_one s
  have hsr : ∀ t : ℝ, f (t + s) = f (t + r) := fun t ↦ by
    have hs_eq : t + s = (t + r) + (Int.floor s : ℤ) := by
      dsimp [r]; linarith [Int.fract_add_floor s]
    rw [hs_eq, hint_per]
  simp_rw [hsr]
  have hshift : ∀ (a b c : ℝ),
      ∫⁻ t in Set.Ico a b, f (t + c) = ∫⁻ u in Set.Ico (a + c) (b + c), f u := fun a b c ↦ by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (fun u ↦ (Set.Ico (a + c) (b + c)).indicator f u) c]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ico a b
    · have ht' : t + c ∈ Set.Ico (a + c) (b + c) := by
        simp only [Set.mem_Ico] at ht ⊢; exact ⟨by linarith, by linarith⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · have ht' : t + c ∉ Set.Ico (a + c) (b + c) := by
        simp only [Set.mem_Ico] at ht ⊢
        rintro ⟨h1, h2⟩; exact ht ⟨by linarith, by linarith⟩
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
  have hunion1 : Set.Ico (0 : ℝ) 1 = Set.Ico 0 (1 - r) ∪ Set.Ico (1 - r) 1 := by
    ext x; simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases lt_or_ge x (1 - r) with h | h
      · exact Or.inl ⟨hx0, h⟩
      · exact Or.inr ⟨h, hx1⟩
    · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
      · exact ⟨hx0, by linarith⟩
      · exact ⟨by linarith, hx1⟩
  have hdisj1 : Disjoint (Set.Ico (0 : ℝ) (1 - r)) (Set.Ico (1 - r) 1) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hunion2 : Set.Ico (0 : ℝ) 1 = Set.Ico 0 r ∪ Set.Ico r 1 := by
    ext x; simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases lt_or_ge x r with h | h
      · exact Or.inl ⟨hx0, h⟩
      · exact Or.inr ⟨h, hx1⟩
    · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
      · exact ⟨hx0, by linarith⟩
      · exact ⟨by linarith, hx1⟩
  have hdisj2 : Disjoint (Set.Ico (0 : ℝ) r) (Set.Ico r 1) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hpart1 : ∫⁻ t in Set.Ico (0 : ℝ) (1 - r), f (t + r) = ∫⁻ u in Set.Ico r 1, f u := by
    rw [hshift 0 (1 - r) r]; norm_num
  have hpart2 : ∫⁻ t in Set.Ico (1 - r) 1, f (t + r) = ∫⁻ u in Set.Ico 0 r, f u := by
    have heq : ∀ t : ℝ, f (t + r) = f (t + (r - 1)) := fun t ↦ by
      have h := hper (t + (r - 1))
      have harg : t + (r - 1) + 1 = t + r := by ring
      rwa [harg] at h
    simp_rw [heq]
    rw [hshift (1 - r) 1 (r - 1)]; norm_num
  calc ∫⁻ t in Set.Ico (0 : ℝ) 1, f (t + r)
      = ∫⁻ t in Set.Ico 0 (1 - r) ∪ Set.Ico (1 - r) 1, f (t + r) := by rw [hunion1]
    _ = (∫⁻ t in Set.Ico 0 (1 - r), f (t + r)) + ∫⁻ t in Set.Ico (1 - r) 1, f (t + r) :=
        lintegral_union measurableSet_Ico hdisj1
    _ = (∫⁻ u in Set.Ico r 1, f u) + ∫⁻ u in Set.Ico 0 r, f u := by rw [hpart1, hpart2]
    _ = (∫⁻ u in Set.Ico 0 r, f u) + ∫⁻ u in Set.Ico r 1, f u := add_comm _ _
    _ = ∫⁻ u in Set.Ico 0 r ∪ Set.Ico r 1, f u :=
        (lintegral_union measurableSet_Ico hdisj2).symm
    _ = ∫⁻ u in Set.Ico 0 1, f u := by rw [← hunion2]

/-- Small-diameter uniform entropy approximation: for any measurable partition `R` and `ε > 0`,
there exists `d₀ > 0` such that EVERY measurable partition `P'` with atom diameter `< d₀`
satisfies `h_ν(T, R) ≤ h_ν(T, P') + ε`. -/
private lemma dynamicalPartitionEntropy_le_of_small_diam {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {ν : Measure X} [IsProbabilityMeasure ν] (hν : MeasurePreserving T ν ν)
    {R : Finpartition (Set.univ : Set X)} (hR : ∀ A ∈ R.parts, MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (P' : Finpartition (Set.univ : Set X)),
      (∀ B ∈ P'.parts, MeasurableSet B) →
      (∀ B ∈ P'.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < d₀) →
      dynamicalPartitionEntropy T ν R ≤ dynamicalPartitionEntropy T ν P' + ε := by
  classical
  -- Step 1: Choose `η > 0` controlling `H(bipartition K₀) + ν(K₀) * log |R| ≤ ε`.
  let aux : ℝ → ℝ := fun u ↦
    Real.negMulLog u + Real.negMulLog (1 - u) + u * Real.log R.parts.card
  have haux_cont : Continuous aux := by
    refine ((Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).add
      (continuous_id.mul continuous_const))
  have haux0 : aux 0 = 0 := by simp [aux]
  obtain ⟨η₀, hη₀, hη₀_bound⟩ :=
    Metric.continuousAt_iff.mp haux_cont.continuousAt ε hε
  let η : ℝ := min (η₀ / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hη₀) (by norm_num)
  have haux_le : ∀ u : ℝ, 0 ≤ u → u ≤ η → aux u ≤ ε := fun u hu0 huη ↦ by
    have hdist : dist u 0 < η₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0]
      exact lt_of_le_of_lt (huη.trans (min_le_left _ _)) (half_lt_self hη₀)
    have hlt := hη₀_bound hdist
    rw [haux0, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self (aux u)).trans hlt.le
  -- Step 2: Inner-regular compact subsets `K A ⊆ A` with small complement `K₀`.
  let c_k : ℝ := η / ((R.parts.card : ℝ) + 1)
  have hc_k : 0 < c_k := div_pos hη (by positivity)
  have hex_K : ∀ A : Set X, ∃ K : Set X,
      A ∈ R.parts → K ⊆ A ∧ IsCompact K ∧ ν (A \ K) < ENNReal.ofReal c_k := fun A ↦ by
    by_cases hA : A ∈ R.parts
    · obtain ⟨K, hKA, hKc, hKlt⟩ :=
        (hR A hA).exists_isCompact_sdiff_lt (measure_ne_top ν A)
          (ENNReal.ofReal_pos.mpr hc_k).ne'
      exact ⟨K, fun _ ↦ ⟨hKA, hKc, hKlt⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (hA h)⟩
  let K : Set X → Set X := fun A ↦ (hex_K A).choose
  have hK_sub : ∀ A ∈ R.parts, K A ⊆ A := fun A hA ↦ ((hex_K A).choose_spec hA).1
  have hK_comp : ∀ A ∈ R.parts, IsCompact (K A) := fun A hA ↦ ((hex_K A).choose_spec hA).2.1
  have hK_lt : ∀ A ∈ R.parts, ν (A \ K A) < ENNReal.ofReal c_k :=
    fun A hA ↦ ((hex_K A).choose_spec hA).2.2
  let K₀ : Set X := (⋃ A ∈ R.parts, K A)ᶜ
  have hK₀_open : IsOpen K₀ := (R.parts.isCompact_biUnion hK_comp).isClosed.isOpen_compl
  have hK₀_meas : MeasurableSet K₀ := hK₀_open.measurableSet
  have hK₀_sub : K₀ ⊆ ⋃ A ∈ R.parts, A \ K A := by
    intro x hx
    have hsup : (⋃ A ∈ R.parts, A) = Set.univ := by
      simpa [sup_id_set_eq_sUnion] using R.sup_parts
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    have hxnot : x ∉ K A := fun hxK ↦ hx (Set.mem_iUnion₂.mpr ⟨A, hA, hxK⟩)
    exact Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxnot⟩
  have hK₀_real : ν.real K₀ ≤ η := by
    have h1 : ν K₀ ≤ ∑ A ∈ R.parts, ν (A \ K A) :=
      (measure_mono hK₀_sub).trans (measure_biUnion_finset_le R.parts fun A ↦ A \ K A)
    have h2 : ∑ A ∈ R.parts, ν (A \ K A) ≤ ∑ _A ∈ R.parts, ENNReal.ofReal c_k :=
      Finset.sum_le_sum fun A hA ↦ (hK_lt A hA).le
    have h3 : (∑ _A ∈ R.parts, ENNReal.ofReal c_k) = ENNReal.ofReal ((R.parts.card : ℝ) * c_k) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h4 : (R.parts.card : ℝ) * c_k ≤ η := by
      dsimp [c_k]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h5 : ν K₀ ≤ ENNReal.ofReal η :=
      (h1.trans h2).trans (h3 ▸ ENNReal.ofReal_le_ofReal h4)
    rw [Measure.real, ← ENNReal.toReal_ofReal hη.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h5
  -- Step 3: Positive separation `d₀ > 0` between distinct compact sets `K A` and `K A'`.
  have hpair_sep : ∀ p : R.parts × R.parts, ∃ d : ℝ, 0 < d ∧
      (p.1 ≠ p.2 → ∀ x ∈ K p.1.1, ∀ y ∈ K p.2.1, d ≤ dist x y) := fun p ↦ by
    by_cases hcond : p.1 ≠ p.2 ∧ (K p.1.1).Nonempty ∧ (K p.2.1).Nonempty
    · rcases hcond with ⟨hne, h1, h2⟩
      have hcomp : IsCompact (K p.1.1 ×ˢ K p.2.1) :=
        (hK_comp p.1.1 p.1.2).prod (hK_comp p.2.1 p.2.2)
      obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn (h1.prod h2) continuous_dist.continuousOn
      have hpos : 0 < dist z₀.1 z₀.2 := by
        refine dist_pos.mpr fun heq ↦ ?_
        have hne' : p.1.1 ≠ p.2.1 := fun h ↦ hne (Subtype.ext h)
        exact Set.disjoint_left.mp (R.disjoint p.1.2 p.2.2 hne')
          (hK_sub p.1.1 p.1.2 hz₀.1) (heq ▸ hK_sub p.2.1 p.2.2 hz₀.2)
      exact ⟨dist z₀.1 z₀.2, hpos, fun _ x hx y hy ↦ by
        simpa using hmin (Set.mk_mem_prod hx hy)⟩
    · refine ⟨1, one_pos, fun hne x hx y hy ↦ ?_⟩
      exact False.elim (hcond ⟨hne, ⟨x, hx⟩, ⟨y, hy⟩⟩)
  let pairD : R.parts × R.parts → ℝ := fun p ↦ (hpair_sep p).choose
  have hpairD_pos : ∀ p, 0 < pairD p := fun p ↦ (hpair_sep p).choose_spec.1
  have hpairD_le : ∀ p, p.1 ≠ p.2 → ∀ x ∈ K p.1.1, ∀ y ∈ K p.2.1, pairD p ≤ dist x y :=
    fun p ↦ (hpair_sep p).choose_spec.2
  have hR_ne : R.parts.Nonempty := R.parts_nonempty Set.univ_nonempty.ne_empty
  have huniv_ne : (Finset.univ : Finset (R.parts × R.parts)).Nonempty := by
    obtain ⟨A₀, hA₀⟩ := hR_ne
    exact ⟨(⟨A₀, hA₀⟩, ⟨A₀, hA₀⟩), Finset.mem_univ _⟩
  let d₀ : ℝ := (Finset.univ : Finset (R.parts × R.parts)).inf' huniv_ne pairD
  have hd₀_pos : 0 < d₀ :=
    (Finset.lt_inf'_iff huniv_ne).mpr fun p _ ↦ hpairD_pos p
  have hd₀_le : ∀ A ∈ R.parts, ∀ A' ∈ R.parts, A ≠ A' →
      ∀ x ∈ K A, ∀ y ∈ K A', d₀ ≤ dist x y := fun A hA A' hA' hne x hx y hy ↦ by
    let p : R.parts × R.parts := (⟨A, hA⟩, ⟨A', hA'⟩)
    have hpne : p.1 ≠ p.2 := fun h ↦ hne (congrArg Subtype.val h)
    exact (Finset.inf'_le pairD (Finset.mem_univ p)).trans (hpairD_le p hpne x hx y hy)
  -- Step 4: Verify the uniform bound for any small-diameter measurable partition `P'`.
  refine ⟨d₀, hd₀_pos, fun P' hP' hdiam ↦ ?_⟩
  let B_K : Finpartition (Set.univ : Set X) := bipartitionSet K₀
  have hBK_meas : ∀ E ∈ B_K.parts, MeasurableSet E := fun _ ↦
    measurableSet_of_mem_bipartitionSet hK₀_meas
  have hBK_ent : partitionEntropy ν B_K ≤
      Real.negMulLog (ν.real K₀) + Real.negMulLog (1 - ν.real K₀) := by
    have hK₀_ne : K₀ ≠ K₀ᶜ := by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      intro heq
      have hiff : x₀ ∈ K₀ ↔ x₀ ∉ K₀ := by
        constructor
        · intro hx; rwa [heq] at hx
        · intro hx
          have hx' : x₀ ∈ K₀ᶜ := hx
          rwa [← heq] at hx'
      exact iff_not_self hiff
    have hsub : B_K.parts ⊆ ({K₀, K₀ᶜ} : Finset (Set X)) := parts_bipartitionSet_subset K₀
    have hnn : ∀ E ∈ ({K₀, K₀ᶜ} : Finset (Set X)), 0 ≤ Real.negMulLog (ν.real E) := fun E _ ↦
      Real.negMulLog_nonneg measureReal_nonneg
        (measureReal_le_one_of_prob ‹IsProbabilityMeasure ν› E)
    have hcompl_real : ν.real K₀ᶜ = 1 - ν.real K₀ := by
      rw [Measure.real, Measure.real, measure_compl hK₀_meas (measure_ne_top ν K₀),
        measure_univ, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
        ENNReal.toReal_one]
    rw [partitionEntropy_def]
    calc ∑ E ∈ B_K.parts, Real.negMulLog (ν.real E)
        ≤ ∑ E ∈ ({K₀, K₀ᶜ} : Finset (Set X)), Real.negMulLog (ν.real E) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun E hE _ ↦ hnn E hE
      _ = Real.negMulLog (ν.real K₀) + Real.negMulLog (ν.real K₀ᶜ) :=
          Finset.sum_pair hK₀_ne
      _ = Real.negMulLog (ν.real K₀) + Real.negMulLog (1 - ν.real K₀) := by rw [hcompl_real]
  have hP'BK_meas : ∀ C ∈ (P' ⊓ B_K).parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_inf hP' hBK_meas
  have hcov : ∀ C ∈ (P' ⊓ B_K).parts, (∃ A ∈ R.parts, C ⊆ A) ∨ C ⊆ K₀ := by
    intro C hC
    rw [Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image] at hC
    rcases hC with ⟨hCne, ⟨B, E⟩, hBE, rfl⟩
    rcases Finset.mem_product.mp hBE with ⟨hB, hE⟩
    have hE_mem : E ∈ ({K₀, K₀ᶜ} : Finset (Set X)) := parts_bipartitionSet_subset K₀ hE
    rcases Finset.mem_insert.mp hE_mem with rfl | hE'
    · exact Or.inr Set.inter_subset_right
    · rw [Finset.mem_singleton] at hE'; subst hE'
      obtain ⟨x₀, hx₀B, hx₀Kc⟩ := Set.nonempty_iff_ne_empty.mpr hCne
      have hx₀_mem : x₀ ∈ ⋃ A ∈ R.parts, K A := by
        simpa [K₀] using hx₀Kc
      obtain ⟨A₀, hA₀, hx₀K⟩ := Set.mem_iUnion₂.mp hx₀_mem
      refine Or.inl ⟨A₀, hA₀, fun y ⟨hyB, hyKc⟩ ↦ ?_⟩
      have hy_mem : y ∈ ⋃ A ∈ R.parts, K A := by simpa [K₀] using hyKc
      obtain ⟨A₁, hA₁, hyK⟩ := Set.mem_iUnion₂.mp hy_mem
      have hAeq : A₁ = A₀ := by
        by_contra hne
        have hge : d₀ ≤ dist x₀ y := hd₀_le A₀ hA₀ A₁ hA₁ (Ne.symm hne) x₀ hx₀K y hyK
        exact not_lt.mpr hge (hdiam B hB x₀ hx₀B y hyB)
      exact hK_sub A₀ hA₀ (hAeq ▸ hyK)
  have hcond_inf : condPartitionEntropy ν R (P' ⊓ B_K) ≤ ν.real K₀ * Real.log R.parts.card :=
    condPartitionEntropy_le_measureReal_mul_log_card hR hP'BK_meas hcov
  have hcond_BK : condPartitionEntropy ν B_K P' ≤ partitionEntropy ν B_K :=
    condPartitionEntropy_le_partitionEntropy hBK_meas hP'
  have hcond_chain : condPartitionEntropy ν R P' ≤
      condPartitionEntropy ν B_K P' + condPartitionEntropy ν R (P' ⊓ B_K) := by
    have hmono : partitionEntropy ν (R ⊓ P') ≤ partitionEntropy ν (R ⊓ (P' ⊓ B_K)) :=
      partitionEntropy_anti
        (fun _ h ↦ measurableSet_of_mem_inf hR hP'BK_meas h)
        (inf_le_inf_left R inf_le_left)
    rw [condPartitionEntropy_def, condPartitionEntropy_def, condPartitionEntropy_def,
      show B_K ⊓ P' = P' ⊓ B_K from inf_comm B_K P']
    linarith
  have hcond_eps : condPartitionEntropy ν R P' ≤ ε := by
    have hle_aux : condPartitionEntropy ν R P' ≤ aux (ν.real K₀) := by
      dsimp [aux]; linarith
    exact hle_aux.trans (haux_le (ν.real K₀) measureReal_nonneg hK₀_real)
  exact (hν.dynamicalPartitionEntropy_le_add hP' hR).trans (add_le_add le_rfl hcond_eps)

/-- Every compact metric space admits a finite Borel partition of atom diameter `< δ` for any
`δ > 0`. -/
private lemma exists_measurable_finpartition_diam_lt {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Finpartition (Set.univ : Set X),
      (∀ B ∈ Q.parts, MeasurableSet B) ∧
      (∀ B ∈ Q.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ) := by
  classical
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (δ / 2) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (δ / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  let c : Fin s.card → X := fun i ↦ (s.equivFin.symm i).1
  have hc_cov : ∀ x : X, ∃ i : Fin s.card, x ∈ Metric.ball (c i) (δ / 2) := fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    refine ⟨s.equivFin ⟨y, hy⟩, ?_⟩
    simpa [c] using hxy
  let piece : Fin s.card → Set X := fun i ↦
    Metric.ball (c i) (δ / 2) \ ⋃ j : Fin s.card, if j < i then Metric.ball (c j) (δ / 2) else ∅
  have hpiece_meas : ∀ i : Fin s.card, MeasurableSet (piece i) := fun i ↦ by
    refine Metric.isOpen_ball.measurableSet.diff ?_
    refine MeasurableSet.iUnion fun j ↦ ?_
    split_ifs
    · exact Metric.isOpen_ball.measurableSet
    · exact MeasurableSet.empty
  have hpiece_disj : Pairwise fun i j : Fin s.card ↦ Disjoint (piece i) (piece j) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 ?_
      exact Set.mem_iUnion.mpr ⟨i, by simp only [hij, ↓reduceIte]; exact hxi.1⟩
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.2 ?_
      exact Set.mem_iUnion.mpr ⟨j, by simp only [hji, ↓reduceIte]; exact hxj.1⟩
  have hpiece_cov : ∀ x : X, ∃ i : Fin s.card, x ∈ piece i := fun x ↦ by
    let idx : Finset (Fin s.card) := Finset.univ.filter fun i ↦ x ∈ Metric.ball (c i) (δ / 2)
    have hidx_ne : idx.Nonempty := by
      obtain ⟨i, hi⟩ := hc_cov x
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin s.card := idx.min' hidx_ne
    have hi₀ : x ∈ Metric.ball (c i₀) (δ / 2) :=
      (Finset.mem_filter.mp (Finset.min'_mem idx hidx_ne)).2
    refine ⟨i₀, hi₀, fun hmem ↦ ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    by_cases hji : j < i₀
    · simp only [hji, ↓reduceIte] at hj
      have hjmem : j ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      exact not_lt.mpr (Finset.min'_le idx j hjmem) hji
    · simp only [hji, ↓reduceIte] at hj; exact hj
  let S : Finset (Set X) := Finset.univ.image piece
  have hS_indep : S.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact hpiece_disj fun hij ↦ hne (congrArg piece hij)
  have hS_sup : S.sup id = (Set.univ : Set X) := by
    rw [Finset.sup_id_set_eq_sUnion]
    ext x; simp only [Set.mem_sUnion, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := hpiece_cov x
    exact ⟨piece i, ⟨i, rfl⟩, hi⟩
  let Q : Finpartition (Set.univ : Set X) := Finpartition.ofErase S hS_indep hS_sup
  refine ⟨Q, fun B hB ↦ ?_, fun B hB x hx y hy ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    exact hpiece_meas i
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    calc dist x y ≤ dist x (c i) + dist (c i) y := dist_triangle x (c i) y
      _ = dist x (c i) + dist y (c i) := by rw [dist_comm (c i) y]
      _ < δ / 2 + δ / 2 := add_lt_add hx.1 hy.1
      _ = δ := add_halves δ

/-- Pullback of a dynamical refinement commutes with any commuting self-map. -/
private lemma preimage_dynamicalRefinement_comm {X : Type*} {T S : X → X}
    (hcomm : ∀ x, S (T x) = T (S x)) (Q : Finpartition (Set.univ : Set X)) :
    ∀ n : ℕ, (Q.preimage S).dynamicalRefinement T n = (Q.dynamicalRefinement T n).preimage S
  | 0 => by simp
  | n + 1 => by
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ,
      preimage_dynamicalRefinement_comm hcomm Q n, Finpartition.preimage_inf]
    congr 1
    ext C
    simp only [Finpartition.mem_parts_preimage_iff]
    constructor
    · rintro ⟨hCne, B, ⟨_, A, hA, rfl⟩, rfl⟩
      have hpre : T ⁻¹' (S ⁻¹' A) = S ⁻¹' (T ⁻¹' A) := by
        ext x; simp [hcomm x]
      refine ⟨hCne, T ⁻¹' A, ⟨fun he ↦ hCne (by rw [hpre, he, Set.preimage_empty]), A, hA,
        rfl⟩, hpre.symm⟩
    · rintro ⟨hCne, B, ⟨_, A, hA, rfl⟩, rfl⟩
      have hpre : S ⁻¹' (T ⁻¹' A) = T ⁻¹' (S ⁻¹' A) := by
        ext x; simp [hcomm x]
      refine ⟨hCne, S ⁻¹' A, ⟨fun he ↦ hCne (by rw [hpre, he, Set.preimage_empty]), A, hA,
        rfl⟩, hpre.symm⟩

/-- **Time-Averaging Theorem**: for any continuous flow `g : Flow ℝ X` on a compact nonempty Borel
metric space `X`, any continuous observable `ϕ : X → ℝ`, and any `g 1`-invariant Borel probability
measure `ν`, the time-averaged measure `μ = (volume|_{[0, 1]} × ν).map (fun (t, x) ↦ g t x)` is a
fully flow-invariant Borel probability measure satisfying
`∫ ϕ dμ = ∫ (∫_0^1 ϕ(g^t x) dt) dν` and `h_ν(g 1) ≤ h_μ(g 1)`. -/
private lemma exists_flowInvariant_timeAverage {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (g : Flow ℝ X) {ϕ : X → ℝ} (hϕ : Continuous ϕ)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : MeasurePreserving (g 1) ν ν) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      (∀ s : ℝ, MeasurePreserving (g s) μ μ) ∧
      (∫ x, ϕ x ∂μ = ∫ x, flowBirkhoffIntegral g ϕ 1 x ∂ν) ∧
      kolmogorovSinaiEntropy (g 1) ν ≤ kolmogorovSinaiEntropy (g 1) μ := by
  classical
  let vol01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hvol01_prob : IsProbabilityMeasure vol01 := ⟨by
    dsimp [vol01]
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let F : ℝ × X → X := fun p ↦ g p.1 p.2
  have hF_cont : Continuous F := g.continuous continuous_fst continuous_snd
  have hF_meas : Measurable F := hF_cont.measurable
  let μ : Measure X := (vol01.prod ν).map F
  have hprod_prob : IsProbabilityMeasure (vol01.prod ν) := ⟨by
    rw [← Set.univ_prod_univ, Measure.prod_prod, @measure_univ ℝ _ vol01 hvol01_prob, measure_univ,
      mul_one]⟩
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hF_meas MeasurableSet.univ, Set.preimage_univ]
    exact @measure_univ (ℝ × X) _ (vol01.prod ν) hprod_prob⟩
  have hμ_apply : ∀ {A : Set X}, MeasurableSet A →
      μ A = ∫⁻ t, ν ((g t) ⁻¹' A) ∂vol01 := fun {A} hA ↦ by
    rw [Measure.map_apply hF_meas hA, Measure.prod_apply (hF_meas hA)]
    rfl
  -- Part A: Full flow invariance `∀ s, MeasurePreserving (g s) μ μ`.
  have hμ_inv : ∀ s : ℝ, MeasurePreserving (g s) μ μ := fun s ↦ by
    have hgs_meas : Measurable (g s) := (g.continuous continuous_const continuous_id).measurable
    refine ⟨hgs_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hgs_meas hA, hμ_apply (hgs_meas hA), hμ_apply hA]
    have hpre : ∀ t : ℝ, (g t) ⁻¹' ((g s) ⁻¹' A) = (g (t + s)) ⁻¹' A := fun t ↦ by
      ext x; simp only [Set.mem_preimage]
      rw [← g.map_add, add_comm s t]
    simp_rw [hpre]
    have hper : ∀ t : ℝ, ν ((g (t + 1)) ⁻¹' A) = ν ((g t) ⁻¹' A) := fun t ↦ by
      have heq : (g (t + 1)) ⁻¹' A = (g 1) ⁻¹' ((g t) ⁻¹' A) := by
        ext x; simp only [Set.mem_preimage]; rw [g.map_add]
      rw [heq]
      exact hν.measure_preimage
        (((g.continuous continuous_const continuous_id).measurable hA).nullMeasurableSet)
    dsimp only [vol01]
    rw [← restrict_Ico_eq_restrict_Icc]
    exact setLIntegral_Ico_add_of_periodic_one (f := fun t ↦ ν ((g t) ⁻¹' A)) hper s
  -- Part B: Integral identity `∫ ϕ dμ = ∫ (flowBirkhoffIntegral g ϕ 1) dν`.
  have hμ_int : ∫ x, ϕ x ∂μ = ∫ x, flowBirkhoffIntegral g ϕ 1 x ∂ν := by
    have hϕF_cont : Continuous (fun p : ℝ × X ↦ ϕ (F p)) := hϕ.comp hF_cont
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      ((isCompact_Icc.prod isCompact_univ).image hϕF_cont).isBounded
    have hae_mem : ∀ᵐ p : ℝ × X ∂(vol01.prod ν),
        p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X) := by
      rw [ae_iff]
      have hsub : {p : ℝ × X | ¬ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X)} ⊆
          (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ (Set.univ : Set X) := by
        rintro ⟨t, x⟩ ht; exact ⟨fun h ↦ ht ⟨h, Set.mem_univ x⟩, Set.mem_univ x⟩
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod]
      dsimp only [vol01]
      rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty,
        zero_mul]
    have hϕF_int : Integrable (fun p : ℝ × X ↦ ϕ (F p)) (vol01.prod ν) :=
      with_prob hprod_prob (Integrable.of_bound hϕF_cont.aestronglyMeasurable C
        (hae_mem.mono fun p hp ↦ hC (ϕ (F p)) (Set.mem_image_of_mem _ hp)))
    calc ∫ x, ϕ x ∂μ
        = ∫ p, ϕ (F p) ∂(vol01.prod ν) :=
          integral_map hF_meas.aemeasurable hϕ.aestronglyMeasurable
      _ = ∫ x, (∫ t, ϕ (g t x) ∂vol01) ∂ν := integral_prod_symm _ hϕF_int
      _ = ∫ x, flowBirkhoffIntegral g ϕ 1 x ∂ν := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [vol01]
          rw [flowBirkhoffIntegral_def, intervalIntegral.integral_of_le zero_le_one,
            restrict_Ioc_eq_restrict_Icc]
  -- Part C: Entropy inequality `h_ν(g 1) ≤ h_μ(g 1)`.
  have hμ_ent : kolmogorovSinaiEntropy (g 1) ν ≤ kolmogorovSinaiEntropy (g 1) μ := by
    by_cases htop : kolmogorovSinaiEntropy (g 1) μ = ⊤
    · rw [htop]; exact le_top
    rw [kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun R hR ↦ ?_
    have hreal_le : dynamicalPartitionEntropy (g 1) ν R ≤
        (kolmogorovSinaiEntropy (g 1) μ).toReal := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨d₀, hd₀, happrox⟩ := dynamicalPartitionEntropy_le_of_small_diam hν hR hε
      -- Uniform continuity of `(t, x) ↦ g (-t) x` on `[0, 1] × X`.
      have hneg_cont : Continuous (fun p : ℝ × X ↦ g (-p.1) p.2) :=
        g.continuous continuous_fst.neg continuous_snd
      have hneg_uc : UniformContinuousOn (fun p : ℝ × X ↦ g (-p.1) p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X)) :=
        (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hneg_cont.continuousOn
      obtain ⟨δ', hδ', huc_bound⟩ := Metric.uniformContinuousOn_iff.mp hneg_uc d₀ hd₀
      obtain ⟨Q, hQ_meas, hQ_diam⟩ := exists_measurable_finpartition_diam_lt (X := X) hδ'
      let Qt : ℝ → Finpartition (Set.univ : Set X) := fun t ↦ Q.preimage (g t)
      have hQt_meas : ∀ t : ℝ, ∀ B ∈ (Qt t).parts, MeasurableSet B := fun t _ ↦
        Finpartition.measurableSet_of_mem_preimage hQ_meas
          (g.continuous continuous_const continuous_id).measurable
      have hQt_diam : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ B ∈ (Qt t).parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < d₀ := fun t ht B hB x hx y hy ↦ by
        obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
        have hdist_gt : dist (g t x) (g t y) < δ' := hQ_diam A hA (g t x) hx (g t y) hy
        have hpdist : dist (t, g t x) (t, g t y) < δ' := by
          simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist_gt
        have hlt := huc_bound (t, g t x) ⟨ht, Set.mem_univ _⟩ (t, g t y) ⟨ht, Set.mem_univ _⟩
          hpdist
        have hinvx : g (-t) (g t x) = x := by rw [← g.map_add, neg_add_cancel, g.map_zero_apply]
        have hinvy : g (-t) (g t y) = y := by rw [← g.map_add, neg_add_cancel, g.map_zero_apply]
        rwa [hinvx, hinvy] at hlt
      have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          dynamicalPartitionEntropy (g 1) ν R - ε ≤
            dynamicalPartitionEntropy (g 1) ν (Qt t) := fun t ht ↦ by
        linarith [happrox (Qt t) (hQt_meas t) (hQt_diam t ht)]
      -- Relate `partitionEntropy ν ((Qt t).dynamicalRefinement (g 1) n)` to `ν.map (g t)`.
      have hcomm : ∀ t : ℝ, ∀ x : X, g t (g 1 x) = g 1 (g t x) := fun t x ↦ by
        rw [← g.map_add, ← g.map_add, add_comm]
      have hgt_meas : ∀ t : ℝ, Measurable (g t) := fun t ↦
        (g.continuous continuous_const continuous_id).measurable
      have hQn_meas : ∀ n : ℕ, ∀ D ∈ (Q.dynamicalRefinement (g 1) n).parts, MeasurableSet D :=
        fun n _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ_meas (hgt_meas 1) n
      have hH_eq : ∀ (n : ℕ) (t : ℝ),
          partitionEntropy ν ((Qt t).dynamicalRefinement (g 1) n) =
            partitionEntropy (ν.map (g t)) (Q.dynamicalRefinement (g 1) n) := fun n t ↦ by
        rw [preimage_dynamicalRefinement_comm (hcomm t) Q n]
        have hmp_t : MeasurePreserving (g t) ν (ν.map (g t)) := ⟨hgt_meas t, rfl⟩
        exact hmp_t.partitionEntropy_preimage (hQn_meas n)
      -- Finite-`n` integral Jensen bound over `vol01`.
      let seqF : ℕ → ℝ → ℝ := fun n t ↦
        partitionEntropy ν ((Qt t).dynamicalRefinement (g 1) (n + 1)) / ((n + 1 : ℕ) : ℝ)
      have hmeas_D : ∀ {D : Set X}, MeasurableSet D →
          Measurable (fun t : ℝ ↦ (ν.map (g t)).real D) := fun {D} hD ↦ by
        have heq : (fun t : ℝ ↦ (ν.map (g t)).real D) =
            fun t : ℝ ↦ (ν (Prod.mk t ⁻¹' (F ⁻¹' D))).toReal := by
          ext t; rw [Measure.real, Measure.map_apply (hgt_meas t) hD]; rfl
        rw [heq]
        exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (hF_meas hD))
      have hint_D : ∀ {D : Set X}, MeasurableSet D →
          ∫ t, (ν.map (g t)).real D ∂vol01 = μ.real D := fun {D} hD ↦ by
        have heq : (fun t : ℝ ↦ (ν.map (g t)).real D) =
            fun t : ℝ ↦ (ν ((g t) ⁻¹' D)).toReal := by
          ext t; rw [Measure.real, Measure.map_apply (hgt_meas t) hD]
        rw [heq, Measure.real, hμ_apply hD]
        have hmeas_enn : Measurable (fun t : ℝ ↦ ν ((g t) ⁻¹' D)) :=
          measurable_measure_prodMk_left (hF_meas hD)
        exact integral_toReal hmeas_enn.aemeasurable
          (Eventually.of_forall fun t ↦ measure_lt_top ν _)
      have hseqF_meas : ∀ n : ℕ, Measurable (seqF n) := fun n ↦ by
        have heq : seqF n = fun t ↦
            (∑ D ∈ (Q.dynamicalRefinement (g 1) (n + 1)).parts,
              Real.negMulLog ((ν.map (g t)).real D)) / ((n + 1 : ℕ) : ℝ) := by
          ext t; dsimp only [seqF]; rw [hH_eq (n + 1) t, partitionEntropy_def]
        rw [heq]
        refine (Finset.measurable_sum _ fun D hD ↦ ?_).div_const _
        exact Real.continuous_negMulLog.measurable.comp (hmeas_D (hQn_meas (n + 1) D hD))
      have hjensen_n : ∀ n : ℕ,
          ∫ t, seqF n t ∂vol01 ≤
            partitionEntropy μ (Q.dynamicalRefinement (g 1) (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
        intro n
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have heq : seqF n = fun t ↦
            (∑ D ∈ (Q.dynamicalRefinement (g 1) (n + 1)).parts,
              Real.negMulLog ((ν.map (g t)).real D)) / ((n + 1 : ℕ) : ℝ) := by
          ext t; dsimp only [seqF]; rw [hH_eq (n + 1) t, partitionEntropy_def]
        rw [heq, integral_div]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have hint_nml : ∀ D ∈ (Q.dynamicalRefinement (g 1) (n + 1)).parts,
            Integrable (fun t ↦ Real.negMulLog ((ν.map (g t)).real D)) vol01 := fun D hD ↦ by
          refine with_prob hvol01_prob (Integrable.of_bound
            (Real.continuous_negMulLog.measurable.comp
              (hmeas_D (hQn_meas (n + 1) D hD))).aestronglyMeasurable 1
            (Eventually.of_forall fun t ↦ ?_))
          have hprob_t : IsProbabilityMeasure (ν.map (g t)) :=
            ⟨by rw [Measure.map_apply (hgt_meas t) MeasurableSet.univ, Set.preimage_univ,
              measure_univ]⟩
          have h0 : 0 ≤ (ν.map (g t)).real D := measureReal_nonneg
          have h1 : (ν.map (g t)).real D ≤ 1 := measureReal_le_one_of_prob hprob_t D
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
          linarith [Real.negMulLog_le_one_sub_self h0]
        rw [integral_finsetSum _ hint_nml, partitionEntropy_def]
        refine Finset.sum_le_sum fun D hD ↦ ?_
        have hDmeas : MeasurableSet D := hQn_meas (n + 1) D hD
        have hint_val : Integrable (fun t ↦ (ν.map (g t)).real D) vol01 := by
          refine with_prob hvol01_prob (Integrable.of_bound
            (hmeas_D hDmeas).aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_))
          have hprob_t : IsProbabilityMeasure (ν.map (g t)) :=
            ⟨by rw [Measure.map_apply (hgt_meas t) MeasurableSet.univ, Set.preimage_univ,
              measure_univ]⟩
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one_of_prob hprob_t D
        have hJ : ∫ t, Real.negMulLog ((ν.map (g t)).real D) ∂vol01 ≤
            Real.negMulLog (∫ t, (ν.map (g t)).real D ∂vol01) :=
          with_prob hvol01_prob (Real.concaveOn_negMulLog.le_map_integral
            Real.continuous_negMulLog.continuousOn isClosed_Ici
            (Eventually.of_forall fun _ ↦ measureReal_nonneg) hint_val (hint_nml D hD))
        rwa [hint_D hDmeas] at hJ
      -- Pass to `n → ∞` via dominated convergence.
      have hseqF_bound : ∀ n : ℕ, ∀ t : ℝ, ‖seqF n t‖ ≤ Real.log Q.parts.card := fun n t ↦ by
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hprob_t : IsProbabilityMeasure (ν.map (g t)) :=
          ⟨by rw [Measure.map_apply (hgt_meas t) MeasurableSet.univ, Set.preimage_univ,
            measure_univ]⟩
        have hnn : 0 ≤ seqF n t :=
          div_nonneg (partitionEntropy_nonneg _) hn_pos.le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        dsimp only [seqF]
        rw [hH_eq (n + 1) t, div_le_iff₀ hn_pos, mul_comm]
        exact @partitionEntropy_dynamicalRefinement_le X _ (g 1) (hgt_meas 1) Q hQ_meas (n + 1)
          (ν.map (g t)) hprob_t
      have hseqF_lim : ∀ t : ℝ, Tendsto (fun n ↦ seqF n t) atTop
          (𝓝 (dynamicalPartitionEntropy (g 1) ν (Qt t))) := fun t ↦
        (hν.tendsto_partitionEntropy_div (hQt_meas t)).comp (tendsto_add_atTop_nat 1)
      have hlim_int : Tendsto (fun n ↦ ∫ t, seqF n t ∂vol01) atTop
          (𝓝 (∫ t, dynamicalPartitionEntropy (g 1) ν (Qt t) ∂vol01)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ Real.log Q.parts.card)
          (fun n ↦ (hseqF_meas n).aestronglyMeasurable)
          (with_prob hvol01_prob (integrable_const _))
          (fun n ↦ Eventually.of_forall (hseqF_bound n))
          (Eventually.of_forall hseqF_lim)
      have hlim_rhs : Tendsto (fun n ↦
          partitionEntropy μ (Q.dynamicalRefinement (g 1) (n + 1)) / ((n + 1 : ℕ) : ℝ)) atTop
          (𝓝 (dynamicalPartitionEntropy (g 1) μ Q)) :=
        (with_prob hμ_prob ((hμ_inv 1).tendsto_partitionEntropy_div hQ_meas)).comp
          (tendsto_add_atTop_nat 1)
      have hint_le_Q : ∫ t, dynamicalPartitionEntropy (g 1) ν (Qt t) ∂vol01 ≤
          dynamicalPartitionEntropy (g 1) μ Q :=
        le_of_tendsto_of_tendsto hlim_int hlim_rhs (Eventually.of_forall hjensen_n)
      have hQt_int : Integrable (fun t ↦ dynamicalPartitionEntropy (g 1) ν (Qt t)) vol01 := by
        have hmeas_lim : AEStronglyMeasurable
            (fun t ↦ dynamicalPartitionEntropy (g 1) ν (Qt t)) vol01 :=
          aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hseqF_meas n).aestronglyMeasurable)
            (Eventually.of_forall hseqF_lim)
        refine with_prob hvol01_prob (Integrable.of_bound
          hmeas_lim (Real.log Q.parts.card) (Eventually.of_forall fun t ↦ ?_))
        exact le_of_tendsto (hseqF_lim t).norm (Eventually.of_forall fun n ↦ hseqF_bound n t)
      have hconst_le : dynamicalPartitionEntropy (g 1) ν R - ε ≤
          ∫ t, dynamicalPartitionEntropy (g 1) ν (Qt t) ∂vol01 := by
        have h1 : dynamicalPartitionEntropy (g 1) ν R - ε =
            ∫ _t, (dynamicalPartitionEntropy (g 1) ν R - ε) ∂vol01 := by
          rw [integral_const, @probReal_univ ℝ _ vol01 hvol01_prob, one_smul]
        rw [h1]
        refine integral_mono_ae (with_prob hvol01_prob (integrable_const _))
          hQt_int ?_
        exact (ae_restrict_mem measurableSet_Icc).mono hpt_le
      have hQ_le_ks : dynamicalPartitionEntropy (g 1) μ Q ≤
          (kolmogorovSinaiEntropy (g 1) μ).toReal := by
        have hle : ENNReal.ofReal (dynamicalPartitionEntropy (g 1) μ Q) ≤
            kolmogorovSinaiEntropy (g 1) μ := by
          rw [kolmogorovSinaiEntropy_def]
          exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
            (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
            ENNReal.ofReal (dynamicalPartitionEntropy (g 1) μ P₁)) Q hQ_meas
        have htoReal := ENNReal.toReal_mono htop hle
        rwa [ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _)] at htoReal
      linarith
    calc ENNReal.ofReal (dynamicalPartitionEntropy (g 1) ν R)
        ≤ ENNReal.ofReal (kolmogorovSinaiEntropy (g 1) μ).toReal :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = kolmogorovSinaiEntropy (g 1) μ := ENNReal.ofReal_toReal htop
  exact ⟨μ, hμ_prob, hμ_inv, hμ_int, hμ_ent⟩

end TimeAveraging

/-! ### Part 2: Subtype Transfer and Continuous-Time Variational Principle -/

section SubtypeTransfer

/-- Restricted flow on a flow-invariant subset `Λ`. -/
private def restrictFlowOn {M : Type*} [TopologicalSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ) : Flow ℝ ↥Λ where
  toFun t x := ⟨g t x.1, hinv t x.2⟩
  cont' := Continuous.subtype_mk
    (g.continuous continuous_fst (continuous_subtype_val.comp continuous_snd)) _
  map_add' t s x := Subtype.ext (g.map_add t s x.1)
  map_zero' x := Subtype.ext (g.map_zero_apply x.1)

/-- Continuity of the time-`1` Birkhoff integral `x ↦ ∫ t in 0..1, ϕ (g t x)` on a compact
flow-invariant set `Λ`. -/
private lemma continuous_timeOneBirkhoff {M : Type*} [MetricSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hΛ : IsCompact Λ) (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ)
    {ϕ : M → ℝ} (hϕ : ContinuousOn ϕ Λ) :
    Continuous (fun y : ↥Λ ↦ flowBirkhoffIntegral g ϕ 1 y.1) := by
  let gΛ : Flow ℝ ↥Λ := restrictFlowOn g hinv
  have hcomp : CompactSpace ↥Λ := isCompact_iff_compactSpace.mp hΛ
  have hjoint : Continuous (fun p : ℝ × ↥Λ ↦ ϕ (gΛ p.1 p.2).1) :=
    hϕ.domRestrict.comp (gΛ.continuous continuous_fst continuous_snd)
  have huc : UniformContinuousOn (fun p : ℝ × ↥Λ ↦ ϕ (gΛ p.1 p.2).1)
      ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ : Set ↥Λ)) :=
    (isCompact_Icc.prod (@isCompact_univ ↥Λ _ hcomp)).uniformContinuousOn_of_continuous
      hjoint.continuousOn
  have horb : IsOrbitContinuous gΛ (fun y : ↥Λ ↦ ϕ y.1) :=
    hϕ.domRestrict.isOrbitContinuous gΛ
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hdiff : flowBirkhoffIntegral g ϕ 1 y.1 - flowBirkhoffIntegral g ϕ 1 x.1 =
      ∫ t in (0 : ℝ)..1, (ϕ (gΛ t y).1 - ϕ (gΛ t x).1) := by
    rw [flowBirkhoffIntegral_def, flowBirkhoffIntegral_def]
    exact (intervalIntegral.integral_sub
      (horb.intervalIntegrable y 0 1) (horb.intervalIntegrable x 0 1)).symm
  rw [Real.dist_eq, hdiff]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖ϕ (gΛ t y).1 - ϕ (gΛ t x).1‖ ≤ ε / 2 := fun t ht ↦ by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht; exact Set.Ioc_subset_Icc_self ht
    have hpdist : dist (t, y) (t, x) < δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hy
    have hlt := hδ_uc (t, y) ⟨htIcc, Set.mem_univ _⟩ (t, x) ⟨htIcc, Set.mem_univ _⟩ hpdist
    simpa [Real.dist_eq, Real.norm_eq_abs] using hlt.le
  calc |∫ t in (0 : ℝ)..1, (ϕ (gΛ t y).1 - ϕ (gΛ t x).1)|
      = ‖∫ t in (0 : ℝ)..1, (ϕ (gΛ t y).1 - ϕ (gΛ t x).1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ (ε / 2) * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

/-- Pushforward of a measure on `↥Λ` along `Subtype.val` preserves Kolmogorov–Sinai entropy. -/
private lemma kolmogorovSinaiEntropy_map_subtype_val {M : Type*}
    [MeasurableSpace M] {Λ : Set M} (hΛ_meas : MeasurableSet Λ) (hΛ_ne : Λ.Nonempty)
    {T : M → M} {f : ↥Λ → ↥Λ} (hconj : Function.Semiconj (Subtype.val : ↥Λ → M) f T)
    {μΛ : Measure ↥Λ} (hT : MeasurePreserving T (μΛ.map Subtype.val) (μΛ.map Subtype.val)) :
    kolmogorovSinaiEntropy T (μΛ.map Subtype.val) = kolmogorovSinaiEntropy f μΛ := by
  classical
  have hval : MeasurePreserving (Subtype.val : ↥Λ → M) μΛ (μΛ.map Subtype.val) :=
    ⟨measurable_subtype_coe, rfl⟩
  refine le_antisymm (hT.kolmogorovSinaiEntropy_le_of_semiconj hval hconj) ?_
  obtain ⟨x₀, hx₀⟩ := hΛ_ne
  let ρ : M → ↥Λ := fun x ↦ if hx : x ∈ Λ then ⟨x, hx⟩ else ⟨x₀, hx₀⟩
  have hρ_meas : Measurable ρ := by
    intro S hS
    have hpre : ρ ⁻¹' S = (Subtype.val '' S) ∪ (if (⟨x₀, hx₀⟩ : ↥Λ) ∈ S then Λᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ Λ
      · simp only [Set.mem_preimage, ρ, hx, ↓reduceDIte, Set.mem_union, Set.mem_image]
        constructor
        · intro h; exact Or.inl ⟨⟨x, hx⟩, h, rfl⟩
        · rintro (⟨y, hyS, hyx⟩ | h)
          · have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
            exact hy_eq ▸ hyS
          · split_ifs at h with h0
            · exact False.elim (h hx)
            · exact False.elim h
      · simp only [Set.mem_preimage, ρ, hx, ↓reduceDIte, Set.mem_union, Set.mem_image]
        constructor
        · intro h; exact Or.inr (by simp [h, hx])
        · rintro (⟨y, _, hyx⟩ | h)
          · exact False.elim (hx (hyx ▸ y.2))
          · split_ifs at h with h0
            · exact h0
            · exact False.elim h
    rw [hpre]
    refine ((MeasurableEmbedding.subtype_coe hΛ_meas).measurableSet_image.mpr hS).union ?_
    split_ifs
    · exact hΛ_meas.compl
    · exact MeasurableSet.empty
  have hρ_val : ∀ y : ↥Λ, ρ y.1 = y := fun y ↦ by simp [ρ, y.2]
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun P hP ↦ ?_
  let PM : Finpartition (Set.univ : Set M) := P.preimage ρ
  have hPM_meas : ∀ A ∈ PM.parts, MeasurableSet A := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage hP hρ_meas
  have hpull : PM.preimage (Subtype.val : ↥Λ → M) = P := by
    ext A
    simp only [Finpartition.mem_parts_preimage_iff, PM]
    constructor
    · rintro ⟨_, _, ⟨_, B, hB, rfl⟩, rfl⟩
      have heq : (Subtype.val : ↥Λ → M) ⁻¹' (ρ ⁻¹' B) = B := by
        ext y; simp [hρ_val y]
      rwa [heq]
    · intro hA
      have hAne : A ≠ ∅ := P.ne_bot hA
      have hρne : ρ ⁻¹' A ≠ ∅ := by
        obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hAne
        exact Set.nonempty_iff_ne_empty.mp ⟨y.1, by simpa [hρ_val y] using hy⟩
      refine ⟨hAne, ρ ⁻¹' A, ⟨hρne, A, hA, rfl⟩, ?_⟩
      ext y; simp [hρ_val y]
  have hdyn_eq : dynamicalPartitionEntropy T (μΛ.map Subtype.val) PM =
      dynamicalPartitionEntropy f μΛ P := by
    rw [hT.dynamicalPartitionEntropy_semiconj hval hconj hPM_meas, hpull]
  rw [← hdyn_eq, kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set M))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
    ENNReal.ofReal (dynamicalPartitionEntropy T (μΛ.map Subtype.val) P₁)) PM hPM_meas

/-- General continuous-time variational principle for a continuous flow on a compact nonempty
invariant set with finite time-`1` topological entropy. -/
private lemma flowTopologicalPressure_eq_flowMeasureVarPressure_of_coverEntropy_lt_top
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hΛ : IsCompact Λ) (hΛ_ne : Λ.Nonempty)
    (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ)
    (hent : coverEntropy (g 1) Λ < ⊤)
    {ϕ : M → ℝ} (hϕ : ContinuousOn ϕ Λ) :
    flowTopologicalPressure (fun t x ↦ g t x) Λ ϕ =
      flowMeasureVarPressure (fun t x ↦ g t x) Λ ϕ := by
  classical
  have hcomp : CompactSpace ↥Λ := isCompact_iff_compactSpace.mp hΛ
  have hnonempty : Nonempty ↥Λ := hΛ_ne.to_subtype
  have hΛ_meas : MeasurableSet Λ := hΛ.isClosed.measurableSet
  let gΛ : Flow ℝ ↥Λ := restrictFlowOn g hinv
  let f : ↥Λ → ↥Λ := gΛ 1
  have hf_cont : Continuous f := gΛ.continuous continuous_const continuous_id
  let Φ : ↥Λ → ℝ := fun y ↦ flowBirkhoffIntegral g ϕ 1 y.1
  have hΦ_cont : Continuous Φ := continuous_timeOneBirkhoff g hΛ hinv hϕ
  have hconj : Function.Semiconj (Subtype.val : ↥Λ → M) f (g 1) := fun _ ↦ rfl
  have hf_ent : coverEntropy f (Set.univ : Set ↥Λ) < ⊤ := by
    have heq : f = (hinv 1).restrict (g 1) Λ Λ := rfl
    rw [heq, coverEntropy_restrict_eq (hinv 1)]
    exact hent
  have hP_bridge : flowTopologicalPressure (fun t x ↦ g t x) Λ ϕ =
      (topologicalPressure f Φ (Set.univ : Set ↥Λ)).toReal :=
    flowTopologicalPressure_eq_toReal_topologicalPressure g hΛ hΛ_ne hinv hϕ hent
  -- Indicator of `ϕ` on `Λ` is globally measurable and bounded, and agrees with `ϕ` on `Λ`.
  let ϕΛ : M → ℝ := Λ.indicator ϕ
  have hϕΛ_meas : Measurable ϕΛ := by
    intro U hU
    have hpre : ϕΛ ⁻¹' U =
        (Subtype.val '' ((fun y : ↥Λ ↦ ϕ y.1) ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then Λᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ Λ
      · simp only [Set.mem_preimage, ϕΛ, Set.indicator_of_mem hx, Set.mem_union, Set.mem_image]
        constructor
        · intro h; exact Or.inl ⟨⟨x, hx⟩, h, rfl⟩
        · rintro (⟨y, hyU, hyx⟩ | h)
          · exact hyx ▸ hyU
          · split_ifs at h with h0
            · exact False.elim (h hx)
            · exact False.elim h
      · simp only [Set.mem_preimage, ϕΛ, Set.indicator_of_notMem hx, Set.mem_union, Set.mem_image]
        constructor
        · intro h; exact Or.inr (by simp [h, hx])
        · rintro (⟨y, _, hyx⟩ | h)
          · exact False.elim (hx (hyx ▸ y.2))
          · split_ifs at h with h0
            · exact h0
            · exact False.elim h
    rw [hpre]
    refine ((MeasurableEmbedding.subtype_coe hΛ_meas).measurableSet_image.mpr
      (hϕ.domRestrict.measurable hU)).union ?_
    split_ifs
    · exact hΛ_meas.compl
    · exact MeasurableSet.empty
  obtain ⟨Mϕ, hMϕ⟩ := isBounded_iff_forall_norm_le.mp (hΛ.image_of_continuousOn hϕ).isBounded
  let Bϕ : ℝ := max Mϕ 0
  have hϕΛ_bound : ∀ x : M, ‖ϕΛ x‖ ≤ Bϕ := fun x ↦ by
    by_cases hx : x ∈ Λ
    · simp only [ϕΛ, Set.indicator_of_mem hx]
      exact (hMϕ (ϕ x) (Set.mem_image_of_mem ϕ hx)).trans (le_max_left _ _)
    · simp only [ϕΛ, Set.indicator_of_notMem hx, norm_zero]
      exact le_max_right _ _
  -- Step 1: Upper bound — every `μ ∈ flowInvariantProbMeasures` has free energy ≤ `P_top`.
  have hupper : ∀ μ ∈ flowInvariantProbMeasures (fun t x ↦ g t x) Λ ϕ,
      measureFreeEnergy (g 1) ϕ μ ≤ flowTopologicalPressure (fun t x ↦ g t x) Λ ϕ := by
    intro μ hμ
    rcases (mem_flowInvariantProbMeasures_iff.mp hμ) with ⟨hμ_prob, hμ_inv, hμ_supp, _⟩
    let μΛ : Measure ↥Λ := μ.comap Subtype.val
    have hμΛ_prob : IsProbabilityMeasure μΛ := ⟨by
      dsimp [μΛ]
      rw [comap_subtype_coe_apply hΛ_meas, Set.image_univ, Subtype.range_coe]
      have hcompl := measure_compl hΛ_meas (@measure_ne_top M _ μ (isFinite_of_prob hμ_prob) Λ)
      rw [hμ_supp, @measure_univ M _ μ hμ_prob] at hcompl
      have hle : μ Λ ≤ 1 :=
        (measure_mono (Set.subset_univ Λ)).trans_eq (@measure_univ M _ μ hμ_prob)
      have h0 : (1 : ℝ≥0∞) - μ Λ = 0 := hcompl.symm
      exact le_antisymm hle (tsub_eq_zero_iff_le.mp h0)⟩
    have hae_Λ : ∀ᵐ x ∂μ, x ∈ Λ := by
      rw [ae_iff]; exact hμ_supp
    have hmap_eq : μΛ.map Subtype.val = μ := by
      dsimp [μΛ]
      rw [map_comap_subtype_coe hΛ_meas, Measure.restrict_eq_self_of_ae_mem hae_Λ]
    have hμΛ_inv : ∀ t : ℝ, MeasurePreserving (gΛ t) μΛ μΛ := fun t ↦ by
      have hgt_meas : Measurable (gΛ t) :=
        (gΛ.continuous continuous_const continuous_id).measurable
      refine ⟨hgt_meas, ?_⟩
      ext S hS
      rw [Measure.map_apply hgt_meas hS]
      dsimp [μΛ]
      rw [comap_subtype_coe_apply hΛ_meas, comap_subtype_coe_apply hΛ_meas]
      have himg : (Subtype.val : ↥Λ → M) '' ((gΛ t) ⁻¹' S) =
          Λ ∩ (g t) ⁻¹' ((Subtype.val : ↥Λ → M) '' S) := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
        constructor
        · rintro ⟨a, ha, hga, rfl⟩
          exact ⟨ha, g t a, hinv t ha, hga, rfl⟩
        · rintro ⟨hx, y, hy, hyS, heq⟩
          refine ⟨x, hx, ?_, rfl⟩
          have hsubeq : gΛ t ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext heq.symm
          rwa [hsubeq]
      have hS_M : MeasurableSet ((Subtype.val : ↥Λ → M) '' S) :=
        (MeasurableEmbedding.subtype_coe hΛ_meas).measurableSet_image.mpr hS
      have hpre_M : MeasurableSet ((g t) ⁻¹' ((Subtype.val : ↥Λ → M) '' S)) :=
        (g.continuous continuous_const continuous_id).measurable hS_M
      rw [himg, Set.inter_comm, ← Measure.restrict_apply hpre_M,
        Measure.restrict_eq_self_of_ae_mem hae_Λ,
        (hμ_inv t).measure_preimage hS_M.nullMeasurableSet]
    have hks_eq : kolmogorovSinaiEntropy (g 1) μ = kolmogorovSinaiEntropy f μΛ := by
      have hT : MeasurePreserving (g 1) (μΛ.map Subtype.val) (μΛ.map Subtype.val) := by
        rw [hmap_eq]; exact hμ_inv 1
      have h := kolmogorovSinaiEntropy_map_subtype_val hΛ_meas hΛ_ne hconj hT
      rwa [hmap_eq] at h
    have hint_eq : ∫ y : ↥Λ, Φ y ∂μΛ = ∫ x, ϕ x ∂μ := by
      let vol01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      have hvol01_prob : IsProbabilityMeasure vol01 := ⟨by
        dsimp [vol01]
        rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
      have hprod_prob : IsProbabilityMeasure (vol01.prod μΛ) := ⟨by
        rw [← Set.univ_prod_univ, Measure.prod_prod, @measure_univ ℝ _ vol01 hvol01_prob,
          @measure_univ ↥Λ _ μΛ hμΛ_prob, mul_one]⟩
      have hjoint_cont : Continuous (fun p : ℝ × ↥Λ ↦ ϕ (gΛ p.1 p.2).1) :=
        hϕ.domRestrict.comp (gΛ.continuous continuous_fst continuous_snd)
      have hjoint_int : Integrable (fun p : ℝ × ↥Λ ↦ ϕ (gΛ p.1 p.2).1) (vol01.prod μΛ) :=
        with_prob hprod_prob (Integrable.of_bound hjoint_cont.aestronglyMeasurable Bϕ
          (Eventually.of_forall fun p ↦ by
            have hmem : (gΛ p.1 p.2).1 ∈ Λ := (gΛ p.1 p.2).2
            simpa [ϕΛ, Set.indicator_of_mem hmem] using hϕΛ_bound (gΛ p.1 p.2).1))
      have hstep1 : ∫ y : ↥Λ, Φ y ∂μΛ = ∫ y : ↥Λ, ϕ y.1 ∂μΛ := by
        calc ∫ y : ↥Λ, Φ y ∂μΛ
            = ∫ y : ↥Λ, (∫ t, ϕ (gΛ t y).1 ∂vol01) ∂μΛ := by
              refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
              dsimp [Φ, vol01]
              rw [flowBirkhoffIntegral_def, intervalIntegral.integral_of_le zero_le_one,
                restrict_Ioc_eq_restrict_Icc]
              rfl
          _ = ∫ p : ℝ × ↥Λ, ϕ (gΛ p.1 p.2).1 ∂(vol01.prod μΛ) :=
              (integral_prod_symm _ hjoint_int).symm
          _ = ∫ t, (∫ y : ↥Λ, ϕ (gΛ t y).1 ∂μΛ) ∂vol01 := integral_prod _ hjoint_int
          _ = ∫ _t, (∫ y : ↥Λ, ϕ y.1 ∂μΛ) ∂vol01 := by
              refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
              have hinv_t := hμΛ_inv t
              have hϕ_int_Λ : Integrable (fun y : ↥Λ ↦ ϕ y.1) (μΛ.map (gΛ t)) := by
                rw [hinv_t.map_eq]
                exact with_prob hμΛ_prob (Integrable.of_bound
                  hϕ.domRestrict.aestronglyMeasurable Bϕ (Eventually.of_forall fun y ↦ by
                    simpa [ϕΛ, Set.indicator_of_mem y.2] using hϕΛ_bound y.1))
              have hmap := integral_map hinv_t.aemeasurable hϕ_int_Λ.aestronglyMeasurable
              rw [hinv_t.map_eq] at hmap; exact hmap.symm
          _ = ∫ y : ↥Λ, ϕ y.1 ∂μΛ := by
              rw [integral_const, @probReal_univ ℝ _ vol01 hvol01_prob, one_smul]
      have hstep2 : ∫ y : ↥Λ, ϕ y.1 ∂μΛ = ∫ x, ϕ x ∂μ := by
        have h1 : ∫ x, ϕ x ∂μ = ∫ x, ϕΛ x ∂μ :=
          integral_congr_ae (hae_Λ.mono fun x hx ↦ (Set.indicator_of_mem hx ϕ).symm)
        rw [h1, ← hmap_eq, integral_map measurable_subtype_coe.aemeasurable
          hϕΛ_meas.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        exact (Set.indicator_of_mem y.2 ϕ).symm
      exact hstep1.trans hstep2
    rw [measureFreeEnergy_def, hP_bridge, hks_eq, ← hint_eq]
    exact (@kolmogorovSinaiEntropy_add_integral_le_topologicalPressure ↥Λ _ hcomp hnonempty _ _
      f hf_cont Φ hΦ_cont hf_ent μΛ hμΛ_prob (hμΛ_inv 1)).2
  -- Step 2: Lower bound — for every `ε > 0`, find `μ ∈ flowInvariantProbMeasures` within `ε`.
  have hlower : ∀ ε : ℝ, 0 < ε → ∃ μ ∈ flowInvariantProbMeasures (fun t x ↦ g t x) Λ ϕ,
      flowTopologicalPressure (fun t x ↦ g t x) Λ ϕ - ε ≤ measureFreeEnergy (g 1) ϕ μ := by
    intro ε hε
    obtain ⟨ν, hν_prob, hν_inv, hν_ge⟩ :=
      @exists_measurePreserving_freeEnergy_ge_sub ↥Λ _ hcomp hnonempty _ _
        f hf_cont Φ hΦ_cont hf_ent ε hε
    obtain ⟨μΛ, hμΛ_prob, hμΛ_inv, hμΛ_int, hμΛ_ent⟩ :=
      @exists_flowInvariant_timeAverage ↥Λ _ hcomp hnonempty _ _ gΛ (fun y : ↥Λ ↦ ϕ y.1)
        hϕ.domRestrict ν hν_prob hν_inv
    let μ : Measure M := μΛ.map Subtype.val
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
      exact @measure_univ ↥Λ _ μΛ hμΛ_prob⟩
    have hμ_inv : ∀ t : ℝ, MeasurePreserving (g t) μ μ := fun t ↦ by
      have hgt_meas : Measurable (g t) := (g.continuous continuous_const continuous_id).measurable
      refine ⟨hgt_meas, ?_⟩
      dsimp [μ]
      rw [Measure.map_map hgt_meas measurable_subtype_coe]
      have hcomp_eq : (g t ∘ Subtype.val : ↥Λ → M) = Subtype.val ∘ gΛ t := rfl
      rw [hcomp_eq, ← Measure.map_map measurable_subtype_coe (hμΛ_inv t).measurable,
        (hμΛ_inv t).map_eq]
    have hμ_supp : μ Λᶜ = 0 := by
      rw [Measure.map_apply measurable_subtype_coe hΛ_meas.compl]
      have hpre : (Subtype.val : ↥Λ → M) ⁻¹' Λᶜ = ∅ := by
        ext y; simp
      rw [hpre, measure_empty]
    have hae_Λ : ∀ᵐ x ∂μ, x ∈ Λ := by rw [ae_iff]; exact hμ_supp
    have hϕ_int : Integrable ϕ μ := by
      have hϕΛ_int : Integrable ϕΛ μ :=
        with_prob hμ_prob (Integrable.of_bound hϕΛ_meas.aestronglyMeasurable Bϕ
          (Eventually.of_forall hϕΛ_bound))
      exact hϕΛ_int.congr (hae_Λ.mono fun x hx ↦ Set.indicator_of_mem hx ϕ)
    have hμ_mem : μ ∈ flowInvariantProbMeasures (fun t x ↦ g t x) Λ ϕ :=
      mem_flowInvariantProbMeasures_iff.mpr ⟨hμ_prob, hμ_inv, hμ_supp, hϕ_int⟩
    have hks_eq : kolmogorovSinaiEntropy (g 1) μ = kolmogorovSinaiEntropy f μΛ :=
      kolmogorovSinaiEntropy_map_subtype_val hΛ_meas hΛ_ne hconj (hμ_inv 1)
    have hμΛ_ent_lt : kolmogorovSinaiEntropy f μΛ < ⊤ :=
      (@kolmogorovSinaiEntropy_add_integral_le_topologicalPressure ↥Λ _ hcomp hnonempty _ _
        f hf_cont Φ hΦ_cont hf_ent μΛ hμΛ_prob (hμΛ_inv 1)).1
    have hks_le : (kolmogorovSinaiEntropy f ν).toReal ≤ (kolmogorovSinaiEntropy f μΛ).toReal :=
      ENNReal.toReal_mono hμΛ_ent_lt.ne hμΛ_ent
    have hint_eq : ∫ x, ϕ x ∂μ = ∫ y : ↥Λ, Φ y ∂ν := by
      have h1 : ∫ x, ϕ x ∂μ = ∫ x, ϕΛ x ∂μ :=
        integral_congr_ae (hae_Λ.mono fun x hx ↦ (Set.indicator_of_mem hx ϕ).symm)
      rw [h1, integral_map measurable_subtype_coe.aemeasurable hϕΛ_meas.aestronglyMeasurable]
      have h2 : ∫ y : ↥Λ, ϕΛ y.1 ∂μΛ = ∫ y : ↥Λ, ϕ y.1 ∂μΛ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ Set.indicator_of_mem y.2 ϕ)
      rw [h2, hμΛ_int]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp [Φ]; rw [flowBirkhoffIntegral_def, flowBirkhoffIntegral_def]; rfl
    refine ⟨μ, hμ_mem, ?_⟩
    rw [measureFreeEnergy_def, hP_bridge, hks_eq, hint_eq]
    linarith
  -- Step 3: Conclude equality with `flowMeasureVarPressure`.
  have hbdd : BddAbove ((measureFreeEnergy (g 1) ϕ) ''
      flowInvariantProbMeasures (fun t x ↦ g t x) Λ ϕ) := by
    refine ⟨flowTopologicalPressure (fun t x ↦ g t x) Λ ϕ, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact hupper μ hμ
  obtain ⟨μ₀, hμ₀, _⟩ := hlower 1 one_pos
  have hne : ((measureFreeEnergy (g 1) ϕ) ''
      flowInvariantProbMeasures (fun t x ↦ g t x) Λ ϕ).Nonempty := ⟨_, ⟨μ₀, hμ₀, rfl⟩⟩
  rw [flowMeasureVarPressure_def]
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨μ, hμ, hEq⟩ ↦ hEq ▸ hupper μ hμ)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨μ, hμ, hge⟩ := hlower ε hε
  linarith [le_csSup hbdd ⟨μ, hμ, rfl⟩]

end SubtypeTransfer

/-! ### Part 3: Main Assembly for Hyperbolic Flow Basic Sets -/

section MainTheorem

/-- Complete proof under standard Lean axioms of the continuous-time Bowen–Ruelle variational
principle on any
hyperbolic flow basic set `Λ`. -/
theorem bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure_proof.{u, v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] {r : ℕ∞ω}
    {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
    {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
    (_hgRiem : gRiem.InducesRiemannianDistance)
    {Λ : Set M} (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) :
    flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ =
      flowMeasureVarPressure (fun t x ↦ φ t x) Λ ϕ := by
  have hhyp := (isHyperbolicFlowBasicSet_iff.mp hΛ).1
  obtain ⟨Es, Eu, C, lam, hwith⟩ := isUniformlyHyperbolicFlowSet_iff.mp hhyp
  rcases (isUniformlyHyperbolicFlowSetWith_iff.mp hwith) with
    ⟨hcr, hΛ_comp, hΛ_ne, hΛ_inv, -⟩
  let g : Flow ℝ M :=
    { toFun := fun t x ↦ φ t x
      cont' := hcr.contMDiff.continuous
      map_add' := fun t s x ↦ hcr.add_apply t s x
      map_zero' := fun x ↦ hcr.zero_apply x }
  have hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ := fun t x hx ↦ by
    have hmem : φ t x ∈ (fun y ↦ φ t y) '' Λ := ⟨x, hx, rfl⟩
    rwa [hΛ_inv t] at hmem
  have hφ1_c1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun x : M ↦ φ 1 x) := by
    have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) r (fun x : M ↦ φ 1 x) :=
      hcr.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    exact h1.of_le hcr.one_le
  have hent : coverEntropy (g 1) Λ < ⊤ :=
    coverEntropy_lt_top_of_contMDiff_one (E := E) hφ1_c1 hΛ_comp (hinv 1)
  exact flowTopologicalPressure_eq_flowMeasureVarPressure_of_coverEntropy_lt_top
    g hΛ_comp hΛ_ne hinv hent hϕ.continuousOn

end MainTheorem

end Dynamics
