module

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.Distributions.DiscreteDistributionTree
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Knuth–Yao Optimality Theorem for Discrete Distribution Generating Trees

This module formalizes stochastic dominance optimality (`ProbabilityTheory.IsOptimalDDG`) for
discrete distribution generating (DDG) binary trees (`ProbabilityTheory.DDGTree`) over arbitrary
probability mass functions `p : PMF α`, proves the Knuth–Yao binary-digit characterization and
canonical optimal tree construction, establishes the binary-expansion run criterion, and gives
finite-simplex bridges and concrete `Fin 2` optimal/suboptimal separation witnesses.

## Main declarations

- `ProbabilityTheory.IsOptimalDDG`, `ProbabilityTheory.isOptimalDDG_def`,
  `ProbabilityTheory.isOptimalDDG_iff_forall_tail_le`: first-order stochastic dominance optimality
  on `ℕ∞` and pointwise tail characterization.
- `ProbabilityTheory.knuthYaoDDG`, `ProbabilityTheory.levelCount_knuthYaoDDG`,
  `ProbabilityTheory.generates_of_levelCount_eq_knuthYaoBit`,
  `ProbabilityTheory.knuthYaoDDG_generates`, `ProbabilityTheory.knuthYaoDDG_isOptimal`:
  canonical optimal Knuth–Yao DDG tree construction and exact level-count realization.
- `ProbabilityTheory.knuthYao_optimal_iff_levelCount_eq_knuthYaoBit`,
  `ProbabilityTheory.isOptimalDDG_iff_levelCount_eq_knuthYaoBit`: Knuth–Yao characterization
  theorem `T.levelCount a j = knuthYaoBit (p a).toReal j`.
- `ProbabilityTheory.isOptimalDDG_iff_levelCount_le_one_and_not_eventually_one`:
  binary-expansion run criterion (`0`/`1` occurrences per level and no infinite trailing `1` run).
- `ProbabilityTheory.isOptimalDDG_of_isProbDist_iff`,
  `ProbabilityTheory.exists_optimal_and_suboptimal_ddg_fin_two`: finite-distribution bridge via
  `IsProbDist` and concrete `Fin 2` witnesses.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

section KnuthYaoOptimality

variable {α : Type*}

/-- A DDG tree `T` is **optimal** for `p : PMF α` (`IsOptimalDDG T p`) if `T` generates `p` and
the flip-count distribution of `T` is first-order stochastically dominated by the flip-count
distribution of every other DDG tree `T'` generating `p`. -/
def IsOptimalDDG (T : DDGTree α) (p : PMF α) : Prop :=
  T.Generates p ∧ ∀ T' : DDGTree α, T'.Generates p →
    IsStochasticallyDominated
      (fairCoinSeqMeasure.map T.flipCountENat)
      (fairCoinSeqMeasure.map T'.flipCountENat)

/-- Definitional unfolding of `ProbabilityTheory.IsOptimalDDG`. -/
lemma isOptimalDDG_def (T : DDGTree α) (p : PMF α) :
    IsOptimalDDG T p =
      (T.Generates p ∧ ∀ T' : DDGTree α, T'.Generates p →
        IsStochasticallyDominated
          (fairCoinSeqMeasure.map T.flipCountENat)
          (fairCoinSeqMeasure.map T'.flipCountENat)) := by rfl

private lemma upperSet_enat_cases (U : Set ℕ∞) (hU : IsUpperSet U) :
    U = ∅ ∨ U = Set.univ ∨ U = {⊤} ∨ ∃ k : ℕ, U = Set.Ioi (k : ℕ∞) := by
  by_cases hemp : U = ∅
  · exact Or.inl hemp
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  by_cases hfin : ∃ n : ℕ, (n : ℕ∞) ∈ U
  · let n₀ := @Nat.find (fun n ↦ (n : ℕ∞) ∈ U) (Classical.decPred _) hfin
    have hn₀ : (n₀ : ℕ∞) ∈ U := @Nat.find_spec (fun n ↦ (n : ℕ∞) ∈ U) (Classical.decPred _) hfin
    rcases hn₀_eq : n₀ with _ | k
    · right; left
      ext y
      simp only [Set.mem_univ, iff_true]
      have h0 : ((0 : ℕ) : ℕ∞) ∈ U := hn₀_eq ▸ hn₀
      exact hU (by simp : ((0 : ℕ) : ℕ∞) ≤ y) h0
    · right; right; right
      refine ⟨k, Set.ext fun y ↦ ?_⟩
      simp only [Set.mem_Ioi]
      constructor
      · intro hy
        induction y with
        | top => exact WithTop.coe_lt_top k
        | coe m =>
          have hle : k + 1 ≤ m := by
            by_contra hlt
            have hmn : m < n₀ := by omega
            exact @Nat.find_min (fun n ↦ (n : ℕ∞) ∈ U) (Classical.decPred _) hfin m hmn hy
          exact_mod_cast (by omega : k < m)
      · intro hlt
        have hle : ((k + 1 : ℕ) : ℕ∞) ≤ y := by
          induction y with
          | top => exact le_top
          | coe m =>
            have hkm : k < m := by exact_mod_cast hlt
            exact_mod_cast (by omega : k + 1 ≤ m)
        have hk1 : ((k + 1 : ℕ) : ℕ∞) ∈ U := hn₀_eq ▸ hn₀
        exact hU hle hk1
  · right; right; left
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hy
      induction y with
      | top => rfl
      | coe m => exact absurd ⟨m, hy⟩ hfin
    · rintro rfl
      exact hU (le_top : x ≤ ⊤) hx

/-- Equivalence characterizing `IsOptimalDDG T p` by pointwise tail-probability dominance
`P(N(T) > i) ≤ P(N(T') > i)` for all `i : ℕ`. -/
theorem isOptimalDDG_iff_forall_tail_le {T : DDGTree α} {p : PMF α} :
    IsOptimalDDG T p ↔
      T.Generates p ∧ ∀ T' : DDGTree α, T'.Generates p →
        ∀ i : ℕ, fairCoinSeqMeasure {ω | (i : ℕ∞) < T.flipCountENat ω} ≤
          fairCoinSeqMeasure {ω | (i : ℕ∞) < T'.flipCountENat ω} := by
  rw [isOptimalDDG_def]
  refine and_congr_right fun hT ↦ ?_
  constructor
  · intro h T' hT' i
    have hdom := h T' hT'
    have hU : IsUpperSet (Set.Ioi (i : ℕ∞)) := fun _ _ hab ha ↦ lt_of_lt_of_le ha hab
    have hmU : MeasurableSet (Set.Ioi (i : ℕ∞)) := .of_discrete
    have hle := hdom.measure_upperSet_le hmU hU
    rwa [Measure.map_apply T.measurable_flipCountENat hmU,
      Measure.map_apply T'.measurable_flipCountENat hmU] at hle
  · intro h T' hT'
    rw [isStochasticallyDominated_iff]
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply T.measurable_flipCountENat MeasurableSet.univ,
        Measure.map_apply T'.measurable_flipCountENat MeasurableSet.univ]
      simp
    · intro U hU_meas hU_upper
      rw [Measure.map_apply T.measurable_flipCountENat hU_meas,
        Measure.map_apply T'.measurable_flipCountENat hU_meas]
      rcases upperSet_enat_cases U hU_upper with rfl | rfl | rfl | ⟨k, rfl⟩
      · simp
      · simp
      · have htop : ∀ (S : DDGTree α), S.Generates p →
            fairCoinSeqMeasure (S.flipCountENat ⁻¹' {⊤}) = 0 := fun S hS ↦ by
          have hae := hS.ae_flipCountENat_ne_top
          rw [ae_iff] at hae
          simpa [Set.preimage, not_not] using hae
        rw [htop T hT, htop T' hT']
      · exact h T' hT' k

private lemma finite_heavy_pmf (p : PMF α) (k : ℕ) :
    {a : α | (1 : ℝ) ≤ (2 : ℝ) ^ k * (p a).toReal}.Finite := by
  have hsum : Summable (fun a : α ↦ (p a).toReal) :=
    ENNReal.summable_toReal (by simp [PMF.tsum_coe])
  have hmul : Summable (fun a : α ↦ (2 : ℝ) ^ k * (p a).toReal) := hsum.mul_left _
  have hev : ∀ᶠ a in cofinite, (2 : ℝ) ^ k * (p a).toReal < 1 :=
    hmul.tendsto_cofinite_zero (Iio_mem_nhds one_pos)
  exact (Filter.eventually_cofinite.mp hev).subset fun a ha ↦ not_lt.mpr ha

private noncomputable def heavySupport (p : PMF α) (k : ℕ) : Finset α :=
  (finite_heavy_pmf p k).toFinset

private lemma mem_heavySupport_iff {p : PMF α} {k : ℕ} {a : α} :
    a ∈ heavySupport p k ↔ (1 : ℝ) ≤ (2 : ℝ) ^ k * (p a).toReal := by
  simp [heavySupport]

private lemma heavySupport_mono (p : PMF α) (k : ℕ) :
    heavySupport p k ⊆ heavySupport p (k + 1) := by
  intro a ha
  rw [mem_heavySupport_iff] at ha ⊢
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  have hnonneg : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
  nlinarith

private lemma sum_floor_heavySupport_le (p : PMF α) (k : ℕ) :
    ∑ a ∈ heavySupport p k, ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ ≤ 2 ^ k := by
  have hreal : (∑ a ∈ heavySupport p k, (⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ : ℝ)) ≤ (2 : ℝ) ^ k := by
    calc
      (∑ a ∈ heavySupport p k, (⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ : ℝ))
          ≤ ∑ a ∈ heavySupport p k, (2 : ℝ) ^ k * (p a).toReal := by
            refine Finset.sum_le_sum fun a _ ↦ Nat.floor_le (by positivity)
      _ = (2 : ℝ) ^ k * ∑ a ∈ heavySupport p k, (p a).toReal := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ k * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_enn : ∑ a ∈ heavySupport p k, p a ≤ 1 := by
            calc
              ∑ a ∈ heavySupport p k, p a ≤ ∑' a : α, p a :=
                sum_le_tsum (heavySupport p k)
              _ = 1 := p.tsum_coe
          have hsum_real : (∑ a ∈ heavySupport p k, (p a).toReal) =
              (∑ a ∈ heavySupport p k, p a).toReal :=
            (ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a).symm
          rw [hsum_real]
          exact ENNReal.toReal_mono ENNReal.one_ne_top hsum_enn
      _ = (2 : ℝ) ^ k := mul_one _
  exact_mod_cast hreal

private lemma knuthYaoBit_eq_zero_of_notMem_heavySupport {p : PMF α} {k : ℕ} {a : α}
    (ha : a ∉ heavySupport p k) : knuthYaoBit (p a).toReal k = 0 := by
  rw [mem_heavySupport_iff, not_le] at ha
  have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
  have h0 : ⌊(2 : ℝ) ^ (k : ℤ) * (p a).toReal⌋ = 0 := by
    refine Int.floor_eq_zero_iff.mpr ⟨by positivity, ?_⟩
    simpa using ha
  have h1 : ⌊(2 : ℝ) ^ ((k : ℤ) - 1) * (p a).toReal⌋ = 0 := by
    refine Int.floor_eq_zero_iff.mpr ⟨by positivity, ?_⟩
    have hle : (2 : ℝ) ^ ((k : ℤ) - 1) * (p a).toReal ≤ (2 : ℝ) ^ (k : ℤ) * (p a).toReal := by
      have : (2 : ℝ) ^ ((k : ℤ) - 1) ≤ (2 : ℝ) ^ (k : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right this hp0
    linarith [show (2 : ℝ) ^ (k : ℤ) * (p a).toReal < 1 by simpa using ha]
  have heq := knuthYaoBit_eq_int (p := (p a).toReal) k
  rw [h0, h1] at heq
  omega

private noncomputable def levelBitsList (p : PMF α) (k : ℕ) : List α := by
  classical
  exact (heavySupport p k).toList.filter fun a ↦ decide (knuthYaoBit (p a).toReal k = 1)

private lemma mem_levelBitsList_iff (p : PMF α) (k : ℕ) (a : α) :
    a ∈ levelBitsList p k ↔ knuthYaoBit (p a).toReal k = 1 := by
  unfold levelBitsList
  simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  by_contra ha
  have h0 := knuthYaoBit_eq_zero_of_notMem_heavySupport ha
  omega

private lemma nodup_levelBitsList (p : PMF α) (k : ℕ) : (levelBitsList p k).Nodup := by
  unfold levelBitsList
  exact (Finset.nodup_toList _).filter _

private lemma list_length_filter_eq_sum_map {β : Type*} (l : List β) (P : β → Bool) :
    (l.filter P).length = (l.map fun x ↦ if P x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : P x = true <;> simp [hx, ih, add_comm]

private lemma length_levelBitsList_eq_sum (p : PMF α) (k : ℕ) :
    (levelBitsList p k).length = ∑ a ∈ heavySupport p k, knuthYaoBit (p a).toReal k := by
  classical
  unfold levelBitsList
  rw [list_length_filter_eq_sum_map]
  have hmap : ∀ l : List α,
      (l.map fun a ↦ if decide (knuthYaoBit (p a).toReal k = 1) then 1 else 0).sum =
        (l.map fun a ↦ knuthYaoBit (p a).toReal k).sum := fun l ↦ by
    congr 1
    refine List.map_congr_left fun a _ ↦ ?_
    have hle := knuthYaoBit_le_one (p a).toReal k
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1 <;> simp [*]
  rw [hmap, Finset.sum_map_toList]

private lemma knuthYaoBit_succ_add_two_mul_floor (p : PMF α) (a : α) (k : ℕ) :
    knuthYaoBit (p a).toReal (k + 1) + 2 * ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ =
      ⌊(2 : ℝ) ^ (k + 1) * (p a).toReal⌋₊ := by
  have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
  have hp1 : (p a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
  have h0 := sum_knuthYaoBit_weighted hp0 hp1 k
  have h1 := sum_knuthYaoBit_weighted hp0 hp1 (k + 1)
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at h1
  have hsplit : ∑ j ∈ Finset.range (k + 1), knuthYaoBit (p a).toReal j * 2 ^ (k + 1 - j) =
      2 * ∑ j ∈ Finset.range (k + 1), knuthYaoBit (p a).toReal j * 2 ^ (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - j = k - j + 1 by omega, pow_succ']
    ring
  rw [hsplit, h0] at h1
  omega

private lemma length_levelBitsList_zero_le (p : PMF α) :
    (levelBitsList p 0).length ≤ 1 := by
  rw [length_levelBitsList_eq_sum]
  have hsum : ∑ a ∈ heavySupport p 0, knuthYaoBit (p a).toReal 0 =
      ∑ a ∈ heavySupport p 0, ⌊(2 : ℝ) ^ (0 : ℕ) * (p a).toReal⌋₊ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h0 := sum_knuthYaoBit_weighted (p := (p a).toReal) ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)) 0
    simpa using h0
  rw [hsum]
  exact (sum_floor_heavySupport_le p 0).trans (by norm_num)

private lemma length_levelBitsList_succ_le (p : PMF α) (k : ℕ) :
    (levelBitsList p (k + 1)).length ≤
      2 * (2 ^ k - ∑ a ∈ heavySupport p k, ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊) := by
  rw [length_levelBitsList_eq_sum]
  have hsum_add : (∑ a ∈ heavySupport p (k + 1), knuthYaoBit (p a).toReal (k + 1)) +
      2 * (∑ a ∈ heavySupport p (k + 1), ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊) =
      ∑ a ∈ heavySupport p (k + 1), ⌊(2 : ℝ) ^ (k + 1) * (p a).toReal⌋₊ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ knuthYaoBit_succ_add_two_mul_floor p a k
  have hfloor_eq : ∑ a ∈ heavySupport p (k + 1), ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ =
      ∑ a ∈ heavySupport p k, ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ := by
    refine (Finset.sum_subset (heavySupport_mono p k) fun a _ ha ↦ ?_).symm
    rw [mem_heavySupport_iff, not_le] at ha
    exact Nat.floor_eq_zero.mpr ha
  have hle_pow := sum_floor_heavySupport_le p (k + 1)
  have hle_k := sum_floor_heavySupport_le p k
  have hpow2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  rw [hfloor_eq] at hsum_add
  rw [hpow2] at hle_pow
  rw [Nat.mul_sub_left_distrib]
  omega

private noncomputable def knuthYaoState (p : PMF α) : ℕ → List (List Bool) × List (List Bool × α)
  | 0 =>
    let cands : List (List Bool) := [[]]
    (cands.drop (levelBitsList p 0).length, cands.zip (levelBitsList p 0))
  | k + 1 =>
    let prev := (knuthYaoState p k).1
    let cands := prev.flatMap (fun w ↦ [w ++ [false], w ++ [true]])
    (cands.drop (levelBitsList p (k + 1)).length, cands.zip (levelBitsList p (k + 1)))

private lemma knuthYaoState_length (p : PMF α) (k : ℕ) :
    (∀ w ∈ (knuthYaoState p k).1, w.length = k) ∧
    (∀ q ∈ (knuthYaoState p k).2, q.1.length = k) := by
  induction k with
  | zero =>
    dsimp only [knuthYaoState]
    constructor
    · intro w hw
      have := List.mem_of_mem_drop hw
      simp_all
    · intro q hq
      have := (List.of_mem_zip hq).1
      simp_all
  | succ k ih =>
    dsimp only [knuthYaoState]
    constructor
    · intro w hw
      have hw' := List.mem_of_mem_drop hw
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with ⟨u, hu, rfl | rfl⟩ <;> simp [ih.1 u hu]
    · intro q hq
      have hq' := (List.of_mem_zip hq).1
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with ⟨u, hu, h | h⟩ <;> [rw [h]; rw [h]] <;> simp [ih.1 u hu]

private lemma map_fst_zip_eq_take {β γ : Type*} (l₁ : List β) (l₂ : List γ) :
    (l₁.zip l₂).map Prod.fst = l₁.take l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    cases l₂ with
    | nil => simp
    | cons y ys => simp [ih ys]

private lemma map_snd_zip_of_le {β γ : Type*} {l₁ : List β} {l₂ : List γ}
    (h : l₂.length ≤ l₁.length) : (l₁.zip l₂).map Prod.snd = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      simp [ih h]

private lemma nodup_take_drop_disjoint {β : Type*} {l : List β} (h : l.Nodup) (n : ℕ) {u : β}
    (hu1 : u ∈ l.drop n) (hu2 : u ∈ l.take n) : False := by
  have happ : (l.take n ++ l.drop n).Nodup := by rwa [List.take_append_drop]
  exact (List.nodup_append.mp happ).2.2 u hu2 u hu1 rfl

private lemma prefix_of_prefix_append_singleton {β : Type*} {q w : List β} {b : β}
    (hp : q <+: w ++ [b]) (hlen : q.length ≤ w.length) : q <+: w := by
  have ht := List.prefix_iff_eq_take.mp hp
  rw [List.take_append_of_le_length hlen] at ht
  rw [ht]
  exact List.take_prefix _ _

private lemma knuthYaoState_invariants (p : PMF α) (k : ℕ) :
    (knuthYaoState p k).1.Nodup ∧
    ((knuthYaoState p k).2.map Prod.fst).Nodup ∧
    (∀ w, w ∈ (knuthYaoState p k).1 → w ∉ (knuthYaoState p k).2.map Prod.fst) ∧
    (knuthYaoState p k).1.length =
      2 ^ k - ∑ a ∈ heavySupport p k, ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ ∧
    (knuthYaoState p k).2.map Prod.snd = levelBitsList p k ∧
    (∀ j < k, ∀ w ∈ (knuthYaoState p k).1, ∀ q ∈ (knuthYaoState p j).2, ¬ (q.1 <+: w)) ∧
    (∀ j < k, ∀ r ∈ (knuthYaoState p k).2, ∀ q ∈ (knuthYaoState p j).2, ¬ (q.1 <+: r.1)) := by
  induction k with
  | zero =>
    have h0_le := length_levelBitsList_zero_le p
    have hle1 : (levelBitsList p 0).length ≤ ([[]] : List (List Bool)).length := by
      simpa using h0_le
    have h0_sum : (levelBitsList p 0).length =
        ∑ a ∈ heavySupport p 0, ⌊(2 : ℝ) ^ (0 : ℕ) * (p a).toReal⌋₊ := by
      rw [length_levelBitsList_eq_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h := sum_knuthYaoBit_weighted (p := (p a).toReal) ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)) 0
      simpa using h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_singleton ([] : List Bool)).drop
    · change ((([[]] : List (List Bool)).zip (levelBitsList p 0)).map Prod.fst).Nodup
      rw [map_fst_zip_eq_take]
      exact (List.nodup_singleton ([] : List Bool)).take
    · intro w hw1 hw2
      rcases eq_or_ne (levelBitsList p 0).length 0 with hl0 | hl1
      · have hnil : levelBitsList p 0 = [] := List.eq_nil_of_length_eq_zero hl0
        simp [knuthYaoState, hnil] at hw2
      · have hge : 1 ≤ (levelBitsList p 0).length := Nat.pos_of_ne_zero hl1
        have hemp : ([[]] : List (List Bool)).drop (levelBitsList p 0).length = [] :=
          List.drop_of_length_le (by simp [hge])
        simp [knuthYaoState, hemp] at hw1
    · simp only [knuthYaoState, List.length_drop, List.length_cons, List.length_nil, zero_add,
        pow_zero, h0_sum]
    · change (([[]] : List (List Bool)).zip (levelBitsList p 0)).map Prod.snd = levelBitsList p 0
      exact map_snd_zip_of_le hle1
    · intro j hj; omega
    · intro j hj; omega
  | succ k ih =>
    rcases ih with ⟨ih_nd1, ih_nd2, ih_disj, ih_len_act, _, ih_pref1, ih_pref2⟩
    let prev := (knuthYaoState p k).1
    let cands := prev.flatMap (fun w ↦ [w ++ [false], w ++ [true]])
    have hcands_mem : ∀ u, u ∈ cands ↔ ∃ w ∈ prev, u = w ++ [false] ∨ u = w ++ [true] := by
      intro u
      simp [cands, List.mem_flatMap]
    have hcands_len : cands.length = 2 * prev.length := by
      simp [cands, List.length_flatMap, mul_comm]
    have hcands_nd : cands.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun w _ ↦ by simp, ih_nd1.imp ?_⟩
      intro w₁ w₂ hne
      rw [Function.onFun, List.disjoint_iff_ne]
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu₁ hu₂
      rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
      · exact hne (List.append_cancel_right heq)
      · have := congrArg List.getLast? heq; simp at this
      · have := congrArg List.getLast? heq; simp at this
      · exact hne (List.append_cancel_right heq)
    have hreq_le : (levelBitsList p (k + 1)).length ≤ cands.length := by
      rw [hcands_len, ih_len_act]
      exact length_levelBitsList_succ_le p k
    have hmap_zip : (cands.zip (levelBitsList p (k + 1))).map Prod.fst =
        cands.take (levelBitsList p (k + 1)).length :=
      map_fst_zip_eq_take cands (levelBitsList p (k + 1))
    have htake_drop_disj : ∀ u, u ∈ cands.drop (levelBitsList p (k + 1)).length →
        u ∉ cands.take (levelBitsList p (k + 1)).length :=
      fun u hu1 hu2 ↦ nodup_take_drop_disjoint hcands_nd (levelBitsList p (k + 1)).length hu1 hu2
    have hact_len_eq : (cands.drop (levelBitsList p (k + 1)).length).length =
        2 ^ (k + 1) - ∑ a ∈ heavySupport p (k + 1), ⌊(2 : ℝ) ^ (k + 1) * (p a).toReal⌋₊ := by
      rw [List.length_drop, hcands_len, ih_len_act, length_levelBitsList_eq_sum]
      have hsum_add : (∑ a ∈ heavySupport p (k + 1), knuthYaoBit (p a).toReal (k + 1)) +
          2 * (∑ a ∈ heavySupport p (k + 1), ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊) =
          ∑ a ∈ heavySupport p (k + 1), ⌊(2 : ℝ) ^ (k + 1) * (p a).toReal⌋₊ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ knuthYaoBit_succ_add_two_mul_floor p a k
      have hfloor_eq : ∑ a ∈ heavySupport p (k + 1), ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ =
          ∑ a ∈ heavySupport p k, ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ := by
        refine (Finset.sum_subset (heavySupport_mono p k) fun a _ ha ↦ ?_).symm
        rw [mem_heavySupport_iff, not_le] at ha
        exact Nat.floor_eq_zero.mpr ha
      have hle_k := sum_floor_heavySupport_le p k
      have hpow2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      rw [hfloor_eq] at hsum_add
      rw [hpow2, Nat.mul_sub_left_distrib]
      omega
    have hcands_pref : ∀ j < k + 1, ∀ u ∈ cands, ∀ q ∈ (knuthYaoState p j).2, ¬ (q.1 <+: u) := by
      intro j hj u hu q hq hpref
      obtain ⟨w, hw_mem, hw_eq⟩ := (hcands_mem u).mp hu
      have hq_len : q.1.length = j := (knuthYaoState_length p j).2 q hq
      have hw_len : w.length = k := (knuthYaoState_length p k).1 w hw_mem
      have hq_pref_w : q.1 <+: w := by
        rcases hw_eq with rfl | rfl <;>
          exact prefix_of_prefix_append_singleton hpref (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hj_eq
      · exact ih_pref1 j hjk w hw_mem q hq hq_pref_w
      · subst hj_eq
        have hqw : q.1 = w := hq_pref_w.eq_of_length (by omega)
        have hmem_map : w ∈ (knuthYaoState p j).2.map Prod.fst :=
          List.mem_map.mpr ⟨q, hq, hqw⟩
        exact ih_disj w hw_mem hmem_map
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hcands_nd.drop
    · change ((cands.zip (levelBitsList p (k + 1))).map Prod.fst).Nodup
      rw [hmap_zip]
      exact hcands_nd.take
    · change ∀ w, w ∈ cands.drop (levelBitsList p (k + 1)).length →
        w ∉ (cands.zip (levelBitsList p (k + 1))).map Prod.fst
      intro w hw
      rw [hmap_zip]
      exact htake_drop_disj w hw
    · exact hact_len_eq
    · change (cands.zip (levelBitsList p (k + 1))).map Prod.snd = levelBitsList p (k + 1)
      exact map_snd_zip_of_le hreq_le
    · intro j hj w hw q hq
      exact hcands_pref j hj w (List.mem_of_mem_drop hw) q hq
    · intro j hj r hr q hq
      exact hcands_pref j hj r.1 (List.of_mem_zip hr).1 q hq

private lemma find?_map_snd_eq_some {β γ : Type*} [DecidableEq β]
    {L : List (β × γ)} (hnd : (L.map Prod.fst).Nodup) (w : β) (a : γ) :
    (L.find? fun q ↦ decide (q.1 = w)).map Prod.snd = some a ↔ (w, a) ∈ L := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨u, b⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, not_exists,
      not_and] at hnd
    rcases hnd with ⟨hnot, hnd'⟩
    by_cases hu : u = w
    · subst hu
      simp only [List.find?_cons, decide_true, Option.map_some, Option.some.injEq, List.mem_cons,
        Prod.mk.injEq, true_and]
      exact ⟨fun h ↦ Or.inl h.symm, fun h ↦ h.elim Eq.symm fun hm ↦ absurd rfl (hnot u a hm)⟩
    · have hf : decide (u = w) = false := decide_eq_false hu
      simp only [List.find?_cons, hf, List.mem_cons, Prod.mk.injEq]
      rw [ih hnd']
      exact ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ absurd heq.1.symm hu) id⟩

private lemma eq_of_mem_of_nodup_map_snd {β γ : Type*} {L : List (β × γ)}
    (hnd : (L.map Prod.snd).Nodup) {q₁ q₂ : β × γ} (h₁ : q₁ ∈ L) (h₂ : q₂ ∈ L)
    (hsnd : q₁.2 = q₂.2) : q₁ = q₂ := by
  induction L with
  | nil => simp at h₁
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases hnd with ⟨hx, hnd'⟩
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd ⟨q₂, h₂', hsnd.symm⟩ hx
    · exact absurd ⟨q₁, h₁', hsnd⟩ hx
    · exact ih hnd' h₁' h₂'

private noncomputable def knuthYaoLeaf (p : PMF α) (w : List Bool) : Option α := by
  classical
  exact ((knuthYaoState p w.length).2.find? fun q ↦ decide (q.1 = w)).map Prod.snd

private lemma knuthYaoLeaf_eq_some_iff (p : PMF α) (w : List Bool) (a : α) :
    knuthYaoLeaf p w = some a ↔ (w, a) ∈ (knuthYaoState p w.length).2 := by
  unfold knuthYaoLeaf
  exact find?_map_snd_eq_some (knuthYaoState_invariants p w.length).2.1 w a

private lemma knuthYaoLeaf_isSome_iff (p : PMF α) (w : List Bool) :
    (knuthYaoLeaf p w).isSome ↔ w ∈ (knuthYaoState p w.length).2.map Prod.fst := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨a, ha⟩
    rw [knuthYaoLeaf_eq_some_iff] at ha
    exact List.mem_map.mpr ⟨(w, a), ha, rfl⟩
  · intro hw
    obtain ⟨q, hq, hqw⟩ := List.mem_map.mp hw
    subst hqw
    exact ⟨q.2, (knuthYaoLeaf_eq_some_iff p q.1 q.2).mpr hq⟩

/-- The canonical optimal Knuth–Yao DDG tree `knuthYaoDDG p : DDGTree α` associated to any
probability mass function `p : PMF α`. -/
noncomputable def knuthYaoDDG (p : PMF α) : DDGTree α where
  leaf := knuthYaoLeaf p
  prefixFree := by
    intro w₁ hw₁ w₂ hw₂ hpref
    rw [Set.mem_ofPred_eq, knuthYaoLeaf_isSome_iff, List.mem_map] at hw₁ hw₂
    obtain ⟨q₁, hq₁, rfl⟩ := hw₁
    obtain ⟨q₂, hq₂, rfl⟩ := hw₂
    have hlen_le : q₁.1.length ≤ q₂.1.length := hpref.length_le
    rcases lt_or_eq_of_le hlen_le with hlt | heq
    · exfalso
      exact (knuthYaoState_invariants p q₂.1.length).2.2.2.2.2.2 q₁.1.length hlt q₂ hq₂ q₁ hq₁
        hpref
    · exact hpref.eq_of_length heq

/-- Level-`k` leaf multiplicity of outcome `a` in `knuthYaoDDG p` equals
`knuthYaoBit (p a).toReal k`. -/
@[simp, grind =]
theorem levelCount_knuthYaoDDG (p : PMF α) (a : α) (k : ℕ) :
    (knuthYaoDDG p).levelCount a k = knuthYaoBit (p a).toReal k := by
  have hleaf_iff : ∀ w : List Bool, w.length = k →
      ((knuthYaoDDG p).leaf w = some a ↔ (w, a) ∈ (knuthYaoState p k).2) := by
    intro w hlen
    change knuthYaoLeaf p w = some a ↔ _
    rw [knuthYaoLeaf_eq_some_iff, hlen]
  have hnd_snd : ((knuthYaoState p k).2.map Prod.snd).Nodup := by
    rw [(knuthYaoState_invariants p k).2.2.2.2.1]
    exact nodup_levelBitsList p k
  have hle := knuthYaoBit_le_one (p a).toReal k
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0, DDGTree.levelCount_eq_zero_iff]
    intro w hlen hleaf
    have hmem := (hleaf_iff w hlen).mp hleaf
    have hmem_a : a ∈ (knuthYaoState p k).2.map Prod.snd :=
      List.mem_map.mpr ⟨(w, a), hmem, rfl⟩
    rw [(knuthYaoState_invariants p k).2.2.2.2.1, mem_levelBitsList_iff] at hmem_a
    omega
  · rw [h1, DDGTree.levelCount_eq_one_iff]
    have hmem_a : a ∈ (knuthYaoState p k).2.map Prod.snd := by
      rw [(knuthYaoState_invariants p k).2.2.2.2.1, mem_levelBitsList_iff]
      exact h1
    obtain ⟨⟨w₀, b₀⟩, hq₀, hq₀_snd⟩ := List.mem_map.mp hmem_a
    dsimp only at hq₀_snd
    subst hq₀_snd
    have hq₀_len : w₀.length = k := (knuthYaoState_length p k).2 (w₀, b₀) hq₀
    refine ⟨w₀, ⟨hq₀_len, (hleaf_iff w₀ hq₀_len).mpr hq₀⟩, fun w hlen hleaf ↦ ?_⟩
    have hw_mem := (hleaf_iff w hlen).mp hleaf
    exact congrArg Prod.fst (eq_of_mem_of_nodup_map_snd hnd_snd hw_mem hq₀ rfl)

/-- Any DDG tree whose level counts match `knuthYaoBit (p a).toReal k` for all `a` and `k`
automatically generates `p`. -/
theorem generates_of_levelCount_eq_knuthYaoBit {T : DDGTree α} {p : PMF α}
    (h : ∀ a : α, ∀ k : ℕ, T.levelCount a k = knuthYaoBit (p a).toReal k) :
    T.Generates p := by
  rw [DDGTree.generates_iff]
  intro a
  have hreal : (T.outputProb a).toReal = (p a).toReal := by
    rw [DDGTree.toReal_outputProb_eq_tsum]
    simp_rw [h a]
    exact (hasSum_knuthYaoBit ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))).tsum_eq
  have hne₁ : T.outputProb a ≠ ⊤ := by
    have hle : T.outputProb a ≤ 1 := by
      rw [DDGTree.outputProb_def]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have hne₂ : p a ≠ ⊤ := p.apply_ne_top a
  exact (ENNReal.toReal_eq_toReal_iff' hne₁ hne₂).mp hreal

/-- The canonical Knuth–Yao tree `knuthYaoDDG p` generates `p`. -/
theorem knuthYaoDDG_generates (p : PMF α) : (knuthYaoDDG p).Generates p :=
  generates_of_levelCount_eq_knuthYaoBit (levelCount_knuthYaoDDG p)

private noncomputable def leafSupportUpTo (T : DDGTree α) (k : ℕ) : Finset α := by
  classical
  exact (Finset.range (k + 1)).biUnion fun j ↦ ((T.leafNodes j).toList.filterMap T.leaf).toFinset

private lemma levelCount_eq_zero_of_notMem_leafSupportUpTo {T : DDGTree α} {k j : ℕ} {a : α}
    (hjk : j ≤ k) (ha : a ∉ leafSupportUpTo T k) : T.levelCount a j = 0 := by
  classical
  rw [DDGTree.levelCount_eq_zero_iff]
  intro w hlen hleaf
  apply ha
  unfold leafSupportUpTo
  rw [Finset.mem_biUnion]
  refine ⟨j, Finset.mem_range.mpr (by omega), List.mem_toFinset.mpr ?_⟩
  rw [List.mem_filterMap]
  exact ⟨w, Finset.mem_toList.mpr (DDGTree.mem_leafNodes_iff.mpr ⟨hlen, by simp [hleaf]⟩), hleaf⟩

private lemma card_leafNodes_eq_sum_levelCount (T : DDGTree α) {F : Finset α} {j k : ℕ}
    (hjk : j ≤ k) (hsub : leafSupportUpTo T k ⊆ F) :
    (T.leafNodes j).card = ∑ a ∈ F, T.levelCount a j := by
  classical
  have hmap : ∀ w ∈ T.leafNodes j, T.leaf w ∈ F.image some := by
    intro w hw
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (DDGTree.mem_leafNodes_iff.mp hw).2
    rw [Finset.mem_image]
    refine ⟨a, hsub ?_, ha.symm⟩
    unfold leafSupportUpTo
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.mpr (by omega), List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨w, Finset.mem_toList.mpr hw, ha⟩)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap,
    Finset.sum_image (by intro x _ y _; exact Option.some.inj)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [DDGTree.levelCount_eq_card_filter]

private lemma sum_levelCount_weighted_le {T : DDGTree α} {p : PMF α} (hT : T.Generates p)
    (a : α) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), T.levelCount a j * 2 ^ (k - j) ≤
      ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ := by
  have hTa : T.outputProb a = p a := DDGTree.generates_iff.mp hT a
  have hne : ∑' j : ℕ, (T.levelCount a j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ j ≠ ⊤ := by
    rw [← T.outputProb_eq_tsum, hTa]
    exact p.apply_ne_top a
  have hsum : Summable fun j : ℕ ↦ (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j := by
    have hs := ENNReal.summable_toReal hne
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] using hs
  have hle_tsum : ∑ j ∈ Finset.range (k + 1), (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j ≤
      (p a).toReal := by
    have hts : (p a).toReal = ∑' j : ℕ, (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j := by
      rw [← hTa, T.toReal_outputProb_eq_tsum]
    rw [hts]
    exact hsum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ by positivity
  have hreal_le : ((∑ j ∈ Finset.range (k + 1), T.levelCount a j * 2 ^ (k - j) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ k * (p a).toReal := by
    have hmul := mul_le_mul_of_nonneg_left hle_tsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have heq : (2 : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j =
        ((∑ j ∈ Finset.range (k + 1), T.levelCount a j * 2 ^ (k - j) : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hinv : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjk]
      push_cast
      calc
        (2 : ℝ) ^ k * ((T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j)
            = (T.levelCount a j : ℝ) * (2 : ℝ) ^ (k - j) * ((2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j) := by
              rw [hpow]; ring
        _ = (T.levelCount a j : ℝ) * (2 : ℝ) ^ (k - j) := by rw [hinv, mul_one]
    linarith
  exact Nat.le_floor hreal_le

private lemma pow_two_mul_sum_card_leafNodes {T : DDGTree α} {F : Finset α} (k : ℕ)
    (hsub : leafSupportUpTo T k ⊆ F) :
    (2 : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), ((T.leafNodes j).card : ℝ) * (2 : ℝ)⁻¹ ^ j =
      ((∑ a ∈ F, ∑ j ∈ Finset.range (k + 1), T.levelCount a j * 2 ^ (k - j) : ℕ) : ℝ) := by
  have h1 : ∑ j ∈ Finset.range (k + 1), ((T.leafNodes j).card : ℝ) * (2 : ℝ)⁻¹ ^ j =
      ∑ a ∈ F, ∑ j ∈ Finset.range (k + 1), (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j := by
    calc
      ∑ j ∈ Finset.range (k + 1), ((T.leafNodes j).card : ℝ) * (2 : ℝ)⁻¹ ^ j
          = ∑ j ∈ Finset.range (k + 1),
              (∑ a ∈ F, (T.levelCount a j : ℝ)) * (2 : ℝ)⁻¹ ^ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [card_leafNodes_eq_sum_levelCount T hjk hsub, Nat.cast_sum]
      _ = ∑ j ∈ Finset.range (k + 1), ∑ a ∈ F, (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
      _ = ∑ a ∈ F, ∑ j ∈ Finset.range (k + 1), (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j :=
            Finset.sum_comm
  rw [h1, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hinv : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  push_cast
  calc
    (2 : ℝ) ^ k * ((T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j)
        = (T.levelCount a j : ℝ) * (2 : ℝ) ^ (k - j) * ((2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j) := by
          rw [hpow]; ring
    _ = (T.levelCount a j : ℝ) * (2 : ℝ) ^ (k - j) := by rw [hinv, mul_one]

/-- **Knuth–Yao optimality theorem**: a DDG tree `T` generating `p : PMF α` is optimal if and
only if its level-`j` multiplicity of every outcome `a : α` equals `knuthYaoBit (p a).toReal j`. -/
theorem knuthYao_optimal_iff_levelCount_eq_knuthYaoBit {T : DDGTree α} {p : PMF α}
    (hT : T.Generates p) :
    IsOptimalDDG T p ↔ ∀ a : α, ∀ j : ℕ, T.levelCount a j = knuthYaoBit (p a).toReal j := by
  classical
  constructor
  · intro hopt a j
    have hsum_eq_floor : ∀ a : α, ∀ k : ℕ,
        ∑ i ∈ Finset.range (k + 1), T.levelCount a i * 2 ^ (k - i) =
          ⌊(2 : ℝ) ^ k * (p a).toReal⌋₊ := by
      intro a₀ k
      let T₀ := knuthYaoDDG p
      have hT₀_gen := knuthYaoDDG_generates p
      let F : Finset α := heavySupport p k ∪ leafSupportUpTo T k ∪ leafSupportUpTo T₀ k
      have hsubT : leafSupportUpTo T k ⊆ F :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hsubT₀ : leafSupportUpTo T₀ k ⊆ F := Finset.subset_union_right
      have htail_le : fairCoinSeqMeasure {ω | (k : ℕ∞) < T.flipCountENat ω} ≤
          fairCoinSeqMeasure {ω | (k : ℕ∞) < T₀.flipCountENat ω} :=
        (isOptimalDDG_iff_forall_tail_le.mp hopt).2 T₀ hT₀_gen k
      have htail_real_le : fairCoinSeqMeasure.real {ω | (k : ℕ∞) < T.flipCountENat ω} ≤
          fairCoinSeqMeasure.real {ω | (k : ℕ∞) < T₀.flipCountENat ω} :=
        ENNReal.toReal_mono (measure_ne_top _ _) htail_le
      rw [T.fairCoinSeqMeasure_real_flipCountENat_gt_eq k,
        T₀.fairCoinSeqMeasure_real_flipCountENat_gt_eq k] at htail_real_le
      have hsum_ge : (2 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1),
            ((T₀.leafNodes i).card : ℝ) * (2 : ℝ)⁻¹ ^ i ≤
          (2 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1),
            ((T.leafNodes i).card : ℝ) * (2 : ℝ)⁻¹ ^ i :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [pow_two_mul_sum_card_leafNodes k hsubT, pow_two_mul_sum_card_leafNodes k hsubT₀]
        at hsum_ge
      have hnat_ge : ∑ x ∈ F, ∑ i ∈ Finset.range (k + 1), T₀.levelCount x i * 2 ^ (k - i) ≤
          ∑ x ∈ F, ∑ i ∈ Finset.range (k + 1), T.levelCount x i * 2 ^ (k - i) := by
        exact_mod_cast hsum_ge
      have hT₀_eq : ∀ x : α,
          ∑ i ∈ Finset.range (k + 1), T₀.levelCount x i * 2 ^ (k - i) =
            ⌊(2 : ℝ) ^ k * (p x).toReal⌋₊ := fun x ↦ by
        have hbits : ∑ i ∈ Finset.range (k + 1), T₀.levelCount x i * 2 ^ (k - i) =
            ∑ i ∈ Finset.range (k + 1), knuthYaoBit (p x).toReal i * 2 ^ (k - i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [levelCount_knuthYaoDDG]
        rw [hbits]
        exact sum_knuthYaoBit_weighted ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)) k
      have hle_pt : ∀ x ∈ F,
          ∑ i ∈ Finset.range (k + 1), T.levelCount x i * 2 ^ (k - i) ≤
            ∑ i ∈ Finset.range (k + 1), T₀.levelCount x i * 2 ^ (k - i) := fun x _ ↦ by
        rw [hT₀_eq x]
        exact sum_levelCount_weighted_le hT x k
      have hsum_eq : ∑ x ∈ F, ∑ i ∈ Finset.range (k + 1), T.levelCount x i * 2 ^ (k - i) =
          ∑ x ∈ F, ∑ i ∈ Finset.range (k + 1), T₀.levelCount x i * 2 ^ (k - i) :=
        le_antisymm (Finset.sum_le_sum hle_pt) hnat_ge
      have hpt_eq := (Finset.sum_eq_sum_iff_of_le hle_pt).mp hsum_eq
      by_cases haF : a₀ ∈ F
      · rw [hpt_eq a₀ haF, hT₀_eq a₀]
      · have ha1 : a₀ ∉ heavySupport p k := fun h ↦
          haF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have ha2 : a₀ ∉ leafSupportUpTo T k := fun h ↦ haF (hsubT h)
        rw [mem_heavySupport_iff, not_le] at ha1
        rw [Nat.floor_eq_zero.mpr ha1]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [levelCount_eq_zero_of_notMem_leafSupportUpTo hik ha2, zero_mul]
    rcases j with _ | k
    · have h0 := hsum_eq_floor a 0
      have hw0 := sum_knuthYaoBit_weighted ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)) 0
      simp only [zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one] at h0 hw0
      omega
    · have hk := hsum_eq_floor a k
      have hk1 := hsum_eq_floor a (k + 1)
      have hwk1 := sum_knuthYaoBit_weighted ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)) (k + 1)
      have hwk := sum_knuthYaoBit_weighted ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)) k
      have hsplit : ∀ f : ℕ → ℕ,
          ∑ i ∈ Finset.range (k + 1 + 1), f i * 2 ^ (k + 1 - i) =
            2 * (∑ i ∈ Finset.range (k + 1), f i * 2 ^ (k - i)) + f (k + 1) := fun f ↦ by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 1 - i = k - i + 1 by omega, pow_succ']
        ring
      rw [hsplit (T.levelCount a), hk] at hk1
      rw [hsplit (knuthYaoBit (p a).toReal), hwk] at hwk1
      omega
  · intro hcount
    rw [isOptimalDDG_iff_forall_tail_le]
    refine ⟨hT, fun T' hT' i ↦ ?_⟩
    have hle_real : fairCoinSeqMeasure.real {ω | (i : ℕ∞) < T.flipCountENat ω} ≤
        fairCoinSeqMeasure.real {ω | (i : ℕ∞) < T'.flipCountENat ω} := by
      let F : Finset α := heavySupport p i ∪ leafSupportUpTo T i ∪ leafSupportUpTo T' i
      have hsubT : leafSupportUpTo T i ⊆ F :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hsubT' : leafSupportUpTo T' i ⊆ F := Finset.subset_union_right
      rw [T.fairCoinSeqMeasure_real_flipCountENat_gt_eq i,
        T'.fairCoinSeqMeasure_real_flipCountENat_gt_eq i]
      have hsum_le : ∑ j ∈ Finset.range (i + 1), ((T'.leafNodes j).card : ℝ) * (2 : ℝ)⁻¹ ^ j ≤
          ∑ j ∈ Finset.range (i + 1), ((T.leafNodes j).card : ℝ) * (2 : ℝ)⁻¹ ^ j := by
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
        refine le_of_mul_le_mul_left ?_ hpow_pos
        rw [pow_two_mul_sum_card_leafNodes i hsubT, pow_two_mul_sum_card_leafNodes i hsubT']
        have hnat : ∑ a ∈ F, ∑ j ∈ Finset.range (i + 1), T'.levelCount a j * 2 ^ (i - j) ≤
            ∑ a ∈ F, ∑ j ∈ Finset.range (i + 1), T.levelCount a j * 2 ^ (i - j) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hT_eq : ∑ j ∈ Finset.range (i + 1), T.levelCount a j * 2 ^ (i - j) =
              ⌊(2 : ℝ) ^ i * (p a).toReal⌋₊ := by
            have hbits : ∑ j ∈ Finset.range (i + 1), T.levelCount a j * 2 ^ (i - j) =
                ∑ j ∈ Finset.range (i + 1), knuthYaoBit (p a).toReal j * 2 ^ (i - j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hcount a j]
            rw [hbits]
            exact sum_knuthYaoBit_weighted ENNReal.toReal_nonneg
              (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)) i
          rw [hT_eq]
          exact sum_levelCount_weighted_le hT' a i
        exact_mod_cast hnat
      linarith
    have hlt₁ : fairCoinSeqMeasure {ω | (i : ℕ∞) < T.flipCountENat ω} ≠ ⊤ := measure_ne_top _ _
    have hlt₂ : fairCoinSeqMeasure {ω | (i : ℕ∞) < T'.flipCountENat ω} ≠ ⊤ := measure_ne_top _ _
    exact (ENNReal.toReal_le_toReal hlt₁ hlt₂).mp hle_real

/-- Unconditional **Knuth–Yao optimality theorem**: a DDG tree `T : DDGTree α` is optimal for
`p : PMF α` (`IsOptimalDDG T p`) if and only if its level-`j` multiplicity of every outcome
`a : α` equals `knuthYaoBit (p a).toReal j`. -/
theorem isOptimalDDG_iff_levelCount_eq_knuthYaoBit {T : DDGTree α} {p : PMF α} :
    IsOptimalDDG T p ↔ ∀ a : α, ∀ j : ℕ, T.levelCount a j = knuthYaoBit (p a).toReal j := by
  constructor
  · intro hopt
    exact (knuthYao_optimal_iff_levelCount_eq_knuthYaoBit hopt.1).mp hopt
  · intro hcount
    have hT : T.Generates p := generates_of_levelCount_eq_knuthYaoBit hcount
    exact (knuthYao_optimal_iff_levelCount_eq_knuthYaoBit hT).mpr hcount

/-- `knuthYaoDDG p` is an optimal DDG tree for `p`. -/
theorem knuthYaoDDG_isOptimal (p : PMF α) : IsOptimalDDG (knuthYaoDDG p) p :=
  isOptimalDDG_iff_levelCount_eq_knuthYaoBit.mpr (levelCount_knuthYaoDDG p)

/-- Binary-expansion characterization of optimal DDGs: a DDG tree `T` generating `p` is optimal
if and only if every outcome `a` appears `0` or `1` times at each depth `j` and there is no
infinite trailing run of `1`s (`k, k + 1, k + 2, ...`). -/
theorem isOptimalDDG_iff_levelCount_le_one_and_not_eventually_one {T : DDGTree α} {p : PMF α}
    (hT : T.Generates p) :
    IsOptimalDDG T p ↔
      (∀ a : α, ∀ j : ℕ, T.levelCount a j ≤ 1) ∧
        (∀ a : α, ∀ k : ℕ, ∃ j ≥ k, T.levelCount a j = 0) := by
  rw [knuthYao_optimal_iff_levelCount_eq_knuthYaoBit hT]
  constructor
  · intro hcount
    refine ⟨fun a j ↦ ?_, fun a k ↦ ?_⟩
    · rw [hcount a j]
      exact knuthYaoBit_le_one (p a).toReal j
    · by_cases hp1 : (p a).toReal = 1
      · refine ⟨k + 1, by omega, ?_⟩
        rw [hcount a (k + 1), hp1, knuthYaoBit_one_succ]
      · have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
        have hp_lt : (p a).toReal < 1 :=
          lt_of_le_of_ne (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)) hp1
        have hprop : Real.IsProperDigits (Real.digits (p a).toReal 2) :=
          Real.isProperDigits_digits (by decide) ⟨hp0, hp_lt⟩
        obtain ⟨n, hn, hn_lt⟩ := hprop k
        refine ⟨n + 1, by omega, ?_⟩
        rw [hcount a (n + 1), knuthYaoBit_succ_eq_digits ⟨hp0, hp_lt⟩ n]
        omega
  · rintro ⟨hle1, hno_run⟩ a
    have hTa : T.outputProb a = p a := DDGTree.generates_iff.mp hT a
    have hsum_real : HasSum (fun j : ℕ ↦ (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j)
        (p a).toReal := by
      have hne : ∑' j : ℕ, (T.levelCount a j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ j ≠ ⊤ := by
        rw [← T.outputProb_eq_tsum, hTa]
        exact p.apply_ne_top a
      have hsummable : Summable fun j : ℕ ↦ (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j := by
        have hs := ENNReal.summable_toReal hne
        simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat] using hs
      have htsum : ∑' j : ℕ, (T.levelCount a j : ℝ) * (2 : ℝ)⁻¹ ^ j = (p a).toReal := by
        rw [← hTa, T.toReal_outputProb_eq_tsum]
      exact htsum ▸ hsummable.hasSum
    have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
    have hp_le : (p a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 a 0) with hc0 | hc1
    · have htail_sum : ∑' j : ℕ, (T.levelCount a (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) =
          (p a).toReal := by
        have hs := hsum_real.summable
        have heq := hs.tsum_eq_zero_add
        rw [hc0, Nat.cast_zero, zero_mul, zero_add] at heq
        exact heq.symm.trans hsum_real.tsum_eq
      have hp_lt : (p a).toReal < 1 := by
        by_contra hge
        have hp1 : (p a).toReal = 1 := le_antisymm hp_le (not_lt.mp hge)
        obtain ⟨j, hj_ge, hj0⟩ := hno_run a 1
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        have hgeom : HasSum (fun n : ℕ ↦ (1 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) 1 := by
          have hs : HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) 2 := by
            convert hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹)
              (by norm_num : (2 : ℝ)⁻¹ < 1) using 1
            norm_num
          have hmul := hs.mul_left (2 : ℝ)⁻¹
          simpa [pow_succ', mul_comm] using hmul
        have hs1 : Summable fun n : ℕ ↦ (T.levelCount a (n + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) :=
          hsum_real.summable.comp_injective Nat.succ_injective
        have hlt_tail : ∑' n : ℕ, (T.levelCount a (n + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) <
            ∑' n : ℕ, (1 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
          refine Summable.tsum_lt_tsum (i := m) (fun n ↦ ?_) ?_ hs1 hgeom.summable
          · have : (T.levelCount a (n + 1) : ℝ) ≤ 1 := by exact_mod_cast hle1 a (n + 1)
            exact mul_le_mul_of_nonneg_right this (by positivity)
          · rw [hj0, Nat.cast_zero, zero_mul, one_mul]
            positivity
        linarith [htail_sum, hgeom.tsum_eq]
      let d : ℕ → Fin 2 := fun n ↦ ⟨T.levelCount a (n + 1), by have := hle1 a (n + 1); omega⟩
      have hd_prop : Real.IsProperDigits d := by
        intro N
        obtain ⟨j, hj_ge, hj0⟩ := hno_run a (N + 1)
        refine ⟨j - 1, by omega, ?_⟩
        have hjeq : j - 1 + 1 = j := by omega
        simp [d, hjeq, hj0]
      have hd_ofDigits : Real.ofDigits d = (p a).toReal := by
        rw [Real.ofDigits, ← htail_sum]
        refine tsum_congr fun n ↦ ?_
        simp [d, Real.ofDigitsTerm]
      have hd_eq : d = Real.digits (p a).toReal 2 := by
        rw [← hd_ofDigits]
        exact (Real.digits_ofDigits_of_isProperDigits (by decide) hd_prop).symm
      intro j
      rcases j with _ | n
      · rw [hc0, knuthYaoBit_zero_of_lt_one hp0 hp_lt]
      · rw [knuthYaoBit_succ_eq_digits ⟨hp0, hp_lt⟩ n, ← hd_eq]
    · have hp1 : (p a).toReal = 1 := by
        have hle_sum : (T.levelCount a 0 : ℝ) * (2 : ℝ)⁻¹ ^ 0 ≤ (p a).toReal := by
          have := hsum_real.summable.le_tsum 0 fun j _ ↦ by positivity
          rwa [hsum_real.tsum_eq] at this
        rw [hc1] at hle_sum
        linarith
      have hrest0 : ∀ n : ℕ, T.levelCount a (n + 1) = 0 := fun n ↦ by
        have hs := hsum_real.summable
        have hsplit := hs.tsum_eq_zero_add
        rw [hc1, Nat.cast_one, one_mul, pow_zero, hsum_real.tsum_eq, hp1] at hsplit
        have hts0 : ∑' k : ℕ, (T.levelCount a (k + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) = 0 := by
          linarith
        have hle_t : (T.levelCount a (n + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) ≤
            ∑' k : ℕ, (T.levelCount a (k + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) :=
          (hs.comp_injective Nat.succ_injective).le_tsum n fun k _ ↦ by dsimp; positivity
        have hnonneg : 0 ≤ (T.levelCount a (n + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
        have hterm0 : (T.levelCount a (n + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) = 0 :=
          le_antisymm (hle_t.trans_eq hts0) hnonneg
        have hpow_ne : (2 : ℝ)⁻¹ ^ (n + 1) ≠ 0 := by positivity
        exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_right hpow_ne)
      intro j
      rcases j with _ | n
      · rw [hc1, hp1, knuthYaoBit_one_zero]
      · rw [hrest0 n, hp1, knuthYaoBit_one_succ]

/-- Knuth–Yao optimality characterization phrased directly on a real-valued finite probability
distribution `IsProbDist p` via `hp.toPMF`. -/
theorem isOptimalDDG_of_isProbDist_iff [Fintype α] {T : DDGTree α} {p : α → ℝ}
    (hp : IsProbDist p) :
    IsOptimalDDG T hp.toPMF ↔ ∀ a : α, ∀ j : ℕ, T.levelCount a j = knuthYaoBit (p a) j := by
  rw [isOptimalDDG_iff_levelCount_eq_knuthYaoBit]
  simp_rw [hp.toReal_toPMF_apply]

/-- Concrete witness on `Fin 2`: for the fair binary distribution, there exist both an optimal DDG
tree (terminating in 1 flip) and a strictly suboptimal DDG tree generating the same distribution
(using 2 flips). -/
theorem exists_optimal_and_suboptimal_ddg_fin_two :
    let p : PMF (Fin 2) :=
      (isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).toPMF
    ∃ Topt Tsub : DDGTree (Fin 2),
      Topt.Generates p ∧ IsOptimalDDG Topt p ∧
        Tsub.Generates p ∧ ¬ IsOptimalDDG Tsub p := by
  let hp := isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let p : PMF (Fin 2) := hp.toPMF
  let Topt : DDGTree (Fin 2) :=
    { leaf := fun w ↦ match w with
        | [false] => some 0
        | [true] => some 1
        | _ => none
      prefixFree := by
        intro w₁ hw₁ w₂ hw₂ hpref
        rcases w₁ with _ | ⟨b₁, _ | ⟨c₁, r₁⟩⟩ <;> rcases w₂ with _ | ⟨b₂, _ | ⟨c₂, r₂⟩⟩ <;>
          simp_all }
  let Tsub : DDGTree (Fin 2) :=
    { leaf := fun w ↦ match w with
        | [false, false] => some 0
        | [false, true] => some 0
        | [true, false] => some 1
        | [true, true] => some 1
        | _ => none
      prefixFree := by
        intro w₁ hw₁ w₂ hw₂ hpref
        rcases w₁ with _ | ⟨b₁, _ | ⟨c₁, _ | ⟨d₁, r₁⟩⟩⟩ <;>
          rcases w₂ with _ | ⟨b₂, _ | ⟨c₂, _ | ⟨d₂, r₂⟩⟩⟩ <;>
          simp_all }
  have hp_val : ∀ a : Fin 2, (p a).toReal = 1 / 2 := by
    intro a
    rw [hp.toReal_toPMF_apply]
    fin_cases a
    · simp [binaryPrior_zero]
    · simp [binaryPrior_one]; norm_num
  have hp_enn : ∀ a : Fin 2, p a = (2 : ℝ≥0∞)⁻¹ := by
    intro a
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top a), hp_val a, one_div,
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hTsub_len : ∀ w a, Tsub.leaf w = some a → w.length = 2 := by
    intro w a hw
    rcases w with _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩
    · simp [Tsub] at hw
    · simp [Tsub] at hw
    · simp
    · simp [Tsub] at hw
  have hTsub_gen : Tsub.Generates p := by
    rw [DDGTree.generates_iff]
    intro a
    have hset : {ω : ℕ → Bool | Tsub.output ω = some a} =
        wordCylinder [if a = 0 then false else true, false] ∪
          wordCylinder [if a = 0 then false else true, true] := by
      ext ω
      rw [Set.mem_ofPred_eq, DDGTree.output_eq_some_iff, Set.mem_union,
        mem_wordCylinder_iff, mem_wordCylinder_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hk2 : k = 2 := by
          have := hTsub_len (prefixList k ω) a hk
          rwa [length_prefixList] at this
        subst hk2
        have heq : prefixList 2 ω = [ω 0, ω 1] := by
          ext i b
          rcases i with _ | ⟨_ | i⟩ <;> simp [prefixList_def]
        simp only [List.length_cons, List.length_nil, zero_add]
        rw [heq] at hk ⊢
        fin_cases a <;> cases h0 : ω 0 <;> cases h1 : ω 1 <;>
          simp [Tsub, h0, h1] at hk ⊢
      · intro hw
        refine ⟨2, ?_⟩
        rcases hw with hw | hw <;>
          simp only [List.length_cons, List.length_nil] at hw <;>
          rw [hw] <;> fin_cases a <;> rfl
    have hdisj : Disjoint (wordCylinder [if a = 0 then false else true, false])
        (wordCylinder [if a = 0 then false else true, true]) :=
      disjoint_wordCylinder_of_length_eq rfl (by fin_cases a <;> decide)
    rw [DDGTree.outputProb_def, hset,
      measure_union hdisj (measurableSet_wordCylinder _),
      fairCoinSeqMeasure_wordCylinder, fairCoinSeqMeasure_wordCylinder]
    simp only [List.length_cons, List.length_nil, zero_add]
    have hsum2 : (2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹ ^ 2 = (2 : ℝ≥0∞)⁻¹ := by
      rw [← two_mul, sq, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_mul]
    rw [hsum2, hp_enn a]
  have hk1 : knuthYaoBit (1 / 2 : ℝ) 1 = 1 := by
    have h := knuthYaoBit_eq_int (p := (1 / 2 : ℝ)) 1
    have hsub : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
    rw [hsub] at h
    have ha : ⌊(2 : ℝ) ^ ((1 : ℕ) : ℤ) * (1 / 2)⌋ = 1 := by norm_num
    have hb : ⌊(2 : ℝ) ^ (0 : ℤ) * (1 / 2)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr (by norm_num)
    rw [ha, hb] at h
    omega
  have hTopt_opt : IsOptimalDDG Topt p := by
    rw [isOptimalDDG_iff_levelCount_eq_knuthYaoBit]
    intro a j
    rw [hp_val a]
    rcases j with _ | ⟨_ | j⟩
    · have hc0 : Topt.levelCount a 0 = 0 := by
        rw [DDGTree.levelCount_eq_zero_iff]
        intro w hw
        obtain rfl := List.length_eq_zero_iff.mp hw
        simp [Topt]
      rw [hc0, knuthYaoBit_zero_of_lt_one (by norm_num) (by norm_num)]
    · have hc1 : Topt.levelCount a 1 = 1 := by
        rw [DDGTree.levelCount_eq_one_iff]
        refine ⟨[if a = 0 then false else true], ⟨by simp, by fin_cases a <;> rfl⟩,
          fun w hlen hw ↦ ?_⟩
        rcases w with _ | ⟨b, _ | ⟨c, r⟩⟩
        · simp at hlen
        · fin_cases a <;> cases b <;> simp [Topt] at hw ⊢
        · simp at hlen
      rw [hc1, hk1]
    · have hcj : Topt.levelCount a (j + 2) = 0 := by
        rw [DDGTree.levelCount_eq_zero_iff]
        intro w hw
        rcases w with _ | ⟨b, _ | ⟨c, r⟩⟩ <;> simp [Topt] at hw ⊢
      have hkj : knuthYaoBit (1 / 2 : ℝ) (j + 2) = 0 := by
        have h := knuthYaoBit_eq_int (p := (1 / 2 : ℝ)) (j + 2)
        have h2a : (2 : ℝ) ^ ((j + 2 : ℕ) : ℤ) * (1 / 2) = ((2 ^ (j + 1) : ℕ) : ℝ) := by
          rw [zpow_natCast, pow_succ]; push_cast; ring
        have h2b : (2 : ℝ) ^ (((j + 2 : ℕ) : ℤ) - 1) * (1 / 2) = ((2 ^ j : ℕ) : ℝ) := by
          rw [show (((j + 2 : ℕ) : ℤ) - 1) = ((j + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ]
          push_cast; ring
        rw [h2a, h2b, Int.floor_natCast, Int.floor_natCast, pow_succ'] at h
        push_cast at h
        omega
      rw [hcj, hkj]
  have hTsub_not : ¬ IsOptimalDDG Tsub p := by
    rw [isOptimalDDG_iff_levelCount_eq_knuthYaoBit]
    intro h
    have h0 := h 0 1
    have hc0 : Tsub.levelCount 0 1 = 0 := by
      rw [DDGTree.levelCount_eq_zero_iff]
      intro w hw
      rcases w with _ | ⟨b, _ | ⟨c, r⟩⟩ <;> simp [Tsub] at hw ⊢
    rw [hp_val 0, hc0, hk1] at h0
    omega
  exact ⟨Topt, Tsub, hTopt_opt.1, hTopt_opt, hTsub_gen, hTsub_not⟩

end KnuthYaoOptimality
end ProbabilityTheory
