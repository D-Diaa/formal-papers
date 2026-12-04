module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Probability.Combinatorics.RandomPermutation.Cycles
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Invariant Subsets of Permutations and Their Limiting Probabilities

Combinatorial and probabilistic API for $\sigma$-invariant subsets of a permutation
$\sigma \in \mathfrak{S}_\alpha = \mathrm{Perm}(\alpha)$:

1. **Invariant-subset predicate**: `Equiv.Perm.HasInvariantCard σ k`, asserting the existence of
   a $\sigma$-invariant finite subset $s \subseteq \alpha$ of cardinality $k$, with basic
   symmetries (complement, inversion, conjugation), characterizations for $k = 0, 1, 2, |\alpha|$,
   and equivalence with unions of cycle orbits.
2. **Finite-$n$ invariant-set probabilities**: `Equiv.Perm.invariantSetProb n k`, the probability
   $i(n, k)$ that a uniform random permutation $\sigma \in \mathfrak{S}_n$ fixes a $k$-element
   subset, together with bounds, complement symmetry $i(n, n - k) = i(n, k)$, the derangement
   formula $i(n, 1) = 1 - d_n / n!$, and exact limits as $n \to \infty$ for $k = 0, 1, 2$.
3. **Limiting probabilities**: `Equiv.Perm.limitingInvariantSetProb k` defined as
   $p(k) = \lim_{n \to \infty} i(n, k)$, with exact closed forms
   $p(0) = 1$, $p(1) = 1 - e^{-1}$, and $p(2) = 1 - 2 e^{-3/2}$.

All results are proved under standard Lean axioms.

## Main declarations

- `Equiv.Perm.HasInvariantCard`, `Equiv.Perm.hasInvariantCard_compl_iff`,
  `Equiv.Perm.hasInvariantCard_inv_iff`, `Equiv.Perm.hasInvariantCard_conj_iff`,
  `Equiv.Perm.hasInvariantCard_one_iff`, `Equiv.Perm.hasInvariantCard_two_iff`,
  `Equiv.Perm.hasInvariantCard_iff_exists_cycleOrbits`.
- `Equiv.Perm.invariantSetProb`, `Equiv.Perm.uniformMeasure_real_hasInvariantCard`,
  `Equiv.Perm.invariantSetProb_sub`, `Equiv.Perm.invariantSetProb_one`,
  `Equiv.Perm.tendsto_invariantSetProb_zero`, `Equiv.Perm.tendsto_invariantSetProb_one`,
  `Equiv.Perm.tendsto_invariantSetProb_two`.
- `Equiv.Perm.limitingInvariantSetProb`, `Equiv.Perm.limitingInvariantSetProb_zero`,
  `Equiv.Perm.limitingInvariantSetProb_one`, `Equiv.Perm.limitingInvariantSetProb_two`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset Nat Topology

namespace Equiv.Perm

section HasInvariantCard

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ has an invariant subset of cardinality $k$
if there exists a finite subset $s \subseteq \alpha$ of cardinality $k$ satisfying
$\sigma(x) \in s$ for all $x \in s$. -/
def HasInvariantCard {α : Type*} (σ : Perm α) (k : ℕ) : Prop :=
  ∃ s : Finset α, s.card = k ∧ ∀ x ∈ s, σ x ∈ s

/-- Definitional unfolding of `Equiv.Perm.HasInvariantCard`. -/
theorem hasInvariantCard_def {α : Type*} (σ : Perm α) (k : ℕ) :
    σ.HasInvariantCard k ↔ ∃ s : Finset α, s.card = k ∧ ∀ x ∈ s, σ x ∈ s := by
  rfl

private lemma map_eq_self_of_invariant {α : Type*} {σ : Perm α} {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) : s.map σ.toEmbedding = s := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp)
  rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact hs x hx

private lemma inv_mem_of_invariant {α : Type*} {σ : Perm α} {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) {x : α} (hx : x ∈ s) : σ⁻¹ x ∈ s := by
  have hx' : x ∈ s.map σ.toEmbedding := by rwa [map_eq_self_of_invariant hs]
  rcases Finset.mem_map.mp hx' with ⟨y, hy, rfl⟩
  simpa using hy

private lemma zpow_mem_of_invariant {α : Type*} {σ : Perm α} {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) (n : ℤ) {x : α} (hx : x ∈ s) : (σ ^ n) x ∈ s := by
  induction n using Int.induction_on generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    rw [zpow_add, zpow_one, mul_apply]
    exact ih (hs x hx)
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_apply]
    exact ih (inv_mem_of_invariant hs hx)

private lemma mem_of_sameCycle_of_invariant {α : Type*} {σ : Perm α} {s : Finset α}
    (hs : ∀ x ∈ s, σ x ∈ s) {x y : α} (hx : x ∈ s) (hxy : σ.SameCycle x y) : y ∈ s := by
  rcases hxy with ⟨n, rfl⟩
  exact zpow_mem_of_invariant hs n hx

/-- Every permutation admits an invariant subset of cardinality $0$ (the empty set). -/
@[simp]
theorem hasInvariantCard_zero {α : Type*} (σ : Perm α) : σ.HasInvariantCard 0 :=
  ⟨∅, Finset.card_empty, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- Every permutation on a finite type $\alpha$ admits an invariant subset of cardinality
$|\alpha|$ (the full set `Finset.univ`). -/
@[simp]
theorem hasInvariantCard_card {α : Type*} [Fintype α] (σ : Perm α) :
    σ.HasInvariantCard (Fintype.card α) :=
  ⟨Finset.univ, Finset.card_univ, fun _ _ ↦ Finset.mem_univ _⟩

/-- No permutation on a finite type $\alpha$ admits an invariant subset of cardinality
exceeding $|\alpha|$. -/
theorem not_hasInvariantCard_of_lt {α : Type*} [Fintype α] {σ : Perm α} {k : ℕ}
    (hk : Fintype.card α < k) : ¬ σ.HasInvariantCard k := by
  rintro ⟨s, rfl, -⟩
  exact not_le_of_gt hk (Finset.card_le_univ s)

/-- Group inversion preserves the existence of an invariant subset of cardinality $k$. -/
@[simp]
theorem hasInvariantCard_inv_iff {α : Type*} (σ : Perm α) (k : ℕ) :
    σ⁻¹.HasInvariantCard k ↔ σ.HasInvariantCard k := by
  constructor
  · rintro ⟨s, hcard, hinv⟩
    exact ⟨s, hcard, fun x hx ↦ by simpa using inv_mem_of_invariant hinv hx⟩
  · rintro ⟨s, hcard, hinv⟩
    exact ⟨s, hcard, fun x hx ↦ inv_mem_of_invariant hinv hx⟩

/-- Complement symmetry: for $k \le |\alpha|$, $\sigma$ fixes a $(|\alpha| - k)$-set if and only
if $\sigma$ fixes a $k$-set. -/
theorem hasInvariantCard_compl_iff {α : Type*} [Fintype α] {σ : Perm α} {k : ℕ}
    (hk : k ≤ Fintype.card α) :
    σ.HasInvariantCard (Fintype.card α - k) ↔ σ.HasInvariantCard k := by
  classical
  have step : ∀ {m : ℕ}, σ.HasInvariantCard m → σ.HasInvariantCard (Fintype.card α - m) := by
    rintro m ⟨s, rfl, hinv⟩
    refine ⟨sᶜ, Finset.card_compl s, fun x hx ↦ ?_⟩
    rw [Finset.mem_compl] at hx ⊢
    exact fun hσx ↦ hx (by simpa using inv_mem_of_invariant hinv hσx)
  exact ⟨fun h ↦ by have h' := step h; rwa [Nat.sub_sub_self hk] at h', step⟩

/-- Conjugation preserves the existence of an invariant subset of cardinality $k$. -/
@[simp]
theorem hasInvariantCard_conj_iff {α : Type*} (τ σ : Perm α) (k : ℕ) :
    (τ * σ * τ⁻¹).HasInvariantCard k ↔ σ.HasInvariantCard k := by
  have fwd : ∀ τ' σ' : Perm α, σ'.HasInvariantCard k → (τ' * σ' * τ'⁻¹).HasInvariantCard k := by
    rintro τ' σ' ⟨s, hcard, hinv⟩
    refine ⟨s.map τ'.toEmbedding, by simpa using hcard, fun y hy ↦ ?_⟩
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_map.mpr ⟨σ' x, hinv x hx, by simp [mul_apply]⟩
  exact ⟨fun h ↦ by simpa [mul_assoc] using fwd τ⁻¹ (τ * σ * τ⁻¹) h, fwd τ σ⟩

/-- A permutation $\sigma$ has an invariant subset of cardinality $1$ if and only if $\sigma$ has
a fixed point. -/
theorem hasInvariantCard_one_iff_exists_fixed {α : Type*} (σ : Perm α) :
    σ.HasInvariantCard 1 ↔ ∃ x : α, σ x = x := by
  constructor
  · rintro ⟨s, hcard, hinv⟩
    rcases Finset.card_eq_one.mp hcard with ⟨x, rfl⟩
    exact ⟨x, Finset.mem_singleton.mp (hinv x (Finset.mem_singleton_self x))⟩
  · rintro ⟨x, hx⟩
    exact ⟨{x}, Finset.card_singleton x, fun y hy ↦ by
      rw [Finset.mem_singleton.mp hy, hx]; exact Finset.mem_singleton_self x⟩

/-- On a finite type $\alpha$, $\sigma$ has an invariant subset of cardinality $1$ if and only if
$\sigma$ has at least one fixed point. -/
theorem hasInvariantCard_one_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    σ.HasInvariantCard 1 ↔ 0 < σ.fixedPointCount := by
  rw [hasInvariantCard_one_iff_exists_fixed, fixedPointCount_def, Finset.card_pos]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, mem_fixedPointFinset_iff.mpr hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, mem_fixedPointFinset_iff.mp hx⟩⟩

/-- On a finite type $\alpha$, $\sigma$ has an invariant subset of cardinality $2$ if and only if
$\sigma$ has at least two fixed points or a $2$-cycle. -/
theorem hasInvariantCard_two_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    σ.HasInvariantCard 2 ↔ 2 ≤ σ.fixedPointCount ∨ ∃ x : α, σ.cycleLength x = 2 := by
  constructor
  · rintro ⟨s, hcard, hinv⟩
    rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
    by_cases hx : σ x = x
    · left
      have hy : σ y = y := by
        rcases Finset.mem_insert.mp (hinv y (by simp)) with h | h
        · exact absurd (σ.injective (h.trans hx.symm)) hxy.symm
        · exact Finset.mem_singleton.mp h
      have hsub : ({x, y} : Finset α) ⊆ σ.fixedPointFinset := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact mem_fixedPointFinset_iff.mpr hx
        · rw [Finset.mem_singleton.mp hz']; exact mem_fixedPointFinset_iff.mpr hy
      calc
        2 = ({x, y} : Finset α).card := (Finset.card_pair hxy).symm
        _ ≤ σ.fixedPointFinset.card := Finset.card_le_card hsub
        _ = σ.fixedPointCount := (fixedPointCount_def σ).symm
    · right
      have hσx : σ x = y := by
        rcases Finset.mem_insert.mp (hinv x (by simp)) with h | h
        · exact (hx h).elim
        · exact Finset.mem_singleton.mp h
      have hσy : σ y = x := by
        rcases Finset.mem_insert.mp (hinv y (by simp)) with h | h
        · exact h
        · exact absurd (σ.injective ((Finset.mem_singleton.mp h).trans hσx.symm)) hxy.symm
      refine ⟨x, (cycleLength_eq_iff (by omega)).mpr ⟨?_, fun m hm1 hm2 ↦ ?_⟩⟩
      · simp [pow_two, mul_apply, hσx, hσy]
      · have hm : m = 1 := by omega
        subst hm; simpa using hx
  · rintro (hfix | ⟨x, hx⟩)
    · rw [fixedPointCount_def] at hfix
      rcases Finset.exists_subset_card_eq hfix with ⟨s, hs, hcard⟩
      exact ⟨s, hcard, fun x hx ↦ by rwa [mem_fixedPointFinset_iff.mp (hs hx)]⟩
    · exact ⟨σ.cycleOrbit x, by rw [card_cycleOrbit, hx], fun y hy ↦
        mem_cycleOrbit_iff.mpr (sameCycle_apply_right.mpr (mem_cycleOrbit_iff.mp hy))⟩

/-- A permutation $\sigma$ on a finite type $\alpha$ has an invariant subset of cardinality $k$
if and only if some collection of cycle orbits of $\sigma$ has cardinalities summing to $k$. -/
theorem hasInvariantCard_iff_exists_cycleOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (k : ℕ) :
    σ.HasInvariantCard k ↔
      ∃ C : Finset (Finset α), C ⊆ Finset.univ.image σ.cycleOrbit ∧ ∑ c ∈ C, c.card = k := by
  have hdisj : ∀ C : Finset (Finset α), C ⊆ Finset.univ.image σ.cycleOrbit →
      (C : _root_.Set (Finset α)).PairwiseDisjoint id := by
    intro C hC c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp (hC hc₁) with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp (hC hc₂) with ⟨y, -, rfl⟩
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro z hz₁ hz₂
    exact hne (cycleOrbit_eq_iff_sameCycle.mpr
      ((mem_cycleOrbit_iff.mp hz₁).trans (mem_cycleOrbit_iff.mp hz₂).symm))
  constructor
  · rintro ⟨s, hcard, hinv⟩
    refine ⟨s.image σ.cycleOrbit, Finset.image_subset_image (Finset.subset_univ s), ?_⟩
    have hbi : (s.image σ.cycleOrbit).biUnion id = s := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦
          mem_of_sameCycle_of_invariant hinv hx (mem_cycleOrbit_iff.mp hz),
        fun hz ↦ ⟨σ.cycleOrbit z, ⟨z, hz, rfl⟩, self_mem_cycleOrbit σ z⟩⟩
    have hcard_bi :=
      Finset.card_biUnion (hdisj _ (Finset.image_subset_image (Finset.subset_univ s)))
    simpa only [id_eq, hbi, hcard] using hcard_bi.symm
  · rintro ⟨C, hC, hsum⟩
    have hcard_bi : (C.biUnion id).card = k := by
      simpa only [id_eq, hsum] using Finset.card_biUnion (hdisj C hC)
    refine ⟨C.biUnion id, hcard_bi, fun x hx ↦ ?_⟩
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    rcases Finset.mem_image.mp (hC hc) with ⟨y, -, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨σ.cycleOrbit y, hc,
      mem_cycleOrbit_iff.mpr (sameCycle_apply_right.mpr (mem_cycleOrbit_iff.mp hxc))⟩

end HasInvariantCard

section InvariantSetProb

/-- The probability $i(n, k)$ that a uniformly random permutation $\sigma \in \mathfrak{S}_n$
admits a $\sigma$-invariant subset of cardinality $k$. -/
noncomputable def invariantSetProb (n k : ℕ) : ℝ :=
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | σ.HasInvariantCard k}

/-- Definitional unfolding of `Equiv.Perm.invariantSetProb`. -/
theorem invariantSetProb_def (n k : ℕ) :
    invariantSetProb n k =
      (let _ : MeasurableSpace (Perm (Fin n)) := ⊤
      (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | σ.HasInvariantCard k}) := by
  rfl

/-- For any measurable space structure on `Perm (Fin n)` with measurable singletons, the real
mass of `{σ | σ.HasInvariantCard k}` under `uniformMeasure (Fin n)` equals
`invariantSetProb n k`. -/
theorem uniformMeasure_real_hasInvariantCard (n k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | σ.HasInvariantCard k} =
      invariantSetProb n k := by
  classical
  rw [invariantSetProb_def, uniformMeasure_real_setOf]
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  rw [uniformMeasure_real_setOf]

/-- The invariant-set probability $i(n, k)$ is nonnegative. -/
theorem invariantSetProb_nonneg (n k : ℕ) : 0 ≤ invariantSetProb n k := by
  rw [invariantSetProb_def]
  exact MeasureTheory.measureReal_nonneg

/-- The invariant-set probability $i(n, k)$ is at most $1$. -/
theorem invariantSetProb_le_one (n k : ℕ) : invariantSetProb n k ≤ 1 := by
  rw [invariantSetProb_def]
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  calc
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | σ.HasInvariantCard k}
      ≤ (uniformMeasure (Fin n)).real _root_.Set.univ :=
        MeasureTheory.measureReal_mono (_root_.Set.subset_univ _)
    _ = 1 := MeasureTheory.probReal_univ

/-- Every permutation fixes the empty set, so $i(n, 0) = 1$. -/
@[simp]
theorem invariantSetProb_zero (n : ℕ) : invariantSetProb n 0 = 1 := by
  rw [invariantSetProb_def]
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have hset : {σ : Perm (Fin n) | σ.HasInvariantCard 0} = _root_.Set.univ := by
    ext σ; simp
  rw [hset, MeasureTheory.probReal_univ]

/-- Every permutation in $\mathfrak{S}_n$ fixes the full set, so $i(n, n) = 1$. -/
@[simp]
theorem invariantSetProb_self (n : ℕ) : invariantSetProb n n = 1 := by
  rw [invariantSetProb_def]
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have hset : {σ : Perm (Fin n) | σ.HasInvariantCard n} = _root_.Set.univ := by
    ext σ; simpa [Fintype.card_fin] using hasInvariantCard_card σ
  rw [hset, MeasureTheory.probReal_univ]

/-- For $n < k$, no permutation in $\mathfrak{S}_n$ fixes a $k$-set, so $i(n, k) = 0$. -/
theorem invariantSetProb_eq_zero_of_lt {n k : ℕ} (hk : n < k) : invariantSetProb n k = 0 := by
  rw [invariantSetProb_def]
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have hset : {σ : Perm (Fin n) | σ.HasInvariantCard k} = ∅ := by
    ext σ
    simp [not_hasInvariantCard_of_lt (σ := σ) (by simpa [Fintype.card_fin] using hk)]
  rw [hset, MeasureTheory.measureReal_empty]

/-- Complement symmetry: $i(n, n - k) = i(n, k)$ for all $k \le n$. -/
theorem invariantSetProb_sub {n k : ℕ} (hk : k ≤ n) :
    invariantSetProb n (n - k) = invariantSetProb n k := by
  rw [invariantSetProb_def, invariantSetProb_def]
  dsimp only
  congr 1
  ext σ
  simpa [Fintype.card_fin] using hasInvariantCard_compl_iff (σ := σ) (by simpa using hk)

/-- Exact formula for $k = 1$: $i(n, 1) = 1 - d_n / n!$, where $d_n$ is the $n$-th derangement
number. -/
theorem invariantSetProb_one (n : ℕ) :
    invariantSetProb n 1 = 1 - (numDerangements n : ℝ) / (n.factorial : ℝ) := by
  rw [invariantSetProb_def]
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have hset : {σ : Perm (Fin n) | σ.HasInvariantCard 1} = (derangements (Fin n))ᶜ := by
    ext σ
    simp [hasInvariantCard_one_iff, mem_derangements_iff_fixedPointCount_eq_zero,
      Nat.pos_iff_ne_zero]
  rw [hset, MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    uniformMeasure_real_derangements, Fintype.card_fin]

/-- As $n \to \infty$, $i(n, 0) \to 1$. -/
theorem tendsto_invariantSetProb_zero :
    Tendsto (fun n ↦ invariantSetProb n 0) atTop (𝓝 1) := by
  simp

/-- As $n \to \infty$, $i(n, 1) \to 1 - e^{-1}$. -/
theorem tendsto_invariantSetProb_one :
    Tendsto (fun n ↦ invariantSetProb n 1) atTop (𝓝 (1 - Real.exp (-1))) := by
  have hexp :
      HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-1)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  have hder :
      Tendsto (fun n : ℕ ↦ (numDerangements n : ℝ) / (n.factorial : ℝ))
        atTop (𝓝 (Real.exp (-1))) := by
    have hEq :
        (fun n : ℕ ↦ (numDerangements n : ℝ) / (n.factorial : ℝ)) =
          fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
      funext n
      rw [Nat.numDerangements_eq_factorial_mul_altSum_real,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    rw [hEq]
    exact hexp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hEq' :
      (fun n ↦ invariantSetProb n 1) =
        fun n ↦ 1 - (numDerangements n : ℝ) / (n.factorial : ℝ) := by
    funext n; exact invariantSetProb_one n
  rw [hEq']
  exact tendsto_const_nhds.sub hder

/-! ### Exact combinatorics and asymptotic limit for $k = 2$ -/

private def NoSmallCycles {α : Type*} (σ : Perm α) : Prop :=
  ∀ x : α, σ x ≠ x ∧ σ (σ x) ≠ x

private lemma noSmallCycles_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    NoSmallCycles σ ↔ σ.fixedPointCount = 0 ∧ ∀ x : α, σ.cycleLength x ≠ 2 := by
  constructor
  · intro h
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [← mem_derangements_iff_fixedPointCount_eq_zero, mem_derangements]
      exact fun x ↦ (h x).1
    · exact (h x).2 (by simpa [pow_two, mul_apply] using ((cycleLength_eq_iff (by omega)).mp hx).1)
  · rintro ⟨hfix, h2⟩ x
    have hx : σ x ≠ x :=
      mem_derangements.mp (mem_derangements_iff_fixedPointCount_eq_zero.mpr hfix) x
    refine ⟨hx, fun hxx ↦ h2 x ((cycleLength_eq_iff (by omega)).mpr ⟨?_, fun m hm1 hm2 ↦ ?_⟩)⟩
    · simp [pow_two, mul_apply, hxx]
    · have hm : m = 1 := by omega
      subst hm; simpa using hx

private lemma noSmallCycles_congr {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    NoSmallCycles (e.permCongr σ) ↔ NoSmallCycles σ := by
  constructor
  · intro h x
    exact ⟨fun hx ↦ (h (e x)).1 (by simp [Equiv.permCongr_apply, hx]),
      fun hxx ↦ (h (e x)).2 (by simp [Equiv.permCongr_apply, hxx])⟩
  · intro h y
    exact ⟨fun hy ↦ (h (e.symm y)).1 (e.injective (by simpa [Equiv.permCongr_apply] using hy)),
      fun hyy ↦ (h (e.symm y)).2 (e.injective (by simpa [Equiv.permCongr_apply] using hyy))⟩

private noncomputable def noSmallCyclesCount (n : ℕ) : ℕ :=
  Nat.card {σ : Perm (Fin n) // NoSmallCycles σ}

private lemma natCard_subtype_noSmallCycles_eq {α : Type*} [Fintype α] {n : ℕ}
    (hcard : Fintype.card α = n) :
    Nat.card {σ : Perm α // NoSmallCycles σ} = noSmallCyclesCount n := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  exact Nat.card_congr (Equiv.subtypeEquiv e.permCongr (fun σ ↦ (noSmallCycles_congr e σ).symm))

private lemma noSmallCyclesCount_zero : noSmallCyclesCount 0 = 1 := by
  classical
  rw [noSmallCyclesCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : Finset.univ.filter (fun σ : Perm (Fin 0) ↦ NoSmallCycles σ) = Finset.univ := by
    ext σ; simp [NoSmallCycles]
  rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl

private lemma noSmallCyclesCount_one : noSmallCyclesCount 1 = 0 := by
  classical
  rw [noSmallCyclesCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro σ _ h; exact (h 0).1 (Subsingleton.elim _ _)

private lemma noSmallCyclesCount_two : noSmallCyclesCount 2 = 0 := by
  classical
  rw [noSmallCyclesCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro σ _ h
  have h0 : σ 0 ≠ 0 := (h 0).1
  have h1 : σ 0 = 1 := by omega
  have h1' : σ 1 ≠ 1 := (h 1).1
  have h2 : σ 1 = 0 := by omega
  exact (h 0).2 (by rw [h1, h2])

private lemma card_fixedPoint_one_noTwoCycles (m : ℕ) :
    Nat.card {σ : Perm (Fin (m + 1)) // σ.fixedPointCount = 1 ∧ ∀ x, σ.cycleLength x ≠ 2} =
      (m + 1) * noSmallCyclesCount m := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart :
      Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦
        σ.fixedPointCount = 1 ∧ ∀ x, σ.cycleLength x ≠ 2) =
      Finset.univ.biUnion (fun x : Fin (m + 1) ↦
        Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦
          σ.fixedPointFinset = {x} ∧ ∀ y, σ.cycleLength y ≠ 2)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hfix, h2⟩
      rw [fixedPointCount_def] at hfix
      rcases Finset.card_eq_one.mp hfix with ⟨x, hx⟩
      exact ⟨x, hx, h2⟩
    · rintro ⟨x, hx, h2⟩
      exact ⟨by rw [fixedPointCount_def, hx, Finset.card_singleton], h2⟩
  have hdisj :
      ((Finset.univ : Finset (Fin (m + 1))) : _root_.Set (Fin (m + 1))).PairwiseDisjoint
        (fun x ↦ Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦
          σ.fixedPointFinset = {x} ∧ ∀ y, σ.cycleLength y ≠ 2)) := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro σ hσx hσy
    exact hxy (Finset.singleton_injective
      ((Finset.mem_filter.mp hσx).2.1.symm.trans (Finset.mem_filter.mp hσy).2.1))
  rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ x : Fin (m + 1),
      #(Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦
        σ.fixedPointFinset = {x} ∧ ∀ y, σ.cycleLength y ≠ 2)) = noSmallCyclesCount m := by
    intro x
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    let e := fixedPointFinsetEquivDerangements ({x} : Finset (Fin (m + 1)))
    have hcardSub : Fintype.card {y : Fin (m + 1) // y ∉ ({x} : Finset (Fin (m + 1)))} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, Fintype.card_fin]
      omega
    rw [← natCard_subtype_noSmallCycles_eq hcardSub]
    refine Nat.card_congr
      { toFun := fun ⟨σ, hσ1, hσ2⟩ ↦ ⟨(e ⟨σ, hσ1⟩ : Perm _), fun y ↦ ?_⟩
        invFun := fun ⟨τ, hτ⟩ ↦
          ⟨(e.symm ⟨τ, mem_derangements.mpr (fun y ↦ (hτ y).1)⟩ : Perm _),
            (e.symm ⟨τ, mem_derangements.mpr (fun y ↦ (hτ y).1)⟩).2, ?_⟩
        left_inv := fun ⟨σ, hσ1, hσ2⟩ ↦ by
          apply Subtype.ext
          change ((e.symm (e ⟨σ, hσ1⟩) :
            {τ : Perm (Fin (m + 1)) // τ.fixedPointFinset = {x}}) : Perm _) = σ
          simp
        right_inv := fun ⟨τ, hτ⟩ ↦ by
          apply Subtype.ext
          change ((e (e.symm ⟨τ, mem_derangements.mpr (fun y ↦ (hτ y).1)⟩) :
            derangements _) : Perm _) = τ
          simp }
    · refine ⟨mem_derangements.mp (e ⟨σ, hσ1⟩).2 y, fun hyy ↦ ?_⟩
      have hσy : σ y.1 ≠ y.1 := fun heq ↦ by
        have hm : y.1 ∈ σ.fixedPointFinset := mem_fixedPointFinset_iff.mpr heq
        rw [hσ1] at hm
        exact y.2 hm
      have hσ2y : σ (σ y.1) = y.1 := by
        have h1 : (((e ⟨σ, hσ1⟩).1 ((e ⟨σ, hσ1⟩).1 y)) : Fin (m + 1)) = σ (σ y.1) := by
          rw [fixedPointFinsetEquivDerangements_apply_coe,
            fixedPointFinsetEquivDerangements_apply_coe]
        exact h1.symm.trans (congrArg Subtype.val hyy)
      exact hσ2 y.1 ((cycleLength_eq_iff (by omega)).mpr ⟨by simp [pow_two, mul_apply, hσ2y],
        fun k hk1 hk2 ↦ by
          have hk : k = 1 := by omega
          rw [hk, pow_one]
          exact hσy⟩)
    · intro y hy2
      let σ0 : Perm (Fin (m + 1)) :=
        (e.symm ⟨τ, mem_derangements.mpr (fun z ↦ (hτ z).1)⟩).1
      by_cases hy : y ∈ ({x} : Finset (Fin (m + 1)))
      · have hfix : σ0 y = y := fixedPointFinsetEquivDerangements_symm_apply_of_mem _ _ hy
        have hlen : σ0.cycleLength y = 1 := (cycleLength_eq_one_iff σ0 y).mpr hfix
        change σ0.cycleLength y = 2 at hy2
        omega
      · have h2 : σ0 (σ0 y) = y := by
          simpa [pow_two, mul_apply] using ((cycleLength_eq_iff (by omega)).mp hy2).1
        have h1 : σ0 y = (τ ⟨y, hy⟩ : Fin (m + 1)) :=
          fixedPointFinsetEquivDerangements_symm_apply_of_notMem _ _ hy
        have h2' : σ0 (σ0 y) = (τ (τ ⟨y, hy⟩) : Fin (m + 1)) := by
          rw [h1]; exact fixedPointFinsetEquivDerangements_symm_apply_of_notMem _ _ (τ ⟨y, hy⟩).2
        exact (hτ ⟨y, hy⟩).2 (Subtype.ext (h2'.symm.trans h2))
  simp [hterm]

private lemma one_sub_invariantSetProb_two_succ (m : ℕ) :
    1 - invariantSetProb (m + 1) 2 =
      (noSmallCyclesCount (m + 1) : ℝ) / ((m + 1).factorial : ℝ) +
        (noSmallCyclesCount m : ℝ) / (m.factorial : ℝ) := by
  classical
  rw [invariantSetProb_def]
  let _ : MeasurableSpace (Perm (Fin (m + 1))) := ⊤
  rw [← MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hcompl :
      ({σ : Perm (Fin (m + 1)) | σ.HasInvariantCard 2})ᶜ =
        {σ : Perm (Fin (m + 1)) | ¬ σ.HasInvariantCard 2} := rfl
  rw [hcompl, uniformMeasure_real_setOf, Fintype.card_fin]
  have hsplit :
      Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦ ¬ σ.HasInvariantCard 2) =
        Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦ NoSmallCycles σ) ∪
        Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦
          σ.fixedPointCount = 1 ∧ ∀ x, σ.cycleLength x ≠ 2) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      hasInvariantCard_two_iff, not_or, not_le, not_exists, noSmallCycles_iff]
    constructor
    · rintro ⟨hlt, h2⟩
      rcases Nat.eq_zero_or_pos σ.fixedPointCount with hz | hp
      · exact Or.inl ⟨hz, h2⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h0, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
  have hdisj :
      _root_.Disjoint
        (Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦ NoSmallCycles σ))
        (Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦
          σ.fixedPointCount = 1 ∧ ∀ x, σ.cycleLength x ≠ 2)) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have h0 := (noSmallCycles_iff σ).mp (Finset.mem_filter.mp h1).2
    have h1' := (Finset.mem_filter.mp h2).2.1
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hA : #(Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦ NoSmallCycles σ)) =
      noSmallCyclesCount (m + 1) := by
    rw [noSmallCyclesCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : #(Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦
        σ.fixedPointCount = 1 ∧ ∀ x, σ.cycleLength x ≠ 2)) =
      (m + 1) * noSmallCyclesCount m := by
    rw [← card_fixedPoint_one_noTwoCycles m, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hA, hB, Nat.cast_add, Nat.cast_mul, add_div, Nat.factorial_succ, Nat.cast_mul]
  exact congrArg (_ + ·) (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))

private lemma card_noSmallCycles_ge_four (m : ℕ) :
    Nat.card {σ : Perm (Fin (m + 3)) // NoSmallCycles σ ∧ σ (σ (σ 0)) ≠ 0} =
      (m + 2) * noSmallCyclesCount (m + 2) := by
  let S := {z : Fin (m + 3) // z ≠ 0}
  have hcardS : Fintype.card S = m + 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
  have hcardProd :
      Nat.card (S × {τ : Perm S // NoSmallCycles τ}) = (m + 2) * noSmallCyclesCount (m + 2) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, hcardS, natCard_subtype_noSmallCycles_eq hcardS]
  rw [← hcardProd]
  refine Nat.card_congr
    { toFun := fun ⟨σ, hσ, h3⟩ ↦
        let y : S := ⟨σ 0, (hσ 0).1⟩
        let σ' : Perm (Fin (m + 3)) := Equiv.swap (0 : Fin (m + 3)) y.1 * σ
        have hσ'0 : σ' 0 = 0 := by simp [σ', y, mul_apply]
        have hmem : ∀ z : Fin (m + 3), σ' z ≠ 0 ↔ z ≠ 0 := fun z ↦
          ⟨fun h0 hz ↦ h0 (hz ▸ hσ'0),
            fun hz h0 ↦ hz (σ'.injective (h0.trans hσ'0.symm))⟩
        let τ : Perm S := Equiv.Perm.subtypePerm σ' hmem
        have hτ : NoSmallCycles τ := by
          intro z
          have hval : ∀ w : S, (τ w : Fin (m + 3)) = if σ w.1 = 0 then σ 0 else σ w.1 := by
            intro w
            change Equiv.swap (0 : Fin (m + 3)) (σ 0) (σ w.1) = _
            by_cases hw : σ w.1 = 0
            · simp [hw]
            · have hw' : σ w.1 ≠ σ 0 := fun h ↦ w.2 (σ.injective h)
              simp [hw, Equiv.swap_apply_of_ne_of_ne hw hw']
          constructor
          · intro hz
            have hzeq := congrArg Subtype.val hz
            rw [hval z] at hzeq
            split_ifs at hzeq with h0
            · exact (hσ 0).2 (by rw [hzeq, h0])
            · exact (hσ z.1).1 hzeq
          · intro hzz
            have hzeq := congrArg Subtype.val hzz
            rw [hval (τ z), hval z] at hzeq
            split_ifs at hzeq with h0 h1 h2
            · exact (hσ 0).2 h1
            · exact h3 (by rw [hzeq, h0])
            · exact h3 (by rw [hzeq, h2])
            · exact (hσ z.1).2 hzeq
        (y, ⟨τ, hτ⟩)
      invFun := fun ⟨y, ⟨τ, hτ⟩⟩ ↦
        let σ : Perm (Fin (m + 3)) := Equiv.swap (0 : Fin (m + 3)) y.1 * ofSubtype τ
        have hσ0 : σ 0 = y.1 := by
          simp [σ, mul_apply, ofSubtype_apply_of_not_mem τ (show ¬ (0 : Fin (m + 3)) ≠ 0 by simp)]
        have hσz : ∀ z : S, σ z.1 = if τ z = y then 0 else (τ z : Fin (m + 3)) := by
          intro z
          change Equiv.swap (0 : Fin (m + 3)) y.1 (ofSubtype τ z.1) = _
          rw [ofSubtype_apply_of_mem τ z.2]
          by_cases hty : τ z = y
          · simp [hty]
          · simp [hty, Equiv.swap_apply_of_ne_of_ne (τ z).2 (fun h ↦ hty (Subtype.ext h))]
        have hσ : NoSmallCycles σ := by
          intro x
          by_cases hx0 : x = 0
          · subst hx0
            refine ⟨by rw [hσ0]; exact y.2, ?_⟩
            rw [hσ0, hσz y, ite_eq_right_iff.mpr (fun h ↦ ((hτ y).1 h).elim)]
            exact (τ y).2
          · let z : S := ⟨x, hx0⟩
            have h1 : σ z.1 ≠ z.1 := by
              rw [hσz z]; split_ifs with hty
              · exact z.2.symm
              · exact fun h ↦ (hτ z).1 (Subtype.ext h)
            refine ⟨h1, ?_⟩
            rw [hσz z]
            split_ifs with hty
            · rw [hσ0]; exact fun hyz ↦ (hτ z).1 (hty.trans (Subtype.ext hyz))
            · rw [hσz (τ z)]
              split_ifs with htty
              · exact z.2.symm
              · exact fun h ↦ (hτ z).2 (Subtype.ext h)
        have h3 : σ (σ (σ 0)) ≠ 0 := by
          rw [hσ0, hσz y, ite_eq_right_iff.mpr (fun h ↦ ((hτ y).1 h).elim),
            hσz (τ y), ite_eq_right_iff.mpr (fun h ↦ ((hτ y).2 h).elim)]
          exact (τ (τ y)).2
        ⟨σ, hσ, h3⟩
      left_inv := fun ⟨σ, hσ, h3⟩ ↦ by
        apply Subtype.ext
        apply Equiv.Perm.ext
        intro x
        dsimp only
        by_cases hx : x = 0
        · subst hx; simp [mul_apply, ofSubtype_apply_of_not_mem]
        · rw [mul_apply, ofSubtype_apply_of_mem (p := fun z : Fin (m + 3) ↦ z ≠ 0) _ hx]
          simp [mul_apply]
      right_inv := fun ⟨y, ⟨τ, hτ⟩⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext; simp [mul_apply, ofSubtype_apply_of_not_mem]
        · apply Subtype.ext
          apply Equiv.Perm.ext
          intro z
          apply Subtype.ext
          change (Equiv.swap (0 : Fin (m + 3))
            ((Equiv.swap (0 : Fin (m + 3)) y.1 * ofSubtype τ) 0) *
            (Equiv.swap (0 : Fin (m + 3)) y.1 * ofSubtype τ)) z.1 = (τ z : Fin (m + 3))
          have h0 : (Equiv.swap (0 : Fin (m + 3)) y.1 * ofSubtype τ) 0 = y.1 := by
            simp [mul_apply, ofSubtype_apply_of_not_mem]
          rw [h0, ← mul_assoc, Equiv.swap_mul_self, one_mul, ofSubtype_apply_of_mem τ z.2] }

private lemma card_noSmallCycles_eq_three (m : ℕ) :
    Nat.card {σ : Perm (Fin (m + 3)) // NoSmallCycles σ ∧ σ (σ (σ 0)) = 0} =
      (m + 2) * (m + 1) * noSmallCyclesCount m := by
  classical
  let P := {p : Fin (m + 3) × Fin (m + 3) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1}
  let Rest (p : P) := {z : Fin (m + 3) // z ≠ 0 ∧ z ≠ p.1.1 ∧ z ≠ p.1.2}
  have hcardRest : ∀ p : P, Fintype.card (Rest p) = m := by
    intro p
    let s : Finset (Fin (m + 3)) := {0, p.1.1, p.1.2}
    have hs : s.card = 3 := by
      have h1 : (0 : Fin (m + 3)) ∉ ({p.1.1, p.1.2} : Finset (Fin (m + 3))) := by
        simp [p.2.1.symm, p.2.2.1.symm]
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair p.2.2.2.symm]
    have hEq : Rest p ≃ {z : Fin (m + 3) // z ∉ s} :=
      Equiv.subtypeEquivRight fun z ↦ by simp [s, not_or]
    rw [Fintype.card_congr hEq, Fintype.card_subtype_compl, Fintype.card_coe, hs, Fintype.card_fin]
    omega
  have hcardP : Fintype.card P = (m + 2) * (m + 1) := by
    let e : P ≃ (a : {x : Fin (m + 3) // x ≠ 0}) × {b : Fin (m + 3) // b ≠ 0 ∧ b ≠ a.1} :=
      { toFun := fun ⟨⟨a, b⟩, ha, hb, hba⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb, hba⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨b, hb, hba⟩⟩ ↦ ⟨⟨a, b⟩, ha, hb, hba⟩
        left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hinner : ∀ a : {x : Fin (m + 3) // x ≠ 0},
        Fintype.card {b : Fin (m + 3) // b ≠ 0 ∧ b ≠ a.1} = m + 1 := by
      intro a
      let s : Finset (Fin (m + 3)) := {0, a.1}
      have hs : s.card = 2 := Finset.card_pair a.2.symm
      have hEq : {b : Fin (m + 3) // b ≠ 0 ∧ b ≠ a.1} ≃ {b : Fin (m + 3) // b ∉ s} :=
        Equiv.subtypeEquivRight fun b ↦ by simp [s, not_or]
      rw [Fintype.card_congr hEq, Fintype.card_subtype_compl, Fintype.card_coe, hs,
        Fintype.card_fin]
      omega
    have houter : Fintype.card {x : Fin (m + 3) // x ≠ 0} = m + 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
    simp [hinner, houter]
  have hcardSigma :
      Nat.card ((p : P) × {τ : Perm (Rest p) // NoSmallCycles τ}) =
        (m + 2) * (m + 1) * noSmallCyclesCount m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hterm : ∀ p : P, Fintype.card {τ : Perm (Rest p) // NoSmallCycles τ} =
        noSmallCyclesCount m := fun p ↦ by
      rw [← Nat.card_eq_fintype_card, natCard_subtype_noSmallCycles_eq (hcardRest p)]
    simp [hterm, hcardP]
  rw [← hcardSigma]
  refine Nat.card_congr
    { toFun := fun ⟨σ, hσ, h3⟩ ↦
        let p : P := ⟨(σ 0, σ (σ 0)), (hσ 0).1, (hσ 0).2, (hσ (σ 0)).1⟩
        have hmem : ∀ z : Fin (m + 3),
            (σ z ≠ 0 ∧ σ z ≠ p.1.1 ∧ σ z ≠ p.1.2) ↔ (z ≠ 0 ∧ z ≠ p.1.1 ∧ z ≠ p.1.2) := by
          intro z
          exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨fun h ↦ h1 (by rw [h]),
              fun h ↦ h2 (by rw [h]), fun h ↦ h0 (by rw [h]; exact h3)⟩,
            fun ⟨h0, h1, h2⟩ ↦ ⟨fun h ↦ h2 (σ.injective (h.trans h3.symm)),
              fun h ↦ h0 (σ.injective h), fun h ↦ h1 (σ.injective h)⟩⟩
        let τ : Perm (Rest p) := Equiv.Perm.subtypePerm σ hmem
        ⟨p, ⟨τ, fun z ↦ ⟨fun h ↦ (hσ z.1).1 (congrArg Subtype.val h),
          fun h ↦ (hσ z.1).2 (congrArg Subtype.val h)⟩⟩⟩
      invFun := fun ⟨p, ⟨τ, hτ⟩⟩ ↦
        let c3 : Perm (Fin (m + 3)) :=
          Equiv.swap (0 : Fin (m + 3)) p.1.1 * Equiv.swap p.1.1 p.1.2
        let σ : Perm (Fin (m + 3)) := c3 * ofSubtype τ
        have hc0 : c3 0 = p.1.1 := by
          simp [c3, mul_apply, Equiv.swap_apply_of_ne_of_ne p.2.1.symm p.2.2.1.symm]
        have hca : c3 p.1.1 = p.1.2 := by
          simp [c3, mul_apply, Equiv.swap_apply_of_ne_of_ne p.2.2.1 p.2.2.2]
        have hcb : c3 p.1.2 = 0 := by simp [c3, mul_apply]
        have hcz : ∀ z : Fin (m + 3), z ≠ 0 ∧ z ≠ p.1.1 ∧ z ≠ p.1.2 → c3 z = z := by
          rintro z ⟨h0, h1, h2⟩
          simp [c3, mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne h0 h1]
        have hσ0 : σ 0 = p.1.1 := by
          rw [mul_apply, ofSubtype_apply_of_not_mem _ (by simp), hc0]
        have hσa : σ p.1.1 = p.1.2 := by
          rw [mul_apply, ofSubtype_apply_of_not_mem _ (by simp), hca]
        have hσb : σ p.1.2 = 0 := by
          rw [mul_apply, ofSubtype_apply_of_not_mem _ (by simp), hcb]
        have hσz : ∀ z : Rest p, σ z.1 = (τ z : Fin (m + 3)) := fun z ↦ by
          rw [mul_apply, ofSubtype_apply_of_mem τ z.2, hcz _ (τ z).2]
        have hσ : NoSmallCycles σ := by
          intro x
          by_cases hx0 : x = 0
          · subst hx0; rw [hσ0, hσa]; exact ⟨p.2.1, p.2.2.1⟩
          · by_cases hxa : x = p.1.1
            · subst hxa; rw [hσa, hσb]; exact ⟨p.2.2.2, p.2.1.symm⟩
            · by_cases hxb : x = p.1.2
              · subst hxb; rw [hσb, hσ0]; exact ⟨p.2.2.1.symm, p.2.2.2.symm⟩
              · let z : Rest p := ⟨x, hx0, hxa, hxb⟩
                exact ⟨fun h ↦ (hτ z).1 (Subtype.ext ((hσz z).symm.trans h)),
                  fun h ↦ (hτ z).2 (Subtype.ext (by rw [← hσz (τ z), ← hσz z]; exact h))⟩
        ⟨σ, hσ, by rw [hσ0, hσa, hσb]⟩
      left_inv := fun ⟨σ, hσ, h3⟩ ↦ by
        apply Subtype.ext
        apply Equiv.Perm.ext
        intro x
        dsimp only
        set a := σ 0
        set b := σ a
        have ha : a ≠ 0 := (hσ 0).1
        have hb : b ≠ 0 := (hσ 0).2
        have hba : b ≠ a := (hσ a).1
        have hσb : σ b = 0 := h3
        by_cases hx0 : x = 0
        · subst hx0
          rw [mul_apply, ofSubtype_apply_of_not_mem (p := fun z : Fin (m + 3) ↦
            z ≠ 0 ∧ z ≠ a ∧ z ≠ b) _ (by simp)]
          change (Equiv.swap (0 : Fin (m + 3)) a * Equiv.swap a b) 0 = a
          simp [mul_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
        · by_cases hxa : x = a
          · subst hxa
            rw [mul_apply, ofSubtype_apply_of_not_mem (p := fun z : Fin (m + 3) ↦
              z ≠ 0 ∧ z ≠ a ∧ z ≠ b) _ (by simp)]
            change (Equiv.swap (0 : Fin (m + 3)) a * Equiv.swap a b) a = b
            simp [mul_apply, Equiv.swap_apply_of_ne_of_ne hb hba]
          · by_cases hxb : x = b
            · subst hxb
              rw [mul_apply, ofSubtype_apply_of_not_mem (p := fun z : Fin (m + 3) ↦
                z ≠ 0 ∧ z ≠ a ∧ z ≠ b) _ (by simp)]
              change (Equiv.swap (0 : Fin (m + 3)) a * Equiv.swap a b) b = σ b
              simp [mul_apply, hσb]
            · rw [mul_apply, ofSubtype_apply_of_mem (p := fun z : Fin (m + 3) ↦
                z ≠ 0 ∧ z ≠ a ∧ z ≠ b) _ ⟨hx0, hxa, hxb⟩]
              have hσx0 : σ x ≠ 0 := fun h ↦ hxb (σ.injective (h.trans hσb.symm))
              have hσxa : σ x ≠ a := fun h ↦ hx0 (σ.injective h)
              have hσxb : σ x ≠ b := fun h ↦ hxa (σ.injective h)
              change (Equiv.swap (0 : Fin (m + 3)) a * Equiv.swap a b) (σ x) = σ x
              simp [mul_apply, Equiv.swap_apply_of_ne_of_ne hσxa hσxb,
                Equiv.swap_apply_of_ne_of_ne hσx0 hσxa]
      right_inv := fun ⟨p, ⟨τ, hτ⟩⟩ ↦ by
        let c3 : Perm (Fin (m + 3)) :=
          Equiv.swap (0 : Fin (m + 3)) p.1.1 * Equiv.swap p.1.1 p.1.2
        have hσ0 : (c3 * ofSubtype τ) 0 = p.1.1 := by
          rw [mul_apply, ofSubtype_apply_of_not_mem _ (by simp)]
          simp [c3, mul_apply, Equiv.swap_apply_of_ne_of_ne p.2.1.symm p.2.2.1.symm]
        have hσa : (c3 * ofSubtype τ) p.1.1 = p.1.2 := by
          rw [mul_apply, ofSubtype_apply_of_not_mem _ (by simp)]
          simp [c3, mul_apply, Equiv.swap_apply_of_ne_of_ne p.2.2.1 p.2.2.2]
        have hp : (⟨((c3 * ofSubtype τ) 0, (c3 * ofSubtype τ) ((c3 * ofSubtype τ) 0)),
            by rw [hσ0]; exact p.2.1, by rw [hσ0, hσa]; exact p.2.2.1,
            by rw [hσ0, hσa]; exact p.2.2.2⟩ : P) = p := by
          apply Subtype.ext; ext <;> simp [hσ0, hσa]
        have hcz : ∀ w : Fin (m + 3), w ≠ 0 ∧ w ≠ p.1.1 ∧ w ≠ p.1.2 → c3 w = w := by
          rintro w ⟨h0, h1, h2⟩
          simp [c3, mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne h0 h1]
        have hheq : ∀ (q : P) (hq : q = p) (x : {t : Perm (Rest q) // NoSmallCycles t}),
            (∀ z : Rest p, ∀ w : Rest q, z.1 = w.1 → (x.1 w : Fin (m + 3)) = (τ z : Fin (m + 3))) →
            HEq x (⟨τ, hτ⟩ : {t : Perm (Rest p) // NoSmallCycles t}) := by
          rintro _ rfl x hx
          exact heq_of_eq (Subtype.ext (Equiv.Perm.ext fun z ↦ Subtype.ext (hx z z rfl)))
        refine Sigma.ext hp (hheq _ hp _ fun z w hzw ↦ ?_)
        change (c3 * ofSubtype τ) w.1 = (τ z : Fin (m + 3))
        rw [← hzw, mul_apply, ofSubtype_apply_of_mem τ z.2, hcz _ (τ z).2] }

private lemma noSmallCyclesCount_rec (m : ℕ) :
    noSmallCyclesCount (m + 3) =
      (m + 2) * noSmallCyclesCount (m + 2) + (m + 2) * (m + 1) * noSmallCyclesCount m := by
  have heq :
      {σ : Perm (Fin (m + 3)) // NoSmallCycles σ} ≃
        {σ : Perm (Fin (m + 3)) // NoSmallCycles σ ∧ σ (σ (σ 0)) ≠ 0} ⊕
        {σ : Perm (Fin (m + 3)) // NoSmallCycles σ ∧ σ (σ (σ 0)) = 0} :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        if h : σ (σ (σ 0)) = 0 then Sum.inr ⟨σ, hσ, h⟩ else Sum.inl ⟨σ, hσ, h⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨σ, hσ, _⟩ => ⟨σ, hσ⟩
        | Sum.inr ⟨σ, hσ, _⟩ => ⟨σ, hσ⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩ <;> simp [h] }
  rw [noSmallCyclesCount, Nat.card_congr heq, Nat.card_sum,
    card_noSmallCycles_ge_four, card_noSmallCycles_eq_three]

private noncomputable def expNegOneTerm (a : ℕ) : ℝ :=
  (-1 : ℝ) ^ a / (a.factorial : ℝ)

private noncomputable def expNegHalfEvenTerm (k : ℕ) : ℝ :=
  if Even k then (-1 / 2 : ℝ) ^ (k / 2) / ((k / 2).factorial : ℝ) else 0

private noncomputable def noSmallCyclesCoeff (j : ℕ) : ℝ :=
  ∑ x ∈ Finset.antidiagonal j, expNegOneTerm x.1 * expNegHalfEvenTerm x.2

private lemma mul_expNegOneTerm_succ (a : ℕ) :
    ((a + 1 : ℕ) : ℝ) * expNegOneTerm (a + 1) = -expNegOneTerm a := by
  simp only [expNegOneTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
  field_simp [ha]

private lemma mul_expNegHalfEvenTerm_add_two (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * expNegHalfEvenTerm (k + 2) = -expNegHalfEvenTerm k := by
  simp only [expNegHalfEvenTerm]
  have heven : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
  by_cases hk : Even k
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (heven.mpr hk)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
    rcases hk with ⟨b, rfl⟩
    have h1 : (b + b + 2) / 2 = b + 1 := by omega
    have h2 : (b + b) / 2 = b := by omega
    rw [h1, h2, pow_succ, Nat.factorial_succ]
    push_cast
    have hb : ((b : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hb]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk (heven.mp h)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
    ring

private lemma mul_noSmallCyclesCoeff_add_two (j : ℕ) :
    ((j + 2 : ℕ) : ℝ) * noSmallCyclesCoeff (j + 2) =
      -noSmallCyclesCoeff (j + 1) - noSmallCyclesCoeff j := by
  rw [noSmallCyclesCoeff, Finset.mul_sum]
  have hsplit :
      ∑ x ∈ Finset.antidiagonal (j + 2),
        ((j + 2 : ℕ) : ℝ) * (expNegOneTerm x.1 * expNegHalfEvenTerm x.2) =
      (∑ x ∈ Finset.antidiagonal (j + 2),
        ((x.1 : ℝ) * expNegOneTerm x.1) * expNegHalfEvenTerm x.2) +
      (∑ x ∈ Finset.antidiagonal (j + 2),
        expNegOneTerm x.1 * ((x.2 : ℝ) * expNegHalfEvenTerm x.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsumR : ((j + 2 : ℕ) : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by
      exact_mod_cast (Finset.mem_antidiagonal.mp hx).symm
    rw [hsumR]; ring
  rw [hsplit]
  have h1 :
      ∑ x ∈ Finset.antidiagonal (j + 2),
        ((x.1 : ℝ) * expNegOneTerm x.1) * expNegHalfEvenTerm x.2 =
      -noSmallCyclesCoeff (j + 1) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ ((a : ℝ) * expNegOneTerm a) * expNegHalfEvenTerm b),
      Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, noSmallCyclesCoeff,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ expNegOneTerm a * expNegHalfEvenTerm b),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Nat.succ_sub_succ, mul_expNegOneTerm_succ, neg_mul]
  have h2 :
      ∑ x ∈ Finset.antidiagonal (j + 2),
        expNegOneTerm x.1 * ((x.2 : ℝ) * expNegHalfEvenTerm x.2) =
      -noSmallCyclesCoeff j := by
    rw [← Finset.Nat.sum_antidiagonal_swap
      (f := fun x : ℕ × ℕ ↦
        expNegOneTerm x.1 * ((x.2 : ℝ) * expNegHalfEvenTerm x.2))]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun b a ↦ expNegOneTerm a * ((b : ℝ) * expNegHalfEvenTerm b)),
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hv1 : expNegHalfEvenTerm 1 = 0 := by simp [expNegHalfEvenTerm]
    have hcoeff :
        noSmallCyclesCoeff j =
          ∑ b ∈ Finset.range (j + 1), expNegOneTerm (j - b) * expNegHalfEvenTerm b := by
      rw [noSmallCyclesCoeff,
        ← Finset.Nat.sum_antidiagonal_swap
          (f := fun x : ℕ × ℕ ↦ expNegOneTerm x.1 * expNegHalfEvenTerm x.2)]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun b a ↦ expNegOneTerm a * expNegHalfEvenTerm b)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, hv1, hcoeff, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsub : j + 2 - (b + 1 + 1) = j - b := by omega
    rw [hsub, show b + 1 + 1 = b + 2 by omega, mul_expNegHalfEvenTerm_add_two, mul_neg]
  rw [h1, h2]; ring

private lemma noSmallCyclesCount_div_factorial_eq_sum (n : ℕ) :
    (noSmallCyclesCount n : ℝ) / (n.factorial : ℝ) =
      ∑ j ∈ Finset.range (n + 1), noSmallCyclesCoeff j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [noSmallCyclesCount_zero]
      simp [noSmallCyclesCoeff, expNegOneTerm, expNegHalfEvenTerm]
    | 1 =>
      rw [noSmallCyclesCount_one]
      simp [Finset.sum_range_succ, noSmallCyclesCoeff, Finset.Nat.antidiagonal_succ,
        expNegOneTerm, expNegHalfEvenTerm]
    | 2 =>
      rw [noSmallCyclesCount_two]
      have h2 := mul_noSmallCyclesCoeff_add_two 0
      simp only [zero_add, Nat.cast_ofNat] at h2
      have hc0 : noSmallCyclesCoeff 0 = 1 := by
        simp [noSmallCyclesCoeff, expNegOneTerm, expNegHalfEvenTerm]
      have hc1 : noSmallCyclesCoeff 1 = -1 := by
        simp [noSmallCyclesCoeff, Finset.Nat.antidiagonal_succ, expNegOneTerm,
          expNegHalfEvenTerm]
      have hc2 : noSmallCyclesCoeff 2 = 0 := by linarith
      simp [Finset.sum_range_succ, hc0, hc1, hc2]
    | m + 3 =>
      have hm2 := ih (m + 2) (by omega)
      have hm0 := ih m (by omega)
      have hrec := noSmallCyclesCount_rec m
      have hne : ((m + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hLHS :
          ((m + 3 : ℕ) : ℝ) * ((noSmallCyclesCount (m + 3) : ℝ) / ((m + 3).factorial : ℝ)) =
            ((m + 2 : ℕ) : ℝ) * ((noSmallCyclesCount (m + 2) : ℝ) / ((m + 2).factorial : ℝ)) +
              (noSmallCyclesCount m : ℝ) / (m.factorial : ℝ) := by
        have hf3 : ((m + 3).factorial : ℝ) = ((m + 3 : ℕ) : ℝ) * ((m + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (m + 2)
        have hf2 : ((m + 2).factorial : ℝ) =
            ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by
          exact_mod_cast (by rw [Nat.factorial_succ, Nat.factorial_succ] :
            (m + 2).factorial = (m + 2) * ((m + 1) * m.factorial))
        have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm2ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hf3, ← mul_div_assoc, mul_div_mul_left _ _ hne, hrec]
        push_cast
        rw [add_div, hf2]
        field_simp [hfm, hm2ne, hm1ne]
        push_cast
        ring
      have hRHS :
          ((m + 3 : ℕ) : ℝ) * (∑ j ∈ Finset.range (m + 4), noSmallCyclesCoeff j) =
            ((m + 2 : ℕ) : ℝ) * (∑ j ∈ Finset.range (m + 3), noSmallCyclesCoeff j) +
              (∑ j ∈ Finset.range (m + 1), noSmallCyclesCoeff j) := by
        have hc := mul_noSmallCyclesCoeff_add_two (m + 1)
        rw [Finset.sum_range_succ _ (m + 3), mul_add, hc,
          Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1)]
        push_cast
        ring
      apply mul_left_cancel₀ hne
      rw [hLHS, hm2, hm0, hRHS]

private lemma tendsto_noSmallCyclesCount_div_factorial :
    Tendsto (fun n : ℕ ↦ (noSmallCyclesCount n : ℝ) / (n.factorial : ℝ))
      atTop (𝓝 (Real.exp (-3 / 2))) := by
  have hu : HasSum expNegOneTerm (Real.exp (-1)) := by
    change HasSum (fun a : ℕ ↦ (-1 : ℝ) ^ a / (a.factorial : ℝ)) (Real.exp (-1))
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  have hu_norm : Summable (fun a : ℕ ↦ ‖expNegOneTerm a‖) := by
    have h : (fun a : ℕ ↦ ‖expNegOneTerm a‖) = fun a : ℕ ↦ (1 : ℝ) ^ a / (a.factorial : ℝ) := by
      funext a; simp [expNegOneTerm]
    rw [h]
    exact (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable
  have hv_base : HasSum (fun b : ℕ ↦ (-1 / 2 : ℝ) ^ b / (b.factorial : ℝ)) (Real.exp (-1 / 2)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-1 / 2 : ℝ)
  let f : ℕ → ℕ := fun b ↦ 2 * b
  have hf : Function.Injective f := fun a b h ↦ by dsimp [f] at h; omega
  have hv : HasSum expNegHalfEvenTerm (Real.exp (-1 / 2)) := by
    have hcomp : HasSum (expNegHalfEvenTerm ∘ f) (Real.exp (-1 / 2)) := by
      convert hv_base using 1
      funext b; simp [Function.comp, f, expNegHalfEvenTerm]
    refine (Function.Injective.hasSum_iff hf ?_).mp hcomp
    intro k hk
    simp only [expNegHalfEvenTerm]
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨b, rfl⟩
    exact (hk ⟨b, by dsimp [f]; omega⟩).elim
  have hv_norm : Summable (fun k : ℕ ↦ ‖expNegHalfEvenTerm k‖) := by
    have hbase : Summable (fun b : ℕ ↦ (1 / 2 : ℝ) ^ b / (b.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)).summable
    have hcomp : Summable ((fun k ↦ ‖expNegHalfEvenTerm k‖) ∘ f) := by
      convert hbase using 1
      funext b; simp [Function.comp, f, expNegHalfEvenTerm]
    refine (Function.Injective.summable_iff hf ?_).mp hcomp
    intro k hk
    simp only [expNegHalfEvenTerm]
    rw [ite_eq_right_iff.mpr (fun hev ↦ by
      rcases hev with ⟨b, rfl⟩; exact (hk ⟨b, by dsimp [f]; omega⟩).elim), norm_zero]
  have hc_summable : Summable noSmallCyclesCoeff :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hu_norm hv_norm).of_norm
  have hc_tsum : ∑' j, noSmallCyclesCoeff j = Real.exp (-3 / 2) := by
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu_norm hv_norm
    rw [hu.tsum_eq, hv.tsum_eq, ← Real.exp_add] at hprod
    have h32 : (-1 : ℝ) + -1 / 2 = -3 / 2 := by norm_num
    rw [h32] at hprod
    exact hprod.symm
  have hc_hasSum : HasSum noSmallCyclesCoeff (Real.exp (-3 / 2)) := by
    rw [← hc_tsum]; exact hc_summable.hasSum
  have hEq :
      (fun n : ℕ ↦ (noSmallCyclesCount n : ℝ) / (n.factorial : ℝ)) =
        fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), noSmallCyclesCoeff j := by
    funext n; exact noSmallCyclesCount_div_factorial_eq_sum n
  rw [hEq]
  exact hc_hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- As $n \to \infty$, $i(n, 2) \to 1 - 2 e^{-3/2}$. -/
theorem tendsto_invariantSetProb_two :
    Tendsto (fun n ↦ invariantSetProb n 2) atTop (𝓝 (1 - 2 * Real.exp (-3 / 2))) := by
  have hshift :
      Tendsto (fun m : ℕ ↦ invariantSetProb (m + 1) 2) atTop (𝓝 (1 - 2 * Real.exp (-3 / 2))) := by
    have hEq :
        (fun m : ℕ ↦ invariantSetProb (m + 1) 2) =
          fun m : ℕ ↦
            1 - ((noSmallCyclesCount (m + 1) : ℝ) / ((m + 1).factorial : ℝ) +
              (noSmallCyclesCount m : ℝ) / (m.factorial : ℝ)) := by
      funext m; linarith [one_sub_invariantSetProb_two_succ m]
    rw [hEq]
    have h1 := tendsto_noSmallCyclesCount_div_factorial.comp (tendsto_add_atTop_nat 1)
    have hsum :
        Tendsto (fun m : ℕ ↦
          (noSmallCyclesCount (m + 1) : ℝ) / ((m + 1).factorial : ℝ) +
            (noSmallCyclesCount m : ℝ) / (m.factorial : ℝ))
          atTop (𝓝 (2 * Real.exp (-3 / 2))) := by
      simpa [two_mul] using h1.add tendsto_noSmallCyclesCount_div_factorial
    exact tendsto_const_nhds.sub hsum
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

end InvariantSetProb

section LimitingProb

/-- The limiting probability $p(k) = \lim_{n \to \infty} i(n, k)$ that a large uniformly random
permutation fixes a $k$-element subset. -/
noncomputable def limitingInvariantSetProb (k : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ invariantSetProb n k)

/-- Definitional unfolding of `Equiv.Perm.limitingInvariantSetProb`. -/
theorem limitingInvariantSetProb_def (k : ℕ) :
    limitingInvariantSetProb k = Filter.limUnder Filter.atTop (fun n ↦ invariantSetProb n k) := by
  rfl

/-- Exact limiting invariant-set probability for $k = 0$: $p(0) = 1$. -/
@[simp]
theorem limitingInvariantSetProb_zero : limitingInvariantSetProb 0 = 1 :=
  tendsto_invariantSetProb_zero.limUnder_eq

/-- Exact limiting invariant-set probability for $k = 1$: $p(1) = 1 - e^{-1}$. -/
@[simp]
theorem limitingInvariantSetProb_one : limitingInvariantSetProb 1 = 1 - Real.exp (-1) :=
  tendsto_invariantSetProb_one.limUnder_eq

/-- Exact limiting invariant-set probability for $k = 2$: $p(2) = 1 - 2 e^{-3/2}$. -/
@[simp]
theorem limitingInvariantSetProb_two :
    limitingInvariantSetProb 2 = 1 - 2 * Real.exp (-3 / 2) :=
  tendsto_invariantSetProb_two.limUnder_eq

end LimitingProb

end Equiv.Perm
