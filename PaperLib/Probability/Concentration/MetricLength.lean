module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Bounded
public import PaperLib.Probability.Concentration.UniformSubset

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Metric Space Length and Complex Lipschitz Concentration

Finite-sample sub-Gaussian concentration inequalities on finite metric spaces via the
Milman–Schechtman metric space length formalism (Milman–Schechtman, Sections 7.7–7.8),
together with applications to partial permutations under the Hamming metric and complex
swap-Lipschitz observables on uniform fixed-size subsets:

1. **Finite metric space length**: `ProbabilityTheory.HasMetricLengthAtMost`, with nonemptiness,
   nonnegativity, positivity on nontrivial spaces, monotonicity, exact-equality rescaling
   (`hasMetricLengthAtMost_iff_eq`), and the diameter upper bound (`hasMetricLengthAtMost_diam`).
2. **Finite-space Lipschitz norm**: `ProbabilityTheory.finLipschitzNorm` for maps into any
   seminormed additive commutative group, with full characterization and real/imaginary projection
   bounds.
3. **Martingale MGF and Milman–Schechtman concentration**:
   `finset_mgf_le_of_hasMetricLengthAtMost`,
   `finset_abs_sub_mean_tail_le_of_hasMetricLengthAtMost_real`,
   `min_one_four_exp_neg_le_two_exp_neg_div_four`, and
   `finset_concentration_of_hasMetricLengthAtMost`.
4. **Partial-permutation Hamming space**: `ProbabilityTheory.HammingPartialPerm`, its Hamming
   `MetricSpace`, cardinality (`card_hammingPartialPerm`, `card_hammingPartialPerm_eq_div`),
   metric length `2 * Real.sqrt A` (`hasMetricLengthAtMost_hammingPartialPerm`), and complex
   concentration (`hammingPartialPerm_concentration`).
5. **Complex swap-Lipschitz concentration**: `ProbabilityTheory.IsComplexSwapLipschitz` and
   `ProbabilityTheory.powersetCard_complex_concentration`.
6. **Nontrivial witnesses**: explicit cardinality, metric-length, diameter, Lipschitz-norm, and
   swap-Lipschitz separation witnesses on `HammingPartialPerm 3 2` and `Fin 3`.

## Main declarations

* `ProbabilityTheory.HasMetricLengthAtMost`, `ProbabilityTheory.hasMetricLengthAtMost_def`,
  `ProbabilityTheory.HasMetricLengthAtMost.nonempty`,
  `ProbabilityTheory.HasMetricLengthAtMost.nonneg`,
  `ProbabilityTheory.HasMetricLengthAtMost.pos`,
  `ProbabilityTheory.HasMetricLengthAtMost.mono`,
  `ProbabilityTheory.hasMetricLengthAtMost_iff_eq`,
  `ProbabilityTheory.hasMetricLengthAtMost_diam`
* `ProbabilityTheory.finLipschitzNorm`, `ProbabilityTheory.finLipschitzNorm_def`,
  `ProbabilityTheory.finLipschitzNorm_nonneg`, `ProbabilityTheory.finLipschitzNorm_le_iff`,
  `ProbabilityTheory.norm_sub_le_finLipschitzNorm_mul_dist`,
  `ProbabilityTheory.finLipschitzNorm_const`, `ProbabilityTheory.finLipschitzNorm_neg`,
  `ProbabilityTheory.finLipschitzNorm_re_le`, `ProbabilityTheory.finLipschitzNorm_im_le`,
  `ProbabilityTheory.finLipschitzNorm_eq_zero_iff`
* `ProbabilityTheory.finset_mgf_le_of_hasMetricLengthAtMost`,
  `ProbabilityTheory.finset_abs_sub_mean_tail_le_of_hasMetricLengthAtMost_real`,
  `ProbabilityTheory.min_one_four_exp_neg_le_two_exp_neg_div_four`,
  `ProbabilityTheory.finset_concentration_of_hasMetricLengthAtMost`
* `ProbabilityTheory.HammingPartialPerm`, `ProbabilityTheory.dist_hammingPartialPerm`,
  `ProbabilityTheory.card_hammingPartialPerm`, `ProbabilityTheory.card_hammingPartialPerm_eq_div`,
  `ProbabilityTheory.hasMetricLengthAtMost_hammingPartialPerm`,
  `ProbabilityTheory.hammingPartialPerm_concentration`
* `ProbabilityTheory.IsComplexSwapLipschitz`, `ProbabilityTheory.isComplexSwapLipschitz_def`,
  `ProbabilityTheory.isComplexSwapLipschitz_iff`,
  `ProbabilityTheory.powersetCard_complex_concentration`
* `ProbabilityTheory.card_hammingPartialPerm_three_two`,
  `ProbabilityTheory.hasMetricLengthAtMost_hammingPartialPerm_three_two`,
  `ProbabilityTheory.diam_hammingPartialPerm_three_two`,
  `ProbabilityTheory.exists_finLipschitzNorm_pos_hammingPartialPerm_three_two`,
  `ProbabilityTheory.exists_isComplexSwapLipschitz_nontrivial`,
  `ProbabilityTheory.exists_not_isComplexSwapLipschitz_nontrivial`
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### 1. Finite Metric Space Length -/

section MetricLength

/-- A finite metric space `X` has **metric space length at most `l`** (Milman–Schechtman) if
there exist `n : ℕ`, positive step bounds `a : Fin n → ℝ` with `√(∑ k, (a k) ^ 2) ≤ l`, and a
refining chain of partitions `P : Fin (n + 1) → Finset (Finset X)` from `{univ}` to singletons
such that sibling blocks inside any parent block admit bijections moving points by at most `a k`. -/
def HasMetricLengthAtMost (X : Type*) [Fintype X] [MetricSpace X] (l : ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (P : Fin (n + 1) → Finset (Finset X)),
    (∀ k : Fin n, 0 < a k) ∧
    Real.sqrt (∑ k : Fin n, (a k) ^ 2) ≤ l ∧
    (∀ k : Fin (n + 1), (∀ A ∈ P k, A.Nonempty) ∧
      (P k : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ A ∈ P k, x ∈ A) ∧
    P 0 = {Finset.univ} ∧
    (∀ A ∈ P (Fin.last n), #A = 1) ∧
    (∀ k : Fin n, ∀ A ∈ P k.succ, ∃ B ∈ P k.castSucc, A ⊆ B) ∧
    (∀ k : Fin n, ∀ B ∈ P k.castSucc, ∀ A₁ ∈ P k.succ, ∀ A₂ ∈ P k.succ,
      A₁ ⊆ B → A₂ ⊆ B → ∃ e : A₁ ≃ A₂, ∀ x : A₁, dist x.1 (e x).1 ≤ a k)

/-- Definitional unfolding of `HasMetricLengthAtMost`. -/
lemma hasMetricLengthAtMost_def (X : Type*) [Fintype X] [MetricSpace X] (l : ℝ) :
    HasMetricLengthAtMost X l =
      (∃ (n : ℕ) (a : Fin n → ℝ) (P : Fin (n + 1) → Finset (Finset X)),
        (∀ k : Fin n, 0 < a k) ∧
        Real.sqrt (∑ k : Fin n, (a k) ^ 2) ≤ l ∧
        (∀ k : Fin (n + 1), (∀ A ∈ P k, A.Nonempty) ∧
          (P k : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ A ∈ P k, x ∈ A) ∧
        P 0 = {Finset.univ} ∧
        (∀ A ∈ P (Fin.last n), #A = 1) ∧
        (∀ k : Fin n, ∀ A ∈ P k.succ, ∃ B ∈ P k.castSucc, A ⊆ B) ∧
        (∀ k : Fin n, ∀ B ∈ P k.castSucc, ∀ A₁ ∈ P k.succ, ∀ A₂ ∈ P k.succ,
          A₁ ⊆ B → A₂ ⊆ B → ∃ e : A₁ ≃ A₂, ∀ x : A₁, dist x.1 (e x).1 ≤ a k)) := by
  rfl

/-- Any finite metric space satisfying `HasMetricLengthAtMost X l` is nonempty. -/
theorem HasMetricLengthAtMost.nonempty {X : Type*} [Fintype X] [MetricSpace X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) : Nonempty X := by
  rcases hl with ⟨_, _, P, _, _, hpart, hP0, _, _, _⟩
  obtain ⟨x, _⟩ := (hpart 0).1 Finset.univ (by rw [hP0]; exact mem_singleton_self _)
  exact ⟨x⟩

/-- Any upper bound `l` on the metric space length of `X` is nonnegative. -/
theorem HasMetricLengthAtMost.nonneg {X : Type*} [Fintype X] [MetricSpace X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) : 0 ≤ l := by
  rcases hl with ⟨_, _, _, _, hsqrt, _, _, _, _, _⟩
  exact (Real.sqrt_nonneg _).trans hsqrt

/-- On a nontrivial finite metric space, any partition chain from `{univ}` to singletons has at
least one step. -/
private lemma pos_steps_of_nontrivial {X : Type*} [Fintype X] [Nontrivial X] {n : ℕ}
    {P : Fin (n + 1) → Finset (Finset X)} (hP0 : P 0 = {Finset.univ})
    (hPn : ∀ A ∈ P (Fin.last n), #A = 1) : 0 < n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  have hcard1 : #(Finset.univ : Finset X) = 1 := hPn Finset.univ (by simp [Fin.last, hP0])
  exact absurd (by simpa using hcard1 : Fintype.card X = 1) (ne_of_gt Fintype.one_lt_card)

/-- On a nontrivial finite metric space, any metric space length upper bound is strictly
positive. -/
theorem HasMetricLengthAtMost.pos {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) : 0 < l := by
  rcases hl with ⟨n, a, P, ha, hsqrt, _, hP0, hPn, _, _⟩
  have hn : 0 < n := pos_steps_of_nontrivial hP0 hPn
  have hsum_pos : 0 < ∑ k : Fin n, (a k) ^ 2 :=
    sum_pos (fun k _ ↦ sq_pos_of_pos (ha k)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  exact (Real.sqrt_pos.mpr hsum_pos).trans_le hsqrt

/-- Monotonicity of `HasMetricLengthAtMost` in the length bound `l`. -/
theorem HasMetricLengthAtMost.mono {X : Type*} [Fintype X] [MetricSpace X] {l l' : ℝ}
    (hl : HasMetricLengthAtMost X l) (hll' : l ≤ l') : HasMetricLengthAtMost X l' := by
  rcases hl with ⟨n, a, P, ha, hsqrt, hpart, hP0, hPn, href, hcoup⟩
  exact ⟨n, a, P, ha, hsqrt.trans hll', hpart, hP0, hPn, href, hcoup⟩

/-- On a nontrivial finite metric space, `HasMetricLengthAtMost X l` is equivalent to the existence
of a refining coupled partition chain whose step bounds satisfy `√(∑ k, (a k) ^ 2) = l` with
equality. -/
theorem hasMetricLengthAtMost_iff_eq {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X]
    {l : ℝ} :
    HasMetricLengthAtMost X l ↔
      ∃ (n : ℕ) (a : Fin n → ℝ) (P : Fin (n + 1) → Finset (Finset X)),
        (∀ k : Fin n, 0 < a k) ∧
        Real.sqrt (∑ k : Fin n, (a k) ^ 2) = l ∧
        (∀ k : Fin (n + 1), (∀ A ∈ P k, A.Nonempty) ∧
          (P k : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ A ∈ P k, x ∈ A) ∧
        P 0 = {Finset.univ} ∧
        (∀ A ∈ P (Fin.last n), #A = 1) ∧
        (∀ k : Fin n, ∀ A ∈ P k.succ, ∃ B ∈ P k.castSucc, A ⊆ B) ∧
        (∀ k : Fin n, ∀ B ∈ P k.castSucc, ∀ A₁ ∈ P k.succ, ∀ A₂ ∈ P k.succ,
          A₁ ⊆ B → A₂ ⊆ B → ∃ e : A₁ ≃ A₂, ∀ x : A₁, dist x.1 (e x).1 ≤ a k) := by
  constructor
  · intro hl
    rcases hl with ⟨n, a, P, ha, hsqrt, hpart, hP0, hPn, href, hcoup⟩
    have hn : 0 < n := pos_steps_of_nontrivial hP0 hPn
    set s : ℝ := Real.sqrt (∑ k : Fin n, (a k) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr
      (sum_pos (fun k _ ↦ sq_pos_of_pos (ha k)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
    set c : ℝ := l / s
    have hc_ge : 1 ≤ c := (one_le_div hs_pos).mpr hsqrt
    have hc_pos : 0 < c := by linarith
    refine ⟨n, fun k ↦ c * a k, P, fun k ↦ mul_pos hc_pos (ha k), ?_, hpart, hP0, hPn, href, ?_⟩
    · have hsq : ∑ k : Fin n, (c * a k) ^ 2 = c ^ 2 * ∑ k : Fin n, (a k) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
      exact div_mul_cancel₀ l hs_pos.ne'
    · intro k B hB A₁ hA₁ A₂ hA₂ hA₁B hA₂B
      obtain ⟨e, he⟩ := hcoup k B hB A₁ hA₁ A₂ hA₂ hA₁B hA₂B
      exact ⟨e, fun x ↦ (he x).trans (by nlinarith [ha k])⟩
  · rintro ⟨n, a, P, ha, hsqrt, hpart, hP0, hPn, href, hcoup⟩
    exact ⟨n, a, P, ha, hsqrt.le, hpart, hP0, hPn, href, hcoup⟩

/-- Trivial diameter upper bound: every nonempty finite metric space has metric space length at
most its diameter `Metric.diam (Set.univ : Set X)`. -/
theorem hasMetricLengthAtMost_diam (X : Type*) [Fintype X] [MetricSpace X] [Nonempty X] :
    HasMetricLengthAtMost X (Metric.diam (Set.univ : Set X)) := by
  classical
  by_cases hsub : Subsingleton X
  · refine ⟨0, Fin.elim0, fun _ ↦ {Finset.univ}, fun k ↦ Fin.elim0 k, by simp [Metric.diam_nonneg],
      fun _ ↦ ⟨fun A hA ↦ by rw [mem_singleton.mp hA]; exact Finset.univ_nonempty, by simp,
        fun x ↦ ⟨Finset.univ, mem_singleton_self _, mem_univ x⟩⟩,
      rfl, fun A hA ↦ by
        rw [mem_singleton.mp hA, card_univ]
        exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne X
    set d : ℝ := Metric.diam (Set.univ : Set X)
    have hd_pos : 0 < d := (dist_pos.mpr hxy).trans_le
      (Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ x₀) (Set.mem_univ y₀))
    let P : Fin 2 → Finset (Finset X) :=
      fun k ↦ if k = 0 then {Finset.univ} else Finset.univ.image (fun x : X ↦ ({x} : Finset X))
    have hP0 : P 0 = {Finset.univ} := by simp [P]
    have hP1 : P 1 = Finset.univ.image (fun x : X ↦ ({x} : Finset X)) := by simp [P]
    refine ⟨1, fun _ ↦ d, P, fun _ ↦ hd_pos, by simp [Real.sqrt_sq hd_pos.le], ?_, hP0, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = 0
      · subst hk
        refine ⟨fun A hA ↦ by rw [hP0, mem_singleton] at hA; subst hA; exact Finset.univ_nonempty,
          by simp [hP0], fun x ↦ ⟨Finset.univ, by simp [hP0], mem_univ x⟩⟩
      · have hk1 : k = 1 := by
          rcases k with ⟨v, hv⟩
          have hv0 : v ≠ 0 := fun h ↦ hk (Fin.ext h)
          exact Fin.ext (show v = 1 by omega)
        subst hk1
        refine ⟨fun A hA ↦ ?_,
          fun A₁ hA₁ A₂ hA₂ hne ↦ by
            rw [mem_coe, hP1, mem_image] at hA₁ hA₂
            rcases hA₁ with ⟨x₁, _, rfl⟩; rcases hA₂ with ⟨x₂, _, rfl⟩
            exact disjoint_singleton.mpr fun h ↦ hne (by rw [h]),
          fun x ↦ ⟨{x}, by rw [hP1]; exact mem_image_of_mem _ (mem_univ x), mem_singleton_self x⟩⟩
        rcases mem_image.mp (hP1 ▸ hA) with ⟨x, _, rfl⟩
        exact singleton_nonempty x
    · intro A hA
      have hlast : Fin.last 1 = (1 : Fin 2) := rfl
      rw [hlast, hP1, mem_image] at hA
      rcases hA with ⟨x, _, rfl⟩
      exact card_singleton x
    · intro k A _
      have hk : k = 0 := Subsingleton.elim k 0; subst hk
      exact ⟨Finset.univ, by simp [hP0], subset_univ A⟩
    · intro k _ _ A₁ hA₁ A₂ hA₂ _ _
      have hk : k = 0 := Subsingleton.elim k 0; subst hk
      have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
      rw [h1, hP1, mem_image] at hA₁ hA₂
      rcases hA₁ with ⟨x₁, _, rfl⟩; rcases hA₂ with ⟨x₂, _, rfl⟩
      refine ⟨⟨fun _ ↦ ⟨x₂, mem_singleton_self x₂⟩, fun _ ↦ ⟨x₁, mem_singleton_self x₁⟩,
          fun ⟨_, hy⟩ ↦ Subtype.ext (mem_singleton.mp hy).symm,
          fun ⟨_, hy⟩ ↦ Subtype.ext (mem_singleton.mp hy).symm⟩, fun _ ↦ ?_⟩
      exact Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)

end MetricLength

/-! ### 2. Finite-Space Lipschitz Norm -/

section FinLipschitzNorm

variable {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E]

/-- The optimal **Lipschitz norm** of a map `F : X → E` on a finite metric space `X` into a
seminormed additive commutative group `E`. -/
noncomputable def finLipschitzNorm (F : X → E) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ r = ‖F x₁ - F x₂‖ / dist x₁ x₂})

/-- Definitional unfolding of `finLipschitzNorm`. -/
lemma finLipschitzNorm_def (F : X → E) :
    finLipschitzNorm F =
      sSup (insert (0 : ℝ) {r : ℝ | ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ r = ‖F x₁ - F x₂‖ / dist x₁ x₂}) := by
  rfl

private lemma finLipschitzNorm_set_bddAbove [Finite X] (F : X → E) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ r = ‖F x₁ - F x₂‖ / dist x₁ x₂}) := by
  refine ((Set.finite_range fun p : X × X ↦ ‖F p.1 - F p.2‖ / dist p.1 p.2).insert 0).subset
    (fun r hr ↦ ?_) |>.bddAbove
  rcases hr with rfl | ⟨x₁, x₂, _, rfl⟩
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 ⟨(x₁, x₂), rfl⟩

/-- The finite-space Lipschitz norm is nonnegative. -/
theorem finLipschitzNorm_nonneg [Finite X] (F : X → E) : 0 ≤ finLipschitzNorm F :=
  le_csSup (finLipschitzNorm_set_bddAbove F) (Set.mem_insert 0 _)

/-- Characterization of upper bounds on `finLipschitzNorm F` for nonnegative `L`. -/
theorem finLipschitzNorm_le_iff [Finite X] {F : X → E} {L : ℝ} (hL : 0 ≤ L) :
    finLipschitzNorm F ≤ L ↔ ∀ x₁ x₂ : X, ‖F x₁ - F x₂‖ ≤ L * dist x₁ x₂ := by
  constructor
  · intro h x₁ x₂
    by_cases hne : x₁ = x₂
    · subst hne; simp
    · have hmem : ‖F x₁ - F x₂‖ / dist x₁ x₂ ∈
          insert (0 : ℝ) {r : ℝ | ∃ y₁ y₂ : X, y₁ ≠ y₂ ∧ r = ‖F y₁ - F y₂‖ / dist y₁ y₂} :=
        Set.mem_insert_of_mem 0 ⟨x₁, x₂, hne, rfl⟩
      exact (div_le_iff₀ (dist_pos.mpr hne)).mp
        ((le_csSup (finLipschitzNorm_set_bddAbove F) hmem).trans h)
  · intro h
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro r (rfl | ⟨x₁, x₂, hne, rfl⟩)
    · exact hL
    · exact (div_le_iff₀ (dist_pos.mpr hne)).mpr (h x₁ x₂)

/-- Every map on a finite metric space satisfies the Lipschitz inequality with constant
`finLipschitzNorm F`. -/
theorem norm_sub_le_finLipschitzNorm_mul_dist [Finite X] (F : X → E) (x₁ x₂ : X) :
    ‖F x₁ - F x₂‖ ≤ finLipschitzNorm F * dist x₁ x₂ :=
  (finLipschitzNorm_le_iff (finLipschitzNorm_nonneg F)).mp le_rfl x₁ x₂

/-- Constant maps have zero finite-space Lipschitz norm. -/
@[simp]
lemma finLipschitzNorm_const [Finite X] (c : E) : finLipschitzNorm (fun _ : X ↦ c) = 0 :=
  le_antisymm ((finLipschitzNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (finLipschitzNorm_nonneg _)

/-- Negation preserves the finite-space Lipschitz norm. -/
@[simp]
lemma finLipschitzNorm_neg [Finite X] (F : X → E) :
    finLipschitzNorm (fun x ↦ -F x) = finLipschitzNorm F := by
  refine le_antisymm ?_ ?_
  · refine (finLipschitzNorm_le_iff (finLipschitzNorm_nonneg F)).mpr fun x₁ x₂ ↦ ?_
    rw [show -F x₁ - -F x₂ = -(F x₁ - F x₂) by abel, norm_neg]
    exact norm_sub_le_finLipschitzNorm_mul_dist F x₁ x₂
  · refine (finLipschitzNorm_le_iff (finLipschitzNorm_nonneg (fun x ↦ -F x))).mpr fun x₁ x₂ ↦ ?_
    have h := norm_sub_le_finLipschitzNorm_mul_dist (fun x ↦ -F x) x₁ x₂
    rwa [show -F x₁ - -F x₂ = -(F x₁ - F x₂) by abel, norm_neg] at h

/-- Taking the real part does not increase `finLipschitzNorm`. -/
theorem finLipschitzNorm_re_le [Finite X] (F : X → ℂ) :
    finLipschitzNorm (fun x ↦ (F x).re) ≤ finLipschitzNorm F := by
  refine (finLipschitzNorm_le_iff (finLipschitzNorm_nonneg F)).mpr fun x₁ x₂ ↦ ?_
  rw [Real.norm_eq_abs, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (norm_sub_le_finLipschitzNorm_mul_dist F x₁ x₂)

/-- Taking the imaginary part does not increase `finLipschitzNorm`. -/
theorem finLipschitzNorm_im_le [Finite X] (F : X → ℂ) :
    finLipschitzNorm (fun x ↦ (F x).im) ≤ finLipschitzNorm F := by
  refine (finLipschitzNorm_le_iff (finLipschitzNorm_nonneg F)).mpr fun x₁ x₂ ↦ ?_
  rw [Real.norm_eq_abs, ← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (norm_sub_le_finLipschitzNorm_mul_dist F x₁ x₂)

/-- On a normed additive commutative group, `finLipschitzNorm F = 0` holds if and only if `F` is
constant. -/
theorem finLipschitzNorm_eq_zero_iff [Finite X] {E' : Type*} [NormedAddCommGroup E'] {F : X → E'} :
    finLipschitzNorm F = 0 ↔ ∀ x₁ x₂ : X, F x₁ = F x₂ := by
  constructor
  · intro h x₁ x₂
    have hle := norm_sub_le_finLipschitzNorm_mul_dist F x₁ x₂
    rw [h, zero_mul] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · intro h
    refine le_antisymm ((finLipschitzNorm_le_iff le_rfl).mpr fun x₁ x₂ ↦ ?_)
      (finLipschitzNorm_nonneg F)
    rw [h x₁ x₂, sub_self, norm_zero, zero_mul]

end FinLipschitzNorm

/-! ### 3. Martingale MGF and Milman–Schechtman Concentration -/

section MilmanSchechtmanConcentration

/-- Elementary complex-to-real threshold splitting: `t ≤ ‖z‖` implies either `|Re z| ≥ t / √2` or
`|Im z| ≥ t / √2`. -/
private lemma abs_re_or_im_ge_div_sqrt_two {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (hz : t ≤ ‖z‖) :
    t / Real.sqrt 2 ≤ |z.re| ∨ t / Real.sqrt 2 ≤ |z.im| := by
  by_contra h
  push Not at h
  rcases h with ⟨hre, him⟩
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : z.re ^ 2 < (t / Real.sqrt 2) ^ 2 := by
    rw [← sq_abs z.re]
    exact sq_lt_sq' (by linarith [abs_nonneg z.re, div_nonneg ht (Real.sqrt_nonneg 2)]) hre
  have h2 : z.im ^ 2 < (t / Real.sqrt 2) ^ 2 := by
    rw [← sq_abs z.im]
    exact sq_lt_sq' (by linarith [abs_nonneg z.im, div_nonneg ht (Real.sqrt_nonneg 2)]) him
  have hdiv : (t / Real.sqrt 2) ^ 2 = t ^ 2 / 2 := by rw [div_pow, hsq2]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z]

/-- Elementary tail-constant absorption inequality: `min 1 (4 * exp (-s)) ≤ 2 * exp (-s / 4)`
for every real `s`. -/
theorem min_one_four_exp_neg_le_two_exp_neg_div_four (s : ℝ) :
    min 1 (4 * Real.exp (-s)) ≤ 2 * Real.exp (-s / 4) := by
  set u : ℝ := Real.exp (-s / 4)
  have hu_pos : 0 < u := Real.exp_pos _
  have hexp4 : Real.exp (-s) = u ^ 4 := by
    rw [show -s = (4 : ℕ) * (-s / 4) by push_cast; ring, Real.exp_nat_mul]
  rw [hexp4]
  rcases le_total (1 / 2 : ℝ) u with hge | hle
  · exact (min_le_left _ _).trans (by linarith)
  · have hu3 : u ^ 3 ≤ 1 / 8 :=
      (pow_le_pow_left₀ hu_pos.le hle 3).trans_eq (by norm_num)
    exact (min_le_right _ _).trans (by rw [show 4 * u ^ 4 = (4 * u ^ 3) * u by ring]; nlinarith)

/-- Combine real and imaginary tail bounds on a finite set `Ω` into a complex tail bound with
prefactor `2` and exponent divided by `4`. -/
private lemma complex_tail_of_re_im_bounds {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty)
    (F : α → ℂ) {t s : ℝ} (ht : 0 < t)
    (hre : ((Set.ncard {x ∈ (Ω : Set α) |
        t / Real.sqrt 2 ≤ |(F x).re - (∑ y ∈ Ω, (F y).re) / (#Ω : ℝ)|} : ℕ) : ℝ) / (#Ω : ℝ) ≤
      2 * Real.exp (-s))
    (him : ((Set.ncard {x ∈ (Ω : Set α) |
        t / Real.sqrt 2 ≤ |(F x).im - (∑ y ∈ Ω, (F y).im) / (#Ω : ℝ)|} : ℕ) : ℝ) / (#Ω : ℝ) ≤
      2 * Real.exp (-s)) :
    ((Set.ncard {x ∈ (Ω : Set α) |
        t ≤ ‖F x - (∑ y ∈ Ω, F y) / (#Ω : ℂ)‖} : ℕ) : ℝ) / (#Ω : ℝ) ≤
      2 * Real.exp (-s / 4) := by
  classical
  have hcard_pos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hΩ)
  set μ : ℂ := (∑ y ∈ Ω, F y) / (#Ω : ℂ)
  set t' : ℝ := t / Real.sqrt 2
  have hμ_re : μ.re = (∑ y ∈ Ω, (F y).re) / (#Ω : ℝ) := by
    dsimp [μ]
    rw [show (#Ω : ℂ) = ((#Ω : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re, Complex.re_sum]
  have hμ_im : μ.im = (∑ y ∈ Ω, (F y).im) / (#Ω : ℝ) := by
    dsimp [μ]
    rw [show (#Ω : ℂ) = ((#Ω : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im, Complex.im_sum]
  set A : Finset α := Ω.filter (fun x ↦ t ≤ ‖F x - μ‖)
  set Are : Finset α := Ω.filter (fun x ↦ t' ≤ |(F x).re - (∑ y ∈ Ω, (F y).re) / (#Ω : ℝ)|)
  set Aim : Finset α := Ω.filter (fun x ↦ t' ≤ |(F x).im - (∑ y ∈ Ω, (F y).im) / (#Ω : ℝ)|)
  have hsub : A ⊆ Are ∪ Aim := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxΩ, hnorm⟩
    rw [mem_union, mem_filter, mem_filter, ← hμ_re, ← hμ_im]
    rcases abs_re_or_im_ge_div_sqrt_two ht.le hnorm with h | h
    · exact Or.inl ⟨hxΩ, by simpa [t', Complex.sub_re] using h⟩
    · exact Or.inr ⟨hxΩ, by simpa [t', Complex.sub_im] using h⟩
  have hA : {x ∈ (Ω : Set α) | t ≤ ‖F x - μ‖} = (A : Set α) := by ext x; simp [A]
  have hAre : {x ∈ (Ω : Set α) | t' ≤ |(F x).re - (∑ y ∈ Ω, (F y).re) / (#Ω : ℝ)|} =
      (Are : Set α) := by ext x; simp [Are]
  have hAim : {x ∈ (Ω : Set α) | t' ≤ |(F x).im - (∑ y ∈ Ω, (F y).im) / (#Ω : ℝ)|} =
      (Aim : Set α) := by ext x; simp [Aim]
  rw [hA, Set.ncard_coe_finset]
  rw [hAre, Set.ncard_coe_finset] at hre
  rw [hAim, Set.ncard_coe_finset] at him
  have hle_one : (#A : ℝ) / (#Ω : ℝ) ≤ 1 :=
    (div_le_one hcard_pos).mpr (by exact_mod_cast card_le_card (filter_subset _ Ω))
  have hle_four : (#A : ℝ) / (#Ω : ℝ) ≤ 4 * Real.exp (-s) := by
    have hcard_le : (#A : ℝ) ≤ (#Are : ℝ) + (#Aim : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le Are Aim)
    have hdiv := div_le_div_of_nonneg_right hcard_le hcard_pos.le
    rw [add_div] at hdiv
    linarith
  exact (le_min hle_one hle_four).trans (min_one_four_exp_neg_le_two_exp_neg_div_four s)

/-- One-step martingale MGF recursion across a single partition refinement with sibling coupling
bound `ak`. -/
private lemma finset_mgf_step_of_partition {X : Type*} [Finite X] [MetricSpace X]
    (F : X → ℝ) (lam μ ak : ℝ) (hak : 0 ≤ ak)
    {Pcur Pnext : Finset (Finset X)}
    (hcur_ne : ∀ B ∈ Pcur, B.Nonempty) (hcur_pd : (Pcur : Set (Finset X)).PairwiseDisjoint id)
    (hnext_ne : ∀ A ∈ Pnext, A.Nonempty) (hnext_pd : (Pnext : Set (Finset X)).PairwiseDisjoint id)
    (hnext_cov : ∀ x : X, ∃ A ∈ Pnext, x ∈ A)
    (href : ∀ A ∈ Pnext, ∃ B ∈ Pcur, A ⊆ B)
    (hcoup : ∀ B ∈ Pcur, ∀ A₁ ∈ Pnext, ∀ A₂ ∈ Pnext,
      A₁ ⊆ B → A₂ ⊆ B → ∃ e : A₁ ≃ A₂, ∀ x : A₁, dist x.1 (e x).1 ≤ ak) :
    ∑ A ∈ Pnext, (#A : ℝ) * Real.exp (lam * ((∑ x ∈ A, F x) / (#A : ℝ) - μ)) ≤
      (∑ B ∈ Pcur, (#B : ℝ) * Real.exp (lam * ((∑ x ∈ B, F x) / (#B : ℝ) - μ))) *
        Real.exp (lam ^ 2 * finLipschitzNorm F ^ 2 * ak ^ 2 / 8) := by
  classical
  set L : ℝ := finLipschitzNorm F
  have hL : 0 ≤ L := finLipschitzNorm_nonneg F
  let avg : Finset X → ℝ := fun A ↦ (∑ x ∈ A, F x) / (#A : ℝ)
  let ch : Finset X → Finset (Finset X) := fun B ↦ Pnext.filter (fun A ↦ A ⊆ B)
  have hch_disj : (Pcur : Set (Finset X)).PairwiseDisjoint ch := by
    intro B₁ hB₁ B₂ hB₂ hneB
    change Disjoint (ch B₁) (ch B₂)
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    rcases mem_filter.mp hA₁ with ⟨hA, hAB₁⟩
    rcases mem_filter.mp hA₂ with ⟨_, hAB₂⟩
    obtain ⟨x, hxA⟩ := hnext_ne A hA
    exact Finset.disjoint_left.mp (hcur_pd hB₁ hB₂ hneB) (hAB₁ hxA) (hAB₂ hxA)
  have hPnext_eq : Pnext = Pcur.biUnion ch := by
    ext A; simp only [mem_biUnion, ch, mem_filter]
    exact ⟨fun hA ↦ let ⟨B, hB, hAB⟩ := href A hA; ⟨B, hB, hA, hAB⟩, fun ⟨_, _, hA, _⟩ ↦ hA⟩
  have hB_eq : ∀ B ∈ Pcur, B = (ch B).biUnion id := by
    intro B hB; ext x; simp only [mem_biUnion, id_eq, ch, mem_filter]
    refine ⟨fun hxB ↦ ?_, fun ⟨_, ⟨_, hAB⟩, hxA⟩ ↦ hAB hxA⟩
    obtain ⟨A, hA, hxA⟩ := hnext_cov x
    obtain ⟨B', hB', hAB'⟩ := href A hA
    have hBB' : B' = B := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hcur_pd hB' hB hne') (hAB' hxA) hxB
    exact ⟨A, ⟨hA, hBB' ▸ hAB'⟩, hxA⟩
  rw [hPnext_eq, sum_biUnion (fun x hx y hy hxy ↦ hch_disj hx hy hxy), sum_mul]
  refine sum_le_sum fun B hB ↦ ?_
  have hch_ne : (ch B).Nonempty := by
    obtain ⟨x, hxB⟩ := hcur_ne B hB
    rw [hB_eq B hB, mem_biUnion] at hxB
    rcases hxB with ⟨A, hA, _⟩; exact ⟨A, hA⟩
  have hch_pd : (ch B : Set (Finset X)).PairwiseDisjoint id := hnext_pd.subset (filter_subset _ _)
  have hcard_eq : ∀ A₁ ∈ ch B, ∀ A₂ ∈ ch B, #A₁ = #A₂ := fun A₁ hA₁ A₂ hA₂ ↦ by
    obtain ⟨e, _⟩ := hcoup B hB A₁ (mem_filter.mp hA₁).1 A₂ (mem_filter.mp hA₂).1
      (mem_filter.mp hA₁).2 (mem_filter.mp hA₂).2
    simpa [Fintype.card_coe] using Fintype.card_congr e
  obtain ⟨A₀, hA₀⟩ := hch_ne
  have hcardB : (#B : ℝ) = (#(ch B) : ℝ) * (#A₀ : ℝ) := by
    have hnat : #B = #(ch B) * #A₀ := by
      conv_lhs => rw [hB_eq B hB]
      rw [card_biUnion (fun x hx y hy hxy ↦ hch_pd hx hy hxy)]
      simp only [id_eq]
      rw [sum_congr rfl fun A hA ↦ hcard_eq A hA A₀ hA₀, sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hch_pos : (0 : ℝ) < (#(ch B) : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨A₀, hA₀⟩)
  have havg_B : avg B = (∑ A ∈ ch B, avg A) / (#(ch B) : ℝ) := by
    have hsumB : ∑ x ∈ B, F x = ∑ A ∈ ch B, ∑ x ∈ A, F x := by
      conv_lhs => rw [hB_eq B hB]
      exact sum_biUnion (fun x hx y hy hxy ↦ hch_pd hx hy hxy)
    have hrew : ∑ A ∈ ch B, (∑ x ∈ A, F x) / (#A : ℝ) =
        (∑ A ∈ ch B, ∑ x ∈ A, F x) / (#A₀ : ℝ) := by
      calc ∑ A ∈ ch B, (∑ x ∈ A, F x) / (#A : ℝ)
          = ∑ A ∈ ch B, (∑ x ∈ A, F x) * (#A₀ : ℝ)⁻¹ :=
            sum_congr rfl fun A hA ↦ by rw [hcard_eq A hA A₀ hA₀, div_eq_mul_inv]
        _ = (∑ A ∈ ch B, ∑ x ∈ A, F x) / (#A₀ : ℝ) := by rw [← sum_mul, div_eq_mul_inv]
    dsimp [avg]; rw [hsumB, hcardB, hrew, div_div, mul_comm]
  have hosc : ∀ A₁ ∈ ch B, ∀ A₂ ∈ ch B, |avg A₁ - avg A₂| ≤ L * ak := by
    intro A₁ hA₁ A₂ hA₂
    obtain ⟨e, he⟩ := hcoup B hB A₁ (mem_filter.mp hA₁).1 A₂ (mem_filter.mp hA₂).1
      (mem_filter.mp hA₁).2 (mem_filter.mp hA₂).2
    have hA₁_pos : (0 : ℝ) < (#A₁ : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (hnext_ne A₁ (mem_filter.mp hA₁).1))
    have hsum_e : ∑ x ∈ A₂, F x = ∑ x : A₁, F (e x).1 := by
      rw [← Finset.sum_coe_sort A₂]; exact (Equiv.sum_comp e (fun y : A₂ ↦ F y.1)).symm
    dsimp [avg]
    rw [← hcard_eq A₁ hA₁ A₂ hA₂, ← sub_div, abs_div, abs_of_pos hA₁_pos, div_le_iff₀ hA₁_pos,
      ← Finset.sum_coe_sort A₁ F, hsum_e, ← sum_sub_distrib]
    calc |∑ x : A₁, (F x.1 - F (e x).1)|
        ≤ ∑ x : A₁, |F x.1 - F (e x).1| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : A₁, (L * ak) := sum_le_sum fun x _ ↦ by
          have hlip := norm_sub_le_finLipschitzNorm_mul_dist F x.1 (e x).1
          rw [Real.norm_eq_abs] at hlip
          exact hlip.trans (mul_le_mul_of_nonneg_left (he x) hL)
      _ = L * ak * (#A₁ : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  have hhoeff := finset_exp_mul_sub_mean_le ⟨A₀, hA₀⟩ (mul_nonneg hL hak) hosc lam
  rw [← havg_B] at hhoeff
  have hfact : ∑ A ∈ ch B, (#A : ℝ) * Real.exp (lam * (avg A - μ)) =
      (#B : ℝ) * Real.exp (lam * (avg B - μ)) *
        ((∑ A ∈ ch B, Real.exp (lam * (avg A - avg B))) / (#(ch B) : ℝ)) := by
    have hrew : ∑ A ∈ ch B, (#A : ℝ) * Real.exp (lam * (avg A - μ)) =
        (#A₀ : ℝ) * Real.exp (lam * (avg B - μ)) *
          ∑ A ∈ ch B, Real.exp (lam * (avg A - avg B)) := by
      rw [mul_sum]
      exact sum_congr rfl fun A hA ↦ by
        rw [hcard_eq A hA A₀ hA₀, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hcardB, hrew]; field_simp [hch_pos.ne']
  change ∑ A ∈ ch B, (#A : ℝ) * Real.exp (lam * (avg A - μ)) ≤ _
  rw [hfact]
  refine mul_le_mul_of_nonneg_left (hhoeff.trans_eq (by congr 1; ring))
    (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)

/-- **Milman–Schechtman sub-Gaussian MGF bound**: if a finite metric space `X` has metric space
length at most `l`, then for every `F : X → ℝ` and `lam : ℝ`, the centered exponential average
over `X` is bounded by `exp (lam ^ 2 * l ^ 2 * finLipschitzNorm F ^ 2 / 8)`. -/
theorem finset_mgf_le_of_hasMetricLengthAtMost {X : Type*} [Fintype X] [MetricSpace X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) (F : X → ℝ) (lam : ℝ) :
    (∑ x : X, Real.exp (lam * (F x - (∑ y : X, F y) / (Fintype.card X : ℝ)))) /
        (Fintype.card X : ℝ) ≤
      Real.exp (lam ^ 2 * l ^ 2 * finLipschitzNorm F ^ 2 / 8) := by
  classical
  have hne : Nonempty X := hl.nonempty
  have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases hl with ⟨n, a, P, ha, hsqrt, hpart, hP0, hPn, href, hcoup⟩
  set L : ℝ := finLipschitzNorm F
  let avg : Finset X → ℝ := fun A ↦ (∑ x ∈ A, F x) / (#A : ℝ)
  set μ : ℝ := avg Finset.univ
  have hμ_eq : (∑ y : X, F y) / (Fintype.card X : ℝ) = μ := by simp [μ, avg]
  rw [hμ_eq]
  let S : Fin (n + 1) → ℝ := fun j ↦ ∑ A ∈ P j, (#A : ℝ) * Real.exp (lam * (avg A - μ))
  have hind : ∀ j : ℕ, (hj : j ≤ n) →
      S ⟨j, Nat.lt_succ_of_le hj⟩ ≤
        (Fintype.card X : ℝ) * Real.exp (lam ^ 2 * L ^ 2 *
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j), (a i) ^ 2) / 8) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hzero : (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0 := rfl
      simp [S, hzero, hP0, μ]
    | succ j ih =>
      intro hj
      let k : Fin n := ⟨j, hj⟩
      have hstep := finset_mgf_step_of_partition F lam μ (a k) (ha k).le
        (hpart k.castSucc).1 (hpart k.castSucc).2.1
        (hpart k.succ).1 (hpart k.succ).2.1 (hpart k.succ).2.2 (href k) (hcoup k)
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < j + 1) =
          insert k (Finset.univ.filter (fun i : Fin n ↦ i.1 < j)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k]; omega
      have hk_not : k ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < j) := by simp [k]
      calc S ⟨j + 1, Nat.lt_succ_of_le hj⟩
          ≤ S k.castSucc * Real.exp (lam ^ 2 * L ^ 2 * (a k) ^ 2 / 8) := hstep
        _ ≤ ((Fintype.card X : ℝ) * Real.exp (lam ^ 2 * L ^ 2 *
              (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j), (a i) ^ 2) / 8)) *
              Real.exp (lam ^ 2 * L ^ 2 * (a k) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_lt hj)) (Real.exp_pos _).le
        _ = (Fintype.card X : ℝ) * Real.exp (lam ^ 2 * L ^ 2 *
              (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j + 1), (a i) ^ 2) / 8) := by
            rw [mul_assoc, ← Real.exp_add, hfilt, sum_insert hk_not]; congr 2; ring
  have hlast_eq : P (Fin.last n) = Finset.univ.image (fun x : X ↦ ({x} : Finset X)) := by
    ext A; simp only [mem_image, mem_univ, true_and]
    refine ⟨fun hA ↦ let ⟨x, hx⟩ := card_eq_one.mp (hPn A hA); ⟨x, hx.symm⟩, ?_⟩
    rintro ⟨x, rfl⟩
    obtain ⟨B, hB, hxB⟩ := (hpart (Fin.last n)).2.2 x
    obtain ⟨y, rfl⟩ := card_eq_one.mp (hPn B hB)
    rwa [mem_singleton.mp hxB]
  have hSn : S (Fin.last n) = ∑ x : X, Real.exp (lam * (F x - μ)) := by
    dsimp [S]
    rw [hlast_eq, sum_image (fun _ _ _ _ h ↦ singleton_injective h)]
    exact sum_congr rfl fun x _ ↦ by simp [avg]
  have hfinal := hind n le_rfl
  have hfilt_n : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ := by ext i; simp
  have hlast_fin : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hlast_fin, hSn, hfilt_n] at hfinal
  have hsum_le_l2 : ∑ i : Fin n, (a i) ^ 2 ≤ l ^ 2 := by
    have hnonneg : 0 ≤ ∑ i : Fin n, (a i) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (a i)
    rw [← Real.sq_sqrt hnonneg]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ i : Fin n, (a i) ^ 2)]) hsqrt
  refine ((div_le_iff₀ hcardX_pos).mpr (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  have hcoeff : 0 ≤ lam ^ 2 * L ^ 2 / 8 := by positivity
  nlinarith

/-- One-sided Chernoff tail bound on a finite metric space from `HasMetricLengthAtMost`. -/
private lemma finset_upper_tail_of_hasMetricLengthAtMost {X : Type*} [Fintype X] [MetricSpace X]
    {l : ℝ} (hl : HasMetricLengthAtMost X l) (F : X → ℝ) {t : ℝ} (ht : 0 < t)
    (hl_pos : 0 < l) (hL_pos : 0 < finLipschitzNorm F) :
    ((Set.ncard {x : X | t ≤ F x - (∑ y : X, F y) / (Fintype.card X : ℝ)} : ℕ) : ℝ) /
        (Fintype.card X : ℝ) ≤
      Real.exp (-2 * t ^ 2 / (l ^ 2 * finLipschitzNorm F ^ 2)) := by
  classical
  have hne : Nonempty X := hl.nonempty
  have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := (∑ y : X, F y) / (Fintype.card X : ℝ)
  set v : ℝ := l ^ 2 * finLipschitzNorm F ^ 2
  have hv : 0 < v := mul_pos (sq_pos_of_pos hl_pos) (sq_pos_of_pos hL_pos)
  set lam : ℝ := 4 * t / v
  set A : Finset X := Finset.univ.filter (fun x : X ↦ t ≤ F x - μ)
  have hset : {x : X | t ≤ F x - μ} = (A : Set X) := by ext x; simp [A]
  rw [hset, Set.ncard_coe_finset]
  have hmarkov : (#A : ℝ) * Real.exp (lam * t) ≤ ∑ x : X, Real.exp (lam * (F x - μ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun x hx ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (div_nonneg (by linarith) hv.le))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ ↦ (Real.exp_pos _).le)
  have hmgf := (div_le_iff₀ hcardX_pos).mp (finset_mgf_le_of_hasMetricLengthAtMost hl F lam)
  have hstep : (#A : ℝ) / (Fintype.card X : ℝ) ≤
      Real.exp (lam ^ 2 * v / 8) / Real.exp (lam * t) := by
    rw [div_le_div_iff₀ hcardX_pos (Real.exp_pos _)]
    have hmul : ∑ x : X, Real.exp (lam * (F x - μ)) ≤
        Real.exp (lam ^ 2 * v / 8) * (Fintype.card X : ℝ) := by
      simpa [v, μ, mul_assoc] using hmgf
    linarith
  refine hstep.trans_eq ?_
  rw [← Real.exp_sub]; congr 1; dsimp [lam]; field_simp [hv.ne']; ring

/-- A constant real function on a nonempty finite type has zero deviation set for `t > 0`. -/
private lemma set_abs_sub_mean_empty_of_const {X : Type*} [Fintype X] [Nonempty X]
    {F : X → ℝ} (hconst : ∀ x₁ x₂ : X, F x₁ = F x₂) {t : ℝ} (ht : 0 < t) :
    {x : X | t ≤ |F x - (∑ y : X, F y) / (Fintype.card X : ℝ)|} = ∅ := by
  have hne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  rw [sum_congr rfl (fun y _ ↦ hconst y x), sum_const, card_univ, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ hne, sub_self, abs_zero]
  exact ht

/-- **Real Milman–Schechtman concentration inequality**: if `X` has metric space length at most `l`,
then for every `F : X → ℝ` and `t > 0`, the fraction of points deviating from the mean of `F` by
at least `t` is at most `2 * exp (-2 * t ^ 2 / (l ^ 2 * finLipschitzNorm F ^ 2))`. -/
theorem finset_abs_sub_mean_tail_le_of_hasMetricLengthAtMost_real
    {X : Type*} [Fintype X] [MetricSpace X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) (F : X → ℝ) {t : ℝ} (ht : 0 < t) :
    ((Set.ncard {x : X | t ≤ |F x - (∑ y : X, F y) / (Fintype.card X : ℝ)|} : ℕ) : ℝ) /
        (Fintype.card X : ℝ) ≤
      2 * Real.exp (-2 * t ^ 2 / (l ^ 2 * finLipschitzNorm F ^ 2)) := by
  classical
  have hne : Nonempty X := hl.nonempty
  have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := (∑ y : X, F y) / (Fintype.card X : ℝ)
  by_cases hdeg : l = 0 ∨ finLipschitzNorm F = 0
  · have hconst : ∀ x₁ x₂ : X, F x₁ = F x₂ := by
      rcases hdeg with rfl | hL0
      · have hsub : Subsingleton X := by
          by_contra h
          have : Nontrivial X := not_subsingleton_iff_nontrivial.mp h
          exact lt_irrefl (0 : ℝ) hl.pos
        intro x₁ x₂; rw [Subsingleton.elim x₁ x₂]
      · exact finLipschitzNorm_eq_zero_iff.mp hL0
    rw [show {x : X | t ≤ |F x - μ|} = ∅ from set_abs_sub_mean_empty_of_const hconst ht,
      Set.ncard_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hdeg
    have hl_pos : 0 < l := lt_of_le_of_ne hl.nonneg (Ne.symm hdeg.1)
    have hL_pos : 0 < finLipschitzNorm F :=
      lt_of_le_of_ne (finLipschitzNorm_nonneg F) (Ne.symm hdeg.2)
    have hup := finset_upper_tail_of_hasMetricLengthAtMost hl F ht hl_pos hL_pos
    have hlo := finset_upper_tail_of_hasMetricLengthAtMost hl (fun x ↦ -F x) ht hl_pos
      (by rwa [finLipschitzNorm_neg])
    rw [finLipschitzNorm_neg] at hlo
    set A : Finset X := Finset.univ.filter (fun x : X ↦ t ≤ |F x - μ|)
    set A₁ : Finset X := Finset.univ.filter (fun x : X ↦ t ≤ F x - μ)
    set A₂ : Finset X :=
      Finset.univ.filter (fun x : X ↦ t ≤ -F x - (∑ y : X, -F y) / (Fintype.card X : ℝ))
    have hsub : A ⊆ A₁ ∪ A₂ := fun x hx ↦ by
      have habs : t ≤ |F x - μ| := (mem_filter.mp hx).2
      rw [mem_union, mem_filter, mem_filter, sum_neg_distrib, neg_div]
      rcases le_total 0 (F x - μ) with hpos | hneg
      · exact Or.inl ⟨mem_univ x, by rwa [abs_of_nonneg hpos] at habs⟩
      · exact Or.inr ⟨mem_univ x, by rw [abs_of_nonpos hneg] at habs; linarith⟩
    rw [show {x : X | t ≤ |F x - μ|} = (A : Set X) by ext x; simp [A], Set.ncard_coe_finset]
    rw [show {x : X | t ≤ F x - μ} = (A₁ : Set X) by ext x; simp [A₁], Set.ncard_coe_finset] at hup
    rw [show {x : X | t ≤ -F x - (∑ y : X, -F y) / (Fintype.card X : ℝ)} = (A₂ : Set X) by
      ext x; simp [A₂], Set.ncard_coe_finset] at hlo
    have hcard_le : (#A : ℝ) ≤ (#A₁ : ℝ) + (#A₂ : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le A₁ A₂)
    have hdiv := div_le_div_of_nonneg_right hcard_le hcardX_pos.le
    rw [add_div] at hdiv; linarith

/-- **Complex Milman–Schechtman concentration inequality**: if `X` has metric space length at most
`l`, then for every complex observable `F : X → ℂ` and `t > 0`, the fraction of points whose value
deviates from the mean of `F` by at least `t` is at most
`2 * exp (-t ^ 2 / (4 * l ^ 2 * finLipschitzNorm F ^ 2))`. -/
theorem finset_concentration_of_hasMetricLengthAtMost
    {X : Type*} [Fintype X] [MetricSpace X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) (F : X → ℂ) {t : ℝ} (ht : 0 < t) :
    ((Set.ncard {x : X |
        t ≤ ‖F x - (∑ y : X, F y) / (Fintype.card X : ℂ)‖} : ℕ) : ℝ) /
        (Fintype.card X : ℝ) ≤
      2 * Real.exp (-t ^ 2 / (4 * l ^ 2 * finLipschitzNorm F ^ 2)) := by
  classical
  have hne : Nonempty X := hl.nonempty
  set μ : ℂ := (∑ y : X, F y) / (Fintype.card X : ℂ)
  by_cases hdeg : l = 0 ∨ finLipschitzNorm F = 0
  · have hconst : ∀ x₁ x₂ : X, F x₁ = F x₂ := by
      rcases hdeg with rfl | hL0
      · have hsub : Subsingleton X := by
          by_contra h
          have : Nontrivial X := not_subsingleton_iff_nontrivial.mp h
          exact lt_irrefl (0 : ℝ) hl.pos
        intro x₁ x₂; rw [Subsingleton.elim x₁ x₂]
      · exact finLipschitzNorm_eq_zero_iff.mp hL0
    have hcardX_neC : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hempty : {x : X | t ≤ ‖F x - μ‖} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [show μ = F x by
        dsimp [μ]; rw [sum_congr rfl (fun y _ ↦ hconst y x), sum_const, card_univ, nsmul_eq_mul,
          mul_comm, mul_div_cancel_right₀ _ hcardX_neC], sub_self, norm_zero]
      exact ht
    rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_div]; positivity
  · push Not at hdeg
    have hl_pos : 0 < l := lt_of_le_of_ne hl.nonneg (Ne.symm hdeg.1)
    have hL_pos : 0 < finLipschitzNorm F :=
      lt_of_le_of_ne (finLipschitzNorm_nonneg F) (Ne.symm hdeg.2)
    set t' : ℝ := t / Real.sqrt 2
    have ht' : 0 < t' := div_pos ht (Real.sqrt_pos.mpr (by norm_num))
    set s : ℝ := t ^ 2 / (l ^ 2 * finLipschitzNorm F ^ 2)
    have hcomp : ∀ g : X → ℝ, finLipschitzNorm g ≤ finLipschitzNorm F →
        ((Set.ncard {x ∈ ((Finset.univ : Finset X) : Set X) |
            t' ≤ |g x - (∑ y ∈ Finset.univ, g y) / (#(Finset.univ : Finset X) : ℝ)|} : ℕ) : ℝ) /
            (#(Finset.univ : Finset X) : ℝ) ≤
          2 * Real.exp (-s) := by
      intro g hgL
      have hset : {x ∈ ((Finset.univ : Finset X) : Set X) |
          t' ≤ |g x - (∑ y ∈ Finset.univ, g y) / (#(Finset.univ : Finset X) : ℝ)|} =
          {x : X | t' ≤ |g x - (∑ y : X, g y) / (Fintype.card X : ℝ)|} := by
        ext x; simp
      rw [hset, card_univ]
      by_cases hg0 : finLipschitzNorm g = 0
      · rw [set_abs_sub_mean_empty_of_const (finLipschitzNorm_eq_zero_iff.mp hg0) ht',
          Set.ncard_empty, Nat.cast_zero, zero_div]; positivity
      · have hg_pos : 0 < finLipschitzNorm g :=
          lt_of_le_of_ne (finLipschitzNorm_nonneg g) (Ne.symm hg0)
        refine (finset_abs_sub_mean_tail_le_of_hasMetricLengthAtMost_real hl g ht').trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have ht'2 : 2 * t' ^ 2 = t ^ 2 := by
          dsimp [t']; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        rw [show -2 * t' ^ 2 = -(2 * t' ^ 2) by ring, ht'2, neg_div]
        refine neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t)
          (mul_pos (sq_pos_of_pos hl_pos) (sq_pos_of_pos hg_pos)) ?_)
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg l)
    have hmain := complex_tail_of_re_im_bounds Finset.univ_nonempty F ht
      (hcomp (fun x ↦ (F x).re) (finLipschitzNorm_re_le F))
      (hcomp (fun x ↦ (F x).im) (finLipschitzNorm_im_le F))
    have hset : {x ∈ ((Finset.univ : Finset X) : Set X) |
        t ≤ ‖F x - (∑ y ∈ Finset.univ, F y) / (#(Finset.univ : Finset X) : ℂ)‖} =
        {x : X | t ≤ ‖F x - μ‖} := by ext x; simp [μ]
    rw [hset, card_univ] at hmain
    refine hmain.trans_eq ?_
    congr 2; dsimp [s]; ring

end MilmanSchechtmanConcentration

/-! ### 4. Partial-Permutation Hamming Metric Space -/

section HammingPartialPerm

/-- A **partial permutation** of `Fin M` of length `A` (an injection `Fin A ↪ Fin M`), equipped
with the Hamming metric counting coordinate disagreements. -/
@[ext]
structure HammingPartialPerm (M A : ℕ) where
  /-- The underlying injective map `Fin A ↪ Fin M`. -/
  toEmbedding : Fin A ↪ Fin M

/-- Function coercion evaluating a `HammingPartialPerm M A` at an index `j : Fin A`. -/
instance instCoeFunHammingPartialPerm (M A : ℕ) :
    CoeFun (HammingPartialPerm M A) (fun _ ↦ Fin A → Fin M) where
  coe π := π.toEmbedding

/-- Every `HammingPartialPerm` is injective as a map `Fin A → Fin M`. -/
lemma HammingPartialPerm.injective {M A : ℕ} (π : HammingPartialPerm M A) :
    Function.Injective π :=
  π.toEmbedding.injective

/-- Canonical equivalence between `HammingPartialPerm M A` and `Fin A ↪ Fin M`. -/
def hammingPartialPermEquivEmbedding (M A : ℕ) : HammingPartialPerm M A ≃ (Fin A ↪ Fin M) where
  toFun := HammingPartialPerm.toEmbedding
  invFun := HammingPartialPerm.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `HammingPartialPerm M A` inherited from `Fin A ↪ Fin M`. -/
instance instDecidableEqHammingPartialPerm (M A : ℕ) : DecidableEq (HammingPartialPerm M A) :=
  (hammingPartialPermEquivEmbedding M A).decidableEq

/-- `Fintype` instance on `HammingPartialPerm M A` inherited from `Fin A ↪ Fin M`. -/
noncomputable instance instFintypeHammingPartialPerm (M A : ℕ) : Fintype (HammingPartialPerm M A) :=
  Fintype.ofEquiv (Fin A ↪ Fin M) (hammingPartialPermEquivEmbedding M A).symm

/-- Canonical Hamming `MetricSpace` structure on `HammingPartialPerm M A`. -/
instance instMetricSpaceHammingPartialPerm (M A : ℕ) : MetricSpace (HammingPartialPerm M A) where
  dist π₁ π₂ := (#(Finset.univ.filter fun j : Fin A ↦ π₁ j ≠ π₂ j) : ℝ)
  dist_self π := by simp
  dist_comm π₁ π₂ := by simp [ne_comm]
  dist_triangle π₁ π₂ π₃ := by
    have hsub : Finset.univ.filter (fun j : Fin A ↦ π₁ j ≠ π₃ j) ⊆
        Finset.univ.filter (fun j : Fin A ↦ π₁ j ≠ π₂ j) ∪
          Finset.univ.filter (fun j : Fin A ↦ π₂ j ≠ π₃ j) := fun j hj ↦ by
      simp only [mem_union, mem_filter, mem_univ, true_and] at hj ⊢
      exact (hj.ne_or_ne (π₂ j)).imp_right Ne.symm
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  eq_of_dist_eq_zero {π₁ π₂} h := by
    refine HammingPartialPerm.ext (Function.Embedding.ext fun j ↦ ?_)
    have hempty := card_eq_zero.mp (by exact_mod_cast h :
      #(Finset.univ.filter fun i : Fin A ↦ π₁ i ≠ π₂ i) = 0)
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun i : Fin A ↦ π₁ i ≠ π₂ i) := by simp [hne]
    simp [hempty] at hmem

/-- Explicit Hamming distance formula on `HammingPartialPerm M A`. -/
@[simp]
lemma dist_hammingPartialPerm {M A : ℕ} (π₁ π₂ : HammingPartialPerm M A) :
    dist π₁ π₂ = (#(Finset.univ.filter fun j : Fin A ↦ π₁ j ≠ π₂ j) : ℝ) := rfl

/-- The cardinality of `HammingPartialPerm M A` is the falling factorial `M.descFactorial A`. -/
theorem card_hammingPartialPerm (M A : ℕ) :
    Fintype.card (HammingPartialPerm M A) = Nat.descFactorial M A := by
  rw [Fintype.card_congr (hammingPartialPermEquivEmbedding M A), Fintype.card_embedding_eq]; simp

/-- For `A ≤ M`, the cardinality of `HammingPartialPerm M A` equals `M! / (M - A)!`. -/
theorem card_hammingPartialPerm_eq_div {M A : ℕ} (hAM : A ≤ M) :
    Fintype.card (HammingPartialPerm M A) = M.factorial / (M - A).factorial := by
  rw [card_hammingPartialPerm, Nat.descFactorial_eq_div hAM]

/-- **Metric space length of partial permutations**: for `A ≤ M`, the Hamming metric space
`HammingPartialPerm M A` has metric space length at most `2 * √A`. -/
theorem hasMetricLengthAtMost_hammingPartialPerm {M A : ℕ} (hAM : A ≤ M) :
    HasMetricLengthAtMost (HammingPartialPerm M A) (2 * Real.sqrt (A : ℝ)) := by
  let cell : Fin (A + 1) → HammingPartialPerm M A → Finset (HammingPartialPerm M A) :=
    fun k π ↦ Finset.univ.filter (fun σ ↦ ∀ j : Fin A, j.1 < k.1 → σ j = π j)
  let P : Fin (A + 1) → Finset (Finset (HammingPartialPerm M A)) :=
    fun k ↦ Finset.univ.image (cell k)
  have hmem_self : ∀ k π, π ∈ cell k π := fun k π ↦ by simp [cell]
  have hcell_eq_of_mem : ∀ k π₁ π₂ σ, σ ∈ cell k π₁ → σ ∈ cell k π₂ → cell k π₁ = cell k π₂ := by
    intro k π₁ π₂ σ h₁ h₂
    have h₁' := (mem_filter.mp h₁).2; have h₂' := (mem_filter.mp h₂).2
    ext τ; simp only [cell, mem_filter, mem_univ, true_and]
    exact ⟨fun h j hj ↦ (h j hj).trans ((h₁' j hj).symm.trans (h₂' j hj)),
      fun h j hj ↦ (h j hj).trans ((h₂' j hj).symm.trans (h₁' j hj))⟩
  have hneX : Nonempty (HammingPartialPerm M A) := ⟨⟨Fin.castLEEmb hAM⟩⟩
  refine ⟨A, fun _ ↦ 2, P, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum : ∑ _k : Fin A, (2 : ℝ) ^ 2 = 2 ^ 2 * (A : ℝ) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · intro k
    refine ⟨fun C hC ↦ by rcases mem_image.mp hC with ⟨π, _, rfl⟩; exact ⟨π, hmem_self k π⟩,
      fun C₁ hC₁ C₂ hC₂ hneC ↦ by
        rw [mem_coe, mem_image] at hC₁ hC₂
        rcases hC₁ with ⟨π₁, _, rfl⟩; rcases hC₂ with ⟨π₂, _, rfl⟩
        change Disjoint (cell k π₁) (cell k π₂)
        rw [Finset.disjoint_left]
        exact fun σ h₁ h₂ ↦ hneC (hcell_eq_of_mem k π₁ π₂ σ h₁ h₂),
      fun π ↦ ⟨cell k π, mem_image_of_mem _ (mem_univ π), hmem_self k π⟩⟩
  · ext C; simp only [P, mem_image, mem_univ, true_and, mem_singleton]
    have hcell0 : ∀ π, cell 0 π = Finset.univ := fun π ↦ by ext σ; simp [cell]
    exact ⟨fun ⟨π, h⟩ ↦ h ▸ hcell0 π, fun h ↦ let ⟨π₀⟩ := hneX; ⟨π₀, h ▸ hcell0 π₀⟩⟩
  · intro C hC
    rcases mem_image.mp hC with ⟨π, _, rfl⟩
    have hsing : cell (Fin.last A) π = {π} := by
      ext σ; simp only [cell, mem_filter, mem_univ, true_and, mem_singleton, Fin.val_last]
      exact ⟨fun h ↦ HammingPartialPerm.ext (Function.Embedding.ext fun j ↦ h j j.2),
        fun h j _ ↦ by rw [h]⟩
    rw [hsing, card_singleton]
  · intro k C hC
    rcases mem_image.mp hC with ⟨π, _, rfl⟩
    refine ⟨cell k.castSucc π, mem_image_of_mem _ (mem_univ π), fun σ hσ ↦ ?_⟩
    simp only [cell, mem_filter, mem_univ, true_and, Fin.val_succ, Fin.val_castSucc] at hσ ⊢
    exact fun j hj ↦ hσ j (Nat.lt_succ_of_lt hj)
  · intro k B hB C₁ hC₁ C₂ hC₂ hC₁B hC₂B
    rcases mem_image.mp hB with ⟨π₀, _, rfl⟩
    rcases mem_image.mp hC₁ with ⟨π₁, _, rfl⟩
    rcases mem_image.mp hC₂ with ⟨π₂, _, rfl⟩
    have hpref : ∀ j : Fin A, j.1 < k.1 → π₁ j = π₂ j := fun j hj ↦
      ((mem_filter.mp (hC₁B (hmem_self _ π₁))).2 j hj).trans
        ((mem_filter.mp (hC₂B (hmem_self _ π₂))).2 j hj).symm
    set r : Fin M := π₁ k; set s : Fin M := π₂ k
    let τ : Equiv.Perm (Fin M) := Equiv.swap r s
    let φ : HammingPartialPerm M A → HammingPartialPerm M A :=
      fun σ ↦ ⟨σ.toEmbedding.trans τ.toEmbedding⟩
    have hφ_inv : ∀ σ, φ (φ σ) = σ := fun σ ↦ by ext j; simp [φ, τ]
    have hne_rs : ∀ j : Fin A, j.1 < k.1 → π₁ j ≠ r ∧ π₁ j ≠ s := fun j hj ↦ by
      have hjk : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
      exact ⟨fun h ↦ hjk (π₁.injective h), fun h ↦ hjk (π₂.injective ((hpref j hj).symm.trans h))⟩
    have hmap12 : ∀ σ ∈ cell k.succ π₁, φ σ ∈ cell k.succ π₂ := fun σ hσ ↦ by
      have hσ' := (mem_filter.mp hσ).2
      simp only [cell, mem_filter, mem_univ, true_and, Fin.val_succ] at hσ' ⊢
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · obtain ⟨hnr, hns⟩ := hne_rs j hlt
        change τ (σ j) = π₂ j
        rw [hσ' j (Nat.lt_succ_of_lt hlt), Equiv.swap_apply_of_ne_of_ne hnr hns, hpref j hlt]
      · have hjk : j = k := Fin.ext heq; subst hjk
        change τ (σ j) = π₂ j; rw [hσ' j (Nat.lt_succ_self _)]; simp [τ, r, s]
    have hmap21 : ∀ σ ∈ cell k.succ π₂, φ σ ∈ cell k.succ π₁ := fun σ hσ ↦ by
      have hσ' := (mem_filter.mp hσ).2
      simp only [cell, mem_filter, mem_univ, true_and, Fin.val_succ] at hσ' ⊢
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · obtain ⟨hnr, hns⟩ := hne_rs j hlt
        change τ (σ j) = π₁ j
        rw [hσ' j (Nat.lt_succ_of_lt hlt), ← hpref j hlt, Equiv.swap_apply_of_ne_of_ne hnr hns]
      · have hjk : j = k := Fin.ext heq; subst hjk
        change τ (σ j) = π₁ j; rw [hσ' j (Nat.lt_succ_self _)]; simp [τ, r, s]
    refine ⟨⟨fun x ↦ ⟨φ x.1, hmap12 x.1 x.2⟩, fun y ↦ ⟨φ y.1, hmap21 y.1 y.2⟩,
      fun x ↦ Subtype.ext (hφ_inv x.1), fun y ↦ Subtype.ext (hφ_inv y.1)⟩, fun x ↦ ?_⟩
    rw [dist_hammingPartialPerm]
    set D : Finset (Fin A) := Finset.univ.filter fun j : Fin A ↦ x.1 j ≠ φ x.1 j
    have himg : D.image (fun j : Fin A ↦ x.1 j) ⊆ ({r, s} : Finset (Fin M)) := fun y hy ↦ by
      rcases mem_image.mp hy with ⟨j, hjD, rfl⟩
      have hne : x.1 j ≠ τ (x.1 j) := (mem_filter.mp hjD).2
      rw [mem_insert, mem_singleton]; by_contra hnot; push Not at hnot
      exact hne (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2).symm
    have hcardD : #D ≤ 2 :=
      ((card_image_of_injective D x.1.injective).symm.le.trans (card_le_card himg)).trans
        card_le_two
    have hcardD_real : (#D : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hcardD
    simpa [D] using hcardD_real

/-- **Complex concentration on partial permutations**: for `A ≤ M`,
`F : HammingPartialPerm M A → ℂ`, and `t > 0`, the fraction of partial permutations deviating from
the mean of `F` by at least `t` is at most
`2 * exp (-t ^ 2 / (16 * A * finLipschitzNorm F ^ 2))`. -/
theorem hammingPartialPerm_concentration {M A : ℕ} (hAM : A ≤ M)
    (F : HammingPartialPerm M A → ℂ) {t : ℝ} (ht : 0 < t) :
    ((Set.ncard {π : HammingPartialPerm M A |
        t ≤ ‖F π - (∑ σ : HammingPartialPerm M A, F σ) /
          (Fintype.card (HammingPartialPerm M A) : ℂ)‖} : ℕ) : ℝ) /
        (Fintype.card (HammingPartialPerm M A) : ℝ) ≤
      2 * Real.exp (-t ^ 2 / (16 * (A : ℝ) * finLipschitzNorm F ^ 2)) := by
  refine (finset_concentration_of_hasMetricLengthAtMost
    (hasMetricLengthAtMost_hammingPartialPerm hAM) F ht).trans_eq ?_
  congr 2; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg A)]; ring

end HammingPartialPerm

/-! ### 5. Complex Swap-Lipschitz Concentration on `U.powersetCard q` -/

section ComplexSwapLipschitz

variable {V : Type*} [DecidableEq V]

/-- A complex-valued function `F` on `Finset V` is **`c`-swap-Lipschitz** on `U.powersetCard q`
if replacing any `u ∈ Q` by any `v ∈ U \ Q` changes `F Q` in norm by at most `c`. -/
def IsComplexSwapLipschitz (U : Finset V) (q : ℕ) (c : ℝ) (F : Finset V → ℂ) : Prop :=
  ∀ Q ∈ U.powersetCard q, ∀ u ∈ Q, ∀ v ∈ U \ Q, ‖F (insert v (Q.erase u)) - F Q‖ ≤ c

/-- Definitional unfolding of `IsComplexSwapLipschitz`. -/
lemma isComplexSwapLipschitz_def (U : Finset V) (q : ℕ) (c : ℝ) (F : Finset V → ℂ) :
    IsComplexSwapLipschitz U q c F =
      (∀ Q ∈ U.powersetCard q, ∀ u ∈ Q, ∀ v ∈ U \ Q,
        ‖F (insert v (Q.erase u)) - F Q‖ ≤ c) := by
  rfl

/-- Characterization of `IsComplexSwapLipschitz`. -/
@[simp, grind =]
lemma isComplexSwapLipschitz_iff {U : Finset V} {q : ℕ} {c : ℝ} {F : Finset V → ℂ} :
    IsComplexSwapLipschitz U q c F ↔
      ∀ Q ∈ U.powersetCard q, ∀ u ∈ Q, ∀ v ∈ U \ Q,
        ‖F (insert v (Q.erase u)) - F Q‖ ≤ c := by
  rfl

/-- Monotonicity of `IsComplexSwapLipschitz` in the swap bound `c`. -/
lemma IsComplexSwapLipschitz.mono {U : Finset V} {q : ℕ} {c c' : ℝ} {F : Finset V → ℂ}
    (hF : IsComplexSwapLipschitz U q c F) (hcc' : c ≤ c') :
    IsComplexSwapLipschitz U q c' F :=
  fun Q hQ u hu v hv ↦ (hF Q hQ u hu v hv).trans hcc'

/-- The real part of a `c`-swap-Lipschitz complex observable is `c`-swap-Lipschitz. -/
lemma IsComplexSwapLipschitz.re {U : Finset V} {q : ℕ} {c : ℝ} {F : Finset V → ℂ}
    (hF : IsComplexSwapLipschitz U q c F) :
    IsSwapLipschitz U q c (fun Q ↦ (F Q).re) := by
  rw [isSwapLipschitz_iff]
  intro Q hQ u hu v hv
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hF Q hQ u hu v hv)

/-- The imaginary part of a `c`-swap-Lipschitz complex observable is `c`-swap-Lipschitz. -/
lemma IsComplexSwapLipschitz.im {U : Finset V} {q : ℕ} {c : ℝ} {F : Finset V → ℂ}
    (hF : IsComplexSwapLipschitz U q c F) :
    IsSwapLipschitz U q c (fun Q ↦ (F Q).im) := by
  rw [isSwapLipschitz_iff]
  intro Q hQ u hu v hv
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (hF Q hQ u hu v hv)

/-- A `0`-swap-Lipschitz complex function on `U.powersetCard q` is constant on
`U.powersetCard q`. -/
private lemma IsComplexSwapLipschitz.eq_of_zero {U : Finset V} {q : ℕ} {F : Finset V → ℂ}
    (hF : IsComplexSwapLipschitz U q 0 F) {Q₁ Q₂ : Finset V}
    (hQ₁ : Q₁ ∈ U.powersetCard q) (hQ₂ : Q₂ ∈ U.powersetCard q) : F Q₁ = F Q₂ := by
  suffices ∀ k : ℕ, ∀ A ∈ U.powersetCard q, ∀ B ∈ U.powersetCard q,
      #(A \ B) = k → F A = F B from
    this #(Q₁ \ Q₂) Q₁ hQ₁ Q₂ hQ₂ rfl
  intro k
  induction k with
  | zero =>
    intro A hA B hB hk
    have hsub : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
    have hcard : #B ≤ #A := by rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2]
    rw [eq_of_subset_of_card_le hsub hcard]
  | succ k ih =>
    intro A hA B hB hk
    rcases mem_powersetCard.mp hA with ⟨hAU, hAc⟩
    rcases mem_powersetCard.mp hB with ⟨hBU, hBc⟩
    obtain ⟨u, hu⟩ : (A \ B).Nonempty := by rw [← card_pos, hk]; omega
    rcases mem_sdiff.mp hu with ⟨huA, huB⟩
    have hdiff_eq : #(B \ A) = #(A \ B) := by
      have h1 := card_sdiff_add_card_inter A B
      have h2 := card_sdiff_add_card_inter B A
      rw [inter_comm] at h2; omega
    obtain ⟨v, hv⟩ : (B \ A).Nonempty := by rw [← card_pos, hdiff_eq, hk]; omega
    rcases mem_sdiff.mp hv with ⟨hvB, hvA⟩
    set A' : Finset V := insert v (A.erase u)
    have hA' : A' ∈ U.powersetCard q := by
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact insert_subset_iff.mpr ⟨hBU hvB, (erase_subset u A).trans hAU⟩
      · have hv_not : v ∉ A.erase u := fun h ↦ hvA (mem_of_mem_erase h)
        have hq_pos : 1 ≤ q := by rw [← hAc]; exact card_pos.mpr ⟨u, huA⟩
        rw [card_insert_of_notMem hv_not, card_erase_of_mem huA, hAc]; omega
    have hstep : F A' = F A :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (hF A hA u huA v (mem_sdiff.mpr ⟨hBU hvB, hvA⟩)))
    have hsdiff : A' \ B = (A \ B).erase u := by
      ext x; simp only [A', mem_sdiff, mem_insert, mem_erase]
      refine ⟨fun ⟨hx, hxB⟩ ↦ ?_, fun ⟨hxu, hxA, hxB⟩ ↦ ⟨Or.inr ⟨hxu, hxA⟩, hxB⟩⟩
      exact hx.elim (fun h ↦ absurd (h ▸ hvB) hxB) fun ⟨hxu, hxA⟩ ↦ ⟨hxu, hxA, hxB⟩
    rw [← hstep, ih A' hA' B hB (by rw [hsdiff, card_erase_of_mem hu, hk]; omega)]

/-- **Complex swap-Lipschitz concentration on `U.powersetCard q`**: for `0 < q ≤ #U`, `0 ≤ c`,
`c`-swap-Lipschitz `F : Finset V → ℂ`, and `0 < t`, the fraction of `q`-subsets of `U` whose value
deviates from the mean of `F` by at least `t` is at most
`2 * exp (-t ^ 2 / (4 * q * c ^ 2))`. -/
theorem powersetCard_complex_concentration {U : Finset V} {q : ℕ} {c t : ℝ} {F : Finset V → ℂ}
    (hq : 0 < q) (hqU : q ≤ #U) (hc : 0 ≤ c) (hF : IsComplexSwapLipschitz U q c F) (ht : 0 < t) :
    ((Set.ncard {Q ∈ (U.powersetCard q : Set (Finset V)) |
        t ≤ ‖F Q - (∑ P ∈ U.powersetCard q, F P) / (#(U.powersetCard q) : ℂ)‖} : ℕ) : ℝ) /
        (#(U.powersetCard q) : ℝ) ≤
      2 * Real.exp (-t ^ 2 / (4 * (q : ℝ) * c ^ 2)) := by
  set Ω : Finset (Finset V) := U.powersetCard q
  have hΩ_ne : Ω.Nonempty := by
    rw [← card_pos, card_powersetCard]; exact Nat.choose_pos hqU
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨Q₀, hQ₀⟩ := hΩ_ne
    have hcard_neC : (#Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨Q₀, hQ₀⟩).ne'
    have hμ_eq : (∑ P ∈ Ω, F P) / (#Ω : ℂ) = F Q₀ := by
      rw [sum_congr rfl (fun P hP ↦ hF.eq_of_zero hP hQ₀), sum_const, nsmul_eq_mul,
        mul_comm, mul_div_cancel_right₀ _ hcard_neC]
    have hempty : {Q ∈ (Ω : Set (Finset V)) | t ≤ ‖F Q - (∑ P ∈ Ω, F P) / (#Ω : ℂ)‖} = ∅ := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hQ
      rw [hμ_eq, hF.eq_of_zero hQ hQ₀, sub_self, norm_zero]; exact ht
    rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_div]; positivity
  · set t' : ℝ := t / Real.sqrt 2
    set s : ℝ := t ^ 2 / ((q : ℝ) * c ^ 2)
    have ht'_nonneg : 0 ≤ t' := div_nonneg ht.le (Real.sqrt_nonneg 2)
    have hexp_eq : -2 * t' ^ 2 / ((q : ℝ) * c ^ 2) = -s := by
      dsimp [t', s]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hcomp : ∀ g : Finset V → ℝ, IsSwapLipschitz U q c g →
        ((Set.ncard {Q ∈ (Ω : Set (Finset V)) |
            t' ≤ |g Q - (∑ P ∈ Ω, g P) / (#Ω : ℝ)|} : ℕ) : ℝ) / (#Ω : ℝ) ≤
          2 * Real.exp (-s) := fun g hg ↦ by
      have hset : {Q ∈ (Ω : Set (Finset V)) | t' ≤ |g Q - (∑ P ∈ Ω, g P) / (#Ω : ℝ)|} =
          ((Ω.filter fun Q ↦ t' ≤ |g Q - (∑ P ∈ Ω, g P) / (#Ω : ℝ)| : Finset (Finset V)) :
            Set (Finset V)) := by ext Q; simp
      rw [hset, Set.ncard_coe_finset, ← hexp_eq]
      exact powersetCard_azuma_hoeffding hq hqU hc_pos hg ht'_nonneg
    refine (complex_tail_of_re_im_bounds hΩ_ne F ht (hcomp _ hF.re) (hcomp _ hF.im)).trans_eq ?_
    congr 2; dsimp [s]; ring

end ComplexSwapLipschitz

/-! ### 6. Nontrivial Witnesses -/

section Witnesses

/-- Concrete cardinality witness: `HammingPartialPerm 3 2` has `6` elements. -/
theorem card_hammingPartialPerm_three_two : Fintype.card (HammingPartialPerm 3 2) = 6 := by
  rw [card_hammingPartialPerm]; rfl

/-- Concrete metric-length witness: `HammingPartialPerm 3 2` has metric space length at most
`2 * √2`. -/
theorem hasMetricLengthAtMost_hammingPartialPerm_three_two :
    HasMetricLengthAtMost (HammingPartialPerm 3 2) (2 * Real.sqrt 2) := by
  simpa using hasMetricLengthAtMost_hammingPartialPerm (M := 3) (A := 2) (by decide)

/-- Concrete diameter witness: `HammingPartialPerm 3 2` has Hamming diameter `2`. -/
theorem diam_hammingPartialPerm_three_two :
    Metric.diam (Set.univ : Set (HammingPartialPerm 3 2)) = 2 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun π₁ _ π₂ _ ↦ ?_
    rw [dist_hammingPartialPerm]
    exact_mod_cast (card_le_univ (Finset.univ.filter fun j : Fin 2 ↦ π₁ j ≠ π₂ j)).trans_eq
      (Fintype.card_fin 2)
  · let π₁ : HammingPartialPerm 3 2 := ⟨Fin.castLEEmb (by decide : 2 ≤ 3)⟩
    let π₂ : HammingPartialPerm 3 2 :=
      ⟨(Fin.castLEEmb (by decide : 2 ≤ 3)).trans (Equiv.swap (0 : Fin 3) 1).toEmbedding⟩
    have hdist : dist π₁ π₂ = 2 := by
      rw [dist_hammingPartialPerm]
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ π₁ j ≠ π₂ j) = Finset.univ := by
        ext j; fin_cases j <;> decide
      rw [hfilt, card_univ, Fintype.card_fin]; norm_num
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ π₁) (Set.mem_univ π₂)

/-- Concrete non-constant Lipschitz witness on `HammingPartialPerm 3 2`: there exists a complex
observable with strictly positive `finLipschitzNorm`. -/
theorem exists_finLipschitzNorm_pos_hammingPartialPerm_three_two :
    ∃ F : HammingPartialPerm 3 2 → ℂ, 0 < finLipschitzNorm F := by
  refine ⟨fun π ↦ if π 0 = 0 then (1 : ℂ) else 0, ?_⟩
  let π₁ : HammingPartialPerm 3 2 := ⟨Fin.castLEEmb (by decide : 2 ≤ 3)⟩
  let π₂ : HammingPartialPerm 3 2 :=
    ⟨(Fin.castLEEmb (by decide : 2 ≤ 3)).trans (Equiv.swap (0 : Fin 3) 2).toEmbedding⟩
  have h1 : π₁ 0 = 0 := rfl
  have h2 : π₂ 0 ≠ 0 := by decide
  have hlip := norm_sub_le_finLipschitzNorm_mul_dist (fun π ↦ if π 0 = 0 then (1 : ℂ) else 0) π₁ π₂
  have hnorm : ‖(if π₁ 0 = 0 then (1 : ℂ) else 0) - (if π₂ 0 = 0 then (1 : ℂ) else 0)‖ = 1 := by
    simp [h1, h2]
  have hdist : dist π₁ π₂ = 1 := by
    rw [dist_hammingPartialPerm]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ π₁ j ≠ π₂ j) = {0} := by
      ext j; fin_cases j <;> decide
    rw [hfilt, card_singleton]; norm_num
  rw [hnorm, hdist, mul_one] at hlip
  linarith

/-- Positive non-vacuity witness for `IsComplexSwapLipschitz` on `Fin 3`. -/
theorem exists_isComplexSwapLipschitz_nontrivial :
    ∃ F : Finset (Fin 3) → ℂ, IsComplexSwapLipschitz Finset.univ 2 1 F := by
  refine ⟨fun Q ↦ (#(Q ∩ ({0, 1} : Finset (Fin 3))) : ℂ), fun Q hQ u hu v hv ↦ ?_⟩
  have hreal := (isSwapLipschitz_iff.mp
    (isSwapLipschitz_card_inter (Finset.univ : Finset (Fin 3)) {0, 1} 2)) Q hQ u hu v hv
  have hnorm : ‖((#(insert v (Q.erase u) ∩ ({0, 1} : Finset (Fin 3))) : ℕ) : ℂ) -
      ((#(Q ∩ ({0, 1} : Finset (Fin 3))) : ℕ) : ℂ)‖ =
      |((#(insert v (Q.erase u) ∩ ({0, 1} : Finset (Fin 3))) : ℕ) : ℝ) -
        ((#(Q ∩ ({0, 1} : Finset (Fin 3))) : ℕ) : ℝ)| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact hreal

/-- Negative separation witness for `IsComplexSwapLipschitz` on `Fin 3`. -/
theorem exists_not_isComplexSwapLipschitz_nontrivial :
    ∃ F : Finset (Fin 3) → ℂ, ¬ IsComplexSwapLipschitz Finset.univ 2 1 F := by
  refine ⟨fun Q ↦ if (0 : Fin 3) ∈ Q then (3 : ℂ) else 0, fun hF ↦ ?_⟩
  have hu : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have hle := hF {0, 1} (by decide) 0 hu 2 (by decide)
  simp [hu] at hle

end Witnesses

end ProbabilityTheory
