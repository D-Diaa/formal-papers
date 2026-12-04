module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# Bourgain's Metric Embedding Theorem

This module formalizes Bourgain's theorem on low-distortion bi-Lipschitz embeddings of finite
metric spaces into finite-dimensional Euclidean space `ℓ₂` and `ℓ₁`.

## Main definitions

* `subsetDist`: the distance from a point `x : X` to a finite subset `A : Finset X` (defined to be
  `0` when `A = ∅`), providing 1-Lipschitz Fréchet coordinates.
* `ballRadius`: for a finite nonempty metric space `X`, the dyadic ball-growth radius `r_j(x)`
  defined as the least distance `r = dist x z` such that the closed ball around `x` of radius `r`
  contains at least `min (2 ^ j) |X|` points.
* `bernoulliWeight`: the product Bernoulli probability `p ^ |A| * (1 - p) ^ (|X| - |A|)` of a
  random subset `A ⊆ X` formed by including each point independently with probability `p`.
* `bourgainL1Embedding` and `bourgainL2Embedding`: the weighted Fréchet subset-distance embeddings
  into `WithLp 1 (Fin m → ℝ)` and `EuclideanSpace ℝ (Fin m)` obtained by averaging over the dyadic
  scales `j = 0, …, ⌊log₂ |X|⌋` and Bernoulli random subsets at probability `2 ^ (-(j + 1))`.

## Main results

* `bourgain_embedding_euclidean`: any `n`-point metric space (`n ≥ 2`) embeds into
finite-dimensional
  Euclidean space with bi-Lipschitz distortion at most `72 * Real.log n`.
* `bourgain_embedding_l1`: the same distortion bound holds for embedding into finite-dimensional
  `ℓ₁` space.
* `bourgain_embedding_universal`: existence of an explicit universal constant `C > 0` yielding
  `O(log n)` Euclidean distortion uniformly over all finite metric spaces with `n ≥ 2`.
* `bourgain_embedding_bilipschitz`: `LipschitzWith` / `AntilipschitzWith` formulation.
-/

namespace PaperLib.Geometry.Metric.BourgainEmbedding

universe u

section SubsetDist

variable {X : Type*} [MetricSpace X]

/-- Distance from a point `x` to a finite subset `A ⊆ X`, set to `0` when `A` is empty. -/
def subsetDist (x : X) (A : Finset X) : ℝ :=
  if h : A.Nonempty then A.inf' h (fun a => dist x a) else 0

@[simp]
lemma subsetDist_empty (x : X) : subsetDist x ∅ = 0 := by
  simp [subsetDist]

lemma subsetDist_nonneg (x : X) (A : Finset X) : 0 ≤ subsetDist x A := by
  unfold subsetDist
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).2 (fun a _ => dist_nonneg)
  · exact le_rfl

lemma subsetDist_le_dist {x a : X} {A : Finset X} (ha : a ∈ A) :
    subsetDist x A ≤ dist x a := by
  have hA : A.Nonempty := ⟨a, ha⟩
  simp only [subsetDist, dite_eq_left hA]
  exact Finset.inf'_le _ ha

lemma le_subsetDist_of_forall {x : X} {A : Finset X} {r : ℝ}
    (hA : A.Nonempty) (hr : ∀ a ∈ A, r ≤ dist x a) :
    r ≤ subsetDist x A := by
  simp only [subsetDist, dite_eq_left hA]
  exact (Finset.le_inf'_iff hA _).2 hr

/-- For every finite subset `A ⊆ X`, `x ↦ subsetDist x A` satisfies the one-sided 1-Lipschitz
inequality. -/
lemma subsetDist_sub_le (x y : X) (A : Finset X) :
    subsetDist x A - subsetDist y A ≤ dist x y := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha, hya⟩ := Finset.exists_mem_eq_inf' hA (fun a => dist y a)
    have h1 : subsetDist x A ≤ dist x a := subsetDist_le_dist ha
    have h2 : dist x a ≤ dist x y + dist y a := dist_triangle x y a
    have h3 : subsetDist y A = dist y a := by
      simp only [subsetDist, dite_eq_left hA, hya]
    linarith
  · simp only [subsetDist, dite_eq_right hA, sub_self, dist_nonneg]

/-- Every subset-distance map `x ↦ subsetDist x A` is 1-Lipschitz. -/
lemma abs_subsetDist_sub_le (x y : X) (A : Finset X) :
    |subsetDist x A - subsetDist y A| ≤ dist x y := by
  rw [abs_le]
  refine ⟨?_, subsetDist_sub_le x y A⟩
  have h := subsetDist_sub_le y x A
  rw [dist_comm] at h
  linarith

end SubsetDist

section BallGrowth

variable {X : Type*} [MetricSpace X] [Fintype X]

open Classical in
/-- The finite closed ball `{z ∈ X | dist x z ≤ r}`. -/
noncomputable def closedBallFinset (x : X) (r : ℝ) : Finset X :=
  Finset.univ.filter (fun z => dist x z ≤ r)

open Classical in
/-- The finite open ball `{z ∈ X | dist x z < r}`. -/
noncomputable def openBallFinset (x : X) (r : ℝ) : Finset X :=
  Finset.univ.filter (fun z => dist x z < r)

@[simp]
lemma mem_closedBallFinset {x z : X} {r : ℝ} :
    z ∈ closedBallFinset x r ↔ dist x z ≤ r := by
  simp [closedBallFinset]

@[simp]
lemma mem_openBallFinset {x z : X} {r : ℝ} :
    z ∈ openBallFinset x r ↔ dist x z < r := by
  simp [openBallFinset]

lemma openBallFinset_mono {x : X} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    openBallFinset x r₁ ⊆ openBallFinset x r₂ := by
  intro z hz
  simp only [mem_openBallFinset] at hz ⊢
  linarith

/-- Candidate radii `dist x z` whose closed ball around `x` contains at least
`min (2 ^ j) |X|` points. -/
noncomputable def radiusCandidates (x : X) (j : ℕ) : Finset ℝ :=
  (Finset.univ.filter (fun z : X =>
    min (2 ^ j) (Fintype.card X) ≤ (closedBallFinset x (dist x z)).card)).image
    (fun z => dist x z)

lemma radiusCandidates_nonempty [Nonempty X] (x : X) (j : ℕ) :
    (radiusCandidates x j).Nonempty := by
  obtain ⟨z, _, hz⟩ :=
    Finset.exists_max_image Finset.univ (fun z : X => dist x z) Finset.univ_nonempty
  refine ⟨dist x z, Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ z, ?_⟩, rfl⟩⟩
  have hball : closedBallFinset x (dist x z) = Finset.univ := by
    ext w
    simp [hz w (Finset.mem_univ w)]
  rw [hball, Finset.card_univ]
  exact min_le_right _ _

/-- The dyadic ball-growth radius `r_j(x)`, defined as the smallest distance `r = dist x z` such
that `|closedBallFinset x r| ≥ min (2 ^ j) |X|`. -/
noncomputable def ballRadius [Nonempty X] (x : X) (j : ℕ) : ℝ :=
  (radiusCandidates x j).min' (radiusCandidates_nonempty x j)

lemma ballRadius_mem_candidates [Nonempty X] (x : X) (j : ℕ) :
    ballRadius x j ∈ radiusCandidates x j :=
  Finset.min'_mem _ _

lemma ballRadius_nonneg [Nonempty X] (x : X) (j : ℕ) :
    0 ≤ ballRadius x j := by
  have hmem := ballRadius_mem_candidates x j
  simp only [radiusCandidates, Finset.mem_image] at hmem
  rcases hmem with ⟨z, _, hz⟩
  rw [← hz]
  exact dist_nonneg

lemma ballRadius_zero [Nonempty X] (x : X) :
    ballRadius x 0 = 0 := by
  apply le_antisymm _ (ballRadius_nonneg x 0)
  apply Finset.min'_le
  simp only [radiusCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨x, ?_, dist_self x⟩
  have hmem : x ∈ closedBallFinset x (dist x x) := by
    simp [mem_closedBallFinset]
  have hcard : 1 ≤ (closedBallFinset x (dist x x)).card :=
    Finset.card_pos.2 ⟨x, hmem⟩
  exact (min_le_left _ _).trans (by simpa using hcard)

/-- The closed ball of radius `ballRadius x j` around `x` contains at least
`min (2 ^ j) |X|` points. -/
lemma card_closedBallFinset_ballRadius_ge [Nonempty X] (x : X) (j : ℕ) :
    min (2 ^ j) (Fintype.card X) ≤ (closedBallFinset x (ballRadius x j)).card := by
  have hmem := ballRadius_mem_candidates x j
  simp only [radiusCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hmem
  rcases hmem with ⟨z, hz, hdist⟩
  rw [← hdist]
  exact hz

/-- The open ball of radius `ballRadius x j` around `x` contains strictly fewer than
`min (2 ^ j) |X|` points. -/
lemma card_openBallFinset_ballRadius_lt [Nonempty X] (x : X) (j : ℕ) :
    (openBallFinset x (ballRadius x j)).card < min (2 ^ j) (Fintype.card X) := by
  by_contra h
  push Not at h
  have hpos : 0 < min (2 ^ j) (Fintype.card X) :=
    lt_min (Nat.two_pow_pos j) Fintype.card_pos
  have hne : (openBallFinset x (ballRadius x j)).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hpos h)
  obtain ⟨z, hz, hz_max⟩ :=
    Finset.exists_max_image (openBallFinset x (ballRadius x j)) (fun w => dist x w) hne
  have hsub : openBallFinset x (ballRadius x j) ⊆ closedBallFinset x (dist x z) := by
    intro w hw
    exact mem_closedBallFinset.mpr (hz_max w hw)
  have hcard : min (2 ^ j) (Fintype.card X) ≤ (closedBallFinset x (dist x z)).card :=
    le_trans h (Finset.card_le_card hsub)
  have hmem : dist x z ∈ radiusCandidates x j := by
    simp only [radiusCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨z, hcard, rfl⟩
  have hle : ballRadius x j ≤ dist x z := Finset.min'_le _ _ hmem
  have hlt : dist x z < ballRadius x j := mem_openBallFinset.mp hz
  linarith

/-- Once `2 ^ j ≥ |X|`, the dyadic radius `ballRadius x j` covers all points of `X`. -/
lemma ballRadius_ge_dist_of_card_le [Nonempty X] (x y : X) {j : ℕ}
    (hj : Fintype.card X ≤ 2 ^ j) :
    dist x y ≤ ballRadius x j := by
  have hcard := card_closedBallFinset_ballRadius_ge x j
  rw [min_eq_right hj] at hcard
  have huniv : closedBallFinset x (ballRadius x j) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
  have hy : y ∈ closedBallFinset x (ballRadius x j) := by
    rw [huniv]
    exact Finset.mem_univ y
  exact mem_closedBallFinset.mp hy

end BallGrowth

section BernoulliSubsets

variable {X : Type*} [Fintype X]

/-- Product Bernoulli probability weight of a subset `A ⊆ X` when each element of `X` is included
independently with probability `p`. -/
def bernoulliWeight (p : ℝ) (A : Finset X) : ℝ :=
  p ^ A.card * (1 - p) ^ (Fintype.card X - A.card)

lemma bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset X) :
    0 ≤ bernoulliWeight p A := by
  unfold bernoulliWeight
  positivity

omit [Fintype X] in
/-- The Bernoulli weights over all subsets of any `U : Finset X` sum to `1`. -/
lemma sum_powerset_bernoulli (p : ℝ) (U : Finset X) :
    ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA hA'
      rw [Finset.mem_image] at hA'
      rcases hA' with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset X)) := by
      intro A hA B hB hAB
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      have := congrArg (fun S => S.erase a) hAB
      simpa [Finset.erase_insert haA, Finset.erase_insert haB] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 : ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ ((insert a U).card - A.card) =
        (1 - p) * ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hle : A.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
      have hcard : (insert a U).card - A.card = (U.card - A.card) + 1 := by
        rw [Finset.card_insert_of_notMem ha]
        omega
      rw [hcard, pow_succ]
      ring
    have h2 : ∑ A ∈ U.powerset,
        p ^ (insert a A).card * (1 - p) ^ ((insert a U).card - (insert a A).card) =
        p * ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haA]
      have hsub : U.card + 1 - (A.card + 1) = U.card - A.card := by omega
      rw [hsub, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

/-- The Bernoulli weights over all subsets `A : Finset X` form a probability distribution. -/
lemma sum_bernoulliWeight (p : ℝ) :
    ∑ A : Finset X, bernoulliWeight p A = 1 := by
  simpa only [Finset.powerset_univ, Finset.card_univ, bernoulliWeight] using
    sum_powerset_bernoulli p (Finset.univ : Finset X)

open Classical in
/-- The probability that a Bernoulli(`p`) random subset is disjoint from `D` is `(1 - p) ^ |D|`. -/
lemma sum_bernoulliWeight_disjoint (p : ℝ) (D : Finset X) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset X => Disjoint A D), bernoulliWeight p A =
      (1 - p) ^ D.card := by
  have hset : Finset.univ.filter (fun A : Finset X => Disjoint A D) = Dᶜ.powerset := by
    ext A
    simp [Finset.disjoint_left, Finset.subset_iff]
  rw [hset]
  have hcard : Dᶜ.card + D.card = Fintype.card X := Finset.card_compl_add_card D
  calc
    ∑ A ∈ Dᶜ.powerset, bernoulliWeight p A
      = ∑ A ∈ Dᶜ.powerset, (p ^ A.card * (1 - p) ^ (Dᶜ.card - A.card)) * (1 - p) ^ D.card := by
          refine Finset.sum_congr rfl (fun A hA => ?_)
          have hle : A.card ≤ Dᶜ.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
          have hexp : Fintype.card X - A.card = (Dᶜ.card - A.card) + D.card := by omega
          unfold bernoulliWeight
          rw [hexp, pow_add, mul_assoc]
    _ = (∑ A ∈ Dᶜ.powerset, p ^ A.card * (1 - p) ^ (Dᶜ.card - A.card)) * (1 - p) ^ D.card := by
          rw [Finset.sum_mul]
    _ = 1 * (1 - p) ^ D.card := by
          rw [sum_powerset_bernoulli]
    _ = (1 - p) ^ D.card := one_mul _

open Classical in
/-- For disjoint subsets `S, T ⊆ X`, the probability that a Bernoulli(`p`) random subset intersects
`S` and avoids `T` equals `(1 - (1 - p) ^ |S|) * (1 - p) ^ |T|`. -/
lemma sum_bernoulliWeight_inter_disjoint (p : ℝ) {S T : Finset X} (hST : Disjoint S T) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset X => (A ∩ S).Nonempty ∧ Disjoint A T),
        bernoulliWeight p A =
      (1 - (1 - p) ^ S.card) * (1 - p) ^ T.card := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun A : Finset X => (A ∩ S).Nonempty ∧ Disjoint A T))
      (Finset.univ.filter (fun A : Finset X => Disjoint A (S ∪ T))) := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hA2
    have hAS : Disjoint A S := (Finset.disjoint_union_right.1 hA2).1
    exact hA1.1.ne_empty (Finset.disjoint_iff_inter_eq_empty.1 hAS)
  have hunion :
      (Finset.univ.filter (fun A : Finset X => (A ∩ S).Nonempty ∧ Disjoint A T)) ∪
      (Finset.univ.filter (fun A : Finset X => Disjoint A (S ∪ T))) =
      Finset.univ.filter (fun A : Finset X => Disjoint A T) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.disjoint_union_right]
    simp only [Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty]
    tauto
  have hsum :
      (∑ A ∈ Finset.univ.filter (fun A : Finset X => (A ∩ S).Nonempty ∧ Disjoint A T),
          bernoulliWeight p A) +
      (∑ A ∈ Finset.univ.filter (fun A : Finset X => Disjoint A (S ∪ T)),
          bernoulliWeight p A) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset X => Disjoint A T),
          bernoulliWeight p A := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [sum_bernoulliWeight_disjoint, sum_bernoulliWeight_disjoint,
    Finset.card_union_of_disjoint hST, pow_add] at hsum
  rw [sub_mul, one_mul]
  linarith

end BernoulliSubsets

section ScaleProbabilities

/-- Dyadic inclusion probability `p_j = 2 ^ (-(j + 1))` at scale index `j : ℕ`. -/
noncomputable def scaleProb (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ (j + 1))⁻¹

lemma scaleProb_pos (j : ℕ) : 0 < scaleProb j := by
  unfold scaleProb
  positivity

lemma scaleProb_le_half (j : ℕ) : scaleProb j ≤ 1 / 2 := by
  rw [scaleProb, one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc
    (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 1 j)

lemma scaleProb_le_one (j : ℕ) : scaleProb j ≤ 1 :=
  (scaleProb_le_half j).trans (by norm_num)

/-- Elementary lower bound `(1 - 2 ^ (-(j + 1))) ^ (2 ^ (j + 1)) ≥ 1 / 4` via Bernoulli's
inequality. -/
lemma one_sub_scaleProb_pow_ge (j : ℕ) :
    (1 / 4 : ℝ) ≤ (1 - scaleProb j) ^ (2 ^ (j + 1)) := by
  have h1 : (1 / 2 : ℝ) ≤ (1 - scaleProb j) ^ (2 ^ j) := by
    have hge : (-2 : ℝ) ≤ -scaleProb j := by
      have := scaleProb_le_one j
      linarith
    have hpow := one_add_mul_le_pow hge (2 ^ j)
    have hval : 1 + ((2 ^ j : ℕ) : ℝ) * (-scaleProb j) = 1 / 2 := by
      unfold scaleProb
      push_cast
      rw [pow_succ]
      field_simp
      ring
    rw [hval, ← sub_eq_add_neg] at hpow
    exact hpow
  calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    _ ≤ ((1 - scaleProb j) ^ (2 ^ j)) ^ 2 := by gcongr
    _ = (1 - scaleProb j) ^ (2 ^ (j + 1)) := by
      rw [← pow_mul, pow_succ]

/-- Elementary upper bound `(1 - 2 ^ (-(j + 1))) ^ (2 ^ j) ≤ 2 / 3` via Bernoulli's inequality. -/
lemma one_sub_scaleProb_pow_le (j : ℕ) :
    (1 - scaleProb j) ^ (2 ^ j) ≤ 2 / 3 := by
  set t := scaleProb j
  have ht0 : 0 < t := scaleProb_pos j
  have ht1 : t ≤ 1 := scaleProb_le_one j
  have h1 : 1 - t ≤ 1 / (1 + t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : (1 - t) ^ (2 ^ j) ≤ (1 / (1 + t)) ^ (2 ^ j) :=
    pow_le_pow_left₀ (by linarith) h1 (2 ^ j)
  have hmul : ((2 ^ j : ℕ) : ℝ) * t = 1 / 2 := by
    simp only [t, scaleProb, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    field_simp
  have h3 : (3 / 2 : ℝ) ≤ (1 + t) ^ (2 ^ j) := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) (2 ^ j)
    linarith
  calc
    (1 - t) ^ (2 ^ j) ≤ (1 / (1 + t)) ^ (2 ^ j) := h2
    _ = 1 / (1 + t) ^ (2 ^ j) := one_div_pow _ _
    _ ≤ 1 / (3 / 2) := one_div_le_one_div_of_le (by norm_num) h3
    _ = 2 / 3 := by norm_num

/-- Uniform constant lower bound `1 / 12` on the probability of hitting a set of size `≥ 2 ^ j`
while avoiding a disjoint set of size `≤ 2 ^ (j + 1)` at sampling rate `2 ^ (-(j + 1))`. -/
lemma scale_event_prob_ge (j : ℕ) {a b : ℕ} (ha : 2 ^ j ≤ a) (hb : b ≤ 2 ^ (j + 1)) :
    (1 / 12 : ℝ) ≤ (1 - (1 - scaleProb j) ^ a) * (1 - scaleProb j) ^ b := by
  have hq0 : 0 ≤ 1 - scaleProb j := sub_nonneg.mpr (scaleProb_le_one j)
  have hq1 : 1 - scaleProb j ≤ 1 := by linarith [scaleProb_pos j]
  have h1 : (1 - scaleProb j) ^ a ≤ 2 / 3 :=
    (pow_le_pow_of_le_one hq0 hq1 ha).trans (one_sub_scaleProb_pow_le j)
  have h2 : (1 / 4 : ℝ) ≤ (1 - scaleProb j) ^ b :=
    (one_sub_scaleProb_pow_ge j).trans (pow_le_pow_of_le_one hq0 hq1 hb)
  nlinarith

end ScaleProbabilities

section ExpectedLowerBound

variable {X : Type*} [MetricSpace X] [Fintype X]

/-- Truncated dyadic ball-growth radius `min (ballRadius x j) (dist x y / 2)`. -/
noncomputable def truncRadius [Nonempty X] (x y : X) (j : ℕ) : ℝ :=
  min (ballRadius x j) (dist x y / 2)

lemma truncRadius_zero [Nonempty X] (x y : X) :
    truncRadius x y 0 = 0 := by
  unfold truncRadius
  rw [ballRadius_zero]
  exact min_eq_left (by positivity)

lemma truncRadius_top [Nonempty X] (x y : X) {t : ℕ} (ht : Fintype.card X ≤ 2 ^ t) :
    truncRadius x y t = dist x y / 2 := by
  unfold truncRadius
  have hle : dist x y ≤ ballRadius x t := ballRadius_ge_dist_of_card_le x y ht
  exact min_eq_right (by linarith [dist_nonneg (x := x) (y := y)])

/-- The truncated closed ball around `x` and truncated open ball around `y` are disjoint. -/
lemma disjoint_closedBall_openBall_trunc [Nonempty X] (x y : X) (j : ℕ) :
    Disjoint (closedBallFinset x (truncRadius x y j))
      (openBallFinset y (truncRadius y x (j + 1))) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rw [mem_closedBallFinset] at hzx
  rw [mem_openBallFinset] at hzy
  have h1 : truncRadius x y j ≤ dist x y / 2 := min_le_right _ _
  have h2 : truncRadius y x (j + 1) ≤ dist y x / 2 := min_le_right _ _
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm y x] at h2
  rw [dist_comm z y] at htri
  linarith

/-- One-sided lower bound on the expected distance gap at scale `j` in terms of the truncated
radii `truncRadius y x (j + 1) - truncRadius x y j`. -/
lemma expected_abs_diff_ge_one_side [Nonempty X] (x y : X) (j : ℕ)
    (hj : 2 ^ j ≤ Fintype.card X) :
    (1 / 12 : ℝ) * (truncRadius y x (j + 1) - truncRadius x y j) ≤
      ∑ A : Finset X, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| := by
  classical
  by_cases hpos : truncRadius y x (j + 1) - truncRadius x y j ≤ 0
  · have h1 : (1 / 12 : ℝ) * (truncRadius y x (j + 1) - truncRadius x y j) ≤ 0 := by linarith
    have h2 : 0 ≤ ∑ A : Finset X,
        bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| :=
      Finset.sum_nonneg (fun A _ =>
        mul_nonneg (bernoulliWeight_nonneg (scaleProb_pos j).le (scaleProb_le_one j) A)
          (abs_nonneg _))
    exact h1.trans h2
  · push Not at hpos
    have htrunc_lt : truncRadius x y j < dist x y / 2 := by
      have h1 : truncRadius y x (j + 1) ≤ dist y x / 2 := min_le_right _ _
      rw [dist_comm] at h1
      linarith
    have htrunc_eq : truncRadius x y j = ballRadius x j := by
      unfold truncRadius at htrunc_lt ⊢
      exact min_eq_left (by
        by_contra h
        push Not at h
        rw [min_eq_right h.le] at htrunc_lt
        exact lt_irrefl _ htrunc_lt)
    let S : Finset X := closedBallFinset x (truncRadius x y j)
    let T : Finset X := openBallFinset y (truncRadius y x (j + 1))
    let E : Finset (Finset X) :=
      Finset.univ.filter (fun A : Finset X => (A ∩ S).Nonempty ∧ Disjoint A T)
    have hST : Disjoint S T := disjoint_closedBall_openBall_trunc x y j
    have hS_card : 2 ^ j ≤ S.card := by
      have h := card_closedBallFinset_ballRadius_ge x j
      rw [min_eq_left hj, ← htrunc_eq] at h
      exact h
    have hT_card : T.card ≤ 2 ^ (j + 1) := by
      have hsub : T ⊆ openBallFinset y (ballRadius y (j + 1)) :=
        openBallFinset_mono (min_le_left _ _)
      have hlt := card_openBallFinset_ballRadius_lt y (j + 1)
      have hle1 : T.card ≤ (openBallFinset y (ballRadius y (j + 1))).card :=
        Finset.card_le_card hsub
      have hle2 : min (2 ^ (j + 1)) (Fintype.card X) ≤ 2 ^ (j + 1) := min_le_left _ _
      omega
    have hdiff : ∀ A ∈ E,
        truncRadius y x (j + 1) - truncRadius x y j ≤ |subsetDist x A - subsetDist y A| := by
      intro A hA
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rcases hA with ⟨⟨a, ha⟩, hdisj⟩
      rw [Finset.mem_inter] at ha
      have hA_nonempty : A.Nonempty := ⟨a, ha.1⟩
      have hxA : subsetDist x A ≤ truncRadius x y j := by
        have h1 : subsetDist x A ≤ dist x a := subsetDist_le_dist ha.1
        have h2 : dist x a ≤ truncRadius x y j := mem_closedBallFinset.mp ha.2
        linarith
      have hyA : truncRadius y x (j + 1) ≤ subsetDist y A := by
        apply le_subsetDist_of_forall hA_nonempty
        intro b hb
        have hbT : b ∉ T := Finset.disjoint_left.mp hdisj hb
        simp only [T, mem_openBallFinset, not_lt] at hbT
        exact hbT
      have hsub : truncRadius y x (j + 1) - truncRadius x y j ≤ subsetDist y A - subsetDist x A
          := by
        linarith
      exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have hprob : (1 / 12 : ℝ) ≤ ∑ A ∈ E, bernoulliWeight (scaleProb j) A := by
      rw [sum_bernoulliWeight_inter_disjoint (scaleProb j) hST]
      exact scale_event_prob_ge j hS_card hT_card
    have h1 : (1 / 12 : ℝ) * (truncRadius y x (j + 1) - truncRadius x y j) ≤
        (∑ A ∈ E, bernoulliWeight (scaleProb j) A) * (truncRadius y x (j
            + 1) - truncRadius x y j) :=
      mul_le_mul_of_nonneg_right hprob hpos.le
    rw [Finset.sum_mul] at h1
    have h2 : ∑ A ∈ E, bernoulliWeight (scaleProb j) A * (truncRadius y x (j
        + 1) - truncRadius x y j) ≤
        ∑ A ∈ E, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| :=
      Finset.sum_le_sum (fun A hA =>
        mul_le_mul_of_nonneg_left (hdiff A hA)
          (bernoulliWeight_nonneg (scaleProb_pos j).le (scaleProb_le_one j) A))
    have h3 : ∑ A ∈ E, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| ≤
        ∑ A : Finset X, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| :=
      Finset.sum_le_univ_sum_of_nonneg (fun A =>
        mul_nonneg (bernoulliWeight_nonneg (scaleProb_pos j).le (scaleProb_le_one j) A)
          (abs_nonneg _))
    exact h1.trans (h2.trans h3)

/-- Symmetrized lower bound at scale `j`, whose right-hand sides telescope across scales. -/
lemma expected_abs_diff_ge_symm [Nonempty X] (x y : X) (j : ℕ)
    (hj : 2 ^ j ≤ Fintype.card X) :
    (1 / 24 : ℝ) * ((truncRadius x y (j + 1) + truncRadius y x (j + 1)) -
        (truncRadius x y j + truncRadius y x j)) ≤
      ∑ A : Finset X, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| := by
  have h1 := expected_abs_diff_ge_one_side x y j hj
  have h2 : (1 / 12 : ℝ) * (truncRadius x y (j + 1) - truncRadius y x j) ≤
      ∑ A : Finset X, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| := by
    refine (expected_abs_diff_ge_one_side y x j hj).trans_eq ?_
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [abs_sub_comm]
  linarith

/-- Number of dyadic scales `⌊log₂ n⌋ + 1` used in the Bourgain embedding of an `n`-point space. -/
def numScales (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

lemma numScales_pos (n : ℕ) : 0 < numScales n :=
  Nat.succ_pos _

lemma two_pow_le_card_of_lt_numScales {n j : ℕ} (hn : 2 ≤ n) (hj : j < numScales n) :
    2 ^ j ≤ n := by
  have hj' : j ≤ Nat.log 2 n := by
    unfold numScales at hj
    omega
  exact (Nat.pow_le_pow_right (by norm_num) hj').trans (Nat.pow_log_le_self 2 (by omega))

lemma card_le_two_pow_numScales {n : ℕ} (_hn : 2 ≤ n) :
    n ≤ 2 ^ numScales n := by
  exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)

/-- Summing the expected subset-distance separation over all `numScales |X|` dyadic scales yields
at least `dist x y / 24`. -/
lemma sum_expected_abs_diff_ge [Nonempty X] (hcard : 2 ≤ Fintype.card X) (x y : X) :
    dist x y / 24 ≤
      ∑ j : Fin (numScales (Fintype.card X)),
        ∑ A : Finset X, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => ∑ A : Finset X, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A|)]
  have hsum :
      ∑ j ∈ Finset.range (numScales (Fintype.card X)),
        (1 / 24 : ℝ) * ((truncRadius x y (j + 1) + truncRadius y x (j + 1)) -
          (truncRadius x y j + truncRadius y x j)) ≤
      ∑ j ∈ Finset.range (numScales (Fintype.card X)),
        ∑ A : Finset X, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A| := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact expected_abs_diff_ge_symm x y j
      (two_pow_le_card_of_lt_numScales hcard (Finset.mem_range.mp hj))
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => truncRadius x y j + truncRadius y x j),
    truncRadius_zero, truncRadius_zero,
    truncRadius_top x y (card_le_two_pow_numScales hcard),
    truncRadius_top y x (card_le_two_pow_numScales hcard), dist_comm y x] at hsum
  linarith

/-- For every `n ≥ 2`, the number of dyadic scales satisfies `numScales n ≤ 3 * Real.log n`. -/
lemma numScales_le_three_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (numScales n : ℝ) ≤ 3 * Real.log n := by
  unfold numScales
  push_cast
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hpow
    simpa [Real.log_pow] using h
  have hlog2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hnonneg : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
  nlinarith

end ExpectedLowerBound

section BourgainEmbeddings

variable {X : Type*} [MetricSpace X] [Fintype X]

/-- Product index set `(scale, subset)` for the Fréchet / Bourgain embedding. -/
abbrev BourgainIdx (X : Type*) [Fintype X] : Type _ :=
  Fin (numScales (Fintype.card X)) × Finset X

/-- Dimension of the ambient `ℓ₁` / `ℓ₂` target space for the Bourgain embedding. -/
noncomputable def bourgainDim (X : Type*) [Fintype X] : ℕ :=
  Fintype.card (BourgainIdx X)

/-- Reindexing equivalence between `Fin (bourgainDim X)` and `BourgainIdx X`. -/
noncomputable def bourgainIdxEquiv (X : Type*) [Fintype X] :
    Fin (bourgainDim X) ≃ BourgainIdx X :=
  (Fintype.equivFin (BourgainIdx X)).symm

/-- Joint probability weight of the scale-subset pair `i = (j, A)` obtained by choosing a uniform
dyadic scale `j` and a Bernoulli(`2 ^ (-(j + 1))`) random subset `A`. -/
noncomputable def bourgainWeight (i : BourgainIdx X) : ℝ :=
  bernoulliWeight (scaleProb i.1) i.2 / (numScales (Fintype.card X) : ℝ)

omit [MetricSpace X] in
lemma bourgainWeight_nonneg (i : BourgainIdx X) :
    0 ≤ bourgainWeight i := by
  unfold bourgainWeight
  exact div_nonneg (bernoulliWeight_nonneg (scaleProb_pos i.1).le (scaleProb_le_one i.1) i.2)
    (Nat.cast_nonneg _)

omit [MetricSpace X] in
lemma sum_bourgainWeight :
    ∑ i : BourgainIdx X, bourgainWeight i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [bourgainWeight, ← Finset.sum_div, sum_bernoulliWeight, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.2 (numScales_pos _).ne')

/-- Coordinate function of the `ℓ₁` Bourgain Fréchet embedding. -/
noncomputable def bourgainL1Coord (x : X) : Fin (bourgainDim X) → ℝ :=
  fun k => bourgainWeight (bourgainIdxEquiv X k) * subsetDist x (bourgainIdxEquiv X k).2

/-- Coordinate function of the `ℓ₂` (Euclidean) Bourgain Fréchet embedding. -/
noncomputable def bourgainL2Coord (x : X) : Fin (bourgainDim X) → ℝ :=
  fun k =>
    Real.sqrt (bourgainWeight (bourgainIdxEquiv X k)) * subsetDist x (bourgainIdxEquiv X k).2

/-- The Bourgain Fréchet embedding of `X` into `ℓ₁^m = WithLp 1 (Fin m → ℝ)`. -/
noncomputable def bourgainL1Embedding (x : X) : WithLp 1 (Fin (bourgainDim X) → ℝ) :=
  WithLp.toLp 1 (bourgainL1Coord x)

/-- The Bourgain Fréchet embedding of `X` into Euclidean space `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def bourgainL2Embedding (x : X) : EuclideanSpace ℝ (Fin (bourgainDim X)) :=
  WithLp.toLp 2 (bourgainL2Coord x)

lemma norm_bourgainL1Embedding_sub (x y : X) :
    ‖bourgainL1Embedding x - bourgainL1Embedding y‖ =
      ∑ i : BourgainIdx X, bourgainWeight i * |subsetDist x i.2 - subsetDist y i.2| := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, PiLp.sub_apply, Real.norm_eq_abs]
  have hterm : ∀ k : Fin (bourgainDim X),
      |bourgainL1Embedding x k - bourgainL1Embedding y k| =
        bourgainWeight (bourgainIdxEquiv X k) *
          |subsetDist x (bourgainIdxEquiv X k).2 - subsetDist y (bourgainIdxEquiv X k).2| := by
    intro k
    change |bourgainL1Coord x k - bourgainL1Coord y k| = _
    unfold bourgainL1Coord
    rw [← mul_sub, abs_mul, abs_of_nonneg (bourgainWeight_nonneg _)]
  simp_rw [hterm]
  exact Equiv.sum_comp (bourgainIdxEquiv X)
    (fun i => bourgainWeight i * |subsetDist x i.2 - subsetDist y i.2|)

lemma norm_bourgainL2Embedding_sub_sq (x y : X) :
    ‖bourgainL2Embedding x - bourgainL2Embedding y‖ ^ 2 =
      ∑ i : BourgainIdx X, bourgainWeight i * (subsetDist x i.2 - subsetDist y i.2) ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  trans ∑ k : Fin (bourgainDim X),
      bourgainWeight (bourgainIdxEquiv X k) *
        (subsetDist x (bourgainIdxEquiv X k).2 - subsetDist y (bourgainIdxEquiv X k).2) ^ 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [bourgainL2Embedding, PiLp.sub_apply, bourgainL2Coord, Real.norm_eq_abs, sq_abs]
    rw [← mul_sub, mul_pow, Real.sq_sqrt (bourgainWeight_nonneg _)]
  · exact Equiv.sum_comp (bourgainIdxEquiv X)
      (fun i => bourgainWeight i * (subsetDist x i.2 - subsetDist y i.2) ^ 2)

/-- By Cauchy-Schwarz against the unit-mass probability weights `bourgainWeight`, the `ℓ₂`
embedding dominates the `ℓ₁` embedding pointwise on every pair of points. -/
lemma norm_bourgainL1Embedding_le_norm_bourgainL2Embedding (x y : X) :
    ‖bourgainL1Embedding x - bourgainL1Embedding y‖ ≤
      ‖bourgainL2Embedding x - bourgainL2Embedding y‖ := by
  have hsq :
      ‖bourgainL1Embedding x - bourgainL1Embedding y‖ ^ 2 ≤
        ‖bourgainL2Embedding x - bourgainL2Embedding y‖ ^ 2 := by
    rw [norm_bourgainL1Embedding_sub, norm_bourgainL2Embedding_sub_sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BourgainIdx X))
      (fun i => Real.sqrt (bourgainWeight i))
      (fun i => Real.sqrt (bourgainWeight i) * |subsetDist x i.2 - subsetDist y i.2|)
    have h1 :
        ∑ i : BourgainIdx X,
          Real.sqrt (bourgainWeight i) *
            (Real.sqrt (bourgainWeight i) * |subsetDist x i.2 - subsetDist y i.2|) =
          ∑ i : BourgainIdx X, bourgainWeight i * |subsetDist x i.2 - subsetDist y i.2| := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (bourgainWeight_nonneg i)]
    have h2 :
        ∑ i : BourgainIdx X, (Real.sqrt (bourgainWeight i)) ^ 2 = 1 := by
      rw [← sum_bourgainWeight (X := X)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact Real.sq_sqrt (bourgainWeight_nonneg i)
    have h3 :
        ∑ i : BourgainIdx X,
          (Real.sqrt (bourgainWeight i) * |subsetDist x i.2 - subsetDist y i.2|) ^ 2 =
          ∑ i : BourgainIdx X, bourgainWeight i * (subsetDist x i.2 - subsetDist y i.2) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_pow, Real.sq_sqrt (bourgainWeight_nonneg i), sq_abs]
    rw [h1, h2, h3, one_mul] at hcs
    exact hcs
  nlinarith [norm_nonneg (bourgainL1Embedding x - bourgainL1Embedding y),
    norm_nonneg (bourgainL2Embedding x - bourgainL2Embedding y)]

/-- The Euclidean Bourgain embedding is 1-Lipschitz (`‖f x - f y‖ ≤ dist x y`). -/
lemma norm_bourgainL2Embedding_sub_le_dist (x y : X) :
    ‖bourgainL2Embedding x - bourgainL2Embedding y‖ ≤ dist x y := by
  have hsq : ‖bourgainL2Embedding x - bourgainL2Embedding y‖ ^ 2 ≤ dist x y ^ 2 := by
    rw [norm_bourgainL2Embedding_sub_sq]
    calc
      ∑ i : BourgainIdx X, bourgainWeight i * (subsetDist x i.2 - subsetDist y i.2) ^ 2
          ≤ ∑ i : BourgainIdx X, bourgainWeight i * dist x y ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            refine mul_le_mul_of_nonneg_left ?_ (bourgainWeight_nonneg i)
            nlinarith [abs_le.mp (abs_subsetDist_sub_le x y i.2)]
      _ = (∑ i : BourgainIdx X, bourgainWeight i) * dist x y ^ 2 := by
            rw [Finset.sum_mul]
      _ = dist x y ^ 2 := by
            rw [sum_bourgainWeight, one_mul]
  by_contra h
  push Not at h
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- The `ℓ₁` Bourgain embedding is 1-Lipschitz (`‖g x - g y‖ ≤ dist x y`). -/
lemma norm_bourgainL1Embedding_sub_le_dist (x y : X) :
    ‖bourgainL1Embedding x - bourgainL1Embedding y‖ ≤ dist x y :=
  (norm_bourgainL1Embedding_le_norm_bourgainL2Embedding x y).trans
    (norm_bourgainL2Embedding_sub_le_dist x y)

/-- Lower bound on the `ℓ₁` Bourgain embedding distortion: at most `72 * Real.log |X|`. -/
lemma dist_div_le_norm_bourgainL1Embedding_sub (hcard : 2 ≤ Fintype.card X) (x y : X) :
    dist x y / (72 * Real.log (Fintype.card X)) ≤
      ‖bourgainL1Embedding x - bourgainL1Embedding y‖ := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hscales_pos : (0 : ℝ) < (numScales (Fintype.card X) : ℝ) :=
    Nat.cast_pos.mpr (numScales_pos _)
  have hscales_le : (numScales (Fintype.card X) : ℝ) ≤ 3 * Real.log (Fintype.card X) :=
    numScales_le_three_mul_log hcard
  have hsum := sum_expected_abs_diff_ge hcard x y
  calc
    dist x y / (72 * Real.log (Fintype.card X))
        = (dist x y / 24) / (3 * Real.log (Fintype.card X)) := by ring
    _ ≤ (dist x y / 24) / (numScales (Fintype.card X) : ℝ) :=
      div_le_div_of_nonneg_left (div_nonneg dist_nonneg (by norm_num)) hscales_pos hscales_le
    _ ≤ (∑ j : Fin (numScales (Fintype.card X)),
          ∑ A : Finset X, bernoulliWeight (scaleProb j) A * |subsetDist x A - subsetDist y A|) /
          (numScales (Fintype.card X) : ℝ) :=
      div_le_div_of_nonneg_right hsum hscales_pos.le
    _ = ‖bourgainL1Embedding x - bourgainL1Embedding y‖ := by
      rw [norm_bourgainL1Embedding_sub, Fintype.sum_prod_type]
      simp only [bourgainWeight, div_mul_eq_mul_div, ← Finset.sum_div]

/-- Lower bound on the Euclidean Bourgain embedding distortion: at most `72 * Real.log |X|`. -/
lemma dist_div_le_norm_bourgainL2Embedding_sub (hcard : 2 ≤ Fintype.card X) (x y : X) :
    dist x y / (72 * Real.log (Fintype.card X)) ≤
      ‖bourgainL2Embedding x - bourgainL2Embedding y‖ :=
  (dist_div_le_norm_bourgainL1Embedding_sub hcard x y).trans
    (norm_bourgainL1Embedding_le_norm_bourgainL2Embedding x y)

end BourgainEmbeddings

section HeadlineTheorems

/-- **Bourgain's Metric Embedding Theorem (Euclidean `ℓ₂` form)**: every finite metric space
`(X, d)` with `n = |X| ≥ 2` admits a 1-Lipschitz embedding into finite-dimensional Euclidean space
`EuclideanSpace ℝ (Fin m)` with distortion at most `72 * Real.log n`. -/
theorem bourgain_embedding_euclidean {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) :
    ∃ (m : ℕ) (f : X → EuclideanSpace ℝ (Fin m)),
      ∀ x y : X,
        dist x y / (72 * Real.log (Fintype.card X)) ≤ ‖f x - f y‖ ∧
        ‖f x - f y‖ ≤ dist x y :=
  ⟨bourgainDim X, bourgainL2Embedding, fun x y =>
    ⟨dist_div_le_norm_bourgainL2Embedding_sub hcard x y,
     norm_bourgainL2Embedding_sub_le_dist x y⟩⟩

/-- **Bourgain's Metric Embedding Theorem (`ℓ₁` form)**: every finite metric space `(X, d)` with
`n = |X| ≥ 2` admits a 1-Lipschitz embedding into finite-dimensional `ℓ₁` space
`WithLp 1 (Fin m → ℝ)` with distortion at most `72 * Real.log n`. -/
theorem bourgain_embedding_l1 {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) :
    ∃ (m : ℕ) (f : X → WithLp 1 (Fin m → ℝ)),
      ∀ x y : X,
        dist x y / (72 * Real.log (Fintype.card X)) ≤ ‖f x - f y‖ ∧
        ‖f x - f y‖ ≤ dist x y :=
  ⟨bourgainDim X, bourgainL1Embedding, fun x y =>
    ⟨dist_div_le_norm_bourgainL1Embedding_sub hcard x y,
     norm_bourgainL1Embedding_sub_le_dist x y⟩⟩

/-- **Bourgain's Metric Embedding Theorem (universal constant form)**: there exists an explicit
universal constant `C > 0` such that every finite metric space `(X, d)` with `n = |X| ≥ 2` embeds
into finite-dimensional Euclidean space with distortion at most `C * Real.log n`. -/
theorem bourgain_embedding_universal :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) [MetricSpace X] [Fintype X], 2 ≤ Fintype.card X →
        ∃ (m : ℕ) (f : X → EuclideanSpace ℝ (Fin m)),
          ∀ x y : X,
            dist x y / (C * Real.log (Fintype.card X)) ≤ ‖f x - f y‖ ∧
            ‖f x - f y‖ ≤ dist x y :=
  ⟨72, by norm_num, fun _ _ _ hcard => bourgain_embedding_euclidean hcard⟩

/-- **Bourgain's Metric Embedding Theorem (explicit coordinate form)**: every finite metric space
`(X, d)` with `n = |X| ≥ 2` admits a map `f : X → Fin m → ℝ` whose Euclidean distance
`√(∑ i, (f x i - f y i) ^ 2)` satisfies `d(x, y) / (72 * log n) ≤ ‖f x - f y‖₂ ≤ d(x, y)`. -/
theorem bourgain_embedding_coord {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) :
    ∃ (m : ℕ) (f : X → Fin m → ℝ),
      ∀ x y : X,
        dist x y / (72 * Real.log (Fintype.card X)) ≤
          Real.sqrt (∑ i : Fin m, (f x i - f y i) ^ 2) ∧
        Real.sqrt (∑ i : Fin m, (f x i - f y i) ^ 2) ≤ dist x y := by
  refine ⟨bourgainDim X, bourgainL2Coord, fun x y => ?_⟩
  have hnorm :
      ‖bourgainL2Embedding x - bourgainL2Embedding y‖ =
        Real.sqrt (∑ i : Fin (bourgainDim X),
          (bourgainL2Coord x i - bourgainL2Coord y i) ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [bourgainL2Embedding, Real.norm_eq_abs, sq_abs]
  rw [← hnorm]
  exact ⟨dist_div_le_norm_bourgainL2Embedding_sub hcard x y,
    norm_bourgainL2Embedding_sub_le_dist x y⟩

/-- **Bourgain's Metric Embedding Theorem (bi-Lipschitz form)**: every finite metric space `(X, d)`
with `n = |X| ≥ 2` admits a map `f : X → EuclideanSpace ℝ (Fin m)` that is `LipschitzWith 1` and
`AntilipschitzWith K` for `K = 72 * Real.log n`. -/
theorem bourgain_embedding_bilipschitz {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) :
    ∃ (m : ℕ) (f : X → EuclideanSpace ℝ (Fin m)) (K : NNReal),
      (K : ℝ) = 72 * Real.log (Fintype.card X) ∧
      LipschitzWith 1 f ∧ AntilipschitzWith K f := by
  have h1 : (1 : ℝ) < (Fintype.card X : ℝ) := by
    exact_mod_cast (by omega : 1 < Fintype.card X)
  have hlog : 0 < Real.log (Fintype.card X) := Real.log_pos h1
  have hKpos : 0 < 72 * Real.log (Fintype.card X) := by positivity
  refine ⟨bourgainDim X, bourgainL2Embedding, ⟨72 * Real.log (Fintype.card X), hKpos.le⟩,
    rfl, ?_, ?_⟩
  · refine lipschitzWith_iff_dist_le_mul.2 (fun x y => ?_)
    rw [dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_bourgainL2Embedding_sub_le_dist x y
  · refine antilipschitzWith_iff_le_mul_dist.2 (fun x y => ?_)
    rw [dist_eq_norm]
    have h := (div_le_iff₀ hKpos).1 (dist_div_le_norm_bourgainL2Embedding_sub hcard x y)
    change dist x y ≤ (72 * Real.log (Fintype.card X)) *
      ‖bourgainL2Embedding x - bourgainL2Embedding y‖
    linarith

end HeadlineTheorems

end PaperLib.Geometry.Metric.BourgainEmbedding
