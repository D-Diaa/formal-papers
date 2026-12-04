/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Efremovič's Lemma, Uniform Continuity at a Set, and Boundedness-Preserving Maps

This module develops foundational metric-space and bornological infrastructure for studying
uniform continuity relative to subsets, uniform continuity on bounded sets, and boundedness-
preserving maps:

- **Efremovič's Lemma** (`Metric.exists_strictMono_efremovic_of_mul_le`,
  `Metric.exists_strictMono_efremovic`): given two sequences `(x n)` and `(y n)` in a
  pseudometric space uniformly separated by `ε ≥ 3 * c > 0`, there is a strictly increasing
  subsequence index `φ : ℕ → ℕ` such that `c ≤ dist (x (φ n)) (y (φ m))` for all `n, m`.
- **Uniform continuity at a set** (`Metric.UniformContinuousAtSet`): the Beer–Di Concilio
  uniform-modulus condition at every point of a subset `A ⊆ X` against arbitrary ambient points
  `x : X`, together with its calculus (monotonicity, union, composition, pointwise continuity,
  compactness criterion, and sequential failure characterization).
- **Uniform continuity on bounded sets** (`Metric.UniformContinuousOnBounded`): uniform
  continuity at every bounded subset, proved equivalent to `UniformContinuousOn` on every
  bounded subset and (on nonempty spaces) to uniform continuity at every open ball.
- **Boundedness-preserving maps** (`Bornology.IsBoundednessPreserving`): maps sending bounded
  subsets to bounded subsets, equivalent to `Bornology.comap_cobounded_le_iff` and preserving
  `Metric.UniformContinuousOnBounded` under composition.
- **Closed-range lemma for separated images**
  (`Metric.isClosed_range_of_tendsto_dist_zero_of_le_dist_image`): if `f` is continuous,
  `dist (x n) (y n) → 0`, and `dist (f (x n)) (f (y n)) ≥ ε > 0`, then `Set.range x` is closed.
- **Concrete sharpness witnesses on `ℝ`**: `x ↦ x ^ 2` separates `UniformContinuousOn` from
  `UniformContinuousAtSet` on `Set.range ((↑) : ℕ → ℝ)` and separates
  `UniformContinuousOnBounded` + `IsBoundednessPreserving` from global `UniformContinuous`.

## Main definitions

* `Metric.UniformContinuousAtSet`: uniform continuity of `f : X → Y` at a subset `A ⊆ X`.
* `Metric.UniformContinuousOnBounded`: uniform continuity of `f : X → Y` at every bounded subset.
* `Bornology.IsBoundednessPreserving`: maps between bornological spaces preserving bounded sets.

## Main results

* `Metric.exists_strictMono_efremovic_of_mul_le`, `Metric.exists_strictMono_efremovic`:
  Efremovič's subsequence-separation lemma for `3 * c ≤ ε` and specialized to `c = ε / 4`.
* `Metric.UniformContinuousAtSet.of_isCompact`, `Metric.not_uniformContinuousAtSet_iff_exists_seq`:
  compactness sufficiency and sequential failure characterization.
* `Metric.uniformContinuousOnBounded_iff_forall_isBounded_uniformContinuousOn`,
  `Metric.uniformContinuousOnBounded_iff_forall_ball`: equivalent formulations of uniform
  continuity on bounded sets.
* `Bornology.isBoundednessPreserving_iff_comap_cobounded_le`,
  `Metric.UniformContinuousOnBounded.comp_of_isBoundednessPreserving`: cobounded characterization
  of boundedness-preserving maps and composition of functions uniformly continuous on bounded sets.
* `Metric.isClosed_range_of_tendsto_dist_zero_of_le_dist_image`: closedness of `Set.range x` when
  `dist (x n) (y n) → 0` and continuous images stay uniformly separated.
* `Metric.uniformContinuousOn_sq_range_natCast`,
  `Metric.not_uniformContinuousAtSet_sq_range_natCast`,
  `Metric.uniformContinuousOnBounded_sq_real`,
  `Bornology.isBoundednessPreserving_sq_real`,
  `Metric.not_uniformContinuous_sq_real`: concrete sharpness witnesses on `ℝ`.

## References

* G. Beer and A. Di Concilio, *Uniform Continuity on Bounded Sets and the Attouch–Wets Topology*,
  Proc. Amer. Math. Soc. **112** (1991), 235–243, `doi:10.1090/s0002-9939-1991-1033956-1`.
* S. A. Naimpally and B. D. Warrack, *Proximity Spaces*, Cambridge Tracts in Mathematics,
  Cambridge University Press, 1970, `doi:10.1017/cbo9780511569364`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set
open scoped Topology

/-! ### Efremovič's Lemma -/

namespace Metric

section Efremovic

variable {X : Type*} [PseudoMetricSpace X]

private lemma exists_strictMono_efremovic_of_infinite {u v : ℕ → X} {ε c : ℝ}
    (h3 : 3 * c ≤ ε) (hsep : ∀ n, ε ≤ dist (u n) (v n))
    {k : ℕ} (hk : {n : ℕ | dist (u n) (v k) < c}.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n m, c ≤ dist (u (φ n)) (v (φ m)) := by
  let φ := Nat.nth (fun n ↦ dist (u n) (v k) < c)
  refine ⟨φ, Nat.nth_strictMono hk, fun n m ↦ ?_⟩
  have hn : dist (u (φ n)) (v k) < c := Nat.nth_mem_of_infinite hk n
  have hm : dist (u (φ m)) (v k) < c := Nat.nth_mem_of_infinite hk m
  have huu : dist (u (φ n)) (u (φ m)) < 2 * c := by
    linarith [dist_triangle_right (u (φ n)) (u (φ m)) (v k)]
  have htri := dist_triangle (u (φ m)) (u (φ n)) (v (φ m))
  rw [dist_comm (u (φ m)) (u (φ n))] at htri
  linarith [hsep (φ m)]

private lemma exists_strictMono_efremovic_of_finite {x y : ℕ → X} {ε c : ℝ}
    (hc : 0 < c) (h3 : 3 * c ≤ ε) (hsep : ∀ n, ε ≤ dist (x n) (y n))
    (hx : ∀ k, {n : ℕ | dist (x n) (y k) < c}.Finite)
    (hy : ∀ k, {n : ℕ | dist (y n) (x k) < c}.Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n m, c ≤ dist (x (φ n)) (y (φ m)) := by
  classical
  let F : ℕ → Finset ℕ := fun k ↦ ((hx k).union (hy k)).toFinset
  let step : ℕ → List ℕ := Nat.rec [0] fun _ prev ↦
    ((prev.foldr (fun a acc ↦ max acc (max a ((F a).sup id))) 0) + 1) :: prev
  have hstep_ne : ∀ r, step r ≠ [] := fun r ↦ by cases r <;> simp [step]
  let φ : ℕ → ℕ := fun r ↦ (step r).head (hstep_ne r)
  have hmem_step : ∀ {r i}, i ≤ r → φ i ∈ step r := by
    intro r
    induction r with
    | zero => intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; simp [φ, step]
    | succ r ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact List.head_mem (hstep_ne (r + 1))
      · exact List.mem_cons_of_mem _ (ih (Nat.le_of_lt_succ hlt))
  have hfold_ge : ∀ (l : List ℕ) (a : ℕ), a ∈ l →
      max a ((F a).sup id) ≤ l.foldr (fun b acc ↦ max acc (max b ((F b).sup id))) 0 := by
    intro l a ha
    induction l with
    | nil => cases ha
    | cons b bs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | habs
      · exact le_max_right _ _
      · exact (ih habs).trans (le_max_left _ _)
  have hgt : ∀ {i r}, i ≤ r → max (φ i) ((F (φ i)).sup id) < φ (r + 1) := fun hir ↦ by
    simpa [φ, step] using Nat.lt_succ_of_le (hfold_ge (step _) (φ _) (hmem_step hir))
  have hstrict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun _ ↦ (le_max_left _ _).trans_lt (hgt le_rfl)
  have hnotmem : ∀ {i j}, i < j → φ j ∉ F (φ i) := fun {i j} hij hmem ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
    have h1 : φ (r + 1) ≤ (F (φ i)).sup id := Finset.le_sup (f := id) hmem
    have h2 : (F (φ i)).sup id < φ (r + 1) :=
      (le_max_right _ _).trans_lt (hgt (Nat.le_of_lt_succ hij))
    omega
  refine ⟨φ, hstrict, fun n m ↦ ?_⟩
  rcases lt_trichotomy n m with hlt | rfl | hgt_nm
  · have hnot : φ m ∉ F (φ n) := hnotmem hlt
    simp only [F, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_lt] at hnot
    simpa [dist_comm] using hnot.2
  · linarith [hsep (φ n)]
  · have hnot : φ n ∉ F (φ m) := hnotmem hgt_nm
    simp only [F, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_lt] at hnot
    exact hnot.1

/-- **Efremovič's Lemma** (general separation constant): if two sequences `x, y : ℕ → X` in a
pseudometric space satisfy `ε ≤ dist (x n) (y n)` for every `n`, and `0 < c` with `3 * c ≤ ε`,
then there exists a strictly increasing `φ : ℕ → ℕ` such that `c ≤ dist (x (φ n)) (y (φ m))` for
all `n, m : ℕ`. -/
theorem exists_strictMono_efremovic_of_mul_le {x y : ℕ → X} {ε c : ℝ} (hc : 0 < c)
    (h3 : 3 * c ≤ ε) (hsep : ∀ n, ε ≤ dist (x n) (y n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n m, c ≤ dist (x (φ n)) (y (φ m)) := by
  classical
  -- Step 1: Handle an infinite neighborhood around some `y k`.
  by_cases hx : ∃ k, {n : ℕ | dist (x n) (y k) < c}.Infinite
  · obtain ⟨k, hk⟩ := hx
    exact exists_strictMono_efremovic_of_infinite h3 hsep hk
  -- Step 2: Handle the symmetric infinite neighborhood around some `x k`.
  by_cases hy : ∃ k, {n : ℕ | dist (y n) (x k) < c}.Infinite
  · obtain ⟨k, hk⟩ := hy
    obtain ⟨φ, hφ, hdist⟩ :=
      exists_strictMono_efremovic_of_infinite h3 (fun n ↦ by simpa [dist_comm] using hsep n) hk
    exact ⟨φ, hφ, fun n m ↦ by simpa [dist_comm] using hdist m n⟩
  -- Step 3: When all such sets are finite, construct `φ` greedily avoiding earlier fibers.
  push Not at hx hy
  exact exists_strictMono_efremovic_of_finite hc h3 hsep hx hy

/-- **Efremovič's Lemma** (standard `ε / 4` form): if `0 < ε` and `ε ≤ dist (x n) (y n)` for all
`n`, then there exists a strictly increasing `φ : ℕ → ℕ` such that
`ε / 4 ≤ dist (x (φ n)) (y (φ m))` for all `n, m : ℕ`. -/
theorem exists_strictMono_efremovic {x y : ℕ → X} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ n, ε ≤ dist (x n) (y n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n m, ε / 4 ≤ dist (x (φ n)) (y (φ m)) :=
  exists_strictMono_efremovic_of_mul_le (by positivity) (by linarith) hsep

end Efremovic

/-! ### Uniform Continuity at a Set -/

section UniformContinuousAtSet

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A function `f : X → Y` is *uniformly continuous at a set* `A ⊆ X` (in the sense of Beer and
Di Concilio) if for every `ε > 0` there exists `δ > 0` such that `dist (f a) (f x) < ε` whenever
`a ∈ A` and `dist a x < δ` (with `x` ranging over all of `X`, not only `A`). -/
@[expose]
def UniformContinuousAtSet (f : X → Y) (A : Set X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ a ∈ A, ∀ x : X, dist a x < δ → dist (f a) (f x) < ε

/-- Explicit equational unfolding of `Metric.UniformContinuousAtSet`. -/
lemma uniformContinuousAtSet_def (f : X → Y) (A : Set X) :
    UniformContinuousAtSet f A =
      (∀ ε > 0, ∃ δ > 0, ∀ a ∈ A, ∀ x : X, dist a x < δ → dist (f a) (f x) < ε) :=
  rfl

/-- Characterization of `Metric.UniformContinuousAtSet`. -/
@[simp, grind =]
theorem uniformContinuousAtSet_iff {f : X → Y} {A : Set X} :
    UniformContinuousAtSet f A ↔
      ∀ ε > 0, ∃ δ > 0, ∀ a ∈ A, ∀ x : X, dist a x < δ → dist (f a) (f x) < ε :=
  Iff.rfl

/-- Every globally uniformly continuous function is uniformly continuous at every subset. -/
theorem _root_.UniformContinuous.uniformContinuousAtSet {f : X → Y} (hf : UniformContinuous f)
    (A : Set X) : UniformContinuousAtSet f A := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  exact ⟨δ, hδ, fun _ _ _ hax ↦ h hax⟩

/-- Uniform continuity at a set `A` implies `UniformContinuousOn f A`. -/
theorem UniformContinuousAtSet.uniformContinuousOn {f : X → Y} {A : Set X}
    (hf : UniformContinuousAtSet f A) : UniformContinuousOn f A :=
  Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    exact ⟨δ, hδ, fun a ha x _ hax ↦ h a ha x hax⟩

/-- Uniform continuity at a set is antitone in the set argument. -/
theorem UniformContinuousAtSet.mono {f : X → Y} {A B : Set X}
    (hf : UniformContinuousAtSet f B) (hAB : A ⊆ B) : UniformContinuousAtSet f A := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun a ha x hax ↦ h a (hAB ha) x hax⟩

/-- If `f` is uniformly continuous at `A`, then `f` is continuous at every point `a ∈ A`. -/
theorem UniformContinuousAtSet.continuousAt {f : X → Y} {A : Set X}
    (hf : UniformContinuousAtSet f A) {a : X} (ha : a ∈ A) : ContinuousAt f a :=
  Metric.continuousAt_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    exact ⟨δ, hδ, fun x hxa ↦ by rw [dist_comm]; exact h a ha x (by rwa [dist_comm])⟩

/-- Every continuous function on a pseudometric space is uniformly continuous at every compact
subset (Heine–Cantor at a compact set). -/
theorem UniformContinuousAtSet.of_isCompact {f : X → Y} {A : Set X}
    (hf : Continuous f) (hA : IsCompact A) : UniformContinuousAtSet f A := fun ε hε ↦ by
  have hcov : ∀ a ∈ A, ∃ r > 0, ∀ x, dist x a < r → dist (f x) (f a) < ε / 2 := fun a _ ↦
    Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  choose r hrpos hr using hcov
  let U : A → Set X := fun a ↦ Metric.ball a.1 (r a.1 a.2 / 2)
  have hUcov : A ⊆ ⋃ a : A, U a := fun a ha ↦
    Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (half_pos (hrpos a ha))⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hA (fun _ ↦ Metric.isOpen_ball) hUcov
  refine ⟨δ, hδ, fun a ha x hax ↦ ?_⟩
  obtain ⟨⟨b, hb⟩, hsub⟩ := hleb a ha
  have ha_lt : dist a b < r b hb :=
    lt_trans (Metric.mem_ball.mp (hsub (Metric.mem_ball_self hδ))) (half_lt_self (hrpos b hb))
  have hx_lt : dist x b < r b hb :=
    lt_trans (Metric.mem_ball.mp (hsub (by simpa [Metric.mem_ball, dist_comm] using hax)))
      (half_lt_self (hrpos b hb))
  linarith [hr b hb a ha_lt, hr b hb x hx_lt, dist_triangle_right (f a) (f x) (f b)]

/-- Uniform continuity at a union of two sets follows from uniform continuity at each piece. -/
theorem UniformContinuousAtSet.union {f : X → Y} {A B : Set X}
    (hfA : UniformContinuousAtSet f A) (hfB : UniformContinuousAtSet f B) :
    UniformContinuousAtSet f (A ∪ B) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hfA ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hfB ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha x hax ↦ ?_⟩
  rcases ha with haA | haB
  · exact h₁ a haA x (lt_of_lt_of_le hax (min_le_left _ _))
  · exact h₂ a haB x (lt_of_lt_of_le hax (min_le_right _ _))

/-- Composition of functions uniformly continuous at sets: if `f` is uniformly continuous at `A`
and `g` is uniformly continuous at `f '' A`, then `g ∘ f` is uniformly continuous at `A`. -/
theorem UniformContinuousAtSet.comp {f : X → Y} {g : Y → Z} {A : Set X}
    (hg : UniformContinuousAtSet g (f '' A)) (hf : UniformContinuousAtSet f A) :
    UniformContinuousAtSet (g ∘ f) A := by
  intro ε hε
  obtain ⟨η, hη, hηg⟩ := hg ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf η hη
  refine ⟨δ, hδ, fun a ha x hax ↦ ?_⟩
  exact hηg (f a) ⟨a, ha, rfl⟩ (f x) (hδf a ha x hax)

/-- Sequential characterization of the failure of uniform continuity at a set `A`: `f` fails to be
uniformly continuous at `A` if and only if there exist `ε > 0` and sequences `a, x : ℕ → X` with
`a n ∈ A`, `dist (a n) (x n) < 1 / (n + 1)`, and `ε ≤ dist (f (a n)) (f (x n))` for all `n`. -/
theorem not_uniformContinuousAtSet_iff_exists_seq {f : X → Y} {A : Set X} :
    ¬ UniformContinuousAtSet f A ↔
      ∃ ε > 0, ∃ a x : ℕ → X, (∀ n, a n ∈ A) ∧
        (∀ n, dist (a n) (x n) < 1 / (n + 1 : ℝ)) ∧
        (∀ n, ε ≤ dist (f (a n)) (f (x n))) := by
  constructor
  · intro hnot
    rw [uniformContinuousAtSet_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfail⟩ := hnot
    have hex : ∀ n : ℕ, ∃ p : X × X,
        p.1 ∈ A ∧ dist p.1 p.2 < 1 / (n + 1 : ℝ) ∧ ε ≤ dist (f p.1) (f p.2) := by
      intro n
      obtain ⟨a, ha, x, hax, hfx⟩ := hfail (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨(a, x), ha, hax, hfx⟩
    choose p hpA hpdist hpsep using hex
    exact ⟨ε, hε, fun n ↦ (p n).1, fun n ↦ (p n).2, hpA, hpdist, hpsep⟩
  · rintro ⟨ε, hε, a, x, ha, hdist, hsep⟩ huc
    obtain ⟨δ, hδ, h⟩ := huc ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hlt : dist (a n) (x n) < δ := (hdist n).trans hn
    exact (not_le_of_gt (h (a n) (ha n) (x n) hlt)) (hsep n)

end UniformContinuousAtSet

/-! ### Uniform Continuity on Bounded Sets -/

section UniformContinuousOnBounded

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A function `f : X → Y` between pseudometric spaces is *uniformly continuous on bounded sets*
if it is uniformly continuous at every bounded subset `A ⊆ X`. -/
@[expose]
def UniformContinuousOnBounded (f : X → Y) : Prop :=
  ∀ A : Set X, Bornology.IsBounded A → UniformContinuousAtSet f A

/-- Explicit equational unfolding of `Metric.UniformContinuousOnBounded`. -/
lemma uniformContinuousOnBounded_def (f : X → Y) :
    UniformContinuousOnBounded f =
      (∀ A : Set X, Bornology.IsBounded A → UniformContinuousAtSet f A) :=
  rfl

/-- Characterization of `Metric.UniformContinuousOnBounded`. -/
@[simp, grind =]
theorem uniformContinuousOnBounded_iff {f : X → Y} :
    UniformContinuousOnBounded f ↔
      ∀ A : Set X, Bornology.IsBounded A → UniformContinuousAtSet f A :=
  Iff.rfl

/-- Every globally uniformly continuous function is uniformly continuous on bounded sets. -/
theorem _root_.UniformContinuous.uniformContinuousOnBounded {f : X → Y}
    (hf : UniformContinuous f) : UniformContinuousOnBounded f :=
  fun A _ ↦ hf.uniformContinuousAtSet A

/-- Every function uniformly continuous on bounded sets is continuous. -/
theorem UniformContinuousOnBounded.continuous {f : X → Y}
    (hf : UniformContinuousOnBounded f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun a ↦
    (hf {a} Bornology.isBounded_singleton).continuousAt (Set.mem_singleton a)

/-- A function between pseudometric spaces is uniformly continuous on bounded sets (in the
`UniformContinuousAtSet` sense) if and only if it is `UniformContinuousOn` every bounded subset. -/
theorem uniformContinuousOnBounded_iff_forall_isBounded_uniformContinuousOn {f : X → Y} :
    UniformContinuousOnBounded f ↔
      ∀ A : Set X, Bornology.IsBounded A → UniformContinuousOn f A := by
  refine ⟨fun hf A hA ↦ (hf A hA).uniformContinuousOn, fun hf A hA ε hε ↦ ?_⟩
  have hthick : Bornology.IsBounded (Metric.thickening 1 A) := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, _ha₀⟩
    · simp [Metric.thickening_empty]
    · obtain ⟨R, hR⟩ := hA.subset_closedBall a₀
      refine (Metric.isBounded_ball (x := a₀) (r := max R 0 + 2)).subset fun x hx ↦ ?_
      obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
      have haR : dist a a₀ ≤ R := Metric.mem_closedBall.mp (hR ha)
      rw [Metric.mem_ball]
      linarith [dist_triangle x a a₀, le_max_left R 0]
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp (hf (Metric.thickening 1 A) hthick) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun a ha x hax ↦ ?_⟩
  have hx_mem : x ∈ Metric.thickening 1 A :=
    Metric.mem_thickening_iff.mpr
      ⟨a, ha, by rw [dist_comm]; exact lt_of_lt_of_le hax (min_le_right _ _)⟩
  exact h a (Metric.self_subset_thickening one_pos A ha) x hx_mem
    (lt_of_lt_of_le hax (min_le_left _ _))

/-- On a pseudometric space with a chosen basepoint `x₀`, uniform continuity on bounded sets is
equivalent to uniform continuity at every open ball `Metric.ball x₀ R` (`R > 0`). -/
theorem uniformContinuousOnBounded_iff_forall_ball {f : X → Y} (x₀ : X) :
    UniformContinuousOnBounded f ↔ ∀ R > 0, UniformContinuousAtSet f (Metric.ball x₀ R) := by
  refine ⟨fun hf R _ ↦ hf (Metric.ball x₀ R) Metric.isBounded_ball, fun hf A hA ↦ ?_⟩
  obtain ⟨R, hR⟩ := hA.subset_ball x₀
  exact (hf (max R 1) (lt_of_lt_of_le one_pos (le_max_right R 1))).mono
    (hR.trans (Metric.ball_subset_ball (le_max_left R 1)))

end UniformContinuousOnBounded

end Metric

/-! ### Boundedness-Preserving Maps -/

namespace Bornology

section IsBoundednessPreserving

variable {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]

/-- A function `f : α → β` between bornological spaces is *boundedness-preserving* if it maps
every bounded subset of `α` to a bounded subset of `β`. -/
@[expose]
def IsBoundednessPreserving (f : α → β) : Prop :=
  ∀ A : Set α, IsBounded A → IsBounded (f '' A)

/-- Explicit equational unfolding of `Bornology.IsBoundednessPreserving`. -/
lemma isBoundednessPreserving_def (f : α → β) :
    IsBoundednessPreserving f = (∀ A : Set α, IsBounded A → IsBounded (f '' A)) :=
  rfl

/-- Characterization of `Bornology.IsBoundednessPreserving`. -/
@[simp, grind =]
theorem isBoundednessPreserving_iff {f : α → β} :
    IsBoundednessPreserving f ↔ ∀ A : Set α, IsBounded A → IsBounded (f '' A) :=
  Iff.rfl

/-- A function is boundedness-preserving if and only if the pullback of `cobounded β` is bounded
above by `cobounded α` (the defining condition of Mathlib's `LocallyBoundedMap`). -/
theorem isBoundednessPreserving_iff_comap_cobounded_le {f : α → β} :
    IsBoundednessPreserving f ↔ (cobounded β).comap f ≤ cobounded α :=
  (comap_cobounded_le_iff (f := f)).symm

/-- The identity map is boundedness-preserving. -/
theorem isBoundednessPreserving_id : IsBoundednessPreserving (id : α → α) :=
  fun _ hA ↦ by simpa using hA

/-- Constant functions are boundedness-preserving. -/
theorem isBoundednessPreserving_const (b : β) : IsBoundednessPreserving (fun _ : α ↦ b) :=
  fun _ _ ↦ isBounded_singleton.subset (by rintro _ ⟨_, _, rfl⟩; rfl)

/-- Composition of boundedness-preserving maps is boundedness-preserving. -/
theorem IsBoundednessPreserving.comp {f : α → β} {g : β → γ}
    (hg : IsBoundednessPreserving g) (hf : IsBoundednessPreserving f) :
    IsBoundednessPreserving (g ∘ f) :=
  fun A hA ↦ by simpa only [Set.image_comp] using hg (f '' A) (hf A hA)

/-- Every Lipschitz map between pseudometric spaces is boundedness-preserving. -/
theorem _root_.LipschitzWith.isBoundednessPreserving {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {K : NNReal} {f : X → Y}
    (hf : LipschitzWith K f) : IsBoundednessPreserving f :=
  fun _ hA ↦ hf.isBounded_image hA

/-- On a pseudometric space with a basepoint `x₀`, a map `f` is boundedness-preserving if and only
if the image of every open ball `Metric.ball x₀ R` (`R > 0`) is bounded. -/
theorem isBoundednessPreserving_iff_forall_ball {X : Type*} [PseudoMetricSpace X]
    {f : X → β} (x₀ : X) :
    IsBoundednessPreserving f ↔ ∀ R > 0, IsBounded (f '' Metric.ball x₀ R) := by
  refine ⟨fun hf R _ ↦ hf (Metric.ball x₀ R) Metric.isBounded_ball, fun hf A hA ↦ ?_⟩
  obtain ⟨R, hR⟩ := hA.subset_ball x₀
  exact (hf (max R 1) (lt_of_lt_of_le one_pos (le_max_right R 1))).subset
    (Set.image_mono (hR.trans (Metric.ball_subset_ball (le_max_left R 1))))

end IsBoundednessPreserving

end Bornology

namespace Metric

/-- If `f` is uniformly continuous on bounded sets and boundedness-preserving, and `g` is
uniformly continuous on bounded sets, then `g ∘ f` is uniformly continuous on bounded sets. -/
theorem UniformContinuousOnBounded.comp_of_isBoundednessPreserving {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Y} {g : Y → Z} (hg : UniformContinuousOnBounded g)
    (hf : UniformContinuousOnBounded f) (hfb : Bornology.IsBoundednessPreserving f) :
    UniformContinuousOnBounded (g ∘ f) :=
  fun A hA ↦ (hg (f '' A) (hfb A hA)).comp (hf A hA)

/-! ### Closed-Range Lemma for Separated Images -/

section ClosedRange

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- If `f : X → Y` is continuous on a `T1Space` pseudometric space `X`, `x, y : ℕ → X` satisfy
`dist (x n) (y n) → 0`, and their images stay uniformly separated
(`ε ≤ dist (f (x n)) (f (y n))` for some `ε > 0`), then `Set.range x` is closed in `X`. -/
theorem isClosed_range_of_tendsto_dist_zero_of_le_dist_image [T1Space X] {f : X → Y}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) {x y : ℕ → X}
    (hd : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0))
    (hsep : ∀ n, ε ≤ dist (f (x n)) (f (y n))) :
    IsClosed (Set.range x) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) (ε / 2) (half_pos hε)
  have hmem : ∀ᶠ n in atTop, dist (x n) (y n) < δ / 2 :=
    (Metric.tendsto_nhds.mp hd) (δ / 2) (half_pos hδ) |>.mono fun n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  have hnot_close : ∀ n ≥ N, δ / 2 ≤ dist (x n) z := fun n hn ↦ by
    by_contra hlt
    push Not at hlt
    have hfx : dist (f (x n)) (f z) < ε / 2 := hcont (hlt.trans (half_lt_self hδ))
    have hyz : dist (y n) z < δ := by
      have htri := dist_triangle (y n) (x n) z
      rw [dist_comm (y n) (x n)] at htri
      linarith [hN n hn]
    have hfy : dist (f (y n)) (f z) < ε / 2 := hcont hyz
    linarith [dist_triangle_right (f (x n)) (f (y n)) (f z), hsep n]
  have hfinite_mem : Set.range x ∩ Metric.ball z (δ / 2) ⊆ x '' (Finset.range N : Set ℕ) := by
    rintro _ ⟨⟨n, rfl⟩, hw⟩
    refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (hnot_close n hge) (Metric.mem_ball.mp hw)
  have hcl_ball : z ∈ closure (Set.range x ∩ Metric.ball z (δ / 2)) := by
    rw [Metric.mem_closure_iff] at hz ⊢
    intro r hr
    obtain ⟨w, hw, hzw⟩ := hz (min r (δ / 2)) (lt_min hr (half_pos hδ))
    have hwb : w ∈ Metric.ball z (δ / 2) :=
      Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_lt_of_le hzw (min_le_right _ _))
    exact ⟨w, ⟨hw, hwb⟩, lt_of_lt_of_le hzw (min_le_left _ _)⟩
  have hclosed_fin : IsClosed (x '' (Finset.range N : Set ℕ)) :=
    ((Finset.finite_toSet _).image x).isClosed
  obtain ⟨n, -, rfl⟩ := hclosed_fin.closure_eq ▸ closure_mono hfinite_mem hcl_ball
  exact Set.mem_range_self n

end ClosedRange

/-! ### Concrete Sharpness Witnesses on `ℝ` -/

section RealWitnesses

/-- Squaring `x ↦ x ^ 2` is `UniformContinuousOn` the discrete set `Set.range ((↑) : ℕ → ℝ)`. -/
theorem uniformContinuousOn_sq_range_natCast :
    UniformContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.range ((↑) : ℕ → ℝ)) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hdist
  have hnm : n = m := by
    rw [Real.dist_eq, abs_lt] at hdist
    have h1 : (n : ℤ) - (m : ℤ) < 1 := by exact_mod_cast hdist.2
    have h2 : (-1 : ℤ) < (n : ℤ) - (m : ℤ) := by exact_mod_cast hdist.1
    omega
  subst hnm
  simpa using hε

/-- Squaring `x ↦ x ^ 2` is NOT `UniformContinuousAtSet` on `Set.range ((↑) : ℕ → ℝ)`, showing
that `UniformContinuousOn` is strictly weaker than `UniformContinuousAtSet`. -/
theorem not_uniformContinuousAtSet_sq_range_natCast :
    ¬ UniformContinuousAtSet (fun x : ℝ ↦ x ^ 2) (Set.range ((↑) : ℕ → ℝ)) := by
  intro huc
  obtain ⟨δ, hδ, h⟩ := huc 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hdist : dist (n : ℝ) ((n : ℝ) + δ / 2) < δ := by
    rw [Real.dist_eq, show (n : ℝ) - ((n : ℝ) + δ / 2) = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ)]
    linarith
  have hlt := h (n : ℝ) (Set.mem_range_self n) ((n : ℝ) + δ / 2) hdist
  rw [Real.dist_eq, abs_sub_comm,
    show ((n : ℝ) + δ / 2) ^ 2 - (n : ℝ) ^ 2 = (n : ℝ) * δ + (δ / 2) ^ 2 by ring,
    abs_of_nonneg (by positivity)] at hlt
  have hnδ : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  nlinarith

/-- Squaring `x ↦ x ^ 2` on `ℝ` is uniformly continuous on bounded sets. -/
theorem uniformContinuousOnBounded_sq_real :
    UniformContinuousOnBounded (fun x : ℝ ↦ x ^ 2) := by
  rw [uniformContinuousOnBounded_iff_forall_ball (0 : ℝ)]
  intro R hR ε hε
  refine ⟨min 1 (ε / (2 * R + 2)), lt_min one_pos (by positivity), fun a ha x hax ↦ ?_⟩
  have haR : |a| < R := by simpa [Metric.mem_ball, Real.dist_eq] using ha
  have hax1 : |a - x| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hax) (min_le_left _ _)
  have haxε : |a - x| < ε / (2 * R + 2) :=
    lt_of_lt_of_le (by simpa [Real.dist_eq] using hax) (min_le_right _ _)
  have hsum : |a + x| ≤ 2 * R + 1 := by
    have hsub := abs_sub_abs_le_abs_sub x a
    rw [abs_sub_comm] at hsub
    linarith [abs_add_le a x]
  rw [Real.dist_eq, show a ^ 2 - x ^ 2 = (a + x) * (a - x) by ring, abs_mul]
  have hpos : 0 < 2 * R + 2 := by linarith
  have h1 : |a + x| * |a - x| ≤ (2 * R + 2) * |a - x| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h2 : (2 * R + 2) * |a - x| < ε := by
    simpa [mul_div_cancel₀ ε (ne_of_gt hpos)] using mul_lt_mul_of_pos_left haxε hpos
  linarith

/-- Squaring `x ↦ x ^ 2` on `ℝ` is boundedness-preserving. -/
theorem _root_.Bornology.isBoundednessPreserving_sq_real :
    Bornology.IsBoundednessPreserving (fun x : ℝ ↦ x ^ 2) := by
  rw [Bornology.isBoundednessPreserving_iff_forall_ball (0 : ℝ)]
  intro R _hR
  refine (Metric.isBounded_ball (x := (0 : ℝ)) (r := R ^ 2)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxR : |x| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hsq : x ^ 2 < R ^ 2 := by
    have := mul_lt_mul'' hxR hxR (abs_nonneg x) (abs_nonneg x)
    simpa [sq, abs_mul_abs_self] using this
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sq_nonneg x)] using hsq

/-- Squaring `x ↦ x ^ 2` on `ℝ` is NOT globally uniformly continuous, separating
`UniformContinuousOnBounded` + `IsBoundednessPreserving` from `UniformContinuous`. -/
theorem not_uniformContinuous_sq_real : ¬ UniformContinuous (fun x : ℝ ↦ x ^ 2) := fun huc ↦
  not_uniformContinuousAtSet_sq_range_natCast (huc.uniformContinuousAtSet _)

end RealWitnesses

end Metric
