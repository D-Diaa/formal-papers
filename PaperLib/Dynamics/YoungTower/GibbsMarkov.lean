module

public import PaperLib.Dynamics.Ergodic.MaximalLargeDeviations.YoungTower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Full-Branch Gibbs–Markov Maps and Symbolic Metrics on Young Towers

Foundations under standard Lean axioms for countable full-branch Gibbs–Markov maps, itinerary
separation times, symbolic ultrametrics, inverse-branch contraction, and the symbolic metric,
Lipschitz seminorm, distance-to-set function, and Lipschitz bump cutoffs on quotient Young towers.

## Main declarations

- Itinerary equivalence, separation time, and symbolic distance:
  `Dynamics.samePartitionPiece`, `Dynamics.separationTime`, `Dynamics.symbolicDist`,
  `Dynamics.le_separationTime_iff`, `Dynamics.natCast_le_separationTime_iff`,
  `Dynamics.min_separationTime_le`, `Dynamics.separationTime_of_samePartitionPiece`,
  `Dynamics.symbolicDist_le_max`, `Dynamics.symbolicDist_triangle`,
  `Dynamics.symbolicDist_of_samePartitionPiece`, `Dynamics.symbolicDist_le_pow_iff`,
  `Dynamics.le_separationTime_of_symbolicDist_lt`.
- Full-branch Gibbs–Markov maps: `Dynamics.IsFullBranchGibbsMarkov`,
  `Dynamics.IsFullBranchGibbsMarkov.nonempty_space`,
  `Dynamics.IsFullBranchGibbsMarkov.dist_le_one`,
  `Dynamics.IsFullBranchGibbsMarkov.inverseBranch`,
  `Dynamics.IsFullBranchGibbsMarkov.dist_inverseBranch`,
  `Dynamics.IsFullBranchGibbsMarkov.lipschitzWith_inverseBranch`,
  `Dynamics.IsFullBranchGibbsMarkov.continuous_inverseBranch`,
  `Dynamics.IsFullBranchGibbsMarkov.measurable_inverseBranch`,
  `Dynamics.IsFullBranchGibbsMarkov.separableSpace`.
- Quotient tower symbolic metric, Lipschitz space, and bump cutoffs:
  `Dynamics.towerSymbolicDist`, `Dynamics.towerSymbolicDist_triangle`,
  `Dynamics.IsTowerBounded`, `Dynamics.towerSupNorm`, `Dynamics.IsTowerSymbolicLip`,
  `Dynamics.towerLipConst`, `Dynamics.towerSymbolicNorm`, `Dynamics.towerInfDist`,
  `Dynamics.abs_towerInfDist_sub_le`, `Dynamics.measurable_towerInfDist`,
  `Dynamics.towerCutoff`, `Dynamics.towerSymbolicNorm_towerCutoff_le`,
  `Dynamics.measurable_towerCutoff`.
-/

@[expose] public section

open Function MeasureTheory Set PaperLib.Dynamics
open scoped ENNReal NNReal

namespace Dynamics

/-! ### Itinerary Equivalence, Separation Time, and Symbolic Distance -/

section SymbolicUltrametric

variable {Q J : Type*}

/-- Two points `x, y : Q` lie in the same piece of a family `P : J → Set Q`. -/
def samePartitionPiece (P : J → Set Q) (x y : Q) : Prop :=
  ∃ j : J, x ∈ P j ∧ y ∈ P j

lemma samePartitionPiece_def (P : J → Set Q) (x y : Q) :
    samePartitionPiece P x y ↔ ∃ j : J, x ∈ P j ∧ y ∈ P j := Iff.rfl

lemma samePartitionPiece_symm {P : J → Set Q} {x y : Q} (h : samePartitionPiece P x y) :
    samePartitionPiece P y x :=
  let ⟨j, hx, hy⟩ := h; ⟨j, hy, hx⟩

lemma samePartitionPiece_comm (P : J → Set Q) (x y : Q) :
    samePartitionPiece P x y ↔ samePartitionPiece P y x :=
  ⟨samePartitionPiece_symm, samePartitionPiece_symm⟩

lemma samePartitionPiece_self {P : J → Set Q} (hU : (⋃ j, P j) = Set.univ) (x : Q) :
    samePartitionPiece P x x := by
  have hx : x ∈ ⋃ j, P j := hU ▸ Set.mem_univ x
  rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
  exact ⟨j, hj, hj⟩

lemma samePartitionPiece_trans {P : J → Set Q} (hdisj : Pairwise (Disjoint on P)) {x y z : Q}
    (hxy : samePartitionPiece P x y) (hyz : samePartitionPiece P y z) :
    samePartitionPiece P x z := by
  rcases hxy with ⟨i, hx, hyi⟩
  rcases hyz with ⟨j, hyj, hz⟩
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hyi hyj
  exact ⟨i, hx, hij ▸ hz⟩

/-- The symbolic separation time `s(x, y) ∈ ℕ∞` of `x` and `y` under `(f, P)`: the least
`k : ℕ` where `f^[k] x` and `f^[k] y` do not lie in the same piece of `P`, or `⊤` if no such
`k` exists. -/
noncomputable def separationTime (f : Q → Q) (P : J → Set Q) (x y : Q) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ ¬ samePartitionPiece P (f^[k] x) (f^[k] y) }

lemma separationTime_def (f : Q → Q) (P : J → Set Q) (x y : Q) :
    separationTime f P x y =
      sInf { n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ ¬ samePartitionPiece P (f^[k] x) (f^[k] y) } := rfl

lemma le_separationTime_iff {f : Q → Q} {P : J → Set Q} {x y : Q} {n : ℕ∞} :
    n ≤ separationTime f P x y ↔
      ∀ k : ℕ, (k : ℕ∞) < n → samePartitionPiece P (f^[k] x) (f^[k] y) := by
  rw [separationTime_def, le_sInf_iff]
  constructor
  · intro h k hk
    by_contra hsep
    exact not_le_of_gt hk (h (k : ℕ∞) ⟨k, rfl, hsep⟩)
  · rintro h m ⟨k, rfl, hsep⟩
    by_contra hlt
    exact hsep (h k (lt_of_not_ge hlt))

/-- Finite separation-time characterization: `(N : ℕ∞) ≤ separationTime f P x y` iff `f^[k] x`
and `f^[k] y` lie in the same piece of `P` for every `k < N`. -/
lemma natCast_le_separationTime_iff {f : Q → Q} {P : J → Set Q} {x y : Q} {N : ℕ} :
    (N : ℕ∞) ≤ separationTime f P x y ↔
      ∀ k < N, samePartitionPiece P (f^[k] x) (f^[k] y) := by
  rw [le_separationTime_iff]
  exact ⟨fun h k hk ↦ h k (Nat.cast_lt.mpr hk), fun h k hk ↦ h k (Nat.cast_lt.mp hk)⟩

lemma separationTime_eq_top_iff {f : Q → Q} {P : J → Set Q} {x y : Q} :
    separationTime f P x y = ⊤ ↔ ∀ k : ℕ, samePartitionPiece P (f^[k] x) (f^[k] y) := by
  rw [← top_le_iff, le_separationTime_iff]
  exact ⟨fun h k ↦ h k (WithTop.coe_lt_top k), fun h k _ ↦ h k⟩

lemma separationTime_self {f : Q → Q} {P : J → Set Q} (hU : (⋃ j, P j) = Set.univ) (x : Q) :
    separationTime f P x x = ⊤ :=
  separationTime_eq_top_iff.mpr fun k ↦ samePartitionPiece_self hU (f^[k] x)

lemma separationTime_symm (f : Q → Q) (P : J → Set Q) (x y : Q) :
    separationTime f P x y = separationTime f P y x := by
  apply le_antisymm <;> rw [le_separationTime_iff] <;>
    exact fun k hk ↦ samePartitionPiece_symm ((le_separationTime_iff.mp le_rfl) k hk)

/-- Ultrametric separation-time inequality for a pairwise disjoint partition family. -/
theorem min_separationTime_le {f : Q → Q} {P : J → Set Q}
    (hdisj : Pairwise (Disjoint on P)) (x y z : Q) :
    min (separationTime f P x y) (separationTime f P y z) ≤ separationTime f P x z := by
  rw [le_separationTime_iff]
  intro k hk
  exact samePartitionPiece_trans hdisj
    (le_separationTime_iff.mp le_rfl k (lt_of_lt_of_le hk (min_le_left _ _)))
    (le_separationTime_iff.mp le_rfl k (lt_of_lt_of_le hk (min_le_right _ _)))

/-- Shift identity for separation time: if `x` and `y` lie in the same piece of `P`, then
`separationTime f P x y = 1 + separationTime f P (f x) (f y)`. -/
theorem separationTime_of_samePartitionPiece {f : Q → Q} {P : J → Set Q} {x y : Q}
    (hxy : samePartitionPiece P x y) :
    separationTime f P x y = 1 + separationTime f P (f x) (f y) := by
  apply le_antisymm
  · cases h : separationTime f P x y with
    | top =>
      have htop : separationTime f P (f x) (f y) = ⊤ := by
        rw [separationTime_eq_top_iff]
        intro k
        have hstep := (separationTime_eq_top_iff.mp h) (k + 1)
        simpa [Function.iterate_succ_apply] using hstep
      rw [htop, add_top]
    | coe n =>
      cases n with
      | zero =>
        exfalso
        have h1 : (1 : ℕ∞) ≤ separationTime f P x y := by
          rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, natCast_le_separationTime_iff]
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          simpa using hxy
        rw [h] at h1
        exact absurd h1 (by decide)
      | succ m =>
        have hle : (m : ℕ∞) ≤ separationTime f P (f x) (f y) := by
          rw [natCast_le_separationTime_iff]
          intro k hk
          have hstep := (natCast_le_separationTime_iff.mp h.ge) (k + 1) (by omega)
          simpa [Function.iterate_succ_apply] using hstep
        have hsucc : ((m + 1 : ℕ) : ℕ∞) = 1 + (m : ℕ∞) := by
          rw [Nat.cast_add, Nat.cast_one, add_comm]
        rw [hsucc]
        exact add_le_add_right hle 1
  · rw [le_separationTime_iff]
    intro k hk
    cases k with
    | zero => simpa using hxy
    | succ m =>
      have hm : (m : ℕ∞) < separationTime f P (f x) (f y) := by
        cases hs : separationTime f P (f x) (f y) with
        | top => exact WithTop.coe_lt_top m
        | coe r =>
          rw [hs] at hk
          have hcast : ((m + 1 : ℕ) : ℕ∞) < ((1 + r : ℕ) : ℕ∞) := by
            simpa [Nat.cast_add] using hk
          have hlt : m + 1 < 1 + r := Nat.cast_lt.mp hcast
          exact Nat.cast_lt.mpr (by omega)
      simpa [Function.iterate_succ_apply] using le_separationTime_iff.mp le_rfl m hm

/-- Symbolic distance `d_β(x, y)` associated with `(f, P)` and contraction parameter `β : ℝ`:
`0` if `separationTime f P x y = ⊤`, and `β ^ n` if `separationTime f P x y = n`. -/
noncomputable def symbolicDist (f : Q → Q) (P : J → Set Q) (β : ℝ) (x y : Q) : ℝ :=
  match separationTime f P x y with
  | ⊤ => 0
  | (n : ℕ) => β ^ n

lemma symbolicDist_def (f : Q → Q) (P : J → Set Q) (β : ℝ) (x y : Q) :
    symbolicDist f P β x y =
      match separationTime f P x y with
      | ⊤ => 0
      | (n : ℕ) => β ^ n := rfl

lemma symbolicDist_self {f : Q → Q} {P : J → Set Q} (hU : (⋃ j, P j) = Set.univ)
    (β : ℝ) (x : Q) : symbolicDist f P β x x = 0 := by
  rw [symbolicDist_def, separationTime_self hU x]; rfl

lemma symbolicDist_symm (f : Q → Q) (P : J → Set Q) (β : ℝ) (x y : Q) :
    symbolicDist f P β x y = symbolicDist f P β y x := by
  rw [symbolicDist_def, symbolicDist_def, separationTime_symm]

lemma symbolicDist_nonneg {f : Q → Q} {P : J → Set Q} {β : ℝ} (hβ : 0 ≤ β) (x y : Q) :
    0 ≤ symbolicDist f P β x y := by
  rw [symbolicDist_def]
  cases separationTime f P x y with
  | top => exact le_rfl
  | coe n => exact pow_nonneg hβ n

lemma symbolicDist_le_one {f : Q → Q} {P : J → Set Q} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x y : Q) : symbolicDist f P β x y ≤ 1 := by
  rw [symbolicDist_def]
  cases separationTime f P x y with
  | top => exact zero_le_one
  | coe n => exact pow_le_one₀ hβ0 hβ1

lemma symbolicDist_eq_zero_iff {f : Q → Q} {P : J → Set Q} {β : ℝ} (hβ0 : 0 < β) (x y : Q) :
    symbolicDist f P β x y = 0 ↔ separationTime f P x y = ⊤ := by
  rw [symbolicDist_def]
  cases h : separationTime f P x y with
  | top => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | coe n => simp [(pow_pos hβ0 n).ne']

/-- Monotone correspondence between `symbolicDist f P β x y ≤ β ^ N` and
`(N : ℕ∞) ≤ separationTime f P x y` for `0 < β < 1`. -/
theorem symbolicDist_le_pow_iff {f : Q → Q} {P : J → Set Q} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (x y : Q) (N : ℕ) :
    symbolicDist f P β x y ≤ β ^ N ↔ (N : ℕ∞) ≤ separationTime f P x y := by
  rw [symbolicDist_def]
  cases h : separationTime f P x y with
  | top => exact ⟨fun _ ↦ le_top, fun _ ↦ pow_nonneg hβ0.le N⟩
  | coe n =>
    simp only [Nat.cast_le]
    constructor
    · intro hle
      by_contra hlt
      have hlt' : n < N := lt_of_not_ge hlt
      exact not_lt_of_ge hle (pow_lt_pow_right_of_lt_one₀ hβ0 hβ1 hlt')
    · intro hle
      exact pow_le_pow_of_le_one hβ0.le hβ1.le hle

/-- Strict symbolic distance bound `symbolicDist f P β x y < β ^ N` forces separation time at least
`N + 1` for `0 < β < 1`. -/
theorem le_separationTime_of_symbolicDist_lt {f : Q → Q} {P : J → Set Q} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {x y : Q} {N : ℕ}
    (hlt : symbolicDist f P β x y < β ^ N) :
    (N + 1 : ℕ∞) ≤ separationTime f P x y := by
  rw [symbolicDist_def] at hlt
  cases h : separationTime f P x y with
  | top => exact le_top
  | coe n =>
    rw [h] at hlt
    have hn : N < n := by
      by_contra hle
      have hle' : n ≤ N := not_lt.mp hle
      exact not_le_of_gt hlt (pow_le_pow_of_le_one hβ0.le hβ1.le hle')
    have hsucc : (N + 1 : ℕ∞) = ((N + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
    rw [hsucc]
    exact Nat.cast_le.mpr hn

/-- Ultrametric inequality for `symbolicDist` when `P` is pairwise disjoint and `0 < β < 1`. -/
theorem symbolicDist_le_max {f : Q → Q} {P : J → Set Q} {β : ℝ}
    (hdisj : Pairwise (Disjoint on P)) (hβ0 : 0 < β) (hβ1 : β < 1) (x y z : Q) :
    symbolicDist f P β x z ≤ max (symbolicDist f P β x y) (symbolicDist f P β y z) := by
  have hmin := min_separationTime_le hdisj (f := f) x y z
  rw [symbolicDist_def, symbolicDist_def, symbolicDist_def]
  cases hxy : separationTime f P x y with
  | top =>
    cases hyz : separationTime f P y z with
    | top =>
      rw [hxy, hyz, min_self, top_le_iff] at hmin
      rw [hmin]
      exact le_max_left _ _
    | coe m =>
      rw [hxy, hyz, min_eq_right le_top] at hmin
      cases hxz : separationTime f P x z with
      | top => exact le_max_of_le_right (pow_nonneg hβ0.le m)
      | coe k =>
        rw [hxz, Nat.cast_le] at hmin
        exact le_max_of_le_right (pow_le_pow_of_le_one hβ0.le hβ1.le hmin)
  | coe n =>
    cases hyz : separationTime f P y z with
    | top =>
      rw [hxy, hyz, min_eq_left le_top] at hmin
      cases hxz : separationTime f P x z with
      | top => exact le_max_of_le_left (pow_nonneg hβ0.le n)
      | coe k =>
        rw [hxz, Nat.cast_le] at hmin
        exact le_max_of_le_left (pow_le_pow_of_le_one hβ0.le hβ1.le hmin)
    | coe m =>
      rw [hxy, hyz] at hmin
      cases hxz : separationTime f P x z with
      | top => exact le_max_of_le_left (pow_nonneg hβ0.le n)
      | coe k =>
        rw [hxz] at hmin
        rcases le_total n m with hnm | hmn
        · rw [min_eq_left (Nat.cast_le.mpr hnm), Nat.cast_le] at hmin
          exact le_max_of_le_left (pow_le_pow_of_le_one hβ0.le hβ1.le hmin)
        · rw [min_eq_right (Nat.cast_le.mpr hmn), Nat.cast_le] at hmin
          exact le_max_of_le_right (pow_le_pow_of_le_one hβ0.le hβ1.le hmin)

/-- Triangle inequality for `symbolicDist` derived from the ultrametric inequality. -/
theorem symbolicDist_triangle {f : Q → Q} {P : J → Set Q} {β : ℝ}
    (hdisj : Pairwise (Disjoint on P)) (hβ0 : 0 < β) (hβ1 : β < 1) (x y z : Q) :
    symbolicDist f P β x z ≤ symbolicDist f P β x y + symbolicDist f P β y z :=
  (symbolicDist_le_max hdisj hβ0 hβ1 x y z).trans
    (max_le (le_add_of_nonneg_right (symbolicDist_nonneg hβ0.le y z))
      (le_add_of_nonneg_left (symbolicDist_nonneg hβ0.le x y)))

/-- Shift scaling identity for `symbolicDist`: when `x` and `y` lie in the same piece of `P`,
`symbolicDist f P β x y = β * symbolicDist f P β (f x) (f y)`. -/
theorem symbolicDist_of_samePartitionPiece {f : Q → Q} {P : J → Set Q} (β : ℝ) {x y : Q}
    (hxy : samePartitionPiece P x y) :
    symbolicDist f P β x y = β * symbolicDist f P β (f x) (f y) := by
  rw [symbolicDist_def, symbolicDist_def, separationTime_of_samePartitionPiece hxy]
  cases h : separationTime f P (f x) (f y) with
  | top =>
    change (match (1 : ℕ∞) + ⊤ with | ⊤ => (0 : ℝ) | (k : ℕ) => β ^ k) = β * 0
    rw [add_top, mul_zero]; rfl
  | coe n =>
    change (match (1 : ℕ∞) + (n : ℕ∞) with | ⊤ => (0 : ℝ) | (k : ℕ) => β ^ k) = β * β ^ n
    have hadd : (1 : ℕ∞) + (n : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm]
    rw [hadd]
    exact pow_succ' β n

end SymbolicUltrametric

/-! ### Full-Branch Gibbs–Markov Maps -/

section FullBranchGibbsMarkov

/-- Full-branch countable Gibbs–Markov map `(f, m, νbar, P, β)` on a complete Borel metric space
`(Q, d)`: `P : J → Set Q` is a countable pairwise disjoint Borel covering with positive reference
measure, `d` agrees with `symbolicDist f P β`, each restriction `f|_{P j} : P j → Q` is bijective
with log-Lipschitz Borel Jacobian `ζ > 0`, and `νbar` is an `f`-invariant Borel probability
measure with uniformly bounded positive Borel density `ρ` relative to `m`. -/
structure IsFullBranchGibbsMarkov {Q J : Type*} [MetricSpace Q] [CompleteSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] [Countable J] [Nonempty J]
    (f : Q → Q) (m νbar : Measure Q) (P : J → Set Q) (β : ℝ) : Prop where
  /-- Contraction parameter positivity `0 < β`. -/
  beta_pos : 0 < β
  /-- Contraction parameter upper bound `β < 1`. -/
  beta_lt_one : β < 1
  /-- Borel measurability of the map `f`. -/
  measurable_f : Measurable f
  /-- Borel measurability of each partition piece `P j`. -/
  measurableSet_piece : ∀ j, MeasurableSet (P j)
  /-- Pairwise disjointness of the partition pieces `P j`. -/
  pairwise_disjoint : Pairwise (Disjoint on P)
  /-- Covering condition `(⋃ j, P j) = Set.univ`. -/
  iUnion_piece : (⋃ j, P j) = Set.univ
  /-- Finiteness of the reference measure `m`. -/
  isFiniteMeasure_ref : IsFiniteMeasure m
  /-- Positive reference measure `0 < m (P j)` on every partition piece. -/
  measure_piece_pos : ∀ j, 0 < m (P j)
  /-- Point separation by the symbolic separation time. -/
  separates_points : ∀ x y, separationTime f P x y = ⊤ → x = y
  /-- Identification of the metric on `Q` with the symbolic distance `symbolicDist f P β`. -/
  dist_eq_symbolic : ∀ x y, dist x y = symbolicDist f P β x y
  /-- Full-branch bijectivity of `f` on every partition piece `P j`. -/
  bijOn_piece : ∀ j, Set.BijOn f (P j) Set.univ
  /-- Existence of a positive log-Lipschitz Borel Jacobian `ζ` for the reference measure `m`. -/
  exists_jacobian : ∃ (ζ : Q → ℝ) (Cdist : ℝ), Measurable ζ ∧ 0 ≤ Cdist ∧
    (∀ x, 0 < ζ x) ∧
    (∀ j, ∀ x ∈ P j, ∀ y ∈ P j, |Real.log (ζ x) - Real.log (ζ y)| ≤ Cdist * dist x y) ∧
    (∀ j (g : Q → Q), Set.InvOn g f (P j) Set.univ →
      ∀ B, MeasurableSet B → m (P j ∩ f ⁻¹' B) = ∫⁻ y in B, ENNReal.ofReal (ζ (g y)) ∂m)
  /-- `νbar` is a probability measure on `Q`. -/
  isProbabilityMeasure_inv : IsProbabilityMeasure νbar
  /-- `f` preserves the invariant probability measure `νbar`. -/
  measurePreserving_inv : MeasurePreserving f νbar νbar
  /-- Existence of a uniformly bounded positive Borel density `ρ` of `νbar` with respect to `m`. -/
  exists_density : ∃ (ρ : Q → ℝ) (c₁ c₂ : ℝ), Measurable ρ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
    (∀ x, c₁ ≤ ρ x ∧ ρ x ≤ c₂) ∧ νbar = m.withDensity (fun x ↦ ENNReal.ofReal (ρ x))

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q]
  [MeasurableSpace Q] [BorelSpace Q] [Countable J] [Nonempty J]
  {f : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β : ℝ}

/-- The phase space `Q` of a full-branch Gibbs–Markov map is nonempty. -/
theorem nonempty_space (h : IsFullBranchGibbsMarkov f m νbar P β) : Nonempty Q := by
  rcases ‹Nonempty J› with ⟨j₀⟩
  have hne : (P j₀).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpos := h.measure_piece_pos j₀
    simp [hemp] at hpos
  exact hne.nonempty

/-- Distances on a full-branch Gibbs–Markov phase space are bounded above by `1`. -/
theorem dist_le_one (h : IsFullBranchGibbsMarkov f m νbar P β) (x y : Q) : dist x y ≤ 1 := by
  rw [h.dist_eq_symbolic x y]
  exact symbolicDist_le_one h.beta_pos.le h.beta_lt_one.le x y

/-- The canonical inverse branch `g_j : Q → Q` inverting `f` on `P j`. -/
noncomputable def inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) : Q → Q :=
  fun y ↦ Classical.choose ((h.bijOn_piece j).surjOn (Set.mem_univ y))

lemma inverseBranch_mem (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (y : Q) :
    h.inverseBranch j y ∈ P j :=
  (Classical.choose_spec ((h.bijOn_piece j).surjOn (Set.mem_univ y))).1

lemma apply_inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (y : Q) :
    f (h.inverseBranch j y) = y :=
  (Classical.choose_spec ((h.bijOn_piece j).surjOn (Set.mem_univ y))).2

lemma inverseBranch_apply (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) {x : Q}
    (hx : x ∈ P j) : h.inverseBranch j (f x) = x :=
  (h.bijOn_piece j).injOn (h.inverseBranch_mem j (f x)) hx (h.apply_inverseBranch j (f x))

lemma invOn_inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) :
    Set.InvOn (h.inverseBranch j) f (P j) Set.univ :=
  ⟨fun _ hx ↦ h.inverseBranch_apply j hx, fun y _ ↦ h.apply_inverseBranch j y⟩

/-- Exact contraction identity for every inverse branch of a full-branch Gibbs–Markov map:
`dist (h.inverseBranch j u) (h.inverseBranch j v) = β * dist u v`. -/
theorem dist_inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (u v : Q) :
    dist (h.inverseBranch j u) (h.inverseBranch j v) = β * dist u v := by
  rw [h.dist_eq_symbolic, h.dist_eq_symbolic]
  have hsame : samePartitionPiece P (h.inverseBranch j u) (h.inverseBranch j v) :=
    ⟨j, h.inverseBranch_mem j u, h.inverseBranch_mem j v⟩
  rw [symbolicDist_of_samePartitionPiece β hsame, h.apply_inverseBranch, h.apply_inverseBranch]

/-- Each inverse branch `h.inverseBranch j` is `β`-Lipschitz. -/
theorem lipschitzWith_inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) :
    LipschitzWith ⟨β, h.beta_pos.le⟩ (h.inverseBranch j) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ (h.dist_inverseBranch j u v).le

/-- Each inverse branch `h.inverseBranch j` is continuous. -/
theorem continuous_inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) :
    Continuous (h.inverseBranch j) :=
  (h.lipschitzWith_inverseBranch j).continuous

/-- Each inverse branch `h.inverseBranch j` is Borel measurable. -/
theorem measurable_inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) :
    Measurable (h.inverseBranch j) :=
  (h.continuous_inverseBranch j).measurable

private noncomputable def cylinderPoint (h : IsFullBranchGibbsMarkov f m νbar P β) (q₀ : Q) :
    List J → Q
  | [] => q₀
  | j :: w => h.inverseBranch j (h.cylinderPoint q₀ w)

private lemma dist_cylinderPoint_le (h : IsFullBranchGibbsMarkov f m νbar P β) (q₀ : Q) :
    ∀ (w : List J) (x : Q),
      (∀ k (hk : k < w.length), f^[k] x ∈ P (w[k]'hk)) →
      dist x (h.cylinderPoint q₀ w) ≤ β ^ w.length
  | [], x, _ => by
    simpa [cylinderPoint] using h.dist_le_one x q₀
  | j :: w, x, hx => by
    have hx0 : x ∈ P j := by
      simpa using hx 0 (Nat.zero_lt_succ w.length)
    have hxw : ∀ k (hk : k < w.length), f^[k] (f x) ∈ P (w[k]'hk) := fun k hk ↦ by
      have := hx (k + 1) (Nat.succ_lt_succ hk)
      simpa [Function.iterate_succ_apply] using this
    have hrec : dist (f x) (h.cylinderPoint q₀ w) ≤ β ^ w.length :=
      h.dist_cylinderPoint_le q₀ w (f x) hxw
    have hsame : samePartitionPiece P x (h.cylinderPoint q₀ (j :: w)) :=
      ⟨j, hx0, h.inverseBranch_mem j _⟩
    calc dist x (h.cylinderPoint q₀ (j :: w))
        = β * dist (f x) (h.cylinderPoint q₀ w) := by
          rw [h.dist_eq_symbolic, h.dist_eq_symbolic, symbolicDist_of_samePartitionPiece β hsame,
            cylinderPoint, h.apply_inverseBranch]
      _ ≤ β * β ^ w.length := mul_le_mul_of_nonneg_left hrec h.beta_pos.le
      _ = β ^ (j :: w).length := by simp [pow_succ']

/-- Every full-branch Gibbs–Markov phase space `(Q, d)` with countable alphabet `J` is separable.
-/
theorem separableSpace (h : IsFullBranchGibbsMarkov f m νbar P β) :
    TopologicalSpace.SeparableSpace Q := by
  classical
  rcases h.nonempty_space with ⟨q₀⟩
  refine ⟨⟨Set.range (h.cylinderPoint q₀), Set.countable_range _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x r hr
  have htend : Filter.Tendsto (fun n : ℕ ↦ β ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h.beta_pos.le h.beta_lt_one
  rcases (htend.eventually (gt_mem_nhds hr)).exists with ⟨n, hn⟩
  let code : ℕ → J := fun k ↦
    Classical.choose (Set.mem_iUnion.mp (h.iUnion_piece ▸ Set.mem_univ (f^[k] x)))
  have hcode : ∀ k : ℕ, f^[k] x ∈ P (code k) := fun k ↦
    Classical.choose_spec (Set.mem_iUnion.mp (h.iUnion_piece ▸ Set.mem_univ (f^[k] x)))
  let w : List J := List.ofFn (fun i : Fin n ↦ code i.1)
  have hwlen : w.length = n := by simp [w]
  have hmem : ∀ k (hk : k < w.length), f^[k] x ∈ P (w[k]'hk) := fun k hk ↦ by
    have hkn : k < n := hwlen ▸ hk
    simpa [w, List.getElem_ofFn] using hcode k
  have hdist : dist (h.cylinderPoint q₀ w) x < r := by
    rw [dist_comm]
    exact (h.dist_cylinderPoint_le q₀ w x hmem).trans_lt (by simpa [hwlen] using hn)
  exact ⟨h.cylinderPoint q₀ w, Metric.mem_ball.mpr hdist, Set.mem_range_self w⟩

end IsFullBranchGibbsMarkov

end FullBranchGibbsMarkov

/-! ### Quotient Tower Symbolic Metric, Lipschitz Space, and Bump Cutoff -/

section TowerSymbolicMetric

variable {Q : Type*} [MetricSpace Q]

/-- Level-wise truncated symbolic distance on `YoungTower Rbar`:
`min 1 (dist p.baseProj q.baseProj)` when `p.level = q.level`, and `1` otherwise. -/
def towerSymbolicDist (Rbar : Q → ℕ) (p q : YoungTower Rbar) : ℝ :=
  if p.level = q.level then min 1 (dist p.baseProj q.baseProj) else 1

lemma towerSymbolicDist_def (Rbar : Q → ℕ) (p q : YoungTower Rbar) :
    towerSymbolicDist Rbar p q =
      if p.level = q.level then min 1 (dist p.baseProj q.baseProj) else 1 := rfl

@[simp] lemma towerSymbolicDist_self (Rbar : Q → ℕ) (p : YoungTower Rbar) :
    towerSymbolicDist Rbar p p = 0 := by
  simp [towerSymbolicDist_def]

lemma towerSymbolicDist_nonneg (Rbar : Q → ℕ) (p q : YoungTower Rbar) :
    0 ≤ towerSymbolicDist Rbar p q := by
  rw [towerSymbolicDist_def]
  split_ifs
  · exact le_min zero_le_one dist_nonneg
  · exact zero_le_one

lemma towerSymbolicDist_le_one (Rbar : Q → ℕ) (p q : YoungTower Rbar) :
    towerSymbolicDist Rbar p q ≤ 1 := by
  rw [towerSymbolicDist_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma towerSymbolicDist_symm (Rbar : Q → ℕ) (p q : YoungTower Rbar) :
    towerSymbolicDist Rbar p q = towerSymbolicDist Rbar q p := by
  rw [towerSymbolicDist_def, towerSymbolicDist_def, dist_comm]
  by_cases h : p.level = q.level
  · simp [h]
  · simp [h, Ne.symm h]

@[simp] lemma towerSymbolicDist_eq_zero {Rbar : Q → ℕ} {p q : YoungTower Rbar} :
    towerSymbolicDist Rbar p q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [towerSymbolicDist_def] at h
    split_ifs at h with hl
    · have hd : dist p.baseProj q.baseProj = 0 := by
        rcases min_cases (1 : ℝ) (dist p.baseProj q.baseProj) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · linarith
        · linarith
      exact YoungTower.ext (dist_eq_zero.mp hd) hl
    · norm_num at h
  · rintro rfl
    exact towerSymbolicDist_self Rbar p

/-- Triangle inequality for the quotient tower symbolic metric `towerSymbolicDist`. -/
theorem towerSymbolicDist_triangle (Rbar : Q → ℕ) (p q r : YoungTower Rbar) :
    towerSymbolicDist Rbar p r ≤ towerSymbolicDist Rbar p q + towerSymbolicDist Rbar q r := by
  by_cases hpq : p.level = q.level
  · by_cases hqr : q.level = r.level
    · have hpr : p.level = r.level := hpq.trans hqr
      rw [towerSymbolicDist_def, towerSymbolicDist_def, towerSymbolicDist_def]
      simp only [hpq, hqr, ↓reduceIte]
      rcases le_total (1 : ℝ) (dist p.baseProj q.baseProj) with h1 | h1
      · calc min 1 (dist p.baseProj r.baseProj) ≤ 1 := min_le_left _ _
          _ ≤ 1 + min 1 (dist q.baseProj r.baseProj) :=
            le_add_of_nonneg_right (le_min zero_le_one dist_nonneg)
          _ = min 1 (dist p.baseProj q.baseProj) + min 1 (dist q.baseProj r.baseProj) := by
            rw [min_eq_left h1]
      · rcases le_total (1 : ℝ) (dist q.baseProj r.baseProj) with h2 | h2
        · calc min 1 (dist p.baseProj r.baseProj) ≤ 1 := min_le_left _ _
            _ ≤ min 1 (dist p.baseProj q.baseProj) + 1 :=
              le_add_of_nonneg_left (le_min zero_le_one dist_nonneg)
            _ = min 1 (dist p.baseProj q.baseProj) + min 1 (dist q.baseProj r.baseProj) := by
              rw [min_eq_left h2]
        · rw [min_eq_right h1, min_eq_right h2]
          exact (min_le_right _ _).trans (dist_triangle p.baseProj q.baseProj r.baseProj)
    · have hqr1 : towerSymbolicDist Rbar q r = 1 := by simp [towerSymbolicDist_def, hqr]
      rw [hqr1]
      exact (towerSymbolicDist_le_one Rbar p r).trans
        (le_add_of_nonneg_left (towerSymbolicDist_nonneg Rbar p q))
  · have hpq1 : towerSymbolicDist Rbar p q = 1 := by simp [towerSymbolicDist_def, hpq]
    rw [hpq1]
    exact (towerSymbolicDist_le_one Rbar p r).trans
      (le_add_of_nonneg_right (towerSymbolicDist_nonneg Rbar q r))

/-- When all base distances are bounded by `1`, `towerSymbolicDist` simplifies to the untruncated
level-wise distance. -/
lemma towerSymbolicDist_eq_dist_of_le_one {Rbar : Q → ℕ} (h1 : ∀ x y : Q, dist x y ≤ 1)
    (p q : YoungTower Rbar) :
    towerSymbolicDist Rbar p q = if p.level = q.level then dist p.baseProj q.baseProj else 1 := by
  rw [towerSymbolicDist_def]
  split_ifs
  · exact min_eq_right (h1 p.baseProj q.baseProj)
  · rfl

end TowerSymbolicMetric

section TowerNorms

variable {Q : Type*}

/-- Boundedness predicate for a real-valued observable `φ` on `YoungTower Rbar`. -/
def IsTowerBounded {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) : Prop :=
  ∃ B ≥ 0, ∀ p, |φ p| ≤ B

lemma isTowerBounded_def {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) :
    IsTowerBounded φ ↔ ∃ B ≥ 0, ∀ p, |φ p| ≤ B := Iff.rfl

/-- Supremum norm `‖φ‖_∞ = sup_p |φ p|` on `YoungTower Rbar`. -/
noncomputable def towerSupNorm {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) : ℝ :=
  sSup (Set.range fun p ↦ |φ p|)

lemma towerSupNorm_def {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) :
    towerSupNorm φ = sSup (Set.range fun p ↦ |φ p|) := rfl

lemma towerSupNorm_nonneg {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) : 0 ≤ towerSupNorm φ := by
  rw [towerSupNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨p, rfl⟩; exact abs_nonneg (φ p))

lemma abs_le_towerSupNorm {Rbar : Q → ℕ} {φ : YoungTower Rbar → ℝ}
    (hφ : IsTowerBounded φ) (p : YoungTower Rbar) : |φ p| ≤ towerSupNorm φ := by
  rcases hφ with ⟨B, _, hB⟩
  rw [towerSupNorm_def]
  exact le_csSup ⟨B, by rintro _ ⟨q, rfl⟩; exact hB q⟩ ⟨p, rfl⟩

lemma towerSupNorm_le {Rbar : Q → ℕ} {φ : YoungTower Rbar → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ p, |φ p| ≤ B) : towerSupNorm φ ≤ B := by
  rw [towerSupNorm_def]
  exact Real.sSup_le (by rintro _ ⟨p, rfl⟩; exact hB p) hB0

lemma towerSupNorm_const {Rbar : Q → ℕ} [Nonempty (YoungTower Rbar)] (c : ℝ) :
    towerSupNorm (Rbar := Rbar) (fun _ ↦ c) = |c| := by
  apply le_antisymm
  · exact towerSupNorm_le (abs_nonneg c) fun _ ↦ le_rfl
  · rcases ‹Nonempty (YoungTower Rbar)› with ⟨p⟩
    exact abs_le_towerSupNorm ⟨|c|, abs_nonneg c, fun _ ↦ le_rfl⟩ p

end TowerNorms

section TowerLipschitz

variable {Q : Type*} [MetricSpace Q]

/-- Symbolic-Lipschitz predicate for an observable `φ` on `YoungTower Rbar` relative to
`towerSymbolicDist Rbar`. -/
def IsTowerSymbolicLip {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) : Prop :=
  ∃ L ≥ 0, ∀ p q, |φ p - φ q| ≤ L * towerSymbolicDist Rbar p q

lemma isTowerSymbolicLip_def {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) :
    IsTowerSymbolicLip φ ↔ ∃ L ≥ 0, ∀ p q, |φ p - φ q| ≤ L * towerSymbolicDist Rbar p q := Iff.rfl

/-- Least symbolic-Lipschitz constant `|φ|_Lip` of an observable `φ` on `YoungTower Rbar`. -/
noncomputable def towerLipConst {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) : ℝ :=
  sInf { L : ℝ | 0 ≤ L ∧ ∀ p q, |φ p - φ q| ≤ L * towerSymbolicDist Rbar p q }

lemma towerLipConst_def {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) :
    towerLipConst φ =
      sInf { L : ℝ | 0 ≤ L ∧ ∀ p q, |φ p - φ q| ≤ L * towerSymbolicDist Rbar p q } := rfl

lemma towerLipConst_nonneg {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) : 0 ≤ towerLipConst φ := by
  rw [towerLipConst_def]
  exact Real.sInf_nonneg fun _ hL ↦ hL.1

lemma towerLipConst_le {Rbar : Q → ℕ} {φ : YoungTower Rbar → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ p q, |φ p - φ q| ≤ L * towerSymbolicDist Rbar p q) :
    towerLipConst φ ≤ L := by
  rw [towerLipConst_def]
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hL0, hL⟩

lemma abs_sub_le_towerLipConst {Rbar : Q → ℕ} {φ : YoungTower Rbar → ℝ}
    (hφ : IsTowerSymbolicLip φ) (p q : YoungTower Rbar) :
    |φ p - φ q| ≤ towerLipConst φ * towerSymbolicDist Rbar p q := by
  by_cases hd : towerSymbolicDist Rbar p q = 0
  · have hpq : p = q := towerSymbolicDist_eq_zero.mp hd
    simp [hpq]
  · have hd_pos : 0 < towerSymbolicDist Rbar p q :=
      lt_of_le_of_ne (towerSymbolicDist_nonneg Rbar p q) (Ne.symm hd)
    rw [← div_le_iff₀ hd_pos, towerLipConst_def]
    refine le_csInf hφ fun L hL ↦ ?_
    rw [div_le_iff₀ hd_pos]
    exact hL.2 p q

/-- Total symbolic Lipschitz norm `‖φ‖_Lip = towerSupNorm φ + towerLipConst φ` on `YoungTower Rbar`.
-/
noncomputable def towerSymbolicNorm {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) : ℝ :=
  towerSupNorm φ + towerLipConst φ

lemma towerSymbolicNorm_def {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) :
    towerSymbolicNorm φ = towerSupNorm φ + towerLipConst φ := rfl

lemma towerSymbolicNorm_nonneg {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) :
    0 ≤ towerSymbolicNorm φ :=
  add_nonneg (towerSupNorm_nonneg φ) (towerLipConst_nonneg φ)

lemma towerSupNorm_le_towerSymbolicNorm {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) :
    towerSupNorm φ ≤ towerSymbolicNorm φ :=
  le_add_of_nonneg_right (towerLipConst_nonneg φ)

lemma towerLipConst_le_towerSymbolicNorm {Rbar : Q → ℕ} (φ : YoungTower Rbar → ℝ) :
    towerLipConst φ ≤ towerSymbolicNorm φ :=
  le_add_of_nonneg_left (towerSupNorm_nonneg φ)

lemma towerSymbolicNorm_le {Rbar : Q → ℕ} {φ : YoungTower Rbar → ℝ} {B L : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ p, |φ p| ≤ B) (hL0 : 0 ≤ L)
    (hL : ∀ p q, |φ p - φ q| ≤ L * towerSymbolicDist Rbar p q) :
    towerSymbolicNorm φ ≤ B + L :=
  add_le_add (towerSupNorm_le hB0 hB) (towerLipConst_le hL0 hL)

end TowerLipschitz

section TowerInfDistAndCutoff

variable {Q : Type*} [MetricSpace Q]

/-- Infimum symbolic distance from `p : YoungTower Rbar` to a subset `S ⊆ YoungTower Rbar`,
defaulting to `1` when `S` is empty. -/
noncomputable def towerInfDist (Rbar : Q → ℕ) (S : Set (YoungTower Rbar))
    (p : YoungTower Rbar) : ℝ := by
  classical
  exact if S.Nonempty then sInf (towerSymbolicDist Rbar p '' S) else 1

lemma towerInfDist_of_nonempty {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)} (hS : S.Nonempty)
    (p : YoungTower Rbar) :
    towerInfDist Rbar S p = sInf (towerSymbolicDist Rbar p '' S) := by
  classical
  simp [towerInfDist, hS]

lemma towerInfDist_of_not_nonempty {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)} (hS : ¬ S.Nonempty)
    (p : YoungTower Rbar) : towerInfDist Rbar S p = 1 := by
  classical
  simp [towerInfDist, hS]

@[simp] lemma towerInfDist_empty (Rbar : Q → ℕ) (p : YoungTower Rbar) :
    towerInfDist Rbar ∅ p = 1 :=
  towerInfDist_of_not_nonempty Set.not_nonempty_empty p

lemma towerInfDist_def (Rbar : Q → ℕ) (S : Set (YoungTower Rbar)) (p : YoungTower Rbar)
    [Decidable S.Nonempty] :
    towerInfDist Rbar S p = if S.Nonempty then sInf (towerSymbolicDist Rbar p '' S) else 1 := by
  by_cases hS : S.Nonempty
  · rw [towerInfDist_of_nonempty hS, ite_eq_left_of_eq_true _ _ (eq_true hS)]
  · rw [towerInfDist_of_not_nonempty hS, ite_eq_right_of_eq_false _ _ (eq_false hS)]

lemma towerInfDist_nonneg (Rbar : Q → ℕ) (S : Set (YoungTower Rbar)) (p : YoungTower Rbar) :
    0 ≤ towerInfDist Rbar S p := by
  by_cases hS : S.Nonempty
  · rw [towerInfDist_of_nonempty hS]
    exact Real.sInf_nonneg (by rintro _ ⟨q, _, rfl⟩; exact towerSymbolicDist_nonneg Rbar p q)
  · rw [towerInfDist_of_not_nonempty hS]
    exact zero_le_one

lemma towerInfDist_le_one (Rbar : Q → ℕ) (S : Set (YoungTower Rbar)) (p : YoungTower Rbar) :
    towerInfDist Rbar S p ≤ 1 := by
  by_cases hS : S.Nonempty
  · rw [towerInfDist_of_nonempty hS]
    rcases hS with ⟨q, hq⟩
    have hle : sInf (towerSymbolicDist Rbar p '' S) ≤ towerSymbolicDist Rbar p q :=
      csInf_le ⟨0, by rintro _ ⟨r, _, rfl⟩; exact towerSymbolicDist_nonneg Rbar p r⟩ ⟨q, hq, rfl⟩
    exact hle.trans (towerSymbolicDist_le_one Rbar p q)
  · rw [towerInfDist_of_not_nonempty hS]

lemma towerInfDist_le_of_mem {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)} {p q : YoungTower Rbar}
    (hq : q ∈ S) : towerInfDist Rbar S p ≤ towerSymbolicDist Rbar p q := by
  rw [towerInfDist_of_nonempty ⟨q, hq⟩]
  exact csInf_le ⟨0, by rintro _ ⟨r, _, rfl⟩; exact towerSymbolicDist_nonneg Rbar p r⟩ ⟨q, hq, rfl⟩

lemma towerInfDist_eq_zero_of_mem {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)} {p : YoungTower Rbar}
    (hp : p ∈ S) : towerInfDist Rbar S p = 0 :=
  le_antisymm ((towerInfDist_le_of_mem hp).trans_eq (towerSymbolicDist_self Rbar p))
    (towerInfDist_nonneg Rbar S p)

/-- The distance-to-set function `towerInfDist Rbar S` is `1`-Lipschitz with respect to
`towerSymbolicDist Rbar`. -/
theorem abs_towerInfDist_sub_le (Rbar : Q → ℕ) (S : Set (YoungTower Rbar))
    (p q : YoungTower Rbar) :
    |towerInfDist Rbar S p - towerInfDist Rbar S q| ≤ towerSymbolicDist Rbar p q := by
  have hle : ∀ a b : YoungTower Rbar,
      towerInfDist Rbar S a - towerInfDist Rbar S b ≤ towerSymbolicDist Rbar a b := fun a b ↦ by
    by_cases hS : S.Nonempty
    · have hsub : towerInfDist Rbar S a - towerSymbolicDist Rbar a b ≤
          sInf (towerSymbolicDist Rbar b '' S) := by
        refine le_csInf (hS.image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        have h1 : towerInfDist Rbar S a ≤ towerSymbolicDist Rbar a r := towerInfDist_le_of_mem hr
        have h2 := towerSymbolicDist_triangle Rbar a b r
        linarith
      rw [towerInfDist_of_nonempty hS b]
      linarith
    · rw [towerInfDist_of_not_nonempty hS a, towerInfDist_of_not_nonempty hS b, sub_self]
      exact towerSymbolicDist_nonneg Rbar a b
  rw [abs_le]
  exact ⟨by linarith [hle q p, towerSymbolicDist_symm Rbar p q], hle p q⟩

/-- If `towerInfDist Rbar S p < r` for a nonempty set `S`, then some point `q ∈ S` lies at
symbolic distance `< r` from `p`. -/
theorem exists_mem_of_towerInfDist_lt {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)}
    {p : YoungTower Rbar} {r : ℝ} (hS : S.Nonempty) (hlt : towerInfDist Rbar S p < r) :
    ∃ q ∈ S, towerSymbolicDist Rbar p q < r := by
  rw [towerInfDist_of_nonempty hS] at hlt
  rcases (csInf_lt_iff ⟨0, by rintro _ ⟨q, _, rfl⟩; exact towerSymbolicDist_nonneg Rbar p q⟩
    (hS.image _)).mp hlt with ⟨_, ⟨q, hq, rfl⟩, hqr⟩
  exact ⟨q, hq, hqr⟩

private lemma towerInfDist_eq_level_infDist (Rbar : Q → ℕ) (S : Set (YoungTower Rbar))
    (p : YoungTower Rbar) :
    towerInfDist Rbar S p =
      by
        classical
        exact if (S ∩ { q : YoungTower Rbar | q.level = p.level }).Nonempty then
          min 1 (Metric.infDist p.baseProj
            (YoungTower.baseProj '' (S ∩ { q : YoungTower Rbar | q.level = p.level })))
        else 1 := by
  classical
  let Sl : Set (YoungTower Rbar) := S ∩ { q : YoungTower Rbar | q.level = p.level }
  by_cases hSl : Sl.Nonempty
  · have hS : S.Nonempty := hSl.mono Set.inter_subset_left
    have hBl : (YoungTower.baseProj '' Sl).Nonempty := hSl.image _
    rw [ite_eq_left_of_eq_true _ _ (eq_true hSl)]
    apply le_antisymm
    · refine le_min (towerInfDist_le_one Rbar S p) ?_
      rw [Metric.le_infDist hBl]
      rintro _ ⟨q, ⟨hqS, hql⟩, rfl⟩
      have hle : towerInfDist Rbar S p ≤ towerSymbolicDist Rbar p q := towerInfDist_le_of_mem hqS
      rw [towerSymbolicDist_def, ite_eq_left_of_eq_true _ _ (eq_true hql.symm)] at hle
      exact hle.trans (min_le_right _ _)
    · rw [towerInfDist_of_nonempty hS]
      refine le_csInf (hS.image _) ?_
      rintro _ ⟨q, hqS, rfl⟩
      rw [towerSymbolicDist_def]
      split_ifs with hql
      · exact le_min (min_le_left _ _)
          ((min_le_right _ _).trans (Metric.infDist_le_dist_of_mem ⟨q, ⟨hqS, hql.symm⟩, rfl⟩))
      · exact min_le_left _ _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hSl)]
    by_cases hS : S.Nonempty
    · apply le_antisymm (towerInfDist_le_one Rbar S p)
      rw [towerInfDist_of_nonempty hS]
      refine le_csInf (hS.image _) ?_
      rintro _ ⟨q, hqS, rfl⟩
      have hne : p.level ≠ q.level := fun heq ↦ hSl ⟨q, hqS, heq.symm⟩
      simp [towerSymbolicDist_def, hne]
    · exact towerInfDist_of_not_nonempty hS p

/-- `towerInfDist Rbar S` is Borel measurable on `YoungTower Rbar` for any subset `S`. -/
theorem measurable_towerInfDist [MeasurableSpace Q] [BorelSpace Q]
    (Rbar : Q → ℕ) (S : Set (YoungTower Rbar)) :
    Measurable (towerInfDist Rbar S) := by
  classical
  let g : ℕ → Q → ℝ := fun l x ↦
    if (S ∩ { q : YoungTower Rbar | q.level = l }).Nonempty then
      min 1 (Metric.infDist x (YoungTower.baseProj '' (S ∩ { q : YoungTower Rbar | q.level = l })))
    else 1
  have hg : ∀ l : ℕ, Measurable (g l) := fun l ↦ by
    by_cases hne : (S ∩ { q : YoungTower Rbar | q.level = l }).Nonempty
    · have hgl : g l = fun x ↦
          min 1 (Metric.infDist x
            (YoungTower.baseProj '' (S ∩ { q : YoungTower Rbar | q.level = l }))) := by
        funext x; exact ite_eq_left_of_eq_true _ _ (eq_true hne)
      rw [hgl]
      exact measurable_const.min measurable_infDist
    · have hgl : g l = fun _ ↦ (1 : ℝ) := by
        funext x; exact ite_eq_right_of_eq_false _ _ (eq_false hne)
      rw [hgl]
      exact measurable_const
  have heq : towerInfDist Rbar S = fun p : YoungTower Rbar ↦ g p.level p.baseProj := by
    funext p
    exact towerInfDist_eq_level_infDist Rbar S p
  rw [heq]
  intro U hU
  have hpre : (fun p : YoungTower Rbar ↦ g p.level p.baseProj) ⁻¹' U =
      ⋃ l : ℕ, { p : YoungTower Rbar | p.level = l } ∩ YoungTower.baseProj ⁻¹' (g l ⁻¹' U) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨p.level, rfl, hp⟩, fun ⟨l, hl, hp⟩ ↦ hl ▸ hp⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun l ↦
    (YoungTower.measurable_level (measurableSet_singleton l)).inter
      (YoungTower.measurable_baseProj (hg l hU))

/-- Symbolic-Lipschitz bump cutoff `p ↦ max 0 (1 - r⁻¹ * towerInfDist Rbar S p)` on
`YoungTower Rbar`. -/
noncomputable def towerCutoff (Rbar : Q → ℕ) (S : Set (YoungTower Rbar)) (r : ℝ)
    (p : YoungTower Rbar) : ℝ :=
  max 0 (1 - r⁻¹ * towerInfDist Rbar S p)

lemma towerCutoff_def (Rbar : Q → ℕ) (S : Set (YoungTower Rbar)) (r : ℝ)
    (p : YoungTower Rbar) :
    towerCutoff Rbar S r p = max 0 (1 - r⁻¹ * towerInfDist Rbar S p) := rfl

lemma towerCutoff_nonneg (Rbar : Q → ℕ) (S : Set (YoungTower Rbar)) (r : ℝ)
    (p : YoungTower Rbar) : 0 ≤ towerCutoff Rbar S r p :=
  le_max_left _ _

lemma towerCutoff_le_one {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)} {r : ℝ} (hr : 0 < r)
    (p : YoungTower Rbar) : towerCutoff Rbar S r p ≤ 1 := by
  rw [towerCutoff_def]
  exact max_le zero_le_one (by
    have hnn : 0 ≤ r⁻¹ * towerInfDist Rbar S p :=
      mul_nonneg (inv_nonneg.mpr hr.le) (towerInfDist_nonneg Rbar S p)
    linarith)

lemma towerCutoff_eq_one_of_mem {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)} {p : YoungTower Rbar}
    (r : ℝ) (hp : p ∈ S) : towerCutoff Rbar S r p = 1 := by
  rw [towerCutoff_def, towerInfDist_eq_zero_of_mem hp, mul_zero, sub_zero, max_eq_right zero_le_one]

lemma towerCutoff_eq_zero_of_le_towerInfDist {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)}
    {r : ℝ} (hr : 0 < r) {p : YoungTower Rbar} (h : r ≤ towerInfDist Rbar S p) :
    towerCutoff Rbar S r p = 0 := by
  rw [towerCutoff_def, max_eq_left]
  have h1 : 1 ≤ r⁻¹ * towerInfDist Rbar S p := by
    rw [← inv_mul_cancel₀ hr.ne']
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
  linarith

lemma towerCutoff_pos_imp_towerInfDist_lt {Rbar : Q → ℕ} {S : Set (YoungTower Rbar)}
    {r : ℝ} (hr : 0 < r) {p : YoungTower Rbar} (hpos : 0 < towerCutoff Rbar S r p) :
    towerInfDist Rbar S p < r := by
  by_contra hle
  have h0 : towerCutoff Rbar S r p = 0 :=
    towerCutoff_eq_zero_of_le_towerInfDist hr (not_lt.mp hle)
  linarith

private lemma abs_towerCutoff_sub_le {Rbar : Q → ℕ} (S : Set (YoungTower Rbar))
    {r : ℝ} (hr : 0 < r) (p q : YoungTower Rbar) :
    |towerCutoff Rbar S r p - towerCutoff Rbar S r q| ≤ r⁻¹ * towerSymbolicDist Rbar p q := by
  rw [towerCutoff_def, towerCutoff_def, max_comm 0, max_comm 0]
  have h1 : |max (1 - r⁻¹ * towerInfDist Rbar S p) 0 - max (1 - r⁻¹ * towerInfDist Rbar S q) 0| ≤
      |(1 - r⁻¹ * towerInfDist Rbar S p) - (1 - r⁻¹ * towerInfDist Rbar S q)| :=
    abs_max_sub_max_le_abs _ _ _
  have h2 : |(1 - r⁻¹ * towerInfDist Rbar S p) - (1 - r⁻¹ * towerInfDist Rbar S q)| =
      r⁻¹ * |towerInfDist Rbar S p - towerInfDist Rbar S q| := by
    have heq : (1 - r⁻¹ * towerInfDist Rbar S p) - (1 - r⁻¹ * towerInfDist Rbar S q) =
        -(r⁻¹ * (towerInfDist Rbar S p - towerInfDist Rbar S q)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left
    (abs_towerInfDist_sub_le Rbar S p q) (inv_nonneg.mpr hr.le)))

lemma isTowerBounded_towerCutoff {Rbar : Q → ℕ} (S : Set (YoungTower Rbar)) {r : ℝ} (hr : 0 < r) :
    IsTowerBounded (towerCutoff Rbar S r) :=
  ⟨1, zero_le_one, fun p ↦ by
    rw [abs_of_nonneg (towerCutoff_nonneg Rbar S r p)]
    exact towerCutoff_le_one hr p⟩

/-- `towerCutoff Rbar S r` is `r⁻¹`-Lipschitz with respect to `towerSymbolicDist Rbar`. -/
theorem isTowerSymbolicLip_towerCutoff {Rbar : Q → ℕ} (S : Set (YoungTower Rbar))
    {r : ℝ} (hr : 0 < r) : IsTowerSymbolicLip (towerCutoff Rbar S r) :=
  ⟨r⁻¹, inv_nonneg.mpr hr.le, abs_towerCutoff_sub_le S hr⟩

/-- The symbolic Lipschitz norm of `towerCutoff Rbar S r` is bounded above by `1 + r⁻¹`. -/
theorem towerSymbolicNorm_towerCutoff_le {Rbar : Q → ℕ} (S : Set (YoungTower Rbar))
    {r : ℝ} (hr : 0 < r) : towerSymbolicNorm (towerCutoff Rbar S r) ≤ 1 + r⁻¹ :=
  towerSymbolicNorm_le zero_le_one
    (fun p ↦ by rw [abs_of_nonneg (towerCutoff_nonneg Rbar S r p)]; exact towerCutoff_le_one hr p)
    (inv_nonneg.mpr hr.le) (abs_towerCutoff_sub_le S hr)

/-- `towerCutoff Rbar S r` is Borel measurable on `YoungTower Rbar`. -/
theorem measurable_towerCutoff [MeasurableSpace Q] [BorelSpace Q]
    (Rbar : Q → ℕ) (S : Set (YoungTower Rbar)) (r : ℝ) :
    Measurable (towerCutoff Rbar S r) :=
  measurable_const.max (measurable_const.sub ((measurable_towerInfDist Rbar S).const_mul r⁻¹))

end TowerInfDistAndCutoff

end Dynamics

end
