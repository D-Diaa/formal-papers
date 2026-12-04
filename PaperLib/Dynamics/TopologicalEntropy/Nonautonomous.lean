/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Nonautonomous
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.Analysis.Complex.Circle

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Autonomous Topological Entropy

This module develops non-autonomous Bowen dynamical distances `Dynamics.nonautBowenDist` along
forward compositions `Dynamics.forwardComp`, non-autonomous `(n, ε)`-separated and
`(n, ε)`-spanning predicates and extremal cardinalities, the Bowen spanning–separated sandwich,
and Kolyada–Snoha non-autonomous topological entropy `Dynamics.nonautTopEntropy` on pseudometric
spaces, together with scale-limit formulas, autonomous reduction to `Dynamics.coverEntropy`,
nonexpansive and isometric vanishing, half-rate entropy under even-step alternation with `id`, and
exact zero and positive witnesses on `Circle` and the one-sided binary shift.

## Main definitions

* `Dynamics.nonautBowenDist`: `n`-step non-autonomous Bowen dynamical distance along `T`.
* `Dynamics.IsNonautMetricSeparated`: non-autonomous `(n, ε)`-separated subset predicate.
* `Dynamics.IsNonautMetricSpanning`: external non-autonomous `(n, ε)`-spanning set predicate.
* `Dynamics.nonautMetricSepMaxcard`: maximal cardinality in `ℕ∞` of finite non-autonomous
  `(n, ε)`-separated subsets of `F`.
* `Dynamics.nonautMetricSpanMincard`: minimal cardinality in `ℕ∞` of finite external
  non-autonomous `(n, ε)`-spanning sets for `F`.
* `Dynamics.nonautTopEntropy`: Kolyada–Snoha non-autonomous topological entropy of `T` on `F` in
  `EReal`.

## Main results

* **Pseudometric and monotonicity API**: `Dynamics.nonautBowenDist_def`,
  `Dynamics.nonautBowenDist_zero`, `Dynamics.nonautBowenDist_succ`,
  `Dynamics.nonautBowenDist_one`, `Dynamics.nonautBowenDist_const`,
  `Dynamics.nonautBowenDist_self`, `Dynamics.nonautBowenDist_comm`,
  `Dynamics.nonautBowenDist_nonneg`, `Dynamics.nonautBowenDist_triangle`,
  `Dynamics.nonautBowenDist_monotone_time`.
* **Separated and spanning cardinalities and Bowen sandwich**:
  `Dynamics.isNonautMetricSeparated_def`, `Dynamics.isNonautMetricSeparated_iff`,
  `Dynamics.isNonautMetricSeparated_iff_nonautBowenDist`, `Dynamics.isNonautMetricSeparated_const`,
  `Dynamics.card_le_one_of_isNonautMetricSeparated_zero`, `Dynamics.isNonautMetricSpanning_def`,
  `Dynamics.isNonautMetricSpanning_iff`, `Dynamics.isNonautMetricSpanning_const`,
  `Dynamics.nonautMetricSepMaxcard_def`,
  `Dynamics.IsNonautMetricSeparated.card_le_nonautMetricSepMaxcard`,
  `Dynamics.nonautMetricSpanMincard_def`,
  `Dynamics.IsNonautMetricSpanning.nonautMetricSpanMincard_le_card`,
  `Dynamics.nonautMetricSepMaxcard_monotone_time`,
  `Dynamics.nonautMetricSpanMincard_monotone_time`, `Dynamics.nonautMetricSepMaxcard_antitone`,
  `Dynamics.nonautMetricSpanMincard_antitone`, `Dynamics.nonautMetricSepMaxcard_monotone_subset`,
  `Dynamics.nonautMetricSepMaxcard_const`, `Dynamics.nonautMetricSpanMincard_const`,
  `Dynamics.nonautMetricSepMaxcard_empty`, `Dynamics.nonautMetricSpanMincard_empty`,
  `Dynamics.one_le_nonautMetricSepMaxcard`,
  `Dynamics.nonautMetricSpanMincard_le_nonautMetricSepMaxcard`,
  `Dynamics.nonautMetricSepMaxcard_le_nonautMetricSpanMincard_half`.
* **Scale-limit characterizations, autonomous reduction, vanishing, and alternation**:
  `Dynamics.nonautTopEntropy_def`, `Dynamics.nonautTopEntropy_eq_sSup_zero_indexed`,
  `Dynamics.nonautTopEntropy_eq_sSup_metricSpan`,
  `Dynamics.nonautTopEntropy_eq_sSup_metricSpan_zero_indexed`,
  `Dynamics.tendsto_nonautMetricSep_nonautTopEntropy`,
  `Dynamics.tendsto_nonautMetricSpan_nonautTopEntropy`, `Dynamics.nonautTopEntropy_const`,
  `Dynamics.nonautTopEntropy_empty`, `Dynamics.nonautTopEntropy_nonneg`,
  `Dynamics.nonautTopEntropy_mono`, `Dynamics.nonautTopEntropy_eq_zero_of_dist_le`,
  `Dynamics.nonautTopEntropy_eq_zero_of_isometry`, `Dynamics.nonautTopEntropy_id`,
  `Dynamics.nonautTopEntropy_even_toggle`.
* **Concrete witnesses**: `Dynamics.nonautTopEntropy_circle_id`,
  `Dynamics.nonautTopEntropy_circle_rotations`,
  `Dynamics.exists_nontrivial_nonautTopEntropy_eq_zero`,
  `Dynamics.nonautTopEntropy_circle_sq`, `Dynamics.nonautTopEntropy_oneSidedShift_bool`,
  `Dynamics.exists_nontrivial_nonautTopEntropy_pos`.

## References

* S. Kolyada and Ľ. Snoha (1996), *Topological entropy of nonautonomous dynamical systems*,
  Random & Computational Dynamics **4**, 205–233.
* S. Kolyada, M. Misiurewicz, and Ľ. Snoha (1999), *Topological entropy of nonautonomous piecewise
  monotone dynamical systems on the interval*, Fundamenta Mathematicae **160**, 161–181,
  `doi:10.4064/fm-160-2-161-181`.
* A. Katok and B. Hasselblatt (1995), *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, `doi:10.1017/cbo9780511809187`.

## Tags

non-autonomous dynamical systems, topological entropy, Bowen distance, separated sets, spanning sets
-/

public section

namespace Dynamics

open Set Filter Topology Bornology ExpGrowth ENNReal

section NonautBowenDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Non-autonomous Bowen dynamical distance of order `n` along `T : ℕ → X → X`: `0` at horizon
`0`, and `max_{0 ≤ k < n} dist (forwardComp T k x) (forwardComp T k y)` for `n ≥ 1`. -/
@[expose] def nonautBowenDist (T : ℕ → X → X) : ℕ → X → X → ℝ
  | 0, _, _ => 0
  | n + 1, x, y => (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty fun k ↦
      dist (forwardComp T (k : ℕ) x) (forwardComp T (k : ℕ) y)

/-- Definitional unfolding of `Dynamics.nonautBowenDist`. -/
lemma nonautBowenDist_def (T : ℕ → X → X) (n : ℕ) (x y : X) :
    nonautBowenDist T n x y = match n with
      | 0 => 0
      | m + 1 => (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
          dist (forwardComp T (k : ℕ) x) (forwardComp T (k : ℕ) y) := by
  cases n <;> rfl

/-- At horizon `0`, the non-autonomous Bowen dynamical distance is `0`. -/
@[simp, grind =] lemma nonautBowenDist_zero (T : ℕ → X → X) (x y : X) :
    nonautBowenDist T 0 x y = 0 := rfl

/-- At horizon `n + 1`, `nonautBowenDist` is the maximum forward-composition distance on `0..n`. -/
lemma nonautBowenDist_succ (T : ℕ → X → X) (n : ℕ) (x y : X) :
    nonautBowenDist T (n + 1) x y =
      (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty fun k ↦
        dist (forwardComp T (k : ℕ) x) (forwardComp T (k : ℕ) y) := rfl

/-- At horizon `1`, the non-autonomous Bowen dynamical distance equals `dist x y`. -/
lemma nonautBowenDist_one (T : ℕ → X → X) (x y : X) : nonautBowenDist T 1 x y = dist x y := by
  simp [nonautBowenDist_succ]

/-- For a constant sequence `fun _ ↦ f`, `nonautBowenDist` coincides with `bowenDist f`. -/
theorem nonautBowenDist_const (f : X → X) (n : ℕ) (x y : X) :
    nonautBowenDist (fun _ ↦ f) n x y = bowenDist f n x y := by
  cases n with
  | zero => rw [nonautBowenDist_zero, bowenDist_zero]
  | succ m =>
    rw [nonautBowenDist_succ, bowenDist_succ]
    simp only [forwardComp_const]

private lemma dist_forwardComp_le_nonautBowenDist {T : ℕ → X → X} {n k : ℕ} (hk : k < n)
    (x y : X) : dist (forwardComp T k x) (forwardComp T k y) ≤ nonautBowenDist T n x y := by
  cases n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m =>
    exact Finset.le_sup' (fun j : Fin (m + 1) ↦
      dist (forwardComp T (j : ℕ) x) (forwardComp T (j : ℕ) y)) (Finset.mem_univ ⟨k, hk⟩)

private lemma nonautBowenDist_le_iff {T : ℕ → X → X} {n : ℕ} (hn : 1 ≤ n) {x y : X} {r : ℝ} :
    nonautBowenDist T n x y ≤ r ↔ ∀ k < n, dist (forwardComp T k x) (forwardComp T k y) ≤ r := by
  cases n with
  | zero => omega
  | succ m =>
    rw [nonautBowenDist_succ, Finset.sup'_le_iff]
    exact ⟨fun h k hk ↦ h ⟨k, hk⟩ (Finset.mem_univ _), fun h j _ ↦ h j.1 j.2⟩

private lemma nonautBowenDist_lt_iff {T : ℕ → X → X} {n : ℕ} (hn : 1 ≤ n) {x y : X} {r : ℝ} :
    nonautBowenDist T n x y < r ↔ ∀ k < n, dist (forwardComp T k x) (forwardComp T k y) < r := by
  cases n with
  | zero => omega
  | succ m =>
    rw [nonautBowenDist_succ, Finset.sup'_lt_iff]
    exact ⟨fun h k hk ↦ h ⟨k, hk⟩ (Finset.mem_univ _), fun h j _ ↦ h j.1 j.2⟩

/-- Self-distance under `Dynamics.nonautBowenDist` vanishes at every horizon `n`. -/
@[simp, grind =] theorem nonautBowenDist_self (T : ℕ → X → X) (n : ℕ) (x : X) :
    nonautBowenDist T n x x = 0 := by
  cases n with
  | zero => exact nonautBowenDist_zero T x x
  | succ _ => simp [nonautBowenDist_succ]

/-- Symmetry of `Dynamics.nonautBowenDist` at every horizon `n`. -/
theorem nonautBowenDist_comm (T : ℕ → X → X) (n : ℕ) (x y : X) :
    nonautBowenDist T n x y = nonautBowenDist T n y x := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [nonautBowenDist_succ]
    congr 1 with k
    exact dist_comm _ _

/-- Nonnegativity of `Dynamics.nonautBowenDist` at every horizon `n`. -/
theorem nonautBowenDist_nonneg (T : ℕ → X → X) (n : ℕ) (x y : X) :
    0 ≤ nonautBowenDist T n x y := by
  cases n with
  | zero => exact le_rfl
  | succ m =>
    exact dist_nonneg.trans (dist_forwardComp_le_nonautBowenDist (Nat.zero_lt_succ m) x y)

/-- Triangle inequality for `Dynamics.nonautBowenDist` at every horizon `n`. -/
theorem nonautBowenDist_triangle (T : ℕ → X → X) (n : ℕ) (x y z : X) :
    nonautBowenDist T n x z ≤ nonautBowenDist T n x y + nonautBowenDist T n y z := by
  cases n with
  | zero => simp
  | succ m =>
    exact (nonautBowenDist_le_iff (Nat.succ_pos m)).mpr fun k hk ↦
      (dist_triangle (forwardComp T k x) (forwardComp T k y) (forwardComp T k z)).trans
        (add_le_add (dist_forwardComp_le_nonautBowenDist hk x y)
          (dist_forwardComp_le_nonautBowenDist hk y z))

/-- Monotonicity of `n ↦ nonautBowenDist T n x y` in the time horizon `n`. -/
theorem nonautBowenDist_monotone_time (T : ℕ → X → X) (x y : X) :
    Monotone fun n : ℕ ↦ nonautBowenDist T n x y := fun m n _ ↦ by
  cases m with
  | zero => simpa using nonautBowenDist_nonneg T n x y
  | succ m' =>
    exact (nonautBowenDist_le_iff (Nat.succ_pos m')).mpr fun k hk ↦
      dist_forwardComp_le_nonautBowenDist (lt_of_lt_of_le hk ‹_›) x y

/-- Non-autonomous `(n, ε)`-separated predicate: `s ⊆ F` and distinct points in `s` separate by
`≥ ε` at some time `k < n` under `forwardComp T k`. -/
@[expose] def IsNonautMetricSeparated (T : ℕ → X → X) (F : Set X) (n : ℕ) (ε : ℝ)
    (s : Set X) : Prop :=
  s ⊆ F ∧ s.Pairwise fun x y ↦ ∃ k < n, ε ≤ dist (forwardComp T k x) (forwardComp T k y)

/-- Definitional unfolding of `Dynamics.IsNonautMetricSeparated`. -/
lemma isNonautMetricSeparated_def (T : ℕ → X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) :
    IsNonautMetricSeparated T F n ε s =
      (s ⊆ F ∧ s.Pairwise fun x y ↦ ∃ k < n, ε ≤ dist (forwardComp T k x) (forwardComp T k y)) :=
  rfl

/-- Characterization of non-autonomous `(n, ε)`-separated subsets of `F`. -/
lemma isNonautMetricSeparated_iff {T : ℕ → X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    {s : Set X} :
    IsNonautMetricSeparated T F n ε s ↔
      s ⊆ F ∧ s.Pairwise fun x y ↦ ∃ k < n, ε ≤ dist (forwardComp T k x) (forwardComp T k y) :=
  Iff.rfl

/-- For `1 ≤ n`, non-autonomous `(n, ε)`-separation is equivalent to pairwise
`ε ≤ nonautBowenDist T n x y`. -/
theorem isNonautMetricSeparated_iff_nonautBowenDist {T : ℕ → X → X} {F : Set X} {n : ℕ}
    (hn : 1 ≤ n) {ε : ℝ} {s : Set X} :
    IsNonautMetricSeparated T F n ε s ↔
      s ⊆ F ∧ s.Pairwise fun x y ↦ ε ≤ nonautBowenDist T n x y := by
  have hle : ∀ x y : X,
      (∃ k < n, ε ≤ dist (forwardComp T k x) (forwardComp T k y)) ↔ ε ≤ nonautBowenDist T n x y :=
    fun x y ↦ by rw [← not_iff_not]; push Not; exact (nonautBowenDist_lt_iff hn).symm
  exact and_congr_right' ⟨fun h x hx y hy hne ↦ (hle x y).mp (h hx hy hne),
    fun h x hx y hy hne ↦ (hle x y).mpr (h hx hy hne)⟩

/-- For a constant sequence `fun _ ↦ f`, `IsNonautMetricSeparated` reduces to
`IsMetricSeparated`. -/
theorem isNonautMetricSeparated_const (f : X → X) {F : Set X} {n : ℕ} {ε : ℝ} {s : Set X} :
    IsNonautMetricSeparated (fun _ ↦ f) F n ε s ↔ IsMetricSeparated f F n ε s := by
  rw [isNonautMetricSeparated_iff, isMetricSeparated_iff]
  simp only [forwardComp_const]

/-- At horizon `n = 0`, every finite non-autonomous `(0, ε)`-separated set has cardinality `≤ 1`. -/
theorem card_le_one_of_isNonautMetricSeparated_zero {T : ℕ → X → X} {F : Set X} {ε : ℝ}
    {s : Finset X} (hs : IsNonautMetricSeparated T F 0 ε s) : s.card ≤ 1 :=
  Finset.card_le_one.mpr fun _ hx _ hy ↦ by
    by_contra hne
    obtain ⟨k, hk, _⟩ := hs.2 hx hy hne
    exact Nat.not_lt_zero k hk

/-- External non-autonomous `(n, ε)`-spanning predicate: every `y ∈ F` lies within distance `< ε`
of some `x ∈ s` under `forwardComp T k` for all `k < n`. -/
@[expose] def IsNonautMetricSpanning (T : ℕ → X → X) (F : Set X) (n : ℕ) (ε : ℝ)
    (s : Set X) : Prop :=
  ∀ y ∈ F, ∃ x ∈ s, ∀ k < n, dist (forwardComp T k y) (forwardComp T k x) < ε

/-- Definitional unfolding of `Dynamics.IsNonautMetricSpanning`. -/
lemma isNonautMetricSpanning_def (T : ℕ → X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) :
    IsNonautMetricSpanning T F n ε s =
      (∀ y ∈ F, ∃ x ∈ s, ∀ k < n, dist (forwardComp T k y) (forwardComp T k x) < ε) := rfl

/-- Characterization of external non-autonomous `(n, ε)`-spanning sets. -/
lemma isNonautMetricSpanning_iff {T : ℕ → X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    {s : Set X} :
    IsNonautMetricSpanning T F n ε s ↔
      ∀ y ∈ F, ∃ x ∈ s, ∀ k < n, dist (forwardComp T k y) (forwardComp T k x) < ε := Iff.rfl

/-- For a constant sequence `fun _ ↦ f`, `IsNonautMetricSpanning` reduces to `IsMetricSpanning`. -/
theorem isNonautMetricSpanning_const (f : X → X) {F : Set X} {n : ℕ} {ε : ℝ} {s : Set X} :
    IsNonautMetricSpanning (fun _ ↦ f) F n ε s ↔ IsMetricSpanning f F n ε s := by
  rw [isNonautMetricSpanning_iff, isMetricSpanning_iff]
  simp only [mem_bowenBall_iff, forwardComp_const]

/-- Maximal cardinality in `ℕ∞` of a finite non-autonomous `(n, ε)`-separated subset of `F`. -/
@[expose] noncomputable def nonautMetricSepMaxcard (T : ℕ → X → X) (F : Set X) (n : ℕ)
    (ε : ℝ) : ℕ∞ :=
  ⨆ (s : Finset X) (_ : IsNonautMetricSeparated T F n ε s), (s.card : ℕ∞)

/-- Definitional unfolding of `Dynamics.nonautMetricSepMaxcard`. -/
lemma nonautMetricSepMaxcard_def (T : ℕ → X → X) (F : Set X) (n : ℕ) (ε : ℝ) :
    nonautMetricSepMaxcard T F n ε =
      ⨆ (s : Finset X) (_ : IsNonautMetricSeparated T F n ε s), (s.card : ℕ∞) := rfl

/-- Any finite non-autonomous `(n, ε)`-separated subset `s` of `F` satisfies
`(s.card : ℕ∞) ≤ nonautMetricSepMaxcard T F n ε`. -/
theorem IsNonautMetricSeparated.card_le_nonautMetricSepMaxcard {T : ℕ → X → X} {F : Set X} {n : ℕ}
    {ε : ℝ} {s : Finset X} (h : IsNonautMetricSeparated T F n ε s) :
    (s.card : ℕ∞) ≤ nonautMetricSepMaxcard T F n ε :=
  le_iSup₂ (f := fun (s : Finset X) (_ : IsNonautMetricSeparated T F n ε s) ↦ (s.card : ℕ∞)) s h

/-- Minimal cardinality in `ℕ∞` of a finite external non-autonomous `(n, ε)`-spanning set for
`F` in `X`. -/
@[expose] noncomputable def nonautMetricSpanMincard (T : ℕ → X → X) (F : Set X) (n : ℕ)
    (ε : ℝ) : ℕ∞ :=
  ⨅ (s : Finset X) (_ : IsNonautMetricSpanning T F n ε s), (s.card : ℕ∞)

/-- Definitional unfolding of `Dynamics.nonautMetricSpanMincard`. -/
lemma nonautMetricSpanMincard_def (T : ℕ → X → X) (F : Set X) (n : ℕ) (ε : ℝ) :
    nonautMetricSpanMincard T F n ε =
      ⨅ (s : Finset X) (_ : IsNonautMetricSpanning T F n ε s), (s.card : ℕ∞) := rfl

/-- Any finite external non-autonomous `(n, ε)`-spanning set `s` for `F` satisfies
`nonautMetricSpanMincard T F n ε ≤ s.card`. -/
theorem IsNonautMetricSpanning.nonautMetricSpanMincard_le_card {T : ℕ → X → X} {F : Set X} {n : ℕ}
    {ε : ℝ} {s : Finset X} (h : IsNonautMetricSpanning T F n ε s) :
    nonautMetricSpanMincard T F n ε ≤ s.card :=
  iInf₂_le s h

/-- Time monotonicity of `nonautMetricSepMaxcard`. -/
theorem nonautMetricSepMaxcard_monotone_time (T : ℕ → X → X) (F : Set X) (ε : ℝ) :
    Monotone fun n : ℕ ↦ nonautMetricSepMaxcard T F n ε := fun _ _ hmn ↦
  biSup_mono fun _ hs ↦ ⟨hs.1, fun _ hx _ hy hne ↦
    let ⟨k, hk, hdist⟩ := hs.2 hx hy hne
    ⟨k, lt_of_lt_of_le hk hmn, hdist⟩⟩

/-- Time monotonicity of `nonautMetricSpanMincard`. -/
theorem nonautMetricSpanMincard_monotone_time (T : ℕ → X → X) (F : Set X) (ε : ℝ) :
    Monotone fun n : ℕ ↦ nonautMetricSpanMincard T F n ε := fun _ _ hmn ↦
  biInf_mono fun _ hs y hy ↦
    let ⟨x, hxs, hxy⟩ := hs y hy
    ⟨x, hxs, fun k hk ↦ hxy k (lt_of_lt_of_le hk hmn)⟩

/-- Scale antitonicity of `nonautMetricSepMaxcard`. -/
theorem nonautMetricSepMaxcard_antitone (T : ℕ → X → X) (F : Set X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ nonautMetricSepMaxcard T F n ε := fun _ _ hε ↦
  biSup_mono fun _ hs ↦ ⟨hs.1, fun _ hx _ hy hne ↦
    let ⟨k, hk, hdist⟩ := hs.2 hx hy hne
    ⟨k, hk, hε.trans hdist⟩⟩

/-- Scale antitonicity of `nonautMetricSpanMincard`. -/
theorem nonautMetricSpanMincard_antitone (T : ℕ → X → X) (F : Set X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ nonautMetricSpanMincard T F n ε := fun _ _ hε ↦
  biInf_mono fun _ hs y hy ↦
    let ⟨x, hxs, hxy⟩ := hs y hy
    ⟨x, hxs, fun k hk ↦ (hxy k hk).trans_le hε⟩

/-- Subset monotonicity of `nonautMetricSepMaxcard`. -/
theorem nonautMetricSepMaxcard_monotone_subset (T : ℕ → X → X) (n : ℕ) (ε : ℝ) :
    Monotone fun F : Set X ↦ nonautMetricSepMaxcard T F n ε := fun _ _ hF ↦
  biSup_mono fun _ hs ↦ ⟨hs.1.trans hF, hs.2⟩

/-- For a constant sequence `fun _ ↦ f`, `nonautMetricSepMaxcard` reduces to `metricSepMaxcard`. -/
theorem nonautMetricSepMaxcard_const (f : X → X) (F : Set X) (n : ℕ) (ε : ℝ) :
    nonautMetricSepMaxcard (fun _ ↦ f) F n ε = metricSepMaxcard f F n ε := by
  rw [nonautMetricSepMaxcard_def, metricSepMaxcard_def]
  simp only [isNonautMetricSeparated_const]

/-- For a constant sequence `fun _ ↦ f`, `nonautMetricSpanMincard` reduces to
`metricSpanMincard`. -/
theorem nonautMetricSpanMincard_const (f : X → X) (F : Set X) (n : ℕ) (ε : ℝ) :
    nonautMetricSpanMincard (fun _ ↦ f) F n ε = metricSpanMincard f F n ε := by
  rw [nonautMetricSpanMincard_def, metricSpanMincard_def]
  simp only [isNonautMetricSpanning_const]

/-- At `F = ∅`, `nonautMetricSepMaxcard` vanishes. -/
@[simp] theorem nonautMetricSepMaxcard_empty (T : ℕ → X → X) (n : ℕ) (ε : ℝ) :
    nonautMetricSepMaxcard T ∅ n ε = 0 := by
  rw [nonautMetricSepMaxcard_def]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun s hs ↦ ?_)
  have hs0 : s = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hs.1)
  simp [hs0]

/-- At `F = ∅`, `nonautMetricSpanMincard` vanishes. -/
@[simp] theorem nonautMetricSpanMincard_empty (T : ℕ → X → X) (n : ℕ) (ε : ℝ) :
    nonautMetricSpanMincard T ∅ n ε = 0 :=
  nonpos_iff_eq_zero.mp <|
    (IsNonautMetricSpanning.nonautMetricSpanMincard_le_card (T := T) (F := ∅) (n := n) (ε := ε)
      (s := ∅) (fun _ hy ↦ False.elim hy)).trans (by simp)

/-- On a nonempty set `F`, `1 ≤ nonautMetricSepMaxcard T F n ε` for all `n` and `ε`. -/
lemma one_le_nonautMetricSepMaxcard (T : ℕ → X → X) {F : Set X} (hF : F.Nonempty) (n : ℕ) (ε : ℝ) :
    1 ≤ nonautMetricSepMaxcard T F n ε := by
  obtain ⟨x, hx⟩ := hF
  have hsep : IsNonautMetricSeparated T F n ε ({x} : Finset X) := by
    rw [Finset.coe_singleton]
    exact ⟨Set.singleton_subset_iff.mpr hx, Set.pairwise_singleton x _⟩
  simpa using hsep.card_le_nonautMetricSepMaxcard

/-- Non-autonomous spanning-separated inequality `r_n(T, F, ε) ≤ s_n(T, F, ε)` for `0 < ε`. -/
theorem nonautMetricSpanMincard_le_nonautMetricSepMaxcard (T : ℕ → X → X) (F : Set X) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) : nonautMetricSpanMincard T F n ε ≤ nonautMetricSepMaxcard T F n ε := by
  classical
  -- Step 1: Handle the degenerate cases `F = ∅`, `n = 0`, and `nonautMetricSepMaxcard = ⊤`.
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  rcases n.eq_zero_or_pos with rfl | _
  · obtain ⟨x, hx⟩ := hF
    have hspan : IsNonautMetricSpanning T F 0 ε ({x} : Finset X) := fun _ _ ↦
      ⟨x, Finset.mem_coe.mpr (Finset.mem_singleton_self x),
        fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    exact (hspan.nonautMetricSpanMincard_le_card.trans (by simp)).trans
      (one_le_nonautMetricSepMaxcard T ⟨x, hx⟩ 0 ε)
  · rcases eq_top_or_lt_top (nonautMetricSepMaxcard T F n ε) with htop | hfin
    · exact htop ▸ le_top
    · -- Step 2: Maximal `(n, ε)`-separated `s ⊆ F` must `(n, ε)`-span `F`.
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
      have h_bdda :
          BddAbove (Finset.card '' {s : Finset X | IsNonautMetricSeparated T F n ε s}) :=
        ⟨k, fun _ ⟨s, hs, hcard⟩ ↦ by
          rw [← hcard, ← ENat.natCast_le_natCast, hk]
          exact hs.card_le_nonautMetricSepMaxcard⟩
      have h_nemp :
          (Finset.card '' {s : Finset X | IsNonautMetricSeparated T F n ε s}).Nonempty :=
        ⟨0, ∅, by simp [isNonautMetricSeparated_iff], Finset.card_empty⟩
      obtain ⟨s, hs, hs_max⟩ := Nat.sSup_mem h_nemp h_bdda
      have hs_span : IsNonautMetricSpanning T F n ε s := fun y hy ↦ by
        by_contra! hfar
        have hy_not_mem : y ∉ s := fun hys ↦ by
          obtain ⟨_, _, hge⟩ := hfar y hys
          rw [dist_self] at hge
          exact hge.not_gt hε
        have hins : IsNonautMetricSeparated T F n ε (insert y s : Finset X) := by
          rw [Finset.coe_insert]
          refine ⟨Set.insert_subset hy hs.1, fun a ha b hb hab ↦ ?_⟩
          rcases Set.mem_insert_iff.mp ha with rfl | has <;>
            rcases Set.mem_insert_iff.mp hb with rfl | hbs
          · exact absurd rfl hab
          · exact hfar b hbs
          · obtain ⟨j, hj, hge⟩ := hfar a has
            exact ⟨j, hj, by rwa [dist_comm]⟩
          · exact hs.2 has hbs hab
        have hle_sup := le_csSup h_bdda ⟨insert y s, hins, rfl⟩
        rw [← hs_max, Finset.card_insert_of_notMem hy_not_mem] at hle_sup
        omega
      exact hs_span.nonautMetricSpanMincard_le_card.trans hs.card_le_nonautMetricSepMaxcard

/-- Non-autonomous separated-spanning inequality `s_n(T, F, ε) ≤ r_n(T, F, ε / 2)`. -/
theorem nonautMetricSepMaxcard_le_nonautMetricSpanMincard_half (T : ℕ → X → X) (F : Set X)
    (n : ℕ) (ε : ℝ) :
    nonautMetricSepMaxcard T F n ε ≤ nonautMetricSpanMincard T F n (ε / 2) := by
  classical
  refine iSup₂_le fun s hs ↦ le_iInf₂ fun t ht ↦ ?_
  choose φ hφ using fun x : s ↦
    show ∃ z : t, ∀ k < n, dist (forwardComp T k x.1) (forwardComp T k z.1) < ε / 2 from
      let ⟨z, hzt, hxz⟩ := ht x.1 (hs.1 x.2)
      ⟨⟨z, Finset.mem_coe.mp hzt⟩, hxz⟩
  have hinj : Function.Injective φ := fun x₁ x₂ heq ↦ by
    by_contra hne
    obtain ⟨k, hk, hge⟩ := hs.2 x₁.2 x₂.2 (fun h ↦ hne (Subtype.ext h))
    linarith [dist_triangle_right (forwardComp T k x₁.1) (forwardComp T k x₂.1)
      (forwardComp T k (φ x₁).1), hφ x₁ k hk, heq ▸ hφ x₂ k hk]
  exact WithTop.coe_le_coe.mpr (by simpa using Fintype.card_le_of_injective φ hinj)

end NonautBowenDefs

section NonautTopEntropy

variable {X : Type*} [PseudoMetricSpace X]

/-- **Kolyada–Snoha non-autonomous topological entropy** of a sequence `T : ℕ → X → X` on a
subset `F ⊆ X`, defined as `sup_{ε > 0} expGrowthSup (n ↦ nonautMetricSepMaxcard T F (n + 1) ε)`
in `EReal`. -/
@[expose] noncomputable def nonautTopEntropy (T : ℕ → X → X) (F : Set X) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n ↦ (nonautMetricSepMaxcard T F (n + 1) ε : ℝ≥0∞)

/-- Definitional unfolding of `Dynamics.nonautTopEntropy`. -/
lemma nonautTopEntropy_def (T : ℕ → X → X) (F : Set X) :
    nonautTopEntropy T F =
      ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n ↦ (nonautMetricSepMaxcard T F (n + 1) ε : ℝ≥0∞) :=
  rfl

/-- Zero-indexed separated supremum formula for `Dynamics.nonautTopEntropy`. -/
theorem nonautTopEntropy_eq_sSup_zero_indexed (T : ℕ → X → X) (F : Set X) :
    nonautTopEntropy T F =
      ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n ↦ (nonautMetricSepMaxcard T F n ε : ℝ≥0∞) := by
  rw [nonautTopEntropy_def]
  refine iSup_congr fun ε ↦ iSup_congr fun _ ↦ ?_
  exact (Monotone.expGrowthSup_add_const (fun _ _ hmn ↦
    ENat.toENNReal_mono (nonautMetricSepMaxcard_monotone_time T F ε hmn)) 1)

/-- Spanning-set supremum formula for `Dynamics.nonautTopEntropy`. -/
theorem nonautTopEntropy_eq_sSup_metricSpan (T : ℕ → X → X) (F : Set X) :
    nonautTopEntropy T F = ⨆ (ε : ℝ) (_ : 0 < ε),
      expGrowthSup fun n ↦ (nonautMetricSpanMincard T F (n + 1) ε : ℝ≥0∞) := by
  rw [nonautTopEntropy_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ε hε ↦ le_iSup₂_of_le (ε / 2) (half_pos hε) <|
      expGrowthSup_monotone fun n ↦
        ENat.toENNReal_mono (nonautMetricSepMaxcard_le_nonautMetricSpanMincard_half T F (n + 1) ε)
  · refine iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (nonautMetricSpanMincard_le_nonautMetricSepMaxcard T F (n + 1) hε)

/-- Zero-indexed spanning-set supremum formula for `Dynamics.nonautTopEntropy`. -/
theorem nonautTopEntropy_eq_sSup_metricSpan_zero_indexed (T : ℕ → X → X) (F : Set X) :
    nonautTopEntropy T F =
      ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n ↦ (nonautMetricSpanMincard T F n ε : ℝ≥0∞) := by
  rw [nonautTopEntropy_eq_sSup_metricSpan]
  refine iSup_congr fun ε ↦ iSup_congr fun _ ↦ ?_
  exact (Monotone.expGrowthSup_add_const (fun _ _ hmn ↦
    ENat.toENNReal_mono (nonautMetricSpanMincard_monotone_time T F ε hmn)) 1)

/-- Right-hand limit `lim_{ε → 0⁺} expGrowthSup (n ↦ s_{n+1}(T, F, ε)) = nonautTopEntropy T F`. -/
theorem tendsto_nonautMetricSep_nonautTopEntropy (T : ℕ → X → X) (F : Set X) :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n ↦ (nonautMetricSepMaxcard T F (n + 1) ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (nonautTopEntropy T F)) := by
  have hsSup : nonautTopEntropy T F =
      sSup ((fun ε : ℝ ↦ expGrowthSup fun n ↦ (nonautMetricSepMaxcard T F (n + 1) ε : ℝ≥0∞)) ''
        Set.Ioi 0) := by
    rw [sSup_image, nonautTopEntropy_def]; rfl
  rw [hsSup]
  exact AntitoneOn.tendsto_nhdsGT (fun _ _ _ _ hε ↦ expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (nonautMetricSepMaxcard_antitone T F (n + 1) hε)) (OrderTop.bddAbove _)

/-- Right-hand limit `lim_{ε → 0⁺} expGrowthSup (n ↦ r_{n+1}(T, F, ε)) = nonautTopEntropy T F`. -/
theorem tendsto_nonautMetricSpan_nonautTopEntropy (T : ℕ → X → X) (F : Set X) :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n ↦ (nonautMetricSpanMincard T F (n + 1) ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (nonautTopEntropy T F)) := by
  have hsSup : nonautTopEntropy T F =
      sSup ((fun ε : ℝ ↦ expGrowthSup fun n ↦ (nonautMetricSpanMincard T F (n + 1) ε : ℝ≥0∞)) ''
        Set.Ioi 0) := by
    rw [sSup_image, nonautTopEntropy_eq_sSup_metricSpan]; rfl
  rw [hsSup]
  exact AntitoneOn.tendsto_nhdsGT (fun _ _ _ _ hε ↦ expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (nonautMetricSpanMincard_antitone T F (n + 1) hε)) (OrderTop.bddAbove _)

/-- Autonomous reduction: for a constant sequence `fun _ ↦ f`, `nonautTopEntropy` coincides with
`Dynamics.coverEntropy f F`. -/
theorem nonautTopEntropy_const (f : X → X) (F : Set X) :
    nonautTopEntropy (fun _ ↦ f) F = coverEntropy f F := by
  rw [nonautTopEntropy_eq_sSup_zero_indexed, coverEntropy_eq_sSup_metricSep, sSup_image]
  simp only [nonautMetricSepMaxcard_const]; rfl

/-- On the empty set `∅`, `nonautTopEntropy T ∅ = ⊥` (`-∞`). -/
@[simp] theorem nonautTopEntropy_empty (T : ℕ → X → X) : nonautTopEntropy T ∅ = ⊥ := by
  rw [nonautTopEntropy_def]
  simp [show (fun _ : ℕ ↦ (0 : ℝ≥0∞)) = 0 from rfl, expGrowthSup_zero]

/-- On any nonempty subset `F`, `0 ≤ nonautTopEntropy T F`. -/
theorem nonautTopEntropy_nonneg (T : ℕ → X → X) {F : Set X} (hF : F.Nonempty) :
    0 ≤ nonautTopEntropy T F := by
  have h1 : expGrowthSup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) ≤
      expGrowthSup fun n ↦ (nonautMetricSepMaxcard T F (n + 1) 1 : ℝ≥0∞) :=
    expGrowthSup_monotone fun n ↦ by
      simpa using ENat.toENNReal_mono (one_le_nonautMetricSepMaxcard T hF (n + 1) 1)
  rw [expGrowthSup_const one_ne_zero one_ne_top] at h1
  rw [nonautTopEntropy_def]
  exact h1.trans (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦
    expGrowthSup fun n ↦ (nonautMetricSepMaxcard T F (n + 1) ε : ℝ≥0∞)) 1 zero_lt_one)

/-- Subset monotonicity of `Dynamics.nonautTopEntropy`. -/
@[gcongr] theorem nonautTopEntropy_mono (T : ℕ → X → X) {F₁ F₂ : Set X} (hF : F₁ ⊆ F₂) :
    nonautTopEntropy T F₁ ≤ nonautTopEntropy T F₂ := by
  rw [nonautTopEntropy_def, nonautTopEntropy_def]
  exact iSup₂_mono fun ε _ ↦ expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (nonautMetricSepMaxcard_monotone_subset T (n + 1) ε hF)

private lemma dist_forwardComp_le_of_dist_le {T : ℕ → X → X} {G : Set X}
    (hG : ∀ n, MapsTo (T n) G G)
    (hnonexp : ∀ n, ∀ x ∈ G, ∀ y ∈ G, dist (T n x) (T n y) ≤ dist x y) :
    ∀ k : ℕ, ∀ x ∈ G, ∀ y ∈ G, dist (forwardComp T k x) (forwardComp T k y) ≤ dist x y
  | 0, _, _, _, _ => le_rfl
  | k + 1, x, hx, y, hy => by
    have hmem : ∀ j : ℕ, ∀ z ∈ G, forwardComp T j z ∈ G := fun j z hz ↦ by
      induction j with
      | zero => exact hz
      | succ m ih => rw [forwardComp_succ, Function.comp_apply]; exact hG m ih
    rw [forwardComp_succ, Function.comp_apply, Function.comp_apply]
    exact (hnonexp k _ (hmem k x hx) _ (hmem k y hy)).trans
      (dist_forwardComp_le_of_dist_le hG hnonexp k x hx y hy)

/-- Non-autonomous sequences of distance-nonincreasing maps on a common `T_n`-invariant superset
`G ⊇ F` have zero topological entropy on any nonempty totally bounded `F`. -/
theorem nonautTopEntropy_eq_zero_of_dist_le {T : ℕ → X → X} {F G : Set X} (hF_ne : F.Nonempty)
    (hF_tb : TotallyBounded F) (hFG : F ⊆ G) (hG : ∀ n, MapsTo (T n) G G)
    (hnonexp : ∀ n, ∀ x ∈ G, ∀ y ∈ G, dist (T n x) (T n y) ≤ dist x y) :
    nonautTopEntropy T F = 0 := by
  classical
  refine le_antisymm ?_ (nonautTopEntropy_nonneg T hF_ne)
  rw [nonautTopEntropy_eq_sSup_metricSpan]
  refine iSup₂_le fun ε hε ↦ ?_
  -- Step 1: Cover `F` by finitely many `(ε / 2)`-balls and pick a point in each nonempty slice.
  rcases Metric.totallyBounded_iff.mp hF_tb (ε / 2) (half_pos hε) with ⟨t, htf, hcov⟩
  let u : Finset X := htf.toFinset.filter fun z ↦ (Metric.ball z (ε / 2) ∩ F).Nonempty
  have hpt : ∀ z ∈ u, (Metric.ball z (ε / 2) ∩ F).Nonempty := fun _ hz ↦ (Finset.mem_filter.mp hz).2
  let s : Finset X := u.attach.image fun z ↦ (hpt z.1 z.2).some
  -- Step 2: Nonexpansiveness makes `s` uniformly `(n, ε)`-spanning for all time horizons `n`.
  have hspan : ∀ n : ℕ, IsNonautMetricSpanning T F n ε s := fun _ y hy ↦ by
    rcases Set.mem_iUnion₂.mp (hcov hy) with ⟨z, hzt, hyz⟩
    have hzu : z ∈ u := Finset.mem_filter.mpr ⟨htf.mem_toFinset.mpr hzt, ⟨y, hyz, hy⟩⟩
    refine ⟨(hpt z hzu).some, Finset.mem_image.mpr ⟨⟨z, hzu⟩, Finset.mem_attach _ _, rfl⟩,
      fun k _ ↦ (dist_forwardComp_le_of_dist_le hG hnonexp k y (hFG hy) _
        (hFG (hpt z hzu).some_mem.2)).trans_lt ?_⟩
    linarith [dist_triangle_right y (hpt z hzu).some z, Metric.mem_ball.mp hyz,
      Metric.mem_ball.mp (hpt z hzu).some_mem.1]
  have hle : ∀ n : ℕ, (nonautMetricSpanMincard T F (n + 1) ε : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) * 1 :=
    fun n ↦ by rw [mul_one]; exact_mod_cast (hspan (n + 1)).nonautMetricSpanMincard_le_card
  exact (expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top s.card)
    (Eventually.of_forall hle)).trans_eq (expGrowthSup_const one_ne_zero ENNReal.one_ne_top)

/-- Any sequence of isometries has zero `nonautTopEntropy` on any nonempty totally bounded `F`. -/
theorem nonautTopEntropy_eq_zero_of_isometry {T : ℕ → X → X} {F : Set X} (hF_ne : F.Nonempty)
    (hF_tb : TotallyBounded F) (hiso : ∀ n, Isometry (T n)) : nonautTopEntropy T F = 0 :=
  nonautTopEntropy_eq_zero_of_dist_le hF_ne hF_tb (Set.subset_univ F) (fun n ↦ mapsTo_univ (T n) _)
    fun n x _ y _ ↦ ((hiso n).dist_eq x y).le

/-- The constant identity sequence has zero `nonautTopEntropy` on any nonempty totally bounded
subset `F`. -/
theorem nonautTopEntropy_id {F : Set X} (hF_ne : F.Nonempty) (hF_tb : TotallyBounded F) :
    nonautTopEntropy (fun _ ↦ (id : X → X)) F = 0 :=
  nonautTopEntropy_eq_zero_of_isometry hF_ne hF_tb fun _ ↦ isometry_id

omit [PseudoMetricSpace X] in
private lemma forwardComp_even_toggle (f : X → X) (k : ℕ) :
    forwardComp (fun n ↦ if Even n then f else id) k = f ^[(k + 1) / 2] := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [forwardComp_succ, ih]
    by_cases hm : m % 2 = 0
    · have hev : Even m := Nat.even_iff.mpr hm
      have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      simp only [hev, ↓reduceIte, hdiv, Function.iterate_succ']
    · have hodd : ¬ Even m := fun h ↦ hm (Nat.even_iff.mp h)
      have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
      simp only [hodd, ↓reduceIte, hdiv, Function.id_comp]

private lemma nonautMetricSepMaxcard_even_toggle (f : X → X) (F : Set X) (n : ℕ) (ε : ℝ) :
    nonautMetricSepMaxcard (fun k ↦ if Even k then f else id) F (n + 1) ε =
      metricSepMaxcard f F ((n + 1) / 2 + 1) ε := by
  rw [nonautMetricSepMaxcard_def, metricSepMaxcard_def]
  refine iSup_congr fun s ↦ ?_
  have heq : IsNonautMetricSeparated (fun k ↦ if Even k then f else id) F (n + 1) ε s ↔
      IsMetricSeparated f F ((n + 1) / 2 + 1) ε s := by
    rw [isNonautMetricSeparated_iff, isMetricSeparated_iff]
    refine and_congr_right' (forall₄_congr fun x _ y _ ↦ forall_congr' fun _ ↦ ?_)
    constructor
    · rintro ⟨k, hk, hdist⟩
      rw [forwardComp_even_toggle] at hdist
      exact ⟨(k + 1) / 2, by omega, hdist⟩
    · rintro ⟨j, hj, hdist⟩
      rcases j.eq_zero_or_pos with rfl | hjpos
      · exact ⟨0, Nat.succ_pos n, by simpa [forwardComp_even_toggle] using hdist⟩
      · refine ⟨2 * j - 1, by omega, ?_⟩
        rw [forwardComp_even_toggle, show (2 * j - 1 + 1) / 2 = j by omega]
        exact hdist
  simp only [heq]

/-- Alternating `f` at even steps and `id` at odd steps halves topological entropy:
`nonautTopEntropy (fun n ↦ if Even n then f else id) F = (1 / 2 : ℝ) * coverEntropy f F`. -/
theorem nonautTopEntropy_even_toggle (f : X → X) (F : Set X) :
    nonautTopEntropy (fun n ↦ if Even n then f else id) F =
      ((1 / 2 : ℝ) : EReal) * coverEntropy f F := by
  -- Step 1: Establish the time-rescaling limit `((n + 1) / 2 + 1) / n → 1 / 2` in `EReal`.
  have ht : Tendsto (fun n : ℕ ↦ ((((n + 1) / 2 + 1 : ℕ) : ℝ) / (n : ℝ))) atTop
      (𝓝 (1 / 2 : ℝ)) := by
    have hlow : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (((n + 1) / 2 + 1 : ℕ) : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hn_pos]
      have hnat : n ≤ 2 * ((n + 1) / 2 + 1) := by omega
      have hreal : (n : ℝ) ≤ 2 * (((n + 1) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hhi : ∀ᶠ n : ℕ in atTop,
        (((n + 1) / 2 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 2 + 2 / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
      have hnat : 2 * ((n + 1) / 2 + 1) ≤ n + 4 := by omega
      have hreal : 2 * (((n + 1) / 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 4 := by exact_mod_cast hnat
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 2 / (n : ℝ)) atTop (𝓝 (1 / 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hhi
  have ht_er : Tendsto (fun n : ℕ ↦ ((((n + 1) / 2 + 1 : ℕ) : EReal) / (n : EReal))) atTop
      (𝓝 ((1 / 2 : ℝ) : EReal)) :=
    (EReal.tendsto_coe.mpr ht).congr' (Eventually.of_forall fun n ↦ by
      rw [EReal.coe_div]; norm_cast)
  -- Step 2: Deduce `expGrowthSup` scaling at every scale `ε > 0`.
  have hscale (ε : ℝ) :
      expGrowthSup (fun n ↦ (nonautMetricSepMaxcard (fun k ↦ if Even k then f else id) F
        (n + 1) ε : ℝ≥0∞)) =
        ((1 / 2 : ℝ) : EReal) * expGrowthSup (fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞)) := by
    have heq : (fun n : ℕ ↦ (nonautMetricSepMaxcard (fun k ↦ if Even k then f else id) F
        (n + 1) ε : ℝ≥0∞)) = (fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞)) ∘
        fun n ↦ (n + 1) / 2 + 1 := by
      ext n; exact congrArg ENat.toENNReal (nonautMetricSepMaxcard_even_toggle f F n ε)
    have hmono : Monotone fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞) := fun m₁ m₂ hm ↦
      ENat.toENNReal_mono <| by
        rw [metricSepMaxcard_def, metricSepMaxcard_def]
        exact biSup_mono fun s hs ↦ by
          rw [isMetricSeparated_iff] at hs ⊢
          exact ⟨hs.1, fun x hx y hy hne ↦
            let ⟨k, hk, hd⟩ := hs.2 hx hy hne
            ⟨k, lt_of_lt_of_le hk hm, hd⟩⟩
    rw [heq]
    exact hmono.expGrowthSup_comp ht_er (by norm_num) (EReal.coe_ne_top _)
  -- Step 3: Pull `(1 / 2 : ℝ)` across the supremum over `ε > 0` via mutual rescaling bounds.
  rw [nonautTopEntropy_def, coverEntropy_eq_sSup_metricSep, sSup_image]
  simp_rw [hscale]
  refine le_antisymm (iSup₂_le fun ε hε ↦ mul_le_mul_of_nonneg_left
    (le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ) ↦
      expGrowthSup fun m ↦ (metricSepMaxcard f F m δ : ℝ≥0∞)) ε hε) (by norm_num)) ?_
  have hcancel (x : EReal) : ((2 : ℝ) : EReal) * (((1 / 2 : ℝ) : EReal) * x) = x := by
    induction x with
    | bot =>
      rw [EReal.mul_bot_of_pos (by norm_num), EReal.mul_bot_of_pos (by norm_num)]
    | top =>
      rw [EReal.mul_top_of_pos (by norm_num), EReal.mul_top_of_pos (by norm_num)]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul]
      exact congrArg ((↑) : ℝ → EReal) (by ring)
  have hcancel' (x : EReal) : ((1 / 2 : ℝ) : EReal) * (((2 : ℝ) : EReal) * x) = x := by
    rw [← mul_assoc, ← EReal.coe_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, EReal.coe_one, one_mul]
  suffices h : ⨆ (ε : ℝ) (_ : 0 < ε),
      expGrowthSup (fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞)) ≤
      ((2 : ℝ) : EReal) * ⨆ (ε : ℝ) (_ : 0 < ε), ((1 / 2 : ℝ) : EReal) *
        expGrowthSup (fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞)) by
    calc ((1 / 2 : ℝ) : EReal) * ⨆ (ε : ℝ) (_ : 0 < ε),
          expGrowthSup (fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞))
        ≤ ((1 / 2 : ℝ) : EReal) * (((2 : ℝ) : EReal) * ⨆ (ε : ℝ) (_ : 0 < ε),
            ((1 / 2 : ℝ) : EReal) *
              expGrowthSup (fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞))) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := hcancel' _
  refine iSup₂_le fun ε hε ↦ ?_
  calc expGrowthSup (fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞))
      = ((2 : ℝ) : EReal) * (((1 / 2 : ℝ) : EReal) *
          expGrowthSup (fun m ↦ (metricSepMaxcard f F m ε : ℝ≥0∞))) := (hcancel _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ) ↦
        ((1 / 2 : ℝ) : EReal) *
          expGrowthSup (fun m ↦ (metricSepMaxcard f F m δ : ℝ≥0∞))) ε hε) (by norm_num)

end NonautTopEntropy

section Witnesses

private lemma exists_pow_two_mul_odd (d : ℕ) (hd : 0 < d) :
    ∃ a q : ℕ, d = 2 ^ a * (2 * q + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨q, rfl⟩
    · have hm_pos : 0 < m := by omega
      have hm_lt : m < d := by omega
      obtain ⟨a, q, hmq⟩ := ih m hm_lt hm_pos
      refine ⟨a + 1, q, ?_⟩
      rw [hm, hmq, pow_succ']
      ring
    · exact ⟨0, q, by ring⟩

private lemma forwardComp_circle_sq (k : ℕ) (θ : ℝ) :
    forwardComp (fun _ (x : Circle) ↦ x ^ 2) k (Circle.exp θ) = Circle.exp ((2 ^ k : ℕ) * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [forwardComp_succ, Function.comp_apply, ih]
    apply Circle.ext
    rw [Circle.coe_pow, Circle.coe_exp, Circle.coe_exp]
    push_cast
    rw [← Complex.exp_nat_mul]
    congr 1
    ring

private lemma dist_circle_exp_le (a b : ℝ) : dist (Circle.exp a) (Circle.exp b) ≤ |a - b| := by
  have hd : dist (Circle.exp a) (Circle.exp b) =
      ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ := by
    change dist (Circle.exp a : ℂ) (Circle.exp b : ℂ) = _
    rw [Complex.dist_eq, Circle.coe_exp, Circle.coe_exp]
    rw [show (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)) =
        Complex.exp (b * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hd]
  let θ : ℝ := a - b
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h2
      linarith
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      calc (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * Real.cos θ + 1 := by ring
        _ = 1 - 2 * Real.cos θ + 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hcos]; ring
    rw [htrig]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
    calc 4 * Real.sin (θ / 2) ^ 2 ≤ 4 * (θ / 2) ^ 2 := by linarith
      _ = |θ| ^ 2 := by rw [sq_abs]; ring
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

/-- On the compact nontrivial unit circle `Circle`, the constant identity sequence has zero
`nonautTopEntropy`. -/
theorem nonautTopEntropy_circle_id :
    nonautTopEntropy (fun _ ↦ (id : Circle → Circle)) Set.univ = 0 :=
  nonautTopEntropy_id Set.univ_nonempty isCompact_univ.totallyBounded

/-- Any sequence of circle rotations `x ↦ r n * x` on `Circle` has zero `nonautTopEntropy`. -/
theorem nonautTopEntropy_circle_rotations (r : ℕ → Circle) :
    nonautTopEntropy (fun n (x : Circle) ↦ r n * x) Set.univ = 0 := by
  refine nonautTopEntropy_eq_zero_of_isometry Set.univ_nonempty isCompact_univ.totallyBounded
    fun n ↦ Isometry.of_dist_eq fun x y ↦ ?_
  change dist ((r n * x : Circle) : ℂ) ((r n * y : Circle) : ℂ) = dist (x : ℂ) (y : ℂ)
  rw [Complex.dist_eq, Complex.dist_eq, Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul,
    Circle.norm_coe, one_mul]

/-- Non-vacuity zero-entropy witness: a nontrivial compact metric space (`Circle`) with a
time-varying sequence `T` (`T 0 ≠ T 1`) of rotations having `nonautTopEntropy T Set.univ = 0`. -/
theorem exists_nontrivial_nonautTopEntropy_eq_zero :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X)
      (T : ℕ → X → X), T 0 ≠ T 1 ∧ nonautTopEntropy T Set.univ = 0 := by
  let r : ℕ → Circle := fun n ↦ if Even n then -1 else 1
  let T : ℕ → Circle → Circle := fun n x ↦ r n * x
  refine ⟨Circle, inferInstance, inferInstance, ⟨1, -1, (Circle.neg_ne_self (1 : Circle)).symm⟩,
    T, ?_, nonautTopEntropy_circle_rotations r⟩
  intro h
  have h1 : (-1 : Circle) = 1 := by simpa [T, r] using congrFun h 1
  exact Circle.neg_ne_self (1 : Circle) h1

private lemma nonautTopEntropy_le_log_two_of_span {X : Type*} [PseudoMetricSpace X]
    {T : ℕ → X → X} {F : Set X}
    (hspan : ∀ ε > 0, ∃ C : ℕ, ∀ n : ℕ,
      nonautMetricSpanMincard T F (n + 1) ε ≤ ((2 ^ C * 2 ^ n : ℕ) : ℕ∞)) :
    nonautTopEntropy T F ≤ ENNReal.log 2 := by
  rw [nonautTopEntropy_eq_sSup_metricSpan]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := hspan ε hε
  have hev : ∀ n : ℕ, (nonautMetricSpanMincard T F (n + 1) ε : ℝ≥0∞) ≤
      (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞) ^ n := fun n ↦ by
    have h := ENat.toENNReal_mono (hC n)
    rwa [ENat.toENNReal_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  exact (expGrowthSup_le_of_eventually_le (ENNReal.pow_ne_top (by norm_num))
    (Eventually.of_forall hev)).trans_eq expGrowthSup_pow

private lemma log_two_le_nonautTopEntropy_of_sep {X : Type*} [PseudoMetricSpace X]
    {T : ℕ → X → X} {F : Set X} (hF : F.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ n : ℕ, ((2 ^ (n + 1) : ℕ) : ℕ∞) ≤ nonautMetricSepMaxcard T F (n + 1) ε) :
    ENNReal.log 2 ≤ nonautTopEntropy T F := by
  have hpow : ENNReal.log (2 : ℝ≥0∞) ≤
      expGrowthSup fun n : ℕ ↦ (nonautMetricSepMaxcard T F (n + 1) ε : ℝ≥0∞) := by
    rw [← expGrowthSup_pow (b := (2 : ℝ≥0∞))]
    refine (expGrowthSup_monotone fun n ↦ ?_).trans_eq (Monotone.expGrowthSup_add_const
      (fun _ _ hmn ↦ ENat.toENNReal_mono (nonautMetricSepMaxcard_monotone_time T F ε hmn)) 1).symm
    cases n with
    | zero => simpa using ENat.toENNReal_mono (one_le_nonautMetricSepMaxcard T hF 0 ε)
    | succ m =>
      have h2 := ENat.toENNReal_mono (hsep m)
      rwa [ENat.toENNReal_coe, Nat.cast_pow, Nat.cast_ofNat] at h2
  rw [nonautTopEntropy_def]
  exact hpow.trans (le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ) ↦
    expGrowthSup fun n ↦ (nonautMetricSepMaxcard T F (n + 1) δ : ℝ≥0∞)) ε hε)

private lemma circle_sq_span_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ n : ℕ,
      nonautMetricSpanMincard (fun _ (x : Circle) ↦ x ^ 2) Set.univ (n + 1) ε ≤
        ((2 ^ C * 2 ^ n : ℕ) : ℕ∞) := by
  classical
  -- Step 1: Choose grid resolution `M` with `π / 2 ^ M < ε` and form a uniform `(N + 1)`-grid.
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε Real.pi_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hM_pi : Real.pi / (2 : ℝ) ^ M < ε := by
    rw [one_div, inv_pow] at hM
    calc Real.pi / (2 : ℝ) ^ M = Real.pi * ((2 : ℝ) ^ M)⁻¹ := div_eq_mul_inv _ _
      _ < Real.pi * (ε / Real.pi) := mul_lt_mul_of_pos_left hM Real.pi_pos
      _ = ε := mul_div_cancel₀ _ Real.pi_pos.ne'
  refine ⟨M + 2, fun n ↦ ?_⟩
  let N : ℕ := 2 ^ (n + M + 1)
  let grid : Fin (N + 1) → Circle := fun j ↦
    Circle.exp (-Real.pi + 2 * Real.pi * (j : ℝ) / (N : ℝ))
  let s : Finset Circle := Finset.univ.image grid
  -- Step 2: Snap each `y = Circle.exp θ` to `grid ⌊t⌋` and propagate the `2π / N` error by `2 ^ k`.
  have hs_span : IsNonautMetricSpanning (fun _ (x : Circle) ↦ x ^ 2) Set.univ (n + 1) ε s :=
    fun y _ ↦ by
      let θ : ℝ := Complex.arg (y : ℂ)
      have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc (y : ℂ)
      have hy_exp : Circle.exp θ = y := Circle.ext <| by
        have hnorm := Complex.norm_mul_exp_arg_mul_I (y : ℂ)
        rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hnorm
        simpa [Circle.coe_exp] using hnorm
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (pow_pos two_pos _)
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      let t : ℝ := (θ + Real.pi) / (2 * Real.pi) * (N : ℝ)
      have ht_nonneg : 0 ≤ t := by
        have : 0 ≤ θ + Real.pi := by linarith [hθ_mem.1]
        dsimp only [t]; positivity
      have ht_le : t ≤ (N : ℝ) := by
        have : θ + Real.pi ≤ 2 * Real.pi := by linarith [hθ_mem.2]
        calc t ≤ (2 * Real.pi) / (2 * Real.pi) * (N : ℝ) := by dsimp only [t]; gcongr
          _ = (N : ℝ) := by rw [div_self h2pi_pos.ne', one_mul]
      let j : ℕ := Nat.floor t
      have hj_le : j ≤ N := by exact_mod_cast (Nat.floor_le ht_nonneg).trans ht_le
      refine ⟨grid ⟨j, Nat.lt_succ_of_le hj_le⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), fun k hk ↦ ?_⟩
      rw [← hy_exp, forwardComp_circle_sq, forwardComp_circle_sq]
      have hdiff_abs : |θ - (-Real.pi + 2 * Real.pi * (j : ℝ) / (N : ℝ))| ≤
          2 * Real.pi / (N : ℝ) := by
        have hfl1 : (j : ℝ) ≤ t := Nat.floor_le ht_nonneg
        have hfl2 : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
        have hdiff_eq : θ - (-Real.pi + 2 * Real.pi * (j : ℝ) / (N : ℝ)) =
            (2 * Real.pi / (N : ℝ)) * (t - (j : ℝ)) := by
          dsimp only [t]; field_simp [h2pi_pos.ne', hN_pos.ne']; ring
        rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
        nlinarith [show (0 : ℝ) ≤ 2 * Real.pi / (N : ℝ) by positivity]
      calc dist (Circle.exp ((2 ^ k : ℕ) * θ))
            (Circle.exp ((2 ^ k : ℕ) * (-Real.pi + 2 * Real.pi * (j : ℝ) / (N : ℝ))))
          ≤ |(2 ^ k : ℕ) * θ - (2 ^ k : ℕ) * (-Real.pi + 2 * Real.pi * (j : ℝ) / (N : ℝ))| :=
            dist_circle_exp_le _ _
        _ = (2 : ℝ) ^ k * |θ - (-Real.pi + 2 * Real.pi * (j : ℝ) / (N : ℝ))| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ n * (2 * Real.pi / (N : ℝ)) := by
            refine mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.mp hk))
              hdiff_abs (abs_nonneg _) (by positivity)
        _ = Real.pi / (2 : ℝ) ^ M := by
            dsimp only [N]; push_cast; rw [pow_add, pow_add, pow_one]; field_simp
        _ < ε := hM_pi
  -- Step 3: Bound the grid cardinality by `2 ^ (M + 2) * 2 ^ n`.
  have hcard_le : s.card ≤ 2 ^ (M + 2) * 2 ^ n := by
    have hpow_pos : 1 ≤ 2 ^ (n + M + 1) := Nat.one_le_pow _ _ two_pos
    have h1 : s.card ≤ N + 1 := Finset.card_image_le.trans (by simp)
    have h2 : N + 1 ≤ 2 ^ (n + M + 2) := by
      dsimp only [N]; rw [show n + M + 2 = (n + M + 1) + 1 by omega, pow_succ]; omega
    exact h1.trans (h2.trans_eq (by rw [show n + M + 2 = (M + 2) + n by omega, pow_add]))
  exact hs_span.nonautMetricSpanMincard_le_card.trans (by exact_mod_cast hcard_le)

private lemma circle_sq_sep_bound (n : ℕ) :
    ((2 ^ (n + 1) : ℕ) : ℕ∞) ≤
      nonautMetricSepMaxcard (fun _ (x : Circle) ↦ x ^ 2) Set.univ (n + 1) 2 := by
  classical
  -- Step 1: Show the `2 ^ (n + 1)` roots of unity separate to distance `2` before `n + 1`.
  let f : Circle → Circle := fun x ↦ x ^ 2
  let pt : Fin (2 ^ (n + 1)) → Circle := fun m ↦
    Circle.exp (2 * Real.pi * (m : ℝ) / (2 ^ (n + 1) : ℝ))
  have hordered : ∀ a b : Fin (2 ^ (n + 1)), a.1 < b.1 → ∃ k < n + 1, (2 : ℝ) ≤
      dist (forwardComp (fun _ ↦ f) k (pt a)) (forwardComp (fun _ ↦ f) k (pt b)) := by
    intro a b hab
    obtain ⟨u, q, hdu⟩ := exists_pow_two_mul_odd (b.1 - a.1) (Nat.sub_pos_of_lt hab)
    have hu_lt : u < n + 1 := by
      by_contra hu_ge
      have h1 : 2 ^ (n + 1) ≤ 2 ^ u := Nat.pow_le_pow_right two_pos (not_lt.mp hu_ge)
      have h2 : 2 ^ u ≤ b.1 - a.1 := by rw [hdu]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    let k : ℕ := n - u
    refine ⟨k, by omega, ?_⟩
    rw [forwardComp_circle_sq, forwardComp_circle_sq]
    have hpow_mul : 2 ^ k * (b.1 - a.1) = q * 2 ^ (n + 1) + 2 ^ n := by
      rw [hdu, ← mul_assoc, ← pow_add, show k + u = n by omega, mul_add, mul_one,
        ← mul_assoc, mul_comm (2 ^ n) 2, ← pow_succ']
      ring
    have hsub_eq : (2 ^ k : ℕ) * (2 * Real.pi * (b.1 : ℝ) / (2 ^ (n + 1) : ℝ)) -
        (2 ^ k : ℕ) * (2 * Real.pi * (a.1 : ℝ) / (2 ^ (n + 1) : ℝ)) =
        (q : ℝ) * (2 * Real.pi) + Real.pi := by
      have hba : (b.1 : ℝ) - (a.1 : ℝ) = ((b.1 - a.1 : ℕ) : ℝ) := by rw [Nat.cast_sub hab.le]
      have hpow_real : ((2 ^ k * (b.1 - a.1) : ℕ) : ℝ) =
          (q : ℝ) * (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ n := by exact_mod_cast hpow_mul
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos two_pos _
      calc (2 ^ k : ℕ) * (2 * Real.pi * (b.1 : ℝ) / (2 ^ (n + 1) : ℝ)) -
            (2 ^ k : ℕ) * (2 * Real.pi * (a.1 : ℝ) / (2 ^ (n + 1) : ℝ))
          = 2 * Real.pi * ((2 ^ k : ℕ) * ((b.1 : ℝ) - (a.1 : ℝ))) / (2 ^ (n + 1) : ℝ) := by ring
        _ = 2 * Real.pi * ((2 ^ k * (b.1 - a.1) : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) := by
            rw [hba]; push_cast; rfl
        _ = 2 * Real.pi * ((q : ℝ) * (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ n) /
              (2 : ℝ) ^ (n + 1) := by rw [hpow_real]
        _ = (q : ℝ) * (2 * Real.pi) + Real.pi := by
            rw [pow_succ']; field_simp [hpow_pos.ne']
    have hdist_eq : dist (Circle.exp ((2 ^ k : ℕ) * (2 * Real.pi * (a.1 : ℝ) /
        (2 ^ (n + 1) : ℝ))))
        (Circle.exp ((2 ^ k : ℕ) * (2 * Real.pi * (b.1 : ℝ) / (2 ^ (n + 1) : ℝ)))) = 2 := by
      change dist (Circle.exp _ : ℂ) (Circle.exp _ : ℂ) = 2
      rw [Complex.dist_eq, Circle.coe_exp, Circle.coe_exp]
      set θa : ℂ := ((2 ^ k : ℕ) * (2 * Real.pi * (a.1 : ℝ) / (2 ^ (n + 1) : ℝ)) : ℝ) * Complex.I
      set θb : ℂ := ((2 ^ k : ℕ) * (2 * Real.pi * (b.1 : ℝ) / (2 ^ (n + 1) : ℝ)) : ℝ) * Complex.I
      have hdiffC : θb - θa = (((q : ℝ) * (2 * Real.pi) + Real.pi : ℝ) : ℂ) * Complex.I := by
        dsimp only [θa, θb]; rw [← sub_mul]; congr 1; exact_mod_cast hsub_eq
      have hfac : Complex.exp θa - Complex.exp θb =
          Complex.exp θa * (1 - Complex.exp (θb - θa)) := by
        rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
      have hexp_neg : Complex.exp
          ((((q : ℝ) * (2 * Real.pi) + Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
        rw [show (((q : ℝ) * (2 * Real.pi) + Real.pi : ℝ) : ℂ) * Complex.I =
            (q : ℕ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
          Complex.exp_pi_mul_I]
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hdiffC, hexp_neg]
      norm_num
    exact hdist_eq.ge
  -- Step 2: Deduce injectivity and pairwise separation of `pt` to bound `nonautMetricSepMaxcard`.
  have hpair : ∀ m₁ m₂ : Fin (2 ^ (n + 1)), m₁ ≠ m₂ → ∃ k < n + 1, (2 : ℝ) ≤
      dist (forwardComp (fun _ ↦ f) k (pt m₁)) (forwardComp (fun _ ↦ f) k (pt m₂)) := fun m₁ m₂ hm ↦
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hm)).elim (hordered m₁ m₂) fun hgt ↦
      let ⟨k, hk, hge⟩ := hordered m₂ m₁ hgt; ⟨k, hk, by rwa [dist_comm]⟩
  have hinj : Function.Injective pt := fun m₁ m₂ hpt ↦ by
    by_contra hne
    obtain ⟨_, _, hge⟩ := hpair m₁ m₂ hne
    rw [hpt, dist_self] at hge
    norm_num at hge
  let S : Finset Circle := Finset.univ.image pt
  have hS_sep : IsNonautMetricSeparated (fun _ ↦ f) Set.univ (n + 1) 2 (S : Set Circle) := by
    refine ⟨Set.subset_univ _, ?_⟩
    rintro _ hx _ hy hxy
    obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hpair m₁ m₂ (fun h ↦ hxy (congrArg pt h))
  have hScard : S.card = 2 ^ (n + 1) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact hScard ▸ hS_sep.card_le_nonautMetricSepMaxcard

/-- Exact non-autonomous topological entropy of the circle-doubling map `x ↦ x ^ 2` on `Circle`
equals `ENNReal.log 2 > 0`. -/
theorem nonautTopEntropy_circle_sq :
    nonautTopEntropy (fun _ (x : Circle) ↦ x ^ 2) Set.univ = ENNReal.log 2 :=
  le_antisymm
    (nonautTopEntropy_le_log_two_of_span fun _ hε ↦ circle_sq_span_bound hε)
    (log_two_le_nonautTopEntropy_of_sep (Set.univ_nonempty : (Set.univ : Set Circle).Nonempty)
      two_pos circle_sq_sep_bound)

private def zeroPadBoolWord (k : ℕ) (w : Fin k → Bool) (i : ℕ) : Bool :=
  if hi : i < k then w ⟨i, hi⟩ else false

private lemma zeroPadBoolWord_of_lt {k : ℕ} (w : Fin k → Bool) {i : ℕ} (hi : i < k) :
    zeroPadBoolWord k w i = w ⟨i, hi⟩ := by
  simp [zeroPadBoolWord, hi]

private lemma zeroPadBoolWord_injective (k : ℕ) : Function.Injective (zeroPadBoolWord k) :=
  fun _ _ heq ↦ funext fun j ↦ by
    have hj_eq := congrFun heq j.1
    simpa only [zeroPadBoolWord_of_lt _ j.2] using hj_eq

/-- Under `Dynamics.oneSidedShiftMetricSpace Bool`, the constant one-sided binary shift has
`nonautTopEntropy = ENNReal.log 2 > 0`. -/
theorem nonautTopEntropy_oneSidedShift_bool :
    let _ := oneSidedShiftMetricSpace Bool
    nonautTopEntropy (fun _ ↦ oneSidedShift (A := Bool)) Set.univ = ENNReal.log 2 := by
  classical
  let _ := oneSidedShiftMetricSpace Bool
  refine le_antisymm (nonautTopEntropy_le_log_two_of_span fun ε hε ↦ ?_)
    (log_two_le_nonautTopEntropy_of_sep (Set.univ_nonempty : (Set.univ : Set (ℕ → Bool)).Nonempty)
      one_pos fun n ↦ ?_)
  · -- Step 1: Span `ℕ → Bool` at scale `ε` using zero-padded binary words of length `n + 1 + m`.
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m + 1, fun n ↦ ?_⟩
    let s : Finset (ℕ → Bool) := Finset.univ.image (zeroPadBoolWord (n + 1 + m))
    have hs_span : IsNonautMetricSpanning (fun _ ↦ oneSidedShift (A := Bool))
        Set.univ (n + 1) ε s := fun y _ ↦ by
      let w : Fin (n + 1 + m) → Bool := fun j ↦ y j.1
      refine ⟨zeroPadBoolWord (n + 1 + m) w,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), fun k hk ↦ ?_⟩
      rw [forwardComp_const]
      have hcyl : (oneSidedShift (A := Bool))^[k] y ∈
          PiNat.cylinder ((oneSidedShift (A := Bool))^[k] (zeroPadBoolWord (n + 1 + m) w)) m := by
        rw [PiNat.mem_cylinder_iff]
        intro i hi
        rw [oneSidedShift_iterate_apply, oneSidedShift_iterate_apply]
        have hlt : i + k < n + 1 + m := by omega
        simp [zeroPadBoolWord_of_lt w hlt, w]
      exact (PiNat.mem_cylinder_iff_dist_le.mp hcyl).trans_lt hm
    have hcard_le : s.card ≤ 2 ^ (m + 1) * 2 ^ n :=
      (Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin (n + 1 + m) → Bool)).card ≤
        2 ^ (n + 1 + m))).trans_eq (by rw [show n + 1 + m = (m + 1) + n by omega, pow_add])
    exact hs_span.nonautMetricSpanMincard_le_card.trans (by exact_mod_cast hcard_le)
  · -- Step 2: Separate `2 ^ (n + 1)` zero-padded binary words of length `n + 1` at distance `1`.
    let S : Finset (ℕ → Bool) := Finset.univ.image (zeroPadBoolWord (n + 1))
    have hS_sep : IsNonautMetricSeparated (fun _ ↦ oneSidedShift (A := Bool)) Set.univ (n + 1) 1
        (S : Set (ℕ → Bool)) := by
      refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hxy (congrArg (zeroPadBoolWord (n + 1)) h))
      refine ⟨j.1, j.2, ?_⟩
      rw [forwardComp_const]
      have h0_ne : ((oneSidedShift (A := Bool))^[j.1] (zeroPadBoolWord (n + 1) w₁)) 0 ≠
          ((oneSidedShift (A := Bool))^[j.1] (zeroPadBoolWord (n + 1) w₂)) 0 := by
        simpa only [oneSidedShift_iterate_apply, zero_add, zeroPadBoolWord_of_lt _ j.2] using hj
      have hne_s : (oneSidedShift (A := Bool))^[j.1] (zeroPadBoolWord (n + 1) w₁) ≠
          (oneSidedShift (A := Bool))^[j.1] (zeroPadBoolWord (n + 1) w₂) :=
        fun h ↦ h0_ne (congrFun h 0)
      have hfd : PiNat.firstDiff ((oneSidedShift (A := Bool))^[j.1] (zeroPadBoolWord (n + 1) w₁))
          ((oneSidedShift (A := Bool))^[j.1] (zeroPadBoolWord (n + 1) w₂)) = 0 := by
        by_contra hpos
        exact h0_ne (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
      rw [PiNat.dist_eq_of_ne hne_s, hfd, pow_zero]
    have hScard : S.card = 2 ^ (n + 1) := by
      rw [Finset.card_image_of_injective _ (zeroPadBoolWord_injective (n + 1)), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hScard ▸ hS_sep.card_le_nonautMetricSepMaxcard

/-- Non-vacuity positive-entropy witness: a nontrivial compact metric space (`ℕ → Bool` with
`oneSidedShiftMetricSpace Bool`) with a time-varying sequence `T` (`T 0 ≠ T 1`) having strictly
positive finite `nonautTopEntropy T Set.univ`. -/
theorem exists_nontrivial_nonautTopEntropy_pos :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X)
      (T : ℕ → X → X), T 0 ≠ T 1 ∧ 0 < nonautTopEntropy T Set.univ ∧
        nonautTopEntropy T Set.univ < ⊤ := by
  -- Step 1: Compute the entropy of the even-step shift toggle via autonomous reduction.
  let mShift : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
  let T : ℕ → (ℕ → Bool) → (ℕ → Bool) := fun n ↦ if Even n then oneSidedShift else id
  have hcov : @coverEntropy (ℕ → Bool) mShift.toUniformSpace
      (oneSidedShift (A := Bool)) Set.univ = ENNReal.log 2 := by
    rw [← @nonautTopEntropy_const (ℕ → Bool) mShift.toPseudoMetricSpace
      (oneSidedShift (A := Bool)) Set.univ]
    exact nonautTopEntropy_oneSidedShift_bool
  have hent : @nonautTopEntropy (ℕ → Bool) mShift.toPseudoMetricSpace T Set.univ =
      ((1 / 2 : ℝ) : EReal) * ENNReal.log 2 := by
    rw [← hcov]
    exact @nonautTopEntropy_even_toggle (ℕ → Bool) mShift.toPseudoMetricSpace
      (oneSidedShift (A := Bool)) Set.univ
  -- Step 2: Verify `T 0 ≠ T 1`, strict positivity, finiteness, compactness, and nontriviality.
  have hne : T 0 ≠ T 1 := by
    intro h
    have h0 := congrFun (congrFun h (fun k ↦ decide (k = 1))) 0
    simp [T, oneSidedShift_apply] at h0
  have hlog_pos : (0 : EReal) < ENNReal.log 2 := ENNReal.zero_lt_log_iff.mpr one_lt_two
  have hlog_lt : ENNReal.log (2 : ℝ≥0∞) < ⊤ := ENNReal.log_lt_top_iff.mpr (by norm_num)
  have hpos : (0 : EReal) < ((1 / 2 : ℝ) : EReal) * ENNReal.log 2 :=
    EReal.mul_pos (EReal.coe_pos.mpr (by norm_num)) hlog_pos
  have hlt : ((1 / 2 : ℝ) : EReal) * ENNReal.log 2 < ⊤ := by
    have hle : ((1 / 2 : ℝ) : EReal) * ENNReal.log 2 ≤ 1 * ENNReal.log 2 :=
      mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr (by norm_num)) hlog_pos.le
    exact hle.trans_lt (by simp [hlog_lt])
  have hcomp : CompactSpace (ℕ → Bool) := Pi.compactSpace
  have hnt : Nontrivial (ℕ → Bool) :=
    ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩⟩
  exact ⟨ℕ → Bool, mShift, hcomp, hnt, T, hne, hent ▸ hpos, hent ▸ hlt⟩

end Witnesses

end Dynamics
