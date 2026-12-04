module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Divisible Sandpiles, Discrete Minimum Principle, and Least Action Principle

For a locally finite simple graph `G : SimpleGraph W`, this module defines the unnormalized
combinatorial graph Laplacians on integer-valued and real-valued vertex functions
(`PaperLib.SimpleGraph.intLaplacian` and `PaperLib.SimpleGraph.realLaplacian`), proves the discrete
minimum and comparison principles on finite subsets of connected locally finite infinite graphs,
and develops the divisible sandpile toppling dynamics together with its Least Action Principle.

Given a capacity profile `h : W → ℝ` and initial mass `μ₀ : W → ℝ`, toppling `x` via
`PaperLib.ProbabilityTheory.divTopple` emits any excess `max (μ x - h x) 0` equally among the
neighbors of `x`. Iterating along `seq : ℕ → W` yields `PaperLib.ProbabilityTheory.divConfigSeq`
and `PaperLib.ProbabilityTheory.divOdometerSeq` satisfying `μ_k = μ₀ - realLaplacian G u_k`.
Defining `PaperLib.ProbabilityTheory.divOdometer` as the pointwise infimum of
`PaperLib.ProbabilityTheory.IsDivStabilizing`, we show `divOdometer` is stabilizing whenever a
stabilizing function exists, and `divOdometerSeq` converges pointwise to `divOdometer` along every
fair toppling sequence on graphs without isolated vertices.

## Main declarations

- `PaperLib.SimpleGraph.intLaplacian`, `PaperLib.SimpleGraph.realLaplacian`,
  `PaperLib.SimpleGraph.cast_intLaplacian`, `PaperLib.SimpleGraph.realLaplacian_eq_sum_sub`,
  `PaperLib.SimpleGraph.neg_realLaplacian_eq_sum_sub`,
  `PaperLib.SimpleGraph.realLaplacian_single_one`: discrete graph Laplacians and point-mass
  evaluations.
- `PaperLib.SimpleGraph.nonneg_on_of_neg_realLaplacian_nonpos`,
  `PaperLib.SimpleGraph.nonneg_on_of_realLaplacian_nonneg`,
  `PaperLib.SimpleGraph.le_on_of_realLaplacian_le`,
  `PaperLib.SimpleGraph.nonneg_on_of_neg_intLaplacian_nonpos`: discrete minimum and comparison
  principles.
- `PaperLib.ProbabilityTheory.divTopple`, `PaperLib.ProbabilityTheory.divConfigSeq`,
  `PaperLib.ProbabilityTheory.divOdometerSeq`, `PaperLib.ProbabilityTheory.IsDivStabilizing`,
  `PaperLib.ProbabilityTheory.divOdometer`: divisible sandpile toppling, trajectories, and minimal
  odometer.
- `PaperLib.ProbabilityTheory.divOdometerSeq_succ`,
  `PaperLib.ProbabilityTheory.divConfigSeq_eq_sub_realLaplacian`,
  `PaperLib.ProbabilityTheory.divOdometerSeq_le_of_isDivStabilizing`,
  `PaperLib.ProbabilityTheory.IsDivStabilizing.inf`,
  `PaperLib.ProbabilityTheory.isDivStabilizing_divOdometer`,
  `PaperLib.ProbabilityTheory.exists_fair_seq`,
  `PaperLib.ProbabilityTheory.tendsto_divOdometerSeq`,
  `PaperLib.ProbabilityTheory.tendsto_divConfigSeq`,
  `PaperLib.ProbabilityTheory.exists_seq_tendsto_divOdometer`: mass conservation and Least Action
  Principle.
- `PaperLib.ProbabilityTheory.divOdometer_top_fin_three_single`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_divOdometer_top_fin_three`,
  `PaperLib.SimpleGraph.exists_connected_locallyFinite_nat`: concrete non-vacuity benchmarks.
-/

public section

namespace PaperLib.SimpleGraph

/-! ### Discrete graph Laplacians on locally finite simple graphs -/

section Laplacian

variable {W : Type*} (G : SimpleGraph W) [G.LocallyFinite]

/-- Unnormalized combinatorial Laplacian `(Δu)(x) = deg(x) u(x) - ∑_{y ~ x} u(y)` on `W → ℤ`. -/
def intLaplacian (u : W → ℤ) (x : W) : ℤ :=
  (G.degree x : ℤ) * u x - ∑ y ∈ G.neighborFinset x, u y

/-- Definitional unfolding of `PaperLib.SimpleGraph.intLaplacian`. -/
theorem intLaplacian_def (u : W → ℤ) (x : W) :
    intLaplacian G u x = (G.degree x : ℤ) * u x - ∑ y ∈ G.neighborFinset x, u y := by rfl

@[simp, grind =]
theorem intLaplacian_zero (x : W) : intLaplacian G 0 x = 0 := by simp [intLaplacian]

@[simp]
theorem intLaplacian_const (c : ℤ) (x : W) : intLaplacian G (fun _ ↦ c) x = 0 := by
  simp [intLaplacian]

@[simp, grind =]
theorem intLaplacian_add (u v : W → ℤ) (x : W) :
    intLaplacian G (u + v) x = intLaplacian G u x + intLaplacian G v x := by
  simp only [intLaplacian, Pi.add_apply, Finset.sum_add_distrib]
  ring

@[simp, grind =]
theorem intLaplacian_sub (u v : W → ℤ) (x : W) :
    intLaplacian G (u - v) x = intLaplacian G u x - intLaplacian G v x := by
  simp only [intLaplacian, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

@[simp, grind =]
theorem intLaplacian_neg (u : W → ℤ) (x : W) :
    intLaplacian G (-u) x = -intLaplacian G u x := by
  simp only [intLaplacian, Pi.neg_apply, Finset.sum_neg_distrib]
  ring

@[simp, grind =]
theorem intLaplacian_intCast_mul (c : ℤ) (u : W → ℤ) (x : W) :
    intLaplacian G ((c : W → ℤ) * u) x = c * intLaplacian G u x := by
  simp only [intLaplacian, Pi.mul_apply, Pi.intCast_def, Int.cast_id, ← Finset.mul_sum]
  ring

/-- Scalar-multiplication linearity of `PaperLib.SimpleGraph.intLaplacian`. -/
@[grind =]
theorem intLaplacian_smul (c : ℤ) (u : W → ℤ) (x : W) :
    intLaplacian G (c • u) x = c * intLaplacian G u x := by
  simp only [zsmul_eq_mul, intLaplacian_intCast_mul]

/-- The integer graph Laplacian at `x` equals `∑ y ∈ G.neighborFinset x, (u x - u y)`. -/
theorem intLaplacian_eq_sum_sub (u : W → ℤ) (x : W) :
    intLaplacian G u x = ∑ y ∈ G.neighborFinset x, (u x - u y) := by
  simp [intLaplacian, Finset.sum_sub_distrib]

/-- The negated integer graph Laplacian at `x` equals `∑ y ∈ G.neighborFinset x, (u y - u x)`. -/
theorem neg_intLaplacian_eq_sum_sub (u : W → ℤ) (x : W) :
    -intLaplacian G u x = ∑ y ∈ G.neighborFinset x, (u y - u x) := by
  rw [intLaplacian_eq_sum_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ neg_sub (u x) (u y)

/-- Local congruence for `PaperLib.SimpleGraph.intLaplacian` at `x`. -/
theorem intLaplacian_congr {u v : W → ℤ} {x : W} (hx : u x = v x)
    (hnb : ∀ y ∈ G.neighborFinset x, u y = v y) : intLaplacian G u x = intLaplacian G v x := by
  rw [intLaplacian_def, intLaplacian_def, hx, Finset.sum_congr rfl hnb]

@[simp, grind =]
theorem intLaplacian_single_one_self [DecidableEq W] (x : W) :
    intLaplacian G (Pi.single x 1) x = (G.degree x : ℤ) := by
  rw [intLaplacian_def, Pi.single_eq_same, mul_one,
    Finset.sum_eq_zero fun y hy ↦ Pi.single_eq_of_ne ((G.mem_neighborFinset x y).mp hy).ne' 1,
    sub_zero]

/-- Evaluation of `PaperLib.SimpleGraph.intLaplacian` on `Pi.single x 1` at a neighbor `z` of
`x`. -/
theorem intLaplacian_single_one_of_adj [DecidableEq W] {x z : W} (hadj : G.Adj x z) :
    intLaplacian G (Pi.single x 1) z = -1 := by
  have hmem : x ∈ G.neighborFinset z := (G.mem_neighborFinset z x).mpr hadj.symm
  rw [intLaplacian_def, Pi.single_eq_of_ne hadj.ne', mul_zero, zero_sub,
    Finset.sum_eq_single x (fun y _ hyx ↦ Pi.single_eq_of_ne hyx 1)
      (fun hnot ↦ False.elim (hnot hmem)), Pi.single_eq_same]

/-- Evaluation of `PaperLib.SimpleGraph.intLaplacian` on `Pi.single x 1` at `z ≠ x` not adjacent to
`x`. -/
theorem intLaplacian_single_one_of_ne_of_not_adj [DecidableEq W] {x z : W} (hne : z ≠ x)
    (hnadj : ¬G.Adj x z) : intLaplacian G (Pi.single x 1) z = 0 := by
  have hnot : x ∉ G.neighborFinset z := fun hmem ↦
    hnadj ((G.mem_neighborFinset z x).mp hmem).symm
  rw [intLaplacian_def, Pi.single_eq_of_ne hne, mul_zero, zero_sub,
    Finset.sum_eq_zero fun y hy ↦
      Pi.single_eq_of_ne (fun (hyx : y = x) ↦ hnot (hyx ▸ hy)) 1, neg_zero]

/-- Evaluation of `PaperLib.SimpleGraph.intLaplacian` on the point indicator `Pi.single x 1`. -/
theorem intLaplacian_single_one [DecidableEq W] (x z : W) [Decidable (G.Adj x z)] :
    intLaplacian G (Pi.single x 1) z =
      if z = x then (G.degree x : ℤ) else if G.Adj x z then -1 else 0 := by
  by_cases hzx : z = x
  · subst hzx
    rw [ite_eq_left rfl, intLaplacian_single_one_self]
  · rw [ite_eq_right hzx]
    by_cases hadj : G.Adj x z
    · rw [ite_eq_left hadj, intLaplacian_single_one_of_adj G hadj]
    · rw [ite_eq_right hadj, intLaplacian_single_one_of_ne_of_not_adj G hzx hadj]

/-- Unnormalized combinatorial Laplacian `(Δu)(x) = deg(x) u(x) - ∑_{y ~ x} u(y)` on `W → ℝ`. -/
noncomputable def realLaplacian (u : W → ℝ) (x : W) : ℝ :=
  (G.degree x : ℝ) * u x - ∑ y ∈ G.neighborFinset x, u y

/-- Definitional unfolding of `PaperLib.SimpleGraph.realLaplacian`. -/
theorem realLaplacian_def (u : W → ℝ) (x : W) :
    realLaplacian G u x = (G.degree x : ℝ) * u x - ∑ y ∈ G.neighborFinset x, u y := by rfl

@[simp, grind =]
theorem realLaplacian_zero (x : W) : realLaplacian G 0 x = 0 := by simp [realLaplacian]

@[simp]
theorem realLaplacian_const (c : ℝ) (x : W) : realLaplacian G (fun _ ↦ c) x = 0 := by
  simp [realLaplacian]

@[simp, grind =]
theorem realLaplacian_add (u v : W → ℝ) (x : W) :
    realLaplacian G (u + v) x = realLaplacian G u x + realLaplacian G v x := by
  simp only [realLaplacian, Pi.add_apply, Finset.sum_add_distrib]
  ring

@[simp, grind =]
theorem realLaplacian_sub (u v : W → ℝ) (x : W) :
    realLaplacian G (u - v) x = realLaplacian G u x - realLaplacian G v x := by
  simp only [realLaplacian, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

@[simp, grind =]
theorem realLaplacian_neg (u : W → ℝ) (x : W) :
    realLaplacian G (-u) x = -realLaplacian G u x := by
  simp only [realLaplacian, Pi.neg_apply, Finset.sum_neg_distrib]
  ring

@[simp, grind =]
theorem realLaplacian_smul (c : ℝ) (u : W → ℝ) (x : W) :
    realLaplacian G (c • u) x = c * realLaplacian G u x := by
  simp only [realLaplacian, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Cast compatibility between `PaperLib.SimpleGraph.intLaplacian` and
`PaperLib.SimpleGraph.realLaplacian`. -/
@[simp, norm_cast, grind =]
theorem cast_intLaplacian (u : W → ℤ) (x : W) :
    ((intLaplacian G u x : ℤ) : ℝ) = realLaplacian G (fun z ↦ (u z : ℝ)) x := by
  simp [intLaplacian, realLaplacian]

/-- The real graph Laplacian at `x` equals `∑ y ∈ G.neighborFinset x, (u x - u y)`. -/
theorem realLaplacian_eq_sum_sub (u : W → ℝ) (x : W) :
    realLaplacian G u x = ∑ y ∈ G.neighborFinset x, (u x - u y) := by
  simp [realLaplacian, Finset.sum_sub_distrib]

/-- The negated real graph Laplacian at `x` equals `∑ y ∈ G.neighborFinset x, (u y - u x)`. -/
theorem neg_realLaplacian_eq_sum_sub (u : W → ℝ) (x : W) :
    -realLaplacian G u x = ∑ y ∈ G.neighborFinset x, (u y - u x) := by
  rw [realLaplacian_eq_sum_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ neg_sub (u x) (u y)

/-- Local congruence for `PaperLib.SimpleGraph.realLaplacian` at `x`. -/
theorem realLaplacian_congr {u v : W → ℝ} {x : W} (hx : u x = v x)
    (hnb : ∀ y ∈ G.neighborFinset x, u y = v y) : realLaplacian G u x = realLaplacian G v x := by
  rw [realLaplacian_def, realLaplacian_def, hx, Finset.sum_congr rfl hnb]

/-- Monotonicity of `PaperLib.SimpleGraph.realLaplacian` at `x` when `u x = v x` and `v ≤ u` on
neighbors. -/
theorem realLaplacian_le_of_eq_of_le {u v : W → ℝ} {x : W} (hx : u x = v x)
    (hnb : ∀ y ∈ G.neighborFinset x, v y ≤ u y) : realLaplacian G u x ≤ realLaplacian G v x := by
  rw [realLaplacian_def, realLaplacian_def, hx]
  linarith [Finset.sum_le_sum hnb]

private lemma cast_pi_single_one [DecidableEq W] (x : W) :
    (fun w ↦ (((Pi.single x 1 : W → ℤ) w : ℤ) : ℝ)) = (Pi.single x 1 : W → ℝ) := by
  ext w
  by_cases hw : w = x
  · subst hw
    simp
  · simp [Pi.single_eq_of_ne hw]

@[simp, grind =]
theorem realLaplacian_single_one_self [DecidableEq W] (x : W) :
    realLaplacian G (Pi.single x 1) x = (G.degree x : ℝ) := by
  rw [← cast_pi_single_one x, ← cast_intLaplacian G, intLaplacian_single_one_self G,
    Int.cast_natCast]

/-- Evaluation of `PaperLib.SimpleGraph.realLaplacian` on `Pi.single x 1` at a neighbor `z` of
`x`. -/
theorem realLaplacian_single_one_of_adj [DecidableEq W] {x z : W} (hadj : G.Adj x z) :
    realLaplacian G (Pi.single x 1) z = -1 := by
  rw [← cast_pi_single_one x, ← cast_intLaplacian G, intLaplacian_single_one_of_adj G hadj]
  norm_num

/-- Evaluation of `PaperLib.SimpleGraph.realLaplacian` on `Pi.single x 1` at `z ≠ x` not adjacent to
`x`. -/
theorem realLaplacian_single_one_of_ne_of_not_adj [DecidableEq W] {x z : W} (hne : z ≠ x)
    (hnadj : ¬G.Adj x z) : realLaplacian G (Pi.single x 1) z = 0 := by
  rw [← cast_pi_single_one x, ← cast_intLaplacian G,
    intLaplacian_single_one_of_ne_of_not_adj G hne hnadj, Int.cast_zero]

/-- Evaluation of `PaperLib.SimpleGraph.realLaplacian` on the point mass `Pi.single x 1`. -/
theorem realLaplacian_single_one [DecidableEq W] (x z : W) [Decidable (G.Adj x z)] :
    realLaplacian G (Pi.single x 1) z =
      if z = x then (G.degree x : ℝ) else if G.Adj x z then -1 else 0 := by
  rw [← cast_pi_single_one x, ← cast_intLaplacian G, intLaplacian_single_one G x z]
  split_ifs <;> simp

end Laplacian

/-! ### Discrete minimum and comparison principles on connected infinite graphs -/

private lemma exists_adj_boundary_of_walk {W : Type*} {G : SimpleGraph W} {C : Finset W}
    {u w : W} (p : G.Walk u w) (hu : u ∈ C) (hw : w ∉ C) : ∃ x ∈ C, ∃ y ∉ C, G.Adj x y := by
  induction p with
  | nil => exact False.elim (hw hu)
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ C
    · exact ih hb hw
    · exact ⟨a, hu, b, hb, hadj⟩

/-- Discrete minimum principle on a finite vertex subset `S` of a connected locally finite infinite
simple graph `G`: if `-realLaplacian G f x ≤ 0` on `S` and `0 ≤ f` on the external boundary of
`S`, then `0 ≤ f` on `S`. -/
theorem nonneg_on_of_neg_realLaplacian_nonpos {W : Type*} (G : SimpleGraph W) [G.LocallyFinite]
    [Infinite W] (hG : G.Connected) (S : Finset W) {f : W → ℝ}
    (hLap : ∀ x ∈ S, -realLaplacian G f x ≤ 0)
    (hBdry : ∀ y, y ∉ S → (∃ x ∈ S, G.Adj x y) → 0 ≤ f y) : ∀ x ∈ S, 0 ≤ f x := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁S, hx₁neg⟩ := hnot
  have hne : S.Nonempty := ⟨x₁, hx₁S⟩
  let m : ℝ := S.inf' hne f
  have hm_le : ∀ z ∈ S, m ≤ f z := fun z hz ↦ S.inf'_le f hz
  have hm_neg : m < 0 := (hm_le x₁ hx₁S).trans_lt hx₁neg
  obtain ⟨x₀, hx₀S, hx₀eq⟩ := S.exists_mem_eq_inf' hne f
  let C : Finset W := S.filter (fun z ↦ f z = m)
  obtain ⟨w₀, hw₀C⟩ := Infinite.exists_notMem_finset C
  obtain ⟨p⟩ := hG x₀ w₀
  obtain ⟨x, hxC, y, hyC, hadj⟩ :=
    exists_adj_boundary_of_walk p (Finset.mem_filter.mpr ⟨hx₀S, hx₀eq.symm⟩) hw₀C
  obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hxC
  have hfy_gt : f x < f y := by
    rw [hfx]
    by_cases hyS : y ∈ S
    · exact lt_of_le_of_ne (hm_le y hyS) (fun heq ↦ hyC (Finset.mem_filter.mpr ⟨hyS, heq.symm⟩))
    · exact hm_neg.trans_le (hBdry y hyS ⟨x, hxS, hadj⟩)
  have hterm_nonneg : ∀ z ∈ G.neighborFinset x, 0 ≤ f z - f x := by
    intro z hz
    rw [hfx, sub_nonneg]
    by_cases hzS : z ∈ S
    · exact hm_le z hzS
    · exact hm_neg.le.trans (hBdry z hzS ⟨x, hxS, (G.mem_neighborFinset x z).mp hz⟩)
  have hsum_pos : 0 < ∑ z ∈ G.neighborFinset x, (f z - f x) :=
    Finset.sum_pos' hterm_nonneg ⟨y, (G.mem_neighborFinset x y).mpr hadj, sub_pos.mpr hfy_gt⟩
  rw [← neg_realLaplacian_eq_sum_sub G f x] at hsum_pos
  exact not_lt_of_ge (hLap x hxS) hsum_pos

/-- Discrete minimum principle phrased in terms of `0 ≤ realLaplacian G f x` on `S`. -/
theorem nonneg_on_of_realLaplacian_nonneg {W : Type*} (G : SimpleGraph W) [G.LocallyFinite]
    [Infinite W] (hG : G.Connected) (S : Finset W) {f : W → ℝ}
    (hLap : ∀ x ∈ S, 0 ≤ realLaplacian G f x)
    (hBdry : ∀ y, y ∉ S → (∃ x ∈ S, G.Adj x y) → 0 ≤ f y) : ∀ x ∈ S, 0 ≤ f x :=
  nonneg_on_of_neg_realLaplacian_nonpos G hG S (fun x hx ↦ neg_nonpos.mpr (hLap x hx)) hBdry

/-- Discrete comparison principle on a finite subset `S` of a connected locally finite infinite
graph: if `realLaplacian G u ≤ realLaplacian G v` on `S` and `u ≤ v` on the external boundary, then
`u ≤ v` on `S`. -/
theorem le_on_of_realLaplacian_le {W : Type*} (G : SimpleGraph W) [G.LocallyFinite]
    [Infinite W] (hG : G.Connected) (S : Finset W) {u v : W → ℝ}
    (hLap : ∀ x ∈ S, realLaplacian G u x ≤ realLaplacian G v x)
    (hBdry : ∀ y, y ∉ S → (∃ x ∈ S, G.Adj x y) → u y ≤ v y) : ∀ x ∈ S, u x ≤ v x := by
  intro x hx
  exact sub_nonneg.mp <| nonneg_on_of_realLaplacian_nonneg G hG S (f := v - u)
    (fun z hz ↦ by rw [realLaplacian_sub]; exact sub_nonneg.mpr (hLap z hz))
    (fun y hyS hAdj ↦ sub_nonneg.mpr (hBdry y hyS hAdj)) x hx

/-- Integer discrete minimum principle on a finite subset `S` of a connected locally finite
infinite graph. -/
theorem nonneg_on_of_neg_intLaplacian_nonpos {W : Type*} (G : SimpleGraph W) [G.LocallyFinite]
    [Infinite W] (hG : G.Connected) (S : Finset W) {f : W → ℤ}
    (hLap : ∀ x ∈ S, -intLaplacian G f x ≤ 0)
    (hBdry : ∀ y, y ∉ S → (∃ x ∈ S, G.Adj x y) → 0 ≤ f y) : ∀ x ∈ S, 0 ≤ f x := by
  intro x hx
  refine Int.cast_nonneg_iff.mp (nonneg_on_of_neg_realLaplacian_nonpos G hG S
    (f := fun z ↦ (f z : ℝ)) (fun z hz ↦ ?_)
    (fun y hyS hAdj ↦ Int.cast_nonneg_iff.mpr (hBdry y hyS hAdj)) x hx)
  rw [← cast_intLaplacian G f z, ← Int.cast_neg]
  exact Int.cast_nonpos.mpr (hLap z hz)

/-- Concrete non-vacuity witness for the connected locally finite infinite graph hypotheses of the
discrete minimum principle on `ℕ`. -/
theorem exists_connected_locallyFinite_nat :
    ∃ G : SimpleGraph ℕ, ∃ inst : G.LocallyFinite,
      G.Connected ∧ ∀ n : ℕ, 0 < @_root_.SimpleGraph.degree ℕ G n (inst n) := by
  let G : SimpleGraph ℕ :=
    { Adj := fun m n ↦ m + 1 = n ∨ n + 1 = m
      symm := ⟨fun _ _ h ↦ Or.symm h⟩
      loopless := ⟨fun n h ↦ by omega⟩ }
  have hsub : ∀ n : ℕ, G.neighborSet n ⊆ (({n - 1, n + 1} : Finset ℕ) : Set ℕ) := by
    intro n m hm
    simp only [_root_.SimpleGraph.mem_neighborSet, G] at hm
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  let inst : G.LocallyFinite := fun n ↦
    ((({n - 1, n + 1} : Finset ℕ).finite_toSet).subset (hsub n)).fintype
  have hreach_zero : ∀ n : ℕ, G.Reachable 0 n := fun n ↦ by
    induction n with
    | zero => exact _root_.SimpleGraph.Reachable.refl 0
    | succ _ ih => exact ih.trans (_root_.SimpleGraph.Adj.reachable (Or.inl rfl))
  refine ⟨G, inst, ⟨fun m n ↦ (hreach_zero m).symm.trans (hreach_zero n)⟩, fun n ↦ ?_⟩
  rw [@_root_.SimpleGraph.degree_pos_iff_exists_adj ℕ G n (inst n)]
  exact ⟨n + 1, Or.inl rfl⟩

end PaperLib.SimpleGraph

namespace PaperLib.ProbabilityTheory

open PaperLib.SimpleGraph

/-! ### Divisible sandpile toppling dynamics and mass conservation -/

section Toppling

variable {W : Type*} (G : SimpleGraph W) [G.LocallyFinite] [DecidableEq W]

/-- Divisible sandpile toppling operator at vertex `x` under capacity profile `h : W → ℝ`: any
excess mass `max (μ x - h x) 0` is distributed equally among the `G.degree x` neighbors of `x`. -/
noncomputable def divTopple (h : W → ℝ) (x : W) (μ : W → ℝ) : W → ℝ :=
  fun z ↦ μ z - (max (μ x - h x) 0 / (G.degree x : ℝ)) * realLaplacian G (Pi.single x 1) z

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.divTopple`. -/
theorem divTopple_def (h : W → ℝ) (x : W) (μ : W → ℝ) :
    divTopple G h x μ = fun z ↦
      μ z - (max (μ x - h x) 0 / (G.degree x : ℝ)) * realLaplacian G (Pi.single x 1) z := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.divTopple`. -/
theorem divTopple_apply (h : W → ℝ) (x : W) (μ : W → ℝ) (z : W) :
    divTopple G h x μ z =
      μ z - (max (μ x - h x) 0 / (G.degree x : ℝ)) * realLaplacian G (Pi.single x 1) z := by rfl

/-- Toppling a vertex `x` whose mass does not exceed `h x` leaves the configuration unchanged. -/
theorem divTopple_of_le {h : W → ℝ} {x : W} {μ : W → ℝ} (hle : μ x ≤ h x) :
    divTopple G h x μ = μ := by
  ext z
  rw [divTopple_apply, max_eq_right (sub_nonpos.mpr hle), zero_div, zero_mul, sub_zero]

/-- At a non-isolated vertex `x`, toppling `x` reduces its mass to `min (μ x) (h x)`. -/
theorem divTopple_self {h : W → ℝ} {x : W} (hdeg : 0 < G.degree x) (μ : W → ℝ) :
    divTopple G h x μ x = min (μ x) (h x) := by
  have hdeg_ne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  rw [divTopple_apply, realLaplacian_single_one_self G, div_mul_cancel₀ _ hdeg_ne]
  rcases le_total (μ x) (h x) with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle), sub_zero, min_eq_left hle]
  · rw [max_eq_left (sub_nonneg.mpr hge), sub_sub_cancel, min_eq_right hge]

/-- At a non-isolated vertex `x`, the mass emitted during a toppling at `x` equals
`max (μ x - h x) 0`. -/
theorem sub_divTopple_self {h : W → ℝ} {x : W} (hdeg : 0 < G.degree x) (μ : W → ℝ) :
    μ x - divTopple G h x μ x = max (μ x - h x) 0 := by
  have hdeg_ne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  rw [divTopple_apply, realLaplacian_single_one_self G, div_mul_cancel₀ _ hdeg_ne, sub_sub_cancel]

/-- Toppling `x` adds `max (μ x - h x) 0 / G.degree x` to each neighbor `z` of `x`. -/
theorem divTopple_of_adj {h : W → ℝ} {x z : W} (hadj : G.Adj x z) (μ : W → ℝ) :
    divTopple G h x μ z = μ z + max (μ x - h x) 0 / (G.degree x : ℝ) := by
  rw [divTopple_apply, realLaplacian_single_one_of_adj G hadj]
  ring

/-- Toppling `x` leaves the mass unchanged at every vertex `z ≠ x` not adjacent to `x`. -/
theorem divTopple_of_ne_of_not_adj {h : W → ℝ} {x z : W} (hne : z ≠ x) (hnadj : ¬G.Adj x z)
    (μ : W → ℝ) : divTopple G h x μ z = μ z := by
  rw [divTopple_apply, realLaplacian_single_one_of_ne_of_not_adj G hne hnadj, mul_zero, sub_zero]

/-- Sequence of divisible sandpile mass configurations obtained from initial mass `μ₀` by
iteratively toppling along `seq : ℕ → W`. -/
noncomputable def divConfigSeq (h μ₀ : W → ℝ) (seq : ℕ → W) : ℕ → W → ℝ
  | 0 => μ₀
  | k + 1 => divTopple G h (seq k) (divConfigSeq h μ₀ seq k)

@[simp, grind =]
theorem divConfigSeq_zero (h μ₀ : W → ℝ) (seq : ℕ → W) : divConfigSeq G h μ₀ seq 0 = μ₀ := by rfl

@[simp, grind =]
theorem divConfigSeq_succ (h μ₀ : W → ℝ) (seq : ℕ → W) (k : ℕ) :
    divConfigSeq G h μ₀ seq (k + 1) = divTopple G h (seq k) (divConfigSeq G h μ₀ seq k) := by rfl

/-- Divisible sandpile odometer sequence after `k` steps along `seq`, normalized by `1 / deg(y)`. -/
noncomputable def divOdometerSeq (h μ₀ : W → ℝ) (seq : ℕ → W) (k : ℕ) (y : W) : ℝ :=
  (1 / (G.degree y : ℝ)) *
    ∑ j ∈ (Finset.range k).filter (fun j ↦ seq j = y),
      (divConfigSeq G h μ₀ seq j y - divConfigSeq G h μ₀ seq (j + 1) y)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.divOdometerSeq`. -/
theorem divOdometerSeq_def (h μ₀ : W → ℝ) (seq : ℕ → W) (k : ℕ) (y : W) :
    divOdometerSeq G h μ₀ seq k y =
      (1 / (G.degree y : ℝ)) *
        ∑ j ∈ (Finset.range k).filter (fun j ↦ seq j = y),
          (divConfigSeq G h μ₀ seq j y - divConfigSeq G h μ₀ seq (j + 1) y) := by rfl

@[simp, grind =]
theorem divOdometerSeq_zero (h μ₀ : W → ℝ) (seq : ℕ → W) (y : W) :
    divOdometerSeq G h μ₀ seq 0 y = 0 := by simp [divOdometerSeq]

/-- One-step recursion for `PaperLib.ProbabilityTheory.divOdometerSeq` at a non-isolated vertex
`y`. -/
theorem divOdometerSeq_succ (h μ₀ : W → ℝ) (seq : ℕ → W) {y : W} (hdeg : 0 < G.degree y) (k : ℕ) :
    divOdometerSeq G h μ₀ seq (k + 1) y =
      divOdometerSeq G h μ₀ seq k y +
        if seq k = y then max (divConfigSeq G h μ₀ seq k y - h y) 0 / (G.degree y : ℝ) else 0 := by
  rw [divOdometerSeq_def, divOdometerSeq_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with hk
  · have hk_not_mem : k ∉ (Finset.range k).filter (fun j ↦ seq j = y) := by simp
    rw [Finset.sum_insert hk_not_mem, mul_add, add_comm]
    congr 1
    rw [divConfigSeq_succ, hk, sub_divTopple_self G hdeg, one_div_mul_eq_div]
  · simp

/-- Stepwise monotonicity of `PaperLib.ProbabilityTheory.divOdometerSeq` at a non-isolated vertex
`y`. -/
theorem divOdometerSeq_le_succ (h μ₀ : W → ℝ) (seq : ℕ → W) {y : W} (hdeg : 0 < G.degree y)
    (k : ℕ) : divOdometerSeq G h μ₀ seq k y ≤ divOdometerSeq G h μ₀ seq (k + 1) y := by
  rw [divOdometerSeq_succ G h μ₀ seq hdeg k]
  split_ifs
  · have hnonneg : 0 ≤ max (divConfigSeq G h μ₀ seq k y - h y) 0 / (G.degree y : ℝ) := by positivity
    linarith
  · linarith

/-- Monotonicity of `k ↦ divOdometerSeq G h μ₀ seq k y` at a non-isolated vertex `y`. -/
theorem divOdometerSeq_mono (h μ₀ : W → ℝ) (seq : ℕ → W) {y : W} (hdeg : 0 < G.degree y) :
    Monotone (fun k ↦ divOdometerSeq G h μ₀ seq k y) :=
  monotone_nat_of_le_succ (divOdometerSeq_le_succ G h μ₀ seq hdeg)

/-- Nonnegativity of `PaperLib.ProbabilityTheory.divOdometerSeq` at a non-isolated vertex `y`. -/
theorem divOdometerSeq_nonneg (h μ₀ : W → ℝ) (seq : ℕ → W) {y : W} (hdeg : 0 < G.degree y)
    (k : ℕ) : 0 ≤ divOdometerSeq G h μ₀ seq k y := by
  simpa using divOdometerSeq_mono G h μ₀ seq hdeg (Nat.zero_le k)

/-- Exact discrete mass conservation for the divisible sandpile on a graph without isolated
vertices: after `k` topplings, `μ_k = μ₀ - Δ u_k`. -/
theorem divConfigSeq_eq_sub_realLaplacian (h μ₀ : W → ℝ) (seq : ℕ → W)
    (hdeg : ∀ x, 0 < G.degree x) (k : ℕ) (z : W) :
    divConfigSeq G h μ₀ seq k z = μ₀ z - realLaplacian G (divOdometerSeq G h μ₀ seq k) z := by
  induction k generalizing z with
  | zero =>
    have hzero : divOdometerSeq G h μ₀ seq 0 = 0 := funext (divOdometerSeq_zero G h μ₀ seq)
    simp [hzero]
  | succ k ih =>
    let x := seq k
    let c := max (divConfigSeq G h μ₀ seq k x - h x) 0 / (G.degree x : ℝ)
    have hstep_fn : divOdometerSeq G h μ₀ seq (k + 1) =
        divOdometerSeq G h μ₀ seq k + c • Pi.single x (1 : ℝ) := by
      ext y
      rw [divOdometerSeq_succ G h μ₀ seq (hdeg y) k, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y = x
      · subst hy
        simp [x, c]
      · simp [x, hy, Ne.symm hy]
    rw [hstep_fn, realLaplacian_add G, realLaplacian_smul G, divConfigSeq_succ, divTopple_apply,
      ih z]
    ring

end Toppling

/-! ### Stabilizing functions and the Least Action Principle -/

section Stabilizing

variable {W : Type*} (G : SimpleGraph W) [G.LocallyFinite]

/-- A function `w : W → ℝ` is stabilizing for `(h, μ₀)` if `0 ≤ w` and `μ₀ - Δw ≤ h` pointwise. -/
def IsDivStabilizing (h μ₀ w : W → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∀ x, μ₀ x - realLaplacian G w x ≤ h x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsDivStabilizing`. -/
theorem isDivStabilizing_def (h μ₀ w : W → ℝ) :
    IsDivStabilizing G h μ₀ w = ((∀ x, 0 ≤ w x) ∧ ∀ x, μ₀ x - realLaplacian G w x ≤ h x) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsDivStabilizing`. -/
@[grind =]
theorem isDivStabilizing_iff (h μ₀ w : W → ℝ) :
    IsDivStabilizing G h μ₀ w ↔ (∀ x, 0 ≤ w x) ∧ ∀ x, μ₀ x - realLaplacian G w x ≤ h x := by rfl

variable {G} in
/-- Pointwise nonnegativity of a stabilizing function. -/
theorem IsDivStabilizing.nonneg {h μ₀ w : W → ℝ} (hw : IsDivStabilizing G h μ₀ w) (x : W) :
    0 ≤ w x := by exact hw.1 x

variable {G} in
/-- Pointwise capacity bound `μ₀ x - (Δw)(x) ≤ h x` of a stabilizing function. -/
theorem IsDivStabilizing.sub_realLaplacian_le {h μ₀ w : W → ℝ} (hw : IsDivStabilizing G h μ₀ w)
    (x : W) : μ₀ x - realLaplacian G w x ≤ h x := by exact hw.2 x

variable {G} in
/-- Stabilizing functions for the divisible sandpile are closed under binary pointwise minimum. -/
theorem IsDivStabilizing.inf {h μ₀ w₁ w₂ : W → ℝ} (hw₁ : IsDivStabilizing G h μ₀ w₁)
    (hw₂ : IsDivStabilizing G h μ₀ w₂) : IsDivStabilizing G h μ₀ (fun z ↦ min (w₁ z) (w₂ z)) := by
  refine ⟨fun x ↦ le_min (hw₁.nonneg x) (hw₂.nonneg x), fun x ↦ ?_⟩
  rcases le_total (w₁ x) (w₂ x) with hle | hge
  · linarith [hw₁.sub_realLaplacian_le x,
      realLaplacian_le_of_eq_of_le G (min_eq_left hle).symm (fun y _ ↦ min_le_left (w₁ y) (w₂ y))]
  · linarith [hw₂.sub_realLaplacian_le x,
      realLaplacian_le_of_eq_of_le G (min_eq_right hge).symm (fun y _ ↦ min_le_right (w₁ y) (w₂ y))]

/-- Every stabilizing function `w` pointwise dominates `divOdometerSeq` at all times `k` along any
toppling sequence `seq` on a graph without isolated vertices. -/
theorem divOdometerSeq_le_of_isDivStabilizing [DecidableEq W] {h μ₀ w : W → ℝ} (seq : ℕ → W)
    (hdeg : ∀ x, 0 < G.degree x) (hw : IsDivStabilizing G h μ₀ w) (k : ℕ) (z : W) :
    divOdometerSeq G h μ₀ seq k z ≤ w z := by
  induction k generalizing z with
  | zero =>
    rw [divOdometerSeq_zero]
    exact hw.nonneg z
  | succ k ih =>
    rw [divOdometerSeq_succ G h μ₀ seq (hdeg z) k]
    split_ifs with hseq
    · rcases le_total (divConfigSeq G h μ₀ seq k z - h z) 0 with hle | hge
      · rw [max_eq_right hle, zero_div, add_zero]
        exact ih z
      · rw [max_eq_left hge, ← le_sub_iff_add_le', div_le_iff₀ (Nat.cast_pos.mpr (hdeg z))]
        have hmass := divConfigSeq_eq_sub_realLaplacian G h μ₀ seq hdeg k z
        have hwz := hw.sub_realLaplacian_le z
        rw [realLaplacian_def G] at hmass hwz
        linarith [Finset.sum_le_sum fun y (_ : y ∈ G.neighborFinset z) ↦ ih y]
    · rw [add_zero]
      exact ih z

/-- Minimal stabilizing odometer of the divisible sandpile, defined pointwise as the infimum of
`w z` over all stabilizing functions `w`. -/
noncomputable def divOdometer (h μ₀ : W → ℝ) (z : W) : ℝ :=
  sInf {t : ℝ | ∃ w : W → ℝ, IsDivStabilizing G h μ₀ w ∧ w z = t}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.divOdometer`. -/
theorem divOdometer_def (h μ₀ : W → ℝ) (z : W) :
    divOdometer G h μ₀ z = sInf {t : ℝ | ∃ w : W → ℝ, IsDivStabilizing G h μ₀ w ∧ w z = t} := by rfl

private lemma bddBelow_divOdometer_set (h μ₀ : W → ℝ) (z : W) :
    BddBelow {t : ℝ | ∃ w : W → ℝ, IsDivStabilizing G h μ₀ w ∧ w z = t} :=
  ⟨0, fun _ ⟨w, hw, ht⟩ ↦ (hw.nonneg z : 0 ≤ w z).trans_eq ht⟩

/-- When a stabilizing function exists, `PaperLib.ProbabilityTheory.divOdometer` is pointwise
nonnegative. -/
theorem divOdometer_nonneg {h μ₀ : W → ℝ} (hex : ∃ w, IsDivStabilizing G h μ₀ w) (z : W) :
    0 ≤ divOdometer G h μ₀ z := by
  obtain ⟨w₀, hw₀⟩ := hex
  exact le_csInf ⟨w₀ z, w₀, hw₀, rfl⟩ fun _ ⟨w, hw, ht⟩ ↦ (hw.nonneg z : 0 ≤ w z).trans_eq ht

/-- Every stabilizing function `w` is a pointwise upper bound for
`PaperLib.ProbabilityTheory.divOdometer`. -/
theorem divOdometer_le_of_isDivStabilizing {h μ₀ w : W → ℝ} (hw : IsDivStabilizing G h μ₀ w)
    (z : W) : divOdometer G h μ₀ z ≤ w z :=
  csInf_le (bddBelow_divOdometer_set G h μ₀ z) ⟨w, hw, rfl⟩

/-- Least Action Principle (stabilization of the pointwise infimum): on any locally finite simple
graph `G`, if a stabilizing function exists for `(h, μ₀)`, then `divOdometer G h μ₀` is itself
stabilizing. -/
theorem isDivStabilizing_divOdometer {h μ₀ : W → ℝ} (hex : ∃ w, IsDivStabilizing G h μ₀ w) :
    IsDivStabilizing G h μ₀ (divOdometer G h μ₀) := by
  refine ⟨divOdometer_nonneg G hex, fun x ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  have hden_pos : (0 : ℝ) < (G.degree x : ℝ) + 1 := by positivity
  let ε : ℝ := δ / ((G.degree x : ℝ) + 1)
  have hε : 0 < ε := div_pos hδ hden_pos
  obtain ⟨w₀, hw₀⟩ := hex
  have hne : {t : ℝ | ∃ w : W → ℝ, IsDivStabilizing G h μ₀ w ∧ w x = t}.Nonempty :=
    ⟨w₀ x, w₀, hw₀, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hwx⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (divOdometer G h μ₀ x) hε)
  have hsum_le : ∑ y ∈ G.neighborFinset x, divOdometer G h μ₀ y ≤ ∑ y ∈ G.neighborFinset x, w y :=
    Finset.sum_le_sum fun y _ ↦ divOdometer_le_of_isDivStabilizing G hw y
  have hmul : (G.degree x : ℝ) * (w x - ε) ≤ (G.degree x : ℝ) * divOdometer G h μ₀ x :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hdeg_eps : (G.degree x : ℝ) * ε ≤ δ := by
    have hle : (G.degree x : ℝ) * ε ≤ ((G.degree x : ℝ) + 1) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε.le
    linarith [hle, mul_div_cancel₀ δ hden_pos.ne']
  have hwx_stab := hw.sub_realLaplacian_le x
  rw [realLaplacian_def G] at hwx_stab ⊢
  linarith

/-- Any nonnegative `v : W → ℤ` with `μ₀ - Δv ≤ h` casts to a real stabilizing function. -/
theorem isDivStabilizing_cast_of_intLaplacian {h μ₀ : W → ℝ} {v : W → ℤ} (hv_nonneg : ∀ x, 0 ≤ v x)
    (hv_lap : ∀ x, μ₀ x - (intLaplacian G v x : ℝ) ≤ h x) :
    IsDivStabilizing G h μ₀ (fun z ↦ (v z : ℝ)) :=
  ⟨fun x ↦ Int.cast_nonneg_iff.mpr (hv_nonneg x), fun x ↦ by
    rw [← cast_intLaplacian G v x]
    exact hv_lap x⟩

/-- Comparison between `divOdometer` and any nonnegative integer-valued stabilizing function. -/
theorem divOdometer_le_cast_of_intLaplacian {h μ₀ : W → ℝ} {v : W → ℤ} (hv_nonneg : ∀ x, 0 ≤ v x)
    (hv_lap : ∀ x, μ₀ x - (intLaplacian G v x : ℝ) ≤ h x) (z : W) :
    divOdometer G h μ₀ z ≤ (v z : ℝ) :=
  divOdometer_le_of_isDivStabilizing G (isDivStabilizing_cast_of_intLaplacian G hv_nonneg hv_lap) z

end Stabilizing

/-! ### Fair toppling sequences and convergence to the minimal odometer -/

section FairConvergence

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every nonempty countable vertex type `W` admits a fair toppling sequence visiting every vertex
infinitely often. -/
theorem exists_fair_seq (W : Type*) [Countable W] [Nonempty W] :
    ∃ seq : ℕ → W, ∀ z : W, ∀ N : ℕ, ∃ k ≥ N, seq k = z := by
  obtain ⟨f, hf⟩ := exists_surjective_nat W
  refine ⟨fun k ↦ f k.unpair.1, fun z N ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hf z
  exact ⟨Nat.pair m N, Nat.right_le_pair m N, by simp only [Nat.unpair_pair]⟩

section GraphConvergence

variable {W : Type*} (G : SimpleGraph W) [G.LocallyFinite] [DecidableEq W]

/-- Least Action Principle (dynamical convergence): on a locally finite graph without isolated
vertices, if a stabilizing function exists for `(h, μ₀)`, then along every fair toppling sequence
`seq`, `divOdometerSeq G h μ₀ seq k z` converges as `k → ∞` to `divOdometer G h μ₀ z`. -/
theorem tendsto_divOdometerSeq {h μ₀ : W → ℝ} (hdeg : ∀ x, 0 < G.degree x)
    (hex : ∃ w, IsDivStabilizing G h μ₀ w) {seq : ℕ → W}
    (hfair : ∀ z : W, ∀ N : ℕ, ∃ k ≥ N, seq k = z) (z : W) :
    Filter.Tendsto (fun k ↦ divOdometerSeq G h μ₀ seq k z) Filter.atTop
      (nhds (divOdometer G h μ₀ z)) := by
  have hstab_min := isDivStabilizing_divOdometer G hex
  have hbdd : ∀ y, BddAbove (Set.range fun k ↦ divOdometerSeq G h μ₀ seq k y) :=
    fun y ↦ ⟨divOdometer G h μ₀ y, Set.forall_mem_range.mpr fun k ↦
      divOdometerSeq_le_of_isDivStabilizing G seq hdeg hstab_min k y⟩
  let uLim : W → ℝ := fun y ↦ ⨆ k : ℕ, divOdometerSeq G h μ₀ seq k y
  have htend : ∀ y,
      Filter.Tendsto (fun k ↦ divOdometerSeq G h μ₀ seq k y) Filter.atTop (nhds (uLim y)) :=
    fun y ↦ tendsto_atTop_ciSup (divOdometerSeq_mono G h μ₀ seq (hdeg y)) (hbdd y)
  have huLim_le : ∀ y, uLim y ≤ divOdometer G h μ₀ y := fun y ↦
    ciSup_le fun k ↦ divOdometerSeq_le_of_isDivStabilizing G seq hdeg hstab_min k y
  have huLim_nonneg : ∀ y, 0 ≤ uLim y := fun y ↦
    (divOdometerSeq_nonneg G h μ₀ seq (hdeg y) 0).trans (le_ciSup (hbdd y) 0)
  have huLim_stab : IsDivStabilizing G h μ₀ uLim := by
    refine ⟨huLim_nonneg, fun x ↦ ?_⟩
    have htend_cfg : Filter.Tendsto (fun k ↦ divConfigSeq G h μ₀ seq k x) Filter.atTop
        (nhds (μ₀ x - realLaplacian G uLim x)) := by
      have hcongr : (fun k ↦ divConfigSeq G h μ₀ seq k x) =
          fun k ↦ μ₀ x - ((G.degree x : ℝ) * divOdometerSeq G h μ₀ seq k x -
            ∑ y ∈ G.neighborFinset x, divOdometerSeq G h μ₀ seq k y) := by
        ext k
        rw [divConfigSeq_eq_sub_realLaplacian G h μ₀ seq hdeg k x, realLaplacian_def G]
      rw [hcongr, realLaplacian_def G]
      exact tendsto_const_nhds.sub (((htend x).const_mul (G.degree x : ℝ)).sub
        (tendsto_sum_finset (G.neighborFinset x) fun y _ ↦ htend y))
    have htend_diff : Filter.Tendsto
        (fun k ↦ (G.degree x : ℝ) *
          (divOdometerSeq G h μ₀ seq (k + 1) x - divOdometerSeq G h μ₀ seq k x))
        Filter.atTop (nhds 0) := by
      have htend_succ := (Filter.tendsto_add_atTop_iff_nat 1).mpr (htend x)
      simpa using (htend_succ.sub (htend x)).const_mul (G.degree x : ℝ)
    by_contra hlt_cap
    push Not at hlt_cap
    let δ : ℝ := (μ₀ x - realLaplacian G uLim x) - h x
    have hδ : 0 < δ := sub_pos.mpr hlt_cap
    have hev₁ := (tendsto_order.mp htend_cfg).1 (h x + δ / 2) (by linarith)
    have hev₂ := (tendsto_order.mp htend_diff).2 (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev₁.and hev₂)
    obtain ⟨k, hkN, hseqk⟩ := hfair x N
    obtain ⟨hk₁, hk₂⟩ := hN k hkN
    have hstep := divOdometerSeq_succ G h μ₀ seq (hdeg x) k
    rw [ite_eq_left hseqk] at hstep
    have hdeg_ne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg x).ne'
    have hsub : divOdometerSeq G h μ₀ seq (k + 1) x - divOdometerSeq G h μ₀ seq k x =
        max (divConfigSeq G h μ₀ seq k x - h x) 0 / (G.degree x : ℝ) := by linarith
    have hprod : (G.degree x : ℝ) *
        (divOdometerSeq G h μ₀ seq (k + 1) x - divOdometerSeq G h μ₀ seq k x) =
          max (divConfigSeq G h μ₀ seq k x - h x) 0 := by
      rw [hsub, mul_div_cancel₀ _ hdeg_ne]
    have hmax_gt : δ / 2 < max (divConfigSeq G h μ₀ seq k x - h x) 0 :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    linarith
  have heq : uLim z = divOdometer G h μ₀ z :=
    le_antisymm (huLim_le z) (divOdometer_le_of_isDivStabilizing G huLim_stab z)
  exact heq ▸ htend z

/-- Abelian convergence of the divisible sandpile configuration along every fair toppling sequence
on a graph without isolated vertices. -/
theorem tendsto_divConfigSeq {h μ₀ : W → ℝ} (hdeg : ∀ x, 0 < G.degree x)
    (hex : ∃ w, IsDivStabilizing G h μ₀ w) {seq : ℕ → W}
    (hfair : ∀ z : W, ∀ N : ℕ, ∃ k ≥ N, seq k = z) (z : W) :
    Filter.Tendsto (fun k ↦ divConfigSeq G h μ₀ seq k z) Filter.atTop
      (nhds (μ₀ z - realLaplacian G (divOdometer G h μ₀) z)) := by
  have hcongr : (fun k ↦ divConfigSeq G h μ₀ seq k z) =
      fun k ↦ μ₀ z - ((G.degree z : ℝ) * divOdometerSeq G h μ₀ seq k z -
        ∑ y ∈ G.neighborFinset z, divOdometerSeq G h μ₀ seq k y) := by
    ext k
    rw [divConfigSeq_eq_sub_realLaplacian G h μ₀ seq hdeg k z, realLaplacian_def G]
  rw [hcongr, realLaplacian_def G]
  exact tendsto_const_nhds.sub
    (((tendsto_divOdometerSeq G hdeg hex hfair z).const_mul (G.degree z : ℝ)).sub
      (tendsto_sum_finset (G.neighborFinset z) fun y _ ↦
        tendsto_divOdometerSeq G hdeg hex hfair y))

/-- On any nonempty countable locally finite graph without isolated vertices, if a stabilizing
function exists for `(h, μ₀)`, there exists a fair toppling sequence along which `divOdometerSeq`
converges pointwise to `divOdometer`. -/
theorem exists_seq_tendsto_divOdometer [Countable W] [Nonempty W] {h μ₀ : W → ℝ}
    (hdeg : ∀ x, 0 < G.degree x) (hex : ∃ w, IsDivStabilizing G h μ₀ w) :
    ∃ seq : ℕ → W, (∀ z : W, ∀ N : ℕ, ∃ k ≥ N, seq k = z) ∧
      ∀ z : W, Filter.Tendsto (fun k ↦ divOdometerSeq G h μ₀ seq k z) Filter.atTop
        (nhds (divOdometer G h μ₀ z)) := by
  obtain ⟨seq, hfair⟩ := exists_fair_seq W
  exact ⟨seq, hfair, tendsto_divOdometerSeq G hdeg hex hfair⟩

end GraphConvergence

end FairConvergence

/-! ### Concrete benchmark on `⊤ : SimpleGraph (Fin 3)` -/

section BenchmarkFin3

/-- On `⊤ : SimpleGraph (Fin 3)` with unit capacity `1` and initial mass `Pi.single 0 3`, the
indicator `Pi.single 0 1` is stabilizing. -/
theorem isDivStabilizing_top_fin_three_single :
    IsDivStabilizing (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (Pi.single 0 3) (Pi.single 0 1) := by
  rw [isDivStabilizing_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx
      simp
    · simp [Pi.single_eq_of_ne hx]
  · by_cases hx : x = 0
    · subst hx
      have hdeg : ((⊤ : SimpleGraph (Fin 3)).degree 0 : ℝ) = 2 := by
        rw [_root_.SimpleGraph.complete_graph_degree]
        norm_num
      rw [realLaplacian_single_one_self (⊤ : SimpleGraph (Fin 3)) 0, hdeg, Pi.single_eq_same]
      norm_num
    · have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 x :=
        (_root_.SimpleGraph.top_adj 0 x).mpr (Ne.symm hx)
      rw [realLaplacian_single_one_of_adj (⊤ : SimpleGraph (Fin 3)) hadj, Pi.single_eq_of_ne hx]
      norm_num

/-- Exact minimal odometer on `⊤ : SimpleGraph (Fin 3)` for unit capacity `1` and initial point
mass `Pi.single 0 3`. -/
theorem divOdometer_top_fin_three_single :
    divOdometer (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (Pi.single 0 3) = Pi.single 0 1 := by
  have hstab := isDivStabilizing_top_fin_three_single
  have hodom_stab := isDivStabilizing_divOdometer (⊤ : SimpleGraph (Fin 3)) ⟨Pi.single 0 1, hstab⟩
  have hle := divOdometer_le_of_isDivStabilizing (⊤ : SimpleGraph (Fin 3)) hstab
  have hzero_ne : ∀ x : Fin 3, x ≠ 0 →
      divOdometer (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (Pi.single 0 3) x = 0 := fun x hx ↦
    le_antisymm (by simpa [Pi.single_eq_of_ne hx] using hle x) (hodom_stab.nonneg x)
  ext x
  by_cases hx : x = 0
  · subst hx
    have hlap0 := hodom_stab.sub_realLaplacian_le 0
    rw [realLaplacian_def (⊤ : SimpleGraph (Fin 3))] at hlap0
    have hdeg0 : ((⊤ : SimpleGraph (Fin 3)).degree 0 : ℝ) = 2 := by
      rw [_root_.SimpleGraph.complete_graph_degree]
      norm_num
    have hsum0 : ∑ y ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset 0,
        divOdometer (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (Pi.single 0 3) y = 0 :=
      Finset.sum_eq_zero fun y hy ↦
        hzero_ne y (((⊤ : SimpleGraph (Fin 3)).mem_neighborFinset 0 y).mp hy).ne'
    rw [hdeg0, hsum0, sub_zero, Pi.single_eq_same] at hlap0
    have hle0 : divOdometer (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (Pi.single 0 3) 0 ≤ 1 := by
      simpa using hle 0
    rw [Pi.single_eq_same]
    linarith
  · rw [hzero_ne x hx, Pi.single_eq_of_ne hx]

/-- Joint non-vacuity witness on `⊤ : SimpleGraph (Fin 3)` verifying positive degrees, existence of
a stabilizing function, and a non-constant minimal odometer. -/
theorem exists_nontrivial_divOdometer_top_fin_three :
    (∀ v : Fin 3, 0 < (⊤ : SimpleGraph (Fin 3)).degree v) ∧
      (∃ w, IsDivStabilizing (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (Pi.single 0 3) w) ∧
      divOdometer (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (Pi.single 0 3) 0 = 1 ∧
      divOdometer (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (Pi.single 0 3) 1 = 0 := by
  refine ⟨fun v ↦ ?_, ⟨Pi.single 0 1, isDivStabilizing_top_fin_three_single⟩, ?_, ?_⟩
  · rw [_root_.SimpleGraph.complete_graph_degree]
    norm_num
  · rw [divOdometer_top_fin_three_single, Pi.single_eq_same]
  · rw [divOdometer_top_fin_three_single, Pi.single_eq_of_ne one_ne_zero]

end BenchmarkFin3

end PaperLib.ProbabilityTheory
