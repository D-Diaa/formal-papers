module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Analysis.Normed.L1Predual.BallIntersection

open Metric Set Filter Topology
open scoped ENNReal

universe u v

/-!
# Intersection Properties of Closed Balls in Banach Spaces (`n.2-IP` and `Binary-IP`)

This module develops the theory of intersection properties of closed balls in metric and
real normed spaces, focusing on the `n.2`-intersection property (`HasN2IP`), the almost
`n.2`-intersection property (`HasAlmostN2IP`), the finite binary intersection property
(`HasFiniteBinaryIP`), and the binary intersection property (`HasBinaryIP`).

Main results include:
* Characterization of pairwise intersecting closed balls in real normed spaces via
  `dist x y ≤ r + s` and nonnegativity of radii.
* Basic hierarchy, monotonicity, and invariance under linear isometries and norm-1
  retractions (1-complemented subspaces).
* Equivalence of `HasAlmostN2IP` with `HasN2IP`, and of `HasFiniteBinaryIP` with
  `HasBinaryIP`, in proper metric spaces (in particular, finite-dimensional normed spaces).
* Canonical examples: `ℝ`, finite `ℓ^∞`-products `PiLp ⊤ E`, `ℓ¹_2`, and `ℓ^∞(ι)` all
  satisfy `HasBinaryIP`, whereas two-dimensional Euclidean space `ℓ²_2` fails `3.2-IP`.
* Every real normed space with `HasBinaryIP` is complete (a Banach space).
* Nachbin's characterization: a real normed space has `HasBinaryIP` if and only if it has
  the norm-preserving linear extension property (metric injectivity), if and only if it is
  a norm-1 retract of `ℓ^∞(ι)` for some index set `ι`.
-/

/-! ### Section 1: Pairwise Intersecting Closed Balls -/

section PairwiseIntersecting

/-- A family of closed balls `closedBall (c i) (r i)` is pairwise intersecting if every
pair of balls in the family has a common point. -/
@[nolint defsWithUnderscore]
def PairwiseIntersectingBalls {E : Type*} [PseudoMetricSpace E] {ι : Type*}
    (c : ι → E) (r : ι → ℝ) : Prop :=
  ∀ i j, (Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j)).Nonempty

/-- In a real normed space, two closed balls `closedBall x r` and `closedBall y s`
intersect if and only if both radii are nonnegative and `dist x y ≤ r + s`. -/
lemma nonempty_closedBall_inter_closedBall_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E} {r s : ℝ} :
    (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty ↔
      0 ≤ r ∧ 0 ≤ s ∧ dist x y ≤ r + s := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [Metric.mem_closedBall] at hzx hzy
    refine ⟨le_trans dist_nonneg hzx, le_trans dist_nonneg hzy, ?_⟩
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist z x + dist z y := by rw [dist_comm]
      _ ≤ r + s := add_le_add hzx hzy
  · rintro ⟨hr, hs, hxy⟩
    by_cases h0 : r + s = 0
    · refine ⟨x, ?_, ?_⟩
      · simp [hr]
      · rw [Metric.mem_closedBall]
        linarith [dist_nonneg (x := x) (y := y)]
    · have hpos : 0 < r + s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm h0)
      refine ⟨x + (r / (r + s)) • (y - x), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hpos.le), ← dist_eq_norm, dist_comm]
        calc r / (r + s) * dist x y ≤ r / (r + s) * (r + s) := by gcongr
          _ = r := div_mul_cancel₀ r h0
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : x + (r / (r + s)) • (y - x) - y = (-(s / (r + s))) • (y - x) := by
          have hc : r / (r + s) - 1 = -(s / (r + s)) := by field_simp; ring
          rw [← hc, sub_smul, one_smul]
          abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (div_nonneg hs hpos.le), ← dist_eq_norm, dist_comm]
        calc s / (r + s) * dist x y ≤ s / (r + s) * (r + s) := by gcongr
          _ = s := div_mul_cancel₀ s h0

/-- In a real normed space, a family of closed balls is pairwise intersecting if and only
if all radii are nonnegative and `dist (c i) (c j) ≤ r i + r j` for all `i, j`. -/
lemma pairwiseIntersectingBalls_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {c : ι → E} {r : ι → ℝ} :
    PairwiseIntersectingBalls c r ↔
      (∀ i, 0 ≤ r i) ∧ ∀ i j, dist (c i) (c j) ≤ r i + r j := by
  simp_rw [PairwiseIntersectingBalls, nonempty_closedBall_inter_closedBall_iff]
  exact ⟨fun h => ⟨fun i => (h i i).1, fun i j => (h i j).2.2⟩,
    fun ⟨hr, hd⟩ i j => ⟨hr i, hr j, hd i j⟩⟩

/-- Reindexing preserves pairwise intersection of closed balls. -/
lemma PairwiseIntersectingBalls.comp {E : Type*} [PseudoMetricSpace E] {ι κ : Type*}
    {c : ι → E} {r : ι → ℝ} (h : PairwiseIntersectingBalls c r) (f : κ → ι) :
    PairwiseIntersectingBalls (c ∘ f) (r ∘ f) :=
  fun i j => h (f i) (f j)

/-- Increasing all radii by a nonnegative amount preserves pairwise intersection. -/
lemma PairwiseIntersectingBalls.add_radius {E : Type*} [PseudoMetricSpace E] {ι : Type*}
    {c : ι → E} {r : ι → ℝ} (h : PairwiseIntersectingBalls c r) {ε : ℝ} (hε : 0 ≤ ε) :
    PairwiseIntersectingBalls c (fun i => r i + ε) := by
  intro i j
  rcases h i j with ⟨x, hxi, hxj⟩
  exact ⟨x, Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε) hxi,
    Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε) hxj⟩

/-- Translating all centers by a fixed vector preserves pairwise intersection. -/
lemma PairwiseIntersectingBalls.add_center {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {c : ι → E} {r : ι → ℝ} (h : PairwiseIntersectingBalls c r) (a : E) :
    PairwiseIntersectingBalls (fun i => c i + a) r := by
  intro i j
  rcases h i j with ⟨x, hxi, hxj⟩
  exact ⟨x + a, by simpa [Metric.mem_closedBall, dist_add_right] using hxi,
    by simpa [Metric.mem_closedBall, dist_add_right] using hxj⟩

/-- Scaling centers by `t` and radii by `|t|` preserves pairwise intersection. -/
lemma PairwiseIntersectingBalls.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {c : ι → E} {r : ι → ℝ} (h : PairwiseIntersectingBalls c r) (t : ℝ) :
    PairwiseIntersectingBalls (fun i => t • c i) (fun i => |t| * r i) := by
  intro i j
  obtain ⟨x, hxi, hxj⟩ := h i j
  refine ⟨t • x, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_smul₀, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hxi) (abs_nonneg t)
  · rw [Metric.mem_closedBall, dist_smul₀, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hxj) (abs_nonneg t)

end PairwiseIntersecting

/-! ### Section 2: Definitions of Ball Intersection Properties -/

section Definitions

/-- A metric space has the `n.2`-intersection property (`n.2-IP`) if every family of `n`
pairwise intersecting closed balls has nonempty total intersection. -/
@[nolint defsWithUnderscore]
def HasN2IP (E : Type*) [PseudoMetricSpace E] (n : ℕ) : Prop :=
  ∀ (c : Fin n → E) (r : Fin n → ℝ),
    PairwiseIntersectingBalls c r → (⋂ i, Metric.closedBall (c i) (r i)).Nonempty

/-- A metric space has the almost `n.2`-intersection property if for every family of `n`
pairwise intersecting closed balls and every `ε > 0`, the `ε`-inflated balls have nonempty
total intersection. -/
@[nolint defsWithUnderscore]
def HasAlmostN2IP (E : Type*) [PseudoMetricSpace E] (n : ℕ) : Prop :=
  ∀ (c : Fin n → E) (r : Fin n → ℝ),
    PairwiseIntersectingBalls c r →
      ∀ ε > 0, (⋂ i, Metric.closedBall (c i) (r i + ε)).Nonempty

/-- A metric space has the restricted `n.2`-intersection property if every family of `n`
pairwise intersecting closed balls of equal radius has nonempty total intersection. -/
@[nolint defsWithUnderscore]
def HasRestrictedN2IP (E : Type*) [PseudoMetricSpace E] (n : ℕ) : Prop :=
  ∀ (c : Fin n → E) (r : ℝ),
    PairwiseIntersectingBalls c (fun _ => r) →
      (⋂ i, Metric.closedBall (c i) r).Nonempty

/-- A metric space has the finite binary intersection property if it has the `n.2`-IP for
every `n : ℕ`. -/
@[nolint defsWithUnderscore]
def HasFiniteBinaryIP (E : Type*) [PseudoMetricSpace E] : Prop :=
  ∀ n : ℕ, HasN2IP E n

/-- A metric space `E : Type u` has the binary intersection property (`Binary-IP`) if every
family of pairwise intersecting closed balls in `E` (indexed by any `ι : Type u`) has
nonempty total intersection. -/
@[nolint defsWithUnderscore]
def HasBinaryIP (E : Type u) [PseudoMetricSpace E] : Prop :=
  ∀ (ι : Type u) (c : ι → E) (r : ι → ℝ),
    PairwiseIntersectingBalls c r → (⋂ i, Metric.closedBall (c i) (r i)).Nonempty

end Definitions

/-! ### Section 3: Basic Hierarchy, Monotonicity, and Universe Polymorphism -/

section Hierarchy

lemma hasN2IP_zero (E : Type*) [PseudoMetricSpace E] [Nonempty E] : HasN2IP E 0 := by
  intro c r _
  simp

lemma hasN2IP_one (E : Type*) [PseudoMetricSpace E] : HasN2IP E 1 := by
  intro c r h
  obtain ⟨x, hx, _⟩ := h 0 0
  exact ⟨x, Set.mem_iInter.mpr fun i => by simpa [Subsingleton.elim i 0] using hx⟩

lemma hasN2IP_two (E : Type*) [PseudoMetricSpace E] : HasN2IP E 2 := by
  intro c r h
  obtain ⟨x, hx0, hx1⟩ := h 0 1
  exact ⟨x, Set.mem_iInter.mpr (Fin.forall_fin_two.mpr ⟨hx0, hx1⟩)⟩

/-- The `n.2`-IP is antitone in `n` for nonempty metric spaces. -/
lemma HasN2IP.mono {E : Type*} [PseudoMetricSpace E] [Nonempty E] {m n : ℕ}
    (h : HasN2IP E n) (hmn : m ≤ n) : HasN2IP E m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact hasN2IP_zero E
  · intro c r hcr
    let f : Fin n → Fin m := fun j => if hj : j.1 < m then ⟨j.1, hj⟩ else ⟨0, hm⟩
    obtain ⟨x, hx⟩ := h (c ∘ f) (r ∘ f) (hcr.comp f)
    refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
    have hi : f (Fin.castLE hmn i) = i := by
      ext
      simp [f, i.isLt]
    simpa [hi] using Set.mem_iInter.mp hx (Fin.castLE hmn i)

/-- The almost `n.2`-IP is antitone in `n` for nonempty metric spaces. -/
lemma HasAlmostN2IP.mono {E : Type*} [PseudoMetricSpace E] [Nonempty E] {m n : ℕ}
    (h : HasAlmostN2IP E n) (hmn : m ≤ n) : HasAlmostN2IP E m := by
  intro c r hcr ε hε
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let f : Fin n → Fin m := fun j => if hj : j.val < m then ⟨j.val, hj⟩ else ⟨0, hm⟩
    obtain ⟨x, hx⟩ := h (c ∘ f) (r ∘ f) (hcr.comp f) ε hε
    refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
    have hxi := Set.mem_iInter.mp hx (Fin.castLE hmn i)
    simpa [f, i.isLt] using hxi

/-- `n.2`-IP implies almost `n.2`-IP. -/
lemma HasN2IP.toHasAlmostN2IP {E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (h : HasN2IP E n) : HasAlmostN2IP E n := by
  intro c r hcr ε hε
  exact h c (fun i => r i + ε) (hcr.add_radius hε.le)

/-- `n.2`-IP implies restricted `n.2`-IP. -/
lemma HasN2IP.toHasRestrictedN2IP {E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (h : HasN2IP E n) : HasRestrictedN2IP E n :=
  fun c r hpair => h c (fun _ => r) hpair

/-- Universe-polymorphic elimination of `HasBinaryIP`: any family of pairwise intersecting
closed balls indexed by a type `ι` in an arbitrary universe has nonempty intersection. -/
lemma HasBinaryIP.nonempty_iInter {E : Type u} [PseudoMetricSpace E]
    (h : HasBinaryIP E) {ι : Type v} (c : ι → E) (r : ι → ℝ)
    (hpair : PairwiseIntersectingBalls c r) :
    (⋂ i, Metric.closedBall (c i) (r i)).Nonempty := by
  let S : Set (E × ℝ) := Set.range (fun i => (c i, r i))
  have hpair' : PairwiseIntersectingBalls (fun p : S => p.1.1) (fun p : S => p.1.2) := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact hpair i j
  obtain ⟨x, hx⟩ := h S (fun p => p.1.1) (fun p => p.1.2) hpair'
  refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
  exact Set.mem_iInter.mp hx ⟨(c i, r i), i, rfl⟩

/-- `Binary-IP` implies `Finite Binary-IP`. -/
lemma HasBinaryIP.toHasFiniteBinaryIP {E : Type u} [PseudoMetricSpace E]
    (h : HasBinaryIP E) : HasFiniteBinaryIP E :=
  fun _ c r hpair => h.nonempty_iInter c r hpair

/-- `HasFiniteBinaryIP E` holds if and only if every `Finset`-indexed family of pairwise
intersecting closed balls in `E` has nonempty intersection. -/
lemma hasFiniteBinaryIP_iff_finset {E : Type u} [PseudoMetricSpace E] :
    HasFiniteBinaryIP E ↔
      ∀ {ι : Type v} (s : Finset ι) (c : ι → E) (r : ι → ℝ),
        (∀ i ∈ s, ∀ j ∈ s,
          (Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j)).Nonempty) →
        (⋂ i ∈ s, Metric.closedBall (c i) (r i)).Nonempty := by
  constructor
  · intro h ι s c r hpair
    let e := s.equivFin
    obtain ⟨x, hx⟩ :=
      h s.card (fun k => c (e.symm k).1) (fun k => r (e.symm k).1)
        (fun k l => hpair _ (e.symm k).2 _ (e.symm l).2)
    refine ⟨x, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    have hxi := Set.mem_iInter.mp hx (e ⟨i, hi⟩)
    simpa [e.symm_apply_apply] using hxi
  · intro h n c r hpair
    obtain ⟨x, hx⟩ :=
      h (Finset.univ : Finset (ULift.{v} (Fin n)))
        (fun i => c i.down) (fun i => r i.down)
        (fun i _ j _ => hpair i.down j.down)
    exact ⟨x, Set.mem_iInter.mpr fun i =>
      Set.mem_iInter₂.mp hx (ULift.up i) (Finset.mem_univ _)⟩

end Hierarchy

/-! ### Section 4: Stability Under Isometries and Norm-1 Retractions -/

section Stability

/-- `HasN2IP` is preserved by linear isometry equivalences. -/
lemma HasN2IP.of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (h : HasN2IP E n) (e : F ≃ₗᵢ[ℝ] E) : HasN2IP F n := by
  intro c r hpair
  have hpair' : PairwiseIntersectingBalls (fun i => e (c i)) r := by
    intro i j
    obtain ⟨x, hxi, hxj⟩ := hpair i j
    refine ⟨e x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, e.norm_map, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp hxi
    · rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, e.norm_map, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp hxj
  obtain ⟨y, hy⟩ := h (fun i => e (c i)) r hpair'
  refine ⟨e.symm y, Set.mem_iInter.mpr fun i => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← e.norm_map, map_sub, e.apply_symm_apply,
    ← dist_eq_norm]
  exact Metric.mem_closedBall.mp (Set.mem_iInter.mp hy i)

/-- `HasAlmostN2IP` is preserved by linear isometry equivalences. -/
lemma HasAlmostN2IP.of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (h : HasAlmostN2IP E n) (e : F ≃ₗᵢ[ℝ] E) : HasAlmostN2IP F n := by
  intro c r hpair ε hε
  have hdist : ∀ x y, dist (e x) (e y) = dist x y := fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, e.norm_map]
  have hpair' : PairwiseIntersectingBalls (e ∘ c) r := by
    intro i j
    obtain ⟨x, hxi, hxj⟩ := hpair i j
    exact ⟨e x, by simpa [Metric.mem_closedBall, hdist] using hxi,
      by simpa [Metric.mem_closedBall, hdist] using hxj⟩
  obtain ⟨y, hy⟩ := h (e ∘ c) r hpair' ε hε
  refine ⟨e.symm y, Set.mem_iInter.mpr fun i => ?_⟩
  rw [Metric.mem_closedBall, ← hdist, e.apply_symm_apply]
  exact Metric.mem_closedBall.mp (Set.mem_iInter.mp hy i)

/-- `HasBinaryIP` is preserved by linear isometry equivalences. -/
lemma HasBinaryIP.of_linearIsometryEquiv {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : HasBinaryIP E) (e : F ≃ₗᵢ[ℝ] E) : HasBinaryIP F := by
  intro ι c r hpair
  have hpair' : PairwiseIntersectingBalls (e ∘ c) r := by
    intro i j
    obtain ⟨x, hxi, hxj⟩ := hpair i j
    refine ⟨e x, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, e.isometry.dist_eq] using hxi
    · simpa [Metric.mem_closedBall, e.isometry.dist_eq] using hxj
  obtain ⟨y, hy⟩ := h.nonempty_iInter (e ∘ c) r hpair'
  refine ⟨e.symm y, Set.mem_iInter.mpr fun i => ?_⟩
  have hyi : y ∈ Metric.closedBall (e (c i)) (r i) := Set.mem_iInter.mp hy i
  rw [Metric.mem_closedBall] at hyi ⊢
  rwa [← e.isometry.dist_eq, e.apply_symm_apply]

/-- `HasN2IP` is inherited by norm-1 retracts (in particular, 1-complemented subspaces). -/
lemma HasN2IP.of_norm_one_retraction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (h : HasN2IP E n) (i : F →ₗᵢ[ℝ] E) (P : E →L[ℝ] F)
    (hPi : ∀ y, P (i y) = y) (hP : ‖P‖ ≤ 1) : HasN2IP F n := by
  intro c r hpair
  have hpair' : PairwiseIntersectingBalls (fun k => i (c k)) r := by
    intro j k
    obtain ⟨y, hyj, hyk⟩ := hpair j k
    refine ⟨i y, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm, ← map_sub, i.norm_map] using hyj
    · simpa [Metric.mem_closedBall, dist_eq_norm, ← map_sub, i.norm_map] using hyk
  obtain ⟨x, hx⟩ := h (fun k => i (c k)) r hpair'
  refine ⟨P x, Set.mem_iInter.mpr fun k => ?_⟩
  have hxk : dist x (i (c k)) ≤ r k := Metric.mem_closedBall.mp (Set.mem_iInter.mp hx k)
  rw [Metric.mem_closedBall, ← hPi (c k), dist_eq_norm, ← map_sub]
  calc
    ‖P (x - i (c k))‖ ≤ ‖P‖ * ‖x - i (c k)‖ := P.le_opNorm _
    _ ≤ 1 * ‖x - i (c k)‖ := by gcongr
    _ = dist x (i (c k)) := by rw [one_mul, dist_eq_norm]
    _ ≤ r k := hxk

/-- `HasAlmostN2IP` is inherited by norm-1 retracts. -/
lemma HasAlmostN2IP.of_norm_one_retraction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (h : HasAlmostN2IP E n) (i : F →ₗᵢ[ℝ] E) (P : E →L[ℝ] F)
    (hPi : ∀ y, P (i y) = y) (hP : ‖P‖ ≤ 1) : HasAlmostN2IP F n := by
  intro c r hpair ε hε
  have hpair' : PairwiseIntersectingBalls (fun k => i (c k)) r := by
    intro j k
    obtain ⟨y, hyj, hyk⟩ := hpair j k
    exact ⟨i y, by simpa [Metric.mem_closedBall, i.isometry.dist_eq] using hyj,
      by simpa [Metric.mem_closedBall, i.isometry.dist_eq] using hyk⟩
  obtain ⟨x, hx⟩ := h (fun k => i (c k)) r hpair' ε hε
  refine ⟨P x, Set.mem_iInter.mpr fun k => ?_⟩
  have hxk : dist x (i (c k)) ≤ r k + ε := Metric.mem_closedBall.mp (Set.mem_iInter.mp hx k)
  rw [Metric.mem_closedBall, ← hPi (c k), dist_eq_norm, ← map_sub]
  calc
    ‖P (x - i (c k))‖ ≤ ‖P‖ * ‖x - i (c k)‖ := P.le_opNorm _
    _ ≤ 1 * ‖x - i (c k)‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ = dist x (i (c k)) := by rw [one_mul, dist_eq_norm]
    _ ≤ r k + ε := hxk

/-- `HasBinaryIP` is inherited by norm-1 retracts (1-complemented subspaces). -/
lemma HasBinaryIP.of_norm_one_retraction {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : HasBinaryIP E) (i : F →ₗᵢ[ℝ] E) (P : E →L[ℝ] F)
    (hPi : ∀ y, P (i y) = y) (hP : ‖P‖ ≤ 1) : HasBinaryIP F := by
  intro ι c r hpair
  have hpair' : PairwiseIntersectingBalls (fun k => i (c k)) r := by
    intro j k
    obtain ⟨y, hyj, hyk⟩ := hpair j k
    refine ⟨i y, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm, ← map_sub, i.norm_map] using hyj
    · simpa [Metric.mem_closedBall, dist_eq_norm, ← map_sub, i.norm_map] using hyk
  obtain ⟨x, hx⟩ := h.nonempty_iInter (fun k => i (c k)) r hpair'
  refine ⟨P x, Set.mem_iInter.mpr fun k => ?_⟩
  have hxk : dist x (i (c k)) ≤ r k := Metric.mem_closedBall.mp (Set.mem_iInter.mp hx k)
  rw [Metric.mem_closedBall, dist_eq_norm, ← hPi (c k), ← map_sub]
  calc ‖P (x - i (c k))‖ ≤ ‖P‖ * ‖x - i (c k)‖ := P.le_opNorm _
    _ ≤ 1 * ‖x - i (c k)‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ = dist x (i (c k)) := by rw [one_mul, ← dist_eq_norm]
    _ ≤ r k := hxk

end Stability

/-! ### Section 5: Proper Metric Spaces (Compactness Reductions) -/

section ProperSpace

/-- In a proper metric space, if every `ε`-inflation of a nonempty finite family of closed
balls has nonempty intersection, then the uninflated balls already intersect. -/
lemma nonempty_iInter_closedBall_of_almost {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {n : ℕ} (hn : 0 < n) (c : Fin n → E) (r : Fin n → ℝ)
    (halmost : ∀ ε > 0, (⋂ i, Metric.closedBall (c i) (r i + ε)).Nonempty) :
    (⋂ i, Metric.closedBall (c i) (r i)).Nonempty := by
  let i₀ : Fin n := ⟨0, hn⟩
  let K : ℕ → Set E := fun m => ⋂ i, Metric.closedBall (c i) (r i + 1 / ((m : ℝ) + 1))
  have hclosed : ∀ m, IsClosed (K m) := fun m =>
    isClosed_iInter fun i => Metric.isClosed_closedBall
  have hK0 : IsCompact (K 0) :=
    (isCompact_closedBall (c i₀) (r i₀ + 1 / (((0 : ℕ) : ℝ) + 1))).of_isClosed_subset
      (hclosed 0) (Set.iInter_subset _ i₀)
  have hsub : ∀ m, K (m + 1) ⊆ K m := fun m =>
    Set.iInter_mono fun i => Metric.closedBall_subset_closedBall <| by
      gcongr
      omega
  have hne : ∀ m, (K m).Nonempty := fun m =>
    halmost (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hsub hne hK0 hclosed
  refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
  rw [Metric.mem_closedBall]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hxm : dist x (c i) ≤ r i + 1 / ((m : ℝ) + 1) := by
    simpa [K, Metric.mem_closedBall] using Set.mem_iInter.mp (Set.mem_iInter.mp hx m) i
  linarith

/-- In a proper metric space (e.g. a finite-dimensional real normed space), the almost
`n.2`-IP implies the exact `n.2`-IP. -/
theorem hasN2IP_of_hasAlmostN2IP {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [Nonempty E] {n : ℕ} (h : HasAlmostN2IP E n) : HasN2IP E n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hasN2IP_zero E
  · intro c r hpair
    exact nonempty_iInter_closedBall_of_almost hn c r (h c r hpair)

/-- In a proper metric space, the finite binary intersection property implies the full
binary intersection property. -/
theorem hasBinaryIP_of_hasFiniteBinaryIP {E : Type u} [PseudoMetricSpace E] [ProperSpace E]
    (h : HasFiniteBinaryIP E) : HasBinaryIP E := by
  intro ι c r hpair
  classical
  by_cases hι : IsEmpty ι
  · obtain ⟨x, _⟩ := h 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
    exact ⟨x, Set.mem_iInter.mpr fun i => (hι.false i).elim⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    let t : Finset ι → Set E := fun s =>
      Metric.closedBall (c i₀) (r i₀) ∩ ⋂ i ∈ s, Metric.closedBall (c i) (r i)
    have hdir : Directed (· ⊇ ·) t := by
      intro s₁ s₂
      refine ⟨s₁ ∪ s₂, ?_, ?_⟩
      · intro x hx
        exact ⟨hx.1, Set.mem_iInter₂.mpr fun i hi =>
          Set.mem_iInter₂.mp hx.2 i (Finset.mem_union_left s₂ hi)⟩
      · intro x hx
        exact ⟨hx.1, Set.mem_iInter₂.mpr fun i hi =>
          Set.mem_iInter₂.mp hx.2 i (Finset.mem_union_right s₁ hi)⟩
    have hne : ∀ s, (t s).Nonempty := fun s => by
      simpa [t, Set.biInter_insert] using
        hasFiniteBinaryIP_iff_finset.mp h (insert i₀ s) c r (fun i _ j _ => hpair i j)
    have hclosed : ∀ s, IsClosed (t s) := fun s =>
      Metric.isClosed_closedBall.inter (isClosed_biInter fun _ _ => Metric.isClosed_closedBall)
    have hcomp : ∀ s, IsCompact (t s) := fun s =>
      (isCompact_closedBall (c i₀) (r i₀)).of_isClosed_subset (hclosed s) Set.inter_subset_left
    obtain ⟨x, hx⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (t := t) hdir hne hcomp hclosed
    refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
    have hxi : x ∈ t {i} := Set.mem_iInter.mp hx {i}
    exact Set.mem_iInter₂.mp hxi.2 i (Finset.mem_singleton_self i)

end ProperSpace

/-! ### Section 6: Canonical Examples (`ℝ`, `ℓ^∞_n`, `ℓ¹_2`, and `ℓ^∞(ι)`) -/

section Examples

/-- The real line `ℝ` has the binary intersection property (Helly's theorem in dim 1). -/
theorem hasBinaryIP_real : HasBinaryIP ℝ := by
  intro ι c r hpair
  by_cases hι : Nonempty ι
  · have := hι
    obtain ⟨_, hdist⟩ := pairwiseIntersectingBalls_iff.mp hpair
    have hle : ∀ i j, c i - r i ≤ c j + r j := fun i j => by
      have h := hdist i j
      rw [Real.dist_eq] at h
      linarith [(abs_le.mp h).2]
    have hbdd : BddAbove (Set.range fun i => c i - r i) :=
      ⟨c (Classical.arbitrary ι) + r (Classical.arbitrary ι),
        by rintro _ ⟨j, rfl⟩; exact hle j _⟩
    refine ⟨⨆ i, (c i - r i), Set.mem_iInter.mpr fun i => ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have h1 : c i - r i ≤ ⨆ j, (c j - r j) := le_ciSup hbdd i
    have h2 : (⨆ j, (c j - r j)) ≤ c i + r i := ciSup_le fun j => hle j i
    constructor <;> linarith
  · exact ⟨0, Set.mem_iInter.mpr fun i => (hι ⟨i⟩).elim⟩

/-- A finite `ℓ^∞`-product of normed spaces with `Binary-IP` has `Binary-IP`. -/
theorem hasBinaryIP_piLp_top {ι : Type v} [Fintype ι] {E : ι → Type u}
    [∀ i, NormedAddCommGroup (E i)]
    (h : ∀ i, HasBinaryIP (E i)) :
    HasBinaryIP (PiLp ∞ E) := by
  intro κ c r hpair
  have hcoord : ∀ k : ι, (⋂ j, Metric.closedBall (c j k) (r j)).Nonempty := by
    intro k
    refine (h k).nonempty_iInter (fun j => c j k) r fun j₁ j₂ => ?_
    obtain ⟨x, hx₁, hx₂⟩ := hpair j₁ j₂
    refine ⟨x k, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm] at hx₁ ⊢
      exact (PiLp.norm_apply_le (x - c j₁) k).trans hx₁
    · rw [Metric.mem_closedBall, dist_eq_norm] at hx₂ ⊢
      exact (PiLp.norm_apply_le (x - c j₂) k).trans hx₂
  choose z hz using hcoord
  refine ⟨WithLp.toLp ∞ z, Set.mem_iInter.mpr fun j => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, PiLp.norm_eq_ciSup]
  have hr : 0 ≤ r j := by
    obtain ⟨x, hx, _⟩ := hpair j j
    exact dist_nonneg.trans hx
  refine Real.iSup_le (fun k => ?_) hr
  have hzk := Set.mem_iInter.mp (hz k) j
  rw [Metric.mem_closedBall, dist_eq_norm] at hzk
  exact hzk

/-- Finite-dimensional `ℓ^∞_ι` over `ℝ` has the binary intersection property. -/
lemma hasBinaryIP_piLp_top_real {ι : Type*} [Fintype ι] :
    HasBinaryIP (PiLp ∞ (fun _ : ι => ℝ)) :=
  hasBinaryIP_piLp_top (fun _ => hasBinaryIP_real)

/-- Norm identity `|x₀| + |x₁| = max |x₀ + x₁| |x₀ - x₁|` giving the isometry
`ℓ¹_2 ≃ₗᵢ ℓ^∞_2`. -/
lemma norm_piLp_one_fin2_eq_top (x : PiLp 1 (fun _ : Fin 2 => ℝ)) :
    ‖(WithLp.toLp ∞ (fun i : Fin 2 => if i = 0 then x 0 + x 1 else x 0 - x 1) :
      PiLp ∞ (fun _ : Fin 2 => ℝ))‖ = ‖x‖ := by
  rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one, div_one, Fin.sum_univ_two]
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith [neg_le_abs (x.ofLp 0), neg_le_abs (x.ofLp 1)],
        by linarith [le_abs_self (x.ofLp 0), le_abs_self (x.ofLp 1)]⟩
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith [neg_le_abs (x.ofLp 0), le_abs_self (x.ofLp 1)],
        by linarith [le_abs_self (x.ofLp 0), neg_le_abs (x.ofLp 1)]⟩
  · set f : Fin 2 → ℝ := fun i => |if i = 0 then x.ofLp 0 + x.ofLp 1 else x.ofLp 0 - x.ofLp 1|
    have h0 : |x.ofLp 0 + x.ofLp 1| ≤ ⨆ i, f i := by
      simpa [f] using le_ciSup (Finite.bddAbove_range f) 0
    have h1 : |x.ofLp 0 - x.ofLp 1| ≤ ⨆ i, f i := by
      simpa [f] using le_ciSup (Finite.bddAbove_range f) 1
    rcases abs_cases (x.ofLp 0) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases (x.ofLp 1) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      linarith [le_abs_self (x.ofLp 0 + x.ofLp 1), neg_le_abs (x.ofLp 0 + x.ofLp 1),
        le_abs_self (x.ofLp 0 - x.ofLp 1), neg_le_abs (x.ofLp 0 - x.ofLp 1)]

/-- Two-dimensional `ℓ¹_2` over `ℝ` has the binary intersection property, via the linear
isometry `(x₀, x₁) ↦ (x₀ + x₁, x₀ - x₁)` onto `ℓ^∞_2`. -/
lemma hasBinaryIP_piLp_one_fin2 :
    HasBinaryIP (PiLp 1 (fun _ : Fin 2 => ℝ)) := by
  let e : PiLp 1 (fun _ : Fin 2 => ℝ) ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 => ℝ) :=
    { toFun := fun x => WithLp.toLp ∞ (fun i : Fin 2 => if i = 0 then x 0 + x 1 else x 0 - x 1)
      invFun := fun y =>
        WithLp.toLp 1 (fun i : Fin 2 => if i = 0 then (y 0 + y 1) / 2 else (y 0 - y 1) / 2)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp
      right_inv := fun y => by
        ext i
        fin_cases i <;> simp <;> ring
      norm_map' := norm_piLp_one_fin2_eq_top }
  exact hasBinaryIP_piLp_top_real.of_linearIsometryEquiv e

/-- Coordinatewise projection of a pairwise intersecting family of balls in `ℓ^∞(ι)` is
pairwise intersecting in `ℝ`. -/
lemma lp_top_coord_pairwiseIntersecting {ι : Type u} {κ : Type*}
    {c : κ → lp (fun _ : ι => ℝ) ∞} {r : κ → ℝ}
    (hpair : PairwiseIntersectingBalls c r) (k : ι) :
    PairwiseIntersectingBalls (fun i => c i k) r := by
  rw [pairwiseIntersectingBalls_iff] at hpair ⊢
  refine ⟨hpair.1, fun i j => ?_⟩
  calc dist (c i k) (c j k)
      = ‖(c i - c j) k‖ := by rw [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply]
    _ ≤ ‖c i - c j‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (c i - c j) k
    _ = dist (c i) (c j) := (dist_eq_norm (c i) (c j)).symm
    _ ≤ r i + r j := hpair.2 i j

/-- The Banach space `ℓ^∞(ι)` has the binary intersection property for every index
type `ι`. -/
theorem hasBinaryIP_lp_top_real (ι : Type u) :
    HasBinaryIP (lp (fun _ : ι => ℝ) ∞) := by
  intro κ c r hpair
  by_cases hκ : Nonempty κ
  · obtain ⟨i₀⟩ := hκ
    have hr : ∀ i, 0 ≤ r i := (pairwiseIntersectingBalls_iff.mp hpair).1
    have hcoord : ∀ k : ι, ∃ x : ℝ, ∀ i : κ, dist x (c i k) ≤ r i := by
      intro k
      obtain ⟨x, hx⟩ := hasBinaryIP_real.nonempty_iInter (fun i => c i k) r
        (lp_top_coord_pairwiseIntersecting hpair k)
      exact ⟨x, fun i => Metric.mem_closedBall.mp (Set.mem_iInter.mp hx i)⟩
    choose x hx using hcoord
    have hx_mem : Memℓp x ∞ := by
      rw [memℓp_infty_iff]
      refine ⟨r i₀ + ‖c i₀‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h1 : ‖x k - c i₀ k‖ ≤ r i₀ := by
        simpa [dist_eq_norm] using hx k i₀
      have h2 : ‖c i₀ k‖ ≤ ‖c i₀‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero (c i₀) k
      calc
        ‖x k‖ = ‖(x k - c i₀ k) + c i₀ k‖ := by rw [sub_add_cancel]
        _ ≤ ‖x k - c i₀ k‖ + ‖c i₀ k‖ := norm_add_le _ _
        _ ≤ r i₀ + ‖c i₀‖ := add_le_add h1 h2
    refine ⟨⟨x, hx_mem⟩, Set.mem_iInter.mpr fun i => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine lp.norm_le_of_forall_le (hr i) fun k => ?_
    change ‖x k - c i k‖ ≤ r i
    simpa [dist_eq_norm] using hx k i
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    exact ⟨0, Set.mem_iInter.mpr fun i => isEmptyElim i⟩

end Examples

/-! ### Section 7: Completeness and Nachbin's Extension Theorem -/

section CompletenessAndNachbin

/-- Any Cauchy sequence in a metric space admits a subsequence with geometrically decaying
consecutive distances `dist (u (φ k)) (u (φ (k + 1))) ≤ (1 / 2) ^ (k + 1)`. -/
lemma exists_cauchy_subseq_geom {E : Type*} [PseudoMetricSpace E] {u : ℕ → E}
    (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, dist (u (φ k)) (u (φ (k + 1))) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  choose N hN using fun k : ℕ =>
    Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k a => max (a + 1) (N (k + 1)))
  have hstep : ∀ k, φ k < φ (k + 1) := fun k =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hge : ∀ k, N k ≤ φ k := fun k => by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨φ, strictMono_nat_of_lt_succ hstep, fun k => ?_⟩
  exact le_of_lt (hN k (φ k) (hge k) (φ (k + 1)) ((hge k).trans (hstep k).le))

/-- Every normed space with the binary intersection property is complete (a Banach space). -/
theorem completeSpace_of_hasBinaryIP {E : Type u} [NormedAddCommGroup E]
    (h : HasBinaryIP E) : CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := exists_cauchy_subseq_geom hu
  let v : ℕ → E := fun k => u (φ k)
  have hdist : ∀ i d, dist (v i) (v (i + d)) ≤ (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ (i + d) := by
    intro i d
    induction d with
    | zero => simp
    | succ d ih =>
      calc dist (v i) (v (i + (d + 1)))
          ≤ dist (v i) (v (i + d)) + dist (v (i + d)) (v (i + d + 1)) := dist_triangle _ _ _
        _ ≤ ((1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ (i + d)) + (1 / 2 : ℝ) ^ (i + d + 1) :=
          add_le_add ih (hφ_dist (i + d))
        _ = (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ (i + (d + 1)) := by
          rw [← add_assoc, pow_succ]
          ring
  have hle : ∀ {i j}, i ≤ j → dist (v j) (v i) ≤ (1 / 2 : ℝ) ^ i := by
    intro i j hij
    rw [dist_comm]
    have h1 := hdist i (j - i)
    rw [Nat.add_sub_of_le hij] at h1
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith
  have hpair : PairwiseIntersectingBalls v (fun k => (1 / 2 : ℝ) ^ k) := by
    intro i j
    rcases le_total i j with hij | hji
    · exact ⟨v j, hle hij, Metric.mem_closedBall_self (by positivity)⟩
    · exact ⟨v i, Metric.mem_closedBall_self (by positivity), hle hji⟩
  obtain ⟨x, hx⟩ := h.nonempty_iInter v (fun k => (1 / 2 : ℝ) ^ k) hpair
  have hv : Tendsto (u ∘ φ) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    simpa [v, dist_comm] using Metric.mem_closedBall.mp (Set.mem_iInter.mp hx k)
  exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hv⟩

/-- One-step norm-preserving extension: if `E` has `Binary-IP`, any bounded linear map
`T : M →L[ℝ] E` on a subspace `M ≤ X` extends with the same norm to `M ⊔ ℝ ∙ x₀`. -/
lemma exists_one_step_extension_of_hasBinaryIP {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hE : HasBinaryIP E) (M : Subspace ℝ X) (x₀ : X) (T : M →L[ℝ] E) :
    ∃ T' : (↥(M ⊔ Submodule.span ℝ {x₀})) →L[ℝ] E,
      (∀ m : M, T' ⟨m, Submodule.mem_sup_left m.2⟩ = T m) ∧ ‖T'‖ = ‖T‖ := by
  by_cases hx₀ : x₀ ∈ M
  · have hsup : M ⊔ Submodule.span ℝ {x₀} ≤ M :=
      sup_le le_rfl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀))
    let L : ↥(M ⊔ Submodule.span ℝ {x₀}) →ₗ[ℝ] E :=
      T.toLinearMap.comp (Submodule.inclusion hsup)
    have hL : ∀ z, ‖L z‖ ≤ ‖T‖ * ‖z‖ := fun z =>
      T.le_opNorm (Submodule.inclusion hsup z)
    let T' : ↥(M ⊔ Submodule.span ℝ {x₀}) →L[ℝ] E := L.mkContinuous ‖T‖ hL
    have hT'm : ∀ m : M, T' ⟨m, Submodule.mem_sup_left m.2⟩ = T m := fun m => rfl
    refine ⟨T', hT'm, le_antisymm (LinearMap.mkContinuous_norm_le L (norm_nonneg T) hL) ?_⟩
    exact ContinuousLinearMap.opNorm_le_bound T (norm_nonneg T') fun m => by
      simpa [hT'm m] using T'.le_opNorm ⟨m, Submodule.mem_sup_left m.2⟩
  · have hpair :
        PairwiseIntersectingBalls (fun y : M => T y) (fun y : M => ‖T‖ * ‖x₀ - (y : X)‖) := by
      rw [pairwiseIntersectingBalls_iff]
      refine ⟨fun y => by positivity, fun y z => ?_⟩
      calc dist (T y) (T z) = ‖T (y - z)‖ := by rw [dist_eq_norm, ← map_sub]
        _ ≤ ‖T‖ * ‖y - z‖ := T.le_opNorm (y - z)
        _ ≤ ‖T‖ * (‖x₀ - (y : X)‖ + ‖x₀ - (z : X)‖) := by
          gcongr
          simpa [dist_eq_norm] using dist_triangle_left (y : X) (z : X) x₀
        _ = ‖T‖ * ‖x₀ - (y : X)‖ + ‖T‖ * ‖x₀ - (z : X)‖ := by ring
    obtain ⟨e₀, he₀⟩ := hE.nonempty_iInter _ _ hpair
    have he₀' : ∀ y : M, ‖e₀ - T y‖ ≤ ‖T‖ * ‖x₀ - (y : X)‖ := fun y => by
      simpa [Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp he₀ y
    have huniq : ∀ {m₁ m₂ : M} {t₁ t₂ : ℝ},
        (m₁ : X) + t₁ • x₀ = (m₂ : X) + t₂ • x₀ → m₁ = m₂ ∧ t₁ = t₂ := by
      intro m₁ m₂ t₁ t₂ h
      have ht : t₁ = t₂ := by
        by_contra hne
        have hsub : (t₁ - t₂) • x₀ = (m₂ : X) - (m₁ : X) := by
          rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm]
          exact h
        have hmem : x₀ ∈ M := by
          have : x₀ = (t₁ - t₂)⁻¹ • ((m₂ : X) - (m₁ : X)) := by
            rw [← hsub, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
          rw [this]
          exact M.smul_mem _ (M.sub_mem m₂.2 m₁.2)
        exact hx₀ hmem
      subst ht
      refine ⟨Subtype.ext ?_, rfl⟩
      exact add_right_cancel h
    have hdecomp : ∀ z : ↥(M ⊔ Submodule.span ℝ {x₀}), ∃ p : M × ℝ, (z : X) = (p.1 : X)
        + p.2 • x₀ := by
      intro z
      obtain ⟨m, hm, w, hw, hmw⟩ := Submodule.mem_sup.mp z.2
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨(⟨m, hm⟩, t), hmw.symm⟩
    let decomp (z : ↥(M ⊔ Submodule.span ℝ {x₀})) : M × ℝ := Classical.choose (hdecomp z)
    have hdecomp_spec (z : ↥(M ⊔ Submodule.span ℝ {x₀})) :
        (z : X) = ((decomp z).1 : X) + (decomp z).2 • x₀ :=
      Classical.choose_spec (hdecomp z)
    have hdecomp_eq : ∀ {z : ↥(M ⊔ Submodule.span ℝ {x₀})} {m : M} {t : ℝ},
        (z : X) = (m : X) + t • x₀ → decomp z = (m, t) := by
      intro z m t h
      have ⟨hm, ht⟩ := huniq ((hdecomp_spec z).symm.trans h)
      exact Prod.ext hm ht
    let L : ↥(M ⊔ Submodule.span ℝ {x₀}) →ₗ[ℝ] E :=
      { toFun := fun z => T (decomp z).1 + (decomp z).2 • e₀
        map_add' := fun z₁ z₂ => by
          have h := hdecomp_eq (z := z₁ + z₂) (m := (decomp z₁).1 + (decomp z₂).1)
            (t := (decomp z₁).2 + (decomp z₂).2) (by
              simp only [Submodule.coe_add, hdecomp_spec z₁, hdecomp_spec z₂, add_smul]
              abel)
          rw [h]
          simp only [map_add, add_smul]
          abel
        map_smul' := fun r z => by
          have h := hdecomp_eq (z := r • z) (m := r • (decomp z).1) (t := r * (decomp z).2) (by
            simp only [SetLike.val_smul, hdecomp_spec z, smul_add, mul_smul])
          rw [h]
          simp only [RingHom.id_apply, map_smul, smul_add, mul_smul] }
    have hL : ∀ z, ‖L z‖ ≤ ‖T‖ * ‖z‖ := by
      intro z
      set m := (decomp z).1
      set t := (decomp z).2
      have hz : (z : X) = (m : X) + t • x₀ := hdecomp_spec z
      change ‖T m + t • e₀‖ ≤ ‖T‖ * ‖z‖
      by_cases ht : t = 0
      · simp only [ht, zero_smul, add_zero] at hz ⊢
        calc ‖T m‖ ≤ ‖T‖ * ‖m‖ := T.le_opNorm m
          _ = ‖T‖ * ‖z‖ := by rw [← Submodule.norm_coe m, ← hz, Submodule.norm_coe]
      · set y : M := (-t⁻¹) • m
        have h1 : T m + t • e₀ = t • (e₀ - T y) := by
          rw [smul_sub, map_smul, smul_smul, mul_neg, mul_inv_cancel₀ ht, neg_one_smul,
            sub_neg_eq_add, add_comm]
        have h2 : t • (x₀ - (y : X)) = (m : X) + t • x₀ := by
          rw [smul_sub, SetLike.val_smul, smul_smul, mul_neg, mul_inv_cancel₀ ht, neg_one_smul,
            sub_neg_eq_add, add_comm]
        calc ‖T m + t • e₀‖ = ‖t • (e₀ - T y)‖ := by rw [h1]
          _ = |t| * ‖e₀ - T y‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |t| * (‖T‖ * ‖x₀ - (y : X)‖) := by gcongr; exact he₀' y
          _ = ‖T‖ * (|t| * ‖x₀ - (y : X)‖) := by ring
          _ = ‖T‖ * ‖t • (x₀ - (y : X))‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖T‖ * ‖z‖ := by rw [h2, ← hz]; rfl
    let T' : ↥(M ⊔ Submodule.span ℝ {x₀}) →L[ℝ] E := L.mkContinuous ‖T‖ hL
    have hT'm : ∀ m : M, T' ⟨m, Submodule.mem_sup_left m.2⟩ = T m := by
      intro m
      change T (decomp ⟨m, Submodule.mem_sup_left m.2⟩).1 +
        (decomp ⟨m, Submodule.mem_sup_left m.2⟩).2 • e₀ = T m
      have h := hdecomp_eq (z := ⟨m, Submodule.mem_sup_left m.2⟩) (m := m) (t := 0) (by simp)
      rw [h]
      simp
    refine ⟨T', hT'm, le_antisymm (LinearMap.mkContinuous_norm_le L (norm_nonneg T) hL) ?_⟩
    exact ContinuousLinearMap.opNorm_le_bound T (norm_nonneg T') fun m => by
      simpa [hT'm m] using T'.le_opNorm ⟨m, Submodule.mem_sup_left m.2⟩

/-- Nachbin's extension theorem: if a real normed space `E` has the binary intersection
property, then every continuous linear map `T : M →L[ℝ] E` from a subspace `M` of any
real normed space `X` extends to a continuous linear map `T' : X →L[ℝ] E` with
`‖T'‖ = ‖T‖`. -/
theorem exists_extension_of_hasBinaryIP {E : Type u} {X : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hE : HasBinaryIP E) (M : Subspace ℝ X) (T : M →L[ℝ] E) :
    ∃ T' : X →L[ℝ] E, (∀ m : M, T' m = T m) ∧ ‖T'‖ = ‖T‖ := by
  let P := { p : Σ N : Subspace ℝ X, N →L[ℝ] E //
    ∃ hMN : M ≤ p.1, (∀ m : M, p.2 ⟨m, hMN m.2⟩ = T m) ∧ ‖p.2‖ ≤ ‖T‖ }
  let : PartialOrder P :=
    { le := fun p q => ∃ h : p.1.1 ≤ q.1.1, ∀ x : p.1.1, q.1.2 ⟨x, h x.2⟩ = p.1.2 x
      le_refl := fun _ => ⟨le_rfl, fun _ => rfl⟩
      le_trans := fun _ _ _ ⟨h1, e1⟩ ⟨h2, e2⟩ =>
        ⟨h1.trans h2, fun x => (e2 ⟨x, h1 x.2⟩).trans (e1 x)⟩
      le_antisymm := fun p q ⟨h1, e1⟩ ⟨h2, _⟩ => by
        apply Subtype.ext
        rcases p with ⟨⟨N₁, S₁⟩, hp⟩
        rcases q with ⟨⟨N₂, S₂⟩, hq⟩
        dsimp only at h1 h2 e1 ⊢
        have hN : N₁ = N₂ := le_antisymm h1 h2
        subst hN
        congr 1
        ext x
        exact (e1 x).symm }
  have hzorn : ∃ m : P, IsMax m := by
    apply zorn_le
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨p₁, hp₁⟩ := hne
      let N : Subspace ℝ X :=
        { carrier := {x : X | ∃ p ∈ c, x ∈ p.1.1}
          add_mem' := by
            rintro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
            rcases hc.total hp hq with ⟨hle, _⟩ | ⟨hle, _⟩
            · exact ⟨q, hq, q.1.1.add_mem (hle hx) hy⟩
            · exact ⟨p, hp, p.1.1.add_mem hx (hle hy)⟩
          zero_mem' := ⟨p₁, hp₁, p₁.1.1.zero_mem⟩
          smul_mem' := by
            rintro a x ⟨p, hp, hx⟩
            exact ⟨p, hp, p.1.1.smul_mem a hx⟩ }
      have hmem : ∀ x : N, ∃ p ∈ c, (x : X) ∈ p.1.1 := fun x => x.2
      let ffun : N → E := fun x =>
        (hmem x).choose.1.2 ⟨x, (hmem x).choose_spec.2⟩
      have hf_eq : ∀ (p : P) (hp : p ∈ c) (x : N) (hx : (x : X) ∈ p.1.1),
          ffun x = p.1.2 ⟨x, hx⟩ := by
        intro p hp x hx
        dsimp only [ffun]
        set q := (hmem x).choose
        have hq : q ∈ c := (hmem x).choose_spec.1
        have hqx : (x : X) ∈ q.1.1 := (hmem x).choose_spec.2
        rcases hc.total hp hq with ⟨hle, heq⟩ | ⟨hle, heq⟩
        · exact heq ⟨x, hx⟩
        · exact (heq ⟨x, hqx⟩).symm
      let f : N →ₗ[ℝ] E :=
        { toFun := ffun
          map_add' := fun x y => by
            obtain ⟨p, hp, hx⟩ := x.2
            obtain ⟨q, hq, hy⟩ := y.2
            rcases hc.total hp hq with ⟨hle, _⟩ | ⟨hle, _⟩
            · have hx' : (x : X) ∈ q.1.1 := hle hx
              rw [hf_eq q hq (x + y) (q.1.1.add_mem hx' hy), hf_eq q hq x hx', hf_eq q hq y hy]
              exact q.1.2.map_add ⟨x, hx'⟩ ⟨y, hy⟩
            · have hy' : (y : X) ∈ p.1.1 := hle hy
              rw [hf_eq p hp (x + y) (p.1.1.add_mem hx hy'), hf_eq p hp x hx, hf_eq p hp y hy']
              exact p.1.2.map_add ⟨x, hx⟩ ⟨y, hy'⟩
          map_smul' := fun a x => by
            obtain ⟨p, hp, hx⟩ := x.2
            rw [RingHom.id_apply, hf_eq p hp (a • x) (p.1.1.smul_mem a hx), hf_eq p hp x hx]
            exact p.1.2.map_smul a ⟨x, hx⟩ }
      have hf_bound : ∀ x : N, ‖f x‖ ≤ ‖T‖ * ‖x‖ := by
        intro x
        obtain ⟨p, hp, hx⟩ := x.2
        rw [show f x = p.1.2 ⟨x, hx⟩ from hf_eq p hp x hx]
        obtain ⟨_, _, hp_norm⟩ := p.2
        calc ‖p.1.2 ⟨x, hx⟩‖ ≤ ‖p.1.2‖ * ‖(⟨x, hx⟩ : p.1.1)‖ := p.1.2.le_opNorm _
          _ ≤ ‖T‖ * ‖x‖ := mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)
      let S : N →L[ℝ] E := f.mkContinuous ‖T‖ hf_bound
      have hMN : M ≤ N := fun x hx => ⟨p₁, hp₁, p₁.2.1 hx⟩
      have hS_ext : ∀ m : M, S ⟨m, hMN m.2⟩ = T m := by
        intro m
        change ffun ⟨m, hMN m.2⟩ = T m
        rw [hf_eq p₁ hp₁ ⟨m, hMN m.2⟩ (p₁.2.1 m.2)]
        exact p₁.2.2.1 m
      have hS_norm : ‖S‖ ≤ ‖T‖ := LinearMap.mkContinuous_norm_le f (norm_nonneg T) hf_bound
      refine ⟨⟨⟨N, S⟩, hMN, hS_ext, hS_norm⟩, fun p hp => ?_⟩
      exact ⟨fun x hx => ⟨p, hp, hx⟩, fun x => hf_eq p hp ⟨x, ⟨p, hp, x.2⟩⟩ x.2⟩
    · refine ⟨⟨⟨M, T⟩, le_rfl, fun _ => rfl, le_rfl⟩, fun p hp => ?_⟩
      exact absurd ⟨p, hp⟩ hne
  obtain ⟨m, hm⟩ := hzorn
  obtain ⟨hMN, hm_ext, hm_norm⟩ := m.2
  have htop : ∀ x : X, x ∈ m.1.1 := by
    intro x₀
    obtain ⟨S', hS'_ext, hS'_norm⟩ := exists_one_step_extension_of_hasBinaryIP hE m.1.1 x₀ m.1.2
    let m' : P :=
      ⟨⟨m.1.1 ⊔ Submodule.span ℝ {x₀}, S'⟩,
        hMN.trans le_sup_left,
        fun y => by
          simpa using (hS'_ext ⟨y, hMN y.2⟩).trans (hm_ext y),
        hS'_norm.trans_le hm_norm⟩
    have hle : m ≤ m' := ⟨le_sup_left, fun y => hS'_ext y⟩
    obtain ⟨hge, _⟩ := hm hle
    exact hge (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x₀)))
  let T' : X →L[ℝ] E :=
    { toFun := fun x => m.1.2 ⟨x, htop x⟩
      map_add' := fun x y => m.1.2.map_add ⟨x, htop x⟩ ⟨y, htop y⟩
      map_smul' := fun a x => m.1.2.map_smul a ⟨x, htop x⟩
      cont := m.1.2.continuous.comp (Continuous.subtype_mk continuous_id htop) }
  have hT'_ext : ∀ y : M, T' y = T y := fun y => hm_ext y
  refine ⟨T', hT'_ext, le_antisymm ?_ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound T' (norm_nonneg T) fun x => ?_
    calc ‖T' x‖ = ‖m.1.2 ⟨x, htop x⟩‖ := rfl
      _ ≤ ‖m.1.2‖ * ‖(⟨x, htop x⟩ : m.1.1)‖ := m.1.2.le_opNorm _
      _ ≤ ‖T‖ * ‖x‖ := mul_le_mul_of_nonneg_right hm_norm (norm_nonneg x)
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg T') fun y => ?_
    rw [← hT'_ext y]
    exact T'.le_opNorm (y : X)

/-- A real normed space `E : Type u` has the norm-preserving linear extension property
(metric injectivity) if every bounded linear operator into `E` from a subspace of any
normed space `X : Type u` admits a norm-preserving extension to `X`. -/
@[nolint defsWithUnderscore]
def HasExtensionProperty (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : Subspace ℝ X) (T : M →L[ℝ] E),
    ∃ T' : X →L[ℝ] E, (∀ m : M, T' m = T m) ∧ ‖T'‖ = ‖T‖

/-- Evaluation on the closed unit ball of `StrongDual ℝ E` lies in `ℓ^∞`. -/
lemma eval_memℓp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Memℓp (fun f : Metric.closedBall (0 : StrongDual ℝ E) 1 => f.1 x) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨‖x‖, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hf : ‖f.1‖ ≤ 1 := mem_closedBall_zero_iff.mp f.2
  calc
    ‖f.1 x‖ ≤ ‖f.1‖ * ‖x‖ := f.1.le_opNorm x
    _ ≤ 1 * ‖x‖ := by gcongr
    _ = ‖x‖ := one_mul _

/-- Evaluation on the closed unit ball of `StrongDual ℝ E` is isometric into `ℓ^∞`. -/
lemma eval_norm_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖(⟨fun f : Metric.closedBall (0 : StrongDual ℝ E) 1 => f.1 x, eval_memℓp x⟩ :
      lp (fun _ : Metric.closedBall (0 : StrongDual ℝ E) 1 => ℝ) ∞)‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (norm_nonneg x) fun f => ?_
    have hf : ‖f.1‖ ≤ 1 := mem_closedBall_zero_iff.mp f.2
    calc
      ‖f.1 x‖ ≤ ‖f.1‖ * ‖x‖ := f.1.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  · by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨g, hg, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
      let f : Metric.closedBall (0 : StrongDual ℝ E) 1 := ⟨g, mem_closedBall_zero_iff.mpr hg.le⟩
      calc
        ‖x‖ = ‖g x‖ := by rw [hgx]; simp
        _ = ‖(⟨fun f : Metric.closedBall (0 : StrongDual ℝ E) 1 => f.1 x, eval_memℓp x⟩ :
              lp (fun _ : Metric.closedBall (0 : StrongDual ℝ E) 1 => ℝ) ∞) f‖ := rfl
        _ ≤ ‖(⟨fun f : Metric.closedBall (0 : StrongDual ℝ E) 1 => f.1 x, eval_memℓp x⟩ :
              lp (fun _ : Metric.closedBall (0 : StrongDual ℝ E) 1 => ℝ) ∞)‖ :=
            lp.norm_apply_le_norm ENNReal.top_ne_zero _ f

/-- The canonical linear isometric embedding of a real normed space `E` into
`ℓ^∞(B_{E*})`. -/
@[nolint defsWithUnderscore]
noncomputable def evalLinearIsometry (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗᵢ[ℝ] lp (fun _ : Metric.closedBall (0 : StrongDual ℝ E) 1 => ℝ) ∞ where
  toFun x := ⟨fun f => f.1 x, eval_memℓp x⟩
  map_add' x y := by ext f; exact map_add f.1 x y
  map_smul' c x := by ext f; exact map_smul f.1 c x
  norm_map' x := eval_norm_eq x

/-- If `E` has the norm-preserving extension property, then `E` is a norm-1 retract of
`ℓ^∞(B_{E*})`. -/
lemma exists_norm_one_retraction_lp_top_of_hasExtensionProperty {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : HasExtensionProperty E) :
    ∃ (ι : Type u) (i : E →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) ∞)
      (P : lp (fun _ : ι => ℝ) ∞ →L[ℝ] E),
      (∀ x, P (i x) = x) ∧ ‖P‖ ≤ 1 := by
  let ι := Metric.closedBall (0 : StrongDual ℝ E) 1
  let i : E →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) ∞ := evalLinearIsometry E
  let M : Subspace ℝ (lp (fun _ : ι => ℝ) ∞) := LinearMap.range i.toLinearMap
  let e : E ≃ₗ[ℝ] M := LinearEquiv.ofInjective i.toLinearMap i.injective
  have hnorm : ∀ y : M, ‖e.symm y‖ ≤ 1 * ‖y‖ := by
    intro y
    rw [one_mul, ← i.norm_map (e.symm y)]
    have hy : i (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rw [hy]
    exact le_rfl
  let T : M →L[ℝ] E := e.symm.mkContinuous 1 hnorm
  have hT_norm : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one hnorm
  obtain ⟨P, hP_ext, hP_norm⟩ := h (lp (fun _ : ι => ℝ) ∞) M T
  refine ⟨ι, i, P, ?_, ?_⟩
  · intro x
    calc P (i x) = P (e x : lp (fun _ : ι => ℝ) ∞) := rfl
      _ = T (e x) := hP_ext (e x)
      _ = e.symm (e x) := rfl
      _ = x := e.symm_apply_apply x
  · rw [hP_norm]
    exact hT_norm

/-- Nachbin's characterization of the binary intersection property: a real normed space
has `Binary-IP` if and only if it has the norm-preserving linear extension property. -/
theorem hasBinaryIP_iff_hasExtensionProperty {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasBinaryIP E ↔ HasExtensionProperty E := by
  constructor
  · intro h X _ _ M T
    exact exists_extension_of_hasBinaryIP h M T
  · intro h
    obtain ⟨ι, i, P, hPi, hP⟩ := exists_norm_one_retraction_lp_top_of_hasExtensionProperty h
    exact (hasBinaryIP_lp_top_real ι).of_norm_one_retraction i P hPi hP

/-- A real normed space `E` has `Binary-IP` if and only if it is a norm-1 retract of
`ℓ^∞(ι)` for some index type `ι`. -/
theorem hasBinaryIP_iff_exists_norm_one_retraction_lp_top {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasBinaryIP E ↔
      ∃ (ι : Type u) (i : E →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) ∞)
        (P : lp (fun _ : ι => ℝ) ∞ →L[ℝ] E),
        (∀ x, P (i x) = x) ∧ ‖P‖ ≤ 1 := by
  refine ⟨fun h => exists_norm_one_retraction_lp_top_of_hasExtensionProperty
      (hasBinaryIP_iff_hasExtensionProperty.mp h), ?_⟩
  rintro ⟨ι, i, P, hPi, hP⟩
  exact (hasBinaryIP_lp_top_real ι).of_norm_one_retraction i P hPi hP

end CompletenessAndNachbin

/-! ### Section 8: Failure of `3.2-IP` in Two-Dimensional Euclidean Space -/

section Counterexample

/-- Two-dimensional Euclidean space `ℓ²_2` fails the `3.2`-intersection property
(witnessed by three unit balls centered at the vertices of an equilateral triangle of
side length `2`). -/
theorem not_hasN2IP_three_euclidean_fin2 :
    ¬ HasN2IP (PiLp 2 (fun _ : Fin 2 => ℝ)) 3 := by
  let c : Fin 3 → PiLp 2 (fun _ : Fin 2 => ℝ) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, Real.sqrt 3]]
  let r : Fin 3 → ℝ := fun _ => 1
  have hdist_sq : ∀ (x y : PiLp 2 (fun _ : Fin 2 => ℝ)),
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [PiLp.dist_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.dist_eq]
  have hpair : PairwiseIntersectingBalls c r := by
    rw [pairwiseIntersectingBalls_iff]
    refine ⟨fun _ => by norm_num, fun i j => ?_⟩
    have hsq : dist (c i) (c j) ^ 2 ≤ 4 := by
      rw [hdist_sq]
      fin_cases i <;> fin_cases j <;> simp [c] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [dist_nonneg (x := c i) (y := c j)]
  intro h
  obtain ⟨x, hx⟩ := h c r hpair
  have h0 : dist x (c 0) ≤ 1 := by simpa [r] using Set.mem_iInter.mp hx 0
  have h1 : dist x (c 1) ≤ 1 := by simpa [r] using Set.mem_iInter.mp hx 1
  have h2 : dist x (c 2) ≤ 1 := by simpa [r] using Set.mem_iInter.mp hx 2
  have h0' : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
    have hsq : dist x (c 0) ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := c 0)]
    rw [hdist_sq] at hsq
    simpa [c] using hsq
  have h1' : (x 0 - 2) ^ 2 + (x 1) ^ 2 ≤ 1 := by
    have hsq : dist x (c 1) ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := c 1)]
    rw [hdist_sq] at hsq
    simpa [c] using hsq
  have h2' : (x 0 - 1) ^ 2 + (x 1 - Real.sqrt 3) ^ 2 ≤ 1 := by
    have hsq : dist x (c 2) ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := c 2)]
    rw [hdist_sq] at hsq
    simpa [c] using hsq
  have hx0 : x 0 = 1 := by
    have : (x 0 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
    linarith [sq_eq_zero_iff.mp this]
  have hx1 : x 1 = 0 := by
    have : (x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
    exact sq_eq_zero_iff.mp this
  rw [hx0, hx1] at h2'
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Two-dimensional Euclidean space `ℓ²_2` also fails the almost `3.2`-intersection
property (since it is finite-dimensional, hence proper). -/
lemma not_hasAlmostN2IP_three_euclidean_fin2 :
    ¬ HasAlmostN2IP (PiLp 2 (fun _ : Fin 2 => ℝ)) 3 :=
  fun h => not_hasN2IP_three_euclidean_fin2 (hasN2IP_of_hasAlmostN2IP h)

end Counterexample

end PaperLib.Analysis.Normed.L1Predual.BallIntersection
