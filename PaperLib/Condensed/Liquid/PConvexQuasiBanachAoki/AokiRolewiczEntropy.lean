module

public import PaperLib.Analysis.Convex.PConvex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.DiscreteQuotient

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# `p`-Banach Subadditivity, Aoki–Rolewicz Metrization, and Polyhedral Entropy

This module develops `p`-subadditive quasi-norm maps and `p`-norm maps (`0 < p ≤ 1`),
Aoki–Rolewicz metrization for sum- and max-type quasi-norms, sequence space embeddings
`ℓ^p ↪ ℓ^q`, `p`-convex hull identities for unit `p`-balls, polynomial-in-cardinality
covering-number entropy bounds for `ℓ^p`-balls in `ℓ^q` (`0 < p < q ≤ 1`) and their
profinite projections, and concrete sharpness witnesses, under standard Lean axioms.
-/

public section

open Filter Finset Function Set
open PaperLib.Convex
open scoped ENNReal NNReal Topology

namespace PaperLib.Condensed.NuclearLiquidAccessible

universe u v w

/-! ### Section 1: `p`-Normed & `p`-Banach Subadditivity (`0 < p ≤ 1`) -/

section PSubadditivity

/-- Predicate asserting that `N : X → ℝ` is a `p`-subadditive norm map over `𝕜` (`0 < p ≤ 1`). -/
def IsPSubadditiveNormMap (𝕜 : Type*) {X : Type*} [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (p : ℝ) (N : X → ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
    (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧ (∀ x y : X, N (x + y) ^ p ≤ N x ^ p + N y ^ p)

theorem isPSubadditiveNormMap_def (𝕜 : Type*) {X : Type*} [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (p : ℝ) (N : X → ℝ) : IsPSubadditiveNormMap 𝕜 p N = (0 < p ∧ p ≤ 1 ∧
      (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
      (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧
      (∀ x y : X, N (x + y) ^ p ≤ N x ^ p + N y ^ p)) := by rfl

@[grind =] theorem isPSubadditiveNormMap_iff (𝕜 : Type*) {X : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (p : ℝ) (N : X → ℝ) : IsPSubadditiveNormMap 𝕜 p N ↔ 0 < p ∧
      p ≤ 1 ∧ (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
      (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧
      (∀ x y : X, N (x + y) ^ p ≤ N x ^ p + N y ^ p) := by rfl

/-- Predicate asserting that `q : X → ℝ` is a `p`-norm map over `𝕜`. -/
def IsPNormMap (𝕜 : Type*) {X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : ℝ) (q : X → ℝ) : Prop :=
  q 0 = 0 ∧ (∀ x : X, q x = 0 → x = 0) ∧ (∀ x y : X, q (x + y) ≤ q x + q y) ∧
    (∀ (c : 𝕜) (x : X), q (c • x) = ‖c‖ ^ p * q x)

theorem isPNormMap_def (𝕜 : Type*) {X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : ℝ) (q : X → ℝ) : IsPNormMap 𝕜 p q = (q 0 = 0 ∧ (∀ x : X, q x = 0 → x = 0) ∧
      (∀ x y : X, q (x + y) ≤ q x + q y) ∧
      (∀ (c : 𝕜) (x : X), q (c • x) = ‖c‖ ^ p * q x)) := by rfl

@[grind =] theorem isPNormMap_iff (𝕜 : Type*) {X : Type*} [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (p : ℝ) (q : X → ℝ) : IsPNormMap 𝕜 p q ↔ q 0 = 0 ∧ (∀ x : X, q x = 0 → x = 0) ∧
      (∀ x y : X, q (x + y) ≤ q x + q y) ∧
      (∀ (c : 𝕜) (x : X), q (c • x) = ‖c‖ ^ p * q x) := by rfl

/-- Predicate asserting that `N : X → ℝ` is a `K`-quasi-norm map (`N (x + y) ≤ K * (N x + N y)`). -/
def IsQuasiNormMap (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (K : ℝ) (N : X → ℝ) : Prop :=
  1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
    (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧ (∀ x y : X, N (x + y) ≤ K * (N x + N y))

theorem isQuasiNormMap_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (K : ℝ) (N : X → ℝ) : IsQuasiNormMap 𝕜 K N = (1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧
      (∀ x : X, N x = 0 ↔ x = 0) ∧ (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧
      (∀ x y : X, N (x + y) ≤ K * (N x + N y))) := by rfl

@[grind =] theorem isQuasiNormMap_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (K : ℝ) (N : X → ℝ) : IsQuasiNormMap 𝕜 K N ↔ 1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧
      (∀ x : X, N x = 0 ↔ x = 0) ∧ (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧
      (∀ x y : X, N (x + y) ≤ K * (N x + N y)) := by rfl

/-- Predicate asserting that `N : X → ℝ` is a max-type `K`-quasi-norm map. -/
def IsMaxQuasiNormMap (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (K : ℝ) (N : X → ℝ) : Prop :=
  1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
    (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧ (∀ x y : X, N (x + y) ≤ K * max (N x) (N y))

theorem isMaxQuasiNormMap_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (K : ℝ) (N : X → ℝ) : IsMaxQuasiNormMap 𝕜 K N = (1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧
      (∀ x : X, N x = 0 ↔ x = 0) ∧ (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧
      (∀ x y : X, N (x + y) ≤ K * max (N x) (N y))) := by rfl

@[grind =] theorem isMaxQuasiNormMap_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (K : ℝ) (N : X → ℝ) : IsMaxQuasiNormMap 𝕜 K N ↔ 1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧
      (∀ x : X, N x = 0 ↔ x = 0) ∧ (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧
      (∀ x y : X, N (x + y) ≤ K * max (N x) (N y)) := by rfl

/-- Sequential quasi-completeness of `X` with respect to a functional `N : X → ℝ`. -/
def IsQuasiCompleteMap {X : Type*} [AddCommGroup X] (N : X → ℝ) : Prop :=
  ∀ u : ℕ → X, (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, N (u m - u n) < ε) →
    ∃ l : X, Tendsto (fun n ↦ N (u n - l)) atTop (𝓝 0)

theorem isQuasiCompleteMap_def {X : Type*} [AddCommGroup X] (N : X → ℝ) : IsQuasiCompleteMap N =
    (∀ u : ℕ → X, (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, N (u m - u n) < ε) →
      ∃ l : X, Tendsto (fun n ↦ N (u n - l)) atTop (𝓝 0)) := by rfl

@[grind =] theorem isQuasiCompleteMap_iff {X : Type*} [AddCommGroup X] (N : X → ℝ) :
    IsQuasiCompleteMap N ↔ ∀ u : ℕ → X,
      (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, N (u m - u n) < ε) →
        ∃ l : X, Tendsto (fun n ↦ N (u n - l)) atTop (𝓝 0) := by rfl

section Accessors
variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {p : ℝ} {N q : X → ℝ}

theorem IsPSubadditiveNormMap.pos (h : IsPSubadditiveNormMap 𝕜 p N) : 0 < p := h.1

theorem IsPSubadditiveNormMap.le_one (h : IsPSubadditiveNormMap 𝕜 p N) : p ≤ 1 := h.2.1

theorem IsPSubadditiveNormMap.nonneg (h : IsPSubadditiveNormMap 𝕜 p N) (x : X) :
    0 ≤ N x := h.2.2.1 x

theorem IsPSubadditiveNormMap.eq_zero_iff (h : IsPSubadditiveNormMap 𝕜 p N) (x : X) :
    N x = 0 ↔ x = 0 := h.2.2.2.1 x

theorem IsPSubadditiveNormMap.map_zero (h : IsPSubadditiveNormMap 𝕜 p N) : N 0 = 0 :=
  (h.eq_zero_iff 0).mpr rfl

theorem IsPSubadditiveNormMap.smul (h : IsPSubadditiveNormMap 𝕜 p N) (c : 𝕜) (x : X) :
    N (c • x) = ‖c‖ * N x := h.2.2.2.2.1 c x

theorem IsPSubadditiveNormMap.neg (h : IsPSubadditiveNormMap 𝕜 p N) (x : X) : N (-x) = N x := by
  rw [← neg_one_smul 𝕜 x, h.smul, norm_neg, norm_one, one_mul]

theorem IsPSubadditiveNormMap.add_rpow_le (h : IsPSubadditiveNormMap 𝕜 p N) (x y : X) :
    N (x + y) ^ p ≤ N x ^ p + N y ^ p := h.2.2.2.2.2 x y

theorem IsPSubadditiveNormMap.sum_rpow_le (h : IsPSubadditiveNormMap 𝕜 p N) {ι : Type*}
    (s : Finset ι) (f : ι → X) : N (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, N (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero, Real.zero_rpow h.pos.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h.add_rpow_le _ _).trans (by linarith)

theorem IsPNormMap.map_zero (h : IsPNormMap 𝕜 p q) : q 0 = 0 := h.1

theorem IsPNormMap.eq_zero_of_map_eq_zero (h : IsPNormMap 𝕜 p q) (x : X) (hx : q x = 0) :
    x = 0 := h.2.1 x hx

theorem IsPNormMap.eq_zero_iff (h : IsPNormMap 𝕜 p q) (x : X) : q x = 0 ↔ x = 0 :=
  ⟨h.eq_zero_of_map_eq_zero x, fun hx ↦ hx ▸ h.map_zero⟩

theorem IsPNormMap.add_le (h : IsPNormMap 𝕜 p q) (x y : X) : q (x + y) ≤ q x + q y := h.2.2.1 x y

theorem IsPNormMap.smul (h : IsPNormMap 𝕜 p q) (c : 𝕜) (x : X) :
    q (c • x) = ‖c‖ ^ p * q x := h.2.2.2 c x

theorem IsPNormMap.neg (h : IsPNormMap 𝕜 p q) (x : X) : q (-x) = q x := by
  rw [← neg_one_smul 𝕜 x, h.smul, norm_neg, norm_one, Real.one_rpow, one_mul]

theorem IsPNormMap.nonneg (h : IsPNormMap 𝕜 p q) (x : X) : 0 ≤ q x := by
  linarith [show 0 ≤ q x + q x by simpa [h.map_zero, h.neg] using h.add_le x (-x)]

theorem IsPNormMap.sub_comm (h : IsPNormMap 𝕜 p q) (x y : X) : q (x - y) = q (y - x) := by
  rw [← neg_sub y x, h.neg]

theorem IsPNormMap.sub_le (h : IsPNormMap 𝕜 p q) (x y : X) : q (x - y) ≤ q x + q y := by
  rw [sub_eq_add_neg]; simpa only [h.neg] using h.add_le x (-y)

theorem IsPNormMap.abs_sub_le (h : IsPNormMap 𝕜 p q) (x y : X) : |q x - q y| ≤ q (x - y) :=
  abs_sub_le_iff.mpr ⟨by have h1 := h.add_le (x - y) y; rw [sub_add_cancel] at h1; linarith,
    by have h2 := h.add_le (y - x) x; rw [sub_add_cancel, h.sub_comm] at h2; linarith⟩

theorem IsPNormMap.sum_le (h : IsPNormMap 𝕜 p q) {ι : Type*} (s : Finset ι) (f : ι → X) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h.add_le _ _).trans (by linarith)

end Accessors

section MetricAndBridges
variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {p : ℝ} {N q : X → ℝ}

/-- Metric space structure on `X` induced by a `p`-norm map `q` via `dist x y = q (x - y)`. -/
@[expose, instance_reducible]
noncomputable def pNormMetricSpace (hq : IsPNormMap 𝕜 p q) : MetricSpace X where
  dist x y := q (x - y)
  dist_self x := by simp [hq.map_zero]
  dist_comm x y := hq.sub_comm x y
  dist_triangle x y z := by rw [show x - z = (x - y) + (y - z) by abel]; exact hq.add_le _ _
  edist x y := ENNReal.ofReal (q (x - y))
  edist_dist x y := rfl
  eq_of_dist_eq_zero {x y} h := sub_eq_zero.mp (hq.eq_zero_of_map_eq_zero _ h)

@[simp] theorem pNormMetricSpace_dist (hq : IsPNormMap 𝕜 p q) (x y : X) :
    @dist X (pNormMetricSpace hq).toDist x y = q (x - y) := rfl

@[simp] theorem pNormMetricSpace_edist (hq : IsPNormMap 𝕜 p q) (x y : X) :
    @edist X (pNormMetricSpace hq).toPseudoMetricSpace.toEDist x y = ENNReal.ofReal (q (x - y)) :=
  rfl

/-- Forward conversion: `N ^ p` is a `p`-norm map when `N` is `p`-subadditive. -/
theorem IsPSubadditiveNormMap.isPNormMap_rpow (h : IsPSubadditiveNormMap 𝕜 p N) :
    IsPNormMap 𝕜 p (fun x ↦ N x ^ p) :=
  ⟨by simp [h.map_zero, Real.zero_rpow h.pos.ne'],
   fun x hx ↦ (h.eq_zero_iff x).mp ((Real.rpow_eq_zero (h.nonneg x) h.pos.ne').mp hx),
   h.add_rpow_le, fun c x ↦ by dsimp only; rw [h.smul, Real.mul_rpow (norm_nonneg c) (h.nonneg x)]⟩

/-- Converse conversion: `q ^ (1 / p)` is `p`-subadditive for a `p`-norm map (`0 < p ≤ 1`). -/
theorem IsPNormMap.isPSubadditiveNormMap_rpow_inv (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hq : IsPNormMap 𝕜 p q) : IsPSubadditiveNormMap 𝕜 p (fun x ↦ q x ^ (1 / p)) :=
  ⟨hp₀, hp₁, fun x ↦ Real.rpow_nonneg (hq.nonneg x) _,
   fun x ↦ by rw [Real.rpow_eq_zero (hq.nonneg x) (one_div_ne_zero hp₀.ne'), hq.eq_zero_iff x],
   fun c x ↦ by dsimp only; rw [hq.smul, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
     (hq.nonneg x), ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp₀.ne', Real.rpow_one],
   fun x y ↦ by simpa only [← Real.rpow_mul (hq.nonneg _), one_div_mul_cancel hp₀.ne',
     Real.rpow_one] using hq.add_le x y⟩

/-- Exact equivalence between `p`-subadditive norm maps and `p`-norm maps via `N ↦ N ^ p`. -/
theorem isPSubadditiveNormMap_iff_isPNormMap_rpow (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hnn : ∀ x : X, 0 ≤ N x) : IsPSubadditiveNormMap 𝕜 p N ↔ IsPNormMap 𝕜 p (fun x ↦ N x ^ p) :=
  ⟨fun h ↦ h.isPNormMap_rpow, fun hq ↦ by
    simpa only [← Real.rpow_mul (hnn _), mul_one_div_cancel hp₀.ne', Real.rpow_one] using
      hq.isPSubadditiveNormMap_rpow_inv hp₀ hp₁⟩

/-- Closed `p`-norm balls `{x | q x ≤ r}` for a real `p`-norm map (`0 < p ≤ 1`) are `p`-convex. -/
theorem pConvex_closedBall_of_isPNormMap {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {p : ℝ} {qR : Y → ℝ} (hq : IsPNormMap ℝ p qR) (r : ℝ) : PConvex p {y : Y | qR y ≤ r} := by
  intro x hx y hy a b ha hb hab
  have ha' : qR (a • x) ≤ a ^ p * r := by
    simpa [hq.smul, abs_of_nonneg ha] using mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg ha p)
  have hb' : qR (b • y) ≤ b ^ p * r := by
    simpa [hq.smul, abs_of_nonneg hb] using mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hb p)
  exact (hq.add_le _ _).trans ((add_le_add ha' hb').trans_eq (by rw [← add_mul, hab, one_mul]))

private lemma completeSpace_pNorm_of_bounds {c₁ c₂ : ℝ} (hp₀ : 0 < p) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hN : ∀ x : X, 0 ≤ N x) (hq : IsPNormMap 𝕜 p q)
    (hlow : ∀ x : X, c₁ * N x ^ p ≤ q x) (hupp : ∀ x : X, q x ≤ c₂ * N x ^ p)
    (hcomp : IsQuasiCompleteMap N) : @CompleteSpace X (pNormMetricSpace hq).toUniformSpace := by
  let m := pNormMetricSpace hq
  refine @Metric.complete_of_cauchySeq_tendsto X m.toPseudoMetricSpace fun u hu ↦ ?_
  obtain ⟨l, hl⟩ := hcomp u fun ε hε ↦ by
    obtain ⟨M, hM⟩ := (@Metric.cauchySeq_iff X ℕ m.toPseudoMetricSpace _ _ u).mp hu
      (c₁ * ε ^ p) (mul_pos hc₁ (Real.rpow_pos_of_pos hε p))
    exact ⟨M, fun m₁ hm₁ n₁ hn₁ ↦ (Real.rpow_lt_rpow_iff (hN _) hε.le hp₀).mp
      (lt_of_mul_lt_mul_left ((hlow _).trans_lt (hM m₁ hm₁ n₁ hn₁)) hc₁.le)⟩
  refine ⟨l, (@Metric.tendsto_atTop X ℕ m.toPseudoMetricSpace).mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hl ((ε / c₂) ^ (1 / p))
    (Real.rpow_pos_of_pos (div_pos hε hc₂) _)
  refine ⟨M, fun n hn ↦ (hupp _).trans_lt ?_⟩
  have hlt : N (u n - l) < (ε / c₂) ^ (1 / p) := by
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (hN _)] using hM n hn
  have hr := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hN _) hlt hp₀) hc₂
  rwa [← Real.rpow_mul (div_pos hε hc₂).le, one_div_mul_cancel hp₀.ne', Real.rpow_one,
    mul_div_cancel₀ ε hc₂.ne'] at hr

/-- Completeness transfer from `IsQuasiCompleteMap N` to `pNormMetricSpace hq`. -/
theorem completeSpace_pNormMetricSpace_of_isQuasiCompleteMap (hp₀ : 0 < p)
    (hN : IsPSubadditiveNormMap 𝕜 p N) (hq : IsPNormMap 𝕜 p q)
    (hpow : ∀ x : X, q x = N x ^ p) (hcomp : IsQuasiCompleteMap N) :
    @CompleteSpace X (pNormMetricSpace hq).toUniformSpace :=
  completeSpace_pNorm_of_bounds hp₀ zero_lt_one zero_lt_one hN.nonneg hq
    (fun x ↦ by rw [one_mul, hpow]) (fun x ↦ by rw [one_mul, hpow]) hcomp

/-- Conversely, completeness of `pNormMetricSpace hq` implies sequential quasi-completeness. -/
theorem isQuasiCompleteMap_of_completeSpace (hp₀ : 0 < p) (hq : IsPNormMap 𝕜 p q)
    (hcomp : @CompleteSpace X (pNormMetricSpace hq).toUniformSpace) :
    IsQuasiCompleteMap (fun x ↦ q x ^ (1 / p)) := by
  let m := pNormMetricSpace hq
  let _ : UniformSpace X := m.toUniformSpace; let _ : CompleteSpace X := hcomp
  intro u hu
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    ((@Metric.cauchySeq_iff X ℕ m.toPseudoMetricSpace _ _ u).mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := hu (ε ^ (1 / p)) (Real.rpow_pos_of_pos hε (1 / p))
      exact ⟨M, fun m₁ hm₁ n₁ hn₁ ↦ by simpa only [m, pNormMetricSpace_dist] using
        (Real.rpow_lt_rpow_iff (hq.nonneg _) hε.le (one_div_pos.mpr hp₀)).mp (hM m₁ hm₁ n₁ hn₁)⟩)
  refine ⟨l, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := (@Metric.tendsto_atTop X ℕ m.toPseudoMetricSpace).mp hl (ε ^ p)
    (Real.rpow_pos_of_pos hε p)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hr := Real.rpow_lt_rpow (hq.nonneg _) (hM n hn) (one_div_pos.mpr hp₀)
  rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp₀.ne', Real.rpow_one] at hr
  simpa [Real.dist_0_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hq.nonneg _) _)] using hr

end MetricAndBridges

section RCLikeBridges
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] {p : ℝ} {N : X → ℝ}
private lemma add_rpow_one_div_le_two_rpow_mul_add {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a ^ p + b ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p - 1) * (a + b) := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left
    ((Real.concaveOn_rpow hp₀.le hp₁).2 ha hb hh hh (by norm_num)) zero_le_two
  simp only [smul_eq_mul] at h2
  rw [show 2 * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = a ^ p + b ^ p by ring,
    show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring, Real.div_rpow (add_nonneg ha hb) zero_le_two,
    show (2 : ℝ) * ((a + b) ^ p / (2 : ℝ) ^ p) = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ p * (a + b) ^ p by
      rw [Real.rpow_one]; ring, ← Real.rpow_sub two_pos] at h2
  have hpow := Real.rpow_le_rpow (by positivity) h2 (one_div_pos.mpr hp₀).le
  rwa [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (add_nonneg ha hb) _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (add_nonneg ha hb), mul_one_div_cancel hp₀.ne',
    Real.rpow_one, show (1 - p) * (1 / p) = 1 / p - 1 by field_simp [hp₀.ne']] at hpow

/-- Every `p`-subadditive norm map (`0 < p ≤ 1`) over `ℝ` or `ℂ` is a `2 ^ (1 / p - 1)`-quasi-norm
map. -/
theorem IsPSubadditiveNormMap.isQuasiNormMap (h : IsPSubadditiveNormMap 𝕜 p N) :
    IsQuasiNormMap 𝕜 ((2 : ℝ) ^ (1 / p - 1)) N := by
  refine ⟨Real.one_le_rpow one_le_two (sub_nonneg.mpr ((one_le_div h.pos).mpr h.le_one)),
    h.nonneg, h.eq_zero_iff, h.smul, fun x y ↦ ?_⟩
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (h.nonneg _) p)
    (h.add_rpow_le x y) (one_div_pos.mpr h.pos).le
  rw [← Real.rpow_mul (h.nonneg _), mul_one_div_cancel h.pos.ne', Real.rpow_one] at hr
  exact hr.trans (add_rpow_one_div_le_two_rpow_mul_add h.pos h.le_one (h.nonneg x) (h.nonneg y))

/-- **Bundle 1 (`p`-norm / `p`-Banach subadditivity for `0 < p ≤ 1`)**. -/
theorem pNormQuasiBanach_subadditive_zeroLtPLeOne {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∀ {N : X → ℝ}, (∀ x : X, 0 ≤ N x) →
      (IsPSubadditiveNormMap 𝕜 p N ↔ IsPNormMap 𝕜 p (fun x ↦ N x ^ p))) ∧
    (∀ {q : X → ℝ}, IsPNormMap 𝕜 p q → IsPSubadditiveNormMap 𝕜 p (fun x ↦ q x ^ (1 / p))) ∧
    (∀ {N : X → ℝ}, IsPSubadditiveNormMap 𝕜 p N → IsQuasiNormMap 𝕜 ((2 : ℝ) ^ (1 / p - 1)) N) ∧
    (∀ {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {qR : Y → ℝ},
      IsPNormMap ℝ p qR → ∀ r : ℝ, PConvex p {y : Y | qR y ≤ r}) ∧
    (∀ {N : X → ℝ}, IsPSubadditiveNormMap 𝕜 p N → ∀ (hq : IsPNormMap 𝕜 p (fun x ↦ N x ^ p)),
      IsQuasiCompleteMap N ↔ @CompleteSpace X (pNormMetricSpace hq).toUniformSpace) :=
  ⟨fun hnn ↦ isPSubadditiveNormMap_iff_isPNormMap_rpow hp₀ hp₁ hnn,
   fun hq ↦ hq.isPSubadditiveNormMap_rpow_inv hp₀ hp₁, fun hN ↦ hN.isQuasiNormMap,
   fun hqR r ↦ pConvex_closedBall_of_isPNormMap hqR r, fun {N} hN hq ↦
     ⟨completeSpace_pNormMetricSpace_of_isQuasiCompleteMap hp₀ hN hq (fun _ ↦ rfl),
      fun hcomp ↦ by simpa only [← Real.rpow_mul (hN.nonneg _), mul_one_div_cancel hp₀.ne',
        Real.rpow_one] using isQuasiCompleteMap_of_completeSpace hp₀ hq hcomp⟩⟩

end RCLikeBridges

end PSubadditivity

/-! ### Section 2: Aoki–Rolewicz Metrization (Sum-Type and Max-Type) -/

section AokiRolewicz

section QuasiNormAccessors
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] {K : ℝ} {N : X → ℝ}

theorem IsQuasiNormMap.one_le (h : IsQuasiNormMap 𝕜 K N) : 1 ≤ K := h.1

theorem IsQuasiNormMap.pos (h : IsQuasiNormMap 𝕜 K N) : 0 < K := lt_of_lt_of_le zero_lt_one h.1

theorem IsQuasiNormMap.nonneg (h : IsQuasiNormMap 𝕜 K N) (x : X) : 0 ≤ N x := h.2.1 x

theorem IsQuasiNormMap.eq_zero_iff (h : IsQuasiNormMap 𝕜 K N) (x : X) : N x = 0 ↔ x = 0 := h.2.2.1 x

theorem IsQuasiNormMap.map_zero (h : IsQuasiNormMap 𝕜 K N) : N 0 = 0 := (h.eq_zero_iff 0).mpr rfl

theorem IsQuasiNormMap.smul (h : IsQuasiNormMap 𝕜 K N) (c : 𝕜) (x : X) :
    N (c • x) = ‖c‖ * N x := h.2.2.2.1 c x

theorem IsQuasiNormMap.neg (h : IsQuasiNormMap 𝕜 K N) (x : X) : N (-x) = N x := by
  rw [← neg_one_smul 𝕜 x, h.smul, norm_neg, norm_one, one_mul]

theorem IsQuasiNormMap.add_le (h : IsQuasiNormMap 𝕜 K N) (x y : X) :
    N (x + y) ≤ K * (N x + N y) := h.2.2.2.2 x y

theorem IsMaxQuasiNormMap.one_le (h : IsMaxQuasiNormMap 𝕜 K N) : 1 ≤ K := h.1

theorem IsMaxQuasiNormMap.pos (h : IsMaxQuasiNormMap 𝕜 K N) : 0 < K := one_pos.trans_le h.1

theorem IsMaxQuasiNormMap.nonneg (h : IsMaxQuasiNormMap 𝕜 K N) (x : X) : 0 ≤ N x := h.2.1 x

theorem IsMaxQuasiNormMap.eq_zero_iff (h : IsMaxQuasiNormMap 𝕜 K N) (x : X) :
    N x = 0 ↔ x = 0 := h.2.2.1 x

theorem IsMaxQuasiNormMap.map_zero (h : IsMaxQuasiNormMap 𝕜 K N) : N 0 = 0 :=
  (h.eq_zero_iff 0).mpr rfl

theorem IsMaxQuasiNormMap.smul (h : IsMaxQuasiNormMap 𝕜 K N) (c : 𝕜) (x : X) :
    N (c • x) = ‖c‖ * N x := h.2.2.2.1 c x

theorem IsMaxQuasiNormMap.neg (h : IsMaxQuasiNormMap 𝕜 K N) (x : X) : N (-x) = N x := by
  rw [← neg_one_smul 𝕜 x, h.smul, norm_neg, norm_one, one_mul]

theorem IsMaxQuasiNormMap.add_le (h : IsMaxQuasiNormMap 𝕜 K N) (x y : X) :
    N (x + y) ≤ K * max (N x) (N y) := h.2.2.2.2 x y

/-- Every max-type `K`-quasi-norm map is a sum-type `K`-quasi-norm map. -/
theorem IsMaxQuasiNormMap.isQuasiNormMap (h : IsMaxQuasiNormMap 𝕜 K N) : IsQuasiNormMap 𝕜 K N :=
  ⟨h.one_le, h.nonneg, h.eq_zero_iff, h.smul, fun x y ↦ (h.add_le x y).trans <|
    mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (h.nonneg y))
      (le_add_of_nonneg_left (h.nonneg x))) h.pos.le⟩

/-- Every sum-type `K`-quasi-norm map is a max-type `(2 * K)`-quasi-norm map. -/
theorem IsQuasiNormMap.isMaxQuasiNormMap (h : IsQuasiNormMap 𝕜 K N) :
    IsMaxQuasiNormMap 𝕜 (2 * K) N :=
  ⟨by linarith [h.one_le], h.nonneg, h.eq_zero_iff, h.smul, fun x y ↦ by
    have hsum : N x + N y ≤ 2 * max (N x) (N y) := by
      linarith [le_max_left (N x) (N y), le_max_right (N x) (N y)]
    exact (h.add_le x y).trans ((mul_le_mul_of_nonneg_left hsum h.pos.le).trans_eq (by ring))⟩

end QuasiNormAccessors

/-- Sum-type Aoki–Rolewicz exponent `p = log 2 / log (2 * K)`, satisfying `(2 * K) ^ p = 2`. -/
noncomputable def aokiSumExponent (K : ℝ) : ℝ := Real.log 2 / Real.log (2 * K)

theorem aokiSumExponent_def (K : ℝ) : aokiSumExponent K = Real.log 2 / Real.log (2 * K) := by rfl

@[simp] theorem aokiSumExponent_one : aokiSumExponent 1 = 1 := by
  rw [aokiSumExponent_def, mul_one, div_self (Real.log_pos one_lt_two).ne']

theorem aokiSumExponent_pos {K : ℝ} (hK : 1 ≤ K) : 0 < aokiSumExponent K :=
  div_pos (Real.log_pos one_lt_two) (Real.log_pos (by linarith))

theorem aokiSumExponent_le_one {K : ℝ} (hK : 1 ≤ K) : aokiSumExponent K ≤ 1 :=
  (div_le_one (Real.log_pos (by linarith))).mpr (Real.log_le_log zero_lt_two (by linarith))

theorem two_mul_rpow_aokiSumExponent {K : ℝ} (hK : 1 ≤ K) : (2 * K) ^ aokiSumExponent K = 2 := by
  rw [aokiSumExponent_def, Real.rpow_def_of_pos (by linarith),
    mul_div_cancel₀ _ (Real.log_pos (by linarith)).ne', Real.exp_log zero_lt_two]

/-- Sharp max-type Aoki–Rolewicz exponent `1` for `K ≤ 2` and `log 2 / log K` for `K > 2`. -/
noncomputable def aokiMaxExponent (K : ℝ) : ℝ := if K ≤ 2 then 1 else Real.log 2 / Real.log K

theorem aokiMaxExponent_def (K : ℝ) :
    aokiMaxExponent K = if K ≤ 2 then 1 else Real.log 2 / Real.log K := by rfl

@[simp] theorem aokiMaxExponent_one : aokiMaxExponent 1 = 1 := by simp [aokiMaxExponent_def]

@[simp] theorem aokiMaxExponent_two : aokiMaxExponent 2 = 1 := by simp [aokiMaxExponent_def]

theorem aokiMaxExponent_pos (K : ℝ) : 0 < aokiMaxExponent K := by
  rw [aokiMaxExponent_def]; split_ifs with h
  exacts [zero_lt_one, div_pos (Real.log_pos one_lt_two) (Real.log_pos (by linarith))]

theorem aokiMaxExponent_le_one (K : ℝ) : aokiMaxExponent K ≤ 1 := by
  rw [aokiMaxExponent_def]; split_ifs with h
  exacts [le_rfl, (div_le_one (Real.log_pos (by linarith))).mpr
    (Real.log_le_log zero_lt_two (by linarith))]

theorem rpow_aokiMaxExponent_eq {K : ℝ} (hK : 2 ≤ K) : K ^ aokiMaxExponent K = 2 := by
  rw [aokiMaxExponent_def]; split_ifs with h
  · rw [Real.rpow_one]; exact le_antisymm h hK
  · rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos (by linarith)).ne',
      Real.exp_log zero_lt_two]

theorem rpow_aokiMaxExponent_le (K : ℝ) : K ^ aokiMaxExponent K ≤ 2 := by
  by_cases h2 : 2 ≤ K
  · exact (rpow_aokiMaxExponent_eq h2).le
  · rw [aokiMaxExponent_def, ite_eq_left_iff.mpr fun hn ↦ absurd (le_of_not_ge h2) hn,
      Real.rpow_one]; linarith

theorem aokiMaxExponent_two_mul {K : ℝ} (hK : 1 ≤ K) :
    aokiMaxExponent (2 * K) = aokiSumExponent K := by
  rcases eq_or_lt_of_le hK with rfl | h1lt
  · simp
  · rw [aokiMaxExponent_def, ite_eq_right_iff.mpr (fun hn ↦ by linarith), aokiSumExponent_def]

/-- Aoki–Rolewicz infimum `p`-renorming: `inf { ∑_{u ∈ l} N(u)^p | l : List X, l.sum = x }`. -/
noncomputable def pNormInfimumRenorm {X : Type*} [AddCommMonoid X] (N : X → ℝ) (p : ℝ)
    (x : X) : ℝ :=
  sInf {r : ℝ | ∃ l : List X, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}

theorem pNormInfimumRenorm_def {X : Type*} [AddCommMonoid X] (N : X → ℝ) (p : ℝ) :
    pNormInfimumRenorm N p = fun x ↦
      sInf {r : ℝ | ∃ l : List X, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum} := by rfl

@[simp, grind =] theorem pNormInfimumRenorm_apply {X : Type*} [AddCommMonoid X] (N : X → ℝ)
    (p : ℝ) (x : X) : pNormInfimumRenorm N p x =
      sInf {r : ℝ | ∃ l : List X, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum} := by rfl

section FrinkAndRenorm
private noncomputable def arFrinkSum {X : Type*} (g : X → ℝ) (n : ℕ) (a : ℕ → X) : ℝ :=
  if n ≤ 1 then ∑ i ∈ Finset.range n, g (a i)
  else 2 * ∑ i ∈ Finset.range n, g (a i) - g (a 0) - g (a (n - 1))

private lemma sum_ge_first_add_last {X : Type*} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    {n : ℕ} (hn : 2 ≤ n) (a : ℕ → X) :
    g (a 0) + g (a (n - 1)) ≤ ∑ i ∈ Finset.range n, g (a i) := by
  have hsub : ({0, n - 1} : Finset ℕ) ⊆ Finset.range n := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp; omega
  simpa [Finset.sum_pair (by omega : (0 : ℕ) ≠ n - 1)] using
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hg0 (a i)

private lemma arFrinkSum_nonneg {X : Type*} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x) (n : ℕ) (a : ℕ → X) :
    0 ≤ arFrinkSum g n a := by
  dsimp [arFrinkSum]; split_ifs with h
  exacts [Finset.sum_nonneg fun i _ ↦ hg0 _,
    by linarith [sum_ge_first_add_last hg0 (by omega : 2 ≤ n) a, hg0 (a 0), hg0 (a (n - 1))]]

private lemma arFrinkSum_one_add_shift_le {X : Type*} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    {n : ℕ} (hn : 2 ≤ n) (a : ℕ → X) :
    g (a 0) + arFrinkSum g (n - 1) (fun i ↦ a (1 + i)) ≤ arFrinkSum g n a := by
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
  · simp [arFrinkSum, Finset.sum_range_succ]; linarith
  · have hsum : ∑ i ∈ Finset.range n, g (a i) =
        g (a 0) + ∑ i ∈ Finset.range (n - 1), g (a (1 + i)) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ', add_comm]
      exact congrArg (g (a 0) + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [add_comm])
    dsimp [arFrinkSum]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      hsum, show 1 + (n - 1 - 1) = n - 1 by omega]; linarith [hg0 (a 1)]

private lemma arFrink_sum_le {X : Type*} [AddCommMonoid X] {g : X → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hmax : ∀ x y, g (x + y) ≤ 2 * max (g x) (g y)) :
    ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ → X, g (∑ i ∈ Finset.range n, a i) ≤ 2 * arFrinkSum g n a := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro hn a
    by_cases hn1 : n = 1
    · subst hn1; simp [arFrinkSum]; linarith [hg0 (a 0)]
    by_cases hn2 : n = 2
    · subst hn2; simp [arFrinkSum, Finset.sum_range_succ]; linarith [hmax (a 0) (a 1),
        max_le (le_add_of_nonneg_right (hg0 (a 1))) (le_add_of_nonneg_left (hg0 (a 0)))]
    let A := arFrinkSum g n a
    have hL1 : g (a 0) ≤ A := by
      linarith [arFrinkSum_one_add_shift_le hg0 (by omega : 2 ≤ n) a,
        arFrinkSum_nonneg hg0 (n - 1) (fun i ↦ a (1 + i))]
    have hRn1 : g (a (n - 1)) ≤ A := by
      dsimp [A, arFrinkSum]; rw [ite_eq_right_iff.mpr (by omega)]
      linarith [sum_ge_first_add_last hg0 (by omega : 2 ≤ n) a, hg0 (a 0), hg0 (a (n - 1))]
    by_cases hc1 : A / 2 < g (a 0)
    · have hR1 : arFrinkSum g (n - 1) (fun i ↦ a (1 + i)) ≤ A / 2 := by
        linarith [arFrinkSum_one_add_shift_le hg0 (by omega : 2 ≤ n) a]
      have hIH : g (∑ i ∈ Finset.range (n - 1), a (1 + i)) ≤ A :=
        (ih (n - 1) (by omega) (by omega) (fun i ↦ a (1 + i))).trans (by linarith)
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ', add_comm]
      rw [show (∑ x ∈ Finset.range (n - 1), a (x + 1)) = ∑ i ∈ Finset.range (n - 1), a (1 + i) from
        Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]]
      exact (hmax _ _).trans (mul_le_mul_of_nonneg_left (max_le hL1 hIH) zero_le_two)
    by_cases hc2 : arFrinkSum g (n - 1) a ≤ A / 2
    · have hIH : g (∑ i ∈ Finset.range (n - 1), a i) ≤ A :=
        (ih (n - 1) (by omega) (by omega) a).trans (by linarith)
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
      exact (hmax _ _).trans (mul_le_mul_of_nonneg_left (max_le hIH hRn1) zero_le_two)
    push Not at hc1 hc2; classical
    have hQ : ∃ j, A / 2 < arFrinkSum g j a := ⟨n - 1, hc2⟩
    let j₀ := Nat.find hQ; have hj₀_gt : A / 2 < arFrinkSum g j₀ a := Nat.find_spec hQ
    have hj₀_le : j₀ ≤ n - 1 := Nat.find_min' hQ hc2
    have hj₀_ge2 : 2 ≤ j₀ := by
      by_contra hlt; rcases (by omega : j₀ = 0 ∨ j₀ = 1) with h | h <;>
        (rw [h] at hj₀_gt; simp [arFrinkSum] at hj₀_gt; linarith [arFrinkSum_nonneg hg0 n a])
    let m := j₀ - 1; have hLm := not_lt.mp (Nat.find_min hQ (by omega : m < j₀))
    have hsplit : arFrinkSum g (m + 1) a + arFrinkSum g (n - m) (fun i ↦ a (m + i)) = A := by
      dsimp [A, arFrinkSum]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), Finset.sum_range_succ]
      conv_rhs => rw [show n = m + (n - m) by omega, Finset.sum_range_add]
      rw [show m + (n - m - 1) = n - 1 by omega, show m + (n - m) - 1 = n - 1 by omega]; ring
    have hLm1 : A / 2 < arFrinkSum g (m + 1) a := by rwa [show m + 1 = j₀ by omega]
    have hL : g (∑ i ∈ Finset.range m, a i) ≤ A :=
      (ih m (by omega) (by omega) a).trans (by linarith)
    have hR : g (∑ i ∈ Finset.range (n - m), a (m + i)) ≤ A :=
      (ih (n - m) (by omega) (by omega) (fun i ↦ a (m + i))).trans (by linarith)
    conv_lhs => rw [show n = m + (n - m) by omega, Finset.sum_range_add]
    exact (hmax _ _).trans (mul_le_mul_of_nonneg_left (max_le hL hR) zero_le_two)

private lemma list_sum_eq_sum_range {M : Type*} [AddCommMonoid M] (l : List M) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with | nil => simp | cons hd tl ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih, add_comm]

private lemma list_sum_rpow_le_four_mul_maxAoki {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {K : ℝ} {N : X → ℝ} (hN : IsMaxQuasiNormMap 𝕜 K N) (l : List X) :
    N l.sum ^ aokiMaxExponent K ≤ 4 * (l.map (fun u ↦ N u ^ aokiMaxExponent K)).sum := by
  set p := aokiMaxExponent K; have hp₀ := aokiMaxExponent_pos K
  let g : X → ℝ := fun u ↦ N u ^ p; have hg0 (x) : 0 ≤ g x := Real.rpow_nonneg (hN.nonneg x) p
  have hmax (x y : X) : g (x + y) ≤ 2 * max (g x) (g y) := by
    have hmx := (hN.nonneg x).trans (le_max_left _ (N y))
    have h1 := ((Real.rpow_le_rpow (hN.nonneg _) (hN.add_le x y) hp₀.le).trans_eq
      (Real.mul_rpow hN.pos.le hmx)).trans
      (mul_le_mul_of_nonneg_right (rpow_aokiMaxExponent_le K) (Real.rpow_nonneg hmx p))
    refine h1.trans_eq (congrArg (2 * ·) ?_)
    rcases le_total (N x) (N y) with hle | hle
    · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow (hN.nonneg x) hle hp₀.le)]
    · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow (hN.nonneg y) hle hp₀.le)]
  cases l with
  | nil => change N 0 ^ p ≤ 4 * 0; rw [hN.map_zero, Real.zero_rpow hp₀.ne', mul_zero]
  | cons hd tl =>
    let l' := hd :: tl
    have h1 := arFrink_sum_le hg0 hmax l'.length (Nat.succ_pos _) (fun i ↦ l'.getD i 0)
    have h2 : arFrinkSum g l'.length (fun i ↦ l'.getD i 0) ≤
        2 * ∑ i ∈ Finset.range l'.length, g (l'.getD i 0) := by
      dsimp [arFrinkSum]; split_ifs <;> linarith [hg0 (l'.getD 0 0),
        hg0 (l'.getD (l'.length - 1) 0),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.range l'.length) ↦ hg0 (l'.getD i 0)]
    have hmap : (l'.map g).sum = ∑ i ∈ Finset.range l'.length, g (l'.getD i 0) := by
      rw [list_sum_eq_sum_range, List.length_map]; exact Finset.sum_congr rfl fun i hi ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Finset.mem_range.mp hi)]
    rw [← list_sum_eq_sum_range l'] at h1; change g l'.sum ≤ 4 * (l'.map g).sum
    rw [hmap]; linarith

private def pRenormSet {X : Type*} [AddCommMonoid X] (N : X → ℝ) (p : ℝ) (x : X) : Set ℝ :=
  {r : ℝ | ∃ l : List X, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}

private lemma pRenormSet_bddBelow_maxAoki {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {K : ℝ} {N : X → ℝ} (hN : IsMaxQuasiNormMap 𝕜 K N) (x : X) :
    BddBelow (pRenormSet N (aokiMaxExponent K) x) :=
  ⟨4⁻¹ * N x ^ aokiMaxExponent K, fun _ ⟨l, hl, hr⟩ ↦ by
    rw [hr, ← hl]; linarith [list_sum_rpow_le_four_mul_maxAoki hN l]⟩

private lemma list_map_smul_sum {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    (c : 𝕜) (l : List X) : (l.map (c • ·)).sum = c • l.sum := by
  induction l with | nil => simp | cons a t ih => simp [smul_add, ih]

section MaxAokiTheorems
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] {K : ℝ} {N : X → ℝ}

/-- Upper comparison for `pNormInfimumRenorm` under `IsMaxQuasiNormMap`: `q x ≤ N x ^ p`. -/
theorem IsMaxQuasiNormMap.pNormInfimumRenorm_le (hN : IsMaxQuasiNormMap 𝕜 K N) (x : X) :
    pNormInfimumRenorm N (aokiMaxExponent K) x ≤ N x ^ aokiMaxExponent K :=
  (pNormInfimumRenorm_apply N _ x).symm ▸
    csInf_le (pRenormSet_bddBelow_maxAoki hN x) ⟨[x], by simp, by simp⟩

/-- Lower comparison for `pNormInfimumRenorm` under `IsMaxQuasiNormMap`: `4⁻¹ * N x ^ p ≤ q x`. -/
theorem IsMaxQuasiNormMap.le_pNormInfimumRenorm (hN : IsMaxQuasiNormMap 𝕜 K N) (x : X) :
    4⁻¹ * N x ^ aokiMaxExponent K ≤ pNormInfimumRenorm N (aokiMaxExponent K) x :=
  (pNormInfimumRenorm_apply N _ x).symm ▸
    le_csInf (⟨N x ^ aokiMaxExponent K, [x], by simp, by simp⟩ :
        (pRenormSet N (aokiMaxExponent K) x).Nonempty)
      fun _ ⟨l, hl, hr⟩ ↦ by rw [hr, ← hl]; linarith [list_sum_rpow_le_four_mul_maxAoki hN l]

/-- Root bi-Lipschitz equivalence for `pNormInfimumRenorm` under `IsMaxQuasiNormMap`. -/
theorem IsMaxQuasiNormMap.pNormInfimumRenorm_rpow_inv_equiv (hN : IsMaxQuasiNormMap 𝕜 K N)
    (x : X) :
    (4 : ℝ) ^ (-(1 / aokiMaxExponent K)) * N x ≤
        pNormInfimumRenorm N (aokiMaxExponent K) x ^ (1 / aokiMaxExponent K) ∧
      pNormInfimumRenorm N (aokiMaxExponent K) x ^ (1 / aokiMaxExponent K) ≤ N x := by
  set p := aokiMaxExponent K; have hp₀ := aokiMaxExponent_pos K
  have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) (Real.rpow_nonneg (hN.nonneg x) p)
  have h1 := Real.rpow_le_rpow hnn (hN.le_pNormInfimumRenorm x) (one_div_pos.mpr hp₀).le
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hN.nonneg x) p),
    ← Real.rpow_mul (hN.nonneg x), mul_one_div_cancel hp₀.ne', Real.rpow_one,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at h1
  refine ⟨h1, ?_⟩
  simpa only [← Real.rpow_mul (hN.nonneg x), mul_one_div_cancel hp₀.ne', Real.rpow_one] using
    Real.rpow_le_rpow (hnn.trans (hN.le_pNormInfimumRenorm x)) (hN.pNormInfimumRenorm_le x)
      (one_div_pos.mpr hp₀).le

/-- **Sharp Aoki–Rolewicz `p`-norm metrization** for max-type `K`-quasi-norms. -/
theorem IsMaxQuasiNormMap.isPNormMap_pNormInfimumRenorm (hN : IsMaxQuasiNormMap 𝕜 K N) :
    IsPNormMap 𝕜 (aokiMaxExponent K) (pNormInfimumRenorm N (aokiMaxExponent K)) := by
  set p := aokiMaxExponent K; have hp₀ := aokiMaxExponent_pos K
  have hzero : pNormInfimumRenorm N p 0 = 0 := le_antisymm
    (by simpa [hN.map_zero, Real.zero_rpow hp₀.ne'] using hN.pNormInfimumRenorm_le 0)
    ((mul_nonneg (by norm_num) (Real.rpow_nonneg (hN.nonneg 0) p)).trans
      (hN.le_pNormInfimumRenorm 0))
  refine ⟨hzero, fun x hx ↦ ?_, fun x y ↦ ?_, fun c x ↦ ?_⟩
  · have hlow := hN.le_pNormInfimumRenorm x; rw [hx] at hlow
    exact (hN.eq_zero_iff x).mp ((Real.rpow_eq_zero (hN.nonneg x) hp₀.ne').mp
      (le_antisymm (by linarith) (Real.rpow_nonneg (hN.nonneg x) p)))
  · rw [pNormInfimumRenorm_apply, pNormInfimumRenorm_apply, pNormInfimumRenorm_apply]
    change sInf (pRenormSet N p (x + y)) ≤ sInf (pRenormSet N p x) + sInf (pRenormSet N p y)
    have hcat : ∀ r₁ ∈ pRenormSet N p x, ∀ r₂ ∈ pRenormSet N p y,
        sInf (pRenormSet N p (x + y)) ≤ r₁ + r₂ := fun r₁ ⟨l₁, hl₁, hr₁⟩ r₂ ⟨l₂, hl₂, hr₂⟩ ↦
      hr₁ ▸ hr₂ ▸ csInf_le (pRenormSet_bddBelow_maxAoki hN (x + y))
        ⟨l₁ ++ l₂, by rw [List.sum_append, hl₁, hl₂], by rw [List.map_append, List.sum_append]⟩
    have hx_le : sInf (pRenormSet N p (x + y)) - sInf (pRenormSet N p y) ≤
        sInf (pRenormSet N p x) :=
      le_csInf (⟨N x ^ p, [x], by simp, by simp⟩ : (pRenormSet N p x).Nonempty) fun r₁ hr₁ ↦ by
        have hxy : sInf (pRenormSet N p (x + y)) - r₁ ≤ sInf (pRenormSet N p y) :=
          le_csInf (⟨N y ^ p, [y], by simp, by simp⟩ : (pRenormSet N p y).Nonempty)
            fun r₂ hr₂ ↦ by linarith [hcat r₁ hr₁ r₂ hr₂]
        linarith
    linarith
  · by_cases hc : c = 0
    · subst hc; rw [zero_smul, norm_zero, Real.zero_rpow hp₀.ne', zero_mul, hzero]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hscale (d : 𝕜) (l : List X) : ((l.map (d • ·)).map (fun u ↦ N u ^ p)).sum =
          ‖d‖ ^ p * (l.map (fun u ↦ N u ^ p)).sum := by
        induction l with | nil => simp | cons u t ih =>
          simp only [List.map_cons, List.sum_cons, hN.smul,
            Real.mul_rpow (norm_nonneg d) (hN.nonneg u), ih, mul_add]
      have hset : pRenormSet N p (c • x) = (fun r ↦ ‖c‖ ^ p * r) '' pRenormSet N p x := by
        ext s; refine ⟨fun ⟨l, hl, hrl⟩ ↦ ⟨_, ⟨l.map (c⁻¹ • ·),
          by rw [list_map_smul_sum, hl, inv_smul_smul₀ hc], rfl⟩, ?_⟩,
          fun ⟨r, ⟨l, hl, hrl⟩, hrs⟩ ↦ ⟨l.map (c • ·), by rw [list_map_smul_sum, hl], ?_⟩⟩
        · dsimp only; rw [hscale, norm_inv, Real.inv_rpow hc_pos.le, ← hrl, ← mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hc_pos p).ne', one_mul]
        · rw [← hrs, hrl, hscale]
      change sInf (pRenormSet N p (c • x)) = ‖c‖ ^ p * sInf (pRenormSet N p x); rw [hset]
      exact (Monotone.map_csInf_of_continuousAt (continuous_const.mul continuous_id).continuousAt
        (fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hc_pos.le p))
        (⟨N x ^ p, [x], by simp, by simp⟩ : (pRenormSet N p x).Nonempty)
        (pRenormSet_bddBelow_maxAoki hN x)).symm

/-- Completeness transfer for `pNormInfimumRenorm` under `IsMaxQuasiNormMap`. -/
theorem IsMaxQuasiNormMap.completeSpace_pNormInfimumRenorm (hN : IsMaxQuasiNormMap 𝕜 K N)
    (hcomp : IsQuasiCompleteMap N) :
    @CompleteSpace X (pNormMetricSpace hN.isPNormMap_pNormInfimumRenorm).toUniformSpace :=
  completeSpace_pNorm_of_bounds (aokiMaxExponent_pos K) (by norm_num) zero_lt_one hN.nonneg
    hN.isPNormMap_pNormInfimumRenorm hN.le_pNormInfimumRenorm
    (fun x ↦ by rw [one_mul]; exact hN.pNormInfimumRenorm_le x) hcomp

end MaxAokiTheorems

private lemma completeSpace_pNormMetricSpace_eq {𝕜 X : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] {p₁ p₂ : ℝ} (hp : p₁ = p₂) {q₁ q₂ : X → ℝ} (hq : q₁ = q₂)
    (h₁ : IsPNormMap 𝕜 p₁ q₁) (h₂ : IsPNormMap 𝕜 p₂ q₂)
    (hc : @CompleteSpace X (pNormMetricSpace h₁).toUniformSpace) :
    @CompleteSpace X (pNormMetricSpace h₂).toUniformSpace := by subst hp; subst hq; exact hc

section SumAokiTheorems
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] {K : ℝ} {N : X → ℝ}
theorem IsQuasiNormMap.pNormInfimumRenorm_le (hN : IsQuasiNormMap 𝕜 K N) (x : X) :
    pNormInfimumRenorm N (aokiSumExponent K) x ≤ N x ^ aokiSumExponent K :=
  aokiMaxExponent_two_mul hN.one_le ▸ hN.isMaxQuasiNormMap.pNormInfimumRenorm_le x

theorem IsQuasiNormMap.le_pNormInfimumRenorm (hN : IsQuasiNormMap 𝕜 K N) (x : X) :
    4⁻¹ * N x ^ aokiSumExponent K ≤ pNormInfimumRenorm N (aokiSumExponent K) x :=
  aokiMaxExponent_two_mul hN.one_le ▸ hN.isMaxQuasiNormMap.le_pNormInfimumRenorm x

theorem IsQuasiNormMap.pNormInfimumRenorm_rpow_inv_equiv (hN : IsQuasiNormMap 𝕜 K N) (x : X) :
    (4 : ℝ) ^ (-(1 / aokiSumExponent K)) * N x ≤
        pNormInfimumRenorm N (aokiSumExponent K) x ^ (1 / aokiSumExponent K) ∧
      pNormInfimumRenorm N (aokiSumExponent K) x ^ (1 / aokiSumExponent K) ≤ N x :=
  aokiMaxExponent_two_mul hN.one_le ▸ hN.isMaxQuasiNormMap.pNormInfimumRenorm_rpow_inv_equiv x

theorem IsQuasiNormMap.isPNormMap_pNormInfimumRenorm (hN : IsQuasiNormMap 𝕜 K N) :
    IsPNormMap 𝕜 (aokiSumExponent K) (pNormInfimumRenorm N (aokiSumExponent K)) :=
  aokiMaxExponent_two_mul hN.one_le ▸ hN.isMaxQuasiNormMap.isPNormMap_pNormInfimumRenorm

theorem IsQuasiNormMap.completeSpace_pNormInfimumRenorm (hN : IsQuasiNormMap 𝕜 K N)
    (hcomp : IsQuasiCompleteMap N) :
    @CompleteSpace X (pNormMetricSpace hN.isPNormMap_pNormInfimumRenorm).toUniformSpace :=
  completeSpace_pNormMetricSpace_eq (aokiMaxExponent_two_mul hN.one_le)
    (by rw [aokiMaxExponent_two_mul hN.one_le]) hN.isMaxQuasiNormMap.isPNormMap_pNormInfimumRenorm
    hN.isPNormMap_pNormInfimumRenorm (hN.isMaxQuasiNormMap.completeSpace_pNormInfimumRenorm hcomp)

end SumAokiTheorems

/-- **Bundle 2 (Aoki–Rolewicz metrization for sum-type and max-type quasi-norms)**. -/
theorem aokiRolewicz_quasiNorm_equivalentPNorm
    {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] :
    (∀ {K : ℝ} {N : X → ℝ}, IsQuasiNormMap 𝕜 K N → let p := aokiSumExponent K
      0 < p ∧ p ≤ 1 ∧ (2 * K) ^ p = 2 ∧ ∃ q : X → ℝ, ∃ hq : IsPNormMap 𝕜 p q,
        (∀ x : X, 4⁻¹ * N x ^ p ≤ q x ∧ q x ≤ N x ^ p) ∧
        (∀ x : X, (4 : ℝ) ^ (-(1 / p)) * N x ≤ q x ^ (1 / p) ∧ q x ^ (1 / p) ≤ N x) ∧
        (IsQuasiCompleteMap N → @CompleteSpace X (pNormMetricSpace hq).toUniformSpace)) ∧
    (∀ {K : ℝ} {N : X → ℝ}, IsMaxQuasiNormMap 𝕜 K N → let p := aokiMaxExponent K
      0 < p ∧ p ≤ 1 ∧ K ^ p ≤ 2 ∧ (2 ≤ K → K ^ p = 2) ∧ ∃ q : X → ℝ, ∃ hq : IsPNormMap 𝕜 p q,
        (∀ x : X, 4⁻¹ * N x ^ p ≤ q x ∧ q x ≤ N x ^ p) ∧
        (∀ x : X, (4 : ℝ) ^ (-(1 / p)) * N x ≤ q x ^ (1 / p) ∧ q x ^ (1 / p) ≤ N x) ∧
        (IsQuasiCompleteMap N → @CompleteSpace X (pNormMetricSpace hq).toUniformSpace)) :=
  ⟨fun {K N} hN ↦ ⟨aokiSumExponent_pos hN.one_le, aokiSumExponent_le_one hN.one_le,
    two_mul_rpow_aokiSumExponent hN.one_le, pNormInfimumRenorm N (aokiSumExponent K),
    hN.isPNormMap_pNormInfimumRenorm, fun x ↦ ⟨hN.le_pNormInfimumRenorm x,
      hN.pNormInfimumRenorm_le x⟩, hN.pNormInfimumRenorm_rpow_inv_equiv,
    hN.completeSpace_pNormInfimumRenorm⟩,
   fun {K N} hN ↦ ⟨aokiMaxExponent_pos K, aokiMaxExponent_le_one K, rpow_aokiMaxExponent_le K,
    rpow_aokiMaxExponent_eq, pNormInfimumRenorm N (aokiMaxExponent K),
    hN.isPNormMap_pNormInfimumRenorm, fun x ↦ ⟨hN.le_pNormInfimumRenorm x,
      hN.pNormInfimumRenorm_le x⟩, hN.pNormInfimumRenorm_rpow_inv_equiv,
    hN.completeSpace_pNormInfimumRenorm⟩⟩

end FrinkAndRenorm

end AokiRolewicz

/-! ### Section 3: `ℓ^p ↪ ℓ^q`, `p`-Convexity & Profinite Polyhedral Covering-Number Entropy -/

section SequenceAndEntropy
private lemma rpow_sum_le_sum_rpow_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp₀.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hp₀.le hp₁).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma sum_rpow_rpow_inv_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have hq₀ : 0 < q := hp₀.trans_le hpq
  have hsub : (∑ i ∈ s, f i ^ q) ^ (p / q) ≤ ∑ i ∈ s, f i ^ p :=
    (rpow_sum_le_sum_rpow_finset s (fun i ↦ f i ^ q) (fun i hi ↦ Real.rpow_nonneg (hf i hi) q)
      (div_pos hp₀ hq₀) ((div_le_one hq₀).mpr hpq)).trans_eq <|
      Finset.sum_congr rfl fun i hi ↦ by rw [← Real.rpow_mul (hf i hi), mul_div_cancel₀ _ hq₀.ne']
  have hq_nn := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q
  simpa only [← Real.rpow_mul hq_nn,
    show (p / q) * (1 / p) = 1 / q by field_simp [hp₀.ne', hq₀.ne']] using
    Real.rpow_le_rpow (Real.rpow_nonneg hq_nn (p / q)) hsub (one_div_pos.mpr hp₀).le

section LpEmbedding
variable (𝕜 : Type u) (I : Type v) [RCLike 𝕜]
private lemma lp_summable_rpow {p : ℝ} (hp₀ : 0 < p)
    (x : lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p)) : Summable (fun i : I ↦ ‖x i‖ ^ p) := by
  simpa [ENNReal.toReal_ofReal hp₀.le] using (lp.memℓp x).summable
    (by rwa [ENNReal.toReal_ofReal hp₀.le] : (0 : ℝ) < (ENNReal.ofReal p).toReal)

private lemma lp_norm_rpow_eq {p : ℝ} (hp₀ : 0 < p)
    (x : lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p)) : ‖x‖ ^ p = ∑' i : I, ‖x i‖ ^ p := by
  simpa [ENNReal.toReal_ofReal hp₀.le] using lp.norm_rpow_eq_tsum
    (by rwa [ENNReal.toReal_ofReal hp₀.le] : (0 : ℝ) < (ENNReal.ofReal p).toReal) x

/-- Canonical `p`-norm map `x ↦ ‖x‖ ^ p` on `lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p)`. -/
theorem lp_isPNormMap {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    IsPNormMap 𝕜 p (fun x : lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p) ↦ ‖x‖ ^ p) := by
  refine ⟨by simp [Real.zero_rpow hp₀.ne'], fun x hx ↦
    lp.norm_eq_zero_iff.mp ((Real.rpow_eq_zero (lp.norm_nonneg' x) hp₀.ne').mp hx),
    fun x y ↦ ?_, fun c x ↦ ?_⟩
  · have hxs := lp_summable_rpow 𝕜 I hp₀ x; have hys := lp_summable_rpow 𝕜 I hp₀ y
    dsimp only; rw [lp_norm_rpow_eq 𝕜 I hp₀ _, lp_norm_rpow_eq 𝕜 I hp₀ x,
      lp_norm_rpow_eq 𝕜 I hp₀ y, ← hxs.tsum_add hys]
    exact (lp_summable_rpow 𝕜 I hp₀ _).tsum_le_tsum (fun i ↦ by
      rw [lp.coeFn_add, Pi.add_apply]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp₀.le).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp₀.le hp₁)) (hxs.add hys)
  · dsimp only; rw [lp_norm_rpow_eq 𝕜 I hp₀ _, lp_norm_rpow_eq 𝕜 I hp₀ x, ← tsum_mul_left]
    exact tsum_congr fun i ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]

private lemma lp_coord_rpow_le {p : ℝ} (hp₀ : 0 < p)
    (x : lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p)) (i : I) : ‖x i‖ ^ p ≤ ‖x‖ ^ p :=
  (lp_norm_rpow_eq 𝕜 I hp₀ x).symm ▸
    (lp_summable_rpow 𝕜 I hp₀ x).le_tsum i fun _j _ ↦ Real.rpow_nonneg (norm_nonneg _) p

private lemma lp_memℓp_of_bounded {p : ℝ} (hp₀ : 0 < p) {f : I → 𝕜}
    {F : ℕ → lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p)}
    (hf : ∀ i : I, Tendsto (fun n ↦ F n i) atTop (𝓝 (f i)))
    {B : ℝ} (hB : ∀ n : ℕ, ‖F n‖ ^ p ≤ B) : Memℓp f (ENNReal.ofReal p) :=
  memℓp_gen' (C := B) fun s ↦ by
    refine le_of_tendsto ((continuous_finsetSum s fun i _ ↦ (continuous_apply i).norm.rpow_const
      fun _ ↦ Or.inr ENNReal.toReal_nonneg).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hf)) (Eventually.of_forall fun n ↦ ?_)
    rw [ENNReal.toReal_ofReal hp₀.le]
    exact ((lp_summable_rpow 𝕜 I hp₀ (F n)).sum_le_tsum s fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p).trans ((lp_norm_rpow_eq 𝕜 I hp₀ (F n)) ▸ hB n)

/-- Completeness of `lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p)` (`0 < p ≤ 1`) under the
`p`-norm metric `dist x y = ‖x - y‖ ^ p`. -/
theorem lp_completeSpace_pNorm {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    @CompleteSpace (lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p))
      (pNormMetricSpace (lp_isPNormMap 𝕜 I hp₀ hp₁)).toUniformSpace := by
  let m := pNormMetricSpace (lp_isPNormMap 𝕜 I hp₀ hp₁)
  refine @Metric.complete_of_cauchySeq_tendsto _ m.toPseudoMetricSpace fun F hF ↦ ?_
  have hcoord (i : I) : CauchySeq (fun n : ℕ ↦ F n i) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ ℕ m.toPseudoMetricSpace _ _ F).mp hF (ε ^ p)
        (Real.rpow_pos_of_pos hε p)
      refine ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ ?_⟩
      rw [dist_eq_norm]
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp₀).mp
        ((lp_coord_rpow_le 𝕜 I hp₀ (F m₁ - F n₁) i).trans_lt (hN m₁ hm₁ n₁ hn₁))
  choose f hf_lim using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  obtain ⟨R, _, hR⟩ := @cauchySeq_bdd _ m.toPseudoMetricSpace F hF
  have hF_bdd (n : ℕ) : ‖F n‖ ^ p ≤ R + ‖F 0‖ ^ p := by
    have htri := @dist_triangle _ m.toPseudoMetricSpace (F n) (F 0) 0
    change ‖F n - 0‖ ^ p ≤ @dist _ m.toDist (F n) (F 0) + ‖F 0 - 0‖ ^ p at htri
    rw [sub_zero, sub_zero] at htri; linarith [hR n 0]
  refine ⟨⟨f, lp_memℓp_of_bounded 𝕜 I hp₀ hf_lim hF_bdd⟩,
    (@Metric.tendsto_atTop _ ℕ m.toPseudoMetricSpace).mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ ℕ m.toPseudoMetricSpace _ _ F).mp hF (ε / 2)
    (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  change ‖F n - _‖ ^ p < ε; rw [lp_norm_rpow_eq 𝕜 I hp₀ _]
  exact (Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun s ↦
    le_of_tendsto ((continuous_finsetSum s fun i _ ↦ (continuous_const.sub
      (continuous_apply i)).norm.rpow_const fun _ ↦ Or.inr hp₀.le).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hf_lim)) (eventually_atTop.mpr ⟨N, fun k hk ↦
      ((lp_summable_rpow 𝕜 I hp₀ (F n - F k)).sum_le_tsum s fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) p).trans
        ((lp_norm_rpow_eq 𝕜 I hp₀ (F n - F k)) ▸ (hN n hn k hk).le)⟩)).trans_lt
    (half_lt_self hε)

/-- Contractive `p`-norm and quasi-norm bounds for `lp.linearMapOfLE` (`0 < p ≤ q ≤ 1`). -/
theorem lp_inclusion_norm_rpow_le {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q)
    (x : lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p)) :
    let ι := lp.linearMapOfLE 𝕜 (fun _ : I ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq)
    ‖ι x‖ ^ q ≤ (‖x‖ ^ p) ^ (q / p) ∧ ‖ι x‖ ≤ ‖x‖ := by
  have hq₀ : 0 < q := hp₀.trans_le hpq
  have hrpow : ‖lp.linearMapOfLE 𝕜 (fun _ : I ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq) x‖ ^ q ≤
      (‖x‖ ^ p) ^ (q / p) := by
    rw [lp_norm_rpow_eq 𝕜 I hq₀ _, lp_norm_rpow_eq 𝕜 I hp₀ x]
    refine Real.tsum_le_of_sum_le (fun i ↦ Real.rpow_nonneg (norm_nonneg (x i)) q) fun s ↦ ?_
    have hq_nn := Finset.sum_nonneg fun i (_ : i ∈ s) ↦ Real.rpow_nonneg (norm_nonneg (x i)) q
    have h1 := (sum_rpow_rpow_inv_le s (fun i ↦ ‖x i‖) (fun _ _ ↦ norm_nonneg _) hp₀ hpq).trans
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        ((lp_summable_rpow 𝕜 I hp₀ x).sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (one_div_pos.mpr hp₀).le)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hq_nn (1 / q)) h1 hq₀.le
    rwa [← Real.rpow_mul hq_nn, one_div_mul_cancel hq₀.ne', Real.rpow_one,
      ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      one_div_mul_eq_div] at h2
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' _) q) hrpow
    (one_div_pos.mpr hq₀).le
  rw [← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hq₀.ne', Real.rpow_one,
    ← Real.rpow_mul (Real.rpow_nonneg (lp.norm_nonneg' x) p), ← Real.rpow_mul (lp.norm_nonneg' x),
    show p * ((q / p) * (1 / q)) = 1 by field_simp [hp₀.ne', hq₀.ne'], Real.rpow_one] at h3
  exact ⟨hrpow, h3⟩

/-- Uniform continuity of `lp.linearMapOfLE : ℓ^p(I, 𝕜) →ₗ[𝕜] ℓ^q(I, 𝕜)` for `0 < p ≤ q ≤ 1`. -/
theorem lp_inclusion_uniformContinuous {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) (hq₁ : q ≤ 1) :
    @UniformContinuous (lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p))
      (lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal q))
      (pNormMetricSpace (lp_isPNormMap 𝕜 I hp₀ (hpq.trans hq₁))).toUniformSpace
      (pNormMetricSpace (lp_isPNormMap 𝕜 I (hp₀.trans_le hpq) hq₁)).toUniformSpace
      (lp.linearMapOfLE 𝕜 (fun _ : I ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq)) := by
  let mp := pNormMetricSpace (lp_isPNormMap 𝕜 I hp₀ (hpq.trans hq₁))
  let mq := pNormMetricSpace (lp_isPNormMap 𝕜 I (hp₀.trans_le hpq) hq₁)
  rw [@Metric.uniformContinuous_iff _ _ mp.toPseudoMetricSpace mq.toPseudoMetricSpace]
  intro ε hε; refine ⟨min 1 ε, lt_min zero_lt_one hε, fun x y hxy ↦ ?_⟩
  change ‖lp.linearMapOfLE 𝕜 (fun _ : I ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq) (x - y)‖ ^ q < ε
  exact (lp_inclusion_norm_rpow_le 𝕜 I hp₀ hpq (x - y)).1.trans_lt
    ((Real.rpow_le_self_of_le_one (Real.rpow_nonneg (lp.norm_nonneg' _) p)
      (lt_of_lt_of_le hxy (min_le_left _ _)).le ((one_le_div hp₀).mpr hpq)).trans_lt
      (hxy.trans_le (min_le_right _ _)))

/-- Strictness of `ℓ^p(ℕ, 𝕜) ⊊ ℓ^q(ℕ, 𝕜)` for `0 < p < q`. -/
theorem lp_inclusion_strict_nat {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q) :
    ∃ y : lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal q),
      ∀ x : lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p),
        (lp.linearMapOfLE 𝕜 (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq.le) x : ℕ → 𝕜) ≠ y := by
  have hq₀ : 0 < q := hp₀.trans hpq; let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / p))
  have ha_pos (n : ℕ) : 0 < a n := Real.rpow_pos_of_pos (by positivity) _
  have hsum_q : Summable (fun n : ℕ ↦ ‖(a n : 𝕜)‖ ^ q) :=
    ((summable_nat_add_iff 1).mpr <|
      Real.summable_one_div_nat_rpow.mpr ((one_lt_div hp₀).mpr hpq)).congr fun n ↦ by
      rw [RCLike.norm_ofReal, abs_of_pos (ha_pos n), ← Real.rpow_mul (by positivity), Nat.cast_add,
        Nat.cast_one, show -(1 / p) * q = -(q / p) by ring, Real.rpow_neg (by positivity), one_div]
  refine ⟨⟨fun n ↦ (a n : 𝕜),
    memℓp_gen (by rw [ENNReal.toReal_ofReal hq₀.le]; exact hsum_q)⟩, fun x hx ↦ ?_⟩
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
    (lp_summable_rpow 𝕜 ℕ hp₀ x).congr fun n ↦ by
      have hxn : (x : ℕ → 𝕜) n = (a n : 𝕜) := congrArg (fun g : ℕ → 𝕜 ↦ g n) hx
      rw [hxn, RCLike.norm_ofReal, abs_of_pos (ha_pos n), ← Real.rpow_mul (by positivity),
        show -(1 / p) * p = (-1 : ℝ) by field_simp [hp₀.ne'], Real.rpow_neg_one, one_div]
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hharm))

end LpEmbedding

section PolyhedralEntropy

/-- The `p`-ball `{x : I → ℝ | ∑ i : I, |x i| ^ p ≤ r}` in finite-dimensional `I → ℝ`. -/
def pBall (I : Type u) [Fintype I] (p r : ℝ) : Set (I → ℝ) := {x : I → ℝ | ∑ i : I, |x i| ^ p ≤ r}

theorem pBall_def (I : Type u) [Fintype I] (p r : ℝ) :
    pBall I p r = {x : I → ℝ | ∑ i : I, |x i| ^ p ≤ r} := by rfl

@[simp] theorem mem_pBall_iff (I : Type u) [Fintype I] (p r : ℝ) (x : I → ℝ) :
    x ∈ pBall I p r ↔ ∑ i : I, |x i| ^ p ≤ r := by rfl

/-- The finite-coordinate `q`-norm functional `x ↦ ∑ i : I, |x i| ^ q` on `I → ℝ`. -/
noncomputable def qVecNorm (I : Type u) [Fintype I] (q : ℝ) (x : I → ℝ) : ℝ := ∑ i : I, |x i| ^ q

theorem qVecNorm_def (I : Type u) [Fintype I] (q : ℝ) :
    qVecNorm I q = fun x : I → ℝ ↦ ∑ i : I, |x i| ^ q := by rfl

@[simp] theorem qVecNorm_apply (I : Type u) [Fintype I] (q : ℝ) (x : I → ℝ) :
    qVecNorm I q x = ∑ i : I, |x i| ^ q := by rfl

theorem qVecNorm_isPNormMap (I : Type u) [Fintype I] {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    IsPNormMap ℝ q (qVecNorm I q) := by
  refine ⟨by simp [Real.zero_rpow hq₀.ne'], fun x hx ↦ ?_, fun x y ↦ ?_, fun c x ↦ ?_⟩
  · rw [qVecNorm_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) q] at hx; ext i
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hq₀.ne').mp (hx i (Finset.mem_univ i)))
  · simp only [qVecNorm_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _)
      hq₀.le).trans (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq₀.le hq₁)
  · simp only [qVecNorm_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]

/-- For `0 < p ≤ 1`, `pBall I p r` is `p`-convex. -/
theorem pConvex_pBall (I : Type u) [Fintype I] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (r : ℝ) :
    PConvex p (pBall I p r) := by
  simpa only [pBall_def, qVecNorm_apply] using
    pConvex_closedBall_of_isPNormMap (qVecNorm_isPNormMap I hp₀ hp₁) r

private lemma pConvex_sum_smul_mem_of_le_one {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {p : ℝ} (hp₀ : 0 < p) {B : Set X} (hB : PConvex p B) (h0 : (0 : X) ∈ B) :
    ∀ (s : Finset ι) (c : ι → ℝ) (v : ι → X), (∀ i ∈ s, v i ∈ B) → (∀ i ∈ s, 0 ≤ c i) →
      (∑ i ∈ s, c i ^ p ≤ 1) → ∑ i ∈ s, c i • v i ∈ B := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro _ _ _ _ _; simpa using h0
  | insert a s ha ih =>
    intro c v hv hc hsum; rw [Finset.sum_insert ha] at hsum ⊢
    have ha_nn := hc a (Finset.mem_insert_self a s)
    have hcs (i : ι) (hi : i ∈ s) : 0 ≤ c i := hc i (Finset.mem_insert_of_mem hi)
    have hS_nn := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hcs i hi) p
    have hca1 : c a ≤ 1 := by
      simpa [← Real.rpow_mul ha_nn, mul_inv_cancel₀ hp₀.ne'] using Real.rpow_le_rpow
        (Real.rpow_nonneg ha_nn p) (by linarith : c a ^ p ≤ 1) (one_div_pos.mpr hp₀).le
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hci0 (i : ι) (hi : i ∈ s) : c i = 0 := (Real.rpow_eq_zero (hcs i hi) hp₀.ne').mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ Real.rpow_nonneg (hcs k hk) p).mp
          hS0.symm i hi
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hci0 i hi, zero_smul], add_zero]
      exact hB.smul_mem_of_zero_mem hp₀ h0 (hv a (Finset.mem_insert_self a s)) ha_nn hca1
    · have h1ca : 0 < 1 - c a ^ p := by linarith
      let b : ℝ := (1 - c a ^ p) ^ (1 / p); have hb_pos : 0 < b := Real.rpow_pos_of_pos h1ca _
      have hb_pow : b ^ p = 1 - c a ^ p := by
        dsimp [b]; rw [← Real.rpow_mul h1ca.le, one_div_mul_cancel hp₀.ne', Real.rpow_one]
      have hsum' : ∑ i ∈ s, (c i / b) ^ p ≤ 1 := by
        rw [show ∑ i ∈ s, (c i / b) ^ p = (∑ i ∈ s, c i ^ p) / b ^ p from
          (Finset.sum_congr rfl fun i hi ↦ Real.div_rpow (hcs i hi) hb_pos.le p).trans
            (Finset.sum_div ..).symm, hb_pow, div_le_one h1ca]; linarith
      simpa only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hb_pos.ne'] using
        hB (hv a (Finset.mem_insert_self a s)) (ih (fun i ↦ c i / b) v
          (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ div_nonneg (hcs i hi) hb_pos.le) hsum') ha_nn hb_pos.le (by rw [hb_pow]; ring)

/-- Exact `p`-convex hull description of `pBall I p 1` as the `p`-convex hull of `{± e_i}`. -/
theorem pBall_one_eq_pConvexHull_single (I : Type u) [Fintype I] [DecidableEq I] [Nonempty I]
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    pBall I p 1 = ⋂₀ {B : Set (I → ℝ) |
      (Set.range (fun i : I ↦ Pi.single i (1 : ℝ)) ∪
        Set.range (fun i : I ↦ -Pi.single i (1 : ℝ))) ⊆ B ∧ PConvex p B} := by
  refine Set.Subset.antisymm ?_ (Set.sInter_subset_of_mem ⟨?_, pConvex_pBall I hp₀ hp₁ 1⟩)
  · intro x hx B ⟨hSB, hB⟩
    have h0B : (0 : I → ℝ) ∈ B := by
      obtain ⟨i₀⟩ := ‹Nonempty I›; let a : ℝ := (1 / 2 : ℝ) ^ (1 / p)
      have ha_nn : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
      have hap : a ^ p = 1 / 2 := by
        dsimp [a]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp₀.ne', Real.rpow_one]
      simpa [smul_neg] using hB (hSB (Or.inl ⟨i₀, rfl⟩)) (hSB (Or.inr ⟨i₀, rfl⟩))
        ha_nn ha_nn (by rw [hap]; norm_num)
    let v : I → (I → ℝ) := fun i ↦ if 0 ≤ x i then Pi.single i (1 : ℝ) else -Pi.single i (1 : ℝ)
    have hmem := pConvex_sum_smul_mem_of_le_one hp₀ hB h0B Finset.univ (fun i ↦ |x i|) v
      (fun i _ ↦ by
        dsimp [v]; split_ifs
        · exact hSB (Or.inl ⟨i, rfl⟩)
        · exact hSB (Or.inr ⟨i, rfl⟩))
      (fun _ _ ↦ abs_nonneg _) ((mem_pBall_iff I p 1 x).mp hx)
    rwa [show ∑ i : I, |x i| • v i = x from funext fun j ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by
        dsimp [v]; split_ifs <;> simp [hkj.symm]) (absurd (Finset.mem_univ j))]
      dsimp [v]
      split_ifs with hxj <;> simp [*, abs_of_nonneg, abs_of_neg, lt_of_not_ge]] at hmem
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> (rw [mem_pBall_iff, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [hji, Real.zero_rpow hp₀.ne']) (absurd (Finset.mem_univ i))]; simp)

/-- Lattice-rounding map `x ↦ (k_i : ℝ) * h` toward `0` on grid size `h`. -/
noncomputable def roundGridVec {I : Type u} (h : ℝ) (x : I → ℝ) (i : I) : ℝ :=
  ((if 0 ≤ x i then ⌊x i / h⌋ else -⌊(-x i) / h⌋ : ℤ) : ℝ) * h

theorem roundGridVec_def {I : Type u} (h : ℝ) (x : I → ℝ) : roundGridVec h x = fun i ↦
    ((if 0 ≤ x i then ⌊x i / h⌋ else -⌊(-x i) / h⌋ : ℤ) : ℝ) * h := by rfl

@[simp] theorem roundGridVec_apply {I : Type u} (h : ℝ) (x : I → ℝ) (i : I) : roundGridVec h x i =
    ((if 0 ≤ x i then ⌊x i / h⌋ else -⌊(-x i) / h⌋ : ℤ) : ℝ) * h := by rfl

private lemma floor_mul_bounds {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    0 ≤ (⌊t / h⌋ : ℝ) * h ∧ (⌊t / h⌋ : ℝ) * h ≤ t ∧ t - (⌊t / h⌋ : ℝ) * h ≤ h := by
  have hlt : t < ((⌊t / h⌋ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  rw [add_mul, one_mul] at hlt
  exact ⟨mul_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (div_nonneg ht hh.le))) hh.le,
    (le_div_iff₀ hh).mp (Int.floor_le _), by linarith⟩

private lemma roundGridVec_coord_bounds {I : Type u} {h : ℝ} (hh : 0 < h) (x : I → ℝ) (i : I) :
    |roundGridVec h x i| ≤ |x i| ∧ |x i - roundGridVec h x i| ≤ |x i| ∧
      |x i - roundGridVec h x i| ≤ h := by
  rw [roundGridVec_apply]; by_cases hxi : 0 ≤ x i
  · obtain ⟨h0, hle, hsub⟩ := floor_mul_bounds hxi hh
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hxi hn), abs_of_nonneg h0, abs_of_nonneg hxi,
      abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨hle, by linarith, hsub⟩
  · push Not at hxi; rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hxi.not_ge)]; push_cast
    obtain ⟨h0, hle, hsub⟩ := floor_mul_bounds (neg_pos.mpr hxi).le hh
    rw [show -(⌊(-x i) / h⌋ : ℝ) * h = -((⌊(-x i) / h⌋ : ℝ) * h) by ring, abs_neg,
      abs_of_nonneg h0, abs_of_neg hxi,
      show x i - -((⌊(-x i) / h⌋ : ℝ) * h) = -((-x i) - (⌊(-x i) / h⌋ : ℝ) * h) by ring,
      abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨hle, by linarith, hsub⟩

/-- Grid rounding preserves `pBall I p r` for `0 < p` and `0 < h`. -/
theorem roundGridVec_mem_pBall (I : Type u) [Fintype I] {p r h : ℝ} (hp₀ : 0 < p) (hh : 0 < h)
    {x : I → ℝ} (hx : x ∈ pBall I p r) : roundGridVec h x ∈ pBall I p r :=
  (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
    (roundGridVec_coord_bounds hh x i).1 hp₀.le).trans hx

/-- Quantitative `ℓ^q` approximation error `dist x (roundGridVec h x) ≤ ε`. -/
theorem dist_roundGridVec_le (I : Type u) [Fintype I] {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q)
    (hq₁ : q ≤ 1) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0} (hε : (0 : ℝ≥0) < ε) {x : I → ℝ}
    (hx : x ∈ pBall I p r) :
    let h : ℝ := ((ε : ℝ) / r) ^ (1 / (q - p))
    @dist (I → ℝ) (pNormMetricSpace (qVecNorm_isPNormMap I (hp₀.trans hpq) hq₁)).toDist
      x (roundGridVec h x) ≤ ε := by
  intro h; have hqp := sub_pos.mpr hpq; have hεr := div_pos (NNReal.coe_pos.mpr hε) hr
  have hh_pos := Real.rpow_pos_of_pos hεr (1 / (q - p))
  have hhqp : h ^ (q - p) = (ε : ℝ) / r := by
    dsimp [h]; rw [← Real.rpow_mul hεr.le, one_div_mul_cancel hqp.ne', Real.rpow_one]
  change ∑ i : I, |(x - roundGridVec h x) i| ^ q ≤ ε
  have hterm (i : I) : |(x - roundGridVec h x) i| ^ q ≤ h ^ (q - p) * |x i| ^ p := by
    rw [Pi.sub_apply]; have hb := roundGridVec_coord_bounds hh_pos x i
    by_cases h0 : |x i - roundGridVec h x i| = 0
    · rw [h0, Real.zero_rpow (hp₀.trans hpq).ne']; positivity
    · have ht := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      rw [show |x i - roundGridVec h x i| ^ q = |x i - roundGridVec h x i| ^ (q - p) *
          |x i - roundGridVec h x i| ^ p by rw [← Real.rpow_add ht, sub_add_cancel]]
      exact mul_le_mul (Real.rpow_le_rpow ht.le hb.2.2 hqp.le)
        (Real.rpow_le_rpow ht.le hb.2.1 hp₀.le) (Real.rpow_nonneg ht.le p)
        (Real.rpow_nonneg hh_pos.le _)
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left ((mem_pBall_iff I p r x).mp hx)
    (Real.rpow_nonneg hh_pos.le _)).trans_eq (by rw [hhqp, div_mul_cancel₀ _ hr.ne'])

/-- **Polynomial-in-`|I|` covering-number bound** for `pBall I p r` in `ℓ^q` (`0 < p < q ≤ 1`). -/
theorem pBall_coveringNumber_le (I : Type u) [Fintype I] {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q)
    (hq₁ : q ≤ 1) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0} (hε : (0 : ℝ≥0) < ε) :
    let h : ℝ := ((ε : ℝ) / r) ^ (1 / (q - p))
    let K₀ : ℕ := Nat.floor (r / h ^ p)
    let M : ℕ := Nat.floor (r ^ (1 / p) / h)
    @Metric.coveringNumber (I → ℝ)
      (pNormMetricSpace (qVecNorm_isPNormMap I (hp₀.trans hpq) hq₁)).toPseudoEMetricSpace
      ε (pBall I p r) ≤ ((Fintype.card I * (2 * M + 1) + 1) ^ K₀ : ℕ) := by
  classical
  intro h K₀ M; have hq₀ : 0 < q := hp₀.trans hpq
  have hh_pos := Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr hε) hr) (1 / (q - p))
  have hhp_pos : 0 < h ^ p := Real.rpow_pos_of_pos hh_pos p
  let m := pNormMetricSpace (qVecNorm_isPNormMap I hq₀ hq₁)
  let C : Set (I → ℝ) := (roundGridVec h) '' pBall I p r
  have hC_sub : C ⊆ pBall I p r := by
    rintro y ⟨x, hx, rfl⟩; exact roundGridVec_mem_pBall I hp₀ hh_pos hx
  have hC_cov : @Metric.IsCover (I → ℝ) m.toPseudoEMetricSpace ε (pBall I p r) C := fun x hx ↦
    ⟨roundGridVec h x, ⟨x, hx, rfl⟩, (ENNReal.ofReal_le_iff_le_toReal (b := (ε : ℝ≥0∞))
      ENNReal.coe_ne_top).mpr (by simpa [h] using dist_roundGridVec_le I hp₀ hpq hq₁ hr hε hx)⟩
  have hsupp : ∀ y ∈ C, (Finset.univ.filter (fun i : I ↦ y i ≠ 0)).card ≤ K₀ := by
    rintro _ ⟨x, hx, rfl⟩
    refine (Nat.le_floor_iff (div_nonneg hr.le hhp_pos.le)).mpr ((le_div_iff₀ hhp_pos).mpr ?_)
    refine le_trans (by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow hh_pos.le ?_ hp₀.le
      have hk_ne : (if 0 ≤ x i then ⌊x i / h⌋ else -⌊(-x i) / h⌋) ≠ 0 := fun hk0 ↦
        (Finset.mem_filter.mp hi).2 (by rw [roundGridVec_apply, hk0, Int.cast_zero, zero_mul])
      rw [roundGridVec_apply, abs_mul, abs_of_pos hh_pos]
      exact le_mul_of_one_le_left hh_pos.le
        (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk_ne))
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p).trans
        ((mem_pBall_iff I p r _).mp (roundGridVec_mem_pBall I hp₀ hh_pos hx)))
  have hcoord : ∀ y ∈ C, ∀ i : I, ⌊y i / h⌋ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro y hy i
    have hi_le : |y i| ≤ r ^ (1 / p) := by
      simpa [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp₀.ne'] using Real.rpow_le_rpow
        (Real.rpow_nonneg (abs_nonneg _) p) ((Finset.single_le_sum (fun j _ ↦
        Real.rpow_nonneg (abs_nonneg (y j)) p) (Finset.mem_univ i)).trans
        ((mem_pBall_iff I p r y).mp (hC_sub hy))) (one_div_pos.mpr hp₀).le
    obtain ⟨x, _, rfl⟩ := hy; set k : ℤ := if 0 ≤ x i then ⌊x i / h⌋ else -⌊(-x i) / h⌋
    rw [roundGridVec_apply, mul_div_cancel_right₀ _ hh_pos.ne', Int.floor_intCast, Finset.mem_Icc]
    have hnat : k.natAbs ≤ M := (Nat.le_floor_iff (div_nonneg (Real.rpow_nonneg hr.le _)
      hh_pos.le)).mpr (by rwa [le_div_iff₀ hh_pos, ← Int.cast_natCast, Int.natCast_natAbs,
        Int.cast_abs, ← abs_of_pos hh_pos, ← abs_mul]); omega
  have hy_rec : ∀ y ∈ C, ∀ i : I, (⌊y i / h⌋ : ℝ) * h = y i := fun _ ⟨_, _, hy⟩ i ↦ by
    rw [← hy, roundGridVec_apply, mul_div_cancel_right₀ _ hh_pos.ne', Int.floor_intCast]
  let Target := Fin K₀ → Option (I × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)))
  let encode : C → Target := fun ⟨y, hy⟩ j ↦
    let s := Finset.univ.filter (fun i : I ↦ y i ≠ 0)
    if hj : j.1 < s.card then some (((s.equivFin).symm ⟨j.1, hj⟩).1,
      ⟨⌊y (((s.equivFin).symm ⟨j.1, hj⟩).1) / h⌋, hcoord y hy _⟩) else none
  have hpt : ∀ {a b : C}, encode a = encode b → ∀ i : I, a.1 i ≠ 0 → a.1 i = b.1 i := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq i hi₁
    let s₁ := Finset.univ.filter (fun k : I ↦ y₁ k ≠ 0)
    let e := s₁.equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi₁⟩⟩
    have h2 := congrFun heq ⟨e.1, e.2.trans_le (hsupp y₁ hy₁)⟩
    dsimp [encode] at h2; rw [dite_eq_left e.2] at h2; split_ifs at h2 with hj₂
    obtain ⟨hi_eq, hk_eq⟩ := Prod.ext_iff.mp (Option.some.inj h2)
    have hk := congrArg Subtype.val hk_eq; dsimp only at hi_eq hk
    rw [congrArg Subtype.val (s₁.equivFin.symm_apply_apply _)] at hi_eq hk; rw [← hi_eq] at hk
    dsimp only; rw [← hy_rec y₁ hy₁ i, ← hy_rec y₂ hy₂ i, hk]
  have hencode_inj : Function.Injective encode := fun a b heq ↦ Subtype.ext (funext fun i ↦ by
    by_cases hi : a.1 i ≠ 0
    exacts [hpt heq i hi, by push Not at hi; by_contra hne; exact hne <|
      (hpt heq.symm i fun h0 ↦ hne (hi.trans h0.symm)).symm])
  refine (@Metric.IsCover.coveringNumber_le_encard (I → ℝ) m.toPseudoEMetricSpace _ _ _
    hC_sub hC_cov).trans ?_
  rw [← show Fintype.card Target = (Fintype.card I * (2 * M + 1) + 1) ^ K₀ by
    dsimp [Target]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_prod,
      Fintype.card_coe, Int.card_Icc, show ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 by omega],
    ← ENat.card_coe_set_eq C, ← ENat.card_eq_coe_fintype_card]
  exact ENat.card_le_card_of_injective hencode_inj

/-- **Logarithmic metric entropy bound** for `pBall I p r` in `ℓ^q` (`0 < p < q ≤ 1`). -/
theorem pBall_log_coveringNumber_le (I : Type u) [Fintype I] {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q)
    (hq₁ : q ≤ 1) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0} (hε : (0 : ℝ≥0) < ε) :
    let h : ℝ := ((ε : ℝ) / r) ^ (1 / (q - p))
    let K₀ : ℕ := Nat.floor (r / h ^ p)
    let M : ℕ := Nat.floor (r ^ (1 / p) / h)
    Real.log ((@Metric.coveringNumber (I → ℝ)
      (pNormMetricSpace (qVecNorm_isPNormMap I (hp₀.trans hpq) hq₁)).toPseudoEMetricSpace
      ε (pBall I p r)).toNat : ℝ) ≤ (K₀ : ℝ) * Real.log (Fintype.card I * (2 * M + 1) + 1) := by
  intro h K₀ M; let m := pNormMetricSpace (qVecNorm_isPNormMap I (hp₀.trans hpq) hq₁)
  let N := @Metric.coveringNumber (I → ℝ) m.toPseudoEMetricSpace ε (pBall I p r)
  have hN_pos : 0 < N := (@Metric.coveringNumber_pos_iff (I → ℝ) m.toPseudoEMetricSpace _ _).mpr
    ⟨0, by simp [mem_pBall_iff, Real.zero_rpow hp₀.ne', hr.le]⟩
  have hN_le := pBall_coveringNumber_le I hp₀ hpq hq₁ hr hε
  have hN_ne_top : N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hN_le
  have hN0 : 0 < N.toNat := Nat.pos_of_ne_zero fun h0 ↦
    hN_pos.ne' ((ENat.natCast_toNat hN_ne_top).symm.trans (by simp [h0]))
  simpa [Real.log_pow] using Real.log_le_log (Nat.cast_pos.mpr hN0)
    (by exact_mod_cast ENat.toNat_le_of_le_natCast hN_le :
      (N.toNat : ℝ) ≤ ((Fintype.card I * (2 * M + 1) + 1 : ℕ) : ℝ) ^ K₀)

private lemma finsuppPRpowSum_add_le {α : Type*} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (h k : α →₀ ℝ) : ∑ a ∈ (h + k).support, |(h + k) a| ^ p ≤
      ∑ a ∈ h.support, |h a| ^ p + ∑ a ∈ k.support, |k a| ^ p := by
  classical
  have hsub (f : α →₀ ℝ) {s : Finset α} (hf : f.support ⊆ s) :
      ∑ a ∈ f.support, |f a| ^ p = ∑ a ∈ s, |f a| ^ p := Finset.sum_subset hf fun a _ ha ↦ by
    rw [Finsupp.notMem_support_iff.mp ha, abs_zero, Real.zero_rpow hp₀.ne']
  rw [hsub (h + k) Finsupp.support_add, hsub h Finset.subset_union_left,
    hsub k Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ (Real.rpow_le_rpow (abs_nonneg _)
    (abs_add_le (h a) (k a)) hp₀.le).trans (Real.rpow_add_le_add_rpow (abs_nonneg _)
    (abs_nonneg _) hp₀.le hp₁)

/-- Monotonicity of `p`-variation under pushforward along `DiscreteQuotient.ofLE h`. -/
theorem profiniteCompatible_pVariation_antitone {S : Type u} [TopologicalSpace S]
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (μ : (Q : DiscreteQuotient S) → (Q →₀ ℝ))
    (hcompat : ∀ {A B : DiscreteQuotient S} (h : A ≤ B),
      Finsupp.mapDomain (DiscreteQuotient.ofLE h) (μ A) = μ B)
    {A B : DiscreteQuotient S} (h : A ≤ B) :
    ∑ q ∈ (μ B).support, |μ B q| ^ p ≤ ∑ q ∈ (μ A).support, |μ A q| ^ p := by
  classical
  rw [← hcompat h]; induction μ A using Finsupp.induction with
  | zero => simp
  | single_add a r f ha hr ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    have hdisj : Disjoint (Finsupp.single a r).support f.support := by
      rw [Finsupp.support_single _ hr]; simpa using ha
    have hadd : ∑ b ∈ (Finsupp.single a r + f).support, |(Finsupp.single a r + f) b| ^ p =
        |r| ^ p + ∑ b ∈ f.support, |f b| ^ p := by
      rw [Finsupp.support_add_eq hdisj, Finset.sum_union hdisj, Finsupp.support_single _ hr,
        Finset.sum_singleton, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp ha, add_zero]
      exact congrArg (|r| ^ p + ·) (Finset.sum_congr rfl fun b hb ↦ by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hb ha), zero_add])
    rw [hadd]
    exact (finsuppPRpowSum_add_le hp₀ hp₁ _ _).trans (add_le_add
      (by simp [hr] : ∑ b ∈ (Finsupp.single (DiscreteQuotient.ofLE h a) r).support,
        |(Finsupp.single (DiscreteQuotient.ofLE h a) r) b| ^ p ≤ |r| ^ p) ih)

/-- Projection of a `p`-bounded compatible family onto `pBall Q p r`. -/
theorem profiniteProj_mem_pBall {S : Type u} [TopologicalSpace S] [CompactSpace S]
    (Q : DiscreteQuotient S) {p r : ℝ} (hp₀ : 0 < p)
    (μ : (Q' : DiscreteQuotient S) → (Q' →₀ ℝ)) (hμ : ∑ q ∈ (μ Q).support, |μ Q q| ^ p ≤ r) :
    (μ Q : Q → ℝ) ∈ @pBall Q (Fintype.ofFinite Q) p r := by
  let _ : Fintype Q := Fintype.ofFinite Q
  exact (mem_pBall_iff Q p r (μ Q)).mpr <| (Finset.sum_subset (Finset.subset_univ _)
    fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq, abs_zero,
      Real.zero_rpow hp₀.ne']).symm.trans_le hμ

/-- **Compact and profinite covering-number and entropy bound** on discrete quotients
`Q : DiscreteQuotient S` of a compact space `S` (in particular, any profinite space). -/
theorem profiniteProjBall_coveringNumber_le {S : Type u} [TopologicalSpace S] [CompactSpace S]
    (Q : DiscreteQuotient S) {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q)
    (hq₁ : q ≤ 1) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0} (hε : (0 : ℝ≥0) < ε) :
    let _ : Fintype Q := Fintype.ofFinite Q
    let h : ℝ := ((ε : ℝ) / r) ^ (1 / (q - p))
    let K₀ : ℕ := Nat.floor (r / h ^ p)
    let M : ℕ := Nat.floor (r ^ (1 / p) / h)
    @Metric.coveringNumber (Q → ℝ)
      (pNormMetricSpace (qVecNorm_isPNormMap Q (hp₀.trans hpq) hq₁)).toPseudoEMetricSpace
      ε (pBall Q p r) ≤ ((Nat.card Q * (2 * M + 1) + 1) ^ K₀ : ℕ) ∧
    Real.log ((@Metric.coveringNumber (Q → ℝ)
      (pNormMetricSpace (qVecNorm_isPNormMap Q (hp₀.trans hpq) hq₁)).toPseudoEMetricSpace
      ε (pBall Q p r)).toNat : ℝ) ≤ (K₀ : ℝ) * Real.log (Nat.card Q * (2 * M + 1) + 1) := by
  let _ : Fintype Q := Fintype.ofFinite Q; rw [Nat.card_eq_fintype_card]
  exact ⟨pBall_coveringNumber_le Q hp₀ hpq hq₁ hr hε,
    pBall_log_coveringNumber_le Q hp₀ hpq hq₁ hr hε⟩

/-- **Bundle 3 (`ℓ^p ↪ ℓ^q`, `p`-convex hulls, and polyhedral covering-number entropy)**. -/
theorem lPSequence_concavity_pConvexHull_entropy {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q)
    (hq₁ : q ≤ 1) :
    (∀ (𝕜 : Type u) (I : Type v) [RCLike 𝕜],
      @UniformContinuous (lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p))
        (lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal q))
        (pNormMetricSpace (lp_isPNormMap 𝕜 I hp₀ (hpq.le.trans hq₁))).toUniformSpace
        (pNormMetricSpace (lp_isPNormMap 𝕜 I (hp₀.trans hpq) hq₁)).toUniformSpace
        (lp.linearMapOfLE 𝕜 (fun _ : I ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq.le))) ∧
    (∀ (𝕜 : Type u) [RCLike 𝕜], ∃ y : lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal q),
      ∀ x : lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p),
        (lp.linearMapOfLE 𝕜 (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq.le) x : ℕ → 𝕜) ≠ y) ∧
    (∀ (I : Type u) [Fintype I] [DecidableEq I] [Nonempty I],
      PConvex p (pBall I p 1) ∧ pBall I p 1 = ⋂₀ {B : Set (I → ℝ) |
        (Set.range (fun i : I ↦ Pi.single i (1 : ℝ)) ∪
          Set.range (fun i : I ↦ -Pi.single i (1 : ℝ))) ⊆ B ∧ PConvex p B}) ∧
    (∀ (I : Type u) [Fintype I] {r : ℝ}, 0 < r → ∀ {ε : ℝ≥0}, (0 : ℝ≥0) < ε →
      let h : ℝ := ((ε : ℝ) / r) ^ (1 / (q - p))
      let K₀ : ℕ := Nat.floor (r / h ^ p)
      let M : ℕ := Nat.floor (r ^ (1 / p) / h)
      @Metric.coveringNumber (I → ℝ)
        (pNormMetricSpace (qVecNorm_isPNormMap I (hp₀.trans hpq) hq₁)).toPseudoEMetricSpace
        ε (pBall I p r) ≤ ((Fintype.card I * (2 * M + 1) + 1) ^ K₀ : ℕ) ∧
      Real.log ((@Metric.coveringNumber (I → ℝ)
        (pNormMetricSpace (qVecNorm_isPNormMap I (hp₀.trans hpq) hq₁)).toPseudoEMetricSpace
        ε (pBall I p r)).toNat : ℝ) ≤ (K₀ : ℝ) * Real.log (Fintype.card I * (2 * M + 1) + 1)) ∧
    (∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [TotallyDisconnectedSpace S]
      (Q : DiscreteQuotient S) {r : ℝ}, 0 < r → ∀ {ε : ℝ≥0}, (0 : ℝ≥0) < ε →
      let _ : Fintype Q := Fintype.ofFinite Q
      let h : ℝ := ((ε : ℝ) / r) ^ (1 / (q - p))
      let K₀ : ℕ := Nat.floor (r / h ^ p)
      let M : ℕ := Nat.floor (r ^ (1 / p) / h)
      @Metric.coveringNumber (Q → ℝ)
        (pNormMetricSpace (qVecNorm_isPNormMap Q (hp₀.trans hpq) hq₁)).toPseudoEMetricSpace
        ε (pBall Q p r) ≤ ((Nat.card Q * (2 * M + 1) + 1) ^ K₀ : ℕ) ∧
      Real.log ((@Metric.coveringNumber (Q → ℝ)
        (pNormMetricSpace (qVecNorm_isPNormMap Q (hp₀.trans hpq) hq₁)).toPseudoEMetricSpace
        ε (pBall Q p r)).toNat : ℝ) ≤ (K₀ : ℝ) * Real.log (Nat.card Q * (2 * M + 1) + 1)) :=
  ⟨fun 𝕜 I _ ↦ lp_inclusion_uniformContinuous 𝕜 I hp₀ hpq.le hq₁,
   fun 𝕜 _ ↦ lp_inclusion_strict_nat 𝕜 hp₀ hpq,
   fun I _ _ _ ↦ ⟨pConvex_pBall I hp₀ (hpq.le.trans hq₁) 1,
     pBall_one_eq_pConvexHull_single I hp₀ (hpq.le.trans hq₁)⟩,
   fun I _ _ hr _ hε ↦ ⟨pBall_coveringNumber_le I hp₀ hpq hq₁ hr hε,
     pBall_log_coveringNumber_le I hp₀ hpq hq₁ hr hε⟩,
   fun _ _ _ _ Q _ hr _ hε ↦ profiniteProjBall_coveringNumber_le Q hp₀ hpq hq₁ hr hε⟩

end PolyhedralEntropy

end SequenceAndEntropy

/-! ### Section 4: Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Concrete `ℓ^{1/2}_2` quasi-norm functional `z ↦ (√|z.1| + √|z.2|) ^ 2` on `ℝ × ℝ`. -/
noncomputable def ellHalfTwoNormFun (z : ℝ × ℝ) : ℝ := (Real.sqrt |z.1| + Real.sqrt |z.2|) ^ 2

theorem ellHalfTwoNormFun_def :
    ellHalfTwoNormFun = fun z : ℝ × ℝ ↦ (Real.sqrt |z.1| + Real.sqrt |z.2|) ^ 2 := by rfl

@[simp] theorem ellHalfTwoNormFun_apply (z : ℝ × ℝ) :
    ellHalfTwoNormFun z = (Real.sqrt |z.1| + Real.sqrt |z.2|) ^ 2 := by rfl

theorem ellHalfTwoNormFun_isPSubadditiveNormMap :
    IsPSubadditiveNormMap ℝ (1 / 2) ellHalfTwoNormFun := by
  refine ⟨by norm_num, by norm_num, fun z ↦ sq_nonneg _, fun z ↦ ?_, fun c z ↦ ?_, fun x y ↦ ?_⟩
  · simp only [ellHalfTwoNormFun_apply, sq_eq_zero_iff]
    refine ⟨fun h ↦ Prod.ext ?_ ?_, fun h ↦ by simp [h]⟩ <;>
      exact abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp
        (by linarith [Real.sqrt_nonneg |z.1|, Real.sqrt_nonneg |z.2|]))
  · simp only [ellHalfTwoNormFun_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, Real.sqrt_mul (abs_nonneg c), ← mul_add, mul_pow,
      Real.sq_sqrt (abs_nonneg c)]
  · have hrt (w : ℝ × ℝ) : ellHalfTwoNormFun w ^ (1 / 2 : ℝ) =
        Real.sqrt |w.1| + Real.sqrt |w.2| := by
      rw [ellHalfTwoNormFun_apply, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hs (a b : ℝ) : Real.sqrt |a + b| ≤ Real.sqrt |a| + Real.sqrt |b| := by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt (abs_nonneg a), Real.sq_sqrt (abs_nonneg b)]
      linarith [abs_add_le a b, mul_nonneg (Real.sqrt_nonneg |a|) (Real.sqrt_nonneg |b|)]
    rw [hrt, hrt, hrt, Prod.fst_add, Prod.snd_add]; linarith [hs x.1 y.1, hs x.2 y.2]

theorem ellHalfTwoNormFun_isQuasiNormMap : IsQuasiNormMap ℝ 2 ellHalfTwoNormFun :=
  (show (2 : ℝ) ^ (1 / (1 / 2 : ℝ) - 1) = 2 by norm_num) ▸
    ellHalfTwoNormFun_isPSubadditiveNormMap.isQuasiNormMap

theorem ellHalfTwoNormFun_isMaxQuasiNormMap : IsMaxQuasiNormMap ℝ 4 ellHalfTwoNormFun :=
  (show (2 : ℝ) * 2 = 4 by norm_num) ▸ ellHalfTwoNormFun_isQuasiNormMap.isMaxQuasiNormMap

theorem not_isQuasiNormMap_ellHalfTwoNormFun_of_lt_two {K : ℝ} (hK : K < 2) :
    ¬ IsQuasiNormMap ℝ K ellHalfTwoNormFun := fun h ↦ by
  have htri := h.add_le (1, 0) (0, 1); norm_num [ellHalfTwoNormFun_apply] at htri; linarith

theorem not_isMaxQuasiNormMap_ellHalfTwoNormFun_of_lt_four {K : ℝ} (hK : K < 4) :
    ¬ IsMaxQuasiNormMap ℝ K ellHalfTwoNormFun := fun h ↦ by
  have htri := h.add_le (1, 0) (0, 1); norm_num [ellHalfTwoNormFun_apply] at htri; linarith

theorem aokiMaxExponent_four : aokiMaxExponent 4 = 1 / 2 := by
  rw [aokiMaxExponent_def, ite_eq_right_iff.mpr (by norm_num),
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  field_simp [(Real.log_pos one_lt_two).ne']

/-- The `(1 / 2)`-unit ball of `ellHalfTwoNormFun` is `(1 / 2)`-convex but not `1`-convex. -/
theorem ellHalfTwoNormFun_closedBall_pConvex_half_not_one :
    PConvex (1 / 2) {z : ℝ × ℝ | ellHalfTwoNormFun z ≤ 1} ∧
      ¬ PConvex 1 {z : ℝ × ℝ | ellHalfTwoNormFun z ≤ 1} := by
  have hball : {z : ℝ × ℝ | ellHalfTwoNormFun z ≤ 1} =
      {z : ℝ × ℝ | ellHalfTwoNormFun z ^ (1 / 2 : ℝ) ≤ 1} := by
    ext z; simp only [Set.mem_ofPred_eq, ← Real.sqrt_eq_rpow]
    exact ⟨fun hz ↦ (Real.sqrt_le_sqrt hz).trans_eq Real.sqrt_one, fun hz ↦ by
      nlinarith [Real.sqrt_nonneg (ellHalfTwoNormFun z),
        Real.sq_sqrt (ellHalfTwoNormFun_isPSubadditiveNormMap.nonneg z)]⟩
  refine ⟨hball ▸ pConvex_closedBall_of_isPNormMap
    ellHalfTwoNormFun_isPSubadditiveNormMap.isPNormMap_rpow 1, fun hc ↦ ?_⟩
  have hmid := hc (show (1, (0 : ℝ)) ∈ {z | ellHalfTwoNormFun z ≤ 1} by norm_num)
    (show ((0 : ℝ), (1 : ℝ)) ∈ {z | ellHalfTwoNormFun z ≤ 1} by norm_num)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
    add_zero, zero_add, ellHalfTwoNormFun_apply,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hmid
  nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Non-convexity witness on `pBall (Fin 2) (1 / 2) 1`: `(1 / 2)`-convex yet not `1`-convex. -/
theorem pBall_fin_two_pConvex_half_not_one :
    PConvex (1 / 2) (pBall (Fin 2) (1 / 2) 1) ∧ ¬ PConvex 1 (pBall (Fin 2) (1 / 2) 1) := by
  refine ⟨pConvex_pBall (Fin 2) (by norm_num) (by norm_num) 1, fun hc ↦ ?_⟩
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hmid := hc (show e₀ ∈ pBall (Fin 2) (1 / 2) 1 by
      rw [mem_pBall_iff, Fin.sum_univ_two]; norm_num [e₀])
    (show e₁ ∈ pBall (Fin 2) (1 / 2) 1 by rw [mem_pBall_iff, Fin.sum_univ_two]; norm_num [e₁])
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [mem_pBall_iff, Fin.sum_univ_two] at hmid; norm_num [e₀, e₁, ← Real.sqrt_eq_rpow] at hmid
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hmul := mul_le_mul_of_nonneg_right hmid hs.le
  rw [add_mul, inv_mul_cancel₀ hs.ne', one_mul] at hmul; nlinarith [Real.sq_sqrt zero_le_two]

private noncomputable def cantorFirstBitLC : LocallyConstant (ℕ → Bool) Bool :=
  ⟨fun x : ℕ → Bool ↦ x 0, (IsLocallyConstant.iff_continuous _).mpr (continuous_apply 0)⟩

/-- Non-trivial discrete quotient of the Cantor space `ℕ → Bool` separating coordinate `0`. -/
noncomputable def cantorFirstBitQuotient : DiscreteQuotient (ℕ → Bool) :=
  cantorFirstBitLC.discreteQuotient

/-- Concrete profinite covering-number witness on `cantorFirstBitQuotient`. -/
private theorem cantor_profiniteProjBall_coveringNumber_witness :
    let Q := cantorFirstBitQuotient
    let _ : Fintype Q := Fintype.ofFinite Q
    let h : ℝ := ((1 / 2 : ℝ) / 1) ^ (1 / (1 - (1 / 2 : ℝ)))
    let K₀ : ℕ := Nat.floor (1 / h ^ (1 / 2 : ℝ))
    let M : ℕ := Nat.floor ((1 : ℝ) ^ (1 / (1 / 2 : ℝ)) / h)
    Nontrivial Q ∧
    1 < @Metric.coveringNumber (Q → ℝ)
      (pNormMetricSpace (qVecNorm_isPNormMap Q zero_lt_one le_rfl)).toPseudoEMetricSpace
      (1 / 2) (pBall Q (1 / 2) 1) ∧
    @Metric.coveringNumber (Q → ℝ)
      (pNormMetricSpace (qVecNorm_isPNormMap Q zero_lt_one le_rfl)).toPseudoEMetricSpace
      (1 / 2) (pBall Q (1 / 2) 1) ≤ ((Nat.card Q * (2 * M + 1) + 1) ^ K₀ : ℕ) := by
  let Q := cantorFirstBitQuotient; let _ : Fintype Q := Fintype.ofFinite Q
  let q₀ : Q := Q.proj (fun _ ↦ false); let q₁ : Q := Q.proj (fun _ ↦ true)
  have hne : q₀ ≠ q₁ := fun hq ↦ by
    have hl : cantorFirstBitLC.lift q₀ = cantorFirstBitLC.lift q₁ := congrArg _ hq
    change (cantorFirstBitLC.lift ∘ cantorFirstBitLC.discreteQuotient.proj) (fun _ ↦ false) =
      (cantorFirstBitLC.lift ∘ cantorFirstBitLC.discreteQuotient.proj) (fun _ ↦ true) at hl
    rw [cantorFirstBitLC.lift_comp_proj] at hl; exact Bool.false_ne_true hl
  let m := pNormMetricSpace (qVecNorm_isPNormMap Q zero_lt_one le_rfl)
  let N := @Metric.coveringNumber (Q → ℝ) m.toPseudoEMetricSpace (1 / 2) (pBall Q (1 / 2) 1)
  have hupp : N ≤ _ := (profiniteProjBall_coveringNumber_le Q (p := 1 / 2) (q := 1)
    (by norm_num) (by norm_num) le_rfl zero_lt_one (ε := (1 / 2 : ℝ≥0)) (by norm_num)).1
  refine ⟨⟨⟨q₀, q₁, hne⟩⟩, ?_, hupp⟩
  change 1 < N; by_contra hle; push Not at hle
  obtain ⟨C, _, _, hC_cov, hC_card⟩ := @Metric.exists_set_encard_eq_coveringNumber (Q → ℝ)
    m.toPseudoEMetricSpace _ _ (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hupp)
  classical
  let e₀ : Q → ℝ := Pi.single q₀ 1; let e₁ : Q → ℝ := Pi.single q₀ (-1)
  have hmem (r : ℝ) (hr : |r| ^ (1 / 2 : ℝ) ≤ 1) : Pi.single q₀ r ∈ pBall Q (1 / 2) 1 := by
    rw [mem_pBall_iff, Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [hq])
      (absurd (Finset.mem_univ q₀))]; simpa using hr
  obtain ⟨c₀, hc₀C, hc₀d⟩ := hC_cov (hmem 1 (by norm_num))
  obtain ⟨c₁, hc₁C, hc₁d⟩ := hC_cov (hmem (-1) (by norm_num))
  have hc_eq : c₀ = c₁ := by_contra fun hne_c ↦ by
    have h2 := ((Set.encard_pair hne_c).symm ▸ Set.encard_le_encard
      (Set.insert_subset_iff.mpr ⟨hc₀C, Set.singleton_subset_iff.mpr hc₁C⟩)).trans
      (hC_card.trans_le hle); norm_num at h2
  subst hc_eq
  have hdl (v) (hv : @edist (Q → ℝ) m.toPseudoMetricSpace.toEDist v c₀ ≤ (1 / 2 : ℝ≥0)) :
      @dist (Q → ℝ) m.toDist v c₀ ≤ 1 / 2 :=
    (ENNReal.ofReal_le_iff_le_toReal (b := (1 / 2 : ℝ≥0)) ENNReal.coe_ne_top).mp hv
  have htri := @dist_triangle (Q → ℝ) m.toPseudoMetricSpace e₀ c₀ e₁
  rw [@dist_comm (Q → ℝ) m.toPseudoMetricSpace c₀ e₁] at htri
  have hdist2 : @dist (Q → ℝ) m.toDist e₀ e₁ = 2 := by
    change ∑ q : Q, |(e₀ - e₁) q| ^ (1 : ℝ) = 2
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [e₀, e₁, hq])
      (absurd (Finset.mem_univ q₀))]; norm_num [e₀, e₁]
  linarith [hdl _ hc₀d, hdl _ hc₁d]

end Witnesses

end PaperLib.Condensed.NuclearLiquidAccessible
