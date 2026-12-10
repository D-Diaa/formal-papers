module

public import CslibFrontier.Probability.StatisticalDistance
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.OracleLog

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Bipartite Graph Lemmas and Single-Query Hitting Distributions

This module establishes two key ingredients for the Barak–Mahmoody '09 arbitrary-round attack on
seminormal ROM key-agreement protocols:

1. **Weighted Bipartite Graph Characterization** (`bmGraph_minDegree_ge`,
   `bmGraph_query_cond_left_le`, `bmGraph_query_cond_right_le`, `bmGraph_dist_filter_le`):
   in any nonnegatively weighted bipartite graph with total edge weight `WE > 0` where every
   vertex's missing-edge weight is at most `η * WE`, every vertex has weighted degree at least
   `(1 - 2 * η)` times the opposite side's total weight, conditioning on edges shifts any
   distribution by at most `2 * η` in statistical distance (via
   `Cslib.Probability.PMF.dist_filter`), and any `δ`-light event conditioned on a neighbor has
   conditional weight at most `δ / (1 - 2 * η) ^ 2`.
2. **Oracle-Independent First-Query Distribution (`roFirstQueryProb`)**: any oracle program
   satisfying `ProbOracleComp.IsQueryBounded 1` has an oracle-independent query distribution
   `roFirstQueryProb prog q` whose sum over any `S : Finset Query` equals the exact probability
   that `roRunLog H prog` hits `S` against every fixed oracle `H`.

## References

- B. Barak and M. Mahmoody, *Merkle Puzzles Are Optimal — An O(n²)-Query Attack on Any Key
  Exchange from a Random Oracle*, CRYPTO 2009, LNCS, pp. 374–390,
  doi:10.1007/978-3-642-03356-8_22, OpenAlex:W2100993438.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.KeyExchange

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Weighted Bipartite Graph Lemmas -/

section BipartiteGraph

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Splitting the total edge weight `WE` by adjacency to a vertex `a₀` gives upper/lower bounds on
the adjacent and non-adjacent parts. -/
private theorem bmGraph_edge_split_bounds
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (a₀ : α) (b₀ : β)
    (hb₀ : ∀ b, (∑ a, if E a b₀ then w a else 0) ≤ ∑ a, if E a b then w a else 0) :
    let W := ∑ a, w a
    let U := ∑ b, u b
    let dA := ∑ b, if E a₀ b then u b else 0
    let dB := fun b => ∑ a, if E a b then w a else 0
    let WE := ∑ a, ∑ b, if E a b then w a * u b else 0
    let WE_a := ∑ b, if E a₀ b then u b * dB b else 0
    let Wnot_a := ∑ b, if ¬ E a₀ b then u b * dB b else 0
    WE_a + Wnot_a = WE ∧ WE_a ≤ dA * W ∧ (U - dA) * dB b₀ ≤ Wnot_a := by
  intro W U dA dB WE WE_a Wnot_a
  have hdB_le (b : β) : dB b ≤ W := Finset.sum_le_sum fun a _ => by split_ifs <;> simp [hw a]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    have h1 : (∑ b, ((if E a₀ b then u b * dB b else 0) +
        (if ¬ E a₀ b then u b * dB b else 0))) = ∑ b, u b * dB b :=
      Finset.sum_congr rfl fun b _ => by by_cases h : E a₀ b <;> simp [h]
    rw [h1]
    have h2 : (∑ b, u b * dB b) = ∑ b, ∑ a, if E a b then w a * u b else 0 :=
      Finset.sum_congr rfl fun b _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [h2, Finset.sum_comm]
  · calc WE_a ≤ ∑ b, if E a₀ b then u b * W else 0 := Finset.sum_le_sum fun b _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_left (hdB_le b) (hu b)
            · exact le_rfl
      _ = dA * W := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  · have hsub : U - dA = ∑ b, if ¬ E a₀ b then u b else 0 := by
      have : dA + (∑ b, if ¬ E a₀ b then u b else 0) = U := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by by_cases h : E a₀ b <;> simp [h]
      linarith
    rw [hsub, Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => by
      split_ifs
      · simp
      · exact mul_le_mul_of_nonneg_left (hb₀ b) (hu b)

/-- One-sided step of `bmGraph_minDegree_ge` when `dA a₀ * W ≤ dB b₀ * U`. -/
private theorem bmGraph_minDegree_step
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b)
    (η : ℝ) (hη0 : 0 ≤ η)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (a₀ : α) (b₀ : β)
    (hb₀ : ∀ b, (∑ a, if E a b₀ then w a else 0) ≤ ∑ a, if E a b then w a else 0)
    (hcmp : (∑ b, if E a₀ b then u b else 0) * (∑ a, w a) ≤
      (∑ a, if E a b₀ then w a else 0) * (∑ b, u b)) :
    (1 - 2 * η) * (∑ b, u b) ≤ (∑ b, if E a₀ b then u b else 0) ∧
      (1 - 2 * η) * (∑ a, w a) ≤ (∑ a, if E a b₀ then w a else 0) := by
  let W := ∑ a, w a
  let U := ∑ b, u b
  let dA := ∑ b, if E a₀ b then u b else 0
  let dB := fun b => ∑ a, if E a b then w a else 0
  let WE := ∑ a, ∑ b, if E a b then w a * u b else 0
  let WE_a := ∑ b, if E a₀ b then u b * dB b else 0
  let Wnot_a := ∑ b, if ¬ E a₀ b then u b * dB b else 0
  have hdB_nn (b : β) : 0 ≤ dB b := Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hw a]
  have ⟨hsum_split, hWE_a_le, hWnot_ge⟩ :
      WE_a + Wnot_a = WE ∧ WE_a ≤ dA * W ∧ (U - dA) * dB b₀ ≤ Wnot_a :=
    bmGraph_edge_split_bounds w u E hw hu a₀ b₀ hb₀
  have hWE_a_nn : 0 ≤ WE_a :=
    Finset.sum_nonneg fun b _ => by split_ifs <;> [exact mul_nonneg (hu b) (hdB_nn b); exact le_rfl]
  have hWnot_nn : 0 ≤ Wnot_a :=
    Finset.sum_nonneg fun b _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hu b) (hdB_nn b)]
  have hU_pos : 0 < U := by
    by_contra hle; push Not at hle
    have hu0 : ∀ b, u b = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hu x).mp
        (le_antisymm hle (Finset.sum_nonneg fun x _ => hu x)) b (Finset.mem_univ b)
    have hWE0 : WE = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun b _ => by simp [hu0 b]
    linarith
  have hdA_ge : (1 - 2 * η) * U ≤ dA := by
    by_contra hlt; push Not at hlt
    have hdA_nn : 0 ≤ dA := Finset.sum_nonneg fun b _ => by split_ifs <;> simp [hu b]
    have h2η_lt : 2 * η < 1 := by nlinarith
    have hWnot_le : Wnot_a ≤ η * WE := hA a₀
    by_cases hb0 : dB b₀ = 0
    · have hWE_a0 : WE_a = 0 := le_antisymm (by nlinarith) hWE_a_nn
      nlinarith
    · have hb_pos : 0 < dB b₀ := lt_of_le_of_ne (hdB_nn b₀) (Ne.symm hb0)
      have hstrict : 2 * η * WE_a < Wnot_a := by nlinarith
      nlinarith
  refine ⟨hdA_ge, ?_⟩
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun a _ => hw a
  have h1 := mul_le_mul_of_nonneg_right hdA_ge hW_nn
  exact le_of_mul_le_mul_right (show (1 - 2 * η) * W * U ≤ dB b₀ * U by linarith) hU_pos

/-- **Weighted Bipartite Graph Min-Degree Lemma** (Barak–Mahmoody '09): if every vertex's
non-adjacent weighted degree sum is at most `η * WE`, then every vertex has weighted degree at
least `(1 - 2 * η)` times the opposite side's total weight. -/
theorem bmGraph_minDegree_ge
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b)
    (η : ℝ) (hη0 : 0 ≤ η)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (hB : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
      η * (∑ a, ∑ b', if E a b' then w a * u b' else 0)) :
    (∀ a, (1 - 2 * η) * (∑ b, u b) ≤ ∑ b, if E a b then u b else 0) ∧
      (∀ b, (1 - 2 * η) * (∑ a, w a) ≤ ∑ a, if E a b then w a else 0) := by
  have hneA : (Finset.univ : Finset α).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hWE_pos
  have hneB : (Finset.univ : Finset β).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hWE_pos
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ
    (fun a => ∑ b, if E a b then u b else 0) hneA
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_min_image Finset.univ
    (fun b => ∑ a, if E a b then w a else 0) hneB
  rcases le_total ((∑ b, if E a₀ b then u b else 0) * (∑ a, w a))
      ((∑ a, if E a b₀ then w a else 0) * (∑ b, u b)) with hle | hge
  · have ⟨h1, h2⟩ := bmGraph_minDegree_step w u E hw hu η hη0 hWE_pos hA a₀ b₀
      (fun b => hb₀ b (Finset.mem_univ b)) hle
    exact ⟨fun a => h1.trans (ha₀ a (Finset.mem_univ a)),
      fun b => h2.trans (hb₀ b (Finset.mem_univ b))⟩
  · have hWE_swap : 0 < ∑ b, ∑ a, if E a b then u b * w a else 0 := by
      rw [Finset.sum_comm]
      exact hWE_pos.trans_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        split_ifs <;> ring)
    have hB_swap : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
        η * (∑ b', ∑ a, if E a b' then u b' * w a else 0) := fun b => by
      refine (hB b).trans_eq (congrArg (η * ·) ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    have ⟨h2, h1⟩ := bmGraph_minDegree_step u w (fun b a => E a b) hu hw η hη0 hWE_swap hB_swap
      b₀ a₀ (fun a => ha₀ a (Finset.mem_univ a)) hge
    exact ⟨fun a => h1.trans (ha₀ a (Finset.mem_univ a)),
      fun b => h2.trans (hb₀ b (Finset.mem_univ b))⟩

/-- **Query-Conditioning Bound (Left Side)**: in a bipartite graph with min-degree parameter `η`
(`2 * η < 1`), any `δ`-light event `S` on `α` conditioned on edges incident to `b` has total
weight at most `(δ / (1 - 2 * η) ^ 2) * dB b`. -/
theorem bmGraph_query_cond_left_le
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b)
    (η δ : ℝ) (hη0 : 0 ≤ η) (hη : 2 * η < 1) (hδ : 0 ≤ δ)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (hB : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
      η * (∑ a, ∑ b', if E a b' then w a * u b' else 0))
    (S : α → Prop) [∀ a, Decidable (S a)]
    (hS : (∑ a, if S a then w a * (∑ b, if E a b then u b else 0) else 0) ≤
      δ * (∑ a, ∑ b, if E a b then w a * u b else 0))
    (b : β) :
    (∑ a, if S a ∧ E a b then w a else 0) ≤
      (δ / (1 - 2 * η) ^ 2) * (∑ a, if E a b then w a else 0) := by
  have ⟨hdA, hdB⟩ := bmGraph_minDegree_ge w u E hw hu η hη0 hWE_pos hA hB
  let W := ∑ a, w a
  let U := ∑ b, u b
  let WE := ∑ a, ∑ b, if E a b then w a * u b else 0
  have h1m : 0 < 1 - 2 * η := by linarith
  have hWE_le : WE ≤ W * U := by
    have : W * U = ∑ a, ∑ b, w a * u b := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [this]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw a) (hu b)]
  have hU_pos : 0 < U := by
    by_contra h; push Not at h
    have hU0 : U = 0 := le_antisymm h (Finset.sum_nonneg fun b _ => hu b)
    linarith [show WE ≤ 0 by simpa [hU0] using hWE_le]
  have hS_le1 : (∑ a, if S a ∧ E a b then w a else 0) ≤ ∑ a, if S a then w a else 0 :=
    Finset.sum_le_sum fun a _ => by
      by_cases h1 : S a <;> by_cases h2 : E a b <;> simp [h1, h2, hw a]
  have hS_mul : ((1 - 2 * η) * U) * (∑ a, if S a then w a else 0) ≤ δ * (W * U) := by
    calc ((1 - 2 * η) * U) * (∑ a, if S a then w a else 0)
        = ∑ a, if S a then w a * ((1 - 2 * η) * U) else 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ ≤ ∑ a, if S a then w a * (∑ b', if E a b' then u b' else 0) else 0 :=
            Finset.sum_le_sum fun a _ => by
              split_ifs
              · exact mul_le_mul_of_nonneg_left (hdA a) (hw a)
              · exact le_rfl
      _ ≤ δ * WE := hS
      _ ≤ δ * (W * U) := mul_le_mul_of_nonneg_left hWE_le hδ
  have hS_W : (1 - 2 * η) * (∑ a, if S a then w a else 0) ≤ δ * W :=
    le_of_mul_le_mul_right (by linarith) hU_pos
  have hfin : (1 - 2 * η) ^ 2 * (∑ a, if S a ∧ E a b then w a else 0) ≤
      δ * (∑ a, if E a b then w a else 0) := by
    have h1 := mul_le_mul_of_nonneg_left (hS_le1.trans ((le_div_iff₀' h1m).mpr hS_W))
      (sq_nonneg (1 - 2 * η))
    have h2 : (1 - 2 * η) ^ 2 * (δ * W / (1 - 2 * η)) = δ * ((1 - 2 * η) * W) := by field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hdB b) hδ)
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos h1m 2)]; exact hfin

/-- **Query-Conditioning Bound (Right Side)**: symmetric to `bmGraph_query_cond_left_le`. -/
theorem bmGraph_query_cond_right_le
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b)
    (η δ : ℝ) (hη0 : 0 ≤ η) (hη : 2 * η < 1) (hδ : 0 ≤ δ)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (hB : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
      η * (∑ a, ∑ b', if E a b' then w a * u b' else 0))
    (S : β → Prop) [∀ b, Decidable (S b)]
    (hS : (∑ b, if S b then u b * (∑ a, if E a b then w a else 0) else 0) ≤
      δ * (∑ a, ∑ b, if E a b then w a * u b else 0))
    (a : α) :
    (∑ b, if S b ∧ E a b then u b else 0) ≤
      (δ / (1 - 2 * η) ^ 2) * (∑ b, if E a b then u b else 0) := by
  have hWE_eq : (∑ a, ∑ b, if E a b then w a * u b else 0) =
      ∑ b, ∑ a, if E a b then u b * w a else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hWE_eq] at hWE_pos hA hB hS
  exact bmGraph_query_cond_left_le u w (fun b a => E a b) hu hw η δ hη0 hη hδ hWE_pos hB hA S hS a

/-- **Statistical Distance Conditioning Bound** (via `Cslib.Probability.PMF.dist_filter`):
if `p : PMF α` is proportional to `w`, then conditioning `p` on `{a | E a b}` shifts `p` by at most
`2 * η` in statistical distance. -/
theorem bmGraph_dist_filter_le
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b)
    (η : ℝ) (hη0 : 0 ≤ η) (hη : 2 * η < 1)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (hB : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
      η * (∑ a, ∑ b', if E a b' then w a * u b' else 0))
    (p : PMF α) (hp : ∀ a, (p a).toReal = w a / (∑ a', w a')) (b : β) :
    ∃ (he : ∃ a ∈ {a | E a b}, a ∈ p.support),
      dist p (p.filter {a | E a b} he) ≤ 2 * η := by
  have ⟨_, hdB⟩ := bmGraph_minDegree_ge w u E hw hu η hη0 hWE_pos hA hB
  have hW_pos : 0 < ∑ a, w a := by
    by_contra h; push Not at h
    have hW0 : ∑ a, w a = 0 := le_antisymm h (Finset.sum_nonneg fun a _ => hw a)
    have hw0 : ∀ a, w a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw x).mp hW0 a (Finset.mem_univ a)
    have hWE0 : (∑ a, ∑ b, if E a b then w a * u b else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun _ _ => by simp [hw0 a]
    linarith
  have hdB_pos : 0 < ∑ a, if E a b then w a else 0 := lt_of_lt_of_le (by nlinarith) (hdB b)
  have he : ∃ a ∈ {a | E a b}, a ∈ p.support := by
    by_contra hnone; push Not at hnone
    have hz : (∑ a, if E a b then w a else 0) = 0 := Finset.sum_eq_zero fun a _ => by
      split_ifs with hE
      · have hp0 : (p a).toReal = 0 := by
          rw [(PMF.apply_eq_zero_iff _ _).mpr (hnone a hE), ENNReal.toReal_zero]
        rw [hp a, div_eq_zero_iff] at hp0
        exact hp0.resolve_right hW_pos.ne'
      · rfl
    linarith
  refine ⟨he, ?_⟩
  rw [Cslib.Probability.PMF.dist_filter p {a | E a b} he,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum : (∑ a, if a ∈ ({a | E a b} : Set α)ᶜ then (p a).toReal else 0) =
      1 - (∑ a, if E a b then w a else 0) / (∑ a', w a') := by
    have h1 : (∑ a, if a ∈ ({a | E a b} : Set α)ᶜ then (p a).toReal else 0) +
        (∑ a, if E a b then (p a).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc (∑ a, ((if a ∈ ({a | E a b} : Set α)ᶜ then (p a).toReal else 0) +
              (if E a b then (p a).toReal else 0)))
          = ∑ a, (p a).toReal := Finset.sum_congr rfl fun a _ => by by_cases h : E a b <;> simp [h]
        _ = 1 := by
            rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
              show (∑ a, p a) = 1 from by simpa [tsum_fintype] using p.tsum_coe, ENNReal.toReal_one]
    have h2 : (∑ a, if E a b then (p a).toReal else 0) =
        (∑ a, if E a b then w a else 0) / (∑ a', w a') := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [hp a]
    linarith
  have hdiv : 1 - 2 * η ≤ (∑ a, if E a b then w a else 0) / (∑ a', w a') :=
    (le_div_iff₀ hW_pos).mpr (hdB b)
  refine (Finset.sum_congr rfl fun _ _ => by congr 1).le.trans (hsum.le.trans ?_)
  linarith

end BipartiteGraph

/-! ### Oracle-Independent First-Query Distribution for `IsQueryBounded 1` -/

section FirstQueryProb

variable {Query Digest α : Type}

/-- Running `roLogHandler H` from an initial log `init` prepends `init` to the recorded log. -/
theorem roRunLog_from_init (H : Query → Digest) (prog : ProbOracleComp (ROSpec Query Digest) α)
    (init : List (Query × Digest)) :
    ProbOracleComp.runWith (roLogHandler H) prog init =
      (roRunLog H prog).map fun (a, tr) => (a, init ++ tr) := by
  have hmap := ProbOracleComp.runWith_map_state (roLogHandler H) (roLogHandler H)
    (fun log => init ++ log)
    (fun q log => by simp [roLogHandler, PMF.pure_map, List.append_assoc]) prog []
  simpa [roRunLog] using hmap.symm

/-- A `0`-query-bounded program produces an empty log on every supported execution. -/
theorem roRunLog_eq_nil_of_isQueryBounded_zero (H : Query → Digest)
    {prog : ProbOracleComp (ROSpec Query Digest) α} (h0 : prog.IsQueryBounded 0)
    {a : α} {tr : List (Query × Digest)} (hmem : (a, tr) ∈ (roRunLog H prog).support) :
    tr = [] :=
  List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (roRunLog_length_le_of_isQueryBounded H h0 hmem))

/-- Evaluating `roRunLog H` on a private sample step `liftBind (.inl n) cont`. -/
private theorem roRunLog_liftBind_inl (H : Query → Digest) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (ROSpec Query Digest) α) :
    roRunLog H (PFunctor.FreeM.liftBind (Sum.inl n) cont) =
      (ProbComp.unifOracle n).bind fun a => roRunLog H (cont a) := by
  change ((ProbComp.unifOracle n).map (·, ([] : List (Query × Digest)))).bind
      (fun first => ProbOracleComp.runWith (roLogHandler H) (cont first.1) first.2) = _
  rw [PMF.bind_map]; rfl

/-- Evaluating `roRunLog H` on an external query step `liftBind (.inr q₀) cont`. -/
private theorem roRunLog_liftBind_inr (H : Query → Digest) (q₀ : Query)
    (cont : Digest → ProbOracleComp (ROSpec Query Digest) α) :
    roRunLog H (PFunctor.FreeM.liftBind (Sum.inr q₀) cont) =
      (roRunLog H (cont (H q₀))).map fun (a, tr) => (a, [(q₀, H q₀)] ++ tr) := by
  change (roLogHandler H q₀ []).bind
      (fun first => ProbOracleComp.runWith (roLogHandler H) (cont first.1) first.2) = _
  simp only [roLogHandler, List.nil_append, PMF.pure_bind]
  exact roRunLog_from_init H (cont (H q₀)) [(q₀, H q₀)]

/-- Oracle-independent distribution of the first (and only, when `IsQueryBounded 1`) external
query made by a `ProbOracleComp`. -/
@[expose] noncomputable def roFirstQueryProb [DecidableEq Query] :
    ProbOracleComp (ROSpec Query Digest) α → Query → ℝ≥0∞
  | .pure _, _ => 0
  | .liftBind (.inl n) cont, q =>
      ∑ a : Fin (n + 1), ProbComp.unifOracle n a * roFirstQueryProb (cont a) q
  | .liftBind (.inr q₀) _, q => if q = q₀ then 1 else 0

/-- Total mass of `roFirstQueryProb` over all queries is at most `1`. -/
theorem roFirstQueryProb_sum_le_one [Fintype Query] [DecidableEq Query]
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ∑ q : Query, roFirstQueryProb prog q ≤ 1 := by
  induction prog with
  | pure _ => simp [roFirstQueryProb]
  | liftBind op cont ih =>
    cases op with
    | inl n =>
      simp only [roFirstQueryProb]
      rw [Finset.sum_comm]
      calc ∑ a : Fin (n + 1), ∑ q : Query, ProbComp.unifOracle n a * roFirstQueryProb (cont a) q
          = ∑ a : Fin (n + 1), ProbComp.unifOracle n a * ∑ q : Query, roFirstQueryProb (cont a) q :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ a : Fin (n + 1), ProbComp.unifOracle n a * 1 :=
              Finset.sum_le_sum fun a _ => mul_le_mul_right (ih a) _
        _ = 1 := by
              simp only [mul_one]
              simpa [tsum_fintype] using (ProbComp.unifOracle n).tsum_coe
    | inr q₀ =>
      simp [roFirstQueryProb]

/-- Every entry `roFirstQueryProb prog q` is finite (`≠ ⊤`). -/
theorem roFirstQueryProb_ne_top [Finite Query] [DecidableEq Query]
    (prog : ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb prog q ≠ ⊤ := by
  have := Fintype.ofFinite Query
  have hle : roFirstQueryProb prog q ≤ 1 :=
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q)).trans
      (roFirstQueryProb_sum_le_one prog)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

/-- A `0`-query-bounded program has `roFirstQueryProb = 0`. -/
theorem roFirstQueryProb_eq_zero_of_isQueryBounded_zero [DecidableEq Query]
    {prog : ProbOracleComp (ROSpec Query Digest) α} (h0 : prog.IsQueryBounded 0) (q : Query) :
    roFirstQueryProb prog q = 0 := by
  induction prog with
  | pure _ => rfl
  | liftBind op cont ih =>
    cases op with
    | inl n =>
      have hcont : ∀ a, ProbOracleComp.IsQueryBounded (cont a) 0 := fun a => by
        have h := (OracleComp.IsCostBounded.liftBind_iff.mp h0).2 a
        simpa [ProbOracleComp.IsQueryBounded] using h
      simp [roFirstQueryProb, fun a => ih a (hcont a)]
    | inr q₀ =>
      have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
      simp at hle

/-- Real-valued sum of `roFirstQueryProb` is bounded by the program's query budget `b` (for any
`b`, in particular `b = 0` or `b = 1`). -/
theorem roFirstQueryProb_sum_toReal_le [Fintype Query] [DecidableEq Query]
    {prog : ProbOracleComp (ROSpec Query Digest) α} {b : ℕ} (hb : prog.IsQueryBounded b) :
    (∑ q : Query, (roFirstQueryProb prog q).toReal) ≤ (b : ℝ) := by
  cases b with
  | zero =>
    simp [roFirstQueryProb_eq_zero_of_isQueryBounded_zero hb]
  | succ b' =>
    rw [← ENNReal.toReal_sum (fun q _ => roFirstQueryProb_ne_top prog q)]
    have h1 : (∑ q : Query, roFirstQueryProb prog q).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (roFirstQueryProb_sum_le_one prog)
    have h2 : (1 : ℝ) ≤ ((b' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos b'
    linarith

/-- **Oracle-Independent Hitting Law (`IsQueryBounded 1`)**: for any program making at most `1`
external query, its probability of hitting any set `S : Finset Query` against any fixed oracle `H`
equals `∑ q ∈ S, roFirstQueryProb prog q`. -/
theorem roRunLog_hit_of_isQueryBounded_one [DecidableEq Query]
    (H : Query → Digest) {prog : ProbOracleComp (ROSpec Query Digest) α}
    (h1 : prog.IsQueryBounded 1) (S : Finset Query) :
    (roRunLog H prog).toOuterMeasure {p | ∃ q ∈ roLogQueries p.2, q ∈ S} =
      ∑ q ∈ S, roFirstQueryProb prog q := by
  induction prog with
  | pure a =>
    have hpure : roRunLog H (PFunctor.FreeM.pure a) = PMF.pure (a, []) := by
      unfold roRunLog; rw [ProbOracleComp.runWith_eq_run_interpret]; rfl
    rw [hpure, PMF.toOuterMeasure_pure_apply]
    simp [roFirstQueryProb, roLogQueries]
  | liftBind op cont ih =>
    cases op with
    | inl n =>
      have hcont : ∀ a, ProbOracleComp.IsQueryBounded (cont a) 1 := fun a => by
        have h := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 a
        simpa [ProbOracleComp.IsQueryBounded] using h
      rw [roRunLog_liftBind_inl, PMF.toOuterMeasure_bind_apply, tsum_fintype]
      simp_rw [fun a => ih a (hcont a), Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => rfl
    | inr q₀ =>
      have hcont0 : ProbOracleComp.IsQueryBounded (cont (H q₀)) 0 := by
        have h := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (H q₀)
        simpa [ProbOracleComp.IsQueryBounded] using h
      rw [roRunLog_liftBind_inr, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
      have hterm (p : α × List (Query × Digest)) :
          Set.indicator ((fun x : α × List (Query × Digest) => (x.1, [(q₀, H q₀)] ++ x.2)) ⁻¹'
            {x | ∃ q ∈ roLogQueries x.2, q ∈ S}) (roRunLog H (cont (H q₀))) p =
          if q₀ ∈ S then (roRunLog H (cont (H q₀))) p else 0 := by
        by_cases hmem : p ∈ (roRunLog H (cont (H q₀))).support
        · have hnil : p.2 = [] := roRunLog_eq_nil_of_isQueryBounded_zero H hcont0 hmem
          have hq : roLogQueries ((q₀, H q₀) :: p.2) = {q₀} := by simp [hnil, roLogQueries]
          by_cases hS : q₀ ∈ S
          · simp [hq, hS]
          · simp [hq, hS]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
      simp_rw [hterm]
      by_cases hS : q₀ ∈ S
      · simp [hS, (roRunLog H (cont (H q₀))).tsum_coe, roFirstQueryProb]
      · simp [hS, roFirstQueryProb]

/-- Real-valued version of `roRunLog_hit_of_isQueryBounded_one`. -/
theorem roRunLog_hit_toReal_of_isQueryBounded_one [Finite Query] [DecidableEq Query]
    (H : Query → Digest) {prog : ProbOracleComp (ROSpec Query Digest) α}
    (h1 : prog.IsQueryBounded 1) (S : Finset Query) :
    ((roRunLog H prog).toOuterMeasure {p | ∃ q ∈ roLogQueries p.2, q ∈ S}).toReal =
      ∑ q ∈ S, (roFirstQueryProb prog q).toReal := by
  rw [roRunLog_hit_of_isQueryBounded_one H h1 S,
    ENNReal.toReal_sum fun q _ => roFirstQueryProb_ne_top prog q]

end FirstQueryProb

end PaperLib.InformationTheory.Cryptography.KeyExchange
