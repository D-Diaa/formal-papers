/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Poláčik–Quittner–Souplet Metric Doubling Lemma

This module proves the Poláčik–Quittner–Souplet metric doubling lemma on complete metric spaces:
given a complete metric space `(X, d)`, subsets `D ⊆ Σ ⊆ X` with `Σ` closed and `Γ := Σ \ D`, a
positive function `M : D → ℝ` bounded above on every compact subset of `D`, and a scale parameter
`k > 0`, any point `y ∈ D` satisfying `2 * k < M y * dist(y, Γ)` yields a doubling point `x ∈ D`
satisfying `2 * k < M x * dist(x, Γ)`, `M y ≤ M x`, and `M z ≤ 2 * M x` for every
`z ∈ D ∩ closedBall x (k / M x)`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Metric.exists_doubling_point_of_lt_mul_infDist`: Poláčik–Quittner–Souplet doubling lemma on
  complete metric spaces for `M : D → ℝ` bounded above on compact subsets of `D`.
* `Metric.exists_doubling_point_of_lt_mul_infDist_compl`: specialization to `Σ = Set.univ`, where
  `Γ = Dᶜ`.
* `Metric.not_exists_doubling_point_without_complete`: completeness necessity counterexample on
  `(0, 2) ⊂ ℝ`.

## References

* P. Poláčik, P. Quittner, and P. Souplet, *Singularity and decay estimates in superlinear
  problems via Liouville-type theorems. I. Elliptic equations and systems*, Duke Math. J.
  **139** (2007), no. 3, 555–579, `doi:10.1215/s0012-7094-07-13935-8`, Lemma 5.1.

## Tags

metric space, doubling lemma, complete metric space, blow-up
-/

public section

noncomputable section

open Filter Set Topology

namespace Metric

section DoublingLemma

variable {X : Type*} [MetricSpace X]

/-- **Poláčik–Quittner–Souplet doubling lemma** on a complete metric space `(X, d)`.

Given a complete metric space `(X, d)`, subsets `D ⊆ Σ ⊆ X` with `Σ` closed (`Γ := Σ \ D`),
a positive function `M : D → ℝ` bounded above on every compact subset of `D`, and a parameter
`k > 0`: if `y ∈ D` satisfies `2 * k < M ⟨y, hyD⟩ * Metric.infDist y Γ`, then there exists
`x ∈ D` such that
1. `2 * k < M ⟨x, hxD⟩ * Metric.infDist x Γ`,
2. `M ⟨y, hyD⟩ ≤ M ⟨x, hxD⟩`, and
3. `M ⟨z, hzD⟩ ≤ 2 * M ⟨x, hxD⟩` for all `z ∈ D ∩ Metric.closedBall x (k / M ⟨x, hxD⟩)`. -/
theorem exists_doubling_point_of_lt_mul_infDist [CompleteSpace X] {D Sigma : Set X}
    (hDSigma : D ⊆ Sigma) (hSigma : IsClosed Sigma) (M : D → ℝ) (hMpos : ∀ x : D, 0 < M x)
    (hMbdd : ∀ K : Set X, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ x : D, x.1 ∈ K → M x ≤ B)
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M ⟨y, hyD⟩ * infDist y (Sigma \ D)) :
    ∃ (x : X) (hxD : x ∈ D),
      2 * k < M ⟨x, hxD⟩ * infDist x (Sigma \ D) ∧
      M ⟨y, hyD⟩ ≤ M ⟨x, hxD⟩ ∧
      ∀ (z : X) (hzD : z ∈ D), z ∈ closedBall x (k / M ⟨x, hxD⟩) →
        M ⟨z, hzD⟩ ≤ 2 * M ⟨x, hxD⟩ := by
  classical
  set Gamma : Set X := Sigma \ D
  by_contra! hfail
  -- Step 1: assuming no doubling point exists, construct an iterative doubling step on `D`.
  have hstep : ∀ p : D,
      2 * k < M p * infDist p.1 Gamma →
      M ⟨y, hyD⟩ ≤ M p →
      ∃ q : D,
        q.1 ∈ closedBall p.1 (k / M p) ∧
        2 * M p < M q ∧
        2 * k < M q * infDist q.1 Gamma ∧
        M ⟨y, hyD⟩ ≤ M q := by
    intro p hxdist hxge
    obtain ⟨z, hzD, hzcb, hzgt⟩ := hfail p.1 p.2 hxdist hxge
    refine ⟨⟨z, hzD⟩, hzcb, hzgt, ?_, hxge.trans (by linarith [hMpos p])⟩
    have hdxz : dist p.1 z ≤ k / M p := by simpa [dist_comm] using mem_closedBall.mp hzcb
    have hinf : infDist p.1 Gamma ≤ infDist z Gamma + dist p.1 z := infDist_le_infDist_add_dist
    have hmx : 0 < M p := hMpos p
    have hmul : k < M p * infDist z Gamma := by
      have h1 : M p * dist p.1 z ≤ k := by
        calc M p * dist p.1 z ≤ M p * (k / M p) := mul_le_mul_of_nonneg_left hdxz hmx.le
          _ = k := mul_div_cancel₀ k hmx.ne'
      have h2 : M p * infDist p.1 Gamma ≤ M p * infDist z Gamma + M p * dist p.1 z := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hinf hmx.le
      linarith
    have hinfz_pos : 0 < infDist z Gamma :=
      pos_of_mul_pos_right (lt_trans hk hmul) hmx.le
    exact (by linarith : 2 * k < (2 * M p) * infDist z Gamma).trans
      (mul_lt_mul_of_pos_right hzgt hinfz_pos)
  -- Step 2: iterate the step to build a geometrically contracting Cauchy sequence in `D`.
  let step : D → D := fun p ↦
    if h : 2 * k < M p * infDist p.1 Gamma ∧ M ⟨y, hyD⟩ ≤ M p then
      (hstep p h.1 h.2).choose
    else p
  let seq : ℕ → D := Nat.rec ⟨y, hyD⟩ (fun _ p ↦ step p)
  have hseq_inv : ∀ n : ℕ,
      2 * k < M (seq n) * infDist (seq n).1 Gamma ∧ M ⟨y, hyD⟩ ≤ M (seq n) := by
    intro n
    induction n with
    | zero => exact ⟨hy, le_rfl⟩
    | succ n ih =>
      change 2 * k < M (step (seq n)) * infDist (step (seq n)).1 Gamma ∧
        M ⟨y, hyD⟩ ≤ M (step (seq n))
      simp only [step, dite_eq_left ih]
      exact (hstep (seq n) ih.1 ih.2).choose_spec.2.2
  have hseq_step : ∀ n : ℕ,
      (seq (n + 1)).1 ∈ closedBall (seq n).1 (k / M (seq n)) ∧ 2 * M (seq n) < M (seq (n + 1)) := by
    intro n
    have hn := hseq_inv n
    change (step (seq n)).1 ∈ closedBall (seq n).1 (k / M (seq n)) ∧
      2 * M (seq n) < M (step (seq n))
    simp only [step, dite_eq_left hn]
    have hs := (hstep (seq n) hn.1 hn.2).choose_spec
    exact ⟨hs.1, hs.2.1⟩
  have hM_geom : ∀ n : ℕ, (2 : ℝ) ^ n * M ⟨y, hyD⟩ ≤ M (seq n) := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hgt := (hseq_step n).2
      calc (2 : ℝ) ^ (n + 1) * M ⟨y, hyD⟩ = 2 * ((2 : ℝ) ^ n * M ⟨y, hyD⟩) := by ring
        _ ≤ 2 * M (seq n) := mul_le_mul_of_nonneg_left ih zero_le_two
        _ ≤ M (seq (n + 1)) := hgt.le
  have hMy_pos : 0 < M ⟨y, hyD⟩ := hMpos ⟨y, hyD⟩
  have hdist_step : ∀ n : ℕ,
      dist (seq n).1 (seq (n + 1)).1 ≤ (2 * k / M ⟨y, hyD⟩) / 2 / (2 : ℝ) ^ n := by
    intro n
    have hcb := (hseq_step n).1
    rw [mem_closedBall, dist_comm] at hcb
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n * M ⟨y, hyD⟩ := by positivity
    calc dist (seq n).1 (seq (n + 1)).1 ≤ k / M (seq n) := hcb
      _ ≤ k / ((2 : ℝ) ^ n * M ⟨y, hyD⟩) :=
          div_le_div_of_nonneg_left hk.le hpow_pos (hM_geom n)
      _ = (2 * k / M ⟨y, hyD⟩) / 2 / (2 : ℝ) ^ n := by field_simp
  have hCauchy : CauchySeq (fun n ↦ (seq n).1) := cauchySeq_of_le_geometric_two hdist_step
  -- Step 3: show the limit `xstar` lies in `Sigma \ Gamma = D` via completeness and `infDist`.
  obtain ⟨xstar, hxstar_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hxstar_ball : dist y xstar ≤ 2 * k / M ⟨y, hyD⟩ :=
    dist_le_of_le_geometric_two_of_tendsto₀ hdist_step hxstar_lim
  have hxstar_Sigma : xstar ∈ Sigma :=
    hSigma.mem_of_tendsto hxstar_lim (Eventually.of_forall fun n ↦ hDSigma (seq n).2)
  have hxstar_not_Gamma : xstar ∉ Gamma :=
    notMem_of_dist_lt_infDist (hxstar_ball.trans_lt ((div_lt_iff₀ hMy_pos).mpr (by linarith)))
  have hxstarD : xstar ∈ D := by
    by_contra hnotD
    exact hxstar_not_Gamma ⟨hxstar_Sigma, hnotD⟩
  -- Step 4: contradict boundedness of `M` on the compact subset `{xstar} ∪ range (seq ·).1 ⊆ D`.
  let K : Set X := insert xstar (range fun n ↦ (seq n).1)
  have hKcpt : IsCompact K := hxstar_lim.isCompact_insert_range
  have hKD : K ⊆ D := by
    rintro z (rfl | ⟨n, rfl⟩)
    · exact hxstarD
    · exact (seq n).2
  obtain ⟨B, hB⟩ := hMbdd K hKcpt hKD
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / M ⟨y, hyD⟩) (by norm_num : (1 : ℝ) < 2)
  have hBN : M (seq N) ≤ B := hB (seq N) (Or.inr ⟨N, rfl⟩)
  have hgtB : B < M (seq N) := by
    calc B = (B / M ⟨y, hyD⟩) * M ⟨y, hyD⟩ := by field_simp [hMy_pos.ne']
      _ < (2 : ℝ) ^ N * M ⟨y, hyD⟩ := mul_lt_mul_of_pos_right hN hMy_pos
      _ ≤ M (seq N) := hM_geom N
  linarith

/-- Specialization of the Poláčik–Quittner–Souplet doubling lemma to `Σ = Set.univ`, where
`Γ = Dᶜ`. -/
theorem exists_doubling_point_of_lt_mul_infDist_compl [CompleteSpace X] {D : Set X}
    (M : D → ℝ) (hMpos : ∀ x : D, 0 < M x)
    (hMbdd : ∀ K : Set X, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ x : D, x.1 ∈ K → M x ≤ B)
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M ⟨y, hyD⟩ * infDist y Dᶜ) :
    ∃ (x : X) (hxD : x ∈ D),
      2 * k < M ⟨x, hxD⟩ * infDist x Dᶜ ∧
      M ⟨y, hyD⟩ ≤ M ⟨x, hxD⟩ ∧
      ∀ (z : X) (hzD : z ∈ D), z ∈ closedBall x (k / M ⟨x, hxD⟩) →
        M ⟨z, hzD⟩ ≤ 2 * M ⟨x, hxD⟩ := by
  have hcompl : (univ : Set X) \ D = Dᶜ := by ext z; simp
  simpa only [hcompl] using
    exists_doubling_point_of_lt_mul_infDist (subset_univ D) isClosed_univ M hMpos hMbdd hk hyD
      (by simpa only [hcompl] using hy)

end DoublingLemma

section Counterexample

/-- Completeness of the ambient metric space is essential: on the incomplete space `X = (0, 2)`
with `D = (0, 1)`, `M(x) = 1 / x`, and `k = 3 / 4`, `y = 1/4` satisfies the doubling inequality and
`M` is bounded on every compact subset of `D`, yet no doubling point exists in `D`. -/
theorem not_exists_doubling_point_without_complete :
    let X := Set.Ioo (0 : ℝ) 2
    let D : Set X := {x | x.1 < 1}
    let M : D → ℝ := fun x ↦ 1 / x.1.1
    (∀ x : D, 0 < M x) ∧
    (∀ K : Set X, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ x : D, x.1 ∈ K → M x ≤ B) ∧
    (∃ (y : X) (hyD : y ∈ D), 2 * (3 / 4 : ℝ) < M ⟨y, hyD⟩ * infDist y Dᶜ) ∧
    ¬ ∃ (x : X) (hxD : x ∈ D),
      ∀ (z : X) (hzD : z ∈ D), z ∈ closedBall x ((3 / 4 : ℝ) / M ⟨x, hxD⟩) →
        M ⟨z, hzD⟩ ≤ 2 * M ⟨x, hxD⟩ := by
  let X := Set.Ioo (0 : ℝ) 2
  let D : Set X := {x | x.1 < 1}
  let M : D → ℝ := fun x ↦ 1 / x.1.1
  have hMpos : ∀ x : D, 0 < M x := fun x ↦ div_pos one_pos x.1.2.1
  have hMbdd : ∀ K : Set X, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ x : D, x.1 ∈ K → M x ≤ B :=
    fun K hK _ ↦ by
      have hMcont : ContinuousOn (fun x : X ↦ 1 / x.1) K :=
        continuousOn_const.div continuous_subtype_val.continuousOn fun x _ ↦ x.2.1.ne'
      obtain ⟨B, hB⟩ := hK.bddAbove_image hMcont
      exact ⟨B, fun x hx ↦ hB ⟨x.1, hx, rfl⟩⟩
  let y : X := ⟨1 / 4, by constructor <;> norm_num⟩
  have hyD : y ∈ D := by simp [D, y]; norm_num
  have hGamma_ne : (Dᶜ : Set X).Nonempty :=
    ⟨⟨3 / 2, by constructor <;> norm_num⟩, by simp [D]; norm_num⟩
  have hinf : 3 / 4 ≤ infDist y Dᶜ := by
    rw [le_infDist hGamma_ne]
    intro z hz
    have hz1 : 1 ≤ z.1 := not_lt.mp hz
    rw [Subtype.dist_eq, Real.dist_eq]
    have hle : (3 / 4 : ℝ) ≤ -(y.1 - z.1) := by change 3 / 4 ≤ -(1 / 4 - z.1); linarith
    exact hle.trans (neg_le_abs _)
  have hy_ineq : 2 * (3 / 4 : ℝ) < M ⟨y, hyD⟩ * infDist y Dᶜ := by
    have hMy : M ⟨y, hyD⟩ = 4 := by norm_num [M, y]
    rw [hMy]
    linarith
  refine ⟨hMpos, hMbdd, ⟨y, hyD, hy_ineq⟩, ?_⟩
  rintro ⟨x, hxD, hx⟩
  have hxlt : x.1 < 1 := hxD
  let z : X := ⟨x.1 / 3, by constructor <;> linarith [x.2.1, x.2.2]⟩
  have hzD : z ∈ D := by change x.1 / 3 < 1; linarith
  have hzcb : z ∈ closedBall x ((3 / 4 : ℝ) / M ⟨x, hxD⟩) := by
    rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq]
    have hMval : (3 / 4 : ℝ) / M ⟨x, hxD⟩ = (3 / 4 : ℝ) * x.1 := by
      simp only [M, div_div_eq_mul_div, div_one]
    rw [hMval, show z.1 - x.1 = -(2 / 3 * x.1) by simp [z]; ring, abs_neg,
      abs_of_pos (by linarith [x.2.1])]
    linarith [x.2.1]
  have hle := hx z hzD hzcb
  have hMz : M ⟨z, hzD⟩ = 3 * M ⟨x, hxD⟩ := by
    simp only [M, z]
    field_simp [x.2.1.ne']
  have hMx : 0 < M ⟨x, hxD⟩ := hMpos ⟨x, hxD⟩
  linarith

end Counterexample

end Metric
