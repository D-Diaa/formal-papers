/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bi-Lipschitz Distortion and Matoušek's Fréchet Embedding into `ℓ_∞^k`

This module formalizes finite subset-distance (Fréchet) maps on pseudo-metric spaces, bi-Lipschitz
distortion embeddings, the isometric Kuratowski–Fréchet embedding into `ℓ_∞^n`, and Matoušek's
low-dimensional Fréchet embedding theorem into `ℓ_∞^k` (`Fin k → ℝ` equipped with the supremum
norm) under standard Lean axioms.

Given any `n`-point pseudo-metric space `X` (`n ≥ 2`) and integer parameter `q ≥ 1`, Matoušek's
theorem produces an embedding `g : X → (Fin k → ℝ)` of distortion `2q - 1` (so
`dist x y ≤ ‖g x - g y‖ ≤ (2q - 1) * dist x y` for all `x, y ∈ X`) in dimension
`k ≤ 32 * q * n ^ (1 / q) * log n`.

## Main definitions

* `PaperLib.Geometry.Metric.IsBiLipschitzDistortion`: non-contracting map with expansion at most
  `D`, i.e., `dist x y ≤ dist (g x) (g y) ≤ D * dist x y`.
* `PaperLib.Geometry.Metric.setDist`: point-to-subset distance `min_{a ∈ A} dist x a` (with `0`
  on `A = ∅`, preserving `1`-Lipschitzness for all subsets `A`).
* `PaperLib.Geometry.Metric.kuratowskiEmbedding`: isometric Kuratowski–Fréchet embedding
  `x ↦ (z ↦ dist x z)` into `X → ℝ`.

## Main results

* `PaperLib.Geometry.Metric.abs_setDist_sub_setDist_le`: `setDist A` is `1`-Lipschitz for every
  finite subset `A`.
* `PaperLib.Geometry.Metric.isBiLipschitzDistortion_one_kuratowskiEmbedding`: the
  Kuratowski–Fréchet embedding on a finite pseudo-metric space has distortion `1`.
* `PaperLib.Geometry.Metric.exists_frechet_embedding_linfty`: Matoušek's Fréchet embedding theorem
  into `Fin k → ℝ` (`ℓ_∞^k`) with distortion `2q - 1` and `k ≤ 32 * q * n ^ (1 / q) * log n`.

## References

* [J. Matoušek, *On the distortion required for embedding finite metric spaces into normed
  spaces*][matousek1996] (1996), Israel J. Math. **93**, 333–344, doi:10.1007/BF02761110.
* [J. Matoušek, *Lectures on Discrete Geometry*][matousek2002] (2002), Graduate Texts in
  Mathematics **212**, Springer-Verlag, New York, Section 15.6, Theorem 15.6.2,
  doi:10.1007/978-1-4613-0039-7, ISBN 978-0-387-95373-1.

## Tags

metric embedding, Fréchet embedding, bi-Lipschitz distortion, supremum norm, Bourgain-Matoušek
-/

public section

namespace PaperLib.Geometry.Metric

open Finset

/-! ### 1. Bi-Lipschitz Distortion Embeddings -/

/-- A map `g : X → Y` between pseudo-metric spaces is a non-contracting bi-Lipschitz embedding of
distortion `D` if `dist x y ≤ dist (g x) (g y) ≤ D * dist x y` for all `x, y : X`. -/
def IsBiLipschitzDistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (D : ℝ) (g : X → Y) : Prop :=
  ∀ x y : X, dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ D * dist x y

/-- Characterization of `PaperLib.Geometry.Metric.IsBiLipschitzDistortion`. -/
theorem isBiLipschitzDistortion_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {D : ℝ} {g : X → Y} :
    IsBiLipschitzDistortion D g ↔
      ∀ x y : X, dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ D * dist x y :=
  Iff.rfl

/-- Increasing the distortion bound preserves `PaperLib.Geometry.Metric.IsBiLipschitzDistortion`. -/
theorem IsBiLipschitzDistortion.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {D₁ D₂ : ℝ} {g : X → Y} (hg : IsBiLipschitzDistortion D₁ g) (hD : D₁ ≤ D₂) :
    IsBiLipschitzDistortion D₂ g := fun x y ↦
  ⟨(hg x y).1, (hg x y).2.trans (mul_le_mul_of_nonneg_right hD dist_nonneg)⟩

/-- Composing a distortion-`D₁` embedding with a distortion-`D₂` embedding (`0 ≤ D₂`) yields a
distortion-`(D₂ * D₁)` embedding. -/
theorem IsBiLipschitzDistortion.comp {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {D₁ D₂ : ℝ} {f : X → Y} {g : Y → Z}
    (hf : IsBiLipschitzDistortion D₁ f) (hg : IsBiLipschitzDistortion D₂ g) (hD₂ : 0 ≤ D₂) :
    IsBiLipschitzDistortion (D₂ * D₁) (g ∘ f) := fun x y ↦
  ⟨(hf x y).1.trans (hg (f x) (f y)).1,
    (hg (f x) (f y)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf x y).2 hD₂)⟩

/-! ### 2. Finite Subset Distance and the Kuratowski–Fréchet Embedding -/

/-- Distance from `x` to a finite subset `A` of a pseudo-metric space `X`, defaulting to `0` when
`A = ∅` so that `x ↦ setDist A x` is `1`-Lipschitz for every `A : Finset X`. -/
noncomputable def setDist {X : Type*} [PseudoMetricSpace X] (A : Finset X) (x : X) : ℝ :=
  by
    classical
    exact if hA : A.Nonempty then (A.image (dist x)).min' (hA.image _) else 0

/-- `setDist ∅ x = 0`. -/
@[simp]
theorem setDist_empty {X : Type*} [PseudoMetricSpace X] (x : X) :
    setDist (∅ : Finset X) x = 0 := by
  simp [setDist]

/-- `setDist A x` is at most `dist x a` for every `a ∈ A`. -/
theorem setDist_le_dist_of_mem {X : Type*} [PseudoMetricSpace X] {A : Finset X} {a : X}
    (ha : a ∈ A) (x : X) : setDist A x ≤ dist x a := by
  classical
  have hA : A.Nonempty := ⟨a, ha⟩
  simp only [setDist, hA, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (dist x) ha)

/-- If `r ≤ dist x a` for every `a ∈ A` on a nonempty `A`, then `r ≤ setDist A x`. -/
theorem le_setDist_of_forall_le {X : Type*} [PseudoMetricSpace X] {A : Finset X}
    (hA : A.Nonempty) {r : ℝ} (x : X) (h : ∀ a ∈ A, r ≤ dist x a) :
    r ≤ setDist A x := by
  classical
  simp only [setDist, hA, ↓reduceDIte, Finset.le_min'_iff]
  intro d hd
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
  exact h a ha

/-- `setDist A x` is nonnegative for every `A` and `x`. -/
theorem setDist_nonneg {X : Type*} [PseudoMetricSpace X] (A : Finset X) (x : X) :
    0 ≤ setDist A x := by
  by_cases hA : A.Nonempty
  · exact le_setDist_of_forall_le hA x fun _ _ ↦ dist_nonneg
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, setDist_empty]

/-- For every finite subset `A`, `x ↦ setDist A x` is `1`-Lipschitz. -/
theorem abs_setDist_sub_setDist_le {X : Type*} [PseudoMetricSpace X] (A : Finset X) (x y : X) :
    |setDist A x - setDist A y| ≤ dist x y := by
  by_cases hA : A.Nonempty
  · rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hle : setDist A x - dist x y ≤ setDist A y :=
        le_setDist_of_forall_le hA y fun a ha ↦ by
          linarith [setDist_le_dist_of_mem ha x, dist_triangle x y a]
      linarith
    · have hle : setDist A y - dist x y ≤ setDist A x :=
        le_setDist_of_forall_le hA x fun a ha ↦ by
          linarith [setDist_le_dist_of_mem ha y, dist_triangle y x a, dist_comm x y]
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, setDist_empty, setDist_empty, sub_self, abs_zero]
    exact dist_nonneg

/-- The Kuratowski–Fréchet map `x ↦ (z ↦ dist x z)` into `X → ℝ` (with supremum norm when `X` is
finite). -/
@[expose]
def kuratowskiEmbedding (X : Type*) [PseudoMetricSpace X] (x : X) : X → ℝ :=
  fun z ↦ dist x z

/-- Evaluation of `PaperLib.Geometry.Metric.kuratowskiEmbedding`. -/
@[simp]
theorem kuratowskiEmbedding_apply (X : Type*) [PseudoMetricSpace X] (x z : X) :
    kuratowskiEmbedding X x z = dist x z :=
  rfl

/-- On a finite pseudo-metric space `X`, `PaperLib.Geometry.Metric.kuratowskiEmbedding` is an
isometric (distortion `1`) embedding into `X → ℝ` under the `ℓ_∞` supremum norm. -/
theorem isBiLipschitzDistortion_one_kuratowskiEmbedding (X : Type*) [PseudoMetricSpace X]
    [Fintype X] :
    IsBiLipschitzDistortion 1 (kuratowskiEmbedding X) := by
  intro x y
  rw [dist_pi_def]
  refine ⟨?_, ?_⟩
  · have hy : dist (kuratowskiEmbedding X x y) (kuratowskiEmbedding X y y) = dist x y := by
      simp [abs_of_nonneg dist_nonneg]
    rw [← hy]
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun z ↦ nndist (kuratowskiEmbedding X x z) (kuratowskiEmbedding X y z))
        (Finset.mem_univ y))
  · rw [one_mul, ← Real.coe_toNNReal (dist x y) dist_nonneg]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun z _ ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal _ dist_nonneg, Real.dist_eq]
    dsimp only [kuratowskiEmbedding]
    rw [abs_sub_le_iff]
    exact ⟨by linarith [dist_triangle x y z], by linarith [dist_triangle y x z, dist_comm x y]⟩

/-! ### 3. Matoušek's Low-Dimensional Fréchet Embedding into `ℓ_∞^k` -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp1 : Real.exp 1 < 4 := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
    nlinarith [Real.exp_pos (1 / 2), Real.add_one_le_exp (1 / 3 : ℝ),
      show Real.exp (-1 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) = 1 by rw [← Real.exp_add]; norm_num,
      Real.add_one_le_exp (-1 / 3 : ℝ),
      show Real.exp (1 / 3) * Real.exp (1 / 3) * Real.exp (1 / 3) = Real.exp 1 by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num]
  nlinarith [Real.exp_pos (1 / 2)]

private lemma one_sub_exp_neg_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos1 : 0 < 1 + u := by linarith
  have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos1 hexp
  have hrat : 1 / (1 + u) ≤ 1 - u / 2 := by
    rw [div_le_iff₀ hpos1]
    nlinarith
  linarith

private lemma one_sub_mul_le_pow_nonneg {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have h1p : 0 ≤ 1 - p := by linarith
    have hmp2 : 0 ≤ (m : ℝ) * p ^ 2 := by positivity
    calc 1 - ((m : ℝ) + 1) * p
        ≤ (1 - (m : ℝ) * p) * (1 - p) := by
          linarith [show (1 - (m : ℝ) * p) * (1 - p) =
            1 - ((m : ℝ) + 1) * p + (m : ℝ) * p ^ 2 by ring]
      _ ≤ (1 - p) ^ m * (1 - p) := mul_le_mul_of_nonneg_right ih h1p

/-- Alternating ball-level existence for Matoušek's Fréchet embedding: for any pair `x, y` in an
`n`-point pseudo-metric space `X` (`n ≥ 1`, `q ≥ 1`) with `Δ = dist x y > 0`, there is a level
`t < q` such that the closed ball `S_in` of radius `t * Δ / (2q - 1)` around the `t`-th alternating
center and the open ball `S_out` of radius `(t + 1) * Δ / (2q - 1)` around the `(t + 1)`-th
alternating center are disjoint and satisfy `n ^ (t / q) ≤ |S_in|` and
`|S_out| ≤ n ^ ((t + 1) / q)`. -/
private lemma exists_good_frechet_level {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X]
    {q : ℕ} (hq : 1 ≤ q) {x y : X} (hΔ : 0 < dist x y) :
    ∃ (t : Fin q) (S_in S_out : Finset X),
      Disjoint S_in S_out ∧
      ((Fintype.card X : ℝ) ^ ((t.1 : ℝ) / (q : ℝ)) ≤ (S_in.card : ℝ)) ∧
      ((S_out.card : ℝ) ≤ (Fintype.card X : ℝ) ^ (((t.1 + 1 : ℕ) : ℝ) / (q : ℝ))) ∧
      (∀ A : Finset X, (A ∩ S_in).Nonempty → Disjoint A S_out →
        dist x y / (2 * (q : ℝ) - 1) ≤ |setDist A x - setDist A y|) := by
  set n := Fintype.card X
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨x⟩
  set Δ := dist x y
  set D : ℝ := 2 * (q : ℝ) - 1
  have hD_pos : 0 < D := by
    have hqR : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    linarith
  let center : ℕ → X := fun k ↦ if k % 2 = 0 then x else y
  let rad : ℕ → ℝ := fun k ↦ (k : ℝ) * Δ / D
  let closedB : ℕ → Finset X := fun k ↦ Finset.univ.filter fun z ↦ dist (center k) z ≤ rad k
  let openB : ℕ → Finset X := fun k ↦ Finset.univ.filter fun z ↦ dist (center k) z < rad k
  -- Step 1: Existence of level k < q with n^(k/q) ≤ #(closedB k) and #(openB (k+1)) ≤ n^((k+1)/q)
  have hex_k : ∃ k < q,
      (n : ℝ) ^ ((k : ℝ) / (q : ℝ)) ≤ ((closedB k).card : ℝ) ∧
      ((openB (k + 1)).card : ℝ) ≤ (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (q : ℝ)) := by
    by_contra hno
    push Not at hno
    have hind : ∀ k ≤ q, (n : ℝ) ^ ((k : ℝ) / (q : ℝ)) ≤ ((closedB k).card : ℝ) ∧
        (k = 0 ∨ (n : ℝ) ^ ((k : ℝ) / (q : ℝ)) < ((closedB k).card : ℝ)) := by
      intro k hk
      induction k with
      | zero =>
        have hmem : center 0 ∈ closedB 0 := by
          simp [closedB, rad]
        have hc_pos : 1 ≤ (closedB 0).card := Finset.card_pos.mpr ⟨center 0, hmem⟩
        refine ⟨?_, Or.inl rfl⟩
        simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
        exact_mod_cast hc_pos
      | succ k ih =>
        have hk_lt : k < q := Nat.lt_of_succ_le hk
        have hprev := (ih hk_lt.le).1
        have hgt : (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (q : ℝ)) < ((openB (k + 1)).card : ℝ) :=
          hno k hk_lt hprev
        have hsub : openB (k + 1) ⊆ closedB (k + 1) := fun z hz ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.le⟩
        have hle_open_closed : ((openB (k + 1)).card : ℝ) ≤ ((closedB (k + 1)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        exact ⟨(hgt.trans_le hle_open_closed).le, Or.inr (hgt.trans_le hle_open_closed)⟩
    -- At k = q - 1, hno forces #(openB q) > n^(q/q) = n, impossible!
    have hq_prev := (hind (q - 1) (by omega)).1
    have hgt_q := hno (q - 1) (by omega) hq_prev
    have hsub_eq : q - 1 + 1 = q := by omega
    rw [hsub_eq] at hgt_q
    have hqq : ((q : ℝ) / (q : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr (by omega))
    rw [hqq, Real.rpow_one] at hgt_q
    have hcard_le : ((openB q).card : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_univ _)
    linarith
  obtain ⟨k, hk_lt, h_in, h_out⟩ := hex_k
  refine ⟨⟨k, hk_lt⟩, closedB k, openB (k + 1), ?_, h_in, h_out, ?_⟩
  · -- Step 2: Disjointness of closedB k and openB (k + 1)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hd1 : dist (center k) z ≤ rad k := (Finset.mem_filter.mp hz1).2
    have hd2 : dist (center (k + 1)) z < rad (k + 1) := (Finset.mem_filter.mp hz2).2
    have hsum_rad : rad k + rad (k + 1) ≤ Δ := by
      dsimp only [rad]
      rw [← add_div, div_le_iff₀ hD_pos]
      have h2k1 : (k : ℝ) + ((k + 1 : ℕ) : ℝ) ≤ D := by
        dsimp only [D]
        push_cast
        have hkR : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hk_lt
        linarith
      nlinarith
    have hdist_centers : Δ ≤ dist (center k) z + dist (center (k + 1)) z := by
      by_cases heven : k % 2 = 0
      · have hodd : (k + 1) % 2 ≠ 0 := by omega
        simp only [center, heven, ↓reduceIte, hodd]
        linarith [dist_triangle x z y, dist_comm z y]
      · have heven' : (k + 1) % 2 = 0 := by omega
        simp only [center, heven, ↓reduceIte, heven']
        linarith [dist_triangle x z y, dist_comm y z]
    linarith
  · -- Step 3: Separation of setDist A on x and y when A hits closedB k and misses openB (k+1)
    intro A hA_hit hA_miss
    obtain ⟨a₀, ha₀⟩ := hA_hit
    have ha₀A : a₀ ∈ A := (Finset.mem_inter.mp ha₀).1
    have ha₀_in : dist (center k) a₀ ≤ rad k := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₀).2).2
    have hA_ne : A.Nonempty := ⟨a₀, ha₀A⟩
    have hd_le : setDist A (center k) ≤ rad k :=
      (setDist_le_dist_of_mem ha₀A (center k)).trans ha₀_in
    have hd_ge : rad (k + 1) ≤ setDist A (center (k + 1)) := by
      refine le_setDist_of_forall_le hA_ne (center (k + 1)) fun a ha ↦ ?_
      have ha_not : a ∉ openB (k + 1) := Finset.disjoint_left.mp hA_miss ha
      simp only [openB, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha_not
      exact ha_not
    have hdiff_rad : rad (k + 1) - rad k = Δ / D := by
      dsimp only [rad]
      push_cast
      ring
    by_cases heven : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      simp only [center, heven, ↓reduceIte] at hd_le
      simp only [center, hodd, ↓reduceIte] at hd_ge
      rw [le_abs]
      right
      linarith
    · have heven' : (k + 1) % 2 = 0 := by omega
      simp only [center, heven, ↓reduceIte] at hd_le
      simp only [center, heven', ↓reduceIte] at hd_ge
      rw [le_abs]
      left
      linarith

/-- Product-Bernoulli probability identity over `X → Bool`: for disjoint subsets `S_in` and `S_out`
of `X` and `p ∈ [0, 1]`, the weighted sum over `s : X → Bool` satisfying
`(A ∩ S_in ≠ ∅ ∧ A ∩ S_out = ∅)` (where `A = univ.filter (fun z ↦ s z)`) equals
`(1 - (1 - p)^|S_in|) * (1 - p)^|S_out|`. -/
private lemma sum_bernoulli_good_eq {X : Type*} [Fintype X] [DecidableEq X]
    (S_in S_out : Finset X) (hdisj : Disjoint S_in S_out) (p : ℝ) :
    (∑ s : X → Bool,
      (if ((Finset.univ.filter fun z ↦ s z) ∩ S_in).Nonempty ∧
          Disjoint (Finset.univ.filter fun z ↦ s z) S_out then (1 : ℝ) else 0) *
        ∏ z : X, if s z then p else (1 - p)) =
      (1 - (1 - p) ^ S_in.card) * (1 - p) ^ S_out.card := by
  have htot : ∀ T : Finset X,
      (∑ s : T → Bool, ∏ z : T, if s z then p else (1 - p)) = 1 := fun T ↦ by
    rw [← Fintype.prod_sum (fun (_ : T) (b : Bool) ↦ if b then p else (1 - p))]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    simp
  have hzero_on : ∀ T : Finset X,
      (∑ s : T → Bool,
        (if ∀ z : T, s z = false then (1 : ℝ) else 0) *
          ∏ z : T, if s z then p else (1 - p)) = (1 - p) ^ T.card := fun T ↦ by
    let s₀ : T → Bool := fun _ ↦ false
    rw [Finset.sum_eq_single s₀]
    · simp [s₀]
    · intro s _ hs
      have hnot : ¬ ∀ z : T, s z = false := fun hall ↦ hs (funext hall)
      simp only [hnot, ↓reduceIte, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ s₀)).elim
  -- Factor X directly into S_in, S_out, and R = (S_in ∪ S_out)ᶜ
  let R : Finset X := (S_in ∪ S_out)ᶜ
  let eX : X ≃ ((↑S_in ⊕ ↑S_out) ⊕ ↑R) :=
    { toFun := fun z ↦
        if hz1 : z ∈ S_in then Sum.inl (Sum.inl ⟨z, hz1⟩)
        else if hz2 : z ∈ S_out then Sum.inl (Sum.inr ⟨z, hz2⟩)
        else Sum.inr ⟨z, Finset.mem_compl.mpr fun hu ↦
          (Finset.mem_union.mp hu).elim hz1 hz2⟩
      invFun := fun
        | Sum.inl (Sum.inl z) => z.1
        | Sum.inl (Sum.inr z) => z.1
        | Sum.inr z => z.1
      left_inv := fun z ↦ by
        by_cases h1 : z ∈ S_in
        · simp [h1]
        · by_cases h2 : z ∈ S_out <;> simp [h1, h2]
      right_inv := fun
        | Sum.inl (Sum.inl ⟨z, hz⟩) => by simp [hz]
        | Sum.inl (Sum.inr ⟨z, hz⟩) => by
          have h1 : z ∉ S_in := Finset.disjoint_right.mp hdisj hz
          simp [h1, hz]
        | Sum.inr ⟨z, hz⟩ => by
          have hu : z ∉ S_in ∪ S_out := Finset.mem_compl.mp hz
          have h1 : z ∉ S_in := fun h ↦ hu (Finset.mem_union_left S_out h)
          have h2 : z ∉ S_out := fun h ↦ hu (Finset.mem_union_right S_in h)
          simp [h1, h2] }
  let eFn : (X → Bool) ≃ ((S_in → Bool) × (S_out → Bool)) × (R → Bool) :=
    (Equiv.arrowCongr eX (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)))
  rw [← Equiv.sum_comp eFn.symm]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (s1 : S_in → Bool) (s2 : S_out → Bool) (s3 : R → Bool),
      (if ((Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) ∩ S_in).Nonempty ∧
          Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out
        then (1 : ℝ) else 0) *
        (∏ z : X, if eFn.symm ((s1, s2), s3) z then p else (1 - p)) =
      ((if ¬ ∀ z : S_in, s1 z = false then (1 : ℝ) else 0) *
          ∏ z : S_in, if s1 z then p else (1 - p)) *
      ((if ∀ z : S_out, s2 z = false then (1 : ℝ) else 0) *
          ∏ z : S_out, if s2 z then p else (1 - p)) *
      (∏ z : R, if s3 z then p else (1 - p)) := by
    intro s1 s2 s3
    have eval_in : ∀ (z : X) (hz : z ∈ S_in), eFn.symm ((s1, s2), s3) z = s1 ⟨z, hz⟩ := by
      intro z hz
      change (((Equiv.sumArrowEquivProdArrow _ _ _).symm
        (((Equiv.sumArrowEquivProdArrow _ _ _).symm (s1, s2)), s3)) (eX z)) = s1 ⟨z, hz⟩
      have heX : eX z = Sum.inl (Sum.inl ⟨z, hz⟩) := by simp [eX, hz]
      rw [heX]; rfl
    have eval_out : ∀ (z : X) (hz : z ∈ S_out), eFn.symm ((s1, s2), s3) z = s2 ⟨z, hz⟩ := by
      intro z hz
      change (((Equiv.sumArrowEquivProdArrow _ _ _).symm
        (((Equiv.sumArrowEquivProdArrow _ _ _).symm (s1, s2)), s3)) (eX z)) = s2 ⟨z, hz⟩
      have h1 : z ∉ S_in := Finset.disjoint_right.mp hdisj hz
      have heX : eX z = Sum.inl (Sum.inr ⟨z, hz⟩) := by simp [eX, h1, hz]
      rw [heX]; rfl
    have eval_R : ∀ (z : X) (hz : z ∈ R), eFn.symm ((s1, s2), s3) z = s3 ⟨z, hz⟩ := by
      intro z hz
      change (((Equiv.sumArrowEquivProdArrow _ _ _).symm
        (((Equiv.sumArrowEquivProdArrow _ _ _).symm (s1, s2)), s3)) (eX z)) = s3 ⟨z, hz⟩
      have hu : z ∉ S_in ∪ S_out := Finset.mem_compl.mp hz
      have h1 : z ∉ S_in := fun h ↦ hu (Finset.mem_union_left S_out h)
      have h2 : z ∉ S_out := fun h ↦ hu (Finset.mem_union_right S_in h)
      have heX : eX z = Sum.inr ⟨z, hz⟩ := by simp [eX, h1, h2]
      rw [heX]; rfl
    have hprod_split : (∏ z : X, if eFn.symm ((s1, s2), s3) z then p else (1 - p)) =
        (∏ z : S_in, if s1 z then p else (1 - p)) *
        (∏ z : S_out, if s2 z then p else (1 - p)) *
        (∏ z : R, if s3 z then p else (1 - p)) := by
      rw [← Equiv.prod_comp eX.symm, Fintype.prod_sum_type, Fintype.prod_sum_type]
      congr 1
      · congr 1
        · exact Finset.prod_congr rfl fun z _ ↦ by rw [show eX.symm (Sum.inl (Sum.inl z)) =
          z.1 from rfl, eval_in z.1 z.2]
        · exact Finset.prod_congr rfl fun z _ ↦ by rw [show eX.symm (Sum.inl (Sum.inr z)) =
          z.1 from rfl, eval_out z.1 z.2]
      · exact Finset.prod_congr rfl fun z _ ↦ by rw [show eX.symm (Sum.inr z) =
        z.1 from rfl, eval_R z.1 z.2]
    have hcond_in : ((Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) ∩ S_in).Nonempty ↔
        ¬ ∀ z : S_in, s1 z = false := by
      simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        not_forall, Bool.not_eq_false]
      exact ⟨fun ⟨z, hz1, hz2⟩ ↦ ⟨⟨z, hz2⟩, by rwa [← eval_in z hz2]⟩,
        fun ⟨z, hz⟩ ↦ ⟨z.1, by rwa [eval_in z.1 z.2], z.2⟩⟩
    have hcond_out : Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out ↔
        ∀ z : S_out, s2 z = false := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h z ↦ Bool.eq_false_iff.mpr fun htrue ↦
          h (by rw [eval_out z.1 z.2]; exact htrue) z.2,
        fun h z htrue hz ↦ absurd (by rw [← eval_out z hz]; exact htrue)
          (Bool.eq_false_iff.mp (h ⟨z, hz⟩))⟩
    rw [hprod_split]
    by_cases h1 : ¬ ∀ z : S_in, s1 z = false <;> by_cases h2 : ∀ z : S_out, s2 z = false
    · have hc1 : ((Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) ∩ S_in).Nonempty :=
        hcond_in.mpr h1
      have hc2 : Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out :=
        hcond_out.mpr h2
      have hlhs : (if ((Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) ∩ S_in).Nonempty ∧
          Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out
          then (1 : ℝ) else 0) = 1 := by simp only [hc1, hc2, and_self, ↓reduceIte]
      have hr1 : (if ¬ ∀ z : S_in, s1 z = false then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim
      have hr2 : (if ∀ z : S_out, s2 z = false then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim
      rw [hlhs, hr1, hr2]; ring
    · have hnot2 : ¬ Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out :=
        fun hc ↦ h2 (hcond_out.mp hc)
      have hlhs : (if ((Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) ∩ S_in).Nonempty ∧
          Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out
          then (1 : ℝ) else 0) = 0 := by simp only [hnot2, and_false, ↓reduceIte]
      have hr2 : (if ∀ z : S_out, s2 z = false then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hp ↦ (h2 hp).elim
      rw [hlhs, hr2]; ring
    · have hnot1 : ¬ ((Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) ∩ S_in).Nonempty :=
        fun hc ↦ h1 (hcond_in.mp hc)
      have hlhs : (if ((Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) ∩ S_in).Nonempty ∧
          Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out
          then (1 : ℝ) else 0) = 0 := by simp only [hnot1, false_and, ↓reduceIte]
      have hr1 : (if ¬ ∀ z : S_in, s1 z = false then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hp ↦ (h1 hp).elim
      rw [hlhs, hr1]; ring
    · have hnot2 : ¬ Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out :=
        fun hc ↦ h2 (hcond_out.mp hc)
      have hlhs : (if ((Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) ∩ S_in).Nonempty ∧
          Disjoint (Finset.univ.filter fun z ↦ eFn.symm ((s1, s2), s3) z) S_out
          then (1 : ℝ) else 0) = 0 := by simp only [hnot2, and_false, ↓reduceIte]
      have hr2 : (if ∀ z : S_out, s2 z = false then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hp ↦ (h2 hp).elim
      rw [hlhs, hr2]; ring
  simp_rw [hterm, ← Finset.mul_sum, htot R, mul_one]
  simp_rw [← Finset.mul_sum, hzero_on S_out, ← Finset.sum_mul]
  congr 1
  have hcomp : (∑ s1 : S_in → Bool,
      (if ¬ ∀ z : S_in, s1 z = false then (1 : ℝ) else 0) *
        ∏ z : S_in, if s1 z then p else (1 - p)) +
      (∑ s1 : S_in → Bool,
        (if ∀ z : S_in, s1 z = false then (1 : ℝ) else 0) *
          ∏ z : S_in, if s1 z then p else (1 - p)) =
      ∑ s1 : S_in → Bool, ∏ z : S_in, if s1 z then p else (1 - p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s1 _ ↦ ?_
    by_cases h : ∀ z : S_in, s1 z = false
    · rw [ite_eq_right_iff.mpr fun hn ↦ (hn h).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, zero_mul, one_mul, zero_add]
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
        ite_eq_right_iff.mpr fun hp ↦ (h hp).elim, one_mul, zero_mul, add_zero]
  linarith [hcomp, htot S_in, hzero_on S_in]

/-- **Matoušek's Fréchet Embedding Theorem** (Matoušek 1996; 2002, Theorem 15.6.2):
every `n`-point pseudo-metric space `X` (`n ≥ 2`) admits, for every integer `q ≥ 1`, a
non-contracting embedding `g : X → (Fin k → ℝ)` into `ℓ_∞^k` of distortion `2q - 1` with
`1 ≤ k` and `k ≤ 32 * q * n ^ (1 / q) * log n`. -/
theorem exists_frechet_embedding_linfty {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (hn : 2 ≤ Fintype.card X) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (k : ℕ) (g : X → (Fin k → ℝ)),
      1 ≤ k ∧
      (k : ℝ) ≤ 32 * (q : ℝ) * (Fintype.card X : ℝ) ^ (1 / (q : ℝ)) *
        Real.log (Fintype.card X) ∧
      IsBiLipschitzDistortion (2 * (q : ℝ) - 1) g := by
  classical
  set n := Fintype.card X
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact half_lt_log_two.trans_le (Real.log_le_log two_pos h2)
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (q : ℝ)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  set L : ℕ := ⌈16 * (n : ℝ) ^ (1 / (q : ℝ)) * Real.log (n : ℝ)⌉₊
  have hL_ge : 16 * (n : ℝ) ^ (1 / (q : ℝ)) * Real.log (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : 1 ≤ L := by
    have h8 : (8 : ℝ) < (L : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (L : ℝ))
  have hL_upper : (L : ℝ) ≤ 32 * (n : ℝ) ^ (1 / (q : ℝ)) * Real.log (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 16 * (n : ℝ) ^ (1 / (q : ℝ)) * Real.log (n : ℝ) by
      positivity)
    nlinarith
  set k : ℕ := q * L
  have hk_pos : 1 ≤ k := Nat.mul_pos hq hL_pos
  have hk_upper : (k : ℝ) ≤ 32 * (q : ℝ) * (n : ℝ) ^ (1 / (q : ℝ)) * Real.log (n : ℝ) := by
    have hk_cast : (k : ℝ) = (q : ℝ) * (L : ℝ) := by push_cast [k]; rfl
    rw [hk_cast]
    nlinarith
  -- Step 1: Finite product probability space Ω = (Fin q × Fin L) → X → Bool
  let Idx := Fin q × Fin L
  have : Nonempty Idx := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let eIdx : Idx ≃ Fin k := finProdFinEquiv
  let p : Fin q → ℝ := fun t ↦ 1 / (2 * (n : ℝ) ^ (((t.1 + 1 : ℕ) : ℝ) / (q : ℝ)))
  have hp0 : ∀ t, 0 ≤ p t := fun t ↦ by positivity
  have hp_half : ∀ t, p t ≤ 1 / 2 := fun t ↦ by
    dsimp only [p]
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (((t.1 + 1 : ℕ) : ℝ) / (q : ℝ)) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  have hp1 : ∀ t, p t ≤ 1 := fun t ↦ (hp_half t).trans (by norm_num)
  let rowW : Fin q → (X → Bool) → ℝ := fun t s ↦ ∏ z : X, if s z then p t else (1 - p t)
  have hrowW_nonneg : ∀ t s, 0 ≤ rowW t s := fun t s ↦
    Finset.prod_nonneg fun z _ ↦ by split_ifs <;> linarith [hp0 t, hp1 t]
  have hrowW_sum : ∀ t, (∑ s : X → Bool, rowW t s) = 1 := fun t ↦ by
    dsimp only [rowW]
    rw [← Fintype.prod_sum (fun (_ : X) (b : Bool) ↦ if b then p t else (1 - p t))]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    simp
  let W : (Idx → X → Bool) → ℝ := fun ω ↦ ∏ idx : Idx, rowW idx.1 (ω idx)
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω ↦
    Finset.prod_nonneg fun idx _ ↦ hrowW_nonneg idx.1 (ω idx)
  have hW_sum : (∑ ω : Idx → X → Bool, W ω) = 1 := by
    dsimp only [W]
    rw [← Fintype.prod_sum (fun (idx : Idx) (s : X → Bool) ↦ rowW idx.1 s)]
    exact Finset.prod_eq_one fun idx _ ↦ hrowW_sum idx.1
  -- Step 2: Bound failure weight for each unordered pair i < j via Fintype.equivFin X
  let eX : Fin n ≃ X := (Fintype.equivFin X).symm
  set D : ℝ := 2 * (q : ℝ) - 1
  have hD_pos : 0 < D := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    linarith
  let setOfRow : (X → Bool) → Finset X := fun s ↦ Finset.univ.filter fun z ↦ s z
  let GoodPair : X → X → (Idx → X → Bool) → Prop := fun x y ω ↦
    ∃ idx : Idx, dist x y ≤ D * |setDist (setOfRow (ω idx)) x - setDist (setOfRow (ω idx)) y|
  have hpair_fail_le : ∀ i j : Fin n, i < j →
      (∑ ω : Idx → X → Bool, if ¬ GoodPair (eX i) (eX j) ω then W ω else 0) ≤
        1 / (n : ℝ) ^ 2 := by
    intro i j hij
    set x := eX i
    set y := eX j
    by_cases hΔ0 : dist x y ≤ 0
    · have hΔeq : dist x y = 0 := le_antisymm hΔ0 dist_nonneg
      have hall : ∀ ω, GoodPair x y ω := fun ω ↦
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by rw [hΔeq]; positivity⟩
      simp only [hall, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
      positivity
    · push Not at hΔ0
      obtain ⟨t₀, S_in, S_out, hdisj, hSin, hSout, hsep⟩ :=
        exists_good_frechet_level hq hΔ0
      let GoodRow : (X → Bool) → Prop := fun s ↦
        ((setOfRow s) ∩ S_in).Nonempty ∧ Disjoint (setOfRow s) S_out
      -- If some ℓ : Fin L satisfies GoodRow (ω (t₀, ℓ)), then GoodPair x y ω holds!
      have hbad_imp : ∀ ω, ¬ GoodPair x y ω → ∀ ℓ : Fin L, ¬ GoodRow (ω (t₀, ℓ)) := by
        intro ω hnot ℓ hgood
        apply hnot
        refine ⟨(t₀, ℓ), ?_⟩
        have h := hsep (setOfRow (ω (t₀, ℓ))) hgood.1 hgood.2
        rwa [div_le_iff₀ hD_pos, mul_comm] at h
      -- Upper bound single-coordinate failure probability at level t₀
      have hgood_row_ge : 1 / (8 * (n : ℝ) ^ (1 / (q : ℝ))) ≤
          ∑ s : X → Bool, (if GoodRow s then (1 : ℝ) else 0) * rowW t₀ s := by
        rw [sum_bernoulli_good_eq S_in S_out hdisj (p t₀)]
        have h1 : (1 / 2 : ℝ) ≤ (1 - p t₀) ^ S_out.card := by
          have hbern := one_sub_mul_le_pow_nonneg (hp1 t₀) S_out.card
          have hmul_le : (S_out.card : ℝ) * p t₀ ≤ 1 / 2 := by
            dsimp only [p]
            have hpos_den : 0 < 2 * (n : ℝ) ^ (((t₀.1 + 1 : ℕ) : ℝ) / (q : ℝ)) := by positivity
            rw [mul_one_div, div_le_div_iff₀ hpos_den two_pos]
            linarith
          linarith
        have h2 : 1 / (4 * (n : ℝ) ^ (1 / (q : ℝ))) ≤ 1 - (1 - p t₀) ^ S_in.card := by
          have hle_exp : (1 - p t₀) ^ S_in.card ≤ Real.exp (-(S_in.card : ℝ) * p t₀) := by
            calc (1 - p t₀) ^ S_in.card
                ≤ (Real.exp (-p t₀)) ^ S_in.card :=
                  pow_le_pow_left₀ (by linarith [hp1 t₀])
                    (by linarith [Real.add_one_le_exp (-p t₀)]) _
              _ = Real.exp (-(S_in.card : ℝ) * p t₀) := by
                  rw [← Real.exp_nat_mul]
                  ring_nf
          set u : ℝ := 1 / (2 * (n : ℝ) ^ (1 / (q : ℝ)))
          have hu_le : u ≤ (S_in.card : ℝ) * p t₀ := by
            dsimp only [u, p]
            have hexp_split : (n : ℝ) ^ (((t₀.1 + 1 : ℕ) : ℝ) / (q : ℝ)) =
                (n : ℝ) ^ ((t₀.1 : ℝ) / (q : ℝ)) * (n : ℝ) ^ (1 / (q : ℝ)) := by
              rw [← Real.rpow_add hn_pos]
              congr 1
              push_cast
              ring
            rw [hexp_split]
            have hposA : 0 < (n : ℝ) ^ ((t₀.1 : ℝ) / (q : ℝ)) := by positivity
            have hposB : 0 < (n : ℝ) ^ (1 / (q : ℝ)) := by positivity
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hexp_mono : Real.exp (-(S_in.card : ℝ) * p t₀) ≤ Real.exp (-u) :=
            Real.exp_le_exp.mpr (by linarith)
          have hu0 : 0 ≤ u := by positivity
          have hu1 : u ≤ 1 := by
            dsimp only [u]
            rw [div_le_one (by positivity)]
            linarith
          have hhalf := one_sub_exp_neg_ge_half hu0 hu1
          have hu_div2 : u / 2 = 1 / (4 * (n : ℝ) ^ (1 / (q : ℝ))) := by
            dsimp only [u]; ring
          linarith
        have hpos_rpow : 0 < (n : ℝ) ^ (1 / (q : ℝ)) := by positivity
        calc 1 / (8 * (n : ℝ) ^ (1 / (q : ℝ)))
            = (1 / (4 * (n : ℝ) ^ (1 / (q : ℝ)))) * (1 / 2) := by ring
          _ ≤ (1 - (1 - p t₀) ^ S_in.card) * (1 - p t₀) ^ S_out.card :=
              mul_le_mul h2 h1 (by norm_num)
                (by linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ) ^ (1 / (q : ℝ))) by positivity])
      have hbad_row_le : (∑ s : X → Bool, if ¬ GoodRow s then rowW t₀ s else 0) ≤
          Real.exp (-1 / (8 * (n : ℝ) ^ (1 / (q : ℝ)))) := by
        have hsum1 : (∑ s : X → Bool, if ¬ GoodRow s then rowW t₀ s else 0) +
            (∑ s : X → Bool, (if GoodRow s then (1 : ℝ) else 0) * rowW t₀ s) = 1 := by
          rw [← Finset.sum_add_distrib]
          refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (hrowW_sum t₀)
          by_cases h : GoodRow s <;> simp [h]
        have hle_sub : (∑ s : X → Bool, if ¬ GoodRow s then rowW t₀ s else 0) ≤
            1 - 1 / (8 * (n : ℝ) ^ (1 / (q : ℝ))) := by linarith
        refine hle_sub.trans ?_
        have hexp_ge := Real.add_one_le_exp (-(1 / (8 * (n : ℝ) ^ (1 / (q : ℝ)))))
        have hneg_eq : -(1 / (8 * (n : ℝ) ^ (1 / (q : ℝ)))) =
            -1 / (8 * (n : ℝ) ^ (1 / (q : ℝ))) := by ring
        rw [hneg_eq] at hexp_ge
        linarith
      -- Factor product over Idx into {t₀} × Fin L and the remaining levels
      calc (∑ ω : Idx → X → Bool, if ¬ GoodPair x y ω then W ω else 0)
          ≤ ∑ ω : Idx → X → Bool,
              ∏ idx : Idx,
                (if idx.1 = t₀ then (if ¬ GoodRow (ω idx) then rowW idx.1 (ω idx) else 0)
                else rowW idx.1 (ω idx)) := by
            refine Finset.sum_le_sum fun ω _ ↦ ?_
            by_cases hbad : ¬ GoodPair x y ω
            · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hbad).elim]
              dsimp only [W]
              refine le_of_eq (Finset.prod_congr rfl fun idx _ ↦ ?_)
              rcases idx with ⟨t, ℓ⟩
              by_cases ht : t = t₀
              · subst ht; simp [hbad_imp ω hbad ℓ]
              · simp [ht]
            · rw [ite_eq_right_iff.mpr fun hp ↦ (hbad hp).elim]
              refine Finset.prod_nonneg fun idx _ ↦ ?_
              by_cases ht : idx.1 = t₀ <;> by_cases hg : ¬ GoodRow (ω idx) <;>
                simp [ht, hg, hrowW_nonneg]
        _ = ∏ idx : Idx, ∑ s : X → Bool,
              (if idx.1 = t₀ then (if ¬ GoodRow s then rowW idx.1 s else 0)
                else rowW idx.1 s) := by
            rw [Fintype.prod_sum]
        _ = (∑ s : X → Bool, if ¬ GoodRow s then rowW t₀ s else 0) ^ L := by
            rw [Fintype.prod_prod_type]
            rw [Finset.prod_eq_single t₀]
            · simp
            · intro t _ ht
              simp [ht, hrowW_sum t]
            · intro hmem; exact (hmem (Finset.mem_univ t₀)).elim
        _ ≤ (Real.exp (-1 / (8 * (n : ℝ) ^ (1 / (q : ℝ))))) ^ L :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun s _ ↦ by
              by_cases hg : ¬ GoodRow s <;> simp [hg, hrowW_nonneg]) hbad_row_le L
        _ ≤ 1 / (n : ℝ) ^ 2 := by
            rw [← Real.exp_nat_mul]
            have hexp_le : (L : ℝ) * (-1 / (8 * (n : ℝ) ^ (1 / (q : ℝ)))) ≤
                -2 * Real.log (n : ℝ) := by
              have hpos_den : 0 < 8 * (n : ℝ) ^ (1 / (q : ℝ)) := by positivity
              have hrew : (L : ℝ) * (-1 / (8 * (n : ℝ) ^ (1 / (q : ℝ)))) =
                  -((L : ℝ) / (8 * (n : ℝ) ^ (1 / (q : ℝ)))) := by ring
              rw [hrew]
              have hdiv_ge : 2 * Real.log (n : ℝ) ≤ (L : ℝ) / (8 * (n : ℝ) ^ (1 / (q : ℝ))) := by
                rw [le_div_iff₀ hpos_den]
                linarith
              linarith
            calc Real.exp ((L : ℝ) * (-1 / (8 * (n : ℝ) ^ (1 / (q : ℝ)))))
                ≤ Real.exp (-2 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
              _ = 1 / (n : ℝ) ^ 2 := by
                  have hlog_sq : -2 * Real.log (n : ℝ) = -Real.log ((n : ℝ) ^ 2) := by
                    rw [Real.log_pow]; ring
                  rw [hlog_sq, Real.exp_neg, Real.exp_log (by positivity), one_div]
  -- Step 3: Union bound over all pairs (i, j) with i < j
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hpairs_card : (pairs.card : ℝ) < (n : ℝ) ^ 2 := by
    have hssub : pairs ⊂ (Finset.univ : Finset (Fin n × Fin n)) :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _, by simp [pairs]⟩
    have hlt_univ : pairs.card < (Finset.univ : Finset (Fin n × Fin n)).card :=
      Finset.card_lt_card hssub
    have huniv : ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
      simp [sq]
    rw [← huniv]
    exact_mod_cast hlt_univ
  have hbad_total_lt : (∑ ω : Idx → X → Bool,
      if ∃ p ∈ pairs, ¬ GoodPair (eX p.1) (eX p.2) ω then W ω else 0) < 1 := by
    calc (∑ ω : Idx → X → Bool,
          if ∃ p ∈ pairs, ¬ GoodPair (eX p.1) (eX p.2) ω then W ω else 0)
        ≤ ∑ ω : Idx → X → Bool, ∑ p ∈ pairs,
            if ¬ GoodPair (eX p.1) (eX p.2) ω then W ω else 0 := by
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          split_ifs with hex
          · obtain ⟨p₀, hp₀, hbad₀⟩ := hex
            have h1 : W ω ≤ if ¬ GoodPair (eX p₀.1) (eX p₀.2) ω then W ω else 0 := by
              rw [ite_eq_left_iff.mpr fun hn ↦ (hn hbad₀).elim]
            exact h1.trans (Finset.single_le_sum
              (f := fun p : Fin n × Fin n ↦ if ¬ GoodPair (eX p.1) (eX p.2) ω then W ω else 0)
              (fun p _ ↦ by by_cases hp : ¬ GoodPair (eX p.1) (eX p.2) ω <;> simp [hp, hW_nonneg])
              hp₀)
          · exact Finset.sum_nonneg fun p _ ↦ by
              by_cases hp : ¬ GoodPair (eX p.1) (eX p.2) ω <;> simp [hp, hW_nonneg]
      _ = ∑ p ∈ pairs, ∑ ω : Idx → X → Bool,
            if ¬ GoodPair (eX p.1) (eX p.2) ω then W ω else 0 := Finset.sum_comm
      _ ≤ ∑ _p ∈ pairs, (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p hp ↦ hpair_fail_le p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = (pairs.card : ℝ) * (1 / (n : ℝ) ^ 2) := by simp
      _ < (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_right hpairs_card (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have hex_good : ∃ ω : Idx → X → Bool, ∀ p ∈ pairs, GoodPair (eX p.1) (eX p.2) ω := by
    by_contra hno
    push Not at hno
    have heq1 : (∑ ω : Idx → X → Bool,
        if ∃ p ∈ pairs, ¬ GoodPair (eX p.1) (eX p.2) ω then W ω else 0) = 1 := by
      rw [← hW_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp [hno ω]
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex_good
  -- Step 4: Define g : X → (Fin k → ℝ) from ω₀ and verify bi-Lipschitz distortion 2q - 1
  let g : X → (Fin k → ℝ) := fun x r ↦ D * setDist (setOfRow (ω₀ (eIdx.symm r))) x
  refine ⟨k, g, hk_pos, hk_upper, fun x y ↦ ?_⟩
  rw [dist_pi_def]
  refine ⟨?_, ?_⟩
  · -- Lower bound: dist x y ≤ sup_r |g x r - g y r|
    have hgood_xy : GoodPair x y ω₀ := by
      let i := eX.symm x
      let j := eX.symm y
      have hx : eX i = x := eX.apply_symm_apply x
      have hy : eX j = y := eX.apply_symm_apply y
      rcases lt_trichotomy i j with hij | hij | hji
      · rw [← hx, ← hy]
        exact hω₀ (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      · have hxy0 : dist x y = 0 := by
          rw [← hx, ← hy, hij, dist_self]
        exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by rw [hxy0]; positivity⟩
      · obtain ⟨idx, hidx⟩ := hω₀ (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩)
        rw [hx, hy, dist_comm y x, abs_sub_comm] at hidx
        exact ⟨idx, hidx⟩
    obtain ⟨idx, hidx⟩ := hgood_xy
    let r := eIdx idx
    have hr_eq : dist (g x r) (g y r) =
        D * |setDist (setOfRow (ω₀ idx)) x - setDist (setOfRow (ω₀ idx)) y| := by
      dsimp only [g, r]
      rw [Equiv.symm_apply_apply, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hD_pos]
    calc dist x y
        ≤ dist (g x r) (g y r) := by rwa [hr_eq]
      _ ≤ ↑(Finset.univ.sup fun r' : Fin k ↦ nndist (g x r') (g y r')) := by
          exact NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun r' : Fin k ↦ nndist (g x r') (g y r')) (Finset.mem_univ r))
  · -- Upper bound: sup_r |g x r - g y r| ≤ D * dist x y
    have hD0 : 0 ≤ D := hD_pos.le
    have hnn : 0 ≤ D * dist x y := mul_nonneg hD0 dist_nonneg
    rw [← Real.coe_toNNReal (D * dist x y) hnn]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun r _ ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal _ hnn, Real.dist_eq]
    dsimp only [g]
    rw [← mul_sub, abs_mul, abs_of_pos hD_pos]
    exact mul_le_mul_of_nonneg_left (abs_setDist_sub_setDist_le _ x y) hD0

/-! ### 4. Internal Non-Vacuity Check -/

private example :
    let S : Finset ℝ := {0, 1, 2, 3}
    ∃ (k : ℕ) (g : S → (Fin k → ℝ)),
      1 ≤ k ∧ IsBiLipschitzDistortion 3 g := by
  intro S
  have hcard : 2 ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    have h4 : S.card = 4 := by norm_num [S]
    omega
  obtain ⟨k, g, hk1, -, hg⟩ := exists_frechet_embedding_linfty (X := S) hcard
    (q := 2) (by omega)
  exact ⟨k, g, hk1, by norm_num at hg; exact hg⟩

end PaperLib.Geometry.Metric
