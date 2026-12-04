/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

/-!
# Dimension-Dependence Counterexample for the Box Boundary $L^p$ Poincaré Inequality

This module shows that for every exponent `p > 2`, no dimension-independent constant exists for
the discrete $L^p$ Poincaré inequality on the box boundary `boxBoundary d 2`. Specifically, for
`u x = diagSum d x = ∑ i : Fin d, ((x i : ℝ) - 1)`:

* `u` is odd under the reflection `x ↦ (fun i ↦ 2 - x i)` on `boxBoundary d 2`, so by convexity
  of `t ↦ |t| ^ p` (`1 ≤ p`), `a = 0` minimizes `finLpNorm (boxBoundary d 2) p (fun x ↦ u x - a)`.
* `u (fun _ ↦ 1) = 0`, so removing the unique interior vertex `{fun _ ↦ 1}` leaves the $L^p$ sum
  unchanged.
* The exact variance identity `3 * ∑ x ∈ boxVerts d 2, (u x)^2 = 2 * d * 3^d` combined with
  Jensen's inequality for `t ↦ t ^ (p / 2)` (`p > 2`) yields
  `finLpNorm (boxBoundary d 2) p u ≥ (3^d) ^ (1 / p) * (2 * d / 3) ^ (1 / 2)`.
* Every edge in `boxTanEdges d 2` has `|edgeDiff u e| = 1`, and
  `(boxTanEdges d 2).card ≤ 2 * d * 3^d`, giving
  `finLpNorm (boxTanEdges d 2) p (edgeDiff u) ≤ (2 * d) ^ (1 / p) * (3^d) ^ (1 / p)`.
* Hence the ratio grows at least like `d ^ (1 / 2 - 1 / p) → ∞` as `d → ∞`.

## Main definitions

* `PaperLib.DiscreteBox.diagSum`: centered coordinate sum `x ↦ ∑ i, ((x i : ℝ) - 1)`.

## Main results

* `PaperLib.DiscreteBox.sum_diagSum_sq_boxVerts`: exact variance identity on `{0, 1, 2}^d`.
* `PaperLib.DiscreteBox.not_dimIndependent_boxBoundary_poincare`: pointwise counterexample refuting
  any dimension-independent constant for `p > 2`.
* `PaperLib.DiscreteBox.not_dimIndependent_boxBoundary_poincare_sInf`: infimum-centered version
  refuting any dimension-independent constant for `p > 2`.

## References

* Persi Diaconis and Daniel Stroock, *Geometric Bounds for Eigenvalues of Markov Chains*,
  The Annals of Applied Probability (1991), DOI `10.1214/aoap/1177005980`.
* Bogdan Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics
  (2018), DOI `10.4171/188`.
-/

public section

open scoped BigOperators

namespace PaperLib.DiscreteBox

/-- Centered coordinate sum `x ↦ ∑ i, ((x i : ℝ) - 1)` on `Fin d → ℤ`. -/
@[expose] def diagSum (d : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, ((x i : ℝ) - 1)

lemma diagSum_def (d : ℕ) (x : Fin d → ℤ) :
    diagSum d x = ∑ i : Fin d, ((x i : ℝ) - 1) :=
  rfl

@[simp]
lemma diagSum_ones (d : ℕ) : diagSum d (fun _ ↦ 1) = 0 := by
  simp [diagSum_def]

lemma diagSum_reflect (d : ℕ) (x : Fin d → ℤ) :
    diagSum d (fun i ↦ 2 - x i) = -diagSum d x := by
  simp only [diagSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

private lemma reflect_mem_boxVerts_two {d : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ boxVerts d 2) : (fun i ↦ 2 - x i) ∈ boxVerts d 2 := by
  rw [mem_boxVerts] at hx ⊢
  intro i; have := hx i; omega

private lemma reflect_mem_boxBoundary_two {d : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ boxBoundary d 2) : (fun i ↦ 2 - x i) ∈ boxBoundary d 2 := by
  rw [mem_boxBoundary] at hx ⊢
  refine ⟨reflect_mem_boxVerts_two hx.1, ?_⟩
  obtain ⟨i, h0 | h2⟩ := hx.2
  · exact ⟨i, Or.inr (by omega)⟩
  · exact ⟨i, Or.inl (by omega)⟩

private lemma diagSum_center_optimal (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a : ℝ) :
    finLpNorm (boxBoundary d 2) p (diagSum d) ≤
      finLpNorm (boxBoundary d 2) p (fun x ↦ diagSum d x - a) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let inv : (Fin d → ℤ) → (Fin d → ℤ) := fun x i ↦ 2 - x i
  have hinv_inv : ∀ x, inv (inv x) = x := fun x ↦ by ext i; simp [inv]
  have hsymm : ∑ x ∈ boxBoundary d 2, |diagSum d x + a| ^ p =
      ∑ x ∈ boxBoundary d 2, |diagSum d x - a| ^ p := by
    refine Finset.sum_bij (fun x _ ↦ inv x) (fun _ hx ↦ reflect_mem_boxBoundary_two hx) ?_ ?_ ?_
    · intro x₁ _ x₂ _ h; have := congr_arg inv h; simpa [hinv_inv] using this
    · intro y hy; exact ⟨inv y, reflect_mem_boxBoundary_two hy, hinv_inv y⟩
    · intro x _
      dsimp only [inv]
      rw [diagSum_reflect]
      have : |-diagSum d x - a| = |diagSum d x + a| := by
        rw [← abs_neg]; congr 1; ring
      rw [this]
  have hpt : ∀ x : Fin d → ℤ,
      |diagSum d x| ^ p ≤ (1 / 2 : ℝ) * (|diagSum d x - a| ^ p + |diagSum d x + a| ^ p) := by
    intro x
    have hmid : |diagSum d x| ≤
        (1 / 2 : ℝ) * |diagSum d x - a| + (1 / 2 : ℝ) * |diagSum d x + a| := by
      have h1 : diagSum d x =
          (1 / 2 : ℝ) * (diagSum d x - a) + (1 / 2 : ℝ) * (diagSum d x + a) := by ring
      calc
        |diagSum d x| = |(1 / 2 : ℝ) * (diagSum d x - a) + (1 / 2 : ℝ) * (diagSum d x + a)| :=
          congr_arg abs h1
        _ ≤ |(1 / 2 : ℝ) * (diagSum d x - a)| + |(1 / 2 : ℝ) * (diagSum d x + a)| :=
          abs_add_le _ _
        _ = (1 / 2 : ℝ) * |diagSum d x - a| + (1 / 2 : ℝ) * |diagSum d x + a| := by
          simp [abs_mul]
    have hconv := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
      (fun _ ↦ (1 / 2 : ℝ)) ![|diagSum d x - a|, |diagSum d x + a|]
      (fun _ _ ↦ by norm_num) (by norm_num)
      (fun i _ ↦ by fin_cases i <;> exact abs_nonneg _) hp
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hconv
    calc
      |diagSum d x| ^ p
        ≤ ((1 / 2 : ℝ) * |diagSum d x - a| + (1 / 2 : ℝ) * |diagSum d x + a|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hmid hp0.le
      _ ≤ (1 / 2 : ℝ) * |diagSum d x - a| ^ p + (1 / 2 : ℝ) * |diagSum d x + a| ^ p := hconv
      _ = (1 / 2 : ℝ) * (|diagSum d x - a| ^ p + |diagSum d x + a| ^ p) := by ring
  have hsum : ∑ x ∈ boxBoundary d 2, |diagSum d x| ^ p ≤
      ∑ x ∈ boxBoundary d 2, |diagSum d x - a| ^ p := by
    calc
      ∑ x ∈ boxBoundary d 2, |diagSum d x| ^ p
        ≤ ∑ x ∈ boxBoundary d 2, (1 / 2 : ℝ) * (|diagSum d x - a| ^ p + |diagSum d x + a| ^ p) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (1 / 2 : ℝ) * ((∑ x ∈ boxBoundary d 2, |diagSum d x - a| ^ p) +
            ∑ x ∈ boxBoundary d 2, |diagSum d x + a| ^ p) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ x ∈ boxBoundary d 2, |diagSum d x - a| ^ p := by rw [hsymm]; ring
  rw [finLpNorm_def, finLpNorm_def]
  simp only [Real.norm_eq_abs]
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hsum (one_div_nonneg.mpr hp0.le)

private lemma sum_diagSum_boxBoundary_eq_boxVerts (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ x ∈ boxBoundary d 2, |diagSum d x| ^ p = ∑ x ∈ boxVerts d 2, |diagSum d x| ^ p := by
  have hunion := boxBoundary_union_boxInterior d 2
  have hdisj := disjoint_boxBoundary_boxInterior d 2
  rw [← hunion, Finset.sum_union hdisj, boxInterior_eq_singleton_two, Finset.sum_singleton,
    diagSum_ones, abs_zero, Real.zero_rpow hp.ne', add_zero]

private lemma sum_diagSum_boxVerts_zero (d : ℕ) :
    ∑ x ∈ boxVerts d 2, diagSum d x = 0 := by
  let inv : (Fin d → ℤ) → (Fin d → ℤ) := fun x i ↦ 2 - x i
  have hinv_inv : ∀ x, inv (inv x) = x := fun x ↦ by ext i; simp [inv]
  have h : ∑ x ∈ boxVerts d 2, diagSum d x = ∑ x ∈ boxVerts d 2, -diagSum d x := by
    refine Finset.sum_bij (fun x _ ↦ inv x) (fun _ hx ↦ reflect_mem_boxVerts_two hx) ?_ ?_ ?_
    · intro x₁ _ x₂ _ h; have := congr_arg inv h; simpa [hinv_inv] using this
    · intro y hy; exact ⟨inv y, reflect_mem_boxVerts_two hy, hinv_inv y⟩
    · intro x _
      dsimp only [inv]
      rw [diagSum_reflect, neg_neg]
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- Exact variance identity for `diagSum d` on `{0, 1, 2}^d`:
`3 * ∑ x ∈ boxVerts d 2, (diagSum d x) ^ 2 = 2 * d * 3 ^ d`. -/
lemma sum_diagSum_sq_boxVerts (d : ℕ) :
    3 * ∑ x ∈ boxVerts d 2, (diagSum d x) ^ 2 = 2 * (d : ℝ) * 3 ^ d := by
  induction d with
  | zero => simp [diagSum_def]
  | succ d ih =>
    let emb : ℤ × (Fin d → ℤ) → (Fin (d + 1) → ℤ) := fun p ↦ Fin.cons p.1 p.2
    have hbij : ∑ x ∈ boxVerts (d + 1) 2, (diagSum (d + 1) x) ^ 2 =
        ∑ a ∈ Finset.Icc (0 : ℤ) 2, ∑ y ∈ boxVerts d 2,
          (((a : ℝ) - 1) + diagSum d y) ^ 2 := by
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (fun p _ ↦ emb p) ?_ ?_ ?_ ?_).symm
      · rintro ⟨a, y⟩ hay
        obtain ⟨ha, hy⟩ := Finset.mem_product.mp hay
        rw [mem_boxVerts]
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [emb] using Finset.mem_Icc.mp ha
        · intro j; simpa [emb] using (mem_boxVerts.mp hy) j
      · rintro ⟨a₁, y₁⟩ _ ⟨a₂, y₂⟩ _ heq
        have ha : a₁ = a₂ := by have := congr_fun heq 0; simpa [emb] using this
        have hy : y₁ = y₂ := by
          ext j; have := congr_fun heq j.succ; simpa [emb] using this
        exact Prod.ext ha hy
      · intro x hx
        refine ⟨(x 0, fun j ↦ x j.succ), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_Icc.mpr ((mem_boxVerts.mp hx) 0)
        · exact mem_boxVerts.mpr fun j ↦ (mem_boxVerts.mp hx) j.succ
        · ext i; refine Fin.cases (by simp [emb]) (fun j ↦ by simp [emb]) i
      · rintro ⟨a, y⟩ _
        congr 1
        rw [diagSum_def, diagSum_def, Fin.sum_univ_succ]
        simp [emb]
    have hIcc : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by decide
    have hexp : ∑ a ∈ Finset.Icc (0 : ℤ) 2, ∑ y ∈ boxVerts d 2,
          (((a : ℝ) - 1) + diagSum d y) ^ 2 =
        2 * (3 : ℝ) ^ d + 3 * ∑ y ∈ boxVerts d 2, (diagSum d y) ^ 2 := by
      have hinner : ∀ a : ℤ, ∑ y ∈ boxVerts d 2, (((a : ℝ) - 1) + diagSum d y) ^ 2 =
          ((a : ℝ) - 1) ^ 2 * (3 : ℝ) ^ d + ∑ y ∈ boxVerts d 2, (diagSum d y) ^ 2 := by
        intro a
        have h1 : ∀ y : Fin d → ℤ, (((a : ℝ) - 1) + diagSum d y) ^ 2 =
            ((a : ℝ) - 1) ^ 2 + 2 * ((a : ℝ) - 1) * diagSum d y + (diagSum d y) ^ 2 := fun y ↦ by
          ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_diagSum_boxVerts_zero,
          mul_zero, add_zero, Finset.sum_const, card_boxVerts, nsmul_eq_mul]
        push_cast; ring
      simp_rw [hinner, hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
        OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton]
      push_cast; ring
    rw [hbij, hexp]
    push_cast
    calc
      3 * (2 * (3 : ℝ) ^ d + 3 * ∑ y ∈ boxVerts d 2, (diagSum d y) ^ 2)
        = 6 * (3 : ℝ) ^ d + 3 * (3 * ∑ y ∈ boxVerts d 2, (diagSum d y) ^ 2) := by ring
      _ = 6 * (3 : ℝ) ^ d + 3 * (2 * (d : ℝ) * (3 : ℝ) ^ d) := by rw [ih]
      _ = 2 * ((d : ℝ) + 1) * (3 : ℝ) ^ (d + 1) := by ring

private lemma abs_edgeDiff_diagSum {d : ℕ} {e : (Fin d → ℤ) × (Fin d → ℤ)}
    (he : IsLatticeEdge e.1 e.2) : |edgeDiff (diagSum d) e| = 1 := by
  rw [isLatticeEdge_iff_exists] at he
  obtain ⟨i, hplus | hminus⟩ := he
  · have h : edgeDiff (diagSum d) e = 1 := by
      rw [edgeDiff_def, hplus, diagSum_def, diagSum_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin d,
          (((e.1 j + (Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) - 1) - ((e.1 j : ℝ) - 1) =
            if j = i then 1 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      simp only [Pi.add_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h, abs_one]
  · have h : edgeDiff (diagSum d) e = -1 := by
      rw [edgeDiff_def, hminus, diagSum_def, diagSum_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin d,
          (((e.1 j - (Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) - 1) - ((e.1 j : ℝ) - 1) =
            if j = i then -1 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      simp only [Pi.sub_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h, abs_neg, abs_one]

private lemma card_boxTanEdges_le (d N : ℕ) :
    (boxTanEdges d N).card ≤ 2 * d * (N + 1) ^ d := by
  let S : Finset ((Fin d → ℤ) × (Fin d × Bool)) :=
    boxVerts d N ×ˢ (Finset.univ : Finset (Fin d × Bool))
  let f : (Fin d → ℤ) × (Fin d × Bool) → (Fin d → ℤ) × (Fin d → ℤ) :=
    fun p ↦ (p.1, if p.2.2 then p.1 + Pi.single p.2.1 (1 : ℤ) else p.1 - Pi.single p.2.1 (1 : ℤ))
  have hsub : boxTanEdges d N ⊆ S.image f := by
    intro e he
    rcases e with ⟨x, y⟩
    obtain ⟨hx, _, hedge⟩ := mem_boxTanEdges.mp he
    dsimp only at hx hedge
    rw [isLatticeEdge_iff_exists] at hedge
    obtain ⟨i, rfl | rfl⟩ := hedge
    · exact Finset.mem_image.mpr ⟨(x, (i, true)),
        Finset.mem_product.mpr ⟨boxBoundary_subset_boxVerts d N hx, Finset.mem_univ _⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(x, (i, false)),
        Finset.mem_product.mpr ⟨boxBoundary_subset_boxVerts d N hx, Finset.mem_univ _⟩, rfl⟩
  calc
    (boxTanEdges d N).card ≤ (S.image f).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = 2 * d * (N + 1) ^ d := by
        simp only [S, Finset.card_product, card_boxVerts, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool]
        ring

private lemma diagSum_lower_bound (d : ℕ) {p : ℝ} (hp : 2 < p) :
    ((3 : ℝ) ^ d) ^ (1 / p) * (2 * (d : ℝ) / 3) ^ (1 / 2 : ℝ) ≤
      finLpNorm (boxBoundary d 2) p (diagSum d) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p / 2 := by linarith
  have hcpos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  have hcard : ((boxVerts d 2).card : ℝ) = (3 : ℝ) ^ d := by
    rw [card_boxVerts]; norm_num
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow (boxVerts d 2)
    (fun _ ↦ ((boxVerts d 2).card : ℝ)⁻¹)
    (fun x ↦ (diagSum d x) ^ 2)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      rw [hcard]; exact hcpos.ne')
    (fun _ _ ↦ sq_nonneg _) hq
  have hmean : (∑ x ∈ boxVerts d 2, ((boxVerts d 2).card : ℝ)⁻¹ * (diagSum d x) ^ 2) =
      2 * (d : ℝ) / 3 := by
    rw [← Finset.mul_sum, hcard]
    have hvar := sum_diagSum_sq_boxVerts d
    field_simp [hcpos.ne']
    linarith
  have hrhs : ∑ x ∈ boxVerts d 2, ((boxVerts d 2).card : ℝ)⁻¹ * ((diagSum d x) ^ 2) ^ (p / 2) =
      ((3 : ℝ) ^ d)⁻¹ * ∑ x ∈ boxVerts d 2, |diagSum d x| ^ p := by
    rw [← Finset.mul_sum, hcard]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← sq_abs, ← Real.rpow_natCast |diagSum d x| 2, ← Real.rpow_mul (abs_nonneg _)]
    push_cast; ring_nf
  rw [hmean, hrhs] at hj
  have hpow : (3 : ℝ) ^ d * (2 * (d : ℝ) / 3) ^ (p / 2) ≤
      ∑ x ∈ boxBoundary d 2, |diagSum d x| ^ p := by
    rw [sum_diagSum_boxBoundary_eq_boxVerts d hp0]
    have hmul := mul_le_mul_of_nonneg_left hj hcpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul
  have hr := Real.rpow_le_rpow (by positivity) hpow (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow hcpos.le (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) / 3)] at hr
  have hexp : p / 2 * (1 / p) = 1 / 2 := by field_simp [hp0.ne']
  rw [hexp] at hr
  simpa only [finLpNorm_def, Real.norm_eq_abs] using hr

private lemma diagSum_edge_upper_bound (d : ℕ) {p : ℝ} (hp : 0 < p) :
    finLpNorm (boxTanEdges d 2) p (edgeDiff (diagSum d)) ≤
      (2 * (d : ℝ)) ^ (1 / p) * ((3 : ℝ) ^ d) ^ (1 / p) := by
  have hsum : ∑ e ∈ boxTanEdges d 2, |edgeDiff (diagSum d) e| ^ p =
      ((boxTanEdges d 2).card : ℝ) := by
    have h1 : ∀ e ∈ boxTanEdges d 2, |edgeDiff (diagSum d) e| ^ p = 1 := fun e he ↦ by
      rw [abs_edgeDiff_diagSum (mem_boxTanEdges.mp he).2.2, Real.one_rpow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((boxTanEdges d 2).card : ℝ) ≤ (2 * (d : ℝ)) * (3 : ℝ) ^ d := by
    have h := card_boxTanEdges_le d 2
    exact_mod_cast h
  rw [finLpNorm_def]
  simp only [Real.norm_eq_abs]
  rw [hsum]
  calc
    ((boxTanEdges d 2).card : ℝ) ^ (1 / p)
      ≤ ((2 * (d : ℝ)) * (3 : ℝ) ^ d) ^ (1 / p) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (one_div_nonneg.mpr hp.le)
    _ = (2 * (d : ℝ)) ^ (1 / p) * ((3 : ℝ) ^ d) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (by positivity)

private lemma diagSum_counterexample_exists {p : ℝ} (hp : 2 < p) (C : ℝ) :
    ∃ d : ℕ, 2 ≤ d ∧
      C * finLpNorm (boxTanEdges d 2) p (edgeDiff (diagSum d)) <
        (1 / 2 : ℝ) * finLpNorm (boxBoundary d 2) p (diagSum d) := by
  have hp0 : 0 < p := by linarith
  have hα : 0 < (1 / 2 : ℝ) - 1 / p := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp
    linarith
  let K : ℝ := max C 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hc_le_K : C ≤ K := le_max_left C 1
  let B : ℝ := (2 * K * (2 : ℝ) ^ (1 / p)) / ((2 / 3 : ℝ) ^ (1 / 2 : ℝ))
  have hBpos : 0 < B := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (B ^ (1 / ((1 / 2 : ℝ) - 1 / p)))
  let d : ℕ := max n 2
  have hd2 : 2 ≤ d := le_max_right n 2
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdn : B ^ (1 / ((1 / 2 : ℝ) - 1 / p)) < (d : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (le_max_left n 2))
  have hBd : B < (d : ℝ) ^ ((1 / 2 : ℝ) - 1 / p) := by
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hBpos.le _) hdn hα
    rwa [← Real.rpow_mul hBpos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hr
  have hratio : K * (2 * (d : ℝ)) ^ (1 / p) < (1 / 2 : ℝ) * (2 * (d : ℝ) / 3) ^ (1 / 2 : ℝ) := by
    have hdenom : 0 < (2 / 3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have h1 : 2 * K * (2 : ℝ) ^ (1 / p) <
        (2 / 3 : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ ((1 / 2 : ℝ) - 1 / p) := by
      have hmul := (div_lt_iff₀ hdenom).mp hBd
      linarith [mul_comm ((d : ℝ) ^ ((1 / 2 : ℝ) - 1 / p)) ((2 / 3 : ℝ) ^ (1 / 2 : ℝ))]
    have hdp : 0 < (d : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hdpos _
    have h2 := mul_lt_mul_of_pos_right h1 hdp
    have h2l : (2 * K * (2 : ℝ) ^ (1 / p)) * (d : ℝ) ^ (1 / p) =
        2 * (K * (2 * (d : ℝ)) ^ (1 / p)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hdpos.le]; ring
    have h2r : (2 / 3 : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ ((1 / 2 : ℝ) - 1 / p) * (d : ℝ) ^ (1 / p) =
        (2 * (d : ℝ) / 3) ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hdpos, sub_add_cancel,
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) hdpos.le]
      congr 1; ring
    rw [h2l, h2r] at h2
    linarith
  refine ⟨d, hd2, ?_⟩
  have h3pos : 0 < ((3 : ℝ) ^ d) ^ (1 / p) := by positivity
  calc
    C * finLpNorm (boxTanEdges d 2) p (edgeDiff (diagSum d))
      ≤ K * finLpNorm (boxTanEdges d 2) p (edgeDiff (diagSum d)) :=
        mul_le_mul_of_nonneg_right hc_le_K (finLpNorm_nonneg _ _ _)
    _ ≤ K * ((2 * (d : ℝ)) ^ (1 / p) * ((3 : ℝ) ^ d) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (diagSum_edge_upper_bound d hp0) hKpos.le
    _ = (K * (2 * (d : ℝ)) ^ (1 / p)) * ((3 : ℝ) ^ d) ^ (1 / p) := by ring
    _ < ((1 / 2 : ℝ) * (2 * (d : ℝ) / 3) ^ (1 / 2 : ℝ)) * ((3 : ℝ) ^ d) ^ (1 / p) :=
        mul_lt_mul_of_pos_right hratio h3pos
    _ = (1 / 2 : ℝ) * (((3 : ℝ) ^ d) ^ (1 / p) * (2 * (d : ℝ) / 3) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * finLpNorm (boxBoundary d 2) p (diagSum d) :=
        mul_le_mul_of_nonneg_left (diagSum_lower_bound d hp) (by norm_num)

/-- Failure of any dimension-independent box boundary $L^p$ Poincaré constant for `p > 2`:
for every `p > 2` and every `C : ℝ`, there exist `d ≥ 2` and `u : (Fin d → ℤ) → ℝ` (namely
`u = diagSum d`) such that
`C * ‖∇u‖_{L^p(boxTanEdges d 2)} < (1/2) * ‖u - a‖_{L^p(boxBoundary d 2)}` for all `a : ℝ`. -/
theorem not_dimIndependent_boxBoundary_poincare {p : ℝ} (hp : 2 < p) (C : ℝ) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ u : (Fin d → ℤ) → ℝ, ∀ a : ℝ,
      C * finLpNorm (boxTanEdges d 2) p (edgeDiff u) <
        (1 / 2 : ℝ) * finLpNorm (boxBoundary d 2) p (fun x ↦ u x - a) := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨d, hd2, hlt⟩ := diagSum_counterexample_exists hp C
  refine ⟨d, hd2, diagSum d, fun a ↦ hlt.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (diagSum_center_optimal d hp1 a) (by norm_num)

/-- Infimum-centered version of `not_dimIndependent_boxBoundary_poincare`: for every `p > 2` and
every `C : ℝ`, there exist `d ≥ 2` and `u : (Fin d → ℤ) → ℝ` refuting a dimension-independent
constant even after taking the infimum over additive shifts `a : ℝ`. -/
theorem not_dimIndependent_boxBoundary_poincare_sInf {p : ℝ} (hp : 2 < p) (C : ℝ) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ u : (Fin d → ℤ) → ℝ,
      C * finLpNorm (boxTanEdges d 2) p (edgeDiff u) <
        (1 / 2 : ℝ) *
          sInf { r : ℝ | ∃ a : ℝ, r = finLpNorm (boxBoundary d 2) p (fun x ↦ u x - a) } := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨d, hd2, hlt⟩ := diagSum_counterexample_exists hp C
  refine ⟨d, hd2, diagSum d, hlt.trans_le ?_⟩
  have hne :
      { r : ℝ | ∃ a : ℝ, r = finLpNorm (boxBoundary d 2) p (fun x ↦ diagSum d x - a) }.Nonempty :=
    ⟨finLpNorm (boxBoundary d 2) p (fun x ↦ diagSum d x - 0), 0, rfl⟩
  have hle : finLpNorm (boxBoundary d 2) p (diagSum d) ≤
      sInf { r : ℝ | ∃ a : ℝ, r = finLpNorm (boxBoundary d 2) p (fun x ↦ diagSum d x - a) } :=
    le_csInf hne (by rintro r ⟨a, rfl⟩; exact diagSum_center_optimal d hp1 a)
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

end PaperLib.DiscreteBox
