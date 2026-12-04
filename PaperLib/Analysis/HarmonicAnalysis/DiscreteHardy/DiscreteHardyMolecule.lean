/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.AtomNorm

/-!
# Discrete Hardy Molecules and Dyadic Shell Tail Estimates

This module defines discrete $(p, q, s, b)$-molecules on $\mathbb{Z}^N$, proves the atom-to-molecule
embedding, and establishes the dyadic shell Hölder tail bound used in the Coifman--Weiss /
Boza--Carro molecular atomic decomposition under standard Lean axioms.

## Main definitions

* `PaperLib.DiscreteHardy.IsDiscreteHardyMoleculeAt`: discrete $(p, q, s, b)$-molecule centered at
  $k_0 \in \mathbb{Z}^N$ with scale $R \ge 1$.
* `PaperLib.DiscreteHardy.IsDiscreteHardyMolecule`: existential wrapper over `(R, k₀)`.

## Main results

* `PaperLib.DiscreteHardy.IsDiscreteHardyAtomOn.isDiscreteHardyMoleculeAt`: every discrete
  $(p, q, s)$-atom rescales by $2^{-N b}$ to a discrete $(p, q, s, b)$-molecule.
* `PaperLib.DiscreteHardy.discreteHardyMolecule_shell_tail_bound`: summability and geometric dyadic
  shell tail estimate for polynomial-weighted molecular sums outside concentric cubes.

## References

* [S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31--50]
* [R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*,
  Bull. Amer. Math. Soc. **83** (1977), 569--645]

## Tags

discrete Hardy space, Hardy molecule, dyadic shell estimate
-/

public section

open Filter MeasureTheory Finset

namespace PaperLib.DiscreteHardy

/-! ### Discrete Hardy molecules -/

/-- A sequence `m : (Fin N → ℤ) → ℝ` is a discrete `(p, q, s, b)`-molecule centered at `k₀` of
scale `R ≥ 1` if `0 < N`, `(N, p, ENNReal.ofReal q, s)` is admissible, `1 < q`,
`1 / p - 1 / q + s / N < b`, `m` satisfies the unweighted and `(1 + |k - k₀|_∞ / R)^(N * b)`
weighted `ℓ^q` bounds at scale `R^(N * (1 / q - 1 / p))`, and `m` has vanishing moments of total
degree at most `s`. -/
@[expose]
def IsDiscreteHardyMoleculeAt {N : ℕ} (p q : ℝ) (s : ℕ) (b R : ℝ)
    (k₀ : Fin N → ℤ) (m : (Fin N → ℤ) → ℝ) : Prop :=
  0 < N ∧
  IsAdmissibleAtomParams N p (ENNReal.ofReal q) s ∧
  1 < q ∧ 1 ≤ R ∧ 1 / p - 1 / q + (s : ℝ) / N < b ∧
  Summable (fun k => |m k| ^ q) ∧
  ∑' k, |m k| ^ q ≤ R ^ ((N : ℝ) * (1 - q / p)) ∧
  Summable (fun k => ((1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |m k|) ^ q) ∧
  ∑' k, ((1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |m k|) ^ q ≤
    R ^ ((N : ℝ) * (1 - q / p)) ∧
  ∀ P ∈ polyDegreeLE N s,
    Summable (fun k => |m k * discretePolyEval P k|) ∧
    ∑' k, m k * discretePolyEval P k = 0

/-- A sequence `m : (Fin N → ℤ) → ℝ` is a discrete `(p, q, s, b)`-molecule if it is a molecule
at some center `k₀` and scale `R ≥ 1`. -/
@[expose]
def IsDiscreteHardyMolecule {N : ℕ} (p q : ℝ) (s : ℕ) (b : ℝ)
    (m : (Fin N → ℤ) → ℝ) : Prop :=
  ∃ (R : ℝ) (k₀ : Fin N → ℤ), IsDiscreteHardyMoleculeAt p q s b R k₀ m

namespace IsDiscreteHardyMoleculeAt

variable {N : ℕ} {p q : ℝ} {s : ℕ} {b R : ℝ} {k₀ : Fin N → ℤ} {m : (Fin N → ℤ) → ℝ}

lemma dim_pos (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) : 0 < N := hm.1

lemma admissible (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    IsAdmissibleAtomParams N p (ENNReal.ofReal q) s := hm.2.1

lemma one_lt_q (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) : 1 < q := hm.2.2.1

lemma one_le_R (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) : 1 ≤ R := hm.2.2.2.1

lemma decay_gt (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    1 / p - 1 / q + (s : ℝ) / N < b := hm.2.2.2.2.1

lemma summable_lq (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    Summable (fun k => |m k| ^ q) := hm.2.2.2.2.2.1

lemma lq_tsum_le (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    ∑' k, |m k| ^ q ≤ R ^ ((N : ℝ) * (1 - q / p)) := hm.2.2.2.2.2.2.1

lemma summable_weighted_lq (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    Summable (fun k => ((1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |m k|) ^ q) :=
  hm.2.2.2.2.2.2.2.1

lemma weighted_lq_tsum_le (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    ∑' k, ((1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |m k|) ^ q ≤
      R ^ ((N : ℝ) * (1 - q / p)) :=
  hm.2.2.2.2.2.2.2.2.1

lemma moment_eq_zero (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m)
    {P : MvPolynomial (Fin N) ℝ} (hP : P ∈ polyDegreeLE N s) :
    Summable (fun k => |m k * discretePolyEval P k|) ∧
      ∑' k, m k * discretePolyEval P k = 0 :=
  hm.2.2.2.2.2.2.2.2.2 P hP

lemma isDiscreteHardyMolecule (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    IsDiscreteHardyMolecule p q s b m :=
  ⟨R, k₀, hm⟩

lemma neg (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    IsDiscreteHardyMoleculeAt p q s b R k₀ (-m) := by
  refine ⟨hm.dim_pos, hm.admissible, hm.one_lt_q, hm.one_le_R, hm.decay_gt, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hm.summable_lq
  · simpa using hm.lq_tsum_le
  · simpa using hm.summable_weighted_lq
  · simpa using hm.weighted_lq_tsum_le
  · intro P hP
    rcases hm.moment_eq_zero hP with ⟨hs, hz⟩
    refine ⟨hs.congr fun k => by simp, ?_⟩
    have heq :
        (fun k => (-m) k * discretePolyEval P k) = fun k => -(m k * discretePolyEval P k) := by
      ext k; simp
    rw [heq, tsum_neg, hz, neg_zero]

lemma zero (hN : 0 < N) (hadm : IsAdmissibleAtomParams N p (ENNReal.ofReal q) s)
    (hq : 1 < q) (hR : 1 ≤ R) (hb : 1 / p - 1 / q + (s : ℝ) / N < b) :
    IsDiscreteHardyMoleculeAt p q s b R k₀ (0 : (Fin N → ℤ) → ℝ) := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq)
  refine ⟨hN, hadm, hq, hR, hb, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Real.zero_rpow hq0, summable_zero]
  · simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hq0, tsum_zero]
    positivity
  · simp [Real.zero_rpow hq0, summable_zero]
  · simp only [Pi.zero_apply, abs_zero, mul_zero, Real.zero_rpow hq0, tsum_zero]
    positivity
  · intro P _
    simp [summable_zero]

end IsDiscreteHardyMoleculeAt

/-- Every discrete `(p, q, s)`-atom on a cube `Q` rescales by `2 ^ (-(N : ℝ) * b)` to a discrete
`(p, q, s, b)`-molecule centered at `Q.corner` of scale `Q.side`. -/
lemma IsDiscreteHardyAtomOn.isDiscreteHardyMoleculeAt {N : ℕ} (hN : 0 < N)
    {p q b : ℝ} {s : ℕ} {Q : DiscreteCube N} {a : (Fin N → ℤ) → ℝ}
    (hq : 1 < q) (hb : 1 / p - 1 / q + (s : ℝ) / N < b)
    (ha : IsDiscreteHardyAtomOn p (ENNReal.ofReal q) s Q a) :
    IsDiscreteHardyMoleculeAt p q s b (Q.side : ℝ) Q.corner ((2 : ℝ) ^ (-(N : ℝ) * b) • a) := by
  have hadm : IsAdmissibleAtomParams N p (ENNReal.ofReal q) s := ha.admissible
  have hp_pos : 0 < p := hadm.1
  have hp_le : p ≤ 1 := hadm.2.1
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hR : (1 : ℝ) ≤ Q.side := by exact_mod_cast Q.side_pos
  have hb_pos : 0 < b := by
    have h1 : (0 : ℝ) ≤ 1 / p - 1 / q := by
      have : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp_pos (lt_of_le_of_lt hp_le hq)
      linarith
    have h2 : (0 : ℝ) ≤ (s : ℝ) / N := by positivity
    linarith
  have hNb_nn : (0 : ℝ) ≤ (N : ℝ) * b := by positivity
  have hscale_le : (2 : ℝ) ^ (-(N : ℝ) * b) ≤ 1 := by
    rw [show -(N : ℝ) * b = -((N : ℝ) * b) by ring, Real.rpow_neg zero_le_two]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hNb_nn)
  have hlq_a : ∑ k ∈ Q.toFinset, |a k| ^ q ≤ (Q.side : ℝ) ^ ((N : ℝ) * (1 - q / p)) := by
    have hnot_top : (ENNReal.ofReal q) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hnorm := (isDiscreteHardyAtomOn_iff_finset.mp ha).2.2.1
    simp only [hnot_top, ↓reduceIte, ENNReal.toReal_ofReal (le_of_lt hq_pos)] at hnorm
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
      hnorm (le_of_lt hq_pos)
    have hsum_nn : 0 ≤ ∑ k ∈ Q.toFinset, |a k| ^ q :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one,
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
    have hcard : (Q.card : ℝ) ^ ((q⁻¹ - p⁻¹) * q) = (Q.side : ℝ) ^ ((N : ℝ) * (1 - q / p)) := by
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      have hexp : (q⁻¹ - p⁻¹) * q = 1 - q / p := by field_simp [hq_ne]
      rw [hexp, Q.card_eq_side_pow, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
    rwa [← hcard]
  have hlq_w :
      ∑' k, ((1 + (ellInfDist k Q.corner : ℝ) / Q.side) ^ ((N : ℝ) * b) *
          |((2 : ℝ) ^ (-(N : ℝ) * b) • a) k|) ^ q ≤
        (Q.side : ℝ) ^ ((N : ℝ) * (1 - q / p)) := by
    have hsupp :
        ∀ k ∉ Q.toFinset,
          ((1 + (ellInfDist k Q.corner : ℝ) / Q.side) ^ ((N : ℝ) * b) *
            |((2 : ℝ) ^ (-(N : ℝ) * b) • a) k|) ^ q = 0 := by
      intro k hk
      simp [ha.eq_zero_of_notMem hk, Real.zero_rpow (ne_of_gt hq_pos)]
    rw [tsum_eq_sum hsupp]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) hlq_a
    have hdist_le : (ellInfDist k Q.corner : ℝ) ≤ Q.side := by
      rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_iff] at hk
      have hsup : ellInfDist k Q.corner ≤ Q.side := by
        rw [ellInfDist_eq_sup]
        refine Finset.sup_le fun i _ => ?_
        have hi := hk i
        omega
      exact_mod_cast hsup
    have hfac_le : (1 + (ellInfDist k Q.corner : ℝ) / Q.side) ≤ 2 := by
      have : (ellInfDist k Q.corner : ℝ) / Q.side ≤ 1 :=
        (div_le_one (lt_of_lt_of_le zero_lt_one hR)).mpr hdist_le
      linarith
    have hpow_le : (1 + (ellInfDist k Q.corner : ℝ) / Q.side) ^ ((N : ℝ) * b) ≤
        (2 : ℝ) ^ ((N : ℝ) * b) :=
      Real.rpow_le_rpow (by positivity) hfac_le hNb_nn
    have hterm :
        (1 + (ellInfDist k Q.corner : ℝ) / Q.side) ^ ((N : ℝ) * b) *
          |((2 : ℝ) ^ (-(N : ℝ) * b) • a) k| ≤ |a k| := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
      calc
        (1 + (ellInfDist k Q.corner : ℝ) / Q.side) ^ ((N : ℝ) * b) *
            ((2 : ℝ) ^ (-(N : ℝ) * b) * |a k|)
          ≤ (2 : ℝ) ^ ((N : ℝ) * b) * ((2 : ℝ) ^ (-(N : ℝ) * b) * |a k|) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = ((2 : ℝ) ^ ((N : ℝ) * b) * (2 : ℝ) ^ (-(N : ℝ) * b)) * |a k| := by ring
        _ = 1 * |a k| := by
            rw [← Real.rpow_add zero_lt_two, show (N : ℝ) * b + -(N : ℝ) * b = 0 by ring,
              Real.rpow_zero]
        _ = |a k| := one_mul _
    exact Real.rpow_le_rpow (by positivity) hterm (le_of_lt hq_pos)
  refine ⟨hN, hadm, hq, hR, hb, ?_, ?_, ?_, hlq_w, ?_⟩
  · refine summable_of_ne_finset_zero (s := Q.toFinset) fun k hk => ?_
    simp [ha.eq_zero_of_notMem hk, Real.zero_rpow (ne_of_gt hq_pos)]
  · have hsupp : ∀ k ∉ Q.toFinset, |((2 : ℝ) ^ (-(N : ℝ) * b) • a) k| ^ q = 0 := by
      intro k hk
      simp [ha.eq_zero_of_notMem hk, Real.zero_rpow (ne_of_gt hq_pos)]
    rw [tsum_eq_sum hsupp]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hlq_a
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (le_of_lt hq_pos)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hscale_le
  · refine summable_of_ne_finset_zero (s := Q.toFinset) fun k hk => ?_
    simp [ha.eq_zero_of_notMem hk, Real.zero_rpow (ne_of_gt hq_pos)]
  · intro P hP
    have hsupp :
        ∀ k ∉ Q.toFinset,
          |((2 : ℝ) ^ (-(N : ℝ) * b) • a) k * discretePolyEval P k| = 0 := by
      intro k hk
      simp [ha.eq_zero_of_notMem hk]
    have hsupp0 :
        ∀ k ∉ Q.toFinset,
          ((2 : ℝ) ^ (-(N : ℝ) * b) • a) k * discretePolyEval P k = 0 := by
      intro k hk
      simp [ha.eq_zero_of_notMem hk]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp0]
    have hsum :
        ∑ k ∈ Q.toFinset, ((2 : ℝ) ^ (-(N : ℝ) * b) • a) k * discretePolyEval P k =
          (2 : ℝ) ^ (-(N : ℝ) * b) * ∑ k ∈ Q.toFinset, a k * discretePolyEval P k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, ha.moment_eq_zero hP, mul_zero]


/-! ### Dyadic shell tail estimates for discrete Hardy molecules -/

private lemma nat_lt_two_pow_mul {a b : ℕ} (hb : 0 < b) : a < 2 ^ a * b :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ hb)

/-- Summability and dyadic shell Hölder tail estimate for polynomial-weighted sums of a
discrete `(p, q, s, b)`-molecule outside concentric lattice cubes. -/
lemma discreteHardyMolecule_shell_tail_bound {N : ℕ} (hN : 0 < N) {p q b : ℝ} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p (ENNReal.ofReal q) s) (hq : 1 < q)
    (hb : 1 / p - 1 / q + (s : ℝ) / N < b) (L₀ : ℕ) (hL₀ : 0 < L₀) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {R : ℝ} {k₀ : Fin N → ℤ} {m : (Fin N → ℤ) → ℝ},
        IsDiscreteHardyMoleculeAt p q s b R k₀ m →
        let R₀ : ℕ := max (Nat.ceil R) L₀
        let Q : ℕ → DiscreteCube N := fun j => DiscreteCube.centered k₀ (2 ^ j * R₀)
        (∀ (j : ℕ) (Q' : DiscreteCube N),
          (Q' = Q j ∨ Q' = Q (j + 1)) →
          Summable (fun y : Fin N → ℤ =>
            |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s) ∧
          ∑' y : Fin N → ℤ, (if y ∉ (Q j).toFinset then
              |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s else 0) ≤
            C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
              ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 -
                1 / q)) * (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)) := by
  let q' : ℝ := q / (q - 1)
  have hqq' : q.HolderConjugate q' := by
    refine Real.holderConjugate_iff.mpr ⟨hq, ?_⟩
    dsimp [q']
    field_simp [sub_ne_zero.mpr (ne_of_gt hq)]
    ring
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq'_pos : 0 < q' := by dsimp [q']; exact div_pos hq_pos (sub_pos.mpr hq)
  have h1q' : 1 / q' = 1 - 1 / q := by
    dsimp [q']
    field_simp [ne_of_gt hq_pos, sub_ne_zero.mpr (ne_of_gt hq)]
  let ε : ℝ := (N : ℝ) * b - (N : ℝ) * (1 - 1 / q) - (s : ℝ)
  have hε_pos : 0 < ε := by
    have h1p : 1 ≤ 1 / p := one_le_one_div hadm.1 hadm.2.1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hb' : 1 - 1 / q + (s : ℝ) / N < b := by linarith
    have hmul := mul_lt_mul_of_pos_left hb' hN_pos
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hN_pos)] at hmul
    dsimp [ε]
    linarith
  have h2ε_lt : (2 : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε_pos)
  let C_geom : ℝ := (1 - (2 : ℝ) ^ (-ε))⁻¹
  let C_tail : ℝ :=
    (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') * (4 : ℝ) ^ s * (2 : ℝ) ^ ((N : ℝ) * b) * C_geom
  have hC_geom_pos : 0 < C_geom := inv_pos.mpr (sub_pos.mpr h2ε_lt)
  have hC_tail_pos : 0 < C_tail := by positivity
  refine ⟨C_tail, hC_tail_pos, fun {R} {k₀} {m} hm => ?_⟩
  dsimp only
  intro j Q' hQ'
  let R₀ : ℕ := max (Nat.ceil R) L₀
  let Q : ℕ → DiscreteCube N := fun i => DiscreteCube.centered k₀ (2 ^ i * R₀)
  let A : ℕ → Finset (Fin N → ℤ) := fun i =>
    match i with | 0 => (Q 0).toFinset | t + 1 => (Q (t + 1)).toFinset \ (Q t).toFinset
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hm.one_le_R
  have hR0_pos : 0 < R₀ := lt_of_lt_of_le hL₀ (le_max_right _ _)
  have hR0_ge : R ≤ (R₀ : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast le_max_left _ L₀)
  have hR0_le : (R₀ : ℝ) ≤ ((L₀ : ℝ) + 1) * R := by
    by_cases h : Nat.ceil R ≤ L₀
    · have : R₀ = L₀ := max_eq_right h
      rw [this]
      nlinarith [hm.one_le_R, show (0 : ℝ) ≤ L₀ from Nat.cast_nonneg L₀]
    · have hlt : L₀ < Nat.ceil R := Nat.lt_of_not_le h
      have : R₀ = Nat.ceil R := max_eq_left (le_of_lt hlt)
      rw [this]
      have hceil : (Nat.ceil R : ℝ) < R + 1 := Nat.ceil_lt_add_one (le_of_lt hR_pos)
      have hL01 : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
      nlinarith [hm.one_le_R]
  have hQ'_side : (2 : ℝ) ^ j * (R₀ : ℝ) ≤ (Q'.side : ℝ) := by
    have hside_mono : (2 ^ j * R₀ : ℝ) ≤ ((Q j).side : ℝ) := by
      simp only [Q, DiscreteCube.centered_side, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j * (R₀ : ℝ) by positivity]
    rcases hQ' with rfl | rfl
    · exact hside_mono
    · refine le_trans hside_mono ?_
      simp only [Q, DiscreteCube.centered_side]
      gcongr; norm_num
  have hQ'_corner : ellInfDist Q'.corner k₀ ≤ 2 ^ (j + 1) * R₀ := by
    have hcorner_eq : ∀ t : ℕ, ellInfDist (Q t).corner k₀ ≤ 2 ^ t * R₀ := fun t => by
      rw [ellInfDist_eq_sup]
      refine Finset.sup_le fun r _ => ?_
      simp only [Q, DiscreteCube.centered_corner, sub_sub_cancel_left, Int.natAbs_neg,
        Int.natAbs_natCast, le_rfl]
    rcases hQ' with rfl | rfl
    · exact le_trans (hcorner_eq j)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
    · exact hcorner_eq (j + 1)
  have hNb_pos : 0 < (N : ℝ) * b := by
    have h1' : 0 < 1 / p - 1 / q :=
      sub_pos.mpr (one_div_lt_one_div_of_lt hadm.1 (lt_of_le_of_lt hadm.2.1 hq))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hb_pos : 0 < b := lt_trans (by positivity) hm.decay_gt
    positivity
  have hshell_bound : ∀ i : ℕ, j < i →
      ∑ y ∈ A i, |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s ≤
        R ^ ((N : ℝ) * (1 / q - 1 / p)) * (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') *
          (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s * (R : ℝ) ^ ((N : ℝ) / q') *
          (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * (2 : ℝ) ^ (-(i : ℝ) * ε) := by
    intro i hi
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨t, rfl⟩
    have hj_le : j ≤ t := Nat.lt_succ_iff.mp hi
    let w : (Fin N → ℤ) → ℝ := fun y => (1 + (ellInfDist y k₀ : ℝ) / R) ^ ((N : ℝ) * b)
    have hw_pos : ∀ y, 0 < w y := fun y => Real.rpow_pos_of_pos (by positivity) _
    have hhold := Real.inner_le_Lp_mul_Lq (A (t + 1))
      (fun y => w y * |m y|)
      (fun y => (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s / w y) hqq'
    have hlhs :
        ∑ y ∈ A (t + 1), |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s ≤
          ∑ y ∈ A (t + 1), (w y * |m y|) *
            ((1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s / w y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hne : w y ≠ 0 := ne_of_gt (hw_pos y)
      field_simp [hne]
      exact le_rfl
    have hfirst :
        (∑ y ∈ A (t + 1), |(w y * |m y|)| ^ q) ^ (1 / q) ≤ R ^ ((N : ℝ) * (1 / q - 1 / p)) := by
      have hfin_le : ∑ y ∈ A (t + 1), (w y * |m y|) ^ q ≤ R ^ ((N : ℝ) * (1 - q / p)) := by
        refine le_trans (Summable.sum_le_tsum (A (t + 1)) (fun y _ => by positivity)
          hm.summable_weighted_lq) hm.weighted_lq_tsum_le
      have habs_eq :
          ∑ y ∈ A (t + 1), |(w y * |m y|)| ^ q = ∑ y ∈ A (t + 1), (w y * |m y|) ^ q := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_of_nonneg (mul_nonneg (le_of_lt (hw_pos y)) (abs_nonneg _))]
      rw [habs_eq]
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
        hfin_le (one_div_nonneg.mpr (le_of_lt hq_pos))
      rw [← Real.rpow_mul (le_of_lt hR_pos)] at hpow
      have hexp : (N : ℝ) * (1 - q / p) * (1 / q) = (N : ℝ) * (1 / q - 1 / p) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hadm.1]
      rwa [hexp] at hpow
    have hcard_le : ((A (t + 1)).card : ℝ) ≤ (3 * ((L₀ : ℝ) + 1) * (2 : ℝ) ^ (t + 1) * R) ^ N := by
      have hsub : (A (t + 1)).card ≤ (Q (t + 1)).card :=
        Finset.card_le_card Finset.sdiff_subset
      have hQc : ((Q (t + 1)).card : ℝ) = (2 * ((2 : ℝ) ^ (t + 1) * (R₀ : ℝ)) + 1) ^ N := by
        rw [DiscreteCube.card_eq_side_pow]
        simp only [Q, DiscreteCube.centered_side]
        push_cast; rfl
      have hbase : 2 * ((2 : ℝ) ^ (t + 1) * (R₀ : ℝ)) + 1 ≤
          3 * ((L₀ : ℝ) + 1) * (2 : ℝ) ^ (t + 1) * R := by
        have h1 : (1 : ℝ) ≤ ((L₀ : ℝ) + 1) * (2 : ℝ) ^ (t + 1) * R := by
          have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
          nlinarith [hm.one_le_R, show (0 : ℝ) ≤ L₀ from Nat.cast_nonneg L₀]
        nlinarith [hR0_le, show (0 : ℝ) ≤ (2 : ℝ) ^ (t + 1) from by positivity]
      calc
        ((A (t + 1)).card : ℝ) ≤ ((Q (t + 1)).card : ℝ) := by exact_mod_cast hsub
        _ = (2 * ((2 : ℝ) ^ (t + 1) * (R₀ : ℝ)) + 1) ^ N := hQc
        _ ≤ (3 * ((L₀ : ℝ) + 1) * (2 : ℝ) ^ (t + 1) * R) ^ N :=
            pow_le_pow_left₀ (by positivity) hbase N
    let C_pt : ℝ := (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s *
      (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ) -
        ((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))
    have hpt_ratio : ∀ y ∈ A (t + 1),
        |(1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s / w y| ≤ C_pt := by
      intro y hy
      rw [abs_of_nonneg (div_nonneg (by positivity) (le_of_lt (hw_pos y)))]
      have hy_in : y ∈ (Q (t + 1)).toFinset := (Finset.mem_sdiff.mp hy).1
      have hy_out : y ∉ (Q t).toFinset := (Finset.mem_sdiff.mp hy).2
      have hdist_up : ellInfDist y k₀ ≤ 2 ^ (t + 1) * R₀ :=
        (DiscreteCube.mem_centered_iff).mp (DiscreteCube.mem_toFinset.mp hy_in)
      have hdist_lo : 2 ^ t * R₀ < ellInfDist y k₀ := by
        by_contra hle
        push Not at hle
        exact hy_out (DiscreteCube.mem_toFinset.mpr ((DiscreteCube.mem_centered_iff).mpr hle))
      have hw_lo : (2 : ℝ) ^ (-((N : ℝ) * b)) *
          (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)) ≤ w y := by
        have h1 : (2 : ℝ) ^ (t : ℝ) ≤ 1 + (ellInfDist y k₀ : ℝ) / R := by
          have h2 : (2 : ℝ) ^ (t : ℝ) * R ≤ (ellInfDist y k₀ : ℝ) := by
            have hlt : ((2 ^ t * R₀ : ℕ) : ℝ) < (ellInfDist y k₀ : ℝ) := by exact_mod_cast hdist_lo
            calc
              (2 : ℝ) ^ (t : ℝ) * R = ((2 ^ t : ℕ) : ℝ) * R := by
                  rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
              _ ≤ ((2 ^ t : ℕ) : ℝ) * (R₀ : ℝ) := mul_le_mul_of_nonneg_left hR0_ge (by positivity)
              _ ≤ (ellInfDist y k₀ : ℝ) := by push_cast at hlt ⊢; exact le_of_lt hlt
          have hdiv : (2 : ℝ) ^ (t : ℝ) ≤ (ellInfDist y k₀ : ℝ) / R := (le_div_iff₀ hR_pos).mpr h2
          linarith
        have hpow := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hNb_pos)
        dsimp [w]
        rw [← Real.rpow_mul (by norm_num)] at hpow
        have hexp : (t : ℝ) * ((N : ℝ) * b) =
            -((N : ℝ) * b) + ((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b) := by
          push_cast; ring
        rw [hexp, Real.rpow_add (by norm_num)] at hpow
        exact hpow
      have hnum_up : (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s ≤
          (4 : ℝ) ^ s * (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ)) := by
        have h2j1 : 2 ^ (j + 1) * R₀ ≤ 2 ^ (t + 1) * R₀ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hj_le))
        have htri : ellInfDist y Q'.corner ≤ 2 * (2 ^ (t + 1) * R₀) :=
          le_trans (ellInfDist_triangle y k₀ Q'.corner)
            (le_trans (Nat.add_le_add hdist_up (by rw [ellInfDist_comm]; exact hQ'_corner))
              (le_trans (Nat.add_le_add_left h2j1 _) (by rw [two_mul])))
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ j * (R₀ : ℝ) := by positivity
        have hdiv_le : (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ) ≤
            2 * ((2 : ℝ) ^ ((t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j : ℝ)) := by
          calc
            (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)
              ≤ (2 * ((2 : ℝ) ^ (t + 1) * (R₀ : ℝ))) / ((2 : ℝ) ^ j * (R₀ : ℝ)) :=
                div_le_div₀ (by positivity) (by exact_mod_cast htri) hden_pos hQ'_side
            _ = 2 * ((2 : ℝ) ^ ((t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j : ℝ)) := by
                have hR0_ne : (R₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR0_pos)
                simp only [Real.rpow_natCast]
                field_simp [hR0_ne]
        have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j : ℝ) := by
          rw [one_le_div (by positivity)]
          simp only [Real.rpow_natCast]
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_trans hj_le (Nat.le_succ t))
        have hbase_le : 1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ) ≤
            4 * (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) - (j : ℝ)) := by
          rw [Real.rpow_sub zero_lt_two]
          linarith
        have hpow_s := pow_le_pow_left₀ (by positivity) hbase_le s
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
          ← Real.rpow_mul (by positivity)] at hpow_s
        have hexp_s : (((t + 1 : ℕ) : ℝ) - (j : ℝ)) * (s : ℝ) =
            ((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ) := by ring
        rwa [hexp_s] at hpow_s
      calc
        (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s / w y
          ≤ ((4 : ℝ) ^ s * (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ))) /
              ((2 : ℝ) ^ (-((N : ℝ) * b)) *
                (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))) :=
            div_le_div₀ (by positivity) hnum_up (by positivity) hw_lo
        _ = C_pt := by
            dsimp [C_pt]
            rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two,
              ← Real.rpow_neg zero_le_two]
            calc
              (4 : ℝ) ^ s * (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ)) *
                  ((2 : ℝ) ^ (- -((N : ℝ) * b)) *
                    (2 : ℝ) ^ (-(((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))))
                = (4 : ℝ) ^ s * (2 : ℝ) ^ (- -((N : ℝ) * b)) *
                    ((2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ)) *
                      (2 : ℝ) ^ (-(((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)))) := by ring
              _ = _ := by
                  rw [← Real.rpow_add zero_lt_two]
                  simp only [neg_neg]
                  ring_nf
    have hsecond :
        (∑ y ∈ A (t + 1), |(1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s / w y| ^ q') ^
            (1 / q') ≤
          (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') * (R : ℝ) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) * C_pt := by
      have hC_pt_nn : 0 ≤ C_pt := by positivity
      have hsum_le :
          ∑ y ∈ A (t + 1),
              |(1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s / w y| ^ q' ≤
            ((A (t + 1)).card : ℝ) * C_pt ^ q' := by
        calc
          ∑ y ∈ A (t + 1),
              |(1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s / w y| ^ q'
            ≤ ∑ _y ∈ A (t + 1), C_pt ^ q' :=
              Finset.sum_le_sum fun y hy =>
                Real.rpow_le_rpow (abs_nonneg _) (hpt_ratio y hy) (le_of_lt hq'_pos)
          _ = ((A (t + 1)).card : ℝ) * C_pt ^ q' := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum_le
        (one_div_nonneg.mpr (le_of_lt hq'_pos))
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hC_pt_nn _),
        ← Real.rpow_mul hC_pt_nn, mul_one_div_cancel (ne_of_gt hq'_pos), Real.rpow_one] at hpow
      have hcard_rpow : ((A (t + 1)).card : ℝ) ^ (1 / q') ≤
          (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') * (R : ℝ) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) := by
        have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le
          (one_div_nonneg.mpr (le_of_lt hq'_pos))
        rw [← Real.rpow_natCast _ N, ← Real.rpow_mul (by positivity)] at h1
        have hsplit : (3 * ((L₀ : ℝ) + 1) * (2 : ℝ) ^ (t + 1) * R) ^ ((N : ℝ) * (1 / q')) =
            (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') * (R : ℝ) ^ ((N : ℝ) / q') *
              (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) := by
          rw [← Real.rpow_natCast (2 : ℝ) (t + 1)]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul zero_le_two]
          have hNq' : (N : ℝ) * (1 / q') = (N : ℝ) / q' := by ring
          rw [hNq']
          ring_nf
        rwa [← hsplit]
      exact le_trans hpow (mul_le_mul_of_nonneg_right hcard_rpow hC_pt_nn)
    have hprod_le := le_trans hlhs (le_trans hhold
      (mul_le_mul hfirst hsecond
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        (by positivity)))
    have hexp_2 :
        (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) * C_pt =
          (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s * (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) *
            (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ε) := by
      dsimp [C_pt]
      have heq1 :
          (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) *
              (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ) -
                ((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)) =
            (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ε) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1
        have hNq' : (N : ℝ) / q' = (N : ℝ) * (1 - 1 / q) := by
          rw [div_eq_mul_one_div, h1q']
        dsimp [ε]
        rw [hNq']
        ring
      calc
        (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) *
            ((2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s *
              (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ) -
                ((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)))
          = (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s *
              ((2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) *
                (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) * (s : ℝ) -
                  ((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))) := by ring
        _ = _ := by rw [heq1]; ring
    refine le_trans hprod_le (le_of_eq ?_)
    calc
      R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          ((3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') * (R : ℝ) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) * C_pt)
        = R ^ ((N : ℝ) * (1 / q - 1 / p)) * (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') *
            (R : ℝ) ^ ((N : ℝ) / q') *
            ((2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) / q')) * C_pt) := by ring
      _ = R ^ ((N : ℝ) * (1 / q - 1 / p)) * (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s * (R : ℝ) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * (2 : ℝ) ^ (-((t.succ : ℕ) : ℝ) * ε) := by
          rw [hexp_2]
          have ht : ((t.succ : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) := rfl
          rw [ht]
          ring
  let g : (Fin N → ℤ) → ℝ :=
    fun y => |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s
  let B_tail : ℝ := C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
    ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q)) * (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)
  have hfin_bound : ∀ F : Finset (Fin N → ℤ),
      ∑ y ∈ F, (if y ∉ (Q j).toFinset then g y else 0) ≤ B_tail := by
    intro F
    let M : ℕ := max (j + 1) (F.sup (fun y => ellInfDist y k₀) + 1)
    have hM_gt : j < M := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)
    have hF_sub : F.filter (fun y => y ∉ (Q j).toFinset) ⊆
        (Finset.Ico (j + 1) (M + 1)).biUnion A := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hy_dist : ellInfDist y k₀ ≤ 2 ^ M * R₀ := by
        have h1 : ellInfDist y k₀ ≤ F.sup (fun z => ellInfDist z k₀) :=
          Finset.le_sup (f := fun z => ellInfDist z k₀) hy.1
        have h2 : ellInfDist y k₀ < M := lt_of_le_of_lt h1
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
        exact le_of_lt (lt_trans h2 (nat_lt_two_pow_mul hR0_pos))
      have hy_in_M : y ∈ (Q M).toFinset :=
        DiscreteCube.mem_toFinset.mpr ((DiscreteCube.mem_centered_iff).mpr hy_dist)
      have hrec : ∀ n : ℕ, j ≤ n → y ∈ (Q n).toFinset → y ∉ (Q j).toFinset →
          ∃ i ∈ Finset.Ico (j + 1) (n + 1), y ∈ A i := by
        intro n hn hyn hyj
        induction n, hn using Nat.le_induction with
        | base => exact absurd hyn hyj
        | succ t ht ih =>
          by_cases hyt : y ∈ (Q t).toFinset
          · rcases ih hyt with ⟨i, hi_mem, hyA⟩
            exact ⟨i, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi_mem).1,
              Nat.le_succ_of_le (Finset.mem_Ico.mp hi_mem).2⟩, hyA⟩
          · exact ⟨t + 1, Finset.mem_Ico.mpr ⟨Nat.succ_le_succ ht, Nat.lt_succ_self _⟩,
              Finset.mem_sdiff.mpr ⟨hyn, hyt⟩⟩
      rcases hrec M (le_of_lt hM_gt) hy_in_M hy.2 with ⟨i, hi_mem, hyA⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi_mem, hyA⟩
    have hg_nn : ∀ y, 0 ≤ g y := fun y => by positivity
    have hdisj : Set.PairwiseDisjoint (Finset.Ico (j + 1) (M + 1) : Set ℕ) A := by
      intro i₁ hi₁ i₂ hi₂ hne
      rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have hswap : ∀ {a b : ℕ}, a < b → b ∈ Finset.Ico (j + 1) (M + 1) →
          ∀ {z}, z ∈ A a → z ∈ A b → False := by
        intro a b hab hb z hza hzb
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0) with ⟨tb, rfl⟩
        have hsub : A a ⊆ (Q tb).toFinset := by
          intro w hw
          have hw_in : w ∈ (Q a).toFinset := by
            cases a with
            | zero => exact hw
            | succ ta => exact (Finset.mem_sdiff.mp hw).1
          rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_centered_iff] at hw_in ⊢
          exact le_trans hw_in (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
            (Nat.lt_succ_iff.mp hab)))
        exact (Finset.mem_sdiff.mp hzb).2 (hsub hza)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hswap hlt (Finset.mem_Ico.mpr hi₂) hy₁ hy₂
      · exact hswap hgt (Finset.mem_Ico.mpr hi₁) hy₂ hy₁
    have hsum_step1 :
        ∑ y ∈ F, (if y ∉ (Q j).toFinset then g y else 0) =
          ∑ y ∈ F.filter (fun y => y ∉ (Q j).toFinset), g y := by
      rw [Finset.sum_filter]
    have hsum_step2 :
        ∑ y ∈ F.filter (fun y => y ∉ (Q j).toFinset), g y ≤
          ∑ i ∈ Finset.Ico (j + 1) (M + 1), ∑ y ∈ A i, g y := by
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => hg_nn _
    have hsum_geom :
        ∑ i ∈ Finset.Ico (j + 1) (M + 1), (2 : ℝ) ^ (-(i : ℝ) * ε) ≤
          (2 : ℝ) ^ (-(j : ℝ) * ε) * C_geom := by
      have hbij :
          ∑ i ∈ Finset.Ico (j + 1) (M + 1), (2 : ℝ) ^ (-(i : ℝ) * ε) =
            ∑ u ∈ Finset.range (M - j), (2 : ℝ) ^ (-((j + 1 + u : ℕ) : ℝ) * ε) := by
        refine Finset.sum_bij (fun i _ => i - (j + 1)) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro u hu; rw [Finset.mem_range] at hu
          refine ⟨j + 1 + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          rw [Nat.add_sub_cancel' (Finset.mem_Ico.mp hi).1]
      rw [hbij]
      have hterm :
          ∑ u ∈ Finset.range (M - j), (2 : ℝ) ^ (-((j + 1 + u : ℕ) : ℝ) * ε) ≤
            ∑ u ∈ Finset.range (M - j), (2 : ℝ) ^ (-(j : ℝ) * ε) * ((2 : ℝ) ^ (-ε)) ^ u := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hexp : -((j + 1 + u : ℕ) : ℝ) * ε = -(j : ℝ) * ε + (-ε) + (u : ℝ) * (-ε) := by
          push_cast; ring
        rw [hexp, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, mul_assoc]
        have h2e_le : (2 : ℝ) ^ (-ε) ≤ 1 := le_of_lt h2ε_lt
        have hpow_u : (2 : ℝ) ^ ((u : ℝ) * (-ε)) = ((2 : ℝ) ^ (-ε)) ^ u := by
          rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        rw [hpow_u]
        calc
          (2 : ℝ) ^ (-(j : ℝ) * ε) * ((2 : ℝ) ^ (-ε) * ((2 : ℝ) ^ (-ε)) ^ u)
            ≤ (2 : ℝ) ^ (-(j : ℝ) * ε) * (1 * ((2 : ℝ) ^ (-ε)) ^ u) := by
              gcongr
          _ = (2 : ℝ) ^ (-(j : ℝ) * ε) * ((2 : ℝ) ^ (-ε)) ^ u := by ring
      refine le_trans hterm ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hgeom := summable_geometric_of_lt_one (by positivity) h2ε_lt
      calc
        ∑ u ∈ Finset.range (M - j), ((2 : ℝ) ^ (-ε)) ^ u
          ≤ ∑' u : ℕ, ((2 : ℝ) ^ (-ε)) ^ u := hgeom.sum_le_tsum _ (fun _ _ => by positivity)
        _ = C_geom := tsum_geometric_of_lt_one (by positivity) h2ε_lt
    have hsum_shells :
        ∑ i ∈ Finset.Ico (j + 1) (M + 1), ∑ y ∈ A i, g y ≤
          R ^ ((N : ℝ) * (1 / q - 1 / p)) * (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s * (R : ℝ) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * ((2 : ℝ) ^ (-(j : ℝ) * ε) * C_geom) := by
      calc
        ∑ i ∈ Finset.Ico (j + 1) (M + 1), ∑ y ∈ A i, g y
          ≤ ∑ i ∈ Finset.Ico (j + 1) (M + 1),
              (R ^ ((N : ℝ) * (1 / q - 1 / p)) * (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') *
                (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s * (R : ℝ) ^ ((N : ℝ) / q') *
                (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * (2 : ℝ) ^ (-(i : ℝ) * ε)) :=
            Finset.sum_le_sum fun i hi =>
              hshell_bound i (Nat.succ_le_iff.mp (Finset.mem_Ico.mp hi).1)
        _ = R ^ ((N : ℝ) * (1 / q - 1 / p)) * (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') *
              (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s * (R : ℝ) ^ ((N : ℝ) / q') *
              (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) *
              ∑ i ∈ Finset.Ico (j + 1) (M + 1), (2 : ℝ) ^ (-(i : ℝ) * ε) := by
            rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    have hB_eq :
        R ^ ((N : ℝ) * (1 / q - 1 / p)) * (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s * (R : ℝ) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * ((2 : ℝ) ^ (-(j : ℝ) * ε) * C_geom) = B_tail := by
      have hNq' : (N : ℝ) / q' = (N : ℝ) * (1 - 1 / q) := by
        rw [div_eq_mul_one_div, h1q']
      have hpow_2j : (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) * ε) =
          ((2 : ℝ) ^ j) ^ ((N : ℝ) * (1 - 1 / q)) * (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) := by
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1
        dsimp [ε]
        ring
      have hpow_R : ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q)) =
          ((2 : ℝ) ^ j) ^ ((N : ℝ) * (1 - 1 / q)) * (R : ℝ) ^ ((N : ℝ) / q') := by
        rw [Real.mul_rpow (by positivity) (le_of_lt hR_pos), hNq']
      dsimp [B_tail, C_tail]
      rw [hpow_R]
      calc
        R ^ ((N : ℝ) * (1 / q - 1 / p)) * (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ ((N : ℝ) * b) * (4 : ℝ) ^ s * (R : ℝ) ^ ((N : ℝ) / q') *
            (2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * ((2 : ℝ) ^ (-(j : ℝ) * ε) * C_geom)
          = (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) / q') * (4 : ℝ) ^ s * (2 : ℝ) ^ ((N : ℝ) * b) * C_geom *
              R ^ ((N : ℝ) * (1 / q - 1 / p)) * (R : ℝ) ^ ((N : ℝ) / q') *
              ((2 : ℝ) ^ (-(j : ℝ) * (s : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) * ε)) := by ring
        _ = _ := by rw [hpow_2j]; ring
    exact le_trans (le_trans hsum_step1.le hsum_step2) (le_trans hsum_shells hB_eq.le)
  have hsumm_out : Summable fun y : Fin N → ℤ => if y ∉ (Q j).toFinset then g y else 0 :=
    summable_of_sum_le (fun y => by split_ifs <;> positivity) hfin_bound
  have hsumm_in : Summable fun y : Fin N → ℤ => if y ∈ (Q j).toFinset then g y else 0 := by
    refine summable_of_ne_finset_zero (s := (Q j).toFinset) fun y hy => by simp [hy]
  have hsumm_all : Summable g := by
    have hsplit : g = (fun y => if y ∈ (Q j).toFinset then g y else 0) +
        (fun y => if y ∉ (Q j).toFinset then g y else 0) := by
      ext y; by_cases hy : y ∈ (Q j).toFinset <;> simp [hy]
    rw [hsplit]
    exact hsumm_in.add hsumm_out
  exact ⟨hsumm_all, hsumm_out.tsum_le_of_sum_le hfin_bound⟩

end PaperLib.DiscreteHardy
