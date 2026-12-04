/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.DiscreteHardyMolecule

import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.ReproducingKernel

/-!
# Molecular Atomic Decomposition in Discrete Hardy Spaces

This module proves the Coifman--Weiss / Boza--Carro molecular atomic decomposition theorem on
$\mathbb{Z}^N$ using polynomial reproducing kernels and dyadic shell Abel summation under standard
Lean axioms.

## Main results

* `PaperLib.DiscreteHardy.exists_molecule_pNorm_bound`: uniform atomic $H^p_{q,s}(\mathbb{Z}^N)$
  quasi-norm bound over all discrete $(p, q, s, b)$-molecules independent of center and scale.
* `PaperLib.DiscreteHardy.IsDiscreteHardyMoleculeAt.memDiscreteAtomicHardy`,
  `PaperLib.DiscreteHardy.IsDiscreteHardyMolecule.memDiscreteAtomicHardy`: atomic membership of
  discrete Hardy molecules.

## References

* [S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31--50]
* [R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*,
  Bull. Amer. Math. Soc. **83** (1977), 569--645]
* [M. H. Taibleson and G. Weiss, *The molecular characterization of certain Hardy spaces*,
  Astérisque **77** (1980), 67--149]

## Tags

discrete Hardy space, Hardy molecule, atomic decomposition
-/

public section

open Filter MeasureTheory Finset
open scoped Topology

namespace PaperLib.DiscreteHardy

private lemma finset_tsum_comm {α β : Type*} (s : Finset α) (f : α → β → ℝ)
    (hf : ∀ a ∈ s, Summable (f a)) :
    ∑ a ∈ s, ∑' b, f a b = ∑' b, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]
    have hsum_s : Summable (fun b => ∑ x ∈ s, f x b) :=
      summable_sum fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [← (hf a (Finset.mem_insert_self a s)).tsum_add hsum_s]
    refine tsum_congr fun b => (Finset.sum_insert (s := s) (f := fun x => f x b) ha).symm

private lemma nat_lt_two_pow_mul {a b : ℕ} (hb : 0 < b) : a < 2 ^ a * b :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ hb)

private lemma atom_abs_le_one_pt {N : ℕ} {p : ℝ} {q : ENNReal} {s : ℕ}
    {b : (Fin N → ℤ) → ℝ} (hb : IsDiscreteHardyAtom p q s b) (k : Fin N → ℤ) :
    |b k| ≤ 1 := by
  rcases hb with ⟨Q, hQ⟩
  by_cases hk : k ∈ Q.toFinset
  · have hle : |b k| ^ p ≤ 1 :=
      le_trans (Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hk)
        hQ.lp_sum_le_one
    by_contra hgt
    push Not at hgt
    linarith [Real.one_lt_rpow hgt hQ.admissible.1]
  · simp [hQ.eq_zero_of_notMem hk]

private noncomputable def molCube {N : ℕ} (k₀ : Fin N → ℤ) (R₀ j : ℕ) : DiscreteCube N :=
  DiscreteCube.centered k₀ (2 ^ j * R₀)

private noncomputable def molAnnulus {N : ℕ} (k₀ : Fin N → ℤ) (R₀ : ℕ) :
    ℕ → Finset (Fin N → ℤ)
  | 0 => (molCube k₀ R₀ 0).toFinset
  | t + 1 => (molCube k₀ R₀ (t + 1)).toFinset \ (molCube k₀ R₀ t).toFinset

private noncomputable def molShell {N : ℕ} (m : (Fin N → ℤ) → ℝ) (k₀ : Fin N → ℤ)
    (R₀ j : ℕ) (k : Fin N → ℤ) : ℝ :=
  if k ∈ molAnnulus k₀ R₀ j then m k else 0

private lemma molCube_subset_succ {N : ℕ} (k₀ : Fin N → ℤ) (R₀ j : ℕ) :
    (molCube k₀ R₀ j).toFinset ⊆ (molCube k₀ R₀ (j + 1)).toFinset := by
  intro z hz
  simp only [molCube, DiscreteCube.mem_toFinset, DiscreteCube.mem_centered_iff] at hz ⊢
  exact le_trans hz (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))

private lemma molR0_bounds {R : ℝ} (hR1 : 1 ≤ R) {L₀ : ℕ} (hL₀ : 0 < L₀) :
    let R₀ := max (Nat.ceil R) L₀
    0 < R₀ ∧ R ≤ (R₀ : ℝ) ∧ (R₀ : ℝ) ≤ ((L₀ : ℝ) + 1) * R := by
  intro R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨lt_of_lt_of_le hL₀ (le_max_right _ _),
    le_trans (Nat.le_ceil R) (by exact_mod_cast le_max_left _ L₀), ?_⟩
  dsimp [R₀]
  by_cases h : Nat.ceil R ≤ L₀
  · rw [max_eq_right h]; nlinarith [hR1, show (0 : ℝ) ≤ L₀ from Nat.cast_nonneg L₀]
  · have hlt : L₀ < Nat.ceil R := Nat.lt_of_not_le h
    rw [max_eq_left (le_of_lt hlt)]
    have hceil : (Nat.ceil R : ℝ) < R + 1 := Nat.ceil_lt_add_one (le_of_lt hR_pos)
    have hL01 : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
    nlinarith [hR1]

private lemma molCube_side_ge {N : ℕ} (k₀ : Fin N → ℤ) {L₀ R₀ : ℕ} (h : L₀ ≤ R₀) (j : ℕ) :
    L₀ ≤ (molCube k₀ R₀ j).side := by
  have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  simp only [molCube, DiscreteCube.centered_side]
  nlinarith

private lemma molCube_card_up {N : ℕ} (k₀ : Fin N → ℤ) {R : ℝ} (hR1 : 1 ≤ R)
    {L₀ R₀ : ℕ} (hR0_le : (R₀ : ℝ) ≤ ((L₀ : ℝ) + 1) * R) (j : ℕ) :
    ((molCube k₀ R₀ j).card : ℝ) ≤ (3 * ((L₀ : ℝ) + 1) * (2 : ℝ) ^ j * R) ^ N := by
  rw [DiscreteCube.card_eq_side_pow]
  simp only [molCube, DiscreteCube.centered_side, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  refine pow_le_pow_left₀ (by positivity) ?_ N
  have h1 : (1 : ℝ) ≤ ((L₀ : ℝ) + 1) * (2 : ℝ) ^ j * R := by
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith [hR1, show (0 : ℝ) ≤ L₀ from Nat.cast_nonneg L₀]
  have h2R0 : (2 : ℝ) ^ j * (R₀ : ℝ) ≤ (2 : ℝ) ^ j * (((L₀ : ℝ) + 1) * R) :=
    mul_le_mul_of_nonneg_left hR0_le (by positivity)
  linarith

private lemma molCube_card_lo {N : ℕ} (k₀ : Fin N → ℤ) {R : ℝ} (hR : 0 < R)
    {R₀ : ℕ} (hR0_ge : R ≤ (R₀ : ℝ)) (j : ℕ) :
    (2 * (2 : ℝ) ^ j * R) ^ N ≤ ((molCube k₀ R₀ j).card : ℝ) := by
  rw [DiscreteCube.card_eq_side_pow]
  simp only [molCube, DiscreteCube.centered_side, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  refine pow_le_pow_left₀ (by positivity) ?_ N
  nlinarith [hR0_ge, show (0 : ℝ) ≤ (2 : ℝ) ^ j from by positivity]

private lemma molCube_p_q_inv {N : ℕ} {p q : ℝ} (hp_pos : 0 < p) (hp_le : p ≤ 1) (hq : 1 < q)
    (k₀ : Fin N → ℤ) {R : ℝ} (hR1 : 1 ≤ R) {L₀ R₀ : ℕ}
    (hR0_le : (R₀ : ℝ) ≤ ((L₀ : ℝ) + 1) * R) (j : ℕ) :
    ((molCube k₀ R₀ j).card : ℝ) ^ (p⁻¹ - q⁻¹) ≤
      (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) * (1 / p - 1 / q)) *
        (2 : ℝ) ^ ((j : ℝ) * (N : ℝ) * (1 / p - 1 / q)) * R ^ ((N : ℝ) * (1 / p - 1 / q)) := by
  have hexp_nn : 0 ≤ p⁻¹ - q⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hp_pos (le_trans hp_le (le_of_lt hq)))
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (molCube_card_up k₀ hR1 hR0_le j) hexp_nn
  rw [← Real.rpow_natCast _ N, ← Real.rpow_mul (by positivity)] at h1
  have hsplit : (3 * ((L₀ : ℝ) + 1) * (2 : ℝ) ^ j * R) ^ ((N : ℝ) * (p⁻¹ - q⁻¹)) =
      (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) * (1 / p - 1 / q)) *
        (2 : ℝ) ^ ((j : ℝ) * (N : ℝ) * (1 / p - 1 / q)) * R ^ ((N : ℝ) * (1 / p - 1 / q)) := by
    rw [← Real.rpow_natCast (2 : ℝ) j]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two]
    simp only [one_div]
    ring_nf
  rwa [← hsplit]

private lemma molecule_delta_pos {N s : ℕ} (hN : 0 < N) {p q b : ℝ}
    (hb : 1 / p - 1 / q + (s : ℝ) / N < b) :
    0 < (N : ℝ) * (b - (1 / p - 1 / q)) := by
  have h1 : 1 / p - 1 / q < b := by
    have : (0 : ℝ) ≤ (s : ℝ) / N := by positivity
    linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity

private lemma two_pow_neg_p_delta_lt_one {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    (2 : ℝ) ^ (-p * δ) < 1 := by
  rw [show (-p * δ) = -(p * δ) by ring, Real.rpow_neg zero_le_two]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (mul_pos hp hδ))

private lemma molecule_shell_part {N : ℕ} (hN : 0 < N) {p q b : ℝ} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p (ENNReal.ofReal q) s) (hq : 1 < q)
    (hb : 1 / p - 1 / q + (s : ℝ) / N < b)
    (C_proj : ℝ) (hC_proj : 0 < C_proj)
    (hproj_bd : ∀ (Q : DiscreteCube N) (f : (Fin N → ℤ) → ℝ),
      (∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q) ^ (1 / q) ≤
        C_proj * (∑ k ∈ Q.toFinset, |f k| ^ q) ^ (1 / q))
    (L₀ : ℕ) (hL₀ : 0 < L₀)
    {R : ℝ} {k₀ : Fin N → ℤ} {m : (Fin N → ℤ) → ℝ}
    (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    let R₀ := max (Nat.ceil R) L₀
    let δ := (N : ℝ) * (b - (1 / p - 1 / q))
    let C_series := (1 - (2 : ℝ) ^ (-p * δ))⁻¹
    let C_base1 := (1 + C_proj) * (2 : ℝ) ^ ((N : ℝ) * b) *
      (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) * (1 / p - 1 / q))
    ∃ (lam1 : ℕ → ℝ) (a1 : ℕ → (Fin N → ℤ) → ℝ),
      IsDiscreteAtomicDecomp p (ENNReal.ofReal q) s
        (fun k => ∑' j : ℕ, lam1 j * a1 j k) lam1 a1 ∧
      (∀ j k, lam1 j * a1 j k =
        molShell m k₀ R₀ j k - discreteMomentProj (molCube k₀ R₀ j) s (molShell m k₀ R₀ j) k) ∧
      ∑' j : ℕ, |lam1 j| ^ p ≤ C_base1 ^ p * C_series := by
  intro R₀ δ C_series C_base1
  have hp_pos : 0 < p := hadm.1
  have hp_le : p ≤ 1 := hadm.2.1
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hqtop : (ENNReal.ofReal q) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hδ_pos : 0 < δ := molecule_delta_pos hN hb
  have h2pδ_lt : (2 : ℝ) ^ (-p * δ) < 1 := two_pow_neg_p_delta_lt_one hp_pos hδ_pos
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hm.one_le_R
  obtain ⟨_, hR0_ge, hR0_le⟩ := molR0_bounds hm.one_le_R hL₀
  let Q := molCube k₀ R₀
  let A := molAnnulus k₀ R₀
  let m_shell := molShell m k₀ R₀
  let f_j : ℕ → (Fin N → ℤ) → ℝ := fun j k => m_shell j k - discreteMomentProj (Q j) s (m_shell j) k
  let M₁ : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ ((N : ℝ) * b) * R ^ ((N : ℝ) * (1 / q - 1 / p)) * (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)
  have hM₁_pos : ∀ j : ℕ, 0 < M₁ j := fun j => by positivity
  have hm_shell_lq : ∀ j : ℕ,
      (∑ k ∈ (Q j).toFinset, |m_shell j k| ^ q) ^ (1 / q) ≤ M₁ j := by
    intro j
    have hNb_nn : 0 ≤ (N : ℝ) * b := by
      have : 0 < 1 / p - 1 / q :=
        sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos (lt_of_le_of_lt hp_le hq))
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hb_pos : 0 < b := lt_trans (by positivity) hm.decay_gt
      positivity
    cases j with
    | zero =>
      have hsum_le : ∑ k ∈ (Q 0).toFinset, |m_shell 0 k| ^ q ≤ R ^ ((N : ℝ) * (1 - q / p)) := by
        have heq : ∑ k ∈ (Q 0).toFinset, |m_shell 0 k| ^ q = ∑ k ∈ (Q 0).toFinset, |m k| ^ q :=
          Finset.sum_congr rfl fun k hk => by simp [m_shell, molShell, molAnnulus, Q, hk]
        rw [heq]
        exact le_trans (Summable.sum_le_tsum _ (fun _ _ => by positivity) hm.summable_lq)
          hm.lq_tsum_le
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum_le
        (one_div_nonneg.mpr (le_of_lt hq_pos))
      rw [← Real.rpow_mul (le_of_lt hR_pos)] at hpow
      have hexp : (N : ℝ) * (1 - q / p) * (1 / q) = (N : ℝ) * (1 / q - 1 / p) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos]
      rw [hexp] at hpow
      dsimp [M₁]
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * b) := Real.one_le_rpow (by norm_num) hNb_nn
      calc
        (∑ k ∈ (Q 0).toFinset, |m_shell 0 k| ^ q) ^ (1 / q)
          ≤ 1 * R ^ ((N : ℝ) * (1 / q - 1 / p)) := by simpa using hpow
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * b) * R ^ ((N : ℝ) * (1 / q - 1 / p)) := by gcongr
    | succ t =>
      have hpt : ∀ k ∈ A (t + 1), |m k| ^ q ≤
          ((2 : ℝ) ^ ((N : ℝ) * b) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))) ^ q *
            ((1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |m k|) ^ q := by
        intro k hk
        have hk_out : k ∉ (Q t).toFinset := (Finset.mem_sdiff.mp hk).2
        have hdist_lo : 2 ^ t * R₀ < ellInfDist k k₀ := by
          by_contra hle; push Not at hle
          exact hk_out (DiscreteCube.mem_toFinset.mpr ((DiscreteCube.mem_centered_iff).mpr hle))
        have h1 : (2 : ℝ) ^ (t : ℝ) ≤ 1 + (ellInfDist k k₀ : ℝ) / R := by
          have h2 : (2 : ℝ) ^ (t : ℝ) * R ≤ (ellInfDist k k₀ : ℝ) := by
            have hlt : ((2 ^ t * R₀ : ℕ) : ℝ) < (ellInfDist k k₀ : ℝ) := by exact_mod_cast hdist_lo
            calc
              (2 : ℝ) ^ (t : ℝ) * R = ((2 ^ t : ℕ) : ℝ) * R := by
                  rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
              _ ≤ ((2 ^ t : ℕ) : ℝ) * (R₀ : ℝ) := mul_le_mul_of_nonneg_left hR0_ge (by positivity)
              _ ≤ (ellInfDist k k₀ : ℝ) := by push_cast at hlt ⊢; exact le_of_lt hlt
          linarith [(le_div_iff₀ hR_pos).mpr h2]
        have hpow := Real.rpow_le_rpow (by positivity) h1 hNb_nn
        rw [← Real.rpow_mul zero_le_two] at hpow
        have hexp : (t : ℝ) * ((N : ℝ) * b) =
            ((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b) - (N : ℝ) * b := by push_cast; ring
        rw [hexp, Real.rpow_sub zero_lt_two] at hpow
        have hmul : |m k| ≤
          (2 : ℝ) ^ ((N : ℝ) * b) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)) *
            ((1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |m k|) := by
          rw [show -((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b) =
            -(((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)) by ring, Real.rpow_neg zero_le_two]
          have hdiv_le : (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)) / (2 : ℝ) ^ ((N : ℝ) * b) ≤
              (1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) := hpow
          have h1' : 1 ≤
            ((2 : ℝ) ^ ((N : ℝ) * b) * ((2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)))⁻¹) *
              (1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) := by
            have hpos1 : 0 < (2 : ℝ) ^ ((N : ℝ) * b) := by positivity
            have hpos2 : 0 < (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)) := by positivity
            calc
              1 = ((2 : ℝ) ^ ((N : ℝ) * b) * ((2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)))⁻¹) *
                  ((2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)) / (2 : ℝ) ^ ((N : ℝ) * b)) := by
                  field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
          calc
            |m k| = 1 * |m k| := (one_mul _).symm
            _ ≤ (((2 : ℝ) ^ ((N : ℝ) * b) * ((2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)))⁻¹) *
                (1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b)) * |m k| := by gcongr
            _ = _ := by ring
        have hqpow := Real.rpow_le_rpow (abs_nonneg _) hmul (le_of_lt hq_pos)
        rwa [Real.mul_rpow (by positivity) (by positivity)] at hqpow
      have hsum_le : ∑ k ∈ (Q (t + 1)).toFinset, |m_shell (t + 1) k| ^ q ≤
          ((2 : ℝ) ^ ((N : ℝ) * b) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))) ^ q *
            R ^ ((N : ℝ) * (1 - q / p)) := by
        have hsplit_sum : ∑ k ∈ (Q (t + 1)).toFinset, |m_shell (t + 1) k| ^ q =
            ∑ k ∈ A (t + 1), |m k| ^ q := by
          rw [← Finset.sum_filter_add_sum_filter_not (Q (t + 1)).toFinset (fun k => k ∈ A (t + 1))]
          have hz : ∑ k ∈ (Q (t + 1)).toFinset.filter (fun k => k ∉ A (t + 1)),
              |m_shell (t + 1) k| ^ q = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hnot : k ∉ molAnnulus k₀ R₀ (t + 1) := (Finset.mem_filter.mp hk).2
              simp [m_shell, molShell, hnot, Real.zero_rpow (ne_of_gt hq_pos)]
          rw [hz, add_zero]
          have hfil : (Q (t + 1)).toFinset.filter (fun k => k ∈ A (t + 1)) = A (t + 1) := by
            ext k
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hk => (Finset.mem_sdiff.mp hk).1
          rw [hfil]
          refine Finset.sum_congr rfl fun k hk => by
            have hk' : k ∈ molAnnulus k₀ R₀ (t + 1) := hk
            simp [m_shell, molShell, hk']
        rw [hsplit_sum]
        calc
          ∑ k ∈ A (t + 1), |m k| ^ q
            ≤ ∑ k ∈ A (t + 1),
                ((2 : ℝ) ^ ((N : ℝ) * b) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))) ^ q *
                  ((1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |m k|) ^ q :=
              Finset.sum_le_sum hpt
          _ = ((2 : ℝ) ^ ((N : ℝ) * b) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))) ^ q *
                ∑ k ∈ A (t + 1), ((1 + (ellInfDist k k₀ : ℝ) / R) ^ ((N : ℝ) * b) * |m k|) ^ q := by
              rw [← Finset.mul_sum]
          _ ≤ ((2 : ℝ) ^ ((N : ℝ) * b) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b))) ^ q *
                R ^ ((N : ℝ) * (1 - q / p)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_trans (Summable.sum_le_tsum _ (fun _ _ => by positivity)
                hm.summable_weighted_lq) hm.weighted_lq_tsum_le
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum_le
        (one_div_nonneg.mpr (le_of_lt hq_pos))
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one,
        ← Real.rpow_mul (le_of_lt hR_pos)] at hpow
      have hexp : (N : ℝ) * (1 - q / p) * (1 / q) = (N : ℝ) * (1 / q - 1 / p) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos]
      rw [hexp] at hpow
      dsimp [M₁]
      linarith [show (2 : ℝ) ^ ((N : ℝ) * b) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * ((N : ℝ) * b)) *
          R ^ ((N : ℝ) * (1 / q - 1 / p)) =
          (2 : ℝ) ^ ((N : ℝ) * b) * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
            (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * (N : ℝ) * b) by ring_nf]
  let lam1 : ℕ → ℝ := fun j =>
    (1 + C_proj) * M₁ j * ((Q j).card : ℝ) ^ (p⁻¹ - (ENNReal.ofReal q).toReal⁻¹)
  let a1 : ℕ → (Fin N → ℤ) → ℝ := fun j k =>
    if k ∈ (Q j).toFinset then (lam1 j)⁻¹ * f_j j k else 0
  have ha1_atom : ∀ j : ℕ, IsDiscreteHardyAtom p (ENNReal.ofReal q) s (a1 j) := fun j =>
    ⟨Q j, by
      have hproj_j := hproj_bd (Q j) (m_shell j)
      have hproj_j' :
          (∑ k ∈ (Q j).toFinset, |discreteMomentProj (Q j) s (m_shell j) k| ^
            (ENNReal.ofReal q).toReal) ^ (1 / (ENNReal.ofReal q).toReal) ≤
          C_proj * (∑ k ∈ (Q j).toFinset, |m_shell j k| ^ (ENNReal.ofReal q).toReal) ^
            (1 / (ENNReal.ofReal q).toReal) := by
        simpa [ENNReal.toReal_ofReal (le_of_lt hq_pos)] using hproj_j
      have hshell_j' :
          (∑ k ∈ (Q j).toFinset, |m_shell j k| ^ (ENNReal.ofReal q).toReal) ^
            (1 / (ENNReal.ofReal q).toReal) ≤ M₁ j := by
        simpa [ENNReal.toReal_ofReal (le_of_lt hq_pos)] using hm_shell_lq j
      have ha_on := isDiscreteHardyAtomOn_sub_discreteMomentProj_finite hqtop hadm
        hproj_j' hC_proj (hM₁_pos j) hshell_j'
      exact ha_on⟩
  have hlam1_le : ∀ j : ℕ, |lam1 j| ≤ C_base1 * (2 : ℝ) ^ (-(j : ℝ) * δ) := by
    intro j
    have hlam1_nn : 0 ≤ lam1 j := by dsimp [lam1]; positivity
    rw [abs_of_nonneg hlam1_nn]
    dsimp [lam1, M₁]
    rw [ENNReal.toReal_ofReal (le_of_lt hq_pos)]
    have hcard_le := molCube_p_q_inv hp_pos hp_le hq k₀ hm.one_le_R hR0_le j
    calc
      (1 + C_proj) * ((2 : ℝ) ^ ((N : ℝ) * b) * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)) * ((Q j).card : ℝ) ^ (p⁻¹ - q⁻¹)
        ≤ (1 + C_proj) * ((2 : ℝ) ^ ((N : ℝ) * b) * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
            (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)) *
            ((3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) * (1 / p - 1 / q)) *
              (2 : ℝ) ^ ((j : ℝ) * (N : ℝ) * (1 / p - 1 / q)) * R ^ ((N : ℝ) * (1 / p -
                1 / q))) := by
          gcongr
      _ = C_base1 * (R ^ ((N : ℝ) * (1 / q - 1 / p)) * R ^ ((N : ℝ) * (1 / p - 1 / q))) *
            ((2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) * (2 : ℝ) ^ ((j : ℝ) * (N : ℝ) * (1 / p -
              1 / q))) := by
          dsimp [C_base1]; ring
      _ = C_base1 * 1 * (2 : ℝ) ^ (-(j : ℝ) * δ) := by
          rw [← Real.rpow_add hR_pos, ← Real.rpow_add zero_lt_two]
          have hR0' : (N : ℝ) * (1 / q - 1 / p) + (N : ℝ) * (1 / p - 1 / q) = 0 := by ring
          have hd0 : -(j : ℝ) * (N : ℝ) * b + (j : ℝ) * (N : ℝ) * (1 / p - 1 / q) =
            -(j : ℝ) * δ := by dsimp [δ]; ring
          rw [hR0', Real.rpow_zero, hd0]
      _ = C_base1 * (2 : ℝ) ^ (-(j : ℝ) * δ) := by ring
  have hlam1_p_summ : Summable fun j : ℕ => |lam1 j| ^ p := by
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (fun j => ?_)
      ((summable_geometric_of_lt_one (by positivity) h2pδ_lt).mul_left (C_base1 ^ p))
    have hpow := Real.rpow_le_rpow (abs_nonneg _) (hlam1_le j) (le_of_lt hp_pos)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two] at hpow
    have hpow2 : (2 : ℝ) ^ (-(j : ℝ) * δ * p) = ((2 : ℝ) ^ (-p * δ)) ^ j := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-p * δ)) j, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rwa [hpow2] at hpow
  have hlam1_p_tsum : ∑' j : ℕ, |lam1 j| ^ p ≤ C_base1 ^ p * C_series := by
    calc
      ∑' j : ℕ, |lam1 j| ^ p
        ≤ ∑' j : ℕ, C_base1 ^ p * ((2 : ℝ) ^ (-p * δ)) ^ j := by
          refine Summable.tsum_le_tsum (fun j => ?_) hlam1_p_summ
            ((summable_geometric_of_lt_one (by positivity) h2pδ_lt).mul_left (C_base1 ^ p))
          have hpow := Real.rpow_le_rpow (abs_nonneg _) (hlam1_le j) (le_of_lt hp_pos)
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two] at hpow
          have hpow2 : (2 : ℝ) ^ (-(j : ℝ) * δ * p) = ((2 : ℝ) ^ (-p * δ)) ^ j := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-p * δ)) j, ← Real.rpow_mul zero_le_two]
            congr 1; ring
          rwa [hpow2] at hpow
      _ = C_base1 ^ p * C_series := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2pδ_lt]
  have hf_eq_prod : ∀ j k, lam1 j * a1 j k = f_j j k := by
    intro j k
    have hlam1_ne : lam1 j ≠ 0 := by
      dsimp [lam1]
      have hcard_pos : (0 : ℝ) < (Q j).card := Nat.cast_pos.mpr (Q j).card_pos
      positivity
    by_cases hk : k ∈ (Q j).toFinset
    · simp [a1, hk, mul_inv_cancel_left₀ hlam1_ne]
    · have hm0 : m_shell j k = 0 := by
        have hnotA : k ∉ molAnnulus k₀ R₀ j := by
          cases j with
          | zero => exact hk
          | succ t => exact fun h => hk (Finset.mem_sdiff.mp h).1
        simp [m_shell, molShell, hnotA]
      simp [a1, hk, f_j, hm0, discreteMomentProj_eq_zero_of_notMem hk]
  refine ⟨lam1, a1, ⟨hadm, ha1_atom, hlam1_p_summ, fun k => ?_⟩, hf_eq_prod, hlam1_p_tsum⟩
  have hlam1_abs : Summable fun j : ℕ => |lam1 j| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => hlam1_le j) ?_
    have h2δ_lt : (2 : ℝ) ^ (-δ) < 1 := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ_pos)
    have heq : (fun j : ℕ => C_base1 * (2 : ℝ) ^ (-(j : ℝ) * δ)) =
        fun j => C_base1 * ((2 : ℝ) ^ (-δ)) ^ j := by
      ext j
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) j, ← Real.rpow_mul zero_le_two]; congr 1; ring_nf
    rw [heq]
    exact (summable_geometric_of_lt_one (by positivity) h2δ_lt).mul_left C_base1
  have hpt : Summable fun j : ℕ => lam1 j * a1 j k := by
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hlam1_abs
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (atom_abs_le_one_pt (ha1_atom j) k)
  exact ⟨hpt, rfl⟩

private lemma mol_tail_proj_lq {N : ℕ} {p q b R : ℝ} {s : ℕ}
    (hq : 1 < q) (C_proj C_ker C_tail : ℝ) (hC_proj : 0 < C_proj) (hC_ker : 0 < C_ker)
    (hC_tail : 0 < C_tail)
    (hproj_bd : ∀ (Q : DiscreteCube N) (f : (Fin N → ℤ) → ℝ),
      (∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q) ^ (1 / q) ≤
        C_proj * (∑ k ∈ Q.toFinset, |f k| ^ q) ^ (1 / q))
    {k₀ : Fin N → ℤ} {m : (Fin N → ℤ) → ℝ} (hR : 0 < R) (R₀ : ℕ)
    (j : ℕ) (Q' : DiscreteCube N)
    (hQ'_card : ((2 : ℝ) ^ j * R) ^ N ≤ (Q'.card : ℝ))
    (W' : (Fin N → ℤ) → (Fin N → ℤ) → ℝ)
    (hW'_supp : ∀ y k, k ∉ Q'.toFinset → W' y k = 0)
    (hW'_bnd : ∀ y k, k ∈ Q'.toFinset →
      |W' y k| ≤ C_ker * (Q'.card : ℝ)⁻¹ * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s)
    (htail_summ : Summable fun y : Fin N → ℤ =>
      |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s)
    (htail_le : ∑' y : Fin N → ℤ, (if y ∉ (molCube k₀ R₀ j).toFinset then
        |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s else 0) ≤
      C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) * ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q)) *
        (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)) :
    let h' : (Fin N → ℤ) → ℝ := fun k =>
      if k ∈ Q'.toFinset then
        ∑' y : Fin N → ℤ, (if y ∉ (molCube k₀ R₀ j).toFinset then m y * W' y k else 0)
      else 0
    (∑ k ∈ Q'.toFinset, |discreteMomentProj Q' s h' k| ^ q) ^ (1 / q) ≤
      C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
        (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) := by
  intro h'
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hsumm_ker : ∀ k : Fin N → ℤ, Summable fun y : Fin N → ℤ => |m y * W' y k| := by
    intro k
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_)
      (htail_summ.mul_left (C_ker * (Q'.card : ℝ)⁻¹))
    by_cases hk : k ∈ Q'.toFinset
    · rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hW'_bnd y k hk) (abs_nonneg _))
        (le_of_eq (by ring))
    · rw [hW'_supp y k hk, mul_zero, abs_zero]; positivity
  have hproj := hproj_bd Q' h'
  have hpt_h : ∀ k ∈ Q'.toFinset,
      |h' k| ≤ C_ker * (Q'.card : ℝ)⁻¹ *
        (C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q)) *
          (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)) := by
    intro k hk
    dsimp [h']
    simp only [hk, ↓reduceIte]
    have hsumm_y : Summable fun y : Fin N → ℤ =>
        if y ∉ (molCube k₀ R₀ j).toFinset then m y * W' y k else 0 := by
      refine Summable.of_abs ?_
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) (hsumm_ker k)
      by_cases hy : y ∈ (molCube k₀ R₀ j).toFinset
      · simp only [hy, not_true_eq_false, ↓reduceIte, abs_zero]; positivity
      · simp only [hy, not_false_eq_true, ↓reduceIte, abs_mul, le_rfl]
    have htsum_abs := norm_tsum_le_tsum_norm hsumm_y.norm
    simp only [Real.norm_eq_abs] at htsum_abs
    have hterm_le : ∀ y : Fin N → ℤ,
        |if y ∉ (molCube k₀ R₀ j).toFinset then m y * W' y k else 0| ≤
          C_ker * (Q'.card : ℝ)⁻¹ *
            (if y ∉ (molCube k₀ R₀ j).toFinset then
              |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s else 0) := by
      intro y
      by_cases hy : y ∈ (molCube k₀ R₀ j).toFinset
      · simp [hy]
      · have hT : (y ∉ (molCube k₀ R₀ j).toFinset) = True := eq_true hy
        simp only [hT, ↓reduceIte, abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_left (hW'_bnd y k hk) (abs_nonneg _))
          (le_of_eq (by ring))
    have hsumm_out : Summable fun y : Fin N → ℤ =>
        if y ∉ (molCube k₀ R₀ j).toFinset then
          |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s else 0 := by
      refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun y => ?_)
        htail_summ
      by_cases hy : y ∈ (molCube k₀ R₀ j).toFinset
      · simp only [hy, not_true_eq_false, ↓reduceIte]; positivity
      · simp only [hy, not_false_eq_true, ↓reduceIte, le_rfl]
    calc
      |∑' y : Fin N → ℤ, if y ∉ (molCube k₀ R₀ j).toFinset then m y * W' y k else 0|
        ≤ ∑' y : Fin N → ℤ, |if y ∉ (molCube k₀ R₀ j).toFinset then m y * W' y k else 0| :=
          htsum_abs
      _ ≤ ∑' y : Fin N → ℤ, C_ker * (Q'.card : ℝ)⁻¹ *
            (if y ∉ (molCube k₀ R₀ j).toFinset then
              |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s else 0) :=
          Summable.tsum_le_tsum hterm_le hsumm_y.abs (hsumm_out.mul_left _)
      _ = C_ker * (Q'.card : ℝ)⁻¹ * ∑' y : Fin N → ℤ,
            (if y ∉ (molCube k₀ R₀ j).toFinset then
              |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s else 0) :=
          tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left htail_le (by positivity)
  let M_h : ℝ := C_ker * (Q'.card : ℝ)⁻¹ *
    (C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
      ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q)) * (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b))
  have hM_h_nn : 0 ≤ M_h := by dsimp [M_h]; positivity
  have hlq_h : (∑ k ∈ Q'.toFinset, |h' k| ^ q) ^ (1 / q) ≤ (Q'.card : ℝ) ^ (1 / q) * M_h := by
    have h1 : ∑ k ∈ Q'.toFinset, |h' k| ^ q ≤ (Q'.card : ℝ) * M_h ^ q := by
      calc
        ∑ k ∈ Q'.toFinset, |h' k| ^ q
          ≤ ∑ _k ∈ Q'.toFinset, M_h ^ q :=
            Finset.sum_le_sum fun k hk => Real.rpow_le_rpow (abs_nonneg _) (hpt_h k hk)
              (le_of_lt hq_pos)
        _ = (Q'.card : ℝ) * M_h ^ q := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h1
      (one_div_nonneg.mpr (le_of_lt hq_pos))
    rwa [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM_h_nn _),
      ← Real.rpow_mul hM_h_nn, mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one] at h2
  have hcard_inv : (Q'.card : ℝ) ^ (1 / q) * (Q'.card : ℝ)⁻¹ ≤
      ((2 : ℝ) ^ j * R) ^ (-((N : ℝ) * (1 - 1 / q))) := by
    have hcard_pos : (0 : ℝ) < Q'.card := Nat.cast_pos.mpr Q'.card_pos
    have heq_p : (Q'.card : ℝ) ^ (1 / q) * (Q'.card : ℝ)⁻¹ =
        (Q'.card : ℝ) ^ (-(1 - 1 / q)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hcard_pos]
      congr 1; ring
    rw [heq_p]
    have hexp_le : -(1 - 1 / q) ≤ 0 := by
      have : 1 / q < 1 := (div_lt_one hq_pos).mpr hq
      linarith
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hQ'_card hexp_le
    rwa [← Real.rpow_natCast _ N, ← Real.rpow_mul (by positivity),
      show (N : ℝ) * -(1 - 1 / q) = -((N : ℝ) * (1 - 1 / q)) by ring] at h1
  refine le_trans hproj (le_trans (mul_le_mul_of_nonneg_left hlq_h (le_of_lt hC_proj)) ?_)
  dsimp [M_h]
  calc
    C_proj * ((Q'.card : ℝ) ^ (1 / q) *
        (C_ker * (Q'.card : ℝ)⁻¹ *
          (C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
            ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q)) * (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b))))
      = C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) *
          (((Q'.card : ℝ) ^ (1 / q) * (Q'.card : ℝ)⁻¹) *
            ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q))) := by ring
    _ ≤ C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) *
          (((2 : ℝ) ^ j * R) ^ (-((N : ℝ) * (1 - 1 / q))) *
            ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q))) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]

private lemma molecule_tail_part {N : ℕ} (hN : 0 < N) {p q b : ℝ} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p (ENNReal.ofReal q) s) (hq : 1 < q)
    (hb : 1 / p - 1 / q + (s : ℝ) / N < b)
    (C_proj : ℝ) (hC_proj : 0 < C_proj)
    (hproj_bd : ∀ (Q : DiscreteCube N) (f : (Fin N → ℤ) → ℝ),
      (∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q) ^ (1 / q) ≤
        C_proj * (∑ k ∈ Q.toFinset, |f k| ^ q) ^ (1 / q))
    (L₀ : ℕ) (C_ker : ℝ) (hL₀ : 0 < L₀) (hC_ker : 0 < C_ker)
    (hker : ∀ (Q : DiscreteCube N), L₀ ≤ Q.side → ∀ (y : Fin N → ℤ),
      ∃ W : (Fin N → ℤ) → ℝ, (∀ k ∉ Q.toFinset, W k = 0) ∧
        (∀ P ∈ polyDegreeLE N s,
          ∑ k ∈ Q.toFinset, W k * discretePolyEval P k = discretePolyEval P y) ∧
        (∀ k ∈ Q.toFinset,
          |W k| ≤ C_ker * (Q.card : ℝ)⁻¹ * (1 + (ellInfDist y Q.corner : ℝ) / (Q.side : ℝ)) ^ s))
    (C_tail : ℝ) (hC_tail : 0 < C_tail)
    (htail : ∀ {R : ℝ} {k₀ : Fin N → ℤ} {m : (Fin N → ℤ) → ℝ},
      IsDiscreteHardyMoleculeAt p q s b R k₀ m →
      have R₀ := max (Nat.ceil R) L₀
      have Q := fun j => DiscreteCube.centered k₀ (2 ^ j * R₀)
      ∀ (j : ℕ) (Q' : DiscreteCube N), Q' = Q j ∨ Q' = Q (j + 1) →
        (Summable fun y => |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s) ∧
        ∑' y : Fin N → ℤ, (if y ∉ (Q j).toFinset then
            |m y| * (1 + (ellInfDist y Q'.corner : ℝ) / (Q'.side : ℝ)) ^ s else 0) ≤
          C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
            ((2 : ℝ) ^ j * R) ^ ((N : ℝ) * (1 - 1 / q)) * (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b))
    {R : ℝ} {k₀ : Fin N → ℤ} {m : (Fin N → ℤ) → ℝ}
    (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    let R₀ := max (Nat.ceil R) L₀
    let δ := (N : ℝ) * (b - (1 / p - 1 / q))
    let C_series := (1 - (2 : ℝ) ^ (-p * δ))⁻¹
    let C_base2 := 4 * (C_proj * C_ker * C_tail) *
      (6 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) * (1 / p - 1 / q))
    ∃ (Φ_curr : ℕ → (Fin N → ℤ) → ℝ) (lam2 : ℕ → ℝ) (a2 : ℕ → (Fin N → ℤ) → ℝ),
      IsDiscreteAtomicDecomp p (ENNReal.ofReal q) s
        (fun k => ∑' j : ℕ, lam2 j * a2 j k) lam2 a2 ∧
      (∀ t k, discreteMomentProj (molCube k₀ R₀ 0) s (molShell m k₀ R₀ 0) k = -Φ_curr 0 k ∧
        discreteMomentProj (molCube k₀ R₀ (t + 1)) s (molShell m k₀ R₀ (t + 1)) k +
          Φ_curr (t + 1) k = lam2 t * a2 t k + Φ_curr t k) ∧
      (∀ j k, |Φ_curr j k| ≤
        C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)) ∧
      ∑' j : ℕ, |lam2 j| ^ p ≤ C_base2 ^ p * C_series := by
  intro R₀ δ C_series C_base2
  have hp_pos : 0 < p := hadm.1
  have hp_le : p ≤ 1 := hadm.2.1
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hqtop : (ENNReal.ofReal q) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hδ_pos : 0 < δ := molecule_delta_pos hN hb
  have h2pδ_lt : (2 : ℝ) ^ (-p * δ) < 1 := two_pow_neg_p_delta_lt_one hp_pos hδ_pos
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hm.one_le_R
  obtain ⟨_, hR0_ge, hR0_le⟩ := molR0_bounds hm.one_le_R hL₀
  let Q := molCube k₀ R₀
  let A := molAnnulus k₀ R₀
  let m_shell := molShell m k₀ R₀
  have hQ_side_ge : ∀ j : ℕ, L₀ ≤ (Q j).side := fun j => molCube_side_ge k₀ (le_max_right _ _) j
  choose W_ker hW_supp hW_rep hW_bnd using fun (j : ℕ) (y : Fin N → ℤ) =>
    hker (Q j) (hQ_side_ge j) y
  let h_curr : ℕ → (Fin N → ℤ) → ℝ := fun j k =>
    if k ∈ (Q j).toFinset then
      ∑' y : Fin N → ℤ, (if y ∉ (Q j).toFinset then m y * W_ker j y k else 0)
    else 0
  let h_next : ℕ → (Fin N → ℤ) → ℝ := fun j k =>
    if k ∈ (Q (j + 1)).toFinset then
      ∑' y : Fin N → ℤ, (if y ∉ (Q j).toFinset then m y * W_ker (j + 1) y k else 0)
    else 0
  let Φ_curr : ℕ → (Fin N → ℤ) → ℝ := fun j => discreteMomentProj (Q j) s (h_curr j)
  let Φ_next : ℕ → (Fin N → ℤ) → ℝ := fun j => discreteMomentProj (Q (j + 1)) s (h_next j)
  let ψ : ℕ → (Fin N → ℤ) → ℝ := fun j k => Φ_next j k - Φ_curr j k
  have hsumm_ker_curr : ∀ (j : ℕ) (k : Fin N → ℤ),
      Summable fun y : Fin N → ℤ => |m y * W_ker j y k| := by
    intro j k
    have htail_j := (htail hm j (Q j) (Or.inl rfl)).1
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_)
      (htail_j.mul_left (C_ker * ((Q j).card : ℝ)⁻¹))
    by_cases hk : k ∈ (Q j).toFinset
    · rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hW_bnd j y k hk) (abs_nonneg _))
        (le_of_eq (by ring))
    · rw [hW_supp j y k hk, mul_zero, abs_zero]; positivity
  have hsumm_ker_next : ∀ (j : ℕ) (k : Fin N → ℤ),
      Summable fun y : Fin N → ℤ => |m y * W_ker (j + 1) y k| := by
    intro j k
    have htail_j := (htail hm j (Q (j + 1)) (Or.inr rfl)).1
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_)
      (htail_j.mul_left (C_ker * ((Q (j + 1)).card : ℝ)⁻¹))
    by_cases hk : k ∈ (Q (j + 1)).toFinset
    · rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hW_bnd (j + 1) y k hk) (abs_nonneg _))
        (le_of_eq (by ring))
    · rw [hW_supp (j + 1) y k hk, mul_zero, abs_zero]; positivity
  have hΦ_curr_mom : ∀ (j : ℕ) {P : MvPolynomial (Fin N) ℝ}, P ∈ polyDegreeLE N s →
      ∑ k ∈ (Q j).toFinset, Φ_curr j k * discretePolyEval P k =
        ∑' y : Fin N → ℤ, (if y ∉ (Q j).toFinset then m y * discretePolyEval P y else 0) := by
    intro j P hP
    have horth := discreteMomentProj_orthogonal (Q j) s (h_curr j) hP
    have hproj_eq :
        ∑ k ∈ (Q j).toFinset, Φ_curr j k * discretePolyEval P k =
          ∑ k ∈ (Q j).toFinset, h_curr j k * discretePolyEval P k := by
      simp_rw [sub_mul, Finset.sum_sub_distrib] at horth; linarith
    rw [hproj_eq]
    have hsumm_k : ∀ k ∈ (Q j).toFinset,
        Summable fun y : Fin N → ℤ =>
          (if y ∉ (Q j).toFinset then m y * W_ker j y k else 0) * discretePolyEval P k := by
      intro k _
      refine Summable.of_abs ?_
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_)
        ((hsumm_ker_curr j k).mul_right |discretePolyEval P k|)
      by_cases hy : y ∈ (Q j).toFinset
      · simp only [hy, not_true_eq_false, ↓reduceIte, zero_mul, abs_zero]; positivity
      · simp only [hy, not_false_eq_true, ↓reduceIte, abs_mul, le_rfl]
    have h1 :
        ∑ k ∈ (Q j).toFinset, h_curr j k * discretePolyEval P k =
          ∑ k ∈ (Q j).toFinset, ∑' y : Fin N → ℤ,
            (if y ∉ (Q j).toFinset then m y * W_ker j y k else 0) * discretePolyEval P k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      dsimp [h_curr]
      simp only [hk, ↓reduceIte, ← tsum_mul_right]
    rw [h1, finset_tsum_comm _ _ hsumm_k]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ (Q j).toFinset
    · simp [hy]
    · have hT : (y ∉ (Q j).toFinset) = True := eq_true hy
      simp only [hT, ↓reduceIte]
      have heq :
          (∑ k ∈ (Q j).toFinset, m y * W_ker j y k * discretePolyEval P k) =
            m y * ∑ k ∈ (Q j).toFinset, W_ker j y k * discretePolyEval P k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq, hW_rep j y P hP]
  have hΦ_next_mom : ∀ (j : ℕ) {P : MvPolynomial (Fin N) ℝ}, P ∈ polyDegreeLE N s →
      ∑ k ∈ (Q (j + 1)).toFinset, Φ_next j k * discretePolyEval P k =
        ∑' y : Fin N → ℤ, (if y ∉ (Q j).toFinset then m y * discretePolyEval P y else 0) := by
    intro j P hP
    have horth := discreteMomentProj_orthogonal (Q (j + 1)) s (h_next j) hP
    have hproj_eq :
        ∑ k ∈ (Q (j + 1)).toFinset, Φ_next j k * discretePolyEval P k =
          ∑ k ∈ (Q (j + 1)).toFinset, h_next j k * discretePolyEval P k := by
      simp_rw [sub_mul, Finset.sum_sub_distrib] at horth; linarith
    rw [hproj_eq]
    have hsumm_k : ∀ k ∈ (Q (j + 1)).toFinset,
        Summable fun y : Fin N → ℤ =>
          (if y ∉ (Q j).toFinset then m y * W_ker (j + 1) y k else 0) * discretePolyEval P k := by
      intro k _
      refine Summable.of_abs ?_
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_)
        ((hsumm_ker_next j k).mul_right |discretePolyEval P k|)
      by_cases hy : y ∈ (Q j).toFinset
      · simp only [hy, not_true_eq_false, ↓reduceIte, zero_mul, abs_zero]; positivity
      · simp only [hy, not_false_eq_true, ↓reduceIte, abs_mul, le_rfl]
    have h1 :
        ∑ k ∈ (Q (j + 1)).toFinset, h_next j k * discretePolyEval P k =
          ∑ k ∈ (Q (j + 1)).toFinset, ∑' y : Fin N → ℤ,
            (if y ∉ (Q j).toFinset then m y * W_ker (j + 1) y k else 0) * discretePolyEval P k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      dsimp [h_next]
      simp only [hk, ↓reduceIte, ← tsum_mul_right]
    rw [h1, finset_tsum_comm _ _ hsumm_k]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ (Q j).toFinset
    · simp [hy]
    · have hT : (y ∉ (Q j).toFinset) = True := eq_true hy
      simp only [hT, ↓reduceIte]
      have heq :
          (∑ k ∈ (Q (j + 1)).toFinset, m y * W_ker (j + 1) y k * discretePolyEval P k) =
            m y * ∑ k ∈ (Q (j + 1)).toFinset, W_ker (j + 1) y k * discretePolyEval P k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq, hW_rep (j + 1) y P hP]
  have hQ_sub : ∀ j : ℕ, (Q j).toFinset ⊆ (Q (j + 1)).toFinset := molCube_subset_succ k₀ R₀
  have hΦ_curr_lq : ∀ j : ℕ,
      (∑ k ∈ (Q (j + 1)).toFinset, |Φ_curr j k| ^ q) ^ (1 / q) ≤
        C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) := by
    intro j
    have heq : ∑ k ∈ (Q (j + 1)).toFinset, |Φ_curr j k| ^ q =
        ∑ k ∈ (Q j).toFinset, |Φ_curr j k| ^ q := by
      rw [← Finset.sum_subset (hQ_sub j)]
      intro k _ hk
      simp [Φ_curr, discreteMomentProj_eq_zero_of_notMem hk, Real.zero_rpow (ne_of_gt hq_pos)]
    rw [heq]
    have hle1 : (2 : ℝ) ^ j * R ≤ 2 * (2 : ℝ) ^ j * R := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j * R by positivity]
    have hcard_lo : ((2 : ℝ) ^ j * R) ^ N ≤ ((Q j).card : ℝ) :=
      le_trans (pow_le_pow_left₀ (by positivity) hle1 N) (molCube_card_lo k₀ hR_pos hR0_ge j)
    have htail_j := htail hm j (Q j) (Or.inl rfl)
    exact mol_tail_proj_lq hq C_proj C_ker C_tail hC_proj hC_ker hC_tail hproj_bd hR_pos R₀ j
      (Q j) hcard_lo (W_ker j) (hW_supp j) (hW_bnd j) htail_j.1 htail_j.2
  have hΦ_next_lq : ∀ j : ℕ,
      (∑ k ∈ (Q (j + 1)).toFinset, |Φ_next j k| ^ q) ^ (1 / q) ≤
        C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) := by
    intro j
    have hle1 : (2 : ℝ) ^ j * R ≤ 2 * (2 : ℝ) ^ (j + 1) * R := by
      have : (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity]
      nlinarith [hR_pos]
    have hcard_lo : ((2 : ℝ) ^ j * R) ^ N ≤ ((Q (j + 1)).card : ℝ) :=
      le_trans (pow_le_pow_left₀ (by positivity) hle1 N) (molCube_card_lo k₀ hR_pos hR0_ge (j + 1))
    have htail_j := htail hm j (Q (j + 1)) (Or.inr rfl)
    exact mol_tail_proj_lq hq C_proj C_ker C_tail hC_proj hC_ker hC_tail hproj_bd hR_pos R₀ j
      (Q (j + 1)) hcard_lo (W_ker (j + 1)) (hW_supp (j + 1)) (hW_bnd (j + 1))
      htail_j.1 htail_j.2
  let M₂ : ℕ → ℝ := fun j =>
    4 * (C_proj * C_ker * C_tail) * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
      (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)
  have hM₂_pos : ∀ j : ℕ, 0 < M₂ j := fun j => by positivity
  have hψ_lq : ∀ j : ℕ,
      (∑ k ∈ (Q (j + 1)).toFinset, |ψ j k| ^ q) ^ (1 / q) ≤ M₂ j := by
    intro j
    let A0 : ℝ := C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
      (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b)
    have hA0_nn : 0 ≤ A0 := by positivity
    have hsum_le : ∑ k ∈ (Q (j + 1)).toFinset, |ψ j k| ^ q ≤
        (2 : ℝ) ^ q * (∑ k ∈ (Q (j + 1)).toFinset, |Φ_next j k| ^ q +
          ∑ k ∈ (Q (j + 1)).toFinset, |Φ_curr j k| ^ q) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have htri : |ψ j k| ≤ 2 * max |Φ_next j k| |Φ_curr j k| := by
        dsimp [ψ]
        have h1 := abs_sub (Φ_next j k) (Φ_curr j k)
        linarith [le_max_left |Φ_next j k| |Φ_curr j k|, le_max_right |Φ_next j k| |Φ_curr j k|]
      have hpow := Real.rpow_le_rpow (abs_nonneg _) htri (le_of_lt hq_pos)
      rw [Real.mul_rpow zero_le_two (by positivity)] at hpow
      have hmax : (max |Φ_next j k| |Φ_curr j k|) ^ q ≤ |Φ_next j k| ^ q + |Φ_curr j k| ^ q := by
        rcases le_total |Φ_next j k| |Φ_curr j k| with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (Φ_next j k)) q]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (Φ_curr j k)) q]
      exact le_trans hpow (mul_le_mul_of_nonneg_left hmax (by positivity))
    have hnext_q : ∑ k ∈ (Q (j + 1)).toFinset, |Φ_next j k| ^ q ≤ A0 ^ q := by
      have h1 := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
        (hΦ_next_lq j) (le_of_lt hq_pos)
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
        one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one] at h1
    have hcurr_q : ∑ k ∈ (Q (j + 1)).toFinset, |Φ_curr j k| ^ q ≤ A0 ^ q := by
      have h1 := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
        (hΦ_curr_lq j) (le_of_lt hq_pos)
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
        one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one] at h1
    have htot_q : ∑ k ∈ (Q (j + 1)).toFinset, |ψ j k| ^ q ≤ (2 : ℝ) ^ q * (2 * A0 ^ q) :=
      le_trans hsum_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) htot_q
      (one_div_nonneg.mpr (le_of_lt hq_pos))
    have h2pow : (2 : ℝ) ^ q * (2 * A0 ^ q) = (2 * (2 : ℝ) ^ (1 / q) * A0) ^ q := by
      rw [Real.mul_rpow (by positivity) hA0_nn, Real.mul_rpow zero_le_two (by positivity),
        ← Real.rpow_mul zero_le_two, one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one]
      ring
    rw [h2pow, ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hq_pos),
      Real.rpow_one] at hpow
    have h2q_le : (2 : ℝ) ^ (1 / q) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 / q) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hq_pos).mpr (le_of_lt hq))
        _ = 2 := Real.rpow_one 2
    calc
      (∑ k ∈ (Q (j + 1)).toFinset, |ψ j k| ^ q) ^ (1 / q)
        ≤ 2 * (2 : ℝ) ^ (1 / q) * A0 := hpow
      _ ≤ 2 * 2 * A0 := by gcongr
      _ = M₂ j := by dsimp [A0, M₂]; ring
  let lam2 : ℕ → ℝ := fun j => M₂ j * ((Q (j + 1)).card : ℝ) ^ (p⁻¹ - (ENNReal.ofReal q).toReal⁻¹)
  let a2 : ℕ → (Fin N → ℤ) → ℝ := fun j k => (lam2 j)⁻¹ * ψ j k
  have ha2_atom : ∀ j : ℕ, IsDiscreteHardyAtom p (ENNReal.ofReal q) s (a2 j) := fun j =>
    ⟨Q (j + 1), by
      rw [isDiscreteHardyAtomOn_iff_finset]
      have hlam2_pos : 0 < lam2 j := by
        dsimp [lam2]; have : (0 : ℝ) < (Q (j + 1)).card :=
          Nat.cast_pos.mpr (Q (j + 1)).card_pos; positivity
      refine ⟨hadm, ?_, ?_, ?_⟩
      · intro k hk
        have hk' : k ∉ (Q j).toFinset := fun h => hk (hQ_sub j h)
        simp [a2, ψ, Φ_next, Φ_curr, discreteMomentProj_eq_zero_of_notMem hk,
          discreteMomentProj_eq_zero_of_notMem hk']
      · simp only [hqtop, ↓reduceIte, ENNReal.toReal_ofReal (le_of_lt hq_pos)]
        have heq_a2 : ∑ k ∈ (Q (j + 1)).toFinset, |a2 j k| ^ q =
            (lam2 j)⁻¹ ^ q * ∑ k ∈ (Q (j + 1)).toFinset, |ψ j k| ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by
            dsimp [a2]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hlam2_pos)),
              Real.mul_rpow (inv_nonneg.mpr (le_of_lt hlam2_pos)) (abs_nonneg _)]
        rw [heq_a2, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
          ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hlam2_pos)),
          mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one]
        calc
          (lam2 j)⁻¹ * (∑ k ∈ (Q (j + 1)).toFinset, |ψ j k| ^ q) ^ (1 / q)
            ≤ (lam2 j)⁻¹ * M₂ j := mul_le_mul_of_nonneg_left (hψ_lq j) (by positivity)
          _ = ((Q (j + 1)).card : ℝ) ^ (q⁻¹ - p⁻¹) := by
              dsimp [lam2]
              rw [ENNReal.toReal_ofReal (le_of_lt hq_pos)]
              have hM_ne : M₂ j ≠ 0 := ne_of_gt (hM₂_pos j)
              have hcard_pos : (0 : ℝ) < (Q (j + 1)).card := Nat.cast_pos.mpr (Q (j + 1)).card_pos
              rw [Real.rpow_sub hcard_pos, Real.rpow_sub hcard_pos]
              field_simp [hM_ne]
      · intro P hP
        have h1 : ∑ k ∈ (Q (j + 1)).toFinset, ψ j k * discretePolyEval P k = 0 := by
          have hsub :
              ∑ k ∈ (Q (j + 1)).toFinset, ψ j k * discretePolyEval P k =
                ∑ k ∈ (Q (j + 1)).toFinset, Φ_next j k * discretePolyEval P k -
                  ∑ k ∈ (Q (j + 1)).toFinset, Φ_curr j k * discretePolyEval P k := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by dsimp [ψ]; ring
          have hcurr_eq :
              ∑ k ∈ (Q (j + 1)).toFinset, Φ_curr j k * discretePolyEval P k =
                ∑ k ∈ (Q j).toFinset, Φ_curr j k * discretePolyEval P k := by
            rw [← Finset.sum_subset (hQ_sub j)]
            intro k _ hk
            simp [Φ_curr, discreteMomentProj_eq_zero_of_notMem hk]
          rw [hsub, hcurr_eq, hΦ_next_mom j hP, hΦ_curr_mom j hP, sub_self]
        calc
          ∑ k ∈ (Q (j + 1)).toFinset, a2 j k * discretePolyEval P k
            = (lam2 j)⁻¹ * ∑ k ∈ (Q (j + 1)).toFinset, ψ j k * discretePolyEval P k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp [a2]; ring
          _ = 0 := by rw [h1, mul_zero]⟩
  have hlam2_le : ∀ j : ℕ, |lam2 j| ≤ C_base2 * (2 : ℝ) ^ (-(j : ℝ) * δ) := by
    intro j
    have hlam2_nn : 0 ≤ lam2 j := by dsimp [lam2]; positivity
    rw [abs_of_nonneg hlam2_nn]
    dsimp [lam2, M₂]
    rw [ENNReal.toReal_ofReal (le_of_lt hq_pos)]
    have hcard_le := molCube_p_q_inv hp_pos hp_le hq k₀ hm.one_le_R hR0_le (j + 1)
    have h2j1 : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (N : ℝ) * (1 / p - 1 / q)) =
        (2 : ℝ) ^ ((N : ℝ) * (1 / p - 1 / q)) * (2 : ℝ) ^ ((j : ℝ) * (N : ℝ) * (1 / p -
          1 / q)) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1; push_cast; ring
    have hbase2_eq : C_base2 = 4 * (C_proj * C_ker * C_tail) *
        (3 * ((L₀ : ℝ) +
          1)) ^ ((N : ℝ) * (1 / p - 1 / q)) * (2 : ℝ) ^ ((N : ℝ) * (1 / p - 1 / q)) := by
      dsimp [C_base2]
      rw [show (6 * ((L₀ : ℝ) + 1)) = (3 * ((L₀ : ℝ) + 1)) * 2 by ring,
        Real.mul_rpow (by positivity) zero_le_two]
      ring
    calc
      4 * (C_proj * C_ker * C_tail) * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
          (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) * ((Q (j + 1)).card : ℝ) ^ (p⁻¹ - q⁻¹)
        ≤ 4 * (C_proj * C_ker * C_tail) * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
            (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) *
            ((3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) * (1 / p - 1 / q)) *
              (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (N : ℝ) * (1 / p - 1 / q)) *
              R ^ ((N : ℝ) * (1 / p - 1 / q))) := by gcongr
      _ = C_base2 * (R ^ ((N : ℝ) * (1 / q - 1 / p)) * R ^ ((N : ℝ) * (1 / p - 1 / q))) *
            ((2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) * (2 : ℝ) ^ ((j : ℝ) * (N : ℝ) * (1 / p -
              1 / q))) := by
          rw [h2j1, hbase2_eq]; ring
      _ = C_base2 * 1 * (2 : ℝ) ^ (-(j : ℝ) * δ) := by
          rw [← Real.rpow_add hR_pos, ← Real.rpow_add zero_lt_two]
          have hR0' : (N : ℝ) * (1 / q - 1 / p) + (N : ℝ) * (1 / p - 1 / q) = 0 := by ring
          have hd0 : -(j : ℝ) * (N : ℝ) * b + (j : ℝ) * (N : ℝ) * (1 / p - 1 / q) =
            -(j : ℝ) * δ := by dsimp [δ]; ring
          rw [hR0', Real.rpow_zero, hd0]
      _ = C_base2 * (2 : ℝ) ^ (-(j : ℝ) * δ) := by ring
  have hlam2_p_summ : Summable fun j : ℕ => |lam2 j| ^ p := by
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (fun j => ?_)
      ((summable_geometric_of_lt_one (by positivity) h2pδ_lt).mul_left (C_base2 ^ p))
    have hpow := Real.rpow_le_rpow (abs_nonneg _) (hlam2_le j) (le_of_lt hp_pos)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two] at hpow
    have hpow2 : (2 : ℝ) ^ (-(j : ℝ) * δ * p) = ((2 : ℝ) ^ (-p * δ)) ^ j := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-p * δ)) j, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rwa [hpow2] at hpow
  have hlam2_p_tsum : ∑' j : ℕ, |lam2 j| ^ p ≤ C_base2 ^ p * C_series := by
    calc
      ∑' j : ℕ, |lam2 j| ^ p
        ≤ ∑' j : ℕ, C_base2 ^ p * ((2 : ℝ) ^ (-p * δ)) ^ j := by
          refine Summable.tsum_le_tsum (fun j => ?_) hlam2_p_summ
            ((summable_geometric_of_lt_one (by positivity) h2pδ_lt).mul_left (C_base2 ^ p))
          have hpow := Real.rpow_le_rpow (abs_nonneg _) (hlam2_le j) (le_of_lt hp_pos)
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two] at hpow
          have hpow2 : (2 : ℝ) ^ (-(j : ℝ) * δ * p) = ((2 : ℝ) ^ (-p * δ)) ^ j := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-p * δ)) j, ← Real.rpow_mul zero_le_two]
            congr 1; ring
          rwa [hpow2] at hpow
      _ = C_base2 ^ p * C_series := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2pδ_lt]
  have hψ_eq_prod : ∀ j k, lam2 j * a2 j k = ψ j k := fun j k => by
    have hlam2_ne : lam2 j ≠ 0 := by
      dsimp [lam2]
      have hcard_pos : (0 : ℝ) < (Q (j + 1)).card := Nat.cast_pos.mpr (Q (j + 1)).card_pos
      positivity
    simp [a2, mul_inv_cancel_left₀ hlam2_ne]
  have hψ_dec : IsDiscreteAtomicDecomp p (ENNReal.ofReal q) s
      (fun k => ∑' j : ℕ, lam2 j * a2 j k) lam2 a2 := by
    refine ⟨hadm, ha2_atom, hlam2_p_summ, fun k => ?_⟩
    have hlam2_abs : Summable fun j : ℕ => |lam2 j| := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => hlam2_le j) ?_
      have h2δ_lt : (2 : ℝ) ^ (-δ) < 1 := by
        rw [Real.rpow_neg zero_le_two]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ_pos)
      have heq : (fun j : ℕ => C_base2 * (2 : ℝ) ^ (-(j : ℝ) * δ)) =
          fun j => C_base2 * ((2 : ℝ) ^ (-δ)) ^ j := by
        ext j; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) j,
          ← Real.rpow_mul zero_le_two]; congr 1; ring_nf
      rw [heq]
      exact (summable_geometric_of_lt_one (by positivity) h2δ_lt).mul_left C_base2
    have hpt : Summable fun j : ℕ => lam2 j * a2 j k := by
      refine Summable.of_abs ?_
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hlam2_abs
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (atom_abs_le_one_pt (ha2_atom j) k)
    exact ⟨hpt, rfl⟩
  have hproj_shell_0 : ∀ k : Fin N → ℤ,
      discreteMomentProj (Q 0) s (m_shell 0) k = -Φ_curr 0 k := by
    have hmom : ∀ P ∈ polyDegreeLE N s,
        ∑ k ∈ (Q 0).toFinset, m_shell 0 k * discretePolyEval P k =
          ∑ k ∈ (Q 0).toFinset, (-h_curr 0 k) * discretePolyEval P k := by
      intro P hP
      have h1 : ∑ k ∈ (Q 0).toFinset, (-h_curr 0 k) * discretePolyEval P k =
          -∑ k ∈ (Q 0).toFinset, Φ_curr 0 k * discretePolyEval P k := by
        have horth := discreteMomentProj_orthogonal (Q 0) s (h_curr 0) hP
        have hproj_eq :
            ∑ k ∈ (Q 0).toFinset, Φ_curr 0 k * discretePolyEval P k =
              ∑ k ∈ (Q 0).toFinset, h_curr 0 k * discretePolyEval P k := by
          simp_rw [sub_mul, Finset.sum_sub_distrib] at horth; linarith
        rw [hproj_eq, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hΦ_curr_mom 0 hP]
      rcases hm.moment_eq_zero hP with ⟨hm_abs, hm_zero⟩
      have hsumm_in :
          Summable fun y => if y ∈ (Q 0).toFinset then m y * discretePolyEval P y else 0 :=
        summable_of_ne_finset_zero (s := (Q 0).toFinset) fun y hy => by simp [hy]
      have hsumm_out :
          Summable fun y => if y ∉ (Q 0).toFinset then m y * discretePolyEval P y else 0 := by
        refine Summable.of_abs ?_
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hm_abs
        by_cases hy : y ∈ (Q 0).toFinset
        · simp only [hy, not_true_eq_false, ↓reduceIte, abs_zero]; positivity
        · simp only [hy, not_false_eq_true, ↓reduceIte, le_rfl]
      have hsplit : (fun y => m y * discretePolyEval P y) =
          (fun y => if y ∈ (Q 0).toFinset then m y * discretePolyEval P y else 0) +
          (fun y => if y ∉ (Q 0).toFinset then m y * discretePolyEval P y else 0) := by
        ext y; by_cases hy : y ∈ (Q 0).toFinset <;> simp [hy]
      have hsum_eq :
          ∑' y : Fin N → ℤ, m y * discretePolyEval P y =
            (∑' y : Fin N → ℤ, if y ∈ (Q 0).toFinset then m y * discretePolyEval P y else 0) +
              ∑' y : Fin N → ℤ, if y ∉ (Q 0).toFinset then m y * discretePolyEval P y else 0 := by
        rw [← hsumm_in.tsum_add hsumm_out]
        exact tsum_congr (fun y => congrFun hsplit y)
      rw [hm_zero, tsum_eq_sum (s := (Q 0).toFinset) (fun y hy => by simp [hy])] at hsum_eq
      have h2 : ∑ k ∈ (Q 0).toFinset, m_shell 0 k * discretePolyEval P k =
          ∑ k ∈ (Q 0).toFinset, (if k ∈ (Q 0).toFinset then m k * discretePolyEval P k else 0) :=
        Finset.sum_congr rfl fun k hk => by simp [m_shell, molShell, molAnnulus, Q, hk]
      rw [h2]; linarith
    intro k
    have huniq := discreteMomentProj_eq_of_moments_eq (Q 0) s (m_shell 0) (-h_curr 0) hmom k
    have hneg : discreteMomentProj (Q 0) s (-h_curr 0) k = -Φ_curr 0 k := by
      dsimp [Φ_curr]
      rw [show -h_curr 0 = (-1 : ℝ) • h_curr 0 by ext z; simp, discreteMomentProj_smul]; ring
    rwa [hneg] at huniq
  have hproj_shell_succ : ∀ (t : ℕ) (k : Fin N → ℤ),
      discreteMomentProj (Q (t + 1)) s (m_shell (t + 1)) k = Φ_next t k - Φ_curr (t + 1) k := by
    intro t
    have hmom : ∀ P ∈ polyDegreeLE N s,
        ∑ k ∈ (Q (t + 1)).toFinset, m_shell (t + 1) k * discretePolyEval P k =
          ∑ k ∈ (Q (t + 1)).toFinset, (h_next t k - h_curr (t + 1) k) * discretePolyEval P k := by
      intro P hP
      rcases hm.moment_eq_zero hP with ⟨hm_abs, _⟩
      have hsumm_out_t1 : Summable fun y =>
          if y ∉ (Q (t + 1)).toFinset then m y * discretePolyEval P y else 0 := by
        refine Summable.of_abs ?_
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hm_abs
        by_cases hy : y ∈ (Q (t + 1)).toFinset
        · simp only [hy, not_true_eq_false, ↓reduceIte, abs_zero]; positivity
        · simp only [hy, not_false_eq_true, ↓reduceIte, le_rfl]
      have hsumm_A : Summable fun y => if y ∈ A (t + 1) then m y * discretePolyEval P y else 0 :=
        summable_of_ne_finset_zero (s := A (t + 1)) fun y hy => by simp [hy]
      have hsplit : (fun y => if y ∉ (Q t).toFinset then m y * discretePolyEval P y else 0) =
          (fun y => if y ∈ A (t + 1) then m y * discretePolyEval P y else 0) +
          (fun y => if y ∉ (Q (t + 1)).toFinset then m y * discretePolyEval P y else 0) := by
        ext y
        by_cases hy1 : y ∈ (Q (t + 1)).toFinset <;> by_cases hy0 : y ∈ (Q t).toFinset
        · simp [A, molAnnulus, Q, hy1, hy0]
        · simp [A, molAnnulus, Q, hy1, hy0]
        · exact absurd (hQ_sub t hy0) hy1
        · simp [A, molAnnulus, Q, hy1, hy0]
      have hsum_A :
          (∑' y : Fin N → ℤ, if y ∈ A (t + 1) then m y * discretePolyEval P y else 0) =
            ∑ y ∈ A (t + 1), if y ∈ A (t + 1) then m y * discretePolyEval P y else 0 :=
        tsum_eq_sum (s := A (t + 1)) fun y hy => by simp [hy]
      have hsum_eq :
          (∑' y : Fin N → ℤ, if y ∉ (Q t).toFinset then m y * discretePolyEval P y else 0) =
            (∑ y ∈ A (t + 1), if y ∈ A (t + 1) then m y * discretePolyEval P y else 0) +
              ∑' y : Fin N → ℤ,
                if y ∉ (Q (t + 1)).toFinset then m y * discretePolyEval P y else 0 := by
        rw [← hsum_A, ← hsumm_A.tsum_add hsumm_out_t1]
        exact tsum_congr (fun y => congrFun hsplit y)
      have hL_eq : ∑ k ∈ (Q (t + 1)).toFinset, m_shell (t + 1) k * discretePolyEval P k =
          ∑ y ∈ A (t + 1), if y ∈ A (t + 1) then m y * discretePolyEval P y else 0 := by
        dsimp [A, molAnnulus, Q]
        rw [← Finset.sum_subset (Finset.sdiff_subset)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp [m_shell, molShell, molAnnulus, hk]
        · intro k _ hk
          simp [m_shell, molShell, molAnnulus, hk]
      have hR_next :
          ∑ k ∈ (Q (t + 1)).toFinset, h_next t k * discretePolyEval P k =
            ∑' y : Fin N → ℤ, if y ∉ (Q t).toFinset then m y * discretePolyEval P y else 0 := by
        have horth := discreteMomentProj_orthogonal (Q (t + 1)) s (h_next t) hP
        simp_rw [sub_mul, Finset.sum_sub_distrib] at horth
        have : ∑ k ∈ (Q (t + 1)).toFinset, h_next t k * discretePolyEval P k =
            ∑ k ∈ (Q (t + 1)).toFinset, Φ_next t k * discretePolyEval P k := by linarith
        rw [this, hΦ_next_mom t hP]
      have hR_curr :
          ∑ k ∈ (Q (t + 1)).toFinset, h_curr (t + 1) k * discretePolyEval P k =
            ∑' y : Fin N → ℤ,
              if y ∉ (Q (t + 1)).toFinset then m y * discretePolyEval P y else 0 := by
        have horth := discreteMomentProj_orthogonal (Q (t + 1)) s (h_curr (t + 1)) hP
        simp_rw [sub_mul, Finset.sum_sub_distrib] at horth
        have : ∑ k ∈ (Q (t + 1)).toFinset, h_curr (t + 1) k * discretePolyEval P k =
            ∑ k ∈ (Q (t + 1)).toFinset, Φ_curr (t + 1) k * discretePolyEval P k := by linarith
        rw [this, hΦ_curr_mom (t + 1) hP]
      simp_rw [sub_mul]
      rw [hL_eq, Finset.sum_sub_distrib, hR_next, hR_curr]; linarith
    intro k
    have huniq := discreteMomentProj_eq_of_moments_eq (Q (t + 1)) s (m_shell (t + 1))
      (fun k => h_next t k - h_curr (t + 1) k) hmom k
    have hlin : discreteMomentProj (Q (t + 1)) s (fun k => h_next t k - h_curr (t + 1) k) k =
        Φ_next t k - Φ_curr (t + 1) k := by
      dsimp [Φ_next, Φ_curr]
      rw [show (fun k => h_next t k - h_curr (t + 1) k) = h_next t + (-1 : ℝ) • h_curr (t + 1) by
        ext z; simp [sub_eq_add_neg], discreteMomentProj_add, discreteMomentProj_smul]; ring
    rwa [hlin] at huniq
  have hΦ_pt : ∀ (j : ℕ) (k : Fin N → ℤ),
      |Φ_curr j k| ≤ C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
        (2 : ℝ) ^ (-(j : ℝ) * (N : ℝ) * b) := by
    intro j k
    by_cases hk : k ∈ (Q (j + 1)).toFinset
    · have hsingle : |Φ_curr j k| ≤
          (∑ x ∈ (Q (j + 1)).toFinset, |Φ_curr j x| ^ q) ^ (1 / q) := by
        have h1 : |Φ_curr j k| ^ q ≤ ∑ x ∈ (Q (j + 1)).toFinset, |Φ_curr j x| ^ q :=
          Finset.single_le_sum (f := fun x => |Φ_curr j x| ^ q)
            (fun x _ => Real.rpow_nonneg (abs_nonneg (Φ_curr j x)) q) hk
        have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr (le_of_lt hq_pos))
        rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (ne_of_gt hq_pos),
          Real.rpow_one] at h2
      exact le_trans hsingle (hΦ_curr_lq j)
    · have hk0 : k ∉ (Q j).toFinset := fun h => hk (hQ_sub j h)
      simp only [Φ_curr, discreteMomentProj_eq_zero_of_notMem hk0, abs_zero]
      positivity
  refine ⟨Φ_curr, lam2, a2, hψ_dec, fun t k => ⟨hproj_shell_0 k, ?_⟩, hΦ_pt, hlam2_p_tsum⟩
  rw [hψ_eq_prod t k, hproj_shell_succ t k]
  dsimp [ψ]; ring

/-- Uniform atomic $H^p_{q,s}(\mathbb{Z}^N)$ quasi-norm bound over all discrete
$(p, q, s, b)$-molecules, with constant independent of the molecule, center, and scale. -/
theorem exists_molecule_pNorm_bound (N : ℕ) (hN : 0 < N) {p q b : ℝ} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p (ENNReal.ofReal q) s) (hq : 1 < q)
    (hb : 1 / p - 1 / q + (s : ℝ) / N < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} {k₀ : Fin N → ℤ} {m : (Fin N → ℤ) → ℝ},
      IsDiscreteHardyMoleculeAt p q s b R k₀ m →
      MemDiscreteAtomicHardy p (ENNReal.ofReal q) s m ∧
        eDiscreteHardyPNorm p (ENNReal.ofReal q) s m ≤ ENNReal.ofReal C := by
  rcases exists_lq_bound_discreteMomentProj N s (le_of_lt hq) with ⟨C_proj, hC_proj, hproj_bd⟩
  rcases exists_poly_reproducing_kernel N s with ⟨L₀, C_ker, hL₀, hC_ker, hker⟩
  rcases discreteHardyMolecule_shell_tail_bound hN hadm hq hb L₀ hL₀ with ⟨C_tail, hC_tail, htail⟩
  have hp_pos : 0 < p := hadm.1
  have hp_le : p ≤ 1 := hadm.2.1
  let δ : ℝ := (N : ℝ) * (b - (1 / p - 1 / q))
  have hδ_pos : 0 < δ := molecule_delta_pos hN hb
  have h2pδ_lt : (2 : ℝ) ^ (-p * δ) < 1 := two_pow_neg_p_delta_lt_one hp_pos hδ_pos
  let C_series : ℝ := (1 - (2 : ℝ) ^ (-p * δ))⁻¹
  let C_base1 : ℝ := (1 + C_proj) * (2 : ℝ) ^ ((N : ℝ) * b) *
    (3 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) * (1 / p - 1 / q))
  let C_base2 : ℝ := 4 * (C_proj * C_ker * C_tail) *
    (6 * ((L₀ : ℝ) + 1)) ^ ((N : ℝ) * (1 / p - 1 / q))
  let C_total : ℝ := (C_base1 ^ p + C_base2 ^ p) * C_series
  have hC_series_pos : 0 < C_series := inv_pos.mpr (sub_pos.mpr h2pδ_lt)
  have hC_total_pos : 0 < C_total := by positivity
  refine ⟨C_total, hC_total_pos, fun {R} {k₀} {m} hm => ?_⟩
  let R₀ : ℕ := max (Nat.ceil R) L₀
  have hR0_pos : 0 < R₀ := lt_of_lt_of_le hL₀ (le_max_right _ _)
  rcases molecule_shell_part hN hadm hq hb C_proj hC_proj hproj_bd L₀ hL₀ hm with
    ⟨lam1, a1, hf_dec, hf_eq_prod, hlam1_p_tsum⟩
  rcases molecule_tail_part hN hadm hq hb C_proj hC_proj hproj_bd L₀ C_ker hL₀ hC_ker hker
      C_tail hC_tail htail hm with
    ⟨Φ_curr, lam2, a2, hψ_dec, hrel, hΦ_pt, hlam2_p_tsum⟩
  let Q := molCube k₀ R₀
  let A := molAnnulus k₀ R₀
  let m_shell := molShell m k₀ R₀
  have hm_eq_sum : m = (fun k => ∑' j : ℕ, lam1 j * a1 j k) +
      (fun k => ∑' j : ℕ, lam2 j * a2 j k) := by
    ext k
    have htel : ∀ M : ℕ,
        ∑ j ∈ Finset.range (M + 1), lam1 j * a1 j k +
          ∑ j ∈ Finset.range M, lam2 j * a2 j k =
          ∑ j ∈ Finset.range (M + 1), m_shell j k + Φ_curr M k := by
      intro M
      induction M with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, Finset.sum_range_one,
          Finset.sum_range_one, hf_eq_prod, (hrel 0 k).1]
        dsimp [m_shell]
        ring
      | succ t ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j => lam2 j * a2 j k),
          Finset.sum_range_succ (f := fun j => m_shell j k)]
        have hstep1 := hf_eq_prod (t + 1) k
        have hstep2 := (hrel t k).2
        linarith
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, k ∈ (Q J).toFinset := by
      refine ⟨ellInfDist k k₀ +
        1, DiscreteCube.mem_toFinset.mpr ((DiscreteCube.mem_centered_iff).mpr ?_)⟩
      exact le_of_lt (lt_trans (Nat.lt_succ_self _) (nat_lt_two_pow_mul hR0_pos))
    have hm_partial : ∀ M : ℕ, J ≤ M → ∑ j ∈ Finset.range (M + 1), m_shell j k = m k := by
      intro M hJM
      have hk_in_M : k ∈ (Q M).toFinset := by
        simp only [Q, molCube, DiscreteCube.mem_toFinset, DiscreteCube.mem_centered_iff] at hJ ⊢
        exact le_trans hJ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hJM))
      have hrec : ∀ n : ℕ, k ∈ (Q n).toFinset →
          ∑ j ∈ Finset.range (n + 1), m_shell j k = m k := by
        intro n hn
        induction n with
        | zero =>
          have hn' : k ∈ molAnnulus k₀ R₀ 0 := hn
          simp [m_shell, molShell, hn']
        | succ t ih =>
          rw [Finset.sum_range_succ]
          by_cases hkt : k ∈ (Q t).toFinset
          · have hnot : k ∉ molAnnulus k₀ R₀ (t + 1) := fun h => (Finset.mem_sdiff.mp h).2 hkt
            rw [ih hkt]
            simp [m_shell, molShell, hnot]
          · have h_in : k ∈ molAnnulus k₀ R₀ (t + 1) := Finset.mem_sdiff.mpr ⟨hn, hkt⟩
            have h0 : ∀ j ≤ t, k ∉ (Q j).toFinset := fun j hj hkj => by
              simp only [Q, molCube, DiscreteCube.mem_toFinset,
                DiscreteCube.mem_centered_iff] at hkj
              exact hkt (DiscreteCube.mem_toFinset.mpr ((DiscreteCube.mem_centered_iff).mpr
                (le_trans hkj (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj)))))
            have hsum0 : ∑ j ∈ Finset.range (t + 1), m_shell j k = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hnotA : k ∉ molAnnulus k₀ R₀ j := by
                  cases j with
                  | zero => exact h0 0 hj_le
                  | succ u => exact fun h => h0 (u + 1) hj_le (Finset.mem_sdiff.mp h).1
                simp [m_shell, molShell, hnotA]
            rw [hsum0, zero_add]
            simp [m_shell, molShell, h_in]
      exact hrec M hk_in_M
    have hΦ_tend : Tendsto (fun M => Φ_curr M k) atTop (𝓝 0) := by
      let C_φ : ℝ := C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p))
      have hNb_pos : 0 < (N : ℝ) * b := by
        have : 0 < 1 / p - 1 / q :=
          sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos (lt_of_le_of_lt hp_le hq))
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hb_pos : 0 < b := lt_trans (by positivity) hm.decay_gt
        positivity
      have h2b_lt : (2 : ℝ) ^ (-((N : ℝ) * b)) < 1 := by
        rw [Real.rpow_neg zero_le_two]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hNb_pos)
      have hgeom_tend :
          Tendsto (fun M : ℕ => C_φ * ((2 : ℝ) ^ (-((N : ℝ) * b))) ^ M) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2b_lt).const_mul C_φ
      have habs_tend : Tendsto (fun M => |Φ_curr M k|) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom_tend
          (Eventually.of_forall fun _ => abs_nonneg _) ?_
        filter_upwards with M
        have hpow_eq : C_φ * ((2 : ℝ) ^ (-((N : ℝ) * b))) ^ M =
            C_proj * C_ker * C_tail * R ^ ((N : ℝ) * (1 / q - 1 / p)) *
              (2 : ℝ) ^ (-(M : ℝ) * (N : ℝ) * b) := by
          dsimp [C_φ]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((N : ℝ) * b))) M, ← Real.rpow_mul zero_le_two]
          congr 1; ring_nf
        rw [hpow_eq]
        exact hΦ_pt M k
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_tend)
    have hsum1 : Tendsto (fun M => ∑ j ∈ Finset.range (M + 1), lam1 j * a1 j k) atTop
        (𝓝 (∑' j : ℕ, lam1 j * a1 j k)) :=
      (hf_dec.2.2.2 k).1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hsum2 : Tendsto (fun M => ∑ j ∈ Finset.range M, lam2 j * a2 j k) atTop
        (𝓝 (∑' j : ℕ, lam2 j * a2 j k)) :=
      (hψ_dec.2.2.2 k).1.hasSum.tendsto_sum_nat
    have hL_tend := hsum1.add hsum2
    have hR_tend : Tendsto (fun M => ∑ j ∈ Finset.range (M + 1), m_shell j k + Φ_curr M k)
        atTop (𝓝 (m k)) := by
      have hm_ev : ∀ᶠ M in atTop,
          ∑ j ∈ Finset.range (M + 1), m_shell j k + Φ_curr M k = m k + Φ_curr M k := by
        filter_upwards [eventually_ge_atTop J] with M hJM
        rw [hm_partial M hJM]
      refine Tendsto.congr' (hm_ev.mono fun _ h => h.symm) ?_
      simpa using (tendsto_const_nhds (x := m k)).add hΦ_tend
    have heq_tend : Tendsto (fun M => ∑ j ∈ Finset.range (M + 1), m_shell j k + Φ_curr M k)
        atTop (𝓝 (∑' j : ℕ, lam1 j * a1 j k + ∑' j : ℕ, lam2 j * a2 j k)) :=
      hL_tend.congr fun M => htel M
    exact (tendsto_nhds_unique heq_tend hR_tend).symm
  have hmem1 : MemDiscreteAtomicHardy p (ENNReal.ofReal q) s
      (fun k => ∑' j : ℕ, lam1 j * a1 j k) := ⟨lam1, a1, hf_dec⟩
  have hmem2 : MemDiscreteAtomicHardy p (ENNReal.ofReal q) s
      (fun k => ∑' j : ℕ, lam2 j * a2 j k) := ⟨lam2, a2, hψ_dec⟩
  have hnorm1 : eDiscreteHardyPNorm p (ENNReal.ofReal q) s
      (fun k => ∑' j : ℕ, lam1 j * a1 j k) ≤ ENNReal.ofReal (C_base1 ^ p * C_series) :=
    le_trans (eDiscreteHardyPNorm_le_of_decomp hf_dec) (ENNReal.ofReal_le_ofReal hlam1_p_tsum)
  have hnorm2 : eDiscreteHardyPNorm p (ENNReal.ofReal q) s
      (fun k => ∑' j : ℕ, lam2 j * a2 j k) ≤ ENNReal.ofReal (C_base2 ^ p * C_series) :=
    le_trans (eDiscreteHardyPNorm_le_of_decomp hψ_dec) (ENNReal.ofReal_le_ofReal hlam2_p_tsum)
  refine ⟨?_, ?_⟩
  · rw [hm_eq_sum]
    exact hmem1.add hmem2
  · rw [hm_eq_sum]
    calc
      eDiscreteHardyPNorm p (ENNReal.ofReal q) s
          ((fun k => ∑' j : ℕ, lam1 j * a1 j k) + (fun k => ∑' j : ℕ, lam2 j * a2 j k))
        ≤ eDiscreteHardyPNorm p (ENNReal.ofReal q) s (fun k => ∑' j : ℕ, lam1 j * a1 j k) +
            eDiscreteHardyPNorm p (ENNReal.ofReal q) s (fun k => ∑' j : ℕ, lam2 j * a2 j k) :=
          eDiscreteHardyPNorm_add_le _ _
      _ ≤ ENNReal.ofReal (C_base1 ^ p * C_series) + ENNReal.ofReal (C_base2 ^ p * C_series) :=
          add_le_add hnorm1 hnorm2
      _ = ENNReal.ofReal C_total := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp [C_total]; ring

/-- Every discrete `(p, q, s, b)`-molecule belongs to
`MemDiscreteAtomicHardy p (ENNReal.ofReal q) s`. -/
theorem IsDiscreteHardyMoleculeAt.memDiscreteAtomicHardy {N : ℕ} {p q b R : ℝ} {s : ℕ}
    {k₀ : Fin N → ℤ} {m : (Fin N → ℤ) → ℝ} (hm : IsDiscreteHardyMoleculeAt p q s b R k₀ m) :
    MemDiscreteAtomicHardy p (ENNReal.ofReal q) s m :=
  ((exists_molecule_pNorm_bound N hm.dim_pos hm.admissible hm.one_lt_q hm.decay_gt).choose_spec.2
    hm).1

/-- Every existential discrete `(p, q, s, b)`-molecule belongs to
`MemDiscreteAtomicHardy p (ENNReal.ofReal q) s`. -/
theorem IsDiscreteHardyMolecule.memDiscreteAtomicHardy {N : ℕ} {p q b : ℝ} {s : ℕ}
    {m : (Fin N → ℤ) → ℝ} (hm : IsDiscreteHardyMolecule p q s b m) :
    MemDiscreteAtomicHardy p (ENNReal.ofReal q) s m := by
  rcases hm with ⟨R, k₀, h⟩
  exact h.memDiscreteAtomicHardy

end PaperLib.DiscreteHardy
