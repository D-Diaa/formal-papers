/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicCalderonZygmund
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.MeasureTheory.Integral.CalderonZygmund.KrylovSafonov

/-!
# Dyadic $B_2$ and Parent-Doubling Imply Quantitative $A_\infty$

This module extracts and generalizes the quantitative dyadic $B_2$ plus parent-doubling to
$A_\infty$ power-law comparison theorem on `ι → ℝ` for arbitrary finite nonempty index types
`{ι : Type*} [Fintype ι] [Nonempty ι]`, formulated in terms of the generation-indexed dyadic cubes
`PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf` and proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf_aInfty_of_b2_doubling`: if a Borel measure `μ`
  is finite on `Q₀ = dyadicCubeOf k₀ m₀` and satisfies on all dyadic subcubes `Q ⊆ Q₀` both the
  $B_2$ subset comparison `μ S ^ 2 * volume Q ≤ ENNReal.ofReal (C₁ ^ 2) * volume S * μ Q ^ 2`
  (`1 ≤ C₁`) and parent-doubling `μ Q_parent ≤ ENNReal.ofReal C₂ * μ Q` (`1 ≤ C₂`), then every
  measurable subset `F ⊆ Q₀` satisfies
  `volume F * μ Q₀ ^ γ ≤ ENNReal.ofReal (8 ^ γ) * volume Q₀ * μ F ^ γ` with
  `γ = -Real.log (1 - 1 / (4 * C₁ ^ 2)) / Real.log (2 * C₂)`.
* `PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf_aInfty_of_reverseHolder_two_doubling`: weighted
  Lebesgue-density corollary deducing the subset-$B_2$ hypothesis from the dyadic $L^2$ reverse
  Hölder inequality via Cauchy–Schwarz.

## References

* R. R. Coifman and C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. 51 (1974), 241–250, doi:10.4064/sm-51-3-241-250.
* N. V. Krylov and M. V. Safonov, *A certain property of solutions of parabolic equations with
  measurable coefficients*, Izv. Akad. Nauk SSSR Ser. Mat. 44 (1980), 161–175,
  doi:10.1070/im1981v016n01abeh001283.
* B. E. J. Dahlberg, *Estimates of harmonic measure*, Arch. Rational Mech. Anal. 65 (1977),
  275–288, doi:10.1007/bf00280445.
* J. B. Garnett and D. E. Marshall, *Harmonic Measure*, New Mathematical Monographs 2, Cambridge
  University Press, 2005, Chapter VI, doi:10.1017/cbo9780511546617.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter V, doi:10.1515/9781400883929.

## Tags

Muckenhoupt A_infty, dyadic cubes, reverse Holder B_2, doubling measure, Krylov-Safonov
-/

public section

namespace PaperLib.Analysis.HarmonicAnalysis

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section DyadicAInfty

private lemma dyadicCubeOf_pos_of_doubling {ι : Type*}
    {C₂ : ℝ} {k₀ : ℤ} {m₀ : ι → ℤ} {μ : Measure (ι → ℝ)}
    (hμ0 : μ (dyadicCubeOf k₀ m₀) ≠ 0)
    (hμ_doub : ∀ (k : ℤ) (m m' : ι → ℤ), k₀ < k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      dyadicCubeOf k m ⊆ dyadicCubeOf (k - 1) m' →
        μ (dyadicCubeOf (k - 1) m') ≤ ENNReal.ofReal C₂ * μ (dyadicCubeOf k m))
    {k : ℤ} {m : ι → ℤ} (hk : k₀ ≤ k) (hsub : dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀) :
    0 < μ (dyadicCubeOf k m) := by
  let Q₀ := dyadicCubeOf k₀ m₀
  have hind : ∀ (d : ℕ) (m₁ : ι → ℤ),
      dyadicCubeOf (k₀ + d) m₁ ⊆ Q₀ →
      μ Q₀ ≤ (ENNReal.ofReal C₂) ^ d * μ (dyadicCubeOf (k₀ + d) m₁) := by
    intro d
    induction d with
    | zero =>
      intro m₁ hsub₁
      obtain ⟨x, hx⟩ := dyadicCubeOf_nonempty (k₀ + (0 : ℕ)) m₁
      have hx' : x ∈ Q₀ := hsub₁ hx
      have h1 : dyadicCubeIndex k₀ x = m₁ := by
        simpa only [Nat.cast_zero, add_zero] using mem_dyadicCubeOf_iff_index_eq.mp hx
      have h2 : dyadicCubeIndex k₀ x = m₀ := mem_dyadicCubeOf_iff_index_eq.mp hx'
      have hm : m₁ = m₀ := h1.symm.trans h2
      simpa only [Nat.cast_zero, add_zero, hm, pow_zero, one_mul, Q₀] using le_rfl
    | succ d ih =>
      intro m₁ hsub₁
      set k₁ : ℤ := k₀ + (d + 1 : ℕ)
      obtain ⟨x, hx⟩ := dyadicCubeOf_nonempty k₁ m₁
      have hk₀_lt : k₀ < k₁ := by dsimp only [k₁]; omega
      have hk₁_pred : k₁ - 1 = k₀ + (d : ℕ) := by dsimp only [k₁]; omega
      set m' : ι → ℤ := dyadicCubeIndex (k₁ - 1) x
      have hpar_raw := dyadicCubeOf_subset_dyadicParent k₁ m₁
      rw [dyadicParent_def] at hpar_raw
      have hx_par : x ∈ dyadicCubeOf (k₁ - 1) (fun i ↦ m₁ i / 2) := hpar_raw hx
      have hpar_idx : (fun i ↦ m₁ i / 2) = m' := (mem_dyadicCubeOf_iff_index_eq.mp hx_par).symm
      have hpar : dyadicCubeOf k₁ m₁ ⊆ dyadicCubeOf (k₁ - 1) m' := by
        simpa only [hpar_idx] using hpar_raw
      have hpar_sub : dyadicCubeOf (k₁ - 1) m' ⊆ Q₀ := by
        have hx0 : x ∈ Q₀ := hsub₁ hx
        have hle : k₀ ≤ k₁ - 1 := by omega
        exact (dyadicCubeOf_subset_or_disjoint hle m' m₀).resolve_right
          (Set.not_disjoint_iff.mpr ⟨x, mem_dyadicCubeOf_self _ x, hx0⟩)
      have hstep := hμ_doub k₁ m₁ m' hk₀_lt hsub₁ hpar
      have hih := ih m' (hk₁_pred ▸ hpar_sub)
      rw [← hk₁_pred] at hih
      calc μ Q₀ ≤ ENNReal.ofReal C₂ ^ d * μ (dyadicCubeOf (k₁ - 1) m') := hih
        _ ≤ ENNReal.ofReal C₂ ^ d * (ENNReal.ofReal C₂ * μ (dyadicCubeOf k₁ m₁)) :=
            mul_le_mul_of_nonneg_left hstep zero_le
        _ = ENNReal.ofReal C₂ ^ (d + 1) * μ (dyadicCubeOf k₁ m₁) := by ring
  set d : ℕ := (k - k₀).toNat
  have hd : k₀ + (d : ℤ) = k := by dsimp only [d]; omega
  have hbound := hind d m (hd.symm ▸ hsub)
  rw [hd] at hbound
  by_contra hle
  push Not at hle
  have hzero : μ (dyadicCubeOf k m) = 0 := le_antisymm hle zero_le
  rw [hzero, mul_zero] at hbound
  exact hμ0 (le_antisymm hbound zero_le)

private lemma dyadicCubeOf_half_measure_of_b2 {ι : Type*} [Fintype ι]
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁) {μ : Measure (ι → ℝ)}
    {k : ℤ} {m : ι → ℤ} (hμQ_top : μ (dyadicCubeOf k m) ≠ ∞)
    (hQ_b2 : ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ dyadicCubeOf k m →
      μ S ^ 2 * volume (dyadicCubeOf k m) ≤
        ENNReal.ofReal (C₁ ^ 2) * volume S * μ (dyadicCubeOf k m) ^ 2)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) (hSQ : S ⊆ dyadicCubeOf k m)
    (hvol : ENNReal.ofReal (1 - 1 / (4 * C₁ ^ 2)) * volume (dyadicCubeOf k m) < volume S) :
    ENNReal.ofReal (1 / 2) * μ (dyadicCubeOf k m) ≤ μ S := by
  set Q := dyadicCubeOf k m
  have hQ_meas : MeasurableSet Q := measurableSet_dyadicCubeOf k m
  have hQ_pos : 0 < volume Q := volume_dyadicCubeOf_pos k m
  have hQ_top : volume Q ≠ ∞ := volume_dyadicCubeOf_ne_top k m
  set δr : ℝ := 1 - 1 / (4 * C₁ ^ 2)
  have h4C2 : 4 ≤ 4 * C₁ ^ 2 := by nlinarith
  have hδ_pos : 0 < δr := by
    dsimp only [δr]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hdiff_vol : volume (Q \ S) ≤ ENNReal.ofReal (1 / (4 * C₁ ^ 2)) * volume Q := by
    have hadd : volume S + volume (Q \ S) = volume Q := by
      rw [← measure_union disjoint_sdiff_self_right (hQ_meas.diff hS), union_sdiff_cancel hSQ]
    have hsum_eq : ENNReal.ofReal δr * volume Q +
        ENNReal.ofReal (1 / (4 * C₁ ^ 2)) * volume Q = volume Q := by
      rw [← add_mul, ← ENNReal.ofReal_add hδ_pos.le (by positivity)]
      have h1 : δr + 1 / (4 * C₁ ^ 2) = 1 := by dsimp only [δr]; ring
      rw [h1, ENNReal.ofReal_one, one_mul]
    have h1 : ENNReal.ofReal δr * volume Q + volume (Q \ S) ≤
        ENNReal.ofReal δr * volume Q + ENNReal.ofReal (1 / (4 * C₁ ^ 2)) * volume Q := by
      calc ENNReal.ofReal δr * volume Q + volume (Q \ S)
          ≤ volume S + volume (Q \ S) := add_le_add_left hvol.le _
        _ = volume Q := hadd
        _ = ENNReal.ofReal δr * volume Q +
              ENNReal.ofReal (1 / (4 * C₁ ^ 2)) * volume Q := hsum_eq.symm
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_top)).mp h1
  have hcs := hQ_b2 (hQ_meas.diff hS) sdiff_subset
  have hsq : μ (Q \ S) ^ 2 * volume Q ≤ (ENNReal.ofReal (1 / 2) * μ Q) ^ 2 * volume Q := by
    calc μ (Q \ S) ^ 2 * volume Q
        ≤ ENNReal.ofReal (C₁ ^ 2) * volume (Q \ S) * μ Q ^ 2 := hcs
      _ ≤ ENNReal.ofReal (C₁ ^ 2) *
            (ENNReal.ofReal (1 / (4 * C₁ ^ 2)) * volume Q) * μ Q ^ 2 := by gcongr
      _ = ENNReal.ofReal (C₁ ^ 2 * (1 / (4 * C₁ ^ 2))) * μ Q ^ 2 * volume Q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]; ring
      _ = (ENNReal.ofReal (1 / 2) * μ Q) ^ 2 * volume Q := by
          have h1 : C₁ ^ 2 * (1 / (4 * C₁ ^ 2)) = (1 / 2) ^ 2 := by
            field_simp [(by positivity : (0 : ℝ) < C₁).ne']; ring
          rw [h1, ENNReal.ofReal_pow (by norm_num) 2, mul_pow]
  have hsq' : μ (Q \ S) ^ 2 ≤ (ENNReal.ofReal (1 / 2) * μ Q) ^ 2 :=
    (ENNReal.mul_le_mul_iff_left hQ_pos.ne' hQ_top).mp hsq
  have hdiff_mu : μ (Q \ S) ≤ ENNReal.ofReal (1 / 2) * μ Q := by
    have hpow := ENNReal.rpow_le_rpow hsq' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_natCast (μ (Q \ S)) 2, ← ENNReal.rpow_natCast _ 2,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  have hadd_mu : μ S + μ (Q \ S) = μ Q := by
    rw [← measure_union disjoint_sdiff_self_right (hQ_meas.diff hS), union_sdiff_cancel hSQ]
  have hhalves : ENNReal.ofReal (1 / 2) * μ Q + ENNReal.ofReal (1 / 2) * μ Q = μ Q := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  have hle : ENNReal.ofReal (1 / 2) * μ Q + μ (Q \ S) ≤ μ S + μ (Q \ S) := by
    calc ENNReal.ofReal (1 / 2) * μ Q + μ (Q \ S)
        ≤ ENNReal.ofReal (1 / 2) * μ Q + ENNReal.ofReal (1 / 2) * μ Q :=
          add_le_add_right hdiff_mu _
      _ = μ Q := hhalves
      _ = μ S + μ (Q \ S) := hadd_mu.symm
  exact (ENNReal.add_le_add_iff_right
    (ne_top_of_le_ne_top hμQ_top (measure_mono sdiff_subset))).mp hle

private lemma exists_subset_pairwiseDisjoint_dyadicCubeOf_subset {ι : Type*}
    {T : Set (ℤ × (ι → ℤ))} {N : ℤ} (hT : ∀ p ∈ T, N ≤ p.1) :
    ∃ T' ⊆ T,
      (T'.PairwiseDisjoint fun p ↦ dyadicCubeOf p.1 p.2) ∧
        ∀ p ∈ T, ∃ p' ∈ T', dyadicCubeOf p.1 p.2 ⊆ dyadicCubeOf p'.1 p'.2 := by
  let T_tc : Set (ℤ × (ι → ℤ)) := {q | (-q.1, q.2) ∈ T}
  have hT_tc : ∀ q ∈ T_tc, q.1 ≤ -N := fun q hq ↦ le_neg.mp (hT (-q.1, q.2) hq)
  obtain ⟨T'_tc, hT'_tc_sub, hT'_tc_disj, hT'_tc_cov⟩ :=
    TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset hT_tc
  refine ⟨{p | (-p.1, p.2) ∈ T'_tc}, ?_, ?_, ?_⟩
  · intro p hp
    have hp' := hT'_tc_sub hp
    simpa only [T_tc, Set.mem_ofPred_eq, neg_neg] using hp'
  · intro a ha b hb hab
    have hne : (-a.1, a.2) ≠ (-b.1, b.2) := by
      intro heq
      rw [Prod.mk.injEq] at heq
      exact hab (Prod.ext (by omega) heq.2)
    have hdisj := hT'_tc_disj ha hb hne
    simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube] using hdisj
  · intro p hp
    have hp_tc : (-p.1, p.2) ∈ T_tc := by
      change (-(-p.1), p.2) ∈ T
      simpa only [neg_neg] using hp
    obtain ⟨q', hq', hpq'⟩ := hT'_tc_cov (-p.1, p.2) hp_tc
    refine ⟨(-q'.1, q'.2), by simpa only [Set.mem_ofPred_eq, neg_neg] using hq', ?_⟩
    simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube, neg_neg] using hpq'

private noncomputable def dyadicSuperlevelFam {ι : Type*} (k₀ : ℤ) (m₀ : ι → ℤ)
    (μ : Measure (ι → ℝ)) (F : Set (ι → ℝ)) (θ : ℝ≥0∞) : Set (ℤ × (ι → ℤ)) :=
  {p | k₀ ≤ p.1 ∧ dyadicCubeOf p.1 p.2 ⊆ dyadicCubeOf k₀ m₀ ∧
    θ * μ (dyadicCubeOf p.1 p.2) < μ (F ∩ dyadicCubeOf p.1 p.2)}

private noncomputable def dyadicSuperlevelSet {ι : Type*} (k₀ : ℤ) (m₀ : ι → ℤ)
    (μ : Measure (ι → ℝ)) (F : Set (ι → ℝ)) (θ : ℝ≥0∞) : Set (ι → ℝ) :=
  ⋃ p ∈ dyadicSuperlevelFam k₀ m₀ μ F θ, dyadicCubeOf p.1 p.2

private lemma measurableSet_dyadicSuperlevelSet {ι : Type*} [Finite ι]
    (k₀ : ℤ) (m₀ : ι → ℤ) (μ : Measure (ι → ℝ)) (F : Set (ι → ℝ)) (θ : ℝ≥0∞) :
    MeasurableSet (dyadicSuperlevelSet k₀ m₀ μ F θ) :=
  MeasurableSet.biUnion (to_countable _) fun p _ ↦ measurableSet_dyadicCubeOf p.1 p.2

private lemma dyadicSuperlevelSet_subset {ι : Type*} (k₀ : ℤ) (m₀ : ι → ℤ)
    (μ : Measure (ι → ℝ)) (F : Set (ι → ℝ)) (θ : ℝ≥0∞) :
    dyadicSuperlevelSet k₀ m₀ μ F θ ⊆ dyadicCubeOf k₀ m₀ :=
  iUnion₂_subset fun _ hp ↦ hp.2.1

private lemma dyadicSuperlevelSet_anti {ι : Type*} (k₀ : ℤ) (m₀ : ι → ℤ)
    (μ : Measure (ι → ℝ)) (F : Set (ι → ℝ)) :
    Antitone (dyadicSuperlevelSet k₀ m₀ μ F) := fun _ _ hθ ↦
  biUnion_subset_biUnion_left fun _ hp ↦
    ⟨hp.1, hp.2.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hθ zero_le) hp.2.2⟩

private lemma dyadicCubeOf_lt_of_subset {ι : Type*} [Finite ι] [Nonempty ι]
    {k₁ k₂ : ℤ} {m₁ m₂ : ι → ℤ} (hsub : dyadicCubeOf k₁ m₁ ⊆ dyadicCubeOf k₂ m₂) :
    k₂ ≤ k₁ := by
  cases nonempty_fintype ι
  by_contra hlt
  push Not at hlt
  have h1 := volume_dyadicCubeOf (ι := ι) k₁ m₁
  have h2 := volume_dyadicCubeOf (ι := ι) k₂ m₂
  have hle := measure_mono (μ := volume) hsub
  rw [h1, h2] at hle
  have hpow : (2 : ℝ) ^ (-k₂) < (2 : ℝ) ^ (-k₁) := zpow_lt_zpow_right₀ one_lt_two (by omega)
  have hpow2 : ((2 : ℝ) ^ (-k₂)) ^ Fintype.card ι <
      ((2 : ℝ) ^ (-k₁)) ^ Fintype.card ι :=
    pow_lt_pow_left₀ hpow (by positivity) Fintype.card_ne_zero
  have hle' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  linarith

private lemma dyadicCubeOf_maximal_step {ι : Type*} [Fintype ι] [Nonempty ι]
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁) {k₀ : ℤ} {m₀ : ι → ℤ} {μ : Measure (ι → ℝ)}
    (hμ_top : μ (dyadicCubeOf k₀ m₀) ≠ ∞)
    (hμ_b2 : ∀ (k : ℤ) (m : ι → ℤ), k₀ ≤ k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ dyadicCubeOf k m →
        μ S ^ 2 * volume (dyadicCubeOf k m) ≤
          ENNReal.ofReal (C₁ ^ 2) * volume S * μ (dyadicCubeOf k m) ^ 2)
    {F : Set (ι → ℝ)} (hF_meas : MeasurableSet F)
    (θ : ℝ≥0∞) {k : ℤ} {m : ι → ℤ} (hk : k₀ ≤ k)
    (hsub : dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀)
    (hvol : ENNReal.ofReal (1 - 1 / (4 * C₁ ^ 2)) * volume (dyadicCubeOf k m) <
      volume (dyadicSuperlevelSet k₀ m₀ μ F θ ∩ dyadicCubeOf k m))
    (hno_sup : ∀ p ∈ dyadicSuperlevelFam k₀ m₀ μ F θ,
      ¬ dyadicCubeOf k m ⊆ dyadicCubeOf p.1 p.2) :
    θ * (ENNReal.ofReal (1 / 2) * μ (dyadicCubeOf k m)) < μ (F ∩ dyadicCubeOf k m) := by
  set Q := dyadicCubeOf k m
  let Fam := dyadicSuperlevelFam k₀ m₀ μ F θ
  let B := dyadicSuperlevelSet k₀ m₀ μ F θ
  have hQ_meas : MeasurableSet Q := measurableSet_dyadicCubeOf k m
  have hμQ_top : μ Q ≠ ∞ := ne_top_of_le_ne_top hμ_top (measure_mono hsub)
  let T : Set (ℤ × (ι → ℤ)) := {p ∈ Fam | dyadicCubeOf p.1 p.2 ⊆ Q}
  have hT_bdd : ∀ p ∈ T, k ≤ p.1 := fun _ hp ↦ dyadicCubeOf_lt_of_subset hp.2
  obtain ⟨T', hT'_sub, hT'_disj, hT'_max⟩ :=
    exists_subset_pairwiseDisjoint_dyadicCubeOf_subset hT_bdd
  have hBQ_eq : B ∩ Q = ⋃ p ∈ T', dyadicCubeOf p.1 p.2 := by
    ext x; constructor
    · rintro ⟨hxB, hxQ⟩
      obtain ⟨p, hpFam, hxp⟩ := mem_iUnion₂.mp hxB
      have hp_sub_Q : dyadicCubeOf p.1 p.2 ⊆ Q := by
        rcases le_total k p.1 with hle | hle
        · exact (dyadicCubeOf_subset_or_disjoint hle p.2 m).resolve_right
            (Set.not_disjoint_iff.mpr ⟨x, hxp, hxQ⟩)
        · exfalso
          have hQ_sub_p := (dyadicCubeOf_subset_or_disjoint hle m p.2).resolve_right
            (Set.not_disjoint_iff.mpr ⟨x, hxQ, hxp⟩)
          exact hno_sup p hpFam hQ_sub_p
      obtain ⟨p', hp'T', hpp'⟩ := hT'_max p ⟨hpFam, hp_sub_Q⟩
      exact mem_iUnion₂.mpr ⟨p', hp'T', hpp' hxp⟩
    · intro hx
      obtain ⟨p', hp'T', hxp'⟩ := mem_iUnion₂.mp hx
      exact ⟨mem_iUnion₂.mpr ⟨p', (hT'_sub hp'T').1, hxp'⟩, (hT'_sub hp'T').2 hxp'⟩
  have hT'_ne : T'.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, biUnion_empty] at hBQ_eq
    rw [hBQ_eq, measure_empty] at hvol
    exact not_lt_of_ge zero_le hvol
  have hB_meas : MeasurableSet B := measurableSet_dyadicSuperlevelSet k₀ m₀ μ F θ
  have hμBQ_ge : ENNReal.ofReal (1 / 2) * μ Q ≤ μ (B ∩ Q) :=
    dyadicCubeOf_half_measure_of_b2 hC₁ hμQ_top (hμ_b2 k m hk hsub)
      (hB_meas.inter hQ_meas) inter_subset_right hvol
  have hμBQ_eq : μ (B ∩ Q) = ∑' p : T', μ (dyadicCubeOf p.1.1 p.1.2) := by
    have hrew : B ∩ Q = ⋃ p : T', dyadicCubeOf p.1.1 p.1.2 := by
      rw [hBQ_eq]; ext x; simp
    rw [hrew, measure_iUnion
      (fun (a b : T') hab ↦ hT'_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
      (fun (a : T') ↦ measurableSet_dyadicCubeOf a.1.1 a.1.2)]
  have hμFQ_ge : ∑' p : T', μ (F ∩ dyadicCubeOf p.1.1 p.1.2) ≤ μ (F ∩ Q) := by
    have hsub_u : ⋃ p : T', (F ∩ dyadicCubeOf p.1.1 p.1.2) ⊆ F ∩ Q :=
      iUnion_subset fun p ↦ inter_subset_inter_right F (hT'_sub p.2).2
    have hdisj_F : Pairwise fun a b : T' ↦
        Disjoint (F ∩ dyadicCubeOf a.1.1 a.1.2) (F ∩ dyadicCubeOf b.1.1 b.1.2) :=
      fun a b hab ↦ (hT'_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)).mono
        inter_subset_right inter_subset_right
    rw [← measure_iUnion hdisj_F
      (fun a ↦ hF_meas.inter (measurableSet_dyadicCubeOf a.1.1 a.1.2))]
    exact measure_mono hsub_u
  obtain ⟨p₀, hp₀⟩ := hT'_ne
  have hstrict_sum : θ * ∑' p : T', μ (dyadicCubeOf p.1.1 p.1.2) <
      ∑' p : T', μ (F ∩ dyadicCubeOf p.1.1 p.1.2) := by
    rw [← ENNReal.tsum_mul_left]
    let p₀' : T' := ⟨p₀, hp₀⟩
    have hsplit1 := tsum_eq_add_tsum_ite
      (f := fun p : T' ↦ θ * μ (dyadicCubeOf p.1.1 p.1.2)) p₀'
    have hsplit2 := tsum_eq_add_tsum_ite
      (f := fun p : T' ↦ μ (F ∩ dyadicCubeOf p.1.1 p.1.2)) p₀'
    rw [hsplit1, hsplit2]
    have hlt0 : θ * μ (dyadicCubeOf p₀.1 p₀.2) < μ (F ∩ dyadicCubeOf p₀.1 p₀.2) :=
      (hT'_sub hp₀).1.2.2
    refine ENNReal.add_lt_add_of_lt_of_le ?_ hlt0 (tsum_le_tsum fun p ↦ by
      split_ifs
      · exact le_rfl
      · exact ((hT'_sub p.2).1.2.2).le)
    refine ne_top_of_le_ne_top
      (ne_top_of_le_ne_top hμQ_top (measure_mono (inter_subset_right (s := F)))) ?_
    calc _ ≤ _ := tsum_le_tsum fun p ↦ by
            split_ifs
            · exact le_rfl
            · exact ((hT'_sub p.2).1.2.2).le
      _ ≤ μ (F ∩ dyadicCubeOf p₀.1 p₀.2) + _ := le_add_self
      _ = ∑' p : T', μ (F ∩ dyadicCubeOf p.1.1 p.1.2) := hsplit2.symm
      _ ≤ μ (F ∩ Q) := hμFQ_ge
  calc θ * (ENNReal.ofReal (1 / 2) * μ Q)
      ≤ θ * μ (B ∩ Q) := mul_le_mul_of_nonneg_left hμBQ_ge zero_le
    _ = θ * ∑' p : T', μ (dyadicCubeOf p.1.1 p.1.2) := by rw [hμBQ_eq]
    _ < ∑' p : T', μ (F ∩ dyadicCubeOf p.1.1 p.1.2) := hstrict_sum
    _ ≤ μ (F ∩ Q) := hμFQ_ge

private lemma volume_le_bQuarter_of_b2 {ι : Type*} [Fintype ι]
    {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁) {k₀ : ℤ} {m₀ : ι → ℤ} {μ : Measure (ι → ℝ)}
    (hμ0 : μ (dyadicCubeOf k₀ m₀) ≠ 0) (hμ_top : μ (dyadicCubeOf k₀ m₀) ≠ ∞)
    (hμ_b2 : ∀ (k : ℤ) (m : ι → ℤ), k₀ ≤ k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ dyadicCubeOf k m →
        μ S ^ 2 * volume (dyadicCubeOf k m) ≤
          ENNReal.ofReal (C₁ ^ 2) * volume S * μ (dyadicCubeOf k m) ^ 2)
    (hμ_doub : ∀ (k : ℤ) (m m' : ι → ℤ), k₀ < k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      dyadicCubeOf k m ⊆ dyadicCubeOf (k - 1) m' →
        μ (dyadicCubeOf (k - 1) m') ≤ ENNReal.ofReal C₂ * μ (dyadicCubeOf k m))
    {F : Set (ι → ℝ)} (hF_meas : MeasurableSet F) (hF_sub : F ⊆ dyadicCubeOf k₀ m₀) :
    volume F ≤ volume (dyadicSuperlevelSet k₀ m₀ μ F (ENNReal.ofReal (1 / 4))) := by
  let Q₀ := dyadicCubeOf k₀ m₀
  let B4 := dyadicSuperlevelSet k₀ m₀ μ F (ENNReal.ofReal (1 / 4))
  have h4C2 : 4 ≤ 4 * C₁ ^ 2 := by nlinarith
  have hδ_lt1 : 1 - 1 / (4 * C₁ ^ 2) < 1 := by
    linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < 4 * C₁ ^ 2)]
  have hδ_lt1_e : ENNReal.ofReal (1 - 1 / (4 * C₁ ^ 2)) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ_lt1
  let gF : (ι → ℝ) → ℝ≥0∞ := F.indicator 1
  have hgF_meas : Measurable gF := measurable_const.indicator hF_meas
  have hgF_fin : ∫⁻ x, gF x ∂volume ≠ ∞ := by
    rw [lintegral_indicator_one hF_meas]
    exact ne_top_of_le_ne_top (volume_dyadicCubeOf_ne_top k₀ m₀) (measure_mono hF_sub)
  have hloc : LocallyIntegrable gF volume :=
    Integrable.locallyIntegrable
      ⟨hgF_meas.aestronglyMeasurable,
        by simpa only [HasFiniteIntegral, eNorm_eq_self] using hgF_fin.lt_top⟩
  have hdiff_tc := TauCeti.ae_tendsto_setLAverage_dyadicCube hloc
  have hdiff : ∀ᵐ x ∂volume, Tendsto
      (fun k : ℤ ↦ ⨍⁻ y in dyadicCubeOf k (dyadicCubeIndex k x), gF y ∂volume)
      atTop (𝓝 (gF x)) := by
    filter_upwards [hdiff_tc] with x hx
    have hcomp := hx.comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_def, dyadicCubeOf_eq_tauCeti_dyadicCube,
      dyadicCubeIndex_eq_tauCeti_dyadicIndex] using hcomp
  have hnull : volume (F \ B4) = 0 := by
    rw [show F \ B4 = {x | ¬ (x ∉ F \ B4)} by ext x; simp, ← ae_iff]
    filter_upwards [hdiff] with x hx
    intro ⟨hxF, hxnotB⟩
    have hgx : gF x = 1 := by simp only [gF, indicator_of_mem hxF, Pi.one_apply]
    rw [hgx] at hx
    have hev := (tendsto_order.1 hx).1 (ENNReal.ofReal (1 - 1 / (4 * C₁ ^ 2))) hδ_lt1_e
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hev
    set k : ℤ := max k₁ k₀
    have hk_ge_k₀ : k₀ ≤ k := le_max_right _ _
    set m : ι → ℤ := dyadicCubeIndex k x
    have hxQ : x ∈ dyadicCubeOf k m := mem_dyadicCubeOf_self k x
    have hQ_sub : dyadicCubeOf k m ⊆ Q₀ :=
      (dyadicCubeOf_subset_or_disjoint hk_ge_k₀ m m₀).resolve_right
        (Set.not_disjoint_iff.mpr ⟨x, hxQ, hF_sub hxF⟩)
    have havg_gt : ENNReal.ofReal (1 - 1 / (4 * C₁ ^ 2)) <
        ⨍⁻ y in dyadicCubeOf k m, gF y ∂volume := hk₁ k (le_max_left _ _)
    have hvol_gt : ENNReal.ofReal (1 - 1 / (4 * C₁ ^ 2)) * volume (dyadicCubeOf k m) <
        volume (F ∩ dyadicCubeOf k m) := by
      rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt
        (Or.inl (volume_dyadicCubeOf_pos k m).ne')
        (Or.inl (volume_dyadicCubeOf_ne_top k m))] at havg_gt
      have hl : ∫⁻ y in dyadicCubeOf k m, gF y ∂volume = volume (F ∩ dyadicCubeOf k m) := by
        rw [setLIntegral_indicator hF_meas]
        simp only [Pi.one_apply, setLIntegral_const, one_mul]
      rwa [hl] at havg_gt
    have hμQ_top : μ (dyadicCubeOf k m) ≠ ∞ :=
      ne_top_of_le_ne_top hμ_top (measure_mono hQ_sub)
    have hmu_ge : ENNReal.ofReal (1 / 2) * μ (dyadicCubeOf k m) ≤ μ (F ∩ dyadicCubeOf k m) :=
      dyadicCubeOf_half_measure_of_b2 hC₁ hμQ_top (hμ_b2 k m hk_ge_k₀ hQ_sub)
        (hF_meas.inter (measurableSet_dyadicCubeOf k m)) inter_subset_right hvol_gt
    have hmu_pos : 0 < μ (dyadicCubeOf k m) :=
      dyadicCubeOf_pos_of_doubling hμ0 hμ_doub hk_ge_k₀ hQ_sub
    have hlt4 : ENNReal.ofReal (1 / 4) * μ (dyadicCubeOf k m) <
        ENNReal.ofReal (1 / 2) * μ (dyadicCubeOf k m) := by
      rw [mul_comm _ (μ _), mul_comm _ (μ _)]
      exact ENNReal.mul_lt_mul_right hmu_pos.ne' hμQ_top
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    exact hxnotB (mem_iUnion₂.mpr ⟨(k, m), ⟨hk_ge_k₀, hQ_sub, hlt4.trans_le hmu_ge⟩, hxQ⟩)
  have hcov : F ⊆ B4 ∪ (F \ B4) := fun x hx ↦ by
    by_cases h : x ∈ B4
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  calc volume F ≤ volume B4 + volume (F \ B4) := (measure_mono hcov).trans (measure_union_le _ _)
    _ = volume B4 := by rw [hnull, add_zero]

private lemma volume_le_rpow_decay_of_b2_doubling {ι : Type*} [Fintype ι] [Nonempty ι]
    {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    {k₀ : ℤ} {m₀ : ι → ℤ} {μ : Measure (ι → ℝ)}
    (hμ0 : μ (dyadicCubeOf k₀ m₀) ≠ 0) (hμ_top : μ (dyadicCubeOf k₀ m₀) ≠ ∞)
    (hμ_b2 : ∀ (k : ℤ) (m : ι → ℤ), k₀ ≤ k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ dyadicCubeOf k m →
        μ S ^ 2 * volume (dyadicCubeOf k m) ≤
          ENNReal.ofReal (C₁ ^ 2) * volume S * μ (dyadicCubeOf k m) ^ 2)
    (hμ_doub : ∀ (k : ℤ) (m m' : ι → ℤ), k₀ < k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      dyadicCubeOf k m ⊆ dyadicCubeOf (k - 1) m' →
        μ (dyadicCubeOf (k - 1) m') ≤ ENNReal.ofReal C₂ * μ (dyadicCubeOf k m))
    {F : Set (ι → ℝ)} (hF_meas : MeasurableSet F) (hF_sub : F ⊆ dyadicCubeOf k₀ m₀)
    (N : ℕ) (hN_cond : μ F ≤ ENNReal.ofReal ((1 / 8) * (2 * C₂) ^ (-(N : ℤ))) *
      μ (dyadicCubeOf k₀ m₀)) :
    volume F ≤ ENNReal.ofReal (1 - 1 / (4 * C₁ ^ 2)) ^ (N + 1) * volume (dyadicCubeOf k₀ m₀) := by
  set Q₀ := dyadicCubeOf k₀ m₀
  set δr : ℝ := 1 - 1 / (4 * C₁ ^ 2)
  set δ : ℝ≥0∞ := ENNReal.ofReal δr
  have h4C2 : 4 ≤ 4 * C₁ ^ 2 := by nlinarith
  have hδ_lt1 : δr < 1 := by
    dsimp only [δr]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < 4 * C₁ ^ 2)]
  have hδ_lt1_e : δ < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ_lt1
  have h2C2_gt1 : 1 < 2 * C₂ := by linarith
  let θ : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((1 / 4) * (2 * C₂) ^ (-(N : ℤ) + (j : ℤ)))
  let A : ℕ → Set (ι → ℝ) := fun j ↦ dyadicSuperlevelSet k₀ m₀ μ F (θ j)
  have hθ_mono : Monotone θ := fun j₁ j₂ hj ↦ by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact zpow_le_zpow_right₀ h2C2_gt1.le (by omega)
  have hA_anti : Antitone A := fun _ _ hj ↦ dyadicSuperlevelSet_anti k₀ m₀ μ F (hθ_mono hj)
  have hA0_le : volume (A 0) ≤ δ * volume Q₀ := by
    by_contra hlt; push Not at hlt
    have hcontra : ENNReal.ofReal ((1 / 8) * (2 * C₂) ^ (-(N : ℤ))) * μ Q₀ < μ F := by
      by_cases hsup : ∃ p ∈ dyadicSuperlevelFam k₀ m₀ μ F (θ 0), Q₀ ⊆ dyadicCubeOf p.1 p.2
      · obtain ⟨p, hp, hQp⟩ := hsup
        have hpeq : dyadicCubeOf p.1 p.2 = Q₀ := le_antisymm hp.2.1 hQp
        have h1 := hp.2.2
        rw [hpeq, inter_eq_left.mpr hF_sub] at h1
        have hle_θ : ENNReal.ofReal ((1 / 8) * (2 * C₂) ^ (-(N : ℤ))) ≤ θ 0 := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_pos : (0 : ℝ) < (2 * C₂) ^ (-(N : ℤ)) := zpow_pos (by positivity) _
          simp only [Nat.cast_zero, add_zero]; linarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle_θ zero_le) h1
      · push Not at hsup
        have hA0_inter : A 0 ∩ Q₀ = A 0 :=
          inter_eq_left.mpr (dyadicSuperlevelSet_subset k₀ m₀ μ F (θ 0))
        have hstep := dyadicCubeOf_maximal_step hC₁ hμ_top hμ_b2 hF_meas (θ 0) le_rfl subset_rfl
          (hA0_inter.symm ▸ hlt) hsup
        rw [inter_eq_left.mpr hF_sub] at hstep
        have heq : θ 0 * (ENNReal.ofReal (1 / 2) * μ Q₀) =
            ENNReal.ofReal ((1 / 8) * (2 * C₂) ^ (-(N : ℤ))) * μ Q₀ := by
          rw [← mul_assoc]; congr 1
          dsimp only [θ]; simp only [Nat.cast_zero, add_zero]
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        rwa [heq] at hstep
    exact not_lt_of_ge hN_cond hcontra
  have hstep_ks : ∀ (j : ℕ) (k_tc : ℤ) (m m' : ι → ℤ), k_tc < -k₀ →
      TauCeti.dyadicCube k_tc m ⊆ TauCeti.dyadicCube (-k₀) m₀ →
      TauCeti.dyadicCube k_tc m ⊆ TauCeti.dyadicCube (k_tc + 1) m' →
      δ * volume (TauCeti.dyadicCube k_tc m) < volume (A (j + 1) ∩ TauCeti.dyadicCube k_tc m) →
      TauCeti.dyadicCube (k_tc + 1) m' ⊆ A j := by
    intro j k_tc m m' hk_tc hsub_tc hpar_tc hvol_tc
    set k : ℤ := -k_tc
    have hk : k₀ < k := by dsimp only [k]; omega
    have hsub : dyadicCubeOf k m ⊆ Q₀ := by
      simpa only [Q₀, dyadicCubeOf_eq_tauCeti_dyadicCube, k, neg_neg] using hsub_tc
    have hpar_eq : TauCeti.dyadicCube (k_tc + 1) m' = dyadicCubeOf (k - 1) m' := by
      rw [dyadicCubeOf_eq_tauCeti_dyadicCube]; congr 1; dsimp only [k]; omega
    have hpar : dyadicCubeOf k m ⊆ dyadicCubeOf (k - 1) m' := by
      rw [← hpar_eq]
      simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube, k, neg_neg] using hpar_tc
    have hvol : δ * volume (dyadicCubeOf k m) < volume (A (j + 1) ∩ dyadicCubeOf k m) := by
      simpa only [dyadicCubeOf_eq_tauCeti_dyadicCube, k, neg_neg] using hvol_tc
    rw [hpar_eq]
    have hpar_sub : dyadicCubeOf (k - 1) m' ⊆ Q₀ := by
      obtain ⟨x, hx⟩ := dyadicCubeOf_nonempty k m
      exact (dyadicCubeOf_subset_or_disjoint (by omega : k₀ ≤ k - 1) m' m₀).resolve_right
        (Set.not_disjoint_iff.mpr ⟨x, hpar hx, hsub hx⟩)
    have hθ_step : θ j * ENNReal.ofReal C₂ = θ (j + 1) * ENNReal.ofReal (1 / 2) := by
      dsimp only [θ]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -(N : ℤ) + ((j + 1 : ℕ) : ℤ) = (-(N : ℤ) + (j : ℤ)) + 1 by omega,
        zpow_add_one₀ (by positivity : (2 * C₂) ≠ 0)]
      ring
    by_cases hsup : ∃ p ∈ dyadicSuperlevelFam k₀ m₀ μ F (θ (j + 1)),
        dyadicCubeOf k m ⊆ dyadicCubeOf p.1 p.2
    · obtain ⟨p, hp, hQp⟩ := hsup
      by_cases hlt_lvl : p.1 < k
      · obtain ⟨x, hx⟩ := dyadicCubeOf_nonempty k m
        have hpar_in_p : dyadicCubeOf (k - 1) m' ⊆ dyadicCubeOf p.1 p.2 :=
          (dyadicCubeOf_subset_or_disjoint (by omega : p.1 ≤ k - 1) m' p.2).resolve_right
            (Set.not_disjoint_iff.mpr ⟨x, hpar hx, hQp hx⟩)
        exact hpar_in_p.trans ((subset_biUnion_of_mem hp).trans (hA_anti (Nat.le_succ j)))
      · push Not at hlt_lvl
        have heq_lvl : p.1 = k := le_antisymm (dyadicCubeOf_lt_of_subset hQp) hlt_lvl
        obtain ⟨x, hx⟩ := dyadicCubeOf_nonempty k m
        have hpeq : dyadicCubeOf p.1 p.2 = dyadicCubeOf k m := by
          have hx1 : dyadicCubeIndex k x = m := mem_dyadicCubeOf_iff_index_eq.mp hx
          have hx2 : dyadicCubeIndex k x = p.2 := by
            simpa only [heq_lvl] using mem_dyadicCubeOf_iff_index_eq.mp (hQp hx)
          rw [heq_lvl, ← hx2, hx1]
        have hstrict : θ j * μ (dyadicCubeOf (k - 1) m') <
            μ (F ∩ dyadicCubeOf (k - 1) m') := by
          calc θ j * μ (dyadicCubeOf (k - 1) m')
              ≤ θ j * (ENNReal.ofReal C₂ * μ (dyadicCubeOf k m)) :=
                mul_le_mul_of_nonneg_left (hμ_doub k m m' hk hsub hpar) zero_le
            _ = θ (j + 1) * ENNReal.ofReal (1 / 2) * μ (dyadicCubeOf k m) := by
                rw [← mul_assoc, hθ_step]
            _ ≤ θ (j + 1) * μ (dyadicCubeOf k m) := by
                rw [mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                calc ENNReal.ofReal (1 / 2) * μ (dyadicCubeOf k m)
                    ≤ 1 * μ (dyadicCubeOf k m) := by
                      gcongr
                      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
                  _ = μ (dyadicCubeOf k m) := one_mul _
            _ < μ (F ∩ dyadicCubeOf k m) := hpeq ▸ hp.2.2
            _ ≤ μ (F ∩ dyadicCubeOf (k - 1) m') :=
                measure_mono (inter_subset_inter_right F hpar)
        exact subset_biUnion_of_mem (u := fun q : ℤ × (ι → ℤ) ↦ dyadicCubeOf q.1 q.2)
          (show (k - 1, m') ∈ dyadicSuperlevelFam k₀ m₀ μ F (θ j) from
          ⟨by omega, hpar_sub, hstrict⟩)
    · push Not at hsup
      have hstep := dyadicCubeOf_maximal_step hC₁ hμ_top hμ_b2 hF_meas (θ (j + 1)) hk.le hsub
        hvol hsup
      have hstrict : θ j * μ (dyadicCubeOf (k - 1) m') < μ (F ∩ dyadicCubeOf (k - 1) m') := by
        calc θ j * μ (dyadicCubeOf (k - 1) m')
            ≤ θ j * (ENNReal.ofReal C₂ * μ (dyadicCubeOf k m)) :=
              mul_le_mul_of_nonneg_left (hμ_doub k m m' hk hsub hpar) zero_le
          _ = θ (j + 1) * (ENNReal.ofReal (1 / 2) * μ (dyadicCubeOf k m)) := by
              rw [← mul_assoc, hθ_step, mul_assoc]
          _ < μ (F ∩ dyadicCubeOf k m) := hstep
          _ ≤ μ (F ∩ dyadicCubeOf (k - 1) m') :=
              measure_mono (inter_subset_inter_right F hpar)
      exact subset_biUnion_of_mem (u := fun q : ℤ × (ι → ℤ) ↦ dyadicCubeOf q.1 q.2)
        (show (k - 1, m') ∈ dyadicSuperlevelFam k₀ m₀ μ F (θ j) from ⟨by omega, hpar_sub, hstrict⟩)
  have hAN_eq : A N = dyadicSuperlevelSet k₀ m₀ μ F (ENNReal.ofReal (1 / 4)) := by
    dsimp only [A, θ]
    simp only [neg_add_cancel, zpow_zero, mul_one]
  have hA0_sub_tc : A 0 ⊆ TauCeti.dyadicCube (-k₀) m₀ := by
    simpa only [← dyadicCubeOf_eq_tauCeti_dyadicCube] using
      dyadicSuperlevelSet_subset k₀ m₀ μ F (θ 0)
  have hA0_le_tc : volume (A 0) ≤ δ * volume (TauCeti.dyadicCube (-k₀) m₀) := by
    simpa only [← dyadicCubeOf_eq_tauCeti_dyadicCube] using hA0_le
  have hdecay := TauCeti.volume_le_pow_mul_volume_dyadicCube
    (fun j ↦ (measurableSet_dyadicSuperlevelSet k₀ m₀ μ F (θ j)).nullMeasurableSet)
    hA_anti hδ_lt1_e hA0_sub_tc hA0_le_tc hstep_ks N
  rw [← dyadicCubeOf_eq_tauCeti_dyadicCube] at hdecay
  change volume (A N) ≤ _ at hdecay
  rw [hAN_eq] at hdecay
  exact (volume_le_bQuarter_of_b2 hC₁ hμ0 hμ_top hμ_b2 hμ_doub hF_meas hF_sub).trans hdecay

/-- **Dyadic $B_2$ and parent-doubling imply quantitative $A_\infty$**: on `ι → ℝ` with
`[Fintype ι] [Nonempty ι]`, if a Borel measure `μ` is finite on a dyadic cube
`Q₀ = dyadicCubeOf k₀ m₀` and satisfies on all dyadic subcubes `Q ⊆ Q₀` (`k₀ ≤ k`) both the
$B_2$ subset comparison `μ S ^ 2 * volume Q ≤ ENNReal.ofReal (C₁ ^ 2) * volume S * μ Q ^ 2`
(`1 ≤ C₁`) and parent-doubling `μ Q_parent ≤ ENNReal.ofReal C₂ * μ Q` (`1 ≤ C₂`), then for every
measurable subset `F ⊆ Q₀`,
`volume F * μ Q₀ ^ γ ≤ ENNReal.ofReal (8 ^ γ) * volume Q₀ * μ F ^ γ`, where
`γ = -Real.log (1 - 1 / (4 * C₁ ^ 2)) / Real.log (2 * C₂) > 0`. -/
theorem dyadicCubeOf_aInfty_of_b2_doubling
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    {k₀ : ℤ} {m₀ : ι → ℤ} {μ : Measure (ι → ℝ)}
    (hμ_top : μ (dyadicCubeOf k₀ m₀) ≠ ∞)
    (hμ_b2 : ∀ (k : ℤ) (m : ι → ℤ), k₀ ≤ k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ dyadicCubeOf k m →
        μ S ^ 2 * volume (dyadicCubeOf k m) ≤
          ENNReal.ofReal (C₁ ^ 2) * volume S * μ (dyadicCubeOf k m) ^ 2)
    (hμ_doub : ∀ (k : ℤ) (m m' : ι → ℤ), k₀ < k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      dyadicCubeOf k m ⊆ dyadicCubeOf (k - 1) m' →
        μ (dyadicCubeOf (k - 1) m') ≤ ENNReal.ofReal C₂ * μ (dyadicCubeOf k m))
    {F : Set (ι → ℝ)} (hF_meas : MeasurableSet F) (hF_sub : F ⊆ dyadicCubeOf k₀ m₀) :
    volume F * μ (dyadicCubeOf k₀ m₀) ^
        (-Real.log (1 - 1 / (4 * C₁ ^ 2)) / Real.log (2 * C₂)) ≤
      ENNReal.ofReal (8 ^ (-Real.log (1 - 1 / (4 * C₁ ^ 2)) / Real.log (2 * C₂))) *
        volume (dyadicCubeOf k₀ m₀) *
        μ F ^ (-Real.log (1 - 1 / (4 * C₁ ^ 2)) / Real.log (2 * C₂)) := by
  set δr : ℝ := 1 - 1 / (4 * C₁ ^ 2)
  have h4C2 : 4 ≤ 4 * C₁ ^ 2 := by nlinarith
  have hδ_pos : 0 < δr := by
    dsimp only [δr]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hδ_lt1 : δr < 1 := by
    dsimp only [δr]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < 4 * C₁ ^ 2)]
  set δ : ℝ≥0∞ := ENNReal.ofReal δr
  have hδ_lt1_e : δ < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ_lt1
  have h2C2_gt1 : 1 < 2 * C₂ := by linarith
  have hlog2C2_pos : 0 < Real.log (2 * C₂) := Real.log_pos h2C2_gt1
  have hlogδ_neg : Real.log δr < 0 := Real.log_neg hδ_pos hδ_lt1
  set γ : ℝ := -Real.log δr / Real.log (2 * C₂)
  have hγ_pos : 0 < γ := div_pos (neg_pos.mpr hlogδ_neg) hlog2C2_pos
  set Q₀ := dyadicCubeOf k₀ m₀
  by_cases hμ0 : μ Q₀ = 0
  · rw [hμ0, ENNReal.zero_rpow_of_pos hγ_pos, mul_zero]; exact zero_le
  by_cases hμF0 : μ F = 0
  · have hvolF0 : volume F = 0 := by
      have hall : ∀ N : ℕ, volume F ≤ δ ^ (N + 1) * volume Q₀ := fun N ↦
        volume_le_rpow_decay_of_b2_doubling hC₁ hC₂ hμ0 hμ_top hμ_b2 hμ_doub hF_meas hF_sub N
          (by rw [hμF0]; exact zero_le)
      have htend : Tendsto (fun N : ℕ ↦ δ ^ (N + 1) * volume Q₀) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ δ ^ (N + 1)) atTop (𝓝 0) :=
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hδ_lt1_e).comp
            (tendsto_add_atTop_nat 1)
        simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (volume_dyadicCubeOf_ne_top k₀ m₀))
      exact le_antisymm (ge_of_tendsto' htend hall) zero_le
    rw [hvolF0, zero_mul]; exact zero_le
  · have hμF_top : μ F ≠ ∞ := ne_top_of_le_ne_top hμ_top (measure_mono hF_sub)
    set t : ℝ := (μ F).toReal / (μ Q₀).toReal
    have ht_pos : 0 < t := div_pos (ENNReal.toReal_pos hμF0 hμF_top)
      (ENNReal.toReal_pos hμ0 hμ_top)
    have ht_eq : μ F = ENNReal.ofReal t * μ Q₀ := by
      rw [← ENNReal.ofReal_toReal hμF_top, ← ENNReal.ofReal_toReal hμ_top,
        ← ENNReal.ofReal_mul ht_pos.le]
      congr 1; dsimp only [t]
      exact (div_mul_cancel₀ _ (ENNReal.toReal_pos hμ0 hμ_top).ne').symm
    have hvol_le : volume F ≤ ENNReal.ofReal ((8 * t) ^ γ) * volume Q₀ := by
      by_cases ht8 : 1 / 8 < t
      · have h1 : 1 ≤ (8 * t) ^ γ := Real.one_le_rpow (by linarith) hγ_pos.le
        calc volume F ≤ 1 * volume Q₀ := by rw [one_mul]; exact measure_mono hF_sub
          _ ≤ ENNReal.ofReal ((8 * t) ^ γ) * volume Q₀ := by
              gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
      · push Not at ht8
        have h18t : 1 ≤ 1 / (8 * t) := (one_le_div (by positivity)).mpr (by linarith)
        let N : ℕ := Nat.floor (Real.logb (2 * C₂) (1 / (8 * t)))
        have hlog_nn : 0 ≤ Real.logb (2 * C₂) (1 / (8 * t)) :=
          Real.logb_nonneg h2C2_gt1 h18t
        have hN_le : (N : ℝ) ≤ Real.logb (2 * C₂) (1 / (8 * t)) := Nat.floor_le hlog_nn
        have hN_lt : Real.logb (2 * C₂) (1 / (8 * t)) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
        have hcond_real : t ≤ (1 / 8) * (2 * C₂) ^ (-(N : ℤ)) := by
          have hpow : (2 * C₂) ^ (N : ℝ) ≤ 1 / (8 * t) := by
            rw [← Real.rpow_logb (by positivity) h2C2_gt1.ne' (by positivity : 0 < 1 / (8 * t))]
            exact Real.rpow_le_rpow_of_exponent_le h2C2_gt1.le hN_le
          rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (2 * C₂) N]
          have h1 := (le_div_iff₀ (by positivity)).mp hpow
          have h2 : t * (2 * C₂) ^ (N : ℝ) ≤ 1 / 8 := by linarith
          rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
          exact h2
        have hdec := volume_le_rpow_decay_of_b2_doubling hC₁ hC₂ hμ0 hμ_top hμ_b2 hμ_doub
          hF_meas hF_sub N (by
            rw [ht_eq]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcond_real) zero_le)
        have hδ_pow_le : δr ^ (N + 1) ≤ (8 * t) ^ γ := by
          have hδ_eq : δr = (2 * C₂) ^ (-γ) := by
            rw [Real.rpow_def_of_pos (by positivity)]
            have : Real.log (2 * C₂) * (-γ) = Real.log δr := by
              dsimp only [γ]; field_simp [hlog2C2_pos.ne']
            rw [this, Real.exp_log hδ_pos]
          have hpow_gt : 1 / (8 * t) < (2 * C₂) ^ ((N + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one,
              ← Real.rpow_logb (by positivity) h2C2_gt1.ne' (by positivity : 0 < 1 / (8 * t))]
            exact Real.rpow_lt_rpow_of_exponent_lt h2C2_gt1 hN_lt
          calc δr ^ (N + 1) = ((2 * C₂) ^ (-γ)) ^ ((N + 1 : ℕ) : ℝ) := by
                rw [hδ_eq, Real.rpow_natCast]
            _ = ((2 * C₂) ^ ((N + 1 : ℕ) : ℝ)) ^ (-γ) := by
                rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
                congr 1; ring
            _ ≤ (1 / (8 * t)) ^ (-γ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hpow_gt.le (neg_nonpos.mpr hγ_pos.le)
            _ = (8 * t) ^ γ := by
                rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        refine hdec.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
        rw [← ENNReal.ofReal_pow hδ_pos.le (N + 1)]
        exact ENNReal.ofReal_le_ofReal hδ_pow_le
    calc volume F * μ Q₀ ^ γ
        ≤ (ENNReal.ofReal ((8 * t) ^ γ) * volume Q₀) * μ Q₀ ^ γ :=
          mul_le_mul_of_nonneg_right hvol_le zero_le
      _ = ENNReal.ofReal (8 ^ γ) * volume Q₀ * (ENNReal.ofReal t * μ Q₀) ^ γ := by
          rw [Real.mul_rpow (by norm_num) ht_pos.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
            ENNReal.mul_rpow_of_nonneg _ _ hγ_pos.le, ENNReal.ofReal_rpow_of_pos ht_pos]
          ring
      _ = ENNReal.ofReal (8 ^ γ) * volume Q₀ * μ F ^ γ := by rw [← ht_eq]

/-- **Weighted dyadic $B_2$ reverse Hölder and parent-doubling imply quantitative $A_\infty$**:
if `w : (ι → ℝ) → ℝ≥0∞` is almost everywhere measurable, integrable on `Q₀ = dyadicCubeOf k₀ m₀`,
satisfies the dyadic $B_2$ average bound
`⨍⁻ y in Q, w y ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (C₁ ^ 2) * (⨍⁻ y in Q, w y ∂volume) ^ 2`
(`1 ≤ C₁`) on every subcube `Q ⊆ Q₀` (`k₀ ≤ k`), and `volume.withDensity w` satisfies
parent-doubling with constant `C₂ ≥ 1` on subcubes of `Q₀`, then `volume.withDensity w` satisfies
the quantitative $A_\infty$ power-law comparison on `Q₀`. -/
theorem dyadicCubeOf_aInfty_of_reverseHolder_two_doubling
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    {k₀ : ℤ} {m₀ : ι → ℤ} {w : (ι → ℝ) → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume)
    (hw_fin : ∫⁻ y in dyadicCubeOf k₀ m₀, w y ∂volume ≠ ∞)
    (hw_b2 : ∀ (k : ℤ) (m : ι → ℤ), k₀ ≤ k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      ⨍⁻ y in dyadicCubeOf k m, w y ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (C₁ ^ 2) * (⨍⁻ y in dyadicCubeOf k m, w y ∂volume) ^ 2)
    (hw_doub : ∀ (k : ℤ) (m m' : ι → ℤ), k₀ < k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      dyadicCubeOf k m ⊆ dyadicCubeOf (k - 1) m' →
        (volume.withDensity w) (dyadicCubeOf (k - 1) m') ≤
          ENNReal.ofReal C₂ * (volume.withDensity w) (dyadicCubeOf k m))
    {F : Set (ι → ℝ)} (hF_meas : MeasurableSet F) (hF_sub : F ⊆ dyadicCubeOf k₀ m₀) :
    volume F * (volume.withDensity w) (dyadicCubeOf k₀ m₀) ^
        (-Real.log (1 - 1 / (4 * C₁ ^ 2)) / Real.log (2 * C₂)) ≤
      ENNReal.ofReal (8 ^ (-Real.log (1 - 1 / (4 * C₁ ^ 2)) / Real.log (2 * C₂))) *
        volume (dyadicCubeOf k₀ m₀) *
        (volume.withDensity w) F ^ (-Real.log (1 - 1 / (4 * C₁ ^ 2)) / Real.log (2 * C₂)) := by
  have hμ_top : (volume.withDensity w) (dyadicCubeOf k₀ m₀) ≠ ∞ := by
    rw [withDensity_apply _ (measurableSet_dyadicCubeOf k₀ m₀)]
    exact hw_fin
  have hμ_b2 : ∀ (k : ℤ) (m : ι → ℤ), k₀ ≤ k →
      dyadicCubeOf k m ⊆ dyadicCubeOf k₀ m₀ →
      ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ dyadicCubeOf k m →
        (volume.withDensity w) S ^ 2 * volume (dyadicCubeOf k m) ≤
          ENNReal.ofReal (C₁ ^ 2) * volume S *
            (volume.withDensity w) (dyadicCubeOf k m) ^ 2 := by
    intro k m hk hsub S hS hSQ
    set Q := dyadicCubeOf k m
    have hQ_meas : MeasurableSet Q := measurableSet_dyadicCubeOf k m
    have hQ_top : volume Q ≠ ∞ := volume_dyadicCubeOf_ne_top k m
    have hμS_eq : (volume.withDensity w) S =
        ∫⁻ y in Q, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) * w y ∂volume := by
      rw [withDensity_apply _ hS]
      have hfun : (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * w y) = S.indicator w := by
        ext y
        by_cases hy : y ∈ S <;> simp [hy]
      rw [hfun, setLIntegral_indicator hS, inter_eq_self_of_subset_left hSQ]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
      (p := 2) (q := 2) (by constructor <;> norm_num)
      (f := S.indicator (fun _ ↦ (1 : ℝ≥0∞))) (g := w)
      ((measurable_const.indicator hS).aemeasurable.mono_measure Measure.restrict_le_self)
      (hw_meas.mono_measure Measure.restrict_le_self)
    have hind_sq : ∫⁻ y in Q, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ) ∂volume =
        volume S := by
      have hfun : (fun y ↦ (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ)) =
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y
        by_cases hy : y ∈ S <;> simp [hy]
      rw [hfun, setLIntegral_indicator hS, inter_eq_self_of_subset_left hSQ,
        setLIntegral_const, one_mul]
    have hsq_le : (volume.withDensity w) S ^ 2 ≤
        volume S * ∫⁻ y in Q, w y ^ (2 : ℝ) ∂volume := by
      have h1 : (volume.withDensity w) S ^ (2 : ℝ) ≤
          ((∫⁻ y in Q, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ) ∂volume) ^
            (1 / 2 : ℝ) *
          (∫⁻ y in Q, w y ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [hμS_eq]
        exact ENNReal.rpow_le_rpow (by simpa only [Pi.mul_apply] using hcs) (by norm_num)
      rw [hind_sq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h1
      simpa only [ENNReal.rpow_two] using h1
    have havg2 : ∫⁻ y in Q, w y ^ (2 : ℝ) ∂volume ≤
        volume Q * (ENNReal.ofReal (C₁ ^ 2) * (⨍⁻ y in Q, w y ∂volume) ^ 2) := by
      rw [← measure_mul_setLAverage _ hQ_top]
      exact mul_le_mul_of_nonneg_left (hw_b2 k m hk hsub) zero_le
    calc (volume.withDensity w) S ^ 2 * volume Q
        ≤ (volume S * (volume Q * (ENNReal.ofReal (C₁ ^ 2) *
            (⨍⁻ y in Q, w y ∂volume) ^ 2))) * volume Q :=
          mul_le_mul_of_nonneg_right (hsq_le.trans (mul_le_mul_of_nonneg_left havg2 zero_le))
            zero_le
      _ = ENNReal.ofReal (C₁ ^ 2) * volume S * (volume Q * ⨍⁻ y in Q, w y ∂volume) ^ 2 := by
          ring
      _ = ENNReal.ofReal (C₁ ^ 2) * volume S * (volume.withDensity w) Q ^ 2 := by
          rw [measure_mul_setLAverage _ hQ_top, withDensity_apply _ hQ_meas]
  exact dyadicCubeOf_aInfty_of_b2_doubling hC₁ hC₂ hμ_top hμ_b2 hw_doub hF_meas hF_sub

end DyadicAInfty

section Witness

/- Non-vacuity witness on `Fin 2 → ℝ` with Lebesgue measure (`C₁ = 1`, `C₂ = 4`), unit cube
`Q₀ = dyadicCubeOf 0 0`, and proper measurable subcube `F = dyadicCubeOf 1 0` of positive
measure `1 / 4`. -/
example :
    let Q₀ : Set (Fin 2 → ℝ) := dyadicCubeOf 0 0
    let F : Set (Fin 2 → ℝ) := dyadicCubeOf 1 0
    let γ : ℝ := -Real.log (1 - 1 / (4 * (1 : ℝ) ^ 2)) / Real.log (2 * (4 : ℝ))
    0 < volume F ∧
    volume Q₀ = 1 ∧
    volume F * volume Q₀ ^ γ ≤ ENNReal.ofReal (8 ^ γ) * volume Q₀ * volume F ^ γ := by
  intro Q₀ F γ
  have hQ₀_vol : volume Q₀ = 1 := by simp [Q₀, volume_dyadicCubeOf]
  have hF_meas : MeasurableSet F := measurableSet_dyadicCubeOf 1 0
  have hF_pos : 0 < volume F := volume_dyadicCubeOf_pos 1 0
  have hF_sub : F ⊆ Q₀ := by
    have hpar := dyadicCubeOf_subset_dyadicParent (ι := Fin 2) 1 0
    have heq : dyadicParent (ι := Fin 2) 1 0 = (0, 0) := by
      ext <;> simp [dyadicParent_def]
    simpa [F, Q₀, heq] using hpar
  have hμ_b2 : ∀ (k : ℤ) (m : Fin 2 → ℤ), 0 ≤ k →
      dyadicCubeOf k m ⊆ Q₀ →
      ∀ {S : Set (Fin 2 → ℝ)}, MeasurableSet S → S ⊆ dyadicCubeOf k m →
        volume S ^ 2 * volume (dyadicCubeOf k m) ≤
          ENNReal.ofReal ((1 : ℝ) ^ 2) * volume S * volume (dyadicCubeOf k m) ^ 2 := by
    intro k m _ _ S _ hSQ
    have hle : volume S ≤ volume (dyadicCubeOf k m) := measure_mono hSQ
    calc volume S ^ 2 * volume (dyadicCubeOf k m)
        = volume S * volume S * volume (dyadicCubeOf k m) := by ring
      _ ≤ volume S * volume (dyadicCubeOf k m) * volume (dyadicCubeOf k m) := by gcongr
      _ = ENNReal.ofReal ((1 : ℝ) ^ 2) * volume S * volume (dyadicCubeOf k m) ^ 2 := by
          norm_num; ring
  have hμ_doub : ∀ (k : ℤ) (m m' : Fin 2 → ℤ), 0 < k →
      dyadicCubeOf k m ⊆ Q₀ →
      dyadicCubeOf k m ⊆ dyadicCubeOf (k - 1) m' →
        volume (dyadicCubeOf (k - 1) m') ≤ ENNReal.ofReal 4 * volume (dyadicCubeOf k m) := by
    intro k m m' _ _ hsub
    obtain ⟨x, hx⟩ := dyadicCubeOf_nonempty k m
    have hpar := dyadicCubeOf_subset_dyadicParent k m
    rw [dyadicParent_def] at hpar
    have hx_par : x ∈ dyadicCubeOf (k - 1) (fun i ↦ m i / 2) := hpar hx
    have hm' : m' = fun i ↦ m i / 2 :=
      (mem_dyadicCubeOf_iff_index_eq.mp (hsub hx)).symm.trans
        (mem_dyadicCubeOf_iff_index_eq.mp hx_par)
    rw [hm', volume_dyadicParent_eq, Fintype.card_fin]
    norm_num
  have hmain := dyadicCubeOf_aInfty_of_b2_doubling (ι := Fin 2)
    (C₁ := 1) (C₂ := 4) le_rfl (by norm_num) (k₀ := 0) (m₀ := 0) (μ := volume)
    (by rw [show dyadicCubeOf (ι := Fin 2) 0 0 = Q₀ from rfl, hQ₀_vol]; simp)
    hμ_b2 hμ_doub hF_meas hF_sub
  exact ⟨hF_pos, hQ₀_vol, hmain⟩

end Witness

end PaperLib.Analysis.HarmonicAnalysis
