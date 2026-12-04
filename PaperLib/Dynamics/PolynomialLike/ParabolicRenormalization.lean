/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou
public import PaperLib.Dynamics.PolynomialLike.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Continuum

/-!
# Degree-$d$ Polynomial-Like Maps, Yoccoz Puzzles, and Parabolic Renormalization

This module develops foundations extending `Dynamics.IsPolynomialLike` and
`Dynamics.IsAbelFatouCoordOn` in three directions:

1. **Degree-$d$ polynomial-like maps and renormalization operators**: finite critical set and
   constant $d$-to-$1$ non-critical fibers (`Dynamics.IsPolynomialLikeDeg`), compatibility with
   `Dynamics.IsPolynomialLikeDegTwo`, connected little filled Julia sets for $p$-renormalizable
   maps (`Dynamics.IsRenormalizableAt`), primitive renormalization
   (`Dynamics.IsPrimitiveRenormalizableAt`), renormalization tower composition, and biholomorphic
   conjugacy invariance.
2. **Yoccoz puzzle graphs, puzzle pieces, nesting, and Markov property**: forward-invariant puzzle
   graphs containing $\partial U_0$ (`Dynamics.IsYoccozPuzzleGraph`), depth-$n$ puzzle domains,
   pieces, and impressions (`Dynamics.yoccozPuzzleGraph`, `Dynamics.yoccozPuzzleDomain`,
   `Dynamics.yoccozPuzzlePiece`, `Dynamics.yoccozPuzzleImpression`), monotonicity, openness,
   nesting, partitioning, the Markov mapping property, and compactness and connectedness of puzzle
   impressions via Cantor's intersection theorem.
3. **Fatou horn maps and parabolic renormalization**: the exponential cylinder projection
   $E(w) = e^{2\pi i w}$ (`Dynamics.fatouCylProj`), translation-equivariant lifts
   (`Dynamics.IsTranslationEquivariantOn`), Fatou horn maps (`Dynamics.IsHornMapOf`), parabolic
   renormalization descent (`Dynamics.IsParabolicRenormalizationOf`), holomorphicity on the
   punctured image, and the exact multiplier derivative formula $\mathcal{R}'(0) = e^{2\pi i \tau}$
   at the parabolic fixed point $0$.

## Main declarations

- `Dynamics.IsPolynomialLikeDeg`, `Dynamics.IsPolynomialLikeDegTwo.isPolynomialLikeDeg`,
  `Dynamics.isPolynomialLikeDeg_pow_ball`, `Dynamics.filledJuliaSetOn_pow_ball`,
  `Dynamics.isPolynomialLikeDeg_one_dilation`, `Dynamics.not_isPolynomialLikeDeg_two_dilation`.
- `Dynamics.IsRenormalizableAt`, `Dynamics.IsPrimitiveRenormalizableAt`,
  `Dynamics.IsRenormalizableAt.comp`, `Dynamics.IsPolynomialLike.conj_biholomorph`,
  `Dynamics.filledJuliaSetOn_conj`, `Dynamics.IsRenormalizableAt.conj_biholomorph`,
  `Dynamics.IsPrimitiveRenormalizableAt.period_one`.
- `Dynamics.IsYoccozPuzzleGraph`, `Dynamics.yoccozPuzzleGraph`, `Dynamics.yoccozPuzzleDomain`,
  `Dynamics.yoccozPuzzlePiece`, `Dynamics.yoccozPuzzleImpression`,
  `Dynamics.yoccozPuzzleGraph_mono`, `Dynamics.isOpen_yoccozPuzzleDomain`,
  `Dynamics.isOpen_yoccozPuzzlePiece`, `Dynamics.yoccozPuzzlePiece_anti`,
  `Dynamics.yoccozPuzzlePiece_eq_or_disjoint`, `Dynamics.mapsTo_yoccozPuzzlePiece_succ`,
  `Dynamics.isCompact_yoccozPuzzleImpression`, `Dynamics.isConnected_yoccozPuzzleImpression`.
- `Dynamics.fatouCylProj`, `Dynamics.IsTranslationEquivariantOn`, `Dynamics.IsHornMapOf`,
  `Dynamics.IsHornMapOf.shift_iterate`, `Dynamics.hornMap_translation_witness`,
  `Dynamics.IsParabolicRenormalizationOf`, `Dynamics.fatouCylProj_add_int`,
  `Dynamics.fatouCylProj_eq_iff`, `Dynamics.exists_parabolicRenormalizationOf`,
  `Dynamics.differentiableAt_parabolicRenormalizationOf`,
  `Dynamics.differentiableOn_parabolicRenormalizationOf`,
  `Dynamics.hasDerivAt_zero_parabolicRenormalizationOf`.
-/

public section

namespace Dynamics

open Filter Function Metric Set Topology

private theorem norm_eq_of_mem_frontier_ball {r : ℝ} {z : ℂ} (hz : z ∈ frontier (ball (0 : ℂ) r)) :
    ‖z‖ = r := by
  have h1 : ‖z‖ ≤ r := by simpa using closure_ball_subset_closedBall hz.1
  have h2 : ¬ ‖z‖ < r := by simpa [isOpen_ball.interior_eq] using hz.2
  linarith

/-! ### Degree-$d$ Polynomial-Like Maps and Renormalization -/

section PolynomialLikeDeg

/-- A **degree-$d$ polynomial-like map** $f \colon U' \to U$: a polynomial-like map with $1 \le d$,
finitely many critical points $C = \{z \in U' \mid f'(z) = 0\}$, and exact $d$-to-$1$ fibers over
every non-critical value $w \in U \setminus f(C)$. -/
def IsPolynomialLikeDeg (d : ℕ) (f : ℂ → ℂ) (U' U : Set ℂ) : Prop :=
  1 ≤ d ∧ IsPolynomialLike f U' U ∧
    {z ∈ U' | deriv f z = 0}.Finite ∧
    ∀ w ∈ U \ f '' {z ∈ U' | deriv f z = 0}, (U' ∩ f ⁻¹' {w}).ncard = d

/-- Definitional unfolding of `Dynamics.IsPolynomialLikeDeg`. -/
theorem isPolynomialLikeDeg_def (d : ℕ) (f : ℂ → ℂ) (U' U : Set ℂ) :
    IsPolynomialLikeDeg d f U' U ↔
      1 ≤ d ∧ IsPolynomialLike f U' U ∧
        {z ∈ U' | deriv f z = 0}.Finite ∧
        ∀ w ∈ U \ f '' {z ∈ U' | deriv f z = 0}, (U' ∩ f ⁻¹' {w}).ncard = d := Iff.rfl

/-- Characterization of `Dynamics.IsPolynomialLikeDeg`. -/
theorem isPolynomialLikeDeg_iff {d : ℕ} {f : ℂ → ℂ} {U' U : Set ℂ} :
    IsPolynomialLikeDeg d f U' U ↔
      1 ≤ d ∧ IsPolynomialLike f U' U ∧
        {z ∈ U' | deriv f z = 0}.Finite ∧
        ∀ w ∈ U \ f '' {z ∈ U' | deriv f z = 0}, (U' ∩ f ⁻¹' {w}).ncard = d := Iff.rfl

variable {d : ℕ} {f : ℂ → ℂ} {U' U : Set ℂ}

/-- The degree of a degree-$d$ polynomial-like map is at least $1$. -/
theorem IsPolynomialLikeDeg.one_le (hf : IsPolynomialLikeDeg d f U' U) : 1 ≤ d := hf.1

/-- Underlying polynomial-like structure of a degree-$d$ polynomial-like map. -/
theorem IsPolynomialLikeDeg.isPolynomialLike (hf : IsPolynomialLikeDeg d f U' U) :
    IsPolynomialLike f U' U := hf.2.1

/-- A degree-$d$ polynomial-like map has finitely many critical points in $U'$. -/
theorem IsPolynomialLikeDeg.finite_critPts (hf : IsPolynomialLikeDeg d f U' U) :
    {z ∈ U' | deriv f z = 0}.Finite := hf.2.2.1

/-- Every non-critical value of a degree-$d$ polynomial-like map has exactly $d$ preimages
in $U'$. -/
theorem IsPolynomialLikeDeg.ncard_fiber_eq (hf : IsPolynomialLikeDeg d f U' U) {w : ℂ}
    (hw : w ∈ U \ f '' {z ∈ U' | deriv f z = 0}) : (U' ∩ f ⁻¹' {w}).ncard = d :=
  hf.2.2.2 w hw

/-- Every degree-$2$ polynomial-like map satisfies `Dynamics.IsPolynomialLikeDeg 2`. -/
theorem IsPolynomialLikeDegTwo.isPolynomialLikeDeg (hf : IsPolynomialLikeDegTwo f U' U) :
    IsPolynomialLikeDeg 2 f U' U := by
  obtain ⟨c₀, ⟨hc₀, hd₀⟩, huniq⟩ := hf.existsUnique_criticalPt
  have hC : {z ∈ U' | deriv f z = 0} = {c₀} := by
    ext z; exact ⟨fun hz ↦ huniq z hz, fun hz ↦ hz ▸ ⟨hc₀, hd₀⟩⟩
  refine ⟨by norm_num, hf.isPolynomialLike, hC ▸ Set.finite_singleton c₀, fun w hw ↦ ?_⟩
  rw [hC, Set.image_singleton] at hw
  exact hf.ncard_fiber_eq_two hw.1 hc₀ hd₀ (by simpa using hw.2)

private theorem iterate_pow_eq (d k : ℕ) (z : ℂ) :
    ((fun w : ℂ ↦ w ^ d)^[k]) z = z ^ (d ^ k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, ← pow_mul, pow_succ']

/-- For $d \ge 2$, the non-escaping set of $z \mapsto z^d$ on $B(0, 2)$ is the closed unit disc
$\overline{B}(0, 1)$. -/
theorem filledJuliaSetOn_pow_ball {d : ℕ} (hd : 2 ≤ d) :
    filledJuliaSetOn (fun z : ℂ ↦ z ^ d) (ball 0 2) = closedBall 0 1 := by
  ext z
  simp only [mem_filledJuliaSetOn_iff, iterate_pow_eq, mem_ball_zero_iff, mem_closedBall_zero_iff,
    norm_pow]
  refine ⟨fun h ↦ ?_, fun hz k ↦ lt_of_le_of_lt
    ((pow_le_pow_left₀ (norm_nonneg z) hz _).trans_eq (one_pow _)) (by norm_num)⟩
  by_contra hz
  push Not at hz
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hz) 2).exists
  have hdk : k ≤ d ^ k :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hd k)
  linarith [h k, pow_le_pow_right₀ (le_of_lt hz) hdk]

private theorem pow_fiber_ncard_eq {d : ℕ} (hd : 1 ≤ d) {w : ℂ} (hw : w ≠ 0) :
    {z : ℂ | z ^ d = w}.ncard = d := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set z₀ : ℂ := Complex.exp (Complex.log w / d)
  have hz₀_pow : z₀ ^ d = w := by
    dsimp [z₀]; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd_ne, Complex.exp_log hw]
  have hz₀_ne : z₀ ≠ 0 := Complex.exp_ne_zero _
  let e : Fin d → ℂ := fun k ↦ z₀ * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / d)
  have he_inj : Function.Injective e := by
    intro j k hjk
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hz₀_ne hjk)
    have hdiv : ((j : ℂ) - (k : ℂ)) / (d : ℂ) = (n : ℂ) :=
      mul_left_cancel₀ hpiI (by linear_combination hn)
    have hint : (j : ℤ) - (k : ℤ) = n * (d : ℤ) := by
      exact_mod_cast (show (j : ℂ) - (k : ℂ) = (n : ℂ) * (d : ℂ) by
        rw [← hdiv, div_mul_cancel₀ _ hd_ne])
    have hlt_j : (j : ℤ) < d := Int.ofNat_lt.mpr j.2
    have hlt_k : (k : ℤ) < d := Int.ofNat_lt.mpr k.2
    have hn0 : n = 0 := by
      by_contra hn_ne
      rcases lt_or_gt_of_ne hn_ne with hlt | hgt <;>
        nlinarith [Int.natCast_nonneg j.1, Int.natCast_nonneg k.1]
    rw [hn0, zero_mul] at hint
    exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp hint))
  have hrange : Set.range e = {z : ℂ | z ^ d = w} := by
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨k, rfl⟩
      dsimp [e]
      rw [mul_pow, hz₀_pow, ← Complex.exp_nat_mul]
      have hmul : (d : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / d) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hd_ne]
      rw [hmul, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    · change z ^ d = w at hz
      have hratio_ne : z / z₀ ≠ 0 := fun h0 ↦ hw <| by
        have hz0 : z = 0 := (div_eq_zero_iff.mp h0).resolve_right hz₀_ne
        rw [hz0, zero_pow (by omega)] at hz; exact hz.symm
      have hexp1 : Complex.exp ((d : ℂ) * Complex.log (z / z₀)) = Complex.exp 0 := by
        rw [Complex.exp_nat_mul, Complex.exp_log hratio_ne, div_pow, hz, hz₀_pow, div_self hw,
          Complex.exp_zero]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp1
      have hlog : Complex.log (z / z₀) = (m : ℂ) * (2 * Real.pi * Complex.I) / (d : ℂ) :=
        eq_div_of_mul_eq hd_ne (by rw [mul_comm]; simpa using hm)
      set r : ℤ := m % (d : ℤ)
      set q : ℤ := m / (d : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by omega)
      have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos m (by omega)
      refine ⟨⟨r.toNat, by omega⟩, ?_⟩
      dsimp [e]
      have hrm : (m : ℂ) = (q : ℂ) * (d : ℂ) + ((r.toNat : ℕ) : ℂ) := by
        have h1 : (d : ℤ) * q + r = m := Int.mul_ediv_add_emod m d
        have h2 : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
        exact_mod_cast (show m = q * (d : ℤ) + (r.toNat : ℤ) by linarith)
      have hstep : Complex.exp (2 * Real.pi * Complex.I * ((r.toNat : ℕ) : ℂ) / d) = z / z₀ := by
        rw [← Complex.exp_log hratio_ne, hlog, hrm]
        have hsplit : ((q : ℂ) * (d : ℂ) + ((r.toNat : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) /
            (d : ℂ) = 2 * Real.pi * Complex.I * ((r.toNat : ℕ) : ℂ) / (d : ℂ) +
              (q : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hd_ne]; ring
        rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hstep, mul_div_cancel₀ _ hz₀_ne]
  rw [← hrange, Set.ncard_range_of_injective he_inj, Nat.card_fin]

/-- For every $d \ge 2$, the power map $z \mapsto z^d$ from $B(0, 2)$ to $B(0, 2^d)$ is a
degree-$d$ polynomial-like map. -/
theorem isPolynomialLikeDeg_pow_ball (d : ℕ) (hd : 2 ≤ d) :
    IsPolynomialLikeDeg d (fun z : ℂ ↦ z ^ d) (ball 0 2) (ball 0 (2 ^ d)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_lt : (2 : ℝ) < 2 ^ d := by
    simpa using pow_lt_pow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega : 1 < d)
  have hpl : IsPolynomialLike (fun z : ℂ ↦ z ^ d) (ball 0 2) (ball 0 (2 ^ d)) := by
    refine ⟨⟨isOpen_ball, isOpen_ball⟩, ⟨isBounded_ball, isBounded_ball⟩,
      ⟨(convex_ball 0 2).isSimplyConnected (nonempty_ball.mpr (by norm_num)),
        (convex_ball 0 (2 ^ d)).isSimplyConnected (nonempty_ball.mpr (by positivity))⟩,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball h2_lt),
      (differentiable_pow d).differentiableOn, ?_, ?_⟩
    · ext w
      refine ⟨?_, fun hw ↦ ?_⟩
      · rintro ⟨z, hz, rfl⟩
        simp only [mem_ball_zero_iff, norm_pow] at hz ⊢
        exact pow_lt_pow_left₀ hz (norm_nonneg z) (by omega)
      · simp only [mem_ball_zero_iff] at hw
        by_cases hw0 : w = 0
        · exact ⟨0, by simp, by simp [hw0, zero_pow (by omega : d ≠ 0)]⟩
        · refine ⟨Complex.exp (Complex.log w / d), ?_, ?_⟩
          · have hpow : ‖Complex.exp (Complex.log w / d)‖ ^ d = ‖w‖ := by
              rw [← norm_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hd_ne, Complex.exp_log hw0]
            simp only [mem_ball_zero_iff]
            by_contra hge; push Not at hge
            linarith [pow_le_pow_left₀ (by norm_num) hge d]
          · dsimp only; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd_ne, Complex.exp_log hw0]
    · intro K hK hKU
      refine isCompact_inter_preimage_of_mapsTo_frontier isOpen_ball isBounded_ball
        (continuous_pow d).continuousOn (fun z hz ↦ ?_) hK hKU
      simp only [mem_compl_iff, mem_ball_zero_iff, norm_pow, norm_eq_of_mem_frontier_ball hz,
        not_lt, le_refl]
  have hcrit : {z ∈ ball (0 : ℂ) 2 | deriv (fun w : ℂ ↦ w ^ d) z = 0} = {0} := by
    ext z
    simp only [mem_ofPred_eq, mem_ball_zero_iff, mem_singleton_iff]
    rw [show deriv (fun w : ℂ ↦ w ^ d) z =
      (d : ℂ) * z ^ (d - 1) by simp [(hasDerivAt_pow d z).deriv]]
    refine ⟨fun ⟨_, h0⟩ ↦ eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hd_ne), ?_⟩
    rintro rfl
    exact ⟨by norm_num, by rw [zero_pow (by omega : d - 1 ≠ 0), mul_zero]⟩
  refine ⟨hd1, hpl, hcrit ▸ Set.finite_singleton 0, fun w hw ↦ ?_⟩
  rw [hcrit, Set.image_singleton] at hw
  have hw0 : w ≠ 0 := by simpa [zero_pow (by omega : d ≠ 0)] using hw.2
  have hfib : ball (0 : ℂ) 2 ∩ (fun z : ℂ ↦ z ^ d) ⁻¹' {w} = {z : ℂ | z ^ d = w} := by
    ext z
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      and_iff_right_iff_imp]
    intro hz
    have hnorm : ‖z‖ ^ d < 2 ^ d := by simpa [← norm_pow, hz] using hw.1
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num) hge d]
  rw [hfib]
  exact pow_fiber_ncard_eq hd1 hw0

private theorem critPts_two_mul :
    {z ∈ ball (0 : ℂ) 1 | deriv (fun w : ℂ ↦ 2 * w) z = 0} = ∅ := by
  ext z
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro _
  rw [show deriv (fun w : ℂ ↦ 2 * w) z = 2 by simp]
  norm_num

/-- The linear dilation $z \mapsto 2z$ from $B(0, 1)$ to $B(0, 2)$ is a degree-$1$
polynomial-like map. -/
theorem isPolynomialLikeDeg_one_dilation :
    IsPolynomialLikeDeg 1 (fun z : ℂ ↦ 2 * z) (ball 0 1) (ball 0 2) := by
  have hpl : IsPolynomialLike (fun z : ℂ ↦ 2 * z) (ball 0 1) (ball 0 2) := by
    refine ⟨⟨isOpen_ball, isOpen_ball⟩, ⟨isBounded_ball, isBounded_ball⟩,
      ⟨(convex_ball 0 1).isSimplyConnected (nonempty_ball.mpr (by norm_num)),
        (convex_ball 0 2).isSimplyConnected (nonempty_ball.mpr (by norm_num))⟩,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)),
      ((differentiable_const (2 : ℂ)).mul differentiable_id).differentiableOn, ?_, ?_⟩
    · ext w
      refine ⟨?_, fun hw ↦ ⟨w / 2, ?_, by ring⟩⟩
      · rintro ⟨z, hz, rfl⟩
        simp only [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat] at hz ⊢; linarith
      · simp only [mem_ball_zero_iff, norm_div, Complex.norm_ofNat] at hw ⊢; linarith
    · intro K hK hKU
      refine isCompact_inter_preimage_of_mapsTo_frontier isOpen_ball isBounded_ball
        (continuous_const.mul continuous_id).continuousOn (fun z hz ↦ ?_) hK hKU
      simp only [mem_compl_iff, mem_ball_zero_iff, norm_mul, Complex.norm_ofNat,
        norm_eq_of_mem_frontier_ball hz, not_lt]
      norm_num
  refine ⟨le_rfl, hpl, critPts_two_mul ▸ Set.finite_empty, fun w hw ↦ ?_⟩
  rw [critPts_two_mul, Set.image_empty, Set.sdiff_empty] at hw
  have hfib : ball (0 : ℂ) 1 ∩ (fun z : ℂ ↦ 2 * z) ⁻¹' {w} = {w / 2} := by
    ext z
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨_, h2z⟩ ↦ by linear_combination h2z / 2, ?_⟩
    rintro rfl
    refine ⟨?_, by ring⟩
    simp only [mem_ball_zero_iff, norm_div, Complex.norm_ofNat] at hw ⊢; linarith
  rw [hfib, Set.ncard_singleton]

/-- The linear dilation $z \mapsto 2z$ from $B(0, 1)$ to $B(0, 2)$ is not a degree-$2$
polynomial-like map. -/
theorem not_isPolynomialLikeDeg_two_dilation :
    ¬ IsPolynomialLikeDeg 2 (fun z : ℂ ↦ 2 * z) (ball 0 1) (ball 0 2) := by
  intro h2
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 \ (fun z : ℂ ↦ 2 * z) ''
      {z ∈ ball (0 : ℂ) 1 | deriv (fun w : ℂ ↦ 2 * w) z = 0} := by
    rw [critPts_two_mul, Set.image_empty, Set.sdiff_empty]; simp
  have hc1 := isPolynomialLikeDeg_one_dilation.ncard_fiber_eq h0
  have hc2 := h2.ncard_fiber_eq h0
  omega

end PolynomialLikeDeg

/-! ### Renormalization, Primitivity, Tower Composition, and Conjugacy -/

section Renormalization

/-- A map $f \colon \mathbb{C} \to \mathbb{C}$ is **$p$-renormalizable** on $(U', U)$ if $p \ge 1$,
$f^{[p]} \colon U' \to U$ is polynomial-like, and its little filled Julia set $K(f^{[p]}, U')$ is
connected. -/
def IsRenormalizableAt (f : ℂ → ℂ) (p : ℕ) (U' U : Set ℂ) : Prop :=
  1 ≤ p ∧ IsPolynomialLike (f^[p]) U' U ∧ IsConnected (filledJuliaSetOn (f^[p]) U')

/-- Definitional unfolding of `Dynamics.IsRenormalizableAt`. -/
theorem isRenormalizableAt_def (f : ℂ → ℂ) (p : ℕ) (U' U : Set ℂ) :
    IsRenormalizableAt f p U' U ↔
      1 ≤ p ∧ IsPolynomialLike (f^[p]) U' U ∧ IsConnected (filledJuliaSetOn (f^[p]) U') :=
  Iff.rfl

/-- Characterization of `Dynamics.IsRenormalizableAt`. -/
theorem isRenormalizableAt_iff {f : ℂ → ℂ} {p : ℕ} {U' U : Set ℂ} :
    IsRenormalizableAt f p U' U ↔
      1 ≤ p ∧ IsPolynomialLike (f^[p]) U' U ∧ IsConnected (filledJuliaSetOn (f^[p]) U') :=
  Iff.rfl

/-- A map $f$ is **primitively $p$-renormalizable** on $(U', U)$ if it is $p$-renormalizable and
the $p$ translates $f^{[i]}(K(f^{[p]}, U'))$ ($0 \le i < p$) of the little filled Julia set are
pairwise disjoint. -/
def IsPrimitiveRenormalizableAt (f : ℂ → ℂ) (p : ℕ) (U' U : Set ℂ) : Prop :=
  IsRenormalizableAt f p U' U ∧
    Pairwise fun (i j : Fin p) ↦
      Disjoint (f^[i.1] '' filledJuliaSetOn (f^[p]) U')
        (f^[j.1] '' filledJuliaSetOn (f^[p]) U')

/-- Definitional unfolding of `Dynamics.IsPrimitiveRenormalizableAt`. -/
theorem isPrimitiveRenormalizableAt_def (f : ℂ → ℂ) (p : ℕ) (U' U : Set ℂ) :
    IsPrimitiveRenormalizableAt f p U' U ↔
      IsRenormalizableAt f p U' U ∧
        Pairwise fun (i j : Fin p) ↦
          Disjoint (f^[i.1] '' filledJuliaSetOn (f^[p]) U')
            (f^[j.1] '' filledJuliaSetOn (f^[p]) U') :=
  Iff.rfl

/-- Characterization of `Dynamics.IsPrimitiveRenormalizableAt`. -/
theorem isPrimitiveRenormalizableAt_iff {f : ℂ → ℂ} {p : ℕ} {U' U : Set ℂ} :
    IsPrimitiveRenormalizableAt f p U' U ↔
      IsRenormalizableAt f p U' U ∧
        Pairwise fun (i j : Fin p) ↦
          Disjoint (f^[i.1] '' filledJuliaSetOn (f^[p]) U')
            (f^[j.1] '' filledJuliaSetOn (f^[p]) U') :=
  Iff.rfl

/-- The period of a renormalization is at least $1$. -/
theorem IsRenormalizableAt.one_le {f : ℂ → ℂ} {p : ℕ} {U' U : Set ℂ}
    (h : IsRenormalizableAt f p U' U) : 1 ≤ p := h.1

/-- Underlying polynomial-like structure of the $p$-th iterate. -/
theorem IsRenormalizableAt.isPolynomialLike {f : ℂ → ℂ} {p : ℕ} {U' U : Set ℂ}
    (h : IsRenormalizableAt f p U' U) : IsPolynomialLike (f^[p]) U' U := h.2.1

/-- The little filled Julia set of a renormalizable map is connected. -/
theorem IsRenormalizableAt.isConnected_filledJuliaSetOn {f : ℂ → ℂ} {p : ℕ} {U' U : Set ℂ}
    (h : IsRenormalizableAt f p U' U) : IsConnected (filledJuliaSetOn (f^[p]) U') := h.2.2

/-- **Tower / composition of renormalizations**: if $f$ is $p$-renormalizable on $(U', U)$ and
$f^{[p]}$ is $q$-renormalizable on $(V', V)$, then $f$ is $(p \cdot q)$-renormalizable on
$(V', V)$. -/
theorem IsRenormalizableAt.comp {f : ℂ → ℂ} {p q : ℕ} {U' U V' V : Set ℂ}
    (hp : IsRenormalizableAt f p U' U) (hq : IsRenormalizableAt (f^[p]) q V' V) :
    IsRenormalizableAt f (p * q) V' V := by
  have hmul : (f^[p])^[q] = f^[p * q] := by rw [← Function.iterate_mul, mul_comm]
  refine ⟨Nat.mul_pos hp.one_le hq.one_le, ?_, ?_⟩
  · simpa only [hmul] using hq.isPolynomialLike
  · simpa only [hmul] using hq.isConnected_filledJuliaSetOn

/-- Nesting of little filled Julia sets in a renormalization tower: if the first $q$ iterates of
$f^{[p]}$ map $V'$ into $U'$, then $K(f^{[p \cdot q]}, V') \subseteq K(f^{[p]}, U')$. -/
theorem filledJuliaSetOn_iterate_mul_subset {f : ℂ → ℂ} {p q : ℕ} {U' V' : Set ℂ}
    (hq : 1 ≤ q) (hmap : ∀ r < q, MapsTo ((f^[p])^[r]) V' U') :
    filledJuliaSetOn (f^[p * q]) V' ⊆ filledJuliaSetOn (f^[p]) U' := by
  intro z hz n
  have hmul : (f^[p])^[q] = f^[p * q] := by rw [← Function.iterate_mul, mul_comm]
  have hstep : (f^[p])^[n] z = (f^[p])^[n % q] ((f^[p * q])^[n / q] z) := by
    calc
      (f^[p])^[n] z = (f^[p])^[n % q + q * (n / q)] z := by rw [add_comm, Nat.div_add_mod]
      _ = (f^[p])^[n % q] ((f^[p])^[q * (n / q)] z) := Function.iterate_add_apply _ _ _ _
      _ = (f^[p])^[n % q] (((f^[p])^[q])^[n / q] z) := by rw [Function.iterate_mul]
      _ = (f^[p])^[n % q] ((f^[p * q])^[n / q] z) := by rw [hmul]
  rw [hstep]
  exact hmap (n % q) (Nat.mod_lt n hq) (hz (n / q))

/-- Every $1$-renormalizable map is trivially primitively $1$-renormalizable. -/
theorem IsPrimitiveRenormalizableAt.period_one {f : ℂ → ℂ} {U' U : Set ℂ}
    (h : IsRenormalizableAt f 1 U' U) : IsPrimitiveRenormalizableAt f 1 U' U :=
  ⟨h, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- **Conjugacy invariance of `filledJuliaSetOn`**: under a global homeomorphism $\varphi$, the
non-escaping set of $\varphi \circ f \circ \varphi^{-1}$ on $\varphi(U')$ is
$\varphi(K(f, U'))$. -/
theorem filledJuliaSetOn_conj (φ : ℂ ≃ₜ ℂ) (f : ℂ → ℂ) (U' : Set ℂ) :
    filledJuliaSetOn (fun w ↦ φ (f (φ.symm w))) (φ '' U') = φ '' filledJuliaSetOn f U' := by
  have hsem : Function.Semiconj φ f (fun w ↦ φ (f (φ.symm w))) := fun z ↦ by simp
  ext w
  refine ⟨fun hw ↦ ⟨φ.symm w, fun k ↦ ?_, φ.apply_symm_apply w⟩, ?_⟩
  · have hiter : (fun u ↦ φ (f (φ.symm u)))^[k] w = φ (f^[k] (φ.symm w)) := by
      simpa [φ.apply_symm_apply] using (hsem.iterate_right k (φ.symm w)).symm
    rcases hiter ▸ hw k with ⟨x, hxU', hxeq⟩
    exact φ.injective hxeq ▸ hxU'
  · rintro ⟨z, hz, rfl⟩ k
    rw [(hsem.iterate_right k z).symm]
    exact mem_image_of_mem φ (hz k)

/-- **Biholomorphic conjugacy invariance of `IsPolynomialLike`**: conjugating a polynomial-like
map $f \colon U' \to U$ by a homeomorphism $\varphi \colon \mathbb{C} \simeq_t \mathbb{C}$ that is
biholomorphic on $U$ yields a polynomial-like map on $(\varphi(U'), \varphi(U))$. -/
theorem IsPolynomialLike.conj_biholomorph {f : ℂ → ℂ} {U' U : Set ℂ}
    (hf : IsPolynomialLike f U' U) (φ : ℂ ≃ₜ ℂ)
    (hφ : DifferentiableOn ℂ φ U) (hφ_inv : DifferentiableOn ℂ φ.symm (φ '' U')) :
    IsPolynomialLike (fun w ↦ φ (f (φ.symm w))) (φ '' U') (φ '' U) := by
  have hbdd : ∀ S : Set ℂ, Bornology.IsBounded S → Bornology.IsBounded (φ '' S) := fun S hS ↦
    (hS.isCompact_closure.image φ.continuous).isBounded.subset (image_mono subset_closure)
  refine ⟨⟨φ.isOpenMap U' hf.isOpen_domain, φ.isOpenMap U hf.isOpen_codomain⟩,
    ⟨hbdd U' hf.isBounded_domain, hbdd U hf.isBounded_codomain⟩,
    ⟨φ.isSimplyConnected_image.mpr hf.isSimplyConnected_domain,
      φ.isSimplyConnected_image.mpr hf.isSimplyConnected_codomain⟩,
    by rw [← φ.image_closure]; exact image_mono hf.closure_subset, ?_, ?_, ?_⟩
  · have hmaps_inv : MapsTo φ.symm (φ '' U') U' := by rintro _ ⟨z, hz, rfl⟩; simpa using hz
    exact hφ.comp (hf.differentiableOn.comp hφ_inv hmaps_inv) fun _ hw ↦ hf.mapsTo (hmaps_inv hw)
  · ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, hzU', rfl⟩, rfl⟩
      dsimp only; rw [φ.symm_apply_apply]; exact mem_image_of_mem φ (hf.mapsTo hzU')
    · rintro ⟨y, hyU, rfl⟩
      rw [← hf.image_eq] at hyU
      rcases hyU with ⟨z, hzU', rfl⟩
      exact ⟨φ z, mem_image_of_mem φ hzU', by simp⟩
  · intro K hK hKU
    have hK'U : φ.symm '' K ⊆ U := by
      rintro _ ⟨y, hyK, rfl⟩; rcases hKU hyK with ⟨u, huU, rfl⟩; simpa using huU
    convert (hf.isCompact_inter_preimage (hK.image φ.symm.continuous) hK'U).image φ.continuous
      using 1
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, hzU', rfl⟩, hfw⟩
      exact ⟨z, ⟨hzU', φ (f (φ.symm (φ z))), hfw, by simp⟩, rfl⟩
    · rintro ⟨z, ⟨hzU', y, hyK, hy⟩, rfl⟩
      refine ⟨mem_image_of_mem φ hzU', ?_⟩
      have hfy : φ (f z) = y := by rw [← hy, φ.apply_symm_apply]
      simpa [hfy] using hyK

/-- **Biholomorphic conjugacy invariance of `IsRenormalizableAt`**. -/
theorem IsRenormalizableAt.conj_biholomorph {f : ℂ → ℂ} {p : ℕ} {U' U : Set ℂ}
    (hf : IsRenormalizableAt f p U' U) (φ : ℂ ≃ₜ ℂ)
    (hφ : DifferentiableOn ℂ φ U) (hφ_inv : DifferentiableOn ℂ φ.symm (φ '' U')) :
    IsRenormalizableAt (fun w ↦ φ (f (φ.symm w))) p (φ '' U') (φ '' U) := by
  have hsem : Function.Semiconj φ f (fun w ↦ φ (f (φ.symm w))) := fun z ↦ by simp
  have hiter : (fun w ↦ φ (f (φ.symm w)))^[p] = fun w ↦ φ (f^[p] (φ.symm w)) := by
    funext w; simpa [φ.apply_symm_apply] using (hsem.iterate_right p (φ.symm w)).symm
  refine ⟨hf.one_le, ?_, ?_⟩
  · rw [hiter]; exact hf.isPolynomialLike.conj_biholomorph φ hφ hφ_inv
  · rw [hiter, filledJuliaSetOn_conj]
    exact hf.isConnected_filledJuliaSetOn.image φ φ.continuous.continuousOn

/-- The squaring map $z \mapsto z^2$ is primitively $1$-renormalizable on $(B(0, 2), B(0, 4))$. -/
theorem isPrimitiveRenormalizableAt_sq_period_one :
    IsPrimitiveRenormalizableAt (fun z : ℂ ↦ z ^ 2) 1 (ball 0 2) (ball 0 4) := by
  refine IsPrimitiveRenormalizableAt.period_one ⟨le_rfl, ?_, ?_⟩
  · have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    simpa [Function.iterate_one, h4] using (isPolynomialLikeDeg_pow_ball 2 le_rfl).isPolynomialLike
  · rw [Function.iterate_one, filledJuliaSetOn_pow_ball le_rfl]
    exact (convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.mpr zero_le_one)

/-- The squaring map $z \mapsto z^2$ is $2$-renormalizable on $(B(0, 2), B(0, 16))$,
but not primitively $2$-renormalizable because $0$ is fixed. -/
theorem isRenormalizableAt_not_primitive_sq_period_two :
    IsRenormalizableAt (fun z : ℂ ↦ z ^ 2) 2 (ball 0 2) (ball 0 16) ∧
      ¬ IsPrimitiveRenormalizableAt (fun z : ℂ ↦ z ^ 2) 2 (ball 0 2) (ball 0 16) := by
  have hiter : (fun z : ℂ ↦ z ^ 2)^[2] = fun z : ℂ ↦ z ^ 4 := by
    funext z; simp [Function.iterate_succ_apply, pow_succ]; ring
  have hK : filledJuliaSetOn ((fun z : ℂ ↦ z ^ 2)^[2]) (ball 0 2) = closedBall 0 1 :=
    hiter ▸ filledJuliaSetOn_pow_ball (by norm_num)
  refine ⟨⟨by norm_num, ?_, hK ▸ (convex_closedBall (0 : ℂ) 1).isConnected
    (nonempty_closedBall.mpr zero_le_one)⟩, fun hprim ↦ ?_⟩
  · rw [hiter]
    simpa [show (2 : ℝ) ^ 4 = 16 by norm_num] using
      (isPolynomialLikeDeg_pow_ball 4 (by norm_num)).isPolynomialLike
  · have hdisj := hprim.2 (i := ⟨0, by norm_num⟩) (j := ⟨1, by norm_num⟩) (by decide)
    rw [hK] at hdisj
    have h0K : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    exact Set.disjoint_left.mp hdisj ⟨0, h0K, rfl⟩ ⟨0, h0K, by simp⟩

end Renormalization

/-! ### Yoccoz Puzzle Graphs, Puzzle Pieces, Nesting, and Markov Property -/

section YoccozPuzzle

/-- A **Yoccoz puzzle graph** $(U_0, \Gamma_0)$ for a continuous map $f \colon \mathbb{C} \to
\mathbb{C}$: an open domain $U_0$ and a closed, forward-invariant graph $\Gamma_0$ containing
$\partial U_0$. -/
def IsYoccozPuzzleGraph (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) : Prop :=
  IsOpen U₀ ∧ IsClosed Γ₀ ∧ Continuous f ∧ MapsTo f Γ₀ Γ₀ ∧ frontier U₀ ⊆ Γ₀

/-- Definitional unfolding of `Dynamics.IsYoccozPuzzleGraph`. -/
theorem isYoccozPuzzleGraph_def (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) :
    IsYoccozPuzzleGraph f U₀ Γ₀ ↔
      IsOpen U₀ ∧ IsClosed Γ₀ ∧ Continuous f ∧ MapsTo f Γ₀ Γ₀ ∧ frontier U₀ ⊆ Γ₀ := Iff.rfl

/-- Characterization of `Dynamics.IsYoccozPuzzleGraph`. -/
theorem isYoccozPuzzleGraph_iff {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ} :
    IsYoccozPuzzleGraph f U₀ Γ₀ ↔
      IsOpen U₀ ∧ IsClosed Γ₀ ∧ Continuous f ∧ MapsTo f Γ₀ Γ₀ ∧ frontier U₀ ⊆ Γ₀ := Iff.rfl

/-- The depth-$n$ Yoccoz puzzle graph $\Gamma_n = f^{-n}(\Gamma_0)$. -/
def yoccozPuzzleGraph (f : ℂ → ℂ) (Γ₀ : Set ℂ) (n : ℕ) : Set ℂ :=
  (f^[n]) ⁻¹' Γ₀

/-- Definitional unfolding of `Dynamics.yoccozPuzzleGraph`. -/
theorem yoccozPuzzleGraph_def (f : ℂ → ℂ) (Γ₀ : Set ℂ) (n : ℕ) :
    yoccozPuzzleGraph f Γ₀ n = (f^[n]) ⁻¹' Γ₀ := by rfl

/-- Membership characterization for `Dynamics.yoccozPuzzleGraph`. -/
@[simp, grind =]
theorem mem_yoccozPuzzleGraph_iff {f : ℂ → ℂ} {Γ₀ : Set ℂ} {n : ℕ} {z : ℂ} :
    z ∈ yoccozPuzzleGraph f Γ₀ n ↔ f^[n] z ∈ Γ₀ := by rfl

/-- The depth-$n$ Yoccoz puzzle domain $U_0 \setminus \Gamma_n$. -/
def yoccozPuzzleDomain (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) (n : ℕ) : Set ℂ :=
  U₀ \ yoccozPuzzleGraph f Γ₀ n

/-- Definitional unfolding of `Dynamics.yoccozPuzzleDomain`. -/
theorem yoccozPuzzleDomain_def (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) (n : ℕ) :
    yoccozPuzzleDomain f U₀ Γ₀ n = U₀ \ yoccozPuzzleGraph f Γ₀ n := by rfl

/-- Membership characterization for `Dynamics.yoccozPuzzleDomain`. -/
@[simp, grind =]
theorem mem_yoccozPuzzleDomain_iff {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ} {n : ℕ} {z : ℂ} :
    z ∈ yoccozPuzzleDomain f U₀ Γ₀ n ↔ z ∈ U₀ ∧ f^[n] z ∉ Γ₀ := by rfl

/-- The depth-$n$ Yoccoz puzzle piece $P_n(z)$ containing $z$: the connected component of $z$ in
$U_0 \setminus \Gamma_n$. -/
noncomputable def yoccozPuzzlePiece (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) (n : ℕ) (z : ℂ) : Set ℂ :=
  connectedComponentIn (yoccozPuzzleDomain f U₀ Γ₀ n) z

/-- Definitional unfolding of `Dynamics.yoccozPuzzlePiece`. -/
theorem yoccozPuzzlePiece_def (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) (n : ℕ) (z : ℂ) :
    yoccozPuzzlePiece f U₀ Γ₀ n z = connectedComponentIn (yoccozPuzzleDomain f U₀ Γ₀ n) z := by
  rfl

/-- The Yoccoz puzzle impression $\mathrm{Imp}(z) = \bigcap_{n \in \mathbb{N}} \overline{P_n(z)}$
of a point $z$. -/
noncomputable def yoccozPuzzleImpression (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) (z : ℂ) : Set ℂ :=
  ⋂ n : ℕ, closure (yoccozPuzzlePiece f U₀ Γ₀ n z)

/-- Definitional unfolding of `Dynamics.yoccozPuzzleImpression`. -/
theorem yoccozPuzzleImpression_def (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) (z : ℂ) :
    yoccozPuzzleImpression f U₀ Γ₀ z = ⋂ n : ℕ, closure (yoccozPuzzlePiece f U₀ Γ₀ n z) := by
  rfl

/-- Membership characterization for `Dynamics.yoccozPuzzleImpression`. -/
@[simp, grind =]
theorem mem_yoccozPuzzleImpression_iff {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ} {z w : ℂ} :
    w ∈ yoccozPuzzleImpression f U₀ Γ₀ z ↔
      ∀ n : ℕ, w ∈ closure (yoccozPuzzlePiece f U₀ Γ₀ n z) := by
  rw [yoccozPuzzleImpression_def]
  exact Set.mem_iInter

/-- **Monotonicity of Yoccoz puzzle graphs**: forward invariance $f(\Gamma_0) \subseteq \Gamma_0$
implies $\Gamma_n \subseteq \Gamma_{n+1}$. -/
theorem yoccozPuzzleGraph_mono {f : ℂ → ℂ} {Γ₀ : Set ℂ} (hmap : MapsTo f Γ₀ Γ₀) (n : ℕ) :
    yoccozPuzzleGraph f Γ₀ n ⊆ yoccozPuzzleGraph f Γ₀ (n + 1) := fun _ hz ↦ by
  simp only [mem_yoccozPuzzleGraph_iff, Function.iterate_succ_apply'] at hz ⊢
  exact hmap hz

/-- Monotonicity of depth-$n$ Yoccoz puzzle graphs in the depth parameter $n$. -/
theorem monotone_yoccozPuzzleGraph {f : ℂ → ℂ} {Γ₀ : Set ℂ} (hmap : MapsTo f Γ₀ Γ₀) :
    Monotone (yoccozPuzzleGraph f Γ₀) :=
  monotone_nat_of_le_succ (yoccozPuzzleGraph_mono hmap)

/-- Every depth-$n$ Yoccoz puzzle domain $U_0 \setminus \Gamma_n$ is open. -/
theorem isOpen_yoccozPuzzleDomain {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ}
    (h : IsYoccozPuzzleGraph f U₀ Γ₀) (n : ℕ) :
    IsOpen (yoccozPuzzleDomain f U₀ Γ₀ n) :=
  h.1.sdiff (h.2.1.preimage (h.2.2.1.iterate n))

/-- Every depth-$n$ Yoccoz puzzle piece $P_n(z)$ is open. -/
theorem isOpen_yoccozPuzzlePiece {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ}
    (h : IsYoccozPuzzleGraph f U₀ Γ₀) (n : ℕ) (z : ℂ) :
    IsOpen (yoccozPuzzlePiece f U₀ Γ₀ n z) :=
  (isOpen_yoccozPuzzleDomain h n).connectedComponentIn

/-- **Nesting of Yoccoz puzzle pieces**: $P_{n+1}(z) \subseteq P_n(z)$. -/
theorem yoccozPuzzlePiece_anti {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ} (hmap : MapsTo f Γ₀ Γ₀)
    (n : ℕ) (z : ℂ) :
    yoccozPuzzlePiece f U₀ Γ₀ (n + 1) z ⊆ yoccozPuzzlePiece f U₀ Γ₀ n z :=
  connectedComponentIn_mono z (Set.sdiff_subset_sdiff_right (yoccozPuzzleGraph_mono hmap n))

/-- Antitonicity of depth-$n$ Yoccoz puzzle pieces in the depth parameter $n$. -/
theorem antitone_yoccozPuzzlePiece {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ} (hmap : MapsTo f Γ₀ Γ₀) (z : ℂ) :
    Antitone (fun n ↦ yoccozPuzzlePiece f U₀ Γ₀ n z) :=
  antitone_nat_of_succ_le (fun n ↦ yoccozPuzzlePiece_anti hmap n z)

/-- **Partition property of depth-$n$ puzzle pieces**: any two depth-$n$ puzzle pieces are either
equal or disjoint. -/
theorem yoccozPuzzlePiece_eq_or_disjoint (f : ℂ → ℂ) (U₀ Γ₀ : Set ℂ) (n : ℕ) (z₁ z₂ : ℂ) :
    yoccozPuzzlePiece f U₀ Γ₀ n z₁ = yoccozPuzzlePiece f U₀ Γ₀ n z₂ ∨
      Disjoint (yoccozPuzzlePiece f U₀ Γ₀ n z₁) (yoccozPuzzlePiece f U₀ Γ₀ n z₂) := by
  by_cases hdisj : Disjoint (yoccozPuzzlePiece f U₀ Γ₀ n z₁) (yoccozPuzzlePiece f U₀ Γ₀ n z₂)
  · exact Or.inr hdisj
  · obtain ⟨w, hw₁, hw₂⟩ := Set.not_disjoint_iff.mp hdisj
    exact Or.inl ((connectedComponentIn_eq hw₁).trans (connectedComponentIn_eq hw₂).symm)

/-- **Markov mapping property**: for a Yoccoz puzzle graph $(U_0, \Gamma_0)$, if $z$ lies in the
depth-$(n+1)$ puzzle domain and $f(z) \in U_0$, then $f(P_{n+1}(z)) \subseteq P_n(f(z))$. -/
theorem mapsTo_yoccozPuzzlePiece_succ {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ}
    (h : IsYoccozPuzzleGraph f U₀ Γ₀) {n : ℕ} {z : ℂ}
    (hz : z ∈ yoccozPuzzleDomain f U₀ Γ₀ (n + 1)) (hfz : f z ∈ U₀) :
    f '' yoccozPuzzlePiece f U₀ Γ₀ (n + 1) z ⊆ yoccozPuzzlePiece f U₀ Γ₀ n (f z) := by
  have hP_conn : IsPreconnected (f '' yoccozPuzzlePiece f U₀ Γ₀ (n + 1) z) :=
    isPreconnected_connectedComponentIn.image f h.2.2.1.continuousOn
  have hnot_graph : ∀ w ∈ yoccozPuzzlePiece f U₀ Γ₀ (n + 1) z,
      f w ∉ yoccozPuzzleGraph f Γ₀ n := fun w hw ↦ by
    have hw_dom := connectedComponentIn_subset _ _ hw
    simpa [mem_yoccozPuzzleDomain_iff, mem_yoccozPuzzleGraph_iff, Function.iterate_succ_apply]
      using hw_dom.2
  have himg_U₀ : f '' yoccozPuzzlePiece f U₀ Γ₀ (n + 1) z ⊆ U₀ := by
    have hsub : f '' yoccozPuzzlePiece f U₀ Γ₀ (n + 1) z ⊆ U₀ ∪ (closure U₀)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      by_cases hcl : f w ∈ closure U₀
      · left; by_contra hnot
        exact hnot_graph w hw (monotone_yoccozPuzzleGraph h.2.2.2.1 (Nat.zero_le n)
          (h.2.2.2.2 ⟨hcl, by rwa [h.1.interior_eq]⟩))
      · exact Or.inr hcl
    have hdisj : Disjoint U₀ (closure U₀)ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr subset_closure
    exact hP_conn.subset_left_of_subset_union h.1 isClosed_closure.isOpen_compl
      (hdisj.mono_left (by simp) |>.mono_right (by simp)) hsub
      ⟨f z, mem_image_of_mem f (mem_connectedComponentIn hz), hfz⟩
  refine hP_conn.subset_connectedComponentIn
    (mem_image_of_mem f (mem_connectedComponentIn hz)) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨himg_U₀ (mem_image_of_mem f hw), hnot_graph w hw⟩

/-- **Compactness of Yoccoz puzzle impressions**: if $P_0(z)$ is bounded, then
$\mathrm{Imp}(z) = \bigcap_n \overline{P_n(z)}$ is compact. -/
theorem isCompact_yoccozPuzzleImpression {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ} {z : ℂ}
    (hbdd : Bornology.IsBounded (yoccozPuzzlePiece f U₀ Γ₀ 0 z)) :
    IsCompact (yoccozPuzzleImpression f U₀ Γ₀ z) :=
  hbdd.isCompact_closure.of_isClosed_subset (isClosed_iInter fun _ ↦ isClosed_closure)
    (Set.iInter_subset _ 0)

/-- **Connectedness of Yoccoz puzzle impressions**: if $f(\Gamma_0) \subseteq \Gamma_0$, $P_0(z)$
is bounded, and $z$ never hits $\Gamma_n$, then $\mathrm{Imp}(z)$ is connected (and in particular
nonempty, containing $z$). -/
theorem isConnected_yoccozPuzzleImpression {f : ℂ → ℂ} {U₀ Γ₀ : Set ℂ} {z : ℂ}
    (hmap : MapsTo f Γ₀ Γ₀) (hbdd : Bornology.IsBounded (yoccozPuzzlePiece f U₀ Γ₀ 0 z))
    (hz : ∀ n : ℕ, z ∈ yoccozPuzzleDomain f U₀ Γ₀ n) :
    IsConnected (yoccozPuzzleImpression f U₀ Γ₀ z) := by
  let K : ℕ → Set ℂ := fun n ↦ closure (yoccozPuzzlePiece f U₀ Γ₀ n z)
  have hanti : Antitone K := fun _ _ hmn ↦ closure_mono (antitone_yoccozPuzzlePiece hmap z hmn)
  exact TauCeti.isConnected_iInter_of_directed
    (fun m n ↦ ⟨max m n, hanti (le_max_left m n), hanti (le_max_right m n)⟩)
    (fun n ↦ ⟨z, subset_closure (mem_connectedComponentIn (hz n))⟩)
    (fun n ↦ hbdd.isCompact_closure.of_isClosed_subset isClosed_closure (hanti (Nat.zero_le n)))
    (fun _ ↦ isPreconnected_connectedComponentIn.closure)

end YoccozPuzzle

/-! ### Fatou Horn Maps and Parabolic Renormalization -/

section ParabolicRenormalization

/-- The canonical exponential cylinder projection $E(w) = e^{2\pi i w}$ from
$\mathbb{C}/\mathbb{Z}$ to $\mathbb{C}^\times$. -/
noncomputable def fatouCylProj (w : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * w)

/-- Definitional unfolding of `Dynamics.fatouCylProj`. -/
theorem fatouCylProj_def :
    fatouCylProj = fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w) := by rfl

/-- Pointwise evaluation formula for `Dynamics.fatouCylProj`. -/
theorem fatouCylProj_apply (w : ℂ) :
    fatouCylProj w = Complex.exp (2 * Real.pi * Complex.I * w) := by rfl

/-- `fatouCylProj` never vanishes. -/
@[simp]
theorem fatouCylProj_ne_zero (w : ℂ) : fatouCylProj w ≠ 0 :=
  Complex.exp_ne_zero _

/-- Zero does not lie in the image of `fatouCylProj`. -/
theorem zero_notMem_image_fatouCylProj (V : Set ℂ) : (0 : ℂ) ∉ fatouCylProj '' V := by
  rintro ⟨w, _, hw⟩
  exact fatouCylProj_ne_zero w hw

/-- Value of `fatouCylProj` at $0$. -/
@[simp]
theorem fatouCylProj_zero : fatouCylProj 0 = 1 := by
  simp [fatouCylProj_apply]

/-- Additivity homomorphism property of `fatouCylProj`. -/
theorem fatouCylProj_add (w₁ w₂ : ℂ) :
    fatouCylProj (w₁ + w₂) = fatouCylProj w₁ * fatouCylProj w₂ := by
  simp only [fatouCylProj_apply, mul_add, Complex.exp_add]

/-- $\mathbb{Z}$-periodicity of `fatouCylProj`: $E(w + n) = E(w)$ for every $n \in \mathbb{Z}$. -/
@[simp]
theorem fatouCylProj_add_int (w : ℂ) (n : ℤ) : fatouCylProj (w + n) = fatouCylProj w := by
  rw [fatouCylProj_add, fatouCylProj_apply (n : ℂ)]
  have hmul : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hmul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact fiber characterization for `fatouCylProj`: $E(w_1) = E(w_2)$ iff $w_1 = w_2 + n$ for
some $n \in \mathbb{Z}$. -/
theorem fatouCylProj_eq_iff {w₁ w₂ : ℂ} :
    fatouCylProj w₁ = fatouCylProj w₂ ↔ ∃ n : ℤ, w₁ = w₂ + n := by
  rw [fatouCylProj_apply, fatouCylProj_apply, Complex.exp_eq_exp_iff_exists_int]
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, mul_left_cancel₀ hpiI (by linear_combination hn)⟩, ?_⟩
  rintro ⟨n, rfl⟩
  exact ⟨n, by ring⟩

/-- Modulus of the exponential cylinder projection: $\|E(w)\| = e^{-2\pi \mathrm{Im}(w)}$. -/
theorem norm_fatouCylProj (w : ℂ) :
    ‖fatouCylProj w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [fatouCylProj_apply, Complex.norm_exp]
  congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- Derivative of `fatouCylProj`. -/
theorem hasDerivAt_fatouCylProj (w : ℂ) :
    HasDerivAt fatouCylProj (2 * Real.pi * Complex.I * fatouCylProj w) w := by
  have h1 : HasDerivAt (fun z : ℂ ↦ 2 * Real.pi * Complex.I * z) (2 * Real.pi * Complex.I) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * Real.pi * Complex.I : ℂ)
  simpa [fatouCylProj_def, mul_comm] using h1.cexp

/-- `fatouCylProj` is entire. -/
theorem differentiable_fatouCylProj : Differentiable ℂ fatouCylProj :=
  fun w ↦ (hasDerivAt_fatouCylProj w).differentiableAt

/-- A map $H \colon \mathbb{C} \to \mathbb{C}$ is **translation-equivariant** on $V$ if $V$ is
invariant under $w \mapsto w \pm 1$ and $H(w + 1) = H(w) + 1$ for all $w \in V$. -/
def IsTranslationEquivariantOn (H : ℂ → ℂ) (V : Set ℂ) : Prop :=
  (∀ w ∈ V, w + 1 ∈ V ∧ w - 1 ∈ V) ∧ ∀ w ∈ V, H (w + 1) = H w + 1

/-- Definitional unfolding of `Dynamics.IsTranslationEquivariantOn`. -/
theorem isTranslationEquivariantOn_def (H : ℂ → ℂ) (V : Set ℂ) :
    IsTranslationEquivariantOn H V ↔
      (∀ w ∈ V, w + 1 ∈ V ∧ w - 1 ∈ V) ∧ ∀ w ∈ V, H (w + 1) = H w + 1 := Iff.rfl

/-- Characterization of `Dynamics.IsTranslationEquivariantOn`. -/
theorem isTranslationEquivariantOn_iff {H : ℂ → ℂ} {V : Set ℂ} :
    IsTranslationEquivariantOn H V ↔
      (∀ w ∈ V, w + 1 ∈ V ∧ w - 1 ∈ V) ∧ ∀ w ∈ V, H (w + 1) = H w + 1 := Iff.rfl

/-- Integer shift invariance of the domain $V$ of a translation-equivariant map. -/
theorem IsTranslationEquivariantOn.add_int_mem {H : ℂ → ℂ} {V : Set ℂ}
    (hH : IsTranslationEquivariantOn H V) {w : ℂ} (hw : w ∈ V) (n : ℤ) : w + n ∈ V := by
  induction n with
  | zero => simpa using hw
  | succ k ih =>
    have heq : w + ((k : ℤ) : ℂ) + 1 = w + (((k : ℤ) + 1 : ℤ) : ℂ) := by push_cast; ring
    exact heq ▸ (hH.1 (w + ((k : ℤ) : ℂ)) ih).1
  | pred k ih =>
    have heq : w + ((-(k : ℤ) : ℤ) : ℂ) - 1 = w + (((-(k : ℤ) - 1 : ℤ) : ℂ)) := by push_cast; ring
    exact heq ▸ (hH.1 (w + ((-(k : ℤ) : ℤ) : ℂ)) ih).2

/-- Integer shift equivariance of a translation-equivariant map: $H(w + n) = H(w) + n$. -/
theorem IsTranslationEquivariantOn.map_add_int {H : ℂ → ℂ} {V : Set ℂ}
    (hH : IsTranslationEquivariantOn H V) {w : ℂ} (hw : w ∈ V) (n : ℤ) :
    H (w + n) = H w + n := by
  have hsub1 : ∀ u ∈ V, H (u - 1) = H u - 1 := fun u hu ↦ by
    have h1 := hH.2 (u - 1) (hH.1 u hu).2; rw [sub_add_cancel] at h1; linear_combination -h1
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : w + (((k : ℤ) + 1 : ℤ) : ℂ) = (w + ((k : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [hstep, hH.2 _ (hH.add_int_mem hw (k : ℤ)), ih]; push_cast; ring
  | pred k ih =>
    have hstep : w + (((-(k : ℤ) - 1 : ℤ) : ℂ)) = (w + ((-(k : ℤ) : ℤ) : ℂ)) - 1 := by
      push_cast; ring
    rw [hstep, hsub1 _ (hH.add_int_mem hw (-(k : ℤ))), ih]; push_cast; ring

/-- A **Fatou horn map** $H$ associated to an attracting Abel–Fatou coordinate $\Phi_{\mathrm{att}}$
on $P_{\mathrm{att}}$ for $f$ and a repelling Abel–Fatou coordinate $\Phi_{\mathrm{rep}}$ on
$P_{\mathrm{rep}}$ for a local inverse $f_{\mathrm{inv}}$ via $k$ iterates of $f$. The sign
$\Phi_{\mathrm{rep}}(z) = -w$ aligns the backward-step normalization
$\Phi_{\mathrm{rep}}(f_{\mathrm{inv}}(z)) = \Phi_{\mathrm{rep}}(z) + 1$ with forward iteration
$z \mapsto f(z)$, so $w \mapsto w + 1$ satisfies $H(w + 1) = H(w) + 1$. -/
def IsHornMapOf (f f_inv Φ_att Φ_rep H : ℂ → ℂ) (k : ℕ) (P_att P_rep V : Set ℂ) : Prop :=
  IsAbelFatouCoordOn f Φ_att P_att ∧
    IsAbelFatouCoordOn f_inv Φ_rep P_rep ∧
    (∀ z ∈ P_rep, f (f_inv z) = z) ∧
    IsTranslationEquivariantOn H V ∧
    ∀ w ∈ V, ∃ z ∈ P_rep, Φ_rep z = -w ∧ f^[k] z ∈ P_att ∧ Φ_att (f^[k] z) = H w

/-- Definitional unfolding of `Dynamics.IsHornMapOf`. -/
theorem isHornMapOf_def (f f_inv Φ_att Φ_rep H : ℂ → ℂ) (k : ℕ) (P_att P_rep V : Set ℂ) :
    IsHornMapOf f f_inv Φ_att Φ_rep H k P_att P_rep V ↔
      IsAbelFatouCoordOn f Φ_att P_att ∧
        IsAbelFatouCoordOn f_inv Φ_rep P_rep ∧
        (∀ z ∈ P_rep, f (f_inv z) = z) ∧
        IsTranslationEquivariantOn H V ∧
        ∀ w ∈ V, ∃ z ∈ P_rep, Φ_rep z = -w ∧ f^[k] z ∈ P_att ∧ Φ_att (f^[k] z) = H w :=
  Iff.rfl

/-- Characterization of `Dynamics.IsHornMapOf`. -/
theorem isHornMapOf_iff {f f_inv Φ_att Φ_rep H : ℂ → ℂ} {k : ℕ} {P_att P_rep V : Set ℂ} :
    IsHornMapOf f f_inv Φ_att Φ_rep H k P_att P_rep V ↔
      IsAbelFatouCoordOn f Φ_att P_att ∧
        IsAbelFatouCoordOn f_inv Φ_rep P_rep ∧
        (∀ z ∈ P_rep, f (f_inv z) = z) ∧
        IsTranslationEquivariantOn H V ∧
        ∀ w ∈ V, ∃ z ∈ P_rep, Φ_rep z = -w ∧ f^[k] z ∈ P_att ∧ Φ_att (f^[k] z) = H w :=
  Iff.rfl

/-- Increasing the transition iterate $k$ by $m$ shifts a Fatou horn map by $+m$. -/
theorem IsHornMapOf.shift_iterate {f f_inv Φ_att Φ_rep H : ℂ → ℂ} {k : ℕ}
    {P_att P_rep V : Set ℂ}
    (h : IsHornMapOf f f_inv Φ_att Φ_rep H k P_att P_rep V) (m : ℕ) :
    IsHornMapOf f f_inv Φ_att Φ_rep (fun w ↦ H w + m) (k + m) P_att P_rep V := by
  refine ⟨h.1, h.2.1, h.2.2.1,
    ⟨h.2.2.2.1.1, fun w hw ↦ by dsimp only; rw [h.2.2.2.1.2 w hw]; ring⟩, fun w hw ↦ ?_⟩
  obtain ⟨z, hzP, hrep, hfk, hatt⟩ := h.2.2.2.2 w hw
  refine ⟨z, hzP, hrep, ?_, ?_⟩
  · rw [add_comm k m, Function.iterate_add_apply]; exact h.1.mapsTo.iterate m hfk
  · rw [add_comm k m, Function.iterate_add_apply, h.1.iterate_apply hfk m, hatt]

/-- A map $R \colon \mathbb{C} \to \mathbb{C}$ is a **parabolic renormalization** descending from a
translation-equivariant lifted horn map $H$ on $V$ if $R(E(w)) = E(H(w))$ for all $w \in V$ and
$R(0) = 0$. -/
def IsParabolicRenormalizationOf (H R : ℂ → ℂ) (V : Set ℂ) : Prop :=
  IsTranslationEquivariantOn H V ∧
    (∀ w ∈ V, R (fatouCylProj w) = fatouCylProj (H w)) ∧
    R 0 = 0

/-- Definitional unfolding of `Dynamics.IsParabolicRenormalizationOf`. -/
theorem isParabolicRenormalizationOf_def (H R : ℂ → ℂ) (V : Set ℂ) :
    IsParabolicRenormalizationOf H R V ↔
      IsTranslationEquivariantOn H V ∧
        (∀ w ∈ V, R (fatouCylProj w) = fatouCylProj (H w)) ∧
        R 0 = 0 := Iff.rfl

/-- Characterization of `Dynamics.IsParabolicRenormalizationOf`. -/
theorem isParabolicRenormalizationOf_iff {H R : ℂ → ℂ} {V : Set ℂ} :
    IsParabolicRenormalizationOf H R V ↔
      IsTranslationEquivariantOn H V ∧
        (∀ w ∈ V, R (fatouCylProj w) = fatouCylProj (H w)) ∧
        R 0 = 0 := Iff.rfl

/-- Realization of a Fatou horn map and parabolic renormalization by translation: for any shift
`τ : ℂ` and transition iterate `k : ℕ`, the translation $f(z) = z + 1$ with inverse
$f_{\mathrm{inv}}(z) = z - 1$, attracting coordinate $\Phi_{\mathrm{att}}(z) = z + \tau$ on
$\{z \mid \mathrm{Im}(z) > 0\}$, and repelling coordinate $\Phi_{\mathrm{rep}}(z) = -z$ on
$\{z \mid \mathrm{Im}(z) > 1\}$ realizes the horn map $H(w) = w + k + \tau$ on
$V = \{w \mid \mathrm{Im}(w) > 1\}$, which descends to the parabolic renormalization
$R(u) = e^{2\pi i \tau} u$ with $R'(0) = e^{2\pi i \tau}$. -/
theorem hornMap_translation_witness (τ : ℂ) (k : ℕ) :
    let f : ℂ → ℂ := fun z ↦ z + 1
    let f_inv : ℂ → ℂ := fun z ↦ z - 1
    let Φ_att : ℂ → ℂ := fun z ↦ z + τ
    let Φ_rep : ℂ → ℂ := fun z ↦ -z
    let P_att : Set ℂ := {z : ℂ | 0 < z.im}
    let P_rep : Set ℂ := {z : ℂ | 1 < z.im}
    let V : Set ℂ := {w : ℂ | 1 < w.im}
    let H : ℂ → ℂ := fun w ↦ w + k + τ
    let R : ℂ → ℂ := fun u ↦ fatouCylProj τ * u
    IsHornMapOf f f_inv Φ_att Φ_rep H k P_att P_rep V ∧
      IsParabolicRenormalizationOf H R V ∧
      HasDerivAt R (fatouCylProj τ) 0 ∧
      V.Nonempty := by
  dsimp only
  set f : ℂ → ℂ := fun z ↦ z + 1
  set f_inv : ℂ → ℂ := fun z ↦ z - 1
  set Φ_att : ℂ → ℂ := fun z ↦ z + τ
  set Φ_rep : ℂ → ℂ := fun z ↦ -z
  set P_att : Set ℂ := {z : ℂ | 0 < z.im}
  set P_rep : Set ℂ := {z : ℂ | 1 < z.im}
  set V : Set ℂ := {w : ℂ | 1 < w.im}
  set H : ℂ → ℂ := fun w ↦ w + k + τ
  set R : ℂ → ℂ := fun u ↦ fatouCylProj τ * u
  have hfk : ∀ n : ℕ, ∀ z : ℂ, f^[n] z = z + n := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih]
      dsimp only [f]
      push_cast; ring
  have hP_att_open : IsOpen P_att := isOpen_lt continuous_const Complex.continuous_im
  have hP_rep_open : IsOpen P_rep := isOpen_lt continuous_const Complex.continuous_im
  have hatt : IsAbelFatouCoordOn f Φ_att P_att :=
    ⟨hP_att_open, fun _ _ ↦ analyticAt_id.add analyticAt_const,
      fun _ _ _ _ h ↦ add_right_cancel h,
      fun z hz ↦ by simpa [P_att, f, mem_ofPred_eq] using hz,
      fun z _ ↦ by dsimp only [f, Φ_att]; ring⟩
  have hrep : IsAbelFatouCoordOn f_inv Φ_rep P_rep :=
    ⟨hP_rep_open, fun _ _ ↦ analyticAt_id.neg,
      fun _ _ _ _ h ↦ neg_inj.mp h,
      fun z hz ↦ by simpa [P_rep, f_inv, mem_ofPred_eq] using hz,
      fun z _ ↦ by dsimp only [f_inv, Φ_rep]; ring⟩
  have hequiv : IsTranslationEquivariantOn H V :=
    ⟨fun w hw ↦ ⟨by simpa [V, mem_ofPred_eq] using hw, by simpa [V, mem_ofPred_eq] using hw⟩,
      fun w _ ↦ by dsimp only [H]; ring⟩
  have hhorn : IsHornMapOf f f_inv Φ_att Φ_rep H k P_att P_rep V := by
    refine ⟨hatt, hrep, fun z _ ↦ by dsimp only [f, f_inv]; ring, hequiv, fun w hw ↦ ?_⟩
    refine ⟨w, hw, rfl, ?_, ?_⟩
    · rw [hfk k w]
      have hw1 : 1 < w.im := hw
      simpa [P_att, mem_ofPred_eq] using lt_trans zero_lt_one hw1
    · rw [hfk k w]
  have hrenorm : IsParabolicRenormalizationOf H R V := by
    refine ⟨hequiv, fun w _ ↦ ?_, by simp [R]⟩
    dsimp only [R, H]
    rw [show w + (k : ℂ) + τ = (w + τ) + ((k : ℤ) : ℂ) by push_cast; ring,
      fatouCylProj_add_int, fatouCylProj_add, mul_comm]
  have hderiv : HasDerivAt R (fatouCylProj τ) 0 := by
    simpa [R] using (hasDerivAt_id (0 : ℂ)).const_mul (fatouCylProj τ)
  exact ⟨hhorn, hrenorm, hderiv, ⟨2 * Complex.I, show (1 : ℝ) < (2 * Complex.I).im by simp⟩⟩

/-- Uniqueness of the parabolic renormalization on $\{0\} \cup E(V)$. -/
theorem IsParabolicRenormalizationOf.eqOn_insert_zero {H R₁ R₂ : ℂ → ℂ} {V : Set ℂ}
    (h₁ : IsParabolicRenormalizationOf H R₁ V) (h₂ : IsParabolicRenormalizationOf H R₂ V) :
    EqOn R₁ R₂ (insert 0 (fatouCylProj '' V)) := by
  rintro u (rfl | ⟨w, hw, rfl⟩)
  · rw [h₁.2.2, h₂.2.2]
  · rw [h₁.2.1 w hw, h₂.2.1 w hw]

/-- **Existence and uniqueness of parabolic renormalization descent**: every
translation-equivariant map $H$ on $V$ descends to a map $R$ with $R(0) = 0$ and
$R(E(w)) = E(H(w))$ on $V$, uniquely determined on $\{0\} \cup E(V)$. -/
theorem exists_parabolicRenormalizationOf {H : ℂ → ℂ} {V : Set ℂ}
    (hH : IsTranslationEquivariantOn H V) :
    ∃ R : ℂ → ℂ, IsParabolicRenormalizationOf H R V ∧
      ∀ R' : ℂ → ℂ, IsParabolicRenormalizationOf H R' V →
        EqOn R' R (insert 0 (fatouCylProj '' V)) := by
  classical
  let R : ℂ → ℂ := fun u ↦
    if h : ∃ w ∈ V, fatouCylProj w = u then fatouCylProj (H h.choose) else 0
  have hR : IsParabolicRenormalizationOf H R V := by
    refine ⟨hH, fun w hw ↦ ?_, ?_⟩
    · dsimp only [R]; split_ifs with hex
      · obtain ⟨n, hn⟩ := fatouCylProj_eq_iff.mp hex.choose_spec.2
        rw [hn, hH.map_add_int hw n, fatouCylProj_add_int]
      · exact absurd ⟨w, hw, rfl⟩ hex
    · dsimp only [R]; split_ifs with hex
      · obtain ⟨w, _, hw⟩ := hex; exact absurd hw (fatouCylProj_ne_zero w)
      · rfl
  exact ⟨R, hR, fun R' hR' ↦ hR'.eqOn_insert_zero hR⟩

/-- **Pointwise holomorphicity of parabolic renormalization**: if $V$ is open and $H$ is
holomorphic on $V$, then any parabolic renormalization $R$ descending from $H$ is complex
differentiable at every $u \in E(V)$. -/
theorem differentiableAt_parabolicRenormalizationOf {H R : ℂ → ℂ} {V : Set ℂ}
    (hR : IsParabolicRenormalizationOf H R V) (hV : IsOpen V)
    (hH : DifferentiableOn ℂ H V) {u : ℂ} (hu : u ∈ fatouCylProj '' V) :
    DifferentiableAt ℂ R u := by
  rcases hu with ⟨w₀, hw₀, rfl⟩
  set u₀ : ℂ := fatouCylProj w₀
  have hu₀ : u₀ ≠ 0 := fatouCylProj_ne_zero w₀
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let ψ : ℂ → ℂ := fun z ↦ w₀ + Complex.log (z / u₀) / (2 * Real.pi * Complex.I)
  have hψ_u₀ : ψ u₀ = w₀ := by simp [ψ, div_self hu₀]
  have hψ_diff : DifferentiableAt ℂ ψ u₀ := by
    have hdiv : DifferentiableAt ℂ (fun z : ℂ ↦ z / u₀) u₀ :=
      differentiableAt_id.div_const u₀
    have hslit : u₀ / u₀ ∈ Complex.slitPlane := by
      rw [div_self hu₀]; exact Complex.one_mem_slitPlane
    have hlog := DifferentiableAt.comp (g := Complex.log) (f := fun z : ℂ ↦ z / u₀) u₀
      (Complex.hasDerivAt_log hslit).differentiableAt hdiv
    exact (differentiableAt_const w₀).add (hlog.div_const _)
  have hR_eq : R =ᶠ[𝓝 u₀] fun z ↦ fatouCylProj (H (ψ z)) := by
    filter_upwards [hψ_diff.continuousAt.eventually (hV.mem_nhds (hψ_u₀ ▸ hw₀)),
      isOpen_ne.mem_nhds hu₀] with z hzV hz0
    have hEψ : fatouCylProj (ψ z) = z := by
      dsimp only [ψ]
      rw [fatouCylProj_add, fatouCylProj_apply (Complex.log (z / u₀) / _),
        mul_div_cancel₀ _ hpiI, Complex.exp_log (div_ne_zero hz0 hu₀), mul_div_cancel₀ z hu₀]
    conv_lhs => rw [← hEψ]
    exact hR.2.1 (ψ z) hzV
  have hH_at : DifferentiableAt ℂ H (ψ u₀) := hH.differentiableAt (hV.mem_nhds (hψ_u₀ ▸ hw₀))
  exact (DifferentiableAt.comp (g := fatouCylProj) (f := H ∘ ψ) u₀
    (differentiable_fatouCylProj (H (ψ u₀))) (hH_at.comp u₀ hψ_diff)).congr_of_eventuallyEq hR_eq

/-- **Holomorphicity of parabolic renormalization on $E(V)$**: if $V$ is open and $H$ is
holomorphic on $V$, then any parabolic renormalization $R$ descending from $H$ is holomorphic on
$E(V)$. -/
theorem differentiableOn_parabolicRenormalizationOf {H R : ℂ → ℂ} {V : Set ℂ}
    (hR : IsParabolicRenormalizationOf H R V) (hV : IsOpen V)
    (hH : DifferentiableOn ℂ H V) :
    DifferentiableOn ℂ R (fatouCylProj '' V) := fun _ hu ↦
  (differentiableAt_parabolicRenormalizationOf hR hV hH hu).differentiableWithinAt

private theorem im_log_div_two_pi_I (u : ℂ) :
    (Complex.log u / (2 * Real.pi * Complex.I)).im = -Real.log ‖u‖ / (2 * Real.pi) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : Complex.log u / (2 * Real.pi * Complex.I) =
      Complex.log u * (-(Complex.I / ((2 * Real.pi : ℝ) : ℂ))) := by
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h2piC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h2piC ⊢
    field_simp [hI, h2piC]; simp [Complex.I_sq]
  rw [hdiv]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.I_re, Complex.I_im, zero_div, neg_zero, mul_zero,
    Complex.log_re]
  ring

/-- **Parabolic renormalization multiplier derivative formula**: if $R$ descends from $H$ on a
domain $V$ containing an upper half-plane $\{w \mid M < \mathrm{Im}(w)\}$ and
$H(w) - w \to \tau$ as $\mathrm{Im}(w) \to +\infty$, then $R$ is complex-differentiable at $0$
with exact derivative $R'(0) = e^{2\pi i \tau}$. -/
theorem hasDerivAt_zero_parabolicRenormalizationOf {H R : ℂ → ℂ} {V : Set ℂ} {M : ℝ} {τ : ℂ}
    (hR : IsParabolicRenormalizationOf H R V) (hV : {w : ℂ | M < w.im} ⊆ V)
    (hlim : Tendsto (fun w : ℂ ↦ H w - w) (comap Complex.im atTop) (𝓝 τ)) :
    HasDerivAt R (fatouCylProj τ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let w : ℂ → ℂ := fun u ↦ Complex.log u / (2 * Real.pi * Complex.I)
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm_gt : Tendsto (fun u : ℂ ↦ ‖u‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (f := fun u : ℂ ↦ ‖u‖) (a := (0 : ℝ)) (s := Ioi (0 : ℝ)) ?_ ?_
    · simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu; exact norm_pos_iff.mpr hu
  have hw_im : Tendsto (fun u : ℂ ↦ (w u).im) (𝓝[≠] 0) atTop :=
    ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnorm_gt)).atTop_div_const
      (by positivity : (0 : ℝ) < 2 * Real.pi)).congr fun u ↦ (im_log_div_two_pi_I u).symm
  have hE_lim : Tendsto (fun u : ℂ ↦ fatouCylProj (H (w u) - w u)) (𝓝[≠] 0)
      (𝓝 (fatouCylProj τ)) :=
    (differentiable_fatouCylProj.continuous.tendsto τ).comp
      (hlim.comp (tendsto_comap_iff.mpr hw_im))
  refine hE_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hw_im.eventually (eventually_gt_atTop M)] with u hu hMu
  have hu0 : u ≠ 0 := hu
  have hEw : fatouCylProj (w u) = u := by
    dsimp [w]; rw [fatouCylProj_apply, mul_div_cancel₀ _ hpiI, Complex.exp_log hu0]
  have hRu : R u = u * fatouCylProj (H (w u) - w u) := by
    calc
      R u = fatouCylProj (H (w u)) := by
        conv_lhs => rw [← hEw]
        exact hR.2.1 (w u) (hV hMu)
      _ = fatouCylProj (w u + (H (w u) - w u)) := by ring_nf
      _ = u * fatouCylProj (H (w u) - w u) := by rw [fatouCylProj_add, hEw]
  simp only [zero_add, hR.2.2, sub_zero, smul_eq_mul, hRu]
  field_simp [hu0]

/-- Combining holomorphicity on $E(V)$ and differentiability at $0$, the parabolic renormalization
$R$ is holomorphic on $\{0\} \cup E(V)$. -/
theorem differentiableOn_insert_zero_parabolicRenormalizationOf
    {H R : ℂ → ℂ} {V : Set ℂ} {M : ℝ} {τ : ℂ}
    (hR : IsParabolicRenormalizationOf H R V) (hV_open : IsOpen V)
    (hV_uhp : {w : ℂ | M < w.im} ⊆ V) (hH : DifferentiableOn ℂ H V)
    (hlim : Tendsto (fun w : ℂ ↦ H w - w) (comap Complex.im atTop) (𝓝 τ)) :
    DifferentiableOn ℂ R (insert 0 (fatouCylProj '' V)) := by
  rintro u (rfl | hu)
  · exact (hasDerivAt_zero_parabolicRenormalizationOf hR hV_uhp hlim).differentiableAt
      |>.differentiableWithinAt
  · exact (differentiableAt_parabolicRenormalizationOf hR hV_open hH hu).differentiableWithinAt

/-- Positive nonlinear horn map witness: $H(w) = w + \tau + \varepsilon e^{2\pi i w}$ descends to
$R(u) = e^{2\pi i \tau} u \exp(2\pi i \varepsilon u)$ with $R'(0) = e^{2\pi i \tau}$. -/
theorem parabolicRenormalization_nonlinear_witness (τ ε : ℂ) :
    let H : ℂ → ℂ := fun w ↦ w + τ + ε * fatouCylProj w
    let R : ℂ → ℂ := fun u ↦ fatouCylProj τ * u * Complex.exp (2 * Real.pi * Complex.I * ε * u)
    IsParabolicRenormalizationOf H R univ ∧ HasDerivAt R (fatouCylProj τ) 0 := by
  dsimp only
  set H : ℂ → ℂ := fun w ↦ w + τ + ε * fatouCylProj w
  set R : ℂ → ℂ := fun u ↦ fatouCylProj τ * u * Complex.exp (2 * Real.pi * Complex.I * ε * u)
  have hR : IsParabolicRenormalizationOf H R univ := by
    refine ⟨⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun w _ ↦ ?_⟩, fun w _ ↦ ?_, by simp [R]⟩
    · dsimp [H]; rw [show fatouCylProj (w + 1) =
      fatouCylProj w by simpa using fatouCylProj_add_int w 1]
      ring
    · dsimp [H, R]
      rw [fatouCylProj_add, fatouCylProj_add, fatouCylProj_apply (ε * fatouCylProj w)]; ring_nf
  have hlim : Tendsto (fun w : ℂ ↦ H w - w) (comap Complex.im atTop) (𝓝 τ) := by
    rw [show (fun w : ℂ ↦ H w - w) = fun w ↦ τ + ε * fatouCylProj w by funext w; dsimp [H]; ring]
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * Real.pi * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi) tendsto_id))
    have hE0 : Tendsto fatouCylProj (comap Complex.im atTop) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        ((h1.comp (tendsto_comap : Tendsto Complex.im (comap Complex.im atTop) atTop)).congr
          fun w ↦ (norm_fatouCylProj w).symm)
    simpa using (tendsto_const_nhds (x := τ)).add (hE0.const_mul ε)
  exact ⟨hR, hasDerivAt_zero_parabolicRenormalizationOf hR (M := 0) (Set.subset_univ _) hlim⟩

/-- Negative sharpness witness: the non-equivariant map $H(w) = 2w + \tfrac{1}{2}$ fails
translation equivariance and therefore has no parabolic renormalization on $\mathbb{C}$. -/
theorem not_isParabolicRenormalizationOf_non_equivariant (R : ℂ → ℂ) :
    ¬ IsParabolicRenormalizationOf (fun w : ℂ ↦ 2 * w + 1 / 2) R univ := fun hR ↦ by
  have h0 := hR.1.2 0 trivial; norm_num at h0

/-- Negative sharpness witness: $H(w) = \tfrac{1}{2} w$ has no descending map $R$ satisfying
$R(E(w)) = E(H(w))$ on $\mathbb{C}$. -/
theorem not_exists_descent_half :
    ¬ ∃ R : ℂ → ℂ, ∀ w : ℂ, R (fatouCylProj w) = fatouCylProj ((1 / 2 : ℂ) * w) := by
  rintro ⟨R, hR⟩
  have h0 : R 1 = 1 := by simpa using hR 0
  have h1 : R 1 = -1 := by
    have hE1 : fatouCylProj 1 = 1 := by simpa using fatouCylProj_add_int 0 1
    have hhalf : fatouCylProj ((1 / 2 : ℂ) * 1) = -1 := by
      rw [fatouCylProj_apply,
        show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℂ) * 1) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
    have := hR 1; rwa [hE1, hhalf] at this
  have : (1 : ℂ) = -1 := h0.symm.trans h1
  norm_num at this

end ParabolicRenormalization

end Dynamics
