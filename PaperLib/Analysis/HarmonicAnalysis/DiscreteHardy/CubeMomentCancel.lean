/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.DiscreteCube
public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.CubePolyProj
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Choose.Sum

/-!
# Discrete Moment Cancellation and $(p, q, s)$-Atoms on $\mathbb{Z}^N$

This module develops $\ell^q$-boundedness of discrete polynomial moment projections, critical
vanishing-moment orders, discrete $(p, q, s)$-atoms on $\mathbb{Z}^N$, moment-cancellation
rescaling, and an explicit finite-difference atom construction, proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.DiscreteHardy.criticalMomentOrder`: the critical vanishing-moment order
  $\lfloor N (1 / p - 1) \rfloor$.
* `PaperLib.DiscreteHardy.IsAdmissibleAtomParams`: parameter admissibility predicate for
  discrete $(p, q, s)$-atoms.
* `PaperLib.DiscreteHardy.IsDiscreteHardyAtomOn`,
  `PaperLib.DiscreteHardy.IsDiscreteHardyAtom`: discrete $(p, q, s)$-atoms on $\mathbb{Z}^N$.

## Main results

* `PaperLib.DiscreteHardy.exists_lq_bound_discreteMomentProj`: uniform-in-cube $\ell^q$
  boundedness ($1 \le q < \infty$) of `discreteMomentProj Q s`.
* `PaperLib.DiscreteHardy.IsDiscreteHardyAtomOn.lp_sum_le_one`: uniform $\ell^p$ bound
  $\sum_{k \in Q} |a(k)|^p \le 1$ for every discrete $(p, q, s)$-atom.
* `PaperLib.DiscreteHardy.IsDiscreteHardyAtomOn.mono_exponent`: monotonicity of the atom
  condition in the integrability exponent $q$.
* `PaperLib.DiscreteHardy.isDiscreteHardyAtomOn_sub_discreteMomentProj`: constructing a
  discrete $(p, q, s)$-atom by subtracting `discreteMomentProj Q s` on $Q$ and rescaling.
* `PaperLib.DiscreteHardy.exists_discreteHardyAtom`: explicit finite-difference construction of
  a nonzero discrete $(p, q, s)$-atom for all admissible $(N, p, q, s)$ with $N \ge 1$.

## References

* [S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31--50]
* [R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*,
  Bull. Amer. Math. Soc. **83** (1977), 569--645]
* [E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Univ. Press, 1993, Chapter III]

## Tags

discrete Hardy space, vanishing moments, discrete atom, moment projection, finite difference
-/

public section

open Filter MeasureTheory Finset
open scoped ENNReal

namespace PaperLib.DiscreteHardy

/-! ### Uniform $\ell^q$ bound on polynomial moment projections -/

/-- Uniform $\ell^q$ boundedness ($1 \le q < \infty$) of `discreteMomentProj Q s`. -/
theorem exists_lq_bound_discreteMomentProj (N s : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : DiscreteCube N) (f : (Fin N → ℤ) → ℝ),
      (∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q) ^ (1 / q) ≤
        C * (∑ k ∈ Q.toFinset, |f k| ^ q) ^ (1 / q) := by
  rcases exists_uniform_bound_discreteMomentProj N s with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun Q f => ?_⟩
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr Q.card_pos
  have hl1_lq :
      ∑ m ∈ Q.toFinset, |f m| ≤
        (Q.card : ℝ) ^ (1 - 1 / q) * (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q) := by
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have hq_gt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      let q' : ℝ := q / (q - 1)
      have hpq : q.HolderConjugate q' := by
        refine Real.holderConjugate_iff.mpr ⟨hq_gt, ?_⟩
        dsimp [q']
        field_simp [sub_ne_zero.mpr (ne_of_gt hq_gt)]
        ring
      have hhold :=
        Real.inner_le_Lp_mul_Lq Q.toFinset (fun m => |f m|) (fun _ => (1 : ℝ)) hpq
      simp only [mul_one, abs_abs, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hhold
      have h1q : 1 / q' = 1 - 1 / q := by
        dsimp [q']
        field_simp [ne_of_gt hq_pos, sub_ne_zero.mpr (ne_of_gt hq_gt)]
      rw [h1q, ← DiscreteCube.card_eq_finset_card, mul_comm] at hhold
      exact hhold
  have hpt :
      ∀ k ∈ Q.toFinset,
        |discreteMomentProj Q s f k| ≤
          C * (Q.card : ℝ) ^ (-(1 / q)) * (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q) := by
    intro k hk
    have h1 := hbound Q f k hk
    have h2 : (Q.card : ℝ)⁻¹ * (Q.card : ℝ) ^ (1 - 1 / q) = (Q.card : ℝ) ^ (-(1 / q)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hcard_pos]
      ring_nf
    calc
      |discreteMomentProj Q s f k|
        ≤ C * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m| := h1
      _ ≤ C * (Q.card : ℝ)⁻¹ *
            ((Q.card : ℝ) ^ (1 - 1 / q) * (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q)) := by
          gcongr
      _ = C * (Q.card : ℝ) ^ (-(1 / q)) * (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q) := by
          rw [mul_assoc, ← mul_assoc ((Q.card : ℝ)⁻¹), h2]; ring
  set M := C * (Q.card : ℝ) ^ (-(1 / q)) * (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q)
  have hsum_nn : 0 ≤ ∑ m ∈ Q.toFinset, |f m| ^ q :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (le_of_lt hC) (Real.rpow_nonneg (le_of_lt hcard_pos) _))
      (Real.rpow_nonneg hsum_nn _)
  have hsum_pt :
      ∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q ≤ (Q.card : ℝ) * M ^ q := by
    calc
      ∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q
        ≤ ∑ _k ∈ Q.toFinset, M ^ q :=
          Finset.sum_le_sum fun k hk =>
            Real.rpow_le_rpow (abs_nonneg _) (hpt k hk) (le_of_lt hq_pos)
      _ = (Q.card : ℝ) * M ^ q := by simp [DiscreteCube.card_eq_finset_card]
  calc
    (∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q) ^ (1 / q)
      ≤ ((Q.card : ℝ) * M ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
          hsum_pt (one_div_nonneg.mpr (le_of_lt hq_pos))
    _ = (Q.card : ℝ) ^ (1 / q) * (M ^ q) ^ (1 / q) :=
        Real.mul_rpow (le_of_lt hcard_pos) (Real.rpow_nonneg hM_nn _)
    _ = (Q.card : ℝ) ^ (1 / q) * M := by
        rw [← Real.rpow_mul hM_nn, mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one]
    _ = C * (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q) := by
        dsimp [M]
        have hinv : (Q.card : ℝ) ^ (1 / q) * (Q.card : ℝ) ^ (-(1 / q)) = 1 := by
          rw [← Real.rpow_add hcard_pos, add_neg_cancel, Real.rpow_zero]
        calc
          (Q.card : ℝ) ^ (1 / q) *
              (C * (Q.card : ℝ) ^ (-(1 / q)) * (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q))
            = C * ((Q.card : ℝ) ^ (1 / q) * (Q.card : ℝ) ^ (-(1 / q))) *
                (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q) := by ring
          _ = C * (∑ m ∈ Q.toFinset, |f m| ^ q) ^ (1 / q) := by rw [hinv, mul_one]

/-! ### Critical moment order and discrete $(p, q, s)$-atoms -/

/-- The critical vanishing-moment order $s_0(N, p) = \lfloor N (1 / p - 1) \rfloor$. -/
@[expose]
noncomputable def criticalMomentOrder (N : ℕ) (p : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) * (1 / p - 1))

@[simp]
lemma criticalMomentOrder_one (N : ℕ) : criticalMomentOrder N 1 = 0 := by
  simp [criticalMomentOrder]

lemma criticalMomentOrder_eq_zero_of_lt_one {N : ℕ} {p : ℝ}
    (h : (N : ℝ) * (1 / p - 1) < 1) : criticalMomentOrder N p = 0 :=
  Nat.floor_eq_zero.2 h

lemma lt_criticalMomentOrder_add_one {N : ℕ} {p : ℝ} :
    (N : ℝ) * (1 / p - 1) < (criticalMomentOrder N p : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-- Admissibility predicate for discrete Hardy atom parameters `(N, p, q, s)`:
`0 < p ≤ 1`, `1 ≤ q ≤ ∞`, `p < q`, and `criticalMomentOrder N p ≤ s`. -/
@[expose]
def IsAdmissibleAtomParams (N : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ 1 ≤ q ∧ ENNReal.ofReal p < q ∧ criticalMomentOrder N p ≤ s

lemma isAdmissibleAtomParams_top {N : ℕ} {p : ℝ} {s : ℕ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : criticalMomentOrder N p ≤ s) :
    IsAdmissibleAtomParams N p ⊤ s :=
  ⟨hp, hp1, le_top, ENNReal.ofReal_lt_top, hs⟩

lemma IsAdmissibleAtomParams.mono_exponent {N : ℕ} {p : ℝ} {q₁ q₂ : ℝ≥0∞} {s : ℕ}
    (h : IsAdmissibleAtomParams N p q₁ s) (hq₂ : 1 ≤ q₂) (hpq : ENNReal.ofReal p < q₂) :
    IsAdmissibleAtomParams N p q₂ s :=
  ⟨h.1, h.2.1, hq₂, hpq, h.2.2.2.2⟩

/-- A lattice function `a : (Fin N → ℤ) → ℝ` is a discrete $(p, q, s)$-atom supported on `Q`
if `(N, p, q, s)` is admissible, `a` vanishes outside `Q`,
$\|a\|_{\ell^q(\mathbb{Z}^N)} \le |Q|^{1/q - 1/p}$, and all discrete moments of degree $\le s$
vanish on `Q`. -/
@[expose]
def IsDiscreteHardyAtomOn {N : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (Q : DiscreteCube N)
    (a : (Fin N → ℤ) → ℝ) : Prop :=
  IsAdmissibleAtomParams N p q s ∧
  (∀ k, k ∉ Q.toFinset → a k = 0) ∧
  eLpNorm a q Measure.count ≤ ENNReal.ofReal ((Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)) ∧
  ∀ P ∈ polyDegreeLE N s, ∑ k ∈ Q.toFinset, a k * discretePolyEval P k = 0

/-- `a` is a discrete $(p, q, s)$-atom if it is supported on some discrete cube `Q`. -/
@[expose]
def IsDiscreteHardyAtom {N : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (a : (Fin N → ℤ) → ℝ) : Prop :=
  ∃ Q : DiscreteCube N, IsDiscreteHardyAtomOn p q s Q a

lemma eLpNorm_count_eq_ofReal_finset {N : ℕ} {Q : DiscreteCube N} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) {a : (Fin N → ℤ) → ℝ}
    (ha_supp : ∀ k, k ∉ Q.toFinset → a k = 0) :
    eLpNorm a q Measure.count =
      ENNReal.ofReal ((∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (1 / q.toReal)) := by
  have hmeas : AEStronglyMeasurable a Measure.count :=
    (Measurable.of_discrete).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hq0 hqtop hmeas]
  unfold eLpNorm'
  rw [lintegral_count]
  have htsum :
      (∑' k : Fin N → ℤ, ‖a k‖ₑ ^ q.toReal) =
        ∑ k ∈ Q.toFinset, ENNReal.ofReal (|a k| ^ q.toReal) := by
    rw [tsum_eq_sum (s := Q.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        ENNReal.toReal_nonneg]
    · intro k hk
      simp [ha_supp k hk, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq0 hqtop)]
  rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity)]

lemma eLpNorm_top_count_le_iff {N : ℕ} {Q : DiscreteCube N} {a : (Fin N → ℤ) → ℝ}
    (ha_supp : ∀ k, k ∉ Q.toFinset → a k = 0) {M : ℝ} (hM : 0 ≤ M) :
    eLpNorm a ⊤ Measure.count ≤ ENNReal.ofReal M ↔ ∀ k ∈ Q.toFinset, |a k| ≤ M := by
  have hmeas : AEStronglyMeasurable a Measure.count :=
    (Measurable.of_discrete).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_count, iSup_le_iff]
  constructor
  · intro h k _
    have hk := h k
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM] at hk
  · intro h k
    by_cases hk : k ∈ Q.toFinset
    · rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM]
      exact h k hk
    · simp [ha_supp k hk]

lemma isDiscreteHardyAtomOn_iff_finset {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : DiscreteCube N} {a : (Fin N → ℤ) → ℝ} :
    IsDiscreteHardyAtomOn p q s Q a ↔
      IsAdmissibleAtomParams N p q s ∧
      (∀ k, k ∉ Q.toFinset → a k = 0) ∧
      (if q = ⊤ then ∀ k ∈ Q.toFinset, |a k| ≤ (Q.card : ℝ) ^ (-p⁻¹)
       else (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (1 / q.toReal) ≤
          (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)) ∧
      ∀ P ∈ polyDegreeLE N s, ∑ k ∈ Q.toFinset, a k * discretePolyEval P k = 0 := by
  constructor
  · rintro ⟨hadm, hsupp, hnorm, hmom⟩
    refine ⟨hadm, hsupp, ?_, hmom⟩
    by_cases hqtop : q = ⊤
    · subst hqtop
      simp only [↓reduceIte, ENNReal.toReal_top, inv_zero, zero_sub] at hnorm ⊢
      have hcard_nn : (0 : ℝ) ≤ (Q.card : ℝ) ^ (-p⁻¹) := by positivity
      exact (eLpNorm_top_count_le_iff hsupp hcard_nn).mp hnorm
    · simp only [hqtop, ↓reduceIte]
      have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hadm.2.2.1)
      rw [eLpNorm_count_eq_ofReal_finset hq0 hqtop hsupp,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hnorm
      exact hnorm
  · rintro ⟨hadm, hsupp, hnorm, hmom⟩
    refine ⟨hadm, hsupp, ?_, hmom⟩
    by_cases hqtop : q = ⊤
    · subst hqtop
      simp only [↓reduceIte, ENNReal.toReal_top, inv_zero, zero_sub] at hnorm ⊢
      have hcard_nn : (0 : ℝ) ≤ (Q.card : ℝ) ^ (-p⁻¹) := by positivity
      exact (eLpNorm_top_count_le_iff hsupp hcard_nn).mpr hnorm
    · simp only [hqtop, ↓reduceIte] at hnorm
      have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hadm.2.2.1)
      rw [eLpNorm_count_eq_ofReal_finset hq0 hqtop hsupp,
        ENNReal.ofReal_le_ofReal_iff (by positivity)]
      exact hnorm

private noncomputable def shiftMvPoly {N : ℕ} (v : Fin N → ℝ)
    (P : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) P

private lemma shiftMvPoly_eval {N : ℕ} (v : Fin N → ℝ) (P : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    MvPolynomial.eval x (shiftMvPoly v P) = MvPolynomial.eval (fun i => x i + v i) P := by
  unfold shiftMvPoly
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma shiftMvPoly_totalDegree_le {N : ℕ} (v : Fin N → ℝ)
    (P : MvPolynomial (Fin N) ℝ) :
    (shiftMvPoly v P).totalDegree ≤ P.totalDegree := by
  unfold shiftMvPoly
  conv_lhs => rw [MvPolynomial.as_sum (p := P)]
  rw [map_sum]
  have hsum_deg :
      ∀ (S : Finset (Fin N →₀ ℕ)) (g : (Fin N →₀ ℕ) → MvPolynomial (Fin N) ℝ) (m : ℕ),
        (∀ d ∈ S, (g d).totalDegree ≤ m) → (∑ d ∈ S, g d).totalDegree ≤ m := by
    intro S g m hg
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ihS =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (hg a (Finset.mem_insert_self a S))
          (ihS fun d hd => hg d (Finset.mem_insert_of_mem hd)))
  refine hsum_deg P.support _ P.totalDegree fun d hd => ?_
  have hprod_le :
      ∀ (S : Finset (Fin N)) (g : Fin N → MvPolynomial (Fin N) ℝ),
        (∏ i ∈ S, g i).totalDegree ≤ ∑ i ∈ S, (g i).totalDegree := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ihS =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add le_rfl ihS)
  have hmon_eq :
      MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
          (MvPolynomial.monomial d (P.coeff d)) =
        MvPolynomial.C (P.coeff d) *
          ∏ i : Fin N, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ d i := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp [map_prod, map_pow]
  rw [hmon_eq]
  have hmon :
      ((MvPolynomial.C (P.coeff d)) *
        ∏ i : Fin N, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ d i).totalDegree ≤
      d.sum (fun _ e => e) := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (hprod_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _) ?_
    have hdeg1 : ∀ i : Fin N,
        (MvPolynomial.X i + MvPolynomial.C (v i) : MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 := by
      intro i
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    calc
      ∑ i : Fin N, d i * (MvPolynomial.X i + MvPolynomial.C (v i)).totalDegree
        ≤ ∑ i : Fin N, d i * 1 := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hdeg1 i)
      _ = ∑ i : Fin N, d i := by simp
      _ = d.sum (fun _ e => e) := by rw [Finsupp.sum_fintype]; simp
  exact le_trans hmon (MvPolynomial.le_totalDegree hd)

namespace IsDiscreteHardyAtomOn

variable {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {Q : DiscreteCube N} {a : (Fin N → ℤ) → ℝ}

lemma admissible (ha : IsDiscreteHardyAtomOn p q s Q a) :
    IsAdmissibleAtomParams N p q s :=
  ha.1

lemma eq_zero_of_notMem (ha : IsDiscreteHardyAtomOn p q s Q a) {k : Fin N → ℤ}
    (hk : k ∉ Q.toFinset) : a k = 0 :=
  ha.2.1 k hk

lemma moment_eq_zero (ha : IsDiscreteHardyAtomOn p q s Q a) {P : MvPolynomial (Fin N) ℝ}
    (hP : P ∈ polyDegreeLE N s) :
    ∑ k ∈ Q.toFinset, a k * discretePolyEval P k = 0 :=
  ha.2.2.2 P hP

lemma lp_sum_le_one (ha : IsDiscreteHardyAtomOn p q s Q a) :
    ∑ k ∈ Q.toFinset, |a k| ^ p ≤ 1 := by
  have ha' := isDiscreteHardyAtomOn_iff_finset.mp ha
  rcases ha' with ⟨⟨hp, _, hq1, hpq, _⟩, _, hnorm, _⟩
  have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr Q.card_pos
  by_cases hqtop : q = ⊤
  · subst hqtop
    simp only [↓reduceIte] at hnorm
    calc
      ∑ k ∈ Q.toFinset, |a k| ^ p
        ≤ ∑ _k ∈ Q.toFinset, ((Q.card : ℝ) ^ (-p⁻¹)) ^ p :=
          Finset.sum_le_sum fun k hk => Real.rpow_le_rpow (abs_nonneg _) (hnorm k hk) (le_of_lt hp)
      _ = (Q.card : ℝ) * (Q.card : ℝ) ^ (-1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← DiscreteCube.card_eq_finset_card,
            ← Real.rpow_mul (le_of_lt hcard_pos), neg_mul, inv_mul_cancel₀ (ne_of_gt hp)]
      _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hcard_pos)]
  · simp only [hqtop, ↓reduceIte] at hnorm
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hq1)) hqtop
    have hp_lt_q : p < q.toReal := by
      rw [← ENNReal.ofReal_toReal hqtop] at hpq
      exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mp hpq
    let r : ℝ := q.toReal / p
    have hr_gt : 1 < r := (one_lt_div hp).mpr hp_lt_q
    let r' : ℝ := r / (r - 1)
    have hrr' : r.HolderConjugate r' := by
      refine Real.holderConjugate_iff.mpr ⟨hr_gt, ?_⟩
      dsimp [r']
      field_simp [sub_ne_zero.mpr (ne_of_gt hr_gt)]
      ring
    have hhold := Real.inner_le_Lp_mul_Lq Q.toFinset (fun k => |a k| ^ p) (fun _ => (1 : ℝ)) hrr'
    have h1 : ∀ k : Fin N → ℤ, |(|a k| ^ p)| ^ r = |a k| ^ q.toReal := fun k => by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      dsimp [r]
      field_simp [ne_of_gt hp]
    simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hhold
    simp_rw [h1] at hhold
    have hr_inv : 1 / r = p / q.toReal := by dsimp [r]; field_simp [ne_of_gt hp]
    have hr'_inv : 1 / r' = 1 - p / q.toReal := by
      dsimp [r', r]
      field_simp [ne_of_gt hp, ne_of_gt hq_pos, sub_ne_zero.mpr (ne_of_gt hr_gt)]
    rw [hr_inv, hr'_inv, ← DiscreteCube.card_eq_finset_card] at hhold
    have hpow :
        (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (p / q.toReal) ≤
          ((Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)) ^ p := by
      rw [show p / q.toReal = (1 / q.toReal) * p by ring, Real.rpow_mul
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _) hnorm (le_of_lt hp)
    rw [← Real.rpow_mul (le_of_lt hcard_pos)] at hpow
    calc
      ∑ k ∈ Q.toFinset, |a k| ^ p
        ≤ (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (p / q.toReal) *
            (Q.card : ℝ) ^ (1 - p / q.toReal) := hhold
      _ ≤ (Q.card : ℝ) ^ ((q.toReal⁻¹ - p⁻¹) * p) * (Q.card : ℝ) ^ (1 - p / q.toReal) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hcard_pos) _)
      _ = (Q.card : ℝ) ^ ((q.toReal⁻¹ - p⁻¹) * p + (1 - p / q.toReal)) :=
          (Real.rpow_add hcard_pos _ _).symm
      _ = 1 := by
          have hexp : (q.toReal⁻¹ - p⁻¹) * p + (1 - p / q.toReal) = 0 := by
            field_simp [ne_of_gt hp, ne_of_gt hq_pos]
            ring
          rw [hexp, Real.rpow_zero]

lemma l1_sum_le_one (ha : IsDiscreteHardyAtomOn 1 q s Q a) :
    ∑ k ∈ Q.toFinset, |a k| ≤ 1 := by
  simpa using ha.lp_sum_le_one

lemma mono_exponent {q₁ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hpq₁ : ENNReal.ofReal p < q₁)
    (hq : q₁ ≤ q) (ha : IsDiscreteHardyAtomOn p q s Q a) :
    IsDiscreteHardyAtomOn p q₁ s Q a := by
  have ha' := isDiscreteHardyAtomOn_iff_finset.mp ha
  rcases ha' with ⟨hadm, hsupp, hnorm, hmom⟩
  refine isDiscreteHardyAtomOn_iff_finset.mpr ⟨hadm.mono_exponent hq₁ hpq₁, hsupp, ?_, hmom⟩
  have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr Q.card_pos
  have hq₁_top : q₁ ≠ ⊤ ∨ q₁ = ⊤ := ne_or_eq q₁ ⊤
  rcases hq₁_top with hq₁_ntop | rfl
  · simp only [hq₁_ntop, ↓reduceIte]
    have hq₁_pos : 0 < q₁.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hq₁)) hq₁_ntop
    by_cases hqtop : q = ⊤
    · subst hqtop
      simp only [↓reduceIte] at hnorm
      have hsum :
          ∑ k ∈ Q.toFinset, |a k| ^ q₁.toReal ≤
            (Q.card : ℝ) * ((Q.card : ℝ) ^ (-p⁻¹)) ^ q₁.toReal := by
        calc
          ∑ k ∈ Q.toFinset, |a k| ^ q₁.toReal
            ≤ ∑ _k ∈ Q.toFinset, ((Q.card : ℝ) ^ (-p⁻¹)) ^ q₁.toReal :=
              Finset.sum_le_sum fun k hk =>
                Real.rpow_le_rpow (abs_nonneg _) (hnorm k hk) (le_of_lt hq₁_pos)
          _ = (Q.card : ℝ) * ((Q.card : ℝ) ^ (-p⁻¹)) ^ q₁.toReal := by
              rw [Finset.sum_const, nsmul_eq_mul, ← DiscreteCube.card_eq_finset_card]
      calc
        (∑ k ∈ Q.toFinset, |a k| ^ q₁.toReal) ^ (1 / q₁.toReal)
          ≤ ((Q.card : ℝ) * ((Q.card : ℝ) ^ (-p⁻¹)) ^ q₁.toReal) ^ (1 / q₁.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              hsum (one_div_nonneg.mpr (le_of_lt hq₁_pos))
        _ = (Q.card : ℝ) ^ (1 / q₁.toReal) * (Q.card : ℝ) ^ (-p⁻¹) := by
            rw [Real.mul_rpow (le_of_lt hcard_pos) (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (Real.rpow_nonneg (le_of_lt hcard_pos) _),
              mul_one_div_cancel (ne_of_gt hq₁_pos), Real.rpow_one]
        _ = (Q.card : ℝ) ^ (q₁.toReal⁻¹ - p⁻¹) := by
            rw [← Real.rpow_add hcard_pos, one_div, sub_eq_add_neg]
    · simp only [hqtop, ↓reduceIte] at hnorm
      have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hadm.2.2.1)) hqtop
      have hq₁_le_q : q₁.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop hq
      by_cases heq : q₁.toReal = q.toReal
      · rw [heq]; exact hnorm
      · have hlt : q₁.toReal < q.toReal := lt_of_le_of_ne hq₁_le_q heq
        let r : ℝ := q.toReal / q₁.toReal
        have hr_gt : 1 < r := (one_lt_div hq₁_pos).mpr hlt
        let r' : ℝ := r / (r - 1)
        have hrr' : r.HolderConjugate r' := by
          refine Real.holderConjugate_iff.mpr ⟨hr_gt, ?_⟩
          dsimp [r']
          field_simp [sub_ne_zero.mpr (ne_of_gt hr_gt)]
          ring
        have hhold :=
          Real.inner_le_Lp_mul_Lq Q.toFinset (fun k => |a k| ^ q₁.toReal) (fun _ => (1 : ℝ)) hrr'
        have h1 : ∀ k : Fin N → ℤ, |(|a k| ^ q₁.toReal)| ^ r = |a k| ^ q.toReal := fun k => by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
          congr 1; dsimp [r]; field_simp [ne_of_gt hq₁_pos]
        simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hhold
        simp_rw [h1] at hhold
        have hr_inv : 1 / r = q₁.toReal / q.toReal := by
          dsimp [r]; field_simp [ne_of_gt hq₁_pos]
        have hr'_inv : 1 / r' = 1 - q₁.toReal / q.toReal := by
          dsimp [r', r]
          field_simp [ne_of_gt hq₁_pos, ne_of_gt hq_pos, sub_ne_zero.mpr (ne_of_gt hr_gt)]
        rw [hr_inv, hr'_inv, ← DiscreteCube.card_eq_finset_card] at hhold
        have hpow :
            (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (q₁.toReal / q.toReal) ≤
              ((Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)) ^ q₁.toReal := by
          rw [show q₁.toReal / q.toReal = (1 / q.toReal) * q₁.toReal by ring,
            Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
            hnorm (le_of_lt hq₁_pos)
        rw [← Real.rpow_mul (le_of_lt hcard_pos)] at hpow
        have hsum_q1 :
            ∑ k ∈ Q.toFinset, |a k| ^ q₁.toReal ≤ (Q.card : ℝ) ^ (1 - q₁.toReal * p⁻¹) := by
          calc
            ∑ k ∈ Q.toFinset, |a k| ^ q₁.toReal
              ≤ (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (q₁.toReal / q.toReal) *
                  (Q.card : ℝ) ^ (1 - q₁.toReal / q.toReal) := hhold
            _ ≤ (Q.card : ℝ) ^ ((q.toReal⁻¹ - p⁻¹) * q₁.toReal) *
                  (Q.card : ℝ) ^ (1 - q₁.toReal / q.toReal) :=
                mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hcard_pos) _)
            _ = (Q.card : ℝ) ^ (1 - q₁.toReal * p⁻¹) := by
                rw [← Real.rpow_add hcard_pos]
                congr 1
                field_simp [ne_of_gt hq_pos]
                ring
        calc
          (∑ k ∈ Q.toFinset, |a k| ^ q₁.toReal) ^ (1 / q₁.toReal)
            ≤ ((Q.card : ℝ) ^ (1 - q₁.toReal * p⁻¹)) ^ (1 / q₁.toReal) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
                hsum_q1 (one_div_nonneg.mpr (le_of_lt hq₁_pos))
          _ = (Q.card : ℝ) ^ (q₁.toReal⁻¹ - p⁻¹) := by
              rw [← Real.rpow_mul (le_of_lt hcard_pos)]
              congr 1
              field_simp [ne_of_gt hq₁_pos]
  · have hqtop : q = ⊤ := top_le_iff.mp hq
    subst hqtop
    exact hnorm

lemma mono_moment {s₁ : ℕ} (hs₁ : criticalMomentOrder N p ≤ s₁) (hs : s₁ ≤ s)
    (ha : IsDiscreteHardyAtomOn p q s Q a) :
    IsDiscreteHardyAtomOn p q s₁ Q a :=
  ⟨⟨ha.1.1, ha.1.2.1, ha.1.2.2.1, ha.1.2.2.2.1, hs₁⟩, ha.2.1, ha.2.2.1,
    fun P hP => ha.2.2.2 P (le_trans hP hs)⟩

lemma neg (ha : IsDiscreteHardyAtomOn p q s Q a) :
    IsDiscreteHardyAtomOn p q s Q (-a) := by
  refine ⟨ha.1, fun k hk => by simp [ha.2.1 k hk], ?_, fun P hP => ?_⟩
  · simpa [eLpNorm_neg] using ha.2.2.1
  · have h0 := ha.2.2.2 P hP
    simpa [neg_mul, Finset.sum_neg_distrib] using congrArg Neg.neg h0

lemma translate (ha : IsDiscreteHardyAtomOn p q s Q a) (v : Fin N → ℤ) :
    IsDiscreteHardyAtomOn p q s (Q.translate v) (fun k => a (k - v)) := by
  have ha' := isDiscreteHardyAtomOn_iff_finset.mp ha
  rcases ha' with ⟨hadm, hsupp, hnorm, hmom⟩
  refine isDiscreteHardyAtomOn_iff_finset.mpr ⟨hadm, ?_, ?_, ?_⟩
  · intro k hk
    exact hsupp (k - v) (fun hm => hk ((DiscreteCube.mem_translate_iff).mpr hm))
  · have hsum_eq :
        ∀ r : ℝ,
          ∑ k ∈ (Q.translate v).toFinset, |a (k - v)| ^ r =
            ∑ m ∈ Q.toFinset, |a m| ^ r := by
      intro r
      refine Finset.sum_bij (fun k _ => k - v) ?_ ?_ ?_ ?_
      · intro k hk; exact (DiscreteCube.mem_translate_iff).mp hk
      · intro k₁ _ k₂ _ h; exact sub_left_inj.mp h
      · intro m hm; exact ⟨m + v, (DiscreteCube.mem_translate_iff).mpr (by simpa using hm), by simp⟩
      · intro k _; rfl
    rw [DiscreteCube.card_translate]
    by_cases hqtop : q = ⊤
    · subst hqtop
      simp only [↓reduceIte] at hnorm ⊢
      intro k hk
      exact hnorm (k - v) ((DiscreteCube.mem_translate_iff).mp hk)
    · simp only [hqtop, ↓reduceIte] at hnorm ⊢
      rwa [hsum_eq q.toReal]
  · intro P hP
    have hP' : shiftMvPoly (fun i => (v i : ℝ)) P ∈ polyDegreeLE N s :=
      le_trans (shiftMvPoly_totalDegree_le _ P) hP
    have hmom' := hmom _ hP'
    have hsum_eq :
        ∑ k ∈ (Q.translate v).toFinset, a (k - v) * discretePolyEval P k =
          ∑ m ∈ Q.toFinset, a m * discretePolyEval (shiftMvPoly (fun i => (v i : ℝ)) P) m := by
      refine Finset.sum_bij (fun k _ => k - v) ?_ ?_ ?_ ?_
      · intro k hk; exact (DiscreteCube.mem_translate_iff).mp hk
      · intro k₁ _ k₂ _ h; exact sub_left_inj.mp h
      · intro m hm; exact ⟨m + v, (DiscreteCube.mem_translate_iff).mpr (by simpa using hm), by simp⟩
      · intro k _
        simp only [discretePolyEval_apply, shiftMvPoly_eval]
        have hpt : (fun i : Fin N => ((k - v) i : ℝ) + (v i : ℝ)) = fun i => (k i : ℝ) := by
          ext i; simp [sub_add_cancel]
        rw [hpt]
    rw [hsum_eq, hmom']

end IsDiscreteHardyAtomOn

lemma isDiscreteHardyAtom_zero {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p q s) :
    IsDiscreteHardyAtom p q s (0 : (Fin N → ℤ) → ℝ) :=
  ⟨DiscreteCube.std N 1 Nat.zero_lt_one, hadm, fun _ _ => rfl, by simp, fun _ _ => by simp⟩

/-- Subtracting `discreteMomentProj Q s f` on `Q` and rescaling by
`((1 + C) * M * |Q|^{1/p - 1/q})⁻¹` yields a discrete `(p, q, s)`-atom on `Q`,
for any `q = ⊤` with `C` from `exists_uniform_bound_discreteMomentProj`. -/
lemma isDiscreteHardyAtomOn_sub_discreteMomentProj_top {N : ℕ} {p : ℝ} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p ⊤ s) {Q : DiscreteCube N} {f : (Fin N → ℤ) → ℝ}
    {C M : ℝ} (hC : ∀ k ∈ Q.toFinset,
      |discreteMomentProj Q s f k| ≤ C * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m|)
    (hC_pos : 0 < C) (hM_pos : 0 < M) (hf_bnd : ∀ k ∈ Q.toFinset, |f k| ≤ M) :
    IsDiscreteHardyAtomOn p ⊤ s Q fun k =>
      if k ∈ Q.toFinset then
        ((1 + C) * M * (Q.card : ℝ) ^ p⁻¹)⁻¹ * (f k - discreteMomentProj Q s f k)
      else 0 := by
  let scale : ℝ := (1 + C) * M * (Q.card : ℝ) ^ p⁻¹
  have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr Q.card_pos
  have hscale_pos : 0 < scale := by positivity
  refine isDiscreteHardyAtomOn_iff_finset.mpr ⟨hadm, fun k hk => by simp [hk], ?_, ?_⟩
  · simp only [↓reduceIte]
    intro k hk
    rw [show (if k ∈ Q.toFinset then scale⁻¹ * (f k - discreteMomentProj Q s f k) else 0) =
          scale⁻¹ * (f k - discreteMomentProj Q s f k) from by simp [hk],
      abs_mul, abs_of_pos (inv_pos.mpr hscale_pos)]
    have hproj : |discreteMomentProj Q s f k| ≤ C * M := by
      have hsum_le : ∑ m ∈ Q.toFinset, |f m| ≤ (Q.card : ℝ) * M := by
        calc
          ∑ m ∈ Q.toFinset, |f m| ≤ ∑ _m ∈ Q.toFinset, M :=
              Finset.sum_le_sum fun m hm => hf_bnd m hm
          _ = (Q.card : ℝ) * M := by
              rw [Finset.sum_const, nsmul_eq_mul, ← DiscreteCube.card_eq_finset_card]
      calc
        |discreteMomentProj Q s f k|
          ≤ C * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m| := hC k hk
        _ ≤ C * (Q.card : ℝ)⁻¹ * ((Q.card : ℝ) * M) := by gcongr
        _ = C * M := by
            rw [mul_assoc, ← mul_assoc ((Q.card : ℝ)⁻¹), inv_mul_cancel₀ (ne_of_gt hcard_pos),
              one_mul]
    have hdiff : |f k - discreteMomentProj Q s f k| ≤ (1 + C) * M := by
      calc
        |f k - discreteMomentProj Q s f k|
          ≤ |f k| + |discreteMomentProj Q s f k| := abs_sub _ _
        _ ≤ M + C * M := add_le_add (hf_bnd k hk) hproj
        _ = (1 + C) * M := by ring
    calc
      scale⁻¹ * |f k - discreteMomentProj Q s f k|
        ≤ scale⁻¹ * ((1 + C) * M) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (Q.card : ℝ) ^ (-p⁻¹) := by
          dsimp [scale]
          rw [Real.rpow_neg (le_of_lt hcard_pos)]
          have h1C : (1 + C) ≠ 0 := by linarith
          have hM0 : M ≠ 0 := ne_of_gt hM_pos
          field_simp [h1C, hM0]
  · intro P hP
    have horth := discreteMomentProj_orthogonal Q s f hP
    calc
      ∑ k ∈ Q.toFinset,
          (if k ∈ Q.toFinset then scale⁻¹ * (f k - discreteMomentProj Q s f k) else 0) *
            discretePolyEval P k
        = ∑ k ∈ Q.toFinset,
            scale⁻¹ * ((f k - discreteMomentProj Q s f k) * discretePolyEval P k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [hk, ↓reduceIte, mul_assoc]
      _ = scale⁻¹ *
            ∑ k ∈ Q.toFinset, (f k - discreteMomentProj Q s f k) * discretePolyEval P k := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [horth, mul_zero]

/-- Subtracting `discreteMomentProj Q s f` on `Q` and rescaling by
`((1 + C) * M * |Q|^{1/p - 1/q})⁻¹` yields a discrete `(p, q, s)`-atom on `Q`,
for finite `1 ≤ q < ⊤` with `C` from `exists_lq_bound_discreteMomentProj`. -/
lemma isDiscreteHardyAtomOn_sub_discreteMomentProj_finite {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (hqtop : q ≠ ⊤) (hadm : IsAdmissibleAtomParams N p q s) {Q : DiscreteCube N}
    {f : (Fin N → ℤ) → ℝ} {C M : ℝ}
    (hC : (∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q.toReal) ^ (1 / q.toReal) ≤
      C * (∑ k ∈ Q.toFinset, |f k| ^ q.toReal) ^ (1 / q.toReal))
    (hC_pos : 0 < C) (hM_pos : 0 < M)
    (hf_bnd : (∑ k ∈ Q.toFinset, |f k| ^ q.toReal) ^ (1 / q.toReal) ≤ M) :
    IsDiscreteHardyAtomOn p q s Q fun k =>
      if k ∈ Q.toFinset then
        ((1 + C) * M * (Q.card : ℝ) ^ (p⁻¹ - q.toReal⁻¹))⁻¹ * (f k - discreteMomentProj Q s f k)
      else 0 := by
  let scale : ℝ := (1 + C) * M * (Q.card : ℝ) ^ (p⁻¹ - q.toReal⁻¹)
  have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr Q.card_pos
  have hscale_pos : 0 < scale := by positivity
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hadm.2.2.1)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hq_ge1 : 1 ≤ q.toReal := by
    have := ENNReal.toReal_mono hqtop hadm.2.2.1
    simpa using this
  refine isDiscreteHardyAtomOn_iff_finset.mpr ⟨hadm, fun k hk => by simp [hk], ?_, ?_⟩
  · simp only [hqtop, ↓reduceIte]
    have htri :
        (∑ k ∈ Q.toFinset, |f k - discreteMomentProj Q s f k| ^ q.toReal) ^ (1 / q.toReal) ≤
          (∑ k ∈ Q.toFinset, |f k| ^ q.toReal) ^ (1 / q.toReal) +
            (∑ k ∈ Q.toFinset, |discreteMomentProj Q s f k| ^ q.toReal) ^ (1 / q.toReal) := by
      have h := Real.Lp_add_le Q.toFinset f (fun k => -discreteMomentProj Q s f k) hq_ge1
      simpa [sub_eq_add_neg, abs_neg, one_div] using h
    have hdiff_bnd :
        (∑ k ∈ Q.toFinset, |f k - discreteMomentProj Q s f k| ^ q.toReal) ^ (1 / q.toReal) ≤
          (1 + C) * M := by
      calc
        (∑ k ∈ Q.toFinset, |f k - discreteMomentProj Q s f k| ^ q.toReal) ^ (1 / q.toReal)
          ≤ (∑ k ∈ Q.toFinset, |f k| ^ q.toReal) ^ (1 / q.toReal) +
              C * (∑ k ∈ Q.toFinset, |f k| ^ q.toReal) ^ (1 / q.toReal) :=
            le_trans htri (add_le_add le_rfl hC)
        _ = (1 + C) * (∑ k ∈ Q.toFinset, |f k| ^ q.toReal) ^ (1 / q.toReal) := by ring
        _ ≤ (1 + C) * M := mul_le_mul_of_nonneg_left hf_bnd (by linarith)
    have hnorm_eq :
        (∑ k ∈ Q.toFinset,
            |if k ∈ Q.toFinset then scale⁻¹ * (f k - discreteMomentProj Q s f k) else 0| ^
              q.toReal) ^ (1 / q.toReal) =
          scale⁻¹ *
            (∑ k ∈ Q.toFinset, |f k - discreteMomentProj Q s f k| ^ q.toReal) ^ (1 / q.toReal) := by
      have hsum_eq :
          ∑ k ∈ Q.toFinset,
              |if k ∈ Q.toFinset then scale⁻¹ * (f k - discreteMomentProj Q s f k) else 0| ^
                q.toReal =
            (scale⁻¹) ^ q.toReal *
              ∑ k ∈ Q.toFinset, |f k - discreteMomentProj Q s f k| ^ q.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [hk, ↓reduceIte, abs_mul, abs_of_pos (inv_pos.mpr hscale_pos)]
        exact Real.mul_rpow (inv_nonneg.mpr (le_of_lt hscale_pos)) (abs_nonneg _)
      rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one]
    rw [hnorm_eq]
    calc
      scale⁻¹ * (∑ k ∈ Q.toFinset, |f k - discreteMomentProj Q s f k| ^ q.toReal) ^ (1 / q.toReal)
        ≤ scale⁻¹ * ((1 + C) * M) := mul_le_mul_of_nonneg_left hdiff_bnd (by positivity)
      _ = (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) := by
          dsimp [scale]
          rw [show q.toReal⁻¹ - p⁻¹ = -(p⁻¹ - q.toReal⁻¹) by ring,
            Real.rpow_neg (le_of_lt hcard_pos)]
          have h1C : (1 + C) ≠ 0 := by linarith
          have hM0 : M ≠ 0 := ne_of_gt hM_pos
          field_simp [h1C, hM0]
  · intro P hP
    have horth := discreteMomentProj_orthogonal Q s f hP
    calc
      ∑ k ∈ Q.toFinset,
          (if k ∈ Q.toFinset then scale⁻¹ * (f k - discreteMomentProj Q s f k) else 0) *
            discretePolyEval P k
        = ∑ k ∈ Q.toFinset,
            scale⁻¹ * ((f k - discreteMomentProj Q s f k) * discretePolyEval P k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [hk, ↓reduceIte, mul_assoc]
      _ = scale⁻¹ *
            ∑ k ∈ Q.toFinset, (f k - discreteMomentProj Q s f k) * discretePolyEval P k := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [horth, mul_zero]

/-! ### Explicit finite-difference atom witness -/

private lemma finDiff_binomial_pow_eq_zero :
    ∀ (m d : ℕ), d < m →
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (j : ℝ) ^ d = 0 := by
  intro m d hd
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    cases d with
    | zero =>
      cases m with
      | zero => simp at hd
      | succ m' =>
        have hbin := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero m')
        have hbinR :
            ∑ j ∈ Finset.range (m' + 2), (-1 : ℝ) ^ j * (Nat.choose (m' + 1) j : ℝ) = 0 := by
          exact_mod_cast hbin
        simpa using hbinR
    | succ d' =>
      cases m with
      | zero => simp at hd
      | succ m' =>
        have hd'_lt : d' < m' := Nat.lt_of_succ_lt_succ hd
        have hsplit :
            ∑ j ∈ Finset.range (m' + 2),
                (-1 : ℝ) ^ j * (Nat.choose (m' + 1) j : ℝ) * (j : ℝ) ^ (d' + 1) =
              ∑ j ∈ Finset.range (m' + 1),
                (-1 : ℝ) ^ (j + 1) * ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' j : ℝ) *
                  ((j : ℝ) + 1) ^ d' := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d'), mul_zero, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hch_nat : ∀ n k : ℕ,
              (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
            intro n
            induction n with
            | zero =>
              intro k; cases k with
              | zero => simp
              | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
            | succ n ihn =>
              intro k
              cases k with
              | zero => simp
              | succ k =>
                have h1 := ihn k
                have h2 := ihn (k + 1)
                rw [Nat.choose_succ_succ (n + 1) (k + 1)]
                have hid :
                    (k + 1 + 1) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1)) =
                      (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) +
                        (k + 1 + 1) * Nat.choose (n + 1) (k + 1 + 1) := by ring
                rw [hid, h1, h2, Nat.choose_succ_succ n k]
                ring
          have hch :
              ((j + 1 : ℕ) : ℝ) * (Nat.choose (m' + 1) (j + 1) : ℝ) =
                ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' j : ℝ) := by
            exact_mod_cast hch_nat m' j
          have hch' :
              ((j : ℝ) + 1) * (Nat.choose (m' + 1) (j + 1) : ℝ) =
                ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' j : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using hch
          push_cast at hch' ⊢
          calc
            (-1 : ℝ) ^ (j + 1) * (Nat.choose (m' + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) ^ (d' + 1)
              = (-1 : ℝ) ^ (j + 1) * (((j : ℝ) + 1) * (Nat.choose (m' + 1) (j + 1) : ℝ)) *
                  ((j : ℝ) + 1) ^ d' := by ring
            _ = (-1 : ℝ) ^ (j + 1) * ((m' : ℝ) + 1) * (Nat.choose m' j : ℝ) *
                  ((j : ℝ) + 1) ^ d' := by rw [hch']; ring
        rw [hsplit]
        have hbinom :
            ∀ j : ℕ, ((j : ℝ) + 1) ^ d' =
              ∑ r ∈ Finset.range (d' + 1), (Nat.choose d' r : ℝ) * (j : ℝ) ^ r := by
          intro j
          have hp := add_pow (j : ℝ) (1 : ℝ) d'
          simp only [one_pow, mul_one] at hp
          rw [hp]
          refine Finset.sum_congr rfl fun r _ => mul_comm _ _
        simp_rw [hbinom, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_le : r ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hr_lt : r < m' := lt_of_le_of_lt hr_le hd'_lt
        have hsum_r := ih r (Nat.lt_succ_of_le hr_le) m' hr_lt
        calc
          ∑ j ∈ Finset.range (m' + 1),
              (-1 : ℝ) ^ (j + 1) * ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' j : ℝ) *
                ((Nat.choose d' r : ℝ) * (j : ℝ) ^ r)
            = -((m' + 1 : ℕ) : ℝ) * (Nat.choose d' r : ℝ) *
                ∑ j ∈ Finset.range (m' + 1),
                  (-1 : ℝ) ^ j * (Nat.choose m' j : ℝ) * (j : ℝ) ^ r := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [pow_succ]
                ring
          _ = 0 := by rw [hsum_r, mul_zero]

/-- Explicit nonzero discrete $(p, q, s)$-atom supported on `{0, ..., s + 1} × {0}^{N - 1}`
for every `N ≥ 1` and every admissible `(N, p, q, s)`. -/
theorem exists_discreteHardyAtom {N : ℕ} (hN : 0 < N) {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p q s) :
    ∃ a : (Fin N → ℤ) → ℝ, a ≠ 0 ∧ IsDiscreteHardyAtom p q s a := by
  let Q := DiscreteCube.std N (s + 2) (Nat.succ_pos _)
  let i₀ : Fin N := ⟨0, hN⟩
  let base : (Fin N → ℤ) → ℝ := fun k =>
    if (∀ i : Fin N, i ≠ i₀ → k i = 0) ∧ 0 ≤ k i₀ ∧ k i₀ ≤ (s + 1 : ℤ) then
      (-1 : ℝ) ^ (k i₀).toNat * (Nat.choose (s + 1) (k i₀).toNat : ℝ)
    else 0
  let c : ℝ := (2 ^ (s + 1) : ℝ)⁻¹ * (Q.card : ℝ) ^ (-p⁻¹)
  let a : (Fin N → ℤ) → ℝ := fun k => c * base k
  have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr Q.card_pos
  have hc_pos : 0 < c :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hcard_pos _)
  have hbase_zero : base 0 = 1 := by
    have hs_nn : (0 : ℤ) ≤ (s + 1 : ℤ) := by omega
    simp [base, hs_nn]
  refine ⟨a, ?_, Q, isDiscreteHardyAtomOn_iff_finset.mpr ⟨hadm, ?_, ?_, ?_⟩⟩
  · intro h0
    have := congrFun h0 0
    simp only [a, hbase_zero, mul_one, Pi.zero_apply] at this
    exact (ne_of_gt hc_pos) this
  · intro k hk
    dsimp [a, base]
    by_cases hcond : (∀ i : Fin N, i ≠ i₀ → k i = 0) ∧ 0 ≤ k i₀ ∧ k i₀ ≤ (s + 1 : ℤ)
    · exfalso
      apply hk
      rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_std_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi; omega
      · rw [hcond.1 i hi]; omega
    · simp [hcond]
  · have hbase_abs : ∀ k, |base k| ≤ 2 ^ (s + 1) := by
      intro k
      dsimp [base]
      split_ifs with hcond
      · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        have hch : Nat.choose (s + 1) (k i₀).toNat ≤ 2 ^ (s + 1) := by
          have := Nat.sum_range_choose (s + 1)
          have hmem : (k i₀).toNat ∈ Finset.range (s + 2) := by
            rw [Finset.mem_range]
            omega
          calc
            Nat.choose (s + 1) (k i₀).toNat
              ≤ ∑ j ∈ Finset.range (s + 2), Nat.choose (s + 1) j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
            _ = 2 ^ (s + 1) := this
        exact_mod_cast hch
      · simp
    have ha_abs : ∀ k, |a k| ≤ (Q.card : ℝ) ^ (-p⁻¹) := by
      intro k
      dsimp [a]
      rw [abs_mul, abs_of_pos hc_pos]
      calc
        c * |base k| ≤ c * 2 ^ (s + 1) := mul_le_mul_of_nonneg_left (hbase_abs k) (le_of_lt hc_pos)
        _ = (Q.card : ℝ) ^ (-p⁻¹) := by
          dsimp [c]
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    by_cases hqtop : q = ⊤
    · subst hqtop
      simp only [↓reduceIte]
      intro k _; exact ha_abs k
    · simp only [hqtop, ↓reduceIte]
      have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hadm.2.2.1)) hqtop
      have hsum :
          ∑ k ∈ Q.toFinset, |a k| ^ q.toReal ≤
            (Q.card : ℝ) * ((Q.card : ℝ) ^ (-p⁻¹)) ^ q.toReal := by
        calc
          ∑ k ∈ Q.toFinset, |a k| ^ q.toReal
            ≤ ∑ _k ∈ Q.toFinset, ((Q.card : ℝ) ^ (-p⁻¹)) ^ q.toReal :=
              Finset.sum_le_sum fun k _ =>
                Real.rpow_le_rpow (abs_nonneg _) (ha_abs k) (le_of_lt hq_pos)
          _ = (Q.card : ℝ) * ((Q.card : ℝ) ^ (-p⁻¹)) ^ q.toReal := by
              rw [Finset.sum_const, nsmul_eq_mul, ← DiscreteCube.card_eq_finset_card]
      calc
        (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) ^ (1 / q.toReal)
          ≤ ((Q.card : ℝ) * ((Q.card : ℝ) ^ (-p⁻¹)) ^ q.toReal) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              hsum (one_div_nonneg.mpr (le_of_lt hq_pos))
        _ = (Q.card : ℝ) ^ (1 / q.toReal) * (Q.card : ℝ) ^ (-p⁻¹) := by
            rw [Real.mul_rpow (le_of_lt hcard_pos) (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (Real.rpow_nonneg (le_of_lt hcard_pos) _),
              mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one]
        _ = (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) := by
            rw [← Real.rpow_add hcard_pos, one_div, sub_eq_add_neg]
  · intro P hP
    let pt : ℕ → Fin N → ℤ := fun j i => if i = i₀ then (j : ℤ) else 0
    have hpt_inj : Function.Injective pt := by
      intro j₁ j₂ h
      have := congrFun h i₀
      simpa [pt] using this
    let S_line : Finset (Fin N → ℤ) := (Finset.range (s + 2)).image pt
    have hS_sub : S_line ⊆ Q.toFinset := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_std_iff]
      intro i
      have hj' : j < s + 2 := Finset.mem_range.mp hj
      by_cases hi : i = i₀
      · subst hi; simp [pt]; omega
      · simp only [pt, hi, ↓reduceIte]; constructor <;> omega
    have ha_out : ∀ k ∈ Q.toFinset, k ∉ S_line → a k = 0 := by
      intro k _ hkS
      dsimp [a, base]
      by_cases hcond : (∀ i : Fin N, i ≠ i₀ → k i = 0) ∧ 0 ≤ k i₀ ∧ k i₀ ≤ (s + 1 : ℤ)
      · exfalso
        apply hkS
        refine Finset.mem_image.mpr ⟨(k i₀).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [pt]; omega
        · simp [pt, hi, hcond.1 i hi]
      · simp [hcond]
    have hsum_reduce :
        ∑ k ∈ Q.toFinset, a k * discretePolyEval P k =
          ∑ j ∈ Finset.range (s + 2), a (pt j) * discretePolyEval P (pt j) := by
      calc
        ∑ k ∈ Q.toFinset, a k * discretePolyEval P k
          = ∑ k ∈ S_line, a k * discretePolyEval P k := by
            symm
            exact Finset.sum_subset hS_sub fun k hk hkS => by simp [ha_out k hk hkS]
        _ = ∑ j ∈ Finset.range (s + 2), a (pt j) * discretePolyEval P (pt j) := by
            exact Finset.sum_image (fun j₁ _ j₂ _ h => hpt_inj h)
    rw [hsum_reduce]
    have ha_pt : ∀ j : ℕ, j < s + 2 →
        a (pt j) = c * ((-1 : ℝ) ^ j * (Nat.choose (s + 1) j : ℝ)) := by
      intro j hj
      have hcond : (∀ i : Fin N, i ≠ i₀ → pt j i = 0) ∧ 0 ≤ pt j i₀ ∧ pt j i₀ ≤ (s + 1 : ℤ) := by
        refine ⟨fun i hi => by simp [pt, hi], by simp [pt], by simp [pt]; omega⟩
      dsimp [a, base]
      rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      simp [pt]
    have hexpand :
        ∀ j : ℕ, discretePolyEval P (pt j) =
          ∑ e ∈ P.support, P.coeff e * ∏ i : Fin N, (pt j i : ℝ) ^ e i := by
      intro j
      rw [discretePolyEval_apply]
      conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    calc
      ∑ j ∈ Finset.range (s + 2), a (pt j) * discretePolyEval P (pt j)
        = ∑ j ∈ Finset.range (s + 2),
            (c * ((-1 : ℝ) ^ j * (Nat.choose (s + 1) j : ℝ))) *
              ∑ e ∈ P.support, P.coeff e * ∏ i : Fin N, (pt j i : ℝ) ^ e i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [ha_pt j (Finset.mem_range.mp hj), hexpand j]
      _ = ∑ j ∈ Finset.range (s + 2), ∑ e ∈ P.support,
            c * P.coeff e * ((-1 : ℝ) ^ j * (Nat.choose (s + 1) j : ℝ)) *
              ∏ i : Fin N, (pt j i : ℝ) ^ e i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
      _ = ∑ e ∈ P.support, ∑ j ∈ Finset.range (s + 2),
            c * P.coeff e * ((-1 : ℝ) ^ j * (Nat.choose (s + 1) j : ℝ)) *
              ∏ i : Fin N, (pt j i : ℝ) ^ e i := by
          rw [Finset.sum_comm]
      _ = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          by_cases hother : ∀ i : Fin N, i ≠ i₀ → e i = 0
          · have hprod_j : ∀ j : ℕ, ∏ i : Fin N, (pt j i : ℝ) ^ e i = (j : ℝ) ^ e i₀ := by
              intro j
              rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin N => (pt j i : ℝ) ^ e i)
                (Finset.mem_univ i₀)]
              have hrest :
                  ∏ i ∈ Finset.univ.erase i₀, (pt j i : ℝ) ^ e i = 1 := by
                refine Finset.prod_eq_one fun i hi => ?_
                have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
                simp [pt, hne, hother i hne]
              rw [hrest, mul_one]
              simp [pt]
            have hdeg_e : e i₀ < s + 1 := by
              have h1 : e i₀ ≤ e.sum (fun _ v => v) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
              have h2 : e.sum (fun _ v => v) ≤ P.totalDegree := MvPolynomial.le_totalDegree he
              have h3 : P.totalDegree ≤ s := hP
              omega
            have hvan := finDiff_binomial_pow_eq_zero (s + 1) (e i₀) hdeg_e
            calc
              ∑ j ∈ Finset.range (s + 2),
                  c * P.coeff e * ((-1 : ℝ) ^ j * (Nat.choose (s + 1) j : ℝ)) *
                    ∏ i : Fin N, (pt j i : ℝ) ^ e i
                = c * P.coeff e *
                    ∑ j ∈ Finset.range (s + 2),
                      (-1 : ℝ) ^ j * (Nat.choose (s + 1) j : ℝ) * (j : ℝ) ^ e i₀ := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [hprod_j j]
                    ring
              _ = 0 := by rw [hvan, mul_zero]
          · have hex : ∃ i : Fin N, i ≠ i₀ ∧ e i ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hother fun i hi => hall i hi
            rcases hex with ⟨i₁, hi₁_ne, he_ne⟩
            refine Finset.sum_eq_zero fun j _ => ?_
            have hzero : ∏ i : Fin N, (pt j i : ℝ) ^ e i = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
              simp [pt, hi₁_ne, he_ne]
            rw [hzero, mul_zero]

end PaperLib.DiscreteHardy
