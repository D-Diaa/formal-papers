module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.Defs
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentOperators

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.HarerZagier
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic

/-!
# Harer--Zagier One-Vertex Bernoulli Evaluation for Cell-Graph Laurent Polynomials

This module proves the one-vertex evaluation theorem for symmetric odd-or-constant Laurent
polynomials encoding the genus-$g$ cell-graph generating series $\mathcal{F}_{g,1}(u)$ under the
Catalan spectral change of variables $t(u) = -(1 + z(u))(1 - z(u))^{-1}$:
$$\mathrm{ev}_1(F) = (-1)^1 \chi(\mathcal{M}_{g,1}) = \frac{B_{2g}}{2g}$$
for every genus $g \ge 1$, under standard Lean axioms.

## Main results

* `PaperLib.CellGraph.evalLaurentAtOne_oneVertex_eq_bernoulli`: if $F \in \mathbb{Q}[t^{\pm 1}]$
  satisfies $\mathrm{ev}_u(F) = \mathcal{F}_{g,1}(u)$, has only constant and odd exponents,
  vanishes at $t = -1$, and is invariant under $t \mapsto t^{-1}$, then
  `evalLaurentAtOne F = (-1 : ℚ) ^ 1 * moduliCurveEulerChar g 1` for every `1 ≤ g`.
* `PaperLib.CellGraph.evalLaurentAtOne_oneVertex_eq_bernoulli_div`: explicit Bernoulli form
  `evalLaurentAtOne F = bernoulli (2 * g) / (2 * (g : ℚ))`.

## References

* J. Harer and D. Zagier, *The Euler characteristic of the moduli space of curves*, Invent. Math.
  **85** (1986), 457–485.
* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339, Theorem 5.1.
-/

public section

open Finset
open scoped Nat

namespace PaperLib.CellGraph

/-! ### 1. Univariate Laurent Expansion in `-(t + t⁻¹) / 2` -/

/-- The symmetric Laurent generator $w = -\frac{1}{2}(t + t^{-1}) \in \mathbb{Q}[t^{\pm 1}]$. -/
private noncomputable def symLaurentGen : LaurentPoly 1 :=
  -(1 / 2 : ℚ) • (laurentVar 0 + laurentInvVar 0)

private lemma invVarsLaurent_symLaurentGen : invVarsLaurent 1 symLaurentGen = symLaurentGen := by
  simp [symLaurentGen, invVarsLaurent_laurentVar, invVarsLaurent_laurentInvVar, add_comm]

private lemma evalLaurentAtOne_symLaurentGen : evalLaurentAtOne symLaurentGen = -1 := by
  simp only [symLaurentGen, map_smul, map_add, evalLaurentAtOne_laurentVar,
    evalLaurentAtOne_laurentInvVar, smul_eq_mul]
  norm_num

private lemma evalLaurentAtOne_laurentEvalVar_negOne_symLaurentGen :
    evalLaurentAtOne (laurentEvalVar 0 (-1) symLaurentGen) = 1 := by
  simp only [symLaurentGen, map_smul, map_add, laurentEvalVar_laurentVar_self,
    laurentEvalVar_laurentInvVar_self, AlgHom.commutes, smul_eq_mul, Units.val_neg, Units.val_one,
    inv_neg, inv_one, Algebra.algebraMap_self, RingHom.id_apply]
  norm_num

private lemma hasLaurentDegLE_symLaurentGen_pow (n : ℕ) :
    HasLaurentDegLE n (symLaurentGen ^ n) := by
  have h1 : HasLaurentDegLE 1 symLaurentGen :=
    hasLaurentDegLE_smul _ (hasLaurentDegLE_add (hasLaurentDegLE_var 0) (hasLaurentDegLE_invVar 0))
  induction n with
  | zero => simpa using (hasLaurentDegLE_natCast (n := 1) 1)
  | succ n ih => rw [pow_succ]; exact hasLaurentDegLE_mul ih h1

private lemma fin1_finsupp_eq_single (e : Fin 1 →₀ ℤ) : e = Finsupp.single 0 (e 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private lemma coeff_mul_single_zero (F : LaurentPoly 1) (m k : ℤ) :
    (F * AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) m) 1).coeff (Finsupp.single 0 k) =
      F.coeff (Finsupp.single 0 (k - m)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
  | single e c =>
    rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single]
    have hiff : e + Finsupp.single 0 m = Finsupp.single 0 k ↔ e = Finsupp.single 0 (k - m) := by
      constructor
      · intro h
        refine Finsupp.ext fun i ↦ ?_
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h0 := DFunLike.congr_fun h 0
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0 ⊢; omega
      · intro h; rw [h]
        refine Finsupp.ext fun i ↦ ?_
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
    by_cases h : e = Finsupp.single 0 (k - m)
    · rw [hiff.mpr h, h, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm fun heq ↦ h (hiff.mp heq)),
        Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma coeff_eq_zero_of_hasLaurentDegLE {D : ℕ} {F : LaurentPoly 1}
    (hF : HasLaurentDegLE D F) {k : ℤ} (hk : D < k.natAbs) :
    F.coeff (Finsupp.single 0 k) = 0 := by
  by_contra hne
  have hle := (hasLaurentDegLE_iff D F).mp hF _ (Finsupp.mem_support_iff.mpr hne)
  rw [expAbsDeg_single] at hle; omega

private lemma coeff_symLaurentGen_pow_top (n : ℕ) :
    (symLaurentGen ^ n).coeff (Finsupp.single 0 (n : ℤ)) = (-(1 / 2 : ℚ)) ^ n := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    have hstep : symLaurentGen ^ (n + 1) =
        -(1 / 2 : ℚ) • (symLaurentGen ^ n * laurentVar 0 +
          symLaurentGen ^ n * laurentInvVar 0) := by
      rw [pow_succ, symLaurentGen, mul_smul_comm, mul_add]
    rw [hstep, laurentVar_eq_single, laurentInvVar_eq_single, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_add, Finsupp.smul_apply, Finsupp.add_apply,
      coeff_mul_single_zero, coeff_mul_single_zero,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) - (-1) = ((n + 2 : ℕ) : ℤ) by omega, ih,
      coeff_eq_zero_of_hasLaurentDegLE (hasLaurentDegLE_symLaurentGen_pow n) (by omega),
      add_zero, smul_eq_mul, pow_succ']

private lemma isOddOrConstInVar_symLaurentGen_pow_odd (r : ℕ) :
    IsOddOrConstInVar 0 (symLaurentGen ^ (2 * r + 1)) := by
  have hsingle_eq : ∀ {a b : Fin 1 →₀ ℤ} {c : ℚ},
      a ∈ (AddMonoidAlgebra.single b c).coeff.support → a = b := fun h ↦ by
    rw [AddMonoidAlgebra.coeff_single] at h
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h)
  have hsq : IsEvenInVar 0 (symLaurentGen ^ 2) := by
    rw [sq, symLaurentGen, smul_mul_smul_comm]
    refine isEvenInVar_smul _ ?_
    have hexp : (laurentVar (0 : Fin 1) + laurentInvVar 0) * (laurentVar 0 + laurentInvVar 0) =
        laurentVar 0 ^ 2 + (2 : ℚ) • (1 : LaurentPoly 1) + laurentInvVar 0 ^ 2 := by
      rw [two_smul]
      linear_combination laurentVar_mul_laurentInvVar (0 : Fin 1) +
        laurentInvVar_mul_laurentVar (0 : Fin 1)
    rw [hexp]
    refine isEvenInVar_add (isEvenInVar_add ?_ (isEvenInVar_smul _ ?_)) ?_
    · rw [laurentVar_sq_eq, isEvenInVar_iff]; intro e he; rw [hsingle_eq he]; simp
    · rw [AddMonoidAlgebra.one_def, isEvenInVar_iff]; intro e he; rw [hsingle_eq he]; simp
    · rw [laurentInvVar_sq_eq, isEvenInVar_iff]; intro e he; rw [hsingle_eq he]; exact ⟨-1, by simp⟩
  have heven_pow : ∀ k : ℕ, IsEvenInVar 0 ((symLaurentGen ^ 2) ^ k) := by
    intro k; induction k with
    | zero =>
      rw [pow_zero, AddMonoidAlgebra.one_def, isEvenInVar_iff]
      intro e he; rw [hsingle_eq he]; simp
    | succ k ih => rw [pow_succ]; exact isEvenInVar_mul ih hsq
  rw [isOddOrConstInVar_iff, show symLaurentGen ^ (2 * r + 1) =
    symLaurentGen * (symLaurentGen ^ 2) ^ r by rw [pow_succ', pow_mul]]
  intro e he
  refine Or.inr ?_
  let B : LaurentPoly 1 := (symLaurentGen ^ 2) ^ r
  have heB : e ∈ (symLaurentGen * B).coeff.support := he
  rw [laurentPoly_eq_sum_single symLaurentGen, laurentPoly_eq_sum_single B,
    Finsupp.sum, Finsupp.sum, Finset.sum_mul] at heB
  obtain ⟨a, ha, he1⟩ := mem_support_finset_sum heB
  rw [Finset.mul_sum] at he1
  obtain ⟨b, hb, he2⟩ := mem_support_finset_sum he1
  rw [AddMonoidAlgebra.single_mul_single] at he2
  rw [hsingle_eq he2, Finsupp.add_apply]
  have ha_odd : Odd (a 0) := by
    rw [symLaurentGen, AddMonoidAlgebra.coeff_smul] at ha
    have ha' : a ∈ (laurentVar (0 : Fin 1) + laurentInvVar 0).coeff.support :=
      Finsupp.support_smul ha
    rw [AddMonoidAlgebra.coeff_add] at ha'
    rcases Finset.mem_union.mp (Finsupp.support_add ha') with h1 | h2
    · rw [laurentVar_eq_single] at h1; rw [hsingle_eq h1]; simp
    · rw [laurentInvVar_eq_single] at h2; rw [hsingle_eq h2]; exact ⟨-1, by simp⟩
  exact ha_odd.add_even ((isEvenInVar_iff 0 B).mp (heven_pow r) b hb)

private lemma coeff_invVarsLaurent (F : LaurentPoly 1) (e : Fin 1 →₀ ℤ) :
    (invVarsLaurent 1 F).coeff e = F.coeff (-e) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
  | single a c =>
    rw [invVarsLaurent_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : -a = e
    · subst h; rw [neg_neg, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h),
        Finsupp.single_eq_of_ne (Ne.symm fun heq ↦ h (by rw [heq, neg_neg]))]

private lemma sym_odd_laurent_decomp_aux (R : ℕ) :
    ∀ F : LaurentPoly 1, HasLaurentDegLE (2 * R) F → IsOddOrConstInVar 0 F →
      invVarsLaurent 1 F = F →
      ∃ (d₀ : ℚ) (c : ℕ → ℚ),
        F = d₀ • (1 : LaurentPoly 1) + ∑ r ∈ Finset.range R, c r • symLaurentGen ^ (2 * r + 1) := by
  induction R with
  | zero =>
    intro F hdeg _ _
    refine ⟨F.coeff 0, fun _ ↦ 0, ?_⟩
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    ext e
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.coeff_single,
      smul_eq_mul, mul_one]
    by_cases he : e = 0
    · subst he; simp
    · rw [Finsupp.single_eq_of_ne he]
      have h0 : (e 0).natAbs ≠ 0 := fun hz ↦ he <| by
        rw [fin1_finsupp_eq_single e, Int.natAbs_eq_zero.mp hz]; simp
      rw [fin1_finsupp_eq_single e]; exact coeff_eq_zero_of_hasLaurentDegLE hdeg (by omega)
  | succ R ih =>
    intro F hdeg hodd hinv
    let cR : ℚ := (-2 : ℚ) ^ (2 * R + 1) * F.coeff (Finsupp.single 0 ((2 * R + 1 : ℕ) : ℤ))
    let G : LaurentPoly 1 := F + (-cR) • symLaurentGen ^ (2 * R + 1)
    have hGodd : IsOddOrConstInVar 0 G :=
      isOddOrConstInVar_add hodd
        (isOddOrConstInVar_smul _ (isOddOrConstInVar_symLaurentGen_pow_odd R))
    have hGinv : invVarsLaurent 1 G = G := by
      simp only [G, map_add, map_smul, map_pow, hinv, invVarsLaurent_symLaurentGen]
    have hGtop : G.coeff (Finsupp.single 0 ((2 * R + 1 : ℕ) : ℤ)) = 0 := by
      simp only [G, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, Finsupp.add_apply,
        Finsupp.smul_apply, coeff_symLaurentGen_pow_top, smul_eq_mul, cR]
      have hmul : (-2 : ℚ) ^ (2 * R + 1) * (-(1 / 2 : ℚ)) ^ (2 * R + 1) = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination -F.coeff (Finsupp.single 0 ((2 * R + 1 : ℕ) : ℤ)) * hmul
    have hGneg : G.coeff (Finsupp.single 0 (-((2 * R + 1 : ℕ) : ℤ))) = 0 := by
      have hneg_eq : Finsupp.single (0 : Fin 1) (-((2 * R + 1 : ℕ) : ℤ)) =
          -(Finsupp.single (0 : Fin 1) ((2 * R + 1 : ℕ) : ℤ)) :=
        Finsupp.ext fun i ↦ by fin_cases i; simp
      rw [hneg_eq, ← coeff_invVarsLaurent G, hGinv, hGtop]
    have hGdeg : HasLaurentDegLE (2 * R) G := by
      rw [hasLaurentDegLE_iff]; intro e he
      have hGdeg2 : HasLaurentDegLE (2 * (R + 1)) G := hasLaurentDegLE_add hdeg
        (hasLaurentDegLE_smul _
          (hasLaurentDegLE_mono (by omega) (hasLaurentDegLE_symLaurentGen_pow (2 * R + 1))))
      have hle2 : (e 0).natAbs ≤ 2 * (R + 1) := by
        simpa [expAbsDeg_eq_sum] using (hasLaurentDegLE_iff _ G).mp hGdeg2 e he
      have hne2 : (e 0).natAbs ≠ 2 * R + 2 := fun heq ↦ by
        rcases (isOddOrConstInVar_iff 0 G).mp hGodd e he with h0 | ⟨k, hk⟩
        · rw [h0] at heq; simp at heq
        · omega
      have hne1 : (e 0).natAbs ≠ 2 * R + 1 := fun heq ↦ by
        have hnz : G.coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
        rw [fin1_finsupp_eq_single e] at hnz
        rcases Int.natAbs_eq (e 0) with hpos | hneg
        · rw [heq] at hpos; rw [hpos] at hnz; exact hnz hGtop
        · rw [heq] at hneg; rw [hneg] at hnz; exact hnz hGneg
      rw [expAbsDeg_eq_sum, Fin.sum_univ_one]; omega
    obtain ⟨d₀, c, hGeq⟩ := ih G hGdeg hGodd hGinv
    refine ⟨d₀, fun r ↦ if r = R then cR else c r, ?_⟩
    have hsum : ∑ r ∈ Finset.range (R + 1),
        (if r = R then cR else c r) • symLaurentGen ^ (2 * r + 1) =
        (∑ r ∈ Finset.range R, c r • symLaurentGen ^ (2 * r + 1)) +
          cR • symLaurentGen ^ (2 * R + 1) := by
      rw [Finset.sum_range_succ, ite_eq_left rfl]
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr; rw [ite_eq_right (by omega)]
    rw [hsum, ← add_assoc, ← hGeq]; simp [G, neg_smul]

/-! ### 2. Central Binomial Power Series and Expansion of `-(t(u) + t(u)⁻¹) / 2` -/

/-- The symmetric spectral power series $S(u) = -\frac{1}{2}(t(u) + t(u)^{-1})$. -/
private noncomputable def symSeries : PowerSeries ℚ :=
  -(1 / 2 : ℚ) • ((catalanTUnitUnivar : PowerSeries ℚ) +
    ((catalanTUnitUnivar⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ))

/-- The central binomial power series $B(y) = \sum_{m=0}^\infty \binom{2m}{m} y^m$. -/
private noncomputable def centralBinomSeries : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ ((2 * m).choose m : ℚ)

private lemma mul_symSeries :
    (1 - catalanOddSeries ^ 2) * symSeries = 1 + catalanOddSeries ^ 2 := by
  have h1 := mul_catalanTUnitUnivar.1
  have h2 := mul_catalanTUnitUnivar.2
  have hsum : (1 - catalanOddSeries ^ 2) *
      ((catalanTUnitUnivar : PowerSeries ℚ) +
        ((catalanTUnitUnivar⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) =
      -(2 : ℚ) • (1 + catalanOddSeries ^ 2) := by
    calc (1 - catalanOddSeries ^ 2) *
          ((catalanTUnitUnivar : PowerSeries ℚ) +
            ((catalanTUnitUnivar⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ))
        = (1 + catalanOddSeries) * ((1 - catalanOddSeries) * (catalanTUnitUnivar : PowerSeries ℚ)) +
          (1 - catalanOddSeries) *
            ((1 + catalanOddSeries) *
              ((catalanTUnitUnivar⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) := by ring
      _ = (1 + catalanOddSeries) * -(1 + catalanOddSeries) +
          (1 - catalanOddSeries) * -(1 - catalanOddSeries) := by rw [h1, h2]
      _ = -(2 : ℚ) • (1 + catalanOddSeries ^ 2) := by rw [neg_smul, two_smul]; ring
  rw [symSeries, mul_smul_comm, hsum, smul_smul]; norm_num

private lemma constantCoeff_symSeries : PowerSeries.constantCoeff symSeries = 1 := by
  have h := congrArg PowerSeries.constantCoeff mul_symSeries
  simp only [map_mul, map_sub, map_add, map_one, map_pow, constantCoeff_catalanOddSeries,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, add_zero, one_mul] at h
  exact h

private lemma one_sub_four_X_sq_mul_symSeries_sq :
    (1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) * symSeries ^ 2 = 1 := by
  have hz : catalanOddSeries ^ 2 =
      (PowerSeries.X : PowerSeries ℚ) ^ 2 * (1 + catalanOddSeries ^ 2) ^ 2 := by
    conv_lhs => rw [catalanOddSeries_eq]
    ring
  have hcat : (1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) *
      (1 + catalanOddSeries ^ 2) ^ 2 = (1 - catalanOddSeries ^ 2) ^ 2 := by
    rw [Algebra.smul_def, show (algebraMap ℚ (PowerSeries ℚ)) 4 = 4 from map_ofNat _ 4]
    linear_combination 4 * hz
  have hmul : (1 - catalanOddSeries ^ 2) ^ 2 *
      ((1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) * symSeries ^ 2) =
      (1 - catalanOddSeries ^ 2) ^ 2 * 1 := by
    calc (1 - catalanOddSeries ^ 2) ^ 2 *
          ((1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) * symSeries ^ 2)
        = (1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) *
            ((1 - catalanOddSeries ^ 2) * symSeries) ^ 2 := by ring
      _ = (1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) *
            (1 + catalanOddSeries ^ 2) ^ 2 := by rw [mul_symSeries]
      _ = (1 - catalanOddSeries ^ 2) ^ 2 * 1 := by rw [hcat, mul_one]
  have hunit : IsUnit ((1 - catalanOddSeries ^ 2) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [constantCoeff_catalanOddSeries]
  exact hunit.mul_left_cancel hmul

private lemma central_binom_succ_mul (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = (4 * m + 2) * (2 * m).choose m := by
  have hch1 : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    simpa [show 2 * m - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hch2 : (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial =
      (2 * (m + 1)).factorial := by
    simpa [show 2 * (m + 1) - (m + 1) = m + 1 by omega] using
      Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hmul : (m.factorial * m.factorial * (m + 1)) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) =
      (m.factorial * m.factorial * (m + 1)) * ((4 * m + 2) * (2 * m).choose m) := by
    calc (m.factorial * m.factorial * (m + 1)) * ((m + 1) * (2 * (m + 1)).choose (m + 1))
        = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
          rw [Nat.factorial_succ]; ring
      _ = (2 * (m + 1)).factorial := hch2
      _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by
          rw [hfac, ← hch1]
      _ = (m.factorial * m.factorial * (m + 1)) * ((4 * m + 2) * (2 * m).choose m) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma constantCoeff_centralBinomSeries :
    PowerSeries.constantCoeff centralBinomSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [centralBinomSeries]

private lemma one_sub_four_X_mul_deriv_centralBinomSeries :
    (1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ)) *
      PowerSeries.derivative centralBinomSeries = (2 : ℚ) • centralBinomSeries := by
  ext m
  rw [sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    PowerSeries.coeff_derivative]
  simp only [centralBinomSeries, PowerSeries.coeff_mk]
  cases m with
  | zero => rw [PowerSeries.coeff_zero_X_mul]; norm_num [Nat.choose]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [PowerSeries.coeff_mk]
    have hnat : ((m + 1 + 1 : ℕ) : ℚ) * ((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℚ) =
        ((4 * (m + 1) + 2 : ℕ) : ℚ) * ((2 * (m + 1)).choose (m + 1) : ℚ) := by
      exact_mod_cast central_binom_succ_mul (m + 1)
    push_cast at hnat ⊢; linarith

private lemma one_sub_four_X_mul_centralBinomSeries_sq :
    (1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ)) * centralBinomSeries ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · rw [PowerSeries.derivative_one, Derivation.leibniz, map_sub, PowerSeries.derivative_one,
      Derivation.map_smul, PowerSeries.derivative_X, zero_sub, PowerSeries.derivative_pow]
    have hB := one_sub_four_X_mul_deriv_centralBinomSeries
    simp only [smul_eq_mul, Algebra.smul_def, map_ofNat] at hB ⊢
    norm_num
    linear_combination 2 * centralBinomSeries * hB
  · simp [constantCoeff_centralBinomSeries]

private lemma symSeries_eq_expand_centralBinomSeries :
    symSeries = PowerSeries.expand 2 (by norm_num : 2 ≠ 0) centralBinomSeries := by
  let E : PowerSeries ℚ := PowerSeries.expand 2 (by norm_num : 2 ≠ 0) centralBinomSeries
  have hE_eq : (1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) * E ^ 2 = 1 := by
    have h := congrArg (PowerSeries.expand 2 (by norm_num : 2 ≠ 0))
      one_sub_four_X_mul_centralBinomSeries_sq
    simp only [map_mul, map_sub, map_one, map_smul, map_pow, PowerSeries.expand_X] at h
    exact h
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    simp [E, PowerSeries.constantCoeff_expand, constantCoeff_centralBinomSeries]
  have hdiff : ((1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) * (symSeries + E)) *
      (symSeries - E) = 0 := by
    linear_combination one_sub_four_X_sq_mul_symSeries_sq - hE_eq
  have hunit : IsUnit ((1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ 2) * (symSeries + E)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [constantCoeff_symSeries, hE0]
  exact sub_eq_zero.mp (hunit.mul_left_cancel (hdiff.trans (mul_zero _).symm))

private lemma coeff_X_mul_derivative (f : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative f) =
      (m : ℚ) * PowerSeries.coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private lemma centralBinomSeries_pow_recurrence (r : ℕ) :
    ((2 * r + 1 : ℕ) : ℚ) • centralBinomSeries ^ (2 * (r + 1) + 1) =
      ((2 * r + 1 : ℕ) : ℚ) • centralBinomSeries ^ (2 * r + 1) +
        (2 : ℚ) • (PowerSeries.X * PowerSeries.derivative (centralBinomSeries ^ (2 * r + 1))) := by
  have hB2 := one_sub_four_X_mul_centralBinomSeries_sq
  have hBd := one_sub_four_X_mul_deriv_centralBinomSeries
  have hunit : IsUnit (1 - (4 : ℚ) • (PowerSeries.X : PowerSeries ℚ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hunit.mul_left_cancel
  rw [PowerSeries.derivative_pow, show 2 * r + 1 - 1 = 2 * r by omega,
    show centralBinomSeries ^ (2 * (r + 1) + 1) =
      centralBinomSeries ^ (2 * r + 1) * centralBinomSeries ^ 2 by
      rw [← pow_add, show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by omega]]
  simp only [Algebra.smul_def, map_ofNat, map_natCast] at hB2 hBd ⊢
  linear_combination
    ((2 * r + 1 : ℕ) : PowerSeries ℚ) * centralBinomSeries ^ (2 * r + 1) * hB2 -
    2 * PowerSeries.X * ((2 * r + 1 : ℕ) : PowerSeries ℚ) * centralBinomSeries ^ (2 * r) * hBd

/-- The polynomial $R_r(x) = \prod_{j=0}^{r-1} \frac{2x + 2j + 1}{2j + 1} \in \mathbb{Q}[x]$. -/
private noncomputable def centralBinomPoly (r : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range r,
    Polynomial.C (((2 * j + 1 : ℕ) : ℚ)⁻¹) *
      (Polynomial.C 2 * Polynomial.X + Polynomial.C ((2 * j + 1 : ℕ) : ℚ))

private lemma centralBinomPoly_eval_zero (r : ℕ) : (centralBinomPoly r).eval 0 = 1 := by
  unfold centralBinomPoly; rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_add]
  exact inv_mul_cancel₀ (by positivity)

private lemma coeff_centralBinomSeries_pow_odd (r m : ℕ) :
    PowerSeries.coeff m (centralBinomSeries ^ (2 * r + 1)) =
      ((2 * m).choose m : ℚ) * (centralBinomPoly r).eval (m : ℚ) := by
  induction r with
  | zero => simp [centralBinomPoly, centralBinomSeries]
  | succ r ih =>
    have hrec := congrArg (PowerSeries.coeff m) (centralBinomSeries_pow_recurrence r)
    simp only [map_add, map_smul, smul_eq_mul, coeff_X_mul_derivative, ih] at hrec
    have hne : ((2 * r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hpoly : (centralBinomPoly (r + 1)).eval (m : ℚ) =
        (centralBinomPoly r).eval (m : ℚ) *
          (((2 * r + 1 : ℕ) : ℚ)⁻¹ * (2 * (m : ℚ) + ((2 * r + 1 : ℕ) : ℚ))) := by
      unfold centralBinomPoly
      rw [Finset.prod_range_succ, Polynomial.eval_mul]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hpoly]; apply mul_left_cancel₀ hne; rw [hrec]; field_simp [hne]; ring

private lemma evalLaurentInSeries_symLaurentGen :
    evalLaurentInSeries symLaurentGen = symSeries.toMvPowerSeries (0 : Fin 1) := by
  simp only [symLaurentGen, symSeries, map_smul, map_add,
    evalLaurentInSeries_laurentVar, evalLaurentInSeries_laurentInvVar, catalanTUnit_eq_map]
  rfl

private lemma exists_poly_for_oneVertex {g : ℕ} {F : LaurentPoly 1}
    (hser : evalLaurentInSeries F = cellGraphGenSeries g 1)
    (hodd : IsOddOrConstInVar 0 F)
    (hneg : laurentEvalVar 0 (-1) F = 0)
    (hinv : invVarsLaurent 1 F = F) :
    ∃ P : Polynomial ℚ,
      evalLaurentAtOne F = -2 * P.eval 0 ∧
      ∀ m : ℕ, 1 ≤ m →
        (cellGraphCount g ![2 * m] : ℚ) / (2 * (m : ℚ)) =
          ((2 * m).choose m : ℚ) * P.eval (m : ℚ) := by
  let R : ℕ := F.coeff.support.sup expAbsDeg
  have hdeg : HasLaurentDegLE (2 * R) F := (hasLaurentDegLE_iff _ F).mpr fun e he ↦
    le_trans (Finset.le_sup (f := expAbsDeg) he) (by omega)
  obtain ⟨d₀, c, hF⟩ := sym_odd_laurent_decomp_aux R F hdeg hodd hinv
  let P : Polynomial ℚ := ∑ r ∈ Finset.range R, Polynomial.C (c r) * centralBinomPoly r
  have hP0 : P.eval 0 = ∑ r ∈ Finset.range R, c r := by
    change Polynomial.evalRingHom (0 : ℚ) P = _
    simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      centralBinomPoly_eval_zero, mul_one]
  have hd₀ : d₀ + ∑ r ∈ Finset.range R, c r = 0 := by
    have h0 := congrArg (fun x ↦ evalLaurentAtOne (laurentEvalVar 0 (-1) x)) hF
    rw [hneg, map_zero] at h0
    simp only [map_add, map_smul, map_one, map_sum, map_pow,
      evalLaurentAtOne_laurentEvalVar_negOne_symLaurentGen, one_pow, smul_eq_mul, mul_one] at h0
    exact h0.symm
  have heval1 : evalLaurentAtOne F = -2 * P.eval 0 := by
    have h1 := congrArg evalLaurentAtOne hF
    simp only [map_add, map_smul, map_one, map_sum, map_pow,
      evalLaurentAtOne_symLaurentGen, smul_eq_mul, mul_one] at h1
    have hodd_pow : ∀ r : ℕ, (-1 : ℚ) ^ (2 * r + 1) = -1 := fun r ↦ by
      rw [pow_succ, pow_mul]; norm_num
    simp only [hodd_pow, mul_neg_one, Finset.sum_neg_distrib] at h1
    rw [h1, hP0]; linarith
  refine ⟨P, heval1, fun m hm ↦ ?_⟩
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * m)))
    (hser.symm.trans (congrArg evalLaurentInSeries hF))
  have hLHS : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * m)) (cellGraphGenSeries g 1) =
      (cellGraphCount g ![2 * m] : ℚ) / (2 * (m : ℚ)) := by
    rw [coeff_cellGraphGenSeries, ite_eq_left_iff.mpr fun hnot ↦
      absurd (fun i : Fin 1 ↦ by fin_cases i; simp; omega) hnot]
    have hfun : (fun i : Fin 1 ↦ (Finsupp.single (0 : Fin 1) (2 * m)) i) = ![2 * m] := by
      ext i; fin_cases i; simp
    rw [hfun, Fin.prod_univ_one]; simp
  have hRHS : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * m))
      (evalLaurentInSeries
        (d₀ • (1 : LaurentPoly 1) + ∑ r ∈ Finset.range R, c r • symLaurentGen ^ (2 * r + 1))) =
      ((2 * m).choose m : ℚ) * P.eval (m : ℚ) := by
    have hconst : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * m))
        (1 : MvPowerSeries (Fin 1) ℚ) = 0 := by
      rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun hz ↦ by
        have h0 := DFunLike.congr_fun hz 0; simp at h0; omega]
    simp only [map_add, map_smul, map_one, map_sum, hconst, smul_eq_mul, mul_zero, zero_add]
    have hterm : ∀ r : ℕ, MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * m))
        (evalLaurentInSeries (symLaurentGen ^ (2 * r + 1))) =
        ((2 * m).choose m : ℚ) * (centralBinomPoly r).eval (m : ℚ) := fun r ↦ by
      rw [map_pow, evalLaurentInSeries_symLaurentGen, ← map_pow,
        PowerSeries.coeff_toMvPowerSeries, Finsupp.single_eq_same,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        symSeries_eq_expand_centralBinomSeries, ← map_pow, PowerSeries.coeff_expand_mul,
        coeff_centralBinomSeries_pow_odd]
    simp only [hterm]
    change ∑ r ∈ Finset.range R,
        c r * (((2 * m).choose m : ℚ) * (centralBinomPoly r).eval (m : ℚ)) =
      ((2 * m).choose m : ℚ) * Polynomial.evalRingHom (m : ℚ) P
    simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hLHS, hRHS] at hcoeff
  exact hcoeff

/-! ### 3. Harer--Zagier Generating Series via `artanh(x) / x` -/

/-- Formal series $\mathrm{artanh}(X) = \sum_{k=0}^\infty \frac{X^{2k+1}}{2k+1}$. -/
private noncomputable def artanhSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if k % 2 = 1 then (1 : ℚ) / (k : ℚ) else 0

/-- Formal series $\phi(X) = \mathrm{artanh}(X)/X = \sum_{k=0}^\infty \frac{X^{2k}}{2k+1}$. -/
private noncomputable def phiSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if k % 2 = 0 then (1 : ℚ) / ((k : ℚ) + 1) else 0

/-- The Cayley series $(1 + X)(1 - X)^{-1} \in \mathbb{Q}\llbracket X \rrbracket$. -/
private noncomputable def cayleySeries : PowerSeries ℚ :=
  (1 + PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) (1 : ℚˣ)

private lemma artanhSeries_eq_X_mul_phiSeries :
    artanhSeries = PowerSeries.X * phiSeries := by
  ext k
  cases k with
  | zero => simp [artanhSeries]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [artanhSeries, phiSeries, PowerSeries.coeff_mk]
    split_ifs <;> first | (push_cast; rfl) | omega

private lemma constantCoeff_artanhSeries : PowerSeries.constantCoeff artanhSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [artanhSeries]

private lemma constantCoeff_phiSeries : PowerSeries.constantCoeff phiSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [phiSeries]

private lemma one_sub_X_sq_mul_deriv_artanhSeries :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative artanhSeries = 1 := by
  have hderiv : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.derivative artanhSeries) =
      if k % 2 = 0 then 1 else 0 := fun k ↦ by
    rw [PowerSeries.coeff_derivative]
    simp only [artanhSeries, PowerSeries.coeff_mk]
    split_ifs with h1 h2
    · have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]
    · omega
    · omega
    · simp
  ext k
  rw [sub_mul, one_mul, map_sub, hderiv k, PowerSeries.coeff_one]
  cases k with
  | zero => rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul]; simp
  | succ k =>
    cases k with
    | zero => rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]; simp
    | succ k =>
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hderiv k]
      simp [show (k + 2) % 2 = k % 2 by omega]

private lemma one_sub_X_mul_cayleySeries :
    (1 - PowerSeries.X) * cayleySeries = 1 + PowerSeries.X := by
  rw [cayleySeries, mul_left_comm, PowerSeries.mul_invOfUnit _ (1 : ℚˣ) (by simp), mul_one]

private lemma constantCoeff_cayleySeries : PowerSeries.constantCoeff cayleySeries = 1 := by
  have h := congrArg PowerSeries.constantCoeff one_sub_X_mul_cayleySeries
  simp only [map_mul, map_sub, map_add, map_one, PowerSeries.constantCoeff_X, sub_zero, add_zero,
    one_mul] at h
  exact h

private lemma one_sub_X_sq_mul_deriv_cayleySeries :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative cayleySeries =
      (2 : ℚ) • cayleySeries := by
  have h0 := congrArg PowerSeries.derivative one_sub_X_mul_cayleySeries
  rw [Derivation.leibniz, map_sub, map_add, PowerSeries.derivative_one,
    PowerSeries.derivative_X, zero_sub, zero_add, smul_eq_mul, smul_eq_mul] at h0
  have h1 : (1 - PowerSeries.X) ^ 2 * PowerSeries.derivative cayleySeries = 2 := by
    linear_combination (1 - PowerSeries.X) * h0 + one_sub_X_mul_cayleySeries
  have hunit : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hunit.mul_left_cancel
  rw [Algebra.smul_def, map_ofNat]
  linear_combination (1 + PowerSeries.X) * h1 - 2 * one_sub_X_mul_cayleySeries

private lemma ode_one_sub_X_sq_unique (c : ℚ) {f g : PowerSeries ℚ}
    (hf : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative f = c • f)
    (hg : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative g = c • g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) :
    f = g := by
  suffices hzero : ∀ n : ℕ, PowerSeries.coeff n (f - g) = 0 from
    sub_eq_zero.mp (PowerSeries.ext fun n ↦ by rw [hzero n, map_zero])
  have hD : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative (f - g) =
      c • (f - g) := by
    rw [map_sub, mul_sub, hf, hg, smul_sub]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
    | succ n =>
      have hn := congrArg (PowerSeries.coeff n) hD
      rw [sub_mul, one_mul, map_sub, map_smul, smul_eq_mul, ih n (by omega), mul_zero,
        PowerSeries.coeff_derivative] at hn
      have hX2 : PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℚ) ^ 2 * PowerSeries.derivative (f - g)) = 0 := by
        cases n with
        | zero => rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul]
        | succ n =>
          cases n with
          | zero => rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
          | succ n =>
            rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
              PowerSeries.coeff_derivative, ih (n + 1) (by omega), zero_mul]
      rw [hX2, sub_zero] at hn
      exact (mul_eq_zero.mp hn).resolve_right (by positivity)

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {b : PowerSeries ℚ}
    (hb : PowerSeries.constantCoeff b = 0) :
    ∀ {d n : ℕ}, n < d → PowerSeries.coeff n (b ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hpq
    by_cases h2 : pq.2 = 0
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hb, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_subst_eq_sum_range {b : PowerSeries ℚ}
    (hb : PowerSeries.constantCoeff b = 0) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f.subst b) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j f * PowerSeries.coeff n (b ^ j) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hb) f n,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]
  · intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hj (by rw [smul_eq_mul, coeff_pow_eq_zero_of_constantCoeff_zero hb (by omega), mul_zero])

private lemma constantCoeff_subst_zero {b : PowerSeries ℚ}
    (hb : PowerSeries.constantCoeff b = 0) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (f.subst b) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum_range hb]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma cayleySeries_pow_eq_exp_subst_artanh (N : ℕ) :
    cayleySeries ^ N =
      (PowerSeries.exp ℚ).subst ((2 * (N : ℚ)) • artanhSeries) := by
  have hb0 : PowerSeries.constantCoeff ((2 * (N : ℚ)) • artanhSeries) = 0 := by
    simp [constantCoeff_artanhSeries]
  have hhas : PowerSeries.HasSubst ((2 * (N : ℚ)) • artanhSeries) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hb0
  refine ode_one_sub_X_sq_unique (2 * (N : ℚ)) ?_ ?_ ?_
  · rw [PowerSeries.derivative_pow]
    cases N with
    | zero => simp
    | succ N =>
      rw [Nat.add_sub_cancel]
      have hC := one_sub_X_sq_mul_deriv_cayleySeries
      simp only [Algebra.smul_def, map_mul, map_ofNat, map_natCast] at hC ⊢
      rw [pow_succ]
      linear_combination ((N + 1 : ℕ) : PowerSeries ℚ) * cayleySeries ^ N * hC
  · rw [PowerSeries.derivative_subst hhas, PowerSeries.derivative_exp, Derivation.map_smul]
    have hA := one_sub_X_sq_mul_deriv_artanhSeries
    simp only [Algebra.smul_def]
    linear_combination (algebraMap ℚ (PowerSeries ℚ)) (2 * (N : ℚ)) *
      (PowerSeries.exp ℚ).subst ((algebraMap ℚ (PowerSeries ℚ)) (2 * (N : ℚ)) * artanhSeries) * hA
  · rw [map_pow, constantCoeff_cayleySeries, one_pow, constantCoeff_subst_zero hb0,
      PowerSeries.constantCoeff_exp]

/-- The negative binomial power series $(1 - X)^{-(k+1)} = \sum_{n=0}^\infty \binom{n+k}{k} X^n$. -/
private noncomputable def negBinomSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((n + k).choose k : ℚ)

private lemma negBinomSeries_eq_inv_pow (k : ℕ) :
    negBinomSeries k = PowerSeries.invOfUnit (1 - PowerSeries.X) (1 : ℚˣ) ^ (k + 1) := by
  have hinv := PowerSeries.mul_invOfUnit (1 - (PowerSeries.X : PowerSeries ℚ)) (1 : ℚˣ) (by simp)
  have hunit : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  induction k with
  | zero =>
    rw [pow_one]; apply hunit.mul_left_cancel; rw [hinv]
    ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    cases n with
    | zero => simp [negBinomSeries]
    | succ n => rw [PowerSeries.coeff_succ_X_mul]; simp [negBinomSeries]
  | succ k ih =>
    apply hunit.mul_left_cancel
    rw [pow_succ', ← mul_assoc, hinv, one_mul, ← ih]
    ext n; rw [sub_mul, one_mul, map_sub]
    cases n with
    | zero => simp [negBinomSeries]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [negBinomSeries, PowerSeries.coeff_mk]
      have hpas : ((n + 1 + (k + 1)).choose (k + 1) : ℚ) =
          ((n + (k + 1)).choose k : ℚ) + ((n + (k + 1)).choose (k + 1) : ℚ) := by
        rw [show n + 1 + (k + 1) = n + (k + 1) + 1 by omega]
        exact_mod_cast Nat.choose_succ_succ (n + (k + 1)) k
      rw [hpas, show n + (k + 1) = n + 1 + k by omega]; ring

private lemma cayleySeries_eq_one_add :
    cayleySeries =
      1 + (2 : ℚ) • (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) (1 : ℚˣ)) := by
  have hinv := PowerSeries.mul_invOfUnit (1 - (PowerSeries.X : PowerSeries ℚ)) (1 : ℚˣ) (by simp)
  have hunit : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hunit.mul_left_cancel
  rw [one_sub_X_mul_cayleySeries, Algebra.smul_def, map_ofNat]
  linear_combination -2 * PowerSeries.X * hinv

private lemma coeff_X_pow_mul (k n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, ih]
      split_ifs with h1 h2
      · rw [show n + 1 - (k + 1) = n - k by omega]
      · omega
      · omega
      · rfl

private lemma coeff_cayleySeries_pow (m N : ℕ) :
    PowerSeries.coeff (m + 1) (cayleySeries ^ N) =
      2 * ∑ k ∈ Finset.Icc 1 (m + 1),
        (2 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) * (N.choose k : ℚ) := by
  let W : PowerSeries ℚ :=
    (2 : ℚ) • (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) (1 : ℚˣ))
  have hcay : cayleySeries = W + 1 := by rw [cayleySeries_eq_one_add, add_comm]
  rw [hcay, add_pow]
  simp only [one_pow, mul_one, map_sum]
  have hterm : ∀ k : ℕ, PowerSeries.coeff (m + 1) (W ^ k * (N.choose k : PowerSeries ℚ)) =
      if 1 ≤ k ∧ k ≤ m + 1 then
        (2 : ℚ) ^ k * (m.choose (k - 1) : ℚ) * (N.choose k : ℚ)
      else 0 := by
    intro k
    rw [mul_comm, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, mul_comm]
    cases k with
    | zero => simp [PowerSeries.coeff_one]
    | succ k =>
      have hW : W ^ (k + 1) =
          (2 : ℚ) ^ (k + 1) • (PowerSeries.X ^ (k + 1) * negBinomSeries k) := by
        simp only [W, smul_pow, mul_pow, negBinomSeries_eq_inv_pow]
      rw [hW, map_smul, smul_eq_mul, coeff_X_pow_mul]
      split_ifs with hle hcond
      · simp only [negBinomSeries, PowerSeries.coeff_mk, Nat.add_sub_cancel,
          show m + 1 - (k + 1) + k = m by omega]
      · omega
      · omega
      · simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  let g : ℕ → ℚ := fun k ↦ (2 : ℚ) ^ k * (m.choose (k - 1) : ℚ) * (N.choose k : ℚ)
  have hL : ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k ∧ k ≤ m + 1 then g k else 0) =
      ∑ k ∈ Finset.Icc 1 (min N (m + 1)), g k := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have hR : ∑ k ∈ Finset.Icc 1 (m + 1), g k = ∑ k ∈ Finset.Icc 1 (min N (m + 1)), g k := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right _ _)) ?_).symm
    intro k hk hnot; rw [Finset.mem_Icc] at hk hnot
    simp [g, Nat.choose_eq_zero_of_lt (show N < k by omega)]
  change ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k ∧ k ≤ m + 1 then g k else 0) = _
  rw [hL, ← hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  dsimp only [g]
  rw [show (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']]
  ring

private lemma coeff_exp_subst_artanh (m N : ℕ) :
    PowerSeries.coeff (m + 1) ((PowerSeries.exp ℚ).subst ((2 * (N : ℚ)) • artanhSeries)) =
      ∑ j ∈ Finset.range (m + 2),
        ((2 : ℚ) ^ j / (j.factorial : ℚ) *
          PowerSeries.coeff (m + 1 - j) (phiSeries ^ j)) * (N : ℚ) ^ j := by
  rw [coeff_subst_eq_sum_range (by simp [constantCoeff_artanhSeries])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_pow,
    artanhSeries_eq_X_mul_phiSeries, mul_pow, mul_pow, map_smul, smul_eq_mul, coeff_X_pow_mul,
    ite_eq_left_iff.mpr (by omega)]
  ring

private lemma poly_eq_of_eval_nat_ge {P Q : Polynomial ℚ} (M : ℕ)
    (heval : ∀ m : ℕ, M ≤ m → P.eval (m : ℚ) = Q.eval (m : ℚ)) :
    P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.Icc M (M + (P - Q).natDegree)).image (Nat.cast : ℕ → ℚ)
  have hSsub : S ⊆ (P - Q).roots.toFinset := fun x hx ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, heval m (Finset.mem_Icc.mp hm).1, sub_self]
  have hScard : S.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have hle : S.card ≤ (P - Q).natDegree :=
    (Finset.card_le_card hSsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

private lemma harerZagier_phiSeries_coeff {g m : ℕ} (hm : 1 ≤ m) (hgm : 2 * g ≤ m) :
    2 * (cellGraphCount g ![2 * m] : ℚ) / ((2 * m - 1)‼ : ℚ) =
      (2 : ℚ) ^ (m + 1 - 2 * g) / ((m + 1 - 2 * g).factorial : ℚ) *
        PowerSeries.coeff (2 * g) (phiSeries ^ (m + 1 - 2 * g)) := by
  let P : Polynomial ℚ := ∑ g' ∈ Finset.range (m / 2 + 1),
    Polynomial.C (2 * (cellGraphCount g' ![2 * m] : ℚ) / ((2 * m - 1)‼ : ℚ)) *
      Polynomial.X ^ (m + 1 - 2 * g')
  let Q : Polynomial ℚ := ∑ j ∈ Finset.range (m + 2),
    Polynomial.C ((2 : ℚ) ^ j / (j.factorial : ℚ) *
      PowerSeries.coeff (m + 1 - j) (phiSeries ^ j)) * Polynomial.X ^ j
  have hdf_ne : ((2 * m - 1)‼ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hPQ : P = Q := by
    refine poly_eq_of_eval_nat_ge 0 fun N _ ↦ ?_
    have hnat : ((∑ g' ∈ Finset.range (m / 2 + 1),
        cellGraphCount g' ![2 * m] * N ^ (m + 1 - 2 * g') : ℕ) : ℚ) =
        (((2 * m - 1)‼ * ∑ k ∈ Finset.Icc 1 (m + 1),
          2 ^ (k - 1) * m.choose (k - 1) * N.choose k : ℕ) : ℚ) :=
      congrArg Nat.cast (harerZagier_eval_nat m N hm)
    push_cast at hnat
    have hP : P.eval (N : ℚ) = 2 * (∑ g' ∈ Finset.range (m / 2 + 1),
        (cellGraphCount g' ![2 * m] : ℚ) * (N : ℚ) ^ (m + 1 - 2 * g')) / ((2 * m - 1)‼ : ℚ) := by
      change Polynomial.evalRingHom (N : ℚ) P = _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun g' _ ↦ by ring
    have hQ : Q.eval (N : ℚ) =
        PowerSeries.coeff (m + 1) ((PowerSeries.exp ℚ).subst ((2 * (N : ℚ)) • artanhSeries)) := by
      rw [coeff_exp_subst_artanh]; change Polynomial.evalRingHom (N : ℚ) Q = _
      simp only [Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
    rw [hP, hQ, ← cayleySeries_pow_eq_exp_subst_artanh, coeff_cayleySeries_pow, hnat]
    field_simp [hdf_ne]
  have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff (m + 1 - 2 * g)) hPQ
  have hLHS : P.coeff (m + 1 - 2 * g) =
      2 * (cellGraphCount g ![2 * m] : ℚ) / ((2 * m - 1)‼ : ℚ) := by
    change Polynomial.lcoeff ℚ (m + 1 - 2 * g) P = _
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' hg' hne; rw [Finset.mem_range] at hg'; rw [ite_eq_right (by omega)]
    · intro hnot; rw [Finset.mem_range] at hnot; omega
  have hRHS : Q.coeff (m + 1 - 2 * g) =
      (2 : ℚ) ^ (m + 1 - 2 * g) / ((m + 1 - 2 * g).factorial : ℚ) *
        PowerSeries.coeff (2 * g) (phiSeries ^ (m + 1 - 2 * g)) := by
    change Polynomial.lcoeff ℚ (m + 1 - 2 * g) Q = _
    simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m + 1 - 2 * g)]
    · rw [ite_eq_left rfl, show m + 1 - (m + 1 - 2 * g) = 2 * g by omega]
    · intro j _ hne; rw [ite_eq_right (by omega)]
    · intro hnot; rw [Finset.mem_range] at hnot; omega
  rwa [hLHS, hRHS] at hcoeff

private lemma doubleFactorial_odd_mul_two_pow (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m * (2 * m - 1)‼ = m.factorial * (2 * m).choose m := by
  have h1 : 2 ^ m * m.factorial = (2 * m)‼ := by
    simpa [mul_comm] using (Nat.doubleFactorial_two_mul m).symm
  have h2 : (2 * m).factorial = (2 * m)‼ * (2 * m - 1)‼ := by
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * m - 1)
    rwa [show 2 * m - 1 + 1 = 2 * m by omega] at h
  have h3 : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    simpa [show 2 * m - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) ?_
  calc m.factorial * (2 ^ m * (2 * m - 1)‼)
      = (2 * m)‼ * (2 * m - 1)‼ := by rw [← h1]; ring
    _ = (2 * m).choose m * m.factorial * m.factorial := h2.symm.trans h3.symm
    _ = m.factorial * (m.factorial * (2 * m).choose m) := by ring

private lemma factorial_mul_prod_Icc_sub {g m : ℕ} (hg : 1 ≤ g) (hgm : 2 * g ≤ m) :
    ((m + 1 - 2 * g).factorial : ℚ) *
      ∏ j ∈ Finset.Icc 1 (2 * g - 2), ((m : ℚ) - (j : ℚ)) = ((m - 1).factorial : ℚ) := by
  suffices h : ∀ k : ℕ, k ≤ m - 1 →
      (((m - 1 - k).factorial : ℚ) *
        ∏ j ∈ Finset.Icc 1 k, ((m : ℚ) - (j : ℚ))) = ((m - 1).factorial : ℚ) by
    simpa [show m - 1 - (2 * g - 2) = m + 1 - 2 * g by omega] using h (2 * g - 2) (by omega)
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have hfac : ((m - 1 - (k + 1)).factorial : ℚ) * ((m : ℚ) - ((k + 1 : ℕ) : ℚ)) =
        ((m - 1 - k).factorial : ℚ) := by
      rw [show (m : ℚ) - ((k + 1 : ℕ) : ℚ) = ((m - 1 - (k + 1) + 1 : ℕ) : ℚ) by
          rw [show m - 1 - (k + 1) + 1 = m - (k + 1) by omega, Nat.cast_sub (by omega)],
        show m - 1 - k = (m - 1 - (k + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        mul_comm]
    rw [← mul_assoc, hfac, ih (by omega)]

/-! ### 4. Polynomiality of `[X^d] (phiSeries ^ t)` and Specialization at `m = 0` -/

/-- The polynomial evaluating to `[X^d] (phiSeries ^ t)` at `t : ℕ` and to
`[X^d] (phiInvSeries ^ k)` at `-(k : ℚ)` for `k ≥ 1`. -/
private noncomputable def phiPowCoeffPoly (d : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (PowerSeries.coeff d ((phiSeries - 1) ^ j) / (j.factorial : ℚ)) *
      descPochhammer ℚ j

/-- Multiplicative inverse of `phiSeries` in `PowerSeries ℚ`. -/
private noncomputable def phiInvSeries : PowerSeries ℚ :=
  PowerSeries.invOfUnit phiSeries (1 : ℚˣ)

private lemma phiSeries_mul_phiInvSeries : phiSeries * phiInvSeries = 1 :=
  PowerSeries.mul_invOfUnit phiSeries (1 : ℚˣ) (by simp [constantCoeff_phiSeries])

private lemma descPochhammer_eval_natCast_rat (t j : ℕ) :
    (descPochhammer ℚ j).eval (t : ℚ) = (j.factorial : ℚ) * (t.choose j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hlt : t < j + 1
    · rw [descPochhammer_eval_natCast_of_lt hlt, Nat.choose_eq_zero_of_lt hlt]; simp
    · rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, ih, ← Nat.cast_sub (show j ≤ t by omega)]
      have hnat : j.factorial * t.choose j * (t - j) = (j + 1).factorial * t.choose (j + 1) := by
        rw [Nat.factorial_succ, mul_assoc, ← Nat.choose_succ_right_eq]; ring
      exact_mod_cast hnat

private lemma phiPowCoeffPoly_eval_nat (d t : ℕ) :
    (phiPowCoeffPoly d).eval (t : ℚ) = PowerSeries.coeff d (phiSeries ^ t) := by
  have hU0 : PowerSeries.constantCoeff (phiSeries - 1) = 0 := by simp [constantCoeff_phiSeries]
  rw [show phiSeries = (phiSeries - 1) + 1 by ring, add_pow]
  simp only [one_pow, mul_one, map_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ show
      PowerSeries.coeff d ((phiSeries - 1) ^ j * (t.choose j : PowerSeries ℚ)) =
        PowerSeries.coeff d ((phiSeries - 1) ^ j) * (t.choose j : ℚ) by
      rw [mul_comm, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, mul_comm]]
  have hLHS : (phiPowCoeffPoly d).eval (t : ℚ) =
      ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff d ((phiSeries - 1) ^ j) * (t.choose j : ℚ) := by
    change Polynomial.evalRingHom (t : ℚ) (phiPowCoeffPoly d) = _
    simp only [phiPowCoeffPoly, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      descPochhammer_eval_natCast_rat]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfac]
  rw [hLHS]
  let f : ℕ → ℚ := fun j ↦ PowerSeries.coeff d ((phiSeries - 1) ^ j) * (t.choose j : ℚ)
  have h1 : ∑ j ∈ Finset.range (d + 1), f j = ∑ j ∈ Finset.range (min d t + 1), f j :=
    (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ by
      rw [Finset.mem_range] at hj hnot
      simp [f, Nat.choose_eq_zero_of_lt (show t < j by omega)]).symm
  have h2 : ∑ j ∈ Finset.range (t + 1), f j = ∑ j ∈ Finset.range (min d t + 1), f j :=
    (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ by
      rw [Finset.mem_range] at hj hnot
      simp [f, coeff_pow_eq_zero_of_constantCoeff_zero hU0 (show d < j by omega)]).symm
  rw [h1, h2]

private lemma descPochhammer_eval_neg_natCast {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (descPochhammer ℚ j).eval (-(k : ℚ)) =
      (-1 : ℚ) ^ j * (j.factorial : ℚ) * ((j + k - 1).choose (k - 1) : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    have hnat : (j + k - 1).choose (k - 1) * (j + k) =
        (j + 1) * (j + 1 + k - 1).choose (k - 1) := by
      have h1 : (j + k - 1).choose (k - 1) * (k - 1).factorial * j.factorial =
          (j + k - 1).factorial := by
        simpa [show j + k - 1 - (k - 1) = j by omega] using
          Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ j + k - 1 by omega)
      have h2 : (j + 1 + k - 1).choose (k - 1) * (k - 1).factorial * (j + 1).factorial =
          (j + k).factorial := by
        simpa [show j + 1 + k - 1 = j + k by omega, show j + k - (k - 1) = j + 1 by omega] using
          Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ j + k by omega)
      refine Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (k - 1).factorial * j.factorial) ?_
      calc ((k - 1).factorial * j.factorial) * ((j + k - 1).choose (k - 1) * (j + k))
          = (j + k) * (j + k - 1).factorial := by rw [← h1]; ring
        _ = (j + k).factorial := by
            conv_rhs => rw [show j + k = (j + k - 1) + 1 by omega, Nat.factorial_succ]
            rw [show j + k - 1 + 1 = j + k by omega]
        _ = ((k - 1).factorial * j.factorial) * ((j + 1) * (j + 1 + k - 1).choose (k - 1)) := by
            rw [← h2, Nat.factorial_succ]; ring
    have hcast : ((j + k - 1).choose (k - 1) : ℚ) * ((j : ℚ) + (k : ℚ)) =
        ((j : ℚ) + 1) * ((j + 1 + k - 1).choose (k - 1) : ℚ) := by exact_mod_cast hnat
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast
    linear_combination -((-1 : ℚ) ^ j * (j.factorial : ℚ)) * hcast

private lemma phiPowCoeffPoly_eval_neg_nat (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (phiPowCoeffPoly d).eval (-(k : ℚ)) = PowerSeries.coeff d (phiInvSeries ^ k) := by
  let U : PowerSeries ℚ := phiSeries - 1
  have hU0 : PowerSeries.constantCoeff (-U) = 0 := by simp [U, constantCoeff_phiSeries]
  have hhas : PowerSeries.HasSubst (-U) := PowerSeries.HasSubst.of_constantCoeff_zero' hU0
  have hinv_eq : phiInvSeries ^ k = (negBinomSeries (k - 1)).subst (-U) := by
    have hmul : (1 - PowerSeries.X) ^ k * negBinomSeries (k - 1) = 1 := by
      rw [negBinomSeries_eq_inv_pow, show k - 1 + 1 = k by omega, ← mul_pow,
        PowerSeries.mul_invOfUnit _ (1 : ℚˣ) (by simp), one_pow]
    have hsub := congrArg (PowerSeries.subst (-U)) hmul
    rw [PowerSeries.subst_mul hhas, PowerSeries.subst_pow hhas, PowerSeries.subst_sub hhas,
      PowerSeries.subst_X hhas,
      show (1 : PowerSeries ℚ).subst (-U) = 1 from by
        rw [show (1 : PowerSeries ℚ) = PowerSeries.C 1 from rfl, PowerSeries.subst_C]; rfl,
      sub_neg_eq_add, show (1 : PowerSeries ℚ) + U = phiSeries by simp [U]] at hsub
    calc phiInvSeries ^ k
        = phiInvSeries ^ k * (phiSeries ^ k * (negBinomSeries (k - 1)).subst (-U)) := by
          rw [hsub, mul_one]
      _ = (phiSeries * phiInvSeries) ^ k * (negBinomSeries (k - 1)).subst (-U) := by ring
      _ = (negBinomSeries (k - 1)).subst (-U) := by
        rw [phiSeries_mul_phiInvSeries, one_pow, one_mul]
  rw [hinv_eq, coeff_subst_eq_sum_range hU0]
  change Polynomial.evalRingHom (-(k : ℚ)) (phiPowCoeffPoly d) = _
  simp only [phiPowCoeffPoly, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    descPochhammer_eval_neg_natCast hk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [negBinomSeries, PowerSeries.coeff_mk, U]
  rw [show (-(phiSeries - 1)) ^ j = (-1 : ℚ) ^ j • (phiSeries - 1) ^ j by
      rw [show -(phiSeries - 1) = (-1 : ℚ) • (phiSeries - 1) by simp, smul_pow],
    map_smul, smul_eq_mul, show j + (k - 1) = j + k - 1 by omega]
  field_simp [hfac]

private lemma prod_Icc_neg_even (g : ℕ) (hg : 1 ≤ g) :
    ∏ j ∈ Finset.Icc 1 (2 * g - 2), (-(j : ℚ)) = ((2 * g - 2).factorial : ℚ) := by
  have hneg : ∏ j ∈ Finset.Icc 1 (2 * g - 2), (-(j : ℚ)) =
      ∏ j ∈ Finset.Icc 1 (2 * g - 2), ((-1 : ℚ) * (j : ℚ)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    show 2 * g - 2 + 1 - 1 = 2 * (g - 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
  suffices h : ∀ n : ℕ, ∏ j ∈ Finset.Icc 1 n, (j : ℚ) = (n.factorial : ℚ) from h (2 * g - 2)
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]

private lemma poly_eval_zero_eq_phiInvSeries {g : ℕ} (hg : 1 ≤ g) {P : Polynomial ℚ}
    (hP : ∀ m : ℕ, 1 ≤ m →
      (cellGraphCount g ![2 * m] : ℚ) / (2 * (m : ℚ)) =
        ((2 * m).choose m : ℚ) * P.eval (m : ℚ)) :
    P.eval 0 =
      (1 / (2 * (4 : ℚ) ^ g)) * ((2 * g - 2).factorial : ℚ) *
        PowerSeries.coeff (2 * g) (phiInvSeries ^ (2 * g - 1)) := by
  let Q : Polynomial ℚ :=
    Polynomial.C (1 / (2 * (4 : ℚ) ^ g)) *
      (∏ j ∈ Finset.Icc 1 (2 * g - 2), (Polynomial.X - Polynomial.C (j : ℚ))) *
      (phiPowCoeffPoly (2 * g)).comp (Polynomial.X - Polynomial.C ((2 * g - 1 : ℕ) : ℚ))
  have hPQ : P = Q := by
    refine poly_eq_of_eval_nat_ge (2 * g) fun m hgm ↦ ?_
    have hm : 1 ≤ m := by omega
    have hPm := hP m hm
    have hHZ := harerZagier_phiSeries_coeff hm hgm
    let c : ℚ := PowerSeries.coeff (2 * g) (phiSeries ^ (m + 1 - 2 * g))
    let pr : ℚ := ∏ j ∈ Finset.Icc 1 (2 * g - 2), ((m : ℚ) - (j : ℚ))
    have hch_ne : ((2 * m).choose m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdf_ne : ((2 * m - 1)‼ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hfac_ne : ((m + 1 - 2 * g).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4g_ne : (4 : ℚ) ^ g ≠ 0 := by positivity
    have hdf : (2 : ℚ) ^ m * ((2 * m - 1)‼ : ℚ) =
        (m.factorial : ℚ) * ((2 * m).choose m : ℚ) := by
      exact_mod_cast doubleFactorial_odd_mul_two_pow m hm
    have hmfac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
      exact_mod_cast (by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
        rw [show m - 1 + 1 = m by omega] : m.factorial = m * (m - 1).factorial)
    have hpow2 : (2 : ℚ) ^ (m + 1 - 2 * g) * (4 : ℚ) ^ g = 2 * (2 : ℚ) ^ m := by
      rw [show (4 : ℚ) ^ g = (2 : ℚ) ^ (2 * g) by rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul],
        ← pow_add, show m + 1 - 2 * g + 2 * g = m + 1 by omega, pow_succ']
    have hQeval : Q.eval (m : ℚ) = (1 / (2 * (4 : ℚ) ^ g)) * pr * c := by
      simp only [Q, pr, c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_comp]
      rw [show (m : ℚ) - ((2 * g - 1 : ℕ) : ℚ) = ((m + 1 - 2 * g : ℕ) : ℚ) by
          rw [show m + 1 - 2 * g = m - (2 * g - 1) by omega,
            Nat.cast_sub (show 2 * g - 1 ≤ m by omega)],
        phiPowCoeffPoly_eval_nat]
    rw [hQeval]
    have hC' : 2 * (cellGraphCount g ![2 * m] : ℚ) * ((m + 1 - 2 * g).factorial : ℚ) =
        ((2 * m - 1)‼ : ℚ) * (2 : ℚ) ^ (m + 1 - 2 * g) * c := by
      field_simp [hdf_ne, hfac_ne] at hHZ; linarith
    have hPm' : (cellGraphCount g ![2 * m] : ℚ) =
        2 * (m : ℚ) * ((2 * m).choose m : ℚ) * P.eval (m : ℚ) := by
      field_simp [hm_ne] at hPm; linarith
    have h1 : ((2 * m - 1)‼ : ℚ) * (2 : ℚ) ^ (m + 1 - 2 * g) * (4 : ℚ) ^ g =
        2 * (m : ℚ) * ((m + 1 - 2 * g).factorial : ℚ) * pr * ((2 * m).choose m : ℚ) := by
      rw [mul_assoc, hpow2]
      linear_combination 2 * hdf + 2 * ((2 * m).choose m : ℚ) * hmfac -
        2 * (m : ℚ) * ((2 * m).choose m : ℚ) * factorial_mul_prod_Icc_sub hg hgm
    let D : ℚ := 2 * (m : ℚ) * ((2 * m).choose m : ℚ) * ((m + 1 - 2 * g).factorial : ℚ)
    have hD_ne : D ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm_ne) hch_ne) hfac_ne
    have h24_ne : (2 * (4 : ℚ) ^ g) ≠ 0 := mul_ne_zero (by norm_num) h4g_ne
    apply mul_left_cancel₀ (mul_ne_zero hD_ne h24_ne)
    have hR : D * (2 * (4 : ℚ) ^ g) * ((1 / (2 * (4 : ℚ) ^ g)) * pr * c) = D * pr * c := by
      linear_combination (D * pr * c) * mul_one_div_cancel h24_ne
    rw [hR]
    linear_combination
      2 * ((m + 1 - 2 * g).factorial : ℚ) * (4 : ℚ) ^ g * hPm'.symm +
      (4 : ℚ) ^ g * hC' + c * h1
  rw [hPQ]
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_comp, zero_sub]
  rw [prod_Icc_neg_even g hg, phiPowCoeffPoly_eval_neg_nat (2 * g) (by omega)]

/-! ### 5. Formal Laurent Residue Inversion and Bernoulli Generating Function -/

/-- The rescaled exponential series $E_2(X) = \exp(2X) \in \mathbb{Q}\llbracket X \rrbracket$. -/
private noncomputable def expTwoSeries : PowerSeries ℚ :=
  PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ)

private lemma constantCoeff_expTwoSeries : PowerSeries.constantCoeff expTwoSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expTwoSeries, PowerSeries.coeff_rescale]
  simp [PowerSeries.coeff_exp]

private lemma deriv_expTwoSeries :
    PowerSeries.derivative expTwoSeries = (2 : ℚ) • expTwoSeries := by
  ext n; rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul]
  simp only [expTwoSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hne, hfac]

/-- The shifted Bernoulli power series $H(X) = X + \sum_{n=0}^\infty \frac{2^n B_n}{n!} X^n$. -/
private noncomputable def bernoulliTanhQuotSeries : PowerSeries ℚ :=
  PowerSeries.X + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)

private lemma bernoulliTanhQuotSeries_subst_artanh :
    bernoulliTanhQuotSeries.subst artanhSeries = phiSeries := by
  let twoUnit : ℚˣ := Units.mk0 2 (by norm_num)
  let T : PowerSeries ℚ :=
    (expTwoSeries - 1) * PowerSeries.invOfUnit (expTwoSeries + 1) twoUnit
  have hTmul : (expTwoSeries + 1) * T = expTwoSeries - 1 := by
    rw [mul_left_comm, PowerSeries.mul_invOfUnit _ twoUnit
      (by simp [twoUnit, constantCoeff_expTwoSeries]; norm_num), mul_one]
  have hT0 : PowerSeries.constantCoeff T = 0 := by
    have h := congrArg PowerSeries.constantCoeff hTmul
    simp only [map_mul, map_add, map_sub, map_one, constantCoeff_expTwoSeries, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hThas : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' hT0
  have hTderiv : PowerSeries.derivative T = 1 - T ^ 2 := by
    have h0 := congrArg PowerSeries.derivative hTmul
    rw [Derivation.leibniz, map_add, map_sub, PowerSeries.derivative_one, add_zero, sub_zero,
      deriv_expTwoSeries, smul_eq_mul, smul_eq_mul, Algebra.smul_def, map_ofNat] at h0
    have hunit : IsUnit ((expTwoSeries + 1) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [constantCoeff_expTwoSeries]
    apply hunit.mul_left_cancel
    linear_combination (expTwoSeries + 1) * h0 +
      (expTwoSeries - 1 + (expTwoSeries + 1) * T - 2 * expTwoSeries) * hTmul
  have hartanh_T : artanhSeries.subst T = PowerSeries.X := by
    apply PowerSeries.derivative.ext
    · rw [PowerSeries.derivative_subst hThas, hTderiv, PowerSeries.derivative_X]
      have hsub := congrArg (PowerSeries.subst T) one_sub_X_sq_mul_deriv_artanhSeries
      rw [PowerSeries.subst_mul hThas, PowerSeries.subst_sub hThas, PowerSeries.subst_pow hThas,
        PowerSeries.subst_X hThas,
        show (1 : PowerSeries ℚ).subst T = 1 from by
          rw [show (1 : PowerSeries ℚ) = PowerSeries.C 1 from rfl, PowerSeries.subst_C]; rfl]
        at hsub
      exact (mul_comm _ _).trans hsub
    · rw [constantCoeff_subst_zero hT0, constantCoeff_artanhSeries, PowerSeries.constantCoeff_X]
  have hT_artanh : T.subst artanhSeries = PowerSeries.X :=
    PowerSeries.subst_eq_X_of_subst_eq_X artanhSeries constantCoeff_artanhSeries
      (by simp [artanhSeries]) hThas hartanh_T
  have hB_eq : (expTwoSeries - 1) * PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) =
      2 * PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (2 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one (A := ℚ))
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_ofNat] at h
    exact (mul_comm _ _).trans h
  have hTH : T * bernoulliTanhQuotSeries = PowerSeries.X := by
    have hunit : IsUnit (expTwoSeries + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [constantCoeff_expTwoSeries]
    apply hunit.mul_left_cancel
    change (expTwoSeries + 1) *
      (T * (PowerSeries.X + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ))) = _
    linear_combination (PowerSeries.X + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) *
      hTmul + hB_eq
  have hAhas : PowerSeries.HasSubst artanhSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_artanhSeries
  have hmul := congrArg (PowerSeries.subst artanhSeries) hTH
  rw [PowerSeries.subst_mul hAhas, hT_artanh, PowerSeries.subst_X hAhas] at hmul
  conv_rhs at hmul => rw [artanhSeries_eq_X_mul_phiSeries]
  exact mul_left_cancel₀ PowerSeries.X_ne_zero hmul

private lemma coeff_phiInvSeries_pow_eq_bernoulli {g : ℕ} (hg : 1 ≤ g) :
    PowerSeries.coeff (2 * g) (phiInvSeries ^ (2 * g - 1)) =
      -((2 * g - 1 : ℕ) : ℚ) * ((4 : ℚ) ^ g * bernoulli (2 * g) / ((2 * g).factorial : ℚ)) := by
  let P : PowerSeries ℚ := artanhSeries
  let H : PowerSeries ℚ := bernoulliTanhQuotSeries
  have hP0 : PowerSeries.constantCoeff P = 0 := constantCoeff_artanhSeries
  have hP1 : PowerSeries.coeff 1 P ≠ 0 := by simp [P, artanhSeries]
  have hP_ne : P ≠ 0 := fun h ↦ hP1 (by simp [h])
  have hP_ord : P.order = 1 := by
    rw [← Nat.cast_one, PowerSeries.order_eq_nat]
    refine ⟨hP1, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hP0
  have hchain : (PowerSeries.derivative H).subst P * PowerSeries.derivative P =
      PowerSeries.derivative phiSeries := by
    rw [← PowerSeries.derivative_subst (.of_constantCoeff_zero' hP0),
      bernoulliTanhQuotSeries_subst_artanh]
  let n : ℕ := 2 * g - 1
  have hn1 : n + 1 = 2 * g := by omega
  let F : LaurentSeries ℚ :=
    HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) *
      ((PowerSeries.derivative H : PowerSeries ℚ) : LaurentSeries ℚ)
  have hres := TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hP0 hP_ne hP_ord F
  have hidx : (-1 : ℤ) - -((n + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  have hnonneg : ¬(n : ℤ) < 0 := by omega
  have hF_rhs : F.coeff (-1) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) H := by
    rw [HahnSeries.coeff_single_mul, one_mul, hidx, PowerSeries.coeff_coe, ite_eq_right hnonneg,
      Int.natAbs_natCast, PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm]
  have hsing_pow : ∀ m : ℕ,
      (HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ m = HahnSeries.single (-(m : ℤ)) (1 : ℚ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one,
        show -(m : ℤ) + (-1 : ℤ) = -(((m + 1 : ℕ) : ℤ)) by omega]
  have hP_inv : ((P : LaurentSeries ℚ))⁻¹ =
      HahnSeries.single (-1 : ℤ) (1 : ℚ) * (phiInvSeries : LaurentSeries ℚ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hPphi : P * phiInvSeries = PowerSeries.X := by
      dsimp only [P]
      rw [artanhSeries_eq_X_mul_phiSeries, mul_assoc, phiSeries_mul_phiInvSeries, mul_one]
    rw [mul_left_comm, ← PowerSeries.coe_mul, hPphi, PowerSeries.coe_X,
      HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl
  have hP_zpow : (P : LaurentSeries ℚ) ^ (-((n + 1 : ℕ) : ℤ)) =
      HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) *
        ((phiInvSeries ^ (n + 1) : PowerSeries ℚ) : LaurentSeries ℚ) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hP_inv, mul_pow, hsing_pow, PowerSeries.coe_pow]
  have hF_lhs :
      (TauCeti.LaurentSeries.substAlgHom hP0 hP_ne F *
          _root_.LaurentSeries.derivative ℚ (P : LaurentSeries ℚ)).coeff (-1) =
        PowerSeries.coeff n (PowerSeries.derivative phiSeries * phiInvSeries ^ (n + 1)) := by
    have hprod : TauCeti.LaurentSeries.substAlgHom hP0 hP_ne F *
          _root_.LaurentSeries.derivative ℚ (P : LaurentSeries ℚ) =
        HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) *
          (((PowerSeries.derivative phiSeries * phiInvSeries ^ (n + 1)) : PowerSeries ℚ) :
            LaurentSeries ℚ) := by
      rw [TauCeti.LaurentSeries.substAlgHom_single_mul_coe, ← PowerSeries.coe_derivative,
        mul_assoc, ← PowerSeries.coe_mul, hchain, hP_zpow, mul_assoc, ← PowerSeries.coe_mul,
        mul_comm (phiInvSeries ^ (n + 1))]
    rw [hprod, HahnSeries.coeff_single_mul, one_mul, hidx, PowerSeries.coeff_coe,
      ite_eq_right hnonneg, Int.natAbs_natCast]
  have hlag : ((2 * g : ℕ) : ℚ) * PowerSeries.coeff (2 * g) H =
      PowerSeries.coeff (2 * g - 1)
        (PowerSeries.derivative phiSeries * phiInvSeries ^ (2 * g)) := by
    rw [← hn1, ← hF_rhs, ← hres, hF_lhs, Nat.add_sub_cancel]
  have hH_coeff : PowerSeries.coeff (2 * g) H =
      (4 : ℚ) ^ g * bernoulli (2 * g) / ((2 * g).factorial : ℚ) := by
    change PowerSeries.coeff (2 * g)
      (PowerSeries.X + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) = _
    rw [map_add, PowerSeries.coeff_X, ite_eq_right (show 2 * g ≠ 1 by omega), zero_add,
      PowerSeries.coeff_rescale]
    simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [show (2 : ℚ) ^ (2 * g) = (4 : ℚ) ^ g by rw [pow_mul]; norm_num]; ring
  let phiUnit : (PowerSeries ℚ)ˣ :=
    ⟨phiSeries, phiInvSeries, phiSeries_mul_phiInvSeries,
      (mul_comm _ _).trans phiSeries_mul_phiInvSeries⟩
  have hderiv_inv : PowerSeries.derivative phiInvSeries =
      -phiInvSeries ^ 2 * PowerSeries.derivative phiSeries :=
    PowerSeries.derivative_inv phiUnit
  have hderiv_pow : PowerSeries.derivative (phiInvSeries ^ (2 * g - 1)) =
      -(((2 * g - 1 : ℕ) : ℚ) • (PowerSeries.derivative phiSeries * phiInvSeries ^ (2 * g))) := by
    rw [PowerSeries.derivative_pow, hderiv_inv, Algebra.smul_def, map_natCast]
    have hpow : phiInvSeries ^ (2 * g - 1 - 1) * phiInvSeries ^ 2 = phiInvSeries ^ (2 * g) := by
      rw [← pow_add]; congr 1; omega
    linear_combination -((2 * g - 1 : ℕ) : PowerSeries ℚ) * PowerSeries.derivative phiSeries * hpow
  have hc := congrArg (PowerSeries.coeff (2 * g - 1)) hderiv_pow
  rw [PowerSeries.coeff_derivative, hn1, map_neg, map_smul, smul_eq_mul, ← hlag, hH_coeff] at hc
  have h2g_ne : ((2 * g : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show (((2 * g - 1 : ℕ) : ℚ) + 1) = ((2 * g : ℕ) : ℚ) by exact_mod_cast hn1] at hc
  exact mul_right_cancel₀ h2g_ne (by linarith)

/-! ### 6. Main One-Vertex Bernoulli Evaluation Theorem -/

/-- **One-vertex Harer--Zagier Bernoulli evaluation**: if a univariate Laurent polynomial
$F \in \mathbb{Q}[t^{\pm 1}]$ evaluates under the Catalan spectral map to the genus-$g$
one-vertex cell-graph generating series $\mathcal{F}_{g,1}(u)$, has only constant and odd
exponents, vanishes at $t = -1$, and is invariant under $t \mapsto t^{-1}$, then for every
$g \ge 1$,
$$\mathrm{evalLaurentAtOne}(F) = (-1)^1 \chi(\mathcal{M}_{g,1}).$$ -/
theorem evalLaurentAtOne_oneVertex_eq_bernoulli {g : ℕ} (hg : 1 ≤ g) {F : LaurentPoly 1}
    (hser : evalLaurentInSeries F = cellGraphGenSeries g 1)
    (hodd : IsOddOrConstInVar 0 F)
    (hneg : laurentEvalVar 0 (-1) F = 0)
    (hinv : invVarsLaurent 1 F = F) :
    evalLaurentAtOne F = (-1 : ℚ) ^ 1 * moduliCurveEulerChar g 1 := by
  obtain ⟨P, hP0, hPm⟩ := exists_poly_for_oneVertex hser hodd hneg hinv
  rw [hP0, poly_eval_zero_eq_phiInvSeries hg hPm, coeff_phiInvSeries_pow_eq_bernoulli hg,
    moduliCurveEulerChar_one_marking hg]
  have hfac : ((2 * g).factorial : ℚ) =
      (2 * (g : ℚ)) * ((2 * g - 1 : ℕ) : ℚ) * ((2 * g - 2).factorial : ℚ) := by
    have h1 : (2 * g).factorial = (2 * g) * (2 * g - 1).factorial := by
      conv_lhs => rw [show 2 * g = (2 * g - 1) + 1 by omega, Nat.factorial_succ]
      rw [show 2 * g - 1 + 1 = 2 * g by omega]
    have h2 : (2 * g - 1).factorial = (2 * g - 1) * (2 * g - 2).factorial := by
      conv_lhs => rw [show 2 * g - 1 = (2 * g - 2) + 1 by omega, Nat.factorial_succ]
      rw [show 2 * g - 2 + 1 = 2 * g - 1 by omega]
    exact_mod_cast (by rw [h1, h2]; ring :
      (2 * g).factorial = (2 * g) * (2 * g - 1) * (2 * g - 2).factorial)
  have h4g_ne : (4 : ℚ) ^ g ≠ 0 := by positivity
  have hg_ne : (g : ℚ) ≠ 0 := by positivity
  have h2g1_ne : ((2 * g - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac2_ne : ((2 * g - 2).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]; field_simp [h4g_ne, hg_ne, h2g1_ne, hfac2_ne]

/-- Explicit Bernoulli form of `evalLaurentAtOne_oneVertex_eq_bernoulli`:
$\mathrm{evalLaurentAtOne}(F) = B_{2g} / (2g)$ for every $g \ge 1$. -/
theorem evalLaurentAtOne_oneVertex_eq_bernoulli_div {g : ℕ} (hg : 1 ≤ g) {F : LaurentPoly 1}
    (hser : evalLaurentInSeries F = cellGraphGenSeries g 1)
    (hodd : IsOddOrConstInVar 0 F)
    (hneg : laurentEvalVar 0 (-1) F = 0)
    (hinv : invVarsLaurent 1 F = F) :
    evalLaurentAtOne F = bernoulli (2 * g) / (2 * (g : ℚ)) := by
  rw [evalLaurentAtOne_oneVertex_eq_bernoulli hg hser hodd hneg hinv,
    moduliCurveEulerChar_one_marking hg]; ring

end PaperLib.CellGraph
