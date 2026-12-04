/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.FinsetOps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Isobaric Automorphic Spectral Transfer, Pole-Order Rigidity, and Multiplicity-One Separation

Canonical textbook theory of isobaric automorphic spectral multisets, conjugate-self-dual (CSD)
block decompositions, local Rankin--Selberg and Asai Euler polynomials, Jacquet--Shalika
pole-order counting, cofinite strong multiplicity-one separation, and Mok endoscopic parity-sign
splittings under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
(Jacquet--Shalika 1981 I--II; Flicker 1988; Arthur--Clozel 1989; Labesse 2011, Ch. `[L.IV.A]`;
Clozel--Harris--Labesse 2011, Ch. `[CHL.IV.C]`; Arthur 2013; Mok 2015).

## Main contents

1. **Isobaric spectra & CSD symmetry**: `CuspidalGrading`, `IsobaricSpectrum`, `IsCSDIsobaric`,
   exponent-sum vanishing, central-character square law, `csd_canonical_pair_decomp`, rank parity.
2. **Local Euler, Rankin--Selberg & Asai polynomials**: `satakeEulerInvPoly`, `satakeShift`,
   `satakeRankinSelbergInvPoly`, `satakeSym2InvPoly`, `satakeExt2InvPoly`, `satakeAsaiInvPoly`,
   factorizations at $X$ and $X^2$, and $(1 - X)$-order additivity (`satakeEulerOneOrder`).
3. **Jacquet--Shalika pole-order rigidity**: `isobaricPoleOrder`, `isobaricHermitianPoleOrder`,
   `isobaric_rigidity_of_poleOrders`, `isobaric_cuspidality_criterion`, Hermitian/real Gram forms,
   Cauchy--Schwarz, and single-block orthogonal projection (`isobaricBlockProj`).
4. **Strong multiplicity-one separation & endoscopic splittings**: near-equivalence, Lagrange
   Hecke multipliers under bad-place enlargement, `IsobaricEndoscopicSplit`, Mok parity signs.
5. **Low-rank realizations ($n = 1, 2, 3, 4$) and five unconditional sharpness counterexamples**.
-/

public noncomputable section

open Complex Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### Private Algebraic Helpers -/

private lemma ist_coe_cons (a : ℂ) (t : List ℂ) :
    ((a :: t : List ℂ) : Multiset ℂ) = a ::ₘ (t : Multiset ℂ) := rfl
private lemma ist_intUnits_cases (u : ℤˣ) : u = 1 ∨ u = -1 :=
  (Int.isUnit_iff.mp u.isUnit).imp Units.ext Units.ext
private lemma ist_intUnits_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases ist_intUnits_cases u with rfl | rfl <;> simp
private lemma ist_intUnits_neg_ne_one : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
  have hv : (-1 : ℤ) = 1 := congrArg Units.val h; norm_num at hv
private lemma ist_neg_one_pow_eq (n : ℕ) : (-1 : ℤˣ) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]; by_cases hk : k % 2 = 0
    · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
    · simp [hk, show (k + 1) % 2 = 0 by omega]
private lemma ist_count_map_invol {C : Type*} [DecidableEq C] {τ : C → C}
    (hτ : Function.Involutive τ) (M : Multiset C) (c : C) : (M.map τ).count c = M.count (τ c) := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih]; congr 1
    by_cases h : c = τ a
    · subst h; simp [hτ a]
    · simp [h, show τ c ≠ a from fun hEq ↦ h (by rw [← hEq, hτ c])]
private lemma ist_linearFactor_ne_zero (u : ℂ) : (1 : ℂ[X]) - C u * X ≠ 0 := fun h ↦ by
  have h0 := congrArg (Polynomial.eval 0) h; simp at h0
private lemma ist_linearFactor_comp_X_sq_ne_zero (u : ℂ) :
    ((1 : ℂ[X]) - C u * X).comp (X ^ 2) ≠ 0 := fun h ↦ by
  have h0 := congrArg (Polynomial.eval 0) h; simp at h0
private lemma ist_rootMult_linearFactor (u x : ℂ) (hx : x ≠ 0) :
    ((1 : ℂ[X]) - C u * X).rootMultiplicity x = if u = x⁻¹ then 1 else 0 := by
  by_cases hu : u = x⁻¹
  · subst hu
    have hEq : (1 : ℂ[X]) - C x⁻¹ * X = C (-x⁻¹) * (X - C x) := by
      have h1 : C (-x⁻¹) * (-C x) = (1 : ℂ[X]) := by
        rw [mul_neg, ← map_mul, neg_mul, inv_mul_cancel₀ hx, ← map_neg, neg_neg, map_one]
      calc (1 : ℂ[X]) - C x⁻¹ * X = C (-x⁻¹) * (-C x) + C (-x⁻¹) * X := by
            rw [h1, map_neg, neg_mul, sub_eq_add_neg]
        _ = C (-x⁻¹) * (X - C x) := by ring
    rw [hEq, Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr (inv_ne_zero hx)),
      Polynomial.rootMultiplicity_X_sub_C]; simp
  · have hnr : ¬ ((1 : ℂ[X]) - C u * X).IsRoot x := fun h1 ↦ hu <| by
      have h' : 1 = u * x := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using h1)
      rw [← one_mul x⁻¹, h', mul_assoc, mul_inv_cancel₀ hx, mul_one]
    rw [Polynomial.rootMultiplicity_eq_zero hnr]; simp [hu]
private lemma ist_rootMult_one_linearFactor_sq (u : ℂ) :
    (((1 : ℂ[X]) - C u * X).comp (X ^ 2)).rootMultiplicity 1 = if u = 1 then 1 else 0 := by
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp]
  by_cases hu : u = 1
  · subst hu
    have hfac : (1 : ℂ[X]) - C (1 : ℂ) * X ^ 2 = C (-1 : ℂ) * ((X - C 1) * (X + C 1)) := by
      simp only [map_one, one_mul, map_neg]; ring
    have hne : (X - C (1 : ℂ)) * (X + C 1) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (Polynomial.eval 0) h0; simp at hv
    rw [hfac, Polynomial.rootMultiplicity_C_mul (by norm_num), Polynomial.rootMultiplicity_mul hne,
      Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])]; simp
  · rw [Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, sub_eq_zero, Ne.symm hu])]
    simp [hu]

/-! ### §1. Isobaric Spectral Multisets and Conjugate-Self-Dual Involution Symmetry -/

section IsobaricSpectraAndCSD

/-- Abstract cuspidal block system on `C` with positive rank $m_c \ge 1$, real Langlands exponent
$\sigma_c$, central character $\omega_c \in \mathbb{C}^\times$, and conjugate-dual involution
$\tau : C \to C$. -/
structure CuspidalGrading (C : Type*) where
  /-- Degree / $\mathrm{GL}_{m_c}$ rank of each cuspidal block. -/
  rank : C → ℕ
  /-- Positivity $m_c \ge 1$. -/
  rank_pos : ∀ c : C, 0 < rank c
  /-- Real Langlands exponent $\sigma_c \in \mathbb{R}$. -/
  exponent : C → ℝ
  /-- Central character value $\omega_c \in \mathbb{C}^\times$. -/
  centralChar : C → ℂˣ
  /-- Conjugate-dual involution $\tau : C \to C$. -/
  conjDual : C → C
  /-- Involution law $\tau(\tau(c)) = c$. -/
  conjDual_involutive : Function.Involutive conjDual
  /-- Rank invariance $m_{\tau(c)} = m_c$. -/
  rank_conjDual : ∀ c : C, rank (conjDual c) = rank c
  /-- Exponent reversal $\sigma_{\tau(c)} = -\sigma_c$. -/
  exponent_conjDual : ∀ c : C, exponent (conjDual c) = -exponent c
  /-- Central character inversion $\omega_{\tau(c)} = \omega_c^{-1}$. -/
  centralChar_conjDual : ∀ c : C, centralChar (conjDual c) = (centralChar c)⁻¹
/-- Bijectivity of $\tau$, automatic unitarity ($\sigma_c = 0$), and quadratic central character
($\omega_c^2 = 1$, $\omega_c \in \{\pm 1\}$) for every $\tau$-fixed cuspidal block. -/
theorem CuspidalGrading.fixed_block_laws {C : Type*} (S : CuspidalGrading C) {c : C}
    (hfix : S.conjDual c = c) :
    Function.Bijective S.conjDual ∧ S.exponent c = 0 ∧
      (S.centralChar c) ^ 2 = 1 ∧ (S.centralChar c = 1 ∨ S.centralChar c = -1) := by
  have hexp : S.exponent c = 0 := by have h := S.exponent_conjDual c; rw [hfix] at h; linarith
  have hinv : S.centralChar c = (S.centralChar c)⁻¹ := by
    have h := S.centralChar_conjDual c; rwa [hfix] at h
  have hsq : (S.centralChar c) ^ 2 = 1 := by
    rw [sq]; conv_rhs => rw [← mul_inv_cancel (S.centralChar c)]; rw [← hinv]
  have hsqc : ((S.centralChar c : ℂ)) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
  refine ⟨S.conjDual_involutive.bijective, hexp, hsq, ?_⟩
  rcases mul_eq_zero.mp (show ((S.centralChar c : ℂ) - 1) * ((S.centralChar c : ℂ) + 1) = 0 by
    linear_combination hsqc) with h1 | h2
  · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
  · exact Or.inr (Units.ext (by change (S.centralChar c : ℂ) = -1; linear_combination h2))
/-- Predicate asserting that a cuspidal block $c$ is unitary ($\sigma_c = 0$). -/
@[expose] def CuspidalGrading.IsUnitaryBlock {C : Type*} (S : CuspidalGrading C)
    (c : C) : Prop := S.exponent c = 0
/-- Formal isobaric automorphic spectrum: finite multiset of cuspidal blocks under $\boxplus$. -/
abbrev IsobaricSpectrum (C : Type*) := Multiset C
/-- Total $\mathrm{GL}_n$-rank $\sum_{c \in M} m_c$ of an isobaric spectrum $M$. -/
@[expose] def isobaricTotalRank {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : ℕ := (M.map S.rank).sum
/-- Conjugate-dual isobaric spectrum $\tau(M) = \boxplus_{c \in M} \tau(c)$. -/
@[expose] def isobaricConjDual {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : IsobaricSpectrum C := M.map S.conjDual
/-- Unweighted Langlands exponent sum $\sum_{c \in M} \sigma_c$. -/
@[expose] def isobaricExponentSum {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : ℝ := (M.map S.exponent).sum
/-- Rank-weighted Langlands exponent sum $\sum_{c \in M} m_c \sigma_c$. -/
@[expose] def isobaricWeightedExponentSum {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : ℝ := (M.map fun c ↦ (S.rank c : ℝ) * S.exponent c).sum
/-- Total central character $\omega_M = \prod_{c \in M} \omega_c \in \mathbb{C}^\times$. -/
@[expose] def isobaricCentralChar {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : ℂˣ := (M.map S.centralChar).prod
/-- Conjugate-self-dual (CSD) predicate on an isobaric spectrum: $\tau(M) = M$. -/
@[expose] def IsCSDIsobaric {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : Prop := isobaricConjDual S M = M
/-- Total rank of the empty spectrum is $0$. -/
@[simp] theorem isobaricTotalRank_zero {C : Type*} (S : CuspidalGrading C) :
    isobaricTotalRank S 0 = 0 := by simp [isobaricTotalRank]
/-- Total rank of a singleton block $\{c\}$ is $m_c$. -/
@[simp] theorem isobaricTotalRank_singleton {C : Type*} (S : CuspidalGrading C) (c : C) :
    isobaricTotalRank S {c} = S.rank c := by simp [isobaricTotalRank]
/-- Total rank is additive under isobaric direct sum. -/
@[simp] theorem isobaricTotalRank_add {C : Type*} (S : CuspidalGrading C)
    (M₁ M₂ : IsobaricSpectrum C) :
    isobaricTotalRank S (M₁ + M₂) = isobaricTotalRank S M₁ + isobaricTotalRank S M₂ := by
  simp [isobaricTotalRank]
/-- Conjugate-dual of the empty spectrum is empty. -/
@[simp] theorem isobaricConjDual_zero {C : Type*} (S : CuspidalGrading C) :
    isobaricConjDual S 0 = 0 := by simp [isobaricConjDual]
/-- Conjugate-dual of a singleton $\{c\}$ is $\{\tau(c)\}$. -/
@[simp] theorem isobaricConjDual_singleton {C : Type*} (S : CuspidalGrading C) (c : C) :
    isobaricConjDual S {c} = {S.conjDual c} := by simp [isobaricConjDual]
/-- Conjugate-dual is additive under isobaric direct sum. -/
@[simp] theorem isobaricConjDual_add {C : Type*} (S : CuspidalGrading C)
    (M₁ M₂ : IsobaricSpectrum C) :
    isobaricConjDual S (M₁ + M₂) = isobaricConjDual S M₁ + isobaricConjDual S M₂ := by
  simp [isobaricConjDual]
/-- Conjugate-dual is an involution on isobaric spectra. -/
@[simp] theorem isobaricConjDual_involutive {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : isobaricConjDual S (isobaricConjDual S M) = M := by
  simp only [isobaricConjDual, Multiset.map_map, Function.comp_def, S.conjDual_involutive _,
    Multiset.map_id']
/-- Conjugate-dual preserves total rank. -/
@[simp] theorem isobaricTotalRank_conjDual {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : isobaricTotalRank S (isobaricConjDual S M) = isobaricTotalRank S M :=
  by simp only [isobaricTotalRank, isobaricConjDual, Multiset.map_map, Function.comp_def,
    S.rank_conjDual]
/-- Total rank vanishes iff $M = 0$, and dominates cardinality $|M| \le \mathrm{rank}(M)$. -/
theorem isobaricTotalRank_eq_zero_iff_and_card_le {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) :
    (isobaricTotalRank S M = 0 ↔ M = 0) ∧ M.card ≤ isobaricTotalRank S M := by
  have hle : M.card ≤ isobaricTotalRank S M := by
    induction M using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      have := S.rank_pos a; simp only [Multiset.card_cons, isobaricTotalRank, Multiset.map_cons,
        Multiset.sum_cons] at ih ⊢; omega
  exact ⟨⟨fun h0 ↦ Multiset.card_eq_zero.mp (by omega),
    fun h0 ↦ by rw [h0, isobaricTotalRank_zero]⟩, hle⟩
/-- Additivity and $\tau$-involution laws for exponent sums and central characters. -/
theorem isobaricExponent_and_centralChar_laws {C : Type*} (S : CuspidalGrading C)
    (M₁ M₂ : IsobaricSpectrum C) :
    isobaricExponentSum S (M₁ + M₂) = isobaricExponentSum S M₁ + isobaricExponentSum S M₂ ∧
      isobaricExponentSum S (isobaricConjDual S M₁) = -isobaricExponentSum S M₁ ∧
      isobaricWeightedExponentSum S (M₁ + M₂) =
        isobaricWeightedExponentSum S M₁ + isobaricWeightedExponentSum S M₂ ∧
      isobaricWeightedExponentSum S (isobaricConjDual S M₁) = -isobaricWeightedExponentSum S M₁ ∧
      isobaricCentralChar S (M₁ + M₂) = isobaricCentralChar S M₁ * isobaricCentralChar S M₂ ∧
      isobaricCentralChar S (isobaricConjDual S M₁) = (isobaricCentralChar S M₁)⁻¹ := by
  have hcd : isobaricExponentSum S (isobaricConjDual S M₁) = -isobaricExponentSum S M₁ ∧
      isobaricWeightedExponentSum S (isobaricConjDual S M₁) = -isobaricWeightedExponentSum S M₁ ∧
      isobaricCentralChar S (isobaricConjDual S M₁) = (isobaricCentralChar S M₁)⁻¹ := by
    induction M₁ using Multiset.induction with
    | empty => simp [isobaricExponentSum, isobaricWeightedExponentSum, isobaricCentralChar]
    | cons a s ih =>
      simp only [isobaricConjDual, Multiset.map_cons, isobaricExponentSum,
        isobaricWeightedExponentSum, isobaricCentralChar, Multiset.sum_cons, Multiset.prod_cons,
        S.rank_conjDual, S.exponent_conjDual, S.centralChar_conjDual] at ih ⊢
      exact ⟨by linarith, by linarith, by rw [ih.2.2, mul_inv]⟩
  exact ⟨by simp [isobaricExponentSum], hcd.1, by simp [isobaricWeightedExponentSum], hcd.2.1,
    by simp [isobaricCentralChar], hcd.2.2⟩
/-- Closure properties of `IsCSDIsobaric` and multiplicity symmetry
$\mathrm{mult}_M(\tau(c)) = \mathrm{mult}_M(c)$. -/
theorem isCSDIsobaric_closure_and_count_iff {C : Type*} [DecidableEq C]
    (S : CuspidalGrading C) (M₁ M₂ : IsobaricSpectrum C) :
    IsCSDIsobaric S 0 ∧ (IsCSDIsobaric S M₁ → IsCSDIsobaric S M₂ → IsCSDIsobaric S (M₁ + M₂)) ∧
      IsCSDIsobaric S (M₁ + isobaricConjDual S M₁) ∧
      (IsCSDIsobaric S M₁ ↔ ∀ c : C, M₁.count (S.conjDual c) = M₁.count c) := by
  refine ⟨by simp [IsCSDIsobaric], fun h₁ h₂ ↦ by rw [IsCSDIsobaric, isobaricConjDual_add, h₁, h₂],
    by simp [IsCSDIsobaric, add_comm], ⟨fun hcsd c ↦ ?_, fun hcnt ↦ ?_⟩⟩
  · exact (ist_count_map_invol S.conjDual_involutive M₁ c).symm.trans
      (congrArg (fun M : Multiset C ↦ M.count c) hcsd)
  · ext c; exact (ist_count_map_invol S.conjDual_involutive M₁ c).trans (hcnt c)
/-- Vanishing of $\sum \sigma_i$ and $\sum m_i \sigma_i$, and $\omega_M^2 = 1$, for CSD $M$. -/
theorem isobaricCSD_invariants {C : Type*} (S : CuspidalGrading C)
    {M : IsobaricSpectrum C} (hcsd : IsCSDIsobaric S M) :
    isobaricExponentSum S M = 0 ∧ isobaricWeightedExponentSum S M = 0 ∧
      (isobaricCentralChar S M) ^ 2 = 1 := by
  have hl := isobaricExponent_and_centralChar_laws S M 0
  have h1 := hl.2.1; rw [hcsd] at h1; have h2 := hl.2.2.2.1; rw [hcsd] at h2
  have h3 := hl.2.2.2.2.2; rw [hcsd] at h3
  refine ⟨by linarith, by linarith, ?_⟩
  rw [sq]; conv_rhs => rw [← mul_inv_cancel (isobaricCentralChar S M)]; rw [← h3]
/-- **Canonical Conjugate-Self-Dual Block Decomposition**: every CSD spectrum decomposes as
$M = M_{\mathrm{fix}} \boxplus M_{\mathrm{pair}} \boxplus \tau(M_{\mathrm{pair}})$ with
$M_{\mathrm{fix}}$ fixed/unitary and $M_{\mathrm{pair}}$ non-fixed and disjoint from its dual. -/
theorem csd_canonical_pair_decomp {C : Type*} (S : CuspidalGrading C)
    {M : IsobaricSpectrum C} (hcsd : IsCSDIsobaric S M) :
    ∃ M_fix M_pair : IsobaricSpectrum C, M = M_fix + M_pair + isobaricConjDual S M_pair ∧
      (∀ c ∈ M_fix, S.conjDual c = c ∧ S.exponent c = 0 ∧ (S.centralChar c) ^ 2 = 1) ∧
      (∀ c ∈ M_pair, S.conjDual c ≠ c) ∧ (∀ c : C, ¬ (c ∈ M_pair ∧ S.conjDual c ∈ M_pair)) := by
  classical
  suffices hs : ∀ n : ℕ, ∀ M : IsobaricSpectrum C, M.card ≤ n → IsCSDIsobaric S M →
      ∃ Mf Mp : IsobaricSpectrum C, M = Mf + Mp + isobaricConjDual S Mp ∧
        (∀ c ∈ Mf, S.conjDual c = c ∧ S.exponent c = 0 ∧ (S.centralChar c) ^ 2 = 1) ∧
        (∀ c ∈ Mp, S.conjDual c ≠ c) ∧ (∀ c : C, ¬ (c ∈ Mp ∧ S.conjDual c ∈ Mp)) from
    hs M.card M le_rfl hcsd
  intro n; induction n with
  | zero =>
    intro M hc _; exact ⟨0, 0, by simp [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)],
      by simp, by simp, by simp⟩
  | succ n ih =>
    intro M hc hMcsd; by_cases hM0 : M = 0
    · exact ⟨0, 0, by simp [hM0], by simp, by simp, by simp⟩
    · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hM0
      by_cases hfix : S.conjDual a = a
      · let M' := M.erase a; have hMeq : M = a ::ₘ M' := (Multiset.cons_erase ha).symm
        have hc' : M'.card ≤ n := by have := congrArg Multiset.card hMeq; simp at this; omega
        have hcsd' : IsCSDIsobaric S M' := (Multiset.cons_inj_right a).mp <| by
          simpa [isobaricConjDual, hfix] using
            (show isobaricConjDual S (a ::ₘ M') = a ::ₘ M' by rw [← hMeq]; exact hMcsd)
        obtain ⟨Mf, Mp, hdec, hfm, hpn, hpd⟩ := ih M' hc' hcsd'
        refine ⟨a ::ₘ Mf, Mp, by rw [hMeq, hdec, Multiset.cons_add, Multiset.cons_add], fun c hm ↦
          (Multiset.mem_cons.mp hm).elim (fun h ↦ h ▸ ⟨hfix, (S.fixed_block_laws hfix).2.1,
            (S.fixed_block_laws hfix).2.2.1⟩) (hfm c), hpn, hpd⟩
      · let k := M.count a; have hk : 0 < k := Multiset.count_pos.mpr ha
        have hcnt := (isCSDIsobaric_closure_and_count_iff S M 0).2.2.2.mp hMcsd
        let M' := M.filter fun x ↦ x ≠ a ∧ x ≠ S.conjDual a
        have hMeq : M = Multiset.replicate k a + Multiset.replicate k (S.conjDual a) + M' := by
          ext c; simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter, M']
          by_cases hca : c = a
          · subst hca; simp [hfix, k]
          · by_cases hct : c = S.conjDual a
            · subst hct; simp [Ne.symm hfix, hcnt a, k]
            · simp [hca, hct, Ne.symm hca, Ne.symm hct]
        have hc' : M'.card ≤ n := by have := congrArg Multiset.card hMeq; simp at this; omega
        have hcsd' : IsCSDIsobaric S M' := by
          rw [(isCSDIsobaric_closure_and_count_iff S M' 0).2.2.2]; intro c
          have hcond : (S.conjDual c ≠ a ∧ S.conjDual c ≠ S.conjDual a) ↔
              (c ≠ a ∧ c ≠ S.conjDual a) :=
            ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (congrArg S.conjDual h),
                fun h ↦ h1 (by rw [h, S.conjDual_involutive a])⟩,
             fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by
                have := congrArg S.conjDual h; simpa [S.conjDual_involutive c] using this),
                fun h ↦ h1 (S.conjDual_involutive.injective h)⟩⟩
          simp only [Multiset.count_filter, M', hcond, hcnt c]
        obtain ⟨Mf, Mp, hdec, hfm, hpn, hpd⟩ := ih M' hc' hcsd'
        have hta_np : S.conjDual a ∉ Mp := fun hm ↦ (by simp [M'] : S.conjDual a ∉ M')
          (by rw [hdec]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hm))))
        refine ⟨Mf, Multiset.replicate k a + Mp,
          by rw [hMeq, hdec, isobaricConjDual_add, show isobaricConjDual S (Multiset.replicate k a)
            = Multiset.replicate k (S.conjDual a) by simp [isobaricConjDual]]; abel,
          hfm, fun c hm ↦ (Multiset.mem_add.mp hm).elim
            (fun h1 ↦ (Multiset.mem_replicate.mp h1).2.symm ▸ hfix) (hpn c), fun c ⟨hc1, hc2⟩ ↦ ?_⟩
        rcases Multiset.mem_add.mp hc1 with h1 | h1 <;> rcases Multiset.mem_add.mp hc2 with h2 | h2
        · rw [(Multiset.mem_replicate.mp h1).2] at h2; exact hfix (Multiset.mem_replicate.mp h2).2
        · rw [(Multiset.mem_replicate.mp h1).2] at h2; exact hta_np h2
        · have := congrArg S.conjDual (Multiset.mem_replicate.mp h2).2
          rw [show c = S.conjDual a by simpa [S.conjDual_involutive c] using this] at h1
          exact hta_np h1
        · exact hpd c ⟨h1, h2⟩
/-- **CSD Rank Parity and Odd-Rank Unitary Fixed-Block Existence**: every CSD spectrum of odd
total rank or odd cardinality contains a $\tau$-fixed unitary cuspidal block. -/
theorem csd_totalRank_parity_and_odd_fixed {C : Type*} (S : CuspidalGrading C)
    {M : IsobaricSpectrum C} (hcsd : IsCSDIsobaric S M) :
    (isobaricTotalRank S M % 2 = 1 ∨ M.card % 2 = 1) →
      ∃ c ∈ M, S.conjDual c = c ∧ S.exponent c = 0 := by
  intro hodd; obtain ⟨Mf, Mp, hdec, hfm, _, _⟩ := csd_canonical_pair_decomp S hcsd
  have hr : isobaricTotalRank S M = isobaricTotalRank S Mf + 2 * isobaricTotalRank S Mp := by
    rw [hdec, isobaricTotalRank_add, isobaricTotalRank_add, isobaricTotalRank_conjDual]; omega
  have hc : M.card = Mf.card + 2 * Mp.card := by
    rw [hdec, Multiset.card_add, Multiset.card_add, isobaricConjDual, Multiset.card_map]; omega
  have hne : Mf ≠ 0 := fun h0 ↦ by
    subst h0; rw [isobaricTotalRank_zero] at hr; rw [Multiset.card_zero] at hc; omega
  obtain ⟨c, hcm⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨c, by rw [hdec]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hcm))),
    (hfm c hcm).1, (hfm c hcm).2.1⟩

end IsobaricSpectraAndCSD

/-! ### §2. Formal Local Euler Polynomials, Rankin--Selberg Convolution & Asai Factorization -/

section LocalEulerAndAsaiFactorization

/-- Local Satake parameter multiset: a finite multiset of complex Frobenius eigenvalues. -/
abbrev LocalSatakeMultiset := Multiset ℂ
/-- Inverse local Euler polynomial $P_A(X) = \prod_{u \in A} (1 - u X) \in \mathbb{C}[X]$. -/
@[expose] def satakeEulerInvPoly (A : LocalSatakeMultiset) : ℂ[X] :=
  (A.map fun u ↦ (1 : ℂ[X]) - C u * X).prod

/-- Inverse Euler polynomial of the empty Satake multiset is $1$. -/
@[simp] theorem satakeEulerInvPoly_zero : satakeEulerInvPoly 0 = 1 := by simp [satakeEulerInvPoly]
/-- Inverse Euler polynomial of a singleton $\{u\}$ is $1 - u X$. -/
@[simp] theorem satakeEulerInvPoly_singleton (u : ℂ) :
    satakeEulerInvPoly {u} = (1 : ℂ[X]) - C u * X := by simp [satakeEulerInvPoly]
/-- Inverse Euler polynomial is multiplicative under isobaric sum. -/
@[simp] theorem satakeEulerInvPoly_add (A B : LocalSatakeMultiset) :
    satakeEulerInvPoly (A + B) = satakeEulerInvPoly A * satakeEulerInvPoly B := by
  simp [satakeEulerInvPoly]
/-- Every inverse local Euler polynomial has constant term $P_A(0) = 1$. -/
@[simp] theorem satakeEulerInvPoly_eval_zero (A : LocalSatakeMultiset) :
    (satakeEulerInvPoly A).eval 0 = 1 := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [show a ::ₘ s = {a} + s by simp, satakeEulerInvPoly_add, satakeEulerInvPoly_singleton,
      Polynomial.eval_mul, ih]; simp
/-- Every inverse local Euler polynomial is nonzero. -/
theorem satakeEulerInvPoly_ne_zero (A : LocalSatakeMultiset) : satakeEulerInvPoly A ≠ 0 :=
  fun h ↦ zero_ne_one <| by
    have h0 := satakeEulerInvPoly_eval_zero A; rwa [h, Polynomial.eval_zero] at h0
private lemma ist_eulerInvPoly_rootMult (M : LocalSatakeMultiset) {u : ℂ} (hu : u ≠ 0) :
    (satakeEulerInvPoly M).rootMultiplicity u⁻¹ = M.count u := by
  induction M using Multiset.induction with
  | empty =>
    rw [satakeEulerInvPoly_zero, Multiset.count_zero]
    exact Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
  | cons a s ih =>
    rw [show satakeEulerInvPoly (a ::ₘ s) = ((1 : ℂ[X]) - C a * X) * satakeEulerInvPoly s by
        rw [show a ::ₘ s = {a} + s by simp, satakeEulerInvPoly_add, satakeEulerInvPoly_singleton],
      Polynomial.rootMultiplicity_mul
        (mul_ne_zero (ist_linearFactor_ne_zero a) (satakeEulerInvPoly_ne_zero s)),
      ist_rootMult_linearFactor a u⁻¹ (inv_ne_zero hu), inv_inv, ih, Multiset.count_cons, add_comm]
    by_cases hau : a = u <;> simp [hau, Ne.symm]
/-- Linear coefficient $-\sum_{u \in A} u$ and degree bound $\deg P_A \le |A|$ (exact when
$0 \notin A$). -/
theorem satakeEulerInvPoly_coeff_one_and_deg (A : LocalSatakeMultiset) :
    (satakeEulerInvPoly A).coeff 1 = -A.sum ∧ (satakeEulerInvPoly A).natDegree ≤ A.card ∧
      ((0 : ℂ) ∉ A → (satakeEulerInvPoly A).natDegree = A.card) := by
  induction A using Multiset.induction with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    have hmul : satakeEulerInvPoly (a ::ₘ s) = ((1 : ℂ[X]) - C a * X) * satakeEulerInvPoly s := by
      rw [show a ::ₘ s = {a} + s by simp, satakeEulerInvPoly_add, satakeEulerInvPoly_singleton]
    have hdl : ((1 : ℂ[X]) - C a * X).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans <|
      max_le (by simp) <| (Polynomial.natDegree_C_mul_le a X).trans Polynomial.natDegree_X_le
    have h0s : (satakeEulerInvPoly s).coeff 0 = 1 := by simp [Polynomial.coeff_zero_eq_eval_zero]
    have h0l : ((1 : ℂ[X]) - C a * X).coeff 0 = 1 := by simp
    have h1l : ((1 : ℂ[X]) - C a * X).coeff 1 = -a := by simp [Polynomial.coeff_one]
    refine ⟨by rw [hmul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0l, h1l, h0s, ih.1, Multiset.sum_cons]
               ring,
      by rw [hmul, Multiset.card_cons]; exact Polynomial.natDegree_mul_le.trans (by omega),
      fun h0 ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ Multiset.mem_cons_self a s)
    have hdeq : ((1 : ℂ[X]) - C a * X).natDegree = 1 := by
      have hlt : (C (1 : ℂ)).natDegree < (C (-a) * X).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (neg_ne_zero.mpr ha0),
          Polynomial.natDegree_X]; omega
      rw [show (1 : ℂ[X]) - C a * X = C (-a) * X + C (1 : ℂ) by simp [sub_eq_add_neg, add_comm],
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
        Polynomial.natDegree_C_mul (neg_ne_zero.mpr ha0), Polynomial.natDegree_X]
    rw [hmul, Polynomial.natDegree_mul (ist_linearFactor_ne_zero a) (satakeEulerInvPoly_ne_zero s),
      hdeq, ih.2.2 fun h ↦ h0 (Multiset.mem_cons_of_mem h), Multiset.card_cons, Nat.add_comm]
/-- **Uniqueness of Non-Zero Satake Multisets**: if $0 \notin A$ and $0 \notin B$, then
$P_A(X) = P_B(X) \iff A = B$. -/
theorem satakeEulerInvPoly_eq_iff {A B : LocalSatakeMultiset}
    (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B) :
    satakeEulerInvPoly A = satakeEulerInvPoly B ↔ A = B := by
  refine ⟨fun hp ↦ ?_, fun hAB ↦ by rw [hAB]⟩
  ext u; by_cases hu : u = 0
  · subst hu; rw [Multiset.count_eq_zero_of_notMem hA, Multiset.count_eq_zero_of_notMem hB]
  · rw [← ist_eulerInvPoly_rootMult A hu, ← ist_eulerInvPoly_rootMult B hu, hp]
/-- Local twisted shift $A(\sigma)$ scaling each Satake parameter by $q^{-\sigma}$ ($q > 0$). -/
@[expose] def satakeShift (q σ : ℝ) (A : LocalSatakeMultiset) : LocalSatakeMultiset :=
  A.map fun u ↦ ((q ^ (-σ) : ℝ) : ℂ) * u
/-- Shift-composition, additivity, and Euler-polynomial substitution $P_{A(\sigma)}(X) =
P_A(q^{-\sigma} X)$. -/
theorem satakeShift_laws {q : ℝ} (hq : 0 < q) (σ₁ σ₂ : ℝ) (A B : LocalSatakeMultiset) :
    satakeShift q 0 A = A ∧ satakeShift q σ₂ (satakeShift q σ₁ A) = satakeShift q (σ₁ + σ₂) A ∧
      satakeShift q σ₁ (A + B) = satakeShift q σ₁ A + satakeShift q σ₁ B ∧
      satakeEulerInvPoly (satakeShift q σ₁ A) =
        (satakeEulerInvPoly A).comp (C ((q ^ (-σ₁) : ℝ) : ℂ) * X) := by
  refine ⟨by simp [satakeShift], ?_, by simp [satakeShift], ?_⟩
  · simp only [satakeShift, Multiset.map_map, Function.comp_def]; congr 1; ext u
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hq]; ring_nf
  · induction A using Multiset.induction with
    | empty => simp [satakeShift]
    | cons a s ih =>
      rw [show a ::ₘ s = {a} + s by simp, satakeEulerInvPoly_add, satakeEulerInvPoly_singleton,
        show satakeShift q σ₁ ({a} + s) = {((q ^ (-σ₁) : ℝ) : ℂ) * a} + satakeShift q σ₁ s by
          simp [satakeShift],
        satakeEulerInvPoly_add, satakeEulerInvPoly_singleton, Polynomial.mul_comp, ih]; congr 1
      simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, map_mul]; ring
/-- Formal Rankin--Selberg product multiset $\{u v : u \in A, v \in B\}$. -/
@[expose] def rankinSelbergMultiset (A B : LocalSatakeMultiset) : LocalSatakeMultiset :=
  (A ×ˢ B).map fun p ↦ p.1 * p.2
/-- Formal local Rankin--Selberg inverse Euler polynomial $P_{\mathrm{RS}}(A, B; X)$. -/
@[expose] def satakeRankinSelbergInvPoly (A B : LocalSatakeMultiset) : ℂ[X] :=
  satakeEulerInvPoly (rankinSelbergMultiset A B)
/-- Symmetry, bilinearity over isobaric direct sums, and shift compatibility of
$P_{\mathrm{RS}}(A, B; X)$. -/
theorem satakeRankinSelbergInvPoly_laws {q : ℝ} (hq : 0 < q) (σ₁ σ₂ : ℝ)
    (A A' B : LocalSatakeMultiset) :
    satakeRankinSelbergInvPoly A B = satakeRankinSelbergInvPoly B A ∧
      satakeRankinSelbergInvPoly (A + A') B =
        satakeRankinSelbergInvPoly A B * satakeRankinSelbergInvPoly A' B ∧
      satakeRankinSelbergInvPoly B (A + A') =
        satakeRankinSelbergInvPoly B A * satakeRankinSelbergInvPoly B A' ∧
      satakeRankinSelbergInvPoly (satakeShift q σ₁ A) (satakeShift q σ₂ B) =
        (satakeRankinSelbergInvPoly A B).comp (C ((q ^ (-(σ₁ + σ₂)) : ℝ) : ℂ) * X) := by
  have hshift_ms : rankinSelbergMultiset (satakeShift q σ₁ A) (satakeShift q σ₂ B) =
      satakeShift q (σ₁ + σ₂) (rankinSelbergMultiset A B) := by
    induction A using Multiset.induction with
    | empty => simp [rankinSelbergMultiset, satakeShift]
    | cons a s ih =>
      simp only [satakeShift, Multiset.map_cons, rankinSelbergMultiset, Multiset.cons_product,
        Multiset.map_add, Multiset.map_map, Function.comp_def] at ih ⊢
      rw [ih]; congr 1; refine Multiset.map_congr rfl fun b _ ↦ ?_
      rw [show ((q ^ (-σ₁) : ℝ) : ℂ) * a * (((q ^ (-σ₂) : ℝ) : ℂ) * b) =
        (((q ^ (-σ₁) : ℝ) : ℂ) * ((q ^ (-σ₂) : ℝ) : ℂ)) * (a * b) by ring,
        ← Complex.ofReal_mul, ← Real.rpow_add hq]; ring_nf
  have hcomm_ms : rankinSelbergMultiset A B = rankinSelbergMultiset B A := by
    clear hshift_ms; induction A using Multiset.induction with
    | empty => simp [rankinSelbergMultiset]
    | cons a s ih =>
      simp only [rankinSelbergMultiset, Multiset.cons_product, Multiset.product_cons,
        Multiset.map_add, Multiset.map_map, Function.comp_def] at ih ⊢
      rw [ih]; congr 1; exact Multiset.map_congr rfl fun b _ ↦ mul_comm a b
  refine ⟨by simp [satakeRankinSelbergInvPoly, hcomm_ms],
    by simp [satakeRankinSelbergInvPoly, rankinSelbergMultiset, Multiset.add_product],
    by simp [satakeRankinSelbergInvPoly, rankinSelbergMultiset, Multiset.product_add],
    by rw [satakeRankinSelbergInvPoly, hshift_ms]
       exact (satakeShift_laws hq (σ₁ + σ₂) 0 (rankinSelbergMultiset A B) 0).2.2.2⟩
/-- Diagonal-square Satake multiset $\{u^2 : u \in A\}$. -/
@[expose] def diagSqSatakeMultiset (A : LocalSatakeMultiset) : LocalSatakeMultiset :=
  A.map fun u ↦ u * u
/-- Exterior-square Satake multiset $\Lambda^2(A) = \{u_i u_j : i < j\}$. -/
@[expose] def ext2SatakeMultiset (A : LocalSatakeMultiset) : LocalSatakeMultiset :=
  Quot.liftOn A (List.rec (0 : Multiset ℂ) fun a t r ↦ (t.map (a * ·) : Multiset ℂ) + r)
    fun _ _ h ↦ by
      induction h with
      | nil => rfl
      | cons a h' ih =>
        dsimp only; rw [ih]; congr 1; exact Quotient.sound (List.Perm.map (a * ·) h')
      | swap a b t =>
        dsimp only; rw [List.map_cons, List.map_cons, ist_coe_cons, ist_coe_cons, mul_comm b a,
          Multiset.cons_add, Multiset.cons_add]; congr 1; abel
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- Symmetric-square Satake multiset $\mathrm{Sym}^2(A) = \mathrm{diagSq}(A) \boxplus \Lambda^2(A)$.
-/
@[expose] def sym2SatakeMultiset (A : LocalSatakeMultiset) : LocalSatakeMultiset :=
  diagSqSatakeMultiset A + ext2SatakeMultiset A
/-- Exterior-square of the empty Satake multiset is empty. -/
@[simp] theorem ext2SatakeMultiset_zero : ext2SatakeMultiset 0 = 0 := rfl
/-- Symmetric-square of the empty Satake multiset is empty. -/
@[simp] theorem sym2SatakeMultiset_zero : sym2SatakeMultiset 0 = 0 := by
  simp [sym2SatakeMultiset, diagSqSatakeMultiset]
/-- Cons recursion for $\Lambda^2(a :: A)$ and $\mathrm{Sym}^2(a :: A)$. -/
theorem sym2_ext2_satakeMultiset_cons (a : ℂ) (A : LocalSatakeMultiset) :
    ext2SatakeMultiset (a ::ₘ A) = A.map (a * ·) + ext2SatakeMultiset A ∧
      sym2SatakeMultiset (a ::ₘ A) = (a * a) ::ₘ (A.map (a * ·) + sym2SatakeMultiset A) := by
  have he : ext2SatakeMultiset (a ::ₘ A) = A.map (a * ·) + ext2SatakeMultiset A := by
    induction A using Quot.inductionOn; rfl
  refine ⟨he, ?_⟩
  simp only [sym2SatakeMultiset, diagSqSatakeMultiset, Multiset.map_cons, he, Multiset.cons_add]
  congr 1; abel

/-- Exact multiset identities for $\mathrm{Sym}^2$, $\Lambda^2$, $\mathrm{RS}(A, A)$, isobaric
additivity, and binomial cardinalities. -/
theorem sym2_ext2_multiset_identities (A B : LocalSatakeMultiset) :
    sym2SatakeMultiset A = diagSqSatakeMultiset A + ext2SatakeMultiset A ∧
      rankinSelbergMultiset A A = sym2SatakeMultiset A + ext2SatakeMultiset A ∧
      ext2SatakeMultiset (A + B) =
        ext2SatakeMultiset A + ext2SatakeMultiset B + rankinSelbergMultiset A B ∧
      sym2SatakeMultiset (A + B) =
        sym2SatakeMultiset A + sym2SatakeMultiset B + rankinSelbergMultiset A B ∧
      2 * (sym2SatakeMultiset A).card = A.card * (A.card + 1) ∧
      2 * (ext2SatakeMultiset A).card = A.card * (A.card - 1) := by
  have hrs : rankinSelbergMultiset A A = sym2SatakeMultiset A + ext2SatakeMultiset A := by
    induction A using Multiset.induction with
    | empty => simp [rankinSelbergMultiset]
    | cons a s ih =>
      have h1 : ((a ::ₘ s).map fun y ↦ (a, y)).map (fun p : ℂ × ℂ ↦ p.1 * p.2) =
          (a * a) ::ₘ s.map (a * ·) := by simp [Multiset.map_map]
      have h2 : (s.map fun x ↦ (x, a)).map (fun p : ℂ × ℂ ↦ p.1 * p.2) = s.map (a * ·) := by
        simp only [Multiset.map_map, Function.comp_def]
        exact Multiset.map_congr rfl fun x _ ↦ mul_comm x a
      rw [rankinSelbergMultiset, Multiset.cons_product, Multiset.map_add, Multiset.product_cons,
        Multiset.map_add, h1, h2,
        show (s ×ˢ s).map (fun p : ℂ × ℂ ↦ p.1 * p.2) = rankinSelbergMultiset s s from rfl, ih,
        (sym2_ext2_satakeMultiset_cons a s).1, (sym2_ext2_satakeMultiset_cons a s).2,
        Multiset.cons_add, Multiset.cons_add]; congr 1; abel
  have hext_add : ext2SatakeMultiset (A + B) =
      ext2SatakeMultiset A + ext2SatakeMultiset B + rankinSelbergMultiset A B := by
    clear hrs; induction A using Multiset.induction with
    | empty => simp [rankinSelbergMultiset]
    | cons a s ih =>
      rw [Multiset.cons_add, (sym2_ext2_satakeMultiset_cons a (s + B)).1, ih,
        (sym2_ext2_satakeMultiset_cons a s).1, Multiset.map_add,
        show rankinSelbergMultiset (a ::ₘ s) B = B.map (a * ·) + rankinSelbergMultiset s B by
          simp [rankinSelbergMultiset, Multiset.cons_product, Multiset.map_map]]; abel
  have hcard_ext : 2 * (ext2SatakeMultiset A).card = A.card * (A.card - 1) := by
    clear hrs hext_add; induction A using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [(sym2_ext2_satakeMultiset_cons a s).1, Multiset.card_add, Multiset.card_map,
        Multiset.card_cons]
      rcases Nat.eq_zero_or_pos s.card with hs0 | hsp
      · rw [Multiset.card_eq_zero.mp hs0]; simp
      · have : (s.card + 1) * s.card = s.card * (s.card - 1) + 2 * s.card := by zify [hsp]; ring
        simp only [Nat.add_sub_cancel]; linarith
  refine ⟨rfl, hrs, hext_add,
    by simp only [sym2SatakeMultiset, diagSqSatakeMultiset, Multiset.map_add, hext_add]; abel, ?_,
    hcard_ext⟩
  rw [sym2SatakeMultiset, Multiset.card_add, diagSqSatakeMultiset, Multiset.card_map]
  rcases Nat.eq_zero_or_pos A.card with ha0 | hap
  · rw [Multiset.card_eq_zero.mp ha0]; simp
  · have : A.card * (A.card + 1) = 2 * A.card + A.card * (A.card - 1) := by zify [hap]; ring
    linarith

/-- Symmetric-square local inverse Euler polynomial $P_{\mathrm{Sym}^2}(A; X)$. -/
@[expose] def satakeSym2InvPoly (A : LocalSatakeMultiset) : ℂ[X] :=
  satakeEulerInvPoly (sym2SatakeMultiset A)
/-- Exterior-square local inverse Euler polynomial $P_{\Lambda^2}(A; X)$. -/
@[expose] def satakeExt2InvPoly (A : LocalSatakeMultiset) : ℂ[X] :=
  satakeEulerInvPoly (ext2SatakeMultiset A)
/-- Inert Asai local inverse Euler polynomial $P_{\mathrm{As}^\varepsilon}(A; X)$
($\varepsilon \in \{\pm 1\}$). -/
@[expose] def satakeAsaiInvPoly (ε : ℤˣ) (A : LocalSatakeMultiset) : ℂ[X] :=
  satakeEulerInvPoly (A.map fun u ↦ ((ε : ℤ) : ℂ) * u) * (satakeExt2InvPoly A).comp (X ^ 2)

/-- **Split & Inert Rankin--Selberg / Symmetric / Exterior / Asai Factorizations** at $X$ and $X^2$,
and exact isobaric direct-sum factorizations. -/
theorem satakeSym2_ext2_asai_factorizations (ε : ℤˣ) (A B : LocalSatakeMultiset) :
    satakeSym2InvPoly A * satakeExt2InvPoly A = satakeRankinSelbergInvPoly A A ∧
      satakeAsaiInvPoly 1 A * satakeAsaiInvPoly (-1) A =
        (satakeRankinSelbergInvPoly A A).comp (X ^ 2) ∧
      satakeSym2InvPoly (A + B) =
        satakeSym2InvPoly A * satakeSym2InvPoly B * satakeRankinSelbergInvPoly A B ∧
      satakeExt2InvPoly (A + B) =
        satakeExt2InvPoly A * satakeExt2InvPoly B * satakeRankinSelbergInvPoly A B ∧
      satakeAsaiInvPoly ε (A + B) =
        satakeAsaiInvPoly ε A * satakeAsaiInvPoly ε B *
          (satakeRankinSelbergInvPoly A B).comp (X ^ 2) := by
  have hdiag : satakeEulerInvPoly (A.map fun u ↦ ((1 : ℤ) : ℂ) * u) *
      satakeEulerInvPoly (A.map fun u ↦ ((-1 : ℤ) : ℂ) * u) =
      (satakeEulerInvPoly (diagSqSatakeMultiset A)).comp (X ^ 2) := by
    induction A using Multiset.induction with
    | empty => simp [diagSqSatakeMultiset]
    | cons a s ih =>
      rw [show a ::ₘ s = {a} + s by simp, Multiset.map_add, Multiset.map_add,
        satakeEulerInvPoly_add, satakeEulerInvPoly_add, diagSqSatakeMultiset, Multiset.map_add,
        satakeEulerInvPoly_add, Polynomial.mul_comp,
        show ({a} : Multiset ℂ).map (fun u ↦ ((1 : ℤ) : ℂ) * u) = {a} by simp,
        show ({a} : Multiset ℂ).map (fun u ↦ ((-1 : ℤ) : ℂ) * u) = {-a} by simp,
        show ({a} : Multiset ℂ).map (fun u ↦ u * u) = {a * a} by simp, mul_mul_mul_comm, ih]
      congr 1; simp only [satakeEulerInvPoly_singleton, Polynomial.sub_comp, Polynomial.one_comp,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, map_mul, map_neg]; ring
  have hid := sym2_ext2_multiset_identities A B
  refine ⟨by rw [satakeSym2InvPoly, satakeExt2InvPoly, ← satakeEulerInvPoly_add, ← hid.2.1,
      satakeRankinSelbergInvPoly], ?_,
    by simp only [satakeSym2InvPoly, satakeRankinSelbergInvPoly, hid.2.2.2.1,
      satakeEulerInvPoly_add],
    by simp only [satakeExt2InvPoly, satakeRankinSelbergInvPoly, hid.2.2.1, satakeEulerInvPoly_add],
    by simp only [satakeAsaiInvPoly, satakeExt2InvPoly, satakeRankinSelbergInvPoly,
      Multiset.map_add, hid.2.2.1, satakeEulerInvPoly_add, Polynomial.mul_comp]; ring⟩
  have hL : satakeAsaiInvPoly 1 A * satakeAsaiInvPoly (-1) A =
      (satakeEulerInvPoly (diagSqSatakeMultiset A) * satakeExt2InvPoly A *
        satakeExt2InvPoly A).comp (X ^ 2) := by
    rw [satakeAsaiInvPoly, satakeAsaiInvPoly]; simp only [Units.val_one, Units.val_neg]
    rw [mul_mul_mul_comm, hdiag]; simp only [Polynomial.mul_comp]; ring
  rw [hL, satakeExt2InvPoly, ← satakeEulerInvPoly_add, ← hid.1, ← satakeEulerInvPoly_add,
    ← hid.2.1, satakeRankinSelbergInvPoly]
/-- Order of vanishing of $P \in \mathbb{C}[X]$ at $X = 1$ (exact $(1 - X)$-adic multiplicity). -/
@[expose] def satakeEulerOneOrder (P : ℂ[X]) : ℕ := P.rootMultiplicity 1
/-- Exact $(1 - X)$-order additivity and closed-form count evaluations at $X = 1$. -/
theorem satakeEulerOneOrder_laws (A B : LocalSatakeMultiset) :
    satakeEulerOneOrder (satakeEulerInvPoly A) = A.count 1 ∧
      satakeEulerOneOrder ((satakeEulerInvPoly A).comp (X ^ 2)) = A.count 1 ∧
      satakeEulerOneOrder (satakeEulerInvPoly (A + B)) =
        satakeEulerOneOrder (satakeEulerInvPoly A) + satakeEulerOneOrder (satakeEulerInvPoly B) ∧
      satakeEulerOneOrder (satakeSym2InvPoly A) + satakeEulerOneOrder (satakeExt2InvPoly A) =
        satakeEulerOneOrder (satakeRankinSelbergInvPoly A A) ∧
      satakeEulerOneOrder (satakeAsaiInvPoly 1 A) +
          satakeEulerOneOrder (satakeAsaiInvPoly (-1) A) =
        satakeEulerOneOrder ((satakeRankinSelbergInvPoly A A).comp (X ^ 2)) := by
  have hsq : satakeEulerOneOrder ((satakeEulerInvPoly A).comp (X ^ 2)) = A.count 1 := by
    induction A using Multiset.induction with
    | empty =>
      rw [satakeEulerInvPoly_zero, Polynomial.one_comp, Multiset.count_zero, satakeEulerOneOrder]
      exact Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
    | cons a s ih =>
      have hne_s : (satakeEulerInvPoly s).comp (X ^ 2) ≠ 0 := fun h0 ↦ by
        have hv := congrArg (Polynomial.eval 0) h0
        simp [Polynomial.eval_comp, satakeEulerInvPoly_eval_zero] at hv
      rw [show (satakeEulerInvPoly (a ::ₘ s)).comp (X ^ 2) =
          (((1 : ℂ[X]) - C a * X).comp (X ^ 2)) * (satakeEulerInvPoly s).comp (X ^ 2) by
          rw [show a ::ₘ s = {a} + s by simp, satakeEulerInvPoly_add, satakeEulerInvPoly_singleton,
            Polynomial.mul_comp],
        satakeEulerOneOrder,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (ist_linearFactor_comp_X_sq_ne_zero a) hne_s),
        ist_rootMult_one_linearFactor_sq, ← satakeEulerOneOrder, ih, Multiset.count_cons, add_comm]
      by_cases ha : a = 1 <;> simp [ha, Ne.symm]
  have hfac := satakeSym2_ext2_asai_factorizations 1 A B
  have hasai_ne : ∀ ε : ℤˣ, satakeAsaiInvPoly ε A ≠ 0 := fun ε h0 ↦ by
    have hv := congrArg (Polynomial.eval 0) h0
    simp [satakeAsaiInvPoly, Polynomial.eval_comp, satakeEulerInvPoly_eval_zero,
      satakeExt2InvPoly] at hv
  refine ⟨by simpa [satakeEulerOneOrder] using ist_eulerInvPoly_rootMult A one_ne_zero, hsq,
    by rw [satakeEulerOneOrder, satakeEulerInvPoly_add]
       exact Polynomial.rootMultiplicity_mul
         (mul_ne_zero (satakeEulerInvPoly_ne_zero A) (satakeEulerInvPoly_ne_zero B)),
    by rw [← hfac.1]; exact (Polynomial.rootMultiplicity_mul
         (mul_ne_zero (satakeEulerInvPoly_ne_zero _) (satakeEulerInvPoly_ne_zero _))).symm,
    by rw [← hfac.2.1]
       exact (Polynomial.rootMultiplicity_mul (mul_ne_zero (hasai_ne 1) (hasai_ne (-1)))).symm⟩

end LocalEulerAndAsaiFactorization

/-! ### §3. Jacquet--Shalika Pole-Order Counting & Uniqueness of Isobaric Decompositions -/

section JacquetShalikaPoleOrderAndRigidity

/-- Predicate asserting that every cuspidal block in $M$ is unitary ($\sigma_c = 0$). -/
@[expose] def IsUnitaryIsobaric {C : Type*} (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) : Prop := ∀ c ∈ M, S.exponent c = 0
/-- Formal Jacquet--Shalika Rankin--Selberg pole-order pairing
$\mathrm{ord}_{s=1}(M_1, M_2) = \sum_c \mathrm{mult}_{M_1}(c) \cdot \mathrm{mult}_{M_2}(\tau(c))$.
-/
@[expose] def isobaricPoleOrder {C : Type*} [DecidableEq C] (S : CuspidalGrading C)
    (M₁ M₂ : IsobaricSpectrum C) : ℕ :=
  M₁.toFinset.sum fun c ↦ M₁.count c * M₂.count (S.conjDual c)
/-- Unitary-line Hermitian pole-order pairing at $s = 1$ for $L(s, M_1 \times \overline{M_2})$. -/
@[expose] def isobaricHermitianPoleOrder {C : Type*} [DecidableEq C] (S : CuspidalGrading C)
    (M₁ M₂ : IsobaricSpectrum C) : ℕ :=
  (M₁.toFinset.filter fun c ↦ S.exponent c = 0).sum fun c ↦ M₁.count c * M₂.count c

private lemma isobaricPoleOrder_sum_finset {C : Type*} [DecidableEq C]
    (S : CuspidalGrading C) (M₁ M₂ : IsobaricSpectrum C) {T : Finset C}
    (hT : M₁.toFinset ⊆ T) :
    isobaricPoleOrder S M₁ M₂ = T.sum fun c ↦ M₁.count c * M₂.count (S.conjDual c) :=
  Finset.sum_subset hT fun _ _ hc ↦ by
    simp [Multiset.count_eq_zero_of_notMem (by simpa [Multiset.mem_toFinset] using hc)]
/-- Symmetry, biadditivity, singleton evaluation, self-pairing sum-of-squares, and unitary
agreement with `isobaricHermitianPoleOrder`. -/
theorem isobaricPoleOrder_laws {C : Type*} [DecidableEq C] (S : CuspidalGrading C)
    (M₁ M₂ N : IsobaricSpectrum C) :
    isobaricPoleOrder S M₁ M₂ = isobaricPoleOrder S M₂ M₁ ∧
      isobaricPoleOrder S (M₁ + M₂) N = isobaricPoleOrder S M₁ N + isobaricPoleOrder S M₂ N ∧
      isobaricPoleOrder S N (M₁ + M₂) = isobaricPoleOrder S N M₁ + isobaricPoleOrder S N M₂ ∧
      (∀ c : C, isobaricPoleOrder S M₁ {c} = M₁.count (S.conjDual c)) ∧
      isobaricPoleOrder S M₁ (isobaricConjDual S M₁) = M₁.toFinset.sum (fun x ↦ (M₁.count x) ^ 2) ∧
      (IsUnitaryIsobaric S M₁ →
        isobaricHermitianPoleOrder S M₁ M₂ = isobaricPoleOrder S M₁ (isobaricConjDual S M₂)) := by
  have hsymm : ∀ A B : IsobaricSpectrum C, isobaricPoleOrder S A B = isobaricPoleOrder S B A :=
    fun A B ↦ by
      have hT2 : B.toFinset ⊆ (A.toFinset ∪ B.toFinset.image S.conjDual).image S.conjDual :=
        fun x hx ↦ Finset.mem_image.mpr ⟨S.conjDual x,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩), S.conjDual_involutive x⟩
      rw [isobaricPoleOrder_sum_finset S A B Finset.subset_union_left,
        isobaricPoleOrder_sum_finset S B A hT2,
        Finset.sum_image fun _ _ _ _ h ↦ S.conjDual_involutive.injective h]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [S.conjDual_involutive x, mul_comm]
  have haddL : isobaricPoleOrder S (M₁ + M₂) N =
      isobaricPoleOrder S M₁ N + isobaricPoleOrder S M₂ N := by
    rw [isobaricPoleOrder_sum_finset S M₁ N (T := (M₁ + M₂).toFinset) (fun _ hx ↦ by simp_all),
      isobaricPoleOrder_sum_finset S M₂ N (T := (M₁ + M₂).toFinset) (fun _ hx ↦ by simp_all),
      ← Finset.sum_add_distrib, isobaricPoleOrder]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Multiset.count_add, add_mul]
  refine ⟨hsymm M₁ M₂, haddL, by rw [hsymm N (M₁ + M₂), hsymm N M₁, hsymm N M₂]; exact haddL,
    fun c ↦ by rw [hsymm M₁ {c}, isobaricPoleOrder,
      show ({c} : IsobaricSpectrum C).toFinset = {c} by ext x; simp, Finset.sum_singleton]; simp,
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [isobaricConjDual, ist_count_map_invol S.conjDual_involutive, S.conjDual_involutive, sq],
    fun hunit ↦ by
      rw [isobaricHermitianPoleOrder, isobaricPoleOrder, show M₁.toFinset.filter
        (fun x ↦ S.exponent x = 0) = M₁.toFinset by
          ext x; simp only [Finset.mem_filter, Multiset.mem_toFinset, and_iff_left_iff_imp]
          exact hunit x]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [isobaricConjDual, ist_count_map_invol S.conjDual_involutive, S.conjDual_involutive]⟩
/-- **Jacquet--Shalika Isobaric Multiplicity-One and Rigidity**: equality of pole orders against
all single cuspidal test blocks uniquely determines the entire isobaric spectrum. -/
theorem isobaric_rigidity_of_poleOrders {C : Type*} [DecidableEq C] (S : CuspidalGrading C)
    {M₁ M₂ : IsobaricSpectrum C}
    (h : ∀ c : C, isobaricPoleOrder S M₁ {c} = isobaricPoleOrder S M₂ {c}) : M₁ = M₂ := by
  ext c; have h1 := (isobaricPoleOrder_laws S M₁ 0 0).2.2.2.1 (S.conjDual c)
  have h2 := (isobaricPoleOrder_laws S M₂ 0 0).2.2.2.1 (S.conjDual c)
  rw [S.conjDual_involutive c] at h1 h2; rw [← h1, ← h2]; exact h (S.conjDual c)
/-- **Self-Pairing Vanishing and Exact Cuspidality Criterion**:
$\mathrm{ord}_{s=1}(M, \tau(M)) = 0 \iff M = 0$ and $= 1 \iff \exists c,\, M = \{c\}$. -/
theorem isobaric_cuspidality_criterion {C : Type*} [DecidableEq C] (S : CuspidalGrading C)
    (M : IsobaricSpectrum C) :
    (isobaricPoleOrder S M (isobaricConjDual S M) = 0 ↔ M = 0) ∧
      (isobaricPoleOrder S M (isobaricConjDual S M) = 1 ↔ ∃ c : C, M = {c}) := by
  rw [(isobaricPoleOrder_laws S M 0 0).2.2.2.2.1]
  refine ⟨by rw [Finset.sum_eq_zero_iff]; refine ⟨fun hz ↦ ?_, fun h0 _ hc ↦ by simp [h0] at hc⟩
             ext c; by_cases hc : c ∈ M
             · have := Multiset.count_pos.mpr hc
               exact absurd (hz c (Multiset.mem_toFinset.mpr hc)) (by positivity)
             · simp [Multiset.count_eq_zero_of_notMem hc],
    ⟨fun h1 ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; rw [show ({c} : IsobaricSpectrum C).toFinset = {c} by
      ext x; simp, Finset.sum_singleton]; simp⟩⟩
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (fun h0 : M = 0 ↦ by rw [h0] at h1; simp at h1)
  have hsp := Finset.add_sum_erase M.toFinset (fun x ↦ (M.count x) ^ 2)
    (Multiset.mem_toFinset.mpr hc); rw [h1] at hsp
  have hcp : 1 ≤ M.count c := Multiset.count_pos.mpr hc
  have hce : M.count c = 1 := by nlinarith [show (M.count c) ^ 2 ≤ 1 by omega]
  have hrz : (M.toFinset.erase c).sum (fun x ↦ (M.count x) ^ 2) = 0 := by rw [hce] at hsp; omega
  refine ⟨c, ?_⟩; ext x; by_cases hxc : x = c
  · subst hxc; simp [hce]
  · by_cases hxM : x ∈ M
    · have := Multiset.count_pos.mpr hxM
      exact absurd ((Finset.sum_eq_zero_iff.mp hrz) x
        (Finset.mem_erase.mpr ⟨hxc, Multiset.mem_toFinset.mpr hxM⟩)) (by positivity)
    · simp [Multiset.count_eq_zero_of_notMem hxM, hxc]
/-- Canonical embedding of an isobaric spectrum into `C →₀ ℂ`. -/
@[expose] def isobaricToFinsupp {C : Type*} [DecidableEq C] (M : IsobaricSpectrum C) : C →₀ ℂ :=
  Finsupp.onFinset M.toFinset (fun c ↦ (M.count c : ℂ)) fun _ hc ↦ by
    rw [Multiset.mem_toFinset]; by_contra hnot
    exact hc (by simp [Multiset.count_eq_zero_of_notMem hnot])
/-- Positive-definite Hermitian Gram form $\langle f, g \rangle = \sum_c f(c)\,\overline{g(c)}$. -/
@[expose] def isobaricGramForm {C : Type*} (f g : C →₀ ℂ) : ℂ :=
  f.sum fun c a ↦ a * starRingEnd ℂ (g c)
/-- Twisted $\tau$-paired bilinear form $\langle f, g \rangle_\tau = \sum_c f(c)\, g(\tau(c))$. -/
@[expose] def isobaricTwistedPairing {C : Type*} (S : CuspidalGrading C) (f g : C →₀ ℂ) : ℂ :=
  f.sum fun c a ↦ a * g (S.conjDual c)
/-- Positive-definite real-symmetric Gram form $\langle f, g \rangle_{\mathbb{R}}$. -/
@[expose] def isobaricRealGramForm {C : Type*} (f g : C →₀ ℝ) : ℝ := f.sum fun c a ↦ a * g c
private lemma isobaricGramForm_sum_finset {C : Type*} (f g : C →₀ ℂ) {T : Finset C}
    (hT : f.support ⊆ T) : isobaricGramForm f g = T.sum fun c ↦ f c * starRingEnd ℂ (g c) :=
  Finset.sum_subset hT fun _ _ hc ↦ by simp [Finsupp.notMem_support_iff.mp hc]
/-- Bridge between formal Gram / twisted pairings on `C →₀ ℂ` and integer pole orders. -/
theorem isobaricGramForm_and_twisted_toFinsupp {C : Type*} [DecidableEq C]
    (S : CuspidalGrading C) (M₁ M₂ : IsobaricSpectrum C) :
    isobaricTwistedPairing S (isobaricToFinsupp M₁) (isobaricToFinsupp M₂) =
        (isobaricPoleOrder S M₁ M₂ : ℂ) ∧
      isobaricGramForm (isobaricToFinsupp M₁) (isobaricToFinsupp M₂) =
        (isobaricPoleOrder S M₁ (isobaricConjDual S M₂) : ℂ) := by
  have hsupp : (isobaricToFinsupp M₁).support ⊆ M₁.toFinset := fun _ hc ↦ by
    rw [Finsupp.mem_support_iff] at hc; rw [Multiset.mem_toFinset]; by_contra hnot
    exact hc (by simp [isobaricToFinsupp, Multiset.count_eq_zero_of_notMem hnot])
  refine ⟨by rw [isobaricTwistedPairing, Finsupp.sum, isobaricPoleOrder, Nat.cast_sum]
             exact (Finset.sum_subset hsupp fun _ _ hc ↦ by
               simp [Finsupp.notMem_support_iff.mp hc]).trans
               (Finset.sum_congr rfl fun _ _ ↦ by simp [isobaricToFinsupp]), ?_⟩
  rw [isobaricGramForm_sum_finset _ _ hsupp, isobaricPoleOrder, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcnt : (isobaricConjDual S M₂).count (S.conjDual c) = M₂.count c := by
    rw [isobaricConjDual, ist_count_map_invol S.conjDual_involutive, S.conjDual_involutive]
  simp [isobaricToFinsupp, hcnt]
/-- Sesquilinearity, conjugate symmetry, and strict positive-definiteness of `isobaricGramForm`. -/
theorem isobaricGramForm_hermitian_posDef {C : Type*} (f₁ f₂ g : C →₀ ℂ) (α : ℂ) :
    starRingEnd ℂ (isobaricGramForm f₁ g) = isobaricGramForm g f₁ ∧
      isobaricGramForm (f₁ + f₂) g = isobaricGramForm f₁ g + isobaricGramForm f₂ g ∧
      isobaricGramForm (α • f₁) g = α * isobaricGramForm f₁ g ∧
      isobaricGramForm g (α • f₁) = starRingEnd ℂ α * isobaricGramForm g f₁ ∧
      (isobaricGramForm f₁ f₁).im = 0 ∧ 0 ≤ (isobaricGramForm f₁ f₁).re ∧
      (isobaricGramForm f₁ f₁ = 0 ↔ f₁ = 0) := by
  classical
  have hre : (isobaricGramForm f₁ f₁).re =
      f₁.support.sum fun c ↦ (f₁ c).re ^ 2 + (f₁ c).im ^ 2 := by
    rw [isobaricGramForm, Finsupp.sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  refine ⟨by rw [isobaricGramForm_sum_finset f₁ g (T := f₁.support ∪ g.support)
      Finset.subset_union_left, isobaricGramForm_sum_finset g f₁ (T := f₁.support ∪ g.support)
      Finset.subset_union_right, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm],
    by rw [isobaricGramForm_sum_finset (f₁ + f₂) g Finsupp.support_add,
      isobaricGramForm_sum_finset f₁ g Finset.subset_union_left,
      isobaricGramForm_sum_finset f₂ g Finset.subset_union_right, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul],
    by rw [isobaricGramForm_sum_finset (α • f₁) g Finsupp.support_smul,
      isobaricGramForm_sum_finset f₁ g Finset.Subset.rfl, Finset.mul_sum]
       exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc],
    by rw [isobaricGramForm, isobaricGramForm, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
       exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_mul]; ring,
    by rw [isobaricGramForm, Finsupp.sum, Complex.im_sum]
       exact Finset.sum_eq_zero fun _ _ ↦ by simp [mul_comm],
    by rw [hre]; exact Finset.sum_nonneg fun _ _ ↦ by positivity,
    ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0]; simp [isobaricGramForm]⟩⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
    (show f₁.support.sum (fun c ↦ (f₁ c).re ^ 2 + (f₁ c).im ^ 2) = 0 by
      rw [← hre, h0, Complex.zero_re])
  ext c; by_cases hc : c ∈ f₁.support
  · have ht := hall c hc
    exact Complex.ext (by simpa using (by nlinarith : (f₁ c).re = 0))
      (by simpa using (by nlinarith : (f₁ c).im = 0))
  · exact Finsupp.notMem_support_iff.mp hc
private lemma isobaricGramForm_add_right {C : Type*} (u v₁ v₂ : C →₀ ℂ) :
    isobaricGramForm u (v₁ + v₂) = isobaricGramForm u v₁ + isobaricGramForm u v₂ := by
  rw [← (isobaricGramForm_hermitian_posDef (v₁ + v₂) 0 u 0).1,
    (isobaricGramForm_hermitian_posDef v₁ v₂ u 0).2.1, map_add,
    (isobaricGramForm_hermitian_posDef v₁ 0 u 0).1, (isobaricGramForm_hermitian_posDef v₂ 0 u 0).1]
/-- Exact Cauchy--Schwarz inequality for the Hermitian Gram form on `C →₀ ℂ`. -/
theorem isobaricGramForm_cauchy_schwarz {C : Type*} (f g : C →₀ ℂ) :
    ‖isobaricGramForm f g‖ ^ 2 ≤ (isobaricGramForm f f).re * (isobaricGramForm g g).re := by
  by_cases hg : g = 0
  · subst hg; rw [show isobaricGramForm f 0 = 0 by simp [isobaricGramForm]]; simp [isobaricGramForm]
  · set b : ℝ := (isobaricGramForm g g).re; set z : ℂ := isobaricGramForm f g
    have hgg := isobaricGramForm_hermitian_posDef g 0 0 0
    have hb_pos : 0 < b := lt_of_le_of_ne hgg.2.2.2.2.2.1 fun hb0 ↦ hg <|
      hgg.2.2.2.2.2.2.mp <| Complex.ext hb0.symm hgg.2.2.2.2.1
    set α : ℂ := -(z / (b : ℂ))
    have hnn := (isobaricGramForm_hermitian_posDef (f + α • g) 0 0 0).2.2.2.2.2.1
    have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb_pos)
    have hsimpl : isobaricGramForm (f + α • g) (f + α • g) =
        isobaricGramForm f f - ((‖z‖ ^ 2 / b : ℝ) : ℂ) := by
      rw [(isobaricGramForm_hermitian_posDef f (α • g) (f + α • g) 0).2.1,
        isobaricGramForm_add_right, isobaricGramForm_add_right,
        (isobaricGramForm_hermitian_posDef g 0 f α).2.2.1,
        (isobaricGramForm_hermitian_posDef g 0 f α).2.2.2.1,
        (isobaricGramForm_hermitian_posDef g 0 (α • g) α).2.2.1,
        (isobaricGramForm_hermitian_posDef g 0 g α).2.2.2.1,
        (isobaricGramForm_hermitian_posDef f 0 g 0).1.symm,
        show isobaricGramForm g g = (b : ℂ) from Complex.ext rfl hgg.2.2.2.2.1,
        show starRingEnd ℂ α = -(starRingEnd ℂ z / (b : ℂ)) by simp [α], Complex.ofReal_div,
        ← show z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      change isobaricGramForm f f + -(starRingEnd ℂ z / ↑b) * z +
          (-(z / ↑b) * starRingEnd ℂ z + -(z / ↑b) * (-(starRingEnd ℂ z / ↑b) * ↑b)) =
        isobaricGramForm f f - z * starRingEnd ℂ z / ↑b
      field_simp [hbc]; ring
    rw [hsimpl, Complex.sub_re, Complex.ofReal_re] at hnn
    exact (div_le_iff₀ hb_pos).mp (by linarith)
/-- Symmetry, positive-definiteness, and Cauchy--Schwarz for `isobaricRealGramForm` on `C →₀ ℝ`. -/
theorem isobaricRealGramForm_symm_posDef_cauchySchwarz {C : Type*} (f g : C →₀ ℝ) :
    isobaricRealGramForm f g = isobaricRealGramForm g f ∧ 0 ≤ isobaricRealGramForm f f ∧
      (isobaricRealGramForm f f = 0 ↔ f = 0) ∧
      (isobaricRealGramForm f g) ^ 2 ≤ isobaricRealGramForm f f * isobaricRealGramForm g g := by
  have hb : ∀ u v : C →₀ ℝ,
      isobaricGramForm (u.mapRange Complex.ofReal Complex.ofReal_zero)
        (v.mapRange Complex.ofReal Complex.ofReal_zero) = (isobaricRealGramForm u v : ℂ) :=
    fun u v ↦ by
      rw [isobaricGramForm_sum_finset _ _ Finsupp.support_mapRange, isobaricRealGramForm,
        Finsupp.sum, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hcsC := isobaricGramForm_cauchy_schwarz
    (f.mapRange Complex.ofReal Complex.ofReal_zero) (g.mapRange Complex.ofReal Complex.ofReal_zero)
  rw [hb f g, hb f f, hb g g, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re,
    Complex.ofReal_re] at hcsC
  exact ⟨Complex.ofReal_inj.mp (by
      rw [← hb g f, ← (isobaricGramForm_hermitian_posDef _ 0 _ 0).1, hb f g]; simp),
    by simpa [hb] using (isobaricGramForm_hermitian_posDef
        (f.mapRange Complex.ofReal Complex.ofReal_zero) 0 0 0).2.2.2.2.2.1,
    by rw [← Complex.ofReal_eq_zero, ← hb, (isobaricGramForm_hermitian_posDef _ 0 0 0).2.2.2.2.2.2]
       exact ⟨fun h ↦ Finsupp.ext fun c ↦
         Complex.ofReal_eq_zero.mp (by simpa using congrArg (· c) h), fun h ↦ by simp [h]⟩, hcsC⟩
/-- Cauchy--Schwarz inequality directly for integer Jacquet--Shalika pole orders. -/
theorem isobaricPoleOrder_cauchy_schwarz {C : Type*} [DecidableEq C] (S : CuspidalGrading C)
    (M₁ M₂ : IsobaricSpectrum C) :
    (isobaricPoleOrder S M₁ M₂) ^ 2 ≤
      isobaricPoleOrder S M₁ (isobaricConjDual S M₁) *
        isobaricPoleOrder S M₂ (isobaricConjDual S M₂) := by
  have hcs := isobaricGramForm_cauchy_schwarz (isobaricToFinsupp M₁)
    (isobaricToFinsupp (isobaricConjDual S M₂))
  have h12 := (isobaricGramForm_and_twisted_toFinsupp S M₁ (isobaricConjDual S M₂)).2
  have h22 := (isobaricGramForm_and_twisted_toFinsupp S (isobaricConjDual S M₂)
    (isobaricConjDual S M₂)).2
  rw [isobaricConjDual_involutive] at h12 h22
  rw [h12, (isobaricGramForm_and_twisted_toFinsupp S M₁ M₁).2, h22,
    (isobaricPoleOrder_laws S (isobaricConjDual S M₂) M₂ 0).1] at hcs
  simp only [Complex.norm_natCast, Complex.natCast_re] at hcs; exact_mod_cast hcs
/-- Orthogonal projection of $f \in C \to_0 \mathbb{C}$ onto a single cuspidal block $c$. -/
@[expose] def isobaricBlockProj {C : Type*} (c : C) (f : C →₀ ℂ) : C →₀ ℂ :=
  Finsupp.single c (isobaricGramForm f (Finsupp.single c 1))
/-- Evaluation, idempotence, orthogonality, Pythagorean norm splitting, and multiplicity
extraction for single-block orthogonal projection `isobaricBlockProj`. -/
theorem isobaricBlockProj_properties {C : Type*} [DecidableEq C] (S : CuspidalGrading C)
    (c : C) (f : C →₀ ℂ) (M : IsobaricSpectrum C) :
    isobaricBlockProj c f = Finsupp.single c (f c) ∧
      isobaricBlockProj c (isobaricBlockProj c f) = isobaricBlockProj c f ∧
      isobaricGramForm (f - isobaricBlockProj c f) (Finsupp.single c 1) = 0 ∧
      (isobaricGramForm f f).re =
        (isobaricGramForm (isobaricBlockProj c f) (isobaricBlockProj c f)).re +
          (isobaricGramForm (f - isobaricBlockProj c f) (f - isobaricBlockProj c f)).re ∧
      isobaricBlockProj c (isobaricToFinsupp M) =
        Finsupp.single c (isobaricPoleOrder S M {S.conjDual c} : ℂ) := by
  have hgs : ∀ u : C →₀ ℂ, isobaricGramForm u (Finsupp.single c 1) = u c := fun u ↦ by
    rw [isobaricGramForm_sum_finset u (Finsupp.single c 1) (Finset.subset_insert c u.support),
      Finset.sum_eq_single c (fun _ _ hbc ↦ by simp [Ne.symm hbc])
        (fun hnot ↦ absurd (Finset.mem_insert_self c u.support) hnot)]; simp
  have heval : ∀ u : C →₀ ℂ, isobaricBlockProj c u = Finsupp.single c (u c) :=
    fun u ↦ by rw [isobaricBlockProj, hgs]
  have horth : isobaricGramForm (f - isobaricBlockProj c f) (Finsupp.single c 1) = 0 := by
    rw [hgs, Finsupp.sub_apply, heval f, Finsupp.single_eq_same, sub_self]
  have hcross : isobaricGramForm (f - isobaricBlockProj c f) (isobaricBlockProj c f) = 0 := by
    conv_lhs => arg 2; rw [heval f, show Finsupp.single c (f c) = f c • Finsupp.single c (1 : ℂ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    rw [(isobaricGramForm_hermitian_posDef (Finsupp.single c 1) 0 _ (f c)).2.2.2.1, horth, mul_zero]
  have hcross' : isobaricGramForm (isobaricBlockProj c f) (f - isobaricBlockProj c f) = 0 := by
    have hsym := (isobaricGramForm_hermitian_posDef (f - isobaricBlockProj c f) 0
      (isobaricBlockProj c f) 0).1; rw [hcross, map_zero] at hsym; exact hsym.symm
  exact ⟨heval f, by rw [heval, heval, Finsupp.single_eq_same], horth,
    by conv_lhs => rw [show f = isobaricBlockProj c f + (f - isobaricBlockProj c f) by abel]
       rw [(isobaricGramForm_hermitian_posDef (isobaricBlockProj c f) _ _ 0).2.1,
         isobaricGramForm_add_right, isobaricGramForm_add_right, hcross, hcross', add_zero,
         zero_add, Complex.add_re],
    by rw [heval (isobaricToFinsupp M)]
       have hp := (isobaricPoleOrder_laws S M 0 0).2.2.2.1 (S.conjDual c)
       rw [S.conjDual_involutive c] at hp; rw [hp]; rfl⟩

end JacquetShalikaPoleOrderAndRigidity

/-! ### §4. Cofinite Strong Multiplicity-One Separation & Endoscopic Transfer Compatibility -/

section StrongMultiplicityOneAndEndoscopy

/-- Agreement of two local unramified Satake families outside a finite bad-place set $S$. -/
@[expose] def AreNearlyEquivalentOutside {V : Type*} (S : Finset V)
    (Φ₁ Φ₂ : V → LocalSatakeMultiset) : Prop := ∀ v : V, v ∉ S → Φ₁ v = Φ₂ v
/-- Near-equivalence of two unramified Satake families (agreement outside some finite set). -/
@[expose] def AreNearlyEquivalent {V : Type*} (Φ₁ Φ₂ : V → LocalSatakeMultiset) : Prop :=
  ∃ S : Finset V, AreNearlyEquivalentOutside S Φ₁ Φ₂
/-- Near-equivalence is an equivalence relation, monotone in $S$, and characterized by agreement
of inverse Euler polynomials whenever all Satake parameters are nonzero. -/
theorem areNearlyEquivalent_equivalence_and_mono {V : Type*} (S₁ S₂ : Finset V)
    (Φ₁ Φ₂ : V → LocalSatakeMultiset) :
    Equivalence (@AreNearlyEquivalent V) ∧
      (S₁ ⊆ S₂ → AreNearlyEquivalentOutside S₁ Φ₁ Φ₂ → AreNearlyEquivalentOutside S₂ Φ₁ Φ₂) ∧
      ((∀ v : V, v ∉ S₁ → (0 : ℂ) ∉ Φ₁ v ∧ (0 : ℂ) ∉ Φ₂ v) →
        (AreNearlyEquivalentOutside S₁ Φ₁ Φ₂ ↔
          ∀ v : V, v ∉ S₁ → satakeEulerInvPoly (Φ₁ v) = satakeEulerInvPoly (Φ₂ v))) := by
  classical
  refine ⟨⟨fun _ ↦ ⟨∅, fun _ _ ↦ rfl⟩, fun ⟨S, hS⟩ ↦ ⟨S, fun v hv ↦ (hS v hv).symm⟩,
      fun ⟨S, hS⟩ ⟨T, hT⟩ ↦ ⟨S ∪ T, fun v hv ↦ (hS v fun h ↦ hv (Finset.mem_union_left T h)).trans
        (hT v fun h ↦ hv (Finset.mem_union_right S h))⟩⟩,
    fun hsub h v hv ↦ h v fun hv1 ↦ hv (hsub hv1), fun hnz ↦ ⟨fun h v hv ↦ by rw [h v hv],
      fun hp v hv ↦ (satakeEulerInvPoly_eq_iff (hnz v hv).1 (hnz v hv).2).mp (hp v hv)⟩⟩
/-- Degree-$k$ Euler-polynomial coefficient of a Satake family $\Phi$ at a place $v$. -/
@[expose] def satakeEulerCoeff {V : Type*} (Φ : V → LocalSatakeMultiset) (v : V) (k : ℕ) : ℂ :=
  (satakeEulerInvPoly (Φ v)).coeff k
/-- Evaluation of a finite-place polynomial Hecke multiplier $L = [(v_r, k_r, P_r)]$ on $\Phi$. -/
@[expose] def heckeMultiplierEval {V : Type*} (L : List (V × ℕ × ℂ[X]))
    (Φ : V → LocalSatakeMultiset) : ℂ :=
  (L.map fun t ↦ t.2.2.eval (satakeEulerCoeff Φ t.1 t.2.1)).prod
/-- Predicate asserting that every place occurring in a Hecke multiplier $L$ lies outside $S$. -/
@[expose] def HeckeMultiplierOutside {V : Type*} (S : Finset V)
    (L : List (V × ℕ × ℂ[X])) : Prop := ∀ t ∈ L, t.1 ∉ S
/-- **Cofinite Strong Multiplicity-One Spectral Separation**: Lagrange interpolation constructs a
single finite-place polynomial Hecke multiplier $L$ outside $S$ isolating $\Phi_{i_0}$ from any
finite collection of non-nearly-equivalent unramified Satake families. -/
theorem heckeMultiplier_spectral_separation {ι V : Type*} (I : Finset ι) (i₀ : ι)
    (Φ : ι → V → LocalSatakeMultiset) (S : Finset V)
    (hnz : ∀ i ∈ I, ∀ v : V, (0 : ℂ) ∉ Φ i v) (hi₀ : i₀ ∈ I)
    (hsep : ∀ j ∈ I, j ≠ i₀ → ¬ AreNearlyEquivalent (Φ i₀) (Φ j)) :
    ∃ L : List (V × ℕ × ℂ[X]), HeckeMultiplierOutside S L ∧ heckeMultiplierEval L (Φ i₀) = 1 ∧
      ∀ j ∈ I, j ≠ i₀ → heckeMultiplierEval L (Φ j) = 0 := by
  classical
  suffices hsub : ∀ T : Finset ι, T ⊆ I → i₀ ∉ T →
      ∃ L : List (V × ℕ × ℂ[X]), HeckeMultiplierOutside S L ∧ heckeMultiplierEval L (Φ i₀) = 1 ∧
        ∀ j ∈ T, heckeMultiplierEval L (Φ j) = 0 by
    obtain ⟨L, hLo, hL1, hL0⟩ := hsub (I.erase i₀) (Finset.erase_subset i₀ I)
      (Finset.notMem_erase i₀ I)
    exact ⟨L, hLo, hL1, fun j hj hne ↦ hL0 j (Finset.mem_erase.mpr ⟨hne, hj⟩)⟩
  intro T; induction T using Finset.induction with
  | empty => intro _ _; exact ⟨[], fun _ h ↦ by simp at h, by simp [heckeMultiplierEval], by simp⟩
  | @insert j s _ ih =>
    intro hsub hi0_not
    have hjI : j ∈ I := hsub (Finset.mem_insert_self j s)
    have hjne : j ≠ i₀ := fun h ↦ hi0_not (h ▸ Finset.mem_insert_self j s)
    obtain ⟨v, hvS, hvne⟩ : ∃ v : V, v ∉ S ∧ Φ i₀ v ≠ Φ j v := by
      by_contra hall; exact hsep j hjI hjne ⟨S, fun v hv ↦ by
        by_contra hne; exact hall ⟨v, hv, hne⟩⟩
    obtain ⟨k, hkne⟩ : ∃ k : ℕ, satakeEulerCoeff (Φ i₀) v k ≠ satakeEulerCoeff (Φ j) v k := by
      by_contra hall; apply hvne; refine (satakeEulerInvPoly_eq_iff (hnz i₀ hi₀ v)
        (hnz j hjI v)).mp ?_; ext k; by_contra hne; exact hall ⟨k, hne⟩
    let a₀ := satakeEulerCoeff (Φ i₀) v k; let a₁ := satakeEulerCoeff (Φ j) v k
    let P : ℂ[X] := C (a₀ - a₁)⁻¹ * (X - C a₁)
    obtain ⟨Ls, hLs_out, hLs1, hLs0⟩ := ih (fun _ hx ↦ hsub (Finset.mem_insert_of_mem hx))
      (fun h ↦ hi0_not (Finset.mem_insert_of_mem h))
    refine ⟨(v, k, P) :: Ls, fun t ht ↦ (List.mem_cons.mp ht).elim (· ▸ hvS) (hLs_out t), ?_,
      fun x hx ↦ ?_⟩
    · simp only [heckeMultiplierEval, List.map_cons, List.prod_cons]
      change P.eval a₀ * heckeMultiplierEval Ls (Φ i₀) = 1
      rw [show P.eval a₀ = 1 by simp only [P, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X]; exact inv_mul_cancel₀ (sub_ne_zero.mpr hkne),
        hLs1, mul_one]
    · simp only [heckeMultiplierEval, List.map_cons, List.prod_cons]
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · change P.eval a₁ * heckeMultiplierEval Ls (Φ x) = 0; simp [P]
      · rw [show (Ls.map fun t ↦ t.2.2.eval (satakeEulerCoeff (Φ x) t.1 t.2.1)).prod =
          heckeMultiplierEval Ls (Φ x) from rfl, hLs0 x hxs, mul_zero]
/-- **Enlargement Invariance and Linear Independence of Non-Nearly-Equivalent Satake Families**. -/
theorem heckeMultiplier_enlargement_and_linIndep {ι V : Type*} (I : Finset ι)
    (Φ : ι → V → LocalSatakeMultiset) (S S' : Finset V)
    (hnz : ∀ i ∈ I, ∀ v : V, (0 : ℂ) ∉ Φ i v)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ AreNearlyEquivalent (Φ i) (Φ j)) :
    (∀ i₀ ∈ I, ∃ L : List (V × ℕ × ℂ[X]), HeckeMultiplierOutside S' L ∧
        HeckeMultiplierOutside S L ∧ heckeMultiplierEval L (Φ i₀) = 1 ∧
        ∀ j ∈ I, j ≠ i₀ → heckeMultiplierEval L (Φ j) = 0) ∧
      (∀ c : ι → ℂ, (∀ L : List (V × ℕ × ℂ[X]), HeckeMultiplierOutside S L →
          I.sum (fun i ↦ c i * heckeMultiplierEval L (Φ i)) = 0) → ∀ i ∈ I, c i = 0) := by
  classical
  refine ⟨fun i₀ hi₀ ↦ ?_, fun c hzero i₀ hi₀ ↦ ?_⟩
  · obtain ⟨L, hLu, hL1, hL0⟩ := heckeMultiplier_spectral_separation I i₀ Φ (S ∪ S') hnz hi₀
      (fun j hj hne ↦ hpair i₀ hi₀ j hj hne.symm)
    exact ⟨L, fun t ht hS' ↦ hLu t ht (Finset.mem_union_right S hS'),
      fun t ht hS ↦ hLu t ht (Finset.mem_union_left S' hS), hL1, hL0⟩
  · obtain ⟨L, hLout, hL1, hL0⟩ := heckeMultiplier_spectral_separation I i₀ Φ S hnz hi₀
      (fun j hj hne ↦ hpair i₀ hi₀ j hj hne.symm)
    have hsum := hzero L hLout
    rw [Finset.sum_eq_single i₀ (fun j hj hne ↦ by rw [hL0 j hj hne, mul_zero])
      (fun hnot ↦ absurd hi₀ hnot), hL1, mul_one] at hsum; exact hsum
/-- Endoscopic partition splitting $M = M_1 \boxplus M_2$ with ambient parity sign $\kappa$ and
Mok signs $\kappa_1 = \kappa (-1)^{n_2}$, $\kappa_2 = \kappa (-1)^{n_1}$. -/
structure IsobaricEndoscopicSplit (C : Type*) where
  /-- First endoscopic summand $M_1$. -/
  left : IsobaricSpectrum C
  /-- Second endoscopic summand $M_2$. -/
  right : IsobaricSpectrum C
  /-- Ambient parity sign $\kappa \in \{\pm 1\}$. -/
  ambientSign : ℤˣ
/-- Total isobaric spectrum $M_1 \boxplus M_2$. -/
@[expose] def IsobaricEndoscopicSplit.totalSpectrum {C : Type*}
    (E : IsobaricEndoscopicSplit C) : IsobaricSpectrum C := E.left + E.right
/-- Rank $n_1 = \mathrm{rank}(M_1)$ of the left summand. -/
@[expose] def IsobaricEndoscopicSplit.leftRank {C : Type*} (S : CuspidalGrading C)
    (E : IsobaricEndoscopicSplit C) : ℕ := isobaricTotalRank S E.left
/-- Rank $n_2 = \mathrm{rank}(M_2)$ of the right summand. -/
@[expose] def IsobaricEndoscopicSplit.rightRank {C : Type*} (S : CuspidalGrading C)
    (E : IsobaricEndoscopicSplit C) : ℕ := isobaricTotalRank S E.right
/-- Total rank $n = \mathrm{rank}(M_1 \boxplus M_2)$. -/
@[expose] def IsobaricEndoscopicSplit.totalRank {C : Type*} (S : CuspidalGrading C)
    (E : IsobaricEndoscopicSplit C) : ℕ := isobaricTotalRank S E.totalSpectrum
/-- Mok parity sign $\kappa_1 = \kappa (-1)^{n_2}$ on the left summand. -/
@[expose] def IsobaricEndoscopicSplit.leftSign {C : Type*} (S : CuspidalGrading C)
    (E : IsobaricEndoscopicSplit C) : ℤˣ := E.ambientSign * (-1 : ℤˣ) ^ (E.rightRank S)
/-- Mok parity sign $\kappa_2 = \kappa (-1)^{n_1}$ on the right summand. -/
@[expose] def IsobaricEndoscopicSplit.rightSign {C : Type*} (S : CuspidalGrading C)
    (E : IsobaricEndoscopicSplit C) : ℤˣ := E.ambientSign * (-1 : ℤˣ) ^ (E.leftRank S)
/-- Proper endoscopic split predicate ($M_1 \neq 0$ and $M_2 \neq 0$). -/
@[expose] def IsobaricEndoscopicSplit.IsProper {C : Type*}
    (E : IsobaricEndoscopicSplit C) : Prop := E.left ≠ 0 ∧ E.right ≠ 0
/-- Conjugate-self-dual endoscopic split predicate. -/
@[expose] def IsobaricEndoscopicSplit.IsCSD {C : Type*} (S : CuspidalGrading C)
    (E : IsobaricEndoscopicSplit C) : Prop := IsCSDIsobaric S E.left ∧ IsCSDIsobaric S E.right
/-- Swapped endoscopic split $(M_2, M_1, \kappa)$. -/
@[expose] def IsobaricEndoscopicSplit.swap {C : Type*}
    (E : IsobaricEndoscopicSplit C) : IsobaricEndoscopicSplit C := ⟨E.right, E.left, E.ambientSign⟩
/-- **Mok Parity-Sign Conservation, Swap Symmetry, Parity Dichotomy, and CSD Compatibility**. -/
theorem isobaricEndoscopicSplit_laws {C : Type*} (S : CuspidalGrading C)
    (E : IsobaricEndoscopicSplit C) :
    E.totalRank S = E.leftRank S + E.rightRank S ∧
      E.leftSign S * E.rightSign S = (-1 : ℤˣ) ^ (E.totalRank S) ∧
      (E.swap.leftSign S = E.rightSign S ∧ E.swap.rightSign S = E.leftSign S) ∧
      (E.leftSign S = E.rightSign S ↔ E.leftRank S % 2 = E.rightRank S % 2) ∧
      (E.leftSign S = -E.rightSign S ↔ E.leftRank S % 2 ≠ E.rightRank S % 2) ∧
      (E.IsCSD S → IsCSDIsobaric S E.totalSpectrum) := by
  have htr : E.totalRank S = E.leftRank S + E.rightRank S := by
    simp [IsobaricEndoscopicSplit.totalRank, IsobaricEndoscopicSplit.totalSpectrum,
      IsobaricEndoscopicSplit.leftRank, IsobaricEndoscopicSplit.rightRank]
  exact ⟨htr, by rw [IsobaricEndoscopicSplit.leftSign, IsobaricEndoscopicSplit.rightSign, htr,
      pow_add, mul_mul_mul_comm, ist_intUnits_mul_self, one_mul, mul_comm], ⟨rfl, rfl⟩,
    by rw [IsobaricEndoscopicSplit.leftSign, IsobaricEndoscopicSplit.rightSign, mul_right_inj,
        ist_neg_one_pow_eq, ist_neg_one_pow_eq]
       rcases Nat.mod_two_eq_zero_or_one (E.leftRank S) with hl | hl <;>
         rcases Nat.mod_two_eq_zero_or_one (E.rightRank S) with hr | hr <;>
         simp [hl, hr, ist_intUnits_neg_ne_one.symm],
    by rw [IsobaricEndoscopicSplit.leftSign, IsobaricEndoscopicSplit.rightSign, ← mul_neg,
        mul_right_inj, ist_neg_one_pow_eq, ist_neg_one_pow_eq]
       rcases Nat.mod_two_eq_zero_or_one (E.leftRank S) with hl | hl <;>
         rcases Nat.mod_two_eq_zero_or_one (E.rightRank S) with hr | hr <;>
         simp [hl, hr, ist_intUnits_neg_ne_one.symm],
    fun ⟨hL, hR⟩ ↦ by
      rw [IsCSDIsobaric, IsobaricEndoscopicSplit.totalSpectrum, isobaricConjDual_add, hL, hR]⟩
/-- **Disjointness of Single-Block Cuspidal Spectra from Proper Endoscopic Sums ($r \ge 2$)**
and exact characterization of single-block cuspidality. -/
theorem isobaricEndoscopic_disjoint_cuspidal {C : Type*} [DecidableEq C]
    (S : CuspidalGrading C) (E : IsobaricEndoscopicSplit C) (M : IsobaricSpectrum C) :
    (E.IsProper → 2 ≤ E.totalSpectrum.card ∧
        2 ≤ isobaricPoleOrder S E.totalSpectrum (isobaricConjDual S E.totalSpectrum) ∧
        ∀ c : C, E.totalSpectrum ≠ {c}) ∧
    ((∃ c : C, M = {c}) ↔
      M ≠ 0 ∧ ∀ E' : IsobaricEndoscopicSplit C, E'.IsProper → E'.totalSpectrum ≠ M) ∧
    (∀ {r : ℕ}, 2 ≤ r → ∀ (Ms : Fin r → IsobaricSpectrum C), (∀ i : Fin r, Ms i ≠ 0) →
      r ≤ (∑ i : Fin r, Ms i).card ∧
        r ≤ isobaricPoleOrder S (∑ i : Fin r, Ms i) (isobaricConjDual S (∑ i : Fin r, Ms i)) ∧
        ∀ c : C, ∑ i : Fin r, Ms i ≠ {c}) := by
  have hpo : ∀ A : IsobaricSpectrum C, A.card ≤ isobaricPoleOrder S A (isobaricConjDual S A) :=
    fun A ↦ by
      rw [(isobaricPoleOrder_laws S A 0 0).2.2.2.2.1, ← Multiset.toFinset_sum_count_eq A]
      exact Finset.sum_le_sum fun _ _ ↦ Nat.le_self_pow (by norm_num) _
  have h2 : ∀ E' : IsobaricEndoscopicSplit C, E'.IsProper → 2 ≤ E'.totalSpectrum.card :=
    fun E' ⟨hL, hR⟩ ↦ by
      have := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hL)
      have := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hR)
      rw [IsobaricEndoscopicSplit.totalSpectrum, Multiset.card_add]; omega
  refine ⟨fun hp ↦ ⟨h2 E hp, (h2 E hp).trans (hpo _), fun c hc ↦ by
      have := h2 E hp; have := congrArg Multiset.card hc; simp at this; omega⟩,
    ⟨fun ⟨c, hM⟩ ↦ ⟨by simp [hM], fun E' hp hEq ↦ by
      have := h2 E' hp; have := congrArg Multiset.card (hEq.trans hM); simp at this; omega⟩,
     fun ⟨hM0, hno⟩ ↦ by
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hM0
      have hMeq : {c} + M.erase c = M := by simpa using Multiset.cons_erase hc
      have her : M.erase c = 0 := by
        by_contra hne; exact hno ⟨{c}, M.erase c, 1⟩ ⟨by simp, hne⟩ hMeq
      exact ⟨c, by simpa [her] using hMeq.symm⟩⟩, fun {r} hr Ms hne ↦ ?_⟩
  have hcard : r ≤ (∑ i : Fin r, Ms i).card := by
    rw [Multiset.card_sum]; calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, (Ms i).card :=
        Finset.sum_le_sum fun i _ ↦ Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp (hne i))
  exact ⟨hcard, hcard.trans (hpo _), fun c hc ↦ by
    have : (∑ i : Fin r, Ms i).card = 1 := by simpa using congrArg Multiset.card hc
    omega⟩

end StrongMultiplicityOneAndEndoscopy

/-! ### §5. Concrete Low-Rank Realizations ($n = 1, 2, 3, 4$) & Sharpness Counterexamples -/

section LowRankRealizationsAndCounterexamples

/-- Concrete model cuspidal block `(id, k, m, q, ε)`: family tag, pair index (`0` fixed),
rank `m + 1`, rational Langlands exponent `q`, and quadratic central sign `ε`. -/
abbrev ModelCuspidalBlock := ℕ × ℤ × ℕ × ℚ × ℤˣ
/-- Canonical concrete `CuspidalGrading` on `ModelCuspidalBlock`. -/
@[expose] def modelBlockGrading : CuspidalGrading ModelCuspidalBlock where
  rank b := b.2.2.1 + 1
  rank_pos b := Nat.succ_pos b.2.2.1
  exponent b := (b.2.2.2.1 : ℝ)
  centralChar b := Units.map (Int.castRingHom ℂ).toMonoidHom b.2.2.2.2
  conjDual b := (b.1, -b.2.1, b.2.2.1, -b.2.2.2.1, b.2.2.2.2)
  conjDual_involutive := fun ⟨_, _, _, _, _⟩ ↦ by simp
  rank_conjDual _ := rfl
  exponent_conjDual _ := by simp
  centralChar_conjDual b :=
    Units.ext (by rcases ist_intUnits_cases b.2.2.2.2 with h | h <;> simp [h])
/-- Explicit $\tau$-fixed unitary model cuspidal block of rank `m + 1`. -/
@[expose] def modelFixedBlock (id m : ℕ) (ε : ℤˣ) : ModelCuspidalBlock := (id, 0, m, 0, ε)
/-- Explicit general model cuspidal block of rank `m + 1`, pair index `k`, and exponent `q`. -/
@[expose] def modelPairedBlock (id : ℕ) (k : ℤ) (m : ℕ) (q : ℚ) (ε : ℤˣ) : ModelCuspidalBlock :=
  (id, k, m, q, ε)
private lemma ist_po_pair {C : Type*} [DecidableEq C] (S : CuspidalGrading C) {a b : C}
    (hne : a ≠ b) : isobaricPoleOrder S ({a} + {b}) (isobaricConjDual S ({a} + {b})) = 2 := by
  rw [(isobaricPoleOrder_laws S ({a} + {b}) 0 0).2.2.2.2.1]
  have hf : ({a} + {b} : IsobaricSpectrum C).toFinset = {a, b} := by ext x; simp
  rw [hf, Finset.sum_pair hne]; simp [hne, Ne.symm hne]
private lemma ist_po_double {C : Type*} [DecidableEq C] (S : CuspidalGrading C) (a : C) :
    isobaricPoleOrder S ({a} + {a}) (isobaricConjDual S ({a} + {a})) = 4 := by
  rw [(isobaricPoleOrder_laws S ({a} + {a}) 0 0).2.2.2.2.1]
  have hf : ({a} + {a} : IsobaricSpectrum C).toFinset = {a} := by ext x; simp
  rw [hf, Finset.sum_singleton]; norm_num
private lemma ist_model_split_calc (a b : ModelCuspidalBlock) :
    (IsobaricEndoscopicSplit.mk {a} {b} 1).totalRank modelBlockGrading =
        a.2.2.1 + b.2.2.1 + 2 ∧
      (IsobaricEndoscopicSplit.mk {a} {b} 1).leftSign modelBlockGrading =
        (-1 : ℤˣ) ^ (b.2.2.1 + 1) ∧
      (IsobaricEndoscopicSplit.mk {a} {b} 1).rightSign modelBlockGrading =
        (-1 : ℤˣ) ^ (a.2.2.1 + 1) := by
  refine ⟨by simp [isobaricTotalRank, IsobaricEndoscopicSplit.totalRank,
      IsobaricEndoscopicSplit.totalSpectrum, modelBlockGrading]; omega,
    by simp [IsobaricEndoscopicSplit.leftSign, IsobaricEndoscopicSplit.rightRank,
      modelBlockGrading],
    by simp [IsobaricEndoscopicSplit.rightSign, IsobaricEndoscopicSplit.leftRank,
      modelBlockGrading]⟩
/-- **Rank-$1$ Realization**: single $\tau$-fixed unitary block with rank $1$, pole order $1$,
$(1 - X)$-order $1$, and Asai factorization $(1 - X)(1 + X) = 1 - X^2$. -/
theorem lowRank_realization_rank1 :
    let M : IsobaricSpectrum ModelCuspidalBlock := {modelFixedBlock 0 0 1}
    let A : LocalSatakeMultiset := {1}
    isobaricTotalRank modelBlockGrading M = 1 ∧ IsCSDIsobaric modelBlockGrading M ∧
      IsUnitaryIsobaric modelBlockGrading M ∧
      isobaricPoleOrder modelBlockGrading M (isobaricConjDual modelBlockGrading M) = 1 ∧
      satakeEulerOneOrder (satakeEulerInvPoly A) = 1 ∧ satakeSym2InvPoly A = (1 : ℂ[X]) - X ∧
      satakeExt2InvPoly A = 1 ∧
      satakeAsaiInvPoly 1 A * satakeAsaiInvPoly (-1) A = (1 : ℂ[X]) - X ^ 2 := by
  dsimp only
  have hsym : sym2SatakeMultiset {1} = {1} := by
    simpa using (sym2_ext2_satakeMultiset_cons 1 0).2
  have hext : ext2SatakeMultiset {1} = 0 := by
    simpa using (sym2_ext2_satakeMultiset_cons 1 0).1
  refine ⟨by simp [modelBlockGrading, modelFixedBlock],
    by simp [IsCSDIsobaric, isobaricConjDual, modelBlockGrading, modelFixedBlock],
    fun c hc ↦ by simp only [Multiset.mem_singleton] at hc; subst hc
                  simp [modelBlockGrading, modelFixedBlock],
    (isobaric_cuspidality_criterion modelBlockGrading _).2.mpr ⟨_, rfl⟩,
    by rw [(satakeEulerOneOrder_laws {1} 0).1]; simp,
    by simp [satakeSym2InvPoly, hsym], by simp [satakeExt2InvPoly, hext],
    by rw [(satakeSym2_ext2_asai_factorizations 1 {1} 0).2.1]
       simp [satakeRankinSelbergInvPoly, show rankinSelbergMultiset {1} {1} = {1} by
         simp [rankinSelbergMultiset]]⟩
/-- **Rank-$2$ Spectral Trichotomy**: single rank-$2$ cuspidal ($\mathrm{ord} = 1$), distinct
two-block CSD split $2 = 1 + 1$ ($\mathrm{ord} = 2$, $\kappa_1 = \kappa_2 = -1$), and repeated
rank-$1$ block ($\mathrm{ord} = 4$). -/
theorem lowRank_realization_rank2_trichotomy :
    let E₂ : IsobaricEndoscopicSplit ModelCuspidalBlock :=
      ⟨{modelFixedBlock 1 0 1}, {modelFixedBlock 2 0 1}, 1⟩
    let M_rep : IsobaricSpectrum ModelCuspidalBlock :=
      {modelFixedBlock 1 0 1} + {modelFixedBlock 1 0 1}
    isobaricTotalRank modelBlockGrading {modelFixedBlock 0 1 1} = 2 ∧
      isobaricPoleOrder modelBlockGrading {modelFixedBlock 0 1 1}
        (isobaricConjDual modelBlockGrading {modelFixedBlock 0 1 1}) = 1 ∧
      E₂.totalRank modelBlockGrading = 2 ∧
      E₂.leftSign modelBlockGrading = -1 ∧ E₂.rightSign modelBlockGrading = -1 ∧
      isobaricPoleOrder modelBlockGrading E₂.totalSpectrum
        (isobaricConjDual modelBlockGrading E₂.totalSpectrum) = 2 ∧
      isobaricTotalRank modelBlockGrading M_rep = 2 ∧
      isobaricPoleOrder modelBlockGrading M_rep
        (isobaricConjDual modelBlockGrading M_rep) = 4 := by
  dsimp only; have hs := ist_model_split_calc (modelFixedBlock 1 0 1) (modelFixedBlock 2 0 1)
  have hne : modelFixedBlock 1 0 1 ≠ modelFixedBlock 2 0 1 := fun h ↦ by
    have := congrArg Prod.fst h; norm_num [modelFixedBlock] at this
  exact ⟨by simp [modelBlockGrading, modelFixedBlock],
    (isobaric_cuspidality_criterion modelBlockGrading _).2.mpr ⟨_, rfl⟩,
    by simpa [modelFixedBlock] using hs.1, by simpa [modelFixedBlock] using hs.2.1,
    by simpa [modelFixedBlock] using hs.2.2, ist_po_pair modelBlockGrading hne,
    by simp [isobaricTotalRank, modelBlockGrading, modelFixedBlock],
    ist_po_double modelBlockGrading _⟩
/-- **Rank-$3$ Realization**: CSD endoscopic split $3 = 2 + 1$ with opposite Mok signs
($\kappa_1 = -1$, $\kappa_2 = 1$), pole order $2$, and cuspidal disjointness. -/
theorem lowRank_realization_rank3_endoscopic :
    let E₃ : IsobaricEndoscopicSplit ModelCuspidalBlock :=
      ⟨{modelFixedBlock 0 1 1}, {modelFixedBlock 1 0 1}, 1⟩
    E₃.totalRank modelBlockGrading = 3 ∧ E₃.IsCSD modelBlockGrading ∧ E₃.IsProper ∧
      E₃.leftSign modelBlockGrading = -1 ∧ E₃.rightSign modelBlockGrading = 1 ∧
      E₃.leftSign modelBlockGrading * E₃.rightSign modelBlockGrading = (-1 : ℤˣ) ^ 3 ∧
      isobaricPoleOrder modelBlockGrading E₃.totalSpectrum
        (isobaricConjDual modelBlockGrading E₃.totalSpectrum) = 2 ∧
      ∀ c : ModelCuspidalBlock, E₃.totalSpectrum ≠ {c} := by
  dsimp only; let E₃ : IsobaricEndoscopicSplit ModelCuspidalBlock :=
    ⟨{modelFixedBlock 0 1 1}, {modelFixedBlock 1 0 1}, 1⟩
  have hs := ist_model_split_calc (modelFixedBlock 0 1 1) (modelFixedBlock 1 0 1)
  have hne : modelFixedBlock 0 1 1 ≠ modelFixedBlock 1 0 1 := fun h ↦ by
    have := congrArg Prod.fst h; norm_num [modelFixedBlock] at this
  have hprop : E₃.IsProper := ⟨by simp [E₃], by simp [E₃]⟩
  have hr : E₃.totalRank modelBlockGrading = 3 := by simpa [E₃, modelFixedBlock] using hs.1
  exact ⟨hr, ⟨by simp [IsCSDIsobaric, isobaricConjDual, modelBlockGrading, modelFixedBlock],
      by simp [IsCSDIsobaric, isobaricConjDual, modelBlockGrading, modelFixedBlock]⟩,
    hprop, by simpa [modelFixedBlock] using hs.2.1, by simpa [modelFixedBlock] using hs.2.2,
    by rw [← hr]; exact (isobaricEndoscopicSplit_laws modelBlockGrading E₃).2.1,
    ist_po_pair modelBlockGrading hne,
    (isobaricEndoscopic_disjoint_cuspidal modelBlockGrading E₃ 0).1 hprop |>.2.2⟩
/-- **Rank-$4$ Realizations**: compares $4 = 2 + 2$ ($\kappa_1 = \kappa_2 = 1$) and $4 = 3 + 1$
($\kappa_1 = \kappa_2 = -1$), with $|\mathrm{Sym}^2(A_4)| = 10$ and $|\Lambda^2(A_4)| = 6$. -/
theorem lowRank_realization_rank4_splits :
    let p₂ := modelPairedBlock 0 1 1 0 1
    let E₂₂ : IsobaricEndoscopicSplit ModelCuspidalBlock :=
      ⟨{p₂}, {modelBlockGrading.conjDual p₂}, 1⟩
    let E₃₁ : IsobaricEndoscopicSplit ModelCuspidalBlock :=
      ⟨{modelFixedBlock 1 2 1}, {modelFixedBlock 2 0 1}, 1⟩
    let A₄ : LocalSatakeMultiset := {1, -1, Complex.I, -Complex.I}
    E₂₂.totalRank modelBlockGrading = 4 ∧ IsCSDIsobaric modelBlockGrading E₂₂.totalSpectrum ∧
      E₂₂.leftSign modelBlockGrading = 1 ∧ E₂₂.rightSign modelBlockGrading = 1 ∧
      E₃₁.totalRank modelBlockGrading = 4 ∧
      E₃₁.leftSign modelBlockGrading = -1 ∧ E₃₁.rightSign modelBlockGrading = -1 ∧
      (sym2SatakeMultiset A₄).card = 10 ∧ (ext2SatakeMultiset A₄).card = 6 ∧
      satakeSym2InvPoly A₄ * satakeExt2InvPoly A₄ = satakeRankinSelbergInvPoly A₄ A₄ := by
  dsimp only; have hs1 := ist_model_split_calc (modelPairedBlock 0 1 1 0 1)
    (modelBlockGrading.conjDual (modelPairedBlock 0 1 1 0 1))
  have hs2 := ist_model_split_calc (modelFixedBlock 1 2 1) (modelFixedBlock 2 0 1)
  have hcA : ({1, -1, Complex.I, -Complex.I} : LocalSatakeMultiset).card = 4 := by simp
  have hid := sym2_ext2_multiset_identities ({1, -1, Complex.I, -Complex.I} : LocalSatakeMultiset) 0
  exact ⟨by simpa [modelBlockGrading, modelPairedBlock] using hs1.1,
    by rw [IsCSDIsobaric, IsobaricEndoscopicSplit.totalSpectrum, isobaricConjDual_add,
      isobaricConjDual_singleton, isobaricConjDual_singleton,
      modelBlockGrading.conjDual_involutive, add_comm],
    by simpa [modelBlockGrading, modelPairedBlock] using hs1.2.1,
    by simpa [modelBlockGrading, modelPairedBlock] using hs1.2.2,
    by simpa [modelFixedBlock] using hs2.1, by simpa [modelFixedBlock] using hs2.2.1,
    by simpa [modelFixedBlock, ist_neg_one_pow_eq] using hs2.2.2,
    by have h := hid.2.2.2.2.1; rw [hcA] at h; omega,
    by have h := hid.2.2.2.2.2; rw [hcA] at h; omega,
    (satakeSym2_ext2_asai_factorizations 1 _ 0).1⟩
/-- **Counterexample 1 (Dropping CSD)**: a non-unitary rank-$2$ block with $\sigma = 1$ fails CSD
and has $\sum \sigma_i = 1 \neq 0$ and $\sum m_i \sigma_i = 2 \neq 0$. -/
theorem counterexample_dropCSD_nonzeroWeightedExponent :
    let M : IsobaricSpectrum ModelCuspidalBlock := {modelPairedBlock 0 0 1 1 1}
    ¬ IsCSDIsobaric modelBlockGrading M ∧ isobaricExponentSum modelBlockGrading M ≠ 0 ∧
      isobaricWeightedExponentSum modelBlockGrading M ≠ 0 := by
  dsimp only
  have he : isobaricExponentSum modelBlockGrading {modelPairedBlock 0 0 1 1 1} = 1 := by
    simp [isobaricExponentSum, modelBlockGrading, modelPairedBlock]
  have hw : isobaricWeightedExponentSum modelBlockGrading {modelPairedBlock 0 0 1 1 1} = 2 := by
    simp [isobaricWeightedExponentSum, modelBlockGrading, modelPairedBlock]; norm_num
  exact ⟨fun hcsd ↦ by
      have h0 := (isobaricCSD_invariants modelBlockGrading hcsd).1; rw [he] at h0; norm_num at h0,
    by rw [he]; norm_num, by rw [hw]; norm_num⟩
/-- **Counterexample 2 (Dropping Unitarity $\sigma = 0$)**: the nonempty CSD pair $\{b, \tau(b)\}$
with $\sigma = \pm 1$ has vanishing unitary-line Hermitian self-pairing despite $M \neq 0$. -/
theorem counterexample_dropUnitarity_breaksHermitianRigidity :
    let b := modelPairedBlock 0 1 0 1 1
    let M : IsobaricSpectrum ModelCuspidalBlock := {b} + {modelBlockGrading.conjDual b}
    M ≠ 0 ∧ IsCSDIsobaric modelBlockGrading M ∧ ¬ IsUnitaryIsobaric modelBlockGrading M ∧
      isobaricHermitianPoleOrder modelBlockGrading M M = 0 := by
  dsimp only; let b := modelPairedBlock 0 1 0 1 1
  let M : IsobaricSpectrum ModelCuspidalBlock := {b} + {modelBlockGrading.conjDual b}
  have hb : modelBlockGrading.exponent b ≠ 0 := by simp [modelBlockGrading, b, modelPairedBlock]
  have htb : modelBlockGrading.exponent (modelBlockGrading.conjDual b) ≠ 0 := by
    simp [modelBlockGrading, b, modelPairedBlock]
  exact ⟨by simp, by rw [IsCSDIsobaric, isobaricConjDual_add, isobaricConjDual_singleton,
      isobaricConjDual_singleton, modelBlockGrading.conjDual_involutive, add_comm],
    fun hu ↦ hb (hu b (by simp [b])),
    by rw [isobaricHermitianPoleOrder, show M.toFinset.filter
        (fun c ↦ modelBlockGrading.exponent c = 0) = ∅ by
          ext c; simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.notMem_empty,
            iff_false, not_and]; intro hc h0
          rcases (by simpa [M] using hc : c = b ∨ c = modelBlockGrading.conjDual b) with rfl | rfl
          · exact hb h0
          · exact htb h0, Finset.sum_empty]⟩
/-- **Counterexample 3 (Repeated Block)**: doubling a unitary $\tau$-fixed block preserves CSD,
unitarity, and singleton support, yet yields pole order $4 \neq 1$ and breaks cuspidality. -/
theorem counterexample_repeatedBlock_breaksCuspidality :
    let b := modelFixedBlock 0 0 1
    let M : IsobaricSpectrum ModelCuspidalBlock := {b} + {b}
    IsCSDIsobaric modelBlockGrading M ∧ IsUnitaryIsobaric modelBlockGrading M ∧
      M.toFinset.card = 1 ∧
      isobaricPoleOrder modelBlockGrading M (isobaricConjDual modelBlockGrading M) = 4 ∧
      ∀ c : ModelCuspidalBlock, M ≠ {c} := by
  dsimp only; let b := modelFixedBlock 0 0 1
  let M : IsobaricSpectrum ModelCuspidalBlock := {b} + {b}
  have hf : M.toFinset = {b} := by ext x; simp [M]
  have hpo : isobaricPoleOrder modelBlockGrading M (isobaricConjDual modelBlockGrading M) = 4 :=
    ist_po_double modelBlockGrading b
  exact ⟨by simp [IsCSDIsobaric, isobaricConjDual, modelBlockGrading, modelFixedBlock],
    fun c hc ↦ by have hcb : c = b := by simpa [M] using hc
                  subst hcb; simp [modelBlockGrading, b, modelFixedBlock],
    by rw [hf, Finset.card_singleton], hpo,
    fun c hc ↦ by have h1 := (isobaric_cuspidality_criterion modelBlockGrading M).2.mpr ⟨c, hc⟩
                  omega⟩
/-- **Counterexample 4 (Omitting Mok Parity Flip)**: on $3 = 2 + 1$ with $\kappa = 1$, Mok signs
satisfy $\kappa_1 \kappa_2 = (-1)^3 = -1$, whereas omitting parity flips gives $1 \neq -1$. -/
theorem counterexample_omitParityFlip_breaksMokSignProduct :
    let E₃ : IsobaricEndoscopicSplit ModelCuspidalBlock :=
      ⟨{modelFixedBlock 0 1 1}, {modelFixedBlock 1 0 1}, 1⟩
    E₃.leftSign modelBlockGrading * E₃.rightSign modelBlockGrading =
        (-1 : ℤˣ) ^ (E₃.totalRank modelBlockGrading) ∧
      E₃.ambientSign * E₃.ambientSign ≠ (-1 : ℤˣ) ^ (E₃.totalRank modelBlockGrading) := by
  dsimp only; let E₃ : IsobaricEndoscopicSplit ModelCuspidalBlock :=
    ⟨{modelFixedBlock 0 1 1}, {modelFixedBlock 1 0 1}, 1⟩
  refine ⟨(isobaricEndoscopicSplit_laws modelBlockGrading E₃).2.1, fun h ↦ ?_⟩
  rw [show E₃.totalRank modelBlockGrading = 3 by
    simpa [E₃, modelFixedBlock] using
      (ist_model_split_calc (modelFixedBlock 0 1 1) (modelFixedBlock 1 0 1)).1] at h
  have hv : (1 : ℤ) = -1 := by simpa [E₃] using congrArg Units.val h
  norm_num at hv
/-- **Counterexample 5 (Dropping $0 \notin A$)**: $A = \{1\}$ and $B = \{1, 0\}$ have identical
inverse Euler polynomials $1 - X$, yet $A \neq B$. -/
theorem counterexample_zeroSatakeParam_breaksEulerUniqueness :
    let A : LocalSatakeMultiset := {1}; let B : LocalSatakeMultiset := {1, 0}
    satakeEulerInvPoly A = satakeEulerInvPoly B ∧ A ≠ B := by
  dsimp only; exact ⟨by rw [show ({1, 0} : LocalSatakeMultiset) = {1} + {0} by simp,
      satakeEulerInvPoly_add, satakeEulerInvPoly_singleton, satakeEulerInvPoly_singleton]; simp,
    fun h ↦ by have hc := congrArg Multiset.card h; simp at hc⟩

end LowRankRealizationsAndCounterexamples

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
