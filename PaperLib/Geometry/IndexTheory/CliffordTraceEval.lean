/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.GenusPowerSeries
public import PaperLib.Geometry.IndexTheory.SkewClifford

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Right-Clifford Exponential Trace and the Hirzebruch `L`-Genus Identity

Evaluates the normalized trace of `exp(-cliffQuadMat Ω)` for any skew-symmetric `2r × 2r` matrix
`Ω` over any commutative `ℝ`-algebra `R` (with `Algebra ℚ R`), and combines it with the Mehler
determinant form `genusExpForm k (rescale 2 Â) Ω` in `EvenExterior (4 * k)` to obtain the exact
Hirzebruch `L`-genus top-degree identity.

## Main declarations

- `TauCeti.coshLogSeries`: formal logarithm series `∑ n, c_n · (1/2) tr((A/2)^n) X^n` for `cosh`.
- `TauCeti.trace_neg_cliffQuad_pow_eq_coeff_exp`: real skew-symmetric exponential trace identity.
- `TauCeti.cliffRMatrix`, `TauCeti.cliffQuadMat`: matrix realization of `ĉ_i` and `F(Ω)` over `R`.
- `TauCeti.trace_neg_cliffQuadMat_pow_eq_coeff_exp`: universal algebraic identity lifted via
  polynomial funext and `MvPolynomial.aeval`.
- `TauCeti.genusLogSum`, `TauCeti.genusExpForm`, `TauCeti.cliffordExpTraceForm`: formal genus
  exponentials in `EvenExterior (4 * k)`.
- `TauCeti.cliffordExpTraceForm_eq_genusExpForm`, `TauCeti.mehlerDet_mul_cliffordExpTraceForm`,
  `TauCeti.topExteriorCoeff_mehler_mul_clifford_eq_hirzebruchL`: exact top-degree identity linking
  the Mehler–Clifford product to `chernWeilGenusForm k (hirzebruchLSeries ℚ)`.
-/

public section

noncomputable section

open Finset Module PowerSeries
open scoped Matrix

namespace TauCeti

/-! ### 1. Exact trace evaluation on real skew-symmetric matrices -/

section RealSkewEval

private def pairOp {r : ℕ} (a : Fin r) : Module.End ℝ (ExteriorSpace (2 * r)) :=
  cliffR ⟨2 * a.1, by omega⟩ * cliffR ⟨2 * a.1 + 1, by omega⟩

private lemma pairOp_sq {r : ℕ} (a : Fin r) : pairOp a * pairOp a = -1 := by
  have hne : (⟨2 * a.1, by omega⟩ : Fin (2 * r)) ≠ ⟨2 * a.1 + 1, by omega⟩ :=
    fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
  calc pairOp a * pairOp a
      = cliffR ⟨2 * a.1, by omega⟩ *
          (cliffR ⟨2 * a.1 + 1, by omega⟩ * cliffR ⟨2 * a.1, by omega⟩) *
          cliffR ⟨2 * a.1 + 1, by omega⟩ := by simp only [pairOp, mul_assoc]
    _ = cliffR ⟨2 * a.1, by omega⟩ *
          (-(cliffR ⟨2 * a.1, by omega⟩ * cliffR ⟨2 * a.1 + 1, by omega⟩)) *
          cliffR ⟨2 * a.1 + 1, by omega⟩ := by rw [cliffR_mul_of_ne hne.symm]
    _ = -((cliffR ⟨2 * a.1, by omega⟩ * cliffR ⟨2 * a.1, by omega⟩) *
          (cliffR ⟨2 * a.1 + 1, by omega⟩ * cliffR ⟨2 * a.1 + 1, by omega⟩)) := by
          simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by simp

private lemma pairOp_commute {r : ℕ} (a b : Fin r) : Commute (pairOp a) (pairOp b) := by
  by_cases hab : a = b
  · subst hab; rfl
  · have hne : ∀ (x y : Fin (2 * r)), x.1 / 2 = a.1 → y.1 / 2 = b.1 → x ≠ y := fun x y hx hy h ↦
      hab (Fin.ext (by rw [← hx, ← hy, h]))
    have h00 := cliffR_mul_of_ne (hne ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩
      (by dsimp; omega) (by dsimp; omega))
    have h01 := cliffR_mul_of_ne (hne ⟨2 * a.1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩
      (by dsimp; omega) (by dsimp; omega))
    have h10 := cliffR_mul_of_ne (hne ⟨2 * a.1 + 1, by omega⟩ ⟨2 * b.1, by omega⟩
      (by dsimp; omega) (by dsimp; omega))
    have h11 := cliffR_mul_of_ne (hne ⟨2 * a.1 + 1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩
      (by dsimp; omega) (by dsimp; omega))
    change pairOp a * pairOp b = pairOp b * pairOp a
    calc pairOp a * pairOp b
        = cliffR ⟨2 * a.1, by omega⟩ *
            (cliffR ⟨2 * a.1 + 1, by omega⟩ * cliffR ⟨2 * b.1, by omega⟩) *
            cliffR ⟨2 * b.1 + 1, by omega⟩ := by simp only [pairOp, mul_assoc]
      _ = -((cliffR ⟨2 * a.1, by omega⟩ * cliffR ⟨2 * b.1, by omega⟩) *
            (cliffR ⟨2 * a.1 + 1, by omega⟩ * cliffR ⟨2 * b.1 + 1, by omega⟩)) := by
            rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(cliffR ⟨2 * b.1, by omega⟩ * cliffR ⟨2 * a.1, by omega⟩)) *
            (-(cliffR ⟨2 * b.1 + 1, by omega⟩ * cliffR ⟨2 * a.1 + 1, by omega⟩))) := by
            rw [h00, h11]
      _ = -(cliffR ⟨2 * b.1, by omega⟩ *
            (cliffR ⟨2 * a.1, by omega⟩ * cliffR ⟨2 * b.1 + 1, by omega⟩) *
            cliffR ⟨2 * a.1 + 1, by omega⟩) := by
            simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = pairOp b * pairOp a := by
            rw [h01]; simp only [mul_neg, neg_mul, neg_neg, pairOp, mul_assoc]

private def pairOpProd {r : ℕ} (I : Finset (Fin r)) : Module.End ℝ (ExteriorSpace (2 * r)) :=
  I.noncommProd pairOp (fun a _ b _ _ ↦ pairOp_commute a b)

private lemma pairOpProd_empty {r : ℕ} : pairOpProd (∅ : Finset (Fin r)) = 1 := by
  unfold pairOpProd
  exact Finset.noncommProd_empty _ _

private lemma pairOpProd_insert {r : ℕ} {a : Fin r} {s : Finset (Fin r)} (ha : a ∉ s) :
    pairOpProd (insert a s) = pairOp a * pairOpProd s := by
  unfold pairOpProd
  exact Finset.noncommProd_insert_of_notMem s a pairOp _ ha

private lemma neg_cliffQuad_skewBlockDiag {r : ℕ} (lam : Fin r → ℝ) :
    -cliffQuad (skewBlockDiag lam) = ∑ a : Fin r, (lam a / 2) • pairOp a := by
  rw [cliffQuad_def]
  have hsum : ∑ p : Fin (2 * r), ∑ q : Fin (2 * r),
      skewBlockDiag lam p q • (cliffR p * cliffR q) =
      ∑ a : Fin r, (-2 * lam a) • pairOp a := by
    let e : Fin r × Fin 2 ≃ Fin (2 * r) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))
    have hsplit : ∀ f : Fin (2 * r) → Module.End ℝ (ExteriorSpace (2 * r)),
        ∑ p : Fin (2 * r), f p =
          ∑ a : Fin r, (f ⟨2 * a.1, by omega⟩ + f ⟨2 * a.1 + 1, by omega⟩) := by
      intro f
      rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_two]
      have h0 : e (a, 0) = ⟨2 * a.1, by omega⟩ := Fin.ext (by simp [e, mul_comm])
      have h1 : e (a, 1) = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by simp [e, mul_comm, add_comm])
      rw [h0, h1]
    rw [hsplit]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : ∑ q : Fin (2 * r),
        skewBlockDiag lam ⟨2 * a.1, by omega⟩ q • (cliffR ⟨2 * a.1, by omega⟩ * cliffR q) =
        (-lam a) • pairOp a := by
      rw [Finset.sum_eq_single ⟨2 * a.1 + 1, by omega⟩]
      · rw [skewBlockDiag_even_odd]; rfl
      · intro q _ hq
        have hzero : skewBlockDiag lam ⟨2 * a.1, by omega⟩ q = 0 := by
          simp only [skewBlockDiag_def, Matrix.of_apply]
          by_cases hd : a.1 = q.1 / 2
          · have hqm : q.1 % 2 = 0 := by
              have hne : q.1 ≠ 2 * a.1 + 1 := fun h ↦ hq (Fin.ext h)
              omega
            simp [hd, hqm]
          · simp [hd]
        simp [hzero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h2 : ∑ q : Fin (2 * r),
        skewBlockDiag lam ⟨2 * a.1 + 1, by omega⟩ q • (cliffR ⟨2 * a.1 + 1, by omega⟩ * cliffR q) =
        (-lam a) • pairOp a := by
      rw [Finset.sum_eq_single ⟨2 * a.1, by omega⟩]
      · have hne : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * r)) ≠ ⟨2 * a.1, by omega⟩ :=
          fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [skewBlockDiag_odd_even, cliffR_mul_of_ne hne, smul_neg, ← neg_smul]
        rfl
      · intro q _ hq
        have hzero : skewBlockDiag lam ⟨2 * a.1 + 1, by omega⟩ q = 0 := by
          simp only [skewBlockDiag_def, Matrix.of_apply]
          by_cases hd : (2 * a.1 + 1) / 2 = q.1 / 2
          · have hqm : q.1 % 2 = 1 := by
              have hne : q.1 ≠ 2 * a.1 := fun h ↦ hq (Fin.ext h)
              omega
            have hm : (2 * a.1 + 1) % 2 = 1 := by omega
            simp [hd, hm, hqm]
          · simp [hd]
        simp [hzero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h1, h2, ← add_smul]
    congr 1
    ring
  rw [hsum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  ring

private lemma prod_pairOp_exists_sign {r : ℕ} (I : Finset (Fin r)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      pairOpProd I =
        s • cliffRProd (I.biUnion fun a ↦ {⟨2 * a.1, by omega⟩, ⟨2 * a.1 + 1, by omega⟩}) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨1, Or.inl rfl, by simp [pairOpProd_empty]⟩
  | insert a s ha ih =>
    obtain ⟨s₁, hs₁, h₁⟩ := ih
    rw [pairOpProd_insert ha, h₁]
    have hpair : ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧
        pairOp a = s₀ • cliffRProd ({⟨2 * a.1, by omega⟩, ⟨2 * a.1 + 1, by omega⟩} :
          Finset (Fin (2 * r))) := by
      have hne : (⟨2 * a.1, by omega⟩ : Fin (2 * r)) ≠ ⟨2 * a.1 + 1, by omega⟩ :=
        fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
      obtain ⟨s₀, hs₀, heq⟩ := cliffRProd_mul_cliffRProd_exists_sign
        ({⟨2 * a.1, by omega⟩} : Finset (Fin (2 * r)))
        ({⟨2 * a.1 + 1, by omega⟩} : Finset (Fin (2 * r)))
      refine ⟨s₀, hs₀, ?_⟩
      rw [pairOp, ← cliffRProd_singleton, ← cliffRProd_singleton, heq]
      congr 2
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hne⟩
        · exact Or.inr ⟨rfl, hne.symm⟩
    obtain ⟨s₀, hs₀, h₀⟩ := hpair
    obtain ⟨s₂, hs₂, h₂⟩ := cliffRProd_mul_cliffRProd_exists_sign
      ({⟨2 * a.1, by omega⟩, ⟨2 * a.1 + 1, by omega⟩} : Finset (Fin (2 * r)))
      (s.biUnion fun b ↦ {⟨2 * b.1, by omega⟩, ⟨2 * b.1 + 1, by omega⟩})
    have hdisj : Disjoint
        ({⟨2 * a.1, by omega⟩, ⟨2 * a.1 + 1, by omega⟩} : Finset (Fin (2 * r)))
        (s.biUnion fun b ↦ {⟨2 * b.1, by omega⟩, ⟨2 * b.1 + 1, by omega⟩}) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_biUnion] at hx2
      obtain ⟨b, hbs, hxb⟩ := hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hxb
      have hab : a = b := Fin.ext (by
        rcases hx1 with rfl | rfl <;> rcases hxb with h | h <;>
          have hv := congrArg Fin.val h <;> dsimp at hv <;> omega)
      exact ha (hab ▸ hbs)
    rw [h₀, smul_mul_smul_comm, h₂, smul_smul, Finset.biUnion_insert, hdisj.symmDiff_eq_sup]
    refine ⟨s₀ * s₁ * s₂, ?_, rfl⟩
    rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      simp

private lemma trace_prod_pairOp {r : ℕ} (I : Finset (Fin r)) :
    LinearMap.trace ℝ (ExteriorSpace (2 * r)) (pairOpProd I) =
      if I = ∅ then (2 : ℝ) ^ (2 * r) else 0 := by
  by_cases hI : I = ∅
  · subst hI
    simp [pairOpProd_empty]
  · rw [ite_eq_right hI]
    obtain ⟨s, _, hprod⟩ := prod_pairOp_exists_sign I
    let J : Finset (Fin (2 * r)) :=
      I.biUnion fun b ↦ {⟨2 * b.1, by omega⟩, ⟨2 * b.1 + 1, by omega⟩}
    have hJ : cliffRProd J = cliffLProd (∅ : Finset (Fin (2 * r))) * cliffRProd J := by simp
    rw [hprod, map_smul]
    change s • LinearMap.trace ℝ (ExteriorSpace (2 * r)) (cliffRProd J) = 0
    rw [hJ, trace_cliffLProd_mul_cliffRProd]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    have hne : J ≠ ∅ := by
      intro hemp
      have hmem : (⟨2 * a.1, by omega⟩ : Fin (2 * r)) ∈ J :=
        Finset.mem_biUnion.mpr ⟨a, ha, by simp⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    simp [hne]

private lemma pairOp_pow_even {r : ℕ} (a : Fin r) (m : ℕ) :
    pairOp a ^ (2 * m) = (-1 : ℝ) ^ m • (1 : Module.End ℝ (ExteriorSpace (2 * r))) := by
  rw [pow_mul, sq, pairOp_sq]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, mul_neg, mul_one, ← neg_smul]
    congr 1; ring

private lemma pairOp_pow_odd {r : ℕ} (a : Fin r) (m : ℕ) :
    pairOp a ^ (2 * m + 1) = (-1 : ℝ) ^ m • pairOp a := by
  rw [pow_succ, pairOp_pow_even, smul_mul_assoc, one_mul]

private lemma pow_sum_pairOp_series {r : ℕ} (lam : Fin r → ℝ) (s : Finset (Fin r)) :
    ∀ (I : Finset (Fin r)), Disjoint I s →
      PowerSeries.mk (fun d ↦
        (((2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹ *
          LinearMap.trace ℝ (ExteriorSpace (2 * r))
            ((∑ a ∈ s, (lam a / 2) • pairOp a) ^ d * pairOpProd I) : ℝ) : ℂ)) =
        if I = ∅ then ∏ a ∈ s, rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ) else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro I _
    ext d
    simp only [Finset.sum_empty, Finset.prod_empty, coeff_mk]
    cases d with
    | zero =>
      rw [pow_zero, one_mul, trace_prod_pairOp]
      by_cases hI : I = ∅
      · subst hI
        simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
          coeff_zero_eq_constantCoeff, map_one]
        have h2 : (2 : ℝ) ^ (-(2 * r : ℤ)) * (2 : ℝ) ^ (2 * r) = 1 := by
          rw [zpow_neg, show (2 * r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
            inv_mul_cancel₀ (by positivity)]
        rw [h2, Complex.ofReal_one]
      · simp [hI]
    | succ d =>
      rw [zero_pow (Nat.succ_ne_zero d), zero_mul, map_zero, mul_zero, Complex.ofReal_zero]
      split_ifs <;> simp
  | insert a s ha ih =>
    intro I hdisj
    have hdisj_s : Disjoint I s := Disjoint.mono_right (Finset.subset_insert a s) hdisj
    have haI : a ∉ I := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a s)
    have hdisj_ins : Disjoint (insert a I) s := Finset.disjoint_insert_left.mpr ⟨ha, hdisj_s⟩
    have hcomm_sum : Commute ((lam a / 2) • pairOp a) (∑ b ∈ s, (lam b / 2) • pairOp b) :=
      Commute.sum_right s _ _ fun b _ ↦ ((pairOp_commute a b).smul_left _).smul_right _
    ext d
    rw [coeff_mk, Finset.sum_insert ha, hcomm_sum.add_pow, Finset.sum_mul, map_sum,
      Finset.mul_sum, Complex.ofReal_sum]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        (((2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹ *
          LinearMap.trace ℝ (ExteriorSpace (2 * r))
            (((lam a / 2) • pairOp a) ^ j * (∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - j) *
              (d.choose j : ℝ) • pairOpProd I) : ℝ) : ℂ) =
        coeff j (rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ)) *
          coeff (d - j) (if I = ∅ then
            ∏ b ∈ s, rescale (Complex.I * (lam b : ℂ) / 2) (coshSeries ℂ) else 0) := by
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [smul_pow, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, pairOp_pow_even, smul_mul_assoc, smul_mul_assoc, one_mul, map_smul,
          smul_eq_mul]
        have hih := congrArg (coeff (d - 2 * m)) (ih I hdisj_s)
        rw [coeff_mk] at hih
        rw [← hih, coeff_rescale, coeff_coshSeries_even]
        have hchoose : ((d.factorial : ℝ)⁻¹ * (d.choose (2 * m) : ℝ)) =
            ((2 * m).factorial : ℝ)⁻¹ * ((d - 2 * m).factorial : ℝ)⁻¹ := by
          have hch : (d.choose (2 * m) : ℝ) * ((2 * m).factorial : ℝ) *
              ((d - 2 * m).factorial : ℝ) = (d.factorial : ℝ) := by
            rw [← two_mul] at hjd
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjd
          have h1 : (d.factorial : ℝ) ≠ 0 := by positivity
          have h2 : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
          have h3 : ((d - 2 * m).factorial : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2, h3]
          linarith
        have hIpow : (Complex.I * (lam a : ℂ) / 2) ^ (2 * m) =
            (((-1 : ℝ) ^ m * (lam a / 2) ^ (2 * m) : ℝ) : ℂ) := by
          rw [show Complex.I * (lam a : ℂ) / 2 = Complex.I * ((lam a / 2 : ℝ) : ℂ) by
              push_cast; ring, mul_pow, pow_mul, Complex.I_sq]
          push_cast; ring
        rw [hIpow]
        simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
        push_cast
        have hchC : ((d.factorial : ℂ)⁻¹ * (d.choose (2 * m) : ℂ)) =
            ((2 * m).factorial : ℂ)⁻¹ * ((d - 2 * m).factorial : ℂ)⁻¹ := by
          simpa using congrArg Complex.ofReal hchoose
        linear_combination
          ((2 : ℂ) ^ (-(2 * r : ℤ)) * ((lam a : ℂ) / 2) ^ (2 * m) * (-1 : ℂ) ^ m *
            (LinearMap.trace ℝ (ExteriorSpace (2 * r))
              ((∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - 2 * m) * pairOpProd I) : ℂ)) * hchC
      · rw [pairOp_pow_odd, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, coeff_rescale,
          coeff_coshSeries_of_odd ℂ ⟨m, rfl⟩, mul_zero, zero_mul]
        have hcomm_p : pairOp a * (∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - (2 * m + 1)) =
            (∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - (2 * m + 1)) * pairOp a :=
          (Commute.sum_right s _ _ fun b _ ↦ (pairOp_commute a b).smul_right _).pow_right _
        rw [hcomm_p, mul_assoc ((∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - (2 * m + 1))),
          ← pairOpProd_insert haI]
        have hih := congrArg (coeff (d - (2 * m + 1))) (ih (insert a I) hdisj_ins)
        rw [coeff_mk, ite_eq_right (Finset.insert_ne_empty a I), map_zero] at hih
        have htr0 : LinearMap.trace ℝ (ExteriorSpace (2 * r))
            ((∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - (2 * m + 1)) *
              pairOpProd (insert a I)) = 0 := by
          have hreal : (2 : ℝ) ^ (-(2 * r : ℤ)) * ((d - (2 * m + 1)).factorial : ℝ)⁻¹ *
              LinearMap.trace ℝ (ExteriorSpace (2 * r))
                ((∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - (2 * m + 1)) *
                  pairOpProd (insert a I)) = 0 :=
            Complex.ofReal_eq_zero.mp hih
          have hpos : (2 : ℝ) ^ (-(2 * r : ℤ)) * ((d - (2 * m + 1)).factorial : ℝ)⁻¹ ≠ 0 := by
            positivity
          exact (mul_eq_zero.mp hreal).resolve_left hpos
        simp [htr0]
    have hrewrite : ∀ j ∈ Finset.range (d + 1),
        (((2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹ *
          LinearMap.trace ℝ (ExteriorSpace (2 * r))
            (((lam a / 2) • pairOp a) ^ j * (∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - j) *
              (d.choose j) * pairOpProd I) : ℝ) : ℂ) =
        coeff j (rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ)) *
          coeff (d - j) (if I = ∅ then
            ∏ b ∈ s, rescale (Complex.I * (lam b : ℂ) / 2) (coshSeries ℂ) else 0) := by
      intro j hj
      have hcast :
          (((lam a / 2) • pairOp a) ^ j * (∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - j) *
            (d.choose j) * pairOpProd I) =
          ((lam a / 2) • pairOp a) ^ j * (∑ b ∈ s, (lam b / 2) • pairOp b) ^ (d - j) *
            (d.choose j : ℝ) • pairOpProd I := by
        rw [mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hcast]
      exact hterm j hj
    rw [Finset.sum_congr rfl hrewrite]
    by_cases hI : I = ∅
    · subst hI
      rw [ite_eq_left rfl, ite_eq_left rfl, Finset.prod_insert ha, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          coeff i (rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ)) *
            coeff j (∏ b ∈ s, rescale (Complex.I * (lam b : ℂ) / 2) (coshSeries ℂ)))]
    · rw [ite_eq_right hI, ite_eq_right hI, map_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp

/-- The formal logarithm series `∑ n, coeff n (log cosh) · (1/2) tr((A/2)^n) X^n` over any
commutative `ℝ`-algebra `R`. -/
def coshLogSeries {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (A : Matrix (Fin n) (Fin n) R) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    ((PowerSeries.coeff d (PowerSeries.logOf (coshSeries ℚ)) : ℚ) : ℝ) •
      ((1 / 2 : ℝ) • Matrix.trace (((1 / 2 : ℝ) • A) ^ d))

/-- Definitional unfolding of `TauCeti.coshLogSeries`. -/
theorem coshLogSeries_def {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (A : Matrix (Fin n) (Fin n) R) :
    coshLogSeries A = PowerSeries.mk fun d ↦
      ((PowerSeries.coeff d (PowerSeries.logOf (coshSeries ℚ)) : ℚ) : ℝ) •
        ((1 / 2 : ℝ) • Matrix.trace (((1 / 2 : ℝ) • A) ^ d)) := by rfl

@[simp]
theorem constantCoeff_coshLogSeries {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (A : Matrix (Fin n) (Fin n) R) :
    PowerSeries.constantCoeff (coshLogSeries A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coshLogSeries_def, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (constantCoeff_coshSeries ℚ)]
  simp

private lemma matrix_smul_pow {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (c : ℝ) (A : Matrix (Fin n) (Fin n) R) :
    ∀ m : ℕ, (c • A) ^ m = (c ^ m) • (A ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ, matrix_smul_pow c A m, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pow_succ]

/-- **Real skew-symmetric right-Clifford exponential trace identity**: for every real
`2r × 2r` skew-symmetric matrix `A` and every `d : ℕ`,
`2^{-2r} (d!)⁻¹ tr((-cliffQuad A)^d) = coeff d (exp (coshLogSeries A))`. -/
theorem trace_neg_cliffQuad_pow_eq_coeff_exp {r : ℕ}
    (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ) (hA : Aᵀ = -A) (d : ℕ) :
    (2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹ *
        LinearMap.trace ℝ (ExteriorSpace (2 * r)) ((-cliffQuad A) ^ d) =
      PowerSeries.coeff d ((PowerSeries.exp ℝ).subst (coshLogSeries A)) := by
  obtain ⟨Q, lam, hQtQ, hQAQ⟩ := exists_orthogonal_skewBlockDiag A hA
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have htr_lhs : LinearMap.trace ℝ (ExteriorSpace (2 * r)) ((-cliffQuad A) ^ d) =
      LinearMap.trace ℝ (ExteriorSpace (2 * r)) ((-cliffQuad (skewBlockDiag lam)) ^ d) := by
    rw [← hQAQ, trace_cliffQuad_conj_orthogonal A Q hQtQ d]
  have hser_rhs : coshLogSeries A = coshLogSeries (skewBlockDiag lam) := by
    ext m
    simp only [coshLogSeries_def, coeff_mk, matrix_smul_pow, Matrix.trace_smul, smul_eq_mul]
    congr 3
    have hpow : ∀ k : ℕ, (Qᵀ * A * Q) ^ k = Qᵀ * A ^ k * Q := by
      intro k
      induction k with
      | zero => simp [hQtQ]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]
    rw [← hQAQ, hpow m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQt, Matrix.one_mul]
  rw [htr_lhs, hser_rhs]
  apply Complex.ofReal_injective
  have hlhs := congrArg (PowerSeries.coeff d)
    (pow_sum_pairOp_series lam Finset.univ ∅ (Finset.disjoint_empty_left _))
  rw [coeff_mk, ← neg_cliffQuad_skewBlockDiag, pairOpProd_empty, mul_one,
    ite_eq_left rfl] at hlhs
  have hmap_log : (coshLogSeries (skewBlockDiag lam)).map (algebraMap ℝ ℂ) =
      PowerSeries.logOf (∏ a : Fin r, rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ)) := by
    have hprod_log :
        PowerSeries.logOf (∏ a : Fin r, rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ)) =
          ∑ a : Fin r,
            rescale (Complex.I * (lam a : ℂ) / 2) (PowerSeries.logOf (coshSeries ℂ)) := by
      have hgen : ∀ s : Finset (Fin r),
          PowerSeries.logOf (∏ a ∈ s, rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ)) =
            ∑ a ∈ s, rescale (Complex.I * (lam a : ℂ) / 2) (PowerSeries.logOf (coshSeries ℂ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [logOf_one]
        | insert a s ha ih =>
          have hc1 : constantCoeff (rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ)) = 1 := by
            rw [constantCoeff_rescale, constantCoeff_coshSeries]
          have hc2 : constantCoeff
              (∏ b ∈ s, rescale (Complex.I * (lam b : ℂ) / 2) (coshSeries ℂ)) = 1 := by
            rw [map_prod]
            exact Finset.prod_eq_one fun b _ ↦ by
              rw [constantCoeff_rescale, constantCoeff_coshSeries]
          rw [Finset.prod_insert ha, Finset.sum_insert ha, logOf_mul hc1 hc2,
            logOf_rescale _ (constantCoeff_coshSeries ℂ), ih]
      exact hgen Finset.univ
    rw [hprod_log]
    ext m
    rw [coeff_map, coshLogSeries_def, coeff_mk, map_sum]
    have hlog_map : (PowerSeries.logOf (coshSeries ℚ)).map (algebraMap ℚ ℂ) =
        PowerSeries.logOf (coshSeries ℂ) := by
      have hc : constantCoeff (coshSeries ℚ) = 1 := constantCoeff_coshSeries ℚ
      have hsub : HasSubst (PowerSeries.logOf (coshSeries ℚ)) :=
        HasSubst.of_constantCoeff_zero' (constantCoeff_logOf hc)
      have hexp_map : (PowerSeries.exp ℚ).map (algebraMap ℚ ℂ) = PowerSeries.exp ℂ := by
        ext n; simp [coeff_exp]
      have hcosh_map : (coshSeries ℚ).map (algebraMap ℚ ℂ) = coshSeries ℂ := by
        ext n; simp [coeff_coshSeries]
      have hms := PowerSeries.map_subst hsub (h := algebraMap ℚ ℂ) (PowerSeries.exp ℚ)
      change PowerSeries.map (algebraMap ℚ ℂ)
          ((PowerSeries.exp ℚ).subst (PowerSeries.logOf (coshSeries ℚ))) =
          (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.exp ℚ)).subst
            (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.logOf (coshSeries ℚ))) at hms
      have hsubst := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) (subst_exp_logOf hc)
      rw [hms, hexp_map, hcosh_map] at hsubst
      have h0 : constantCoeff ((PowerSeries.logOf (coshSeries ℚ)).map (algebraMap ℚ ℂ)) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          constantCoeff_logOf hc, map_zero]
      rw [← hsubst, logOf_subst_exp h0]
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | hodd
    · rw [← two_mul, matrix_smul_pow, Matrix.trace_smul, trace_skewBlockDiag_pow_two_mul]
      simp only [smul_eq_mul, Complex.coe_algebraMap]
      have hcoef : ((coeff (2 * j) (logOf (coshSeries ℚ)) : ℚ) : ℂ) =
          coeff (2 * j) (logOf (coshSeries ℂ)) := by
        simpa using congrArg (coeff (2 * j)) hlog_map
      trans (coeff (2 * j) (logOf (coshSeries ℂ)) *
          ∑ a : Fin r, (Complex.I * (lam a : ℂ) / 2) ^ (2 * j))
      · rw [← hcoef]
        push_cast
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [show Complex.I * (lam a : ℂ) / 2 = Complex.I * ((lam a : ℂ) / 2) by ring, mul_pow,
          pow_mul Complex.I 2 j, Complex.I_sq, div_eq_mul_inv, mul_pow]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [coeff_rescale, mul_comm]
    · have h0Q := coeff_logOf_of_even_of_odd (constantCoeff_coshSeries ℚ)
        (rescale_neg_one_coshSeries ℚ) hodd
      have h0C := coeff_logOf_of_even_of_odd (constantCoeff_coshSeries ℂ)
        (rescale_neg_one_coshSeries ℂ) hodd
      simp [h0Q, h0C, coeff_rescale]
  have hsub : HasSubst (coshLogSeries (skewBlockDiag lam)) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_coshLogSeries _)
  have hexp_map : (PowerSeries.exp ℝ).map (algebraMap ℝ ℂ) = PowerSeries.exp ℂ := by
    ext n; simp [coeff_exp]
  have hms := PowerSeries.map_subst hsub (h := algebraMap ℝ ℂ) (PowerSeries.exp ℝ)
  change PowerSeries.map (algebraMap ℝ ℂ)
      ((PowerSeries.exp ℝ).subst (coshLogSeries (skewBlockDiag lam))) =
      (PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.exp ℝ)).subst
        (PowerSeries.map (algebraMap ℝ ℂ) (coshLogSeries (skewBlockDiag lam))) at hms
  have hrhs_ser : PowerSeries.map (algebraMap ℝ ℂ)
      ((PowerSeries.exp ℝ).subst (coshLogSeries (skewBlockDiag lam))) =
      ∏ a : Fin r, rescale (Complex.I * (lam a : ℂ) / 2) (coshSeries ℂ) := by
    rw [hms, hexp_map, hmap_log, subst_exp_logOf]
    rw [map_prod]
    exact Finset.prod_eq_one fun a _ ↦ by
      rw [constantCoeff_rescale, constantCoeff_coshSeries]
  have hrhs := congrArg (PowerSeries.coeff d) hrhs_ser
  rw [coeff_map, Complex.coe_algebraMap] at hrhs
  exact hlhs.trans hrhs.symm

end RealSkewEval

/-! ### 2. Matrix realization, polynomial lifting, and the Hirzebruch `L`-genus identity -/

section PolynomialLiftingAndLGenus

/-- Matrix of the right-Clifford generator `ĉ_i` in the standard basis of `ExteriorSpace n`. -/
def cliffRMatrix (n : ℕ) (i : Fin n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
    (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis (cliffR i)

/-- Definitional unfolding of `TauCeti.cliffRMatrix`. -/
theorem cliffRMatrix_def (n : ℕ) (i : Fin n) :
    cliffRMatrix n i =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
        (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis (cliffR i) := by rfl

/-- Right-Clifford quadratic curvature matrix `F(Ω) = (1/4) ∑ p q, Ω p q • (ĉ_p ĉ_q)` over any
commutative `ℝ`-algebra `R`. -/
def cliffQuadMat {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (Ω : Matrix (Fin n) (Fin n) R) : Matrix (Finset (Fin n)) (Finset (Fin n)) R :=
  (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
    Ω p q • ((cliffRMatrix n p * cliffRMatrix n q).map (algebraMap ℝ R))

/-- Definitional unfolding of `TauCeti.cliffQuadMat`. -/
theorem cliffQuadMat_def {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (Ω : Matrix (Fin n) (Fin n) R) :
    cliffQuadMat Ω = (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
      Ω p q • ((cliffRMatrix n p * cliffRMatrix n q).map (algebraMap ℝ R)) := by rfl

private lemma cliffQuadMat_real_eq_toMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    cliffQuadMat A =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
        (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis (cliffQuad A) := by
  ext S₁ S₂
  simp [cliffQuadMat_def, cliffQuad_def, cliffRMatrix_def, LinearMap.toMatrix_mul]

private lemma map_cliffQuadMat {n : ℕ} {R S : Type*} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (Ω : Matrix (Fin n) (Fin n) R) :
    (cliffQuadMat Ω).map φ = cliffQuadMat (Ω.map φ) := by
  ext S₁ S₂
  simp only [cliffQuadMat_def, Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply,
    map_smul, map_sum]
  refine congrArg ((1 / 4 : ℝ) • ·) (Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [smul_eq_mul, smul_eq_mul, map_mul, AlgHom.commutes]

private lemma map_neg_cliffQuadMat_pow {n : ℕ} {R S : Type*} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (Ω : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    ((-cliffQuadMat Ω) ^ m).map φ.toRingHom = (-cliffQuadMat (Ω.map φ)) ^ m := by
  induction m with
  | zero => simp [Matrix.map_one]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    have hneg : (-cliffQuadMat Ω).map φ.toRingHom = -cliffQuadMat (Ω.map φ) := by
      rw [← map_cliffQuadMat φ Ω]; ext a b; simp
    rw [← hneg]
    exact Matrix.map_mul (f := φ.toRingHom)

private lemma map_coshLogSeries {n : ℕ} {R S : Type*} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (Ω : Matrix (Fin n) (Fin n) R) :
    (coshLogSeries Ω).map φ.toRingHom = coshLogSeries (Ω.map φ) := by
  have hpow : ∀ m : ℕ, (((1 / 2 : ℝ) • Ω) ^ m).map φ.toRingHom = ((1 / 2 : ℝ) • Ω.map φ) ^ m := by
    intro m
    induction m with
    | zero => simp [Matrix.map_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      have hsm : ((1 / 2 : ℝ) • Ω).map φ.toRingHom = (1 / 2 : ℝ) • Ω.map φ := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_smul]
      rw [← hsm]
      exact Matrix.map_mul (f := φ.toRingHom)
  ext d
  rw [coeff_map, coshLogSeries_def, coshLogSeries_def, coeff_mk, coeff_mk]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
  congr 2
  rw [Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simpa [Matrix.diag_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) S ↦ M p p) (hpow d)

private lemma map_exp_eq {R S : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    [CommRing S] [Algebra ℝ S] [Algebra ℚ S] (φ : R →ₐ[ℝ] S) :
    (PowerSeries.exp R).map φ.toRingHom = PowerSeries.exp S := by
  ext n
  rw [coeff_map, coeff_exp, coeff_exp]
  have hR : algebraMap ℚ R (1 / (n.factorial : ℚ)) =
      algebraMap ℝ R (1 / (n.factorial : ℝ)) := by
    have hcomp : algebraMap ℚ R = (algebraMap ℝ R).comp (algebraMap ℚ ℝ) :=
      Subsingleton.elim _ _
    rw [hcomp, RingHom.comp_apply]; simp
  have hS : algebraMap ℚ S (1 / (n.factorial : ℚ)) =
      algebraMap ℝ S (1 / (n.factorial : ℝ)) := by
    have hcomp : algebraMap ℚ S = (algebraMap ℝ S).comp (algebraMap ℚ ℝ) :=
      Subsingleton.elim _ _
    rw [hcomp, RingHom.comp_apply]; simp
  rw [hR, hS, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

/-- Generic skew-symmetric `n × n` matrix in strictly upper-triangular variables. -/
private def skewGenericMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial {p : Fin n × Fin n // p.1 < p.2} ℝ) :=
  Matrix.of fun i j ↦
    if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
    else if h' : j < i then -MvPolynomial.X ⟨(j, i), h'⟩
    else 0

private lemma aeval_skewGenericMatrix {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (Ω : Matrix (Fin n) (Fin n) R) (hskew : Ωᵀ = -Ω) :
    (skewGenericMatrix n).map (MvPolynomial.aeval fun p ↦ Ω p.1.1 p.1.2) = Ω := by
  ext i j
  simp only [Matrix.map_apply, skewGenericMatrix, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h'
  · simp [h]
  · have hdiag : Ω i i = -Ω i i := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i i) hskew
    have h2 : (2 : ℝ) • Ω i i = 0 := by
      rw [two_smul, ← sub_neg_eq_add, ← hdiag, sub_self]
    have hinv := congrArg ((1 / 2 : ℝ) • ·) h2
    simp only [smul_smul, smul_zero] at hinv
    norm_num at hinv
    simp [hinv]
  · have hnot : ¬i < j := not_lt.mpr h'.le
    have hji : Ω j i = -Ω i j := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i j) hskew
    simp [hnot, h', hji]

/-- **Universal algebraic right-Clifford exponential trace identity**: over any commutative
`ℝ`-algebra `R` (with `Algebra ℚ R`) and any skew-symmetric `2r × 2r` matrix `Ω`,
`2^{-2r} (d!)⁻¹ tr((-cliffQuadMat Ω)^d) = coeff d (exp (coshLogSeries Ω))`. -/
theorem trace_neg_cliffQuadMat_pow_eq_coeff_exp {r : ℕ} {R : Type*} [CommRing R]
    [Algebra ℝ R] [Algebra ℚ R] (Ω : Matrix (Fin (2 * r)) (Fin (2 * r)) R) (hskew : Ωᵀ = -Ω)
    (d : ℕ) :
    ((2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹) • Matrix.trace ((-cliffQuadMat Ω) ^ d) =
      PowerSeries.coeff d ((PowerSeries.exp R).subst (coshLogSeries Ω)) := by
  let P := MvPolynomial {p : Fin (2 * r) × Fin (2 * r) // p.1 < p.2} ℝ
  let G := skewGenericMatrix (2 * r)
  have hpoly :
      ((2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹) • Matrix.trace ((-cliffQuadMat G) ^ d) =
        PowerSeries.coeff d ((PowerSeries.exp P).subst (coshLogSeries G)) := by
    apply MvPolynomial.funext
    intro x
    let ev : P →ₐ[ℝ] ℝ := MvPolynomial.aeval x
    change ev _ = ev _
    let A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ := G.map ev
    have hA_skew : Aᵀ = -A := by
      ext i j
      simp only [A, G, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply,
        skewGenericMatrix, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h'
      · have hnot : ¬j < i := not_lt.mpr h.le
        simp [h, hnot]
      · simp
      · have hnot : ¬i < j := not_lt.mpr h'.le
        simp [h', hnot]
    have hlhs : ev (((2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹) •
        Matrix.trace ((-cliffQuadMat G) ^ d)) =
        (2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹ *
          LinearMap.trace ℝ (ExteriorSpace (2 * r)) ((-cliffQuad A) ^ d) := by
      rw [map_smul, smul_eq_mul, Matrix.trace, map_sum]
      congr 1
      have htr : ∑ S : Finset (Fin (2 * r)), ev (((-cliffQuadMat G) ^ d).diag S) =
          Matrix.trace ((-cliffQuadMat A) ^ d) := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simpa [A, Matrix.diag_apply] using
          congrArg (fun M : Matrix _ _ ℝ ↦ M S S) (map_neg_cliffQuadMat_pow ev G d)
      rw [htr, cliffQuadMat_real_eq_toMatrix]
      let b := (EuclideanSpace.basisFun (Finset (Fin (2 * r))) ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      congr 1
      have hmat : ∀ m : ℕ, (-LinearMap.toMatrix b b (cliffQuad A)) ^ m =
          LinearMap.toMatrix b b ((-cliffQuad A) ^ m) := by
        intro m
        rw [← map_neg]
        induction m with
        | zero => simp [LinearMap.toMatrix_one]
        | succ m ih => rw [pow_succ, pow_succ, ih, ← LinearMap.toMatrix_mul]
      exact hmat d
    have hrhs : ev (PowerSeries.coeff d ((PowerSeries.exp P).subst (coshLogSeries G))) =
        PowerSeries.coeff d ((PowerSeries.exp ℝ).subst (coshLogSeries A)) := by
      have hsub : HasSubst (coshLogSeries G) :=
        HasSubst.of_constantCoeff_zero' (constantCoeff_coshLogSeries G)
      have h := PowerSeries.map_subst hsub (h := ev.toRingHom) (PowerSeries.exp P)
      change PowerSeries.map ev.toRingHom ((PowerSeries.exp P).subst (coshLogSeries G)) =
          (PowerSeries.map ev.toRingHom (PowerSeries.exp P)).subst
            (PowerSeries.map ev.toRingHom (coshLogSeries G)) at h
      have hd := congrArg (PowerSeries.coeff d) h
      rw [coeff_map, map_exp_eq ev, map_coshLogSeries ev G] at hd
      exact hd
    rw [hlhs, hrhs]
    exact trace_neg_cliffQuad_pow_eq_coeff_exp A hA_skew d
  let evΩ : P →ₐ[ℝ] R := MvPolynomial.aeval fun p ↦ Ω p.1.1 p.1.2
  have hev := congrArg evΩ hpoly
  have hlhs : evΩ (((2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹) •
      Matrix.trace ((-cliffQuadMat G) ^ d)) =
      ((2 : ℝ) ^ (-(2 * r : ℤ)) * (d.factorial : ℝ)⁻¹) • Matrix.trace ((-cliffQuadMat Ω) ^ d) := by
    rw [map_smul, Matrix.trace, Matrix.trace, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hpow := map_neg_cliffQuadMat_pow evΩ G d
    rw [aeval_skewGenericMatrix Ω hskew] at hpow
    simpa [Matrix.diag_apply] using congrArg (fun M : Matrix _ _ R ↦ M S S) hpow
  have hrhs : evΩ (PowerSeries.coeff d ((PowerSeries.exp P).subst (coshLogSeries G))) =
      PowerSeries.coeff d ((PowerSeries.exp R).subst (coshLogSeries Ω)) := by
    have hsub : HasSubst (coshLogSeries G) :=
      HasSubst.of_constantCoeff_zero' (constantCoeff_coshLogSeries G)
    have h := PowerSeries.map_subst hsub (h := evΩ.toRingHom) (PowerSeries.exp P)
    change PowerSeries.map evΩ.toRingHom ((PowerSeries.exp P).subst (coshLogSeries G)) =
        (PowerSeries.map evΩ.toRingHom (PowerSeries.exp P)).subst
          (PowerSeries.map evΩ.toRingHom (coshLogSeries G)) at h
    have hd := congrArg (PowerSeries.coeff d) h
    rw [coeff_map, map_exp_eq evΩ, map_coshLogSeries evΩ G, aeval_skewGenericMatrix Ω hskew] at hd
    exact hd
  rw [hlhs, hrhs] at hev
  exact hev

/-- Formal logarithmic genus sum `∑_{j=1}^k coeff (2j) (log Q) · (1/2) tr((Ω/2)^{2j})` in
`EvenExterior (4 * k)`. -/
def genusLogSum (k : ℕ) (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) : EvenExterior (4 * k) :=
  ∑ j ∈ Finset.Icc 1 k,
    ((PowerSeries.coeff (2 * j) (PowerSeries.logOf Q) : ℚ) : ℝ) •
      ((1 / 2 : ℝ) • Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j)))

/-- Definitional unfolding of `TauCeti.genusLogSum`. -/
theorem genusLogSum_def (k : ℕ) (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) :
    genusLogSum k Q Ω = ∑ j ∈ Finset.Icc 1 k,
      ((PowerSeries.coeff (2 * j) (PowerSeries.logOf Q) : ℚ) : ℝ) •
        ((1 / 2 : ℝ) • Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j))) := by rfl

/-- Formal truncated exponential genus form `∑_{m=0}^k (m!)⁻¹ (genusLogSum k Q Ω)^m` in
`EvenExterior (4 * k)`. -/
def genusExpForm (k : ℕ) (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) : EvenExterior (4 * k) :=
  ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) • (genusLogSum k Q Ω) ^ m

/-- Definitional unfolding of `TauCeti.genusExpForm`. -/
theorem genusExpForm_def (k : ℕ) (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) :
    genusExpForm k Q Ω =
      ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) • (genusLogSum k Q Ω) ^ m := by rfl

/-- Normalized trace of the truncated right-Clifford exponential `exp(-F(Ω))` in
`EvenExterior (4 * k)`. -/
def cliffordExpTraceForm (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) : EvenExterior (4 * k) :=
  ∑ d ∈ Finset.range (2 * k + 1),
    ((2 : ℝ) ^ (-(4 * k : ℤ)) * (d.factorial : ℝ)⁻¹) • Matrix.trace ((-cliffQuadMat Ω) ^ d)

/-- Definitional unfolding of `TauCeti.cliffordExpTraceForm`. -/
theorem cliffordExpTraceForm_def (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) :
    cliffordExpTraceForm k Ω =
      ∑ d ∈ Finset.range (2 * k + 1),
        ((2 : ℝ) ^ (-(4 * k : ℤ)) * (d.factorial : ℝ)⁻¹) •
          Matrix.trace ((-cliffQuadMat Ω) ^ d) := by rfl

private lemma exterior_ge_mul_mem {n d₁ d₂ : ℕ} {x y : ExteriorAlgebra ℝ (Fin n → ℝ)}
    (hx : x ∈ ⨆ r ≥ d₁, ⋀[ℝ]^r (Fin n → ℝ))
    (hy : y ∈ ⨆ r ≥ d₂, ⋀[ℝ]^r (Fin n → ℝ)) :
    x * y ∈ ⨆ r ≥ d₁ + d₂, ⋀[ℝ]^r (Fin n → ℝ) := by
  let T : Submodule ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)) := ⨆ r ≥ d₁ + d₂, ⋀[ℝ]^r (Fin n → ℝ)
  let Ly : Submodule ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)) :=
    { carrier := {a | a * y ∈ T}
      add_mem' := fun ha hb ↦ by change (_ + _) * y ∈ T; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change 0 * y ∈ T; simp
      smul_mem' := fun c a ha ↦ by
        change (c • a) * y ∈ T; rw [smul_mul_assoc]; exact T.smul_mem c ha }
  have hle₁ : (⨆ r ≥ d₁, ⋀[ℝ]^r (Fin n → ℝ)) ≤ Ly :=
    iSup_le fun r₁ ↦ iSup_le fun hr₁ a ha ↦ by
      let Ra : Submodule ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)) :=
        { carrier := {b | a * b ∈ T}
          add_mem' := fun hb₁ hb₂ ↦ by change a * (_ + _) ∈ T; rw [mul_add]; exact add_mem hb₁ hb₂
          zero_mem' := by change a * 0 ∈ T; simp
          smul_mem' := fun c b hb ↦ by
            change a * (c • b) ∈ T; rw [mul_smul_comm]; exact T.smul_mem c hb }
      have hle₂ : (⨆ r ≥ d₂, ⋀[ℝ]^r (Fin n → ℝ)) ≤ Ra :=
        iSup_le fun r₂ ↦ iSup_le fun hr₂ b hb ↦
          Submodule.mem_iSup_of_mem (r₁ + r₂)
            (Submodule.mem_iSup_of_mem (Nat.add_le_add hr₁ hr₂)
              (SetLike.GradedMul.mul_mem ha hb))
      exact hle₂ hy
  exact hle₁ hx

private lemma exterior_ge_eq_zero {n d : ℕ} (hd : n < d) {x : ExteriorAlgebra ℝ (Fin n → ℝ)}
    (hx : x ∈ ⨆ r ≥ d, ⋀[ℝ]^r (Fin n → ℝ)) : x = 0 := by
  have hle : (⨆ r ≥ d, ⋀[ℝ]^r (Fin n → ℝ)) ≤ ⊥ :=
    iSup_le fun r ↦ iSup_le fun hr y hy ↦
      (Submodule.mem_bot ℝ).mpr (eq_zero_of_mem_exteriorPower_gt (lt_of_lt_of_le hd hr) hy)
  exact (Submodule.mem_bot ℝ).mp (hle hx)

private lemma genusLogSum_mem_ge_four (k : ℕ) (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    (genusLogSum k Q Ω : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈
      ⨆ r ≥ 4, ⋀[ℝ]^r (Fin (4 * k) → ℝ) := by
  rw [genusLogSum_def]
  change (EvenExterior (4 * k)).val _ ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  have htr : ((Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j)) : EvenExterior (4 * k)) :
      ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^(2 * (2 * j)) (Fin (4 * k) → ℝ) :=
    trace_matrix_pow_mem_exteriorPower ((1 / 2 : ℝ) • Ω)
      (fun p q ↦ Submodule.smul_mem _ _ (hdeg p q)) (2 * j)
  exact Submodule.mem_iSup_of_mem (2 * (2 * j)) (Submodule.mem_iSup_of_mem (by omega) htr)

private lemma genusLogSum_pow_succ_eq_zero (k : ℕ) (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    (genusLogSum k Q Ω) ^ (k + 1) = 0 := by
  have hpow : ∀ m : ℕ, (((genusLogSum k Q Ω) ^ m : EvenExterior (4 * k)) :
      ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⨆ r ≥ 4 * m, ⋀[ℝ]^r (Fin (4 * k) → ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, mul_zero]
      exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem le_rfl SetLike.GradedOne.one_mem)
    | succ m ih =>
      rw [pow_succ, Subalgebra.coe_mul]
      simpa [mul_add] using exterior_ge_mul_mem ih (genusLogSum_mem_ge_four k Q Ω hdeg)
  apply Subtype.ext
  exact exterior_ge_eq_zero (by omega : 4 * k < 4 * (k + 1)) (hpow (k + 1))

private lemma coshLogSeries_coeff_mem_exteriorPower (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (n : ℕ) :
    ((PowerSeries.coeff n (coshLogSeries Ω) : EvenExterior (4 * k)) :
      ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^(2 * n) (Fin (4 * k) → ℝ) := by
  rw [coshLogSeries_def, coeff_mk, Subalgebra.coe_smul, Subalgebra.coe_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (trace_matrix_pow_mem_exteriorPower ((1 / 2 : ℝ) • Ω)
      (fun p q ↦ Submodule.smul_mem _ _ (hdeg p q)) n))

private lemma coshLogSeries_pow_coeff_mem_exteriorPower (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (m n : ℕ) :
    ((PowerSeries.coeff n ((coshLogSeries Ω) ^ m) : EvenExterior (4 * k)) :
      ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^(2 * n) (Fin (4 * k) → ℝ) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs with hn
    · subst hn; simp
    · exact Submodule.zero_mem _
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    change (EvenExterior (4 * k)).val _ ∈ _
    rw [map_sum]
    refine Submodule.sum_mem _ fun pq hpq ↦ ?_
    have hsum : pq.1 + pq.2 = n := Finset.mem_antidiagonal.mp hpq
    rw [map_mul, show 2 * n = 2 * pq.1 + 2 * pq.2 by omega]
    exact SetLike.GradedMul.mul_mem (ih pq.1) (coshLogSeries_coeff_mem_exteriorPower k Ω hdeg pq.2)

private lemma coshLogSeries_coeff_odd_eq_zero (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) {n : ℕ} (hn : Odd n) :
    PowerSeries.coeff n (coshLogSeries Ω) = 0 := by
  rw [coshLogSeries_def, coeff_mk,
    coeff_logOf_of_even_of_odd (constantCoeff_coshSeries ℚ) (rescale_neg_one_coshSeries ℚ) hn]
  simp only [Rat.cast_zero, zero_smul]

private lemma coshLogSeries_pow_coeff_eq_zero_of_lt (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (m n : ℕ) (hn : n < 2 * m) :
    PowerSeries.coeff n ((coshLogSeries Ω) ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hsum : pq.1 + pq.2 = n := Finset.mem_antidiagonal.mp hpq
    by_cases h2 : pq.2 < 2
    · have h01 : pq.2 = 0 ∨ pq.2 = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0, coeff_zero_eq_constantCoeff_apply, constantCoeff_coshLogSeries, mul_zero]
      · rw [h1, coshLogSeries_coeff_odd_eq_zero k Ω odd_one, mul_zero]
    · rw [ih pq.1 (by omega), zero_mul]

private lemma sum_range_coeff_coshLogSeries_pow (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (r : ℕ) :
    ∑ d ∈ Finset.range (2 * k + 1), PowerSeries.coeff d ((coshLogSeries Ω) ^ r) =
      (∑ d ∈ Finset.range (2 * k + 1), PowerSeries.coeff d (coshLogSeries Ω)) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, Finset.sum_eq_single 0]
    · simp
    · intro d _ hd0; simp [coeff_one, hd0]
    · simp
  | succ r ih =>
    rw [pow_succ, pow_succ, ← ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [show (∑ d ∈ Finset.range (2 * k + 1),
        PowerSeries.coeff d ((coshLogSeries Ω) ^ r * coshLogSeries Ω)) =
        ∑ d ∈ Finset.range (2 * k + 1), ∑ pq ∈ Finset.antidiagonal d,
          PowerSeries.coeff pq.1 ((coshLogSeries Ω) ^ r) *
            PowerSeries.coeff pq.2 (coshLogSeries Ω) from
      Finset.sum_congr rfl fun d _ ↦ PowerSeries.coeff_mul d _ _]
    symm
    rw [← Finset.sum_product']
    let P_set := Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1)
    have hsplit := Finset.sum_filter_add_sum_filter_not P_set
      (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 < 2 * k + 1)
      (fun pq ↦ PowerSeries.coeff pq.1 ((coshLogSeries Ω) ^ r) *
        PowerSeries.coeff pq.2 (coshLogSeries Ω))
    rw [← hsplit]
    have hzero_hi : ∑ pq ∈ P_set.filter (fun pq : ℕ × ℕ ↦ ¬(pq.1 + pq.2 < 2 * k + 1)),
        PowerSeries.coeff pq.1 ((coshLogSeries Ω) ^ r) *
          PowerSeries.coeff pq.2 (coshLogSeries Ω) = 0 := by
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hgt : 2 * k < pq.1 + pq.2 := by
        have := (Finset.mem_filter.mp hpq).2; omega
      apply Subtype.ext
      rw [Subalgebra.coe_mul]
      have hmem := SetLike.GradedMul.mul_mem
        (coshLogSeries_pow_coeff_mem_exteriorPower k Ω hdeg r pq.1)
        (coshLogSeries_coeff_mem_exteriorPower k Ω hdeg pq.2)
      exact eq_zero_of_mem_exteriorPower_gt (by omega : 4 * k < 2 * pq.1 + 2 * pq.2) hmem
    rw [hzero_hi, add_zero, Finset.sum_sigma']
    refine Finset.sum_bij (fun pq _ ↦ ⟨pq.1 + pq.2, pq⟩)
      (fun pq hpq ↦ Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hpq).2,
        Finset.mem_antidiagonal.mpr rfl⟩)
      (fun pq₁ _ pq₂ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      (fun s hs ↦ by
        refine ⟨s.2, ?_, ?_⟩
        · have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp hs).1
          have h2 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · ext
          · exact Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).2
          · rfl)
      (fun _ _ ↦ rfl)

/-- **Clifford exponential trace = `cosh`-genus form** in `EvenExterior (4 * k)`. -/
theorem cliffordExpTraceForm_eq_genusExpForm (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    cliffordExpTraceForm k Ω = genusExpForm k (coshSeries ℚ) Ω := by
  rw [cliffordExpTraceForm_def, genusExpForm_def]
  have hterm : ∀ d ∈ Finset.range (2 * k + 1),
      ((2 : ℝ) ^ (-(4 * k : ℤ)) * (d.factorial : ℝ)⁻¹) • Matrix.trace ((-cliffQuadMat Ω) ^ d) =
        PowerSeries.coeff d ((PowerSeries.exp (EvenExterior (4 * k))).subst (coshLogSeries Ω)) := by
    intro d _
    have h4k : 4 * k = 2 * (2 * k) := by omega
    have htr := trace_neg_cliffQuadMat_pow_eq_coeff_exp (r := 2 * k)
      (Ω.reindex (finCongr h4k) (finCongr h4k))
      (by
        apply Matrix.ext
        intro i j
        have h := congrArg (fun M : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)) ↦
          M ((finCongr h4k).symm i) ((finCongr h4k).symm j)) hskew
        simpa only [Matrix.reindex_apply, Matrix.transpose_apply, Matrix.neg_apply,
          Matrix.submatrix_apply] using h) d
    have hcast_eq :
        ((2 : ℝ) ^ (-(4 * k : ℤ)) * (d.factorial : ℝ)⁻¹) • Matrix.trace ((-cliffQuadMat Ω) ^ d) =
        ((2 : ℝ) ^ (-(2 * ((2 * k : ℕ) : ℤ))) * (d.factorial : ℝ)⁻¹) •
          Matrix.trace ((-cliffQuadMat (Ω.reindex (finCongr h4k) (finCongr h4k))) ^ d) := by
      congr 1
      · congr 2; push_cast; ring
      · have hzero_cast : ∀ (n m : ℕ) (h : n = m)
            (M : Matrix (Fin n) (Fin n) (EvenExterior (4 * k))),
            Matrix.trace ((-cliffQuadMat M) ^ d) =
              Matrix.trace ((-cliffQuadMat (M.reindex (finCongr h) (finCongr h))) ^ d) := by
          intro n m h M; subst h; simp
        exact hzero_cast (4 * k) (2 * (2 * k)) h4k Ω
    have hser_eq : coshLogSeries (Ω.reindex (finCongr h4k) (finCongr h4k)) = coshLogSeries Ω := by
      have hzero_cast : ∀ (n m : ℕ) (h : n = m)
          (M : Matrix (Fin n) (Fin n) (EvenExterior (4 * k))),
          coshLogSeries (M.reindex (finCongr h) (finCongr h)) = coshLogSeries M := by
        intro n m h M; subst h; simp
      exact hzero_cast (4 * k) (2 * (2 * k)) h4k Ω
    rw [hcast_eq, htr, hser_eq]
  rw [Finset.sum_congr rfl hterm]
  have hsub : HasSubst (coshLogSeries Ω) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_coshLogSeries Ω)
  have hcoeff_subst : ∀ d ∈ Finset.range (2 * k + 1),
      PowerSeries.coeff d ((PowerSeries.exp (EvenExterior (4 * k))).subst (coshLogSeries Ω)) =
        ∑ m ∈ Finset.range (k + 1),
          ((m.factorial : ℝ)⁻¹) • PowerSeries.coeff d ((coshLogSeries Ω) ^ m) := by
    intro d hd
    have hdle : d ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [PowerSeries.coeff_subst' hsub,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.coeff_exp, Algebra.smul_def, Algebra.smul_def]
      congr 1
      apply Subtype.ext
      simp [coe_evenExterior_algebraMap_rat]
    · intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hlt : d < 2 * m := by omega
      exact hm (by rw [coshLogSeries_pow_coeff_eq_zero_of_lt k Ω m d hlt, smul_zero])
  rw [Finset.sum_congr rfl hcoeff_subst, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.smul_sum, sum_range_coeff_coshLogSeries_pow k Ω hdeg m]
  congr 1
  rw [genusLogSum_def]
  have hsum_even : ∑ d ∈ Finset.range (2 * k + 1), PowerSeries.coeff d (coshLogSeries Ω) =
      ∑ j ∈ Finset.Icc 1 k, PowerSeries.coeff (2 * j) (coshLogSeries Ω) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k + 1))
      (fun d ↦ Even d ∧ 1 ≤ d)]
    have hrest : ∑ d ∈ (Finset.range (2 * k + 1)).filter (fun d ↦ ¬(Even d ∧ 1 ≤ d)),
        PowerSeries.coeff d (coshLogSeries Ω) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hcond := (Finset.mem_filter.mp hd).2
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_coshLogSeries]
      · exact coshLogSeries_coeff_odd_eq_zero k Ω
          (Nat.not_even_iff_odd.mp fun hev ↦ hcond ⟨hev, hdpos⟩)
    rw [hrest, add_zero]
    refine (Finset.sum_bij (fun j _ ↦ 2 * j)
      (fun j hj ↦ by
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩, by omega⟩)
      (fun j₁ _ j₂ _ h ↦ by omega)
      (fun d hd ↦ by
        have hmem := Finset.mem_filter.mp hd
        have hlt := Finset.mem_range.mp hmem.1
        obtain ⟨j, rfl⟩ := hmem.2.1
        have h1 := hmem.2.2
        exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum_even]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coshLogSeries_def, coeff_mk]

/-- **Product identity in `EvenExterior (4 * k)`**:
`genusExpForm k (rescale 2 Â) Ω * cliffordExpTraceForm k Ω = genusExpForm k L Ω`. -/
theorem mehlerDet_mul_cliffordExpTraceForm (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    genusExpForm k (PowerSeries.rescale 2 (aHatSeries ℚ)) Ω * cliffordExpTraceForm k Ω =
      genusExpForm k (hirzebruchLSeries ℚ) Ω := by
  rw [cliffordExpTraceForm_eq_genusExpForm k Ω hskew hdeg]
  have hexp_eq : ∀ Q : PowerSeries ℚ,
      genusExpForm k Q Ω = IsNilpotent.exp (genusLogSum k Q Ω) := by
    intro Q
    rw [IsNilpotent.exp_eq_sum (genusLogSum_pow_succ_eq_zero k Q Ω hdeg), genusExpForm_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    congr 1
    apply Subtype.ext
    simp [coe_evenExterior_algebraMap_rat]
  rw [hexp_eq, hexp_eq, hexp_eq, ← IsNilpotent.exp_add_of_commute (Commute.all _ _)
    ⟨k + 1, genusLogSum_pow_succ_eq_zero k _ Ω hdeg⟩
    ⟨k + 1, genusLogSum_pow_succ_eq_zero k _ Ω hdeg⟩]
  congr 1
  simp only [genusLogSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [logOf_hirzebruchLSeries ℚ, map_add, Rat.cast_add, add_smul]

/-- **Top-degree Getzler–Mehler–Hirzebruch identity**: rescaling the product of the Mehler
determinant form `genusExpForm k (rescale 2 Â) Ω` and the right-Clifford exponential trace
`cliffordExpTraceForm k Ω` by `(-1)^k / π^{2k}` yields `topExteriorCoeff (4 * k)` of
`chernWeilGenusForm k (hirzebruchLSeries ℚ) Ω`. -/
theorem topExteriorCoeff_mehler_mul_clifford_eq_hirzebruchL (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    ((-1 : ℝ) ^ k / Real.pi ^ (2 * k)) *
      topExteriorCoeff (4 * k)
        (((genusExpForm k (PowerSeries.rescale 2 (aHatSeries ℚ)) Ω *
          cliffordExpTraceForm k Ω : EvenExterior (4 * k)) :
          ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) =
      topExteriorCoeff (4 * k)
        (chernWeilGenusForm k (hirzebruchLSeries ℚ)
          (Ω.map (EvenExterior (4 * k)).val)) := by
  rw [mehlerDet_mul_cliffordExpTraceForm k Ω hskew hdeg]
  let f := (EvenExterior (4 * k)).val
  let A : ℕ → ExteriorAlgebra ℝ (Fin (4 * k) → ℝ) := fun j ↦
    ((PowerSeries.coeff (2 * j) (PowerSeries.logOf (hirzebruchLSeries ℚ)) : ℚ) : ℝ) •
      ((1 / 2 : ℝ) • f (Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j))))
  have hA_deg : ∀ j ∈ Finset.Icc 1 k, A j ∈ ⋀[ℝ]^(4 * j) (Fin (4 * k) → ℝ) := by
    intro j _
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    have htr := trace_matrix_pow_mem_exteriorPower ((1 / 2 : ℝ) • Ω)
      (fun p q ↦ Submodule.smul_mem _ _ (hdeg p q)) (2 * j)
    simpa [f, show 2 * (2 * j) = 4 * j by omega] using htr
  have hcoe_exp : ((genusExpForm k (hirzebruchLSeries ℚ) Ω : EvenExterior (4 * k)) :
      ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) =
      ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) •
        (∑ j ∈ Finset.Icc 1 k, A j) ^ m := by
    change f (genusExpForm k (hirzebruchLSeries ℚ) Ω) = _
    rw [genusExpForm_def, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_pow, genusLogSum_def, map_sum]
    congr 2
  have hscale := topExteriorCoeff_exp_scale_homogeneous k (-1 / Real.pi ^ 2) A hA_deg
  have hs_pow : (-1 / Real.pi ^ 2) ^ k = (-1 : ℝ) ^ k / Real.pi ^ (2 * k) := by
    rw [div_pow, ← pow_mul]
  rw [hcoe_exp, ← hs_pow, ← hscale]
  congr 1
  rw [chernWeilGenusForm_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htr_map : f (Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j))) =
      ((1 / 2 : ℝ) ^ (2 * j)) • Matrix.trace ((Ω.map f) ^ (2 * j)) := by
    rw [matrix_smul_pow, Matrix.trace_smul, map_smul]
    congr 1
    have hpow : (Ω ^ (2 * j)).map f = (Ω.map f) ^ (2 * j) := by
      have hgen : ∀ r : ℕ, (Ω ^ r).map f = (Ω.map f) ^ r := by
        intro r
        induction r with
        | zero => simp [Matrix.map_one]
        | succ r ih => rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul (f := f.toRingHom)
      exact hgen (2 * j)
    rw [← hpow, Matrix.trace, Matrix.trace, map_sum]
    rfl
  dsimp only [A]
  rw [htr_map, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [div_pow, ← pow_mul, mul_pow, one_div_pow]
  field_simp [Real.pi_ne_zero]

end PolynomialLiftingAndLGenus

end TauCeti
