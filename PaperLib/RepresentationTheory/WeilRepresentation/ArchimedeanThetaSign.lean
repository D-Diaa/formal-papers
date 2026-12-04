/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Archimedean Theta-Lift Sign Dichotomy and Harish-Chandra Parameters

This module develops the archimedean sign dichotomy and explicit Harish-Chandra parameter
correspondence for local theta lifts on real unitary dual pairs $(U(p, q), U(r, s))$ following
A. Paul (1998, 2000) and M. Harris, S. S. Kudla, and W. J. Sweet (1997):

1. Unitary splitting characters $\chi_k(z) = (z / \|z\|)^k$ for $z \neq 0$ and parity $k \equiv n
   \pmod{2}$.
2. Doubled discrete-series Harish-Chandra parameters, odd shifted coordinates, Tate phase factors,
   and central root numbers $\varepsilon(1/2, \pi_\lambda \times \chi_k, \psi_{\mathbb{R}})$.
3. Witt-tower parity signs modulo $4$, target signature $(r_k, s_k) = (p_+ + q_-, p_- + q_+)$,
   Paul--HKS sign matching, and opposite-tower rank jump $n + 2$.
4. Explicit equal-rank and almost-equal-rank ($m = n + 1$) Harish-Chandra lifts, discrete-series
   and wall limit regularity, and multiset/sorted-list infinitesimal character preservation.
5. Higher-rank ground producers on $U(2, 2)$ and $U(3, 2)$ and three sharpness counterexamples.
-/

namespace RepresentationTheory.WeilRepresentation.ArchimedeanThetaSign

open scoped BigOperators

/-! ### 1. Archimedean Unitary Splitting Character and Weight Parity -/

section SplittingCharacter

/-- The archimedean unitary splitting character $\chi_k(z) = (z / \|z\|)^k$ on $\mathbb{C}$. -/
noncomputable def splittingChar (k : ℤ) (z : ℂ) : ℂ :=
  (z / (‖z‖ : ℂ)) ^ k

/-- Evaluating the unitary splitting character at $z = 1$ gives $1$ for every weight $k$. -/
@[scoped simp]
theorem splittingChar_one (k : ℤ) : splittingChar k 1 = 1 := by
  simp [splittingChar]

private theorem norm_unitPhase {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.mpr hz)

private theorem unitPhase_ne_zero {z : ℂ} (hz : z ≠ 0) : z / (‖z‖ : ℂ) ≠ 0 := by
  intro hzero
  have hnorm : ‖z / (‖z‖ : ℂ)‖ = 1 := norm_unitPhase hz
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

private theorem star_unitPhase {z : ℂ} (hz : z ≠ 0) :
    star (z / (‖z‖ : ℂ)) = (z / (‖z‖ : ℂ))⁻¹ := by
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  apply eq_inv_of_mul_eq_one_left
  have hstar : star (z / (‖z‖ : ℂ)) = (starRingEnd ℂ) z / (‖z‖ : ℂ) := by
    rw [← starRingEnd_apply, map_div₀, Complex.conj_ofReal]
  rw [hstar, div_mul_div_comm, Complex.conj_mul', ← sq]
  exact div_self (pow_ne_zero 2 hnz)

/-- For every $k \in \mathbb{Z}$ and nonzero $z \in \mathbb{C}$, $\chi_k(z)$ has unit norm. -/
theorem norm_splittingChar (k : ℤ) {z : ℂ} (hz : z ≠ 0) : ‖splittingChar k z‖ = 1 := by
  rw [splittingChar, norm_zpow, norm_unitPhase hz, one_zpow]

/-- For every $k \in \mathbb{Z}$ and nonzero $z \in \mathbb{C}$, $\chi_k(z)$ is nonzero. -/
theorem splittingChar_ne_zero (k : ℤ) {z : ℂ} (hz : z ≠ 0) : splittingChar k z ≠ 0 := by
  intro hzero
  have hnorm : ‖splittingChar k z‖ = 1 := norm_splittingChar k hz
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Multiplicativity of $\chi_k$ on $\mathbb{C}^\times$ for nonzero arguments $z, w$. -/
theorem splittingChar_mul (k : ℤ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    splittingChar k (z * w) = splittingChar k z * splittingChar k w := by
  have _ := mul_ne_zero hz hw
  have hmul : (z * w) / (‖z * w‖ : ℂ) = (z / (‖z‖ : ℂ)) * (w / (‖w‖ : ℂ)) := by
    rw [norm_mul, Complex.ofReal_mul]
    exact (div_mul_div_comm z (‖z‖ : ℂ) w (‖w‖ : ℂ)).symm
  rw [splittingChar, splittingChar, splittingChar, hmul, mul_zpow]

/-- Additivity in the splitting weight: $\chi_{k_1 + k_2}(z) = \chi_{k_1}(z) \chi_{k_2}(z)$. -/
theorem splittingChar_add (k₁ k₂ : ℤ) {z : ℂ} (hz : z ≠ 0) :
    splittingChar (k₁ + k₂) z = splittingChar k₁ z * splittingChar k₂ z := by
  rw [splittingChar, splittingChar, splittingChar]
  exact zpow_add₀ (unitPhase_ne_zero hz) k₁ k₂

/-- Weight zero yields the trivial character $\chi_0(z) = 1$ for nonzero $z \in \mathbb{C}$. -/
theorem splittingChar_zero_weight {z : ℂ} (hz : z ≠ 0) : splittingChar 0 z = 1 := by
  apply mul_left_cancel₀ (splittingChar_ne_zero 0 hz)
  rw [← splittingChar_add 0 0 hz, add_zero, mul_one]

/-- Compatibility of $\chi_k$ with inversion on $\mathbb{C}^\times$. -/
theorem splittingChar_inv (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    splittingChar k z⁻¹ = (splittingChar k z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← splittingChar_mul k (inv_ne_zero hz) hz, inv_mul_cancel₀ hz, splittingChar_one]

/-- Opposite splitting weights multiply to $1$ on $\mathbb{C}^\times$. -/
theorem splittingChar_neg_mul (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    splittingChar (-k) z * splittingChar k z = 1 := by
  rw [← splittingChar_add (-k) k hz, neg_add_cancel, splittingChar_zero_weight hz]

/-- Complex conjugation sends $\chi_k(z)$ to $\chi_{-k}(z)$ for nonzero $z \in \mathbb{C}$. -/
theorem star_splittingChar (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    star (splittingChar k z) = splittingChar (-k) z := by
  rw [splittingChar, ← starRingEnd_apply, map_zpow₀, starRingEnd_apply]
  rw [star_unitPhase hz, inv_zpow, ← zpow_neg, ← splittingChar]

/-- Restriction of $\chi_k$ to positive real numbers is identically $1$. -/
theorem splittingChar_ofReal_pos (k : ℤ) {x : ℝ} (hx : 0 < x) :
    splittingChar k (x : ℂ) = 1 := by
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  rw [splittingChar, hnorm, div_self hxne, one_zpow]

/-- Restriction of $\chi_k$ to negative real numbers equals $(-1)^k$. -/
theorem splittingChar_ofReal_neg (k : ℤ) {x : ℝ} (hx : x < 0) :
    splittingChar k (x : ℂ) = (-1 : ℂ) ^ k := by
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hx)
  have hnorm : (‖(x : ℂ)‖ : ℂ) = -(x : ℂ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx, Complex.ofReal_neg]
  rw [splittingChar, hnorm, div_neg, div_self hxne]

/-- Evaluation of $\chi_k$ at the imaginary unit $i \in \mathbb{C}^\times$ equals $i^k$. -/
theorem splittingChar_imag_unit (k : ℤ) : splittingChar k Complex.I = Complex.I ^ k := by
  rw [splittingChar, Complex.norm_I, Complex.ofReal_one, div_one]

/-- Equal-rank Kudla splitting-weight parity condition $k \equiv n \pmod{2}$ for rank $n$. -/
def HasSplittingParity (k : ℤ) (n : ℕ) : Prop := (k - (n : ℤ)) % 2 = 0

/-- Decidability of the splitting-weight parity relation $k \equiv n \pmod{2}$. -/
scoped instance instDecidableSplitParity (k : ℤ) (n : ℕ) :
    Decidable (HasSplittingParity k n) :=
  inferInstanceAs (Decidable ((k - (n : ℤ)) % 2 = 0))

/-- Equivalence between splitting parity and integer congruence $k \equiv n \pmod{2}$. -/
theorem hasSplittingParity_iff_modEq (k : ℤ) (n : ℕ) :
    HasSplittingParity k n ↔ k ≡ (n : ℤ) [ZMOD 2] := by
  rw [HasSplittingParity, Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
  omega

/-- Under equal-rank splitting parity $k \equiv n \pmod{2}$, $\chi_k(-1) = (-1)^n$. -/
theorem splittingChar_neg_one_parity {k : ℤ} {n : ℕ} (hk : HasSplittingParity k n) :
    splittingChar k (-1 : ℂ) = (-1 : ℂ) ^ n := by
  have hcast : ((-1 : ℝ) : ℂ) = (-1 : ℂ) := by norm_num
  conv_lhs => rw [← hcast]
  rw [splittingChar_ofReal_neg k (by norm_num : (-1 : ℝ) < 0)]
  obtain ⟨m, hm⟩ : 2 ∣ (k - (n : ℤ)) := Int.dvd_of_emod_eq_zero hk
  have hk_eq : k = (n : ℤ) + 2 * m := by linarith
  rw [hk_eq, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
  rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]

end SplittingCharacter

/-! ### 2. Discrete-Series Harish-Chandra Parameters and Central Root Sign -/

section DiscreteSeriesRootSign

/-- Doubled Harish-Chandra parameter for a discrete-series module of $U(p, q)$ paired with an
archimedean splitting weight $k \in \mathbb{Z}$. -/
structure ThetaParameter (p q : ℕ) where
  /-- Doubled Harish-Chandra coordinates $A_i = 2 a_i \in \mathbb{Z}$ on the $U(p)$ block. -/
  posBlock : Fin p → ℤ
  /-- Doubled Harish-Chandra coordinates $B_j = 2 b_j \in \mathbb{Z}$ on the $U(q)$ block. -/
  negBlock : Fin q → ℤ
  /-- Integer weight $k \in \mathbb{Z}$ of the unitary splitting character $\chi_k$. -/
  splitExp : ℤ

/-- Extensionality for doubled Harish-Chandra parameters on $U(p, q)$. -/
@[scoped ext]
theorem ThetaParameter.ext {p q : ℕ} {P₁ P₂ : ThetaParameter p q}
    (hpos : P₁.posBlock = P₂.posBlock) (hneg : P₁.negBlock = P₂.negBlock)
    (hexp : P₁.splitExp = P₂.splitExp) : P₁ = P₂ := by
  cases P₁
  cases P₂
  subst hpos
  subst hneg
  subst hexp
  rfl

/-- Default zero-initialized parameter instance on $U(p, q)$. -/
scoped instance instInhabitedThetaParam (p q : ℕ) : Inhabited (ThetaParameter p q) :=
  ⟨{ posBlock := fun _ ↦ 0, negBlock := fun _ ↦ 0, splitExp := 0 }⟩

/-- Decidable equality for doubled Harish-Chandra parameters on $U(p, q)$. -/
scoped instance instDecidableEqThetaParam (p q : ℕ) : DecidableEq (ThetaParameter p q) :=
  fun P₁ P₂ ↦ decidable_of_iff
    (P₁.posBlock = P₂.posBlock ∧ P₁.negBlock = P₂.negBlock ∧ P₁.splitExp = P₂.splitExp)
    ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ThetaParameter.ext h₁ h₂ h₃,
      fun h ↦ ⟨congrArg _ h, congrArg _ h, congrArg _ h⟩⟩

/-- Harish-Chandra integrality coset condition $A_i, B_j \equiv p + q - 1 \pmod{2}$. -/
def HasCosetParity {p q : ℕ} (P : ThetaParameter p q) : Prop :=
  (∀ i : Fin p, (P.posBlock i - ((p : ℤ) + (q : ℤ) - 1)) % 2 = 0) ∧
    (∀ j : Fin q, (P.negBlock j - ((p : ℤ) + (q : ℤ) - 1)) % 2 = 0)

/-- Compact Weyl-chamber strict decreasing condition $A_1 > \dots > A_p$ and $B_1 > \dots > B_q$. -/
def IsChamberOrdered {p q : ℕ} (P : ThetaParameter p q) : Prop :=
  StrictAnti P.posBlock ∧ StrictAnti P.negBlock

/-- Cross-block Harish-Chandra regularity $A_i \neq B_j$ across noncompact roots of $U(p, q)$. -/
def IsRegularCross {p q : ℕ} (P : ThetaParameter p q) : Prop :=
  ∀ (i : Fin p) (j : Fin q), P.posBlock i ≠ P.negBlock j

/-- Weak wall regularity around a central doubled coordinate $c \in \mathbb{Z}$ for limits of
discrete series. -/
def IsLimitRegularAt {p q : ℕ} (P : ThetaParameter p q) (c : ℤ) : Prop :=
  ∀ (i : Fin p) (j : Fin q), P.posBlock i = P.negBlock j → P.posBlock i = c

/-- Off-wall condition $A_i \neq k$ and $B_j \neq k$ relative to the splitting weight $k$. -/
def IsOffCentralWall {p q : ℕ} (P : ThetaParameter p q) : Prop :=
  (∀ i : Fin p, P.posBlock i ≠ P.splitExp) ∧ (∀ j : Fin q, P.negBlock j ≠ P.splitExp)

/-- Full Harish-Chandra discrete-series parameter predicate on $U(p, q)$ with $p + q \ge 1$. -/
def IsDiscreteSeriesParam {p q : ℕ} (P : ThetaParameter p q) : Prop :=
  0 < p + q ∧ HasCosetParity P ∧ IsChamberOrdered P ∧ IsRegularCross P

/-- Admissible equal-rank theta-correspondence parameter on $U(p, q)$ with $k \equiv p + q
\pmod{2}$. -/
def IsAdmissibleTheta {p q : ℕ} (P : ThetaParameter p q) : Prop :=
  IsDiscreteSeriesParam P ∧ HasSplittingParity P.splitExp (p + q)

/-- Shifted doubled compact $U(p)$-coordinate $\widetilde{A}_i = A_i - k$. -/
def shiftedPos {p q : ℕ} (P : ThetaParameter p q) (i : Fin p) : ℤ := P.posBlock i - P.splitExp

/-- Shifted doubled compact $U(q)$-coordinate $\widetilde{B}_j = B_j - k$. -/
def shiftedNeg {p q : ℕ} (P : ThetaParameter p q) (j : Fin q) : ℤ := P.negBlock j - P.splitExp

/-- Shifting by weight $k = 0$ leaves the positive block coordinates unchanged. -/
@[scoped simp]
theorem shiftedPos_zero_exp {p q : ℕ} (A : Fin p → ℤ) (B : Fin q → ℤ) (i : Fin p) :
    shiftedPos { posBlock := A, negBlock := B, splitExp := 0 } i = A i := by
  simp [shiftedPos]

/-- Every shifted $U(p)$-coordinate of an admissible equal-rank parameter is an odd integer. -/
theorem shiftedPos_odd {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P)
    (i : Fin p) : (shiftedPos P i - 1) % 2 = 0 := by
  have hcos := hP.1.2.1.1 i
  have hpar : (P.splitExp - ((p + q : ℕ) : ℤ)) % 2 = 0 := hP.2
  unfold shiftedPos
  omega

/-- Every shifted $U(q)$-coordinate of an admissible equal-rank parameter is an odd integer. -/
theorem shiftedNeg_odd {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P)
    (j : Fin q) : (shiftedNeg P j - 1) % 2 = 0 := by
  have hcos := hP.1.2.1.2 j
  have hpar : (P.splitExp - ((p + q : ℕ) : ℤ)) % 2 = 0 := hP.2
  unfold shiftedNeg
  omega

/-- Every admissible equal-rank parameter automatically lies off the central wall $k$. -/
theorem offCentralWall_of_admissible {p q : ℕ} {P : ThetaParameter p q}
    (hP : IsAdmissibleTheta P) : IsOffCentralWall P := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hodd := shiftedPos_odd hP i
    unfold shiftedPos at hodd
    omega
  · have hodd := shiftedNeg_odd hP j
    unfold shiftedNeg at hodd
    omega

private theorem perm_filter_ge_lt (l : List ℤ) (k : ℤ) :
    List.Perm (l.filter (fun x ↦ decide (k ≤ x)) ++ l.filter (fun x ↦ decide (x < k))) l := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons a as ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hge : k ≤ a
    · have hnlt : ¬ a < k := by omega
      simp only [hge, hnlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact ih.cons a
    · have hlt : a < k := by omega
      simp only [hge, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact List.Perm.trans List.perm_middle (ih.cons a)

private theorem perm_filter_split {l : List ℤ} {k : ℤ} (hne : ∀ x ∈ l, x ≠ k) :
    List.Perm (l.filter (fun x ↦ decide (k < x)) ++ l.filter (fun x ↦ decide (x < k))) l := by
  have heq : l.filter (fun x ↦ decide (k < x)) = l.filter (fun x ↦ decide (k ≤ x)) := by
    apply List.filter_congr
    intro x hx
    have hxk := hne x hx
    simp only [decide_eq_decide]
    omega
  rw [heq]
  exact perm_filter_ge_lt l k

/-- Number $p_+$ of compact $U(p)$-coordinates strictly above the splitting weight $k$. -/
def posAboveCount {p q : ℕ} (P : ThetaParameter p q) : ℕ :=
  ((List.ofFn P.posBlock).filter (fun a ↦ decide (P.splitExp < a))).length

/-- Number $p_-$ of compact $U(p)$-coordinates strictly below the splitting weight $k$. -/
def posBelowCount {p q : ℕ} (P : ThetaParameter p q) : ℕ :=
  ((List.ofFn P.posBlock).filter (fun a ↦ decide (a < P.splitExp))).length

/-- Number $q_+$ of compact $U(q)$-coordinates strictly above the splitting weight $k$. -/
def negAboveCount {p q : ℕ} (P : ThetaParameter p q) : ℕ :=
  ((List.ofFn P.negBlock).filter (fun b ↦ decide (P.splitExp < b))).length

/-- Number $q_-$ of compact $U(q)$-coordinates strictly below the splitting weight $k$. -/
def negBelowCount {p q : ℕ} (P : ThetaParameter p q) : ℕ :=
  ((List.ofFn P.negBlock).filter (fun b ↦ decide (b < P.splitExp))).length

private theorem length_above_add_below {m : ℕ} (f : Fin m → ℤ) (k : ℤ)
    (hne : ∀ i : Fin m, f i ≠ k) :
    ((List.ofFn f).filter (fun a ↦ decide (k < a))).length +
      ((List.ofFn f).filter (fun a ↦ decide (a < k))).length = m := by
  have hne_l : ∀ x ∈ List.ofFn f, x ≠ k := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hne i
  have hlen := (perm_filter_split hne_l).length_eq
  rw [List.length_append, List.length_ofFn] at hlen
  exact hlen

/-- Partition identity $p_+ + p_- = p$ for any admissible equal-rank parameter. -/
theorem posAbove_add_posBelow {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    posAboveCount P + posBelowCount P = p :=
  length_above_add_below P.posBlock P.splitExp (offCentralWall_of_admissible hP).1

/-- Partition identity $q_+ + q_- = q$ for any admissible equal-rank parameter. -/
theorem negAbove_add_negBelow {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    negAboveCount P + negBelowCount P = q :=
  length_above_add_below P.negBlock P.splitExp (offCentralWall_of_admissible hP).2

/-- Spectral chamber-inversion count $p_- + q_-$ below the splitting weight $k$. -/
def chamberInversionCount {p q : ℕ} (P : ThetaParameter p q) : ℕ :=
  posBelowCount P + negBelowCount P

/-- Archimedean local Langlands central root number
$\varepsilon(1/2, \pi_\lambda \times \chi_k, \psi_{\mathbb{R}}) = (-1)^{p_- + q_-}$. -/
def archimedeanCentralRootSign {p q : ℕ} (P : ThetaParameter p q) : ℤ :=
  (-1 : ℤ) ^ chamberInversionCount P

/-- The square of the archimedean central root number is always $1$. -/
theorem centralRootSign_sq {p q : ℕ} (P : ThetaParameter p q) :
    archimedeanCentralRootSign P ^ 2 = 1 := by
  unfold archimedeanCentralRootSign
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Dichotomy of the archimedean central root number into $\{+1, -1\}$. -/
theorem centralRootSign_dichotomy {p q : ℕ} (P : ThetaParameter p q) :
    archimedeanCentralRootSign P = 1 ∨ archimedeanCentralRootSign P = -1 := by
  unfold archimedeanCentralRootSign
  rcases Nat.even_or_odd (chamberInversionCount P) with heven | hodd
  · exact Or.inl heven.neg_one_pow
  · exact Or.inr hodd.neg_one_pow

/-- Sign contribution $\mathrm{sgn}(m) \in \{+1, -1\}$ of an odd Langlands character exponent. -/
def spectralFactorSign (m : ℤ) : ℤ := if 0 < m then 1 else -1

/-- Analytic Tate local root-number identity on $\mathbb{C}^\times$: for every odd integer $m$,
$\chi_m(i) \cdot (-i)^{|m|} = i^m (-i)^{|m|}$ equals $\mathrm{sgn}(m)$. -/
theorem tate_phase_eq_spectralSign {m : ℤ} (hodd : (m - 1) % 2 = 0) :
    splittingChar m Complex.I * (-Complex.I) ^ (m.natAbs : ℤ) = (spectralFactorSign m : ℂ) := by
  rw [splittingChar_imag_unit]
  unfold spectralFactorSign
  by_cases hpos : 0 < m
  · simp only [hpos, ↓reduceIte]
    rw [Int.natAbs_of_nonneg (le_of_lt hpos), ← mul_zpow]
    rw [show Complex.I * (-Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]]
    rw [one_zpow, Int.cast_one]
  · simp only [hpos, ↓reduceIte]
    set t : ℕ := m.natAbs
    have hm_eq : m = -(t : ℤ) := by omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, t = 2 * d + 1 := ⟨t / 2, by omega⟩
    rw [hm_eq, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, Complex.inv_I, ← mul_pow]
    rw [show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by rw [neg_mul_neg, Complex.I_mul_I]]
    rw [hd, pow_add, pow_mul]
    norm_num

private theorem prod_spectralFactorSign {m : ℕ} (f : Fin m → ℤ) (k : ℤ)
    (hne : ∀ i : Fin m, f i ≠ k) :
    (∏ i : Fin m, spectralFactorSign (f i - k)) =
      (-1 : ℤ) ^ ((List.ofFn f).filter (fun a ↦ decide (a < k))).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.filter_cons]
    rw [ih (fun j ↦ f j.succ) (fun j ↦ hne j.succ)]
    have h0 := hne 0
    unfold spectralFactorSign
    by_cases hlt : f 0 < k
    · have hn : ¬ (0 : ℤ) < f 0 - k := by omega
      simp only [hn, hlt, decide_true, ↓reduceIte, List.length_cons, pow_succ]
      ring
    · have hp : (0 : ℤ) < f 0 - k := by omega
      simp only [hp, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]

/-- Product decomposition of the central root number into individual spectral factor signs. -/
theorem centralRootSign_eq_prod {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    archimedeanCentralRootSign P =
      (∏ i : Fin p, spectralFactorSign (shiftedPos P i)) *
        (∏ j : Fin q, spectralFactorSign (shiftedNeg P j)) := by
  have hoff := offCentralWall_of_admissible hP
  unfold shiftedPos shiftedNeg
  rw [prod_spectralFactorSign P.posBlock P.splitExp hoff.1]
  rw [prod_spectralFactorSign P.negBlock P.splitExp hoff.2, ← pow_add]
  rfl

end DiscreteSeriesRootSign

/-! ### 3. Witt-Tower Signature Parity and Paul--Harris--Kudla--Sweet Sign Dichotomy -/

section WittSignDichotomy

/-- Equal-rank dual pairs $p + q = r + s$ satisfy $2 \mid ((r - s) - (p - q))$. -/
theorem even_sigDiff_of_eq_rank {p q r s : ℕ} (hrank : p + q = r + s) :
    2 ∣ (((r : ℤ) - (s : ℤ)) - ((p : ℤ) - (q : ℤ))) := by
  rw [Int.dvd_iff_emod_eq_zero]
  omega

/-- Witt-tower signature parity sign $(-1)^{|((r - s) - (p - q)) / 2|} \in \{+1, -1\}$. -/
def wittParitySign (p q r s : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((((r : ℤ) - (s : ℤ)) - ((p : ℤ) - (q : ℤ))) / 2).natAbs

/-- Reflexivity of the Witt-tower signature parity sign on $(p, q)$. -/
@[scoped simp]
theorem wittParitySign_refl (p q : ℕ) : wittParitySign p q p q = 1 := by
  simp [wittParitySign]

/-- Stepping along a Witt tower by $t$ hyperbolic planes $U(1, 1)^t$ preserves parity sign. -/
@[scoped simp]
theorem wittParitySign_witt_step (p q r s t : ℕ) :
    wittParitySign p q (r + t) (s + t) = wittParitySign p q r s := by
  unfold wittParitySign
  have heq : ((r + t : ℕ) : ℤ) - ((s + t : ℕ) : ℤ) = (r : ℤ) - (s : ℤ) := by
    push_cast
    ring
  rw [heq]

/-- Characterization of $+1$ Witt-tower parity sign via $r - s \equiv p - q \pmod{4}$ under
$2 \mid ((r - s) - (p - q))$. -/
theorem wittParitySign_eq_one_iff {p q r s : ℕ}
    (heven : 2 ∣ (((r : ℤ) - (s : ℤ)) - ((p : ℤ) - (q : ℤ)))) :
    wittParitySign p q r s = 1 ↔ (r : ℤ) - (s : ℤ) ≡ (p : ℤ) - (q : ℤ) [ZMOD 4] := by
  unfold wittParitySign
  rw [neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)]
  rw [Nat.even_iff, Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
  obtain ⟨m, hm⟩ := heven
  rw [hm, Int.mul_ediv_cancel_left m (by norm_num : (2 : ℤ) ≠ 0)]
  have hsub : ((p : ℤ) - (q : ℤ)) - ((r : ℤ) - (s : ℤ)) = -(2 * m) := by linarith
  rw [hsub]
  omega

/-- Characterization of $-1$ Witt-tower parity sign via $r - s \equiv p - q + 2 \pmod{4}$ under
$2 \mid ((r - s) - (p - q))$. -/
theorem wittParitySign_eq_neg_one_iff {p q r s : ℕ}
    (heven : 2 ∣ (((r : ℤ) - (s : ℤ)) - ((p : ℤ) - (q : ℤ)))) :
    wittParitySign p q r s = -1 ↔ (r : ℤ) - (s : ℤ) ≡ (p : ℤ) - (q : ℤ) + 2 [ZMOD 4] := by
  unfold wittParitySign
  rw [neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℤ) ≠ 1)]
  rw [Nat.odd_iff, Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
  obtain ⟨m, hm⟩ := heven
  rw [hm, Int.mul_ediv_cancel_left m (by norm_num : (2 : ℤ) ≠ 0)]
  have hsub : ((p : ℤ) - (q : ℤ) + 2) - ((r : ℤ) - (s : ℤ)) = 2 - 2 * m := by linarith
  rw [hsub]
  omega

/-- Dichotomy of the Witt-tower parity sign into $\{+1, -1\}$ under the evenness guard. -/
theorem wittParitySign_dichotomy {p q r s : ℕ}
    (heven : 2 ∣ (((r : ℤ) - (s : ℤ)) - ((p : ℤ) - (q : ℤ)))) :
    wittParitySign p q r s = 1 ∨ wittParitySign p q r s = -1 := by
  obtain ⟨m, hm⟩ := heven
  by_cases hmod : m % 2 = 0
  · left
    rw [wittParitySign_eq_one_iff ⟨m, hm⟩, Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
    omega
  · right
    rw [wittParitySign_eq_neg_one_iff ⟨m, hm⟩, Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
    omega

/-- Square-one property of the Witt-tower parity sign under the evenness guard. -/
theorem wittParitySign_sq {p q r s : ℕ}
    (heven : 2 ∣ (((r : ℤ) - (s : ℤ)) - ((p : ℤ) - (q : ℤ)))) :
    wittParitySign p q r s ^ 2 = 1 := by
  rcases wittParitySign_dichotomy heven with hpos | hneg
  · rw [hpos]
    norm_num
  · rw [hneg]
    norm_num

/-- Positive signature component $r_k = p_+ + q_-$ of the equal-rank $\chi_k$-theta lift of $P$. -/
def liftPosRank {p q : ℕ} (P : ThetaParameter p q) : ℕ := posAboveCount P + negBelowCount P

/-- Negative signature component $s_k = p_- + q_+$ of the equal-rank $\chi_k$-theta lift of $P$. -/
def liftNegRank {p q : ℕ} (P : ThetaParameter p q) : ℕ := posBelowCount P + negAboveCount P

/-- Equal-rank conservation $r_k + s_k = p + q$ for any admissible theta parameter $P$. -/
theorem liftRank_sum_eq {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    liftPosRank P + liftNegRank P = p + q := by
  unfold liftPosRank liftNegRank
  have hp := posAbove_add_posBelow hP
  have hq := negAbove_add_negBelow hP
  omega

/-- Exact formula $(r_k - s_k) - (p - q) = 2 (q_- - p_-)$ for the theta-lift signature shift. -/
theorem liftSigDiff_sub_eq {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    ((liftPosRank P : ℤ) - (liftNegRank P : ℤ)) - ((p : ℤ) - (q : ℤ)) =
      2 * ((negBelowCount P : ℤ) - (posBelowCount P : ℤ)) := by
  unfold liftPosRank liftNegRank
  have hp := posAbove_add_posBelow hP
  have hq := negAbove_add_negBelow hP
  omega

/-- **Paul--Harris--Kudla--Sweet Archimedean Theta Sign Dichotomy** (Paul 1998, Prop. 6.3,
Harris--Kudla--Sweet 1997, Appendix): the Witt-tower signature parity sign of $(r_k, s_k)$ equals
$\varepsilon(1/2, \pi_\lambda \times \chi_k, \psi_{\mathbb{R}})$. -/
theorem paul_sign_dichotomy {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    wittParitySign p q (liftPosRank P) (liftNegRank P) = archimedeanCentralRootSign P := by
  unfold wittParitySign archimedeanCentralRootSign chamberInversionCount
  rw [liftSigDiff_sub_eq hP, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  rcases Nat.even_or_odd (posBelowCount P + negBelowCount P) with heven | hodd
  · have heven_abs : Even (((negBelowCount P : ℤ) - (posBelowCount P : ℤ)).natAbs) := by
      rw [Nat.even_iff] at heven ⊢
      omega
    rw [heven_abs.neg_one_pow, heven.neg_one_pow]
  · have hodd_abs : Odd (((negBelowCount P : ℤ) - (posBelowCount P : ℤ)).natAbs) := by
      rw [Nat.odd_iff] at hodd ⊢
      omega
    rw [hodd_abs.neg_one_pow, hodd.neg_one_pow]

/-- Congruence form of the Paul--HKS dichotomy when the central root sign is $+1$. -/
theorem paul_mod_four_pos {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    archimedeanCentralRootSign P = 1 ↔
      (liftPosRank P : ℤ) - (liftNegRank P : ℤ) ≡ (p : ℤ) - (q : ℤ) [ZMOD 4] := by
  rw [← paul_sign_dichotomy hP]
  exact wittParitySign_eq_one_iff (even_sigDiff_of_eq_rank (liftRank_sum_eq hP).symm)

/-- Congruence form of the Paul--HKS dichotomy when the central root sign is $-1$. -/
theorem paul_mod_four_neg {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    archimedeanCentralRootSign P = -1 ↔
      (liftPosRank P : ℤ) - (liftNegRank P : ℤ) ≡ (p : ℤ) - (q : ℤ) + 2 [ZMOD 4] := by
  rw [← paul_sign_dichotomy hP]
  exact wittParitySign_eq_neg_one_iff (even_sigDiff_of_eq_rank (liftRank_sum_eq hP).symm)

/-- Compatibility predicate for an equal-rank target signature $(r, s)$ matching the central root
sign of $P$. -/
def IsCompatibleEqualLift {p q : ℕ} (P : ThetaParameter p q) (r s : ℕ) : Prop :=
  p + q = r + s ∧ wittParitySign p q r s = archimedeanCentralRootSign P

/-- Next-step Witt-tower persistence via $U(1, 1)$: $(r_k + 1, s_k + 1)$ has total rank
$p + q + 2$ and preserves the Witt parity sign equal to the central root number of $P$. -/
theorem witt_step_liftRank {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    (liftPosRank P + 1) + (liftNegRank P + 1) = p + q + 2 ∧
      wittParitySign p q (liftPosRank P + 1) (liftNegRank P + 1) =
        archimedeanCentralRootSign P := by
  have hsum := liftRank_sum_eq hP
  refine ⟨by omega, ?_⟩
  rw [wittParitySign_witt_step, paul_sign_dichotomy hP]

private theorem neg_one_pow_natAbs_succ (m : ℤ) :
    (-1 : ℤ) ^ (m + 1).natAbs = -((-1 : ℤ) ^ m.natAbs) := by
  rcases Nat.even_or_odd m.natAbs with heven | hodd
  · have hodd_next : Odd (m + 1).natAbs := by
      rw [Nat.even_iff] at heven
      rw [Nat.odd_iff]
      omega
    rw [hodd_next.neg_one_pow, heven.neg_one_pow]
  · have heven_next : Even (m + 1).natAbs := by
      rw [Nat.odd_iff] at hodd
      rw [Nat.even_iff]
      omega
    rw [heven_next.neg_one_pow, hodd.neg_one_pow]
    ring

/-- Opposite Witt-class first-occurrence jump: $(r_k + 2, s_k)$ has rank $p + q + 2$ and realizes
the opposite Witt parity sign $-\varepsilon(1/2, \pi_\lambda \times \chi_k, \psi_{\mathbb{R}})$. -/
theorem opp_tower_rank_plus_two {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    (liftPosRank P + 2) + liftNegRank P = p + q + 2 ∧
      wittParitySign p q (liftPosRank P + 2) (liftNegRank P) =
        -archimedeanCentralRootSign P := by
  have hsum := liftRank_sum_eq hP
  refine ⟨by omega, ?_⟩
  rw [← paul_sign_dichotomy hP]
  unfold wittParitySign
  set m : ℤ := (negBelowCount P : ℤ) - (posBelowCount P : ℤ)
  have hdiff : (((liftPosRank P + 2 : ℕ) : ℤ) - (liftNegRank P : ℤ)) - ((p : ℤ) - (q : ℤ)) =
      2 * (m + 1) := by
    have hbase := liftSigDiff_sub_eq hP
    push_cast
    linarith
  rw [hdiff, liftSigDiff_sub_eq hP]
  rw [Int.mul_ediv_cancel_left (m + 1) (by norm_num : (2 : ℤ) ≠ 0)]
  rw [Int.mul_ediv_cancel_left m (by norm_num : (2 : ℤ) ≠ 0)]
  exact neg_one_pow_natAbs_succ m

end WittSignDichotomy

/-! ### 4. Explicit Theta-Lift Harish-Chandra Parameters and Infinitesimal Characters -/

section ExplicitThetaLift

/-- Computable insertion sort ordering a list of integers in weakly descending order. -/
def descSort (l : List ℤ) : List ℤ :=
  List.insertionSort (fun a b ↦ b ≤ a) l

private theorem descSort_length (l : List ℤ) : (descSort l).length = l.length :=
  List.length_insertionSort (fun a b ↦ b ≤ a) l

private theorem perm_descSort (l : List ℤ) : List.Perm (descSort l) l :=
  List.perm_insertionSort (fun a b ↦ b ≤ a) l

private theorem mem_descSort {a : ℤ} {l : List ℤ} : a ∈ descSort l ↔ a ∈ l :=
  (perm_descSort l).mem_iff

private theorem pairwise_ge_descSort (l : List ℤ) : List.Pairwise (· ≥ ·) (descSort l) :=
  List.pairwise_insertionSort (fun a b : ℤ ↦ b ≤ a) l

private theorem pairwise_gt_of_ge_nodup {s : List ℤ}
    (hge : List.Pairwise (· ≥ ·) s) (hnd : s.Nodup) : List.Pairwise (· > ·) s := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at hge ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun y hy ↦ ?_, ih hge.2 hnd.2⟩
    have hxy_ge : x ≥ y := hge.1 y hy
    have hxy_ne : x ≠ y := fun heq ↦ hnd.1 (heq ▸ hy)
    omega

private theorem pairwise_gt_descSort {l : List ℤ} (hnodup : l.Nodup) :
    List.Pairwise (· > ·) (descSort l) :=
  pairwise_gt_of_ge_nodup (pairwise_ge_descSort l) ((perm_descSort l).nodup_iff.mpr hnodup)

private theorem eq_of_perm_pairwise_ge {l₁ l₂ : List ℤ}
    (hp : List.Perm l₁ l₂) (h₁ : List.Pairwise (· ≥ ·) l₁) (h₂ : List.Pairwise (· ≥ ·) l₂) :
    l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ ha hb ↦ le_antisymm hb ha) h₁ h₂

private theorem strictAnti_of_pairwise_gt {l : List ℤ} {m : ℕ}
    (hlen : l.length = m) (hgt : List.Pairwise (· > ·) l) :
    StrictAnti (fun i : Fin m ↦ l[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) := by
  intro i j hij
  rw [List.pairwise_iff_getElem] at hgt
  exact hgt i.1 j.1 (Nat.lt_of_lt_of_eq i.2 hlen.symm) (Nat.lt_of_lt_of_eq j.2 hlen.symm) hij

private theorem perm_four_rearrange (l₁ l₂ l₃ l₄ : List ℤ) :
    List.Perm ((l₁ ++ l₂) ++ (l₃ ++ l₄)) ((l₁ ++ l₄) ++ (l₃ ++ l₂)) := by
  rw [List.append_assoc l₁ l₂ (l₃ ++ l₄), ← List.append_assoc l₂ l₃ l₄]
  have hmid : List.Perm (l₂ ++ l₃ ++ l₄) (l₄ ++ (l₃ ++ l₂)) :=
    List.perm_append_comm.trans ((List.Perm.refl l₄).append List.perm_append_comm)
  rw [List.append_assoc l₁ l₄ (l₃ ++ l₂)]
  exact (List.Perm.refl l₁).append hmid

/-- Re-centered positive core $\{A_i \ge k_V\} \cup \{B_j < k_V\}$ shifted by $k_W - k_V$. -/
def almostPosCore {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) : List ℤ :=
  (((List.ofFn P.posBlock).filter (fun a ↦ decide (P.splitExp ≤ a)) ++
    (List.ofFn P.negBlock).filter (fun b ↦ decide (b < P.splitExp))).map
      (fun x ↦ x - P.splitExp + kW))

/-- Re-centered negative core $\{B_j \ge k_V\} \cup \{A_i < k_V\}$ shifted by $k_W - k_V$. -/
def almostNegCore {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) : List ℤ :=
  (((List.ofFn P.negBlock).filter (fun b ↦ decide (P.splitExp ≤ b)) ++
    (List.ofFn P.posBlock).filter (fun a ↦ decide (a < P.splitExp))).map
      (fun x ↦ x - P.splitExp + kW))

private theorem nodup_almostCores {p q : ℕ} {P : ThetaParameter p q}
    (hord : IsChamberOrdered P) (kW : ℤ) :
    (almostPosCore P kW).Nodup ∧ (almostNegCore P kW).Nodup := by
  have hinj : Function.Injective (fun x : ℤ ↦ x - P.splitExp + kW) := fun _ _ hxy ↦ by linarith
  have hA : (List.ofFn P.posBlock).Nodup := List.nodup_ofFn.mpr hord.1.injective
  have hB : (List.ofFn P.negBlock).Nodup := List.nodup_ofFn.mpr hord.2.injective
  constructor
  · unfold almostPosCore
    rw [List.nodup_map_iff hinj, List.nodup_append]
    refine ⟨hA.filter _, hB.filter _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_filter, decide_eq_true_eq] at hx hy
    omega
  · unfold almostNegCore
    rw [List.nodup_map_iff hinj, List.nodup_append]
    refine ⟨hB.filter _, hA.filter _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_filter, decide_eq_true_eq] at hx hy
    omega

private theorem disj_almostCores {p q : ℕ} {P : ThetaParameter p q}
    (hreg : IsRegularCross P) (kW : ℤ) :
    ∀ y : ℤ, y ∈ almostPosCore P kW → y ∈ almostNegCore P kW → False := by
  intro y hy₁ hy₂
  unfold almostPosCore at hy₁
  unfold almostNegCore at hy₂
  rw [List.mem_map] at hy₁ hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨x₂, hx₂, hxy⟩ := hy₂
  have heq : x₂ = x₁ := by linarith
  subst heq
  rw [List.mem_append, List.mem_filter, List.mem_filter] at hx₁ hx₂
  simp only [decide_eq_true_eq] at hx₁ hx₂
  rcases hx₁ with ⟨hA₁, _⟩ | ⟨hB₁, _⟩
  · rcases hx₂ with ⟨hB₂, _⟩ | ⟨_, _⟩
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hA₁
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hB₂
      exact hreg i j (hi.trans hj.symm)
    · omega
  · rcases hx₂ with ⟨_, _⟩ | ⟨hA₂, _⟩
    · omega
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hB₁
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hA₂
      exact hreg i j (hi.trans hj.symm)

private theorem perm_almostCores_shifted {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) :
    List.Perm ((almostPosCore P kW ++ almostNegCore P kW).map (fun y ↦ y - kW))
      (List.ofFn (shiftedPos P) ++ List.ofFn (shiftedNeg P)) := by
  have hp : List.Perm (almostPosCore P kW ++ almostNegCore P kW)
      ((List.ofFn P.posBlock ++ List.ofFn P.negBlock).map (fun x ↦ x - P.splitExp + kW)) := by
    unfold almostPosCore almostNegCore
    rw [← List.map_append]
    apply List.Perm.map
    have hmid := perm_four_rearrange
      ((List.ofFn P.posBlock).filter (fun a ↦ decide (P.splitExp ≤ a)))
      ((List.ofFn P.negBlock).filter (fun b ↦ decide (b < P.splitExp)))
      ((List.ofFn P.negBlock).filter (fun b ↦ decide (P.splitExp ≤ b)))
      ((List.ofFn P.posBlock).filter (fun a ↦ decide (a < P.splitExp)))
    exact hmid.trans ((perm_filter_ge_lt _ _).append (perm_filter_ge_lt _ _))
  have hm := hp.map (fun y ↦ y - kW)
  have hcancel : (((List.ofFn P.posBlock ++ List.ofFn P.negBlock).map
      (fun x ↦ x - P.splitExp + kW)).map (fun y ↦ y - kW)) =
      List.ofFn (shiftedPos P) ++ List.ofFn (shiftedNeg P) := by
    rw [List.map_map, List.map_append, List.map_ofFn, List.map_ofFn]
    congr 1
    · ext i
      simp [shiftedPos]
    · ext j
      simp [shiftedNeg]
  rw [hcancel] at hm
  exact hm

private theorem almostCores_coset {p q : ℕ} {P : ThetaParameter p q} {kW c : ℤ}
    (hcos : HasCosetParity P) (hshift : (P.splitExp - ((p : ℤ) + (q : ℤ) - 1) - (kW - c)) % 2 = 0)
    {y : ℤ} (hy : y ∈ almostPosCore P kW ++ almostNegCore P kW) : (y - c) % 2 = 0 := by
  have hy' : y - kW ∈ List.ofFn (shiftedPos P) ++ List.ofFn (shiftedNeg P) :=
    (perm_almostCores_shifted P kW).subset (List.mem_map_of_mem hy)
  rcases List.mem_append.mp hy' with hxA | hxB
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hxA
    have hc := hcos.1 i
    unfold shiftedPos at hi
    omega
  · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hxB
    have hc := hcos.2 j
    unfold shiftedNeg at hj
    omega

/-- Sorted list of target $U(r_k)$-block doubled coordinates
$\mathrm{sortDesc}(\{A_i : A_i > k\} \cup \{B_j : B_j < k\})$. -/
def liftPosList {p q : ℕ} (P : ThetaParameter p q) : List ℤ :=
  descSort ((List.ofFn P.posBlock).filter (fun a ↦ decide (P.splitExp < a)) ++
    (List.ofFn P.negBlock).filter (fun b ↦ decide (b < P.splitExp)))

/-- Sorted list of target $U(s_k)$-block doubled coordinates
$\mathrm{sortDesc}(\{B_j : B_j > k\} \cup \{A_i : A_i < k\})$. -/
def liftNegList {p q : ℕ} (P : ThetaParameter p q) : List ℤ :=
  descSort ((List.ofFn P.negBlock).filter (fun b ↦ decide (P.splitExp < b)) ++
    (List.ofFn P.posBlock).filter (fun a ↦ decide (a < P.splitExp)))

private theorem liftLists_eq_almostCores {p q : ℕ} {P : ThetaParameter p q}
    (hoff : IsOffCentralWall P) :
    liftPosList P = descSort (almostPosCore P P.splitExp) ∧
      liftNegList P = descSort (almostNegCore P P.splitExp) := by
  have hid : ∀ l : List ℤ, l.map (fun x ↦ x - P.splitExp + P.splitExp) = l := fun l ↦ by
    have hfn : (fun x : ℤ ↦ x - P.splitExp + P.splitExp) = id := funext fun x ↦ sub_add_cancel x _
    rw [hfn, List.map_id]
  have hfA : (List.ofFn P.posBlock).filter (fun a ↦ decide (P.splitExp < a)) =
      (List.ofFn P.posBlock).filter (fun a ↦ decide (P.splitExp ≤ a)) := by
    apply List.filter_congr
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hi := hoff.1 i
    simp only [decide_eq_decide]
    omega
  have hfB : (List.ofFn P.negBlock).filter (fun b ↦ decide (P.splitExp < b)) =
      (List.ofFn P.negBlock).filter (fun b ↦ decide (P.splitExp ≤ b)) := by
    apply List.filter_congr
    intro b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    have hj := hoff.2 j
    simp only [decide_eq_decide]
    omega
  unfold liftPosList liftNegList almostPosCore almostNegCore
  rw [hid, hid, hfA, hfB]
  exact ⟨rfl, rfl⟩

/-- Exact length identity matching the positive lifted list length with $r_k$. -/
theorem liftPosList_length {p q : ℕ} (P : ThetaParameter p q) :
    (liftPosList P).length = liftPosRank P := by
  rw [liftPosList, descSort_length, List.length_append]
  rfl

/-- Exact length identity matching the negative lifted list length with $s_k$. -/
theorem liftNegList_length {p q : ℕ} (P : ThetaParameter p q) :
    (liftNegList P).length = liftNegRank P := by
  rw [liftNegList, descSort_length, List.length_append]
  exact Nat.add_comm _ _

/-- Explicit equal-rank theta-lift Harish-Chandra parameter on $U(r_k, s_k)$ (Paul 1998,
Thm. 6.1). -/
def thetaLiftHCParam {p q : ℕ} (P : ThetaParameter p q) :
    ThetaParameter (liftPosRank P) (liftNegRank P) where
  posBlock i := (liftPosList P)[i.1]'(Nat.lt_of_lt_of_eq i.2 (liftPosList_length P).symm)
  negBlock j := (liftNegList P)[j.1]'(Nat.lt_of_lt_of_eq j.2 (liftNegList_length P).symm)
  splitExp := P.splitExp

/-- Strict compact-chamber monotonicity on both blocks of the lifted parameter. -/
theorem thetaLift_ordered {p q : ℕ} {P : ThetaParameter p q} (hord : IsChamberOrdered P)
    (hoff : IsOffCentralWall P) : IsChamberOrdered (thetaLiftHCParam P) := by
  have heq := liftLists_eq_almostCores hoff
  have hnod := nodup_almostCores hord P.splitExp
  exact ⟨strictAnti_of_pairwise_gt (liftPosList_length P) (heq.1 ▸ pairwise_gt_descSort hnod.1),
    strictAnti_of_pairwise_gt (liftNegList_length P) (heq.2 ▸ pairwise_gt_descSort hnod.2)⟩

/-- Cross-block Harish-Chandra regularity of the lifted parameter on $U(r_k, s_k)$. -/
theorem thetaLift_regular {p q : ℕ} {P : ThetaParameter p q} (hreg : IsRegularCross P)
    (hoff : IsOffCentralWall P) : IsRegularCross (thetaLiftHCParam P) := by
  have heq := liftLists_eq_almostCores hoff
  intro u v huv
  have hu : (thetaLiftHCParam P).posBlock u ∈ liftPosList P := List.getElem_mem _
  have hv : (thetaLiftHCParam P).negBlock v ∈ liftNegList P := List.getElem_mem _
  rw [huv, heq.1, mem_descSort] at hu
  rw [heq.2, mem_descSort] at hv
  exact disj_almostCores hreg P.splitExp _ hu hv

/-- Preservation of Harish-Chandra coset parity under the equal-rank theta lift. -/
theorem thetaLift_coset {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    HasCosetParity (thetaLiftHCParam P) := by
  have hrank := liftRank_sum_eq hP
  have hpar : (P.splitExp - ((p + q : ℕ) : ℤ)) % 2 = 0 := hP.2
  have hcast : ((liftPosRank P : ℤ) + (liftNegRank P : ℤ) - 1) = (p : ℤ) + (q : ℤ) - 1 := by omega
  have heq := liftLists_eq_almostCores (offCentralWall_of_admissible hP)
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [hcast]
    have hu : (thetaLiftHCParam P).posBlock u ∈ liftPosList P := List.getElem_mem _
    rw [heq.1, mem_descSort] at hu
    exact almostCores_coset hP.1.2.1 (by omega) (List.mem_append_left _ hu)
  · rw [hcast]
    have hv : (thetaLiftHCParam P).negBlock v ∈ liftNegList P := List.getElem_mem _
    rw [heq.2, mem_descSort] at hv
    exact almostCores_coset hP.1.2.1 (by omega) (List.mem_append_right _ hv)

/-- **Paul's Equal-Rank Discrete-Series Preservation Theorem** (Paul 1998, Thm. 6.1): for every
admissible discrete-series parameter $P$ on $U(p, q)$, its equal-rank theta lift is again an
admissible discrete-series parameter on $U(r_k, s_k)$. -/
theorem thetaLift_admissible {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    IsAdmissibleTheta (thetaLiftHCParam P) := by
  have hrank := liftRank_sum_eq hP
  have hpos := hP.1.1
  have hoff := offCentralWall_of_admissible hP
  refine ⟨⟨by omega, thetaLift_coset hP, thetaLift_ordered hP.1.2.2.1 hoff,
    thetaLift_regular hP.1.2.2.2 hoff⟩, ?_⟩
  rw [hrank]
  exact hP.2

/-- Multiset of all $p + q$ shifted doubled Harish-Chandra coordinates
$\{A_i - k\} \sqcup \{B_j - k\}$, encoding the twisted infinitesimal character. -/
def shiftedMultiset {p q : ℕ} (P : ThetaParameter p q) : Multiset ℤ :=
  Multiset.ofList (List.ofFn (shiftedPos P) ++ List.ofFn (shiftedNeg P))

/-- Canonical descending-sorted list of all $p + q$ shifted doubled Harish-Chandra coordinates. -/
def sortedShiftedList {p q : ℕ} (P : ThetaParameter p q) : List ℤ :=
  descSort (List.ofFn (shiftedPos P) ++ List.ofFn (shiftedNeg P))

private theorem ofFn_thetaLift_blocks {p q : ℕ} (P : ThetaParameter p q) :
    List.ofFn (thetaLiftHCParam P).posBlock = liftPosList P ∧
      List.ofFn (thetaLiftHCParam P).negBlock = liftNegList P := by
  refine ⟨List.ext_getElem ?_ (fun _ _ _ ↦ ?_), List.ext_getElem ?_ (fun _ _ _ ↦ ?_)⟩
  · rw [List.length_ofFn, liftPosList_length]
  · rw [List.getElem_ofFn]
    rfl
  · rw [List.length_ofFn, liftNegList_length]
  · rw [List.getElem_ofFn]
    rfl

/-- **Infinitesimal Character Preservation (Multiset Form)**: the equal-rank theta lift preserves
the exact multiset of shifted doubled Harish-Chandra coordinates. -/
theorem shiftedMultiset_thetaLift {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    shiftedMultiset (thetaLiftHCParam P) = shiftedMultiset P := by
  unfold shiftedMultiset
  have hbl := ofFn_thetaLift_blocks P
  have heq := liftLists_eq_almostCores (offCentralWall_of_admissible hP)
  have hp1 : List.Perm
      (List.ofFn (thetaLiftHCParam P).posBlock ++ List.ofFn (thetaLiftHCParam P).negBlock)
      (almostPosCore P P.splitExp ++ almostNegCore P P.splitExp) := by
    rw [hbl.1, hbl.2, heq.1, heq.2]
    exact (perm_descSort _).append (perm_descSort _)
  have hp2 := (hp1.map (fun y ↦ y - P.splitExp)).trans (perm_almostCores_shifted P P.splitExp)
  rw [List.map_append, List.map_ofFn, List.map_ofFn] at hp2
  exact Multiset.coe_eq_coe.mpr hp2

/-- **Infinitesimal Character Preservation (Sorted-List Form)**: the equal-rank theta lift
preserves the canonical descending-sorted list of shifted doubled Harish-Chandra coordinates. -/
theorem sortedShifted_thetaLift {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    sortedShiftedList (thetaLiftHCParam P) = sortedShiftedList P := by
  have hperm := Multiset.coe_eq_coe.mp (shiftedMultiset_thetaLift hP)
  unfold sortedShiftedList
  have hp_all := (perm_descSort _).trans (hperm.trans (perm_descSort _).symm)
  exact eq_of_perm_pairwise_ge hp_all (pairwise_ge_descSort _) (pairwise_ge_descSort _)

private theorem length_filter_shifted {m : ℕ} (f : Fin m → ℤ) (k : ℤ) :
    ((List.ofFn f).filter (fun a ↦ decide (a < k))).length =
      ((List.ofFn (fun i ↦ f i - k)).filter (fun x ↦ decide (x < 0))).length := by
  have hmap : List.ofFn (fun i ↦ f i - k) = (List.ofFn f).map (fun x ↦ x - k) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply, decide_eq_decide]
  omega

/-- Vogan $L$-packet invariance of the chamber-inversion count across parameters sharing the same
shifted Harish-Chandra multiset. -/
theorem inversionCount_of_multiset {p₁ q₁ p₂ q₂ : ℕ}
    {P₁ : ThetaParameter p₁ q₁} {P₂ : ThetaParameter p₂ q₂}
    (hm : shiftedMultiset P₁ = shiftedMultiset P₂) :
    chamberInversionCount P₁ = chamberInversionCount P₂ := by
  have hcount : ∀ {a b : ℕ} (Q : ThetaParameter a b), chamberInversionCount Q =
      ((List.ofFn (shiftedPos Q) ++ List.ofFn (shiftedNeg Q)).filter
        (fun x ↦ decide (x < 0))).length := fun Q ↦ by
    unfold chamberInversionCount posBelowCount negBelowCount shiftedPos shiftedNeg
    rw [List.filter_append, List.length_append]
    rw [length_filter_shifted Q.posBlock Q.splitExp, length_filter_shifted Q.negBlock Q.splitExp]
  rw [hcount P₁, hcount P₂]
  exact ((Multiset.coe_eq_coe.mp hm).filter _).length_eq

/-- Vogan $L$-packet invariance of the archimedean central root number across parameters sharing
the same shifted Harish-Chandra multiset. -/
theorem rootSign_of_multiset {p₁ q₁ p₂ q₂ : ℕ}
    {P₁ : ThetaParameter p₁ q₁} {P₂ : ThetaParameter p₂ q₂}
    (hm : shiftedMultiset P₁ = shiftedMultiset P₂) :
    archimedeanCentralRootSign P₁ = archimedeanCentralRootSign P₂ := by
  unfold archimedeanCentralRootSign
  rw [inversionCount_of_multiset hm]

/-- Preservation of the archimedean central root number under the equal-rank theta lift. -/
theorem rootSign_thetaLift {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    archimedeanCentralRootSign (thetaLiftHCParam P) = archimedeanCentralRootSign P :=
  rootSign_of_multiset (shiftedMultiset_thetaLift hP)

private theorem filter_opp_nil (l : List ℤ) (p₁ p₂ : ℤ → Bool)
    (hdisj : ∀ x : ℤ, p₁ x = true → p₂ x = true → False) : (l.filter p₁).filter p₂ = [] := by
  rw [List.filter_eq_nil_iff]
  intro b hb
  rw [List.mem_filter] at hb
  exact fun hb₂ ↦ hdisj b hb.2 hb₂

private theorem recover_descSort_twice {m : ℕ} {f : Fin m → ℤ} (hf : StrictAnti f)
    (l₂ : List ℤ) (k : ℤ) (hne : ∀ i : Fin m, f i ≠ k) :
    descSort
      (((descSort ((List.ofFn f).filter (fun a ↦ decide (k < a)) ++
          l₂.filter (fun b ↦ decide (b < k)))).filter (fun a ↦ decide (k < a))) ++
        ((descSort (l₂.filter (fun b ↦ decide (k < b)) ++
          (List.ofFn f).filter (fun a ↦ decide (a < k)))).filter (fun b ↦ decide (b < k)))) =
      List.ofFn f := by
  have hp₁ := (perm_descSort ((List.ofFn f).filter (fun a ↦ decide (k < a)) ++
    l₂.filter (fun b ↦ decide (b < k)))).filter (fun a ↦ decide (k < a))
  have hp₂ := (perm_descSort (l₂.filter (fun b ↦ decide (k < b)) ++
    (List.ofFn f).filter (fun a ↦ decide (a < k)))).filter (fun b ↦ decide (b < k))
  rw [List.filter_append] at hp₁ hp₂
  have hv₁ : (l₂.filter (fun b ↦ decide (b < k))).filter (fun a ↦ decide (k < a)) = [] :=
    filter_opp_nil _ _ _ fun _ h₁ h₂ ↦
      absurd (lt_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)) (lt_irrefl _)
  have hv₂ : (l₂.filter (fun b ↦ decide (k < b))).filter (fun b ↦ decide (b < k)) = [] :=
    filter_opp_nil _ _ _ fun _ h₁ h₂ ↦
      absurd (lt_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)) (lt_irrefl _)
  have hidem : ∀ (p : ℤ → Bool), ((List.ofFn f).filter p).filter p = (List.ofFn f).filter p := by
    intro p
    rw [List.filter_filter]
    congr 1
    ext a
    simp
  rw [hv₁, hidem _, List.append_nil] at hp₁
  rw [hv₂, hidem _, List.nil_append] at hp₂
  have hne_list : ∀ x ∈ List.ofFn f, x ≠ k := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hne i
  have hp_tot := (perm_descSort _).trans ((hp₁.append hp₂).trans (perm_filter_split hne_list))
  have hge_ofFn : List.Pairwise (· ≥ ·) (List.ofFn f) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact le_of_lt (hf (show (⟨i, hi⟩ : Fin m) < ⟨j, hj⟩ from hij))
  exact eq_of_perm_pairwise_ge hp_tot (pairwise_ge_descSort _) hge_ofFn

/-- Howe-duality involution on both blocks: applying the block list constructors to the equal-rank
theta-lift parameter recovers the original $U(p)$ and $U(q)$ coordinate lists. -/
theorem thetaLift_blocks_twice {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    liftPosList (thetaLiftHCParam P) = List.ofFn P.posBlock ∧
      liftNegList (thetaLiftHCParam P) = List.ofFn P.negBlock := by
  have hbl := ofFn_thetaLift_blocks P
  have hoff := offCentralWall_of_admissible hP
  have hexp : (thetaLiftHCParam P).splitExp = P.splitExp := rfl
  constructor
  · unfold liftPosList
    rw [hexp, hbl.1, hbl.2]
    exact recover_descSort_twice hP.1.2.2.1.1 (List.ofFn P.negBlock) P.splitExp hoff.1
  · unfold liftNegList
    rw [hexp, hbl.1, hbl.2]
    exact recover_descSort_twice hP.1.2.2.1.2 (List.ofFn P.posBlock) P.splitExp hoff.2

/-- Iterating the equal-rank signature map on the lifted parameter recovers $(p, q)$. -/
theorem thetaLift_rank_twice {p q : ℕ} {P : ThetaParameter p q} (hP : IsAdmissibleTheta P) :
    liftPosRank (thetaLiftHCParam P) = p ∧ liftNegRank (thetaLiftHCParam P) = q := by
  have htw := thetaLift_blocks_twice hP
  exact ⟨by rw [← liftPosList_length, htw.1, List.length_ofFn],
    by rw [← liftNegList_length, htw.2, List.length_ofFn]⟩

/-! ### 4b. Almost-Equal Rank $r + s = p + q + 1$ Lifts and Wall Limits (Paul 2000) -/

/-- Admissibility for almost-equal-rank theta lifting $(U(p, q), U(r, s))$ with
$r + s = p + q + 1$, pairing source splitting weight $k_V \equiv p + q + 1 \pmod{2}$ with target
splitting weight $k_W \equiv p + q \pmod{2}$ (Paul 2000, Thm. 2.7 and Thm. 3.6). -/
def IsAlmostAdmissible {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) : Prop :=
  IsDiscreteSeriesParam P ∧
    HasSplittingParity P.splitExp (p + q + 1) ∧
    HasSplittingParity kW (p + q)

/-- Sorted target $U(r)$-coordinate list for the almost-equal-rank theta lift. -/
def almostPosList {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) : List ℤ :=
  descSort (almostPosCore P kW)

/-- Sorted target $U(s)$-coordinate list inserting the shifted central coordinate $k_W$. -/
def almostNegList {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) : List ℤ :=
  descSort (kW :: almostNegCore P kW)

/-- Positive signature rank $r = \#\{A_i \ge k_V\} + \#\{B_j < k_V\}$ at almost-equal rank. -/
def almostPosRank {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) : ℕ := (almostPosList P kW).length

/-- Negative signature rank $s = \#\{B_j \ge k_V\} + \#\{A_i < k_V\} + 1$ at almost-equal rank. -/
def almostNegRank {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) : ℕ := (almostNegList P kW).length

/-- Almost-equal rank conservation $r + s = p + q + 1$. -/
theorem almostRank_sum_eq {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) :
    almostPosRank P kW + almostNegRank P kW = p + q + 1 := by
  have hpA := (perm_filter_ge_lt (List.ofFn P.posBlock) P.splitExp).length_eq
  have hpB := (perm_filter_ge_lt (List.ofFn P.negBlock) P.splitExp).length_eq
  rw [List.length_append, List.length_ofFn] at hpA hpB
  unfold almostPosRank almostNegRank almostPosList almostNegList almostPosCore almostNegCore
  simp only [descSort_length, List.length_cons, List.length_map, List.length_append]
  omega

/-- Explicit almost-equal-rank Harish-Chandra lift on $U(r, s)$ with $r + s = p + q + 1$
(Paul 2000, Thm. 3.6). -/
def almostThetaLift {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) :
    ThetaParameter (almostPosRank P kW) (almostNegRank P kW) where
  posBlock i := (almostPosList P kW)[i.1]'(i.2)
  negBlock j := (almostNegList P kW)[j.1]'(j.2)
  splitExp := kW

/-- **Almost-Equal-Rank Infinitesimal Character Formula** (Paul 2000, Thm. 3.6): the lifted
parameter appends the single central shifted coordinate $0$ to the source shifted multiset. -/
theorem shiftedMultiset_almostLift {p q : ℕ} (P : ThetaParameter p q) (kW : ℤ) :
    shiftedMultiset (almostThetaLift P kW) = 0 ::ₘ shiftedMultiset P := by
  have hpos_fn : List.ofFn (almostThetaLift P kW).posBlock = almostPosList P kW := List.ofFn_getElem
  have hneg_fn : List.ofFn (almostThetaLift P kW).negBlock = almostNegList P kW := List.ofFn_getElem
  unfold shiftedMultiset
  have hp1 : List.Perm (almostPosList P kW ++ almostNegList P kW)
      (kW :: (almostPosCore P kW ++ almostNegCore P kW)) :=
    ((perm_descSort (almostPosCore P kW)).append
      (perm_descSort (kW :: almostNegCore P kW))).trans List.perm_middle
  have hp2 := hp1.map (fun y ↦ y - kW)
  rw [List.map_cons, sub_self] at hp2
  have hp3 := hp2.trans ((perm_almostCores_shifted P kW).cons 0)
  have hrew_pos : (almostPosList P kW).map (fun y ↦ y - kW) =
      List.ofFn (shiftedPos (almostThetaLift P kW)) := by
    rw [← hpos_fn, List.map_ofFn]
    rfl
  have hrew_neg : (almostNegList P kW).map (fun y ↦ y - kW) =
      List.ofFn (shiftedNeg (almostThetaLift P kW)) := by
    rw [← hneg_fn, List.map_ofFn]
    rfl
  rw [List.map_append, hrew_pos, hrew_neg] at hp3
  exact Multiset.coe_eq_coe.mpr hp3

/-- Preservation of Harish-Chandra coset parity $A'_u, B'_v \equiv (r + s) - 1 = p + q \pmod{2}$
for every admissible almost-equal-rank lift. -/
theorem almostLift_coset {p q : ℕ} {P : ThetaParameter p q} {kW : ℤ}
    (hP : IsAlmostAdmissible P kW) : HasCosetParity (almostThetaLift P kW) := by
  have hsum := almostRank_sum_eq P kW
  have hsrc : (P.splitExp - ((p + q + 1 : ℕ) : ℤ)) % 2 = 0 := hP.2.1
  have htgt : (kW - ((p + q : ℕ) : ℤ)) % 2 = 0 := hP.2.2
  have hcast : ((almostPosRank P kW : ℤ) + (almostNegRank P kW : ℤ) - 1) = (p : ℤ) + (q : ℤ) := by
    omega
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [hcast]
    have hu : (almostThetaLift P kW).posBlock u ∈ almostPosList P kW := List.getElem_mem _
    exact almostCores_coset hP.1.2.1 (by omega) (List.mem_append_left _ (mem_descSort.mp hu))
  · rw [hcast]
    have hv : (almostThetaLift P kW).negBlock v ∈ almostNegList P kW := List.getElem_mem _
    rcases List.mem_cons.mp (mem_descSort.mp hv) with heq | hmem
    · rw [heq]
      exact htgt
    · exact almostCores_coset hP.1.2.1 (by omega) (List.mem_append_right _ hmem)

private theorem almostLift_ordered {p q : ℕ} {P : ThetaParameter p q} (kW : ℤ)
    (hord : IsChamberOrdered P) (hB_miss : ∀ j : Fin q, P.negBlock j ≠ P.splitExp) :
    IsChamberOrdered (almostThetaLift P kW) := by
  have hnod := nodup_almostCores hord kW
  have hnot_neg : kW ∉ almostNegCore P kW := by
    unfold almostNegCore
    rw [List.mem_map]
    rintro ⟨x, hx, hxe⟩
    have hxeq : x = P.splitExp := by linarith
    subst hxeq
    rw [List.mem_append, List.mem_filter, List.mem_filter] at hx
    simp only [decide_eq_true_eq] at hx
    rcases hx with ⟨hB, _⟩ | ⟨_, _⟩
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hB
      exact hB_miss j hj
    · omega
  exact ⟨strictAnti_of_pairwise_gt rfl (pairwise_gt_descSort hnod.1),
    strictAnti_of_pairwise_gt rfl (pairwise_gt_descSort (List.nodup_cons.mpr ⟨hnot_neg, hnod.2⟩))⟩

/-- **Off-Wall Almost-Equal-Rank Discrete-Series Theorem** (Paul 2000, Thm. 3.6): when $P$ lies
off the central wall $k_V$, its almost-equal-rank lift is a strictly regular discrete-series
Harish-Chandra parameter on $U(r, s)$ of rank $p + q + 1$. -/
theorem almostLift_offWall_discrete {p q : ℕ} {P : ThetaParameter p q} {kW : ℤ}
    (hP : IsAlmostAdmissible P kW) (hoff : IsOffCentralWall P) :
    IsDiscreteSeriesParam (almostThetaLift P kW) := by
  have hsum := almostRank_sum_eq P kW
  refine ⟨by omega, almostLift_coset hP, almostLift_ordered kW hP.1.2.2.1 hoff.2, fun u v huv ↦ ?_⟩
  have hu : (almostThetaLift P kW).posBlock u ∈ almostPosList P kW := List.getElem_mem _
  have hv : (almostThetaLift P kW).negBlock v ∈ almostNegList P kW := List.getElem_mem _
  rw [huv] at hu
  have hu' := mem_descSort.mp hu
  rcases List.mem_cons.mp (mem_descSort.mp hv) with heq | hmem
  · rw [heq] at hu'
    unfold almostPosCore at hu'
    rw [List.mem_map] at hu'
    obtain ⟨x, hx, hxe⟩ := hu'
    have hxeq : x = P.splitExp := by linarith
    subst hxeq
    rw [List.mem_append, List.mem_filter, List.mem_filter] at hx
    rcases hx with ⟨hA, _⟩ | ⟨hB, _⟩
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hA
      exact hoff.1 i hi
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hB
      exact hoff.2 j hj
  · exact disj_almostCores hP.1.2.2.2 kW _ hu' hmem

/-- **On-Wall Limit-of-Discrete-Series Theorem** (Paul 2000, Thm. 3.6): when the positive block
hits the central wall $k_V$, the lifted parameter retains strict compact-chamber ordering and
satisfies weak limit-of-discrete-series regularity around $k_W$. -/
theorem almostLift_posWall_limit {p q : ℕ} {P : ThetaParameter p q} {kW : ℤ}
    (hP : IsAlmostAdmissible P kW) (hwall : ∃ i : Fin p, P.posBlock i = P.splitExp) :
    IsChamberOrdered (almostThetaLift P kW) ∧
      IsLimitRegularAt (almostThetaLift P kW) kW := by
  obtain ⟨i₀, hi₀⟩ := hwall
  have hB_miss : ∀ j : Fin q, P.negBlock j ≠ P.splitExp :=
    fun j hj ↦ hP.1.2.2.2 i₀ j (hi₀.trans hj.symm)
  refine ⟨almostLift_ordered kW hP.1.2.2.1 hB_miss, fun u v huv ↦ ?_⟩
  have hu : (almostThetaLift P kW).posBlock u ∈ almostPosList P kW := List.getElem_mem _
  have hv : (almostThetaLift P kW).negBlock v ∈ almostNegList P kW := List.getElem_mem _
  rw [← huv] at hv
  rcases List.mem_cons.mp (mem_descSort.mp hv) with heq | hmem
  · exact heq
  · exact False.elim (disj_almostCores hP.1.2.2.2 kW _ (mem_descSort.mp hu) hmem)

end ExplicitThetaLift

/-! ### 5. Higher-Rank Ground Producers and Sharpness Counterexamples -/

section GroundAndSharpness

/-- Concrete rank-$4$ positive-root-sign discrete-series parameter on $U(2, 2)$ ($p = 2, q = 2,
n = 4$) with doubled coordinates $A = (7, 5)$, $B = (3, 1)$, and splitting weight $k = 0$. -/
def u22SeparatedParam : ThetaParameter 2 2 :=
  { posBlock := fun i ↦ if i.1 = 0 then 7 else 5,
    negBlock := fun j ↦ if j.1 = 0 then 3 else 1, splitExp := 0 }

/-- Concrete rank-$4$ negative-root-sign discrete-series parameter on $U(2, 2)$ ($p = 2, q = 2,
n = 4$) with doubled coordinates $A = (5, -3)$, $B = (3, 1)$, and splitting weight $k = 0$. -/
def u22MixedParam : ThetaParameter 2 2 :=
  { posBlock := fun i ↦ if i.1 = 0 then 5 else -3,
    negBlock := fun j ↦ if j.1 = 0 then 3 else 1, splitExp := 0 }

/-- Concrete rank-$5$ alternating-chamber discrete-series parameter on $U(3, 2)$ ($p = 3, q = 2,
n = 5$) with doubled coordinates $A = (6, 2, -2)$, $B = (4, -4)$, and splitting weight $k = 1$. -/
def u32AlternatingParam : ThetaParameter 3 2 :=
  { posBlock := fun i ↦ if i.1 = 0 then 6 else if i.1 = 1 then 2 else -2,
    negBlock := fun j ↦ if j.1 = 0 then 4 else -4, splitExp := 1 }

/-- Concrete rank-$4 \to 5$ off-wall almost-equal-rank source parameter on $U(2, 2)$ with
$A = (5, 3)$, $B = (-1, -3)$, and $k_V = 1$. -/
def u22AlmostRegParam : ThetaParameter 2 2 :=
  { posBlock := fun i ↦ if i.1 = 0 then 5 else 3,
    negBlock := fun j ↦ if j.1 = 0 then -1 else -3, splitExp := 1 }

/-- Concrete rank-$4 \to 5$ on-wall almost-equal-rank source parameter on $U(2, 2)$ with
$A = (5, 1)$, $B = (3, -1)$, and $k_V = 1$, hitting the central wall at $A_1 = k_V = 1$. -/
def u22AlmostWallParam : ThetaParameter 2 2 :=
  { posBlock := fun i ↦ if i.1 = 0 then 5 else 1,
    negBlock := fun j ↦ if j.1 = 0 then 3 else -1, splitExp := 1 }

private theorem isDiscrete_of_dec {p q : ℕ} (P : ThetaParameter p q) (hr : 0 < p + q)
    (hcA : ∀ i : Fin p, (P.posBlock i - ((p : ℤ) + (q : ℤ) - 1)) % 2 = 0)
    (hcB : ∀ j : Fin q, (P.negBlock j - ((p : ℤ) + (q : ℤ) - 1)) % 2 = 0)
    (hoA : ∀ i₁ i₂ : Fin p, i₁ < i₂ → P.posBlock i₂ < P.posBlock i₁)
    (hoB : ∀ j₁ j₂ : Fin q, j₁ < j₂ → P.negBlock j₂ < P.negBlock j₁)
    (hreg : ∀ (i : Fin p) (j : Fin q), P.posBlock i ≠ P.negBlock j) :
    IsDiscreteSeriesParam P :=
  ⟨hr, ⟨hcA, hcB⟩, ⟨hoA, hoB⟩, hreg⟩

/-- Field evaluation for the separated $U(2, 2)$ parameter exercising all three fields. -/
theorem u22Separated_fields :
    u22SeparatedParam.posBlock 0 = 7 ∧ u22SeparatedParam.negBlock 0 = 3 ∧
      u22SeparatedParam.splitExp = 0 := by decide

/-- Ground equal-rank admissibility producer on the separated $U(2, 2)$ parameter. -/
theorem u22Separated_admissible : IsAdmissibleTheta u22SeparatedParam :=
  ⟨isDiscrete_of_dec u22SeparatedParam (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by decide⟩

/-- Ground cross-block regularity producer on the separated $U(2, 2)$ parameter. -/
theorem u22Separated_regular : IsRegularCross u22SeparatedParam :=
  u22Separated_admissible.1.2.2.2

/-- Root-sign and target-signature evaluation on the separated $U(2, 2)$ parameter. -/
theorem u22Separated_eval :
    archimedeanCentralRootSign u22SeparatedParam = 1 ∧
      liftPosRank u22SeparatedParam = 2 ∧ liftNegRank u22SeparatedParam = 2 := by decide

/-- Field evaluation for the mixed-sign $U(2, 2)$ parameter exercising all three fields. -/
theorem u22Mixed_fields :
    u22MixedParam.posBlock 1 = -3 ∧ u22MixedParam.negBlock 1 = 1 ∧
      u22MixedParam.splitExp = 0 := by decide

/-- Ground equal-rank admissibility producer on the mixed-sign $U(2, 2)$ parameter. -/
theorem u22Mixed_admissible : IsAdmissibleTheta u22MixedParam :=
  ⟨isDiscrete_of_dec u22MixedParam (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by decide⟩

/-- Negative root sign $-1$ and target signature $(1, 3)$ on the mixed-sign $U(2, 2)$ parameter. -/
theorem u22Mixed_eval :
    archimedeanCentralRootSign u22MixedParam = -1 ∧
      liftPosRank u22MixedParam = 1 ∧ liftNegRank u22MixedParam = 3 := by decide

/-- Field evaluation for the alternating $U(3, 2)$ parameter exercising all three fields. -/
theorem u32Alternating_fields :
    u32AlternatingParam.posBlock 2 = -2 ∧ u32AlternatingParam.negBlock 1 = -4 ∧
      u32AlternatingParam.splitExp = 1 := by decide

/-- Ground equal-rank admissibility producer on the rank-$5$ alternating $U(3, 2)$ parameter. -/
theorem u32Alternating_admissible : IsAdmissibleTheta u32AlternatingParam :=
  ⟨isDiscrete_of_dec u32AlternatingParam (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by decide⟩

/-- Ground cross-block regularity producer on the rank-$5$ alternating $U(3, 2)$ parameter. -/
theorem u32Alternating_regular : IsRegularCross u32AlternatingParam :=
  u32Alternating_admissible.1.2.2.2

/-- Root sign $+1$ and explicit lifted coordinate lists $(6, 2, -4)$ and $(4, -2)$ on $U(3, 2)$. -/
theorem u32Alternating_eval :
    archimedeanCentralRootSign u32AlternatingParam = 1 ∧
      liftPosList u32AlternatingParam = [6, 2, -4] ∧
      liftNegList u32AlternatingParam = [4, -2] := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold liftPosList
    rw [show (List.ofFn u32AlternatingParam.posBlock).filter
        (fun a ↦ decide (u32AlternatingParam.splitExp < a)) ++
      (List.ofFn u32AlternatingParam.negBlock).filter
        (fun b ↦ decide (b < u32AlternatingParam.splitExp)) = [6, 2, -4] by decide]
    exact eq_of_perm_pairwise_ge (perm_descSort [6, 2, -4]) (pairwise_ge_descSort _) (by decide)
  · unfold liftNegList
    rw [show (List.ofFn u32AlternatingParam.negBlock).filter
        (fun b ↦ decide (u32AlternatingParam.splitExp < b)) ++
      (List.ofFn u32AlternatingParam.posBlock).filter
        (fun a ↦ decide (a < u32AlternatingParam.splitExp)) = [4, -2] by decide]
    exact eq_of_perm_pairwise_ge (perm_descSort [4, -2]) (pairwise_ge_descSort _) (by decide)

/-- Ground equal-rank compatibility producer on $U(2, 2)$ lifting to $U(1, 3)$. -/
theorem u22Mixed_compatible_lift : IsCompatibleEqualLift u22MixedParam 1 3 :=
  ⟨by decide, by decide⟩

/-- Field evaluation for the off-wall $U(2, 2)$ almost-equal-rank source parameter. -/
theorem u22AlmostReg_fields :
    u22AlmostRegParam.posBlock 0 = 5 ∧ u22AlmostRegParam.negBlock 0 = -1 ∧
      u22AlmostRegParam.splitExp = 1 := by decide

/-- Ground admissibility and off-wall discrete-series verification on $U(2, 2) \to U(4, 1)$. -/
theorem u22AlmostReg_admissible :
    IsAlmostAdmissible u22AlmostRegParam 0 ∧
      IsOffCentralWall u22AlmostRegParam ∧
      IsDiscreteSeriesParam (almostThetaLift u22AlmostRegParam 0) := by
  have hadm : IsAlmostAdmissible u22AlmostRegParam 0 :=
    ⟨isDiscrete_of_dec u22AlmostRegParam (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩
  have hoff : IsOffCentralWall u22AlmostRegParam := ⟨by decide, by decide⟩
  exact ⟨hadm, hoff, almostLift_offWall_discrete hadm hoff⟩

/-- Field evaluation for the on-wall $U(2, 2)$ almost-equal-rank source parameter. -/
theorem u22AlmostWall_fields :
    u22AlmostWallParam.posBlock 1 = 1 ∧ u22AlmostWallParam.negBlock 0 = 3 ∧
      u22AlmostWallParam.splitExp = 1 := by decide

/-- Ground admissibility, central wall collision, and limit-of-discrete-series verification on
$U(2, 2) \to U(3, 2)$. -/
theorem u22AlmostWall_limit :
    IsAlmostAdmissible u22AlmostWallParam 0 ∧
      ¬ IsOffCentralWall u22AlmostWallParam ∧
      IsLimitRegularAt (almostThetaLift u22AlmostWallParam 0) 0 ∧
      ¬ IsRegularCross (almostThetaLift u22AlmostWallParam 0) := by
  have hadm : IsAlmostAdmissible u22AlmostWallParam 0 :=
    ⟨isDiscrete_of_dec u22AlmostWallParam (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩
  have hlim := almostLift_posWall_limit hadm ⟨1, by decide⟩
  refine ⟨hadm, fun hoff ↦ hoff.1 1 (by decide), hlim.2, fun hreg ↦ ?_⟩
  have h0p : (0 : ℤ) ∈ almostPosList u22AlmostWallParam 0 := mem_descSort.mpr (by decide)
  have h0n : (0 : ℤ) ∈ almostNegList u22AlmostWallParam 0 := mem_descSort.mpr List.mem_cons_self
  obtain ⟨u, hu, hval_u⟩ := List.mem_iff_getElem.mp h0p
  obtain ⟨v, hv, hval_v⟩ := List.mem_iff_getElem.mp h0n
  exact hreg ⟨u, hu⟩ ⟨v, hv⟩ (hval_u.trans hval_v.symm)

/-- **Sharpness Theorem (a): Negative Root Sign Blocks Same-Witt Equal-Rank Lifts**.
Whenever $\varepsilon(1/2, \pi_\lambda \times \chi_k, \psi_{\mathbb{R}}) = -1$, no equal-rank
signature $(r, s)$ ($r + s = p + q$) with $r - s \equiv p - q \pmod{4}$ is sign-compatible with
$P$, whereas $(p + 1, q + 1)$ at rank $p + q + 2$ via $U(1, 1)$ preserves $r - s \equiv p - q
\pmod{4}$. -/
theorem sharpness_neg_rootSign_vanish {p q r s : ℕ} {P : ThetaParameter p q}
    (hsign : archimedeanCentralRootSign P = -1) (hrank : p + q = r + s)
    (hmod : (r : ℤ) - (s : ℤ) ≡ (p : ℤ) - (q : ℤ) [ZMOD 4]) :
    ¬ IsCompatibleEqualLift P r s ∧
      (p + 1) + (q + 1) = p + q + 2 ∧
      ((p + 1 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) ≡ (p : ℤ) - (q : ℤ) [ZMOD 4] := by
  have hwitt : wittParitySign p q r s = 1 :=
    (wittParitySign_eq_one_iff (even_sigDiff_of_eq_rank hrank)).mpr hmod
  refine ⟨fun hcomp ↦ ?_, by omega, ?_⟩
  · have heq : (1 : ℤ) = -1 := hwitt.symm.trans (hcomp.2.trans hsign)
    omega
  · have hsub : ((p + 1 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) = (p : ℤ) - (q : ℤ) := by
      push_cast
      ring
    rw [hsub]

/-- Concrete $n = 4$ sharpness theorem on $U(2, 2)$: none of $(4, 0)$, $(2, 2)$, or $(0, 4)$ in the
$U(2, 2)$ Witt parity class is compatible at equal rank $4$. -/
theorem u22Mixed_no_same_witt_equal :
    ¬ IsCompatibleEqualLift u22MixedParam 4 0 ∧
      ¬ IsCompatibleEqualLift u22MixedParam 2 2 ∧
      ¬ IsCompatibleEqualLift u22MixedParam 0 4 :=
  ⟨(sharpness_neg_rootSign_vanish u22Mixed_eval.1 (by decide) (by decide)).1,
    (sharpness_neg_rootSign_vanish u22Mixed_eval.1 (by decide) (by decide)).1,
    (sharpness_neg_rootSign_vanish u22Mixed_eval.1 (by decide) (by decide)).1⟩

/-- **Sharpness Theorem (b): Wrong Splitting Parity Breaks Shifted Coset Integrality**.
If $P$ satisfies Harish-Chandra coset parity on $U(p, q)$ but fails equal-rank splitting parity
$k \equiv p + q \pmod{2}$, every shifted coordinate $A_i - k$ is even rather than odd. -/
theorem sharpness_wrong_parity_coset {p q : ℕ} {P : ThetaParameter p q}
    (hcos : HasCosetParity P) (hbad : ¬ HasSplittingParity P.splitExp (p + q)) (i : Fin p) :
    (shiftedPos P i - 1) % 2 ≠ 0 ∧ (shiftedPos P i) % 2 = 0 := by
  have hi := hcos.1 i
  unfold HasSplittingParity at hbad
  unfold shiftedPos
  omega

/-- Concrete $U(2, 2)$ wrong-parity counterexample where $k = 1 \not\equiv 4 \pmod{2}$ causes a
wall hit $A_1 = k = 1$ and strict rank loss $r_k + s_k = 3 \neq 4$. -/
theorem u22_wrong_parity_rank_drop :
    IsDiscreteSeriesParam u22AlmostWallParam ∧
      ¬ HasSplittingParity u22AlmostWallParam.splitExp 4 ∧
      liftPosRank u22AlmostWallParam + liftNegRank u22AlmostWallParam = 3 :=
  ⟨isDiscrete_of_dec u22AlmostWallParam (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by decide, by decide⟩

/-- Ground descending-sort and almost-core length evaluations on the on-wall $U(2, 2)$ parameter. -/
theorem u22AlmostWall_core_eval :
    (descSort [1, 5, 3]).length = 3 ∧
      (almostPosCore u22AlmostWallParam 0).length = 3 ∧
      (almostNegCore u22AlmostWallParam 0).length = 1 :=
  ⟨by simp [descSort_length], by decide, by decide⟩

/-- Ground zero-coordinate membership in both sorted lists of the on-wall $U(2, 2)$ parameter. -/
theorem u22AlmostWall_list_eval :
    (0 : ℤ) ∈ almostPosList u22AlmostWallParam 0 ∧
      (0 : ℤ) ∈ almostNegList u22AlmostWallParam 0 :=
  ⟨mem_descSort.mpr (by decide), mem_descSort.mpr List.mem_cons_self⟩

/-- **Sharpness Theorem (c1): Non-Holomorphic Radial Scaling Away from $S^1$**.
At $z = 2 \in \mathbb{C}^\times$ ($2 \neq 0$), $\chi_1(2) = 1 \neq 2^1$, proving that the
unitary splitting character $(z / \|z\|)^k$ differs strictly from the algebraic power $z^k$ off the
unit circle. -/
theorem sharpness_radial_scale :
    splittingChar 1 (2 : ℂ) = 1 ∧ splittingChar 1 (2 : ℂ) ≠ (2 : ℂ) ^ (1 : ℤ) := by
  have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have hval : splittingChar 1 (2 : ℂ) = 1 := by
    rw [← hcast, splittingChar_ofReal_pos 1 (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-- **Sharpness Theorem (c2): Nontriviality of Odd Splitting Weights on $U(1)$**.
At $z = i \in S^1 \subset \mathbb{C}^\times$ ($i \neq 0$), $\chi_1(i) = i \neq 1$, proving that
nonzero splitting weights define nontrivial characters on the unit circle. -/
theorem sharpness_imag_nontrivial :
    splittingChar 1 Complex.I = Complex.I ∧ splittingChar 1 Complex.I ≠ 1 := by
  have hval : splittingChar 1 Complex.I = Complex.I := by
    simpa using splittingChar_imag_unit 1
  refine ⟨hval, ?_⟩
  rw [hval]
  intro hEq
  have him := congrArg Complex.im hEq
  norm_num at him

end GroundAndSharpness

end RepresentationTheory.WeilRepresentation.ArchimedeanThetaSign
