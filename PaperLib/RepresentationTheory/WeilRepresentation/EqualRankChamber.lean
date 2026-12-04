/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-Rank and Almost-Equal-Rank Howe Chambers for Real Unitary Groups

This module formalizes the combinatorial chamber theory governing the archimedean Howe theta
correspondence for discrete-series representations of real indefinite unitary groups $U(p, q)$
with $p + q = n \ge 1$, following Annegret Paul (1998, Journal of Functional Analysis 159,
384-431, Section 3, Theorem 3.4, Theorem 4.5, and Theorem 6.1) and Annegret Paul (2000,
Journal of Functional Analysis 172, 139-176, Theorem 2.7 and Theorem 3.6).

1. **Gram matrices and Harish-Chandra parameters**: block-diagonal matrix $I_{p, q}$ of trace
   $p - q$ and determinant $(-1)^q$, doubled-integer coordinates $A_i = 2 a_i$ and $B_j = 2 b_j$
   in $(\mathbb{Z} + (n - 1)/2)^n$, rational Cartan matrices, Kudla shifts, and Weyl products.
2. **Alternating chamber blocks and central half-width**: maximal alternating $(A, B)$ chains on
   positive and negative regions, chain-length and net-sign conservation, wall bounds
   $(k_+(\lambda), l_+(\lambda))$, central symmetric half-width $c_0(\lambda)$, and
   $m_{\min}(\lambda) + 2 c_0(\lambda) = p + q$.
3. **Blattner minimal $K$-types and Fock dominance**: doubled Blattner coordinates, compact
   $U(p) \times U(q)$ antitonicity, and Fock vacuum dominance at $(p_+ + q_-, p_- + q_+)$.
4. **Equal-rank mod-4 Witt dichotomy and conservation**: mod-4 splitting of $r + s = p + q$,
   uniqueness of the equal-rank lift, minimal Witt signatures $(r_+, s_+)$ and $(r_-, s_-)$, and
   Paul's conservation sum $(r_+ + s_+) + (r_- + s_-) = 2(p + q) + 2$.
5. **Almost-equal-rank classification and Kudla persistence**: $m = p + q + 1$ dichotomy between
   zero-free chambers (cardinality $2$) and zero walls (cardinality $1$), plus $U(1, 1)$ shifts.
6. **Ground producers and sharpness counterexamples**: closed $U(2, 2)$ and $U(3, 2)$ producers
   and counterexamples for equal-rank vanishing, wall collision, coset parity, and dominance.
-/

@[expose] public section

namespace RepresentationTheory.WeilRepresentation.EqualRankChamber

/-! ### Section 1: Indefinite Gram Matrices, Harish-Chandra Parameters, and Weyl Products -/

/-- Block-diagonal Gram matrix $\mathrm{diag}(I_p, -I_q)$ of signature $(p, q)$. -/
def indefiniteGram (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℤ) 0 0 (-(1 : Matrix (Fin q) (Fin q) ℤ))

@[scoped simp] theorem indefiniteGram_inl_inl {p q : ℕ} (i₁ i₂ : Fin p) :
    indefiniteGram p q (Sum.inl i₁) (Sum.inl i₂) = (1 : Matrix (Fin p) (Fin p) ℤ) i₁ i₂ := rfl
@[scoped simp] theorem indefiniteGram_inr_inr {p q : ℕ} (j₁ j₂ : Fin q) :
    indefiniteGram p q (Sum.inr j₁) (Sum.inr j₂) = (-(1 : Matrix (Fin q) (Fin q) ℤ)) j₁ j₂ := rfl
@[scoped simp] theorem indefiniteGram_inl_inr {p q : ℕ} (i : Fin p) (j : Fin q) :
    indefiniteGram p q (Sum.inl i) (Sum.inr j) = 0 := rfl
@[scoped simp] theorem indefiniteGram_inr_inl {p q : ℕ} (j : Fin q) (i : Fin p) :
    indefiniteGram p q (Sum.inr j) (Sum.inl i) = 0 := rfl

private theorem indefiniteGram_eq_diagonal (p q : ℕ) :
    indefiniteGram p q =
      Matrix.diagonal (Sum.elim (fun _ : Fin p => (1 : ℤ)) (fun _ : Fin q => (-1 : ℤ))) := by
  ext x y
  cases x with
  | inl i₁ =>
    cases y with
    | inl i₂ =>
      by_cases h : i₁ = i₂
      · subst h
        simp [Matrix.diagonal]
      · have hne : (Sum.inl i₁ : Fin p ⊕ Fin q) ≠ Sum.inl i₂ := fun hc => h (Sum.inl.inj hc)
        simp [Matrix.diagonal, h, hne]
    | inr _ => simp [Matrix.diagonal]
  | inr j₁ =>
    cases y with
    | inl _ => simp [Matrix.diagonal]
    | inr j₂ =>
      by_cases h : j₁ = j₂
      · subst h
        simp [Matrix.diagonal]
      · have hne : (Sum.inr j₁ : Fin p ⊕ Fin q) ≠ Sum.inr j₂ := fun hc => h (Sum.inr.inj hc)
        simp [Matrix.diagonal, h, hne]

/-- The trace of the signature-$(p, q)$ Gram matrix equals $p - q$. -/
theorem trace_indefiniteGram (p q : ℕ) :
    Matrix.trace (indefiniteGram p q) = (p : ℤ) - (q : ℤ) := by
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_sum_type]
  simp only [indefiniteGram_inl_inl, indefiniteGram_inr_inr, Matrix.one_apply_eq,
    Matrix.neg_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The determinant of the signature-$(p, q)$ Gram matrix equals $(-1)^q$. -/
theorem det_indefiniteGram (p q : ℕ) :
    Matrix.det (indefiniteGram p q) = (-1 : ℤ) ^ q := by
  unfold indefiniteGram
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one,
    Fintype.card_fin, mul_one]

/-- The signature-$(p, q)$ Gram matrix is an involution: $I_{p, q}^2 = I_{p+q}$. -/
theorem sq_indefiniteGram (p q : ℕ) : indefiniteGram p q * indefiniteGram p q = 1 := by
  rw [indefiniteGram_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext x
  cases x
  · norm_num
  · norm_num

/-- Doubled-integer Harish-Chandra parameter $(A_1, \dots, A_p, B_1, \dots, B_q)$ for $U(p, q)$. -/
structure HCParameter (p q : ℕ) where
  /-- Doubled compact-positive Harish-Chandra coordinates $2 a_i \in \mathbb{Z}$. -/
  posCoord : Fin p → ℤ
  /-- Doubled compact-negative Harish-Chandra coordinates $2 b_j \in \mathbb{Z}$. -/
  negCoord : Fin q → ℤ

@[scoped ext] theorem hcParameter_ext {p q : ℕ} {lam₁ lam₂ : HCParameter p q}
    (hpos : lam₁.posCoord = lam₂.posCoord) (hneg : lam₁.negCoord = lam₂.negCoord) :
    lam₁ = lam₂ := by
  cases lam₁
  cases lam₂
  congr

/-- Rational compact-positive Harish-Chandra coordinates $a_i = A_i / 2 \in \mathbb{Q}$. -/
def ratPosCoord {p q : ℕ} (lam : HCParameter p q) : Fin p → ℚ := fun i => (lam.posCoord i : ℚ) / 2
/-- Rational compact-negative Harish-Chandra coordinates $b_j = B_j / 2 \in \mathbb{Q}$. -/
def ratNegCoord {p q : ℕ} (lam : HCParameter p q) : Fin q → ℚ := fun j => (lam.negCoord j : ℚ) / 2
/-- Diagonal Cartan matrix over $\mathbb{Q}$ attached to a Harish-Chandra parameter. -/
def cartanDiag {p q : ℕ} (lam : HCParameter p q) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℚ :=
  Matrix.diagonal (Sum.elim (ratPosCoord lam) (ratNegCoord lam))

/-- Twice the trace of the rational Cartan matrix equals the sum of all doubled coordinates. -/
theorem trace_cartanDiag_mul_two {p q : ℕ} (lam : HCParameter p q) :
    2 * Matrix.trace (cartanDiag lam) =
      ((∑ i : Fin p, lam.posCoord i) + (∑ j : Fin q, lam.negCoord j) : ℚ) := by
  unfold cartanDiag Matrix.trace Matrix.diag
  rw [Fintype.sum_sum_type]
  simp only [Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr, ratPosCoord, ratNegCoord]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  push_cast
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

/-- Every diagonal Cartan matrix commutes with the signature involution $I_{p, q}$. -/
theorem commute_gram_cartanDiag {p q : ℕ} (lam : HCParameter p q) :
    (indefiniteGram p q).map (Int.cast : ℤ → ℚ) * cartanDiag lam =
      cartanDiag lam * (indefiniteGram p q).map (Int.cast : ℤ → ℚ) := by
  have hcast : (indefiniteGram p q).map (Int.cast : ℤ → ℚ) =
      Matrix.diagonal (Sum.elim (fun _ : Fin p => (1 : ℚ)) (fun _ : Fin q => (-1 : ℚ))) := by
    rw [indefiniteGram_eq_diagonal]
    ext x y
    by_cases h : x = y
    · subst h
      cases x
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal]
    · simp [Matrix.diagonal, h]
  rw [hcast]
  unfold cartanDiag
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

/-- Coset parity $A_i, B_j \equiv (p + q) - 1 \pmod 2$ for linear $U(p, q)$. -/
def HasLinearCoset {p q : ℕ} (lam : HCParameter p q) : Prop :=
  (∀ i : Fin p, lam.posCoord i ≡ ((p + q : ℕ) : ℤ) - 1 [ZMOD 2]) ∧
    (∀ j : Fin q, lam.negCoord j ≡ ((p + q : ℕ) : ℤ) - 1 [ZMOD 2])
/-- Half-integral Harish-Chandra parity $A_i \equiv 1 \pmod 2$ and $B_j \equiv 1 \pmod 2$. -/
def IsHalfIntegralHC {p q : ℕ} (lam : HCParameter p q) : Prop :=
  (∀ i : Fin p, lam.posCoord i ≡ 1 [ZMOD 2]) ∧ (∀ j : Fin q, lam.negCoord j ≡ 1 [ZMOD 2])
/-- Integral Harish-Chandra parity $A_i \equiv 0 \pmod 2$ and $B_j \equiv 0 \pmod 2$. -/
def IsIntegralHC {p q : ℕ} (lam : HCParameter p q) : Prop :=
  (∀ i : Fin p, lam.posCoord i ≡ 0 [ZMOD 2]) ∧ (∀ j : Fin q, lam.negCoord j ≡ 0 [ZMOD 2])

/-- Strict decreasing chamber dominance within the compact $U(p)$ and $U(q)$ blocks. -/
def IsCompactDominant {p q : ℕ} (lam : HCParameter p q) : Prop :=
  StrictAnti lam.posCoord ∧ StrictAnti lam.negCoord
/-- Noncompact root regularity $A_i \neq B_j$ across the two blocks of $U(p, q)$. -/
def IsCrossRegular {p q : ℕ} (lam : HCParameter p q) : Prop :=
  ∀ (i : Fin p) (j : Fin q), lam.posCoord i ≠ lam.negCoord j
/-- Full Harish-Chandra discrete-series chamber regularity for the linear group $U(p, q)$. -/
def IsRegularHC {p q : ℕ} (lam : HCParameter p q) : Prop :=
  HasLinearCoset lam ∧ IsCompactDominant lam ∧ IsCrossRegular lam
/-- Regular half-integral Harish-Chandra parameter for equal-parity dual pairs (Paul 1998). -/
def IsMetaplecticEvenHC {p q : ℕ} (lam : HCParameter p q) : Prop :=
  IsHalfIntegralHC lam ∧ IsCompactDominant lam ∧ IsCrossRegular lam
/-- Regular integral Harish-Chandra parameter for opposite-parity dual pairs (Paul 2000). -/
def IsMetaplecticOddHC {p q : ℕ} (lam : HCParameter p q) : Prop :=
  IsIntegralHC lam ∧ IsCompactDominant lam ∧ IsCrossRegular lam

/-- Decidability of linear coset parity. -/
scoped instance instDecidableLinearCoset {p q : ℕ} (lam : HCParameter p q) :
    Decidable (HasLinearCoset lam) :=
  inferInstanceAs (Decidable ((∀ i, lam.posCoord i ≡ ((p + q : ℕ) : ℤ) - 1 [ZMOD 2]) ∧
    (∀ j, lam.negCoord j ≡ ((p + q : ℕ) : ℤ) - 1 [ZMOD 2])))
/-- Decidability of half-integral parity. -/
scoped instance instDecidableHalfInt {p q : ℕ} (lam : HCParameter p q) :
    Decidable (IsHalfIntegralHC lam) :=
  inferInstanceAs (Decidable ((∀ i, lam.posCoord i ≡ 1 [ZMOD 2]) ∧
    (∀ j, lam.negCoord j ≡ 1 [ZMOD 2])))
/-- Decidability of integral parity. -/
scoped instance instDecidableIntHC {p q : ℕ} (lam : HCParameter p q) :
    Decidable (IsIntegralHC lam) :=
  inferInstanceAs (Decidable ((∀ i, lam.posCoord i ≡ 0 [ZMOD 2]) ∧
    (∀ j, lam.negCoord j ≡ 0 [ZMOD 2])))
/-- Decidability of cross-block root regularity. -/
scoped instance instDecidableCrossReg {p q : ℕ} (lam : HCParameter p q) :
    Decidable (IsCrossRegular lam) :=
  inferInstanceAs (Decidable (∀ (i : Fin p) (j : Fin q), lam.posCoord i ≠ lam.negCoord j))
/-- Decidability of compact chamber strict decrease. -/
scoped instance instDecidableCompactDom {p q : ℕ} (lam : HCParameter p q) :
    Decidable (IsCompactDominant lam) :=
  inferInstanceAs (Decidable ((∀ i₁ i₂, i₁ < i₂ → lam.posCoord i₂ < lam.posCoord i₁) ∧
    (∀ j₁ j₂, j₁ < j₂ → lam.negCoord j₂ < lam.negCoord j₁)))
/-- Decidability of full linear Harish-Chandra regularity. -/
scoped instance instDecidableRegularHC {p q : ℕ} (lam : HCParameter p q) :
    Decidable (IsRegularHC lam) :=
  inferInstanceAs (Decidable (HasLinearCoset lam ∧ IsCompactDominant lam ∧ IsCrossRegular lam))
/-- Decidability of even-parity metaplectic regularity. -/
scoped instance instDecidableMetaEven {p q : ℕ} (lam : HCParameter p q) :
    Decidable (IsMetaplecticEvenHC lam) :=
  inferInstanceAs (Decidable (IsHalfIntegralHC lam ∧ IsCompactDominant lam ∧ IsCrossRegular lam))
/-- Decidability of odd-parity metaplectic regularity. -/
scoped instance instDecidableMetaOdd {p q : ℕ} (lam : HCParameter p q) :
    Decidable (IsMetaplecticOddHC lam) :=
  inferInstanceAs (Decidable (IsIntegralHC lam ∧ IsCompactDominant lam ∧ IsCrossRegular lam))

/-- When $p + q$ is even, linear $U(p, q)$ coset parity coincides with half-integral parity. -/
theorem hasLinearCoset_iff_halfInt {p q : ℕ} (heven : Even (p + q)) (lam : HCParameter p q) :
    HasLinearCoset lam ↔ IsHalfIntegralHC lam := by
  rcases heven with ⟨k, hk⟩
  have hmod : (((p + q : ℕ) : ℤ) - 1) ≡ 1 [ZMOD 2] :=
    Int.modEq_iff_dvd.mpr ⟨-(k : ℤ) + 1, by omega⟩
  unfold HasLinearCoset IsHalfIntegralHC
  exact ⟨fun ⟨hA, hB⟩ => ⟨fun i => (hA i).trans hmod, fun j => (hB j).trans hmod⟩,
    fun ⟨hA, hB⟩ => ⟨fun i => (hA i).trans hmod.symm, fun j => (hB j).trans hmod.symm⟩⟩

/-- When $p + q$ is odd, linear $U(p, q)$ coset parity coincides with integral parity. -/
theorem hasLinearCoset_iff_intHC {p q : ℕ} (hodd : Odd (p + q)) (lam : HCParameter p q) :
    HasLinearCoset lam ↔ IsIntegralHC lam := by
  rcases hodd with ⟨k, hk⟩
  have hmod : (((p + q : ℕ) : ℤ) - 1) ≡ 0 [ZMOD 2] :=
    Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by omega⟩
  unfold HasLinearCoset IsIntegralHC
  exact ⟨fun ⟨hA, hB⟩ => ⟨fun i => (hA i).trans hmod, fun j => (hB j).trans hmod⟩,
    fun ⟨hA, hB⟩ => ⟨fun i => (hA i).trans hmod.symm, fun j => (hB j).trans hmod.symm⟩⟩

/-- Kudla character shift adding $s$ uniformly to all doubled coordinates of $\lambda$. -/
def kudlaShift {p q : ℕ} (lam : HCParameter p q) (s : ℤ) : HCParameter p q :=
  ⟨fun i => lam.posCoord i + s, fun j => lam.negCoord j + s⟩
@[scoped simp] theorem kudlaShift_posCoord {p q : ℕ} (lam : HCParameter p q) (s : ℤ) (i : Fin p) :
    (kudlaShift lam s).posCoord i = lam.posCoord i + s := rfl
@[scoped simp] theorem kudlaShift_negCoord {p q : ℕ} (lam : HCParameter p q) (s : ℤ) (j : Fin q) :
    (kudlaShift lam s).negCoord j = lam.negCoord j + s := rfl

/-- Shifting a regular integral parameter by an odd integer yields a regular half-integral
parameter, realizing Kudla's splitting from odd-rank linear $U(p, q)$ to $\widetilde{U}(p, q)$. -/
theorem isMetaEven_kudlaShift {p q : ℕ} {lam : HCParameter p q} {s : ℤ}
    (hlam : IsMetaplecticOddHC lam) (hs : s ≡ 1 [ZMOD 2]) :
    IsMetaplecticEvenHC (kudlaShift lam s) := by
  rcases hlam with ⟨⟨hA, hB⟩, ⟨hdomA, hdomB⟩, hcross⟩
  refine ⟨⟨fun i => by simpa using (hA i).add hs, fun j => by simpa using (hB j).add hs⟩,
    ⟨fun _ _ hi => add_lt_add_of_lt_of_le (hdomA hi) le_rfl,
     fun _ _ hj => add_lt_add_of_lt_of_le (hdomB hj) le_rfl⟩,
    fun i j heq => hcross i j (add_right_cancel heq)⟩

/-- Shifting a regular half-integral parameter by an odd integer yields a regular integral
parameter, realizing Kudla's splitting to opposite-parity targets $m = p + q + 1$. -/
theorem isMetaOdd_kudlaShift {p q : ℕ} {lam : HCParameter p q} {s : ℤ}
    (hlam : IsMetaplecticEvenHC lam) (hs : s ≡ 1 [ZMOD 2]) :
    IsMetaplecticOddHC (kudlaShift lam s) := by
  rcases hlam with ⟨⟨hA, hB⟩, ⟨hdomA, hdomB⟩, hcross⟩
  have htwo : (1 + 1 : ℤ) ≡ 0 [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨-1, rfl⟩
  refine ⟨⟨fun i => ((hA i).add hs).trans htwo, fun j => ((hB j).add hs).trans htwo⟩,
    ⟨fun _ _ hi => add_lt_add_of_lt_of_le (hdomA hi) le_rfl,
     fun _ _ hj => add_lt_add_of_lt_of_le (hdomB hj) le_rfl⟩,
    fun i j heq => hcross i j (add_right_cancel heq)⟩

/-- Number of noncompact root inversions $(i, j)$ where $A_i < B_j$. -/
def noncompactInversions {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  (((Finset.univ : Finset (Fin p)) ×ˢ (Finset.univ : Finset (Fin q))).filter
    (fun ij => lam.posCoord ij.1 < lam.negCoord ij.2)).card

/-- Noncompact Weyl chamber sign $(-1)^{\#\{(i, j) : A_i < B_j\}} \in \{\pm 1\}$. -/
def weylChamberSign {p q : ℕ} (lam : HCParameter p q) : ℤ := (-1 : ℤ) ^ noncompactInversions lam

/-- The noncompact Weyl chamber sign always has unit square. -/
theorem sq_weylChamberSign {p q : ℕ} (lam : HCParameter p q) :
    weylChamberSign lam * weylChamberSign lam = 1 := by
  unfold weylChamberSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Full doubled Weyl denominator product over all compact and noncompact roots of $U(p, q)$. -/
def weylDenomProd {p q : ℕ} (lam : HCParameter p q) : ℤ :=
  (∏ ii ∈ ((Finset.univ : Finset (Fin p)) ×ˢ (Finset.univ : Finset (Fin p))).filter
      (fun ii => ii.1 < ii.2), (lam.posCoord ii.1 - lam.posCoord ii.2)) *
    (∏ jj ∈ ((Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ : Finset (Fin q))).filter
      (fun jj => jj.1 < jj.2), (lam.negCoord jj.1 - lam.negCoord jj.2)) *
    (∏ ij ∈ (Finset.univ : Finset (Fin p)) ×ˢ (Finset.univ : Finset (Fin q)),
      (lam.posCoord ij.1 - lam.negCoord ij.2))

/-- For any compact-dominant parameter, the full Weyl denominator product is nonzero iff
the parameter is cross-regular across all noncompact root walls $A_i = B_j$. -/
theorem weylDenomProd_ne_zero_iff {p q : ℕ} {lam : HCParameter p q}
    (hdom : IsCompactDominant lam) : weylDenomProd lam ≠ 0 ↔ IsCrossRegular lam := by
  rcases hdom with ⟨hA, hB⟩
  have hprodA : (∏ ii ∈ ((Finset.univ : Finset (Fin p)) ×ˢ (Finset.univ : Finset (Fin p))).filter
      (fun ii => ii.1 < ii.2), (lam.posCoord ii.1 - lam.posCoord ii.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ii hii =>
      sub_ne_zero.mpr (ne_of_gt (hA (Finset.mem_filter.mp hii).2))
  have hprodB : (∏ jj ∈ ((Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ : Finset (Fin q))).filter
      (fun jj => jj.1 < jj.2), (lam.negCoord jj.1 - lam.negCoord jj.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun jj hjj =>
      sub_ne_zero.mpr (ne_of_gt (hB (Finset.mem_filter.mp hjj).2))
  unfold weylDenomProd IsCrossRegular
  rw [mul_ne_zero_iff, mul_ne_zero_iff]
  exact ⟨fun ⟨_, hc⟩ i j => sub_ne_zero.mp (Finset.prod_ne_zero_iff.mp hc (i, j) (by simp)),
    fun hc => ⟨⟨hprodA, hprodB⟩, Finset.prod_ne_zero_iff.mpr fun ij _ =>
      sub_ne_zero.mpr (hc ij.1 ij.2)⟩⟩

/-! ### Section 2: Alternating Chamber Blocks, Wall Bounds, and Central Half-Width -/

/-- Number of strictly positive compact-positive coordinates $A_i > 0$. -/
def posCountA {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun i => 0 < lam.posCoord i)).card
/-- Number of strictly negative compact-positive coordinates $A_i < 0$. -/
def negCountA {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun i => lam.posCoord i < 0)).card
/-- Number of zero compact-positive coordinates $A_i = 0$. -/
def zeroCountA {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun i => lam.posCoord i = 0)).card
/-- Number of strictly positive compact-negative coordinates $B_j > 0$. -/
def posCountB {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin q)).filter (fun j => 0 < lam.negCoord j)).card
/-- Number of strictly negative compact-negative coordinates $B_j < 0$. -/
def negCountB {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin q)).filter (fun j => lam.negCoord j < 0)).card
/-- Number of zero compact-negative coordinates $B_j = 0$. -/
def zeroCountB {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin q)).filter (fun j => lam.negCoord j = 0)).card

private theorem trichotomy_card_fin {n : ℕ} (f : Fin n → ℤ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => 0 < f i)).card +
      ((Finset.univ : Finset (Fin n)).filter (fun i => f i < 0)).card +
      ((Finset.univ : Finset (Fin n)).filter (fun i => f i = 0)).card = n := by
  let sPos := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < f i)
  let sNeg := (Finset.univ : Finset (Fin n)).filter (fun i => f i < 0)
  let sZero := (Finset.univ : Finset (Fin n)).filter (fun i => f i = 0)
  have hd12 : Disjoint sPos sNeg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd123 : Disjoint (sPos ∪ sNeg) sZero := Finset.disjoint_left.mpr fun i hi hz => by
    rw [Finset.mem_filter] at hz
    rcases Finset.mem_union.mp hi with h1 | h2
    · have hp := (Finset.mem_filter.mp h1).2
      omega
    · have hn := (Finset.mem_filter.mp h2).2
      omega
  have huniv : (sPos ∪ sNeg) ∪ sZero = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [sPos, sNeg, sZero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, huniv,
    Finset.card_univ, Fintype.card_fin]

/-- Exact sign-trichotomy partition of the $p$ compact-positive coordinates. -/
theorem posCountA_add_neg_add_zero {p q : ℕ} (lam : HCParameter p q) :
    posCountA lam + negCountA lam + zeroCountA lam = p := trichotomy_card_fin lam.posCoord

/-- Exact sign-trichotomy partition of the $q$ compact-negative coordinates. -/
theorem posCountB_add_neg_add_zero {p q : ℕ} (lam : HCParameter p q) :
    posCountB lam + negCountB lam + zeroCountB lam = q := trichotomy_card_fin lam.negCoord

/-- Half-integral parameters have no zero coordinates in either block. -/
theorem zeroCount_eq_zero_of_halfInt {p q : ℕ} {lam : HCParameter p q} (h : IsHalfIntegralHC lam) :
    zeroCountA lam = 0 ∧ zeroCountB lam = 0 := by
  rcases h with ⟨hA, hB⟩
  refine ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hz => ?_),
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hz => ?_)⟩
  · rcases Int.modEq_iff_dvd.mp (hz ▸ hA i) with ⟨k, hk⟩
    omega
  · rcases Int.modEq_iff_dvd.mp (hz ▸ hB j) with ⟨k, hk⟩
    omega

/-- Any compact-dominant and cross-regular parameter contains at most one zero coordinate. -/
theorem zeroCount_le_one_of_regular {p q : ℕ} {lam : HCParameter p q}
    (hdom : IsCompactDominant lam) (hcross : IsCrossRegular lam) :
    zeroCountA lam + zeroCountB lam ≤ 1 := by
  rcases hdom with ⟨hA, hB⟩
  have hleA : zeroCountA lam ≤ 1 := Finset.card_le_one.mpr fun _ hi₁ _ hi₂ =>
    hA.injective ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm)
  have hleB : zeroCountB lam ≤ 1 := Finset.card_le_one.mpr fun _ hj₁ _ hj₂ =>
    hB.injective ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
  by_cases hza : zeroCountA lam = 0
  · omega
  · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hza) with ⟨i₀, hi₀⟩
    have hzb : zeroCountB lam = 0 := Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun j _ hj =>
        hcross i₀ j ((Finset.mem_filter.mp hi₀).2.trans hj.symm))
    omega

/-- Maximal alternating chamber chain in either the positive or negative coordinate region. -/
structure ChamberBlock where
  /-- Largest-magnitude doubled coordinate at the head of this alternating chain. -/
  leadCoord : ℤ
  /-- Sign tag $+1$ (compact-positive) or $-1$ (compact-negative) of the leading entry. -/
  leadSign : ℤ
  /-- Number of alternating coordinates grouped into this maximal chain. -/
  chainLen : ℕ

@[scoped ext] theorem chamberBlock_ext {b₁ b₂ : ChamberBlock}
    (hc : b₁.leadCoord = b₂.leadCoord) (hs : b₁.leadSign = b₂.leadSign)
    (hl : b₁.chainLen = b₂.chainLen) : b₁ = b₂ := by
  cases b₁
  cases b₂
  congr

/-- Decidable equality on alternating chamber blocks. -/
scoped instance instDecidableEqBlock : DecidableEq ChamberBlock := fun b₁ b₂ =>
  if h : b₁.leadCoord = b₂.leadCoord ∧ b₁.leadSign = b₂.leadSign ∧ b₁.chainLen = b₂.chainLen then
    isTrue (chamberBlock_ext h.1 h.2.1 h.2.2)
  else isFalse fun heq => h ⟨heq ▸ rfl, heq ▸ rfl, heq ▸ rfl⟩

/-- Net compact-type surplus of a single alternating chain. -/
def blockNetSign (b : ChamberBlock) : ℤ := if b.chainLen % 2 = 1 then b.leadSign else 0

/-- Step extending the current maximal alternating chain or starting a fresh chain. -/
def extendAltBlocks (acc : ChamberBlock) (prevSign : ℤ) : List (ℤ × ℤ) → List ChamberBlock
  | [] => [acc]
  | x :: xs =>
      if x.2 = -prevSign then extendAltBlocks { acc with chainLen := acc.chainLen + 1 } x.2 xs
      else acc :: extendAltBlocks { leadCoord := x.1, leadSign := x.2, chainLen := 1 } x.2 xs

/-- Partition a list of signed coordinates $(c, \epsilon)$ into maximal alternating chains. -/
def groupAlternating : List (ℤ × ℤ) → List ChamberBlock
  | [] => []
  | x :: xs => extendAltBlocks { leadCoord := x.1, leadSign := x.2, chainLen := 1 } x.2 xs

private theorem sum_chainLen_extendAltBlocks (acc : ChamberBlock) (prevSign : ℤ)
    (xs : List (ℤ × ℤ)) :
    ((extendAltBlocks acc prevSign xs).map ChamberBlock.chainLen).sum =
      acc.chainLen + xs.length := by
  induction xs generalizing acc prevSign with
  | nil => simp [extendAltBlocks]
  | cons x xs ih =>
    unfold extendAltBlocks
    by_cases h : x.2 = -prevSign
    · simp only [h, ↓reduceIte, ih, List.length_cons]
      omega
    · simp only [h, ↓reduceIte, List.map_cons, List.sum_cons, ih, List.length_cons]
      omega

/-- The lengths of the maximal alternating chamber blocks sum to the input list length. -/
theorem sum_chainLen_groupAlternating (xs : List (ℤ × ℤ)) :
    ((groupAlternating xs).map ChamberBlock.chainLen).sum = xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    unfold groupAlternating
    rw [sum_chainLen_extendAltBlocks, List.length_cons]
    exact Nat.add_comm 1 xs.length

private theorem sum_netSign_extendAltBlocks (acc : ChamberBlock) (prevSign : ℤ)
    (hprev : (acc.chainLen % 2 = 1 ∧ prevSign = acc.leadSign) ∨
      (acc.chainLen % 2 = 0 ∧ prevSign = -acc.leadSign)) (xs : List (ℤ × ℤ)) :
    ((extendAltBlocks acc prevSign xs).map blockNetSign).sum =
      blockNetSign acc + (xs.map Prod.snd).sum := by
  induction xs generalizing acc prevSign with
  | nil => simp [extendAltBlocks]
  | cons x xs ih =>
    unfold extendAltBlocks
    by_cases h : x.2 = -prevSign
    · simp only [h, ↓reduceIte]
      have hnext : ((acc.chainLen + 1) % 2 = 1 ∧ -prevSign = acc.leadSign) ∨
          ((acc.chainLen + 1) % 2 = 0 ∧ -prevSign = -acc.leadSign) := by
        rcases hprev with ⟨hm, hp⟩ | ⟨hm, hp⟩
        · exact Or.inr ⟨by omega, by rw [hp]⟩
        · exact Or.inl ⟨by omega, by rw [hp, neg_neg]⟩
      have hstep : blockNetSign { acc with chainLen := acc.chainLen + 1 } =
          blockNetSign acc - prevSign := by
        unfold blockNetSign
        dsimp
        rcases hprev with ⟨hm, hp⟩ | ⟨hm, hp⟩
        · have hm1 : ¬ (acc.chainLen + 1) % 2 = 1 := by omega
          simp only [hm1, hm, ↓reduceIte, hp]
          ring
        · have hm1 : (acc.chainLen + 1) % 2 = 1 := by omega
          have hm0 : ¬ acc.chainLen % 2 = 1 := by omega
          simp only [hm1, hm0, ↓reduceIte, hp]
          ring
      rw [ih { acc with chainLen := acc.chainLen + 1 } (-prevSign) hnext, hstep,
        List.map_cons, List.sum_cons, h]
      ring
    · simp only [h, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih { leadCoord := x.1, leadSign := x.2, chainLen := 1 } x.2 (Or.inl ⟨rfl, rfl⟩)]
      rfl

/-- Summing the net signs of all maximal alternating blocks equals the signed sum of tags. -/
theorem sum_netSign_groupAlternating (xs : List (ℤ × ℤ)) :
    ((groupAlternating xs).map blockNetSign).sum = (xs.map Prod.snd).sum := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    unfold groupAlternating
    rw [sum_netSign_extendAltBlocks _ x.2 (Or.inl ⟨rfl, rfl⟩) xs]
    rfl

/-- Merged strictly positive coordinates of $\lambda$, sorted decreasingly with sign tags. -/
def posSortedEntries {p q : ℕ} (lam : HCParameter p q) : List (ℤ × ℤ) :=
  (((List.finRange p).filter (fun i => decide (0 < lam.posCoord i))).map
      (fun i => (lam.posCoord i, (1 : ℤ))) ++
    ((List.finRange q).filter (fun j => decide (0 < lam.negCoord j))).map
      (fun j => (lam.negCoord j, (-1 : ℤ)))).mergeSort (fun x y => decide (y.1 ≤ x.1))
/-- Merged strictly negative coordinates of $\lambda$, sorted decreasingly with sign tags. -/
def negSortedEntries {p q : ℕ} (lam : HCParameter p q) : List (ℤ × ℤ) :=
  (((List.finRange p).filter (fun i => decide (lam.posCoord i < 0))).map
      (fun i => (lam.posCoord i, (1 : ℤ))) ++
    ((List.finRange q).filter (fun j => decide (lam.negCoord j < 0))).map
      (fun j => (lam.negCoord j, (-1 : ℤ)))).mergeSort (fun x y => decide (y.1 ≤ x.1))
/-- Maximal alternating chamber blocks in the strictly positive region $> 0$ (Paul 1998 §3). -/
def posChamberBlocks {p q : ℕ} (lam : HCParameter p q) : List ChamberBlock :=
  groupAlternating (posSortedEntries lam)
/-- Maximal alternating chamber blocks in the strictly negative region $< 0$ (Paul 1998 §3). -/
def negChamberBlocks {p q : ℕ} (lam : HCParameter p q) : List ChamberBlock :=
  groupAlternating (negSortedEntries lam)

private theorem length_filter_finRange {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ((List.finRange n).filter (fun i => decide (P i))).length =
      ((Finset.univ : Finset (Fin n)).filter P).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

private theorem sum_snd_sorted_region {p q : ℕ} (fA : Fin p → ℤ) (fB : Fin q → ℤ)
    (PA : Fin p → Prop) (PB : Fin q → Prop) [DecidablePred PA] [DecidablePred PB] :
    (((((List.finRange p).filter (fun i => decide (PA i))).map (fun i => (fA i, (1 : ℤ))) ++
      ((List.finRange q).filter (fun j => decide (PB j))).map
        (fun j => (fB j, (-1 : ℤ)))).mergeSort (fun x y => decide (y.1 ≤ x.1))).map
      Prod.snd).sum =
      (((Finset.univ : Finset (Fin p)).filter PA).card : ℤ) -
        (((Finset.univ : Finset (Fin q)).filter PB).card : ℤ) := by
  have hperm := List.mergeSort_perm
    (((List.finRange p).filter (fun i => decide (PA i))).map (fun i => (fA i, (1 : ℤ))) ++
    ((List.finRange q).filter (fun j => decide (PB j))).map (fun j => (fB j, (-1 : ℤ))))
    (fun a b => decide (b.1 ≤ a.1))
  rw [(hperm.map Prod.snd).sum_eq, List.map_append, List.sum_append, List.map_map, List.map_map]
  have hconst : ∀ {α : Type} (c : ℤ) (l : List α),
      (l.map (fun _ => c)).sum = (l.length : ℤ) * c := by
    intro α c l
    induction l with
    | nil => simp
    | cons _ tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      ring
  have hc1 : (Prod.snd ∘ fun i : Fin p => (fA i, (1 : ℤ))) = fun _ => (1 : ℤ) := rfl
  have hc2 : (Prod.snd ∘ fun j : Fin q => (fB j, (-1 : ℤ))) = fun _ => (-1 : ℤ) := rfl
  rw [hc1, hc2, hconst, hconst, length_filter_finRange, length_filter_finRange]
  ring

/-- The chain lengths of the positive chamber blocks sum to $p_+ + q_+$. -/
theorem sum_chainLen_posChamberBlocks {p q : ℕ} (lam : HCParameter p q) :
    ((posChamberBlocks lam).map ChamberBlock.chainLen).sum = posCountA lam + posCountB lam := by
  unfold posChamberBlocks posSortedEntries posCountA posCountB
  rw [sum_chainLen_groupAlternating, List.length_mergeSort, List.length_append,
    List.length_map, List.length_map, length_filter_finRange, length_filter_finRange]

/-- The chain lengths of the negative chamber blocks sum to $p_- + q_-$. -/
theorem sum_chainLen_negChamberBlocks {p q : ℕ} (lam : HCParameter p q) :
    ((negChamberBlocks lam).map ChamberBlock.chainLen).sum = negCountA lam + negCountB lam := by
  unfold negChamberBlocks negSortedEntries negCountA negCountB
  rw [sum_chainLen_groupAlternating, List.length_mergeSort, List.length_append,
    List.length_map, List.length_map, length_filter_finRange, length_filter_finRange]

/-- The net block signs of the positive chamber blocks sum to $p_+ - q_+$. -/
theorem sum_netSign_posChamberBlocks {p q : ℕ} (lam : HCParameter p q) :
    ((posChamberBlocks lam).map blockNetSign).sum = (posCountA lam : ℤ) - (posCountB lam : ℤ) := by
  unfold posChamberBlocks posSortedEntries posCountA posCountB
  rw [sum_netSign_groupAlternating]
  exact sum_snd_sorted_region lam.posCoord lam.negCoord
    (fun i => 0 < lam.posCoord i) (fun j => 0 < lam.negCoord j)

/-- The net block signs of the negative chamber blocks sum to $p_- - q_-$. -/
theorem sum_netSign_negChamberBlocks {p q : ℕ} (lam : HCParameter p q) :
    ((negChamberBlocks lam).map blockNetSign).sum = (negCountA lam : ℤ) - (negCountB lam : ℤ) := by
  unfold negChamberBlocks negSortedEntries negCountA negCountB
  rw [sum_netSign_groupAlternating]
  exact sum_snd_sorted_region lam.posCoord lam.negCoord
    (fun i => lam.posCoord i < 0) (fun j => lam.negCoord j < 0)

/-- Paul's positive signature bound $k_+(\lambda) = \#\{A_i \ge 0\} + \#\{B_j \le 0\}$. -/
def wallLowerPos {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun i => 0 ≤ lam.posCoord i)).card +
    ((Finset.univ : Finset (Fin q)).filter (fun j => lam.negCoord j ≤ 0)).card

/-- Paul's negative signature bound $l_+(\lambda) = \#\{A_i \le 0\} + \#\{B_j \ge 0\}$. -/
def wallLowerNeg {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun i => lam.posCoord i ≤ 0)).card +
    ((Finset.univ : Finset (Fin q)).filter (fun j => 0 ≤ lam.negCoord j)).card

private theorem card_nonneg_eq_pos_add_zero {n : ℕ} (f : Fin n → ℤ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => 0 ≤ f i)).card =
      ((Finset.univ : Finset (Fin n)).filter (fun i => 0 < f i)).card +
        ((Finset.univ : Finset (Fin n)).filter (fun i => f i = 0)).card := by
  have hd : Disjoint ((Finset.univ : Finset (Fin n)).filter (fun i => 0 < f i))
      ((Finset.univ : Finset (Fin n)).filter (fun i => f i = 0)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  omega

/-- Decomposition of $k_+(\lambda)$ into strict sign counts and zero-wall counts. -/
theorem wallLowerPos_eq {p q : ℕ} (lam : HCParameter p q) :
    wallLowerPos lam = posCountA lam + negCountB lam + zeroCountA lam + zeroCountB lam := by
  have hneg : ((Finset.univ : Finset (Fin q)).filter (fun j => lam.negCoord j ≤ 0)).card =
      negCountB lam + zeroCountB lam := by
    simpa [negCountB, zeroCountB] using card_nonneg_eq_pos_add_zero (fun j => -lam.negCoord j)
  unfold wallLowerPos posCountA zeroCountA
  rw [card_nonneg_eq_pos_add_zero, hneg]
  omega

/-- Decomposition of $l_+(\lambda)$ into strict sign counts and zero-wall counts. -/
theorem wallLowerNeg_eq {p q : ℕ} (lam : HCParameter p q) :
    wallLowerNeg lam = negCountA lam + posCountB lam + zeroCountA lam + zeroCountB lam := by
  have hneg : ((Finset.univ : Finset (Fin p)).filter (fun i => lam.posCoord i ≤ 0)).card =
      negCountA lam + zeroCountA lam := by
    simpa [negCountA, zeroCountA] using card_nonneg_eq_pos_add_zero (fun i => -lam.posCoord i)
  unfold wallLowerNeg posCountB zeroCountB
  rw [hneg, card_nonneg_eq_pos_add_zero]
  omega

/-- Exact identity $k_+(\lambda) + l_+(\lambda) = p + q + z_A(\lambda) + z_B(\lambda)$. -/
theorem wallLower_sum {p q : ℕ} (lam : HCParameter p q) :
    wallLowerPos lam + wallLowerNeg lam = p + q + zeroCountA lam + zeroCountB lam := by
  have hA := posCountA_add_neg_add_zero lam
  have hB := posCountB_add_neg_add_zero lam
  rw [wallLowerPos_eq, wallLowerNeg_eq]
  omega

/-- Predicate recording that both $\pm(2t + 1)$ appear in the compact-positive block $A$. -/
def HasCentralPairA {p q : ℕ} (lam : HCParameter p q) (t : ℕ) : Prop :=
  (∃ i : Fin p, lam.posCoord i = 2 * (t : ℤ) + 1) ∧
    (∃ i : Fin p, lam.posCoord i = -(2 * (t : ℤ) + 1))
/-- Predicate recording that both $\pm(2t + 1)$ appear in the compact-negative block $B$. -/
def HasCentralPairB {p q : ℕ} (lam : HCParameter p q) (t : ℕ) : Prop :=
  (∃ j : Fin q, lam.negCoord j = 2 * (t : ℤ) + 1) ∧
    (∃ j : Fin q, lam.negCoord j = -(2 * (t : ℤ) + 1))
/-- Decidability of central pair membership in block $A$. -/
scoped instance instDecidableCentralA {p q : ℕ} (lam : HCParameter p q) (t : ℕ) :
    Decidable (HasCentralPairA lam t) :=
  inferInstanceAs (Decidable ((∃ i, lam.posCoord i = 2 * (t : ℤ) + 1) ∧
    (∃ i, lam.posCoord i = -(2 * (t : ℤ) + 1))))
/-- Decidability of central pair membership in block $B$. -/
scoped instance instDecidableCentralB {p q : ℕ} (lam : HCParameter p q) (t : ℕ) :
    Decidable (HasCentralPairB lam t) :=
  inferInstanceAs (Decidable ((∃ j, lam.negCoord j = 2 * (t : ℤ) + 1) ∧
    (∃ j, lam.negCoord j = -(2 * (t : ℤ) + 1))))
/-- Maximal contiguous half-width $c_A(\lambda)$ of symmetric odd integers $\pm(2t + 1)$ in $A$. -/
def centralHalfWidthA {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.range p).filter (fun k => ∀ t < k + 1, HasCentralPairA lam t)).card
/-- Maximal contiguous half-width $c_B(\lambda)$ of symmetric odd integers $\pm(2t + 1)$ in $B$. -/
def centralHalfWidthB {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.range q).filter (fun k => ∀ t < k + 1, HasCentralPairB lam t)).card
/-- Monochromatic central symmetric half-width $c_0(\lambda) = c_A(\lambda) + c_B(\lambda)$. -/
def centralHalfWidth {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  centralHalfWidthA lam + centralHalfWidthB lam

/-- Cross-regularity forces at least one of $c_A(\lambda)$ and $c_B(\lambda)$ to vanish. -/
theorem centralHalfWidth_disjoint {p q : ℕ} {lam : HCParameter p q} (hcross : IsCrossRegular lam) :
    centralHalfWidthA lam = 0 ∨ centralHalfWidthB lam = 0 := by
  by_cases hA : centralHalfWidthA lam = 0
  · exact Or.inl hA
  · right
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hA) with ⟨k, hk⟩
    rcases ((Finset.mem_filter.mp hk).2 0 (Nat.zero_lt_succ k)).1 with ⟨i₀, hi₀⟩
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun m _ hm => ?_)
    rcases (hm 0 (Nat.zero_lt_succ m)).1 with ⟨j₀, hj₀⟩
    exact hcross i₀ j₀ (hi₀.trans hj₀.symm)

private theorem contiguous_mem_of_lt {N : ℕ} {P : ℕ → Prop} [DecidablePred P] {t : ℕ}
    (ht : t < ((Finset.range N).filter (fun k => ∀ s < k + 1, P s)).card) : P t := by
  set S := (Finset.range N).filter (fun k => ∀ s < k + 1, P s)
  have hdown : ∀ a b : ℕ, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb => by
    rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, fun s hs => hb.2 s (by omega)⟩
  have htmem : t ∈ S := by
    by_contra hxnot
    have hss : S ⊆ Finset.range t := fun y hy => Finset.mem_range.mpr (by
      by_contra hge
      exact hxnot (hdown t y (by omega) hy))
    have hc := Finset.card_le_card hss
    rw [Finset.card_range] at hc
    omega
  exact (Finset.mem_filter.mp htmem).2 t (Nat.lt_succ_self t)

private theorem split_central_pos {n : ℕ} (f : Fin n → ℤ) (hf : Function.Injective f)
    (hodd : ∀ i : Fin n, f i ≡ 1 [ZMOD 2]) (c : ℕ)
    (hc : ∀ t < c, ∃ i : Fin n, f i = 2 * (t : ℤ) + 1) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => 2 * (c : ℤ) < f i)).card + c =
      ((Finset.univ : Finset (Fin n)).filter (fun i => 0 < f i)).card := by
  let sOuter := (Finset.univ : Finset (Fin n)).filter (fun i => 2 * (c : ℤ) < f i)
  let sInner := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < f i ∧ f i < 2 * (c : ℤ))
  have hdisj : Disjoint sOuter sInner := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : sOuter ∪ sInner = (Finset.univ : Finset (Fin n)).filter (fun i => 0 < f i) := by
    ext i
    simp only [sOuter, sInner, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | ⟨h1, _⟩)
      · omega
      · exact h1
    · intro hpos
      have hne : f i ≠ 2 * (c : ℤ) := fun heq => by
        rcases Int.modEq_iff_dvd.mp (heq ▸ hodd i) with ⟨k, hk⟩
        omega
      omega
  have hcardInner : sInner.card = c := by
    have himg : sInner.image f = (Finset.range c).image (fun t : ℕ => 2 * (t : ℤ) + 1) := by
      ext v
      simp only [sInner, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      refine ⟨?_, fun ⟨t, ht, hv⟩ => by
        rcases hc t ht with ⟨i, hi⟩
        exact ⟨i, ⟨by omega, by omega⟩, hi.trans hv⟩⟩
      rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      rcases Int.modEq_iff_dvd.mp (hodd i) with ⟨k, hk⟩
      exact ⟨(-k).toNat, by omega, by omega⟩
    have hinjf : Set.InjOn f sInner := fun _ _ _ _ h => hf h
    have hinjt : Set.InjOn (fun t : ℕ => 2 * (t : ℤ) + 1) (Finset.range c) := by
      intro t₁ _ t₂ _ heq
      dsimp at heq
      omega
    rw [← Finset.card_image_of_injOn hinjf, himg, Finset.card_image_of_injOn hinjt,
      Finset.card_range]
  calc sOuter.card + c = sOuter.card + sInner.card := by rw [hcardInner]
    _ = (sOuter ∪ sInner).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((Finset.univ : Finset (Fin n)).filter (fun i => 0 < f i)).card := by rw [hunion]

/-- First-occurrence positive coordinate $r_{\min}(\lambda)$ outside the central symmetric block. -/
def firstOccPos {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter
      (fun i => 2 * (centralHalfWidthA lam : ℤ) < lam.posCoord i)).card +
    ((Finset.univ : Finset (Fin q)).filter
      (fun j => lam.negCoord j < -(2 * (centralHalfWidthB lam : ℤ)))).card

/-- First-occurrence negative coordinate $s_{\min}(\lambda)$ outside the central symmetric block. -/
def firstOccNeg {p q : ℕ} (lam : HCParameter p q) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter
      (fun i => lam.posCoord i < -(2 * (centralHalfWidthA lam : ℤ)))).card +
    ((Finset.univ : Finset (Fin q)).filter
      (fun j => 2 * (centralHalfWidthB lam : ℤ) < lam.negCoord j)).card

/-- Minimum target unitary rank $m_{\min}(\lambda) = r_{\min}(\lambda) + s_{\min}(\lambda)$. -/
def minTargetRank {p q : ℕ} (lam : HCParameter p q) : ℕ := firstOccPos lam + firstOccNeg lam

private theorem neg_odd_of_odd {x : ℤ} (h : x ≡ 1 [ZMOD 2]) : -x ≡ 1 [ZMOD 2] := by
  rcases Int.modEq_iff_dvd.mp h with ⟨k, hk⟩
  exact Int.modEq_iff_dvd.mpr ⟨1 - k, by omega⟩

/-- Adding $c_0(\lambda)$ hyperbolic planes to $r_{\min}(\lambda)$ recovers $p_+ + q_-$. -/
theorem firstOccPos_add_central {p q : ℕ} {lam : HCParameter p q} (hlam : IsMetaplecticEvenHC lam) :
    firstOccPos lam + centralHalfWidth lam = posCountA lam + negCountB lam := by
  rcases hlam with ⟨⟨hoddA, hoddB⟩, ⟨hdomA, hdomB⟩, _⟩
  have hA := split_central_pos lam.posCoord hdomA.injective hoddA (centralHalfWidthA lam)
    (fun _ ht => (contiguous_mem_of_lt ht).1)
  have hBneg : ((Finset.univ : Finset (Fin q)).filter
      (fun j => lam.negCoord j < -(2 * (centralHalfWidthB lam : ℤ)))).card +
      centralHalfWidthB lam = negCountB lam := by
    have haux := split_central_pos (fun j => -lam.negCoord j)
      (fun _ _ h => hdomB.injective (neg_inj.mp h)) (fun j => neg_odd_of_odd (hoddB j))
      (centralHalfWidthB lam) (fun _ ht => by
        rcases (contiguous_mem_of_lt ht).2 with ⟨j, hj⟩
        exact ⟨j, by omega⟩)
    simpa [negCountB, lt_neg] using haux
  unfold firstOccPos centralHalfWidth posCountA
  omega

/-- Adding $c_0(\lambda)$ hyperbolic planes to $s_{\min}(\lambda)$ recovers $p_- + q_+$. -/
theorem firstOccNeg_add_central {p q : ℕ} {lam : HCParameter p q} (hlam : IsMetaplecticEvenHC lam) :
    firstOccNeg lam + centralHalfWidth lam = negCountA lam + posCountB lam := by
  rcases hlam with ⟨⟨hoddA, hoddB⟩, ⟨hdomA, hdomB⟩, _⟩
  have hAneg : ((Finset.univ : Finset (Fin p)).filter
      (fun i => lam.posCoord i < -(2 * (centralHalfWidthA lam : ℤ)))).card +
      centralHalfWidthA lam = negCountA lam := by
    have haux := split_central_pos (fun i => -lam.posCoord i)
      (fun _ _ h => hdomA.injective (neg_inj.mp h)) (fun i => neg_odd_of_odd (hoddA i))
      (centralHalfWidthA lam) (fun _ ht => by
        rcases (contiguous_mem_of_lt ht).2 with ⟨i, hi⟩
        exact ⟨i, by omega⟩)
    simpa [negCountA, lt_neg] using haux
  have hB := split_central_pos lam.negCoord hdomB.injective hoddB (centralHalfWidthB lam)
    (fun _ ht => (contiguous_mem_of_lt ht).1)
  unfold firstOccNeg centralHalfWidth posCountB
  omega

/-- Paul's minimum-rank identity $m_{\min}(\lambda) + 2 c_0(\lambda) = p + q$ (Paul 1998 §3). -/
theorem minTargetRank_add_two_central {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) :
    minTargetRank lam + 2 * centralHalfWidth lam = p + q := by
  have hpos := firstOccPos_add_central hlam
  have hneg := firstOccNeg_add_central hlam
  have hz := zeroCount_eq_zero_of_halfInt hlam.1
  have hA := posCountA_add_neg_add_zero lam
  have hB := posCountB_add_neg_add_zero lam
  unfold minTargetRank
  omega

/-! ### Section 3: Blattner Minimal $K$-Types and Fock Vacuum Shift Dominance -/

/-- Doubled Blattner minimal $K$-type coordinate $2 \mu_{+, i}(\lambda)$ on the $U(p)$ block. -/
def doubledBlattnerPos {p q : ℕ} (lam : HCParameter p q) (i : Fin p) : ℤ :=
  lam.posCoord i + ((q : ℤ) - (p : ℤ) + 1) +
    2 * ((i : ℤ) - (((Finset.univ : Finset (Fin q)).filter
      (fun j => lam.posCoord i < lam.negCoord j)).card : ℤ))

/-- Doubled Blattner minimal $K$-type coordinate $2 \mu_{-, j}(\lambda)$ on the $U(q)$ block. -/
def doubledBlattnerNeg {p q : ℕ} (lam : HCParameter p q) (j : Fin q) : ℤ :=
  lam.negCoord j + ((p : ℤ) - (q : ℤ) + 1) +
    2 * ((j : ℤ) - (((Finset.univ : Finset (Fin p)).filter
      (fun i => lam.negCoord j < lam.posCoord i)).card : ℤ))

/-- Under half-integral parity and equal rank $r + s = p + q$, the doubled Blattner shift
$2 \mu_{+, i}(\lambda) - (r - s)$ is always an even integer. -/
theorem doubledBlattner_even_shift {p q r s : ℕ} {lam : HCParameter p q}
    (hlam : IsHalfIntegralHC lam) (hrs : r + s = p + q) (i : Fin p) :
    2 ∣ (doubledBlattnerPos lam i - ((r : ℤ) - (s : ℤ))) := by
  rcases Int.modEq_iff_dvd.mp (hlam.1 i) with ⟨k, hk⟩
  unfold doubledBlattnerPos
  exact ⟨-k + (q : ℤ) + (i : ℤ) - (r : ℤ) -
    (((Finset.univ : Finset (Fin q)).filter
      (fun j => lam.posCoord i < lam.negCoord j)).card : ℤ) + 1, by omega⟩

private theorem odd_strictAnti_gap {n : ℕ} (A : Fin n → ℤ) (hodd : ∀ i, A i ≡ 1 [ZMOD 2])
    (hdom : StrictAnti A) {i₁ i₂ : Fin n} (hle : i₁ ≤ i₂) :
    2 * ((i₂ : ℤ) - (i₁ : ℤ)) ≤ A i₁ - A i₂ := by
  suffices hind : ∀ m : ℕ, (hm : m < n) → (i₁ : ℕ) ≤ m →
      2 * ((m : ℤ) - (i₁ : ℤ)) ≤ A i₁ - A ⟨m, hm⟩ from hind i₂.1 i₂.2 hle
  intro m
  induction m with
  | zero =>
    intro hm hi
    have hfin : i₁ = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
    subst hfin
    simp
  | succ m ih =>
    intro hm hi
    rcases eq_or_lt_of_le hi with heq | hlt
    · have hfin : i₁ = ⟨m + 1, hm⟩ := Fin.ext heq
      subst hfin
      simp
    · have hprev := ih (Nat.lt_of_succ_lt hm) (Nat.le_of_lt_succ hlt)
      have hltA : A ⟨m + 1, hm⟩ < A ⟨m, Nat.lt_of_succ_lt hm⟩ :=
        hdom (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      rcases Int.modEq_iff_dvd.mp (hodd ⟨m, Nat.lt_of_succ_lt hm⟩) with ⟨k₁, hk₁⟩
      rcases Int.modEq_iff_dvd.mp (hodd ⟨m + 1, hm⟩) with ⟨k₂, hk₂⟩
      omega

/-- Compact $U(p)$-dominance (antitonicity) of the Blattner minimal $K$-type. -/
theorem antitone_doubledBlattnerPos {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) : Antitone (doubledBlattnerPos lam) := by
  intro i₁ i₂ hle
  have hgap := odd_strictAnti_gap lam.posCoord hlam.1.1 hlam.2.1.1 hle
  have hAi : lam.posCoord i₂ ≤ lam.posCoord i₁ := hlam.2.1.1.antitone hle
  have hB :
      ((Finset.univ : Finset (Fin q)).filter (fun j => lam.posCoord i₁ < lam.negCoord j)).card ≤
      ((Finset.univ : Finset (Fin q)).filter (fun j => lam.posCoord i₂ < lam.negCoord j)).card :=
    Finset.card_le_card fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt hAi (Finset.mem_filter.mp hj).2⟩
  unfold doubledBlattnerPos
  omega

/-- Compact $U(q)$-dominance (antitonicity) of the Blattner minimal $K$-type. -/
theorem antitone_doubledBlattnerNeg {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) : Antitone (doubledBlattnerNeg lam) := by
  intro j₁ j₂ hle
  have hgap := odd_strictAnti_gap lam.negCoord hlam.1.2 hlam.2.1.2 hle
  have hBj : lam.negCoord j₂ ≤ lam.negCoord j₁ := hlam.2.1.2.antitone hle
  have hA :
      ((Finset.univ : Finset (Fin p)).filter (fun i => lam.negCoord j₁ < lam.posCoord i)).card ≤
      ((Finset.univ : Finset (Fin p)).filter (fun i => lam.negCoord j₂ < lam.posCoord i)).card :=
    Finset.card_le_card fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt hBj (Finset.mem_filter.mp hi).2⟩
  unfold doubledBlattnerNeg
  omega

/-- Equal-rank target signature $(r_0(\lambda), s_0(\lambda)) = (p_+ + q_-, p_- + q_+)$. -/
def equalRankSig {p q : ℕ} (lam : HCParameter p q) : ℕ × ℕ :=
  (posCountA lam + negCountB lam, negCountA lam + posCountB lam)

/-- On the positive compact region $A_i > 0$, the Blattner minimal $K$-type dominates the Fock
vacuum shift $r_0(\lambda) - s_0(\lambda)$. -/
theorem fock_vacuum_le_blattnerPos {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) {i : Fin p} (hi : 0 < lam.posCoord i) :
    ((equalRankSig lam).1 : ℤ) - ((equalRankSig lam).2 : ℤ) ≤ doubledBlattnerPos lam i := by
  rcases hlam with ⟨⟨hoddA, hoddB⟩, ⟨hdomA, _⟩, _⟩
  have hcB : ((Finset.univ : Finset (Fin q)).filter
      (fun j => lam.posCoord i < lam.negCoord j)).card ≤ posCountB lam :=
    Finset.card_le_card fun _ hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hi (Finset.mem_filter.mp hj).2⟩
  let sPos := (Finset.univ : Finset (Fin p)).filter (fun k => 0 < lam.posCoord k)
  have hne : sPos.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  set imax := sPos.max' hne
  have himax_pos : 0 < lam.posCoord imax := (Finset.mem_filter.mp (Finset.max'_mem sPos hne)).2
  have hgap : 2 * ((imax : ℤ) - (i : ℤ)) ≤ lam.posCoord i - lam.posCoord imax :=
    odd_strictAnti_gap lam.posCoord hoddA hdomA
      (Finset.le_max' sPos i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  have hsPos_le : posCountA lam ≤ (imax : ℕ) + 1 := by
    have hss : sPos.image Fin.val ⊆ Finset.range ((imax : ℕ) + 1) := fun m hm => by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' sPos k hk))
    calc posCountA lam = (sPos.image Fin.val).card :=
          (Finset.card_image_of_injOn fun _ _ _ _ h => Fin.ext h).symm
      _ ≤ (Finset.range ((imax : ℕ) + 1)).card := Finset.card_le_card hss
      _ = (imax : ℕ) + 1 := Finset.card_range _
  have hz := zeroCount_eq_zero_of_halfInt ⟨hoddA, hoddB⟩
  have hsumA := posCountA_add_neg_add_zero lam
  have hsumB := posCountB_add_neg_add_zero lam
  unfold equalRankSig doubledBlattnerPos posCountB at *
  omega

/-! ### Section 4: Equal-Rank Mod-4 Witt Splitting, Classification, and Conservation -/

/-- Finite set of all target unitary signatures $(r, s)$ of total rank $r + s = m$. -/
def equalRankSigs (m : ℕ) : Finset (ℕ × ℕ) := Finset.antidiagonal m
@[scoped simp] theorem mem_equalRankSigs (m : ℕ) (rs : ℕ × ℕ) :
    rs ∈ equalRankSigs m ↔ rs.1 + rs.2 = m := Finset.mem_antidiagonal
@[scoped simp] theorem card_equalRankSigs (m : ℕ) :
    (equalRankSigs m).card = m + 1 := Finset.Nat.card_antidiagonal m
/-- For any equal-rank signature $r + s = p + q$, $(r - s) - (p - q) = 2(q - s)$ is even. -/
theorem even_sig_diff_of_equal_sum {p q r s : ℕ} (h : r + s = p + q) :
    2 ∣ (((r : ℤ) - (s : ℤ)) - ((p : ℤ) - (q : ℤ))) := ⟨(q : ℤ) - (s : ℤ), by omega⟩
/-- Equal-rank signatures in the primary Witt discriminant class $r - s \equiv p - q \pmod 4$. -/
def evenWittSigs (p q : ℕ) : Finset (ℕ × ℕ) :=
  (equalRankSigs (p + q)).filter
    (fun rs => ((rs.1 : ℤ) - (rs.2 : ℤ)) ≡ ((p : ℤ) - (q : ℤ)) [ZMOD 4])
/-- Equal-rank signatures in the complementary Witt class $r - s \equiv p - q + 2 \pmod 4$. -/
def oddWittSigs (p q : ℕ) : Finset (ℕ × ℕ) :=
  (equalRankSigs (p + q)).filter
    (fun rs => ((rs.1 : ℤ) - (rs.2 : ℤ)) ≡ ((p : ℤ) - (q : ℤ)) + 2 [ZMOD 4])

/-- The two mod-4 Witt signature classes on equal rank $p + q$ are disjoint. -/
theorem disjoint_evenWittSigs_odd (p q : ℕ) : Disjoint (evenWittSigs p q) (oddWittSigs p q) := by
  unfold evenWittSigs oddWittSigs
  rw [Finset.disjoint_filter]
  intro _ _ h0 h2
  rcases Int.modEq_iff_dvd.mp (h2.symm.trans h0) with ⟨k, hk⟩
  omega

/-- Every equal-rank signature lies in either the $0 \pmod 4$ or $2 \pmod 4$ Witt class. -/
theorem union_evenWittSigs_odd (p q : ℕ) :
    evenWittSigs p q ∪ oddWittSigs p q = equalRankSigs (p + q) := by
  ext rs
  simp only [evenWittSigs, oddWittSigs, Finset.mem_union, Finset.mem_filter, mem_equalRankSigs]
  refine ⟨fun h => ?_, fun hsum => ?_⟩
  · rcases h with ⟨hs, _⟩ | ⟨hs, _⟩
    · exact hs
    · exact hs
  · rcases even_sig_diff_of_equal_sum hsum with ⟨d, hd⟩
    rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨hsum, Int.modEq_iff_dvd.mpr ⟨-k, by omega⟩⟩
    · exact Or.inr ⟨hsum, Int.modEq_iff_dvd.mpr ⟨-k, by omega⟩⟩

/-- The primary Witt class on equal rank is always nonempty since $(p, q)$ belongs to it. -/
theorem evenWittSigs_nonempty (p q : ℕ) : (evenWittSigs p q).Nonempty :=
  ⟨(p, q), Finset.mem_filter.mpr ⟨mem_equalRankSigs (p + q) (p, q) |>.mpr rfl, Int.ModEq.rfl⟩⟩

/-- Whenever $1 \le p + q$, the complementary mod-4 Witt class on equal rank is also nonempty. -/
theorem oddWittSigs_nonempty {p q : ℕ} (hn : 1 ≤ p + q) : (oddWittSigs p q).Nonempty := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      exact ⟨(1, q'), Finset.mem_filter.mpr
        ⟨(mem_equalRankSigs _ _).mpr (by omega), Int.modEq_iff_dvd.mpr ⟨0, by omega⟩⟩⟩
  | succ p' =>
    exact ⟨(p', q + 1), Finset.mem_filter.mpr
      ⟨(mem_equalRankSigs _ _).mpr (by omega), Int.modEq_iff_dvd.mpr ⟨1, by omega⟩⟩⟩

/-- Paul's unified wall-chamber bounds $k_+(\lambda) \le r$ and $l_+(\lambda) \le s$. -/
def SatisfiesChamberBounds {p q : ℕ} (lam : HCParameter p q) (r s : ℕ) : Prop :=
  wallLowerPos lam ≤ r ∧ wallLowerNeg lam ≤ s
/-- Decidability of Paul's wall-chamber signature bounds. -/
scoped instance instDecidableChamberBounds {p q : ℕ} (lam : HCParameter p q) (r s : ℕ) :
    Decidable (SatisfiesChamberBounds lam r s) :=
  inferInstanceAs (Decidable (wallLowerPos lam ≤ r ∧ wallLowerNeg lam ≤ s))
/-- Paul's equal-rank Howe theta admissibility predicate on $r + s = p + q$ (Paul 1998 Thm. 4.5). -/
def EqualRankAdmissible {p q : ℕ} (lam : HCParameter p q) (r s : ℕ) : Prop :=
  IsMetaplecticEvenHC lam ∧ r + s = p + q ∧ SatisfiesChamberBounds lam r s
/-- Decidability of equal-rank Howe theta admissibility. -/
scoped instance instDecidableEqualAdm {p q : ℕ} (lam : HCParameter p q) (r s : ℕ) :
    Decidable (EqualRankAdmissible lam r s) :=
  inferInstanceAs (Decidable (IsMetaplecticEvenHC lam ∧ r + s = p + q ∧
    SatisfiesChamberBounds lam r s))
/-- Finite set of equal-rank signatures admitting a Howe theta lift of $\pi_\lambda$. -/
def admissibleEqualSigs {p q : ℕ} (lam : HCParameter p q) : Finset (ℕ × ℕ) :=
  (equalRankSigs (p + q)).filter (fun rs => EqualRankAdmissible lam rs.1 rs.2)

/-- Complete equal-rank classification theorem (Paul 1998 Thm. 4.5): $(r, s)$ is equal-rank
admissible if and only if $(r, s) = (p_+ + q_-, p_- + q_+)$. -/
theorem equalRankAdmissible_iff {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) (r s : ℕ) :
    EqualRankAdmissible lam r s ↔ (r, s) = equalRankSig lam := by
  have hz := zeroCount_eq_zero_of_halfInt hlam.1
  have hwPos : wallLowerPos lam = (equalRankSig lam).1 := by
    rw [wallLowerPos_eq, hz.1, hz.2]
    rfl
  have hwNeg : wallLowerNeg lam = (equalRankSig lam).2 := by
    rw [wallLowerNeg_eq, hz.1, hz.2]
    rfl
  have hsumSig : (equalRankSig lam).1 + (equalRankSig lam).2 = p + q := by
    have hsum := wallLower_sum lam
    rw [hwPos, hwNeg, hz.1, hz.2] at hsum
    omega
  unfold EqualRankAdmissible SatisfiesChamberBounds
  rw [hwPos, hwNeg]
  refine ⟨fun ⟨_, _, _, _⟩ => Prod.ext (by omega) (by omega), fun heq => ?_⟩
  rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
  exact ⟨hlam, hsumSig, le_rfl, le_rfl⟩

/-- For every regular half-integral parameter, the set of admissible equal-rank signatures is
the singleton of $\mathrm{equalRankSig}(\lambda)$ of exact cardinality $1$. -/
theorem card_admissibleEqualSigs {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) :
    admissibleEqualSigs lam = {equalRankSig lam} ∧ (admissibleEqualSigs lam).card = 1 := by
  have heq : admissibleEqualSigs lam = {equalRankSig lam} := by
    ext rs
    simp only [admissibleEqualSigs, Finset.mem_filter, mem_equalRankSigs, Finset.mem_singleton,
      equalRankAdmissible_iff hlam rs.1 rs.2]
    refine ⟨fun ⟨_, h⟩ => h, fun hrs => ⟨?_, hrs⟩⟩
    subst hrs
    have hz := zeroCount_eq_zero_of_halfInt hlam.1
    have hA := posCountA_add_neg_add_zero lam
    have hB := posCountB_add_neg_add_zero lam
    unfold equalRankSig
    omega
  exact ⟨heq, by rw [heq, Finset.card_singleton]⟩

/-- Signature jump identity $(r_0(\lambda) - s_0(\lambda)) - (p - q) = 2(q_- - p_-)$. -/
theorem equalRankSig_diff_formula {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) :
    (((equalRankSig lam).1 : ℤ) - ((equalRankSig lam).2 : ℤ)) - ((p : ℤ) - (q : ℤ)) =
      2 * ((negCountB lam : ℤ) - (negCountA lam : ℤ)) := by
  have hz := zeroCount_eq_zero_of_halfInt hlam.1
  have hA := posCountA_add_neg_add_zero lam
  have hB := posCountB_add_neg_add_zero lam
  unfold equalRankSig
  omega

/-- Primary minimal first-occurrence signature $(r_{\min}(\lambda), s_{\min}(\lambda))$. -/
def primaryFirstSig {p q : ℕ} (lam : HCParameter p q) : ℕ × ℕ := (firstOccPos lam, firstOccNeg lam)
/-- Complementary minimal Witt-tower signature of rank $p + q + 2 + 2 c_0(\lambda)$. -/
def compFirstSig {p q : ℕ} (lam : HCParameter p q) : ℕ × ℕ :=
  ((equalRankSig lam).1 + centralHalfWidth lam + 2, (equalRankSig lam).2 + centralHalfWidth lam)
/-- Minimal Witt signature $(r_+(\lambda), s_+(\lambda))$ in $r_+ - s_+ \equiv p - q \pmod 4$. -/
def evenWittFirstSig {p q : ℕ} (lam : HCParameter p q) : ℕ × ℕ :=
  if (negCountA lam + negCountB lam) % 2 = 0 then primaryFirstSig lam else compFirstSig lam
/-- Minimal Witt signature $(r_-(\lambda), s_-(\lambda))$ in
$r_- - s_- \equiv p - q + 2 \pmod 4$. -/
def oddWittFirstSig {p q : ℕ} (lam : HCParameter p q) : ℕ × ℕ :=
  if (negCountA lam + negCountB lam) % 2 = 0 then compFirstSig lam else primaryFirstSig lam

/-- Both mod-4 Witt first-occurrence signatures satisfy their respective mod-4 congruences and
are strictly distinct. -/
theorem wittFirstSigs_mod4_and_ne {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) :
    (((evenWittFirstSig lam).1 : ℤ) - ((evenWittFirstSig lam).2 : ℤ)) ≡
        ((p : ℤ) - (q : ℤ)) [ZMOD 4] ∧
      (((oddWittFirstSig lam).1 : ℤ) - ((oddWittFirstSig lam).2 : ℤ)) ≡
        ((p : ℤ) - (q : ℤ)) + 2 [ZMOD 4] ∧
      evenWittFirstSig lam ≠ oddWittFirstSig lam := by
  have hpos := firstOccPos_add_central hlam
  have hneg := firstOccNeg_add_central hlam
  have hdiff := equalRankSig_diff_formula hlam
  unfold evenWittFirstSig oddWittFirstSig primaryFirstSig compFirstSig equalRankSig at *
  by_cases hpar : (negCountA lam + negCountB lam) % 2 = 0
  · simp only [hpar, ↓reduceIte]
    refine ⟨Int.modEq_iff_dvd.mpr ⟨-((negCountB lam : ℤ) - (negCountA lam : ℤ)) / 2, by omega⟩,
      Int.modEq_iff_dvd.mpr ⟨-((negCountB lam : ℤ) - (negCountA lam : ℤ)) / 2, by omega⟩,
      fun heq => ?_⟩
    have hc1 := congrArg Prod.fst heq
    have hc2 := congrArg Prod.snd heq
    dsimp at hc1 hc2
    omega
  · simp only [hpar, ↓reduceIte]
    refine ⟨Int.modEq_iff_dvd.mpr
        ⟨-(((negCountB lam : ℤ) - (negCountA lam : ℤ) + 1) / 2), by omega⟩,
      Int.modEq_iff_dvd.mpr ⟨-((negCountB lam : ℤ) - (negCountA lam : ℤ) - 1) / 2, by omega⟩,
      fun heq => ?_⟩
    have hc1 := congrArg Prod.fst heq
    have hc2 := congrArg Prod.snd heq
    dsimp at hc1 hc2
    omega

/-- Paul's Witt-tower conservation identity (Paul 1998 Thm. 6.1): the sum of minimal target
ranks across the two complementary mod-4 Witt classes equals $2(p + q) + 2$. -/
theorem paul_conservation_sum {p q : ℕ} {lam : HCParameter p q} (hlam : IsMetaplecticEvenHC lam) :
    ((evenWittFirstSig lam).1 + (evenWittFirstSig lam).2) +
      ((oddWittFirstSig lam).1 + (oddWittFirstSig lam).2) = 2 * (p + q) + 2 := by
  have hm := minTargetRank_add_two_central hlam
  have hz := zeroCount_eq_zero_of_halfInt hlam.1
  have hA := posCountA_add_neg_add_zero lam
  have hB := posCountB_add_neg_add_zero lam
  unfold evenWittFirstSig oddWittFirstSig primaryFirstSig compFirstSig equalRankSig at *
  unfold minTargetRank at hm
  by_cases hpar : (negCountA lam + negCountB lam) % 2 = 0
  · simp only [hpar, ↓reduceIte]
    omega
  · simp only [hpar, ↓reduceIte]
    omega

/-- Equal-rank Witt dichotomy: both mod-4 Witt towers cannot simultaneously have rank
at most $p + q$. -/
theorem paul_equal_rank_dichotomy {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) :
    ¬ ((evenWittFirstSig lam).1 + (evenWittFirstSig lam).2 ≤ p + q ∧
        (oddWittFirstSig lam).1 + (oddWittFirstSig lam).2 ≤ p + q) := by
  have hcons := paul_conservation_sum hlam
  omega

/-! ### Section 5: Almost-Equal-Rank Classification ($m = n + 1$) and Kudla Persistence -/

/-- Zero-free chamber condition $z_A(\lambda) = 0$ and $z_B(\lambda) = 0$ (strict central gap). -/
def IsZeroFreeHC {p q : ℕ} (lam : HCParameter p q) : Prop :=
  zeroCountA lam = 0 ∧ zeroCountB lam = 0
/-- Zero-wall condition $z_A(\lambda) + z_B(\lambda) = 1$ (origin coordinate present). -/
def HasZeroWallHC {p q : ℕ} (lam : HCParameter p q) : Prop := zeroCountA lam + zeroCountB lam = 1
/-- Decidability of the zero-free chamber condition. -/
scoped instance instDecidableZeroFree {p q : ℕ} (lam : HCParameter p q) :
    Decidable (IsZeroFreeHC lam) :=
  inferInstanceAs (Decidable (zeroCountA lam = 0 ∧ zeroCountB lam = 0))
/-- Decidability of the zero-wall condition. -/
scoped instance instDecidableZeroWall {p q : ℕ} (lam : HCParameter p q) :
    Decidable (HasZeroWallHC lam) :=
  inferInstanceAs (Decidable (zeroCountA lam + zeroCountB lam = 1))

/-- Every regular integral parameter is either strictly zero-free or lies on a single zero wall. -/
theorem zeroFree_or_zeroWall {p q : ℕ} {lam : HCParameter p q} (hlam : IsMetaplecticOddHC lam) :
    IsZeroFreeHC lam ∨ HasZeroWallHC lam := by
  have hle := zeroCount_le_one_of_regular hlam.2.1 hlam.2.2
  unfold IsZeroFreeHC HasZeroWallHC
  omega

/-- Paul's almost-equal-rank Howe admissibility predicate on $r + s = p + q + 1$ (Paul 2000). -/
def AlmostEqualAdmissible {p q : ℕ} (lam : HCParameter p q) (r s : ℕ) : Prop :=
  IsMetaplecticOddHC lam ∧ r + s = p + q + 1 ∧ SatisfiesChamberBounds lam r s
/-- Decidability of almost-equal-rank Howe theta admissibility. -/
scoped instance instDecidableAlmostAdm {p q : ℕ} (lam : HCParameter p q) (r s : ℕ) :
    Decidable (AlmostEqualAdmissible lam r s) :=
  inferInstanceAs (Decidable (IsMetaplecticOddHC lam ∧ r + s = p + q + 1 ∧
    SatisfiesChamberBounds lam r s))
/-- Finite set of almost-equal-rank signatures ($r + s = p + q + 1$) admitting a Howe lift. -/
def admissibleAlmostSigs {p q : ℕ} (lam : HCParameter p q) : Finset (ℕ × ℕ) :=
  (equalRankSigs (p + q + 1)).filter (fun rs => AlmostEqualAdmissible lam rs.1 rs.2)

/-- Almost-equal-rank classification in the zero-free chamber (Paul 2000 Thm. 2.7): $(r, s)$ is
admissible on $r + s = p + q + 1$ iff $(r, s) = (r_0 + 1, s_0)$ or $(r, s) = (r_0, s_0 + 1)$. -/
theorem almostEqual_iff_of_zeroFree {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticOddHC lam) (hzf : IsZeroFreeHC lam) (r s : ℕ) :
    AlmostEqualAdmissible lam r s ↔
      (r, s) = ((equalRankSig lam).1 + 1, (equalRankSig lam).2) ∨
        (r, s) = ((equalRankSig lam).1, (equalRankSig lam).2 + 1) := by
  have hwPos : wallLowerPos lam = (equalRankSig lam).1 := by
    rw [wallLowerPos_eq, hzf.1, hzf.2]
    rfl
  have hwNeg : wallLowerNeg lam = (equalRankSig lam).2 := by
    rw [wallLowerNeg_eq, hzf.1, hzf.2]
    rfl
  have hsum : (equalRankSig lam).1 + (equalRankSig lam).2 = p + q := by
    have hs := wallLower_sum lam
    rw [hwPos, hwNeg, hzf.1, hzf.2] at hs
    omega
  unfold AlmostEqualAdmissible SatisfiesChamberBounds
  rw [hwPos, hwNeg]
  refine ⟨fun ⟨_, _, _, _⟩ => ?_, fun h => ?_⟩
  · by_cases hreq : r = (equalRankSig lam).1
    · exact Or.inr (Prod.ext hreq (by omega))
    · exact Or.inl (Prod.ext (by omega) (by omega))
  · rcases h with h1 | h2
    · rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩
      exact ⟨hlam, by omega, by omega, by omega⟩
    · rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
      exact ⟨hlam, by omega, by omega, by omega⟩

/-- In the zero-free chamber, the Finset of admissible almost-equal-rank signatures has card $2$. -/
theorem card_almostSigs_of_zeroFree {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticOddHC lam) (hzf : IsZeroFreeHC lam) :
    (admissibleAlmostSigs lam).card = 2 := by
  let sig₁ := ((equalRankSig lam).1 + 1, (equalRankSig lam).2)
  let sig₂ := ((equalRankSig lam).1, (equalRankSig lam).2 + 1)
  have hsum : (equalRankSig lam).1 + (equalRankSig lam).2 = p + q := by
    have hs := wallLower_sum lam
    rw [wallLowerPos_eq, wallLowerNeg_eq, hzf.1, hzf.2] at hs
    unfold equalRankSig
    omega
  have hs1 : sig₁.1 + sig₁.2 = p + q + 1 := by
    dsimp [sig₁]
    omega
  have hs2 : sig₂.1 + sig₂.2 = p + q + 1 := by
    dsimp [sig₂]
    omega
  have heq : admissibleAlmostSigs lam = {sig₁, sig₂} := by
    ext rs
    simp only [admissibleAlmostSigs, Finset.mem_filter, mem_equalRankSigs, Finset.mem_insert,
      Finset.mem_singleton, almostEqual_iff_of_zeroFree hlam hzf rs.1 rs.2]
    refine ⟨fun ⟨_, h⟩ => h, fun h => ?_⟩
    rcases h with rfl | rfl
    · exact ⟨hs1, Or.inl rfl⟩
    · exact ⟨hs2, Or.inr rfl⟩
  have hne : sig₁ ≠ sig₂ := fun h => by
    have hc := congrArg Prod.fst h
    dsimp [sig₁, sig₂] at hc
    omega
  rw [heq, Finset.card_pair hne]

/-- Almost-equal-rank classification on the zero wall (Paul 2000 Thm. 3.6): admissibility on
$r + s = p + q + 1$ collapses to the unique signature $(p_+ + q_- + 1, p_- + q_+ + 1)$. -/
theorem almostEqual_iff_of_zeroWall {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticOddHC lam) (hzw : HasZeroWallHC lam) (r s : ℕ) :
    AlmostEqualAdmissible lam r s ↔
      (r, s) = ((equalRankSig lam).1 + 1, (equalRankSig lam).2 + 1) := by
  unfold HasZeroWallHC at hzw
  have hwPos : wallLowerPos lam = (equalRankSig lam).1 + 1 := by
    rw [wallLowerPos_eq]
    unfold equalRankSig
    omega
  have hwNeg : wallLowerNeg lam = (equalRankSig lam).2 + 1 := by
    rw [wallLowerNeg_eq]
    unfold equalRankSig
    omega
  have hsum : (equalRankSig lam).1 + (equalRankSig lam).2 + 1 = p + q := by
    have hs := wallLower_sum lam
    rw [hwPos, hwNeg] at hs
    omega
  unfold AlmostEqualAdmissible SatisfiesChamberBounds
  rw [hwPos, hwNeg]
  refine ⟨fun ⟨_, _, _, _⟩ => Prod.ext (by omega) (by omega), fun heq => ?_⟩
  rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
  exact ⟨hlam, by omega, by omega, by omega⟩

/-- On the zero wall, the Finset of admissible almost-equal-rank signatures has cardinality $1$. -/
theorem card_almostSigs_of_zeroWall {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticOddHC lam) (hzw : HasZeroWallHC lam) :
    (admissibleAlmostSigs lam).card = 1 := by
  let sig := ((equalRankSig lam).1 + 1, (equalRankSig lam).2 + 1)
  have hsum : (equalRankSig lam).1 + (equalRankSig lam).2 + 1 = p + q := by
    unfold HasZeroWallHC at hzw
    have hA := posCountA_add_neg_add_zero lam
    have hB := posCountB_add_neg_add_zero lam
    unfold equalRankSig
    omega
  have hs1 : sig.1 + sig.2 = p + q + 1 := by
    dsimp [sig]
    omega
  have heq : admissibleAlmostSigs lam = {sig} := by
    ext rs
    simp only [admissibleAlmostSigs, Finset.mem_filter, mem_equalRankSigs, Finset.mem_singleton,
      almostEqual_iff_of_zeroWall hlam hzw rs.1 rs.2]
    refine ⟨fun ⟨_, h⟩ => h, fun h => ?_⟩
    subst h
    exact ⟨hs1, rfl⟩
  rw [heq, Finset.card_singleton]

/-- Kudla Witt-tower hyperbolic-plane persistence under adding $t$ copies of $U(1, 1)$. -/
theorem kudla_hyperbolic_persistence {p q r s : ℕ} {lam : HCParameter p q}
    (hb : SatisfiesChamberBounds lam r s) (t : ℕ) :
    SatisfiesChamberBounds lam (r + t) (s + t) ∧
      ((r + t : ℕ) : ℤ) - ((s + t : ℕ) : ℤ) = (r : ℤ) - (s : ℤ) :=
  ⟨⟨Nat.le_add_right_of_le hb.1, Nat.le_add_right_of_le hb.2⟩, by omega⟩

/-! ### Section 6: Higher-Rank Ground Producers ($U(2, 2)$ and $U(3, 2)$) -/

/-- Closed regular parameter $(7/2, 3/2, -1/2, -5/2)$ on $U(2, 2)$ realizing $(4, 0)$. -/
def holomorphicQuarticParam : HCParameter 2 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 7 else 3, fun j => if (j : ℕ) = 0 then -1 else -5⟩
/-- Closed regular parameter $(7/2, 1/2, 5/2, -3/2)$ on $U(2, 2)$ realizing $(3, 1)$. -/
def interleavedQuarticParam : HCParameter 2 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 7 else 1, fun j => if (j : ℕ) = 0 then 5 else -3⟩
/-- Closed regular parameter $(1/2, -1/2, 5/2, -7/2)$ on $U(2, 2)$ with $m_{\min} = 2$. -/
def centralQuarticParam : HCParameter 2 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 1 else -1, fun j => if (j : ℕ) = 0 then 5 else -7⟩
/-- Closed regular parameter $(5/2, -7/2, 1/2, -1/2)$ on $U(2, 2)$ with central pair in $B$. -/
def centralNegQuarticParam : HCParameter 2 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 5 else -7, fun j => if (j : ℕ) = 0 then 1 else -1⟩
/-- Closed regular zero-free integral parameter $(3, 1, -2, 2, -1)$ on $U(3, 2)$. -/
def zeroFreeQuinticParam : HCParameter 3 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 6 else if (i : ℕ) = 1 then 2 else -4,
   fun j => if (j : ℕ) = 0 then 4 else -2⟩
/-- Closed regular zero-wall integral parameter $(3, 0, -2, 2, -1)$ on $U(3, 2)$ ($0 \in A$). -/
def zeroWallQuinticParam : HCParameter 3 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 6 else if (i : ℕ) = 1 then 0 else -4,
   fun j => if (j : ℕ) = 0 then 4 else -2⟩
/-- Closed regular zero-wall integral parameter $(3, 2, -1, 0, -2)$ on $U(3, 2)$ ($0 \in B$). -/
def zeroWallNegQuinticParam : HCParameter 3 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 6 else if (i : ℕ) = 1 then 4 else -2,
   fun j => if (j : ℕ) = 0 then 0 else -4⟩

/-- Closed maximal alternating positive chamber block of length $3$ on $U(2, 2)$. -/
def quarticAltBlock : ChamberBlock := ⟨7, 1, 3⟩
/-- Closed maximal alternating positive chamber block of length $2$ on $U(3, 2)$. -/
def quinticPairBlock : ChamberBlock := ⟨6, 1, 2⟩
/-- Companion evaluation inhabiting half-integral parity, integral parity, and chamber bounds. -/
theorem eval_basePredicates :
    IsHalfIntegralHC holomorphicQuarticParam ∧ IsIntegralHC zeroFreeQuinticParam ∧
      SatisfiesChamberBounds holomorphicQuarticParam 4 0 := by decide
/-- Companion evaluation exercising all fields and predicates on the holomorphic quartic
parameter. -/
theorem eval_holomorphicQuartic :
    holomorphicQuarticParam.posCoord 0 = 7 ∧ holomorphicQuarticParam.negCoord 0 = -1 ∧
      IsRegularHC holomorphicQuarticParam ∧ EqualRankAdmissible holomorphicQuarticParam 4 0 := by
  decide
/-- Companion evaluation exercising even-parity regularity and $(3, 1)$ admissibility. -/
theorem eval_interleavedQuartic :
    IsRegularHC interleavedQuarticParam ∧ IsMetaplecticEvenHC interleavedQuarticParam ∧
      EqualRankAdmissible interleavedQuarticParam 3 1 := by decide
/-- Companion evaluation exercising compact-positive central symmetry and $m_{\min} = 2$. -/
theorem eval_centralQuartic :
    IsMetaplecticEvenHC centralQuarticParam ∧ HasCentralPairA centralQuarticParam 0 ∧
      minTargetRank centralQuarticParam = 2 := by decide
/-- Companion evaluation inhabiting compact-negative central symmetry at $t = 0$. -/
theorem eval_centralNegQuartic :
    IsMetaplecticEvenHC centralNegQuarticParam ∧ HasCentralPairB centralNegQuarticParam 0 ∧
      centralHalfWidthB centralNegQuarticParam = 1 := by decide
/-- Companion evaluation inhabiting linear regularity, odd-parity metaplectic regularity,
zero-free condition, and almost-equal-rank admissibility on $U(3, 2)$. -/
theorem eval_zeroFreeQuintic :
    IsRegularHC zeroFreeQuinticParam ∧ IsMetaplecticOddHC zeroFreeQuinticParam ∧
      IsZeroFreeHC zeroFreeQuinticParam ∧ AlmostEqualAdmissible zeroFreeQuinticParam 4 2 := by
  decide
/-- Companion evaluation inhabiting the zero-wall condition on both quintic zero-wall producers. -/
theorem eval_zeroWallQuintics :
    HasZeroWallHC zeroWallQuinticParam ∧ AlmostEqualAdmissible zeroWallQuinticParam 3 3 ∧
      HasZeroWallHC zeroWallNegQuinticParam ∧
      AlmostEqualAdmissible zeroWallNegQuinticParam 4 2 := by decide
/-- Companion evaluation exercising all three fields of the alternating block carrier. -/
theorem eval_chamberBlocks :
    quarticAltBlock.leadCoord = 7 ∧ quarticAltBlock.leadSign = 1 ∧
      quinticPairBlock.chainLen = 2 ∧
      groupAlternating [(7, 1), (5, -1), (1, 1)] = [quarticAltBlock] := by decide

/-! ### Section 7: Sharpness and Counterexample Theorems -/

/-- Exact vanishing count on equal rank: for every regular half-integral parameter on $U(p, q)$,
exactly $p + q$ of the $p + q + 1$ equal-rank signatures fail equal-rank admissibility. -/
theorem card_vanishing_equalRankSigs {p q : ℕ} {lam : HCParameter p q}
    (hlam : IsMetaplecticEvenHC lam) :
    ((equalRankSigs (p + q)).filter (fun rs => ¬ EqualRankAdmissible lam rs.1 rs.2)).card =
      p + q := by
  have hd : Disjoint (admissibleEqualSigs lam)
      ((equalRankSigs (p + q)).filter (fun rs => ¬ EqualRankAdmissible lam rs.1 rs.2)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hun : admissibleEqualSigs lam ∪
      ((equalRankSigs (p + q)).filter (fun rs => ¬ EqualRankAdmissible lam rs.1 rs.2)) =
      equalRankSigs (p + q) := by
    ext rs
    simp only [admissibleEqualSigs, Finset.mem_union, Finset.mem_filter]
    by_cases ha : EqualRankAdmissible lam rs.1 rs.2
    · simp [ha]
    · simp [ha]
  have hsum : (admissibleEqualSigs lam).card +
      ((equalRankSigs (p + q)).filter (fun rs => ¬ EqualRankAdmissible lam rs.1 rs.2)).card =
      p + q + 1 := by
    rw [← Finset.card_union_of_disjoint hd, hun, card_equalRankSigs]
  have hc := (card_admissibleEqualSigs hlam).2
  omega

/-- Concrete $U(2, 2)$ vanishing sharpness across all four non-admissible signatures. -/
theorem quartic_four_vanishing_sigs :
    ¬ EqualRankAdmissible holomorphicQuarticParam 3 1 ∧
      ¬ EqualRankAdmissible holomorphicQuarticParam 2 2 ∧
      ¬ EqualRankAdmissible holomorphicQuarticParam 1 3 ∧
      ¬ EqualRankAdmissible holomorphicQuarticParam 0 4 := by decide
/-- Singular wall-collision parameter $(5/2, 1/2, 5/2, -3/2)$ on $U(2, 2)$ where $A_0 = B_0 = 5$. -/
def singularWallParam : HCParameter 2 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 5 else 1, fun j => if (j : ℕ) = 0 then 5 else -3⟩
/-- Sharpness of cross-regularity: noncompact wall collision forces zero Weyl product. -/
theorem not_isRegular_singularWall :
    HasLinearCoset singularWallParam ∧ IsCompactDominant singularWallParam ∧
      ¬ IsCrossRegular singularWallParam ∧ weylDenomProd singularWallParam = 0 := by decide
/-- Wrong-coset parameter $(3, 1, 2, -1)$ on $U(2, 2)$ with even doubled coordinates. -/
def wrongCosetParam : HCParameter 2 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 6 else 2, fun j => if (j : ℕ) = 0 then 4 else -2⟩
/-- Sharpness of $\mathbb{Z} + (n - 1)/2$ coset parity on $U(2, 2)$. -/
theorem not_isRegular_wrongCoset :
    IsCompactDominant wrongCosetParam ∧ IsCrossRegular wrongCosetParam ∧
      ¬ HasLinearCoset wrongCosetParam ∧ ¬ IsRegularHC wrongCosetParam := by decide
/-- Non-dominant parameter $(1/2, 5/2, 3/2, -3/2)$ on $U(2, 2)$ violating $A_0 > A_1$. -/
def nonDominantParam : HCParameter 2 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 1 else 5, fun j => if (j : ℕ) = 0 then 3 else -3⟩
/-- Sharpness of compact chamber dominance on $U(2, 2)$. -/
theorem not_isRegular_nonDominant :
    HasLinearCoset nonDominantParam ∧ IsCrossRegular nonDominantParam ∧
      ¬ IsCompactDominant nonDominantParam ∧ ¬ IsRegularHC nonDominantParam := by decide

/-- Ground rational coordinate and inversion evaluation on the holomorphic quartic parameter. -/
theorem eval_quartic_ratCoords_inversions :
    ratPosCoord holomorphicQuarticParam 0 = 7 / 2 ∧
      ratNegCoord holomorphicQuarticParam 0 = -1 / 2 ∧
      noncompactInversions holomorphicQuarticParam = 0 := by
  refine ⟨?_, ?_, by decide⟩
  · norm_num [ratPosCoord, holomorphicQuarticParam]
  · norm_num [ratNegCoord, holomorphicQuarticParam]

/-- Ground sorted-entry and alternating-extension evaluation on quartic and quintic witnesses. -/
theorem eval_quartic_sorted_and_extend :
    (posSortedEntries holomorphicQuarticParam).length = 2 ∧
      (negSortedEntries holomorphicQuarticParam).length = 2 ∧
      extendAltBlocks quinticPairBlock 1 [] = [quinticPairBlock] := by
  refine ⟨?_, ?_, rfl⟩
  · simp [posSortedEntries, holomorphicQuarticParam, List.finRange_succ]
  · simp [negSortedEntries, holomorphicQuarticParam, List.finRange_succ]

/-- Ground primary and complementary Witt first-occurrence evaluation on $U(2, 2)$. -/
theorem eval_quartic_firstSigs :
    primaryFirstSig holomorphicQuarticParam = (4, 0) ∧
      compFirstSig holomorphicQuarticParam = (6, 0) := by decide

/-- Ground positive clause witnesses for the three boundary regularity parameters. -/
theorem eval_boundary_param_clauses :
    HasLinearCoset singularWallParam ∧ IsCompactDominant wrongCosetParam ∧
      HasLinearCoset nonDominantParam := by decide

end RepresentationTheory.WeilRepresentation.EqualRankChamber
