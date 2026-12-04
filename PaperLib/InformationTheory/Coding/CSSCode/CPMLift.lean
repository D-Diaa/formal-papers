/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CSSCode.TannerGraph

/-!
# Circulant Permutation Matrix Lifts of CSS Codes

This module formalizes $P \times P$ circulant permutation matrices $\Pi^s$ over
$\mathbb{Z}/P\mathbb{Z}$ and $P$-fold circulant permutation matrix (CPM) lifts
$H^{\mathrm{lift}}$ of parity-check matrices $H \in R^{\rho \times \kappa}$, with all results
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Replacing each entry $H_{r, c}$ by the $P \times P$ block $H_{r, c} \Pi^{s(r, c)}$ preserves
$(J, L)$-regularity and short-cycle structure over any type with zero, and over $\mathbb{F}_2$
reduces CSS orthogonality $H_X^{\mathrm{lift}} (H_Z^{\mathrm{lift}})^{\mathsf T} = 0$ and
low-weight coset-support exclusion to explicit linear relations over $\mathbb{Z}/P\mathbb{Z}$ and
its quotient groups.

## Main definitions

* `Matrix.cpmMatrix`: $P \times P$ circulant permutation matrix $\Pi^s$ over `ZMod P`.
* `Matrix.cpmLift`: $P$-fold CPM lift of a parity-check matrix `H : Matrix ρ κ R`.
* `Matrix.sixCycleSignedSum`: signed CPM-exponent sum around a base $6$-cycle tuple.
* `Matrix.cosetLiftSupport`, `Matrix.cosetLiftIndicator`: lift-coordinate coset support and its
  indicator vector.

## Main results

* `Matrix.cpmMatrix_zero`, `Matrix.cpmMatrix_transpose`, `Matrix.cpmMatrix_mul`,
  `Matrix.cpmMatrix_mul_transpose`, `Matrix.cpmMatrix_add_self_zmod_two`,
  `Matrix.cpmMatrix_eq_iff`: algebraic calculus of circulant permutation matrices.
* `Matrix.IsRegularParityCheck.cpmLift`: preservation of `(J, L)`-regularity under CPM lifts.
* `Matrix.cpmLift_mul_transpose_apply`, `Matrix.commutes_cpmLift`: sufficient shared-column
  shift-difference criterion for a pair of $P$-fold CPM lifts to form a commuting binary CSS code.
* `Matrix.cpmLift_six_cycle_closes_iff`, `Matrix.cpmLift_not_hasFourCycle`,
  `Matrix.cpmLift_no_six_cycles_iff`, `Matrix.eight_le_egirth_cpmLift_iff`,
  `Matrix.eight_le_egirth_cpmLift`, `Matrix.eight_le_girth_cpmLift`,
  `Matrix.egirth_cpmLift_eq_six_of_not_hasFourCycle`: $4$-cycle avoidance, signed-sum
  characterization of $6$-cycles, and bipartite girth bounds `8 ≤ egirth` and `8 ≤ girth`.
* `Matrix.hammingNorm_cosetLiftIndicator`,
  `Matrix.cpmLift_mulVec_cosetLiftIndicator_row_eq_zero_iff`,
  `Matrix.quotientAddGroup_mk_sub_eq_of_cpmLift_mulVec_eq_zero`,
  `Matrix.not_cpmLift_mulVec_cosetLiftIndicator_eq_zero_of_cycle`: Hamming weight
  `T.card * Nat.card K`, row-level quotient congruence in `(ZMod P) ⧸ K`, and cycle-sum
  obstruction to kernel membership.
* `Matrix.c6LiftNonzero_isRegular`, `Matrix.eight_le_egirth_c6LiftNonzero`,
  `Matrix.egirth_c6LiftZero`, `Matrix.cosetWitnessLift_commutes`,
  `Matrix.eight_le_egirth_cosetWitnessLiftX`, `Matrix.cosetWitnessCycle_not_mulVec_eq_zero`,
  `Matrix.cosetWitnessUntwisted_mulVec_eq_zero`, `Matrix.cosetWitnessUntwisted_hammingNorm`:
  concrete `P = 3` binary CPM lift witnesses over `ZMod 2`.

## References

* P. Panteleev and G. Kalachev, *Degenerate Quantum LDPC Codes With Good Finite Length
  Performance*, Quantum **5** (2021), 585, `doi:10.22331/q-2021-11-22-585`.
* A. Dehghan and A. H. Banihashemi, *On the Tanner Graph Cycle Distribution of Random LDPC,
  Random Protograph-Based LDPC, and Random Quasi-Cyclic LDPC Code Ensembles*, IEEE Trans. Inform.
  Theory **64** (2018), no. 6, 4438–4451, `doi:10.1109/TIT.2018.2805906`.
* S. Lin and D. J. Costello, *Error Control Coding*, 2nd ed., Pearson Prentice Hall, 2004,
  `ISBN 978-0-13-042672-7`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, `ISBN 978-0-521-78280-7`.
* P. O. Vontobel and R. Koetter, *Graph-Cover Decoding and Finite-Length Analysis of
  Message-Passing Iterative Decoding of LDPC Codes*, `doi:10.48550/arXiv.cs/0512078` (2005).

## Tags

circulant permutation matrix, quasi-cyclic code, CSS code, Tanner graph, girth, coset obstruction
-/

public section

open scoped Finset Matrix

namespace Matrix

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x hx
  decide

private lemma sum_eq_add_of_pair {κ M : Type*} [Fintype κ] [AddCommMonoid M]
    (f : κ → M) {P : κ → Prop} {a b : κ} (hab : a ≠ b)
    (hsupp : ∀ c, P c ↔ c = a ∨ c = b) (hf : ∀ c, ¬ P c → f c = 0) :
    ∑ c : κ, f c = f a + f b := by
  refine Fintype.sum_eq_add a b hab fun c ⟨hca, hcb⟩ ↦ hf c fun hc ↦ ?_
  rcases (hsupp c).mp hc with rfl | rfl
  · exact hca rfl
  · exact hcb rfl

/-! ### Circulant permutation matrices -/

section CPMMatrix

/-- The `P × P` circulant permutation matrix `Π^s` over `R` with shift `s : ZMod P`, having `1`
at `(u, v)` when `v = u + s` and `0` otherwise. -/
@[expose]
def cpmMatrix {R : Type*} [Zero R] [One R] (P : ℕ) (s : ZMod P) :
    Matrix (ZMod P) (ZMod P) R :=
  fun u v ↦ if v = u + s then 1 else 0

/-- Definitional unfolding of `Matrix.cpmMatrix`. -/
theorem cpmMatrix_def {R : Type*} [Zero R] [One R] (P : ℕ) (s : ZMod P) :
    cpmMatrix (R := R) P s = fun u v ↦ if v = u + s then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.cpmMatrix`. -/
@[simp, grind =]
theorem cpmMatrix_apply {R : Type*} [Zero R] [One R] (P : ℕ) (s u v : ZMod P) :
    cpmMatrix (R := R) P s u v = if v = u + s then 1 else 0 :=
  rfl

/-- Zero shift gives the `P × P` identity matrix. -/
@[simp]
theorem cpmMatrix_zero {R : Type*} [Zero R] [One R] (P : ℕ) :
    cpmMatrix (R := R) P 0 = 1 := by
  ext u v
  simp [Matrix.one_apply, eq_comm]

/-- Transposing `Π^s` negates the shift exponent: `(Π^s)ᵀ = Π^{-s}`. -/
@[simp]
theorem cpmMatrix_transpose {R : Type*} [Zero R] [One R] (P : ℕ) (s : ZMod P) :
    (cpmMatrix (R := R) P s)ᵀ = cpmMatrix P (-s) := by
  ext u v
  have hiff : u = v + s ↔ v = u + -s :=
    ⟨fun h ↦ by rw [h, add_neg_cancel_right], fun h ↦ by rw [h, neg_add_cancel_right]⟩
  simp only [Matrix.transpose_apply, cpmMatrix_apply, hiff]

/-- Multiplication of circulant permutation matrices adds shift exponents:
`Π^s * Π^t = Π^{s + t}`. -/
theorem cpmMatrix_mul {R : Type*} [NonAssocSemiring R] (P : ℕ) [NeZero P] (s t : ZMod P) :
    cpmMatrix (R := R) P s * cpmMatrix P t = cpmMatrix P (s + t) := by
  ext u w
  simp only [Matrix.mul_apply, cpmMatrix_apply]
  have hterm : ∀ v : ZMod P,
      (if v = u + s then (1 : R) else 0) * (if w = v + t then 1 else 0) =
        if v = u + s then (if w = v + t then 1 else 0) else 0 := by
    intro v
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (u + s), Finset.mem_univ, ite_true, add_assoc]

/-- Multiplying `Π^s` by `(Π^t)ᵀ` subtracts shift exponents: `Π^s * (Π^t)ᵀ = Π^{s - t}`. -/
theorem cpmMatrix_mul_transpose {R : Type*} [NonAssocSemiring R] (P : ℕ) [NeZero P]
    (s t : ZMod P) :
    cpmMatrix (R := R) P s * (cpmMatrix P t)ᵀ = cpmMatrix P (s - t) := by
  rw [cpmMatrix_transpose, cpmMatrix_mul, sub_eq_add_neg]

/-- Over `ZMod 2`, adding a circulant permutation matrix to itself yields `0`. -/
@[simp]
theorem cpmMatrix_add_self_zmod_two (P : ℕ) (s : ZMod P) :
    cpmMatrix (R := ZMod 2) P s + cpmMatrix (R := ZMod 2) P s = 0 := by
  ext u v
  simp [CharTwo.add_self_eq_zero]

/-- Over a nontrivial `MulZeroOneClass` coefficient ring, `Π^s = Π^t` if and only if `s = t`. -/
theorem cpmMatrix_eq_iff {R : Type*} [MulZeroOneClass R] [Nontrivial R] (P : ℕ)
    (s t : ZMod P) :
    cpmMatrix (R := R) P s = cpmMatrix P t ↔ s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h0 := congrFun (congrFun h 0) s
  simp only [cpmMatrix_apply, zero_add, ite_true] at h0
  by_cases hst : s = t
  · exact hst
  · simp only [hst, ite_false] at h0
    exact False.elim (one_ne_zero h0)

end CPMMatrix

/-! ### Circulant permutation matrix lifts and regularity -/

section CPMLift

/-- The `P`-fold circulant permutation matrix lift of `H : Matrix ρ κ R` with shift assignment
`s : ρ → κ → ZMod P`, placing `H r c` at `((r, u), (c, v))` when `v = u + s r c` and `0`
otherwise. -/
@[expose]
def cpmLift {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R) {P : ℕ}
    (s : ρ → κ → ZMod P) : Matrix (ρ × ZMod P) (κ × ZMod P) R :=
  fun (r, u) (c, v) ↦ if v = u + s r c then H r c else 0

/-- Definitional unfolding of `Matrix.cpmLift`. -/
theorem cpmLift_def {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R) {P : ℕ}
    (s : ρ → κ → ZMod P) :
    cpmLift H s = fun (r, u) (c, v) ↦ if v = u + s r c then H r c else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.cpmLift`. -/
@[simp, grind =]
theorem cpmLift_apply {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R) {P : ℕ}
    (s : ρ → κ → ZMod P) (r : ρ) (u : ZMod P) (c : κ) (v : ZMod P) :
    cpmLift H s (r, u) (c, v) = if v = u + s r c then H r c else 0 :=
  rfl

/-- An entry `(r, u), (c, v)` of `cpmLift H s` is nonzero if and only if `H r c ≠ 0` and
`v = u + s r c`. -/
theorem cpmLift_ne_zero_iff {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R) {P : ℕ}
    (s : ρ → κ → ZMod P) (r : ρ) (u : ZMod P) (c : κ) (v : ZMod P) :
    cpmLift H s (r, u) (c, v) ≠ 0 ↔ H r c ≠ 0 ∧ v = u + s r c := by
  by_cases hv : v = u + s r c <;> simp [hv]

/-- Block-Kronecker factorization `(cpmLift H s) (r, u) (c, v) = H r c * cpmMatrix P (s r c) u v`.
-/
theorem cpmLift_eq_mul_cpmMatrix {ρ κ R : Type*} [MulZeroOneClass R] (H : Matrix ρ κ R) {P : ℕ}
    (s : ρ → κ → ZMod P) (r : ρ) (u : ZMod P) (c : κ) (v : ZMod P) :
    cpmLift H s (r, u) (c, v) = H r c * cpmMatrix P (s r c) u v := by
  by_cases hv : v = u + s r c <;> simp [hv]

private lemma cpmLift_transpose {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R) {P : ℕ}
    (s : ρ → κ → ZMod P) :
    (cpmLift H s)ᵀ = cpmLift Hᵀ (fun c r ↦ -s r c) := by
  ext ⟨c, v⟩ ⟨r, u⟩
  have hiff : v = u + s r c ↔ u = v + -s r c :=
    ⟨fun h ↦ by rw [h, add_neg_cancel_right], fun h ↦ by rw [h, neg_add_cancel_right]⟩
  simp [Matrix.transpose_apply, hiff]

private lemma hammingNorm_col_cpmLift {ρ κ R : Type*} [Fintype ρ] [Zero R] [DecidableEq R]
    (H : Matrix ρ κ R) {P : ℕ} [NeZero P] (s : ρ → κ → ZMod P) (c : κ) (v : ZMod P) :
    hammingNorm ((cpmLift H s).col (c, v)) = hammingNorm (H.col c) := by
  classical
  simp only [hammingNorm]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro ⟨r, u⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, ((cpmLift_ne_zero_iff H s r u c v).mp hp.2).1⟩
  · intro ⟨r₁, u₁⟩ hp₁ ⟨r₂, u₂⟩ hp₂ hr
    simp only at hr
    subst hr
    rw [Finset.mem_filter] at hp₁ hp₂
    have h₁ := ((cpmLift_ne_zero_iff H s r₁ u₁ c v).mp hp₁.2).2
    have h₂ := ((cpmLift_ne_zero_iff H s r₁ u₂ c v).mp hp₂.2).2
    exact Prod.ext rfl (add_right_cancel (h₁.symm.trans h₂))
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨(r, v - s r c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (cpmLift_ne_zero_iff H s r (v - s r c) c v).mpr ⟨hr.2, (sub_add_cancel v (s r c)).symm⟩

/-- Lifting a `(J, L)`-regular parity-check matrix by circulant permutation matrices preserves
`(J, L)`-regularity. -/
theorem IsRegularParityCheck.cpmLift {ρ κ R : Type*} [Fintype ρ] [Fintype κ] [Zero R]
    [DecidableEq R] {H : Matrix ρ κ R} {P : ℕ} [NeZero P] {s : ρ → κ → ZMod P} {J L : ℕ}
    (hreg : H.IsRegularParityCheck J L) :
    (Matrix.cpmLift H s).IsRegularParityCheck J L := by
  rw [isRegularParityCheck_iff] at hreg ⊢
  refine ⟨fun ⟨c, v⟩ ↦ (hammingNorm_col_cpmLift H s c v).trans (hreg.1 c), fun ⟨r, u⟩ ↦ ?_⟩
  rw [← Matrix.col_transpose, cpmLift_transpose]
  exact (hammingNorm_col_cpmLift Hᵀ (fun c r ↦ -s r c) r u).trans
    (by simpa [Matrix.col_transpose] using hreg.2 r)

end CPMLift

/-! ### CSS orthogonality preservation -/

section CSSOrthogonality

/-- Entrywise expansion of `(cpmLift HX sX) * (cpmLift HZ sZ)ᵀ` as a sum over base columns. -/
theorem cpmLift_mul_transpose_apply {ρX ρZ κ R : Type*} [Fintype κ] [CommSemiring R]
    (HX : Matrix ρX κ R) (HZ : Matrix ρZ κ R) {P : ℕ} [NeZero P]
    (sX : ρX → κ → ZMod P) (sZ : ρZ → κ → ZMod P)
    (r : ρX) (u : ZMod P) (z : ρZ) (w : ZMod P) :
    (cpmLift HX sX * (cpmLift HZ sZ)ᵀ) (r, u) (z, w) =
      ∑ c : κ, (HX r c * HZ z c) * cpmMatrix P (sX r c - sZ z c) u w := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hinner :
      ∑ v : ZMod P, cpmLift HX sX (r, u) (c, v) * (cpmLift HZ sZ)ᵀ (c, v) (z, w) =
        (HX r c * HZ z c) *
          ∑ v : ZMod P,
            (cpmMatrix P (sX r c) u v : R) * (cpmMatrix P (sZ z c) : Matrix _ _ R)ᵀ v w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Matrix.transpose_apply, cpmLift_eq_mul_cpmMatrix]
    ring
  rw [hinner, ← Matrix.mul_apply, cpmMatrix_mul_transpose]

/-- If every `X`-row `r` and `Z`-row `z` of binary base matrices `(HX, HZ)` overlap in either `0` or
`2` columns, and on every `2`-column overlap `{c₀, c₁}` the shift differences agree
(`sX r c₀ - sZ z c₀ = sX r c₁ - sZ z c₁`), then `(cpmLift HX sX, cpmLift HZ sZ)` forms a
commuting binary CSS code. -/
theorem commutes_cpmLift {ρX ρZ κ : Type*} [Fintype κ]
    (HX : Matrix ρX κ (ZMod 2)) (HZ : Matrix ρZ κ (ZMod 2))
    (P : ℕ) [NeZero P] (sX : ρX → κ → ZMod P) (sZ : ρZ → κ → ZMod P)
    (hoverlap : ∀ r z, (∀ c, ¬ (HX r c ≠ 0 ∧ HZ z c ≠ 0)) ∨
      ∃ c₀ c₁, c₀ ≠ c₁ ∧ (∀ c, (HX r c ≠ 0 ∧ HZ z c ≠ 0) ↔ c = c₀ ∨ c = c₁))
    (hshift : ∀ r z c₀ c₁, c₀ ≠ c₁ →
      (∀ c, (HX r c ≠ 0 ∧ HZ z c ≠ 0) ↔ c = c₀ ∨ c = c₁) →
      sX r c₀ - sZ z c₀ = sX r c₁ - sZ z c₁) :
    ({ hX := cpmLift HX sX, hZ := cpmLift HZ sZ } :
      QuantumCoding.CSSCode (κ × ZMod P) (ρX × ZMod P) (ρZ × ZMod P)).Commutes := by
  classical
  rw [QuantumCoding.CSSCode.commutes_def]
  ext ⟨r, u⟩ ⟨z, w⟩
  rw [cpmLift_mul_transpose_apply, Matrix.zero_apply]
  rcases hoverlap r z with hzero | ⟨c₀, c₁, hc_ne, hpair⟩
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hx : HX r c = 0
    · simp [hx]
    · have hz : HZ z c = 0 := by
        by_contra hnz
        exact hzero c ⟨hx, hnz⟩
      simp [hz]
  · have hsum :
        ∑ c : κ, (HX r c * HZ z c) * cpmMatrix P (sX r c - sZ z c) u w =
          (HX r c₀ * HZ z c₀) * cpmMatrix P (sX r c₀ - sZ z c₀) u w +
            (HX r c₁ * HZ z c₁) * cpmMatrix P (sX r c₁ - sZ z c₁) u w := by
      refine sum_eq_add_of_pair _ hc_ne hpair fun c hnot ↦ ?_
      by_cases hx : HX r c = 0
      · simp [hx]
      · have hz : HZ z c = 0 := by_contra fun hnz ↦ hnot ⟨hx, hnz⟩
        simp [hz]
    have h0 : HX r c₀ ≠ 0 ∧ HZ z c₀ ≠ 0 := (hpair c₀).mpr (Or.inl rfl)
    have h1 : HX r c₁ ≠ 0 ∧ HZ z c₁ ≠ 0 := (hpair c₁).mpr (Or.inr rfl)
    have hx0 : HX r c₀ = 1 := zmod_two_eq_one_of_ne_zero h0.1
    have hz0 : HZ z c₀ = 1 := zmod_two_eq_one_of_ne_zero h0.2
    have hx1 : HX r c₁ = 1 := zmod_two_eq_one_of_ne_zero h1.1
    have hz1 : HZ z c₁ = 1 := zmod_two_eq_one_of_ne_zero h1.2
    have hs : sX r c₀ - sZ z c₀ = sX r c₁ - sZ z c₁ := hshift r z c₀ c₁ hc_ne hpair
    rw [hsum, hx0, hz0, hx1, hz1, hs, one_mul, one_mul]
    exact congrFun (congrFun (cpmMatrix_add_self_zmod_two P (sX r c₁ - sZ z c₁)) u) w

end CSSOrthogonality

/-! ### Six-cycle avoidance and girth at least 8 -/

section CycleAvoidance

/-- The signed CPM-exponent sum around a `6`-cycle `r₀ — c₀ — r₁ — c₁ — r₂ — c₂ — r₀`:
`(s r₀ c₀ - s r₁ c₀) + (s r₁ c₁ - s r₂ c₁) + (s r₂ c₂ - s r₀ c₂)`. -/
@[expose]
def sixCycleSignedSum {ρ κ : Type*} {P : ℕ}
    (s : ρ → κ → ZMod P) (r₀ r₁ r₂ : ρ) (c₀ c₁ c₂ : κ) : ZMod P :=
  (s r₀ c₀ - s r₁ c₀) + (s r₁ c₁ - s r₂ c₁) + (s r₂ c₂ - s r₀ c₂)

/-- Definitional unfolding of `Matrix.sixCycleSignedSum`. -/
theorem sixCycleSignedSum_def {ρ κ : Type*} {P : ℕ}
    (s : ρ → κ → ZMod P) (r₀ r₁ r₂ : ρ) (c₀ c₁ c₂ : κ) :
    sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ =
      (s r₀ c₀ - s r₁ c₀) + (s r₁ c₁ - s r₂ c₁) + (s r₂ c₂ - s r₀ c₂) :=
  rfl

/-- The zero shift assignment has zero signed sum on every `6`-tuple. -/
@[simp]
theorem sixCycleSignedSum_zero {ρ κ : Type*} {P : ℕ}
    (r₀ r₁ r₂ : ρ) (c₀ c₁ c₂ : κ) :
    sixCycleSignedSum (fun (_ : ρ) (_ : κ) ↦ (0 : ZMod P)) r₀ r₁ r₂ c₀ c₁ c₂ = 0 := by
  simp [sixCycleSignedSum_def]

/-- A base `6`-cycle `(r₀, r₁, r₂, c₀, c₁, c₂)` of `H` lifts to a `6`-cycle starting at `(r₀, u₀)`
in `cpmLift H s` if and only if `sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ = 0`. -/
theorem cpmLift_six_cycle_closes_iff {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {P : ℕ} (s : ρ → κ → ZMod P)
    {r₀ r₁ r₂ : ρ} {c₀ c₁ c₂ : κ}
    (h6 : H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂) (u₀ : ZMod P) :
    let v₀ := u₀ + s r₀ c₀
    let u₁ := v₀ - s r₁ c₀
    let v₁ := u₁ + s r₁ c₁
    let u₂ := v₁ - s r₂ c₁
    let v₂ := u₂ + s r₂ c₂
    (cpmLift H s).IsSixCycleTuple (r₀, u₀) (r₁, u₁) (r₂, u₂) (c₀, v₀) (c₁, v₁) (c₂, v₂) ↔
      sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ = 0 := by
  intro v₀ u₁ v₁ u₂ v₂
  rw [isSixCycleTuple_iff] at h6
  rcases h6 with ⟨hr01, hr12, hr02, hc01, hc12, hc02, h00, h10, h11, h21, h22, h02'⟩
  rw [isSixCycleTuple_iff]
  simp only [cpmLift_ne_zero_iff]
  have hne_r01 : (r₀, u₀) ≠ (r₁, u₁) := fun h ↦ hr01 (congrArg Prod.fst h)
  have hne_r12 : (r₁, u₁) ≠ (r₂, u₂) := fun h ↦ hr12 (congrArg Prod.fst h)
  have hne_r02 : (r₀, u₀) ≠ (r₂, u₂) := fun h ↦ hr02 (congrArg Prod.fst h)
  have hne_c01 : (c₀, v₀) ≠ (c₁, v₁) := fun h ↦ hc01 (congrArg Prod.fst h)
  have hne_c12 : (c₁, v₁) ≠ (c₂, v₂) := fun h ↦ hc12 (congrArg Prod.fst h)
  have hne_c02 : (c₀, v₀) ≠ (c₂, v₂) := fun h ↦ hc02 (congrArg Prod.fst h)
  have he1 : v₀ = u₁ + s r₁ c₀ := (sub_add_cancel v₀ (s r₁ c₀)).symm
  have he3 : v₁ = u₂ + s r₂ c₁ := (sub_add_cancel v₁ (s r₂ c₁)).symm
  have hdiff : v₂ - (u₀ + s r₀ c₂) = sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ := by
    dsimp [v₂, u₂, v₁, u₁, v₀, sixCycleSignedSum]
    abel
  constructor
  · intro h
    have hv2 : v₂ = u₀ + s r₀ c₂ := h.2.2.2.2.2.2.2.2.2.2.2.2
    rw [← hdiff, hv2, sub_self]
  · intro hsum
    have hv2 : v₂ = u₀ + s r₀ c₂ := sub_eq_zero.mp (hdiff.trans hsum)
    exact ⟨hne_r01, hne_r12, hne_r02, hne_c01, hne_c12, hne_c02,
      ⟨h00, rfl⟩, ⟨h10, he1⟩, ⟨h11, rfl⟩, ⟨h21, he3⟩, ⟨h22, rfl⟩, ⟨h02', hv2⟩⟩

private lemma fst_ne_of_cpmLift_col_ne_zero {ρ κ : Type*} {P : ℕ}
    {s : ρ → κ → ZMod P} {r₀ r₁ : ρ} {u₀ u₁ : ZMod P} {q : κ × ZMod P}
    (hne : (r₀, u₀) ≠ (r₁, u₁))
    (h₀ : q.2 = u₀ + s r₀ q.1) (h₁ : q.2 = u₁ + s r₁ q.1) : r₀ ≠ r₁ := by
  intro heq
  subst heq
  exact hne (Prod.ext rfl (add_right_cancel (h₀.symm.trans h₁)))

private lemma fst_ne_of_cpmLift_row_ne_zero {ρ κ : Type*} {P : ℕ}
    {s : ρ → κ → ZMod P} {r : ρ} {u : ZMod P} {c₀ c₁ : κ} {v₀ v₁ : ZMod P}
    (hne : (c₀, v₀) ≠ (c₁, v₁))
    (h₀ : v₀ = u + s r c₀) (h₁ : v₁ = u + s r c₁) : c₀ ≠ c₁ := by
  intro heq
  subst heq
  exact hne (Prod.ext rfl (h₀.trans h₁.symm))

/-- Every `4`-cycle in `cpmLift H s` projects to a `4`-cycle in `H`. -/
theorem hasFourCycle_of_cpmLift {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {P : ℕ} {s : ρ → κ → ZMod P}
    (h4 : (cpmLift H s).HasFourCycle) : H.HasFourCycle := by
  rw [hasFourCycle_iff] at h4 ⊢
  rcases h4 with ⟨⟨r₀, u₀⟩, ⟨r₁, u₁⟩, ⟨c₀, v₀⟩, ⟨c₁, v₁⟩, hr, hc, h00, h10, h11, h01⟩
  rw [cpmLift_ne_zero_iff] at h00 h10 h11 h01
  exact ⟨r₀, r₁, c₀, c₁,
    fst_ne_of_cpmLift_col_ne_zero (s := s) (q := (c₀, v₀)) hr h00.2 h10.2,
    fst_ne_of_cpmLift_row_ne_zero (s := s) hc h00.2 h01.2,
    h00.1, h10.1, h11.1, h01.1⟩

/-- If `H` has no `4`-cycle, then `cpmLift H s` has no `4`-cycle. -/
theorem cpmLift_not_hasFourCycle {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {P : ℕ} {s : ρ → κ → ZMod P}
    (h4 : ¬ H.HasFourCycle) : ¬ (cpmLift H s).HasFourCycle :=
  fun h ↦ h4 (hasFourCycle_of_cpmLift h)

private lemma sub_eq_sub_of_add_eq_add {G : Type*} [AddCommGroup G] {a b c d : G}
    (h : a + b = c + d) : b - d = c - a := by
  calc b - d = (a + b) - a - d := by abel
    _ = (c + d) - a - d := by rw [h]
    _ = c - a := by abel

/-- `cpmLift H s` contains no `6`-cycle tuple if and only if every base `6`-cycle tuple of `H`
has nonzero signed exponent sum `sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ ≠ 0`. -/
theorem cpmLift_no_six_cycles_iff {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {P : ℕ} {s : ρ → κ → ZMod P} :
    (¬ ∃ r₀' r₁' r₂' c₀' c₁' c₂', (cpmLift H s).IsSixCycleTuple r₀' r₁' r₂' c₀' c₁' c₂') ↔
      ∀ r₀ r₁ r₂ c₀ c₁ c₂, H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ →
        sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ ≠ 0 := by
  constructor
  · intro hno6 r₀ r₁ r₂ c₀ c₁ c₂ h6 hsum
    have hlift := (cpmLift_six_cycle_closes_iff s h6 0).mpr hsum
    exact hno6 ⟨_, _, _, _, _, _, hlift⟩
  · rintro hs ⟨⟨r₀, u₀⟩, ⟨r₁, u₁⟩, ⟨r₂, u₂⟩, ⟨c₀, v₀⟩, ⟨c₁, v₁⟩, ⟨c₂, v₂⟩, h6⟩
    rw [isSixCycleTuple_iff] at h6
    rcases h6 with ⟨hr01, hr12, hr02, hc01, hc12, hc02, h00, h10, h11, h21, h22, h02'⟩
    rw [cpmLift_ne_zero_iff] at h00 h10 h11 h21 h22 h02'
    have hbase : H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ :=
      (isSixCycleTuple_iff).mpr
        ⟨fst_ne_of_cpmLift_col_ne_zero (s := s) (q := (c₀, v₀)) hr01 h00.2 h10.2,
         fst_ne_of_cpmLift_col_ne_zero (s := s) (q := (c₁, v₁)) hr12 h11.2 h21.2,
         fst_ne_of_cpmLift_col_ne_zero (s := s) (q := (c₂, v₂)) hr02 h02'.2 h22.2,
         fst_ne_of_cpmLift_row_ne_zero (s := s) hc01 h10.2 h11.2,
         fst_ne_of_cpmLift_row_ne_zero (s := s) hc12 h21.2 h22.2,
         fst_ne_of_cpmLift_row_ne_zero (s := s) hc02 h00.2 h02'.2,
         h00.1, h10.1, h11.1, h21.1, h22.1, h02'.1⟩
    have hsum0 : sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ = 0 := by
      dsimp [sixCycleSignedSum]
      rw [sub_eq_sub_of_add_eq_add (h00.2.symm.trans h10.2),
        sub_eq_sub_of_add_eq_add (h11.2.symm.trans h21.2),
        sub_eq_sub_of_add_eq_add (h22.2.symm.trans h02'.2)]
      abel
    exact hs r₀ r₁ r₂ c₀ c₁ c₂ hbase hsum0

/-- When `H` has no `4`-cycle, `8 ≤ (tannerGraph (cpmLift H s)).egirth` holds if and only if
every base `6`-cycle of `H` has nonzero signed exponent sum. -/
theorem eight_le_egirth_cpmLift_iff {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {P : ℕ} {s : ρ → κ → ZMod P}
    (h4 : ¬ H.HasFourCycle) :
    8 ≤ (tannerGraph (cpmLift H s)).egirth ↔
      ∀ r₀ r₁ r₂ c₀ c₁ c₂, H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ →
        sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ ≠ 0 := by
  rw [eight_le_egirth_tannerGraph_iff, cpmLift_no_six_cycles_iff]
  exact and_iff_right (cpmLift_not_hasFourCycle h4)

/-- If `H` has no `4`-cycle and every base `6`-cycle of `H` has nonzero signed exponent sum, then
`8 ≤ (tannerGraph (cpmLift H s)).egirth`. -/
theorem eight_le_egirth_cpmLift {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {P : ℕ} {s : ρ → κ → ZMod P}
    (h4 : ¬ H.HasFourCycle)
    (h6 : ∀ r₀ r₁ r₂ c₀ c₁ c₂, H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ →
      sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ ≠ 0) :
    8 ≤ (tannerGraph (cpmLift H s)).egirth :=
  (eight_le_egirth_cpmLift_iff h4).mpr h6

/-- Finite-girth counterpart of `eight_le_egirth_cpmLift` when `tannerGraph (cpmLift H s)` is
not acyclic. -/
theorem eight_le_girth_cpmLift {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {P : ℕ} {s : ρ → κ → ZMod P}
    (h4 : ¬ H.HasFourCycle)
    (h6 : ∀ r₀ r₁ r₂ c₀ c₁ c₂, H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ →
      sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ ≠ 0)
    (hcyc : ¬ (tannerGraph (cpmLift H s)).IsAcyclic) :
    8 ≤ (tannerGraph (cpmLift H s)).girth :=
  eight_le_girth_tannerGraph (cpmLift_not_hasFourCycle h4)
    (cpmLift_no_six_cycles_iff.mpr h6) hcyc

/-- If `H` has no `4`-cycle and admits a base `6`-cycle whose signed exponent sum vanishes, then
the extended girth of `tannerGraph (cpmLift H s)` equals `6`. -/
theorem egirth_cpmLift_eq_six_of_not_hasFourCycle {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {P : ℕ} {s : ρ → κ → ZMod P}
    (h4 : ¬ H.HasFourCycle) {r₀ r₁ r₂ : ρ} {c₀ c₁ c₂ : κ}
    (h6 : H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂)
    (hsum : sixCycleSignedSum s r₀ r₁ r₂ c₀ c₁ c₂ = 0) :
    (tannerGraph (cpmLift H s)).egirth = 6 :=
  egirth_tannerGraph_eq_six_of_not_hasFourCycle_of_isSixCycleTuple
    (cpmLift_not_hasFourCycle h4) ((cpmLift_six_cycle_closes_iff s h6 0).mpr hsum)

end CycleAvoidance

/-! ### Lift-coordinate coset support obstructions -/

section CosetObstruction

/-- The lift-coordinate coset support attached to base columns `T : Finset κ`, coset
representatives `f : κ → ZMod P`, and subgroup `K : AddSubgroup (ZMod P)`. -/
@[expose]
def cosetLiftSupport {κ : Type*} (T : Finset κ) {P : ℕ}
    (f : κ → ZMod P) (K : AddSubgroup (ZMod P)) : Set (κ × ZMod P) :=
  {p | p.1 ∈ T ∧ p.2 - f p.1 ∈ K}

/-- Definitional unfolding of `Matrix.cosetLiftSupport`. -/
theorem cosetLiftSupport_def {κ : Type*} (T : Finset κ) {P : ℕ}
    (f : κ → ZMod P) (K : AddSubgroup (ZMod P)) :
    cosetLiftSupport T f K = {p | p.1 ∈ T ∧ p.2 - f p.1 ∈ K} :=
  rfl

/-- Membership characterization for `Matrix.cosetLiftSupport`. -/
@[simp, grind =]
theorem mem_cosetLiftSupport_iff {κ : Type*} (T : Finset κ) {P : ℕ}
    (f : κ → ZMod P) (K : AddSubgroup (ZMod P)) (p : κ × ZMod P) :
    p ∈ cosetLiftSupport T f K ↔ p.1 ∈ T ∧ p.2 - f p.1 ∈ K :=
  Iff.rfl

/-- Indicator vector of `cosetLiftSupport T f K` in `(κ × ZMod P) → R` with `1` on the coset
support and `0` elsewhere. -/
@[expose]
def cosetLiftIndicator {κ R : Type*} [DecidableEq κ] [Zero R] [One R] (T : Finset κ) {P : ℕ}
    (f : κ → ZMod P) (K : AddSubgroup (ZMod P)) [DecidablePred (· ∈ K)] :
    κ × ZMod P → R :=
  fun p ↦ if p.1 ∈ T ∧ p.2 - f p.1 ∈ K then 1 else 0

/-- Definitional unfolding of `Matrix.cosetLiftIndicator`. -/
theorem cosetLiftIndicator_def {κ R : Type*} [DecidableEq κ] [Zero R] [One R]
    (T : Finset κ) {P : ℕ} (f : κ → ZMod P) (K : AddSubgroup (ZMod P))
    [DecidablePred (· ∈ K)] :
    cosetLiftIndicator (R := R) T f K = fun p ↦ if p.1 ∈ T ∧ p.2 - f p.1 ∈ K then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.cosetLiftIndicator`. -/
@[simp, grind =]
theorem cosetLiftIndicator_apply {κ R : Type*} [DecidableEq κ] [Zero R] [One R]
    (T : Finset κ) {P : ℕ} (f : κ → ZMod P) (K : AddSubgroup (ZMod P))
    [DecidablePred (· ∈ K)] (p : κ × ZMod P) :
    cosetLiftIndicator (R := R) T f K p = if p.1 ∈ T ∧ p.2 - f p.1 ∈ K then 1 else 0 :=
  rfl

/-- Over any nontrivial `MulZeroOneClass` with decidable equality, the Hamming weight of
`cosetLiftIndicator T f K` equals `T.card * Nat.card K`. -/
theorem hammingNorm_cosetLiftIndicator {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [MulZeroOneClass R] [DecidableEq R] [Nontrivial R]
    (T : Finset κ) {P : ℕ} [NeZero P] (f : κ → ZMod P)
    (K : AddSubgroup (ZMod P)) [DecidablePred (· ∈ K)] :
    hammingNorm (cosetLiftIndicator (R := R) T f K) = T.card * Nat.card K := by
  let Kfin : Finset (ZMod P) := Finset.univ.filter (· ∈ K)
  have hKcard : Kfin.card = Nat.card K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbij :
      #(Finset.univ.filter fun p : κ × ZMod P ↦ cosetLiftIndicator (R := R) T f K p ≠ 0) =
        (T ×ˢ Kfin).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2 - f p.1)) ?_ ?_ ?_
    · intro ⟨c, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cosetLiftIndicator_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hp
      simp [Kfin, hp.1, hp.2]
    · intro ⟨c₁, v₁⟩ _ ⟨c₂, v₂⟩ _ heq
      have hc : c₁ = c₂ := congrArg Prod.fst heq
      subst hc
      have hv : v₁ - f c₁ = v₂ - f c₁ := congrArg Prod.snd heq
      exact Prod.ext rfl (sub_left_inj.mp hv)
    · intro ⟨c, k⟩ hck
      simp only [Kfin, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hck
      refine ⟨(c, f c + k), ?_, ?_⟩
      · simp [hck.1, hck.2]
      · simp
  rw [hammingNorm, hbij, Finset.card_product, hKcard]

private lemma cpmLift_mulVec_cosetLiftIndicator_apply {ρ κ R : Type*} [Fintype κ] [DecidableEq κ]
    [NonAssocSemiring R] (HX : Matrix ρ κ R) {P : ℕ} [NeZero P] (sX : ρ → κ → ZMod P)
    (T : Finset κ) (f : κ → ZMod P) (K : AddSubgroup (ZMod P)) [DecidablePred (· ∈ K)]
    (r : ρ) (u : ZMod P) :
    ((cpmLift HX sX) *ᵥ cosetLiftIndicator T f K) (r, u) =
      ∑ c : κ, HX r c * cosetLiftIndicator T f K (c, u + sX r c) := by
  rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hterm : ∀ v : ZMod P,
      (cpmLift HX sX).row (r, u) (c, v) * cosetLiftIndicator T f K (c, v) =
        if v = u + sX r c then HX r c * cosetLiftIndicator T f K (c, v) else 0 := by
    intro v
    simp only [Matrix.row_apply, cpmLift_apply]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (u + sX r c), Finset.mem_univ, ite_true]

/-- Row-level characterization of `(cpmLift HX sX) *ᵥ cosetLiftIndicator T f K` on a row `r`
whose nonzero columns inside `T` form the two-element set `{a, b}` (`a ≠ b`). -/
theorem cpmLift_mulVec_cosetLiftIndicator_row_eq_zero_iff
    {ρ κ : Type*} [Fintype κ] [DecidableEq κ]
    (HX : Matrix ρ κ (ZMod 2)) {P : ℕ} [NeZero P] (sX : ρ → κ → ZMod P)
    (T : Finset κ) (f : κ → ZMod P) (K : AddSubgroup (ZMod P)) [DecidablePred (· ∈ K)]
    (r : ρ) {a b : κ} (hab : a ≠ b)
    (hsupp : ∀ c, (c ∈ T ∧ HX r c ≠ 0) ↔ c = a ∨ c = b) :
    (∀ u : ZMod P, ((cpmLift HX sX) *ᵥ cosetLiftIndicator T f K) (r, u) = 0) ↔
      (QuotientAddGroup.mk (f b - f a) : (ZMod P) ⧸ K) =
        QuotientAddGroup.mk (sX r b - sX r a) := by
  have ha : a ∈ T ∧ HX r a ≠ 0 := (hsupp a).mpr (Or.inl rfl)
  have hb : b ∈ T ∧ HX r b ≠ 0 := (hsupp b).mpr (Or.inr rfl)
  have ha1 : HX r a = 1 := zmod_two_eq_one_of_ne_zero ha.2
  have hb1 : HX r b = 1 := zmod_two_eq_one_of_ne_zero hb.2
  have hrow : ∀ u : ZMod P,
      ((cpmLift HX sX) *ᵥ cosetLiftIndicator T f K) (r, u) =
        (if (u + sX r a) - f a ∈ K then (1 : ZMod 2) else 0) +
          (if (u + sX r b) - f b ∈ K then (1 : ZMod 2) else 0) := by
    intro u
    rw [cpmLift_mulVec_cosetLiftIndicator_apply]
    have hsum :
        ∑ c : κ, HX r c * cosetLiftIndicator T f K (c, u + sX r c) =
          HX r a * cosetLiftIndicator T f K (a, u + sX r a) +
            HX r b * cosetLiftIndicator T f K (b, u + sX r b) := by
      refine sum_eq_add_of_pair _ hab hsupp fun c hnot ↦ ?_
      by_cases hcT : c ∈ T
      · have hzero : HX r c = 0 := by_contra fun hnz ↦ hnot ⟨hcT, hnz⟩
        simp [hzero]
      · simp [hcT]
    rw [hsum, ha1, hb1, one_mul, one_mul]
    simp [ha.1, hb.1]
  rw [QuotientAddGroup.eq]
  constructor
  · intro hall
    have hu := hrow (f a - sX r a)
    rw [hall (f a - sX r a)] at hu
    by_cases h2 : ((f a - sX r a) + sX r b) - f b ∈ K
    · have heq : -(f b - f a) + (sX r b - sX r a) = ((f a - sX r a) + sX r b) - f b := by
        abel
      rw [heq]
      exact h2
    · simp [h2] at hu
  · intro hdiff u
    rw [hrow u]
    have hiff : (u + sX r b) - f b ∈ K ↔ (u + sX r a) - f a ∈ K := by
      have hid :
          (u + sX r b) - f b =
            ((u + sX r a) - f a) + (-(f b - f a) + (sX r b - sX r a)) := by
        abel
      rw [hid]
      exact ⟨fun h ↦ by simpa using K.sub_mem h hdiff, fun h ↦ K.add_mem h hdiff⟩
    split_ifs with ha hb hb
    · decide
    · exact absurd (hiff.mpr ha) hb
    · exact absurd (hiff.mp hb) ha
    · rfl

/-- If `(cpmLift HX sX) *ᵥ cosetLiftIndicator T f K = 0`, then on every row `r` meeting `T` in
exactly two distinct columns `a ≠ b`, the representative difference `f b - f a` and shift
difference `sX r b - sX r a` represent the same coset in `(ZMod P) ⧸ K`. -/
theorem quotientAddGroup_mk_sub_eq_of_cpmLift_mulVec_eq_zero
    {ρ κ : Type*} [Fintype κ] [DecidableEq κ]
    {HX : Matrix ρ κ (ZMod 2)} {P : ℕ} [NeZero P] {sX : ρ → κ → ZMod P}
    {T : Finset κ} {f : κ → ZMod P} {K : AddSubgroup (ZMod P)} [DecidablePred (· ∈ K)]
    (hmul : (cpmLift HX sX) *ᵥ cosetLiftIndicator T f K = 0)
    (r : ρ) (a b : κ) (hab : a ≠ b)
    (hsupp : ∀ c, (c ∈ T ∧ HX r c ≠ 0) ↔ c = a ∨ c = b) :
    (QuotientAddGroup.mk (f b - f a) : (ZMod P) ⧸ K) =
      QuotientAddGroup.mk (sX r b - sX r a) :=
  (cpmLift_mulVec_cosetLiftIndicator_row_eq_zero_iff HX sX T f K r hab hsupp).mp
    (fun u ↦ congrFun hmul (r, u))

private lemma fin_sum_succ_sub_castSucc {G : Type*} [AddCommGroup G] :
    ∀ {L : ℕ} (g : Fin (L + 1) → G),
      ∑ t : Fin L, (g t.succ - g t.castSucc) = g (Fin.last L) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ t : Fin n,
        g t.castSucc.succ - g t.castSucc.castSucc =
          (g ∘ Fin.castSucc) t.succ - (g ∘ Fin.castSucc) t.castSucc :=
      fun _ ↦ rfl
    simp_rw [hcast]
    rw [fin_sum_succ_sub_castSucc (g ∘ Fin.castSucc)]
    simp [Fin.succ_last]

/-- **Cycle-sum obstruction in `(ZMod P) ⧸ K`**: if a closed walk of length `L` in `T` is
witnessed by rows `r : Fin L → ρ` meeting `T` at `{c t.castSucc, c t.succ}` and the accumulated
quotient shift sum in `(ZMod P) ⧸ K` is nonzero, then `cosetLiftIndicator T f K` never lies in the
kernel of `cpmLift HX sX` for any choice of representatives `f : κ → ZMod P`. -/
theorem not_cpmLift_mulVec_cosetLiftIndicator_eq_zero_of_cycle
    {ρ κ : Type*} [Fintype κ] [DecidableEq κ]
    {HX : Matrix ρ κ (ZMod 2)} {P : ℕ} [NeZero P] {sX : ρ → κ → ZMod P}
    {T : Finset κ} {K : AddSubgroup (ZMod P)} [DecidablePred (· ∈ K)]
    {L : ℕ} {c : Fin (L + 1) → κ} {r : Fin L → ρ}
    (hc : c (Fin.last L) = c 0)
    (hdiff : ∀ t : Fin L, c t.castSucc ≠ c t.succ)
    (hsupp : ∀ t : Fin L, ∀ x, (x ∈ T ∧ HX (r t) x ≠ 0) ↔ x = c t.castSucc ∨ x = c t.succ)
    (hsum : ∑ t : Fin L,
      (QuotientAddGroup.mk (sX (r t) (c t.succ) - sX (r t) (c t.castSucc)) :
        (ZMod P) ⧸ K) ≠ 0)
    (f : κ → ZMod P) :
    (cpmLift HX sX) *ᵥ cosetLiftIndicator T f K ≠ 0 := by
  intro hmul
  have htele :
      ∑ t : Fin L,
          (QuotientAddGroup.mk (sX (r t) (c t.succ) - sX (r t) (c t.castSucc)) :
            (ZMod P) ⧸ K) = 0 := by
    have hstep : ∀ t : Fin L,
        (QuotientAddGroup.mk (sX (r t) (c t.succ) - sX (r t) (c t.castSucc)) :
          (ZMod P) ⧸ K) =
          (QuotientAddGroup.mk (f (c t.succ)) : (ZMod P) ⧸ K) -
            QuotientAddGroup.mk (f (c t.castSucc)) := by
      intro t
      rw [← QuotientAddGroup.mk_sub]
      exact (quotientAddGroup_mk_sub_eq_of_cpmLift_mulVec_eq_zero hmul
        (r t) (c t.castSucc) (c t.succ) (hdiff t) (hsupp t)).symm
    simp_rw [hstep]
    rw [fin_sum_succ_sub_castSucc (fun i ↦ (QuotientAddGroup.mk (f (c i)) : (ZMod P) ⧸ K)),
      hc, sub_self]
  exact hsum htele

end CosetObstruction

/-! ### Concrete binary CPM lift witnesses over ZMod 2 and ZMod 3 -/

section ConcreteWitnesses

/-- A `P = 3` shift assignment on `c6ParityCheck` placing shift `1` at `(0, 0)` and `0`
elsewhere. -/
@[expose]
def c6ShiftNonzero : Fin 3 → Fin 3 → ZMod 3 :=
  fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0

/-- The `9 × 9` binary `P = 3` CPM lift of `c6ParityCheck` with shift `c6ShiftNonzero`. -/
@[expose]
def c6LiftNonzero : Matrix (Fin 3 × ZMod 3) (Fin 3 × ZMod 3) (ZMod 2) :=
  cpmLift c6ParityCheck c6ShiftNonzero

/-- `c6LiftNonzero` is `(2, 2)`-regular. -/
theorem c6LiftNonzero_isRegular : c6LiftNonzero.IsRegularParityCheck 2 2 :=
  c6ParityCheck_isRegular.cpmLift

private lemma c6ParityCheck_ne_zero_iff (r c : Fin 3) :
    c6ParityCheck r c ≠ 0 ↔ c = r ∨ c = r + 1 := by
  fin_cases r <;> fin_cases c <;> decide

/-- Every base `6`-cycle of `c6ParityCheck` has nonzero signed sum under `c6ShiftNonzero`. -/
theorem c6ShiftNonzero_sixCycleSignedSum_ne_zero :
    ∀ r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3,
      c6ParityCheck.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ →
        sixCycleSignedSum c6ShiftNonzero r₀ r₁ r₂ c₀ c₁ c₂ ≠ 0 := by
  intro r₀ r₁ r₂ c₀ c₁ c₂ h6
  rw [isSixCycleTuple_iff] at h6
  rcases h6 with ⟨hr01, hr12, hr02, _, _, _, h00, h10, h11, h21, h22, h02'⟩
  rw [c6ParityCheck_ne_zero_iff] at h00 h10 h11 h21 h22 h02'
  fin_cases r₀ <;> fin_cases r₁ <;> fin_cases r₂
  all_goals
    try exact absurd rfl hr01
    try exact absurd rfl hr12
    try exact absurd rfl hr02
  all_goals
    rcases h00 with rfl | rfl <;> rcases h11 with rfl | rfl <;> rcases h22 with rfl | rfl <;>
      simp_all [c6ShiftNonzero, sixCycleSignedSum]

/-- The `P = 3` twisted CPM lift `c6LiftNonzero` of `c6ParityCheck` achieves extended girth
`8 ≤ egirth`. -/
theorem eight_le_egirth_c6LiftNonzero :
    8 ≤ (tannerGraph c6LiftNonzero).egirth :=
  eight_le_egirth_cpmLift c6ParityCheck_not_hasFourCycle c6ShiftNonzero_sixCycleSignedSum_ne_zero

/-- The untwisted `9 × 9` binary `P = 3` CPM lift of `c6ParityCheck` with zero shifts. -/
@[expose]
def c6LiftZero : Matrix (Fin 3 × ZMod 3) (Fin 3 × ZMod 3) (ZMod 2) :=
  cpmLift c6ParityCheck (fun _ _ ↦ (0 : ZMod 3))

/-- The untwisted `P = 3` CPM lift `c6LiftZero` retains extended girth `6`. -/
theorem egirth_c6LiftZero :
    (tannerGraph c6LiftZero).egirth = 6 :=
  egirth_cpmLift_eq_six_of_not_hasFourCycle c6ParityCheck_not_hasFourCycle
    c6ParityCheck_isSixCycleTuple (sixCycleSignedSum_zero 0 2 1 0 2 1)

/-- `4 × 6` binary `X`-parity-check matrix for the `P = 3` CSS and coset-lift witness. -/
@[expose]
def cosetWitnessHX : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 | 0, 2 | 0, 3 => 1
    | 1, 0 | 1, 1 | 1, 4 => 1
    | 2, 1 | 2, 2 | 2, 5 => 1
    | 3, 3 | 3, 4 | 3, 5 => 1
    | _, _ => 0

/-- `1 × 6` binary `Z`-parity-check matrix for the `P = 3` CSS and coset-lift witness. -/
@[expose]
def cosetWitnessHZ : Matrix (Fin 1) (Fin 6) (ZMod 2) :=
  Matrix.of fun _ c ↦
    match c with
    | 0 | 2 | 4 | 5 => 1
    | _ => 0

/-- `P = 3` shift assignment on `cosetWitnessHX` eliminating all `6`-cycles while preserving CSS
orthogonality with the zero-shifted `cosetWitnessHZ`. -/
@[expose]
def cosetWitnessShiftX : Fin 4 → Fin 6 → ZMod 3 :=
  fun r c ↦
    match r, c with
    | 0, 0 | 0, 2 => 1
    | 1, 0 | 1, 4 => 2
    | _, _ => 0

private lemma cosetWitnessHX_ne_zero_iff (r : Fin 4) (c : Fin 6) :
    cosetWitnessHX r c ≠ 0 ↔
      (c = 0 ∧ (r = 0 ∨ r = 1)) ∨
      (c = 1 ∧ (r = 1 ∨ r = 2)) ∨
      (c = 2 ∧ (r = 0 ∨ r = 2)) ∨
      (c = 3 ∧ (r = 0 ∨ r = 3)) ∨
      (c = 4 ∧ (r = 1 ∨ r = 3)) ∨
      (c = 5 ∧ (r = 2 ∨ r = 3)) := by
  fin_cases r <;> fin_cases c <;> decide

private lemma cosetWitnessHZ_ne_zero_iff (z : Fin 1) (c : Fin 6) :
    cosetWitnessHZ z c ≠ 0 ↔ c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 := by
  fin_cases z
  fin_cases c <;> decide

private lemma cosetWitnessShiftX_eq_of_mem_overlap (r : Fin 4) (c : Fin 6)
    (h : cosetWitnessHX r c ≠ 0 ∧ cosetWitnessHZ 0 c ≠ 0) :
    cosetWitnessShiftX r c = if r = 0 then 1 else if r = 1 then 2 else 0 := by
  rw [cosetWitnessHX_ne_zero_iff, cosetWitnessHZ_ne_zero_iff] at h
  fin_cases r <;> fin_cases c <;> simp_all [cosetWitnessShiftX]

/-- The `P = 3` CPM lifts of `(cosetWitnessHX, cosetWitnessHZ)` form a commuting binary CSS
code. -/
theorem cosetWitnessLift_commutes :
    ({ hX := cpmLift cosetWitnessHX cosetWitnessShiftX
       hZ := cpmLift cosetWitnessHZ (fun _ _ ↦ (0 : ZMod 3)) } :
      QuantumCoding.CSSCode (Fin 6 × ZMod 3) (Fin 4 × ZMod 3) (Fin 1 × ZMod 3)).Commutes := by
  refine commutes_cpmLift cosetWitnessHX cosetWitnessHZ 3 _ _ ?_ ?_
  · intro r z
    fin_cases z
    fin_cases r
    · exact Or.inr ⟨0, 2, by decide, fun c ↦ by
        rw [cosetWitnessHX_ne_zero_iff, cosetWitnessHZ_ne_zero_iff]; fin_cases c <;> decide⟩
    · exact Or.inr ⟨0, 4, by decide, fun c ↦ by
        rw [cosetWitnessHX_ne_zero_iff, cosetWitnessHZ_ne_zero_iff]; fin_cases c <;> decide⟩
    · exact Or.inr ⟨2, 5, by decide, fun c ↦ by
        rw [cosetWitnessHX_ne_zero_iff, cosetWitnessHZ_ne_zero_iff]; fin_cases c <;> decide⟩
    · exact Or.inr ⟨4, 5, by decide, fun c ↦ by
        rw [cosetWitnessHX_ne_zero_iff, cosetWitnessHZ_ne_zero_iff]; fin_cases c <;> decide⟩
  · intro r z c₀ c₁ _ hpair
    fin_cases z
    rw [cosetWitnessShiftX_eq_of_mem_overlap r c₀ ((hpair c₀).mpr (Or.inl rfl)),
      cosetWitnessShiftX_eq_of_mem_overlap r c₁ ((hpair c₁).mpr (Or.inr rfl))]

private lemma cosetWitnessHX_not_hasFourCycle : ¬ cosetWitnessHX.HasFourCycle := by
  rintro ⟨r₀, r₁, c₀, c₁, hr, hc, h00, h10, h11, h01⟩
  rw [cosetWitnessHX_ne_zero_iff] at h00 h10 h11 h01
  fin_cases c₀ <;> fin_cases c₁
  all_goals first | exact absurd rfl hc | grind

private def cosetWitnessPairCol (r r' : Fin 4) : Fin 6 :=
  match r, r' with
  | 0, 1 | 1, 0 => 0
  | 1, 2 | 2, 1 => 1
  | 0, 2 | 2, 0 => 2
  | 0, 3 | 3, 0 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

private lemma cosetWitnessHX_unique_common_col (r r' : Fin 4) (c : Fin 6)
    (hne : r ≠ r') (hr : cosetWitnessHX r c ≠ 0) (hr' : cosetWitnessHX r' c ≠ 0) :
    c = cosetWitnessPairCol r r' := by
  rw [cosetWitnessHX_ne_zero_iff] at hr hr'
  fin_cases c
  all_goals grind [cosetWitnessPairCol]

private lemma cosetWitnessShiftX_sixCycleSignedSum_rows :
    ∀ r₀ r₁ r₂ : Fin 4,
      r₀ ≠ r₁ → r₁ ≠ r₂ → r₀ ≠ r₂ →
        sixCycleSignedSum cosetWitnessShiftX r₀ r₁ r₂
          (cosetWitnessPairCol r₀ r₁)
          (cosetWitnessPairCol r₁ r₂)
          (cosetWitnessPairCol r₂ r₀) ≠ 0 := by
  decide

/-- The `P = 3` lifted `X`-Tanner graph of `cosetWitnessHX` has extended girth `8 ≤ egirth`. -/
theorem eight_le_egirth_cosetWitnessLiftX :
    8 ≤ (tannerGraph (cpmLift cosetWitnessHX cosetWitnessShiftX)).egirth := by
  refine eight_le_egirth_cpmLift cosetWitnessHX_not_hasFourCycle ?_
  intro r₀ r₁ r₂ c₀ c₁ c₂ h6
  rw [isSixCycleTuple_iff] at h6
  rcases h6 with ⟨hr01, hr12, hr02, _, _, _, h00, h10, h11, h21, h22, h02'⟩
  have hc0 : c₀ = cosetWitnessPairCol r₀ r₁ :=
    cosetWitnessHX_unique_common_col r₀ r₁ c₀ hr01 h00 h10
  have hc1 : c₁ = cosetWitnessPairCol r₁ r₂ :=
    cosetWitnessHX_unique_common_col r₁ r₂ c₁ hr12 h11 h21
  have hc2 : c₂ = cosetWitnessPairCol r₂ r₀ :=
    cosetWitnessHX_unique_common_col r₂ r₀ c₂ hr02.symm h22 h02'
  subst hc0 hc1 hc2
  exact cosetWitnessShiftX_sixCycleSignedSum_rows r₀ r₁ r₂ hr01 hr12 hr02

/-- Local decidable membership in the trivial subgroup `{0} ≤ ZMod 3`. -/
local instance instDecidablePredMemBotZMod3 : DecidablePred (· ∈ (⊥ : AddSubgroup (ZMod 3))) :=
  fun x ↦ decidable_of_iff (x = 0) AddSubgroup.mem_bot.symm

/-- For the base support `T = {0, 1, 2}` and trivial subgroup `K = ⊥ ≤ ZMod 3`, no lift-coordinate
coset indicator `cosetLiftIndicator {0, 1, 2} f ⊥` lies in the kernel of
`cpmLift cosetWitnessHX cosetWitnessShiftX`. -/
theorem cosetWitnessCycle_not_mulVec_eq_zero (f : Fin 6 → ZMod 3) :
    (cpmLift cosetWitnessHX cosetWitnessShiftX) *ᵥ
      cosetLiftIndicator ({0, 1, 2} : Finset (Fin 6)) f ⊥ ≠ 0 := by
  let c : Fin 4 → Fin 6 := ![0, 1, 2, 0]
  let r : Fin 3 → Fin 4 := ![1, 2, 0]
  refine not_cpmLift_mulVec_cosetLiftIndicator_eq_zero_of_cycle
    (c := c) (r := r) rfl ?_ ?_ ?_ f
  · intro t
    fin_cases t <;> decide
  · intro t x
    fin_cases t <;> fin_cases x <;> decide
  · intro hzero
    have hval :
        (∑ t : Fin 3,
          (QuotientAddGroup.mk (cosetWitnessShiftX (r t) (c t.succ) -
            cosetWitnessShiftX (r t) (c t.castSucc)) :
            (ZMod 3) ⧸ (⊥ : AddSubgroup (ZMod 3)))) =
          QuotientAddGroup.mk 1 := by
      rw [Fin.sum_univ_three]
      simp only [c, r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one]
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
      congr 1
    rw [hval, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_bot] at hzero
    exact absurd hzero (by decide)

/-- In contrast to `cosetWitnessCycle_not_mulVec_eq_zero`, for the untwisted `P = 3` lift of
`cosetWitnessHX` (`s = 0`), the weight-`3` coset indicator on `T = {0, 1, 2}` with `f = 0` and
`K = ⊥` lies in the kernel of `cpmLift cosetWitnessHX 0`. -/
theorem cosetWitnessUntwisted_mulVec_eq_zero :
    (cpmLift cosetWitnessHX (fun _ _ ↦ (0 : ZMod 3))) *ᵥ
      cosetLiftIndicator ({0, 1, 2} : Finset (Fin 6)) (fun _ ↦ 0) ⊥ = 0 := by
  ext ⟨r, u⟩
  fin_cases r
  · refine (cpmLift_mulVec_cosetLiftIndicator_row_eq_zero_iff _ _ {0, 1, 2} (fun _ ↦ 0) ⊥
      0 (a := 0) (b := 2) (by decide) fun x ↦ by fin_cases x <;> decide).mpr rfl u
  · refine (cpmLift_mulVec_cosetLiftIndicator_row_eq_zero_iff _ _ {0, 1, 2} (fun _ ↦ 0) ⊥
      1 (a := 0) (b := 1) (by decide) fun x ↦ by fin_cases x <;> decide).mpr rfl u
  · refine (cpmLift_mulVec_cosetLiftIndicator_row_eq_zero_iff _ _ {0, 1, 2} (fun _ ↦ 0) ⊥
      2 (a := 1) (b := 2) (by decide) fun x ↦ by fin_cases x <;> decide).mpr rfl u
  · change ((cpmLift cosetWitnessHX (fun _ _ ↦ (0 : ZMod 3))) *ᵥ
        cosetLiftIndicator ({0, 1, 2} : Finset (Fin 6)) (fun _ ↦ 0) ⊥) (3, u) = 0
    rw [cpmLift_mulVec_cosetLiftIndicator_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxT : x ∈ ({0, 1, 2} : Finset (Fin 6))
    · have hx : cosetWitnessHX 3 x = 0 := by
        fin_cases x <;> simp_all [cosetWitnessHX]
      rw [hx, zero_mul]
    · simp [cosetLiftIndicator_apply, hxT]

/-- The untwisted binary coset-lift indicator on `T = {0, 1, 2}` and `K = ⊥ ≤ ZMod 3` has Hamming
weight `3`. -/
theorem cosetWitnessUntwisted_hammingNorm :
    hammingNorm
      (cosetLiftIndicator (R := ZMod 2) ({0, 1, 2} : Finset (Fin 6)) (fun _ ↦ (0 : ZMod 3)) ⊥) =
      3 := by
  rw [hammingNorm_cosetLiftIndicator]
  have hcard : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  have hbot : Nat.card (⊥ : AddSubgroup (ZMod 3)) = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    exact ⟨⟨0, AddSubgroup.zero_mem _⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (AddSubgroup.mem_bot.mp hx)⟩
  rw [hcard, hbot]

end ConcreteWitnesses

end Matrix
