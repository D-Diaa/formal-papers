module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Homology.Contraction.Linear.Normalization

import Mathlib.Tactic.Abel

/-!
# Polynomial Normalized Bar Resolution and Extra Degeneracy

This module constructs the normalized one-sided bar resolution
`(PolyBarModule R n, polyBarDiff R n)` of the augmentation module `R` over the polynomial ring
`A = MvPolynomial (Fin n) R`, together with:

1. **Base Change of Special Contractions** (`TauCeti.LinearSpecialContraction.baseChange`):
   every `LinearSpecialContraction` base-changes along any algebra morphism `A → S` without
   flatness hypotheses.
2. **Normalized One-Sided Bar Complex** (`TauCeti.NonzeroExp`, `TauCeti.BarWord`,
   `TauCeti.barWordMerge`, `TauCeti.PolyBarModule`, `TauCeti.polyBarBasis`, `TauCeti.polyBarDiff`,
   `TauCeti.polyBarDiff_comp_polyBarDiff`):
   `A`-free bar words indexed by nonzero monomial exponent tuples with the `A`-linear square-zero
   bar differential `b`.
3. **Extra Degeneracy** (`TauCeti.polyBarExtraDeg`, `TauCeti.polyBarExtraDeg_single_monomial`,
   `TauCeti.polyBarDiff_polyBarExtraDeg_zero`, `TauCeti.polyBarDiff_polyBarExtraDeg_add_succ`):
   the `R`-linear extra degeneracy `s` satisfying `b s = 1 - ε₀` in length `0` and
   `b s + s b = 1` in all positive bar lengths.

## Main declarations

* `TauCeti.LinearSpecialContraction.baseChange`,
  `TauCeti.LinearSpecialContraction.baseChange_incl`,
  `TauCeti.LinearSpecialContraction.baseChange_proj`,
  `TauCeti.LinearSpecialContraction.baseChange_homotopy`.
* `TauCeti.NonzeroExp`, `TauCeti.BarWord`, `TauCeti.barWordMerge`, `TauCeti.PolyBarModule`,
  `TauCeti.polyBarBasis`, `TauCeti.polyBarDiff`, `TauCeti.polyBarDiff_comp_polyBarDiff`.
* `TauCeti.polyBarExtraDeg`, `TauCeti.polyBarExtraDeg_single_monomial`,
  `TauCeti.polyBarDiff_polyBarExtraDeg_zero`, `TauCeti.polyBarDiff_polyBarExtraDeg_add_succ`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators TensorProduct

namespace TauCeti

/-! ### 1. Base Change of Special Contractions -/

section BaseChange

variable {A : Type*} [CommRing A] {M N : Type*}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {dM : Module.End A M} {dN : Module.End A N}

/-- Base change of a `LinearSpecialContraction` along any `A`-algebra `S` preserves all
contraction and side-condition identities unconditionally without flatness assumptions. -/
def LinearSpecialContraction.baseChange (S : Type*) [CommRing S] [Algebra A S]
    (c : LinearSpecialContraction dM dN) :
    LinearSpecialContraction (dM.baseChange S) (dN.baseChange S) where
  incl := c.incl.baseChange S
  proj := c.proj.baseChange S
  homotopy := c.homotopy.baseChange S
  dM_comp_incl := by
    rw [← LinearMap.baseChange_comp, c.dM_comp_incl, LinearMap.baseChange_comp]
  proj_comp_dM := by
    rw [← LinearMap.baseChange_comp, c.proj_comp_dM, LinearMap.baseChange_comp]
  proj_comp_incl := by
    rw [← LinearMap.baseChange_comp, c.proj_comp_incl, LinearMap.baseChange_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add,
      c.dM_comp_homotopy_add_homotopy_comp_dM, LinearMap.baseChange_sub, LinearMap.baseChange_id,
      LinearMap.baseChange_comp]
  homotopy_comp_incl := by
    rw [← LinearMap.baseChange_comp, c.homotopy_comp_incl, LinearMap.baseChange_zero]
  proj_comp_homotopy := by
    rw [← LinearMap.baseChange_comp, c.proj_comp_homotopy, LinearMap.baseChange_zero]
  homotopy_comp_homotopy := by
    rw [← LinearMap.baseChange_comp, c.homotopy_comp_homotopy, LinearMap.baseChange_zero]

@[simp, grind =]
theorem LinearSpecialContraction.baseChange_incl (S : Type*) [CommRing S] [Algebra A S]
    (c : LinearSpecialContraction dM dN) :
    (c.baseChange S).incl = c.incl.baseChange S := rfl

@[simp, grind =]
theorem LinearSpecialContraction.baseChange_proj (S : Type*) [CommRing S] [Algebra A S]
    (c : LinearSpecialContraction dM dN) :
    (c.baseChange S).proj = c.proj.baseChange S := rfl

@[simp, grind =]
theorem LinearSpecialContraction.baseChange_homotopy (S : Type*) [CommRing S] [Algebra A S]
    (c : LinearSpecialContraction dM dN) :
    (c.baseChange S).homotopy = c.homotopy.baseChange S := rfl

end BaseChange

/-! ### 2. Normalized One-Sided Bar Complex on `MvPolynomial (Fin n) R` -/

section PolyBarComplex

/-- A nonzero monomial exponent vector in `n` variables, indexing an `R`-basis of the augmentation
ideal `ker ε₀ ⊂ R[p₁, …, pₙ]`. -/
abbrev NonzeroExp (n : ℕ) := {d : Fin n →₀ ℕ // d ≠ 0}

/-- A bar word of length `j` is a tuple of `j` nonzero monomial exponents. -/
abbrev BarWord (n : ℕ) := Σ j : ℕ, Fin j → NonzeroExp n

/-- Total degree `|d| = ∑ i, d i` of a nonzero exponent vector. -/
def NonzeroExp.totalDeg {n : ℕ} (d : NonzeroExp n) : ℕ :=
  ∑ i : Fin n, d.1 i

theorem NonzeroExp.totalDeg_def {n : ℕ} (d : NonzeroExp n) :
    d.totalDeg = ∑ i : Fin n, d.1 i := rfl

theorem NonzeroExp.totalDeg_pos {n : ℕ} (d : NonzeroExp n) : 0 < d.totalDeg := by
  by_contra h
  have h0 : ∑ i : Fin n, d.1 i = 0 := Nat.eq_zero_of_not_pos h
  rw [Finset.sum_eq_zero_iff] at h0
  exact d.2 (Finsupp.ext fun i ↦ h0 i (Finset.mem_univ i))

/-- Sum of two nonzero exponent vectors, again nonzero. -/
def NonzeroExp.add {n : ℕ} (d₁ d₂ : NonzeroExp n) : NonzeroExp n :=
  ⟨d₁.1 + d₂.1, fun h ↦ d₁.2 (add_eq_zero.mp h).1⟩

@[simp, grind =]
theorem NonzeroExp.add_val {n : ℕ} (d₁ d₂ : NonzeroExp n) : (d₁.add d₂).1 = d₁.1 + d₂.1 := rfl

@[grind =]
theorem NonzeroExp.add_comm' {n : ℕ} (d₁ d₂ : NonzeroExp n) : d₁.add d₂ = d₂.add d₁ :=
  Subtype.ext (_root_.add_comm d₁.1 d₂.1)

@[simp, grind =]
theorem NonzeroExp.add_assoc' {n : ℕ} (d₁ d₂ d₃ : NonzeroExp n) :
    (d₁.add d₂).add d₃ = d₁.add (d₂.add d₃) :=
  Subtype.ext (_root_.add_assoc d₁.1 d₂.1 d₃.1)

@[simp, grind =]
theorem NonzeroExp.totalDeg_add {n : ℕ} (d₁ d₂ : NonzeroExp n) :
    (d₁.add d₂).totalDeg = d₁.totalDeg + d₂.totalDeg := by
  simp [NonzeroExp.totalDeg, Finset.sum_add_distrib]

/-- The single-variable exponent vector `e_i` corresponding to the polynomial generator `p_i`. -/
def NonzeroExp.single {n : ℕ} (i : Fin n) : NonzeroExp n :=
  ⟨Finsupp.single i 1, Finsupp.single_ne_zero.mpr one_ne_zero⟩

@[simp, grind =]
theorem NonzeroExp.single_val {n : ℕ} (i : Fin n) :
    (NonzeroExp.single i).1 = Finsupp.single i 1 := rfl

@[simp, grind =]
theorem NonzeroExp.totalDeg_single {n : ℕ} (i : Fin n) : (NonzeroExp.single i).totalDeg = 1 := by
  simp [NonzeroExp.totalDeg, NonzeroExp.single, Finsupp.single_apply]

/-- Merge the adjacent slots `l` and `l + 1` in a bar word of length `j + 1` into a word of
length `j`. -/
def barWordMerge {n j : ℕ} (l : Fin j) (w : Fin (j + 1) → NonzeroExp n) :
    Fin j → NonzeroExp n :=
  fun k ↦
    if k.1 < l.1 then w ⟨k.1, by omega⟩
    else if k.1 = l.1 then (w l.castSucc).add (w l.succ)
    else w k.succ

private theorem barWordMerge_tail {n j : ℕ} (l : Fin j) (w : Fin (j + 2) → NonzeroExp n) :
    barWordMerge l (Fin.tail w) = Fin.tail (barWordMerge l.succ w) := by
  ext k i
  simp only [barWordMerge, Fin.tail, Fin.val_succ, Nat.add_lt_add_iff_right,
    Nat.add_right_cancel_iff]
  split_ifs <;> rfl

private theorem tail_barWordMerge_zero {n j : ℕ} (w : Fin (j + 2) → NonzeroExp n) :
    Fin.tail (barWordMerge 0 w) = Fin.tail (Fin.tail w) := by
  ext k i
  simp [barWordMerge, Fin.tail]

private theorem barWordMerge_zero_zero {n j : ℕ} (w : Fin (j + 2) → NonzeroExp n) :
    barWordMerge 0 w 0 = (w 0).add (w 1) := by
  simp [barWordMerge]

private theorem barWordMerge_succ_zero {n j : ℕ} (l : Fin j) (w : Fin (j + 2) → NonzeroExp n) :
    barWordMerge l.succ w 0 = w 0 := by
  simp [barWordMerge]

theorem barWordMerge_apply {n j : ℕ} (l : Fin j) (w : Fin (j + 1) → NonzeroExp n) (k : Fin j) :
    barWordMerge l w k =
      if k.1 < l.1 then w ⟨k.1, by omega⟩
      else if k.1 = l.1 then (w l.castSucc).add (w l.succ)
      else w k.succ := rfl

theorem barWordMerge_lt {n j : ℕ} {l : Fin j} {k : Fin j} (h : k.1 < l.1)
    (w : Fin (j + 1) → NonzeroExp n) :
    barWordMerge l w k = w ⟨k.1, by omega⟩ := by
  simp [barWordMerge, h]

theorem barWordMerge_eq {n j : ℕ} {l : Fin j} {k : Fin j} (h : k.1 = l.1)
    (w : Fin (j + 1) → NonzeroExp n) :
    barWordMerge l w k = (w l.castSucc).add (w l.succ) := by
  simp [barWordMerge, h]

theorem barWordMerge_gt {n j : ℕ} {l : Fin j} {k : Fin j} (h : l.1 < k.1)
    (w : Fin (j + 1) → NonzeroExp n) :
    barWordMerge l w k = w k.succ := by
  simp [barWordMerge, Nat.not_lt.mpr h.le, h.ne']

private theorem barWordMerge_comm_lt {n j : ℕ} {l₁ l₂ : Fin (j + 1)} (h : l₁.1 < l₂.1)
    (w : Fin (j + 2) → NonzeroExp n) :
    barWordMerge ⟨l₁.1, by omega⟩ (barWordMerge l₂ w) =
      barWordMerge ⟨l₂.1 - 1, by omega⟩ (barWordMerge l₁ w) := by
  funext k
  by_cases hk1 : k.1 < l₁.1
  · rw [barWordMerge_lt hk1, barWordMerge_lt (show (⟨k.1, by omega⟩ : Fin (j + 1)).1 < l₂.1 by
        simp; omega),
      barWordMerge_lt (show k.1 < l₂.1 - 1 by omega), barWordMerge_lt hk1]
  · by_cases hk1e : k.1 = l₁.1
    · by_cases hadj : l₁.1 + 1 = l₂.1
      · rw [barWordMerge_eq hk1e,
          barWordMerge_lt (show (⟨l₁.1, by omega⟩ : Fin j).castSucc.1 < l₂.1 by simp; omega),
          barWordMerge_eq (show (⟨l₁.1, by omega⟩ : Fin j).succ.1 = l₂.1 by simp; omega),
          barWordMerge_eq (show k.1 = l₂.1 - 1 by omega),
          barWordMerge_eq (show (⟨l₂.1 - 1, by omega⟩ : Fin j).castSucc.1 = l₁.1 by simp; omega),
          barWordMerge_gt (show l₁.1 < (⟨l₂.1 - 1, by omega⟩ : Fin j).succ.1 by simp; omega)]
        have ha : (⟨(⟨l₁.1, by omega⟩ : Fin j).castSucc.1, by omega⟩ : Fin (j + 2)) = l₁.castSucc :=
          Fin.ext rfl
        have hb : l₁.succ = l₂.castSucc := Fin.ext (by simp; omega)
        have hc : (⟨l₂.1 - 1, by omega⟩ : Fin j).succ.succ = l₂.succ := Fin.ext (by simp; omega)
        rw [ha, hb, hc, NonzeroExp.add_assoc']
      · rw [barWordMerge_eq hk1e,
          barWordMerge_lt (show (⟨l₁.1, by omega⟩ : Fin j).castSucc.1 < l₂.1 by simp; omega),
          barWordMerge_lt (show (⟨l₁.1, by omega⟩ : Fin j).succ.1 < l₂.1 by simp; omega),
          barWordMerge_lt (show k.1 < l₂.1 - 1 by omega),
          barWordMerge_eq (show (⟨k.1, by omega⟩ : Fin (j + 1)).1 = l₁.1 by simp [hk1e])]
        have ha : (⟨(⟨l₁.1, by omega⟩ : Fin j).castSucc.1, by omega⟩ : Fin (j + 2)) = l₁.castSucc :=
          Fin.ext rfl
        have hb : (⟨(⟨l₁.1, by omega⟩ : Fin j).succ.1, by omega⟩ : Fin (j + 2)) = l₁.succ :=
          Fin.ext rfl
        rw [ha, hb]
    · by_cases hk2 : k.1 < l₂.1 - 1
      · rw [barWordMerge_gt (show l₁.1 < k.1 by omega),
          barWordMerge_lt (show k.succ.1 < l₂.1 by simp; omega),
          barWordMerge_lt hk2,
          barWordMerge_gt (show l₁.1 < (⟨k.1, by omega⟩ : Fin (j + 1)).1 by simp; omega)]
        exact congrArg w (Fin.ext (by simp))
      · by_cases hk2e : k.1 = l₂.1 - 1
        · rw [barWordMerge_gt (show l₁.1 < k.1 by omega),
            barWordMerge_eq (show k.succ.1 = l₂.1 by simp; omega),
            barWordMerge_eq hk2e,
            barWordMerge_gt (show l₁.1 < (⟨l₂.1 - 1, by omega⟩ : Fin j).castSucc.1 by simp; omega),
            barWordMerge_gt (show l₁.1 < (⟨l₂.1 - 1, by omega⟩ : Fin j).succ.1 by simp; omega)]
          have ha : (⟨l₂.1 - 1, by omega⟩ : Fin j).castSucc.succ = l₂.castSucc :=
            Fin.ext (by simp; omega)
          have hb : (⟨l₂.1 - 1, by omega⟩ : Fin j).succ.succ = l₂.succ :=
            Fin.ext (by simp; omega)
          rw [ha, hb]
        · rw [barWordMerge_gt (show l₁.1 < k.1 by omega),
            barWordMerge_gt (show l₂.1 < k.succ.1 by simp; omega),
            barWordMerge_gt (show l₂.1 - 1 < k.1 by omega),
            barWordMerge_gt (show l₁.1 < k.succ.1 by simp; omega)]

/-- Total normalized one-sided bar resolution module `⨁_{j ≥ 0} A ⊗_R Ā^{⊗ j}` of the
zero-section module `R` over `A = MvPolynomial (Fin n) R`. -/
abbrev PolyBarModule (R : Type*) [CommRing R] (n : ℕ) :=
  BarWord n →₀ MvPolynomial (Fin n) R

/-- The canonical `A`-basis element `[p^{w₀} | ⋯ | p^{w_{j-1}}]` of `PolyBarModule R n`. -/
def polyBarBasis (R : Type*) [CommRing R] {n j : ℕ} (w : Fin j → NonzeroExp n) :
    PolyBarModule R n :=
  Finsupp.single ⟨j, w⟩ (1 : MvPolynomial (Fin n) R)

theorem polyBarBasis_def (R : Type*) [CommRing R] {n j : ℕ} (w : Fin j → NonzeroExp n) :
    polyBarBasis R w = Finsupp.single ⟨j, w⟩ (1 : MvPolynomial (Fin n) R) := rfl

/-- The `A`-linear normalized bar differential `b` on `PolyBarModule R n`. -/
def polyBarDiff (R : Type*) [CommRing R] (n : ℕ) :
    Module.End (MvPolynomial (Fin n) R) (PolyBarModule R n) :=
  Finsupp.lsum (MvPolynomial (Fin n) R) fun s : BarWord n ↦
    match s with
    | ⟨0, _⟩ => 0
    | ⟨j + 1, w⟩ =>
      LinearMap.toSpanSingleton (MvPolynomial (Fin n) R) (PolyBarModule R n)
        (MvPolynomial.monomial (w 0).1 (1 : R) • polyBarBasis R (Fin.tail w) +
          ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • polyBarBasis R (barWordMerge l w))

@[simp]
theorem polyBarDiff_single_zero (R : Type*) [CommRing R] {n : ℕ}
    (w : Fin 0 → NonzeroExp n) (a : MvPolynomial (Fin n) R) :
    polyBarDiff R n (Finsupp.single ⟨0, w⟩ a) = 0 := by
  simp [polyBarDiff]

theorem polyBarDiff_single_succ (R : Type*) [CommRing R] {n j : ℕ}
    (w : Fin (j + 1) → NonzeroExp n) (a : MvPolynomial (Fin n) R) :
    polyBarDiff R n (Finsupp.single ⟨j + 1, w⟩ a) =
      a • (MvPolynomial.monomial (w 0).1 (1 : R) • polyBarBasis R (Fin.tail w) +
        ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • polyBarBasis R (barWordMerge l w)) := by
  simp [polyBarDiff]

theorem polyBarDiff_basis_succ (R : Type*) [CommRing R] {n j : ℕ}
    (w : Fin (j + 1) → NonzeroExp n) :
    polyBarDiff R n (polyBarBasis R w) =
      MvPolynomial.monomial (w 0).1 (1 : R) • polyBarBasis R (Fin.tail w) +
        ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • polyBarBasis R (barWordMerge l w) := by
  rw [polyBarBasis_def, polyBarDiff_single_succ, one_smul]

/-- The normalized bar differential squares to zero: `b ∘ b = 0`. -/
@[simp]
theorem polyBarDiff_comp_polyBarDiff (R : Type*) [CommRing R] (n : ℕ) :
    polyBarDiff R n ∘ₗ polyBarDiff R n = 0 := by
  apply Finsupp.lhom_ext'
  rintro ⟨j, w⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  cases j with
  | zero => simp
  | succ j =>
    cases j with
    | zero =>
      rw [polyBarDiff_single_succ, one_smul, Fin.sum_univ_zero, add_zero, map_smul,
        polyBarBasis_def, polyBarDiff_single_zero, smul_zero]
    | succ j =>
      rw [polyBarDiff_single_succ, one_smul, map_add, map_smul, map_sum]
      simp_rw [map_zsmul, polyBarDiff_basis_succ]
      have hfront :
          MvPolynomial.monomial (w 0).1 (1 : R) •
            (MvPolynomial.monomial (Fin.tail w 0).1 (1 : R) •
                polyBarBasis R (Fin.tail (Fin.tail w)) +
              ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) •
                polyBarBasis R (barWordMerge l (Fin.tail w))) +
            ∑ l : Fin (j + 1), (-1 : ℤ) ^ (l.1 + 1) •
              (MvPolynomial.monomial (barWordMerge l w 0).1 (1 : R) •
                polyBarBasis R (Fin.tail (barWordMerge l w))) = 0 := by
        rw [Fin.sum_univ_succ, smul_add, smul_smul, MvPolynomial.monomial_mul_monomial, mul_one,
          barWordMerge_zero_zero, NonzeroExp.add_val, tail_barWordMerge_zero]
        have htail0 : Fin.tail w 0 = w 1 := rfl
        rw [htail0]
        simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul,
          Fin.val_succ, barWordMerge_succ_zero]
        have htail :
            MvPolynomial.monomial (w 0).1 (1 : R) •
                ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • polyBarBasis R (barWordMerge l (Fin.tail w)) +
              ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1 + 1) •
                (MvPolynomial.monomial (w 0).1 (1 : R) •
                  polyBarBasis R (Fin.tail (barWordMerge l.succ w))) = 0 := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [barWordMerge_tail, pow_succ (-1 : ℤ) (l.1 + 1), mul_neg_one, neg_smul, smul_comm]
          exact add_neg_cancel _
        set a₀ : PolyBarModule R n :=
          MvPolynomial.monomial ((w 0).1 + (w 1).1) (1 : R) •
            polyBarBasis R (Fin.tail (Fin.tail w))
        set b₀ : PolyBarModule R n :=
          MvPolynomial.monomial (w 0).1 (1 : R) •
            ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • polyBarBasis R (barWordMerge l (Fin.tail w))
        set c₀ : PolyBarModule R n :=
          ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1 + 1) •
            (MvPolynomial.monomial (w 0).1 (1 : R) •
              polyBarBasis R (Fin.tail (barWordMerge l.succ w)))
        calc a₀ + b₀ + (-a₀ + c₀) = (a₀ + -a₀) + (b₀ + c₀) := by abel
          _ = 0 := by rw [add_neg_cancel, zero_add]; exact htail
      have hdouble :
          ∑ l : Fin (j + 1), (-1 : ℤ) ^ (l.1 + 1) •
            ∑ m : Fin j, (-1 : ℤ) ^ (m.1 + 1) •
              polyBarBasis R (barWordMerge m (barWordMerge l w)) = 0 := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [← Finset.sum_product']
        let P₁ : Finset (Fin (j + 1) × Fin j) :=
          Finset.univ.filter fun p ↦ p.2.1 < p.1.1
        let P₂ : Finset (Fin (j + 1) × Fin j) :=
          Finset.univ.filter fun p ↦ ¬ p.2.1 < p.1.1
        have hsplit : (Finset.univ : Finset (Fin (j + 1) × Fin j)) = P₁ ∪ P₂ := by
          ext p
          simp only [Finset.mem_univ, Finset.mem_union, P₁, P₂, Finset.mem_filter, true_and,
            true_iff]
          exact lt_or_ge p.2.1 p.1.1 |>.imp id Nat.not_lt_of_ge
        have hdisj : Disjoint P₁ P₂ :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        rw [Finset.univ_product_univ, hsplit, Finset.sum_union hdisj]
        have hbij : ∑ p ∈ P₂,
            ((-1 : ℤ) ^ (p.1.1 + 1) * (-1 : ℤ) ^ (p.2.1 + 1)) •
              polyBarBasis R (barWordMerge p.2 (barWordMerge p.1 w)) =
          ∑ p ∈ P₁,
            - (((-1 : ℤ) ^ (p.1.1 + 1) * (-1 : ℤ) ^ (p.2.1 + 1)) •
              polyBarBasis R (barWordMerge p.2 (barWordMerge p.1 w))) := by
          refine Finset.sum_bij (fun p hp ↦ (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by
            simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
            omega⟩)) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [P₁, P₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
            omega
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Prod.mk.injEq, Fin.ext_iff] at heq
            exact Prod.ext (Fin.ext heq.2) (Fin.ext (by omega))
          · intro q hq
            simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
            · simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
              omega
            · ext
              · simp; omega
              · simp
          · intro p hp
            simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
            have hlt : p.1.1 < (⟨p.2.1 + 1, by omega⟩ : Fin (j + 1)).1 := by
              change p.1.1 < p.2.1 + 1; omega
            have hcomm := barWordMerge_comm_lt hlt w
            have h1 : (⟨p.2.1 + 1 - 1, by omega⟩ : Fin j) = p.2 := Fin.ext (by simp)
            rw [h1] at hcomm
            rw [hcomm, ← neg_smul]
            congr 1
            have hpow : (-1 : ℤ) ^ (p.2.1 + 1 + 1) = - (-1 : ℤ) ^ (p.2.1 + 1) := by
              rw [pow_succ, mul_neg_one]
            simp only [hpow]
            ring
        rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
      simp_rw [smul_add, Finset.sum_add_distrib]
      rw [← smul_add, ← add_assoc, hfront, zero_add, hdouble]

/-- The `R`-linear extra degeneracy `s` on `PolyBarModule R n`, sending
`r p^d [w]` to `r [p^d | w]` when `d ≠ 0` and `0` when `d = 0`. -/
def polyBarExtraDeg (R : Type*) [CommRing R] (n : ℕ) :
    Module.End R (PolyBarModule R n) :=
  Finsupp.lsum R fun s : BarWord n ↦
    (Finsupp.lsum R fun d : Fin n →₀ ℕ ↦
      if h : d = 0 then (0 : R →ₗ[R] PolyBarModule R n)
      else LinearMap.toSpanSingleton R (PolyBarModule R n)
        (polyBarBasis R (Fin.cons ⟨d, h⟩ s.2))).comp
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
theorem polyBarExtraDeg_single_monomial (R : Type*) [CommRing R] {n : ℕ}
    (s : BarWord n) (d : Fin n →₀ ℕ) (r : R) :
    polyBarExtraDeg R n (Finsupp.single s (MvPolynomial.monomial d r)) =
      if h : d = 0 then 0
      else (MvPolynomial.C r : MvPolynomial (Fin n) R) •
        polyBarBasis R (Fin.cons ⟨d, h⟩ s.2) := by
  rw [polyBarExtraDeg, Finsupp.lsum_single, LinearMap.comp_apply]
  have hmon : (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
      (MvPolynomial.monomial d r) = Finsupp.single d r := rfl
  rw [hmon, Finsupp.lsum_single]
  split_ifs with h
  · rfl
  · simp only [LinearMap.toSpanSingleton_apply]
    rw [← algebraMap_smul (MvPolynomial (Fin n) R) r, MvPolynomial.algebraMap_eq]

/-- Degree-zero extra degeneracy identity: `b (s (a [])) = (a - ε₀(a)) []`. -/
theorem polyBarDiff_polyBarExtraDeg_zero (R : Type*) [CommRing R] {n : ℕ}
    (w : Fin 0 → NonzeroExp n) (a : MvPolynomial (Fin n) R) :
    polyBarDiff R n (polyBarExtraDeg R n (Finsupp.single ⟨0, w⟩ a)) =
      Finsupp.single ⟨0, w⟩ (a - MvPolynomial.C (MvPolynomial.constantCoeff a)) := by
  induction a using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [polyBarExtraDeg_single_monomial]
    by_cases hd : d = 0
    · subst hd
      simp [MvPolynomial.monomial_zero']
    · rw [dite_eq_right hd, map_smul, polyBarDiff_basis_succ, Fin.sum_univ_zero, add_zero,
        Fin.cons_zero, Fin.tail_cons, MvPolynomial.constantCoeff_monomial, ite_eq_right hd,
        map_zero, sub_zero, polyBarBasis_def, smul_smul, MvPolynomial.C_mul_monomial, mul_one,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  | add p q hp hq =>
    simp only [Finsupp.single_add, map_add, hp, hq, add_sub_add_comm]

/-- Positive-degree extra degeneracy identity: `(b ∘ s + s ∘ b) (a [w]) = a [w]` for
length `j + 1 ≥ 1`. -/
theorem polyBarDiff_polyBarExtraDeg_add_succ (R : Type*) [CommRing R] {n j : ℕ}
    (w : Fin (j + 1) → NonzeroExp n) (a : MvPolynomial (Fin n) R) :
    polyBarDiff R n (polyBarExtraDeg R n (Finsupp.single ⟨j + 1, w⟩ a)) +
        polyBarExtraDeg R n (polyBarDiff R n (Finsupp.single ⟨j + 1, w⟩ a)) =
      Finsupp.single ⟨j + 1, w⟩ a := by
  induction a using MvPolynomial.induction_on' with
  | monomial d r =>
    have hcons : ∀ (hd : d ≠ 0) (l : Fin j),
        barWordMerge l.succ (Fin.cons ⟨d, hd⟩ w) = Fin.cons ⟨d, hd⟩ (barWordMerge l w) := by
      intro hd l
      ext k i
      cases k using Fin.cases with
      | zero => simp [barWordMerge]
      | succ k =>
        simp only [barWordMerge, Fin.cons_succ, Fin.val_succ, Nat.add_lt_add_iff_right,
          Nat.add_right_cancel_iff]
        split_ifs <;> rfl
    have hmerge0 : ∀ (hd : d ≠ 0),
        barWordMerge 0 (Fin.cons ⟨d, hd⟩ w) =
          Fin.cons (NonzeroExp.add ⟨d, hd⟩ (w 0)) (Fin.tail w) := by
      intro hd
      ext k i
      cases k using Fin.cases with
      | zero => simp [barWordMerge]
      | succ k => simp [barWordMerge, Fin.tail]
    have hfront :
        polyBarExtraDeg R n (Finsupp.single ⟨j, Fin.tail w⟩
          (MvPolynomial.monomial d r * MvPolynomial.monomial (w 0).1 (1 : R))) =
        (MvPolynomial.C r : MvPolynomial (Fin n) R) • polyBarBasis R (Fin.cons ⟨d + (w 0).1,
          fun h ↦ (w 0).2 (add_eq_zero.mp h).2⟩ (Fin.tail w)) := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one, polyBarExtraDeg_single_monomial,
        dite_eq_right (fun h ↦ (w 0).2 (add_eq_zero.mp h).2)]
    rw [polyBarDiff_single_succ, smul_add, smul_smul, Finset.smul_sum, map_add, map_sum,
      polyBarBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one, hfront]
    have hsum_ed :
        ∑ l : Fin j, polyBarExtraDeg R n
          (MvPolynomial.monomial d r • ((-1 : ℤ) ^ (l.1 + 1) • polyBarBasis R (barWordMerge l w))) =
        ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) •
          if h : d = 0 then (0 : PolyBarModule R n)
          else (MvPolynomial.C r : MvPolynomial (Fin n) R) •
            polyBarBasis R (Fin.cons ⟨d, h⟩ (barWordMerge l w)) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [smul_comm, map_zsmul, polyBarBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one,
          polyBarExtraDeg_single_monomial]
    rw [hsum_ed]
    by_cases hd : d = 0
    · subst hd
      rw [polyBarExtraDeg_single_monomial]
      simp only [↓reduceDIte, map_zero, zero_add, smul_zero, Finset.sum_const_zero, add_zero]
      have hcons0 : Fin.cons ⟨(w 0).1, (w 0).2⟩ (Fin.tail w) = w := by
        ext k i
        cases k using Fin.cases with
        | zero => rfl
        | succ k => rfl
      rw [hcons0, polyBarBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one,
        MvPolynomial.monomial_zero']
    · rw [polyBarExtraDeg_single_monomial, dite_eq_right hd, map_smul, polyBarDiff_basis_succ,
        Fin.sum_univ_succ]
      simp only [hd, ↓reduceDIte, Fin.cons_zero, Fin.tail_cons, Fin.val_zero, zero_add, pow_one,
        neg_smul, one_smul, Fin.val_succ, hmerge0 hd, hcons hd, smul_add, smul_smul,
        MvPolynomial.C_mul_monomial, mul_one, smul_neg, Finset.smul_sum]
      have heq0 :
          Fin.cons (NonzeroExp.add ⟨d, hd⟩ (w 0)) (Fin.tail w) =
            Fin.cons ⟨d + (w 0).1, fun h ↦ (w 0).2 (add_eq_zero.mp h).2⟩ (Fin.tail w) := by
        ext k i; cases k using Fin.cases <;> rfl
      rw [heq0]
      have htail :
          ∑ l : Fin j, (MvPolynomial.C r : MvPolynomial (Fin n) R) • ((-1 : ℤ) ^ (l.1 + 1 + 1) •
              polyBarBasis R (Fin.cons ⟨d, hd⟩ (barWordMerge l w))) +
            ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) •
              ((MvPolynomial.C r : MvPolynomial (Fin n) R) •
                polyBarBasis R (Fin.cons ⟨d, hd⟩ (barWordMerge l w))) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [pow_succ, mul_neg_one, neg_smul, smul_neg, smul_comm]
        exact neg_add_cancel _
      have hmain : MvPolynomial.monomial d r • polyBarBasis R w =
          Finsupp.single ⟨j + 1, w⟩ (MvPolynomial.monomial d r) := by
        rw [polyBarBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [← hmain]
      set x₀ : PolyBarModule R n := MvPolynomial.monomial d r • polyBarBasis R w
      set y₀ : PolyBarModule R n :=
        (MvPolynomial.C r : MvPolynomial (Fin n) R) •
          polyBarBasis R (Fin.cons ⟨d + (w 0).1, fun h ↦ (w 0).2 (add_eq_zero.mp h).2⟩ (Fin.tail w))
      set s₁ : PolyBarModule R n :=
        ∑ l : Fin j, (MvPolynomial.C r : MvPolynomial (Fin n) R) • ((-1 : ℤ) ^ (l.1 + 1 + 1) •
          polyBarBasis R (Fin.cons ⟨d, hd⟩ (barWordMerge l w)))
      set s₂ : PolyBarModule R n :=
        ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • ((MvPolynomial.C r : MvPolynomial (Fin n) R) •
          polyBarBasis R (Fin.cons ⟨d, hd⟩ (barWordMerge l w)))
      calc x₀ + (-y₀ + s₁) + (y₀ + s₂) = x₀ + (y₀ + -y₀) + (s₁ + s₂) := by abel
        _ = x₀ := by rw [add_neg_cancel, add_zero, htail, add_zero]
  | add p q hp hq =>
    simp only [Finsupp.single_add, map_add]
    rw [add_add_add_comm, hp, hq]

end PolyBarComplex

end TauCeti
