module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf

/-!
# Serre Duality, Top-Cohomology Rank, and the Hilbert Polynomial on Projective Space

For a commutative ring `R` and a free `R`-module `M` equipped with a finite basis `b` indexed by
`κ`, this module establishes the stars-and-bars combinatorics of strictly negative Laurent
exponents `TauCeti.SymmetricAlgebra.negativeExponents κ m`, closed-form rank formulas for the top
cohomology `H^{n+1}(ℙ^{n+1}_R, 𝒪(m))`, all-degree Serre duality isomorphisms over an arbitrary
commutative ring `R`, and—over any field `k`—the acyclic vanishing window, Serre reflection of the
truncated Euler characteristic, and the universal rising-factorial Hilbert polynomial of
`ℙ^{n+1}_k`.

## Main declarations

* `TauCeti.SymmetricAlgebra.isEmpty_negativeExponents_of_neg_card_lt`,
  `TauCeti.SymmetricAlgebra.nonempty_negativeExponents_iff`,
  `TauCeti.SymmetricAlgebra.negativeExponentsEquivSym`,
  `TauCeti.SymmetricAlgebra.natCard_negativeExponents_of_le`,
  `TauCeti.SymmetricAlgebra.natCard_negativeExponents_eq_choose`,
  `TauCeti.SymmetricAlgebra.natCard_negativeExponents`,
  `TauCeti.SymmetricAlgebra.uniqueNegativeExponentsNegCard`,
  `TauCeti.SymmetricAlgebra.unique_negativeExponents_neg_card`.
* `Module.Basis.finrank_cohomology_top_twistingSheaf_of_le`,
  `Module.Basis.finrank_cohomology_top_twistingSheaf_eq_choose`,
  `Module.Basis.finrank_cohomology_top_twistingSheaf_eq_ite`,
  `Module.Basis.nonempty_linearEquiv_cohomology_top_twistingSheaf_canonical`,
  `Module.Basis.finrank_cohomology_top_twistingSheaf_canonical`,
  `Module.Basis.nonempty_cohomology_top_twistingSheaf_linearEquiv_dual_zero`,
  `Module.Basis.nonempty_cohomology_zero_twistingSheaf_linearEquiv_dual_top`,
  `Module.Basis.nonempty_cohomology_twistingSheaf_linearEquiv_dual`.
* `AlgebraicGeometry.projectiveHilbertPoly`,
  `Module.Basis.subsingleton_cohomology_twistingSheaf_of_mem_acyclicWindow`,
  `Module.Basis.eulerCharBelow_twistingSheaf_eq_zero_of_mem_acyclicWindow`,
  `Module.Basis.eulerCharBelow_twistingSheaf_zero`,
  `Module.Basis.eulerCharBelow_twistingSheaf_serre_reflection`,
  `Module.Basis.factorial_mul_eulerCharBelow_twistingSheaf`,
  `Module.Basis.cast_eulerCharBelow_twistingSheaf_eq_eval_projectiveHilbertPoly`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules (eulerCharBelow eulerCharBelow_zero eulerCharBelow_succ)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

/-! ### Stars-and-bars combinatorics of strictly negative Laurent exponents -/

namespace TauCeti.SymmetricAlgebra

section NegativeExponents

variable {κ : Type*} [Fintype κ]

/-- Every strictly negative Laurent exponent tuple `e ∈ negativeExponents κ m` has total degree
`m ≤ -card κ`, because each coordinate satisfies `e i ≤ -1`. -/
theorem le_neg_card_of_mem_negativeExponents {m : ℤ} {e : κ → ℤ}
    (he : e ∈ negativeExponents κ m) : m ≤ -(Fintype.card κ : ℤ) := by
  obtain ⟨hsum, hneg⟩ := mem_negativeExponents.mp he
  have hle : ∑ i : κ, e i ≤ ∑ _i : κ, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ ↦ Int.le_sub_one_of_lt (hneg i)
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  omega

/-- When `m > -card κ`, there are no strictly negative Laurent exponent tuples of degree `m`. -/
theorem isEmpty_negativeExponents_of_neg_card_lt {m : ℤ} (hm : -(Fintype.card κ : ℤ) < m) :
    IsEmpty (negativeExponents κ m) :=
  ⟨fun ⟨_, he⟩ ↦ not_le_of_gt hm (le_neg_card_of_mem_negativeExponents he)⟩

/-- When `κ` is nonempty and `m ≤ -card κ`, `negativeExponents κ m` is nonempty: concentrating the
excess `m + card κ` at a single coordinate and assigning `-1` elsewhere gives a valid tuple. -/
theorem nonempty_negativeExponents_of_le [Nonempty κ] {m : ℤ}
    (hm : m ≤ -(Fintype.card κ : ℤ)) : Nonempty (negativeExponents κ m) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  refine ⟨⟨fun i ↦ if i = i₀ then m + (Fintype.card κ : ℤ) - 1 else -1,
    mem_negativeExponents.mpr ⟨?_, fun i ↦ ?_⟩⟩⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have herase : ∑ x ∈ Finset.univ.erase i₀,
        (if x = i₀ then m + (Fintype.card κ : ℤ) - 1 else -1) =
        ∑ _x ∈ Finset.univ.erase i₀, (-1 : ℤ) :=
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      nsmul_eq_mul]
    have hpos : 0 < Fintype.card κ := Fintype.card_pos
    omega
  · split_ifs <;> omega

/-- For nonempty finite `κ`, strictly negative Laurent exponent tuples of degree `m` exist if and
only if `m ≤ -card κ`. -/
theorem nonempty_negativeExponents_iff [Nonempty κ] {m : ℤ} :
    Nonempty (negativeExponents κ m) ↔ m ≤ -(Fintype.card κ : ℤ) :=
  ⟨fun ⟨⟨_, he⟩⟩ ↦ le_neg_card_of_mem_negativeExponents he, nonempty_negativeExponents_of_le⟩

omit [Fintype κ] in
private lemma count_classical_eq [DecidableEq κ] (i : κ) (s : Multiset κ) :
    @Multiset.count κ (Classical.decEq κ) i s = Multiset.count i s := by congr

private lemma count_sum_replicate [DecidableEq κ] (f : κ → ℕ) (i : κ) :
    Multiset.count i (∑ j : κ, Multiset.replicate (f j) j) = f i := by
  rw [Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_count_univ [DecidableEq κ] (s : Multiset κ) :
    (∑ i : κ, Multiset.count i s) = s.card :=
  (Finset.sum_subset (Finset.subset_univ s.toFinset) fun _ _ hi ↦
    Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hi)).symm.trans
    (Multiset.toFinset_sum_count_eq s)

/-- **Stars-and-bars bijection for strictly negative Laurent exponents**: for `m ≤ -card κ`,
sending `e ∈ negativeExponents κ m` to the multiset assigning multiplicity `-1 - e i ≥ 0` to each
`i : κ`, with inverse `s ↦ (i ↦ -1 - count_s(i))`, is an equivalence with
`Sym κ (-m - Fintype.card κ).toNat`. -/
def negativeExponentsEquivSym {m : ℤ} (hm : m ≤ -(Fintype.card κ : ℤ)) :
    negativeExponents κ m ≃ Sym κ (-m - Fintype.card κ).toNat where
  toFun e :=
    ⟨∑ i : κ, Multiset.replicate (-1 - e.1 i).toNat i, by
      rw [Multiset.card_sum]
      simp only [Multiset.card_replicate]
      refine Nat.cast_injective (R := ℤ) ?_
      obtain ⟨hsum, hneg⟩ := mem_negativeExponents.mp e.2
      rw [Nat.cast_sum, Int.toNat_of_nonneg (by omega)]
      have hterm : ∀ i : κ, ((-1 - e.1 i).toNat : ℤ) = -1 - e.1 i :=
        fun i ↦ Int.toNat_of_nonneg (by have := hneg i; omega)
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
      ring⟩
  invFun s :=
    ⟨fun i ↦ -1 - (@Multiset.count κ (Classical.decEq κ) i (s : Multiset κ) : ℤ),
      mem_negativeExponents.mpr ⟨by
        classical
        simp_rw [count_classical_eq]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.cast_sum, sum_count_univ, Sym.card_coe, Int.toNat_of_nonneg (by omega)]
        ring,
        fun i ↦ by
          have hc : 0 ≤ (@Multiset.count κ (Classical.decEq κ) i (s : Multiset κ) : ℤ) :=
            Nat.cast_nonneg _
          omega⟩⟩
  left_inv e := by
    classical
    ext i
    change -1 - (@Multiset.count κ (Classical.decEq κ) i
        (∑ j : κ, Multiset.replicate (-1 - e.1 j).toNat j) : ℤ) = e.1 i
    rw [count_classical_eq, count_sum_replicate (fun j ↦ (-1 - e.1 j).toNat) i]
    have hi := (mem_negativeExponents.mp e.2).2 i
    omega
  right_inv s := by
    classical
    refine Subtype.ext <| Multiset.ext.mpr fun i ↦ ?_
    change Multiset.count i (∑ j : κ, Multiset.replicate
        (-1 - (-1 - (@Multiset.count κ (Classical.decEq κ) j (s : Multiset κ) : ℤ))).toNat j) =
      Multiset.count i (s : Multiset κ)
    simp_rw [count_classical_eq]
    rw [count_sum_replicate]
    omega

/-- Underlying multiset formula for `negativeExponentsEquivSym`. -/
theorem negativeExponentsEquivSym_def {m : ℤ} (hm : m ≤ -(Fintype.card κ : ℤ))
    (e : negativeExponents κ m) :
    (negativeExponentsEquivSym hm e : Multiset κ) =
      ∑ i : κ, Multiset.replicate (-1 - e.1 i).toNat i := by rfl

/-- Multiplicity of `i : κ` in the multiset `negativeExponentsEquivSym hm e`. -/
@[simp]
theorem count_negativeExponentsEquivSym [DecidableEq κ] {m : ℤ}
    (hm : m ≤ -(Fintype.card κ : ℤ)) (e : negativeExponents κ m) (i : κ) :
    Multiset.count i (negativeExponentsEquivSym hm e : Multiset κ) = (-1 - e.1 i).toNat := by
  rw [negativeExponentsEquivSym_def]
  exact count_sum_replicate (fun j ↦ (-1 - e.1 j).toNat) i

/-- Coordinate evaluation of `(negativeExponentsEquivSym hm).symm`. -/
@[simp]
theorem coe_negativeExponentsEquivSym_symm_apply [DecidableEq κ] {m : ℤ}
    (hm : m ≤ -(Fintype.card κ : ℤ)) (s : Sym κ (-m - Fintype.card κ).toNat) (i : κ) :
    ((negativeExponentsEquivSym hm).symm s : κ → ℤ) i =
      -1 - (Multiset.count i (s : Multiset κ) : ℤ) := by
  change -1 - (@Multiset.count κ (Classical.decEq κ) i (s : Multiset κ) : ℤ) =
    -1 - (Multiset.count i (s : Multiset κ) : ℤ)
  rw [count_classical_eq]

/-- For `m ≤ -card κ`, `Nat.card (negativeExponents κ m) = (card κ).multichoose (-m - card κ)`. -/
theorem natCard_negativeExponents_of_le {m : ℤ} (hm : m ≤ -(Fintype.card κ : ℤ)) :
    Nat.card (negativeExponents κ m) =
      (Fintype.card κ).multichoose (-m - Fintype.card κ).toNat := by
  classical
  rw [Nat.card_congr (negativeExponentsEquivSym hm), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose]

omit [Fintype κ] in
private lemma multichoose_eq_choose_sub_one {c j : ℕ} (hc : 0 < c) :
    c.multichoose j = (c + j - 1).choose (c - 1) := by
  rw [Nat.multichoose_eq, show c + j - 1 = c - 1 + j by omega, add_comm (c - 1) j]
  exact Nat.choose_symm_add

/-- When `κ` is nonempty and `m ≤ -card κ`, `Nat.card (negativeExponents κ m)` equals the binomial
coefficient `(-m - 1).choose (card κ - 1)`. -/
theorem natCard_negativeExponents_eq_choose [Nonempty κ] {m : ℤ}
    (hm : m ≤ -(Fintype.card κ : ℤ)) :
    Nat.card (negativeExponents κ m) = (-m - 1).toNat.choose (Fintype.card κ - 1) := by
  rw [natCard_negativeExponents_of_le hm, multichoose_eq_choose_sub_one Fintype.card_pos]
  congr 1
  omega

/-- Closed-form cardinality of `negativeExponents κ m` for every integer `m : ℤ`. -/
theorem natCard_negativeExponents (m : ℤ) :
    Nat.card (negativeExponents κ m) =
      if m ≤ -(Fintype.card κ : ℤ) then
        (Fintype.card κ).multichoose (-m - Fintype.card κ).toNat
      else 0 := by
  split_ifs with hm
  · exact natCard_negativeExponents_of_le hm
  · exact Nat.card_eq_zero.mpr (.inl (isEmpty_negativeExponents_of_neg_card_lt (not_le.mp hm)))

/-- Binomial closed-form cardinality of `negativeExponents κ m` for nonempty `κ` and all `m : ℤ`. -/
theorem natCard_negativeExponents_eq_ite_choose [Nonempty κ] (m : ℤ) :
    Nat.card (negativeExponents κ m) =
      if m ≤ -(Fintype.card κ : ℤ) then (-m - 1).toNat.choose (Fintype.card κ - 1) else 0 := by
  split_ifs with hm
  · exact natCard_negativeExponents_eq_choose hm
  · exact Nat.card_eq_zero.mpr (.inl (isEmpty_negativeExponents_of_neg_card_lt (not_le.mp hm)))

/-- At the critical degree `m = -card κ`, there is a unique strictly negative Laurent exponent
tuple, namely the constant tuple `i ↦ -1`. -/
@[instance_reducible]
def uniqueNegativeExponentsNegCard :
    Unique (negativeExponents κ (-(Fintype.card κ : ℤ))) where
  default := ⟨fun _ ↦ -1, mem_negativeExponents.mpr
    ⟨by simp [Finset.sum_const, Finset.card_univ], fun _ ↦ by decide⟩⟩
  uniq e := by
    ext i
    change e.1 i = -1
    obtain ⟨hsum, hneg⟩ := mem_negativeExponents.mp e.2
    by_contra hne
    have hlt : e.1 i < -1 := by have := hneg i; omega
    have hsum_lt : ∑ j : κ, e.1 j < ∑ _j : κ, (-1 : ℤ) :=
      Finset.sum_lt_sum (fun j _ ↦ Int.le_sub_one_of_lt (hneg j)) ⟨i, Finset.mem_univ i, hlt⟩
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    omega

/-- The underlying function of `(uniqueNegativeExponentsNegCard (κ := κ)).default` is the
constant tuple `fun _ ↦ -1`. -/
@[simp]
theorem coe_default_uniqueNegativeExponentsNegCard :
    ((uniqueNegativeExponentsNegCard (κ := κ)).default : κ → ℤ) = fun _ ↦ -1 := by rfl

/-- Uniqueness characterization at `m = -card κ`: `fun _ ↦ -1` is the unique element of
`negativeExponents κ (-card κ)`. -/
theorem unique_negativeExponents_neg_card :
    ∃! e : κ → ℤ, e ∈ negativeExponents κ (-(Fintype.card κ : ℤ)) :=
  ⟨fun _ ↦ -1, (uniqueNegativeExponentsNegCard (κ := κ)).default.2, fun e he ↦
    congrArg Subtype.val ((uniqueNegativeExponentsNegCard (κ := κ)).uniq ⟨e, he⟩)⟩

/-- At `m = -card κ`, `negativeExponents κ (-card κ)` has cardinality `1`. -/
theorem natCard_negativeExponents_neg_card :
    Nat.card (negativeExponents κ (-(Fintype.card κ : ℤ))) = 1 := by
  let : Unique (negativeExponents κ (-(Fintype.card κ : ℤ))) := uniqueNegativeExponentsNegCard
  exact Nat.card_unique

end NegativeExponents

end TauCeti.SymmetricAlgebra

/-! ### Universal rational rising-factorial Hilbert polynomial -/

namespace AlgebraicGeometry

private lemma factorial_mul_choose_eq_prod (n d : ℕ) :
    (n + 1).factorial * (d + (n + 1)).choose (n + 1) =
      ∏ j ∈ Finset.range (n + 1), (d + j + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Nat.factorial_one, one_mul, Nat.choose_one_right, Finset.prod_range_one]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hstep := Nat.add_one_mul_choose_eq (d + n + 1) (n + 1)
    rw [show d + (n + 1 + 1) = d + n + 1 + 1 by omega, Nat.factorial_succ]
    calc (n + 1 + 1) * (n + 1).factorial * (d + n + 1 + 1).choose (n + 1 + 1)
        = (n + 1).factorial * ((n + 1 + 1) * (d + n + 1 + 1).choose (n + 1 + 1)) := by ring
      _ = (n + 1).factorial * ((d + n + 1 + 1) * (d + n + 1).choose (n + 1)) := by
          rw [mul_comm (n + 1 + 1), ← hstep]
      _ = (n + 1).factorial * (d + (n + 1)).choose (n + 1) * (d + (n + 1) + 1) := by
          rw [add_assoc d n 1]; ring

/-- **Universal Hilbert polynomial of `(n + 1)`-dimensional projective space**:
`((n + 1)!)⁻¹ • ∏_{j = 0}^n (X + (j + 1))` in `ℚ[X]`. -/
def projectiveHilbertPoly (n : ℕ) : Polynomial ℚ :=
  ((n + 1).factorial : ℚ)⁻¹ •
    ∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C ((j : ℚ) + 1))

/-- Definitional unfolding of `projectiveHilbertPoly`. -/
theorem projectiveHilbertPoly_def (n : ℕ) :
    projectiveHilbertPoly n =
      ((n + 1).factorial : ℚ)⁻¹ •
        ∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C ((j : ℚ) + 1)) := by rfl

/-- Evaluation of `projectiveHilbertPoly n` at any rational argument `x : ℚ`. -/
@[simp]
theorem eval_projectiveHilbertPoly (n : ℕ) (x : ℚ) :
    (projectiveHilbertPoly n).eval x =
      ((n + 1).factorial : ℚ)⁻¹ * ∏ j ∈ Finset.range (n + 1), (x + ((j : ℚ) + 1)) := by
  rw [projectiveHilbertPoly_def, Polynomial.eval_smul, Polynomial.eval_prod, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

private lemma monic_prod_linear_projectiveHilbertPoly (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C ((j : ℚ) + 1))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

/-- `projectiveHilbertPoly n` is nonzero for every `n : ℕ`. -/
theorem projectiveHilbertPoly_ne_zero (n : ℕ) : projectiveHilbertPoly n ≠ 0 := by
  rw [projectiveHilbertPoly_def]
  exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (monic_prod_linear_projectiveHilbertPoly n).ne_zero

/-- `projectiveHilbertPoly n` has polynomial degree `n + 1`. -/
@[simp]
theorem degree_projectiveHilbertPoly (n : ℕ) :
    (projectiveHilbertPoly n).degree = (n + 1 : WithBot ℕ) := by
  have hreg : IsSMulRegular ℚ (((n + 1).factorial : ℚ)⁻¹) :=
    (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).isSMulRegular _
  rw [projectiveHilbertPoly_def, Polynomial.degree_smul_of_smul_regular _ hreg,
    Polynomial.degree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
  simp only [Polynomial.degree_X_add_C, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rfl

/-- `projectiveHilbertPoly n` has leading coefficient `((n + 1)!)⁻¹`. -/
@[simp]
theorem leadingCoeff_projectiveHilbertPoly (n : ℕ) :
    (projectiveHilbertPoly n).leadingCoeff = ((n + 1).factorial : ℚ)⁻¹ := by
  rw [projectiveHilbertPoly_def, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, (monic_prod_linear_projectiveHilbertPoly n).leadingCoeff, mul_one]

/-- Normalization of `projectiveHilbertPoly n` at `0`: `P_{n+1}(0) = 1`. -/
theorem eval_projectiveHilbertPoly_zero (n : ℕ) :
    (projectiveHilbertPoly n).eval 0 = 1 := by
  rw [eval_projectiveHilbertPoly]
  have hprod : (∏ j ∈ Finset.range (n + 1), ((0 : ℚ) + ((j : ℚ) + 1))) =
      ((n + 1).factorial : ℚ) := by
    have hnat := factorial_mul_choose_eq_prod n 0
    rw [zero_add, Nat.choose_self, mul_one] at hnat
    have hq := congrArg (Nat.cast (R := ℚ)) hnat.symm
    rw [Nat.cast_prod] at hq
    exact (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring).trans hq
  rw [hprod]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Every integer `-1, -2, ..., -(n + 1)` is a root of `projectiveHilbertPoly n`. -/
theorem isRoot_projectiveHilbertPoly_of_lt (n : ℕ) {j : ℕ} (hj : j < n + 1) :
    (projectiveHilbertPoly n).IsRoot (-((j : ℚ) + 1)) := by
  rw [Polynomial.IsRoot.def, eval_projectiveHilbertPoly,
    Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by ring), mul_zero]

/-- Exact characterization of the rational roots of `projectiveHilbertPoly n`: `x : ℚ` is a root
if and only if `x = -(j + 1)` for some `j < n + 1`. -/
theorem isRoot_projectiveHilbertPoly_iff (n : ℕ) (x : ℚ) :
    (projectiveHilbertPoly n).IsRoot x ↔ ∃ j < n + 1, x = -((j : ℚ) + 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj, hx⟩ ↦ hx ▸ isRoot_projectiveHilbertPoly_of_lt n hj⟩
  rw [Polynomial.IsRoot.def, eval_projectiveHilbertPoly, mul_eq_zero, Finset.prod_eq_zero_iff] at h
  have hinv : (((n + 1).factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  obtain ⟨j, hj, hj0⟩ := h.resolve_left hinv
  exact ⟨j, Finset.mem_range.mp hj, by linarith⟩

/-- Serre reflection symmetry of `projectiveHilbertPoly n`:
`P_{n+1}(-x - (n + 2)) = (-1)^{n+1} P_{n+1}(x)` for every `x : ℚ`. -/
theorem eval_projectiveHilbertPoly_reflection (n : ℕ) (x : ℚ) :
    (projectiveHilbertPoly n).eval (-x - (n + 2 : ℚ)) =
      (-1) ^ (n + 1) * (projectiveHilbertPoly n).eval x := by
  rw [eval_projectiveHilbertPoly, eval_projectiveHilbertPoly, mul_left_comm,
    show (-1 : ℚ) ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), (-1 : ℚ) by
      rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_range_reflect (fun j ↦ (-1 : ℚ) * (x + ((j : ℚ) + 1))) (n + 1)]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.cast_sub hjle]
  ring

end AlgebraicGeometry

/-! ### Top-cohomology rank, Serre duality over `CommRing`, and the Hilbert polynomial -/

namespace Module.Basis

open TauCeti.SymmetricAlgebra (negativeExponents negativeExponentsEquivSym
  uniqueNegativeExponentsNegCard cohomologyZeroTwistingSheafBasis
  finrank_cohomology_zero_twistingSheaf subsingleton_cohomology_zero_twistingSheaf_of_neg
  natCard_negativeExponents_of_le natCard_negativeExponents_eq_choose natCard_negativeExponents
  natCard_negativeExponents_eq_ite_choose)

universe u

section Helpers

variable {R : Type*} [CommSemiring R]

private def linearEquivOfSubsingleton {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] [Subsingleton A] [Subsingleton B] : A ≃ₗ[R] B where
  toFun := 0
  invFun := 0
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

private lemma subsingleton_dual_of_subsingleton {A : Type*} [AddCommMonoid A] [Module R A]
    [Subsingleton A] : Subsingleton (Module.Dual R A) :=
  ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

end Helpers

section CommRing

variable {R : Type u} {M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
  {κ : Type*} [Fintype κ]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-- **Canonical twist isomorphism on projective space over an arbitrary commutative ring**:
`H^{n+1}(ℙ^{n+1}_R, 𝒪(-n - 2)) ≃ₗ[R] R` whenever `b` is a finite basis of `M` of cardinality
`n + 2`. -/
theorem nonempty_linearEquiv_cohomology_top_twistingSheaf_canonical
    (b : Module.Basis κ R M) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 (-(n + 2 : ℤ))) (n + 1) ≃ₗ[R] R) := by
  obtain ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf (-(n + 2 : ℤ)) hn
  have hm : (-(n + 2 : ℤ)) = -(Fintype.card κ : ℤ) := by rw [hn]; push_cast; ring
  let eIdx : negativeExponents κ (-(n + 2 : ℤ)) ≃ negativeExponents κ (-(Fintype.card κ : ℤ)) :=
    Equiv.cast (congrArg (fun z ↦ ↥(negativeExponents κ z)) hm)
  let : Unique (negativeExponents κ (-(Fintype.card κ : ℤ))) := uniqueNegativeExponentsNegCard
  exact ⟨((φ.trans (Finsupp.domLCongr eIdx)).trans
    (Finsupp.linearEquivFunOnFinite R R _)).trans (LinearEquiv.funUnique _ R R)⟩

/-- **Acyclic vanishing window over an arbitrary commutative ring**: for every integer `m` in the
range `-(n + 1) ≤ m < 0` and every degree `q : ℕ`, `H^q(ℙ^{n+1}_R, 𝒪(m))` is trivial. -/
theorem subsingleton_cohomology_twistingSheaf_of_mem_acyclicWindow
    (b : Module.Basis κ R M) {n : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ}
    (hm₁ : -(n + 1 : ℤ) ≤ m) (hm₂ : m < 0) (q : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases q with _ | q
  · exact subsingleton_cohomology_zero_twistingSheaf_of_neg hm₂ b
  · exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by omega) q.succ_pos

/-- **Serre duality in top degree over an arbitrary commutative ring**: for every `m : ℤ`,
`H^{n+1}(ℙ^{n+1}_R, 𝒪(m))` is `R`-linearly isomorphic to the `R`-linear dual of
`H^0(ℙ^{n+1}_R, 𝒪(-m - (n + 2)))`. -/
theorem nonempty_cohomology_top_twistingSheaf_linearEquiv_dual_zero
    (b : Module.Basis κ R M) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1) ≃ₗ[R]
      Module.Dual R (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) 0)) := by
  classical
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases lt_or_ge (-(n + 2 : ℤ)) m with hm | hm
  · have htop : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :=
      b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by omega) (Nat.succ_pos n)
    have hzero : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) 0) :=
      subsingleton_cohomology_zero_twistingSheaf_of_neg (by omega) b
    have hdual : Subsingleton (Module.Dual R
        (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) 0)) := subsingleton_dual_of_subsingleton
    exact ⟨linearEquivOfSubsingleton⟩
  · obtain ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf m hn
    have hmκ : m ≤ -(Fintype.card κ : ℤ) := by omega
    set j : ℕ := (-m - Fintype.card κ).toNat with hj_def
    have hj : -m - (n + 2 : ℤ) = (j : ℤ) := by
      rw [hj_def, hn]; exact (Int.toNat_of_nonneg (by omega)).symm
    rw [hj]
    let b₀ := cohomologyZeroTwistingSheafBasis j b
    exact ⟨(((φ.trans (Finsupp.domLCongr (negativeExponentsEquivSym hmκ))).trans
      b₀.repr.symm).trans b₀.toDualEquiv)⟩

/-- **Serre duality in degree zero over an arbitrary commutative ring**: for every `m : ℤ`,
`H^0(ℙ^{n+1}_R, 𝒪(m))` is `R`-linearly isomorphic to the `R`-linear dual of
`H^{n+1}(ℙ^{n+1}_R, 𝒪(-m - (n + 2)))`. -/
theorem nonempty_cohomology_zero_twistingSheaf_linearEquiv_dual_top
    (b : Module.Basis κ R M) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 m) 0 ≃ₗ[R]
      Module.Dual R (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 1))) := by
  classical
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases lt_or_ge m 0 with hm | hm
  · have hzero : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) 0) :=
      subsingleton_cohomology_zero_twistingSheaf_of_neg hm b
    have htop : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 1)) :=
      b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by omega) (Nat.succ_pos n)
    have hdual : Subsingleton (Module.Dual R
        (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 1))) :=
      subsingleton_dual_of_subsingleton
    exact ⟨linearEquivOfSubsingleton⟩
  · lift m to ℕ using hm
    obtain ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf (-(m : ℤ) - (n + 2)) hn
    have hmκ : -(m : ℤ) - (n + 2) ≤ -(Fintype.card κ : ℤ) := by omega
    have htoNat : (-(-(m : ℤ) - (n + 2)) - Fintype.card κ).toNat = m := by omega
    let eSym : negativeExponents κ (-(m : ℤ) - (n + 2)) ≃ Sym κ m :=
      (negativeExponentsEquivSym hmκ).trans (Equiv.cast (congrArg (Sym κ) htoNat))
    let ψ : Cohomology (Proj.twistingSheaf 𝒜 (-(m : ℤ) - (n + 2))) (n + 1) ≃ₗ[R]
        Cohomology (Proj.twistingSheaf 𝒜 (m : ℤ)) 0 :=
      (φ.trans (Finsupp.domLCongr eSym)).trans (cohomologyZeroTwistingSheafBasis m b).repr.symm
    let bTop : Module.Basis (Sym κ m) R
        (Cohomology (Proj.twistingSheaf 𝒜 (-(m : ℤ) - (n + 2))) (n + 1)) :=
      (cohomologyZeroTwistingSheafBasis m b).map ψ.symm
    exact ⟨ψ.symm.trans bTop.toDualEquiv⟩

/-- **All-degree Serre duality on `ℙ^{n+1}_R` over an arbitrary commutative ring**: for every
twist `m : ℤ` and every degree `q ≤ n + 1`, `H^q(ℙ^{n+1}_R, 𝒪(m))` is `R`-linearly isomorphic to
`Hom_R(H^{n+1-q}(ℙ^{n+1}_R, 𝒪(-m - (n + 2))), R)`. -/
theorem nonempty_cohomology_twistingSheaf_linearEquiv_dual
    (b : Module.Basis κ R M) (m : ℤ) {n q : ℕ} (hn : Fintype.card κ = n + 2) (hq : q ≤ n + 1) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 m) q ≃ₗ[R]
      Module.Dual R (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 1 - q))) := by
  rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq0
  · rw [Nat.sub_zero]; exact b.nonempty_cohomology_zero_twistingSheaf_linearEquiv_dual_top m hn
  · rcases eq_or_lt_of_le hq with rfl | hqn
    · rw [Nat.sub_self]; exact b.nonempty_cohomology_top_twistingSheaf_linearEquiv_dual_zero m hn
    · have h1 : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q) :=
        b.subsingleton_cohomology_twistingSheaf_of_lt_card m hq0 (by omega)
      have h2 : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 1 - q)) :=
        b.subsingleton_cohomology_twistingSheaf_of_lt_card (-m - (n + 2)) (by omega) (by omega)
      have hdual : Subsingleton (Module.Dual R
          (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 1 - q))) :=
        subsingleton_dual_of_subsingleton
      exact ⟨linearEquivOfSubsingleton⟩

end CommRing

section NontrivialCommRing

variable {R : Type u} {M : Type u} [CommRing R] [Nontrivial R] [AddCommMonoid M] [Module R M]
  {κ : Type*} [Fintype κ]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-- For `m ≤ -(n + 2)` over a nonzero commutative ring `R`, the free `R`-module
`H^{n+1}(ℙ^{n+1}_R, 𝒪(m))` has rank `(n + 2).multichoose (-m - (n + 2))`. -/
theorem finrank_cohomology_top_twistingSheaf_of_le
    (b : Module.Basis κ R M) {n : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ}
    (hm : m ≤ -(n + 2 : ℤ)) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) =
      (n + 2).multichoose (-m - (n + 2)).toNat := by
  rw [b.finrank_cohomology_top_twistingSheaf m hn, natCard_negativeExponents_of_le (by omega), hn]
  push_cast; rfl

/-- Binomial closed-form rank of `H^{n+1}(ℙ^{n+1}_R, 𝒪(m))` for `m ≤ -(n + 2)` over a nonzero
commutative ring `R`: `rank_R H^{n+1}(𝒪(m)) = (-m - 1).choose (n + 1)`. -/
theorem finrank_cohomology_top_twistingSheaf_eq_choose
    (b : Module.Basis κ R M) {n : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ}
    (hm : m ≤ -(n + 2 : ℤ)) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) =
      (-m - 1).toNat.choose (n + 1) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  rw [b.finrank_cohomology_top_twistingSheaf m hn, natCard_negativeExponents_eq_choose (by omega),
    show Fintype.card κ - 1 = n + 1 by omega]

/-- All-`m` multichoose closed-form rank of `H^{n+1}(ℙ^{n+1}_R, 𝒪(m))` over a nonzero `CommRing`. -/
theorem finrank_cohomology_top_twistingSheaf_eq_ite
    (b : Module.Basis κ R M) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) =
      if m ≤ -(n + 2 : ℤ) then (n + 2).multichoose (-m - (n + 2)).toNat else 0 := by
  rw [b.finrank_cohomology_top_twistingSheaf m hn, natCard_negativeExponents, hn]
  push_cast; rfl

/-- All-`m` binomial closed-form rank of `H^{n+1}(ℙ^{n+1}_R, 𝒪(m))` over a nonzero `CommRing`. -/
theorem finrank_cohomology_top_twistingSheaf_eq_ite_choose
    (b : Module.Basis κ R M) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) =
      if m ≤ -(n + 2 : ℤ) then (-m - 1).toNat.choose (n + 1) else 0 := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hcard : -(Fintype.card κ : ℤ) = -(n + 2 : ℤ) := by rw [hn]; push_cast; ring
  rw [b.finrank_cohomology_top_twistingSheaf m hn, natCard_negativeExponents_eq_ite_choose,
    hcard, show Fintype.card κ - 1 = n + 1 by omega]

/-- At the canonical twist `m = -(n + 2)` over a nonzero commutative ring `R`,
`H^{n+1}(ℙ^{n+1}_R, 𝒪(-n - 2))` has rank `1`. -/
theorem finrank_cohomology_top_twistingSheaf_canonical
    (b : Module.Basis κ R M) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 (-(n + 2 : ℤ))) (n + 1)) = 1 := by
  obtain ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf_canonical hn
  rw [φ.finrank_eq, Module.finrank_self]

end NontrivialCommRing

section Field

variable {k : Type u} {V : Type u} [Field k] [AddCommMonoid V] [Module k V]
  {κ : Type*} [Fintype κ]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k V

private lemma eulerCharBelow_twistingSheaf_below_top
    (b : Module.Basis κ k V) (m : ℤ) {n r : ℕ} (hn : Fintype.card κ = n + 2) (hr : r ≤ n) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (r + 1) =
      (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) : ℤ) := by
  induction r with
  | zero => rw [eulerCharBelow_succ, eulerCharBelow_zero]; ring
  | succ r ih =>
    have hsub : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) (r + 1)) :=
      b.subsingleton_cohomology_twistingSheaf_of_lt_card m (Nat.succ_pos r) (by omega)
    rw [eulerCharBelow_succ, ih (by omega),
      (Module.finrank_zero_of_subsingleton :
        Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) (r + 1)) = 0)]
    ring

/-- **Two-term Euler-characteristic reduction on `ℙ^{n+1}_k`**: because intermediate cohomology
vanishes in degrees `0 < q < n + 1`, `χ_{≤ n + 2}(ℙ^{n+1}_k, 𝒪(m))` reduces to
`dim_k H^0(𝒪(m)) + (-1)^{n+1} dim_k H^{n+1}(𝒪(m))`. -/
theorem eulerCharBelow_twistingSheaf_eq_add
    (b : Module.Basis κ k V) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) =
      (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) : ℤ) +
        (-1) ^ (n + 1) * (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) : ℤ) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, eulerCharBelow_succ,
    b.eulerCharBelow_twistingSheaf_below_top m hn le_rfl]

/-- **Acyclic vanishing of the Euler characteristic**: for `-(n + 1) ≤ m < 0`,
`χ_{≤ n + 2}(ℙ^{n+1}_k, 𝒪(m)) = 0`. -/
theorem eulerCharBelow_twistingSheaf_eq_zero_of_mem_acyclicWindow
    (b : Module.Basis κ k V) {n : ℕ} (hn : Fintype.card κ = n + 2) {m : ℤ}
    (hm₁ : -(n + 1 : ℤ) ≤ m) (hm₂ : m < 0) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) = 0 := by
  have h0 := b.subsingleton_cohomology_twistingSheaf_of_mem_acyclicWindow hn hm₁ hm₂ 0
  have htop := b.subsingleton_cohomology_twistingSheaf_of_mem_acyclicWindow hn hm₁ hm₂ (n + 1)
  rw [b.eulerCharBelow_twistingSheaf_eq_add m hn,
    (Module.finrank_zero_of_subsingleton :
      Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) = 0),
    (Module.finrank_zero_of_subsingleton :
      Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) = 0)]
  ring

/-- **Structure-sheaf Euler-characteristic normalization**: `χ_{≤ n + 2}(ℙ^{n+1}_k, 𝒪(0)) = 1`. -/
theorem eulerCharBelow_twistingSheaf_zero
    (b : Module.Basis κ k V) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 0) (n + 2) = 1 := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htop : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 0) (n + 1)) :=
    b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by omega) (Nat.succ_pos n)
  rw [b.eulerCharBelow_twistingSheaf_eq_add 0 hn, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    finrank_cohomology_zero_twistingSheaf 0 b, Nat.multichoose_zero_right,
    (Module.finrank_zero_of_subsingleton :
      Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 ((0 : ℕ) : ℤ)) (n + 1)) = 0)]
  ring

/-- **Serre reflection of the Euler characteristic on `ℙ^{n+1}_k`**: for every `m : ℤ`,
`χ_{≤ n + 2}(ℙ^{n+1}_k, 𝒪(-m - (n + 2))) = (-1)^{n+1} χ_{≤ n + 2}(ℙ^{n+1}_k, 𝒪(m))`. -/
theorem eulerCharBelow_twistingSheaf_serre_reflection
    (b : Module.Basis κ k V) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 2) =
      (-1) ^ (n + 1) * eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) := by
  obtain ⟨φ_top⟩ := b.nonempty_cohomology_top_twistingSheaf_linearEquiv_dual_zero m hn
  obtain ⟨φ_zero⟩ := b.nonempty_cohomology_zero_twistingSheaf_linearEquiv_dual_top m hn
  have htop_eq : Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) 0) =
      Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) := by
    rw [φ_top.finrank_eq, Subspace.dual_finrank_eq]
  have hzero_eq : Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 1)) =
      Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) := by
    rw [φ_zero.finrank_eq, Subspace.dual_finrank_eq]
  calc eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 2)
      = (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) : ℤ) +
          (-1) ^ (n + 1) * (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) : ℤ) := by
        rw [b.eulerCharBelow_twistingSheaf_eq_add (-m - (n + 2)) hn, htop_eq, hzero_eq]
    _ = (-1) ^ (n + 1) * (-1) ^ (n + 1) *
          (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) : ℤ) +
        (-1) ^ (n + 1) * (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) : ℤ) := by
        rw [← mul_pow]; norm_num
    _ = (-1) ^ (n + 1) * eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) := by
        rw [b.eulerCharBelow_twistingSheaf_eq_add m hn]; ring

private lemma factorial_mul_multichoose_succ (n d : ℕ) :
    (n + 1).factorial * (n + 2).multichoose d = ∏ j ∈ Finset.range (n + 1), (d + j + 1) := by
  have hmc : (n + 2).multichoose d = (d + (n + 1)).choose (n + 1) := by
    rw [Nat.multichoose_eq, show n + 2 + d - 1 = n + 1 + d by omega, add_comm (n + 1) d]
    exact Nat.choose_symm_add
  rw [hmc]
  exact AlgebraicGeometry.factorial_mul_choose_eq_prod n d

private lemma factorial_mul_eulerCharBelow_of_nonneg
    (b : Module.Basis κ k V) {n : ℕ} (hn : Fintype.card κ = n + 2) (d : ℕ) :
    ((n + 1).factorial : ℤ) * eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 (d : ℤ)) (n + 2) =
      ∏ j ∈ Finset.range (n + 1), ((d : ℤ) + (j : ℤ) + 1) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htop : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (d : ℤ)) (n + 1)) :=
    b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by omega) (Nat.succ_pos n)
  rw [b.eulerCharBelow_twistingSheaf_eq_add (d : ℤ) hn, finrank_cohomology_zero_twistingSheaf d b,
    hn, (Module.finrank_zero_of_subsingleton :
      Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 (d : ℤ)) (n + 1)) = 0)]
  simp only [CharP.cast_eq_zero, mul_zero, add_zero]
  have hnat := congrArg (Nat.cast (R := ℤ)) (factorial_mul_multichoose_succ n d)
  rw [Nat.cast_mul, Nat.cast_prod] at hnat
  exact hnat.trans (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)

/-- **Universal cleared-factorial Hilbert polynomial on `ℙ^{n+1}_k`**: for every field `k`,
every `n : ℕ`, and every twist `m : ℤ`,
`(n + 1)! * χ_{≤ n + 2}(ℙ^{n+1}_k, 𝒪(m)) = ∏_{j = 0}^n (m + j + 1)`. -/
theorem factorial_mul_eulerCharBelow_twistingSheaf
    (b : Module.Basis κ k V) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    ((n + 1).factorial : ℤ) * eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) =
      ∏ j ∈ Finset.range (n + 1), (m + (j : ℤ) + 1) := by
  rcases le_or_gt 0 m with hm0 | hm0
  · lift m to ℕ using hm0; exact b.factorial_mul_eulerCharBelow_of_nonneg hn m
  · rcases le_or_gt (-(n + 1 : ℤ)) m with hwin | hmle
    · rw [b.eulerCharBelow_twistingSheaf_eq_zero_of_mem_acyclicWindow hn hwin hm0, mul_zero]
      symm
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (show (-m - 1).toNat < n + 1 by omega)) ?_
      rw [Int.toNat_of_nonneg (by omega)]; ring
    · set d : ℕ := (-m - (n + 2)).toNat
      have hd : (d : ℤ) = -m - (n + 2) := Int.toNat_of_nonneg (by omega)
      have hm_eq : m = -(d : ℤ) - (n + 2) := by omega
      rw [hm_eq, b.eulerCharBelow_twistingSheaf_serre_reflection (d : ℤ) hn,
        mul_left_comm, b.factorial_mul_eulerCharBelow_of_nonneg hn d,
        show (-1 : ℤ) ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), (-1 : ℤ) by
          rw [Finset.prod_const, Finset.card_range],
        ← Finset.prod_mul_distrib,
        ← Finset.prod_range_reflect (fun j ↦ (-1 : ℤ) * ((d : ℤ) + (j : ℤ) + 1)) (n + 1)]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, Nat.cast_sub hjle]; ring

/-- **Rational Hilbert-polynomial evaluation on `ℙ^{n+1}_k`**: for every field `k`, every `n : ℕ`,
and every `m : ℤ`, `(χ_{≤ n + 2}(ℙ^{n+1}_k, 𝒪(m)) : ℚ) = (projectiveHilbertPoly n).eval (m : ℚ)`. -/
theorem cast_eulerCharBelow_twistingSheaf_eq_eval_projectiveHilbertPoly
    (b : Module.Basis κ k V) (m : ℤ) {n : ℕ} (hn : Fintype.card κ = n + 2) :
    (eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) : ℚ) =
      (projectiveHilbertPoly n).eval (m : ℚ) := by
  have hfac : (((n + 1).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hint := congrArg (Int.cast (R := ℚ)) (b.factorial_mul_eulerCharBelow_twistingSheaf m hn)
  push_cast at hint
  have hprod : ∏ j ∈ Finset.range (n + 1), ((m : ℚ) + ((j : ℚ) + 1)) =
      ∏ j ∈ Finset.range (n + 1), ((m : ℚ) + (j : ℚ) + 1) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [eval_projectiveHilbertPoly, hprod, ← hint, inv_mul_cancel_left₀ hfac]

end Field

end Module.Basis

/-! ### Concrete `[Nontrivial]` and acyclic witnesses on `ℙ²_ℚ` -/

namespace AlgebraicGeometry

section ProjectivePlaneWitnesses

local notation "𝒜₂" => TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 3 → ℚ)

/-- Combinatorial non-vacuity witness: `negativeExponents (Fin 3) (-4)` contains two distinct
exponent tuples `![-2, -1, -1]` and `![-1, -2, -1]` and is therefore `Nontrivial`. -/
theorem nontrivial_negativeExponents_fin_three_neg_four :
    Nontrivial (TauCeti.SymmetricAlgebra.negativeExponents (Fin 3) (-4)) :=
  ⟨⟨![-2, -1, -1], TauCeti.SymmetricAlgebra.mem_negativeExponents.mpr
      ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩⟩,
    ⟨![-1, -2, -1], TauCeti.SymmetricAlgebra.mem_negativeExponents.mpr
      ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩⟩,
    fun h ↦ by have h0 := congrArg (fun x ↦ x.1 0) h; norm_num at h0⟩

/-- Combinatorial emptiness witness: `negativeExponents (Fin 3) (-2)` is empty because `-2 > -3`. -/
theorem isEmpty_negativeExponents_fin_three_neg_two :
    IsEmpty (TauCeti.SymmetricAlgebra.negativeExponents (Fin 3) (-2)) :=
  TauCeti.SymmetricAlgebra.isEmpty_negativeExponents_of_neg_card_lt
    (by simp only [Fintype.card_fin]; omega)

/-- On `ℙ²_ℚ`, `dim_ℚ H^0(ℙ²_ℚ, 𝒪(1)) = 3`. -/
theorem finrank_cohomology_zero_projectivePlane_one :
    Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜₂ 1) 0) = 3 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
    TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf 1 (Pi.basisFun ℚ (Fin 3)),
    Fintype.card_fin, Nat.multichoose_eq]
  decide

/-- Active `[Nontrivial]` witness: `H^0(ℙ²_ℚ, 𝒪(1))` is nontrivial. -/
theorem nontrivial_cohomology_zero_projectivePlane_one :
    Nontrivial (Cohomology (Proj.twistingSheaf 𝒜₂ 1) 0) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜₂ 1) 0) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [finrank_cohomology_zero_projectivePlane_one] at hzero
  omega

/-- Total acyclicity witness at `m = -1` on `ℙ²_ℚ`: `H^q(ℙ²_ℚ, 𝒪(-1)) = 0` for every `q : ℕ`. -/
theorem subsingleton_cohomology_projectivePlane_neg_one (q : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜₂ (-1)) q) :=
  (Pi.basisFun ℚ (Fin 3)).subsingleton_cohomology_twistingSheaf_of_mem_acyclicWindow
    (n := 1) (Fintype.card_fin 3) (by omega) (by omega) q

/-- Total acyclicity witness at `m = -2` on `ℙ²_ℚ`: `H^q(ℙ²_ℚ, 𝒪(-2)) = 0` for every `q : ℕ`. -/
theorem subsingleton_cohomology_projectivePlane_neg_two (q : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜₂ (-2)) q) :=
  (Pi.basisFun ℚ (Fin 3)).subsingleton_cohomology_twistingSheaf_of_mem_acyclicWindow
    (n := 1) (Fintype.card_fin 3) (by omega) (by omega) q

/-- Canonical top-cohomology rank witness on `ℙ²_ℚ`: `dim_ℚ H^2(ℙ²_ℚ, 𝒪(-3)) = 1`. -/
theorem finrank_cohomology_two_projectivePlane_neg_three :
    Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜₂ (-3)) 2) = 1 :=
  (Pi.basisFun ℚ (Fin 3)).finrank_cohomology_top_twistingSheaf_canonical
    (n := 1) (Fintype.card_fin 3)

/-- Active `[Nontrivial]` witness for canonical top cohomology: `H^2(ℙ²_ℚ, 𝒪(-3))` is nontrivial. -/
theorem nontrivial_cohomology_two_projectivePlane_neg_three :
    Nontrivial (Cohomology (Proj.twistingSheaf 𝒜₂ (-3)) 2) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜₂ (-3)) 2) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [finrank_cohomology_two_projectivePlane_neg_three] at hzero
  omega

/-- Cleared-denominator quadratic Hilbert polynomial on `ℙ²_ℚ`:
`2 * χ_{≤ 3}(ℙ²_ℚ, 𝒪(m)) = (m + 1) * (m + 2)` for every `m : ℤ`. -/
theorem eulerCharBelow_projectivePlane (m : ℤ) :
    2 * eulerCharBelow ℚ (Proj 𝒜₂) (Proj.twistingSheaf 𝒜₂ m) 3 = (m + 1) * (m + 2) := by
  have h := (Pi.basisFun ℚ (Fin 3)).factorial_mul_eulerCharBelow_twistingSheaf m
    (n := 1) (Fintype.card_fin 3)
  simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one] at h
  linear_combination h

end ProjectivePlaneWitnesses

end AlgebraicGeometry
