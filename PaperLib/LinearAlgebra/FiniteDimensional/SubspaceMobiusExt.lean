/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

import Mathlib.Data.Finset.Interval
import Mathlib.FieldTheory.Finiteness
import PaperLib.Order.MobiusInversion.Inversion

/-!
# Möbius Inversion on Finite-Dimensional Subspace Lattices

This module establishes the explicit Möbius function and interval inversion formulas on the
subspace lattice `Submodule F V` of a finite-dimensional left vector space $V$ over a finite
division ring $F$ of cardinality $q = |F|$, together with counting applications, proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Alternating Gaussian binomial vanishing**: specializing the $q$-binomial theorem
  `prod_one_sub_mul_pow_eq_sum_qBinom` at $z = 1$ yields
  $\sum_{k=0}^{n} (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q = \delta_{n, 0}$.
- **Subspace lattice Möbius function & inversion**: for $U, W \le V$, the lattice Möbius
  coefficient `Submodule.mobiusCoeff` equals
  $(-1)^{\dim W - \dim U} q^{\binom{\dim W - \dim U}{2}}$ when $U \le W$ and $0$ otherwise. We
  prove both interval orthogonality identities, lower and upper Möbius inversion on
  `Submodule F V` (`Submodule.moebius_lower_inversion_iff`,
  `Submodule.moebius_upper_inversion_iff`), and the identification with `IncidenceAlgebra.mu ℤ U W`
  (`IncidenceAlgebra.mu_submodule_eq`).
- **Spanning tuples, matrix column spaces, and join complements**: inverting along containment
  gives the exact integer formula for the number of $\iota$-indexed tuples spanning a given
  subspace $U$ (`Submodule.natCard_span_range_eq`), the number of matrices `M : Matrix ρ ι F` with
  column space `U` (`Matrix.natCard_colSpan_eq`), and the number of $v$-dimensional subspaces
  $W \le V$ joining with $U$ to the whole space $V$ (`Submodule.natCard_sup_eq_top_and_finrank_eq`).

## Main definitions

- `Submodule.mobiusCoeff`: explicit integer-valued subspace-lattice Möbius coefficient
  `(-1)^(dim W - dim U) * |F|^((dim W - dim U).choose 2)` for `U ≤ W` and `0` otherwise.

## Main results

- `Submodule.sum_neg_one_pow_mul_pow_choose_two_mul_qBinom`,
  `Submodule.sum_neg_one_pow_sub_mul_pow_choose_two_mul_qBinom`: alternating $q$-binomial
  identities.
- `Submodule.mobiusCoeff_def`, `Submodule.mobiusCoeff_self`, `Submodule.mobiusCoeff_of_le`,
  `Submodule.mobiusCoeff_of_not_le`: defining characterization and evaluation lemmas for
  `Submodule.mobiusCoeff`.
- `Submodule.sum_mobiusCoeff_Icc_left`, `Submodule.sum_mobiusCoeff_Icc_right`: left and right
  interval orthogonality on `Submodule F V`.
- `Submodule.moebius_lower_inversion_iff`, `Submodule.moebius_upper_inversion_iff`: lower and
  upper Möbius inversion on `Submodule F V`.
- `IncidenceAlgebra.mu_submodule_eq`: equality of `IncidenceAlgebra.mu ℤ U W` and
  `Submodule.mobiusCoeff F U W`.
- `Submodule.natCard_span_range_eq`, `Matrix.natCard_colSpan_eq`,
  `Submodule.natCard_sup_eq_top_and_finrank_eq`: spanning tuple, column-space, and
  join-complement enumeration formulas.
- `Submodule.mobiusCoeff_zmod_two_fin_two_witness`: concrete non-vacuity witness on
  $\mathbb{F}_2^2$.

## References

- P. Hall, *The Eulerian functions of a group*, Quart. J. Math. **os-7** (1936), 134–151,
  doi:10.1093/qmath/os-7.1.134.
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius Functions*,
  Z. Wahrscheinlichkeitstheorie und Verwandte Gebiete **2** (1964), 340–368,
  doi:10.1007/bf00531932.
- R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*,
  J. Combin. Theory Ser. A **20** (1976), 336–356, doi:10.1016/0097-3165(76)90028-5.
- [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], 2nd ed., Cambridge Studies
  in Advanced Mathematics **49**, Cambridge University Press (2012), ISBN 978-1-107-60262-5.

## Tags

subspace lattice, Möbius inversion, Gaussian binomial, incidence algebra, finite vector space
-/

public section

namespace Submodule

section AlternatingQBinom

/-- Alternating Gaussian binomial identity over any commutative ring `R`:
$\sum_{k=0}^{n} (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q = [n = 0]$. -/
theorem sum_neg_one_pow_mul_pow_choose_two_mul_qBinom {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k =
      if n = 0 then 1 else 0 := by
  have h := prod_one_sub_mul_pow_eq_sum_qBinom (1 : R) q n
  simp only [mul_one, one_pow] at h
  cases n with
  | zero => simp
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hne, ↓reduceIte]
    rw [← h, Finset.prod_range_succ']
    simp

/-- Dual-sign alternating Gaussian binomial sum:
$\sum_{k=0}^{n} (-1)^{n - k} q^{\binom{n - k}{2}} \binom{n}{k}_q = [n = 0]$. -/
theorem sum_neg_one_pow_sub_mul_pow_choose_two_mul_qBinom {R : Type*} [CommRing R] (q : R)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * qBinom q n k =
      if n = 0 then 1 else 0 := by
  rw [← Finset.sum_range_reflect (fun k ↦ (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) *
    qBinom q n k) (n + 1)]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (sum_neg_one_pow_mul_pow_choose_two_mul_qBinom q n)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [Nat.add_sub_cancel, hsub, qBinom_symm q hkn]

end AlternatingQBinom

section MobiusCoeff

variable (F : Type*) {V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]

/-- Explicit integer Möbius coefficient on the subspace lattice `Submodule F V`:
`(-1)^(dim W - dim U) * |F|^((dim W - dim U).choose 2)` when `U ≤ W`, and `0` otherwise. -/
noncomputable def mobiusCoeff (U W : Submodule F V) : ℤ :=
  @ite ℤ (U ≤ W) (Classical.propDecidable _)
    ((-1 : ℤ) ^ (Module.finrank F W - Module.finrank F U) *
      (Fintype.card F : ℤ) ^ ((Module.finrank F W - Module.finrank F U).choose 2))
    0

/-- Definitional formula for `Submodule.mobiusCoeff`. -/
theorem mobiusCoeff_def (U W : Submodule F V) :
    mobiusCoeff F U W =
      @ite ℤ (U ≤ W) (Classical.propDecidable _)
        ((-1 : ℤ) ^ (Module.finrank F W - Module.finrank F U) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F W - Module.finrank F U).choose 2))
        0 := by
  rw [mobiusCoeff]

/-- On the diagonal `U = U`, the subspace Möbius coefficient equals `1`. -/
@[simp]
theorem mobiusCoeff_self (U : Submodule F V) : mobiusCoeff F U U = 1 := by
  classical
  rw [mobiusCoeff_def]
  simp

end MobiusCoeff

section MobiusCoeffSimp

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]

/-- Explicit evaluation of `Submodule.mobiusCoeff` on a nested pair `U ≤ W`. -/
theorem mobiusCoeff_of_le {U W : Submodule F V} (h : U ≤ W) :
    mobiusCoeff F U W =
      (-1 : ℤ) ^ (Module.finrank F W - Module.finrank F U) *
        (Fintype.card F : ℤ) ^ ((Module.finrank F W - Module.finrank F U).choose 2) := by
  classical
  rw [mobiusCoeff_def]
  simp [h]

/-- Vanishing of `Submodule.mobiusCoeff` whenever `¬ U ≤ W`. -/
theorem mobiusCoeff_of_not_le {U W : Submodule F V} (h : ¬ U ≤ W) :
    mobiusCoeff F U W = 0 := by
  classical
  rw [mobiusCoeff_def]
  simp [h]

end MobiusCoeffSimp

section OrthogonalityAndInversion

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma intCast_qBinom (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℤ) = qBinom (q : ℤ) n k := by
  simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) q n k

omit [FiniteDimensional F V] in
private lemma card_interval_finrank_eq [Fintype V] {U W : Submodule F V} (hUW : U ≤ W) (d : ℕ)
    [DecidablePred fun X : Submodule F V ↦
      U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d] :
    (Finset.univ.filter fun X : Submodule F V ↦
      U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d).card =
      qBinom (Fintype.card F) (Module.finrank F W - Module.finrank F U) d := by
  classical
  rw [Finset.filter_congr_decidable]
  exact card_le_and_le_and_finrank_eq hUW d

omit [Fintype F] [FiniteDimensional F V] in
private lemma finsum_indicator_eq_sum_filter {M : Type*} [AddCommMonoid M] [Fintype V]
    (s : Set (Submodule F V)) (f : Submodule F V → M)
    [DecidablePred fun X : Submodule F V ↦ X ∈ s] :
    (∑ᶠ X : Submodule F V, s.indicator f X) = ∑ X ∈ Finset.univ with X ∈ s, f X := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Set.indicator_apply]

omit [Fintype F] [FiniteDimensional F V] in
private lemma interval_eq_biUnion_finrank [Fintype V] (U W : Submodule F V)
    [DecidablePred fun X : Submodule F V ↦ U ≤ X ∧ X ≤ W]
    [∀ d, DecidablePred fun X : Submodule F V ↦
      U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d] :
    (Finset.univ.filter fun X : Submodule F V ↦ U ≤ X ∧ X ≤ W) =
      (Finset.range (Module.finrank F W - Module.finrank F U + 1)).biUnion fun d ↦
        Finset.univ.filter fun X : Submodule F V ↦
          U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d := by
  ext X
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨hUX, hXW⟩
    have h1 := Submodule.finrank_mono hUX
    have h2 := Submodule.finrank_mono hXW
    exact ⟨Module.finrank F X - Module.finrank F U, by omega, hUX, hXW, by omega⟩
  · rintro ⟨_, _, hUX, hXW, -⟩
    exact ⟨hUX, hXW⟩

omit [Fintype F] [FiniteDimensional F V] in
private lemma interval_finrank_pairwiseDisjoint [Fintype V] (U W : Submodule F V) (n : ℕ)
    [∀ d, DecidablePred fun X : Submodule F V ↦
      U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d] :
    (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint fun d ↦
      Finset.univ.filter fun X : Submodule F V ↦
        U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d := by
  intro d₁ _ d₂ _ hne
  refine Finset.disjoint_left.mpr fun X hX₁ hX₂ ↦ ?_
  have hX1 := (Finset.mem_filter.mp hX₁).2.2.2
  have hX2 := (Finset.mem_filter.mp hX₂).2.2.2
  exact hne (by omega)

omit [Fintype F] in
private lemma ite_finrank_sub_eq_ite_eq {U W : Submodule F V} (hUW : U ≤ W) :
    (if Module.finrank F W - Module.finrank F U = 0 then (1 : ℤ) else 0) =
      @ite ℤ (U = W) (Classical.propDecidable _) 1 0 := by
  have hdim : Module.finrank F U ≤ Module.finrank F W := Submodule.finrank_mono hUW
  by_cases heq : U = W
  · subst heq
    simp
  · have hn0 : Module.finrank F W - Module.finrank F U ≠ 0 := fun hn ↦
      heq (Submodule.eq_of_le_of_finrank_eq hUW (by omega))
    simp [heq, hn0]

omit [Fintype F] [FiniteDimensional F V] in
private lemma sum_Icc_eq_zero_of_not_le [Finite V] {U W : Submodule F V} (hUW : ¬ U ≤ W)
    (g : Submodule F V → ℤ) :
    (∑ᶠ X : Submodule F V, (Set.Icc U W).indicator g X) =
      @ite ℤ (U = W) (Classical.propDecidable _) 1 0 := by
  cases nonempty_fintype V
  classical
  rw [finsum_indicator_eq_sum_filter]
  have hempty : (Finset.univ.filter fun X : Submodule F V ↦ X ∈ Set.Icc U W) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro X _ hX
    simp only [Set.mem_Icc] at hX
    exact hUW (hX.1.trans hX.2)
  have hne : U ≠ W := fun h ↦ hUW h.le
  rw [hempty, Finset.sum_empty]
  simp [hne]

/-- Left interval orthogonality of `Submodule.mobiusCoeff` on `[U, W]`:
$\sum_{U \le X \le W} \mu(U, X) = [U = W]$. -/
theorem sum_mobiusCoeff_Icc_left (U W : Submodule F V) :
    (∑ᶠ X : Submodule F V, (Set.Icc U W).indicator (mobiusCoeff F U) X) =
      @ite ℤ (U = W) (Classical.propDecidable _) 1 0 := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  by_cases hUW : U ≤ W
  · -- Step 1: Partition `[U, W]` by relative dimension `d = dim X - dim U`.
    rw [finsum_indicator_eq_sum_filter]
    simp only [Set.mem_Icc]
    let n : ℕ := Module.finrank F W - Module.finrank F U
    rw [interval_eq_biUnion_finrank U W,
      Finset.sum_biUnion (interval_finrank_pairwiseDisjoint U W n)]
    -- Step 2: Evaluate each fiber sum via `qBinom` and collapse via alternating sum.
    have hsum :
        (∑ d ∈ Finset.range (n + 1),
          ∑ X ∈ Finset.univ.filter (fun X : Submodule F V ↦
            U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d),
            mobiusCoeff F U X) =
          ∑ d ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ d * (Fintype.card F : ℤ) ^ (d.choose 2) *
              qBinom (Fintype.card F : ℤ) n d := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hcon :
          (∑ X ∈ Finset.univ.filter (fun X : Submodule F V ↦
            U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d),
            mobiusCoeff F U X) =
            ∑ _X ∈ Finset.univ.filter (fun X : Submodule F V ↦
              U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d),
              ((-1 : ℤ) ^ d * (Fintype.card F : ℤ) ^ (d.choose 2)) := by
        refine Finset.sum_congr rfl fun X hX ↦ ?_
        obtain ⟨hUX, _, hXd⟩ := (Finset.mem_filter.mp hX).2
        rw [mobiusCoeff_of_le hUX, hXd, Nat.add_sub_cancel_left]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, card_interval_finrank_eq hUW d, mul_comm,
        intCast_qBinom]
    rw [hsum, sum_neg_one_pow_mul_pow_choose_two_mul_qBinom]
    exact ite_finrank_sub_eq_ite_eq hUW
  · exact sum_Icc_eq_zero_of_not_le hUW (mobiusCoeff F U)

/-- Right interval orthogonality of `Submodule.mobiusCoeff` on `[U, W]`:
$\sum_{U \le X \le W} \mu(X, W) = [U = W]$. -/
theorem sum_mobiusCoeff_Icc_right (U W : Submodule F V) :
    (∑ᶠ X : Submodule F V, (Set.Icc U W).indicator (fun X ↦ mobiusCoeff F X W) X) =
      @ite ℤ (U = W) (Classical.propDecidable _) 1 0 := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  by_cases hUW : U ≤ W
  · -- Step 1: Partition `[U, W]` by relative dimension `d = dim X - dim U`.
    rw [finsum_indicator_eq_sum_filter]
    simp only [Set.mem_Icc]
    let n : ℕ := Module.finrank F W - Module.finrank F U
    rw [interval_eq_biUnion_finrank U W,
      Finset.sum_biUnion (interval_finrank_pairwiseDisjoint U W n)]
    -- Step 2: Evaluate each fiber sum via `qBinom` and collapse via dual alternating sum.
    have hsum :
        (∑ d ∈ Finset.range (n + 1),
          ∑ X ∈ Finset.univ.filter (fun X : Submodule F V ↦
            U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d),
            mobiusCoeff F X W) =
          ∑ d ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - d) * (Fintype.card F : ℤ) ^ ((n - d).choose 2) *
              qBinom (Fintype.card F : ℤ) n d := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hcon :
          (∑ X ∈ Finset.univ.filter (fun X : Submodule F V ↦
            U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d),
            mobiusCoeff F X W) =
            ∑ _X ∈ Finset.univ.filter (fun X : Submodule F V ↦
              U ≤ X ∧ X ≤ W ∧ Module.finrank F X = Module.finrank F U + d),
              ((-1 : ℤ) ^ (n - d) * (Fintype.card F : ℤ) ^ ((n - d).choose 2)) := by
        refine Finset.sum_congr rfl fun X hX ↦ ?_
        obtain ⟨_, hXW, hXd⟩ := (Finset.mem_filter.mp hX).2
        rw [mobiusCoeff_of_le hXW, hXd]
        have hsub : Module.finrank F W - (Module.finrank F U + d) = n - d := by omega
        rw [hsub]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, card_interval_finrank_eq hUW d, mul_comm,
        intCast_qBinom]
    rw [hsum, sum_neg_one_pow_sub_mul_pow_choose_two_mul_qBinom]
    exact ite_finrank_sub_eq_ite_eq hUW
  · exact sum_Icc_eq_zero_of_not_le hUW (fun X ↦ mobiusCoeff F X W)

omit [Fintype F] [FiniteDimensional F V] in
private lemma moebius_sum_swap {M : Type*} [AddCommGroup M] [Fintype V]
    [DecidableEq (Submodule F V)]
    (R : Submodule F V → Submodule F V → Prop) [DecidableRel R]
    (kOuter kInner : Submodule F V → Submodule F V → ℤ)
    (h1 h2 : Submodule F V → M)
    (hrel : ∀ A, h2 A = ∑ B : Submodule F V, if R B A then kInner B A • h1 B else 0)
    (horth : ∀ X A,
      (∑ B : Submodule F V, if R X B ∧ R B A then kOuter B A * kInner X B else 0) =
        if X = A then (1 : ℤ) else 0)
    (A : Submodule F V) :
    h1 A = ∑ B : Submodule F V, if R B A then kOuter B A • h2 B else 0 := by
  symm
  calc
    ∑ B : Submodule F V, (if R B A then kOuter B A • h2 B else 0)
        = ∑ B : Submodule F V,
            ∑ X : Submodule F V,
              if R B A then (if R X B then (kOuter B A * kInner X B) • h1 X else 0) else 0 := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          by_cases hBA : R B A
          · simp only [hBA, ↓reduceIte, hrel B, Finset.smul_sum]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            split_ifs <;> simp [smul_smul]
          · simp [hBA]
    _ = ∑ X : Submodule F V, ∑ B : Submodule F V,
          if R X B ∧ R B A then (kOuter B A * kInner X B) • h1 X else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
        by_cases hBA : R B A <;> by_cases hXB : R X B <;> simp [hBA, hXB]
    _ = ∑ X : Submodule F V,
          (∑ B : Submodule F V, if R X B ∧ R B A then kOuter B A * kInner X B else 0) • h1 X := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        by_cases h : R X B ∧ R B A <;> simp [h]
    _ = ∑ X : Submodule F V, (if X = A then (1 : ℤ) else 0) • h1 X := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [horth X A]
    _ = h1 A := by simp

private lemma sum_mobiusCoeff_ite_right [Fintype V] [DecidableEq (Submodule F V)]
    (X W : Submodule F V) [DecidableRel (α := Submodule F V) (· ≤ ·)] :
    (∑ U : Submodule F V, if X ≤ U ∧ U ≤ W then mobiusCoeff F U W else 0) =
      if X = W then (1 : ℤ) else 0 := by
  have h := sum_mobiusCoeff_Icc_right (F := F) X W
  rw [finsum_indicator_eq_sum_filter, Finset.sum_filter] at h
  simp only [Set.mem_Icc] at h
  convert h

private lemma sum_mobiusCoeff_ite_left [Fintype V] [DecidableEq (Submodule F V)]
    (X W : Submodule F V) [DecidableRel (α := Submodule F V) (· ≤ ·)] :
    (∑ U : Submodule F V, if X ≤ U ∧ U ≤ W then mobiusCoeff F X U else 0) =
      if X = W then (1 : ℤ) else 0 := by
  have h := sum_mobiusCoeff_Icc_left (F := F) X W
  rw [finsum_indicator_eq_sum_filter, Finset.sum_filter] at h
  simp only [Set.mem_Icc] at h
  convert h

/-- Lower Möbius inversion on `Submodule F V`:
$(\forall W,\ g(W) = \sum_{U \le W} f(U)) \iff
 (\forall W,\ f(W) = \sum_{U \le W} \mu(U, W) \cdot g(U))$. -/
theorem moebius_lower_inversion_iff {M : Type*} [AddCommGroup M] (f g : Submodule F V → M) :
    (∀ W : Submodule F V, g W = ∑ᶠ U : Submodule F V, (Set.Iic W).indicator f U) ↔
      (∀ W : Submodule F V,
        f W = ∑ᶠ U : Submodule F V, (Set.Iic W).indicator (fun U ↦ mobiusCoeff F U W • g U) U) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have hIic : ∀ (W : Submodule F V) (h : Submodule F V → M),
      (∑ᶠ U : Submodule F V, (Set.Iic W).indicator h U) =
        ∑ U : Submodule F V, if U ≤ W then h U else 0 := fun W h ↦ by
    rw [finsum_indicator_eq_sum_filter, Finset.sum_filter]
    rfl
  constructor
  · intro hg W
    rw [hIic]
    exact moebius_sum_swap (· ≤ ·) (mobiusCoeff F) (fun _ _ ↦ 1) f g
      (fun U ↦ by simpa [one_smul] using (hg U).trans (hIic U f))
      (fun X A ↦ by simpa [mul_one] using sum_mobiusCoeff_ite_right (F := F) X A) W
  · intro hf W
    rw [hIic]
    simpa [one_smul] using moebius_sum_swap (· ≤ ·) (fun _ _ ↦ 1) (mobiusCoeff F) g f
      (fun U ↦ (hf U).trans (hIic U _))
      (fun X A ↦ by simpa [one_mul] using sum_mobiusCoeff_ite_left (F := F) X A) W

/-- Upper Möbius inversion on `Submodule F V`:
$(\forall U,\ g(U) = \sum_{U \le W} f(W)) \iff
 (\forall U,\ f(U) = \sum_{U \le W} \mu(U, W) \cdot g(W))$. -/
theorem moebius_upper_inversion_iff {M : Type*} [AddCommGroup M] (f g : Submodule F V → M) :
    (∀ U : Submodule F V, g U = ∑ᶠ W : Submodule F V, (Set.Ici U).indicator f W) ↔
      (∀ U : Submodule F V,
        f U = ∑ᶠ W : Submodule F V, (Set.Ici U).indicator (fun W ↦ mobiusCoeff F U W • g W) W) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have hIci : ∀ (U : Submodule F V) (h : Submodule F V → M),
      (∑ᶠ W : Submodule F V, (Set.Ici U).indicator h W) =
        ∑ W : Submodule F V, if U ≤ W then h W else 0 := fun U h ↦ by
    rw [finsum_indicator_eq_sum_filter, Finset.sum_filter]
    rfl
  constructor
  · intro hg U
    rw [hIci]
    exact moebius_sum_swap (fun W X ↦ X ≤ W) (fun W X ↦ mobiusCoeff F X W) (fun _ _ ↦ 1) f g
      (fun W ↦ by simpa [one_smul] using (hg W).trans (hIci W f))
      (fun X A ↦ by
        simpa [mul_one, and_comm, eq_comm] using sum_mobiusCoeff_ite_left (F := F) A X) U
  · intro hf U
    rw [hIci]
    simpa [one_smul] using
      moebius_sum_swap (fun W X ↦ X ≤ W) (fun _ _ ↦ 1) (fun W X ↦ mobiusCoeff F X W) g f
        (fun W ↦ (hf W).trans (hIci W _))
        (fun X A ↦ by
          simpa [one_mul, and_comm, eq_comm] using sum_mobiusCoeff_ite_right (F := F) A X) U

end OrthogonalityAndInversion

section Applications

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private lemma card_finrank_le_eq [Fintype V] (W : Submodule F V) (d : ℕ)
    [DecidablePred fun D : Submodule F V ↦ D ≤ W ∧ Module.finrank F D = d] :
    (Finset.univ.filter fun D : Submodule F V ↦ D ≤ W ∧ Module.finrank F D = d).card =
      qBinom (Fintype.card F) (Module.finrank F W) d := by
  classical
  rw [Finset.filter_congr_decidable]
  exact card_le_and_finrank_eq W d

private lemma card_tuple_mem_eq {ι : Type*} [Fintype ι] (D : Submodule F V) :
    Nat.card { f : ι → V // Submodule.span F (Set.range f) ≤ D } =
      Fintype.card F ^ (Module.finrank F D * Fintype.card ι) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have heq : { f : ι → V // Submodule.span F (Set.range f) ≤ D } ≃ (ι → D) :=
    { toFun := fun f j ↦ ⟨f.1 j, f.2 (Submodule.subset_span (Set.mem_range_self j))⟩
      invFun := fun g ↦ ⟨fun j ↦ (g j).1, Submodule.span_le.mpr <| by
        rintro _ ⟨j, rfl⟩; exact (g j).2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Nat.card_congr heq, Nat.card_pi, Finset.prod_const, Finset.card_univ,
    Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := D), ← pow_mul, mul_comm]

omit [Fintype F] [FiniteDimensional F V] in
private lemma card_filter_le_eq_sum_eq {α : Type*} [Fintype α] [Fintype V]
    (P : α → Submodule F V) (Q : α → Prop) (W : Submodule F V)
    [DecidableRel (α := Submodule F V) (· ≤ ·)]
    [DecidablePred fun x : α ↦ P x ≤ W ∧ Q x]
    [∀ D : Submodule F V, DecidablePred fun x : α ↦ P x = D ∧ Q x] :
    ((Finset.univ.filter fun x : α ↦ P x ≤ W ∧ Q x).card : ℤ) =
      ∑ D ∈ Finset.univ with D ≤ W,
        ((Finset.univ.filter fun x : α ↦ P x = D ∧ Q x).card : ℤ) := by
  classical
  have hsplit :
      (Finset.univ.filter fun x : α ↦ P x ≤ W ∧ Q x) =
        (Finset.univ.filter fun D : Submodule F V ↦ D ≤ W).biUnion fun D ↦
          Finset.univ.filter fun x : α ↦ P x = D ∧ Q x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hle, hq⟩ ↦ ⟨P x, hle, rfl, hq⟩, fun ⟨D, hDW, hpx, hq⟩ ↦ ⟨hpx ▸ hDW, hq⟩⟩
  have hdisj :
      (↑(Finset.univ.filter fun D : Submodule F V ↦ D ≤ W) :
        Set (Submodule F V)).PairwiseDisjoint
        fun D ↦ Finset.univ.filter fun x : α ↦ P x = D ∧ Q x := by
    intro D₁ _ D₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hx₁).2.1
    have h2 := (Finset.mem_filter.mp hx₂).2.1
    exact hne (h1.symm.trans h2)
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_biUnion hdisj] at hcard
  have hcast :
      ((Finset.univ.filter fun x : α ↦ P x ≤ W ∧ Q x).card : ℤ) =
        ∑ D ∈ Finset.univ with D ≤ W,
          ((Finset.univ.filter fun x : α ↦ P x = D ∧ Q x).card : ℤ) := by
    rw [Finset.sum_filter]
    have hcast0 :
        ((Finset.univ.filter fun x : α ↦ P x ≤ W ∧ Q x).card : ℤ) =
          ∑ D ∈ Finset.univ.filter fun D : Submodule F V ↦ D ≤ W,
            ((Finset.univ.filter fun x : α ↦ P x = D ∧ Q x).card : ℤ) :=
      mod_cast hcard
    simpa [Finset.sum_filter] using hcast0
  exact hcast

/-- Number of $\iota$-indexed tuples $f : \iota \to V$ spanning a prescribed subspace $U \le V$ of
dimension $u = \dim_F U$, expressed via subspace Möbius inversion over $D \le U$. -/
theorem natCard_span_range_eq {ι : Type*} [Fintype ι] (U : Submodule F V) :
    (Nat.card { f : ι → V // Submodule.span F (Set.range f) = U } : ℤ) =
      ∑ d ∈ Finset.range (Module.finrank F U + 1),
        qBinom (Fintype.card F : ℤ) (Module.finrank F U) d *
          (-1 : ℤ) ^ (Module.finrank F U - d) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F U - d).choose 2 + d * Fintype.card ι) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  -- Step 1: Express `span ≤ W` as the lower sum of `span = D` and invert via Möbius inversion.
  let f : Submodule F V → ℤ := fun D ↦
    (Nat.card { g : ι → V // Submodule.span F (Set.range g) = D } : ℤ)
  let g : Submodule F V → ℤ := fun W ↦
    (Nat.card { g : ι → V // Submodule.span F (Set.range g) ≤ W } : ℤ)
  have hfg : ∀ W : Submodule F V,
      g W = ∑ᶠ D : Submodule F V, (Set.Iic W).indicator f D := fun W ↦ by
    rw [finsum_indicator_eq_sum_filter]
    simp only [Set.mem_Iic]
    have hcast := card_filter_le_eq_sum_eq
      (fun h : ι → V ↦ Submodule.span F (Set.range h)) (fun _ ↦ True) W
    simpa [f, g, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcast
  have hinv := (moebius_lower_inversion_iff f g).mp hfg U
  rw [finsum_indicator_eq_sum_filter] at hinv
  simp only [Set.mem_Iic] at hinv
  -- Step 2: Evaluate `g D = |F|^(dim D * |ι|)` and stratify `D ≤ U` by dimension `d ≤ dim U`.
  have hg_val : ∀ D : Submodule F V,
      g D = (Fintype.card F : ℤ) ^ (Module.finrank F D * Fintype.card ι) := fun D ↦ by
    change (Nat.card { g : ι → V // Submodule.span F (Set.range g) ≤ D } : ℤ) = _
    rw [card_tuple_mem_eq D]
    push_cast
    rfl
  let u : ℕ := Module.finrank F U
  have hpart :
      (Finset.univ.filter fun D : Submodule F V ↦ D ≤ U) =
        (Finset.range (u + 1)).biUnion fun d ↦
          Finset.univ.filter fun D : Submodule F V ↦ D ≤ U ∧ Module.finrank F D = d := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun hDU ↦ ⟨Module.finrank F D, Nat.lt_succ_of_le (Submodule.finrank_mono hDU), hDU, rfl⟩,
      fun ⟨_, _, hDU, _⟩ ↦ hDU⟩
  have hdisj :
      (↑(Finset.range (u + 1)) : Set ℕ).PairwiseDisjoint fun d ↦
        Finset.univ.filter fun D : Submodule F V ↦ D ≤ U ∧ Module.finrank F D = d := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ ?_
    exact hne ((Finset.mem_filter.mp hD₁).2.2.symm.trans (Finset.mem_filter.mp hD₂).2.2)
  -- Step 3: Collapse constant fiber summands with `card_finrank_le_eq`.
  change (f U : ℤ) = _
  rw [hinv, hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hterm :
      (∑ D ∈ Finset.univ.filter (fun D : Submodule F V ↦ D ≤ U ∧ Module.finrank F D = d),
        mobiusCoeff F D U • g D) =
        ∑ _D ∈ Finset.univ.filter (fun D : Submodule F V ↦ D ≤ U ∧ Module.finrank F D = d),
          ((-1 : ℤ) ^ (u - d) *
            (Fintype.card F : ℤ) ^ ((u - d).choose 2 + d * Fintype.card ι)) := by
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    obtain ⟨hDU, hDd⟩ := (Finset.mem_filter.mp hD).2
    rw [smul_eq_mul, mobiusCoeff_of_le hDU, hg_val D, hDd]
    change (-1 : ℤ) ^ (u - d) * (Fintype.card F : ℤ) ^ ((u - d).choose 2) *
        (Fintype.card F : ℤ) ^ (d * Fintype.card ι) = _
    rw [mul_assoc, ← pow_add]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, card_finrank_le_eq U d, intCast_qBinom]
  dsimp only [u]
  ring

/-- Number of $v$-dimensional subspaces $W \le V$ joining with a fixed subspace $U \le V$ to the
whole space $V$ ($U \sqcup W = \top$), expressed via subspace Möbius inversion over intervals
`U ≤ L ≤ ⊤`. -/
theorem natCard_sup_eq_top_and_finrank_eq (U : Submodule F V) (v : ℕ) :
    (Nat.card { W : Submodule F V // U ⊔ W = ⊤ ∧ Module.finrank F W = v } : ℤ) =
      ∑ l ∈ Finset.Icc (Module.finrank F U) (Module.finrank F V),
        qBinom (Fintype.card F : ℤ) (Module.finrank F V - Module.finrank F U)
          (l - Module.finrank F U) *
          (-1 : ℤ) ^ (Module.finrank F V - l) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F V - l).choose 2) *
          qBinom (Fintype.card F : ℤ) l v := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  -- Step 1: Express `U ⊔ W ≤ X` as the lower sum of `U ⊔ W = L` and invert at `⊤`.
  let f : Submodule F V → ℤ := fun L ↦
    (Nat.card { W : Submodule F V // U ⊔ W = L ∧ Module.finrank F W = v } : ℤ)
  let g : Submodule F V → ℤ := fun X ↦
    (Nat.card { W : Submodule F V // U ⊔ W ≤ X ∧ Module.finrank F W = v } : ℤ)
  have hfg : ∀ X : Submodule F V,
      g X = ∑ᶠ L : Submodule F V, (Set.Iic X).indicator f L := fun X ↦ by
    rw [finsum_indicator_eq_sum_filter]
    simp only [Set.mem_Iic]
    have hcast := card_filter_le_eq_sum_eq
      (fun W : Submodule F V ↦ U ⊔ W) (fun W : Submodule F V ↦ Module.finrank F W = v) X
    simpa [f, g, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcast
  have hg_val : ∀ X : Submodule F V,
      g X = if U ≤ X then qBinom (Fintype.card F : ℤ) (Module.finrank F X) v else 0 := by
    intro X
    change (Nat.card { W : Submodule F V // U ⊔ W ≤ X ∧ Module.finrank F W = v } : ℤ) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    by_cases hUX : U ≤ X
    · have hsub :
          (Finset.univ.filter fun W : Submodule F V ↦ U ⊔ W ≤ X ∧ Module.finrank F W = v) =
            Finset.univ.filter fun W : Submodule F V ↦ W ≤ X ∧ Module.finrank F W = v := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sup_le_iff, hUX]
      simp only [hUX, ↓reduceIte]
      rw [hsub, card_finrank_le_eq X v, intCast_qBinom]
    · have hemp :
          (Finset.univ.filter fun W : Submodule F V ↦ U ⊔ W ≤ X ∧ Module.finrank F W = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro W _ ⟨hsup, _⟩
        exact hUX (le_sup_left.trans hsup)
      simp only [hUX, ↓reduceIte]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hinv := (moebius_lower_inversion_iff f g).mp hfg ⊤
  rw [finsum_indicator_eq_sum_filter] at hinv
  simp only [Set.mem_Iic] at hinv
  -- Step 2: Restrict to `U ≤ X` and stratify `[U, ⊤]` by dimension `l ∈ [u, k]`.
  let u : ℕ := Module.finrank F U
  let k : ℕ := Module.finrank F V
  have hk : Module.finrank F (⊤ : Submodule F V) = k := finrank_top F V
  have htop_filter : (Finset.univ.filter fun X : Submodule F V ↦ X ≤ ⊤) = Finset.univ := by
    ext X; simp
  have hsplit_u :
      (Finset.univ.filter fun X : Submodule F V ↦ U ≤ X) =
        (Finset.Icc u k).biUnion fun l ↦
          Finset.univ.filter fun X : Submodule F V ↦
            U ≤ X ∧ X ≤ (⊤ : Submodule F V) ∧ Module.finrank F X = u + (l - u) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro hUX
      have h1 : u ≤ Module.finrank F X := Submodule.finrank_mono hUX
      have h2 : Module.finrank F X ≤ k := Submodule.finrank_le X
      exact ⟨Module.finrank F X, ⟨h1, h2⟩, hUX, le_top, by omega⟩
    · rintro ⟨_, _, hUX, -, -⟩
      exact hUX
  have hdisj_u :
      (↑(Finset.Icc u k) : Set ℕ).PairwiseDisjoint fun l ↦
        Finset.univ.filter fun X : Submodule F V ↦
          U ≤ X ∧ X ≤ (⊤ : Submodule F V) ∧ Module.finrank F X = u + (l - u) := by
    intro l₁ hl₁ l₂ hl₂ hne
    refine Finset.disjoint_left.mpr fun X hX₁ hX₂ ↦ ?_
    have hu1 : u ≤ l₁ := (Finset.mem_Icc.mp hl₁).1
    have hu2 : u ≤ l₂ := (Finset.mem_Icc.mp hl₂).1
    have h1 := (Finset.mem_filter.mp hX₁).2.2.2
    have h2 := (Finset.mem_filter.mp hX₂).2.2.2
    exact hne (by omega)
  -- Step 3: Evaluate each dimension fiber via `card_interval_finrank_eq`.
  change (f ⊤ : ℤ) = _
  rw [hinv, htop_filter]
  have hrestrict :
      (∑ X : Submodule F V, mobiusCoeff F X ⊤ • g X) =
        ∑ X ∈ Finset.univ with U ≤ X,
          mobiusCoeff F X ⊤ * qBinom (Fintype.card F : ℤ) (Module.finrank F X) v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [smul_eq_mul, hg_val X]
    split_ifs <;> simp
  rw [hrestrict, hsplit_u, Finset.sum_biUnion hdisj_u]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hul : u ≤ l := (Finset.mem_Icc.mp hl).1
  have hterm :
      (∑ X ∈ Finset.univ.filter (fun X : Submodule F V ↦
        U ≤ X ∧ X ≤ (⊤ : Submodule F V) ∧ Module.finrank F X = u + (l - u)),
        mobiusCoeff F X ⊤ * qBinom (Fintype.card F : ℤ) (Module.finrank F X) v) =
        ∑ _X ∈ Finset.univ.filter (fun X : Submodule F V ↦
          U ≤ X ∧ X ≤ (⊤ : Submodule F V) ∧ Module.finrank F X = u + (l - u)),
          ((-1 : ℤ) ^ (k - l) * (Fintype.card F : ℤ) ^ ((k - l).choose 2) *
            qBinom (Fintype.card F : ℤ) l v) := by
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    obtain ⟨_, hXtop, hXl⟩ := (Finset.mem_filter.mp hX).2
    have hdimX : Module.finrank F X = l := by omega
    rw [mobiusCoeff_of_le hXtop, hk, hdimX]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, card_interval_finrank_eq le_top (l - u), hk,
    intCast_qBinom]
  dsimp only [u, k]
  ring

end Applications

section Witness

/-- Non-vacuity witness on $\mathbb{F}_2^2$: the Möbius coefficient between $\bot$ and $\top$ is
$(-1)^2 \cdot 2^{\binom{2}{2}} = 2$, and interval orthogonality vanishes on $[\bot, \top]$. -/
theorem mobiusCoeff_zmod_two_fin_two_witness :
    mobiusCoeff (ZMod 2) (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ⊤ = 2 ∧
      (∑ᶠ X : Submodule (ZMod 2) (Fin 2 → ZMod 2),
        (Set.Icc (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ⊤).indicator
          (mobiusCoeff (ZMod 2) ⊥) X) = 0 := by
  constructor
  · rw [mobiusCoeff_of_le bot_le, finrank_top, finrank_bot, Nat.sub_zero,
      Module.finrank_fin_fun, ZMod.card 2]
    norm_num
  · rw [sum_mobiusCoeff_Icc_left]
    have hne : (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ≠ ⊤ := bot_ne_top
    simp [hne]

end Witness

end Submodule

namespace Matrix

/-- Number of matrices `M : Matrix ρ ι F` over a finite field `F` whose column space
`LinearMap.range M.mulVecLin` equals a given subspace `U : Submodule F (ρ → F)`. -/
theorem natCard_colSpan_eq {F ρ ι : Type*} [Field F] [Fintype F]
    [Finite ρ] [Fintype ι] (U : Submodule F (ρ → F)) :
    (Nat.card { M : Matrix ρ ι F // LinearMap.range M.mulVecLin = U } : ℤ) =
      ∑ d ∈ Finset.range (Module.finrank F U + 1),
        qBinom (Fintype.card F : ℤ) (Module.finrank F U) d *
          (-1 : ℤ) ^ (Module.finrank F U - d) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F U - d).choose 2 + d * Fintype.card ι) := by
  cases nonempty_fintype ρ
  classical
  have hrange : ∀ M : Matrix ρ ι F,
      LinearMap.range M.mulVecLin = Submodule.span F (Set.range M.col) := fun M ↦ by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hvec : M.mulVecLin v = ∑ j : ι, v j • M.col j := funext fun r ↦ by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by simp [Matrix.mulVec_single]⟩
  have heq :
      { M : Matrix ρ ι F // LinearMap.range M.mulVecLin = U } ≃
        { f : ι → (ρ → F) // Submodule.span F (Set.range f) = U } :=
    { toFun := fun M ↦ ⟨M.1.col, (hrange M.1).symm.trans M.2⟩
      invFun := fun f ↦ ⟨Matrix.of fun r j ↦ f.1 j r, by
        have hcol : (Matrix.of fun r j ↦ f.1 j r).col = f.1 := by ext j r; rfl
        rw [hrange, hcol]
        exact f.2⟩
      left_inv := fun M ↦ by ext r j; rfl
      right_inv := fun f ↦ by ext j r; rfl }
  rw [Nat.card_congr heq]
  exact Submodule.natCard_span_range_eq U

end Matrix

namespace IncidenceAlgebra

/-- Identification of the incidence-algebra Möbius function `IncidenceAlgebra.mu ℤ U W` on the
subspace lattice `Submodule F V` with the explicit closed formula `Submodule.mobiusCoeff F U W`. -/
theorem mu_submodule_eq {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U W : Submodule F V)
    [LocallyFiniteOrder (Submodule F V)] [DecidableEq (Submodule F V)] :
    (mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) U W = Submodule.mobiusCoeff F U W := by
  classical
  by_cases hUW : U ≤ W
  · let f : Submodule F V → ℤ := fun X ↦ Submodule.mobiusCoeff F U X
    let g : Submodule F V → ℤ := fun X ↦ if U = X then 1 else 0
    have hfg : ∀ X ∈ Finset.Icc U W, g X = ∑ Y ∈ Finset.Icc U X, f Y := fun X _ ↦ by
      have hfilt :
          (∑ Y ∈ Finset.Icc U X, f Y) =
            ∑ᶠ Y : Submodule F V, (Set.Icc U X).indicator f Y := by
        have h1 :
            ∑ Y ∈ Finset.Icc U X, f Y =
              ∑ Y ∈ Finset.Icc U X, (Set.Icc U X).indicator f Y :=
          Finset.sum_congr rfl fun Y hY ↦
            (Set.indicator_of_mem (Finset.mem_Icc.mp hY) f).symm
        have h2 :
            (∑ᶠ Y : Submodule F V, (Set.Icc U X).indicator f Y) =
              ∑ Y ∈ Finset.Icc U X, (Set.Icc U X).indicator f Y := by
          refine finsum_eq_sum_of_support_subset ((Set.Icc U X).indicator f)
            (s := Finset.Icc U X) fun Y hY ↦ ?_
          rw [Finset.mem_coe, Finset.mem_Icc]
          by_contra hn
          exact hY (Set.indicator_of_notMem hn f)
        exact h1.trans h2.symm
      change (if U = X then (1 : ℤ) else 0) = ∑ Y ∈ Finset.Icc U X, f Y
      rw [hfilt, Submodule.sum_mobiusCoeff_Icc_left]
      by_cases heq : U = X <;> simp [heq]
    have hinv := (moebius_inversion_Icc_left_iff (α := Submodule F V) (M := ℤ)
      (a := U) (b := W) (f := f) (g := g)).mp hfg W (Finset.mem_Icc.mpr ⟨hUW, le_rfl⟩)
    have hsum :
        (∑ Y ∈ Finset.Icc U W, mu ℤ Y W • g Y) =
          (mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) U W := by
      have hU : U ∈ Finset.Icc U W := Finset.mem_Icc.mpr ⟨le_rfl, hUW⟩
      rw [Finset.sum_eq_single_of_mem U hU]
      · simp [g]
      · intro Y _ hne
        simp [g, hne.symm]
    exact (hinv.trans hsum).symm
  · rw [Submodule.mobiusCoeff_of_not_le hUW, apply_eq_zero_of_not_le (f := (mu ℤ)) hUW]

end IncidenceAlgebra
