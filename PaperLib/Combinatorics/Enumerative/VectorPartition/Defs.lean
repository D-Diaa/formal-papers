module

public import PaperLib.Combinatorics.Enumerative.VectorPartition.VectorPartition
public import PaperLib.NumberTheory.Diophantine.NonnegLinear
public import Mathlib.Algebra.Order.Group.PiLex

import Mathlib.Data.Nat.Choose.Basic

/-!
# Colexicographic Orders, Vector Partition Counting, Collinearity, and Tuple GCDs

This module provides the foundational definitions and finite-solution theory for restricted
integer vector partitions and scalar partitions:

1. **Colexicographic ordered group instances** (`PaperLib.Pi.Colex.isOrderedCancelMonoid`,
   `PaperLib.Pi.Colex.isOrderedCancelAddMonoid`) and coordinate-wise characterizations on
   `Colex (Fin (n + 1) → ℤ)`.
2. **Heaviside indicator and vector/scalar partition counts** (`PaperLib.Combinatorics.heaviside`,
   `PaperLib.Combinatorics.intVectorPartitionCount`,
   `PaperLib.Combinatorics.intScalarPartitionCount`), together with Dickson finiteness of solution
   sets `{x : Fin m → ℕ | D *ᵥ x = s}` whenever every column of `D` is strictly colexicographically
   positive (`PaperLib.Combinatorics.finite_vectorPartitionSolSet`), exact solution-set cardinality,
   recursive, single- and unit-generator evaluations, and compatibility with
   `PaperLib.Combinatorics.scalarPartitionCount` and `PaperLib.Combinatorics.vectorPartitionCount`.
3. **Integer collinearity and tuple GCD properties** (`PaperLib.Combinatorics.AreCollinearInt`,
   `PaperLib.Int.tupleGcd_eq_finset_gcd`, `PaperLib.Int.tupleGcd_ediv_tupleGcd`,
   `PaperLib.Int.dvd_of_dvd_mul_tupleGcd_eq_one`): equivalence of integer collinearity on nonzero
   vectors, determinant and last-row characterizations, and primitive divisibility lemmas on
   `Int.tupleGcd`.

## Main declarations

- `PaperLib.Pi.Colex.isOrderedCancelMonoid`, `PaperLib.Pi.Colex.isOrderedCancelAddMonoid`,
  `PaperLib.Pi.toColex_pos_of_last_pos`, `PaperLib.Pi.toColex_pos_iff_of_nonneg`: colexicographic
  ordered group structure and sign characterizations.
- `PaperLib.Combinatorics.heaviside`, `PaperLib.Combinatorics.intVectorPartitionCount`,
  `PaperLib.Combinatorics.intScalarPartitionCount`,
  `PaperLib.Combinatorics.finite_vectorPartitionSolSet`,
  `PaperLib.Combinatorics.intVectorPartitionCount_eq_zero_of_row_nonneg`,
  `PaperLib.Combinatorics.heaviside_mul_intVectorPartitionCount_of_row_nonneg`,
  `PaperLib.Combinatorics.intScalarPartitionCount_eq_intVectorPartitionCount`,
  `PaperLib.Combinatorics.intScalarPartitionCount_ones`,
  `PaperLib.Combinatorics.intScalarPartitionCount_eq_natCast_scalarPartitionCount`,
  `PaperLib.Combinatorics.intVectorPartitionCount_eq_natCast_vectorPartitionCount`: partition
  counters, Dickson finiteness, explicit evaluations, and canonical compatibility bridges.
- `PaperLib.Combinatorics.AreCollinearInt`, `PaperLib.Combinatorics.areCollinearInt_fin_two_iff`,
  `PaperLib.Combinatorics.areCollinearInt_snoc_iff`, `PaperLib.Int.tupleGcd_eq_finset_gcd`,
  `PaperLib.Int.tupleGcd_pos_of_ne_zero`, `PaperLib.Int.tupleGcd_ediv_tupleGcd`,
  `PaperLib.Int.dvd_of_dvd_mul_tupleGcd_eq_one`: integer collinearity and tuple GCD divisibility.
-/

public section

namespace PaperLib.Pi.Colex

/-- The colexicographic product of ordered cancellative commutative monoids is an ordered
cancellative monoid. -/
@[to_additive isOrderedCancelAddMonoid
/-- The colexicographic product of ordered cancellative commutative additive monoids is an
ordered cancellative additive monoid. -/]
scoped instance isOrderedCancelMonoid {ι : Type*} {α : ι → Type*} [LinearOrder ι]
    [∀ i, CommMonoid (α i)] [∀ i, PartialOrder (α i)] [∀ i, IsOrderedCancelMonoid (α i)] :
    IsOrderedCancelMonoid (Colex (∀ i, α i)) where
  mul_le_mul_left _ _ hxy z :=
    hxy.elim (fun hxyz ↦ hxyz ▸ le_rfl) fun ⟨i, hi⟩ ↦
      Or.inr ⟨i, fun j hji ↦ congr($(hi.1 j hji) * z j), mul_lt_mul_left hi.2 _⟩
  le_of_mul_le_mul_left _ _ _ hxyz :=
    hxyz.elim (fun h ↦ (mul_left_cancel h).le) fun ⟨i, hi⟩ ↦
      Or.inr ⟨i, fun j hj ↦ (mul_left_cancel <| hi.1 j hj), lt_of_mul_lt_mul_left' hi.2⟩

/-- Comparison equivalence between `Pi.Colex.linearOrder` and
`Pi.instPartialOrderColexForallOfLinearOrder`. -/
theorem linearOrder_le_iff_partialOrder_le {ι : Type*} {α : ι → Type*} [LinearOrder ι]
    [WellFoundedGT ι] [∀ i, LinearOrder (α i)] (a b : Colex (∀ i, α i)) :
    @LE.le _ (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toLE a b ↔
      @LE.le _
        (_root_.Pi.instPartialOrderColexForallOfLinearOrder (ι := ι) (β := α)).toLE a b := by
  have h1 : @LE.le _ (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toLE a b ↔ a < b ∨ a = b :=
    @le_iff_lt_or_eq _ (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _ _
  have h2 :
      @LE.le _ (_root_.Pi.instPartialOrderColexForallOfLinearOrder (ι := ι) (β := α)).toLE a b ↔
        a < b ∨ a = b :=
    @le_iff_lt_or_eq _
      (_root_.Pi.instPartialOrderColexForallOfLinearOrder (ι := ι) (β := α)) _ _
  exact h1.trans h2.symm

/-- `IsOrderedCancelMonoid` instance compatible with `Pi.Colex.linearOrder`. -/
@[to_additive isOrderedCancelAddMonoidOfLinearOrder
/-- `IsOrderedCancelAddMonoid` instance compatible with `Pi.Colex.linearOrder`. -/]
scoped instance isOrderedCancelMonoidOfLinearOrder {ι : Type*} {α : ι → Type*} [LinearOrder ι]
    [WellFoundedGT ι] [∀ i, CommMonoid (α i)] [∀ i, LinearOrder (α i)]
    [∀ i, IsOrderedCancelMonoid (α i)] :
    @IsOrderedCancelMonoid (Colex (∀ i, α i)) _
      (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPreorder :=
  @IsOrderedCancelMonoid.mk (Colex (∀ i, α i)) _
    (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPreorder
    (@IsOrderedMonoid.mk (Colex (∀ i, α i)) _
      (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPreorder
      (fun a b hab c ↦ (linearOrder_le_iff_partialOrder_le (a * c) (b * c)).mpr
        (@IsOrderedMonoid.mul_le_mul_left (Colex (∀ i, α i)) _ _
          isOrderedCancelMonoid.toIsOrderedMonoid a b
          ((linearOrder_le_iff_partialOrder_le a b).mp hab) c))
      (fun a b hab c ↦ (linearOrder_le_iff_partialOrder_le (c * a) (c * b)).mpr
        (@IsOrderedMonoid.mul_le_mul_right (Colex (∀ i, α i)) _ _
          isOrderedCancelMonoid.toIsOrderedMonoid a b
          ((linearOrder_le_iff_partialOrder_le a b).mp hab) c)))
    (fun a b c habc ↦ (linearOrder_le_iff_partialOrder_le b c).mpr
      (@IsOrderedCancelMonoid.le_of_mul_le_mul_left (Colex (∀ i, α i)) _ _
        isOrderedCancelMonoid a b c
        ((linearOrder_le_iff_partialOrder_le (a * b) (a * c)).mp habc)))
    (fun a b c habc ↦ (linearOrder_le_iff_partialOrder_le b c).mpr
      (@IsOrderedCancelMonoid.le_of_mul_le_mul_right (Colex (∀ i, α i)) _ _
        isOrderedCancelMonoid a b c
        ((linearOrder_le_iff_partialOrder_le (b * a) (c * a)).mp habc)))

end PaperLib.Pi.Colex

open scoped PaperLib.Pi.Colex

namespace PaperLib.Pi

section ColexFin

/-- In `Colex (Fin (n + 1) → ℤ)`, strict comparison decomposes at the last coordinate `Fin.last n`
and `Fin.init`. -/
theorem toColex_lt_iff_snoc {n : ℕ} {u v : Fin (n + 1) → ℤ} :
    toColex u < toColex v ↔
      u (Fin.last n) < v (Fin.last n) ∨
        (u (Fin.last n) = v (Fin.last n) ∧ toColex (Fin.init u) < toColex (Fin.init v)) := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl hlt
    | cast j =>
      refine Or.inr ⟨hi (Fin.last n) (Fin.castSucc_lt_last j), ⟨j, fun k hk ↦ ?_, hlt⟩⟩
      exact hi k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk)
  · rintro (hlast | ⟨hlast, ⟨j, hj, hlt⟩⟩)
    · exact ⟨Fin.last n, fun k hk ↦ False.elim (not_lt_of_ge (Fin.le_last k) hk), hlast⟩
    · refine ⟨j.castSucc, fun k hk ↦ ?_, hlt⟩
      induction k using Fin.lastCases with
      | last => exact hlast
      | cast i => exact hj i (Fin.castSucc_lt_castSucc_iff.mp hk)

/-- A vector `v : Fin (n + 1) → ℤ` with strictly positive last entry `0 < v (Fin.last n)` is
strictly colexicographically positive. -/
theorem toColex_pos_of_last_pos {n : ℕ} {v : Fin (n + 1) → ℤ} (hv : 0 < v (Fin.last n)) :
    (0 : Colex (Fin (n + 1) → ℤ)) < toColex v :=
  toColex_lt_iff_snoc.mpr (Or.inl hv)

/-- Any strictly colexicographically positive vector `v : Fin (n + 1) → ℤ` has nonnegative last
entry `0 ≤ v (Fin.last n)`. -/
theorem last_nonneg_of_zero_lt_toColex {n : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : (0 : Colex (Fin (n + 1) → ℤ)) < toColex v) : 0 ≤ v (Fin.last n) := by
  rcases toColex_lt_iff_snoc.mp hv with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- A vector `v : Fin l → ℤ` with nonnegative entries is strictly colexicographically positive if
and only if it is nonzero. -/
theorem toColex_pos_iff_of_nonneg {l : ℕ} {v : Fin l → ℤ} (hnn : ∀ i, 0 ≤ v i) :
    (0 : Colex (Fin l → ℤ)) < toColex v ↔ v ≠ 0 := by
  constructor
  · intro hpos hv0
    subst hv0
    exact lt_irrefl _ hpos
  · intro hne
    have h0le : (0 : Colex (Fin l → ℤ)) ≤ toColex v := _root_.Pi.toColex_monotone hnn
    exact lt_of_le_of_ne h0le fun h ↦ hne (toColex_inj.mp h.symm)

/-- Under `Fin.snoc · 0`, the colexicographic order on `Fin n → ℤ` embeds strictly into
`Colex (Fin (n + 1) → ℤ)`. -/
theorem toColex_snocZero_le_iff {n : ℕ} {u v : Fin n → ℤ} :
    toColex (Fin.snoc u 0 : Fin (n + 1) → ℤ) ≤ toColex (Fin.snoc v 0 : Fin (n + 1) → ℤ) ↔
      toColex u ≤ toColex v := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  have hlt :
      (toColex (Fin.snoc u 0 : Fin (n + 1) → ℤ) < toColex (Fin.snoc v 0 : Fin (n + 1) → ℤ)) ↔
        toColex u < toColex v := by
    rw [show (toColex (Fin.snoc u 0 : Fin (n + 1) → ℤ) < toColex (Fin.snoc v 0 : Fin (n + 1) → ℤ)) ↔
        (Fin.snoc u 0 : Fin (n + 1) → ℤ) (Fin.last n) <
            (Fin.snoc v 0 : Fin (n + 1) → ℤ) (Fin.last n) ∨
          ((Fin.snoc u 0 : Fin (n + 1) → ℤ) (Fin.last n) =
              (Fin.snoc v 0 : Fin (n + 1) → ℤ) (Fin.last n) ∧
            toColex (Fin.init (Fin.snoc u 0 : Fin (n + 1) → ℤ)) <
              toColex (Fin.init (Fin.snoc v 0 : Fin (n + 1) → ℤ))) from toColex_lt_iff_snoc]
    simp
  refine or_congr hlt ⟨fun h ↦ toColex_inj.mpr (funext fun i ↦ ?_), fun h ↦ by
    rw [toColex_inj.mp h]⟩
  simpa using congrFun (toColex_inj.mp h) i.castSucc

end ColexFin

end PaperLib.Pi

namespace PaperLib.Combinatorics

open Matrix

/-! ### Heaviside Step Function and Partition Counters -/

section Counters

/-- Heaviside step function on `ℤ`: `1` when `0 ≤ x` and `0` when `x < 0`. -/
def heaviside (x : ℤ) : ℤ :=
  if 0 ≤ x then 1 else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.heaviside`. -/
theorem heaviside_def (x : ℤ) : heaviside x = if 0 ≤ x then 1 else 0 := by rfl

@[simp, grind =]
theorem heaviside_of_nonneg {x : ℤ} (hx : 0 ≤ x) : heaviside x = 1 := by
  simp [heaviside_def, hx]

@[simp, grind =]
theorem heaviside_of_neg {x : ℤ} (hx : x < 0) : heaviside x = 0 := by
  simp [heaviside_def, not_le_of_gt hx]

@[simp, grind =]
theorem heaviside_eq_one_iff {x : ℤ} : heaviside x = 1 ↔ 0 ≤ x := by
  rw [heaviside_def]
  split_ifs with hx
  · exact iff_of_true rfl hx
  · exact iff_of_false (by decide) hx

@[simp, grind =]
theorem heaviside_eq_zero_iff {x : ℤ} : heaviside x = 0 ↔ x < 0 := by
  rw [heaviside_def]
  split_ifs with hx
  · exact iff_of_false (by decide) (not_lt_of_ge hx)
  · exact iff_of_true rfl (lt_of_not_ge hx)

/-- The set of nonnegative integer solutions `x : Fin m → ℕ` to the linear Diophantine system
`D *ᵥ x = s`. -/
def vectorPartitionSolSet {l m : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) :
    Set (Fin m → ℕ) :=
  {x : Fin m → ℕ | ∀ i, ∑ j, D i j * (x j : ℤ) = s i}

/-- Definitional unfolding of `PaperLib.Combinatorics.vectorPartitionSolSet`. -/
theorem vectorPartitionSolSet_def {l m : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) :
    vectorPartitionSolSet s D = {x : Fin m → ℕ | ∀ i, ∑ j, D i j * (x j : ℤ) = s i} := by rfl

@[grind =]
theorem mem_vectorPartitionSolSet_iff {l m : ℕ} {s : Fin l → ℤ}
    {D : Matrix (Fin l) (Fin m) ℤ} {x : Fin m → ℕ} :
    x ∈ vectorPartitionSolSet s D ↔ ∀ i, ∑ j, D i j * (x j : ℤ) = s i := by rfl

/-- Bridge between `vectorPartitionSolSet` and `Matrix.IsNonnegInhomogSystemSol`. -/
theorem mem_vectorPartitionSolSet_iff_isNonnegInhomogSystemSol {l m : ℕ} {s : Fin l → ℤ}
    {D : Matrix (Fin l) (Fin m) ℤ} {x : Fin m → ℕ} :
    x ∈ vectorPartitionSolSet s D ↔ D.IsNonnegInhomogSystemSol s x := by
  rw [mem_vectorPartitionSolSet_iff, Matrix.isNonnegInhomogSystemSol_iff]

/-- **Dickson finiteness for vector partitions**: whenever every column of `D` is strictly
colexicographically positive, the nonnegative integer solution set `vectorPartitionSolSet s D`
is an antichain under coordinatewise order on `Fin m → ℕ`, and hence finite. -/
theorem finite_vectorPartitionSolSet {l m : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ)
    (hpos : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (D.col j)) :
    (vectorPartitionSolSet s D).Finite := by
  refine WellQuasiOrderedLE.finite_of_isAntichain fun x hx y hy hne hxy ↦ ?_
  have hsum : (∑ j : Fin m, (y j - x j) • toColex (D.col j)) = 0 := by
    apply ofColex.injective
    ext i
    have hpt : (ofColex (∑ j : Fin m, (y j - x j) • toColex (D.col j))) i =
        ∑ j : Fin m, ((y j - x j : ℕ) : ℤ) * D i j := by
      have hhom : ∀ s : Finset (Fin m),
          (ofColex (∑ j ∈ s, (y j - x j) • toColex (D.col j))) i =
            ∑ j ∈ s, ((y j - x j : ℕ) : ℤ) * D i j := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, ofColex_zero]; rfl
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, ofColex_add, Pi.add_apply, ih,
            ofColex_smul, Pi.smul_apply, ofColex_toColex, Matrix.col_apply, nsmul_eq_mul]
      exact hhom Finset.univ
    rw [hpt, ofColex_zero, Pi.zero_apply]
    have hx_i := (mem_vectorPartitionSolSet_iff.mp hx) i
    have hy_i := (mem_vectorPartitionSolSet_iff.mp hy) i
    have hcalc : (∑ j : Fin m, ((y j - x j : ℕ) : ℤ) * D i j : ℤ) =
        (∑ j : Fin m, D i j * (y j : ℤ)) - ∑ j : Fin m, D i j * (x j : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_sub (hxy j)]
      ring
    linarith
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  have hj₀_pos : 0 < y j₀ - x j₀ := Nat.sub_pos_of_lt (lt_of_le_of_ne (hxy j₀) hj₀)
  have hterm_pos : (0 : Colex (Fin l → ℤ)) < (y j₀ - x j₀) • toColex (D.col j₀) :=
    nsmul_pos (hpos j₀) hj₀_pos.ne'
  have hrest_nonneg : ∀ j ∈ Finset.univ.erase j₀,
      (0 : Colex (Fin l → ℤ)) ≤ (y j - x j) • toColex (D.col j) := fun j _ ↦
    nsmul_nonneg (hpos j).le _
  have htot_pos : (0 : Colex (Fin l → ℤ)) <
      ∑ j : Fin m, (y j - x j) • toColex (D.col j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    exact add_pos_of_pos_of_nonneg hterm_pos (Finset.sum_nonneg hrest_nonneg)
  exact lt_irrefl (0 : Colex (Fin l → ℤ)) (hsum ▸ htot_pos)

/-- The **integer vector partition function** $W_{\mathbb{Z}}({\bf s}, {\bf D})$ counting
nonnegative integer solutions ${\bf x} \in \mathbb{N}^m$ to ${\bf D}{\bf x} = {\bf s}$ for an
arbitrary integer matrix `D`. (Note: `Nat.card` returns `0` on infinite sets; callers should guard
finiteness via colex-positivity of columns or nonnegative positive columns.) -/
noncomputable def intVectorPartitionCount {l m : ℕ} (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ) : ℤ :=
  (Nat.card (vectorPartitionSolSet s D) : ℤ)

/-- Definitional unfolding of `PaperLib.Combinatorics.intVectorPartitionCount`. -/
theorem intVectorPartitionCount_def {l m : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) :
    intVectorPartitionCount s D = (Nat.card (vectorPartitionSolSet s D) : ℤ) := by rfl

/-- When `D` has colexicographically positive columns, `intVectorPartitionCount s D` equals the
`Finset.card` of `(finite_vectorPartitionSolSet s D hpos).toFinset`. -/
theorem intVectorPartitionCount_eq_finset_card {l m : ℕ} (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ)
    (hpos : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (D.col j)) :
    intVectorPartitionCount s D = ((finite_vectorPartitionSolSet s D hpos).toFinset.card : ℤ) := by
  have hfin := finite_vectorPartitionSolSet s D hpos
  rw [intVectorPartitionCount_def]
  have hcard : Nat.card (vectorPartitionSolSet s D) = hfin.toFinset.card :=
    calc Nat.card (vectorPartitionSolSet s D)
        = (vectorPartitionSolSet s D).ncard := Nat.card_coe_set_eq _
      _ = (hfin.toFinset : Set (Fin m → ℕ)).ncard := congrArg Set.ncard hfin.coe_toFinset.symm
      _ = hfin.toFinset.card := Set.ncard_coe_finset _
  rw [hcard]

/-- `intVectorPartitionCount s D` is always nonnegative. -/
theorem intVectorPartitionCount_nonneg {l m : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) :
    0 ≤ intVectorPartitionCount s D :=
  Int.natCast_nonneg _

/-- If row `r` of `D` has all entries nonnegative and `s r < 0`, then
`intVectorPartitionCount s D = 0`. -/
theorem intVectorPartitionCount_eq_zero_of_row_nonneg {l m : ℕ} (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ) (r : Fin l) (hD : ∀ j, 0 ≤ D r j) (hs : s r < 0) :
    intVectorPartitionCount s D = 0 := by
  have hempty : vectorPartitionSolSet s D = ∅ := by
    ext x
    simp only [mem_vectorPartitionSolSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hnonneg : 0 ≤ ∑ j : Fin m, D r j * (x j : ℤ) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hD j) (Int.natCast_nonneg _)
    linarith [hx r]
  rw [intVectorPartitionCount_def, hempty]
  simp

/-- **Heaviside chamber guard**: multiplying `intVectorPartitionCount s D` by `heaviside (s r)` for
any row `r` of `D` void of negative entries leaves `intVectorPartitionCount s D` unchanged. -/
theorem heaviside_mul_intVectorPartitionCount_of_row_nonneg {l m : ℕ} (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ) (r : Fin l) (hD : ∀ j, 0 ≤ D r j) :
    heaviside (s r) * intVectorPartitionCount s D = intVectorPartitionCount s D := by
  by_cases hs : 0 ≤ s r
  · rw [heaviside_of_nonneg hs, one_mul]
  · rw [heaviside_of_neg (lt_of_not_ge hs), zero_mul,
      intVectorPartitionCount_eq_zero_of_row_nonneg s D r hD (lt_of_not_ge hs)]

/-- Reordering the columns of `D` preserves `intVectorPartitionCount s D`. -/
theorem intVectorPartitionCount_reindex_cols {l m₁ m₂ : ℕ} (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m₁) ℤ) (e : Fin m₂ ≃ Fin m₁) :
    intVectorPartitionCount s (Matrix.of fun i j ↦ D i (e j)) = intVectorPartitionCount s D := by
  rw [intVectorPartitionCount_def, intVectorPartitionCount_def]
  congr 1
  refine Nat.card_congr ⟨fun x ↦ ⟨fun j ↦ x.1 (e.symm j), fun i ↦ ?_⟩,
    fun y ↦ ⟨fun j ↦ y.1 (e j), fun i ↦ ?_⟩,
    fun x ↦ Subtype.ext (funext fun j ↦ by simp),
    fun y ↦ Subtype.ext (funext fun j ↦ by simp)⟩
  · have hx := x.2 i
    dsimp at hx ⊢
    rw [← Equiv.sum_comp e (fun j ↦ D i j * (x.1 (e.symm j) : ℤ))]
    simpa using hx
  · have hy := y.2 i
    dsimp at hy ⊢
    rw [Equiv.sum_comp e (fun j ↦ D i j * (y.1 j : ℤ))]
    exact hy

/-- Reordering the rows of `E = (s, D)` preserves `intVectorPartitionCount`. -/
theorem intVectorPartitionCount_reindex_rows {l₁ l₂ m : ℕ} (s : Fin l₁ → ℤ)
    (D : Matrix (Fin l₁) (Fin m) ℤ) (e : Fin l₂ ≃ Fin l₁) :
    intVectorPartitionCount (s ∘ e) (Matrix.of fun i j ↦ D (e i) j) =
      intVectorPartitionCount s D := by
  rw [intVectorPartitionCount_def, intVectorPartitionCount_def]
  have hset : vectorPartitionSolSet (s ∘ e) (Matrix.of fun i j ↦ D (e i) j) =
      vectorPartitionSolSet s D := by
    ext x
    simp only [mem_vectorPartitionSolSet_iff, Matrix.of_apply, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩
  rw [hset]

/-- When `m = 0`, `intVectorPartitionCount s D` is `1` if `s = 0` and `0` otherwise. -/
theorem intVectorPartitionCount_zero_cols {l : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin 0) ℤ) :
    intVectorPartitionCount s D = if s = 0 then 1 else 0 := by
  rw [intVectorPartitionCount_def]
  by_cases hs : s = 0
  · subst hs
    simp only [↓reduceIte, Nat.cast_eq_one]
    have huniq : Unique (vectorPartitionSolSet (0 : Fin l → ℤ) D) :=
      ⟨⟨⟨Fin.elim0, fun i ↦ by simp⟩⟩, fun x ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    exact Nat.card_unique
  · simp only [hs, ↓reduceIte, Nat.cast_eq_zero]
    have hempty : vectorPartitionSolSet s D = ∅ := by
      ext x
      simp only [mem_vectorPartitionSolSet_iff, Finset.univ_eq_empty, Finset.sum_empty,
        Set.mem_empty_iff_false, iff_false]
      intro h0
      exact hs (funext fun i ↦ (h0 i).symm)
    rw [hempty]
    simp

/-- The **integer scalar partition function** $W_{\mathbb{Z}}(s, {\bf d})$ counting nonnegative
integer solutions ${\bf x} \in \mathbb{N}^m$ to $\sum_{i=1}^m d_i x_i = s$. -/
noncomputable def intScalarPartitionCount {m : ℕ} (s : ℤ) (d : Fin m → ℤ) : ℤ :=
  (Nat.card {x : Fin m → ℕ | ∑ i, d i * (x i : ℤ) = s} : ℤ)

/-- Definitional unfolding of `PaperLib.Combinatorics.intScalarPartitionCount`. -/
theorem intScalarPartitionCount_def {m : ℕ} (s : ℤ) (d : Fin m → ℤ) :
    intScalarPartitionCount s d = (Nat.card {x : Fin m → ℕ | ∑ i, d i * (x i : ℤ) = s} : ℤ) := by
  rfl

/-- Equivalence between `intScalarPartitionCount s d` and `1`-row `intVectorPartitionCount`. -/
theorem intScalarPartitionCount_eq_intVectorPartitionCount {m : ℕ} (s : ℤ) (d : Fin m → ℤ) :
    intScalarPartitionCount s d =
      intVectorPartitionCount (fun _ : Fin 1 ↦ s) (Matrix.of fun _ j ↦ d j) := by
  rw [intScalarPartitionCount_def, intVectorPartitionCount_def]
  have hset : {x : Fin m → ℕ | ∑ i, d i * (x i : ℤ) = s} =
      vectorPartitionSolSet (fun _ : Fin 1 ↦ s) (Matrix.of fun _ j ↦ d j) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_vectorPartitionSolSet_iff, Matrix.of_apply]
    exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩
  rw [hset]

/-- `intScalarPartitionCount s d` is always nonnegative. -/
theorem intScalarPartitionCount_nonneg {m : ℕ} (s : ℤ) (d : Fin m → ℤ) :
    0 ≤ intScalarPartitionCount s d :=
  Int.natCast_nonneg _

/-- If all generators `d i` are nonnegative and `s < 0`, then `intScalarPartitionCount s d = 0`. -/
theorem intScalarPartitionCount_of_neg {m : ℕ} {s : ℤ} {d : Fin m → ℤ} (hd : ∀ i, 0 ≤ d i)
    (hs : s < 0) : intScalarPartitionCount s d = 0 := by
  rw [intScalarPartitionCount_eq_intVectorPartitionCount]
  exact intVectorPartitionCount_eq_zero_of_row_nonneg _ _ 0 hd hs

/-- Single-generator scalar partition formula (`m = 1`, `0 < d 0`): `W_{\mathbb{Z}}(s, {d₀}) = 1`
when `0 ≤ s` and `d₀ ∣ s`, and `0` otherwise. -/
theorem intScalarPartitionCount_fin_one {s : ℤ} {d : Fin 1 → ℤ} (hd : 0 < d 0) :
    intScalarPartitionCount s d = if 0 ≤ s ∧ d 0 ∣ s then 1 else 0 := by
  rw [intScalarPartitionCount_def]
  by_cases hcond : 0 ≤ s ∧ d 0 ∣ s
  · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    obtain ⟨k, hk⟩ := hcond.2
    have hk_nonneg : 0 ≤ k := by nlinarith [hcond.1]
    have huniq : Unique {x : Fin 1 → ℕ | ∑ i, d i * (x i : ℤ) = s} :=
      ⟨⟨⟨fun _ ↦ k.toNat, by
          change ∑ i : Fin 1, d i * ((k.toNat : ℕ) : ℤ) = s
          simp only [Fin.sum_univ_one, Int.toNat_of_nonneg hk_nonneg, ← hk]⟩⟩,
        fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i
          simp only [Fin.sum_univ_one] at hx
          have hx_eq : d 0 * (x 0 : ℤ) = d 0 * k := hx.trans hk
          have : (x 0 : ℤ) = k := mul_left_cancel₀ hd.ne' hx_eq
          exact Int.ofNat.inj (this.trans (Int.toNat_of_nonneg hk_nonneg).symm))⟩
    rw [Nat.card_unique, Nat.cast_one]
  · simp only [hcond, ↓reduceIte]
    have hempty : {x : Fin 1 → ℕ | ∑ i, d i * (x i : ℤ) = s} = ∅ := by
      ext x
      simp only [Fin.sum_univ_one, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hcond ⟨hx ▸ mul_nonneg hd.le (Int.natCast_nonneg _), ⟨x 0, hx.symm⟩⟩
    rw [hempty]
    simp

private lemma finite_nat_sum_eq (m s : ℕ) :
    {x : Fin m → ℕ | ∑ i, x i = s}.Finite := by
  have hsub : {x : Fin m → ℕ | ∑ i, x i = s} ⊆ Set.pi Set.univ fun _ ↦ Set.Iic s := by
    intro x hx i _
    exact Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) |>.trans
      (le_of_eq hx)
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iic s).subset hsub

private lemma card_nat_sum_eq {m : ℕ} (hm : 0 < m) (s : ℕ) :
    Nat.card {x : Fin m → ℕ | ∑ i, x i = s} = Nat.choose (s + m - 1) (m - 1) := by
  induction m generalizing s with
  | zero => exact False.elim (lt_irrefl 0 hm)
  | succ m ih =>
    rcases m with _ | m'
    · simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
      have huniq : Unique {x : Fin 1 → ℕ | ∑ i, x i = s} :=
        ⟨⟨⟨fun _ ↦ s, by simp⟩⟩, fun y ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i; simpa using y.2)⟩
      exact Nat.card_unique
    · have ih_all : ∀ k, Nat.card {x : Fin (m' + 1) → ℕ | ∑ i, x i = k} =
          Nat.choose (k + m') m' := fun k ↦ by
        simpa using ih (Nat.succ_pos m') k
      have hbij : {x : Fin (m' + 2) → ℕ | ∑ i, x i = s} ≃
          Σ k : Fin (s + 1), {y : Fin (m' + 1) → ℕ | ∑ i, y i = s - k.1} :=
        { toFun x := ⟨⟨x.1 (Fin.last (m' + 1)), by
              have hx := x.2
              dsimp at hx
              rw [Fin.sum_univ_castSucc] at hx
              omega⟩,
            ⟨Fin.init x.1, by
              have hx := x.2
              dsimp at hx ⊢
              rw [Fin.sum_univ_castSucc] at hx
              dsimp only [Fin.init_def]
              omega⟩⟩
          invFun p := ⟨Fin.snoc p.2.1 p.1.1, by
            dsimp
            rw [Fin.sum_univ_castSucc, Fin.snoc_last]
            simp only [Fin.snoc_castSucc]
            have hp2 := p.2.2
            have hp1 := p.1.2
            dsimp at hp2
            omega⟩
          left_inv x := Subtype.ext (Fin.snoc_init_self x.1)
          right_inv p := by
            ext
            · simp
            · simp [Fin.init_snoc] }
      have _ : ∀ k : Fin (s + 1), Finite {y : Fin (m' + 1) → ℕ | ∑ i, y i = s - k.1} :=
        fun k ↦ (finite_nat_sum_eq (m' + 1) (s - k.1)).to_subtype
      rw [Nat.card_congr hbij, Nat.card_sigma]
      have hsum_eq : (∑ k : Fin (s + 1),
          Nat.card {y : Fin (m' + 1) → ℕ | ∑ i, y i = s - k.1}) =
          ∑ k ∈ Finset.range (s + 1), Nat.choose ((s - k) + m') m' := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Nat.choose ((s - k) + m') m')]
        exact Finset.sum_congr rfl fun k _ ↦ ih_all (s - k.1)
      rw [hsum_eq]
      have hrev : (∑ k ∈ Finset.range (s + 1), Nat.choose ((s - k) + m') m') =
          ∑ k ∈ Finset.range (s + 1), Nat.choose (k + m') m' := by
        simpa [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun k ↦ Nat.choose (k + m') m') (s + 1)
      rw [hrev]
      have hhockey : ∀ n : ℕ, (∑ k ∈ Finset.range n, Nat.choose (k + m') m') =
          Nat.choose (n + m') (m' + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn, add_comm (Nat.choose (n + m') (m' + 1)),
            show n + 1 + m' = (n + m') + 1 by omega, Nat.choose_succ_succ']
      simpa [show s + (m' + 2) - 1 = s + 1 + m' by omega] using hhockey (s + 1)

/-- Scalar partition into `m` unit generators (`d = fun _ ↦ 1`) equals
`Nat.choose (s.toNat + m - 1) (m - 1)` for `s ≥ 0` and `0 < m`. -/
theorem intScalarPartitionCount_ones {m : ℕ} (hm : 0 < m) {s : ℤ} (hs : 0 ≤ s) :
    intScalarPartitionCount s (fun _ : Fin m ↦ 1) =
      (Nat.choose (s.toNat + m - 1) (m - 1) : ℤ) := by
  lift s to ℕ using hs
  rw [intScalarPartitionCount_def, Int.toNat_natCast]
  have heq : {x : Fin m → ℕ | ∑ i : Fin m, (1 : ℤ) * (x i : ℤ) = s} =
      {x : Fin m → ℕ | ∑ i : Fin m, x i = s} := by
    ext x
    simp only [Set.mem_ofPred_eq, one_mul, ← Nat.cast_sum, Int.ofNat_inj]
  rw [heq, card_nat_sum_eq hm s]

/-- Compatibility between `PaperLib.Combinatorics.intScalarPartitionCount` on positive natural
weights and `PaperLib.Combinatorics.scalarPartitionCount`. -/
theorem intScalarPartitionCount_eq_natCast_scalarPartitionCount {m : ℕ} (s : ℤ)
    {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) :
    intScalarPartitionCount s (fun i ↦ (d i : ℤ)) = (scalarPartitionCount d s : ℤ) := by
  by_cases hs : 0 ≤ s
  · rw [intScalarPartitionCount_def, scalarPartitionCount_of_nonneg hd hs]
    congr 1
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm x, by
          have hwt : Finsupp.weight d (Finsupp.equivFunOnFinite.symm x) =
              ∑ i : Fin m, d i * x i := by
            simp [Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm]
          have hcast : ((∑ i : Fin m, d i * x i : ℕ) : ℤ) = (s.toNat : ℤ) := by
            simpa [Int.toNat_of_nonneg hs] using hx
          exact hwt.trans (Int.ofNat.inj hcast)⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨e, by
          simp only [Set.mem_ofPred_eq]
          have he' : ∑ i : Fin m, d i * e i = s.toNat := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, mul_comm] using he
          have hcast := congrArg (Nat.cast (R := ℤ)) he'
          simpa [Int.toNat_of_nonneg hs] using hcast⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply x)
        right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply e) }
  · have hlt : s < 0 := lt_of_not_ge hs
    rw [intScalarPartitionCount_of_neg (fun i ↦ Int.natCast_nonneg _) hlt,
      scalarPartitionCount_of_neg d hlt, Nat.cast_zero]

/-- Compatibility between `PaperLib.Combinatorics.intVectorPartitionCount` on nonzero nonnegative
columns and `PaperLib.Combinatorics.vectorPartitionCount`. -/
theorem intVectorPartitionCount_eq_natCast_vectorPartitionCount {l m : ℕ} (s : Fin l → ℤ)
    {c : Fin m → Fin l → ℕ} (hc : ∀ j, c j ≠ 0) :
    intVectorPartitionCount s (Matrix.of fun r j ↦ (c j r : ℤ)) =
      (vectorPartitionCount c s : ℤ) := by
  by_cases hs : ∀ r, 0 ≤ s r
  · rw [intVectorPartitionCount_def, vectorPartitionCount_of_nonneg hc hs]
    congr 1
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm x, fun r ↦ by
          have hr : (∑ j : Fin m, (c j r : ℤ) * (x j : ℤ)) = s r := hx r
          have hcast : ((∑ j : Fin m, x j * c j r : ℕ) : ℤ) = ((s r).toNat : ℤ) := by
            simpa [Int.toNat_of_nonneg (hs r), mul_comm] using hr
          simpa using Int.ofNat.inj hcast⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, fun r ↦ by
          have hcast := congrArg (Nat.cast (R := ℤ)) (hx r)
          simpa [Int.toNat_of_nonneg (hs r), mul_comm] using hcast⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply x)
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply x) }
  · push Not at hs
    obtain ⟨r, hr⟩ := hs
    rw [intVectorPartitionCount_eq_zero_of_row_nonneg s _ r
        (fun j ↦ by simp only [Matrix.of_apply]; exact Int.natCast_nonneg _) hr,
      vectorPartitionCount_of_neg c hr, Nat.cast_zero]

end Counters

/-! ### Integer Collinearity, Competence, and Column GCD -/

section CollinearityAndGcd

/-- Two integer vectors `u, v : Fin l → ℤ` are collinear over `ℤ` (equivalently over `ℚ`) if
there exist integers `a, b` not both zero with `a • u = b • v`. -/
def AreCollinearInt {l : ℕ} (u v : Fin l → ℤ) : Prop :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u = b • v

/-- Definitional unfolding of `PaperLib.Combinatorics.AreCollinearInt`. -/
theorem areCollinearInt_def {l : ℕ} (u v : Fin l → ℤ) :
    AreCollinearInt u v ↔ ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u = b • v := by rfl

/-- Integer collinearity is reflexive. -/
theorem areCollinearInt_refl {l : ℕ} (u : Fin l → ℤ) : AreCollinearInt u u :=
  ⟨1, 1, Or.inl one_ne_zero, rfl⟩

/-- Integer collinearity is symmetric. -/
theorem areCollinearInt_symm {l : ℕ} {u v : Fin l → ℤ} (h : AreCollinearInt u v) :
    AreCollinearInt v u :=
  let ⟨a, b, hab, heq⟩ := h
  ⟨b, a, hab.symm, heq.symm⟩

/-- Integer collinearity is transitive through any nonzero vector `v ≠ 0`. -/
theorem areCollinearInt_trans {l : ℕ} {u v w : Fin l → ℤ} (hv : v ≠ 0)
    (huv : AreCollinearInt u v) (hvw : AreCollinearInt v w) : AreCollinearInt u w := by
  obtain ⟨a, b, hab, heq1⟩ := huv
  obtain ⟨c, d, hcd, heq2⟩ := hvw
  have ha : a ≠ 0 := by
    intro ha0
    have hb0 : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
    rw [ha0, zero_smul] at heq1
    exact hv ((smul_eq_zero.mp heq1.symm).resolve_left hb0)
  have hd : d ≠ 0 := by
    intro hd0
    have hc0 : c ≠ 0 := hcd.resolve_right (not_not.mpr hd0)
    rw [hd0, zero_smul] at heq2
    exact hv ((smul_eq_zero.mp heq2).resolve_left hc0)
  by_cases hc : c = 0
  · rw [hc, zero_smul] at heq2
    have hw : w = 0 := (smul_eq_zero.mp heq2.symm).resolve_left hd
    exact ⟨0, 1, Or.inr one_ne_zero, by simp [hw]⟩
  · refine ⟨c * a, b * d, Or.inl (mul_ne_zero hc ha), ?_⟩
    calc (c * a) • u = c • (a • u) := mul_smul c a u
      _ = c • (b • v) := by rw [heq1]
      _ = b • (c • v) := smul_comm c b v
      _ = b • (d • w) := by rw [heq2]
      _ = (b * d) • w := (mul_smul b d w).symm

/-- For strictly colexicographically positive vectors `u, v : Fin l → ℤ`, collinearity is
equivalent to the existence of positive integers `a, b : ℕ` with `(a : ℤ) • u = (b : ℤ) • v`. -/
theorem areCollinearInt_iff_pos_nsmul {l : ℕ} {u v : Fin l → ℤ}
    (hu : (0 : Colex (Fin l → ℤ)) < toColex u) (hv : (0 : Colex (Fin l → ℤ)) < toColex v) :
    AreCollinearInt u v ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a : ℤ) • u = (b : ℤ) • v := by
  constructor
  · rintro ⟨a, b, hab, heq⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at heq
      have hb0 : b ≠ 0 := hab.resolve_left (not_not.mpr h0)
      have hv0 : v = 0 := (smul_eq_zero.mp heq.symm).resolve_left hb0
      rw [hv0] at hv
      exact lt_irrefl _ hv
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at heq
      have hu0 : u = 0 := (smul_eq_zero.mp heq).resolve_left ha0
      rw [hu0] at hu
      exact lt_irrefl _ hu
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
    · refine ⟨(-a).toNat, (-b).toNat, by omega, by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), neg_smul, neg_smul, heq]
    · have h1 : toColex (a • u) < 0 := by
        change a • toColex u < 0
        rw [← neg_pos, ← neg_smul]
        have hpos' : (0 : Colex (Fin l → ℤ)) < ((-a).toNat : ℤ) • toColex u := by
          rw [natCast_zsmul]
          exact nsmul_pos hu (by omega)
        rwa [Int.toNat_of_nonneg (by omega)] at hpos'
      have h2 : (0 : Colex (Fin l → ℤ)) < toColex (b • v) := by
        change (0 : Colex (Fin l → ℤ)) < b • toColex v
        have hpos' : (0 : Colex (Fin l → ℤ)) < (b.toNat : ℤ) • toColex v := by
          rw [natCast_zsmul]
          exact nsmul_pos hv (by omega)
        rwa [Int.toNat_of_nonneg hb_pos.le] at hpos'
      rw [heq] at h1
      exact False.elim (lt_asymm h1 h2)
    · have h1 : (0 : Colex (Fin l → ℤ)) < toColex (a • u) := by
        change (0 : Colex (Fin l → ℤ)) < a • toColex u
        have hpos' : (0 : Colex (Fin l → ℤ)) < (a.toNat : ℤ) • toColex u := by
          rw [natCast_zsmul]
          exact nsmul_pos hu (by omega)
        rwa [Int.toNat_of_nonneg ha_pos.le] at hpos'
      have h2 : toColex (b • v) < 0 := by
        change b • toColex v < 0
        rw [← neg_pos, ← neg_smul]
        have hpos' : (0 : Colex (Fin l → ℤ)) < ((-b).toNat : ℤ) • toColex v := by
          rw [natCast_zsmul]
          exact nsmul_pos hv (by omega)
        rwa [Int.toNat_of_nonneg (by omega)] at hpos'
      rw [heq] at h1
      exact False.elim (lt_asymm h1 h2)
    · refine ⟨a.toNat, b.toNat, by omega, by omega, ?_⟩
      rwa [Int.toNat_of_nonneg ha_pos.le, Int.toNat_of_nonneg hb_pos.le]
  · rintro ⟨a, b, ha, _, heq⟩
    exact ⟨a, b, Or.inl (Int.natCast_ne_zero.mpr ha.ne'), heq⟩

/-- In dimension `l = 2`, two integer vectors `u, v : Fin 2 → ℤ` are collinear if and only if
the `2 × 2` determinant `u 0 * v 1 - u 1 * v 0` vanishes. -/
theorem areCollinearInt_fin_two_iff (u v : Fin 2 → ℤ) :
    AreCollinearInt u v ↔ u 0 * v 1 - u 1 * v 0 = 0 := by
  constructor
  · rintro ⟨a, b, hab, heq⟩
    have h0 : a * u 0 = b * v 0 := congrFun heq 0
    have h1 : a * u 1 = b * v 1 := congrFun heq 1
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      calc a * (u 0 * v 1 - u 1 * v 0) = (a * u 0) * v 1 - (a * u 1) * v 0 := by ring
        _ = (b * v 0) * v 1 - (b * v 1) * v 0 := by rw [h0, h1]
        _ = a * 0 := by ring
    · apply mul_left_cancel₀ hb
      calc b * (u 0 * v 1 - u 1 * v 0) = u 0 * (b * v 1) - u 1 * (b * v 0) := by ring
        _ = u 0 * (a * u 1) - u 1 * (a * u 0) := by rw [h0, h1]
        _ = b * 0 := by ring
  · intro hdet
    by_cases hv : v = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hv]⟩
    · by_cases h0 : v 0 ≠ 0 ∨ u 0 ≠ 0
      · refine ⟨v 0, u 0, h0, funext fun i ↦ ?_⟩
        fin_cases i
        · change v 0 * u 0 = u 0 * v 0; ring
        · change v 0 * u 1 = u 0 * v 1; linarith
      · push Not at h0
        have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0.1, h1])
        refine ⟨v 1, u 1, Or.inl hv1, funext fun i ↦ ?_⟩
        fin_cases i
        · simp [h0.1, h0.2]
        · change v 1 * u 1 = u 1 * v 1; ring

/-- When at least one of `u (Fin.last n)` or `v (Fin.last n)` is nonzero, collinearity of
`u, v : Fin (n + 1) → ℤ` is equivalent to `(u (Fin.last n)) • Fin.init v =
(v (Fin.last n)) • Fin.init u`. -/
theorem areCollinearInt_snoc_iff {n : ℕ} {u v : Fin (n + 1) → ℤ}
    (hlast : u (Fin.last n) ≠ 0 ∨ v (Fin.last n) ≠ 0) :
    AreCollinearInt u v ↔ u (Fin.last n) • Fin.init v = v (Fin.last n) • Fin.init u := by
  constructor
  · rintro ⟨a, b, hab, heq⟩
    have hfl : a * u (Fin.last n) = b * v (Fin.last n) := congrFun heq (Fin.last n)
    ext k
    have hk : a * u k.castSucc = b * v k.castSucc := congrFun heq k.castSucc
    simp only [Pi.smul_apply, smul_eq_mul, Fin.init_def]
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      calc a * (u (Fin.last n) * v k.castSucc) = (a * u (Fin.last n)) * v k.castSucc := by ring
        _ = (b * v (Fin.last n)) * v k.castSucc := by rw [hfl]
        _ = v (Fin.last n) * (b * v k.castSucc) := by ring
        _ = v (Fin.last n) * (a * u k.castSucc) := by rw [hk]
        _ = a * (v (Fin.last n) * u k.castSucc) := by ring
    · apply mul_left_cancel₀ hb
      calc b * (u (Fin.last n) * v k.castSucc) = u (Fin.last n) * (b * v k.castSucc) := by ring
        _ = u (Fin.last n) * (a * u k.castSucc) := by rw [hk]
        _ = (a * u (Fin.last n)) * u k.castSucc := by ring
        _ = (b * v (Fin.last n)) * u k.castSucc := by rw [hfl]
        _ = b * (v (Fin.last n) * u k.castSucc) := by ring
  · intro hinit
    refine ⟨v (Fin.last n), u (Fin.last n), hlast.symm, funext fun i ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => simp [mul_comm]
    | cast j =>
      have hj := congrFun hinit j
      simpa only [Pi.smul_apply, smul_eq_mul, Fin.init_def] using hj.symm

end CollinearityAndGcd

end PaperLib.Combinatorics

namespace PaperLib.Int

/-- On any finite index type `κ`, `Int.tupleGcd a` agrees with `Finset.univ.gcd` of
`(a i).natAbs`. -/
theorem tupleGcd_eq_finset_gcd {κ : Type*} [Fintype κ] (a : κ → ℤ) :
    _root_.Int.tupleGcd a = Finset.univ.gcd fun i : κ ↦ (a i).natAbs := by
  apply Nat.dvd_antisymm
  · exact Finset.dvd_gcd fun i _ ↦ _root_.Int.natCast_dvd.mp (_root_.Int.tupleGcd_dvd a i)
  · rw [← _root_.Int.natCast_dvd_natCast, _root_.Int.dvd_tupleGcd_iff]
    exact fun i ↦ _root_.Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))

/-- Any nonzero integer tuple `a : κ → ℤ` has strictly positive `Int.tupleGcd`. -/
theorem tupleGcd_pos_of_ne_zero {κ : Type*} {a : κ → ℤ} (ha : a ≠ 0) :
    0 < _root_.Int.tupleGcd a := by
  by_contra h0
  have hg0 : _root_.Int.tupleGcd a = 0 := Nat.eq_zero_of_not_pos h0
  apply ha
  ext i
  have hdvd : (0 : ℤ) ∣ a i := by simpa [hg0] using _root_.Int.tupleGcd_dvd a i
  exact zero_dvd_iff.mp hdvd

/-- Dividing a nonzero integer tuple `a : κ → ℤ` entrywise by `Int.tupleGcd a` produces a
primitive tuple with `Int.tupleGcd = 1`. -/
theorem tupleGcd_ediv_tupleGcd {κ : Type*} {a : κ → ℤ} (ha : a ≠ 0) :
    _root_.Int.tupleGcd (fun i ↦ a i / (_root_.Int.tupleGcd a : ℤ)) = 1 := by
  apply Nat.dvd_one.mp
  set g' := _root_.Int.tupleGcd (fun i ↦ a i / (_root_.Int.tupleGcd a : ℤ))
  have hg'_mul : ∀ i : κ, ((_root_.Int.tupleGcd a * g' : ℕ) : ℤ) ∣ a i := by
    intro i
    have hi1 : a i = (_root_.Int.tupleGcd a : ℤ) * (a i / (_root_.Int.tupleGcd a : ℤ)) :=
      (_root_.Int.mul_ediv_cancel' (_root_.Int.tupleGcd_dvd a i)).symm
    obtain ⟨q, hq⟩ := _root_.Int.tupleGcd_dvd (fun i ↦ a i / (_root_.Int.tupleGcd a : ℤ)) i
    refine ⟨q, ?_⟩
    rw [hi1, hq]
    push_cast
    ring
  have hdvd : _root_.Int.tupleGcd a * g' ∣ _root_.Int.tupleGcd a :=
    _root_.Int.natCast_dvd_natCast.mp ((_root_.Int.dvd_tupleGcd_iff a _).mpr hg'_mul)
  rcases hdvd with ⟨k, hk⟩
  have h1 : _root_.Int.tupleGcd a * 1 = _root_.Int.tupleGcd a * (g' * k) := by
    calc _root_.Int.tupleGcd a * 1 = _root_.Int.tupleGcd a := mul_one _
      _ = _root_.Int.tupleGcd a * g' * k := hk
      _ = _root_.Int.tupleGcd a * (g' * k) := mul_assoc _ _ _
  have hg'_k : g' * k = 1 :=
    mul_left_cancel₀ (tupleGcd_pos_of_ne_zero ha).ne' h1.symm
  exact ⟨k, hg'_k.symm⟩

/-- **Coprime divisibility along a primitive tuple**: if `Int.tupleGcd a = 1` and
`(d : ℤ) ∣ k * a i` for all `i : κ`, then `(d : ℤ) ∣ k`. -/
theorem dvd_of_dvd_mul_tupleGcd_eq_one {κ : Type*} {a : κ → ℤ} (ha : _root_.Int.tupleGcd a = 1)
    {d : ℕ} {k : ℤ} (hd : ∀ i : κ, (d : ℤ) ∣ k * a i) : (d : ℤ) ∣ k := by
  have hmem : (1 : ℤ) ∈ Ideal.span (Set.range a) :=
    (_root_.Int.mem_span_range_iff_tupleGcd_dvd a 1).mpr (by simp [ha])
  suffices h : ∀ x ∈ Ideal.span (Set.range a), (d : ℤ) ∣ k * x by
    simpa only [mul_one] using h 1 hmem
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact hd i
  · simp
  · intro x y _ _ hx' hy'
    rw [mul_add]
    exact dvd_add hx' hy'
  · intro r x _ hx'
    change (d : ℤ) ∣ k * (r * x)
    rw [show k * (r * x) = r * (k * x) by ring]
    exact dvd_mul_of_dvd_right hx' r

end PaperLib.Int
