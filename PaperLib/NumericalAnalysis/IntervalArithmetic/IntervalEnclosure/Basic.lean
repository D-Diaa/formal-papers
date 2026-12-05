module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Matrix.Mul

import Mathlib.Topology.Order.Compact

/-!
# Multivariate Real Interval Enclosures and Matrix Infinity Norms

This module provides foundational infrastructure for real interval arithmetic, multivariate
interval boxes, interval matrices, and the exact interval matrix infinity norm needed for
certified multivariate root-finding methods such as Krawczyk's method.

1. **Real intervals (`RealInterval`)**: closed nonempty intervals `[lo, hi]` with `lo ≤ hi`,
   membership `mem`, underlying set `toSet` (nonempty, closed, convex, compact), subinterval
   containment `Subset` (`⊆`), degenerate `singleton`, `AddCommMonoid RealInterval` with
   `zero := singleton 0`, interval arithmetic (`add`, `neg`, `sub`, `smul`, `mul`) with full
   soundness theorems, `width`, `midpoint`, and `absMax`.
2. **Interval boxes (`IntervalBox n`)**: `n`-dimensional boxes of real intervals with `mem`,
   `toSet` (nonempty, closed, convex, compact), `Subset` (`⊆`), `point`, `AddCommMonoid`,
   negation, subtraction, `midpoint`, and real-matrix-times-box product `matMulBox`.
3. **Interval matrices (`IntervalMatrix m n`)**: `m × n` matrices of real intervals with `mem`,
   `toSet`, `nonempty_toSet`, `Subset`, `point`, row-mixing property `rowMix`, `mulVecBox`,
   `leftMul`, `idSubLeftMul`, and interval matrix infinity norm `infNorm` with operator-norm
   upper bound `norm_mulVec_le_infNorm` and exact attainment `exists_mem_norm_mulVec_eq_infNorm`.

## Main definitions

- `PaperLib.IntervalEnclosure.RealInterval`, `PaperLib.IntervalEnclosure.RealInterval.mem`,
  `PaperLib.IntervalEnclosure.RealInterval.toSet`,
  `PaperLib.IntervalEnclosure.RealInterval.Subset`,
  `PaperLib.IntervalEnclosure.RealInterval.singleton`,
  `PaperLib.IntervalEnclosure.RealInterval.add`, `PaperLib.IntervalEnclosure.RealInterval.neg`,
  `PaperLib.IntervalEnclosure.RealInterval.sub`, `PaperLib.IntervalEnclosure.RealInterval.smul`,
  `PaperLib.IntervalEnclosure.RealInterval.mul`, `PaperLib.IntervalEnclosure.RealInterval.width`,
  `PaperLib.IntervalEnclosure.RealInterval.midpoint`,
  `PaperLib.IntervalEnclosure.RealInterval.absMax`,
  `PaperLib.IntervalEnclosure.RealInterval.instAddCommMonoid`.
- `PaperLib.IntervalEnclosure.IntervalBox`, `PaperLib.IntervalEnclosure.IntervalBox.mem`,
  `PaperLib.IntervalEnclosure.IntervalBox.toSet`,
  `PaperLib.IntervalEnclosure.IntervalBox.Subset`,
  `PaperLib.IntervalEnclosure.IntervalBox.point`, `PaperLib.IntervalEnclosure.IntervalBox.add`,
  `PaperLib.IntervalEnclosure.IntervalBox.neg`, `PaperLib.IntervalEnclosure.IntervalBox.sub`,
  `PaperLib.IntervalEnclosure.IntervalBox.midpoint`,
  `PaperLib.IntervalEnclosure.IntervalBox.matMulBox`,
  `PaperLib.IntervalEnclosure.IntervalBox.instAddCommMonoid`.
- `PaperLib.IntervalEnclosure.IntervalMatrix`, `PaperLib.IntervalEnclosure.IntervalMatrix.mem`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.toSet`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.mulVecBox`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.leftMul`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.idSubLeftMul`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.infNorm`.

## Main results

- `PaperLib.IntervalEnclosure.IntervalBox.isCompact_toSet`,
  `PaperLib.IntervalEnclosure.IntervalBox.convex_toSet`,
  `PaperLib.IntervalEnclosure.IntervalBox.isClosed_toSet`,
  `PaperLib.IntervalEnclosure.IntervalBox.nonempty_toSet`,
  `PaperLib.IntervalEnclosure.IntervalBox.subset_iff_toSet_subset`,
  `PaperLib.IntervalEnclosure.IntervalBox.mem_matMulBox`.
- `PaperLib.IntervalEnclosure.IntervalMatrix.nonempty_toSet`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.rowMix`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.infNorm_nonneg`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.norm_mulVec_le_infNorm`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.exists_mem_norm_mulVec_eq_infNorm`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.isGreatest_infNorm`,
  `PaperLib.IntervalEnclosure.IntervalMatrix.sSup_norm_div_eq_infNorm`.

## References

- A. Neumaier, *Interval Methods for Systems of Equations*, Cambridge University Press, 1990
  (DOI: `10.1017/cbo9780511526473`).
- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*, SIAM, 2009
  (DOI: `10.1137/1.9780898717716`).
- W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton
  University Press, 2011 (DOI: `10.1515/9781400838974`).
-/

public section

noncomputable section

open scoped Matrix

namespace PaperLib.IntervalEnclosure

/-! ### Real intervals -/

/-- A closed nonempty real interval `[lo, hi]` satisfying `lo ≤ hi`. -/
@[ext]
structure RealInterval where
  /-- Lower endpoint of the interval. -/
  lo : ℝ
  /-- Upper endpoint of the interval. -/
  hi : ℝ
  /-- Ordering invariant ensuring the interval is nonempty. -/
  le : lo ≤ hi

namespace RealInterval

/-- Membership predicate: `x ∈ ℝ` lies in `[I.lo, I.hi]`. -/
def mem (I : RealInterval) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

/-- Definitional characterization of `RealInterval.mem`. -/
theorem mem_def (I : RealInterval) (x : ℝ) : I.mem x ↔ I.lo ≤ x ∧ x ≤ I.hi := by rfl

@[simp, grind =] theorem mem_mk (lo hi : ℝ) (h : lo ≤ hi) (x : ℝ) :
    (RealInterval.mk lo hi h).mem x ↔ lo ≤ x ∧ x ≤ hi := by rfl

/-- Lower endpoint lies in the interval. -/
theorem mem_lo (I : RealInterval) : I.mem I.lo := ⟨le_rfl, I.le⟩

/-- Upper endpoint lies in the interval. -/
theorem mem_hi (I : RealInterval) : I.mem I.hi := ⟨I.le, le_rfl⟩

/-- Underlying subset `Set.Icc I.lo I.hi` of `ℝ`. -/
def toSet (I : RealInterval) : Set ℝ := Set.Icc I.lo I.hi

/-- Definitional expansion of `RealInterval.toSet`. -/
theorem toSet_def (I : RealInterval) : I.toSet = Set.Icc I.lo I.hi := by rfl

@[simp, grind =] theorem mem_toSet {I : RealInterval} {x : ℝ} : x ∈ I.toSet ↔ I.mem x := by rfl

/-- Every `RealInterval` represents a nonempty subset of `ℝ`. -/
theorem nonempty_toSet (I : RealInterval) : I.toSet.Nonempty := ⟨I.lo, I.mem_lo⟩

/-- Every `RealInterval` represents a closed subset of `ℝ`. -/
theorem isClosed_toSet (I : RealInterval) : IsClosed I.toSet := isClosed_Icc

/-- Every `RealInterval` represents a convex subset of `ℝ`. -/
theorem convex_toSet (I : RealInterval) : Convex ℝ I.toSet := convex_Icc I.lo I.hi

/-- Every `RealInterval` represents a compact subset of `ℝ`. -/
theorem isCompact_toSet (I : RealInterval) : IsCompact I.toSet := isCompact_Icc

/-- Endpoint subinterval containment `I ⊆ J`. -/
def Subset (I J : RealInterval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- Subset notation `I ⊆ J` on `RealInterval`. -/
instance : HasSubset RealInterval := ⟨RealInterval.Subset⟩

/-- Definitional characterization of `RealInterval.Subset`. -/
theorem subset_def (I J : RealInterval) : I.Subset J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by rfl

@[simp, grind =] theorem subset_iff (I J : RealInterval) : I ⊆ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by
  rfl

/-- Subinterval containment is equivalent to inclusion of underlying sets in `ℝ`. -/
theorem subset_iff_toSet_subset (I J : RealInterval) : I ⊆ J ↔ I.toSet ⊆ J.toSet := by
  rw [subset_iff, toSet_def, toSet_def, Set.Icc_subset_Icc_iff I.le]

/-- Membership is monotone under interval containment. -/
theorem mem_of_subset {I J : RealInterval} {x : ℝ} (hIJ : I ⊆ J) (hx : I.mem x) : J.mem x :=
  ⟨le_trans hIJ.1 hx.1, le_trans hx.2 hIJ.2⟩

/-- Reflexivity of interval containment. -/
theorem subset_refl (I : RealInterval) : I ⊆ I := ⟨le_rfl, le_rfl⟩

/-- Transitivity of interval containment. -/
theorem subset_trans {I J K : RealInterval} (hIJ : I ⊆ J) (hJK : J ⊆ K) : I ⊆ K :=
  ⟨le_trans hJK.1 hIJ.1, le_trans hIJ.2 hJK.2⟩

/-- Antisymmetry of interval containment. -/
theorem subset_antisymm {I J : RealInterval} (hIJ : I ⊆ J) (hJI : J ⊆ I) : I = J :=
  RealInterval.ext (le_antisymm hJI.1 hIJ.1) (le_antisymm hIJ.2 hJI.2)

/-- Degenerate point interval `[x, x]`. -/
def singleton (x : ℝ) : RealInterval := ⟨x, x, le_rfl⟩

/-- Definitional expansion of `RealInterval.singleton`. -/
theorem singleton_def (x : ℝ) : singleton x = ⟨x, x, le_rfl⟩ := by rfl

@[simp, grind =] theorem singleton_lo (x : ℝ) : (singleton x).lo = x := by rfl

@[simp, grind =] theorem singleton_hi (x : ℝ) : (singleton x).hi = x := by rfl

@[simp, grind =] theorem mem_singleton (x y : ℝ) : (singleton x).mem y ↔ y = x :=
  ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

@[simp, grind =] theorem toSet_singleton (x : ℝ) : (singleton x).toSet = {x} := by ext y; simp

theorem singleton_subset_iff (x : ℝ) (I : RealInterval) :
    singleton x ⊆ I ↔ I.mem x := by rfl

/-- Interval addition `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (I J : RealInterval) : RealInterval := ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.le J.le⟩

/-- Definitional expansion of `RealInterval.add`. -/
theorem add_def (I J : RealInterval) :
    I.add J = ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.le J.le⟩ := by rfl

/-- Commutative additive monoid structure on `RealInterval` with zero `[0, 0]`. -/
instance instAddCommMonoid : AddCommMonoid RealInterval where
  add := RealInterval.add
  add_assoc _ _ _ := by exact RealInterval.ext (_root_.add_assoc _ _ _) (_root_.add_assoc _ _ _)
  zero := singleton 0
  zero_add _ := by exact RealInterval.ext (_root_.zero_add _) (_root_.zero_add _)
  add_zero _ := by exact RealInterval.ext (_root_.add_zero _) (_root_.add_zero _)
  nsmul := @nsmulRec RealInterval ⟨singleton 0⟩ ⟨RealInterval.add⟩
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  add_comm _ _ := by exact RealInterval.ext (_root_.add_comm _ _) (_root_.add_comm _ _)

/-- Default inhabitant `0 : RealInterval`. -/
instance : Inhabited RealInterval := ⟨0⟩

/-- `RealInterval` is nontrivial, witnessed by `[0, 0] ≠ [1, 1]`. -/
instance : Nontrivial RealInterval :=
  ⟨⟨0, singleton 1, fun h ↦ by
    have hlo : (0 : ℝ) = 1 := congrArg RealInterval.lo h
    norm_num at hlo⟩⟩

/-- Definitional characterization of `0 : RealInterval`. -/
theorem zero_def : (0 : RealInterval) = singleton 0 := by rfl

@[grind =] theorem add_eq (I J : RealInterval) : I.add J = I + J := by rfl

@[simp, grind =] theorem zero_lo : (0 : RealInterval).lo = 0 := by rfl

@[simp, grind =] theorem zero_hi : (0 : RealInterval).hi = 0 := by rfl

@[simp, grind =] theorem add_lo (I J : RealInterval) : (I + J).lo = I.lo + J.lo := by rfl

@[simp, grind =] theorem add_hi (I J : RealInterval) : (I + J).hi = I.hi + J.hi := by rfl

@[simp, grind =] theorem mem_zero (x : ℝ) : (0 : RealInterval).mem x ↔ x = 0 := mem_singleton 0 x

@[simp] theorem mem_add {I J : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I + J).mem (x + y) := ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

@[simp, grind =] theorem sum_lo {ι : Type*} (s : Finset ι) (I : ι → RealInterval) :
    (∑ i ∈ s, I i).lo = ∑ i ∈ s, (I i).lo := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

@[simp, grind =] theorem sum_hi {ι : Type*} (s : Finset ι) (I : ι → RealInterval) :
    (∑ i ∈ s, I i).hi = ∑ i ∈ s, (I i).hi := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

@[simp] theorem mem_sum {ι : Type*} (s : Finset ι) {I : ι → RealInterval} {x : ι → ℝ}
    (hx : ∀ i ∈ s, (I i).mem (x i)) : (∑ i ∈ s, I i).mem (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact mem_add (hx _ (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))

/-- Monotonicity of interval addition under containment. -/
theorem add_subset_add {I₁ I₂ J₁ J₂ : RealInterval} (h₁ : I₁ ⊆ J₁) (h₂ : I₂ ⊆ J₂) :
    I₁ + I₂ ⊆ J₁ + J₂ := ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

/-- Interval negation `-[a, b] = [-b, -a]`. -/
def neg (I : RealInterval) : RealInterval := ⟨-I.hi, -I.lo, neg_le_neg I.le⟩

/-- Definitional expansion of `RealInterval.neg`. -/
theorem neg_def (I : RealInterval) : I.neg = ⟨-I.hi, -I.lo, neg_le_neg I.le⟩ := by rfl

/-- Negation `-I` on `RealInterval`. -/
instance : Neg RealInterval := ⟨RealInterval.neg⟩

@[grind =] theorem neg_eq (I : RealInterval) : I.neg = -I := by rfl

@[simp, grind =] theorem neg_lo (I : RealInterval) : (-I).lo = -I.hi := by rfl

@[simp, grind =] theorem neg_hi (I : RealInterval) : (-I).hi = -I.lo := by rfl

@[simp, grind =] theorem mem_neg_iff (I : RealInterval) (x : ℝ) : (-I).mem x ↔ I.mem (-x) := by
  simp only [mem_def, neg_lo, neg_hi, neg_le, le_neg]; exact and_comm

/-- Soundness of interval negation. -/
theorem mem_neg {I : RealInterval} {x : ℝ} (hx : I.mem x) : (-I).mem (-x) :=
  (mem_neg_iff I (-x)).mpr (by simpa using hx)

@[simp, grind =] theorem neg_neg (I : RealInterval) : -(-I) = I := by ext <;> simp

@[simp, grind =] theorem neg_zero : -(0 : RealInterval) = 0 := by ext <;> simp

@[simp, grind =] theorem neg_singleton (x : ℝ) : -(singleton x) = singleton (-x) := by
  ext <;> simp

/-- Monotonicity of interval negation under containment. -/
theorem neg_subset_neg {I J : RealInterval} (hIJ : I ⊆ J) : -I ⊆ -J :=
  ⟨neg_le_neg hIJ.2, neg_le_neg hIJ.1⟩

/-- Interval subtraction `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (I J : RealInterval) : RealInterval := ⟨I.lo - J.hi, I.hi - J.lo, sub_le_sub I.le J.le⟩

/-- Definitional expansion of `RealInterval.sub`. -/
theorem sub_def (I J : RealInterval) :
    I.sub J = ⟨I.lo - J.hi, I.hi - J.lo, sub_le_sub I.le J.le⟩ := by rfl

/-- Subtraction `I - J` on `RealInterval`. -/
instance : Sub RealInterval := ⟨RealInterval.sub⟩

@[grind =] theorem sub_eq (I J : RealInterval) : I.sub J = I - J := by rfl

@[simp, grind =] theorem sub_lo (I J : RealInterval) : (I - J).lo = I.lo - J.hi := by rfl

@[simp, grind =] theorem sub_hi (I J : RealInterval) : (I - J).hi = I.hi - J.lo := by rfl

/-- Interval subtraction equals addition with the negated interval. -/
theorem sub_eq_add_neg (I J : RealInterval) : I - J = I + -J := by
  ext <;> simp [_root_.sub_eq_add_neg]

@[simp] theorem mem_sub {I J : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I - J).mem (x - y) := ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

/-- Monotonicity of interval subtraction under containment. -/
theorem sub_subset_sub {I₁ I₂ J₁ J₂ : RealInterval} (h₁ : I₁ ⊆ J₁) (h₂ : I₂ ⊆ J₂) :
    I₁ - I₂ ⊆ J₁ - J₂ := ⟨sub_le_sub h₁.1 h₂.2, sub_le_sub h₁.2 h₂.1⟩

/-- Scalar multiplication `c • [a, b] = [min (c * a) (c * b), max (c * a) (c * b)]`. -/
def smul (c : ℝ) (I : RealInterval) : RealInterval :=
  ⟨min (c * I.lo) (c * I.hi), max (c * I.lo) (c * I.hi), min_le_max⟩

/-- Definitional expansion of `RealInterval.smul`. -/
theorem smul_def (c : ℝ) (I : RealInterval) :
    smul c I = ⟨min (c * I.lo) (c * I.hi), max (c * I.lo) (c * I.hi), min_le_max⟩ := by rfl

/-- Real scalar multiplication `c • I` on `RealInterval`. -/
instance : SMul ℝ RealInterval := ⟨RealInterval.smul⟩

@[grind =] theorem smul_eq (c : ℝ) (I : RealInterval) : smul c I = c • I := by rfl

@[simp, grind =] theorem smul_lo (c : ℝ) (I : RealInterval) :
    (c • I).lo = min (c * I.lo) (c * I.hi) := by rfl

@[simp, grind =] theorem smul_hi (c : ℝ) (I : RealInterval) :
    (c • I).hi = max (c * I.lo) (c * I.hi) := by rfl

/-- Lower endpoint of `c • I` when `0 ≤ c`. -/
theorem smul_lo_of_nonneg {c : ℝ} (hc : 0 ≤ c) (I : RealInterval) : (c • I).lo = c * I.lo :=
  min_eq_left (mul_le_mul_of_nonneg_left I.le hc)

/-- Upper endpoint of `c • I` when `0 ≤ c`. -/
theorem smul_hi_of_nonneg {c : ℝ} (hc : 0 ≤ c) (I : RealInterval) : (c • I).hi = c * I.hi :=
  max_eq_right (mul_le_mul_of_nonneg_left I.le hc)

/-- Lower endpoint of `c • I` when `c ≤ 0`. -/
theorem smul_lo_of_nonpos {c : ℝ} (hc : c ≤ 0) (I : RealInterval) : (c • I).lo = c * I.hi :=
  min_eq_right (mul_le_mul_of_nonpos_left I.le hc)

/-- Upper endpoint of `c • I` when `c ≤ 0`. -/
theorem smul_hi_of_nonpos {c : ℝ} (hc : c ≤ 0) (I : RealInterval) : (c • I).hi = c * I.lo :=
  max_eq_left (mul_le_mul_of_nonpos_left I.le hc)

@[simp] theorem mem_smul {c : ℝ} {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (c • I).mem (c * x) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hx.1 hc),
      le_trans (mul_le_mul_of_nonneg_left hx.2 hc) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hx.2 hc),
      le_trans (mul_le_mul_of_nonpos_left hx.1 hc) (le_max_left _ _)⟩

@[simp, grind =] theorem zero_smul (I : RealInterval) : (0 : ℝ) • I = 0 := by ext <;> simp

@[simp, grind =] theorem one_smul (I : RealInterval) : (1 : ℝ) • I = I := by ext <;> simp [I.le]

@[simp, grind =] theorem neg_one_smul (I : RealInterval) : (-1 : ℝ) • I = -I := by
  ext <;> simp [I.le]

@[simp, grind =] theorem smul_zero (c : ℝ) : c • (0 : RealInterval) = 0 := by ext <;> simp

@[simp, grind =] theorem smul_singleton (c x : ℝ) : c • singleton x = singleton (c * x) := by
  ext <;> simp

/-- Monotonicity of interval scalar multiplication under containment. -/
theorem smul_subset_smul (c : ℝ) {I J : RealInterval} (hIJ : I ⊆ J) : c • I ⊆ c • J := by
  rcases le_total 0 c with hc | hc
  · simp only [subset_iff, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc]
    exact ⟨mul_le_mul_of_nonneg_left hIJ.1 hc, mul_le_mul_of_nonneg_left hIJ.2 hc⟩
  · simp only [subset_iff, smul_lo_of_nonpos hc, smul_hi_of_nonpos hc]
    exact ⟨mul_le_mul_of_nonpos_left hIJ.2 hc, mul_le_mul_of_nonpos_left hIJ.1 hc⟩

/-- Interval multiplication via the minimum and maximum of the four corner products. -/
def mul (I J : RealInterval) : RealInterval :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)),
   le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
     (le_trans (le_max_left _ _) (le_max_left _ _))⟩

/-- Definitional expansion of `RealInterval.mul`. -/
theorem mul_def (I J : RealInterval) :
    I.mul J =
      ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
       max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)),
       le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
         (le_trans (le_max_left _ _) (le_max_left _ _))⟩ := by rfl

/-- Multiplication `I * J` on `RealInterval`. -/
instance : Mul RealInterval := ⟨RealInterval.mul⟩

/-- Multiplicative identity `[1, 1]` on `RealInterval`. -/
instance : One RealInterval := ⟨singleton 1⟩

/-- Definitional characterization of `1 : RealInterval`. -/
theorem one_def : (1 : RealInterval) = singleton 1 := by rfl

@[grind =] theorem mul_eq (I J : RealInterval) : I.mul J = I * J := by rfl

@[simp, grind =] theorem one_lo : (1 : RealInterval).lo = 1 := by rfl

@[simp, grind =] theorem one_hi : (1 : RealInterval).hi = 1 := by rfl

@[simp, grind =] theorem mul_lo (I J : RealInterval) :
    (I * J).lo = min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) := by rfl

@[simp, grind =] theorem mul_hi (I J : RealInterval) :
    (I * J).hi = max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) := by rfl

@[simp] theorem mem_mul {I J : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I * J).mem (x * y) := by
  have hrow : ∀ t : ℝ, (t • J).mem (t * y) := fun _ ↦ mem_smul hy
  have hcol : min (I.lo * y) (I.hi * y) ≤ x * y ∧ x * y ≤ max (I.lo * y) (I.hi * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min (hrow I.lo).1 (hrow I.hi).1) hcol.1,
    le_trans hcol.2 (max_le_max (hrow I.lo).2 (hrow I.hi).2)⟩

@[simp, grind =] theorem singleton_mul (c : ℝ) (I : RealInterval) : singleton c * I = c • I := by
  ext <;> simp

@[simp, grind =] theorem mul_singleton (I : RealInterval) (c : ℝ) : I * singleton c = c • I := by
  ext <;> simp [_root_.mul_comm]

@[simp, grind =] theorem one_mul (I : RealInterval) : 1 * I = I := by
  rw [one_def, singleton_mul, one_smul]

@[simp, grind =] theorem mul_one (I : RealInterval) : I * 1 = I := by
  rw [one_def, mul_singleton, one_smul]

@[simp, grind =] theorem zero_mul (I : RealInterval) : 0 * I = 0 := by ext <;> simp

@[simp, grind =] theorem mul_zero (I : RealInterval) : I * 0 = 0 := by ext <;> simp

/-- Commutativity of interval multiplication. -/
theorem mul_comm (I J : RealInterval) : I * J = J * I := by
  ext
  · simp only [mul_lo, _root_.mul_comm]; simp only [min_assoc, min_left_comm]
  · simp only [mul_hi, _root_.mul_comm]; simp only [max_assoc, max_left_comm]

/-- Monotonicity of interval multiplication under containment. -/
theorem mul_subset_mul {I₁ I₂ J₁ J₂ : RealInterval} (h₁ : I₁ ⊆ J₁) (h₂ : I₂ ⊆ J₂) :
    I₁ * I₂ ⊆ J₁ * J₂ := by
  have hmem : ∀ {x y : ℝ}, I₁.mem x → I₂.mem y → (J₁ * J₂).mem (x * y) :=
    fun hx hy ↦ mem_mul (mem_of_subset h₁ hx) (mem_of_subset h₂ hy)
  have h1 := hmem I₁.mem_lo I₂.mem_lo; have h2 := hmem I₁.mem_lo I₂.mem_hi
  have h3 := hmem I₁.mem_hi I₂.mem_lo; have h4 := hmem I₁.mem_hi I₂.mem_hi
  exact ⟨le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1),
    max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)⟩

/-- Width `hi - lo` of a real interval. -/
def width (I : RealInterval) : ℝ := I.hi - I.lo

/-- Definitional expansion of `RealInterval.width`. -/
theorem width_def (I : RealInterval) : I.width = I.hi - I.lo := by rfl

/-- Interval width is nonnegative. -/
theorem width_nonneg (I : RealInterval) : 0 ≤ I.width := sub_nonneg.mpr I.le

@[simp, grind =] theorem width_singleton (x : ℝ) : (singleton x).width = 0 := by
  simp [width_def]

@[simp, grind =] theorem width_zero : (0 : RealInterval).width = 0 := by simp [width_def]

/-- An interval has width zero if and only if its endpoints coincide. -/
theorem width_eq_zero_iff (I : RealInterval) : I.width = 0 ↔ I.lo = I.hi :=
  sub_eq_zero.trans eq_comm

@[simp, grind =] theorem width_add (I J : RealInterval) : (I + J).width = I.width + J.width := by
  simp only [width_def, add_lo, add_hi]; ring

@[simp, grind =] theorem width_neg (I : RealInterval) : (-I).width = I.width := by
  simp only [width_def, neg_lo, neg_hi]; ring

@[simp, grind =] theorem width_sub (I J : RealInterval) : (I - J).width = I.width + J.width := by
  simp only [width_def, sub_lo, sub_hi]; ring

@[simp, grind =] theorem width_smul (c : ℝ) (I : RealInterval) :
    (c • I).width = |c| * I.width := by
  rcases le_total 0 c with hc | hc
  · rw [width_def, smul_hi_of_nonneg hc, smul_lo_of_nonneg hc, abs_of_nonneg hc, width_def, mul_sub]
  · rw [width_def, smul_hi_of_nonpos hc, smul_lo_of_nonpos hc, abs_of_nonpos hc, width_def]; ring

/-- Distance between any two members of `I` is bounded by `I.width`. -/
theorem abs_sub_le_width {I : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : I.mem y) :
    |x - y| ≤ I.width := by
  rw [width_def]; exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩

/-- Midpoint `(lo + hi) / 2` of a real interval. -/
def midpoint (I : RealInterval) : ℝ := (I.lo + I.hi) / 2

/-- Definitional expansion of `RealInterval.midpoint`. -/
theorem midpoint_def (I : RealInterval) : I.midpoint = (I.lo + I.hi) / 2 := by rfl

/-- The midpoint of `I` lies in `I`. -/
theorem mem_midpoint (I : RealInterval) : I.mem I.midpoint := by
  refine ⟨?_, ?_⟩ <;> simp only [midpoint_def] <;> linarith [I.le]

/-- Alias for `RealInterval.mem_midpoint`. -/
theorem midpoint_mem (I : RealInterval) : I.mem I.midpoint := I.mem_midpoint

@[simp, grind =] theorem midpoint_singleton (x : ℝ) : (singleton x).midpoint = x := by
  simp [midpoint_def]

@[simp, grind =] theorem midpoint_zero : (0 : RealInterval).midpoint = 0 := by simp [midpoint_def]

@[simp, grind =] theorem midpoint_neg (I : RealInterval) : (-I).midpoint = -I.midpoint := by
  simp only [midpoint_def, neg_lo, neg_hi]; ring

@[simp, grind =] theorem midpoint_add (I J : RealInterval) :
    (I + J).midpoint = I.midpoint + J.midpoint := by simp only [midpoint_def, add_lo, add_hi]; ring

/-- Every member of `I` lies within `I.width / 2` of `I.midpoint`. -/
theorem abs_sub_midpoint_le {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    |x - I.midpoint| ≤ I.width / 2 := by
  rw [midpoint_def, width_def, abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- Maximum absolute value `max |I.lo| |I.hi|` over a real interval. -/
def absMax (I : RealInterval) : ℝ := max |I.lo| |I.hi|

/-- Definitional expansion of `RealInterval.absMax`. -/
theorem absMax_def (I : RealInterval) : I.absMax = max |I.lo| |I.hi| := by rfl

/-- The interval absolute maximum is nonnegative. -/
theorem absMax_nonneg (I : RealInterval) : 0 ≤ I.absMax :=
  le_trans (abs_nonneg I.lo) (le_max_left _ _)

/-- Every member of `I` satisfies `|x| ≤ I.absMax`. -/
theorem abs_le_absMax {I : RealInterval} {x : ℝ} (hx : I.mem x) : |x| ≤ I.absMax := by
  rw [absMax_def, abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le I.lo) hx.1),
    le_trans hx.2 (le_trans (le_abs_self I.hi) (le_max_right _ _))⟩

/-- `I.absMax` is attained at one of the endpoints of `I`. -/
theorem exists_mem_abs_eq_absMax (I : RealInterval) : ∃ x : ℝ, I.mem x ∧ |x| = I.absMax := by
  rcases le_total |I.lo| |I.hi| with h | h
  · exact ⟨I.hi, I.mem_hi, (max_eq_right h).symm⟩
  · exact ⟨I.lo, I.mem_lo, (max_eq_left h).symm⟩

@[simp, grind =] theorem absMax_singleton (x : ℝ) : (singleton x).absMax = |x| := by
  simp [absMax_def]

@[simp, grind =] theorem absMax_zero : (0 : RealInterval).absMax = 0 := by simp [absMax_def]

@[simp, grind =] theorem absMax_one : (1 : RealInterval).absMax = 1 := by simp [absMax_def]

@[simp, grind =] theorem absMax_neg (I : RealInterval) : (-I).absMax = I.absMax := by
  simp only [absMax_def, neg_lo, neg_hi, abs_neg, max_comm]

@[simp, grind =] theorem absMax_smul (c : ℝ) (I : RealInterval) :
    (c • I).absMax = |c| * I.absMax := by
  rcases le_total 0 c with hc | hc
  · rw [absMax_def, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc, abs_mul, abs_mul,
      abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc, absMax_def]
  · rw [absMax_def, smul_lo_of_nonpos hc, smul_hi_of_nonpos hc, abs_mul, abs_mul,
      abs_of_nonpos hc, max_comm, ← mul_max_of_nonneg _ _ (neg_nonneg.mpr hc), absMax_def]

/-- Triangle inequality for `absMax` under interval addition. -/
theorem absMax_add_le (I J : RealInterval) : (I + J).absMax ≤ I.absMax + J.absMax := by
  rw [absMax_def, add_lo, add_hi]
  refine max_le (le_trans (abs_add_le _ _) (add_le_add ?_ ?_))
    (le_trans (abs_add_le _ _) (add_le_add ?_ ?_))
  · exact abs_le_absMax I.mem_lo
  · exact abs_le_absMax J.mem_lo
  · exact abs_le_absMax I.mem_hi
  · exact abs_le_absMax J.mem_hi

/-- Triangle inequality for `absMax` under interval subtraction. -/
theorem absMax_sub_le (I J : RealInterval) : (I - J).absMax ≤ I.absMax + J.absMax := by
  rw [sub_eq_add_neg, ← absMax_neg J]; exact absMax_add_le I (-J)

/-- Multiplicativity of `absMax`: `(I * J).absMax = I.absMax * J.absMax`. -/
theorem absMax_mul (I J : RealInterval) : (I * J).absMax = I.absMax * J.absMax := by
  apply le_antisymm
  · rcases (I * J).exists_mem_abs_eq_absMax with ⟨z, hz, hzeq⟩; rw [← hzeq]
    have hcorner : ∀ a b : ℝ, I.mem a → J.mem b → |a * b| ≤ I.absMax * J.absMax :=
      fun a b ha hb ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_le_absMax ha) (abs_le_absMax hb)
          (abs_nonneg _) I.absMax_nonneg
    have h1 := abs_le.mp (hcorner I.lo J.lo I.mem_lo J.mem_lo)
    have h2 := abs_le.mp (hcorner I.lo J.hi I.mem_lo J.mem_hi)
    have h3 := abs_le.mp (hcorner I.hi J.lo I.mem_hi J.mem_lo)
    have h4 := abs_le.mp (hcorner I.hi J.hi I.mem_hi J.mem_hi)
    have hlo : -(I.absMax * J.absMax) ≤ (I * J).lo := by
      simp only [mul_lo, le_min_iff]; exact ⟨⟨h1.1, h2.1⟩, ⟨h3.1, h4.1⟩⟩
    have hhi : (I * J).hi ≤ I.absMax * J.absMax := by
      simp only [mul_hi, max_le_iff]; exact ⟨⟨h1.2, h2.2⟩, ⟨h3.2, h4.2⟩⟩
    exact abs_le.mpr ⟨le_trans hlo hz.1, le_trans hz.2 hhi⟩
  · rcases I.exists_mem_abs_eq_absMax with ⟨a, ha, haeq⟩
    rcases J.exists_mem_abs_eq_absMax with ⟨b, hb, hbeq⟩
    rw [← haeq, ← hbeq, ← abs_mul]; exact abs_le_absMax (mem_mul ha hb)

/-- Monotonicity of `absMax` under interval containment. -/
theorem absMax_le_of_subset {I J : RealInterval} (hIJ : I ⊆ J) : I.absMax ≤ J.absMax := by
  rcases I.exists_mem_abs_eq_absMax with ⟨x, hx, hxeq⟩
  rw [← hxeq]; exact abs_le_absMax (mem_of_subset hIJ hx)

end RealInterval

/-! ### Interval boxes -/

/-- An `n`-dimensional real interval box `∏ i, I_i ⊆ ℝⁿ`. -/
@[ext]
structure IntervalBox (n : ℕ) where
  /-- Coordinate intervals of the box. -/
  coord : Fin n → RealInterval

namespace IntervalBox

/-- Membership predicate: `x ∈ ℝⁿ` lies in `I` if every coordinate `x i` lies in `I.coord i`. -/
def mem {n : ℕ} (I : IntervalBox n) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (I.coord i).mem (x i)

/-- Definitional characterization of `IntervalBox.mem`. -/
theorem mem_def {n : ℕ} (I : IntervalBox n) (x : Fin n → ℝ) :
    I.mem x ↔ ∀ i : Fin n, (I.coord i).mem (x i) := by rfl

@[simp, grind =] theorem mem_mk {n : ℕ} (f : Fin n → RealInterval) (x : Fin n → ℝ) :
    (IntervalBox.mk f).mem x ↔ ∀ i : Fin n, (f i).mem (x i) := by rfl

/-- Underlying subset `{x ∈ ℝⁿ | ∀ i, x i ∈ I.coord i}` of `Fin n → ℝ`. -/
def toSet {n : ℕ} (I : IntervalBox n) : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ (I.coord i).toSet

/-- Definitional expansion of `IntervalBox.toSet`. -/
theorem toSet_def {n : ℕ} (I : IntervalBox n) :
    I.toSet = Set.univ.pi fun i ↦ (I.coord i).toSet := by rfl

@[simp, grind =] theorem mem_toSet {n : ℕ} {I : IntervalBox n} {x : Fin n → ℝ} :
    x ∈ I.toSet ↔ I.mem x := by simp [toSet_def, mem_def]

/-- Every interval box is nonempty. -/
theorem nonempty_toSet {n : ℕ} (I : IntervalBox n) : I.toSet.Nonempty :=
  ⟨fun i ↦ (I.coord i).lo, mem_toSet.mpr fun i ↦ (I.coord i).mem_lo⟩

/-- Every interval box is a closed subset of `Fin n → ℝ`. -/
theorem isClosed_toSet {n : ℕ} (I : IntervalBox n) : IsClosed I.toSet :=
  isClosed_set_pi fun i _ ↦ (I.coord i).isClosed_toSet

/-- Every interval box is a convex subset of `Fin n → ℝ`. -/
theorem convex_toSet {n : ℕ} (I : IntervalBox n) : Convex ℝ I.toSet :=
  convex_pi fun i _ ↦ (I.coord i).convex_toSet

/-- Every interval box is a compact subset of `Fin n → ℝ`. -/
theorem isCompact_toSet {n : ℕ} (I : IntervalBox n) : IsCompact I.toSet :=
  isCompact_univ_pi fun i ↦ (I.coord i).isCompact_toSet

/-- Coordinatewise interval box containment `I ⊆ J`. -/
def Subset {n : ℕ} (I J : IntervalBox n) : Prop := ∀ i : Fin n, I.coord i ⊆ J.coord i

/-- Subset notation `I ⊆ J` on `IntervalBox n`. -/
instance {n : ℕ} : HasSubset (IntervalBox n) := ⟨IntervalBox.Subset⟩

/-- Definitional characterization of `IntervalBox.Subset`. -/
theorem subset_def {n : ℕ} (I J : IntervalBox n) :
    I.Subset J ↔ ∀ i : Fin n, I.coord i ⊆ J.coord i := by rfl

/-- Characterization of `IntervalBox` containment. -/
@[grind =] theorem subset_iff {n : ℕ} (I J : IntervalBox n) :
    I ⊆ J ↔ ∀ i : Fin n, I.coord i ⊆ J.coord i := by rfl

/-- Membership is monotone under box containment. -/
theorem mem_of_subset {n : ℕ} {I J : IntervalBox n} {x : Fin n → ℝ}
    (hIJ : I ⊆ J) (hx : I.mem x) : J.mem x := fun i ↦ RealInterval.mem_of_subset (hIJ i) (hx i)

/-- Reflexivity of box containment. -/
theorem subset_refl {n : ℕ} (I : IntervalBox n) : I ⊆ I :=
  fun i ↦ RealInterval.subset_refl (I.coord i)

/-- Transitivity of box containment. -/
theorem subset_trans {n : ℕ} {I J K : IntervalBox n} (hIJ : I ⊆ J) (hJK : J ⊆ K) : I ⊆ K :=
  fun i ↦ RealInterval.subset_trans (hIJ i) (hJK i)

/-- Antisymmetry of box containment. -/
theorem subset_antisymm {n : ℕ} {I J : IntervalBox n} (hIJ : I ⊆ J) (hJI : J ⊆ I) : I = J :=
  IntervalBox.ext (funext fun i ↦ RealInterval.subset_antisymm (hIJ i) (hJI i))

/-- Degenerate point box `[x]` at `x : Fin n → ℝ`. -/
def point {n : ℕ} (x : Fin n → ℝ) : IntervalBox n := ⟨fun i ↦ RealInterval.singleton (x i)⟩

/-- Definitional expansion of `IntervalBox.point`. -/
theorem point_def {n : ℕ} (x : Fin n → ℝ) :
    point x = ⟨fun i ↦ RealInterval.singleton (x i)⟩ := by rfl

@[simp, grind =] theorem point_coord {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (point x).coord i = RealInterval.singleton (x i) := by rfl

@[simp, grind =] theorem mem_point {n : ℕ} (x y : Fin n → ℝ) : (point x).mem y ↔ y = x := by
  simp [mem_def, funext_iff]

@[simp, grind =] theorem toSet_point {n : ℕ} (x : Fin n → ℝ) : (point x).toSet = {x} := by
  ext y; simp

theorem point_subset_iff {n : ℕ} (x : Fin n → ℝ) (I : IntervalBox n) :
    point x ⊆ I ↔ I.mem x := by rfl

/-- Coordinatewise addition of interval boxes. -/
def add {n : ℕ} (I J : IntervalBox n) : IntervalBox n := ⟨fun i ↦ I.coord i + J.coord i⟩

/-- Definitional expansion of `IntervalBox.add`. -/
theorem add_def {n : ℕ} (I J : IntervalBox n) : I.add J = ⟨fun i ↦ I.coord i + J.coord i⟩ := by rfl

/-- Commutative additive monoid structure on `IntervalBox n` with zero `point 0`. -/
instance instAddCommMonoid {n : ℕ} : AddCommMonoid (IntervalBox n) where
  add := IntervalBox.add
  add_assoc a b c := by
    exact IntervalBox.ext (funext fun i ↦ _root_.add_assoc (a.coord i) (b.coord i) (c.coord i))
  zero := point 0
  zero_add a := by
    exact IntervalBox.ext (funext fun i ↦ _root_.zero_add (a.coord i))
  add_zero a := by
    exact IntervalBox.ext (funext fun i ↦ _root_.add_zero (a.coord i))
  nsmul := @nsmulRec (IntervalBox n) ⟨point 0⟩ ⟨IntervalBox.add⟩
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  add_comm a b := by
    exact IntervalBox.ext (funext fun i ↦ _root_.add_comm (a.coord i) (b.coord i))

/-- Default inhabitant `0 : IntervalBox n`. -/
instance {n : ℕ} : Inhabited (IntervalBox n) := ⟨0⟩

/-- Definitional characterization of `0 : IntervalBox n`. -/
theorem zero_def {n : ℕ} : (0 : IntervalBox n) = point 0 := by rfl

@[grind =] theorem add_eq {n : ℕ} (I J : IntervalBox n) : I.add J = I + J := by rfl

@[simp, grind =] theorem zero_coord {n : ℕ} (i : Fin n) : (0 : IntervalBox n).coord i = 0 := by
  rw [zero_def, point_coord, Pi.zero_apply, ← RealInterval.zero_def]

@[simp, grind =] theorem add_coord {n : ℕ} (I J : IntervalBox n) (i : Fin n) :
    (I + J).coord i = I.coord i + J.coord i := by rfl

@[simp, grind =] theorem mem_zero {n : ℕ} (x : Fin n → ℝ) : (0 : IntervalBox n).mem x ↔ x = 0 :=
  mem_point 0 x

@[simp] theorem mem_add {n : ℕ} {I J : IntervalBox n} {x y : Fin n → ℝ}
    (hx : I.mem x) (hy : J.mem y) : (I + J).mem (x + y) :=
  fun i ↦ RealInterval.mem_add (hx i) (hy i)

@[simp, grind =] theorem sum_coord {n : ℕ} {ι : Type*} (s : Finset ι) (I : ι → IntervalBox n)
    (k : Fin n) : (∑ i ∈ s, I i).coord k = ∑ i ∈ s, (I i).coord k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

@[simp] theorem mem_sum {n : ℕ} {ι : Type*} (s : Finset ι) {I : ι → IntervalBox n}
    {x : ι → Fin n → ℝ} (hx : ∀ i ∈ s, (I i).mem (x i)) :
    (∑ i ∈ s, I i).mem (∑ i ∈ s, x i) := fun k ↦ by
  rw [sum_coord, Finset.sum_apply]; exact RealInterval.mem_sum s fun i hi ↦ hx i hi k

/-- Monotonicity of box addition under containment. -/
theorem add_subset_add {n : ℕ} {I₁ I₂ J₁ J₂ : IntervalBox n} (h₁ : I₁ ⊆ J₁) (h₂ : I₂ ⊆ J₂) :
    I₁ + I₂ ⊆ J₁ + J₂ := fun i ↦ RealInterval.add_subset_add (h₁ i) (h₂ i)

/-- Coordinatewise negation of an interval box. -/
def neg {n : ℕ} (I : IntervalBox n) : IntervalBox n := ⟨fun i ↦ -(I.coord i)⟩

/-- Definitional expansion of `IntervalBox.neg`. -/
theorem neg_def {n : ℕ} (I : IntervalBox n) : I.neg = ⟨fun i ↦ -(I.coord i)⟩ := by rfl

/-- Negation `-I` on `IntervalBox n`. -/
instance {n : ℕ} : Neg (IntervalBox n) := ⟨IntervalBox.neg⟩

@[grind =] theorem neg_eq {n : ℕ} (I : IntervalBox n) : I.neg = -I := by rfl

@[simp, grind =] theorem neg_coord {n : ℕ} (I : IntervalBox n) (i : Fin n) :
    (-I).coord i = -(I.coord i) := by rfl

@[simp, grind =] theorem mem_neg_iff {n : ℕ} (I : IntervalBox n) (x : Fin n → ℝ) :
    (-I).mem x ↔ I.mem (-x) := by
  simp only [mem_def, neg_coord, RealInterval.mem_neg_iff, Pi.neg_apply]

/-- Soundness of box negation. -/
theorem mem_neg {n : ℕ} {I : IntervalBox n} {x : Fin n → ℝ} (hx : I.mem x) : (-I).mem (-x) :=
  (mem_neg_iff I (-x)).mpr (by simpa using hx)

@[simp, grind =] theorem neg_neg {n : ℕ} (I : IntervalBox n) : -(-I) = I := by ext i <;> simp

@[simp, grind =] theorem neg_zero {n : ℕ} : -(0 : IntervalBox n) = 0 := by ext i <;> simp

@[simp, grind =] theorem neg_point {n : ℕ} (x : Fin n → ℝ) : -(point x) = point (-x) := by
  ext i <;> simp

/-- Monotonicity of box negation under containment. -/
theorem neg_subset_neg {n : ℕ} {I J : IntervalBox n} (hIJ : I ⊆ J) : -I ⊆ -J :=
  fun i ↦ RealInterval.neg_subset_neg (hIJ i)

/-- Coordinatewise subtraction of interval boxes. -/
def sub {n : ℕ} (I J : IntervalBox n) : IntervalBox n := ⟨fun i ↦ I.coord i - J.coord i⟩

/-- Definitional expansion of `IntervalBox.sub`. -/
theorem sub_def {n : ℕ} (I J : IntervalBox n) :
    I.sub J = ⟨fun i ↦ I.coord i - J.coord i⟩ := by rfl

/-- Subtraction `I - J` on `IntervalBox n`. -/
instance {n : ℕ} : Sub (IntervalBox n) := ⟨IntervalBox.sub⟩

@[grind =] theorem sub_eq {n : ℕ} (I J : IntervalBox n) : I.sub J = I - J := by rfl

@[simp, grind =] theorem sub_coord {n : ℕ} (I J : IntervalBox n) (i : Fin n) :
    (I - J).coord i = I.coord i - J.coord i := by rfl

/-- Box subtraction equals addition with the negated box. -/
theorem sub_eq_add_neg {n : ℕ} (I J : IntervalBox n) : I - J = I + -J := by
  ext i <;> simp [_root_.sub_eq_add_neg]

@[simp] theorem mem_sub {n : ℕ} {I J : IntervalBox n} {x y : Fin n → ℝ}
    (hx : I.mem x) (hy : J.mem y) : (I - J).mem (x - y) :=
  fun i ↦ RealInterval.mem_sub (hx i) (hy i)

/-- Monotonicity of box subtraction under containment. -/
theorem sub_subset_sub {n : ℕ} {I₁ I₂ J₁ J₂ : IntervalBox n} (h₁ : I₁ ⊆ J₁) (h₂ : I₂ ⊆ J₂) :
    I₁ - I₂ ⊆ J₁ - J₂ := fun i ↦ RealInterval.sub_subset_sub (h₁ i) (h₂ i)

@[simp, grind =] theorem point_add_point {n : ℕ} (x y : Fin n → ℝ) :
    point x + point y = point (x + y) := by ext i <;> simp

@[simp, grind =] theorem point_sub_point {n : ℕ} (x y : Fin n → ℝ) :
    point x - point y = point (x - y) := by ext i <;> simp

/-- Coordinatewise midpoint of an interval box. -/
def midpoint {n : ℕ} (I : IntervalBox n) : Fin n → ℝ := fun i ↦ (I.coord i).midpoint

/-- Definitional expansion of `IntervalBox.midpoint`. -/
theorem midpoint_def {n : ℕ} (I : IntervalBox n) :
    I.midpoint = fun i ↦ (I.coord i).midpoint := by rfl

@[simp, grind =] theorem midpoint_apply {n : ℕ} (I : IntervalBox n) (i : Fin n) :
    I.midpoint i = (I.coord i).midpoint := by rfl

/-- The midpoint of `I` lies in `I`. -/
theorem mem_midpoint {n : ℕ} (I : IntervalBox n) : I.mem I.midpoint :=
  fun i ↦ (I.coord i).mem_midpoint

/-- The midpoint of `I` lies in `I.toSet`. -/
theorem midpoint_mem_toSet {n : ℕ} (I : IntervalBox n) : I.midpoint ∈ I.toSet :=
  mem_toSet.mpr I.mem_midpoint

@[simp, grind =] theorem midpoint_point {n : ℕ} (x : Fin n → ℝ) : (point x).midpoint = x := by
  ext i; simp

/-- Box containment is equivalent to inclusion of underlying sets in `ℝⁿ`. -/
theorem subset_iff_toSet_subset {n : ℕ} (I J : IntervalBox n) : I ⊆ J ↔ I.toSet ⊆ J.toSet := by
  constructor
  · intro hIJ x hx; exact mem_toSet.mpr (mem_of_subset hIJ (mem_toSet.mp hx))
  · intro hsub i
    rw [RealInterval.subset_iff_toSet_subset]; intro t ht
    have hx : Function.update I.midpoint i t ∈ I.toSet := by
      rw [mem_toSet]; intro k
      rcases eq_or_ne k i with rfl | hki
      · simpa using ht
      · simpa [hki] using (I.coord k).mem_midpoint
    simpa using mem_toSet.mp (hsub hx) i

/-- Action of a real `m × n` matrix on an `n`-dimensional interval box:
`(A * I)_i = ∑ j, A i j • I.coord j`. -/
def matMulBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : IntervalBox n) : IntervalBox m :=
  ⟨fun i ↦ ∑ j : Fin n, A i j • I.coord j⟩

/-- Definitional expansion of `IntervalBox.matMulBox`. -/
theorem matMulBox_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : IntervalBox n) :
    matMulBox A I = ⟨fun i ↦ ∑ j : Fin n, A i j • I.coord j⟩ := by rfl

@[simp, grind =] theorem matMulBox_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : IntervalBox n) (i : Fin m) :
    (matMulBox A I).coord i = ∑ j : Fin n, A i j • I.coord j := by rfl

/-- Soundness of real-matrix-times-box multiplication: `x ∈ I → A *ᵥ x ∈ matMulBox A I`. -/
@[simp] theorem mem_matMulBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {I : IntervalBox n}
    {x : Fin n → ℝ} (hx : I.mem x) : (matMulBox A I).mem (A *ᵥ x) := by
  intro i; rw [matMulBox_coord, Matrix.mulVec, dotProduct]
  exact RealInterval.mem_sum Finset.univ fun j _ ↦ RealInterval.mem_smul (hx j)

/-- Monotonicity of `matMulBox` under box containment. -/
theorem matMulBox_subset_matMulBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {I J : IntervalBox n} (hIJ : I ⊆ J) : matMulBox A I ⊆ matMulBox A J := by
  intro i
  rw [matMulBox_coord, matMulBox_coord, RealInterval.subset_iff, RealInterval.sum_lo,
    RealInterval.sum_lo, RealInterval.sum_hi, RealInterval.sum_hi]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (RealInterval.smul_subset_smul (A i j) (hIJ j)).1,
    Finset.sum_le_sum fun j _ ↦ (RealInterval.smul_subset_smul (A i j) (hIJ j)).2⟩

end IntervalBox

/-! ### Interval matrices and infinity norm -/

/-- An `m × n` real interval matrix enclosing real matrices entrywise. -/
@[ext]
structure IntervalMatrix (m n : ℕ) where
  /-- Interval entries `(i, j)` of the matrix. -/
  entry : Fin m → Fin n → RealInterval

namespace IntervalMatrix

/-- Default zero `IntervalMatrix m n`. -/
instance {m n : ℕ} : Inhabited (IntervalMatrix m n) := ⟨⟨fun _ _ ↦ 0⟩⟩

/-- Membership predicate: `A ∈ M` if `A i j ∈ M.entry i j` for all `(i, j)`. -/
def mem {m n : ℕ} (M : IntervalMatrix m n) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (M.entry i j).mem (A i j)

/-- Definitional characterization of `IntervalMatrix.mem`. -/
theorem mem_def {m n : ℕ} (M : IntervalMatrix m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    M.mem A ↔ ∀ (i : Fin m) (j : Fin n), (M.entry i j).mem (A i j) := by rfl

@[simp, grind =] theorem mem_mk {m n : ℕ} (f : Fin m → Fin n → RealInterval)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (IntervalMatrix.mk f).mem A ↔ ∀ (i : Fin m) (j : Fin n), (f i j).mem (A i j) := by rfl

/-- Underlying set `{A | M.mem A}` of real matrices enclosed by `M`. -/
def toSet {m n : ℕ} (M : IntervalMatrix m n) : Set (Matrix (Fin m) (Fin n) ℝ) := {A | M.mem A}

/-- Definitional expansion of `IntervalMatrix.toSet`. -/
theorem toSet_def {m n : ℕ} (M : IntervalMatrix m n) : M.toSet = {A | M.mem A} := by rfl

@[simp, grind =] theorem mem_toSet {m n : ℕ} {M : IntervalMatrix m n}
    {A : Matrix (Fin m) (Fin n) ℝ} : A ∈ M.toSet ↔ M.mem A := by rfl

/-- Every interval matrix encloses at least one real matrix. -/
theorem nonempty_toSet {m n : ℕ} (M : IntervalMatrix m n) : M.toSet.Nonempty :=
  ⟨Matrix.of fun i j ↦ (M.entry i j).lo, fun i j ↦ (M.entry i j).mem_lo⟩

/-- Entrywise containment `M ⊆ N` of interval matrices. -/
def Subset {m n : ℕ} (M N : IntervalMatrix m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n), M.entry i j ⊆ N.entry i j

/-- Subset notation `M ⊆ N` on `IntervalMatrix m n`. -/
instance {m n : ℕ} : HasSubset (IntervalMatrix m n) := ⟨IntervalMatrix.Subset⟩

/-- Definitional characterization of `IntervalMatrix.Subset`. -/
theorem subset_def {m n : ℕ} (M N : IntervalMatrix m n) :
    M.Subset N ↔ ∀ (i : Fin m) (j : Fin n), M.entry i j ⊆ N.entry i j := by rfl

/-- Characterization of `IntervalMatrix` containment. -/
@[grind =] theorem subset_iff {m n : ℕ} (M N : IntervalMatrix m n) :
    M ⊆ N ↔ ∀ (i : Fin m) (j : Fin n), M.entry i j ⊆ N.entry i j := by rfl

/-- Membership is monotone under interval-matrix containment. -/
theorem mem_of_subset {m n : ℕ} {M N : IntervalMatrix m n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hMN : M ⊆ N) (hA : M.mem A) : N.mem A :=
  fun i j ↦ RealInterval.mem_of_subset (hMN i j) (hA i j)

/-- Degenerate point interval matrix enclosing a single real matrix `A`. -/
def point {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : IntervalMatrix m n :=
  ⟨fun i j ↦ RealInterval.singleton (A i j)⟩

/-- Definitional expansion of `IntervalMatrix.point`. -/
theorem point_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    point A = ⟨fun i j ↦ RealInterval.singleton (A i j)⟩ := by rfl

@[simp, grind =] theorem point_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : (point A).entry i j = RealInterval.singleton (A i j) := by rfl

@[simp, grind =] theorem mem_point {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (point A).mem B ↔ B = A := by
  simp only [mem_def, point_entry, RealInterval.mem_singleton]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ congrFun (congrFun h i) j⟩

/-- Row-mixing property: combining row `i` from a possibly distinct matrix `A i ∈ M` produces a
matrix still enclosed by `M`. -/
theorem rowMix {m n : ℕ} {M : IntervalMatrix m n}
    {A : Fin m → Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i, M.mem (A i)) :
    M.mem (Matrix.of fun i j ↦ A i i j) := fun i j ↦ hA i i j

/-- Interval matrix-box multiplication `(M * I)_i = ∑ j, M_{ij} * I_j`. -/
def mulVecBox {m n : ℕ} (M : IntervalMatrix m n) (I : IntervalBox n) : IntervalBox m :=
  ⟨fun i ↦ ∑ j : Fin n, M.entry i j * I.coord j⟩

/-- Definitional expansion of `IntervalMatrix.mulVecBox`. -/
theorem mulVecBox_def {m n : ℕ} (M : IntervalMatrix m n) (I : IntervalBox n) :
    M.mulVecBox I = ⟨fun i ↦ ∑ j : Fin n, M.entry i j * I.coord j⟩ := by rfl

@[simp, grind =] theorem mulVecBox_coord {m n : ℕ} (M : IntervalMatrix m n) (I : IntervalBox n)
    (i : Fin m) : (M.mulVecBox I).coord i = ∑ j : Fin n, M.entry i j * I.coord j := by rfl

/-- Soundness of interval matrix-box multiplication:
`A ∈ M → x ∈ I → A *ᵥ x ∈ M.mulVecBox I`. -/
@[simp] theorem mem_mulVecBox {m n : ℕ} {M : IntervalMatrix m n} {I : IntervalBox n}
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} (hA : M.mem A) (hx : I.mem x) :
    (M.mulVecBox I).mem (A *ᵥ x) := by
  intro i; rw [mulVecBox_coord, Matrix.mulVec, dotProduct]
  exact RealInterval.mem_sum Finset.univ fun j _ ↦ RealInterval.mem_mul (hA i j) (hx j)

/-- Monotonicity of `mulVecBox` under containment of matrices and boxes. -/
theorem mulVecBox_subset_mulVecBox {m n : ℕ} {M N : IntervalMatrix m n} {I J : IntervalBox n}
    (hMN : M ⊆ N) (hIJ : I ⊆ J) : M.mulVecBox I ⊆ N.mulVecBox J := by
  intro i
  rw [mulVecBox_coord, mulVecBox_coord, RealInterval.subset_iff, RealInterval.sum_lo,
    RealInterval.sum_lo, RealInterval.sum_hi, RealInterval.sum_hi]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (RealInterval.mul_subset_mul (hMN i j) (hIJ j)).1,
    Finset.sum_le_sum fun j _ ↦ (RealInterval.mul_subset_mul (hMN i j) (hIJ j)).2⟩

/-- Point-matrix action agrees with `IntervalBox.matMulBox`. -/
@[simp, grind =] theorem point_mulVecBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : IntervalBox n) : (point A).mulVecBox I = IntervalBox.matMulBox A I := by
  ext i <;> simp

/-- Left multiplication of an interval matrix `M` by a real matrix `Y`:
`(leftMul Y M)_{ik} = ∑ j, Y_{ij} • M_{jk}`. -/
def leftMul {p m n : ℕ} (Y : Matrix (Fin p) (Fin m) ℝ) (M : IntervalMatrix m n) :
    IntervalMatrix p n := ⟨fun i k ↦ ∑ j : Fin m, Y i j • M.entry j k⟩

/-- Definitional expansion of `IntervalMatrix.leftMul`. -/
theorem leftMul_def {p m n : ℕ} (Y : Matrix (Fin p) (Fin m) ℝ) (M : IntervalMatrix m n) :
    leftMul Y M = ⟨fun i k ↦ ∑ j : Fin m, Y i j • M.entry j k⟩ := by rfl

@[simp, grind =] theorem leftMul_entry {p m n : ℕ} (Y : Matrix (Fin p) (Fin m) ℝ)
    (M : IntervalMatrix m n) (i : Fin p) (k : Fin n) :
    (leftMul Y M).entry i k = ∑ j : Fin m, Y i j • M.entry j k := by rfl

/-- Soundness of left real-matrix multiplication: `A ∈ M → Y * A ∈ leftMul Y M`. -/
@[simp] theorem mem_leftMul {p m n : ℕ} (Y : Matrix (Fin p) (Fin m) ℝ) {M : IntervalMatrix m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : M.mem A) : (leftMul Y M).mem (Y * A) := by
  intro i k; rw [leftMul_entry, Matrix.mul_apply]
  exact RealInterval.mem_sum Finset.univ fun j _ ↦ RealInterval.mem_smul (hA j k)

/-- Monotonicity of `leftMul` under interval-matrix containment. -/
theorem leftMul_subset_leftMul {p m n : ℕ} (Y : Matrix (Fin p) (Fin m) ℝ)
    {M N : IntervalMatrix m n} (hMN : M ⊆ N) : leftMul Y M ⊆ leftMul Y N := by
  intro i k
  rw [leftMul_entry, leftMul_entry, RealInterval.subset_iff, RealInterval.sum_lo,
    RealInterval.sum_lo, RealInterval.sum_hi, RealInterval.sum_hi]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (RealInterval.smul_subset_smul (Y i j) (hMN j k)).1,
    Finset.sum_le_sum fun j _ ↦ (RealInterval.smul_subset_smul (Y i j) (hMN j k)).2⟩

/-- Interval enclosure `1 - Y * M` of `1 - Y * A` for `A ∈ M`. -/
def idSubLeftMul {m n : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ) (M : IntervalMatrix m n) :
    IntervalMatrix n n :=
  ⟨fun i k ↦ RealInterval.singleton (if i = k then 1 else 0) - (leftMul Y M).entry i k⟩

/-- Definitional expansion of `IntervalMatrix.idSubLeftMul`. -/
theorem idSubLeftMul_def {m n : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ) (M : IntervalMatrix m n) :
    idSubLeftMul Y M =
      ⟨fun i k ↦ RealInterval.singleton (if i = k then 1 else 0) - (leftMul Y M).entry i k⟩ := by
  rfl

@[simp, grind =] theorem idSubLeftMul_entry {m n : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ)
    (M : IntervalMatrix m n) (i k : Fin n) :
    (idSubLeftMul Y M).entry i k =
      RealInterval.singleton (if i = k then 1 else 0) - (leftMul Y M).entry i k := by rfl

/-- Soundness of `idSubLeftMul`: `A ∈ M → 1 - Y * A ∈ idSubLeftMul Y M`. -/
@[simp] theorem mem_idSubLeftMul {m n : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ)
    {M : IntervalMatrix m n} {A : Matrix (Fin m) (Fin n) ℝ} (hA : M.mem A) :
    (idSubLeftMul Y M).mem (1 - Y * A) := by
  intro i k; rw [idSubLeftMul_entry, Matrix.sub_apply, Matrix.one_apply]
  exact RealInterval.mem_sub (by simp) (mem_leftMul Y hA i k)

/-- Monotonicity of `idSubLeftMul` under interval-matrix containment. -/
theorem idSubLeftMul_subset_idSubLeftMul {m n : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ)
    {M N : IntervalMatrix m n} (hMN : M ⊆ N) : idSubLeftMul Y M ⊆ idSubLeftMul Y N :=
  fun i k ↦ RealInterval.sub_subset_sub (RealInterval.subset_refl _)
    (leftMul_subset_leftMul Y hMN i k)

/-- Interval matrix infinity norm: `max_i ∑_j max(|M_{ij}.lo|, |M_{ij}.hi|)`
(defined as `0` when `m = 0`). -/
def infNorm {m n : ℕ} (M : IntervalMatrix m n) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun i : Fin m ↦ ∑ j : Fin n, (M.entry i j).absMax
  else 0

/-- Definitional expansion of `IntervalMatrix.infNorm`. -/
theorem infNorm_def {m n : ℕ} (M : IntervalMatrix m n) :
    M.infNorm =
      if hm : 0 < m then
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          fun i : Fin m ↦ ∑ j : Fin n, (M.entry i j).absMax
      else 0 := by rfl

/-- Explicit `Finset.sup'` formula for `infNorm` when `0 < m`. -/
theorem infNorm_eq_sup' {m n : ℕ} (M : IntervalMatrix m n) (hm : 0 < m) :
    M.infNorm =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun i : Fin m ↦ ∑ j : Fin n, (M.entry i j).absMax :=
  dite_eq_left hm

@[simp, grind =] theorem infNorm_zero_rows {n : ℕ} (M : IntervalMatrix 0 n) : M.infNorm = 0 :=
  dite_eq_right (Nat.lt_irrefl 0)

@[simp, grind =] theorem infNorm_zero_cols {m : ℕ} (M : IntervalMatrix m 0) : M.infNorm = 0 := by
  rw [infNorm_def]; split_ifs with hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun (_ : Fin m) ↦ (0 : ℝ)) (Finset.mem_univ ⟨0, hm⟩))
  · rfl

/-- Every row absolute sum `∑ j, (M.entry i j).absMax` is bounded by `M.infNorm`. -/
theorem rowSum_le_infNorm {m n : ℕ} (M : IntervalMatrix m n) (i : Fin m) :
    ∑ j : Fin n, (M.entry i j).absMax ≤ M.infNorm := by
  rw [M.infNorm_eq_sup' i.pos]
  exact Finset.le_sup' (fun k : Fin m ↦ ∑ j : Fin n, (M.entry k j).absMax) (Finset.mem_univ i)

/-- The interval matrix infinity norm is nonnegative. -/
theorem infNorm_nonneg {m n : ℕ} (M : IntervalMatrix m n) : 0 ≤ M.infNorm := by
  by_cases hm : 0 < m
  · exact le_trans (Finset.sum_nonneg fun j _ ↦ (M.entry ⟨0, hm⟩ j).absMax_nonneg)
      (M.rowSum_le_infNorm ⟨0, hm⟩)
  · simp [infNorm_def, hm]

/-- Characterization of `M.infNorm ≤ r` for `0 ≤ r`. -/
theorem infNorm_le_iff {m n : ℕ} {M : IntervalMatrix m n} {r : ℝ} (hr : 0 ≤ r) :
    M.infNorm ≤ r ↔ ∀ i : Fin m, ∑ j : Fin n, (M.entry i j).absMax ≤ r := by
  rw [infNorm_def]; split_ifs with hm
  · exact ⟨fun h i ↦ le_trans
        (Finset.le_sup' (fun k : Fin m ↦ ∑ j : Fin n, (M.entry k j).absMax) (Finset.mem_univ i)) h,
      fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩
  · exact iff_of_true hr fun i ↦ (hm i.pos).elim

/-- When `0 < m`, some row index attains `M.infNorm`. -/
theorem exists_row_sum_eq_infNorm {m n : ℕ} (M : IntervalMatrix m n) (hm : 0 < m) :
    ∃ i : Fin m, ∑ j : Fin n, (M.entry i j).absMax = M.infNorm := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun i : Fin m ↦ ∑ j : Fin n, (M.entry i j).absMax)
  exact ⟨i, by rw [M.infNorm_eq_sup' hm, hi]⟩

/-- Monotonicity of `infNorm` under interval-matrix containment. -/
theorem infNorm_mono {m n : ℕ} {M N : IntervalMatrix m n} (hMN : M ⊆ N) :
    M.infNorm ≤ N.infNorm :=
  (infNorm_le_iff N.infNorm_nonneg).mpr fun i ↦
    le_trans (Finset.sum_le_sum fun j _ ↦ RealInterval.absMax_le_of_subset (hMN i j))
      (N.rowSum_le_infNorm i)

/-- Infinity-norm operator bound: for every `A ∈ M` and `x ∈ ℝⁿ`,
`‖A *ᵥ x‖ ≤ M.infNorm * ‖x‖` (with the default sup norm on `Fin _ → ℝ`). -/
theorem norm_mulVec_le_infNorm {m n : ℕ} {M : IntervalMatrix m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : M.mem A) (x : Fin n → ℝ) :
    ‖A *ᵥ x‖ ≤ M.infNorm * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.infNorm_nonneg (norm_nonneg x))]
  intro i; rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin n, A i j * x j|
      ≤ ∑ j : Fin n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A i j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin n, (M.entry i j).absMax * ‖x‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (RealInterval.abs_le_absMax (hA i j))
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) (abs_nonneg _)
          (M.entry i j).absMax_nonneg
    _ = (∑ j : Fin n, (M.entry i j).absMax) * ‖x‖ := by rw [← Finset.sum_mul]
    _ ≤ M.infNorm * ‖x‖ := mul_le_mul_of_nonneg_right (M.rowSum_le_infNorm i) (norm_nonneg x)

/-- Sharpness of `infNorm`: when `0 < m` and `0 < n`, there exist `A ∈ M.toSet` and a unit
vector `x` with `‖x‖ = 1` attaining `‖A *ᵥ x‖ = M.infNorm`. -/
theorem exists_mem_norm_mulVec_eq_infNorm {m n : ℕ} (M : IntervalMatrix m n)
    (hm : 0 < m) (hn : 0 < n) :
    ∃ A ∈ M.toSet, ∃ x : Fin n → ℝ, ‖x‖ = 1 ∧ ‖A *ᵥ x‖ = M.infNorm := by
  obtain ⟨i₀, hi₀⟩ := M.exists_row_sum_eq_infNorm hm
  let a : Fin m → Fin n → ℝ := fun i j ↦
    if |(M.entry i j).lo| ≤ |(M.entry i j).hi| then (M.entry i j).hi else (M.entry i j).lo
  have ha_mem : ∀ i j, (M.entry i j).mem (a i j) := fun i j ↦ by
    dsimp [a]; split_ifs
    · exact (M.entry i j).mem_hi
    · exact (M.entry i j).mem_lo
  have ha_abs : ∀ i j, |a i j| = (M.entry i j).absMax := fun i j ↦ by
    dsimp [a]; rw [RealInterval.absMax_def]; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of a
  let x : Fin n → ℝ := fun j ↦ if 0 ≤ a i₀ j then 1 else -1
  have hx_norm : ‖x‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; dsimp [x]; split_ifs <;> norm_num
    · have hj₀ : ‖x ⟨0, hn⟩‖ = 1 := by dsimp [x]; split_ifs <;> norm_num
      exact hj₀.symm.trans_le (norm_le_pi_norm x ⟨0, hn⟩)
  refine ⟨A, mem_toSet.mpr ha_mem, x, hx_norm, le_antisymm ?_ ?_⟩
  · calc ‖A *ᵥ x‖ ≤ M.infNorm * ‖x‖ := norm_mulVec_le_infNorm (A := A) ha_mem x
      _ = M.infNorm := by rw [hx_norm, mul_one]
  · have hrow : (A *ᵥ x) i₀ = M.infNorm := by
      rw [Matrix.mulVec, dotProduct, ← hi₀]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [A, x]; split_ifs with h
      · rw [mul_one, ← ha_abs i₀ j, abs_of_nonneg h]
      · rw [mul_neg_one, ← ha_abs i₀ j, abs_of_neg (lt_of_not_ge h)]
    calc M.infNorm = |M.infNorm| := (abs_of_nonneg M.infNorm_nonneg).symm
      _ = ‖(A *ᵥ x) i₀‖ := by rw [hrow, Real.norm_eq_abs]
      _ ≤ ‖A *ᵥ x‖ := norm_le_pi_norm (A *ᵥ x) i₀

/-- `M.infNorm` is the maximum of `‖A *ᵥ x‖ / ‖x‖` over all `A ∈ M.toSet` and `x ≠ 0`
when `0 < m` and `0 < n`. -/
theorem isGreatest_infNorm {m n : ℕ} (M : IntervalMatrix m n) (hm : 0 < m) (hn : 0 < n) :
    IsGreatest {r : ℝ | ∃ A ∈ M.toSet, ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = ‖A *ᵥ x‖ / ‖x‖}
      M.infNorm := by
  constructor
  · obtain ⟨A, hA, x, hx1, hAx⟩ := M.exists_mem_norm_mulVec_eq_infNorm hm hn
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx1; norm_num at hx1
    exact ⟨A, hA, x, hx0, by rw [hAx, hx1, div_one]⟩
  · rintro r ⟨A, hA, x, hx0, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr (norm_mulVec_le_infNorm (mem_toSet.mp hA) x)

/-- Exact supremum-norm equality `M.infNorm = sSup_{A ∈ M, x ≠ 0} ‖A *ᵥ x‖ / ‖x‖`
when `0 < m` and `0 < n`. -/
theorem sSup_norm_div_eq_infNorm {m n : ℕ} (M : IntervalMatrix m n) (hm : 0 < m) (hn : 0 < n) :
    sSup {r : ℝ | ∃ A ∈ M.toSet, ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = ‖A *ᵥ x‖ / ‖x‖} = M.infNorm :=
  (M.isGreatest_infNorm hm hn).csSup_eq

end IntervalMatrix

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Every `RealInterval` excludes some real number. -/
theorem RealInterval.exists_not_mem (I : RealInterval) : ∃ x : ℝ, ¬ I.mem x :=
  ⟨I.hi + 1, fun h ↦ by linarith [h.2]⟩

/-- Interval subtraction exhibits the dependency effect: `I - I` need not be `0`. -/
theorem RealInterval.exists_sub_self_ne_zero :
    ∃ I : RealInterval, I - I ≠ 0 ∧ (I - I).mem 1 := by
  refine ⟨⟨0, 1, by norm_num⟩, ?_, by norm_num [RealInterval.mem_def]⟩
  intro h; have hhi := congrArg RealInterval.hi h; norm_num at hhi

/-- Positive and negative witnesses for `RealInterval.Subset` and `RealInterval.mul`. -/
private theorem RealInterval.exists_subset_and_mul_witnesses :
    (∃ I J : RealInterval, I ⊆ J ∧ ¬ J ⊆ I) ∧
      (∃ I J : RealInterval, (I * J).lo = -6 ∧ (I * J).hi = 3) :=
  ⟨⟨⟨1, 2, by norm_num⟩, ⟨0, 3, by norm_num⟩, by norm_num, by norm_num⟩,
    ⟨⟨-1, 2, by norm_num⟩, ⟨-3, 1, by norm_num⟩, by norm_num⟩⟩

/-- Every `IntervalBox n` of positive dimension `0 < n` excludes some vector. -/
theorem IntervalBox.exists_not_mem {n : ℕ} (hn : 0 < n) (I : IntervalBox n) :
    ∃ x : Fin n → ℝ, ¬ I.mem x :=
  ⟨fun _ ↦ (I.coord ⟨0, hn⟩).hi + 1, fun h ↦ by linarith [(h ⟨0, hn⟩).2]⟩

/-- Positive and negative membership witnesses for `IntervalBox.matMulBox`. -/
private theorem IntervalBox.exists_matMulBox_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (I : IntervalBox 2) (y z : Fin 2 → ℝ),
      (IntervalBox.matMulBox A I).mem y ∧ ¬ (IntervalBox.matMulBox A I).mem z := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![0, 3]]
  let I : IntervalBox 2 := ⟨![⟨0, 1, by norm_num⟩, ⟨1, 2, by norm_num⟩]⟩
  let x : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  have hx : I.mem x := fun i ↦ by fin_cases i <;> norm_num [I, x, RealInterval.mem_def]
  refine ⟨A, I, A *ᵥ x, ![1, 1], IntervalBox.mem_matMulBox A hx, fun h ↦ ?_⟩
  have h1 := h 1
  simp only [IntervalBox.matMulBox_coord, Fin.sum_univ_two, A, I] at h1
  norm_num [RealInterval.mem_def] at h1

/-- Concrete `2 × 2` interval-matrix witness exhibiting `infNorm = 4`, exact norm attainment,
row mixing, and negative membership. -/
private theorem IntervalMatrix.exists_infNorm_and_rowMix_witness :
    ∃ (M : IntervalMatrix 2 2) (A₀ A₁ B_mix B_out : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      M.infNorm = 4 ∧ M.mem A₀ ∧ M.mem A₁ ∧ M.mem B_mix ∧ B_mix ≠ A₀ ∧ B_mix ≠ A₁ ∧
        ¬ M.mem B_out ∧ ‖x‖ = 1 ∧ ‖A₀ *ᵥ x‖ = M.infNorm := by
  let M : IntervalMatrix 2 2 :=
    ⟨![![⟨-1, 2, by norm_num⟩, ⟨0, 1, by norm_num⟩],
       ![⟨-3, 1, by norm_num⟩, ⟨-1, 1, by norm_num⟩]]⟩
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![-3, 1]]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![1, -1]]
  let B_mix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ ![A₀, A₁] i i j
  let B_out : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 0]]
  let x : Fin 2 → ℝ := ![-1, 1]
  have hM : M.infNorm = 4 := by
    apply le_antisymm
    · refine (IntervalMatrix.infNorm_le_iff (by norm_num)).mpr fun i ↦ ?_
      fin_cases i <;> norm_num [Fin.sum_univ_two, RealInterval.absMax_def, M]
    · have hrow1 : (4 : ℝ) = ∑ j : Fin 2, (M.entry 1 j).absMax := by
        norm_num [Fin.sum_univ_two, RealInterval.absMax_def, M]
      exact hrow1.trans_le (M.rowSum_le_infNorm 1)
  have hA₀ : M.mem A₀ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M, A₀, RealInterval.mem_def]
  have hA₁ : M.mem A₁ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M, A₁, RealInterval.mem_def]
  have hBmix : M.mem B_mix := M.rowMix (A := ![A₀, A₁]) fun i ↦ by fin_cases i <;> assumption
  have hne₀ : B_mix ≠ A₀ := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0; norm_num [B_mix, A₀, A₁] at h10
  have hne₁ : B_mix ≠ A₁ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [B_mix, A₀, A₁] at h00
  have hBout : ¬ M.mem B_out := fun h ↦ by
    have h00 := h 0 0; norm_num [M, B_out, RealInterval.mem_def] at h00
  have hx : ‖x‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> norm_num [x]
    · exact le_trans (by norm_num [x]) (norm_le_pi_norm x 0)
  have hAx : ‖A₀ *ᵥ x‖ = M.infNorm := by
    rw [hM]; apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i <;> norm_num [A₀, x, Matrix.mulVec, dotProduct]
    · have h1 : ‖(A₀ *ᵥ x) 1‖ = 4 := by norm_num [A₀, x, Matrix.mulVec, dotProduct]
      exact h1.symm.trans_le (norm_le_pi_norm (A₀ *ᵥ x) 1)
  exact ⟨M, A₀, A₁, B_mix, B_out, x, hM, hA₀, hA₁, hBmix, hne₀, hne₁, hBout, hx, hAx⟩

/-- Concrete contraction and non-contraction witnesses for `IntervalMatrix.idSubLeftMul`. -/
private theorem IntervalMatrix.exists_idSubLeftMul_witnesses :
    (∃ (Y : Matrix (Fin 1) (Fin 1) ℝ) (J : IntervalMatrix 1 1),
      (IntervalMatrix.idSubLeftMul Y J).infNorm = 1 / 3 ∧
        (IntervalMatrix.idSubLeftMul Y J).infNorm < 1) ∧
      (∃ (Y : Matrix (Fin 1) (Fin 1) ℝ) (J : IntervalMatrix 1 1),
        (IntervalMatrix.idSubLeftMul Y J).infNorm = 5 ∧
          1 ≤ (IntervalMatrix.idSubLeftMul Y J).infNorm) := by
  let Y₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 3]]
  let J₁ : IntervalMatrix 1 1 := ⟨![![⟨2, 4, by norm_num⟩]]⟩
  let Y₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let J₂ : IntervalMatrix 1 1 := ⟨![![⟨-4, 4, by norm_num⟩]]⟩
  have hn₁ : (IntervalMatrix.idSubLeftMul Y₁ J₁).infNorm = 1 / 3 := by
    apply le_antisymm
    · refine (IntervalMatrix.infNorm_le_iff (by norm_num)).mpr fun i ↦ ?_
      fin_cases i
      norm_num [Fin.sum_univ_one, IntervalMatrix.idSubLeftMul_entry, IntervalMatrix.leftMul_entry,
        RealInterval.absMax_def, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg,
        Y₁, J₁]
    · have h0 : (1 / 3 : ℝ) =
          ∑ j : Fin 1, ((IntervalMatrix.idSubLeftMul Y₁ J₁).entry 0 j).absMax := by
        norm_num [Fin.sum_univ_one, IntervalMatrix.idSubLeftMul_entry, IntervalMatrix.leftMul_entry,
          RealInterval.absMax_def, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg,
          Y₁, J₁]
      exact h0.trans_le ((IntervalMatrix.idSubLeftMul Y₁ J₁).rowSum_le_infNorm 0)
  have hn₂ : (IntervalMatrix.idSubLeftMul Y₂ J₂).infNorm = 5 := by
    apply le_antisymm
    · refine (IntervalMatrix.infNorm_le_iff (by norm_num)).mpr fun i ↦ ?_
      fin_cases i
      norm_num [Fin.sum_univ_one, IntervalMatrix.idSubLeftMul_entry, IntervalMatrix.leftMul_entry,
        RealInterval.absMax_def, Y₂, J₂]
    · have h0 : (5 : ℝ) =
          ∑ j : Fin 1, ((IntervalMatrix.idSubLeftMul Y₂ J₂).entry 0 j).absMax := by
        norm_num [Fin.sum_univ_one, IntervalMatrix.idSubLeftMul_entry, IntervalMatrix.leftMul_entry,
          RealInterval.absMax_def, Y₂, J₂]
      exact h0.trans_le ((IntervalMatrix.idSubLeftMul Y₂ J₂).rowSum_le_infNorm 0)
  exact ⟨⟨Y₁, J₁, hn₁, by linarith⟩, ⟨Y₂, J₂, hn₂, by linarith⟩⟩

end Witnesses

end PaperLib.IntervalEnclosure
