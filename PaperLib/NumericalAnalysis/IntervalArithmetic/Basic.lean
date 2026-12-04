module

public import PaperLib.Data.Rat.Interval
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Interval Arithmetic, Rational Bridges, Norms, and Radii

This module develops scalar interval arithmetic on Mathlib's `NonemptyInterval α` over linearly
ordered rings and fields (specializing to `ℚ` and `ℝ`), extending `PaperLib.Data.Rat.Interval`:

1. **Rational bridges and exact interval operations**: embeddings `ofRatInterval`,
   `ofRatIntervalReal`, and `castReal` from `RatInterval` and `NonemptyInterval ℚ` into
   `NonemptyInterval ℝ`; scalar multiplication `smul`, exact four-corner interval multiplication
   `mul`, powers `pow`, and finite `Finset` products `finProd`; exact set-image identities
   (`coe_add_eq_image2`, `coe_neg_eq_image`, `coe_sub_eq_image2`, `coe_smul_eq_image`,
   `coe_mul_eq_image2`) over any linearly ordered field; and inclusion isotonicity
   (`add_mono`, `neg_mono`, `sub_mono`, `smul_mono`, `mul_mono`, `pow_mono`, `finProd_mono`).
2. **Interval magnitude norms, midpoints, radii, and width bounds**: `intervalNorm`, `midpoint`,
   `radius`, `centeredInterval`, exact centered-ball containment characterizations
   (`intervalNorm_le_iff`, `intervalNorm_lt_iff`, `le_centeredInterval_zero_iff`), and interval
   width propagation bounds (`length_smul`, `length_mul_le`, `length_pow_le`,
   `length_finProd_le`).
3. **Non-vacuity and separation witnesses**: rational multiplication computation, the quadratic
   interval dependency gap on `[-1, 1]`, and separation between closed ball containment and strict
   norm inequality.

## Main declarations

- `IntervalArithmetic.ofRatInterval`, `IntervalArithmetic.ofRatIntervalReal`,
  `IntervalArithmetic.castReal`, `IntervalArithmetic.mem_ofRatIntervalReal_iff`,
  `IntervalArithmetic.coe_add_eq_image2`, `IntervalArithmetic.coe_neg_eq_image`,
  `IntervalArithmetic.coe_sub_eq_image2`, `IntervalArithmetic.add_mono`,
  `IntervalArithmetic.neg_mono`, `IntervalArithmetic.sub_mono`,
  `IntervalArithmetic.sum_mem_sum`, `IntervalArithmetic.sum_mono`.
- `IntervalArithmetic.smul`, `IntervalArithmetic.mul`, `IntervalArithmetic.pow`,
  `IntervalArithmetic.finProd`, `IntervalArithmetic.coe_smul_eq_image`,
  `IntervalArithmetic.coe_mul_eq_image2`.
- `IntervalArithmetic.intervalNorm`, `IntervalArithmetic.midpoint`, `IntervalArithmetic.radius`,
  `IntervalArithmetic.centeredInterval`, `IntervalArithmetic.mem_centeredInterval_iff`,
  `IntervalArithmetic.intervalNorm_le_iff`, `IntervalArithmetic.intervalNorm_lt_iff`,
  `IntervalArithmetic.le_centeredInterval_zero_iff`, `IntervalArithmetic.length_smul`,
  `IntervalArithmetic.length_mul_le`, `IntervalArithmetic.length_pow_le`,
  `IntervalArithmetic.length_finProd_le`.
- `IntervalArithmetic.intervalMul_witness_rat`, `IntervalArithmetic.intervalMul_dependency_gap`,
  `IntervalArithmetic.noncentered_norm_vs_strict_witness`.
-/

@[expose] public section

namespace IntervalArithmetic

open scoped BigOperators Pointwise

section PrivateHelpers

private lemma fst_mem_self {α : Type*} [Preorder α] {I : NonemptyInterval α} : I.fst ∈ I :=
  Set.left_mem_Icc.mpr I.fst_le_snd

private lemma snd_mem_self {α : Type*} [Preorder α] {I : NonemptyInterval α} : I.snd ∈ I :=
  Set.right_mem_Icc.mpr I.fst_le_snd

private lemma smul_mem_endpoints {α : Type*}
    [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
    {c a b x : α} (hx : a ≤ x ∧ x ≤ b) :
    min (c * a) (c * b) ≤ c * x ∧ c * x ≤ max (c * a) (c * b) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hx.1 hc),
      le_trans (mul_le_mul_of_nonneg_left hx.2 hc) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hx.2 hc),
      le_trans (mul_le_mul_of_nonpos_left hx.1 hc) (le_max_left _ _)⟩

private lemma mul_mem_corners_ring {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b c d x y : α} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have ha := smul_mem_endpoints (c := a) hy
  have hb := smul_mem_endpoints (c := b) hy
  rcases le_total 0 y with hy0 | hy0
  · exact ⟨le_trans (min_le_min ha.1 hb.1) (le_trans (min_le_left _ _)
        (mul_le_mul_of_nonneg_right hx.1 hy0)),
      le_trans (le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _))
        (max_le_max ha.2 hb.2)⟩
  · exact ⟨le_trans (min_le_min ha.1 hb.1) (le_trans (min_le_right _ _)
        (mul_le_mul_of_nonpos_right hx.2 hy0)),
      le_trans (le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _))
        (max_le_max ha.2 hb.2)⟩

private lemma image_const_mul_Icc_field {α : Type*}
    [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (c : α) {a b : α} (hab : a ≤ b) :
    (fun t : α ↦ c * t) '' Set.Icc a b =
      Set.Icc (min (c * a) (c * b)) (max (c * a) (c * b)) := by
  ext z
  constructor
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
    exact smul_mem_endpoints ⟨hta, htb⟩
  · rintro ⟨hz1, hz2⟩
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hle : c * b ≤ c * a := mul_le_mul_of_nonpos_left hab hc.le
      rw [min_eq_right hle] at hz1
      rw [max_eq_left hle] at hz2
      rw [mul_comm c b] at hz1
      rw [mul_comm c a] at hz2
      refine ⟨z / c, ⟨(le_div_iff_of_neg hc).mpr hz2, (div_le_iff_of_neg hc).mpr hz1⟩,
        mul_div_cancel₀ z hc.ne⟩
    · simp only [zero_mul, min_self, max_self] at hz1 hz2
      exact ⟨a, ⟨le_rfl, hab⟩, by linarith⟩
    · have hle : c * a ≤ c * b := mul_le_mul_of_nonneg_left hab hc.le
      rw [min_eq_left hle] at hz1
      rw [max_eq_right hle] at hz2
      rw [mul_comm c a] at hz1
      rw [mul_comm c b] at hz2
      refine ⟨z / c, ⟨(le_div_iff₀ hc).mpr hz1, (div_le_iff₀ hc).mpr hz2⟩,
        mul_div_cancel₀ z hc.ne'⟩

end PrivateHelpers

/-! ### 1. Exact Interval Arithmetic and Rational Bridges -/

section Bridges

/-- View a computable `RatInterval` as a Mathlib `NonemptyInterval ℚ`. -/
def ofRatInterval (q : RatInterval) : NonemptyInterval ℚ :=
  ⟨⟨q.lo, q.hi⟩, q.le⟩

lemma ofRatInterval_def (q : RatInterval) : ofRatInterval q = ⟨⟨q.lo, q.hi⟩, q.le⟩ := rfl

@[simp, grind =]
lemma ofRatInterval_fst (q : RatInterval) : (ofRatInterval q).fst = q.lo := rfl

@[simp, grind =]
lemma ofRatInterval_snd (q : RatInterval) : (ofRatInterval q).snd = q.hi := rfl

/-- Embed a `RatInterval` into `NonemptyInterval ℝ`. -/
def ofRatIntervalReal (q : RatInterval) : NonemptyInterval ℝ :=
  ⟨⟨(q.lo : ℝ), (q.hi : ℝ)⟩, Rat.cast_le.mpr q.le⟩

lemma ofRatIntervalReal_def (q : RatInterval) :
    ofRatIntervalReal q = ⟨⟨(q.lo : ℝ), (q.hi : ℝ)⟩, Rat.cast_le.mpr q.le⟩ := rfl

@[simp, grind =]
lemma ofRatIntervalReal_fst (q : RatInterval) : (ofRatIntervalReal q).fst = (q.lo : ℝ) := rfl

@[simp, grind =]
lemma ofRatIntervalReal_snd (q : RatInterval) : (ofRatIntervalReal q).snd = (q.hi : ℝ) := rfl

/-- Real membership in `ofRatIntervalReal q` coincides with `RatInterval.mem`. -/
@[simp, grind =]
theorem mem_ofRatIntervalReal_iff (q : RatInterval) (x : ℝ) :
    x ∈ ofRatIntervalReal q ↔ q.mem x := by
  simp only [NonemptyInterval.mem_def, ofRatIntervalReal_fst, ofRatIntervalReal_snd,
    RatInterval.mem_def]

/-- Embed a rational `NonemptyInterval ℚ` into `NonemptyInterval ℝ`. -/
def castReal (I : NonemptyInterval ℚ) : NonemptyInterval ℝ :=
  ⟨⟨(I.fst : ℝ), (I.snd : ℝ)⟩, Rat.cast_le.mpr I.fst_le_snd⟩

lemma castReal_def (I : NonemptyInterval ℚ) :
    castReal I = ⟨⟨(I.fst : ℝ), (I.snd : ℝ)⟩, Rat.cast_le.mpr I.fst_le_snd⟩ := rfl

@[simp, grind =]
lemma castReal_fst (I : NonemptyInterval ℚ) : (castReal I).fst = (I.fst : ℝ) := rfl

@[simp, grind =]
lemma castReal_snd (I : NonemptyInterval ℚ) : (castReal I).snd = (I.snd : ℝ) := rfl

@[simp, grind =]
lemma mem_castReal_iff {I : NonemptyInterval ℚ} {q : ℚ} :
    (q : ℝ) ∈ castReal I ↔ q ∈ I := by
  simp only [NonemptyInterval.mem_def, castReal_fst, castReal_snd, Rat.cast_le]

@[simp, grind =]
lemma castReal_pure (q : ℚ) :
    castReal (NonemptyInterval.pure q) = NonemptyInterval.pure (q : ℝ) := rfl

@[simp, grind =]
lemma castReal_one : castReal (1 : NonemptyInterval ℚ) = 1 := by
  ext <;> simp

@[simp, grind =]
lemma castReal_add (I J : NonemptyInterval ℚ) : castReal (I + J) = castReal I + castReal J := by
  ext <;> simp

@[simp, grind =]
lemma castReal_neg (I : NonemptyInterval ℚ) : castReal (-I) = -castReal I := by
  ext <;> simp

@[simp, grind =]
lemma castReal_sub (I J : NonemptyInterval ℚ) : castReal (I - J) = castReal I - castReal J := by
  ext <;> simp

lemma castReal_mono {I J : NonemptyInterval ℚ} (h : I ≤ J) : castReal I ≤ castReal J := by
  rw [NonemptyInterval.le_def] at h ⊢
  exact ⟨Rat.cast_le.mpr h.1, Rat.cast_le.mpr h.2⟩

end Bridges

section RingArithmeticDefs

variable {α : Type*} [Mul α] [LinearOrder α]

/-- Exact scalar multiplication of a closed interval by `c : α`. -/
def smul (c : α) (I : NonemptyInterval α) : NonemptyInterval α :=
  ⟨⟨min (c * I.fst) (c * I.snd), max (c * I.fst) (c * I.snd)⟩,
    le_trans (min_le_left _ _) (le_max_left _ _)⟩

lemma smul_def (c : α) (I : NonemptyInterval α) :
    smul c I = ⟨⟨min (c * I.fst) (c * I.snd), max (c * I.fst) (c * I.snd)⟩,
      le_trans (min_le_left _ _) (le_max_left _ _)⟩ := rfl

@[simp, grind =]
lemma smul_fst (c : α) (I : NonemptyInterval α) :
    (smul c I).fst = min (c * I.fst) (c * I.snd) := rfl

@[simp, grind =]
lemma smul_snd (c : α) (I : NonemptyInterval α) :
    (smul c I).snd = max (c * I.fst) (c * I.snd) := rfl

@[simp, grind =]
lemma smul_pure (c a : α) : smul c (NonemptyInterval.pure a) = NonemptyInterval.pure (c * a) := by
  ext <;> simp

/-- Exact closed interval multiplication via the extrema of the four corner products. -/
def mul (I J : NonemptyInterval α) : NonemptyInterval α :=
  let p₁ := I.fst * J.fst
  let p₂ := I.fst * J.snd
  let p₃ := I.snd * J.fst
  let p₄ := I.snd * J.snd
  ⟨⟨min (min p₁ p₂) (min p₃ p₄), max (max p₁ p₂) (max p₃ p₄)⟩,
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _))⟩

lemma mul_def (I J : NonemptyInterval α) :
    mul I J =
      ⟨⟨min (min (I.fst * J.fst) (I.fst * J.snd)) (min (I.snd * J.fst) (I.snd * J.snd)),
        max (max (I.fst * J.fst) (I.fst * J.snd)) (max (I.snd * J.fst) (I.snd * J.snd))⟩,
        le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
          (le_trans (le_max_left _ _) (le_max_left _ _))⟩ := rfl

@[simp, grind =]
lemma mul_fst (I J : NonemptyInterval α) :
    (mul I J).fst =
      min (min (I.fst * J.fst) (I.fst * J.snd)) (min (I.snd * J.fst) (I.snd * J.snd)) := rfl

@[simp, grind =]
lemma mul_snd (I J : NonemptyInterval α) :
    (mul I J).snd =
      max (max (I.fst * J.fst) (I.fst * J.snd)) (max (I.snd * J.fst) (I.snd * J.snd)) := rfl

@[simp, grind =]
lemma mul_pure (a b : α) :
    mul (NonemptyInterval.pure a) (NonemptyInterval.pure b) = NonemptyInterval.pure (a * b) := by
  ext <;> simp

end RingArithmeticDefs

section RingArithmetic

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Addition on `NonemptyInterval α` agrees with the exact Minkowski sum on `Set α`. -/
theorem coe_add_eq_image2 (I J : NonemptyInterval α) :
    ((I + J : NonemptyInterval α) : Set α) = Set.image2 (· + ·) I J := by
  have h : Set.image2 (· + ·) (I : Set α) (J : Set α) = (I : Set α) + (J : Set α) := rfl
  rw [h]
  change Set.Icc (I.fst + J.fst) (I.snd + J.snd) = Set.Icc I.fst I.snd + Set.Icc J.fst J.snd
  exact (Set.Icc_add_Icc I.fst_le_snd J.fst_le_snd).symm

/-- Negation on `NonemptyInterval α` agrees with the exact pointwise image on `Set α`. -/
theorem coe_neg_eq_image (I : NonemptyInterval α) :
    ((-I : NonemptyInterval α) : Set α) = Neg.neg '' (I : Set α) := by
  ext x
  simp only [SetLike.mem_coe, NonemptyInterval.mem_def, NonemptyInterval.fst_neg,
    NonemptyInterval.snd_neg, Set.mem_image]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨neg_le_neg hy2, neg_le_neg hy1⟩

/-- Subtraction on `NonemptyInterval α` agrees with the exact Minkowski difference on `Set α`. -/
theorem coe_sub_eq_image2 (I J : NonemptyInterval α) :
    ((I - J : NonemptyInterval α) : Set α) = Set.image2 (· - ·) I J := by
  have h : Set.image2 (· - ·) (I : Set α) (J : Set α) = (I : Set α) - (J : Set α) := rfl
  rw [h]
  change Set.Icc (I.fst - J.snd) (I.snd - J.fst) = Set.Icc I.fst I.snd - Set.Icc J.fst J.snd
  exact (Set.Icc_sub_Icc I.fst_le_snd J.fst_le_snd).symm

/-- Inclusion monotonicity of addition on `NonemptyInterval α`. -/
theorem add_mono {I₁ I₂ J₁ J₂ : NonemptyInterval α} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ + J₁ ≤ I₂ + J₂ := by
  rw [NonemptyInterval.le_def] at hI hJ ⊢
  exact ⟨add_le_add hI.1 hJ.1, add_le_add hI.2 hJ.2⟩

/-- Inclusion monotonicity of negation on `NonemptyInterval α`. -/
theorem neg_mono {I₁ I₂ : NonemptyInterval α} (hI : I₁ ≤ I₂) : -I₁ ≤ -I₂ := by
  rw [NonemptyInterval.le_def] at hI ⊢
  exact ⟨neg_le_neg hI.2, neg_le_neg hI.1⟩

/-- Inclusion monotonicity of subtraction on `NonemptyInterval α`. -/
theorem sub_mono {I₁ I₂ J₁ J₂ : NonemptyInterval α} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ - J₁ ≤ I₂ - J₂ := by
  rw [NonemptyInterval.le_def] at hI hJ ⊢
  exact ⟨sub_le_sub hI.1 hJ.2, sub_le_sub hI.2 hJ.1⟩

/-- Soundness of finite interval sums over a `Finset`. -/
theorem sum_mem_sum {ι : Type*} (s : Finset ι) {f : ι → α} {F : ι → NonemptyInterval α}
    (hf : ∀ i ∈ s, f i ∈ F i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NonemptyInterval.zero_mem_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨add_le_add hfa.1 hfs.1, add_le_add hfa.2 hfs.2⟩

/-- Inclusion monotonicity of finite interval sums over a `Finset`. -/
theorem sum_mono {ι : Type*} (s : Finset ι) {F₁ F₂ : ι → NonemptyInterval α}
    (h : ∀ i ∈ s, F₁ i ≤ F₂ i) : ∑ i ∈ s, F₁ i ≤ ∑ i ∈ s, F₂ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

omit [IsStrictOrderedRing α] in
@[simp, grind =]
lemma zero_smul (I : NonemptyInterval α) : smul (0 : α) I = 0 := by
  ext <;> simp

omit [IsStrictOrderedRing α] in
@[simp, grind =]
lemma one_smul (I : NonemptyInterval α) : smul (1 : α) I = I := by
  ext <;> simp [I.fst_le_snd]

/-- Soundness of interval scalar multiplication. -/
theorem smul_mem_smul {c x : α} {I : NonemptyInterval α} (hx : x ∈ I) :
    c * x ∈ smul c I :=
  smul_mem_endpoints hx

/-- Inclusion monotonicity of interval scalar multiplication (`I ≤ J` means `I ⊆ J`). -/
theorem smul_mono (c : α) {I J : NonemptyInterval α} (h : I ≤ J) : smul c I ≤ smul c J := by
  have h1 : c * I.fst ∈ smul c J :=
    smul_mem_smul (NonemptyInterval.coe_subset_coe.mpr h fst_mem_self)
  have h2 : c * I.snd ∈ smul c J :=
    smul_mem_smul (NonemptyInterval.coe_subset_coe.mpr h snd_mem_self)
  rw [NonemptyInterval.le_def, smul_fst, smul_snd]
  exact ⟨le_min h1.1 h2.1, max_le h1.2 h2.2⟩

@[simp, grind =]
theorem length_smul (c : α) (I : NonemptyInterval α) :
    (smul c I).length = |c| * I.length := by
  rcases le_total 0 c with hc | hc
  · have h : c * I.fst ≤ c * I.snd := mul_le_mul_of_nonneg_left I.fst_le_snd hc
    simp only [NonemptyInterval.length, smul_snd, smul_fst, max_eq_right h, min_eq_left h,
      abs_of_nonneg hc]
    ring
  · have h : c * I.snd ≤ c * I.fst := mul_le_mul_of_nonpos_left I.fst_le_snd hc
    simp only [NonemptyInterval.length, smul_snd, smul_fst, max_eq_left h, min_eq_right h,
      abs_of_nonpos hc]
    ring

omit [IsStrictOrderedRing α] in
@[simp, grind =]
lemma zero_mul (I : NonemptyInterval α) : mul 0 I = 0 := by
  ext <;> simp

omit [IsStrictOrderedRing α] in
@[simp, grind =]
lemma mul_zero (I : NonemptyInterval α) : mul I 0 = 0 := by
  ext <;> simp

omit [IsStrictOrderedRing α] in
@[simp, grind =]
lemma one_mul (I : NonemptyInterval α) : mul 1 I = I := by
  ext <;> simp [I.fst_le_snd]

omit [IsStrictOrderedRing α] in
@[simp, grind =]
lemma mul_one (I : NonemptyInterval α) : mul I 1 = I := by
  ext <;> simp [I.fst_le_snd]

/-- Soundness of interval multiplication. -/
theorem mul_mem_mul {I J : NonemptyInterval α} {x y : α} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ mul I J :=
  mul_mem_corners_ring hx hy

omit [IsStrictOrderedRing α] in
/-- Commutativity of interval multiplication. -/
theorem mul_comm (I J : NonemptyInterval α) : mul I J = mul J I := by
  ext
  · simp only [mul_fst, _root_.mul_comm, min_assoc, min_left_comm]
  · simp only [mul_snd, _root_.mul_comm, max_assoc, max_left_comm]

omit [IsStrictOrderedRing α] in
private lemma mul_endpoint_exists_factor (I J : NonemptyInterval α) {p : α}
    (hp : p = (mul I J).fst ∨ p = (mul I J).snd) :
    ∃ x ∈ I, ∃ y ∈ J, p = x * y := by
  rcases hp with rfl | rfl
  · rw [mul_fst]
    rcases min_choice (min (I.fst * J.fst) (I.fst * J.snd))
        (min (I.snd * J.fst) (I.snd * J.snd)) with h | h <;> rw [h]
    · rcases min_choice (I.fst * J.fst) (I.fst * J.snd) with h' | h'
      · exact ⟨I.fst, fst_mem_self, J.fst, fst_mem_self, h'⟩
      · exact ⟨I.fst, fst_mem_self, J.snd, snd_mem_self, h'⟩
    · rcases min_choice (I.snd * J.fst) (I.snd * J.snd) with h' | h'
      · exact ⟨I.snd, snd_mem_self, J.fst, fst_mem_self, h'⟩
      · exact ⟨I.snd, snd_mem_self, J.snd, snd_mem_self, h'⟩
  · rw [mul_snd]
    rcases max_choice (max (I.fst * J.fst) (I.fst * J.snd))
        (max (I.snd * J.fst) (I.snd * J.snd)) with h | h <;> rw [h]
    · rcases max_choice (I.fst * J.fst) (I.fst * J.snd) with h' | h'
      · exact ⟨I.fst, fst_mem_self, J.fst, fst_mem_self, h'⟩
      · exact ⟨I.fst, fst_mem_self, J.snd, snd_mem_self, h'⟩
    · rcases max_choice (I.snd * J.fst) (I.snd * J.snd) with h' | h'
      · exact ⟨I.snd, snd_mem_self, J.fst, fst_mem_self, h'⟩
      · exact ⟨I.snd, snd_mem_self, J.snd, snd_mem_self, h'⟩

/-- Associativity of interval multiplication. -/
theorem mul_assoc (I J K : NonemptyInterval α) : mul (mul I J) K = mul I (mul J K) := by
  have hle : ∀ X Y Z : NonemptyInterval α, mul (mul X Y) Z ≤ mul X (mul Y Z) := by
    intro X Y Z
    have hmem : ∀ p, (p = (mul X Y).fst ∨ p = (mul X Y).snd) →
        ∀ z ∈ Z, p * z ∈ mul X (mul Y Z) := by
      intro p hp z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mul_endpoint_exists_factor X Y hp
      rw [_root_.mul_assoc]
      exact mul_mem_mul hx (mul_mem_mul hy hz)
    have h1 := hmem _ (Or.inl rfl) Z.fst fst_mem_self
    have h2 := hmem _ (Or.inl rfl) Z.snd snd_mem_self
    have h3 := hmem _ (Or.inr rfl) Z.fst fst_mem_self
    have h4 := hmem _ (Or.inr rfl) Z.snd snd_mem_self
    rw [NonemptyInterval.le_def, mul_fst, mul_snd]
    exact ⟨le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1),
      max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)⟩
  refine le_antisymm (hle I J K) ?_
  calc mul I (mul J K) = mul (mul K J) I := by rw [mul_comm I (mul J K), mul_comm J K]
    _ ≤ mul K (mul J I) := hle K J I
    _ = mul (mul I J) K := by rw [mul_comm K (mul J I), mul_comm J I]

/-- Inclusion monotonicity of interval multiplication. -/
theorem mul_mono {I₁ I₂ J₁ J₂ : NonemptyInterval α} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    mul I₁ J₁ ≤ mul I₂ J₂ := by
  rw [NonemptyInterval.le_def, mul_fst, mul_snd]
  have hmem : ∀ a ∈ I₁, ∀ b ∈ J₁, a * b ∈ mul I₂ J₂ := fun a ha b hb ↦
    mul_mem_mul (NonemptyInterval.coe_subset_coe.mpr hI ha)
      (NonemptyInterval.coe_subset_coe.mpr hJ hb)
  have p₁ := hmem I₁.fst fst_mem_self J₁.fst fst_mem_self
  have p₂ := hmem I₁.fst fst_mem_self J₁.snd snd_mem_self
  have p₃ := hmem I₁.snd snd_mem_self J₁.fst fst_mem_self
  have p₄ := hmem I₁.snd snd_mem_self J₁.snd snd_mem_self
  exact ⟨le_min (le_min p₁.1 p₂.1) (le_min p₃.1 p₄.1),
    max_le (max_le p₁.2 p₂.2) (max_le p₃.2 p₄.2)⟩

/-- Commutation of `castReal` with `smul`. -/
@[simp, grind =]
lemma castReal_smul (q : ℚ) (I : NonemptyInterval ℚ) :
    castReal (smul q I) = smul (q : ℝ) (castReal I) := by
  ext <;> simp

/-- Commutation of `castReal` with `mul`. -/
@[simp, grind =]
lemma castReal_mul (I J : NonemptyInterval ℚ) :
    castReal (mul I J) = mul (castReal I) (castReal J) := by
  ext <;> simp

/-- Bridge from `RatInterval.mul` soundness to `NonemptyInterval ℝ`. -/
theorem mul_mem_ofRatIntervalReal_mul {p q : RatInterval} {x y : ℝ}
    (hx : x ∈ ofRatIntervalReal p) (hy : y ∈ ofRatIntervalReal q) :
    x * y ∈ ofRatIntervalReal (p.mul q) := by
  rw [mem_ofRatIntervalReal_iff] at hx hy ⊢
  exact RatInterval.mem_mul hx hy

/-- Natural-number power of an interval using `IntervalArithmetic.mul`. -/
def pow (I : NonemptyInterval α) : ℕ → NonemptyInterval α
  | 0 => 1
  | k + 1 => mul I (pow I k)

omit [IsStrictOrderedRing α] in
@[simp, grind =]
lemma pow_zero (I : NonemptyInterval α) : pow I 0 = 1 := rfl

omit [IsStrictOrderedRing α] in
@[simp, grind =]
lemma pow_succ (I : NonemptyInterval α) (k : ℕ) : pow I (k + 1) = mul I (pow I k) := rfl

/-- Soundness of interval natural powers. -/
theorem pow_mem_pow {I : NonemptyInterval α} {x : α} (hx : x ∈ I) :
    ∀ k : ℕ, x ^ k ∈ pow I k
  | 0 => by simp [NonemptyInterval.one_mem_one]
  | k + 1 => by
    rw [_root_.pow_succ']
    exact mul_mem_mul hx (pow_mem_pow hx k)

/-- Inclusion monotonicity of interval natural powers. -/
theorem pow_mono {I J : NonemptyInterval α} (h : I ≤ J) : ∀ k : ℕ, pow I k ≤ pow J k
  | 0 => le_rfl
  | k + 1 => mul_mono h (pow_mono h k)

/-- Commutation of `castReal` with `pow`. -/
@[simp, grind =]
lemma castReal_pow (I : NonemptyInterval ℚ) : ∀ k : ℕ, castReal (pow I k) = pow (castReal I) k
  | 0 => by simp
  | k + 1 => by simp [pow_succ, castReal_mul, castReal_pow I k]

/-- Finite product of intervals over a `Finset` using `IntervalArithmetic.mul`. -/
def finProd {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval α) : NonemptyInterval α :=
  @Finset.fold _ _ mul ⟨mul_comm⟩ ⟨mul_assoc⟩ 1 f s

@[simp, grind =]
lemma finProd_empty {ι : Type*} (f : ι → NonemptyInterval α) : finProd ∅ f = 1 :=
  rfl

lemma finProd_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (f : ι → NonemptyInterval α) :
    finProd (insert a s) f = mul (f a) (finProd s f) :=
  Finset.fold_insert (hc := ⟨mul_comm⟩) (ha := ⟨mul_assoc⟩) ha

/-- Soundness of finite interval products over a `Finset`. -/
theorem prod_mem_finProd {ι : Type*} (s : Finset ι) {f : ι → α} {F : ι → NonemptyInterval α}
    (hf : ∀ i ∈ s, f i ∈ F i) :
    (∏ i ∈ s, f i) ∈ finProd s F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NonemptyInterval.one_mem_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, finProd_insert ha]
    exact mul_mem_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Inclusion monotonicity of finite interval products. -/
theorem finProd_mono {ι : Type*} (s : Finset ι) {F₁ F₂ : ι → NonemptyInterval α}
    (h : ∀ i ∈ s, F₁ i ≤ F₂ i) : finProd s F₁ ≤ finProd s F₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finProd_insert ha, finProd_insert ha]
    exact mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end RingArithmetic

section FieldExactImages

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Scalar multiplication on `NonemptyInterval α` agrees with the exact image on `Set α`. -/
theorem coe_smul_eq_image (c : α) (I : NonemptyInterval α) :
    ((smul c I : NonemptyInterval α) : Set α) = (fun x ↦ c * x) '' (I : Set α) := by
  change Set.Icc (min (c * I.fst) (c * I.snd)) (max (c * I.fst) (c * I.snd)) =
    (fun x ↦ c * x) '' Set.Icc I.fst I.snd
  exact (image_const_mul_Icc_field c I.fst_le_snd).symm

/-- Over any linearly ordered field, `IntervalArithmetic.mul I J` equals the exact set of
pointwise products `{x * y | x ∈ I, y ∈ J}`. -/
theorem coe_mul_eq_image2 (I J : NonemptyInterval α) :
    ((mul I J : NonemptyInterval α) : Set α) = Set.image2 (· * ·) I J := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    set m₁ := min (I.fst * J.fst) (I.fst * J.snd)
    set m₂ := min (I.snd * J.fst) (I.snd * J.snd)
    set M₁ := max (I.fst * J.fst) (I.fst * J.snd)
    set M₂ := max (I.snd * J.fst) (I.snd * J.snd)
    set v := I.fst * J.snd
    have hseg1 : Set.Icc (min (I.fst * J.fst) v) (max (I.fst * J.fst) v) ⊆
        Set.image2 (· * ·) I J := by
      rw [← image_const_mul_Icc_field I.fst J.fst_le_snd]
      rintro w ⟨y, hy, rfl⟩
      exact ⟨I.fst, fst_mem_self, y, hy, rfl⟩
    have hseg3 : Set.Icc (min (I.fst * J.fst) (I.snd * J.fst))
        (max (I.fst * J.fst) (I.snd * J.fst)) ⊆ Set.image2 (· * ·) I J := by
      have himg : (fun x ↦ x * J.fst) '' Set.Icc I.fst I.snd =
          Set.Icc (min (I.fst * J.fst) (I.snd * J.fst))
            (max (I.fst * J.fst) (I.snd * J.fst)) := by
        simpa [_root_.mul_comm] using image_const_mul_Icc_field J.fst I.fst_le_snd
      rw [← himg]
      rintro w ⟨x, hx, rfl⟩
      exact ⟨x, hx, J.fst, fst_mem_self, rfl⟩
    have hseg4 : Set.Icc (min v (I.snd * J.snd)) (max v (I.snd * J.snd)) ⊆
        Set.image2 (· * ·) I J := by
      have himg : (fun x ↦ x * J.snd) '' Set.Icc I.fst I.snd =
          Set.Icc (min v (I.snd * J.snd)) (max v (I.snd * J.snd)) := by
        simpa [_root_.mul_comm] using image_const_mul_Icc_field J.snd I.fst_le_snd
      rw [← himg]
      rintro w ⟨x, hx, rfl⟩
      exact ⟨x, hx, J.snd, snd_mem_self, rfl⟩
    have hcov_lo : z ≤ v → z ∈ Set.image2 (· * ·) I J := by
      intro hzv
      have hzlo : (mul I J).fst ≤ z := hz.1
      rw [mul_fst] at hzlo
      rcases le_total m₁ m₂ with hm | hm
      · rw [min_eq_left hm] at hzlo
        exact hseg1 ⟨hzlo, le_trans hzv (le_max_right _ _)⟩
      · rw [min_eq_right hm] at hzlo
        rcases le_total (I.snd * J.fst) (I.snd * J.snd) with h34 | h34
        · have hm2 : m₂ = I.snd * J.fst := min_eq_left h34
          rw [hm2] at hzlo
          rcases le_total z (I.fst * J.fst) with hz1 | hz1
          · exact hseg3 ⟨le_trans (min_le_right _ _) hzlo,
              le_trans hz1 (le_max_left _ _)⟩
          · exact hseg1 ⟨le_trans (min_le_left _ _) hz1,
              le_trans hzv (le_max_right _ _)⟩
        · have hm2 : m₂ = I.snd * J.snd := min_eq_right h34
          rw [hm2] at hzlo
          exact hseg4 ⟨le_trans (min_le_right _ _) hzlo,
            le_trans hzv (le_max_left _ _)⟩
    have hcov_hi : v ≤ z → z ∈ Set.image2 (· * ·) I J := by
      intro hvz
      have hzhi : z ≤ (mul I J).snd := hz.2
      rw [mul_snd] at hzhi
      rcases le_total M₁ M₂ with hM | hM
      · rw [max_eq_right hM] at hzhi
        rcases le_total (I.snd * J.fst) (I.snd * J.snd) with h34 | h34
        · have hM2 : M₂ = I.snd * J.snd := max_eq_right h34
          rw [hM2] at hzhi
          exact hseg4 ⟨le_trans (min_le_left _ _) hvz,
            le_trans hzhi (le_max_right _ _)⟩
        · have hM2 : M₂ = I.snd * J.fst := max_eq_left h34
          rw [hM2] at hzhi
          rcases le_total (I.fst * J.fst) z with hz1 | hz1
          · exact hseg3 ⟨le_trans (min_le_left _ _) hz1,
              le_trans hzhi (le_max_right _ _)⟩
          · exact hseg1 ⟨le_trans (min_le_right _ _) hvz,
              le_trans hz1 (le_max_left _ _)⟩
      · rw [max_eq_left hM] at hzhi
        exact hseg1 ⟨le_trans (min_le_right _ _) hvz, hzhi⟩
    rcases le_total z v with hzv | hvz
    · exact hcov_lo hzv
    · exact hcov_hi hvz
  · rintro z ⟨x, hx, y, hy, rfl⟩
    exact mul_mem_mul hx hy

end FieldExactImages

/-! ### 2. Interval Norms, Midpoints, Radii, and Centered Intervals -/

section NormsAndCentersDefs

variable {α : Type*} [CommRing α] [LinearOrder α]

/-- Interval magnitude norm `‖I‖ = max |I.fst| |I.snd|`. -/
def intervalNorm (I : NonemptyInterval α) : α :=
  max |I.fst| |I.snd|

lemma intervalNorm_def (I : NonemptyInterval α) :
    intervalNorm I = max |I.fst| |I.snd| := rfl

@[simp, grind =]
lemma intervalNorm_pure (a : α) : intervalNorm (NonemptyInterval.pure a) = |a| := by
  simp [intervalNorm]

end NormsAndCentersDefs

section NormsAndCenters

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

@[simp, grind =]
lemma intervalNorm_zero : intervalNorm (0 : NonemptyInterval α) = 0 := by
  simp [intervalNorm]

@[simp, grind =]
lemma intervalNorm_neg (I : NonemptyInterval α) : intervalNorm (-I) = intervalNorm I := by
  simp [intervalNorm, max_comm]

theorem intervalNorm_nonneg (I : NonemptyInterval α) : 0 ≤ intervalNorm I :=
  le_trans (abs_nonneg I.fst) (le_max_left _ _)

theorem abs_le_intervalNorm_of_mem {I : NonemptyInterval α} {x : α} (hx : x ∈ I) :
    |x| ≤ intervalNorm I := by
  rw [intervalNorm_def, abs_le]
  have h1 : -max |I.fst| |I.snd| ≤ I.fst :=
    le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le I.fst)
  have h2 : I.snd ≤ max |I.fst| |I.snd| :=
    le_trans (le_abs_self I.snd) (le_max_right _ _)
  exact ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩

theorem intervalNorm_le_iff {I : NonemptyInterval α} {r : α} :
    intervalNorm I ≤ r ↔ -r ≤ I.fst ∧ I.snd ≤ r := by
  simp only [intervalNorm, max_le_iff, abs_le]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, le_trans I.fst_le_snd h2⟩, ⟨le_trans h1 I.fst_le_snd, h2⟩⟩

theorem intervalNorm_le_iff_forall {I : NonemptyInterval α} {r : α} :
    intervalNorm I ≤ r ↔ ∀ x ∈ I, |x| ≤ r := by
  refine ⟨fun h x hx ↦ le_trans (abs_le_intervalNorm_of_mem hx) h, fun h ↦ ?_⟩
  rw [intervalNorm_def, max_le_iff]
  exact ⟨h I.fst fst_mem_self, h I.snd snd_mem_self⟩

theorem intervalNorm_lt_iff {I : NonemptyInterval α} {r : α} :
    intervalNorm I < r ↔ -r < I.fst ∧ I.snd < r := by
  simp only [intervalNorm, max_lt_iff, abs_lt]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, lt_of_le_of_lt I.fst_le_snd h2⟩, ⟨lt_of_lt_of_le h1 I.fst_le_snd, h2⟩⟩

theorem intervalNorm_mono {I J : NonemptyInterval α} (h : I ≤ J) :
    intervalNorm I ≤ intervalNorm J := by
  rw [intervalNorm_le_iff]
  rw [NonemptyInterval.le_def] at h
  have hJ := intervalNorm_le_iff.mp (le_refl (intervalNorm J))
  exact ⟨le_trans hJ.1 h.1, le_trans h.2 hJ.2⟩

theorem intervalNorm_add_le (I J : NonemptyInterval α) :
    intervalNorm (I + J) ≤ intervalNorm I + intervalNorm J := by
  rw [intervalNorm_le_iff]
  have hI := intervalNorm_le_iff.mp (le_refl (intervalNorm I))
  have hJ := intervalNorm_le_iff.mp (le_refl (intervalNorm J))
  exact ⟨by simp; linarith, by simp; linarith⟩

theorem intervalNorm_sub_le (I J : NonemptyInterval α) :
    intervalNorm (I - J) ≤ intervalNorm I + intervalNorm J := by
  rw [sub_eq_add_neg, ← intervalNorm_neg J]
  exact intervalNorm_add_le I (-J)

@[simp, grind =]
theorem intervalNorm_smul (c : α) (I : NonemptyInterval α) :
    intervalNorm (smul c I) = |c| * intervalNorm I := by
  rw [intervalNorm, smul_fst, smul_snd]
  have hfst : |c * I.fst| = |c| * |I.fst| := abs_mul c I.fst
  have hsnd : |c * I.snd| = |c| * |I.snd| := abs_mul c I.snd
  have hnorm : |c| * intervalNorm I = max (|c| * |I.fst|) (|c| * |I.snd|) := by
    rw [intervalNorm, mul_max_of_nonneg _ _ (abs_nonneg c)]
  rw [hnorm, ← hfst, ← hsnd]
  rcases le_total (c * I.fst) (c * I.snd) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, max_comm]

theorem intervalNorm_mul_le (I J : NonemptyInterval α) :
    intervalNorm (mul I J) ≤ intervalNorm I * intervalNorm J := by
  rw [intervalNorm_le_iff]
  have hp : ∀ a b, a ∈ I → b ∈ J → -(intervalNorm I * intervalNorm J) ≤ a * b ∧
      a * b ≤ intervalNorm I * intervalNorm J := fun a b ha hb ↦ by
    rw [← abs_le]
    simpa [abs_mul] using mul_le_mul (abs_le_intervalNorm_of_mem ha)
      (abs_le_intervalNorm_of_mem hb) (abs_nonneg b) (intervalNorm_nonneg I)
  have h1 := hp I.fst J.fst fst_mem_self fst_mem_self
  have h2 := hp I.fst J.snd fst_mem_self snd_mem_self
  have h3 := hp I.snd J.fst snd_mem_self fst_mem_self
  have h4 := hp I.snd J.snd snd_mem_self snd_mem_self
  exact ⟨by simp [h1.1, h2.1, h3.1, h4.1], by simp [h1.2, h2.2, h3.2, h4.2]⟩

theorem intervalNorm_pow_le (I : NonemptyInterval α) :
    ∀ k : ℕ, intervalNorm (pow I k) ≤ intervalNorm I ^ k
  | 0 => by simp [intervalNorm]
  | k + 1 => by
    rw [pow_succ, _root_.pow_succ']
    exact le_trans (intervalNorm_mul_le _ _)
      (mul_le_mul_of_nonneg_left (intervalNorm_pow_le I k) (intervalNorm_nonneg _))

theorem intervalNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval α) :
    intervalNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, intervalNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (intervalNorm_add_le _ _) (add_le_add le_rfl ih)

omit [IsStrictOrderedRing α] in
theorem exists_mem_abs_eq_intervalNorm (I : NonemptyInterval α) :
    ∃ x ∈ I, |x| = intervalNorm I := by
  rcases le_total |I.fst| |I.snd| with h | h
  · exact ⟨I.snd, snd_mem_self, by simp [intervalNorm, max_eq_right h]⟩
  · exact ⟨I.fst, fst_mem_self, by simp [intervalNorm, max_eq_left h]⟩

end NormsAndCenters

section CentersFieldsDefs

variable {α : Type*} [Field α] [LinearOrder α]

/-- Midpoint `(I.fst + I.snd) / 2` of a nonempty interval. -/
def midpoint (I : NonemptyInterval α) : α :=
  (I.fst + I.snd) / 2

lemma midpoint_def (I : NonemptyInterval α) : midpoint I = (I.fst + I.snd) / 2 := rfl

/-- Half-width radius `(I.snd - I.fst) / 2` of a nonempty interval. -/
def radius (I : NonemptyInterval α) : α :=
  (I.snd - I.fst) / 2

lemma radius_def (I : NonemptyInterval α) : radius I = (I.snd - I.fst) / 2 := rfl

@[simp, grind =]
lemma radius_pure (a : α) : radius (NonemptyInterval.pure a) = 0 := by
  simp [radius]

end CentersFieldsDefs

section CentersFields

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

@[simp, grind =]
lemma midpoint_pure (a : α) : midpoint (NonemptyInterval.pure a) = a := by
  simp [midpoint]

theorem radius_nonneg (I : NonemptyInterval α) : 0 ≤ radius I := by
  rw [radius_def]
  exact div_nonneg (sub_nonneg.mpr I.fst_le_snd) (by norm_num)

theorem two_mul_radius (I : NonemptyInterval α) : 2 * radius I = I.length := by
  rw [radius_def, NonemptyInterval.length]
  ring

theorem mem_iff_abs_sub_midpoint_le_radius {I : NonemptyInterval α} {x : α} :
    x ∈ I ↔ |x - midpoint I| ≤ radius I := by
  rw [NonemptyInterval.mem_def, abs_le, midpoint_def, radius_def]
  constructor
  · intro ⟨h1, h2⟩; constructor <;> linarith
  · intro ⟨h1, h2⟩; constructor <;> linarith

/-- Centered interval `[c - r, c + r]` for `0 ≤ r`. -/
def centeredInterval (c r : α) (hr : 0 ≤ r) : NonemptyInterval α :=
  ⟨⟨c - r, c + r⟩, by linarith⟩

lemma centeredInterval_def (c r : α) (hr : 0 ≤ r) :
    centeredInterval c r hr = ⟨⟨c - r, c + r⟩, by linarith⟩ := rfl

@[simp, grind =]
lemma centeredInterval_fst (c r : α) (hr : 0 ≤ r) : (centeredInterval c r hr).fst = c - r := rfl

@[simp, grind =]
lemma centeredInterval_snd (c r : α) (hr : 0 ≤ r) : (centeredInterval c r hr).snd = c + r := rfl

@[simp, grind =]
lemma midpoint_centeredInterval (c r : α) (hr : 0 ≤ r) :
    midpoint (centeredInterval c r hr) = c := by
  simp [midpoint]

@[simp, grind =]
lemma radius_centeredInterval (c r : α) (hr : 0 ≤ r) :
    radius (centeredInterval c r hr) = r := by
  simp [radius]

@[simp, grind =]
theorem mem_centeredInterval_iff {c r : α} (hr : 0 ≤ r) {x : α} :
    x ∈ centeredInterval c r hr ↔ |x - c| ≤ r := by
  simp only [NonemptyInterval.mem_def, centeredInterval_fst, centeredInterval_snd, abs_le]
  constructor
  · intro ⟨h1, h2⟩; constructor <;> linarith
  · intro ⟨h1, h2⟩; constructor <;> linarith

theorem centeredInterval_mono {c r₁ r₂ : α} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h : r₁ ≤ r₂) :
    centeredInterval c r₁ h₁ ≤ centeredInterval c r₂ h₂ := by
  rw [NonemptyInterval.le_def]
  exact ⟨by simp; linarith, by simp; linarith⟩

theorem centeredInterval_zero_smul (ρ r : α) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    smul ρ (centeredInterval 0 r hr) = centeredInterval 0 (ρ * r) (mul_nonneg hρ hr) := by
  have hle : ρ * (-r) ≤ ρ * r := by nlinarith
  rw [NonemptyInterval.ext_iff, Prod.ext_iff]
  refine ⟨?_, ?_⟩
  · simp only [smul_fst, centeredInterval_fst, centeredInterval_snd, zero_sub, zero_add]
    rw [min_eq_left hle]; ring
  · simp only [smul_snd, centeredInterval_fst, centeredInterval_snd, zero_sub, zero_add]
    rw [max_eq_right hle]

theorem le_centeredInterval_zero_iff {I : NonemptyInterval α} {r : α} (hr : 0 ≤ r) :
    I ≤ centeredInterval 0 r hr ↔ intervalNorm I ≤ r := by
  rw [NonemptyInterval.le_def, intervalNorm_le_iff]
  simp

theorem length_mul_le (I J : NonemptyInterval α) :
    (mul I J).length ≤ I.length * intervalNorm J + intervalNorm I * J.length := by
  have hfst : (mul I J).fst ∈ ((mul I J : NonemptyInterval α) : Set α) := fst_mem_self
  have hsnd : (mul I J).snd ∈ ((mul I J : NonemptyInterval α) : Set α) := snd_mem_self
  rw [coe_mul_eq_image2] at hfst hsnd
  obtain ⟨x₁, hx₁, y₁, hy₁, h₁⟩ := hfst
  obtain ⟨x₂, hx₂, y₂, hy₂, h₂⟩ := hsnd
  rw [NonemptyInterval.length, ← h₁, ← h₂]
  have hid : x₂ * y₂ - x₁ * y₁ = (x₂ - x₁) * y₂ + x₁ * (y₂ - y₁) := by ring
  rw [hid]
  have hx_diff : x₂ - x₁ ≤ I.length := by
    linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2, show I.length = I.snd - I.fst from rfl]
  have hy_diff : y₂ - y₁ ≤ J.length := by
    linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, show J.length = J.snd - J.fst from rfl]
  have hterm1 : (x₂ - x₁) * y₂ ≤ I.length * intervalNorm J := by
    calc (x₂ - x₁) * y₂ ≤ |(x₂ - x₁) * y₂| := le_abs_self _
      _ = |x₂ - x₁| * |y₂| := abs_mul _ _
      _ ≤ I.length * intervalNorm J := by
        refine mul_le_mul (abs_le.mpr ⟨?_, hx_diff⟩) (abs_le_intervalNorm_of_mem hy₂)
          (abs_nonneg _) (NonemptyInterval.length_nonneg _)
        linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2, show I.length = I.snd - I.fst from rfl]
  have hterm2 : x₁ * (y₂ - y₁) ≤ intervalNorm I * J.length := by
    calc x₁ * (y₂ - y₁) ≤ |x₁ * (y₂ - y₁)| := le_abs_self _
      _ = |x₁| * |y₂ - y₁| := abs_mul _ _
      _ ≤ intervalNorm I * J.length := by
        refine mul_le_mul (abs_le_intervalNorm_of_mem hx₁) (abs_le.mpr ⟨?_, hy_diff⟩)
          (abs_nonneg _) (intervalNorm_nonneg _)
        linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, show J.length = J.snd - J.fst from rfl]
  exact add_le_add hterm1 hterm2

theorem length_pow_le (I : NonemptyInterval α) (k : ℕ) :
    (pow I k).length ≤ k * intervalNorm I ^ (k - 1) * I.length := by
  induction k with
  | zero =>
    rw [pow_zero, ← NonemptyInterval.pure_one, NonemptyInterval.length_pure]
    simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ]
      have hlen := length_mul_le I (pow I (k + 1))
      have hnorm := intervalNorm_pow_le I (k + 1)
      have hstep : I.length * intervalNorm (pow I (k + 1)) +
          intervalNorm I * (pow I (k + 1)).length ≤
          I.length * intervalNorm I ^ (k + 1) +
            intervalNorm I * (↑(k + 1) * intervalNorm I ^ k * I.length) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hnorm (NonemptyInterval.length_nonneg _))
          (mul_le_mul_of_nonneg_left (by simpa using ih) (intervalNorm_nonneg _))
      refine le_trans hlen (le_trans hstep ?_)
      have hid : I.length * intervalNorm I ^ (k + 1) +
          intervalNorm I * (↑(k + 1) * intervalNorm I ^ k * I.length) =
          (↑(k + 1) + 1 : α) * intervalNorm I ^ (k + 1) * I.length := by
        rw [_root_.pow_succ']; ring
      simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hid.le

theorem intervalNorm_finProd_le {ι : Type*} (s : Finset ι) {F : ι → NonemptyInterval α} {M : α}
    (hM : 0 ≤ M) (hF : ∀ i ∈ s, intervalNorm (F i) ≤ M) :
    intervalNorm (finProd s F) ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalNorm]
  | insert a s ha ih =>
    rw [finProd_insert ha, Finset.card_insert_of_notMem ha, _root_.pow_succ']
    refine le_trans (intervalNorm_mul_le _ _) ?_
    exact mul_le_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) (intervalNorm_nonneg _) hM

theorem length_finProd_le {ι : Type*} (s : Finset ι) {F : ι → NonemptyInterval α} {M δ : α}
    (hM : 0 ≤ M) (hF : ∀ i ∈ s, intervalNorm (F i) ≤ M)
    (hδ : ∀ i ∈ s, (F i).length ≤ δ) :
    (finProd s F).length ≤ s.card * M ^ (s.card - 1) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [finProd_empty, ← NonemptyInterval.pure_one, NonemptyInterval.length_pure]
    simp
  | insert a s ha ih =>
    rw [finProd_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := length_mul_le (F a) (finProd s F)
    have hnorm_a := hF a (Finset.mem_insert_self a s)
    have hlen_a := hδ a (Finset.mem_insert_self a s)
    have hnorm_s := intervalNorm_finProd_le s hM fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hlen_s := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hδ i (Finset.mem_insert_of_mem hi))
    have hδ0 : 0 ≤ δ := le_trans (NonemptyInterval.length_nonneg _) hlen_a
    have hcomb : (F a).length * intervalNorm (finProd s F) +
        intervalNorm (F a) * (finProd s F).length ≤
        δ * M ^ s.card + M * (↑s.card * M ^ (s.card - 1) * δ) := by
      refine add_le_add (mul_le_mul hlen_a hnorm_s (intervalNorm_nonneg _) hδ0)
        (mul_le_mul hnorm_a hlen_s (NonemptyInterval.length_nonneg _) hM)
    refine le_trans h1 (le_trans hcomb ?_)
    cases hs : s.card with
    | zero => simp
    | succ k =>
      have hid : δ * M ^ (k + 1) + M * (↑(k + 1) * M ^ k * δ) =
          (↑(k + 1) + 1 : α) * M ^ (k + 1) * δ := by
        rw [_root_.pow_succ']; ring
      simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hid.le

end CentersFields

/-! ### 3. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete rational interval multiplication witness: `[-1, 2] * [-3, 4] = [-6, 8]`. -/
theorem intervalMul_witness_rat :
    mul (⟨⟨(-1 : ℚ), 2⟩, by norm_num⟩ : NonemptyInterval ℚ)
        (⟨⟨(-3 : ℚ), 4⟩, by norm_num⟩ : NonemptyInterval ℚ) =
      ⟨⟨(-6 : ℚ), 8⟩, by norm_num⟩ := by
  ext <;> simp <;> norm_num

/-- Interval dependency witness on `[-1, 1]`: natural product `mul I I = [-1, 1]` strictly
overestimates `{x * x | x ∈ [-1, 1]} = [0, 1]`, as `-1 ∈ mul I I` while `0 ≤ x * x`. -/
theorem intervalMul_dependency_gap :
    let I : NonemptyInterval ℝ := centeredInterval 0 1 zero_le_one
    (-1 : ℝ) ∈ mul I I ∧ ∀ x ∈ I, (0 : ℝ) ≤ x * x := by
  intro I
  refine ⟨?_, fun x _ ↦ mul_self_nonneg x⟩
  have hfst : (mul I I).fst = -1 := by simp [I]
  have hsnd : (mul I I).snd = 1 := by simp [I]
  rw [NonemptyInterval.mem_def, hfst, hsnd]
  norm_num

/-- Sharpness witness distinguishing `K ⊆ ρ • (J - y_hat)` (`intervalNorm K ≤ r₂ * ρ`) from
the strict inequality `intervalNorm K < r₂ * ρ`: at `K = [1/2, 1/2]`, `r₂ = 2`, `ρ = 1/4`,
membership in the centered scaled ball holds at equality while strict inequality fails. -/
theorem noncentered_norm_vs_strict_witness :
    let K : NonemptyInterval ℝ := NonemptyInterval.pure (1 / 2 : ℝ)
    let r₂ : ℝ := 2
    let ρ : ℝ := 1 / 4
    K ≤ smul ρ (centeredInterval 0 r₂ (by norm_num)) ∧ ¬ intervalNorm K < r₂ * ρ := by
  intro K r₂ ρ
  have hsmul : smul ρ (centeredInterval 0 r₂ (by norm_num)) =
      centeredInterval 0 (1 / 2 : ℝ) (by norm_num) := by
    rw [centeredInterval_zero_smul _ _ (by norm_num) (by norm_num)]
    ext <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [hsmul, le_centeredInterval_zero_iff (by norm_num)]
    simp [K, abs_of_nonneg]
  · simp [K, r₂, ρ, abs_of_nonneg]
    norm_num

end Witnesses

end IntervalArithmetic
