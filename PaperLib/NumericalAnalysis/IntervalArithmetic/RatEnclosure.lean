/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Basic

/-!
# Rational Interval Enclosures and Algebraic Homomorphisms

This module establishes the equivalence between computable rational intervals `RatInterval` and
Mathlib's `NonemptyInterval ℚ`, together with algebraic homomorphisms, metric invariant transport
(width, midpoint, radius, and magnitude norm), inclusion monotonicity, and pointwise set-image
identities for real-interval embeddings. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.toRatInterval`, `PaperLib.ratIntervalEquivNonemptyInterval`: equivalence between
  `RatInterval` and `NonemptyInterval ℚ`, compatible with `castReal` and `ofRatIntervalReal`.
- `PaperLib.ratIntervalSmul`: exact rational scalar multiplication on `RatInterval`, with
  real-membership soundness `PaperLib.mem_ratIntervalSmul`.
- `PaperLib.ofRatInterval_add`, `PaperLib.ofRatInterval_neg`, `PaperLib.ofRatInterval_sub`,
  `PaperLib.ofRatInterval_smul`, `PaperLib.ofRatInterval_mul`, `PaperLib.ofRatInterval_pow`:
  exact algebraic homomorphisms into `NonemptyInterval ℚ` (and `ofRatIntervalReal_*` into
  `NonemptyInterval ℝ`).
- `PaperLib.length_castReal`, `PaperLib.midpoint_castReal`, `PaperLib.radius_castReal`,
  `PaperLib.intervalNorm_castReal`: metric invariant preservation under rational-to-real coercion.
- `PaperLib.setOf_mem_add_eq_image2`, `PaperLib.setOf_mem_neg_eq_image`,
  `PaperLib.setOf_mem_sub_eq_image2`, `PaperLib.setOf_mem_smul_eq_image`,
  `PaperLib.setOf_mem_mul_eq_image2`: exact Minkowski and pointwise set-image identities.
-/

public section

namespace PaperLib

open IntervalArithmetic hiding pow_succ

/-- Convert a `NonemptyInterval ℚ` into a computable `RatInterval`. -/
def toRatInterval (I : NonemptyInterval ℚ) : RatInterval := ⟨I.fst, I.snd, I.fst_le_snd⟩

/-- Definitional equation for `toRatInterval`. -/
lemma toRatInterval_def (I : NonemptyInterval ℚ) :
    toRatInterval I = ⟨I.fst, I.snd, I.fst_le_snd⟩ := by rfl

/-- The lower endpoint of `toRatInterval I` is `I.fst`. -/
@[simp, grind =] lemma toRatInterval_lo (I : NonemptyInterval ℚ) : (toRatInterval I).lo = I.fst :=
  by rfl

/-- The upper endpoint of `toRatInterval I` is `I.snd`. -/
@[simp, grind =] lemma toRatInterval_hi (I : NonemptyInterval ℚ) : (toRatInterval I).hi = I.snd :=
  by rfl

/-- `toRatInterval` is a left inverse to `ofRatInterval`. -/
@[simp] lemma toRatInterval_ofRatInterval (I : RatInterval) :
    toRatInterval (ofRatInterval I) = I := by ext <;> rfl

/-- `toRatInterval` is a right inverse to `ofRatInterval`. -/
@[simp] lemma ofRatInterval_toRatInterval (I : NonemptyInterval ℚ) :
    ofRatInterval (toRatInterval I) = I := by ext <;> rfl

/-- Canonical equivalence between computable `RatInterval` and `NonemptyInterval ℚ`. -/
def ratIntervalEquivNonemptyInterval : RatInterval ≃ NonemptyInterval ℚ where
  toFun := ofRatInterval
  invFun := toRatInterval
  left_inv := toRatInterval_ofRatInterval
  right_inv := ofRatInterval_toRatInterval

/-- Forward application of `ratIntervalEquivNonemptyInterval`. -/
@[simp] lemma ratIntervalEquivNonemptyInterval_apply (I : RatInterval) :
    ratIntervalEquivNonemptyInterval I = ofRatInterval I := by rfl

/-- Inverse application of `ratIntervalEquivNonemptyInterval`. -/
@[simp] lemma ratIntervalEquivNonemptyInterval_symm_apply (I : NonemptyInterval ℚ) :
    ratIntervalEquivNonemptyInterval.symm I = toRatInterval I := by rfl

/-- Factorization of `ofRatIntervalReal` through `ofRatInterval` and `castReal`. -/
@[simp] theorem castReal_ofRatInterval (I : RatInterval) :
    castReal (ofRatInterval I) = ofRatIntervalReal I := by ext <;> rfl

/-- Dual factorization of `castReal` through `toRatInterval` and `ofRatIntervalReal`. -/
@[simp] theorem ofRatIntervalReal_toRatInterval (I : NonemptyInterval ℚ) :
    ofRatIntervalReal (toRatInterval I) = castReal I := by ext <;> rfl

/-- `ofRatInterval` is injective. -/
theorem ofRatInterval_injective : Function.Injective ofRatInterval :=
  ratIntervalEquivNonemptyInterval.injective

/-- `toRatInterval` is injective. -/
theorem toRatInterval_injective : Function.Injective toRatInterval :=
  ratIntervalEquivNonemptyInterval.symm.injective

/-- `castReal` is injective. -/
theorem castReal_injective : Function.Injective castReal := fun _ _ h ↦ by
  ext
  · exact Rat.cast_injective (congr_arg (fun K ↦ K.fst) h)
  · exact Rat.cast_injective (congr_arg (fun K ↦ K.snd) h)

/-- `ofRatIntervalReal` is injective. -/
theorem ofRatIntervalReal_injective : Function.Injective ofRatIntervalReal := fun _ _ h ↦
  ofRatInterval_injective (castReal_injective (by simpa only [castReal_ofRatInterval] using h))

/-- Rational membership in `ofRatInterval I` coincides with real membership of `(q : ℝ)` in `I`. -/
@[simp] theorem mem_ofRatInterval_iff_ratCast_mem (I : RatInterval) (q : ℚ) :
    q ∈ ofRatInterval I ↔ I.mem (q : ℝ) := by
  rw [NonemptyInterval.mem_def, ofRatInterval_fst, ofRatInterval_snd, RatInterval.mem_def,
    Rat.cast_le, Rat.cast_le]

/-- Explicit endpoint characterization of rational membership in `ofRatInterval I`. -/
theorem mem_ofRatInterval_iff (I : RatInterval) (q : ℚ) :
    q ∈ ofRatInterval I ↔ I.lo ≤ q ∧ q ≤ I.hi := by
  rw [NonemptyInterval.mem_def, ofRatInterval_fst, ofRatInterval_snd]

/-- Real membership in `castReal I` coincides with `RatInterval.mem` on `toRatInterval I`. -/
theorem mem_castReal_iff_toRatInterval_mem (I : NonemptyInterval ℚ) (x : ℝ) :
    x ∈ castReal I ↔ (toRatInterval I).mem x := by
  rw [← ofRatIntervalReal_toRatInterval, mem_ofRatIntervalReal_iff]

/-- Endpoint widening on `RatInterval` is equivalent to `≤` on `ofRatInterval`. -/
theorem ratInterval_le_iff_ofRatInterval_le (I J : RatInterval) :
    (J.lo ≤ I.lo ∧ I.hi ≤ J.hi) ↔ ofRatInterval I ≤ ofRatInterval J := by
  rw [NonemptyInterval.le_def, ofRatInterval_fst, ofRatInterval_fst,
    ofRatInterval_snd, ofRatInterval_snd]

/-- Order on `ofRatIntervalReal` reflects and preserves order on `ofRatInterval`. -/
theorem ofRatIntervalReal_le_iff (I J : RatInterval) :
    ofRatIntervalReal I ≤ ofRatIntervalReal J ↔ ofRatInterval I ≤ ofRatInterval J := by
  rw [NonemptyInterval.le_def, NonemptyInterval.le_def, ofRatIntervalReal_fst,
    ofRatIntervalReal_fst, ofRatIntervalReal_snd, ofRatIntervalReal_snd, ofRatInterval_fst,
    ofRatInterval_fst, ofRatInterval_snd, ofRatInterval_snd, Rat.cast_le, Rat.cast_le]

/-- Inclusion of `ofRatInterval` transfers real-number membership on `RatInterval`. -/
theorem mem_of_ofRatInterval_le {I J : RatInterval}
    (h : ofRatInterval I ≤ ofRatInterval J) {x : ℝ} (hx : I.mem x) : J.mem x :=
  have h' := (ratInterval_le_iff_ofRatInterval_le I J).mpr h
  RatInterval.mem_of_le h'.1 h'.2 hx

/-- Exact rational scalar multiplication on `RatInterval`. -/
def ratIntervalSmul (c : ℚ) (I : RatInterval) : RatInterval :=
  ⟨min (c * I.lo) (c * I.hi), max (c * I.lo) (c * I.hi),
    le_trans (min_le_left _ _) (le_max_left _ _)⟩

/-- Explicit definitional equation for `ratIntervalSmul`. -/
lemma ratIntervalSmul_def (c : ℚ) (I : RatInterval) :
    ratIntervalSmul c I =
      ⟨min (c * I.lo) (c * I.hi), max (c * I.lo) (c * I.hi),
        le_trans (min_le_left _ _) (le_max_left _ _)⟩ := by rfl

/-- Lower endpoint of `ratIntervalSmul`. -/
@[simp] lemma ratIntervalSmul_lo (c : ℚ) (I : RatInterval) :
    (ratIntervalSmul c I).lo = min (c * I.lo) (c * I.hi) := by rfl

/-- Upper endpoint of `ratIntervalSmul`. -/
@[simp] lemma ratIntervalSmul_hi (c : ℚ) (I : RatInterval) :
    (ratIntervalSmul c I).hi = max (c * I.lo) (c * I.hi) := by rfl

/-- `ofRatInterval` transports `RatInterval.singleton` to `NonemptyInterval.pure`. -/
@[simp] theorem ofRatInterval_singleton (q : ℚ) :
    ofRatInterval (RatInterval.singleton q) = NonemptyInterval.pure q := by ext <;> rfl

/-- `ofRatInterval` is an additive homomorphism. -/
@[simp] theorem ofRatInterval_add (I J : RatInterval) :
    ofRatInterval (I.add J) = ofRatInterval I + ofRatInterval J := by ext <;> rfl

/-- `ofRatInterval` commutes with interval negation. -/
@[simp] theorem ofRatInterval_neg (I : RatInterval) :
    ofRatInterval I.neg = -ofRatInterval I := by ext <;> rfl

/-- `ofRatInterval` commutes with interval subtraction. -/
@[simp] theorem ofRatInterval_sub (I J : RatInterval) :
    ofRatInterval (I.sub J) = ofRatInterval I - ofRatInterval J := by ext <;> rfl

/-- `ofRatInterval` commutes with rational scalar multiplication. -/
@[simp] theorem ofRatInterval_smul (c : ℚ) (I : RatInterval) :
    ofRatInterval (ratIntervalSmul c I) = smul c (ofRatInterval I) := by ext <;> rfl

/-- `ofRatInterval` commutes with exact four-corner interval multiplication. -/
@[simp] theorem ofRatInterval_mul (I J : RatInterval) :
    ofRatInterval (I.mul J) = mul (ofRatInterval I) (ofRatInterval J) := by ext <;> rfl

/-- `ofRatInterval` commutes with natural-number interval powers. -/
@[simp] theorem ofRatInterval_pow (I : RatInterval) :
    ∀ k : ℕ, ofRatInterval (I.pow k) = pow (ofRatInterval I) k
  | 0 => by ext <;> rfl
  | k + 1 => by
    change ofRatInterval (I.mul (I.pow k)) = mul (ofRatInterval I) (pow (ofRatInterval I) k)
    rw [ofRatInterval_mul, ofRatInterval_pow I k]

/-- `ofRatIntervalReal` transports `RatInterval.singleton` to `NonemptyInterval.pure`. -/
@[simp] theorem ofRatIntervalReal_singleton (q : ℚ) :
    ofRatIntervalReal (RatInterval.singleton q) = NonemptyInterval.pure (q : ℝ) := by
  rw [← castReal_ofRatInterval, ofRatInterval_singleton, castReal_pure]

/-- `ofRatIntervalReal` is an additive homomorphism. -/
@[simp] theorem ofRatIntervalReal_add (I J : RatInterval) :
    ofRatIntervalReal (I.add J) = ofRatIntervalReal I + ofRatIntervalReal J := by
  rw [← castReal_ofRatInterval, ofRatInterval_add, castReal_add,
    castReal_ofRatInterval, castReal_ofRatInterval]

/-- `ofRatIntervalReal` commutes with interval negation. -/
@[simp] theorem ofRatIntervalReal_neg (I : RatInterval) :
    ofRatIntervalReal I.neg = -ofRatIntervalReal I := by
  rw [← castReal_ofRatInterval, ofRatInterval_neg, castReal_neg, castReal_ofRatInterval]

/-- `ofRatIntervalReal` commutes with interval subtraction. -/
@[simp] theorem ofRatIntervalReal_sub (I J : RatInterval) :
    ofRatIntervalReal (I.sub J) = ofRatIntervalReal I - ofRatIntervalReal J := by
  rw [← castReal_ofRatInterval, ofRatInterval_sub, castReal_sub,
    castReal_ofRatInterval, castReal_ofRatInterval]

/-- `ofRatIntervalReal` commutes with rational scalar multiplication. -/
@[simp] theorem ofRatIntervalReal_smul (c : ℚ) (I : RatInterval) :
    ofRatIntervalReal (ratIntervalSmul c I) = smul (c : ℝ) (ofRatIntervalReal I) := by
  rw [← castReal_ofRatInterval, ofRatInterval_smul, castReal_smul, castReal_ofRatInterval]

/-- `ofRatIntervalReal` commutes with interval multiplication. -/
@[simp] theorem ofRatIntervalReal_mul (I J : RatInterval) :
    ofRatIntervalReal (I.mul J) = mul (ofRatIntervalReal I) (ofRatIntervalReal J) := by
  rw [← castReal_ofRatInterval, ofRatInterval_mul, castReal_mul,
    castReal_ofRatInterval, castReal_ofRatInterval]

/-- `ofRatIntervalReal` commutes with natural-number interval powers. -/
@[simp] theorem ofRatIntervalReal_pow (I : RatInterval) (k : ℕ) :
    ofRatIntervalReal (I.pow k) = pow (ofRatIntervalReal I) k := by
  rw [← castReal_ofRatInterval, ofRatInterval_pow, castReal_pow, castReal_ofRatInterval]

/-- Soundness of rational scalar multiplication on `RatInterval`. -/
theorem mem_ratIntervalSmul {c : ℚ} {I : RatInterval} {x : ℝ} (hx : I.mem x) :
    (ratIntervalSmul c I).mem ((c : ℝ) * x) := by
  rw [← mem_ofRatIntervalReal_iff, ofRatIntervalReal_smul]
  exact smul_mem_smul ((mem_ofRatIntervalReal_iff I x).mpr hx)

/-- Width of `ofRatInterval I` equals `I.hi - I.lo`. -/
theorem length_ofRatInterval (I : RatInterval) : (ofRatInterval I).length = I.hi - I.lo := by rfl

/-- Real width of `ofRatIntervalReal I` equals `(I.hi : ℝ) - (I.lo : ℝ)`. -/
theorem length_ofRatIntervalReal (I : RatInterval) :
    (ofRatIntervalReal I).length = (I.hi : ℝ) - (I.lo : ℝ) := by rfl

/-- `castReal` preserves interval width under rational-to-real coercion. -/
theorem length_castReal (I : NonemptyInterval ℚ) : (castReal I).length = (I.length : ℝ) := by
  change (I.snd : ℝ) - (I.fst : ℝ) = ((I.snd - I.fst : ℚ) : ℝ); push_cast; rfl

/-- `castReal` preserves interval midpoints under rational-to-real coercion. -/
theorem midpoint_castReal (I : NonemptyInterval ℚ) :
    midpoint (castReal I) = ((midpoint I : ℚ) : ℝ) := by
  rw [midpoint_def, midpoint_def, castReal_fst, castReal_snd]; push_cast; rfl

/-- `castReal` preserves interval radii under rational-to-real coercion. -/
theorem radius_castReal (I : NonemptyInterval ℚ) :
    radius (castReal I) = ((radius I : ℚ) : ℝ) := by
  rw [radius_def, radius_def, castReal_fst, castReal_snd]; push_cast; rfl

/-- `castReal` preserves the interval magnitude norm under rational-to-real coercion. -/
theorem intervalNorm_castReal (I : NonemptyInterval ℚ) :
    intervalNorm (castReal I) = ((intervalNorm I : ℚ) : ℝ) := by
  rw [intervalNorm_def, intervalNorm_def, castReal_fst, castReal_snd]; push_cast; rfl

/-- Centered-ball characterization of real membership in a `RatInterval`. -/
theorem ratInterval_mem_iff_abs_sub_midpoint_le_radius (I : RatInterval) (x : ℝ) :
    I.mem x ↔ |x - midpoint (ofRatIntervalReal I)| ≤ radius (ofRatIntervalReal I) := by
  rw [← mem_ofRatIntervalReal_iff, mem_iff_abs_sub_midpoint_le_radius]

/-- Rational-interval inclusion monotonicity for `RatInterval.add`. -/
theorem ofRatInterval_add_mono {I₁ I₂ J₁ J₂ : RatInterval}
    (hI : ofRatInterval I₁ ≤ ofRatInterval I₂) (hJ : ofRatInterval J₁ ≤ ofRatInterval J₂) :
    ofRatInterval (I₁.add J₁) ≤ ofRatInterval (I₂.add J₂) := by
  simpa only [ofRatInterval_add] using add_mono hI hJ

/-- Rational-interval inclusion monotonicity for `RatInterval.neg`. -/
theorem ofRatInterval_neg_mono {I₁ I₂ : RatInterval}
    (hI : ofRatInterval I₁ ≤ ofRatInterval I₂) :
    ofRatInterval I₁.neg ≤ ofRatInterval I₂.neg := by
  simpa only [ofRatInterval_neg] using neg_mono hI

/-- Rational-interval inclusion monotonicity for `RatInterval.sub`. -/
theorem ofRatInterval_sub_mono {I₁ I₂ J₁ J₂ : RatInterval}
    (hI : ofRatInterval I₁ ≤ ofRatInterval I₂) (hJ : ofRatInterval J₁ ≤ ofRatInterval J₂) :
    ofRatInterval (I₁.sub J₁) ≤ ofRatInterval (I₂.sub J₂) := by
  simpa only [ofRatInterval_sub] using sub_mono hI hJ

/-- Rational-interval inclusion monotonicity for `ratIntervalSmul`. -/
theorem ofRatInterval_smul_mono (c : ℚ) {I₁ I₂ : RatInterval}
    (hI : ofRatInterval I₁ ≤ ofRatInterval I₂) :
    ofRatInterval (ratIntervalSmul c I₁) ≤ ofRatInterval (ratIntervalSmul c I₂) := by
  simpa only [ofRatInterval_smul] using smul_mono c hI

/-- Rational-interval inclusion monotonicity for `RatInterval.mul`. -/
theorem ofRatInterval_mul_mono {I₁ I₂ J₁ J₂ : RatInterval}
    (hI : ofRatInterval I₁ ≤ ofRatInterval I₂) (hJ : ofRatInterval J₁ ≤ ofRatInterval J₂) :
    ofRatInterval (I₁.mul J₁) ≤ ofRatInterval (I₂.mul J₂) := by
  simpa only [ofRatInterval_mul] using mul_mono hI hJ

/-- Rational-interval inclusion monotonicity for `RatInterval.pow`. -/
theorem ofRatInterval_pow_mono {I₁ I₂ : RatInterval}
    (hI : ofRatInterval I₁ ≤ ofRatInterval I₂) (k : ℕ) :
    ofRatInterval (I₁.pow k) ≤ ofRatInterval (I₂.pow k) := by
  simpa only [ofRatInterval_pow] using pow_mono hI k

/-- Real-interval inclusion monotonicity for `RatInterval.add`. -/
theorem ofRatIntervalReal_add_mono {I₁ I₂ J₁ J₂ : RatInterval}
    (hI : ofRatIntervalReal I₁ ≤ ofRatIntervalReal I₂)
    (hJ : ofRatIntervalReal J₁ ≤ ofRatIntervalReal J₂) :
    ofRatIntervalReal (I₁.add J₁) ≤ ofRatIntervalReal (I₂.add J₂) := by
  simpa only [ofRatIntervalReal_add] using add_mono hI hJ

/-- Real-interval inclusion monotonicity for `RatInterval.neg`. -/
theorem ofRatIntervalReal_neg_mono {I₁ I₂ : RatInterval}
    (hI : ofRatIntervalReal I₁ ≤ ofRatIntervalReal I₂) :
    ofRatIntervalReal I₁.neg ≤ ofRatIntervalReal I₂.neg := by
  simpa only [ofRatIntervalReal_neg] using neg_mono hI

/-- Real-interval inclusion monotonicity for `RatInterval.sub`. -/
theorem ofRatIntervalReal_sub_mono {I₁ I₂ J₁ J₂ : RatInterval}
    (hI : ofRatIntervalReal I₁ ≤ ofRatIntervalReal I₂)
    (hJ : ofRatIntervalReal J₁ ≤ ofRatIntervalReal J₂) :
    ofRatIntervalReal (I₁.sub J₁) ≤ ofRatIntervalReal (I₂.sub J₂) := by
  simpa only [ofRatIntervalReal_sub] using sub_mono hI hJ

/-- Real-interval inclusion monotonicity for `ratIntervalSmul`. -/
theorem ofRatIntervalReal_smul_mono (c : ℚ) {I₁ I₂ : RatInterval}
    (hI : ofRatIntervalReal I₁ ≤ ofRatIntervalReal I₂) :
    ofRatIntervalReal (ratIntervalSmul c I₁) ≤ ofRatIntervalReal (ratIntervalSmul c I₂) := by
  simpa only [ofRatIntervalReal_smul] using smul_mono (c : ℝ) hI

/-- Real-interval inclusion monotonicity for `RatInterval.mul`. -/
theorem ofRatIntervalReal_mul_mono {I₁ I₂ J₁ J₂ : RatInterval}
    (hI : ofRatIntervalReal I₁ ≤ ofRatIntervalReal I₂)
    (hJ : ofRatIntervalReal J₁ ≤ ofRatIntervalReal J₂) :
    ofRatIntervalReal (I₁.mul J₁) ≤ ofRatIntervalReal (I₂.mul J₂) := by
  simpa only [ofRatIntervalReal_mul] using mul_mono hI hJ

/-- Real-interval inclusion monotonicity for `RatInterval.pow`. -/
theorem ofRatIntervalReal_pow_mono {I₁ I₂ : RatInterval}
    (hI : ofRatIntervalReal I₁ ≤ ofRatIntervalReal I₂) (k : ℕ) :
    ofRatIntervalReal (I₁.pow k) ≤ ofRatIntervalReal (I₂.pow k) := by
  simpa only [ofRatIntervalReal_pow] using pow_mono hI k

/-- Real solution set of `I.mem` coincides with the carrier set of `ofRatIntervalReal I`. -/
theorem setOf_mem_eq_coe_ofRatIntervalReal (I : RatInterval) :
    {x : ℝ | I.mem x} = (ofRatIntervalReal I : Set ℝ) := by
  ext x; simp [mem_ofRatIntervalReal_iff]

/-- Exact Minkowski sum identity for `RatInterval.add`. -/
theorem setOf_mem_add_eq_image2 (I J : RatInterval) :
    {z : ℝ | (I.add J).mem z} = Set.image2 (· + ·) {x : ℝ | I.mem x} {y : ℝ | J.mem y} := by
  simp only [setOf_mem_eq_coe_ofRatIntervalReal, ofRatIntervalReal_add]
  exact coe_add_eq_image2 _ _

/-- Exact pointwise negation image identity for `RatInterval.neg`. -/
theorem setOf_mem_neg_eq_image (I : RatInterval) :
    {z : ℝ | I.neg.mem z} = Neg.neg '' {x : ℝ | I.mem x} := by
  simp only [setOf_mem_eq_coe_ofRatIntervalReal, ofRatIntervalReal_neg]
  exact coe_neg_eq_image _

/-- Exact Minkowski difference identity for `RatInterval.sub`. -/
theorem setOf_mem_sub_eq_image2 (I J : RatInterval) :
    {z : ℝ | (I.sub J).mem z} = Set.image2 (· - ·) {x : ℝ | I.mem x} {y : ℝ | J.mem y} := by
  simp only [setOf_mem_eq_coe_ofRatIntervalReal, ofRatIntervalReal_sub]
  exact coe_sub_eq_image2 _ _

/-- Exact pointwise scalar multiplication image identity for `ratIntervalSmul`. -/
theorem setOf_mem_smul_eq_image (c : ℚ) (I : RatInterval) :
    {z : ℝ | (ratIntervalSmul c I).mem z} = (fun x : ℝ ↦ (c : ℝ) * x) '' {x : ℝ | I.mem x} := by
  simp only [setOf_mem_eq_coe_ofRatIntervalReal, ofRatIntervalReal_smul]
  exact coe_smul_eq_image (c : ℝ) _

/-- Exact pointwise product image identity for `RatInterval.mul`. -/
theorem setOf_mem_mul_eq_image2 (I J : RatInterval) :
    {z : ℝ | (I.mul J).mem z} = Set.image2 (· * ·) {x : ℝ | I.mem x} {y : ℝ | J.mem y} := by
  simp only [setOf_mem_eq_coe_ofRatIntervalReal, ofRatIntervalReal_mul]
  exact coe_mul_eq_image2 _ _

end PaperLib
