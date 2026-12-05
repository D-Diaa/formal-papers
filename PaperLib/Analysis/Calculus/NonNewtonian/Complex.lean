module

public import PaperLib.Analysis.Calculus.NonNewtonian.Arithmetic

/-!
# Tekin--Başar Non-Newtonian Star-Complex Field and Non-Newtonian Metric Spaces

This module formalizes under standard Lean axioms the Tekin--Başar--Kadak non-Newtonian
`★`-complex field `PaperLib.NonNewtonianComplex α β` (`ℂ(N) = ℝ_α × ℝ_β`) for arbitrary injective
generators `α, β : ℝ ↪ ℝ`, its `ℝ_β`-valued norm `PaperLib.NonNewtonianComplex.nnNorm`, its
diamond-free `NormedField`, `DenselyNormedField`, `CompleteSpace`, `ProperSpace`, and `CStarRing`
structures induced via the canonical `★`-ring isomorphism
`PaperLib.NonNewtonianComplex.toComplex : PaperLib.NonNewtonianComplex α β ≃⋆+* ℂ`, and the
general `ℝ_β`-valued metric space interface `PaperLib.NonNewtonianDist` /
`PaperLib.IsNonNewtonianMetricSpace`.

## Main definitions

* `PaperLib.NonNewtonianComplex`, `PaperLib.NonNewtonianComplex.ofRealPair`,
  `PaperLib.NonNewtonianComplex.ofComplex`, `PaperLib.NonNewtonianComplex.toComplexFun`,
  `PaperLib.NonNewtonianComplex.equivComplex`: the product carrier
  `PaperLib.NonNewtonianReal α × PaperLib.NonNewtonianReal β`, canonical maps to and from `ℂ`, and
  bundled equivalence `PaperLib.NonNewtonianComplex α β ≃ ℂ`.
* `PaperLib.NonNewtonianComplex.I`, `PaperLib.NonNewtonianComplex.instField`,
  `PaperLib.NonNewtonianComplex.instStarRing`, `PaperLib.NonNewtonianComplex.instCharZero`,
  `PaperLib.NonNewtonianComplex.toComplex`, `PaperLib.NonNewtonianComplex.ofComplexEquiv`,
  `PaperLib.NonNewtonianComplex.ofNNReal`: Tekin--Başar algebraic and involution structure.
* `PaperLib.NonNewtonianComplex.nnNorm`, `PaperLib.NonNewtonianComplex.instNormedField`,
  `PaperLib.NonNewtonianComplex.instDenselyNormedField`,
  `PaperLib.NonNewtonianComplex.instCompleteSpace`,
  `PaperLib.NonNewtonianComplex.instProperSpace`, `PaperLib.NonNewtonianComplex.instCStarRing`:
  `PaperLib.NonNewtonianReal β`-valued norm and induced analytic structures.
* `PaperLib.NonNewtonianDist`, `PaperLib.nnDist`, `PaperLib.IsNonNewtonianMetricSpace`,
  `PaperLib.IsNonNewtonianMetricSpace.toMetricSpace`,
  `PaperLib.NonNewtonianComplex.instNonNewtonianDist`,
  `PaperLib.NonNewtonianComplex.instIsNonNewtonianMetricSpace`: general non-Newtonian
  `ℝ_β`-valued metric space interface and canonical instance on `ℂ(N)`.

## Main results

* `PaperLib.NonNewtonianComplex.eq_re_add_I_mul_im`,
  `PaperLib.NonNewtonianComplex.star_eq_self_iff`, `PaperLib.NonNewtonianComplex.star_div'`:
  Cartesian decomposition and `★`-involution identities.
* `PaperLib.NonNewtonianComplex.isometry_toComplex`,
  `PaperLib.NonNewtonianComplex.isometry_ofComplex`,
  `PaperLib.NonNewtonianComplex.nnNorm_mul_star_self`,
  `PaperLib.NonNewtonianComplex.nnNorm_star_mul_self`,
  `PaperLib.NonNewtonianComplex.tendsto_iff_nnNorm_sub_lt`,
  `PaperLib.NonNewtonianComplex.cauchySeq_iff_nnNorm_sub_lt`,
  `PaperLib.NonNewtonianComplex.summable_of_nnNorm_summable`: isometry, `C*`-norm identities,
  `N`-convergence, `N`-Cauchyness, and `β`-summability in `ℂ(N)`.
* `PaperLib.IsNonNewtonianMetricSpace.isNonNewtonianMetricSpace_iff_real`,
  `PaperLib.NonNewtonianComplex.complete_of_nnDist_cauchy`: real-metric equivalence and
  `N`-completeness of `ℂ(N)`.
* `PaperLib.NonNewtonianComplex.idGenerator_three_add_four_mul_I`,
  `PaperLib.NonNewtonianComplex.expGenerator_three_add_four_mul_I`,
  `PaperLib.NonNewtonianComplex.bigeometric_three_add_four_mul_I`: concrete calculus witnesses.

## References

* M. Grossman and R. Katz, *Non-Newtonian Calculus*, Lee Press, Pigeon Cove, MA, 1972.
* A. Uzer, *Multiplicative type complex calculus as an alternative to the classical calculus*,
  Computers and Mathematics with Applications (2010), `doi:10.1016/j.camwa.2010.08.089`.
* S. Tekin and F. Başar, *Certain Sequence Spaces over the Non-Newtonian Complex Field*,
  Abstract and Applied Analysis (2013), Art. ID 739319, `doi:10.1155/2013/739319`.
* A. F. Çakmak and F. Başar, *Certain Spaces of Functions over the Field of Non-Newtonian
  Complex Numbers*, Abstract and Applied Analysis (2014), Art. ID 236124,
  `doi:10.1155/2014/236124`.
* U. Kadak, *Determination of the Köthe–Toeplitz duals over the non-Newtonian complex field*,
  The Scientific World Journal (2014), Art. ID 438924.
-/

public section

open Filter
open scoped Topology

namespace PaperLib

/-- A non-Newtonian `★`-complex number in the `(α, β)`-calculus `ℂ(N) = ℝ_α × ℝ_β`,
consisting of an `α`-real coordinate `re` and a `β`-real coordinate `im`. -/
@[ext]
structure NonNewtonianComplex (α β : ℝ ↪ ℝ) where
  /-- The `α`-real part in `NonNewtonianReal α`. -/
  re : NonNewtonianReal α
  /-- The `β`-imaginary part in `NonNewtonianReal β`. -/
  im : NonNewtonianReal β

namespace NonNewtonianComplex

/-! ### 1. Carrier, Canonical Maps, and Equivalence with `ℂ` -/

section Core

/-- Construct a non-Newtonian complex number from a pair `(a, b) ∈ ℝ_α × ℝ_β`. -/
def ofRealPair {α β : ℝ ↪ ℝ} (a : NonNewtonianReal α) (b : NonNewtonianReal β) :
    NonNewtonianComplex α β := ⟨a, b⟩

/-- Definitional expansion of `NonNewtonianComplex.ofRealPair`. -/
theorem ofRealPair_def {α β : ℝ ↪ ℝ} (a : NonNewtonianReal α) (b : NonNewtonianReal β) :
    ofRealPair a b = ⟨a, b⟩ := by rfl

@[simp] theorem ofRealPair_re {α β : ℝ ↪ ℝ} (a : NonNewtonianReal α) (b : NonNewtonianReal β) :
    (ofRealPair a b).re = a := by rfl

@[simp] theorem ofRealPair_im {α β : ℝ ↪ ℝ} (a : NonNewtonianReal α) (b : NonNewtonianReal β) :
    (ofRealPair a b).im = b := by rfl

@[simp] theorem ofRealPair_re_im {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    ofRealPair z.re z.im = z := by rfl

/-- Embed `z : ℂ` into `NonNewtonianComplex α β` as `(α(z.re), β(z.im))`. -/
def ofComplex (α β : ℝ ↪ ℝ) (z : ℂ) : NonNewtonianComplex α β :=
  ⟨NonNewtonianReal.ofReal α z.re, NonNewtonianReal.ofReal β z.im⟩

/-- Definitional expansion of `NonNewtonianComplex.ofComplex`. -/
theorem ofComplex_def (α β : ℝ ↪ ℝ) (z : ℂ) :
    ofComplex α β z = ⟨NonNewtonianReal.ofReal α z.re, NonNewtonianReal.ofReal β z.im⟩ := by rfl

@[simp] theorem ofComplex_re (α β : ℝ ↪ ℝ) (z : ℂ) :
    (ofComplex α β z).re = NonNewtonianReal.ofReal α z.re := by rfl

@[simp] theorem ofComplex_im (α β : ℝ ↪ ℝ) (z : ℂ) :
    (ofComplex α β z).im = NonNewtonianReal.ofReal β z.im := by rfl

/-- Project `z : NonNewtonianComplex α β` to `ℂ` via `(α⁻¹ z.re, β⁻¹ z.im)`. -/
noncomputable def toComplexFun {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) : ℂ :=
  ⟨z.re.toReal, z.im.toReal⟩

/-- Definitional expansion of `NonNewtonianComplex.toComplexFun`. -/
theorem toComplexFun_def {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z.toComplexFun = ⟨z.re.toReal, z.im.toReal⟩ := by rfl

@[simp] theorem toComplexFun_re {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z.toComplexFun.re = z.re.toReal := by rfl

@[simp] theorem toComplexFun_im {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z.toComplexFun.im = z.im.toReal := by rfl

@[simp] theorem toComplexFun_ofComplex (α β : ℝ ↪ ℝ) (z : ℂ) :
    (ofComplex α β z).toComplexFun = z := by apply Complex.ext <;> simp

@[simp] theorem ofComplex_toComplexFun (α β : ℝ ↪ ℝ) (z : NonNewtonianComplex α β) :
    ofComplex α β z.toComplexFun = z := by ext <;> simp

/-- `ofComplex α β` is injective. -/
theorem ofComplex_injective (α β : ℝ ↪ ℝ) : Function.Injective (ofComplex α β) := fun _ _ h ↦ by
  simpa using congrArg toComplexFun h

@[simp] theorem ofComplex_inj (α β : ℝ ↪ ℝ) {z w : ℂ} :
    ofComplex α β z = ofComplex α β w ↔ z = w := (ofComplex_injective α β).eq_iff

/-- `ofComplex α β` is surjective. -/
theorem ofComplex_surjective (α β : ℝ ↪ ℝ) : Function.Surjective (ofComplex α β) :=
  fun z ↦ ⟨z.toComplexFun, ofComplex_toComplexFun α β z⟩

/-- `toComplexFun` is injective on `NonNewtonianComplex α β`. -/
theorem toComplexFun_injective (α β : ℝ ↪ ℝ) :
    Function.Injective (toComplexFun (α := α) (β := β)) := fun z w h ↦ by
  rw [← ofComplex_toComplexFun α β z, ← ofComplex_toComplexFun α β w, h]

@[simp] theorem toComplexFun_inj {α β : ℝ ↪ ℝ} {z w : NonNewtonianComplex α β} :
    z.toComplexFun = w.toComplexFun ↔ z = w := (toComplexFun_injective α β).eq_iff

/-- `toComplexFun` is surjective onto `ℂ`. -/
theorem toComplexFun_surjective (α β : ℝ ↪ ℝ) :
    Function.Surjective (toComplexFun (α := α) (β := β)) :=
  fun z ↦ ⟨ofComplex α β z, toComplexFun_ofComplex α β z⟩

/-- The canonical bijection between `NonNewtonianComplex α β` and `ℂ`. -/
noncomputable def equivComplex (α β : ℝ ↪ ℝ) : NonNewtonianComplex α β ≃ ℂ where
  toFun := toComplexFun
  invFun := ofComplex α β
  left_inv := ofComplex_toComplexFun α β
  right_inv := toComplexFun_ofComplex α β

@[simp] theorem equivComplex_apply (α β : ℝ ↪ ℝ) (z : NonNewtonianComplex α β) :
    equivComplex α β z = z.toComplexFun := by rfl

@[simp] theorem equivComplex_symm_apply (α β : ℝ ↪ ℝ) (z : ℂ) :
    (equivComplex α β).symm z = ofComplex α β z := by rfl

end Core

/-! ### 2. Tekin--Başar Arithmetic, Conjugation, Field, and Star-Ring Structure -/

section Arithmetic

/-- The zero element `0_{\mathbb{C}(N)} = (\dot{0}, \ddot{0})`. -/
instance instZero (α β : ℝ ↪ ℝ) : Zero (NonNewtonianComplex α β) where zero := ⟨0, 0⟩

/-- The multiplicative identity `1_{\mathbb{C}(N)} = (\dot{1}, \ddot{0})`. -/
instance instOne (α β : ℝ ↪ ℝ) : One (NonNewtonianComplex α β) where one := ⟨1, 0⟩

/-- The imaginary unit `i_{\mathbb{C}(N)} = (\dot{0}, \ddot{1})`. -/
def I (α β : ℝ ↪ ℝ) : NonNewtonianComplex α β := ⟨0, 1⟩

/-- Definitional expansion of `NonNewtonianComplex.I`. -/
theorem I_def (α β : ℝ ↪ ℝ) : I α β = ⟨0, 1⟩ := by rfl

/-- Tekin--Başar non-Newtonian complex addition. -/
noncomputable instance instAdd (α β : ℝ ↪ ℝ) : Add (NonNewtonianComplex α β) where
  add z w := ⟨z.re + w.re, z.im + w.im⟩

/-- Tekin--Başar non-Newtonian complex negation. -/
noncomputable instance instNeg (α β : ℝ ↪ ℝ) : Neg (NonNewtonianComplex α β) where
  neg z := ⟨-z.re, -z.im⟩

/-- Tekin--Başar non-Newtonian complex subtraction. -/
noncomputable instance instSub (α β : ℝ ↪ ℝ) : Sub (NonNewtonianComplex α β) where
  sub z w := ⟨z.re - w.re, z.im - w.im⟩

/-- Tekin--Başar non-Newtonian complex multiplication. -/
noncomputable instance instMul (α β : ℝ ↪ ℝ) : Mul (NonNewtonianComplex α β) where
  mul z w :=
    ⟨NonNewtonianReal.ofReal α (z.re.toReal * w.re.toReal - z.im.toReal * w.im.toReal),
      NonNewtonianReal.ofReal β (z.re.toReal * w.im.toReal + z.im.toReal * w.re.toReal)⟩

/-- Tekin--Başar non-Newtonian complex multiplicative inverse. -/
noncomputable instance instInv (α β : ℝ ↪ ℝ) : Inv (NonNewtonianComplex α β) where
  inv z :=
    ⟨NonNewtonianReal.ofReal α (z.re.toReal / (z.re.toReal ^ 2 + z.im.toReal ^ 2)),
      NonNewtonianReal.ofReal β (-z.im.toReal / (z.re.toReal ^ 2 + z.im.toReal ^ 2))⟩

/-- Tekin--Başar non-Newtonian complex division. -/
noncomputable instance instDiv (α β : ℝ ↪ ℝ) : Div (NonNewtonianComplex α β) where
  div z w :=
    ⟨NonNewtonianReal.ofReal α
        ((z.re.toReal * w.re.toReal + z.im.toReal * w.im.toReal) /
          (w.re.toReal ^ 2 + w.im.toReal ^ 2)),
      NonNewtonianReal.ofReal β
        ((z.im.toReal * w.re.toReal - z.re.toReal * w.im.toReal) /
          (w.re.toReal ^ 2 + w.im.toReal ^ 2))⟩

/-- Kadak non-Newtonian complex conjugation `star z = (z.re, \ddot{-} z.im)`. -/
noncomputable instance instStar (α β : ℝ ↪ ℝ) : Star (NonNewtonianComplex α β) where
  star z := ⟨z.re, -z.im⟩

/-- Natural-number cast into `NonNewtonianComplex α β`. -/
instance instNatCast (α β : ℝ ↪ ℝ) : NatCast (NonNewtonianComplex α β) where natCast n := ⟨n, 0⟩

/-- Integer cast into `NonNewtonianComplex α β`. -/
instance instIntCast (α β : ℝ ↪ ℝ) : IntCast (NonNewtonianComplex α β) where intCast n := ⟨n, 0⟩

/-- Nonnegative rational cast into `NonNewtonianComplex α β`. -/
instance instNNRatCast (α β : ℝ ↪ ℝ) : NNRatCast (NonNewtonianComplex α β) where
  nnratCast q := ⟨q, 0⟩

/-- Rational cast into `NonNewtonianComplex α β`. -/
instance instRatCast (α β : ℝ ↪ ℝ) : RatCast (NonNewtonianComplex α β) where ratCast q := ⟨q, 0⟩

/-- Natural-number powers in `NonNewtonianComplex α β`. -/
noncomputable instance instPowNat (α β : ℝ ↪ ℝ) : Pow (NonNewtonianComplex α β) ℕ where
  pow z n := ofComplex α β (z.toComplexFun ^ n)

/-- Integer powers in `NonNewtonianComplex α β`. -/
noncomputable instance instPowInt (α β : ℝ ↪ ℝ) : Pow (NonNewtonianComplex α β) ℤ where
  pow z n := ofComplex α β (z.toComplexFun ^ n)

/-- Natural scalar multiplication in `NonNewtonianComplex α β`. -/
noncomputable instance instSMulNat (α β : ℝ ↪ ℝ) : SMul ℕ (NonNewtonianComplex α β) where
  smul n z := ⟨n • z.re, n • z.im⟩

/-- Integer scalar multiplication in `NonNewtonianComplex α β`. -/
noncomputable instance instSMulInt (α β : ℝ ↪ ℝ) : SMul ℤ (NonNewtonianComplex α β) where
  smul n z := ⟨n • z.re, n • z.im⟩

/-- Nonnegative rational scalar multiplication in `NonNewtonianComplex α β`. -/
noncomputable instance instSMulNNRat (α β : ℝ ↪ ℝ) : SMul ℚ≥0 (NonNewtonianComplex α β) where
  smul q z := ⟨q • z.re, q • z.im⟩

/-- Rational scalar multiplication in `NonNewtonianComplex α β`. -/
noncomputable instance instSMulRat (α β : ℝ ↪ ℝ) : SMul ℚ (NonNewtonianComplex α β) where
  smul q z := ⟨q • z.re, q • z.im⟩

@[simp] theorem zero_re (α β : ℝ ↪ ℝ) : (0 : NonNewtonianComplex α β).re = 0 := by rfl

@[simp] theorem zero_im (α β : ℝ ↪ ℝ) : (0 : NonNewtonianComplex α β).im = 0 := by rfl

@[simp] theorem one_re (α β : ℝ ↪ ℝ) : (1 : NonNewtonianComplex α β).re = 1 := by rfl

@[simp] theorem one_im (α β : ℝ ↪ ℝ) : (1 : NonNewtonianComplex α β).im = 0 := by rfl

@[simp] theorem I_re (α β : ℝ ↪ ℝ) : (I α β).re = 0 := by rfl

@[simp] theorem I_im (α β : ℝ ↪ ℝ) : (I α β).im = 1 := by rfl

@[simp] theorem add_re {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z + w).re = z.re + w.re := by rfl

@[simp] theorem add_im {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z + w).im = z.im + w.im := by rfl

@[simp] theorem neg_re {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (-z).re = -z.re := by rfl

@[simp] theorem neg_im {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (-z).im = -z.im := by rfl

@[simp] theorem sub_re {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z - w).re = z.re - w.re := by rfl

@[simp] theorem sub_im {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z - w).im = z.im - w.im := by rfl

@[simp] theorem star_re {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (star z).re = z.re := by rfl

@[simp] theorem star_im {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (star z).im = -z.im := by rfl

@[simp] theorem natCast_re (α β : ℝ ↪ ℝ) (n : ℕ) : (n : NonNewtonianComplex α β).re = n := by rfl

@[simp] theorem natCast_im (α β : ℝ ↪ ℝ) (n : ℕ) : (n : NonNewtonianComplex α β).im = 0 := by rfl

@[simp] theorem intCast_re (α β : ℝ ↪ ℝ) (n : ℤ) : (n : NonNewtonianComplex α β).re = n := by rfl

@[simp] theorem intCast_im (α β : ℝ ↪ ℝ) (n : ℤ) : (n : NonNewtonianComplex α β).im = 0 := by rfl

@[simp] theorem nnratCast_re (α β : ℝ ↪ ℝ) (q : ℚ≥0) :
    (q : NonNewtonianComplex α β).re = q := by rfl

@[simp] theorem nnratCast_im (α β : ℝ ↪ ℝ) (q : ℚ≥0) :
    (q : NonNewtonianComplex α β).im = 0 := by rfl

@[simp] theorem ratCast_re (α β : ℝ ↪ ℝ) (q : ℚ) : (q : NonNewtonianComplex α β).re = q := by rfl

@[simp] theorem ratCast_im (α β : ℝ ↪ ℝ) (q : ℚ) : (q : NonNewtonianComplex α β).im = 0 := by rfl

/-- Real part of a product in `NonNewtonianComplex α β` expressed in `NonNewtonianReal α` via
`NonNewtonianReal.iota`. -/
@[simp]
theorem mul_re {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z * w).re =
      z.re * w.re - NonNewtonianReal.iota β α z.im * NonNewtonianReal.iota β α w.im := by
  ext
  simp [show (z * w).re = NonNewtonianReal.ofReal α
    (z.re.toReal * w.re.toReal - z.im.toReal * w.im.toReal) from rfl]

/-- Imaginary part of a product in `NonNewtonianComplex α β` expressed in `NonNewtonianReal β` via
`NonNewtonianReal.iota`. -/
@[simp]
theorem mul_im {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z * w).im =
      NonNewtonianReal.iota α β z.re * w.im + z.im * NonNewtonianReal.iota α β w.re := by
  ext
  simp [show (z * w).im = NonNewtonianReal.ofReal β
    (z.re.toReal * w.im.toReal + z.im.toReal * w.re.toReal) from rfl]

/-- Explicit `ofReal` formula for the real part of a product. -/
theorem mul_re_ofReal {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z * w).re =
      NonNewtonianReal.ofReal α (z.re.toReal * w.re.toReal - z.im.toReal * w.im.toReal) := by rfl

/-- Explicit `ofReal` formula for the imaginary part of a product. -/
theorem mul_im_ofReal {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z * w).im =
      NonNewtonianReal.ofReal β (z.re.toReal * w.im.toReal + z.im.toReal * w.re.toReal) := by rfl

/-- `toComplexFun` maps `0` to `0`. -/
theorem toComplexFun_zero {α β : ℝ ↪ ℝ} : (0 : NonNewtonianComplex α β).toComplexFun = 0 := by
  apply Complex.ext <;> simp

/-- `toComplexFun` maps `1` to `1`. -/
theorem toComplexFun_one {α β : ℝ ↪ ℝ} : (1 : NonNewtonianComplex α β).toComplexFun = 1 := by
  apply Complex.ext <;> simp

/-- `toComplexFun` preserves addition. -/
theorem toComplexFun_add {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z + w).toComplexFun = z.toComplexFun + w.toComplexFun := by apply Complex.ext <;> simp

/-- `toComplexFun` preserves negation. -/
theorem toComplexFun_neg {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (-z).toComplexFun = -z.toComplexFun := by apply Complex.ext <;> simp

/-- `toComplexFun` preserves subtraction. -/
theorem toComplexFun_sub {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z - w).toComplexFun = z.toComplexFun - w.toComplexFun := by apply Complex.ext <;> simp

/-- `toComplexFun` preserves multiplication. -/
theorem toComplexFun_mul {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z * w).toComplexFun = z.toComplexFun * w.toComplexFun := by apply Complex.ext <;> simp

/-- `toComplexFun` preserves multiplicative inverses. -/
theorem toComplexFun_inv {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z⁻¹.toComplexFun = z.toComplexFun⁻¹ := by
  have hre : z⁻¹.re = NonNewtonianReal.ofReal α
      (z.re.toReal / (z.re.toReal ^ 2 + z.im.toReal ^ 2)) := rfl
  have him : z⁻¹.im = NonNewtonianReal.ofReal β
      (-z.im.toReal / (z.re.toReal ^ 2 + z.im.toReal ^ 2)) := rfl
  apply Complex.ext <;> simp [hre, him, Complex.normSq_apply, sq]

/-- `toComplexFun` preserves division. -/
theorem toComplexFun_div {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z / w).toComplexFun = z.toComplexFun / w.toComplexFun := by
  have hre : (z / w).re = NonNewtonianReal.ofReal α
      ((z.re.toReal * w.re.toReal + z.im.toReal * w.im.toReal) /
        (w.re.toReal ^ 2 + w.im.toReal ^ 2)) := rfl
  have him : (z / w).im = NonNewtonianReal.ofReal β
      ((z.im.toReal * w.re.toReal - z.re.toReal * w.im.toReal) /
        (w.re.toReal ^ 2 + w.im.toReal ^ 2)) := rfl
  apply Complex.ext <;>
    simp [hre, him, Complex.div_re, Complex.div_im, Complex.normSq_apply, sq, add_div, sub_div]

/-- `toComplexFun` preserves complex conjugation `star`. -/
theorem toComplexFun_star {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (star z).toComplexFun = star z.toComplexFun := by apply Complex.ext <;> simp

/-- `toComplexFun` preserves `ℕ`-scalar multiplication. -/
theorem toComplexFun_nsmul {α β : ℝ ↪ ℝ} (n : ℕ) (z : NonNewtonianComplex α β) :
    (n • z).toComplexFun = n • z.toComplexFun := by
  apply Complex.ext <;>
    simp [show (n • z).re = n • z.re from rfl, show (n • z).im = n • z.im from rfl]

/-- `toComplexFun` preserves `ℤ`-scalar multiplication. -/
theorem toComplexFun_zsmul {α β : ℝ ↪ ℝ} (n : ℤ) (z : NonNewtonianComplex α β) :
    (n • z).toComplexFun = n • z.toComplexFun := by
  apply Complex.ext <;>
    simp [show (n • z).re = n • z.re from rfl, show (n • z).im = n • z.im from rfl]

/-- `toComplexFun` preserves `ℚ≥0`-scalar multiplication. -/
theorem toComplexFun_nnqsmul {α β : ℝ ↪ ℝ} (q : ℚ≥0) (z : NonNewtonianComplex α β) :
    (q • z).toComplexFun = q • z.toComplexFun := by
  apply Complex.ext <;>
    simp [show (q • z).re = q • z.re from rfl, show (q • z).im = q • z.im from rfl]

/-- `toComplexFun` preserves `ℚ`-scalar multiplication. -/
theorem toComplexFun_qsmul {α β : ℝ ↪ ℝ} (q : ℚ) (z : NonNewtonianComplex α β) :
    (q • z).toComplexFun = q • z.toComplexFun := by
  apply Complex.ext <;>
    simp [show (q • z).re = q • z.re from rfl, show (q • z).im = q • z.im from rfl]

/-- `toComplexFun` preserves `ℕ`-powers. -/
theorem toComplexFun_pow {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) (n : ℕ) :
    (z ^ n).toComplexFun = z.toComplexFun ^ n := toComplexFun_ofComplex α β _

/-- `toComplexFun` preserves `ℤ`-powers. -/
theorem toComplexFun_zpow {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) (n : ℤ) :
    (z ^ n).toComplexFun = z.toComplexFun ^ n := toComplexFun_ofComplex α β _

/-- `toComplexFun` preserves natural-number casts. -/
theorem toComplexFun_natCast (α β : ℝ ↪ ℝ) (n : ℕ) :
    (n : NonNewtonianComplex α β).toComplexFun = n := by apply Complex.ext <;> simp

/-- `toComplexFun` preserves integer casts. -/
theorem toComplexFun_intCast (α β : ℝ ↪ ℝ) (n : ℤ) :
    (n : NonNewtonianComplex α β).toComplexFun = n := by apply Complex.ext <;> simp

/-- `toComplexFun` preserves nonnegative rational casts. -/
theorem toComplexFun_nnratCast (α β : ℝ ↪ ℝ) (q : ℚ≥0) :
    (q : NonNewtonianComplex α β).toComplexFun = q := by apply Complex.ext <;> simp

/-- `toComplexFun` preserves rational casts. -/
theorem toComplexFun_ratCast (α β : ℝ ↪ ℝ) (q : ℚ) :
    (q : NonNewtonianComplex α β).toComplexFun = q := by apply Complex.ext <;> simp

/-- The transported field structure on `NonNewtonianComplex α β` using the explicit Tekin--Başar
operations. -/
noncomputable instance instField (α β : ℝ ↪ ℝ) : Field (NonNewtonianComplex α β) :=
  (toComplexFun_injective α β).field toComplexFun
    toComplexFun_zero toComplexFun_one toComplexFun_add toComplexFun_mul
    toComplexFun_neg toComplexFun_sub toComplexFun_inv toComplexFun_div
    toComplexFun_nsmul toComplexFun_zsmul toComplexFun_nnqsmul toComplexFun_qsmul
    toComplexFun_pow toComplexFun_zpow
    (toComplexFun_natCast α β) (toComplexFun_intCast α β)
    (toComplexFun_nnratCast α β) (toComplexFun_ratCast α β)

/-- The transported `StarRing` structure on `NonNewtonianComplex α β` given by Kadak conjugation
`star z = ⟨z.re, -z.im⟩`. -/
noncomputable instance instStarRing (α β : ℝ ↪ ℝ) : StarRing (NonNewtonianComplex α β) :=
  (toComplexFun_injective α β).starRing toComplexFun
    toComplexFun_star toComplexFun_add toComplexFun_mul

/-- `NonNewtonianComplex α β` has characteristic zero. -/
instance instCharZero (α β : ℝ ↪ ℝ) : CharZero (NonNewtonianComplex α β) :=
  charZero_of_inj_zero fun n hn ↦ by
    have h' := congrArg (equivComplex α β) hn
    rwa [equivComplex_apply, toComplexFun_natCast, equivComplex_apply, toComplexFun_zero,
      Nat.cast_eq_zero] at h'

/-- The canonical `★`-ring isomorphism `NonNewtonianComplex α β ≃⋆+* ℂ`. -/
noncomputable def toComplex (α β : ℝ ↪ ℝ) : NonNewtonianComplex α β ≃⋆+* ℂ where
  toEquiv := equivComplex α β
  map_mul' := toComplexFun_mul
  map_add' := toComplexFun_add
  map_star' := toComplexFun_star

/-- The canonical `★`-ring isomorphism `ℂ ≃⋆+* NonNewtonianComplex α β`, inverse to `toComplex`. -/
noncomputable def ofComplexEquiv (α β : ℝ ↪ ℝ) : ℂ ≃⋆+* NonNewtonianComplex α β :=
  (toComplex α β).symm

/-- `toComplex α β` acts as `toComplexFun`. -/
theorem toComplex_apply (α β : ℝ ↪ ℝ) (z : NonNewtonianComplex α β) :
    toComplex α β z = z.toComplexFun := by rfl

/-- `ofComplexEquiv α β` acts as `ofComplex α β`. -/
theorem ofComplexEquiv_apply (α β : ℝ ↪ ℝ) (z : ℂ) :
    ofComplexEquiv α β z = ofComplex α β z := by rfl

/-- `toComplex α β` is injective. -/
theorem toComplex_injective (α β : ℝ ↪ ℝ) : Function.Injective (toComplex α β) :=
  (toComplex α β).injective

@[simp] theorem toComplex_symm (α β : ℝ ↪ ℝ) : (toComplex α β).symm = ofComplexEquiv α β := by rfl

@[simp] theorem ofComplexEquiv_symm (α β : ℝ ↪ ℝ) :
    (ofComplexEquiv α β).symm = toComplex α β := by rfl

@[simp] theorem toComplex_zero (α β : ℝ ↪ ℝ) : toComplex α β 0 = 0 := map_zero (toComplex α β)

@[simp] theorem toComplex_one (α β : ℝ ↪ ℝ) : toComplex α β 1 = 1 := map_one (toComplex α β)

@[simp] theorem toComplex_I (α β : ℝ ↪ ℝ) : toComplex α β (I α β) = Complex.I := by
  apply Complex.ext <;> simp [toComplex_apply]

@[simp] theorem toComplex_add {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    toComplex α β (z + w) = toComplex α β z + toComplex α β w := map_add (toComplex α β) z w

@[simp] theorem toComplex_sub {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    toComplex α β (z - w) = toComplex α β z - toComplex α β w := map_sub (toComplex α β) z w

@[simp] theorem toComplex_neg {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    toComplex α β (-z) = -toComplex α β z := map_neg (toComplex α β) z

@[simp] theorem toComplex_mul {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    toComplex α β (z * w) = toComplex α β z * toComplex α β w := map_mul (toComplex α β) z w

@[simp 1100] theorem toComplex_inv {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    toComplex α β z⁻¹ = (toComplex α β z)⁻¹ := map_inv₀ (toComplex α β) z

@[simp 1100] theorem toComplex_div {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    toComplex α β (z / w) = toComplex α β z / toComplex α β w := map_div₀ (toComplex α β) z w

@[simp] theorem toComplex_star {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    toComplex α β (star z) = star (toComplex α β z) := map_star (toComplex α β) z

@[simp] theorem toComplex_re {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (toComplex α β z).re = z.re.toReal := by rfl

@[simp] theorem toComplex_im {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (toComplex α β z).im = z.im.toReal := by rfl

@[simp] theorem toComplex_ofComplex (α β : ℝ ↪ ℝ) (z : ℂ) :
    toComplex α β (ofComplex α β z) = z := by exact toComplexFun_ofComplex α β z

@[simp] theorem ofComplex_toComplex (α β : ℝ ↪ ℝ) (z : NonNewtonianComplex α β) :
    ofComplex α β (toComplex α β z) = z := by exact ofComplex_toComplexFun α β z

@[simp] theorem ofComplexEquiv_toComplex (α β : ℝ ↪ ℝ) (z : NonNewtonianComplex α β) :
    ofComplexEquiv α β (toComplex α β z) = z := by exact ofComplex_toComplexFun α β z

@[simp] theorem toComplex_ofComplexEquiv (α β : ℝ ↪ ℝ) (z : ℂ) :
    toComplex α β (ofComplexEquiv α β z) = z := by exact toComplexFun_ofComplex α β z

@[simp 1100] theorem toComplex_natCast (α β : ℝ ↪ ℝ) (n : ℕ) :
    toComplex α β (n : NonNewtonianComplex α β) = n := map_natCast (toComplex α β) n

@[simp 1100] theorem toComplex_intCast (α β : ℝ ↪ ℝ) (n : ℤ) :
    toComplex α β (n : NonNewtonianComplex α β) = n := map_intCast (toComplex α β) n

@[simp 1100] theorem toComplex_ratCast (α β : ℝ ↪ ℝ) (q : ℚ) :
    toComplex α β (q : NonNewtonianComplex α β) = q := map_ratCast (toComplex α β) q

@[simp] theorem toComplex_ofNat (α β : ℝ ↪ ℝ) (n : ℕ) [n.AtLeastTwo] :
    toComplex α β (ofNat(n) : NonNewtonianComplex α β) = OfNat.ofNat n := toComplex_natCast α β n

@[simp] theorem I_mul_I (α β : ℝ ↪ ℝ) : I α β * I α β = -1 := by
  apply toComplex_injective α β; simp

@[simp] theorem I_sq (α β : ℝ ↪ ℝ) : I α β ^ 2 = -1 := by rw [sq, I_mul_I]

@[simp] theorem I_ne_zero (α β : ℝ ↪ ℝ) : I α β ≠ 0 := fun h ↦ by
  have h1 := congrArg (toComplex α β) h
  simp at h1

@[simp] theorem star_I (α β : ℝ ↪ ℝ) : star (I α β) = -I α β := by
  apply toComplex_injective α β; simp

@[simp] theorem inv_I (α β : ℝ ↪ ℝ) : (I α β)⁻¹ = -I α β := by
  apply toComplex_injective α β; simp

@[simp] theorem div_I {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) : z / I α β = -(z * I α β) := by
  apply toComplex_injective α β; simp

@[simp] theorem re_add_I_mul_im {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (⟨z.re, 0⟩ : NonNewtonianComplex α β) + I α β * ⟨NonNewtonianReal.iota β α z.im, 0⟩ = z := by
  apply toComplex_injective α β
  apply Complex.ext <;> simp

/-- Canonical Cartesian decomposition `z = (z.re, 0) + i * (ι⁻¹(z.im), 0)` in
`NonNewtonianComplex α β`. -/
theorem eq_re_add_I_mul_im {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z = (⟨z.re, 0⟩ : NonNewtonianComplex α β) + I α β * ⟨NonNewtonianReal.iota β α z.im, 0⟩ :=
  (re_add_I_mul_im z).symm

/-- Canonical subfield embedding `NonNewtonianReal α →+* NonNewtonianComplex α β` mapping
`a ↦ (a, \ddot{0})`. -/
noncomputable def ofNNReal (α β : ℝ ↪ ℝ) : NonNewtonianReal α →+* NonNewtonianComplex α β where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by apply toComplex_injective α β; apply Complex.ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp] theorem ofNNReal_apply (α β : ℝ ↪ ℝ) (a : NonNewtonianReal α) :
    ofNNReal α β a = ⟨a, 0⟩ := by rfl

/-- `ofNNReal α β` is injective. -/
theorem ofNNReal_injective (α β : ℝ ↪ ℝ) : Function.Injective (ofNNReal α β) :=
  fun _ _ h ↦ congrArg NonNewtonianComplex.re h

/-- A `★`-complex number is self-conjugate iff its imaginary part vanishes. -/
theorem star_eq_self_iff {α β : ℝ ↪ ℝ} {z : NonNewtonianComplex α β} :
    star z = z ↔ z.im = 0 := by
  constructor
  · intro h
    have him : (-z.im).toReal = z.im.toReal := congrArg (fun w ↦ w.im.toReal) h
    rw [NonNewtonianReal.toReal_neg] at him
    rw [← NonNewtonianReal.toReal_inj, NonNewtonianReal.toReal_zero]
    linarith
  · intro h; ext <;> simp [h]

end Arithmetic

/-! ### 3. Non-Newtonian Norm `nnNorm`, Normed Field, Completeness, Properness, and C*-Ring -/

section Normed

/-- The Tekin--Başar `NonNewtonianReal β`-valued norm on `NonNewtonianComplex α β`, defined by
`√_β((ι(z.re)) ^ 2 + z.im ^ 2)`. -/
noncomputable def nnNorm {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) : NonNewtonianReal β :=
  NonNewtonianReal.nnSqrt (NonNewtonianReal.iota α β z.re ^ 2 + z.im ^ 2)

/-- Definitional expansion of `NonNewtonianComplex.nnNorm`. -/
theorem nnNorm_def {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z.nnNorm = NonNewtonianReal.nnSqrt (NonNewtonianReal.iota α β z.re ^ 2 + z.im ^ 2) := by rfl

/-- Explicit `NonNewtonianReal.ofReal β` evaluation of `nnNorm`. -/
theorem nnNorm_eq_ofReal_sqrt {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z.nnNorm = NonNewtonianReal.ofReal β √(z.re.toReal ^ 2 + z.im.toReal ^ 2) := by
  rw [nnNorm_def, NonNewtonianReal.nnSqrt_def]; simp

@[simp] theorem toReal_nnNorm {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z.nnNorm.toReal = ‖toComplex α β z‖ := by
  rw [nnNorm_eq_ofReal_sqrt, NonNewtonianReal.toReal_ofReal, Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- Diamond-free `NormedField` structure on `NonNewtonianComplex α β` induced from `ℂ` along
`toComplex α β`. -/
noncomputable instance instNormedField (α β : ℝ ↪ ℝ) :
    NormedField (NonNewtonianComplex α β) :=
  NormedField.induced (NonNewtonianComplex α β) ℂ
    (toComplex α β).toRingEquiv.toRingHom (toComplex α β).injective

/-- `NonNewtonianComplex α β` is a densely normed field (and hence a
`NontriviallyNormedField`). -/
noncomputable instance instDenselyNormedField (α β : ℝ ↪ ℝ) :
    DenselyNormedField (NonNewtonianComplex α β) where
  lt_norm_lt r₁ r₂ h₀ hr := by
    obtain ⟨w, hw₁, hw₂⟩ := DenselyNormedField.lt_norm_lt (α := ℂ) r₁ r₂ h₀ hr
    refine ⟨ofComplex α β w, ?_⟩
    have hn : ‖ofComplex α β w‖ = ‖w‖ := congrArg norm (toComplex_ofComplex α β w)
    rw [hn]; exact ⟨hw₁, hw₂⟩

/-- The real norm on `NonNewtonianComplex α β` equals `(z.nnNorm).toReal`. -/
theorem norm_eq_toReal_nnNorm {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    ‖z‖ = z.nnNorm.toReal := (toReal_nnNorm z).symm

/-- `z.nnNorm` equals `NonNewtonianReal.ofReal β ‖z‖`. -/
theorem nnNorm_eq_ofReal_norm {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z.nnNorm = NonNewtonianReal.ofReal β ‖z‖ := by ext; simp [norm_eq_toReal_nnNorm]

/-- `toComplex α β : NonNewtonianComplex α β → ℂ` is an isometry. -/
theorem isometry_toComplex (α β : ℝ ↪ ℝ) : Isometry (toComplex α β) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `ofComplex α β : ℂ → NonNewtonianComplex α β` is an isometry. -/
theorem isometry_ofComplex (α β : ℝ ↪ ℝ) : Isometry (ofComplex α β) :=
  Isometry.of_dist_eq fun z w ↦ by
    change dist (toComplex α β (ofComplex α β z)) (toComplex α β (ofComplex α β w)) = dist z w
    simp

/-- `ofComplexEquiv α β : ℂ → NonNewtonianComplex α β` is an isometry. -/
theorem isometry_ofComplexEquiv (α β : ℝ ↪ ℝ) : Isometry (ofComplexEquiv α β) :=
  isometry_ofComplex α β

/-- `NonNewtonianComplex α β` is a complete metric space. -/
instance instCompleteSpace (α β : ℝ ↪ ℝ) : CompleteSpace (NonNewtonianComplex α β) :=
  ((isometry_toComplex α β).isUniformInducing.completeSpace_congr
    (toComplex α β).surjective).2 inferInstance

/-- `NonNewtonianComplex α β` is a proper metric space (every closed ball is compact). -/
instance instProperSpace (α β : ℝ ↪ ℝ) : ProperSpace (NonNewtonianComplex α β) :=
  (isometry_ofComplex α β).antilipschitzWith.properSpace
    (isometry_ofComplex α β).continuous (ofComplex_surjective α β)

/-- `NonNewtonianComplex α β` is a `CStarRing`, satisfying `‖star z * z‖ = ‖z‖ * ‖z‖`. -/
instance instCStarRing (α β : ℝ ↪ ℝ) : CStarRing (NonNewtonianComplex α β) where
  norm_mul_self_le z := by
    change ‖toComplex α β z‖ * ‖toComplex α β z‖ ≤ ‖toComplex α β (star z * z)‖
    rw [toComplex_mul, toComplex_star, CStarRing.norm_star_mul_self]

/-- The `C*`-norm identity `‖star z * z‖ = ‖z‖ * ‖z‖` on `NonNewtonianComplex α β`. -/
theorem norm_star_mul_self {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    ‖star z * z‖ = ‖z‖ * ‖z‖ := CStarRing.norm_star_mul_self

@[simp] theorem nnNorm_nonneg {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) : 0 ≤ z.nnNorm := by
  rw [NonNewtonianReal.le_def, NonNewtonianReal.toReal_zero, toReal_nnNorm]
  exact norm_nonneg _

@[simp] theorem nnNorm_zero (α β : ℝ ↪ ℝ) : (0 : NonNewtonianComplex α β).nnNorm = 0 := by
  simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_one (α β : ℝ ↪ ℝ) : (1 : NonNewtonianComplex α β).nnNorm = 1 := by
  simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_I (α β : ℝ ↪ ℝ) : (I α β).nnNorm = 1 := by
  simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_eq_zero {α β : ℝ ↪ ℝ} {z : NonNewtonianComplex α β} :
    z.nnNorm = 0 ↔ z = 0 := by
  rw [← NonNewtonianReal.toReal_inj, NonNewtonianReal.toReal_zero, toReal_nnNorm, norm_eq_zero,
    map_eq_zero_iff (toComplex α β) (toComplex_injective α β)]

@[simp] theorem nnNorm_pos_iff {α β : ℝ ↪ ℝ} {z : NonNewtonianComplex α β} :
    0 < z.nnNorm ↔ z ≠ 0 := by
  rw [NonNewtonianReal.lt_def, NonNewtonianReal.toReal_zero, toReal_nnNorm, norm_pos_iff, ne_eq,
    map_eq_zero_iff (toComplex α β) (toComplex_injective α β)]

@[simp] theorem nnNorm_neg {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (-z).nnNorm = z.nnNorm := by simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_star {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (star z).nnNorm = z.nnNorm := by simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_mul {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z * w).nnNorm = z.nnNorm * w.nnNorm := by simp [← NonNewtonianReal.toReal_inj]

@[simp 1100] theorem nnNorm_mul_star_self {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (z * star z).nnNorm = z.nnNorm ^ 2 := by rw [nnNorm_mul, nnNorm_star, sq]

@[simp 1100] theorem nnNorm_star_mul_self {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    (star z * z).nnNorm = z.nnNorm ^ 2 := by rw [nnNorm_mul, nnNorm_star, sq]

/-- Relation between `z * star z` and `z.nnNorm ^ 2`:
`z * star z = ⟨NonNewtonianReal.iota β α (z.nnNorm ^ 2), 0⟩`. -/
theorem mul_star_self_eq {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z * star z = ⟨NonNewtonianReal.iota β α (z.nnNorm ^ 2), 0⟩ := by
  apply toComplex_injective α β
  apply Complex.ext
  · simp only [toComplex_mul, toComplex_star, toComplex_re, toComplex_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      NonNewtonianReal.toReal_iota, NonNewtonianReal.toReal_pow, toReal_nnNorm, Complex.norm_def,
      Complex.normSq_apply]
    exact (Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).symm
  · simp [mul_comm]

/-- Relation between `star z * z` and `z.nnNorm ^ 2`:
`star z * z = ⟨NonNewtonianReal.iota β α (z.nnNorm ^ 2), 0⟩`. -/
theorem star_mul_self_eq {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    star z * z = ⟨NonNewtonianReal.iota β α (z.nnNorm ^ 2), 0⟩ := by
  rw [mul_comm, mul_star_self_eq]

/-- Triangle inequality for the `NonNewtonianReal β`-valued norm `nnNorm`. -/
theorem nnNorm_add_le {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z + w).nnNorm ≤ z.nnNorm + w.nnNorm := by
  rw [NonNewtonianReal.le_def, NonNewtonianReal.toReal_add, toReal_nnNorm, toReal_nnNorm,
    toReal_nnNorm, toComplex_add]
  exact norm_add_le _ _

/-- Reverse triangle inequality for `nnNorm` in `NonNewtonianReal β`. -/
theorem abs_nnNorm_sub_nnNorm_le {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    |z.nnNorm - w.nnNorm| ≤ (z - w).nnNorm := by
  rw [NonNewtonianReal.le_def, NonNewtonianReal.toReal_abs, NonNewtonianReal.toReal_sub,
    toReal_nnNorm, toReal_nnNorm, toReal_nnNorm, toComplex_sub]
  exact abs_norm_sub_norm_le _ _

@[simp] theorem nnNorm_inv {α β : ℝ ↪ ℝ} (z : NonNewtonianComplex α β) :
    z⁻¹.nnNorm = z.nnNorm⁻¹ := by simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_div {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (z / w).nnNorm = z.nnNorm / w.nnNorm := by simp [← NonNewtonianReal.toReal_inj]

/-- `★`-conjugation distributes over division in `NonNewtonianComplex α β`. -/
theorem star_div' {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    star (z / w) = star z / star w := star_div₀ z w

/-- Convergence in `NonNewtonianComplex α β` is equivalent to classical convergence of
`toComplex α β`. -/
theorem tendsto_iff_toComplex {α β : ℝ ↪ ℝ} {ι : Type*} {l : Filter ι}
    {z : ι → NonNewtonianComplex α β} {L : NonNewtonianComplex α β} :
    Tendsto z l (𝓝 L) ↔ Tendsto (fun i ↦ toComplex α β (z i)) l (𝓝 (toComplex α β L)) :=
  (isometry_toComplex α β).isEmbedding.tendsto_nhds_iff

/-- Cauchyness in `NonNewtonianComplex α β` is equivalent to classical Cauchyness of
`toComplex α β`. -/
theorem cauchySeq_iff_toComplex {α β : ℝ ↪ ℝ} {ι : Type*} [Preorder ι]
    {z : ι → NonNewtonianComplex α β} :
    CauchySeq z ↔ CauchySeq (fun i ↦ toComplex α β (z i)) := by
  change Cauchy (Filter.map z atTop) ↔ Cauchy (Filter.map (toComplex α β ∘ z) atTop)
  rw [← Filter.map_map]
  exact (isometry_toComplex α β).isUniformInducing.cauchy_map_iff.symm

/-- Convergence in `NonNewtonianComplex α β` is equivalent to coordinatewise convergence in
`NonNewtonianReal α` and `NonNewtonianReal β`. -/
theorem tendsto_iff_re_im {α β : ℝ ↪ ℝ} {ι : Type*} {l : Filter ι}
    {z : ι → NonNewtonianComplex α β} {L : NonNewtonianComplex α β} :
    Tendsto z l (𝓝 L) ↔
      Tendsto (fun i ↦ (z i).re) l (𝓝 L.re) ∧ Tendsto (fun i ↦ (z i).im) l (𝓝 L.im) := by
  rw [tendsto_iff_toComplex, NonNewtonianReal.tendsto_iff_toReal,
    NonNewtonianReal.tendsto_iff_toReal]
  constructor
  · intro h
    exact ⟨by simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h,
      by simpa [Function.comp_def] using (Complex.continuous_im.tendsto _).comp h⟩
  · rintro ⟨hre, him⟩
    rw [Complex.equivRealProdCLM.toHomeomorph.isInducing.tendsto_nhds_iff, Function.comp_def]
    simpa [Complex.equivRealProd_apply, nhds_prod_eq] using hre.prodMk him

private theorem nnNorm_lt_iff_dist_lt {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β)
    (ε : NonNewtonianReal β) :
    (z - w).nnNorm < ε ↔ dist z w < ε.toReal := by
  rw [NonNewtonianReal.lt_def, ← norm_eq_toReal_nnNorm, dist_eq_norm]

/-- Epsilon-`N` characterization of convergence in `NonNewtonianComplex α β` using `nnNorm`. -/
theorem tendsto_iff_nnNorm_sub_lt {α β : ℝ ↪ ℝ} {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    {z : ι → NonNewtonianComplex α β} {L : NonNewtonianComplex α β} :
    Tendsto z atTop (𝓝 L) ↔
      ∀ ε > (0 : NonNewtonianReal β), ∃ N, ∀ n ≥ N, (z n - L).nnNorm < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε.toReal (by simpa [NonNewtonianReal.lt_def] using hε)
    exact ⟨N, fun n hn ↦ (nnNorm_lt_iff_dist_lt (z n) L ε).2 (hN n hn)⟩
  · intro h δ hδ
    obtain ⟨N, hN⟩ := h (NonNewtonianReal.ofReal β δ) (by simpa [NonNewtonianReal.lt_def] using hδ)
    exact ⟨N, fun n hn ↦ by simpa using (nnNorm_lt_iff_dist_lt (z n) L _).1 (hN n hn)⟩

/-- Epsilon-`N` characterization of Cauchy sequences in `NonNewtonianComplex α β` using
`nnNorm`. -/
theorem cauchySeq_iff_nnNorm_sub_lt {α β : ℝ ↪ ℝ} {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    {z : ι → NonNewtonianComplex α β} :
    CauchySeq z ↔
      ∀ ε > (0 : NonNewtonianReal β), ∃ N, ∀ m ≥ N, ∀ n ≥ N, (z m - z n).nnNorm < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε.toReal (by simpa [NonNewtonianReal.lt_def] using hε)
    exact ⟨N, fun m hm n hn ↦ (nnNorm_lt_iff_dist_lt (z m) (z n) ε).2 (hN m hm n hn)⟩
  · intro h δ hδ
    obtain ⟨N, hN⟩ := h (NonNewtonianReal.ofReal β δ) (by simpa [NonNewtonianReal.lt_def] using hδ)
    exact ⟨N, fun m hm n hn ↦ by simpa using (nnNorm_lt_iff_dist_lt (z m) (z n) _).1 (hN m hm n hn)⟩

/-- A series in `NonNewtonianComplex α β` whose `nnNorm`s are `β`-summable is summable in
`NonNewtonianComplex α β`. -/
theorem summable_of_nnNorm_summable {α β : ℝ ↪ ℝ} {ι : Type*}
    {z : ι → NonNewtonianComplex α β} (h : Summable fun k ↦ (z k).nnNorm) : Summable z := by
  rw [NonNewtonianReal.summable_iff_toReal] at h
  simp_rw [toReal_nnNorm] at h
  exact Summable.of_norm h

end Normed

end NonNewtonianComplex

/-! ### 4. Non-Newtonian `ℝ_β`-Valued Metric Spaces -/

/-- Typeclass equipping `X` with a `NonNewtonianReal β`-valued distance `nnDist`. -/
class NonNewtonianDist (β : outParam (ℝ ↪ ℝ)) (X : Type*) where
  /-- The `NonNewtonianReal β`-valued distance between two points of `X`. -/
  nnDist : X → X → NonNewtonianReal β

export NonNewtonianDist (nnDist)

/-- A non-Newtonian `ℝ_β`-valued metric space `(X, d_N)` satisfies definiteness, symmetry, and
the `β`-triangle inequality. -/
class IsNonNewtonianMetricSpace (β : ℝ ↪ ℝ) (X : Type*) [NonNewtonianDist β X] : Prop where
  /-- Distance between two points is `0` iff they coincide. -/
  nnDist_eq_zero_iff : ∀ x y : X, nnDist x y = 0 ↔ x = y
  /-- Distance is symmetric. -/
  nnDist_comm : ∀ x y : X, nnDist x y = nnDist y x
  /-- Distance satisfies the `NonNewtonianReal β` triangle inequality. -/
  nnDist_triangle : ∀ x y z : X, nnDist x z ≤ nnDist x y + nnDist y z

namespace IsNonNewtonianMetricSpace

section General

variable {β : ℝ ↪ ℝ} {X : Type*} [NonNewtonianDist β X] [IsNonNewtonianMetricSpace β X]

@[simp]
theorem nnDist_self (x : X) : nnDist x x = 0 := (nnDist_eq_zero_iff x x).2 rfl

@[simp]
theorem nnDist_nonneg (x y : X) : (0 : NonNewtonianReal β) ≤ nnDist x y := by
  have htri : nnDist x x ≤ nnDist x y + nnDist y x := nnDist_triangle x y x
  rw [nnDist_self, nnDist_comm y x, ← two_mul] at htri
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).1 htri

/-- Strict positivity of `nnDist x y` is equivalent to `x ≠ y`. -/
theorem nnDist_pos_iff (x y : X) : (0 : NonNewtonianReal β) < nnDist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, nnDist_eq_zero_iff x y]
  exact and_iff_right (nnDist_nonneg x y)

end General

/-- Construct a classical `MetricSpace X` from a `NonNewtonianReal β`-valued metric by pushing
`nnDist` through `NonNewtonianReal.toReal`. This is deliberately an explicit `def` rather than a
global `instance` so it never creates typeclass diamonds on spaces that already carry a metric
(such as `NonNewtonianComplex α β`). -/
@[instance_reducible]
noncomputable def toMetricSpace (β : ℝ ↪ ℝ) (X : Type*) [NonNewtonianDist β X]
    [IsNonNewtonianMetricSpace β X] : MetricSpace X where
  dist x y := (nnDist x y).toReal
  dist_self x := by simp
  dist_comm x y := by rw [nnDist_comm x y]
  dist_triangle x y z := by
    simpa [NonNewtonianReal.le_def] using nnDist_triangle x y z
  eq_of_dist_eq_zero {x y} h :=
    (nnDist_eq_zero_iff x y).1 <|
      NonNewtonianReal.toReal_injective β (h.trans (NonNewtonianReal.toReal_zero β).symm)

/-- The distance of `toMetricSpace β X` equals `(nnDist x y).toReal`. -/
theorem toMetricSpace_dist (β : ℝ ↪ ℝ) (X : Type*) [NonNewtonianDist β X]
    [IsNonNewtonianMetricSpace β X] (x y : X) :
    @dist X (toMetricSpace β X).toDist x y = (nnDist x y).toReal := by rfl

/-- Real-metric equivalence: `(X, nnDist)` is a non-Newtonian `ℝ_β`-metric space if and only if
`(x, y) ↦ (nnDist x y).toReal` satisfies the classical real metric axioms. -/
theorem isNonNewtonianMetricSpace_iff_real (β : ℝ ↪ ℝ) (X : Type*) [NonNewtonianDist β X] :
    IsNonNewtonianMetricSpace β X ↔
      (∀ x y : X, (nnDist x y).toReal = 0 ↔ x = y) ∧
      (∀ x y : X, (nnDist x y).toReal = (nnDist y x).toReal) ∧
      (∀ x y z : X, (nnDist x z).toReal ≤ (nnDist x y).toReal + (nnDist y z).toReal) := by
  constructor
  · intro _
    refine ⟨fun x y ↦ ?_, fun x y ↦ congrArg NonNewtonianReal.toReal (nnDist_comm x y), ?_⟩
    · rw [← NonNewtonianReal.toReal_zero, NonNewtonianReal.toReal_inj]
      exact nnDist_eq_zero_iff x y
    · exact fun x y z ↦ by simpa [NonNewtonianReal.le_def] using nnDist_triangle x y z
  · rintro ⟨hzero, hcomm, htri⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · rw [← NonNewtonianReal.toReal_inj, NonNewtonianReal.toReal_zero]; exact hzero x y
    · rw [← NonNewtonianReal.toReal_inj]; exact hcomm x y
    · simpa [NonNewtonianReal.le_def] using htri x y z

/-- Open `N`-balls coincide with open balls in `toMetricSpace β X`. -/
theorem ball_eq_toMetricSpace_ball (β : ℝ ↪ ℝ) (X : Type*) [NonNewtonianDist β X]
    [IsNonNewtonianMetricSpace β X] (x₀ : X) (r : NonNewtonianReal β) :
    {x : X | nnDist x x₀ < r} =
      @Metric.ball X (toMetricSpace β X).toPseudoMetricSpace x₀ r.toReal := by rfl

/-- Closed `N`-balls coincide with closed balls in `toMetricSpace β X`. -/
theorem closedBall_eq_toMetricSpace_closedBall (β : ℝ ↪ ℝ) (X : Type*) [NonNewtonianDist β X]
    [IsNonNewtonianMetricSpace β X] (x₀ : X) (r : NonNewtonianReal β) :
    {x : X | nnDist x x₀ ≤ r} =
      @Metric.closedBall X (toMetricSpace β X).toPseudoMetricSpace x₀ r.toReal := by rfl

end IsNonNewtonianMetricSpace

namespace NonNewtonianComplex

/-- Canonical `NonNewtonianReal β`-valued distance `nnDist z w = (z - w).nnNorm` on
`NonNewtonianComplex α β`. -/
noncomputable instance instNonNewtonianDist (α β : ℝ ↪ ℝ) :
    NonNewtonianDist β (NonNewtonianComplex α β) where
  nnDist z w := (z - w).nnNorm

/-- Definitional expansion of `nnDist` on `NonNewtonianComplex α β`. -/
theorem nnDist_def {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    nnDist z w = (z - w).nnNorm := by rfl

/-- `NonNewtonianComplex α β` is a non-Newtonian `ℝ_β`-valued metric space under `nnDist`. -/
instance instIsNonNewtonianMetricSpace (α β : ℝ ↪ ℝ) :
    IsNonNewtonianMetricSpace β (NonNewtonianComplex α β) where
  nnDist_eq_zero_iff z w := by rw [nnDist_def, nnNorm_eq_zero, sub_eq_zero]
  nnDist_comm z w := by rw [nnDist_def, nnDist_def, ← nnNorm_neg (z - w), neg_sub]
  nnDist_triangle z y w := by
    rw [nnDist_def, nnDist_def, nnDist_def]
    simpa [sub_add_sub_cancel] using nnNorm_add_le (z - y) (y - w)

/-- `(nnDist z w).toReal` agrees with the canonical real metric `dist z w` on
`NonNewtonianComplex α β`. -/
@[simp]
theorem toReal_nnDist_eq_dist {α β : ℝ ↪ ℝ} (z w : NonNewtonianComplex α β) :
    (nnDist z w).toReal = dist z w := by
  rw [nnDist_def, ← norm_eq_toReal_nnNorm, dist_eq_norm]

/-- The `MetricSpace` obtained from `IsNonNewtonianMetricSpace` on `NonNewtonianComplex α β`
coincides with the `NormedField`-induced `MetricSpace`. -/
theorem toMetricSpace_eq_normedField (α β : ℝ ↪ ℝ) :
    IsNonNewtonianMetricSpace.toMetricSpace β (NonNewtonianComplex α β) =
      (inferInstance : MetricSpace (NonNewtonianComplex α β)) := by
  apply MetricSpace.ext
  ext z w
  exact toReal_nnDist_eq_dist z w

/-- `N`-completeness of `NonNewtonianComplex α β`: every `nnDist`-Cauchy sequence `N`-converges
to a unique limit in `NonNewtonianComplex α β`. -/
theorem complete_of_nnDist_cauchy {α β : ℝ ↪ ℝ} {z : ℕ → NonNewtonianComplex α β}
    (hz : ∀ ε > (0 : NonNewtonianReal β), ∃ N, ∀ m ≥ N, ∀ n ≥ N, nnDist (z m) (z n) < ε) :
    ∃! L : NonNewtonianComplex α β,
      ∀ ε > (0 : NonNewtonianReal β), ∃ N, ∀ n ≥ N, nnDist (z n) L < ε := by
  have hcauchy : CauchySeq z := cauchySeq_iff_nnNorm_sub_lt.2 (by simpa [nnDist_def] using hz)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, by simpa [nnDist_def] using tendsto_iff_nnNorm_sub_lt.1 hL, ?_⟩
  intro L' hL'
  exact tendsto_nhds_unique (tendsto_iff_nnNorm_sub_lt.2 (by simpa [nnDist_def] using hL')) hL

end NonNewtonianComplex

/-! ### 5. Concrete Identity and Geometric Calculus Witnesses -/

section ConcreteSpecializations

namespace NonNewtonianComplex

/-- For any generators `α β : ℝ ↪ ℝ`, `toComplex α β (3 + 4 * I α β) = 3 + 4 * Complex.I`. -/
theorem toComplex_three_add_four_mul_I (α β : ℝ ↪ ℝ) :
    toComplex α β (3 + 4 * I α β) = 3 + 4 * Complex.I := by simp

/-- For any generators `α β : ℝ ↪ ℝ`, `(3 + 4 * I α β).nnNorm = 5`. -/
theorem nnNorm_three_add_four_mul_I (α β : ℝ ↪ ℝ) :
    (3 + 4 * I α β).nnNorm = 5 := by
  rw [← NonNewtonianReal.toReal_inj, toReal_nnNorm, toComplex_three_add_four_mul_I,
    NonNewtonianReal.toReal_ofNat, Complex.norm_def, Complex.normSq_apply]
  have hsq : ((3 + 4 * Complex.I).re * (3 + 4 * Complex.I).re +
      (3 + 4 * Complex.I).im * (3 + 4 * Complex.I).im) = 5 ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

private theorem three_add_four_mul_I_toReal (α β : ℝ ↪ ℝ) :
    ((3 : NonNewtonianComplex α β) + 4 * I α β).re.toReal = 3 ∧
      ((3 : NonNewtonianComplex α β) + 4 * I α β).im.toReal = 4 := by
  have hz := toComplex_three_add_four_mul_I α β
  refine ⟨?_, ?_⟩
  · rw [← toComplex_re, hz]; norm_num
  · rw [← toComplex_im, hz]; norm_num

/-- Identity-calculus (`α = β = idGenerator`) witness computation on `3 + 4 * I`. -/
theorem idGenerator_three_add_four_mul_I :
    let z := (3 : NonNewtonianComplex NonNewtonianReal.idGenerator NonNewtonianReal.idGenerator) +
      4 * I NonNewtonianReal.idGenerator NonNewtonianReal.idGenerator
    toComplex NonNewtonianReal.idGenerator NonNewtonianReal.idGenerator z = 3 + 4 * Complex.I ∧
      z.nnNorm.val = 5 := by
  refine ⟨toComplex_three_add_four_mul_I _ _, ?_⟩
  rw [nnNorm_three_add_four_mul_I, NonNewtonianReal.val_idGenerator]
  exact NonNewtonianReal.toReal_ofNat NonNewtonianReal.idGenerator 5

/-- In geometric `★`-calculus (`α = idGenerator`, `β = expGenerator`), addition acts classically on
the first coordinate and multiplicatively on the second. -/
theorem expGenerator_add_vals
    (z w : NonNewtonianComplex NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator) :
    (z + w).re.val = z.re.val + w.re.val ∧ (z + w).im.val = z.im.val * w.im.val :=
  ⟨by simp, NonNewtonianReal.expGenerator_add_val z.im w.im⟩

/-- In geometric `★`-calculus (`α = idGenerator`, `β = expGenerator`), conjugation fixes the first
coordinate and inverts the second. -/
theorem expGenerator_star_vals
    (z : NonNewtonianComplex NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator) :
    (star z).re.val = z.re.val ∧ (star z).im.val = z.im.val⁻¹ := by
  refine ⟨rfl, ?_⟩
  rw [star_im, NonNewtonianReal.val_expGenerator, NonNewtonianReal.toReal_neg, Real.exp_neg,
    ← NonNewtonianReal.val_expGenerator]

/-- In geometric `★`-calculus (`α = idGenerator`, `β = expGenerator`), multiplication follows the
Kadak--Tekin--Başar logarithmic-exponential formula. -/
theorem expGenerator_mul_vals
    (z w : NonNewtonianComplex NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator) :
    (z * w).re.val = z.re.val * w.re.val - Real.log z.im.val * Real.log w.im.val ∧
      (z * w).im.val =
        Real.exp (z.re.val * Real.log w.im.val + Real.log z.im.val * w.re.val) := by
  rw [mul_re_ofReal, mul_im_ofReal]
  simp only [NonNewtonianReal.val_ofReal, NonNewtonianReal.idGenerator_apply,
    NonNewtonianReal.expGenerator_apply]
  rw [NonNewtonianReal.val_idGenerator, NonNewtonianReal.val_idGenerator,
    NonNewtonianReal.toReal_expGenerator, NonNewtonianReal.toReal_expGenerator]
  exact ⟨rfl, rfl⟩

/-- In geometric `★`-calculus (`α = idGenerator`, `β = expGenerator`), the `exp`-valued norm
satisfies `z.nnNorm.val = Real.exp √(z.re.val ^ 2 + (Real.log z.im.val) ^ 2)`. -/
theorem expGenerator_nnNorm_val
    (z : NonNewtonianComplex NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator) :
    z.nnNorm.val = Real.exp √(z.re.val ^ 2 + (Real.log z.im.val) ^ 2) := by
  rw [nnNorm_eq_ofReal_sqrt]
  simp only [NonNewtonianReal.val_ofReal, NonNewtonianReal.expGenerator_apply]
  rw [NonNewtonianReal.val_idGenerator, NonNewtonianReal.toReal_expGenerator]

/-- In geometric `★`-calculus (`α = idGenerator`, `β = expGenerator`), the `exp`-valued metric
takes values in `[1, ∞)` and satisfies the multiplicative triangle inequality. -/
theorem expGenerator_nnDist_mul_triangle
    (z y w : NonNewtonianComplex NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator) :
    1 ≤ (nnDist z w).val ∧ (nnDist z w).val ≤ (nnDist z y).val * (nnDist y w).val := by
  refine ⟨?_, ?_⟩
  · rw [NonNewtonianReal.val_expGenerator, ← Real.exp_zero]
    exact Real.exp_le_exp.2 (by simp)
  · have htri : nnDist z w ≤ nnDist z y + nnDist y w :=
      IsNonNewtonianMetricSpace.nnDist_triangle z y w
    have htriR : (nnDist z w).toReal ≤ (nnDist z y).toReal + (nnDist y w).toReal := by
      simpa [NonNewtonianReal.le_def] using htri
    rw [NonNewtonianReal.val_expGenerator, NonNewtonianReal.val_expGenerator,
      NonNewtonianReal.val_expGenerator, ← Real.exp_add]
    exact Real.exp_le_exp.2 htriR

/-- Geometric `★`-calculus (`α = idGenerator`, `β = expGenerator`) witness computation on
`3 + 4 * I`: coordinates `(3, exp 4)`, `toComplex = 3 + 4 * I`, and `nnNorm.val = exp 5`. -/
theorem expGenerator_three_add_four_mul_I :
    let z := (3 : NonNewtonianComplex NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator) +
      4 * I NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator
    z.re.val = 3 ∧ z.im.val = Real.exp 4 ∧
      toComplex NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator z = 3 + 4 * Complex.I ∧
      z.nnNorm.val = Real.exp 5 := by
  obtain ⟨hre, him⟩ := three_add_four_mul_I_toReal
    NonNewtonianReal.idGenerator NonNewtonianReal.expGenerator
  refine ⟨?_, ?_, toComplex_three_add_four_mul_I _ _, ?_⟩
  · rw [NonNewtonianReal.val_idGenerator, hre]
  · rw [NonNewtonianReal.val_expGenerator, him]
  · rw [nnNorm_three_add_four_mul_I, NonNewtonianReal.val_expGenerator,
      NonNewtonianReal.toReal_ofNat]

/-- Bigeometric (`α = β = expGenerator`) witness computation on `3 + 4 * I`. -/
theorem bigeometric_three_add_four_mul_I :
    let z := (3 : NonNewtonianComplex NonNewtonianReal.expGenerator NonNewtonianReal.expGenerator) +
      4 * I NonNewtonianReal.expGenerator NonNewtonianReal.expGenerator
    z.re.val = Real.exp 3 ∧ z.im.val = Real.exp 4 ∧
      toComplex NonNewtonianReal.expGenerator NonNewtonianReal.expGenerator z =
        3 + 4 * Complex.I ∧
      z.nnNorm.val = Real.exp 5 := by
  obtain ⟨hre, him⟩ := three_add_four_mul_I_toReal
    NonNewtonianReal.expGenerator NonNewtonianReal.expGenerator
  refine ⟨?_, ?_, toComplex_three_add_four_mul_I _ _, ?_⟩
  · rw [NonNewtonianReal.val_expGenerator, hre]
  · rw [NonNewtonianReal.val_expGenerator, him]
  · rw [nnNorm_three_add_four_mul_I, NonNewtonianReal.val_expGenerator,
      NonNewtonianReal.toReal_ofNat]

end NonNewtonianComplex

end ConcreteSpecializations

end PaperLib
