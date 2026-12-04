module

public import PaperLib.Analysis.BanachLatticeAlgebra.Center

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Complexification of Banach Lattices, Complex Modulus, and Huijsmans's Inequality

This module develops `BanachLatticeAlgebra.BanachLatticeComplexification X`
($X_{\mathbb{C}} = X \oplus i X$) for real Banach lattices and Banach lattice algebras without
Dedekind completeness:

1. **Algebraic and star complexification**: additive group, `ℂ`-module (inheriting `Module ℝ`,
   `IsScalarTower ℝ ℂ`, `SMulCommClass ℝ ℂ` diamond-free), conjugation, `ofReal`, `reLM`, `imLM`,
   and `NonUnitalRing` / `Ring` / `CommRing` / `Algebra ℂ` structures.
2. **Complex modulus and Banach lattice norm (`complexAbs`)**: norm-convergent dyadic-angle
   supremum construction of $|z| = \sup_{\theta \in [0, 2\pi]} (\cos \theta \cdot x +
   \sin \theta \cdot y)$, `IsLUB`, homogeneity, subadditivity, complete Banach space norm
   $\|z\| = \||z|\|_X$, `complexify`, `equivComplex`, `equivContinuousMap`, `rePart`, `imPart`,
   and `IsComplexRegular`.
3. **Huijsmans's inequality (`complexAbs_mul_le`)**: $|z_1 z_2| \le |z_1|\,|z_2|$ via Kakutani
   representation of $I_{|z_1|}$ and continuous polar tent partitions of unity, yielding
   `NonUnitalNormedRing`, `NormedRing`, `NormedAlgebra ℂ`, and `NormOneClass`.
4. **Witnesses**: evaluations on `ℝ`, `Fin 2 → ℝ`, `PiLp 1`, and non-commutative
   `BanachLatticeAlgebra.RegularOperator`.

## Main declarations

- `BanachLatticeAlgebra.BanachLatticeComplexification`, `ofReal`, `reLM`, `imLM`,
  `dyadicAngleSup`, `complexAbs`, `isLUB_complexAbs`, `complexAbs_smul`, `complexAbs_add_le`,
  `complexify`, `equivComplex`, `equivContinuousMap`, `rePart`, `imPart`, `IsComplexRegular`,
  `complexAbs_mul_le`, `norm_mul_le`, `instNonUnitalNormedRing`, `instNormedRing`,
  `instNormedAlgebra`, `complexAbs_one`, `instNormOneClass`
-/

@[expose] public section

open Filter Metric Topology
open scoped ENNReal BanachLatticeAlgebra.Instances
open BanachLatticeAlgebra (IsLatticeOrderedRing IsNonnegElem
  isArchimedeanLatticeGroup_of_hasSolidNorm OrderUnitIdeal RegularOperator)

universe u v w

/-! ### Section 1: Algebraic and Star Complexification (`BanachLatticeComplexification`) -/

namespace BanachLatticeAlgebra

/-- The complexification $X_{\mathbb{C}} = X \oplus i X$ of a real Banach lattice (or real module)
`X`, equipped with the complex Banach lattice norm $\|z\| = \||z|\|_X$. -/
@[ext]
structure BanachLatticeComplexification (X : Type*) where
  /-- Real part of an element of $X_{\mathbb{C}}$. -/
  re : X
  /-- Imaginary part of an element of $X_{\mathbb{C}}$. -/
  im : X

end BanachLatticeAlgebra

namespace BanachLatticeAlgebra.BanachLatticeComplexification

local instance instContinuousMapPosSMulMono {K E : Type*} [TopologicalSpace K]
    [AddCommGroup E] [Lattice E] [TopologicalSpace E] [Module ℝ E] [ContinuousSMul ℝ E]
    [PosSMulMono ℝ E] : PosSMulMono ℝ C(K, E) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg t := smul_le_smul_of_nonneg_left (hfg t) hc

section AddCommGroupAndStar
variable {X : Type*}

/-- Componentwise zero `⟨0, 0⟩` on `BanachLatticeComplexification X`. -/
instance instZero [Zero X] : Zero (BanachLatticeComplexification X) := ⟨⟨0, 0⟩⟩
/-- Default inhabitant `0` on `BanachLatticeComplexification X`. -/
instance instInhabited [Zero X] : Inhabited (BanachLatticeComplexification X) := ⟨0⟩
/-- Componentwise addition on `BanachLatticeComplexification X`. -/
instance instAdd [Add X] : Add (BanachLatticeComplexification X) :=
  ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩
/-- Componentwise negation on `BanachLatticeComplexification X`. -/
instance instNeg [Neg X] : Neg (BanachLatticeComplexification X) := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩
/-- Componentwise subtraction on `BanachLatticeComplexification X`. -/
instance instSub [Sub X] : Sub (BanachLatticeComplexification X) :=
  ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

@[simp, grind =] theorem zero_re [Zero X] : (0 : BanachLatticeComplexification X).re = 0 := rfl
@[simp, grind =] theorem zero_im [Zero X] : (0 : BanachLatticeComplexification X).im = 0 := rfl
@[simp, grind =] theorem add_re [Add X] (z w : BanachLatticeComplexification X) :
    (z + w).re = z.re + w.re := rfl
@[simp, grind =] theorem add_im [Add X] (z w : BanachLatticeComplexification X) :
    (z + w).im = z.im + w.im := rfl
@[simp, grind =] theorem neg_re [Neg X] (z : BanachLatticeComplexification X) :
    (-z).re = -z.re := rfl
@[simp, grind =] theorem neg_im [Neg X] (z : BanachLatticeComplexification X) :
    (-z).im = -z.im := rfl
@[simp, grind =] theorem sub_re [Sub X] (z w : BanachLatticeComplexification X) :
    (z - w).re = z.re - w.re := rfl
@[simp, grind =] theorem sub_im [Sub X] (z w : BanachLatticeComplexification X) :
    (z - w).im = z.im - w.im := rfl

/-- Componentwise `ℕ`-scalar multiplication on `BanachLatticeComplexification X`. -/
instance instSMulNat [SMul ℕ X] : SMul ℕ (BanachLatticeComplexification X) :=
  ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩
/-- Componentwise `ℤ`-scalar multiplication on `BanachLatticeComplexification X`. -/
instance instSMulInt [SMul ℤ X] : SMul ℤ (BanachLatticeComplexification X) :=
  ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩
/-- Additive commutative group structure on `BanachLatticeComplexification X`. -/
instance instAddCommGroup [AddCommGroup X] : AddCommGroup (BanachLatticeComplexification X) :=
  Function.Injective.addCommGroup (fun z : BanachLatticeComplexification X ↦ (z.re, z.im))
    (fun _ _ h ↦ BanachLatticeComplexification.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex conjugation `star z = ⟨z.re, -z.im⟩` on `BanachLatticeComplexification X`. -/
instance instStar [Neg X] : Star (BanachLatticeComplexification X) := ⟨fun z ↦ ⟨z.re, -z.im⟩⟩
@[simp, grind =] theorem star_re [Neg X] (z : BanachLatticeComplexification X) :
    (star z).re = z.re := rfl
@[simp, grind =] theorem star_im [Neg X] (z : BanachLatticeComplexification X) :
    (star z).im = -z.im := rfl

/-- Conjugation on `BanachLatticeComplexification X` is involutive. -/
instance instInvolutiveStar [AddCommGroup X] :
    InvolutiveStar (BanachLatticeComplexification X) where
  star_involutive z := by ext <;> simp

/-- Conjugation on `BanachLatticeComplexification X` is an additive monoid involution. -/
instance instStarAddMonoid [AddCommGroup X] :
    StarAddMonoid (BanachLatticeComplexification X) where
  star_add z w := by ext <;> simp [add_comm]

end AddCommGroupAndStar

section Module
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Complex scalar multiplication `c • z = ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩`
on `BanachLatticeComplexification X`. -/
instance instSMulComplex : SMul ℂ (BanachLatticeComplexification X) :=
  ⟨fun c z ↦ ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩⟩
@[simp, grind =] theorem smul_re (c : ℂ) (z : BanachLatticeComplexification X) :
    (c • z).re = c.re • z.re - c.im • z.im := rfl
@[simp, grind =] theorem smul_im (c : ℂ) (z : BanachLatticeComplexification X) :
    (c • z).im = c.re • z.im + c.im • z.re := rfl

/-- Complex vector space structure on `BanachLatticeComplexification X`. Real scalar action,
`IsScalarTower ℝ ℂ`, and `SMulCommClass ℝ ℂ` are inherited diamond-free via `Module.complexToReal`.
-/
instance instModule : Module ℂ (BanachLatticeComplexification X) where
  one_smul z := by ext <;> simp
  mul_smul c d z := by
    ext <;> simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im, sub_smul, add_smul,
      smul_sub, smul_add, mul_smul] <;> abel
  smul_zero c := by ext <;> simp
  smul_add c z w := by ext <;> simp only [smul_re, smul_im, add_re, add_im, smul_add] <;> abel
  add_smul c d z := by
    ext <;> simp only [smul_re, smul_im, add_re, add_im, Complex.add_re, Complex.add_im,
      add_smul] <;> abel
  zero_smul z := by ext <;> simp

/-- Conjugation on `BanachLatticeComplexification X` is conjugate-linear (`StarModule ℂ`). -/
instance instStarModule : StarModule ℂ (BanachLatticeComplexification X) where
  star_smul c z := by
    ext <;> simp only [star_re, star_im, smul_re, smul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, neg_smul, smul_neg, sub_neg_eq_add, neg_add_rev] <;> abel

@[simp, grind =] theorem real_smul_re (r : ℝ) (z : BanachLatticeComplexification X) :
    (r • z).re = r • z.re := by simp [← Complex.coe_smul]
@[simp, grind =] theorem real_smul_im (r : ℝ) (z : BanachLatticeComplexification X) :
    (r • z).im = r • z.im := by simp [← Complex.coe_smul]

/-- The real slice embedding `x ↦ ⟨x, 0⟩` as an `ℝ`-linear map. -/
def ofReal : X →ₗ[ℝ] BanachLatticeComplexification X where
  toFun x := ⟨x, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
/-- Definitional formula for `BanachLatticeComplexification.ofReal`. -/
theorem ofReal_def (x : X) : ofReal x = ⟨x, 0⟩ := rfl
@[simp, grind =] theorem ofReal_re (x : X) : (ofReal x).re = x := rfl
@[simp, grind =] theorem ofReal_im (x : X) : (ofReal x).im = 0 := rfl
@[simp, grind =] theorem star_ofReal (x : X) : star (ofReal x) = ofReal x := by ext <;> simp
/-- Injectivity of the real embedding `ofReal`. -/
theorem ofReal_injective : Function.Injective (ofReal (X := X)) := fun _ _ h ↦ congrArg re h
/-- Real-part projection `z ↦ z.re` as an `ℝ`-linear map. -/
def reLM : BanachLatticeComplexification X →ₗ[ℝ] X where
  toFun := re; map_add' := add_re; map_smul' := real_smul_re
/-- Definitional formula for `BanachLatticeComplexification.reLM`. -/
theorem reLM_def (z : BanachLatticeComplexification X) : reLM z = z.re := rfl
@[simp, grind =] theorem reLM_apply (z : BanachLatticeComplexification X) : reLM z = z.re := rfl
/-- Imaginary-part projection `z ↦ z.im` as an `ℝ`-linear map. -/
def imLM : BanachLatticeComplexification X →ₗ[ℝ] X where
  toFun := im; map_add' := add_im; map_smul' := real_smul_im
/-- Definitional formula for `BanachLatticeComplexification.imLM`. -/
theorem imLM_def (z : BanachLatticeComplexification X) : imLM z = z.im := rfl
@[simp, grind =] theorem imLM_apply (z : BanachLatticeComplexification X) : imLM z = z.im := rfl
/-- Canonical decomposition `ofReal z.re + Complex.I • ofReal z.im = z`. -/
theorem ofReal_re_add_I_smul_ofReal_im (z : BanachLatticeComplexification X) :
    ofReal z.re + Complex.I • ofReal z.im = z := by ext <;> simp
/-- Complex-linear maps out of `BanachLatticeComplexification X` are determined by `ofReal`. -/
theorem ext_ofReal {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f g : BanachLatticeComplexification X →ₗ[ℂ] E}
    (h : ∀ x : X, f (ofReal x) = g (ofReal x)) : f = g := by
  ext z; rw [← ofReal_re_add_I_smul_ofReal_im z, map_add, map_add, map_smul, map_smul, h, h]

end Module

section RingAndAlgebra

/-- Complexified multiplication `(x₁ + i y₁)(x₂ + i y₂) = (x₁ x₂ - y₁ y₂) + i(x₁ y₂ + y₁ x₂)`. -/
instance instMul {A : Type*} [Mul A] [Add A] [Sub A] :
    Mul (BanachLatticeComplexification A) where
  mul z w := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
@[simp, grind =] theorem mul_re {A : Type*} [Mul A] [Add A] [Sub A]
    (z w : BanachLatticeComplexification A) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp, grind =] theorem mul_im {A : Type*} [Mul A] [Add A] [Sub A]
    (z w : BanachLatticeComplexification A) : (z * w).im = z.re * w.im + z.im * w.re := rfl

/-- Multiplicative identity `1 = ⟨1, 0⟩` on `BanachLatticeComplexification A`. -/
instance instOne {A : Type*} [Zero A] [One A] : One (BanachLatticeComplexification A) := ⟨⟨1, 0⟩⟩
@[simp, grind =] theorem one_re {A : Type*} [Zero A] [One A] :
    (1 : BanachLatticeComplexification A).re = 1 := rfl
@[simp, grind =] theorem one_im {A : Type*} [Zero A] [One A] :
    (1 : BanachLatticeComplexification A).im = 0 := rfl

/-- Non-unital associative ring structure on `BanachLatticeComplexification A`. -/
instance instNonUnitalRing {A : Type*} [NonUnitalRing A] :
    NonUnitalRing (BanachLatticeComplexification A) :=
  { instAddCommGroup, instMul with
    left_distrib := fun x y z ↦ by
      ext <;> simp only [mul_re, mul_im, add_re, add_im, mul_add] <;> abel
    right_distrib := fun x y z ↦ by
      ext <;> simp only [mul_re, mul_im, add_re, add_im, add_mul] <;> abel
    zero_mul := fun x ↦ by ext <;> simp
    mul_zero := fun x ↦ by ext <;> simp
    mul_assoc := fun x y z ↦ by
      ext <;> simp only [mul_re, mul_im, mul_sub, sub_mul, mul_add, add_mul, mul_assoc] <;> abel }

/-- Scalar tower `IsScalarTower ℂ` on `BanachLatticeComplexification A`. -/
instance instIsScalarTowerComplex {A : Type*} [NonUnitalRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] :
    IsScalarTower ℂ (BanachLatticeComplexification A) (BanachLatticeComplexification A) where
  smul_assoc c z w := by
    ext <;> simp only [smul_eq_mul, smul_re, smul_im, mul_re, mul_im, sub_mul, add_mul,
      smul_mul_assoc, smul_sub, smul_add] <;> abel

/-- Right scalar commutativity `SMulCommClass ℂ` on `BanachLatticeComplexification A`. -/
instance instSMulCommClassComplex {A : Type*} [NonUnitalRing A] [Module ℝ A]
    [SMulCommClass ℝ A A] :
    SMulCommClass ℂ (BanachLatticeComplexification A) (BanachLatticeComplexification A) where
  smul_comm c z w := by
    ext <;> simp only [smul_eq_mul, smul_re, smul_im, mul_re, mul_im, mul_sub, mul_add,
      mul_smul_comm, smul_sub, smul_add] <;> abel

/-- Unital associative ring structure on `BanachLatticeComplexification A`. -/
instance instRing {A : Type*} [Ring A] : Ring (BanachLatticeComplexification A) :=
  { instNonUnitalRing, instOne with
    one_mul := fun x ↦ by ext <;> simp
    mul_one := fun x ↦ by ext <;> simp }

/-- Commutative ring structure on `BanachLatticeComplexification A` when `A` is commutative. -/
instance instCommRing {A : Type*} [CommRing A] : CommRing (BanachLatticeComplexification A) :=
  { instRing with
    mul_comm := fun x y ↦ BanachLatticeComplexification.ext (by simp [_root_.mul_comm])
      (by simp only [mul_im, _root_.mul_comm]; abel) }

/-- Complex unital algebra structure on `BanachLatticeComplexification A` when `A` is a real
unital algebra. -/
instance instAlgebra {A : Type*} [Ring A] [Algebra ℝ A] :
    Algebra ℂ (BanachLatticeComplexification A) :=
  Algebra.ofModule (fun c x y ↦ smul_mul_assoc c x y) (fun c x y ↦ mul_smul_comm c x y)

/-- `ofReal` sends `1` to `1`. -/
theorem ofReal_one {A : Type*} [Ring A] [Module ℝ A] : ofReal (1 : A) = 1 := rfl
@[simp, grind =] theorem ofReal_mul {A : Type*} [NonUnitalRing A] [Module ℝ A] (x y : A) :
    ofReal (x * y) = ofReal x * ofReal y := by ext <;> simp
@[simp, grind =] theorem algebraMap_apply {A : Type*} [Ring A] [Algebra ℝ A] (c : ℂ) :
    algebraMap ℂ (BanachLatticeComplexification A) c = c • 1 := Algebra.algebraMap_eq_smul_one c

end RingAndAlgebra

/-! ### Section 2: Complex Modulus, Complex Banach Lattice Norm, and Operator Complexification -/

section ModulusDefs
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]

/-- Finite supremum over the $2^{n+2}$-point dyadic angle grid approximating the complex modulus of
`z : BanachLatticeComplexification X`. -/
noncomputable def dyadicAngleSup (z : BanachLatticeComplexification X) (n : ℕ) : X :=
  (Finset.range (2 ^ (n + 2))).sup' (Finset.nonempty_range_iff.mpr (by positivity))
    fun k ↦ Real.cos (2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ (n + 2)) • z.re +
      Real.sin (2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ (n + 2)) • z.im

/-- Definitional formula for `BanachLatticeComplexification.dyadicAngleSup`. -/
theorem dyadicAngleSup_def (z : BanachLatticeComplexification X) (n : ℕ) :
    dyadicAngleSup z n =
      (Finset.range (2 ^ (n + 2))).sup' (Finset.nonempty_range_iff.mpr (by positivity))
        fun k ↦ Real.cos (2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ (n + 2)) • z.re +
          Real.sin (2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ (n + 2)) • z.im := rfl

/-- The *complex modulus* $|z| \in X_+$ of `z : BanachLatticeComplexification X`, constructed as the
norm limit of `dyadicAngleSup z n`. -/
noncomputable def complexAbs (z : BanachLatticeComplexification X) : X :=
  limUnder atTop (dyadicAngleSup z)

/-- Definitional formula for `BanachLatticeComplexification.complexAbs`. -/
theorem complexAbs_def (z : BanachLatticeComplexification X) :
    complexAbs z = limUnder atTop (dyadicAngleSup z) := rfl

/-- The complex Banach lattice norm `‖z‖ = ‖complexAbs z‖` on `BanachLatticeComplexification X`. -/
noncomputable instance instNorm : Norm (BanachLatticeComplexification X) where
  norm z := ‖complexAbs z‖

/-- Definitional formula for the norm on `BanachLatticeComplexification X`. -/
theorem norm_def (z : BanachLatticeComplexification X) : ‖z‖ = ‖complexAbs z‖ := rfl

end ModulusDefs

section ComplexModulus
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

private lemma tendsto_two_pi_div_pow :
    Tendsto (fun n : ℕ ↦ 2 * Real.pi / (2 : ℝ) ^ (n + 2)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have heq : (fun n : ℕ ↦ 2 * Real.pi / (2 : ℝ) ^ (n + 2)) =
      fun n : ℕ ↦ (Real.pi / 2) * (1 / 2 : ℝ) ^ n := by
    ext n; rw [one_div_pow]; field_simp; ring
  rw [heq, show (0 : ℝ) = (Real.pi / 2) * 0 by ring]; exact hpow.const_mul _

omit [CompleteSpace X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] in
private lemma monotone_dyadicAngleSup (z : BanachLatticeComplexification X) :
    Monotone (dyadicAngleSup z) := by
  refine monotone_nat_of_le_succ fun n ↦ Finset.sup'_le _ _ fun k hk ↦ ?_
  have hk' : 2 * k ∈ Finset.range (2 ^ ((n + 1) + 2)) := by
    rw [Finset.mem_range] at hk ⊢; have : 2 ^ ((n + 1) + 2) = 2 * 2 ^ (n + 2) := by ring
    omega
  have hang : 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ (n + 2) =
      2 * Real.pi * ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ ((n + 1) + 2) := by push_cast; field_simp; ring
  rw [hang, dyadicAngleSup_def]
  exact Finset.le_sup' (f := fun j : ℕ ↦
    Real.cos (2 * Real.pi * (j : ℝ) / (2 : ℝ) ^ ((n + 1) + 2)) • z.re +
      Real.sin (2 * Real.pi * (j : ℝ) / (2 : ℝ) ^ ((n + 1) + 2)) • z.im) hk'

omit [CompleteSpace X] [HasSolidNorm X] in
private lemma rot_sub_rot_le (z : BanachLatticeComplexification X) (φ θ : ℝ) :
    (Real.cos φ • z.re + Real.sin φ • z.im) - (Real.cos θ • z.re + Real.sin θ • z.im) ≤
      |φ - θ| • (|z.re| + |z.im|) := by
  have hdiff : (Real.cos φ • z.re + Real.sin φ • z.im) - (Real.cos θ • z.re + Real.sin θ • z.im) =
      (Real.cos φ - Real.cos θ) • z.re + (Real.sin φ - Real.sin θ) • z.im := by
    rw [sub_smul, sub_smul]; abel
  rw [hdiff, smul_add]
  exact add_le_add
    ((le_abs_self _).trans ((VectorLattice.abs_smul _ _).le.trans
      (smul_le_smul_of_nonneg_right (Real.abs_cos_sub_cos_le φ θ) (abs_nonneg z.re))))
    ((le_abs_self _).trans ((VectorLattice.abs_smul _ _).le.trans
      (smul_le_smul_of_nonneg_right (Real.abs_sin_sub_sin_le φ θ) (abs_nonneg z.im))))

omit [CompleteSpace X] [HasSolidNorm X] in
private lemma rot_le_dyadicAngleSup_add (z : BanachLatticeComplexification X) (n : ℕ) (φ : ℝ) :
    Real.cos φ • z.re + Real.sin φ • z.im ≤
      dyadicAngleSup z n + (2 * Real.pi / (2 : ℝ) ^ (n + 2)) • (|z.re| + |z.im|) := by
  set N : ℕ := 2 ^ (n + 2)
  have hN_pos : (0 : ℤ) < (N : ℤ) := by positivity
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  set m : ℤ := ⌊(N : ℝ) * φ / (2 * Real.pi)⌋
  set r : ℤ := m % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg m hN_pos.ne'
  have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos m hN_pos
  set k : ℕ := r.toNat
  have hk_cast : (k : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  set q : ℤ := m / (N : ℤ)
  have hm_eq : m = (k : ℤ) + (N : ℤ) * q := by
    linarith [Int.emod_add_mul_ediv m (N : ℤ), hk_cast]
  set θ_m : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
  set θ_k : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  have hθ_rel : θ_m = θ_k + (q : ℝ) * (2 * Real.pi) := by
    dsimp [θ_m, θ_k]
    rw [show (m : ℝ) = (k : ℝ) + (N : ℝ) * (q : ℝ) by exact_mod_cast hm_eq]; field_simp
  have hφ_ge : θ_m ≤ φ := by
    dsimp [θ_m]; rw [div_le_iff₀ hNR_pos]
    linarith [(le_div_iff₀ h2pi_pos).mp (Int.floor_le ((N : ℝ) * φ / (2 * Real.pi)))]
  have hφ_lt : φ < θ_m + 2 * Real.pi / (N : ℝ) := by
    dsimp [θ_m]; rw [← add_div, lt_div_iff₀ hNR_pos]
    linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one ((N : ℝ) * φ / (2 * Real.pi)))]
  have habs_le : |φ - θ_m| ≤ 2 * Real.pi / (N : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hφ_ge)]; linarith
  have hcastN : (N : ℝ) = (2 : ℝ) ^ (n + 2) := by simp [N]
  have hk_sup : Real.cos θ_k • z.re + Real.sin θ_k • z.im ≤ dyadicAngleSup z n := by
    rw [dyadicAngleSup_def, show θ_k = 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ (n + 2) by rw [← hcastN]]
    exact Finset.le_sup' (f := fun j : ℕ ↦
      Real.cos (2 * Real.pi * (j : ℝ) / (2 : ℝ) ^ (n + 2)) • z.re +
        Real.sin (2 * Real.pi * (j : ℝ) / (2 : ℝ) ^ (n + 2)) • z.im) hk_mem
  have hsub := rot_sub_rot_le z φ θ_m
  rw [hθ_rel, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, ← hθ_rel,
    sub_le_iff_le_add'] at hsub
  refine hsub.trans (add_le_add hk_sup ?_)
  exact hcastN ▸ smul_le_smul_of_nonneg_right habs_le
    (add_nonneg (abs_nonneg z.re) (abs_nonneg z.im))

omit [CompleteSpace X] in
private lemma cauchySeq_dyadicAngleSup (z : BanachLatticeComplexification X) :
    CauchySeq (dyadicAngleSup z) := by
  have hbound : ∀ {n m : ℕ}, n ≤ m → ‖dyadicAngleSup z m - dyadicAngleSup z n‖ ≤
      (2 * Real.pi / (2 : ℝ) ^ (n + 2)) * ‖|z.re| + |z.im|‖ := fun {n m} hnm ↦ by
    have h0 : 0 ≤ dyadicAngleSup z m - dyadicAngleSup z n :=
      sub_nonneg.mpr (monotone_dyadicAngleSup z hnm)
    have hsub : dyadicAngleSup z m - dyadicAngleSup z n ≤
        (2 * Real.pi / (2 : ℝ) ^ (n + 2)) • (|z.re| + |z.im|) :=
      sub_le_iff_le_add'.mpr (Finset.sup'_le _ _ fun _ _ ↦ rot_le_dyadicAngleSup_add z n _)
    have hn := norm_le_norm_of_nonneg_of_le h0 hsub
    rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at hn
  have htend : Tendsto (fun n : ℕ ↦ (2 * Real.pi / (2 : ℝ) ^ (n + 2)) * ‖|z.re| + |z.im|‖)
      atTop (𝓝 0) := by simpa using tendsto_two_pi_div_pow.mul_const ‖|z.re| + |z.im|‖
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 (ε / 2) (half_pos hε) |>.exists_forall_of_atTop
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  calc dist (dyadicAngleSup z m) (dyadicAngleSup z k)
      ≤ dist (dyadicAngleSup z m) (dyadicAngleSup z N) +
          dist (dyadicAngleSup z N) (dyadicAngleSup z k) := dist_triangle _ _ _
    _ = ‖dyadicAngleSup z m - dyadicAngleSup z N‖ +
          ‖dyadicAngleSup z k - dyadicAngleSup z N‖ := by
        rw [dist_eq_norm, dist_comm (dyadicAngleSup z N), dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add ((hbound hm).trans_lt (hN N le_rfl))
        ((hbound hk).trans_lt (hN N le_rfl))
    _ = ε := add_halves ε

/-- The dyadic-angle suprema `dyadicAngleSup z n` converge in norm to `complexAbs z`. -/
theorem tendsto_dyadicAngleSup (z : BanachLatticeComplexification X) :
    Tendsto (dyadicAngleSup z) atTop (𝓝 (complexAbs z)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_dyadicAngleSup z)
  rwa [complexAbs_def, hL.limUnder_eq]

private lemma dyadicAngleSup_le_complexAbs (z : BanachLatticeComplexification X) (n : ℕ) :
    dyadicAngleSup z n ≤ complexAbs z := by
  let hOrd : OrderClosedTopology X := orderClosedTopology_iff_isClosed_nonneg.mpr isClosed_nonneg
  exact ge_of_tendsto (tendsto_dyadicAngleSup z)
    (eventually_atTop.mpr ⟨n, fun _ hm ↦ monotone_dyadicAngleSup z hm⟩)

/-- Every real rotation `cos θ • z.re + sin θ • z.im` is bounded above by `complexAbs z`. -/
theorem rot_le_complexAbs (z : BanachLatticeComplexification X) (θ : ℝ) :
    Real.cos θ • z.re + Real.sin θ • z.im ≤ complexAbs z := by
  let hOrd : OrderClosedTopology X := orderClosedTopology_iff_isClosed_nonneg.mpr isClosed_nonneg
  have htend : Tendsto
      (fun n : ℕ ↦ complexAbs z + (2 * Real.pi / (2 : ℝ) ^ (n + 2)) • (|z.re| + |z.im|))
      atTop (𝓝 (complexAbs z)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_two_pi_div_pow.smul (tendsto_const_nhds (x := |z.re| + |z.im|)))
  exact ge_of_tendsto htend <| Eventually.of_forall fun n ↦
    (rot_le_dyadicAngleSup_add z n θ).trans (add_le_add_left (dyadicAngleSup_le_complexAbs z n) _)

/-- **Least-upper-bound property of `complexAbs` on `[0, 2π]`**. -/
theorem isLUB_complexAbs (z : BanachLatticeComplexification X) :
    IsLUB {u : X | ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), u = Real.cos θ • z.re + Real.sin θ • z.im}
      (complexAbs z) := by
  let hOrd : OrderClosedTopology X := orderClosedTopology_iff_isClosed_nonneg.mpr isClosed_nonneg
  refine ⟨?_, fun u hu ↦ le_of_tendsto (tendsto_dyadicAngleSup z) (Eventually.of_forall fun n ↦ ?_)⟩
  · rintro _ ⟨θ, _, rfl⟩; exact rot_le_complexAbs z θ
  · refine Finset.sup'_le _ _ fun k hk ↦ hu ⟨2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ (n + 2), ⟨?_, ?_⟩,
      rfl⟩
    · positivity
    · rw [Finset.mem_range] at hk; rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) Real.two_pi_pos.le

/-- **Least-upper-bound property of `complexAbs` over all angles `θ : ℝ`**. -/
theorem isLUB_complexAbs_univ (z : BanachLatticeComplexification X) :
    IsLUB {u : X | ∃ θ : ℝ, u = Real.cos θ • z.re + Real.sin θ • z.im} (complexAbs z) := by
  refine ⟨?_, fun u hu ↦ (isLUB_complexAbs z).2 ?_⟩
  · rintro _ ⟨θ, rfl⟩; exact rot_le_complexAbs z θ
  · rintro _ ⟨θ, _, rfl⟩; exact hu ⟨θ, rfl⟩

/-- Upper-bound characterization of `complexAbs z ≤ u` over all angles `θ : ℝ`. -/
theorem complexAbs_le_iff {z : BanachLatticeComplexification X} {u : X} :
    complexAbs z ≤ u ↔ ∀ θ : ℝ, Real.cos θ • z.re + Real.sin θ • z.im ≤ u :=
  ⟨fun h θ ↦ (rot_le_complexAbs z θ).trans h,
   fun h ↦ (isLUB_complexAbs_univ z).2 (by rintro _ ⟨θ, rfl⟩; exact h θ)⟩

/-- The modulus of the real part is bounded by `complexAbs z`. -/
theorem abs_re_le_complexAbs (z : BanachLatticeComplexification X) : |z.re| ≤ complexAbs z :=
  sup_le (by simpa using rot_le_complexAbs z 0) (by simpa using rot_le_complexAbs z Real.pi)

/-- The modulus of the imaginary part is bounded by `complexAbs z`. -/
theorem abs_im_le_complexAbs (z : BanachLatticeComplexification X) : |z.im| ≤ complexAbs z :=
  sup_le (by simpa using rot_le_complexAbs z (Real.pi / 2))
    (by simpa using rot_le_complexAbs z (-(Real.pi / 2)))

/-- `complexAbs z` belongs to the positive cone $X_+$. -/
theorem complexAbs_nonneg (z : BanachLatticeComplexification X) : 0 ≤ complexAbs z :=
  (abs_nonneg z.re).trans (abs_re_le_complexAbs z)
/-- `complexAbs z` is bounded above by `|z.re| + |z.im|`. -/
theorem complexAbs_le_abs_re_add_abs_im (z : BanachLatticeComplexification X) :
    complexAbs z ≤ |z.re| + |z.im| :=
  complexAbs_le_iff.mpr fun θ ↦ add_le_add
    ((le_abs_self _).trans ((VectorLattice.abs_smul _ _).le.trans
      (by simpa using smul_le_smul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg z.re))))
    ((le_abs_self _).trans ((VectorLattice.abs_smul _ _).le.trans
      (by simpa using smul_le_smul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg z.im))))
@[simp, grind =] theorem complexAbs_zero : complexAbs (0 : BanachLatticeComplexification X) = 0 :=
  le_antisymm ((complexAbs_le_abs_re_add_abs_im 0).trans (by simp)) (complexAbs_nonneg 0)
@[simp, grind =] theorem complexAbs_eq_zero_iff {z : BanachLatticeComplexification X} :
    complexAbs z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ BanachLatticeComplexification.ext ?_ ?_, fun h ↦ h ▸ complexAbs_zero⟩
  · have hre : |z.re| ≤ 0 := h ▸ abs_re_le_complexAbs z
    exact le_antisymm ((le_abs_self z.re).trans hre) (neg_nonpos.mp ((neg_le_abs z.re).trans hre))
  · have him : |z.im| ≤ 0 := h ▸ abs_im_le_complexAbs z
    exact le_antisymm ((le_abs_self z.im).trans him) (neg_nonpos.mp ((neg_le_abs z.im).trans him))

/-- Homogeneity of the complex modulus: `complexAbs (c • z) = ‖c‖ • complexAbs z`. -/
@[simp, grind =] theorem complexAbs_smul (c : ℂ) (z : BanachLatticeComplexification X) :
    complexAbs (c • z) = ‖c‖ • complexAbs z := by
  have hle : ∀ (a : ℂ) (w : BanachLatticeComplexification X),
      complexAbs (a • w) ≤ ‖a‖ • complexAbs w := fun a w ↦
    complexAbs_le_iff.mpr fun θ ↦ by
      have hc1 : Real.cos θ * a.re + Real.sin θ * a.im = ‖a‖ * Real.cos (θ - a.arg) := by
        rw [← Complex.norm_mul_cos_arg a, ← Complex.norm_mul_sin_arg a, Real.cos_sub]; ring
      have hc2 : Real.sin θ * a.re - Real.cos θ * a.im = ‖a‖ * Real.sin (θ - a.arg) := by
        rw [← Complex.norm_mul_cos_arg a, ← Complex.norm_mul_sin_arg a, Real.sin_sub]; ring
      have hid : Real.cos θ • (a • w).re + Real.sin θ • (a • w).im =
          ‖a‖ • (Real.cos (θ - a.arg) • w.re + Real.sin (θ - a.arg) • w.im) := calc
        Real.cos θ • (a • w).re + Real.sin θ • (a • w).im
            = (Real.cos θ * a.re + Real.sin θ * a.im) • w.re +
                (Real.sin θ * a.re - Real.cos θ * a.im) • w.im := by
              simp only [smul_re, smul_im, smul_sub, smul_add, smul_smul, add_smul, sub_smul]; abel
          _ = ‖a‖ • (Real.cos (θ - a.arg) • w.re + Real.sin (θ - a.arg) • w.im) := by
              rw [hc1, hc2, smul_add, smul_smul, smul_smul]
      exact hid ▸ smul_le_smul_of_nonneg_left (rot_le_complexAbs w (θ - a.arg)) (norm_nonneg a)
  refine le_antisymm (hle c z) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hinv := smul_le_smul_of_nonneg_left (hle c⁻¹ (c • z)) (norm_nonneg c)
    rwa [inv_smul_smul₀ hc, norm_inv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc),
      one_smul] at hinv

@[simp, grind =] theorem complexAbs_neg (z : BanachLatticeComplexification X) :
    complexAbs (-z) = complexAbs z := by simpa using complexAbs_smul (-1 : ℂ) z

@[simp, grind =] theorem complexAbs_conj (z : BanachLatticeComplexification X) :
    complexAbs (star z) = complexAbs z := by
  have hle : ∀ w : BanachLatticeComplexification X, complexAbs (star w) ≤ complexAbs w :=
    fun w ↦ complexAbs_le_iff.mpr fun θ ↦ by
      have hid : Real.cos θ • (star w).re + Real.sin θ • (star w).im =
          Real.cos (-θ) • w.re + Real.sin (-θ) • w.im := by
        simp [Real.cos_neg, Real.sin_neg, neg_smul]
      exact hid ▸ rot_le_complexAbs w (-θ)
  exact le_antisymm (hle z) (by simpa only [star_star] using hle (star z))

/-- Subadditivity (triangle inequality) of the complex modulus. -/
theorem complexAbs_add_le (z w : BanachLatticeComplexification X) :
    complexAbs (z + w) ≤ complexAbs z + complexAbs w :=
  complexAbs_le_iff.mpr fun θ ↦ by
    have hid : Real.cos θ • (z + w).re + Real.sin θ • (z + w).im =
        (Real.cos θ • z.re + Real.sin θ • z.im) + (Real.cos θ • w.re + Real.sin θ • w.im) := by
      simp only [add_re, add_im, smul_add]; abel
    exact hid ▸ add_le_add (rot_le_complexAbs z θ) (rot_le_complexAbs w θ)

/-- On the real slice `ofReal x`, the complex modulus agrees with the Riesz modulus `|x|`. -/
@[simp, grind =] theorem complexAbs_ofReal (x : X) : complexAbs (ofReal x) = |x| :=
  le_antisymm ((complexAbs_le_abs_re_add_abs_im (ofReal x)).trans (by simp))
    (abs_re_le_complexAbs (ofReal x))

/-- Both component norms `‖z.re‖` and `‖z.im‖` are bounded by `‖complexAbs z‖`. -/
theorem max_norm_re_im_le_norm_complexAbs (z : BanachLatticeComplexification X) :
    max ‖z.re‖ ‖z.im‖ ≤ ‖complexAbs z‖ :=
  max_le
    (HasSolidNorm.solid
      ((abs_re_le_complexAbs z).trans_eq (abs_of_nonneg (complexAbs_nonneg z)).symm))
    (HasSolidNorm.solid
      ((abs_im_le_complexAbs z).trans_eq (abs_of_nonneg (complexAbs_nonneg z)).symm))

/-- `‖complexAbs z‖` is bounded above by `‖z.re‖ + ‖z.im‖`. -/
theorem norm_complexAbs_le_norm_re_add_norm_im (z : BanachLatticeComplexification X) :
    ‖complexAbs z‖ ≤ ‖z.re‖ + ‖z.im‖ :=
  (norm_le_norm_of_nonneg_of_le (complexAbs_nonneg z) (complexAbs_le_abs_re_add_abs_im z)).trans
    ((norm_add_le |z.re| |z.im|).trans_eq (by rw [norm_abs_eq_norm, norm_abs_eq_norm]))

/-! #### Normed Space Structure and Completeness -/

/-- `NormedSpace.Core ℂ` certificate for the complex Banach lattice norm `‖z‖ = ‖complexAbs z‖`. -/
theorem normedSpaceCore : NormedSpace.Core ℂ (BanachLatticeComplexification X) where
  norm_nonneg z := norm_nonneg (complexAbs z)
  norm_eq_zero_iff z := by rw [norm_def, norm_eq_zero, complexAbs_eq_zero_iff]
  norm_smul c z := by
    rw [norm_def, complexAbs_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg c), ← norm_def]
  norm_triangle z w :=
    (norm_le_norm_of_nonneg_of_le (complexAbs_nonneg (z + w)) (complexAbs_add_le z w)).trans
      (norm_add_le (complexAbs z) (complexAbs w))

/-- `NormedAddCommGroup` structure on `BanachLatticeComplexification X` via `‖z‖ = ‖complexAbs z‖`.
-/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BanachLatticeComplexification X) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Complex `NormedSpace ℂ` structure on `BanachLatticeComplexification X`. `NormedSpace ℝ` is
inherited diamond-free via `NormedSpace.complexToReal`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (BanachLatticeComplexification X) :=
  NormedSpace.ofCore normedSpaceCore

/-- The norm of the real part is at most `‖z‖`. -/
theorem norm_re_le (z : BanachLatticeComplexification X) : ‖z.re‖ ≤ ‖z‖ :=
  (le_max_left ‖z.re‖ ‖z.im‖).trans (max_norm_re_im_le_norm_complexAbs z)
/-- The norm of the imaginary part is at most `‖z‖`. -/
theorem norm_im_le (z : BanachLatticeComplexification X) : ‖z.im‖ ≤ ‖z‖ :=
  (le_max_right ‖z.re‖ ‖z.im‖).trans (max_norm_re_im_le_norm_complexAbs z)
@[simp, grind =] theorem norm_conj (z : BanachLatticeComplexification X) : ‖star z‖ = ‖z‖ := by
  simp only [norm_def, complexAbs_conj]
@[simp, grind =] theorem norm_ofReal (x : X) : ‖ofReal x‖ = ‖x‖ := by
  rw [norm_def, complexAbs_ofReal, norm_abs_eq_norm]
/-- Continuous `ℝ`-linear equivalence `BanachLatticeComplexification X ≃L[ℝ] X × X`. -/
noncomputable def equivProd : BanachLatticeComplexification X ≃L[ℝ] X × X :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun z ↦ (z.re, z.im), invFun := fun p ↦ ⟨p.1, p.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } 1 2
    (fun z ↦ by simpa [Prod.norm_def] using ⟨norm_re_le z, norm_im_le z⟩)
    (fun p ↦ by
      refine (norm_complexAbs_le_norm_re_add_norm_im
        (⟨p.1, p.2⟩ : BanachLatticeComplexification X)).trans ?_
      have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      dsimp only; linarith)
@[simp, grind =] theorem equivProd_apply (z : BanachLatticeComplexification X) :
    equivProd z = (z.re, z.im) := rfl
@[simp, grind =] theorem equivProd_symm_apply (p : X × X) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl
/-- `BanachLatticeComplexification X` is a complete complex Banach space. -/
instance instCompleteSpace : CompleteSpace (BanachLatticeComplexification X) :=
  ((equivProd (X := X)).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (equivProd (X := X)).surjective).2 inferInstance
/-- The real slice embedding `x ↦ ⟨x, 0⟩` as an `ℝ`-linear isometry. -/
noncomputable def ofRealLI : X →ₗᵢ[ℝ] BanachLatticeComplexification X where
  toLinearMap := ofReal; norm_map' := norm_ofReal
/-- Definitional formula for `BanachLatticeComplexification.ofRealLI`. -/
theorem ofRealLI_def (x : X) : ofRealLI x = ofReal x := rfl
@[simp, grind =] theorem ofRealLI_apply (x : X) : ofRealLI x = ofReal x := rfl
/-- Real-part projection `z ↦ z.re` as a contractive continuous `ℝ`-linear map. -/
noncomputable def reCLM : BanachLatticeComplexification X →L[ℝ] X :=
  reLM.mkContinuous 1 fun z ↦ by simpa using norm_re_le z
/-- Definitional evaluation of `BanachLatticeComplexification.reCLM`. -/
theorem reCLM_def (z : BanachLatticeComplexification X) : reCLM z = z.re := rfl
@[simp, grind =] theorem reCLM_apply (z : BanachLatticeComplexification X) : reCLM z = z.re := rfl
/-- Imaginary-part projection `z ↦ z.im` as a contractive continuous `ℝ`-linear map. -/
noncomputable def imCLM : BanachLatticeComplexification X →L[ℝ] X :=
  imLM.mkContinuous 1 fun z ↦ by simpa using norm_im_le z
/-- Definitional evaluation of `BanachLatticeComplexification.imCLM`. -/
theorem imCLM_def (z : BanachLatticeComplexification X) : imCLM z = z.im := rfl
@[simp, grind =] theorem imCLM_apply (z : BanachLatticeComplexification X) : imCLM z = z.im := rfl
end ComplexModulus

/-! #### Complexification of Operators, Canonical Identifications, and Complex Regularity -/

section OperatorComplexify
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]

/-- Complexification `S_ℂ (x + i y) = S x + i S y` of a continuous `ℝ`-linear operator
`S : X →L[ℝ] Y` between real Banach lattices. -/
noncomputable def complexify (S : X →L[ℝ] Y) :
    BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨S z.re, S z.im⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
    (2 * ‖S‖) fun z ↦ by
      calc ‖(⟨S z.re, S z.im⟩ : BanachLatticeComplexification Y)‖
          ≤ ‖S z.re‖ + ‖S z.im‖ := norm_complexAbs_le_norm_re_add_norm_im _
        _ ≤ ‖S‖ * ‖z.re‖ + ‖S‖ * ‖z.im‖ := add_le_add (S.le_opNorm z.re) (S.le_opNorm z.im)
        _ ≤ ‖S‖ * ‖z‖ + ‖S‖ * ‖z‖ := add_le_add
            (mul_le_mul_of_nonneg_left (norm_re_le z) (norm_nonneg S))
            (mul_le_mul_of_nonneg_left (norm_im_le z) (norm_nonneg S))
        _ = 2 * ‖S‖ * ‖z‖ := by ring

/-- Definitional evaluation of `BanachLatticeComplexification.complexify`. -/
theorem complexify_def (S : X →L[ℝ] Y) (z : BanachLatticeComplexification X) :
    complexify S z = ⟨S z.re, S z.im⟩ := rfl
@[simp, grind =] theorem complexify_apply_re (S : X →L[ℝ] Y) (z : BanachLatticeComplexification X) :
    (complexify S z).re = S z.re := rfl
@[simp, grind =] theorem complexify_apply_im (S : X →L[ℝ] Y) (z : BanachLatticeComplexification X) :
    (complexify S z).im = S z.im := rfl
@[simp, grind =] theorem complexify_ofReal (S : X →L[ℝ] Y) (x : X) :
    complexify S (ofReal x) = ofReal (S x) := by ext <;> simp
@[simp, grind =] theorem complexify_id :
    complexify (ContinuousLinearMap.id ℝ X) =
      ContinuousLinearMap.id ℂ (BanachLatticeComplexification X) := by ext z <;> simp
@[simp, grind =] theorem complexify_comp (T : Y →L[ℝ] Z) (S : X →L[ℝ] Y) :
    complexify (T.comp S) = (complexify T).comp (complexify S) := by ext z <;> simp
@[simp, grind =] theorem complexify_add (S T : X →L[ℝ] Y) :
    complexify (S + T) = complexify S + complexify T := by ext z <;> simp
@[simp, grind =] theorem complexify_smul (c : ℝ) (S : X →L[ℝ] Y) :
    complexify (c • S) = (c : ℂ) • complexify S := by ext z <;> simp

/-- If `S : X →L[ℝ] Y` is positive (`0 ≤ S`), then `|S_ℂ z| ≤ S |z|` for every `z`. -/
theorem complexAbs_complexify_le {S : X →L[ℝ] Y} (hS : ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ S x)
    (z : BanachLatticeComplexification X) :
    complexAbs (complexify S z) ≤ S (complexAbs z) := by
  have hmono : Monotone S := fun a b hab ↦
    sub_nonneg.mp (by simpa only [map_sub] using hS (sub_nonneg.mpr hab))
  refine complexAbs_le_iff.mpr fun θ ↦ ?_
  have hid : Real.cos θ • (complexify S z).re + Real.sin θ • (complexify S z).im =
      S (Real.cos θ • z.re + Real.sin θ • z.im) := by simp
  exact hid ▸ hmono (rot_le_complexAbs z θ)

/-- **Operator-norm preservation for positive operators**: if `0 ≤ S`, then `‖complexify S‖ = ‖S‖`.
-/
theorem norm_complexify_of_nonneg {S : X →L[ℝ] Y} (hS : ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ S x) :
    ‖complexify S‖ = ‖S‖ := by
  refine le_antisymm ((complexify S).opNorm_le_bound (norm_nonneg S) fun z ↦ ?_)
    (S.opNorm_le_bound (norm_nonneg (complexify S)) fun x ↦ ?_)
  · exact (norm_le_norm_of_nonneg_of_le (complexAbs_nonneg _)
      (complexAbs_complexify_le hS z)).trans (S.le_opNorm (complexAbs z))
  · simpa using (complexify S).le_opNorm (ofReal x)

/-- Any continuous Riesz homomorphism `S : X →L[ℝ] Y` (`S (a ⊔ b) = S a ⊔ S b`) intertwines
`complexAbs`: `complexAbs (complexify S z) = S (complexAbs z)`. -/
theorem complexAbs_complexify_of_map_sup (S : X →L[ℝ] Y)
    (hsup : ∀ a b : X, S (a ⊔ b) = S a ⊔ S b) (z : BanachLatticeComplexification X) :
    complexAbs (complexify S z) = S (complexAbs z) := by
  have hdyadic : ∀ n : ℕ, dyadicAngleSup (complexify S z) n = S (dyadicAngleSup z n) := fun n ↦ by
    have hne : (Finset.range (2 ^ (n + 2))).Nonempty :=
      Finset.nonempty_range_iff.mpr (by positivity)
    rw [dyadicAngleSup_def, dyadicAngleSup_def, Finset.apply_sup'_eq_sup'_comp hne _ hsup]
    exact Finset.sup'_congr hne rfl fun _ _ ↦ by simp [Function.comp_apply]
  have ht2 : Tendsto (fun n ↦ dyadicAngleSup (complexify S z) n) atTop (𝓝 (S (complexAbs z))) := by
    simp_rw [hdyadic]; exact (S.continuous.tendsto (complexAbs z)).comp (tendsto_dyadicAngleSup z)
  exact tendsto_nhds_unique (tendsto_dyadicAngleSup (complexify S z)) ht2

/-- Any join-preserving continuous linear equivalence `S : X ≃L[ℝ] Y` satisfies
`complexAbs (complexify S.toContinuousLinearMap z) = S (complexAbs z)`. -/
theorem complexAbs_complexify_equiv (S : X ≃L[ℝ] Y)
    (hsup : ∀ a b : X, S (a ⊔ b) = S a ⊔ S b) (z : BanachLatticeComplexification X) :
    complexAbs (complexify S.toContinuousLinearMap z) = S (complexAbs z) :=
  complexAbs_complexify_of_map_sup S.toContinuousLinearMap hsup z

/-! #### Real and Imaginary Parts of Complex Operators and `IsComplexRegular` -/

/-- Real part `rePart T : X →L[ℝ] Y` of `T : BanachLatticeComplexification X →L[ℂ]
BanachLatticeComplexification Y`. -/
noncomputable def rePart
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) : X →L[ℝ] Y :=
  reCLM.comp ((T.restrictScalars ℝ).comp ofRealLI.toContinuousLinearMap)
/-- Definitional formula for `BanachLatticeComplexification.rePart`. -/
theorem rePart_def (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) :
    rePart T = reCLM.comp ((T.restrictScalars ℝ).comp ofRealLI.toContinuousLinearMap) := rfl
@[simp, grind =] theorem rePart_apply
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) (x : X) :
    rePart T x = (T (ofReal x)).re := rfl
/-- Imaginary part `imPart T : X →L[ℝ] Y` of `T : BanachLatticeComplexification X →L[ℂ]
BanachLatticeComplexification Y`. -/
noncomputable def imPart
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) : X →L[ℝ] Y :=
  imCLM.comp ((T.restrictScalars ℝ).comp ofRealLI.toContinuousLinearMap)
/-- Definitional formula for `BanachLatticeComplexification.imPart`. -/
theorem imPart_def (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) :
    imPart T = imCLM.comp ((T.restrictScalars ℝ).comp ofRealLI.toContinuousLinearMap) := rfl
@[simp, grind =] theorem imPart_apply
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) (x : X) :
    imPart T x = (T (ofReal x)).im := rfl
/-- Evaluation of `T` on the real slice: `T (ofReal x) = ⟨rePart T x, imPart T x⟩`. -/
theorem apply_ofReal_eq_rePart_imPart
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) (x : X) :
    T (ofReal x) = ⟨rePart T x, imPart T x⟩ := by ext <;> rfl
/-- Canonical decomposition `T = complexify (rePart T) + Complex.I • complexify (imPart T)`. -/
theorem eq_complexify_rePart_add_I_smul_imPart
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) :
    T = complexify (rePart T) + Complex.I • complexify (imPart T) := by
  refine ContinuousLinearMap.ext fun z ↦ BanachLatticeComplexification.ext ?_ ?_
  · conv_lhs => rw [← ofReal_re_add_I_smul_ofReal_im z, map_add, map_smul,
      apply_ofReal_eq_rePart_imPart, apply_ofReal_eq_rePart_imPart]
    simp
  · conv_lhs => rw [← ofReal_re_add_I_smul_ofReal_im z, map_add, map_smul,
      apply_ofReal_eq_rePart_imPart, apply_ofReal_eq_rePart_imPart]
    simp [add_comm]

@[simp, grind =] theorem rePart_complexify (S : X →L[ℝ] Y) : rePart (complexify S) = S := by
  ext x; simp
@[simp, grind =] theorem imPart_complexify (S : X →L[ℝ] Y) : imPart (complexify S) = 0 := by
  ext x; simp

/-- A bounded `ℂ`-linear operator `T : BanachLatticeComplexification X →L[ℂ]
BanachLatticeComplexification Y` is *complex regular* if both `rePart T` and `imPart T` satisfy
`ContinuousLinearMap.IsRegular`. -/
def IsComplexRegular
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) : Prop :=
  (rePart T).IsRegular ∧ (imPart T).IsRegular
/-- Definitional formula for `BanachLatticeComplexification.IsComplexRegular`. -/
theorem isComplexRegular_def
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) :
    IsComplexRegular T = ((rePart T).IsRegular ∧ (imPart T).IsRegular) := rfl
@[simp, grind =] theorem isComplexRegular_iff
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y} :
    IsComplexRegular T ↔ (rePart T).IsRegular ∧ (imPart T).IsRegular := Iff.rfl
@[grind =] theorem isComplexRegular_complexify_iff {S : X →L[ℝ] Y} :
    IsComplexRegular (complexify S) ↔ S.IsRegular :=
  ⟨fun h ↦ by simpa only [rePart_complexify] using h.1,
   fun h ↦ ⟨by simpa only [rePart_complexify] using h,
     by simpa only [imPart_complexify] using ContinuousLinearMap.isRegular_zero⟩⟩

end OperatorComplexify

section CanonicalIdentifications

private lemma complexAbs_real_eq_norm_aux (z : BanachLatticeComplexification ℝ) :
    complexAbs z = ‖(⟨z.re, z.im⟩ : ℂ)‖ := by
  have hz : z = (⟨z.re, z.im⟩ : ℂ) • ofReal (1 : ℝ) := by ext <;> simp
  conv_lhs => rw [hz]
  simp

/-- Canonical `ℂ`-linear isometric isomorphism `BanachLatticeComplexification ℝ ≃ₗᵢ[ℂ] ℂ` sending
`⟨x, y⟩ ↦ x + y * I`. -/
noncomputable def equivComplex : BanachLatticeComplexification ℝ ≃ₗᵢ[ℂ] ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun w := ⟨w.re, w.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c z := by
    apply Complex.ext <;> simp only [smul_re, smul_im, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, RingHom.id_apply]
  norm_map' z := by
    change ‖(⟨z.re, z.im⟩ : ℂ)‖ = ‖z‖
    rw [norm_def, complexAbs_real_eq_norm_aux, Real.norm_of_nonneg (norm_nonneg _)]

/-- Definitional formula for `BanachLatticeComplexification.equivComplex`. -/
theorem equivComplex_def (z : BanachLatticeComplexification ℝ) :
    equivComplex z = ⟨z.re, z.im⟩ := rfl
@[simp, grind =] theorem equivComplex_re (z : BanachLatticeComplexification ℝ) :
    (equivComplex z).re = z.re := rfl
@[simp, grind =] theorem equivComplex_im (z : BanachLatticeComplexification ℝ) :
    (equivComplex z).im = z.im := rfl
@[simp, grind =] theorem equivComplex_symm_re (w : ℂ) : (equivComplex.symm w).re = w.re := rfl
@[simp, grind =] theorem equivComplex_symm_im (w : ℂ) : (equivComplex.symm w).im = w.im := rfl
@[simp, grind =] theorem complexAbs_eq_norm_equivComplex (z : BanachLatticeComplexification ℝ) :
    complexAbs z = ‖equivComplex z‖ := complexAbs_real_eq_norm_aux z
@[simp, grind =] theorem equivComplex_one :
    equivComplex (1 : BanachLatticeComplexification ℝ) = 1 := rfl
@[simp, grind =] theorem equivComplex_mul (z w : BanachLatticeComplexification ℝ) :
    equivComplex (z * w) = equivComplex z * equivComplex w := by apply Complex.ext <;> simp

private lemma complexAbs_continuousMap_apply_aux {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (z : BanachLatticeComplexification C(K, ℝ)) (t : K) :
    (complexAbs z) t = ‖(⟨z.re t, z.im t⟩ : ℂ)‖ := by
  let evalT : C(K, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have h := complexAbs_complexify_of_map_sup evalT (fun _ _ ↦ rfl) z
  have heq : complexify evalT z = (⟨z.re t, z.im t⟩ : BanachLatticeComplexification ℝ) := rfl
  rw [heq, complexAbs_real_eq_norm_aux] at h; exact h.symm

/-- Canonical `ℂ`-linear isometric isomorphism
`BanachLatticeComplexification C(K, ℝ) ≃ₗᵢ[ℂ] C(K, ℂ)` on any compact topological space `K`. -/
noncomputable def equivContinuousMap (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    BanachLatticeComplexification C(K, ℝ) ≃ₗᵢ[ℂ] C(K, ℂ) where
  toFun z := ⟨fun t ↦ ⟨z.re t, z.im t⟩,
    ((Complex.continuous_ofReal.comp z.re.continuous).add
      ((Complex.continuous_ofReal.comp z.im.continuous).mul continuous_const)).congr
      fun t ↦ (Complex.mk_eq_add_mul_I (z.re t) (z.im t)).symm⟩
  invFun F := ⟨⟨fun t ↦ (F t).re, Complex.continuous_re.comp F.continuous⟩,
    ⟨fun t ↦ (F t).im, Complex.continuous_im.comp F.continuous⟩⟩
  left_inv _ := by ext t <;> rfl
  right_inv _ := by ext t; rfl
  map_add' _ _ := by ext t; apply Complex.ext <;> simp
  map_smul' _ _ := by ext t; apply Complex.ext <;> simp
  norm_map' z := by
    let F : C(K, ℂ) := ⟨fun t ↦ ⟨z.re t, z.im t⟩,
      ((Complex.continuous_ofReal.comp z.re.continuous).add
        ((Complex.continuous_ofReal.comp z.im.continuous).mul continuous_const)).congr
        fun t ↦ (Complex.mk_eq_add_mul_I (z.re t) (z.im t)).symm⟩
    change ‖F‖ = ‖z‖; rw [norm_def]
    refine le_antisymm
      ((ContinuousMap.norm_le F (norm_nonneg (complexAbs z))).mpr fun t ↦ ?_)
      ((ContinuousMap.norm_le (complexAbs z) (norm_nonneg F)).mpr fun t ↦ ?_)
    · change ‖(⟨z.re t, z.im t⟩ : ℂ)‖ ≤ ‖complexAbs z‖
      rw [← complexAbs_continuousMap_apply_aux z t]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (ContinuousMap.norm_coe_le_norm (complexAbs z) t))
    · rw [Real.norm_eq_abs, complexAbs_continuousMap_apply_aux z t, abs_of_nonneg (norm_nonneg _)]
      exact ContinuousMap.norm_coe_le_norm F t

@[simp, grind =] theorem equivContinuousMap_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (z : BanachLatticeComplexification C(K, ℝ)) (t : K) :
    equivContinuousMap K z t = ⟨z.re t, z.im t⟩ := rfl
@[simp, grind =] theorem equivContinuousMap_symm_re_apply {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (F : C(K, ℂ)) (t : K) : ((equivContinuousMap K).symm F).re t = (F t).re := rfl
@[simp, grind =] theorem equivContinuousMap_symm_im_apply {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (F : C(K, ℂ)) (t : K) : ((equivContinuousMap K).symm F).im t = (F t).im := rfl
@[simp, grind =] theorem complexAbs_continuousMap_apply {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (z : BanachLatticeComplexification C(K, ℝ)) (t : K) :
    (complexAbs z) t = ‖equivContinuousMap K z t‖ := complexAbs_continuousMap_apply_aux z t
@[simp, grind =] theorem equivContinuousMap_one (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    equivContinuousMap K 1 = 1 := by ext t; apply Complex.ext <;> simp
@[simp, grind =] theorem equivContinuousMap_mul {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (z w : BanachLatticeComplexification C(K, ℝ)) :
    equivContinuousMap K (z * w) = equivContinuousMap K z * equivContinuousMap K w := by
  ext t; apply Complex.ext <;> simp

/-- Coordinatewise formula for `complexAbs` on finite `Pi` products `ι → ℝ`. -/
@[simp, grind =] theorem complexAbs_pi_apply {ι : Type*} [Fintype ι]
    (z : BanachLatticeComplexification (ι → ℝ)) (i : ι) :
    complexAbs z i = ‖(⟨z.re i, z.im i⟩ : ℂ)‖ := by
  have h := complexAbs_complexify_of_map_sup (ContinuousLinearMap.proj (R := ℝ) i)
    (fun _ _ ↦ rfl) z
  have heq : complexify (ContinuousLinearMap.proj (R := ℝ) i) z =
      (⟨z.re i, z.im i⟩ : BanachLatticeComplexification ℝ) := rfl
  rw [heq, complexAbs_real_eq_norm_aux] at h; exact h.symm

end CanonicalIdentifications

/-! ### Section 3: Complex Banach Lattice Algebras and Huijsmans's Inequality -/

section PolarTentHelpers

private noncomputable def angleTent (N k : ℕ) (α : Real.Angle) : ℝ :=
  max 0 (1 - ((N : ℝ) / (2 * Real.pi)) *
    ‖α - ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : Real.Angle)‖)

private lemma angleTent_nonneg (N k : ℕ) (α : Real.Angle) : 0 ≤ angleTent N k α := le_max_left 0 _

private lemma angleTent_le_one {N : ℕ} (k : ℕ) (α : Real.Angle) : angleTent N k α ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (mul_nonneg (by positivity) (norm_nonneg _)))

private lemma continuous_angleTent (N k : ℕ) : Continuous (angleTent N k) :=
  continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_id.sub continuous_const).norm))

private lemma angleTent_eq_zero_of_norm_ge {N k : ℕ} (hN : 0 < N) {α : Real.Angle}
    (hge : 2 * Real.pi / (N : ℝ) ≤
      ‖α - ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : Real.Angle)‖) :
    angleTent N k α = 0 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  refine max_eq_left (sub_nonpos.mpr ?_)
  calc (1 : ℝ) = ((N : ℝ) / (2 * Real.pi)) * (2 * Real.pi / (N : ℝ)) := by field_simp
    _ ≤ ((N : ℝ) / (2 * Real.pi)) *
          ‖α - ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : Real.Angle)‖ :=
        mul_le_mul_of_nonneg_left hge (by positivity)

private lemma norm_angle_coe_eq_abs {x : ℝ} (hx : |x| ≤ Real.pi) : ‖(x : Real.Angle)‖ = |x| := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2pi.ne').mpr
    (by rw [abs_of_pos h2pi]; linarith)

private lemma sum_angleTent_eq_one {N : ℕ} (hN : 4 ≤ N) (ψ : ℝ) :
    ∑ k ∈ Finset.range N, angleTent N k (ψ : Real.Angle) = 1 := by
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  set m₀ : ℤ := ⌊ψ / (2 * Real.pi)⌋
  set ψ₀ : ℝ := ψ - (m₀ : ℝ) * (2 * Real.pi)
  have hψ_coe : (ψ : Real.Angle) = (ψ₀ : Real.Angle) :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨m₀, by dsimp [ψ₀]; ring⟩
  have hψ₀_nonneg : 0 ≤ ψ₀ := by
    dsimp [ψ₀]; linarith [(le_div_iff₀ h2pi_pos).mp (Int.floor_le (ψ / (2 * Real.pi)))]
  have hψ₀_lt : ψ₀ < 2 * Real.pi := by
    dsimp [ψ₀]; linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (ψ / (2 * Real.pi)))]
  set t : ℝ := (N : ℝ) * ψ₀ / (2 * Real.pi)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_lt : t < (N : ℝ) := by dsimp [t]; rw [div_lt_iff₀ h2pi_pos]; nlinarith
  set jz : ℤ := ⌊t⌋
  have hjz_nonneg : 0 ≤ jz := Int.floor_nonneg.mpr ht_nonneg
  have hjz_lt : jz < (N : ℤ) := Int.floor_lt.mpr ht_lt
  set j : ℕ := jz.toNat
  have hj_cast : (j : ℤ) = jz := Int.toNat_of_nonneg hjz_nonneg
  have hj_real : (j : ℝ) = (jz : ℝ) := by exact_mod_cast hj_cast
  have hj_lt : j < N := by omega
  set s : ℝ := t - (j : ℝ)
  have hs_nonneg : 0 ≤ s := by dsimp [s]; rw [hj_real]; exact sub_nonneg.mpr (Int.floor_le t)
  have hs_lt_one : s < 1 := by dsimp [s]; rw [hj_real]; linarith [Int.lt_floor_add_one t]
  have hψ₀_eq : ψ₀ = (2 * Real.pi / (N : ℝ)) * ((j : ℝ) + s) := by
    rw [show (j : ℝ) + s = t by simp [s]]; dsimp [t]; field_simp
  set k₁ : ℕ := (j + 1) % N
  have hk₁_lt : k₁ < N := Nat.mod_lt _ hN_pos
  have hjk₁_ne : j ≠ k₁ := by
    dsimp [k₁]; by_cases h1 : j + 1 < N
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [show j + 1 = N by omega, Nat.mod_self]; omega
  have hstep_le_pi : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hNR_pos]; nlinarith [Real.pi_pos]
  have hval_j : angleTent N j (ψ₀ : Real.Angle) = 1 - s := by
    dsimp [angleTent]; rw [← Real.Angle.coe_sub]
    have hdiff : ψ₀ - 2 * Real.pi * (j : ℝ) / (N : ℝ) = (2 * Real.pi / (N : ℝ)) * s := by
      rw [hψ₀_eq]; ring
    have hnorm : ‖((ψ₀ - 2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : Real.Angle)‖ =
        (2 * Real.pi / (N : ℝ)) * s := by
      rw [hdiff, norm_angle_coe_eq_abs, abs_of_nonneg (by positivity)]
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) hs_lt_one.le).trans hstep_le_pi
    rw [hnorm, show (N : ℝ) / (2 * Real.pi) * ((2 * Real.pi / (N : ℝ)) * s) = s by field_simp,
      max_eq_right (by linarith)]
  have hval_k₁ : angleTent N k₁ (ψ₀ : Real.Angle) = s := by
    dsimp [angleTent]
    have hθ_k₁ : ((2 * Real.pi * (k₁ : ℝ) / (N : ℝ) : ℝ) : Real.Angle) =
        ((2 * Real.pi * ((j : ℝ) + 1) / (N : ℝ) : ℝ) : Real.Angle) := by
      dsimp [k₁]; by_cases h1 : j + 1 < N
      · rw [Nat.mod_eq_of_lt h1]; push_cast; rfl
      · have hj_eq : j + 1 = N := by omega
        have hj_r : (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hj_eq
        rw [hj_eq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, hj_r,
          mul_div_cancel_right₀ _ hNR_pos.ne', Real.Angle.coe_zero, Real.Angle.coe_two_pi]
    rw [hθ_k₁, ← Real.Angle.coe_sub]
    have hdiff : ψ₀ - 2 * Real.pi * ((j : ℝ) + 1) / (N : ℝ) =
        -((2 * Real.pi / (N : ℝ)) * (1 - s)) := by rw [hψ₀_eq]; ring
    have h1s : 0 ≤ 1 - s := by linarith
    have hnorm : ‖((ψ₀ - 2 * Real.pi * ((j : ℝ) + 1) / (N : ℝ) : ℝ) : Real.Angle)‖ =
        (2 * Real.pi / (N : ℝ)) * (1 - s) := by
      rw [hdiff, norm_angle_coe_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans hstep_le_pi
    rw [hnorm, show (N : ℝ) / (2 * Real.pi) * ((2 * Real.pi / (N : ℝ)) * (1 - s)) = 1 - s by
      field_simp, sub_sub_cancel, max_eq_right hs_nonneg]
  have hval_other : ∀ k ∈ Finset.range N, k ≠ j → k ≠ k₁ →
      angleTent N k (ψ₀ : Real.Angle) = 0 := fun k hk hkj hkk₁ ↦ by
    refine angleTent_eq_zero_of_norm_ge hN_pos ?_
    rw [← Real.Angle.coe_sub]
    change 2 * Real.pi / (N : ℝ) ≤
      ‖((ψ₀ - 2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi))‖
    rw [AddCircle.norm_eq (2 * Real.pi)]
    set q : ℤ := round ((2 * Real.pi)⁻¹ * (ψ₀ - 2 * Real.pi * (k : ℝ) / (N : ℝ)))
    set d : ℤ := (j : ℤ) - (k : ℤ) - (N : ℤ) * q
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hd_ne0 : d ≠ 0 := fun hd0 ↦ hkj <| by
      have hmod : (j : ℤ) % (N : ℤ) = (k : ℤ) % (N : ℤ) := by
        rw [show (j : ℤ) = (k : ℤ) + (N : ℤ) * q by linarith, Int.add_mul_emod_self_left]
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj_lt),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk_lt)] at hmod
      exact (by exact_mod_cast hmod : j = k).symm
    have hd_ne_neg1 : d ≠ -1 := fun hd1 ↦ hkk₁ <| by
      have hmod : ((j : ℤ) + 1) % (N : ℤ) = (k : ℤ) % (N : ℤ) := by
        rw [show (j : ℤ) + 1 = (k : ℤ) + (N : ℤ) * q by linarith, Int.add_mul_emod_self_left]
      have hk_mod : (k : ℤ) % (N : ℤ) = (k : ℤ) :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk_lt)
      rw [hk_mod] at hmod
      exact (by exact_mod_cast hmod : (j + 1) % N = k).symm
    have hds_ge_one : 1 ≤ |(d : ℝ) + s| := by
      rcases le_or_gt 1 d with hd_pos | hd_le0
      · have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h2 : (d : ℝ) ≤ -2 := by exact_mod_cast (show d ≤ -2 by omega)
        rw [abs_of_neg (by linarith)]; linarith
    have hexpr : ψ₀ - 2 * Real.pi * (k : ℝ) / (N : ℝ) - (q : ℝ) * (2 * Real.pi) =
        (2 * Real.pi / (N : ℝ)) * ((d : ℝ) + s) := by
      rw [hψ₀_eq]; push_cast [d]; field_simp; ring
    rw [hexpr, abs_mul, abs_of_pos (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hds_ge_one
  simp_rw [hψ_coe]
  have hpair_sub : ({j, k₁} : Finset ℕ) ⊆ Finset.range N := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
  rw [← Finset.sum_subset hpair_sub (fun k hk hnot ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hval_other k hk hnot.1 hnot.2), Finset.sum_pair hjk₁_ne, hval_j, hval_k₁]
  ring

private lemma per_lip_mul_angleTent_le {N k : ℕ} (hN : 0 < N) {g : ℝ → ℝ}
    (hper : ∀ x : ℝ, ∀ m : ℤ, g (x + m * (2 * Real.pi)) = g x)
    (hlip : ∀ x y : ℝ, |g x - g y| ≤ |x - y|) (ψ : ℝ) :
    |g ψ - g (2 * Real.pi * (k : ℝ) / (N : ℝ))| * angleTent N k (ψ : Real.Angle) ≤
      (2 * Real.pi / (N : ℝ)) * angleTent N k (ψ : Real.Angle) := by
  set θ_k : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  by_cases hge : 2 * Real.pi / (N : ℝ) ≤ ‖(ψ : Real.Angle) - (θ_k : Real.Angle)‖
  · simp [angleTent_eq_zero_of_norm_ge hN hge]
  · push Not at hge; rw [← Real.Angle.coe_sub] at hge
    change ‖((ψ - θ_k : ℝ) : AddCircle (2 * Real.pi))‖ < 2 * Real.pi / (N : ℝ) at hge
    rw [AddCircle.norm_eq (2 * Real.pi)] at hge
    set q : ℤ := round ((2 * Real.pi)⁻¹ * (ψ - θ_k))
    set θ' : ℝ := θ_k + (q : ℝ) * (2 * Real.pi)
    have habs : |ψ - θ'| ≤ 2 * Real.pi / (N : ℝ) :=
      ((show ψ - θ' = ψ - θ_k - (q : ℝ) * (2 * Real.pi) by dsimp [θ']; ring) ▸ hge).le
    exact mul_le_mul_of_nonneg_right
      (hper θ_k q ▸ (hlip ψ θ').trans habs) (angleTent_nonneg N k _)

private noncomputable def polarTent (N k : ℕ) (w : ℂ) : ℝ :=
  ‖w‖ * angleTent N k (w.arg : Real.Angle)

private lemma polarTent_nonneg (N k : ℕ) (w : ℂ) : 0 ≤ polarTent N k w :=
  mul_nonneg (norm_nonneg w) (angleTent_nonneg N k _)

private lemma continuous_polarTent (N k : ℕ) : Continuous (polarTent N k) := by
  rw [continuous_iff_continuousAt]; intro w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun z hz ↦ ?_⟩
    simp only [polarTent, norm_zero, zero_mul, dist_zero_right] at hz ⊢
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (angleTent_nonneg N k _))]
    exact (mul_le_of_le_one_right (norm_nonneg z) (angleTent_le_one k _)).trans_lt hz
  · exact continuous_norm.continuousAt.mul
      ((continuous_angleTent N k).continuousAt.comp (Complex.continuousAt_arg_coe_angle hw))

private lemma sum_polarTent_eq_norm {N : ℕ} (hN : 4 ≤ N) (w : ℂ) :
    ∑ k ∈ Finset.range N, polarTent N k w = ‖w‖ := by
  simp only [polarTent, ← Finset.mul_sum, sum_angleTent_eq_one hN w.arg, mul_one]

private lemma abs_sub_sum_polarTent_le {N : ℕ} (hN : 4 ≤ N) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {g : ℝ → ℝ} (hper : ∀ x : ℝ, ∀ m : ℤ, g (x + m * (2 * Real.pi)) = g x)
    (hlip : ∀ x y : ℝ, |g x - g y| ≤ |x - y|) :
    |‖w‖ * g w.arg - ∑ k ∈ Finset.range N,
        g (2 * Real.pi * (k : ℝ) / (N : ℝ)) * polarTent N k w| ≤ 2 * Real.pi / (N : ℝ) := by
  have h1 := sum_angleTent_eq_one hN w.arg
  have hid : ‖w‖ * g w.arg - ∑ k ∈ Finset.range N,
        g (2 * Real.pi * (k : ℝ) / (N : ℝ)) * polarTent N k w =
      ‖w‖ * ∑ k ∈ Finset.range N,
        (g w.arg - g (2 * Real.pi * (k : ℝ) / (N : ℝ))) * angleTent N k (w.arg : Real.Angle) := by
    have hsum1 : ∑ k ∈ Finset.range N,
        (g w.arg - g (2 * Real.pi * (k : ℝ) / (N : ℝ))) * angleTent N k (w.arg : Real.Angle) =
        g w.arg - ∑ k ∈ Finset.range N,
          g (2 * Real.pi * (k : ℝ) / (N : ℝ)) * angleTent N k (w.arg : Real.Angle) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one]
    have hsum2 : ∑ k ∈ Finset.range N, g (2 * Real.pi * (k : ℝ) / (N : ℝ)) * polarTent N k w =
        ‖w‖ * ∑ k ∈ Finset.range N,
          g (2 * Real.pi * (k : ℝ) / (N : ℝ)) * angleTent N k (w.arg : Real.Angle) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [polarTent]; ring
    rw [hsum1, hsum2, mul_sub]
  rw [hid, abs_mul, abs_of_nonneg (norm_nonneg w)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hw).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc ∑ k ∈ Finset.range N,
        |(g w.arg - g (2 * Real.pi * (k : ℝ) / (N : ℝ))) * angleTent N k (w.arg : Real.Angle)|
      = ∑ k ∈ Finset.range N,
          |g w.arg - g (2 * Real.pi * (k : ℝ) / (N : ℝ))| * angleTent N k (w.arg : Real.Angle) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (angleTent_nonneg N k _)]
    _ ≤ ∑ k ∈ Finset.range N, (2 * Real.pi / (N : ℝ)) * angleTent N k (w.arg : Real.Angle) :=
        Finset.sum_le_sum fun k _ ↦ per_lip_mul_angleTent_le (by omega) hper hlip w.arg
    _ = 2 * Real.pi / (N : ℝ) := by rw [← Finset.mul_sum, h1, mul_one]

end PolarTentHelpers

section HuijsmansInequality
variable {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A]
  [SMulCommClass ℝ A A] [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A]
  [HasSolidNorm A] [IsLatticeOrderedRing A]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsLatticeOrderedRing A] in
private lemma exists_tent_approx_in_orderUnitIdeal {z₁ : BanachLatticeComplexification A}
    (hu_ne : complexAbs z₁ ≠ 0) {N : ℕ} (hN : 4 ≤ N) :
    ∃ p : ℕ → A, (∀ k ∈ Finset.range N, 0 ≤ p k) ∧
      ∑ k ∈ Finset.range N, p k ≤ complexAbs z₁ ∧
      |z₁.re - ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) • p k| ≤
        (2 * Real.pi / (N : ℝ)) • complexAbs z₁ ∧
      |z₁.im - ∑ k ∈ Finset.range N, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) • p k| ≤
        (2 * Real.pi / (N : ℝ)) • complexAbs z₁ := by
  set u : A := complexAbs z₁
  let _ : IsNonnegElem u := ⟨complexAbs_nonneg z₁⟩
  obtain ⟨K, _, _, _, _, Φ, hΦ_unit, hΦ_sup, _⟩ :=
    OrderUnitIdeal.exists_linearIsometryEquiv_continuousMap (u := u) hu_ne
  have hΦ_le : ∀ {a b : OrderUnitIdeal u}, a ≤ b ↔ Φ a ≤ Φ b := fun {a b} ↦ by
    rw [← sup_eq_right, ← sup_eq_right, ← hΦ_sup]; exact ⟨congrArg Φ, fun h ↦ Φ.injective h⟩
  have hΦ_symm_mono : Monotone Φ.symm := fun f g hfg ↦ by
    rw [hΦ_le, Φ.apply_symm_apply, Φ.apply_symm_apply]; exact hfg
  have hΦ_symm_abs : ∀ h : C(K, ℝ), |Φ.symm h| = Φ.symm |h| := fun h ↦
    Φ.injective <| by
      rw [Φ.apply_symm_apply]; change Φ (Φ.symm h ⊔ -Φ.symm h) = h ⊔ -h
      rw [hΦ_sup, map_neg, Φ.apply_symm_apply]
  let x₁' : OrderUnitIdeal u := ⟨z₁.re, 1, zero_le_one, by simpa [u] using abs_re_le_complexAbs z₁⟩
  let y₁' : OrderUnitIdeal u := ⟨z₁.im, 1, zero_le_one, by simpa [u] using abs_im_le_complexAbs z₁⟩
  set f : C(K, ℝ) := Φ x₁'
  set g : C(K, ℝ) := Φ y₁'
  have hdisk : ∀ t : K, ‖(⟨f t, g t⟩ : ℂ)‖ ≤ 1 := fun t ↦ by
    set w : ℂ := ⟨f t, g t⟩
    have hrot_u : Real.cos w.arg • x₁' + Real.sin w.arg • y₁' ≤ OrderUnitIdeal.unit u :=
      OrderUnitIdeal.le_iff.mpr (rot_le_complexAbs z₁ w.arg)
    have hrot_K : (Φ (Real.cos w.arg • x₁' + Real.sin w.arg • y₁')) t ≤ 1 := by
      have h1 : (Φ (Real.cos w.arg • x₁' + Real.sin w.arg • y₁')) t ≤
          (Φ (OrderUnitIdeal.unit u)) t := ContinuousMap.le_def.mp (hΦ_le.mp hrot_u) t
      rwa [hΦ_unit, ContinuousMap.one_apply] at h1
    simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul] at hrot_K
    have hmul := mul_le_mul_of_nonneg_left hrot_K (norm_nonneg w)
    rw [mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
      mul_one] at hmul
    have hsq : ‖w‖ ^ 2 = w.re * f t + w.im * g t := by rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [norm_nonneg w]
  let wMap : C(K, ℂ) := equivContinuousMap K ⟨f, g⟩
  let q : ℕ → C(K, ℝ) := fun k ↦
    ⟨fun t ↦ polarTent N k (wMap t), (continuous_polarTent N k).comp wMap.continuous⟩
  let pIdeal : ℕ → OrderUnitIdeal u := fun k ↦ Φ.symm (q k)
  let p : ℕ → A := fun k ↦ (pIdeal k).val
  have hunit_symm : Φ.symm 1 = OrderUnitIdeal.unit u :=
    Φ.injective (by rw [Φ.apply_symm_apply, hΦ_unit])
  have hval_sum : ∀ F : ℕ → OrderUnitIdeal u,
      (∑ k ∈ Finset.range N, F k).val = ∑ k ∈ Finset.range N, (F k).val := fun F ↦
    map_sum ({ toFun := OrderUnitIdeal.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      OrderUnitIdeal u →+ A) F (Finset.range N)
  have hpull_err : ∀ (v : OrderUnitIdeal u) (trig : ℝ → ℝ),
      (∀ t : K, (Φ v) t = ‖wMap t‖ * trig (wMap t).arg) →
      (∀ x : ℝ, ∀ m : ℤ, trig (x + m * (2 * Real.pi)) = trig x) →
      (∀ x y : ℝ, |trig x - trig y| ≤ |x - y|) →
      |v.val - ∑ k ∈ Finset.range N, trig (2 * Real.pi * (k : ℝ) / (N : ℝ)) • p k| ≤
        (2 * Real.pi / (N : ℝ)) • u := fun v trig hvt hper hlip ↦ by
    have hq_bd : |Φ v - ∑ k ∈ Finset.range N,
        trig (2 * Real.pi * (k : ℝ) / (N : ℝ)) • q k| ≤
        (2 * Real.pi / (N : ℝ)) • (1 : C(K, ℝ)) := ContinuousMap.le_def.mpr fun t ↦ by
      have hw_t : ‖wMap t‖ ≤ 1 := hdisk t
      have hq_sum_eq : (∑ k ∈ Finset.range N, trig (2 * Real.pi * (k : ℝ) / (N : ℝ)) • q k) t =
          ∑ k ∈ Finset.range N, trig (2 * Real.pi * (k : ℝ) / (N : ℝ)) * polarTent N k (wMap t) :=
        by simp [q]
      change |(Φ v) t - (∑ k ∈ Finset.range N, trig (2 * Real.pi * (k : ℝ) / (N : ℝ)) • q k) t| ≤
        (2 * Real.pi / (N : ℝ)) * 1
      rw [hvt t, hq_sum_eq, mul_one]; exact abs_sub_sum_polarTent_le hN hw_t hper hlip
    have hp_bd := hΦ_symm_mono hq_bd
    rw [← hΦ_symm_abs, map_sub, Φ.symm_apply_apply, map_sum, map_smul, hunit_symm,
      OrderUnitIdeal.le_iff, OrderUnitIdeal.val_abs, OrderUnitIdeal.val_sub, hval_sum,
      OrderUnitIdeal.val_smul, OrderUnitIdeal.val_unit] at hp_bd
    simpa only [map_smul, OrderUnitIdeal.val_smul, pIdeal, p] using hp_bd
  refine ⟨p, fun k _ ↦ ?_, ?_, ?_, ?_⟩
  · change (0 : OrderUnitIdeal u).val ≤ (pIdeal k).val
    rw [← OrderUnitIdeal.le_iff, ← map_zero Φ.symm]
    exact hΦ_symm_mono (ContinuousMap.le_def.mpr fun t ↦ polarTent_nonneg N k (wMap t))
  · have hq_sum : ∑ k ∈ Finset.range N, q k ≤ (1 : C(K, ℝ)) := ContinuousMap.le_def.mpr fun t ↦ by
      have hq_eq : (∑ k ∈ Finset.range N, q k) t = ‖wMap t‖ := by simp [q, sum_polarTent_eq_norm hN]
      change (∑ k ∈ Finset.range N, q k) t ≤ 1; rw [hq_eq]; exact hdisk t
    have hp_sum := hΦ_symm_mono hq_sum
    rwa [map_sum, hunit_symm, OrderUnitIdeal.le_iff, hval_sum, OrderUnitIdeal.val_unit] at hp_sum
  · exact hpull_err x₁' Real.cos (fun t ↦ (Complex.norm_mul_cos_arg (wMap t)).symm)
      Real.cos_add_int_mul_two_pi Real.abs_cos_sub_cos_le
  · exact hpull_err y₁' Real.sin (fun t ↦ (Complex.norm_mul_sin_arg (wMap t)).symm)
      Real.sin_add_int_mul_two_pi Real.abs_sin_sub_sin_le

omit [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
  [IsLatticeOrderedRing A] in
private lemma rot_mul_single_tent_id (φ θ : ℝ) (pk x₂ y₂ : A) :
    Real.cos φ • ((Real.cos θ • pk) * x₂ - (Real.sin θ • pk) * y₂) +
      Real.sin φ • ((Real.cos θ • pk) * y₂ + (Real.sin θ • pk) * x₂) =
      pk * (Real.cos (φ - θ) • x₂ + Real.sin (φ - θ) • y₂) := by
  have hc1 : Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ = Real.cos (φ - θ) :=
    (Real.cos_sub φ θ).symm
  have hc2 : Real.sin φ * Real.cos θ - Real.cos φ * Real.sin θ = Real.sin (φ - θ) :=
    (Real.sin_sub φ θ).symm
  calc Real.cos φ • ((Real.cos θ • pk) * x₂ - (Real.sin θ • pk) * y₂) +
        Real.sin φ • ((Real.cos θ • pk) * y₂ + (Real.sin θ • pk) * x₂)
      = pk * ((Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ) • x₂ +
          (Real.sin φ * Real.cos θ - Real.cos φ * Real.sin θ) • y₂) := by
        simp only [smul_mul_assoc, ← mul_smul_comm, smul_sub, smul_add, smul_smul, add_smul,
          sub_smul, mul_add, mul_sub]; abel
    _ = pk * (Real.cos (φ - θ) • x₂ + Real.sin (φ - θ) • y₂) := by rw [hc1, hc2]

omit [SMulCommClass ℝ A A] [CompleteSpace A] [HasSolidNorm A] in
private lemma err_mul_rot_le {e u x₂ y₂ : A} {c α β : ℝ} (he : |e| ≤ c • u)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    e * (α • x₂ + β • y₂) ≤ c • (u * (|x₂| + |y₂|)) := by
  have hrot : |α • x₂ + β • y₂| ≤ |x₂| + |y₂| :=
    (abs_add_le _ _).trans <| add_le_add
      ((VectorLattice.abs_smul α x₂).le.trans
        (by simpa using smul_le_smul_of_nonneg_right hα (abs_nonneg x₂)))
      ((VectorLattice.abs_smul β y₂).le.trans
        (by simpa using smul_le_smul_of_nonneg_right hβ (abs_nonneg y₂)))
  exact (le_abs_self _).trans <| (BanachLatticeAlgebra.abs_mul_le _ _).trans <|
    (BanachLatticeAlgebra.mul_le_mul_of_nonneg_left hrot (abs_nonneg e)).trans <|
      (BanachLatticeAlgebra.mul_le_mul_of_nonneg_right he
        (add_nonneg (abs_nonneg x₂) (abs_nonneg y₂))).trans_eq (smul_mul_assoc c u _)

/-- **Huijsmans's Inequality**: in any complete real Banach lattice algebra `A`, the complex
modulus is submultiplicative (`complexAbs (z₁ * z₂) ≤ complexAbs z₁ * complexAbs z₂`). -/
theorem complexAbs_mul_le (z₁ z₂ : BanachLatticeComplexification A) :
    complexAbs (z₁ * z₂) ≤ complexAbs z₁ * complexAbs z₂ := by
  rcases eq_or_ne (complexAbs z₁) 0 with hu0 | hu_ne
  · rw [complexAbs_eq_zero_iff.mp hu0, zero_mul, complexAbs_zero, zero_mul]
  let hArch : IsArchimedeanLatticeGroup A := isArchimedeanLatticeGroup_of_hasSolidNorm
  set u : A := complexAbs z₁
  have hwErr_nonneg : 0 ≤ u * (|z₂.re| + |z₂.im|) :=
    IsLatticeOrderedRing.mul_nonneg (complexAbs_nonneg z₁)
      (add_nonneg (abs_nonneg z₂.re) (abs_nonneg z₂.im))
  refine complexAbs_le_iff.mpr fun φ ↦ ?_
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hwErr_nonneg fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * Real.pi / ε)
  set N : ℕ := max N₀ 4
  have hN4 : 4 ≤ N := le_max_right N₀ 4
  have hNR_pos : (0 : ℝ) < N := by positivity
  have h4pi_le : 4 * Real.pi / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNR_pos]
    have hlt := (div_lt_iff₀ hε).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 4)))
    linarith [mul_comm (N : ℝ) ε]
  obtain ⟨p, hp_nonneg, hp_sum, hre_err, him_err⟩ :=
    exists_tent_approx_in_orderUnitIdeal hu_ne hN4
  set xHat : A := ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) • p k
  set yHat : A := ∑ k ∈ Finset.range N, Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) • p k
  set ex : A := z₁.re - xHat
  set ey : A := z₁.im - yHat
  have hsplit : Real.cos φ • (z₁ * z₂).re + Real.sin φ • (z₁ * z₂).im =
      (Real.cos φ • (xHat * z₂.re - yHat * z₂.im) + Real.sin φ • (xHat * z₂.im + yHat * z₂.re)) +
      (ex * (Real.cos φ • z₂.re + Real.sin φ • z₂.im) +
        ey * (Real.sin φ • z₂.re + (-Real.cos φ) • z₂.im)) := by
    have hx1 : z₁.re = xHat + ex := (add_sub_cancel xHat z₁.re).symm
    have hy1 : z₁.im = yHat + ey := (add_sub_cancel yHat z₁.im).symm
    simp only [mul_re, mul_im, hx1, hy1, add_mul, mul_add, neg_smul, mul_neg, mul_smul_comm,
      smul_sub, smul_add]; abel
  have hmain : Real.cos φ • (xHat * z₂.re - yHat * z₂.im) +
      Real.sin φ • (xHat * z₂.im + yHat * z₂.re) ≤ u * complexAbs z₂ := by
    have hsum_id : Real.cos φ • (xHat * z₂.re - yHat * z₂.im) +
        Real.sin φ • (xHat * z₂.im + yHat * z₂.re) =
        ∑ k ∈ Finset.range N,
          p k * (Real.cos (φ - 2 * Real.pi * (k : ℝ) / (N : ℝ)) • z₂.re +
            Real.sin (φ - 2 * Real.pi * (k : ℝ) / (N : ℝ)) • z₂.im) := by
      dsimp only [xHat, yHat]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ rot_mul_single_tent_id φ _ (p k) z₂.re z₂.im
    rw [hsum_id]
    calc ∑ k ∈ Finset.range N,
          p k * (Real.cos (φ - 2 * Real.pi * (k : ℝ) / (N : ℝ)) • z₂.re +
            Real.sin (φ - 2 * Real.pi * (k : ℝ) / (N : ℝ)) • z₂.im)
        ≤ ∑ k ∈ Finset.range N, p k * complexAbs z₂ :=
          Finset.sum_le_sum fun k hk ↦
            BanachLatticeAlgebra.mul_le_mul_of_nonneg_left (rot_le_complexAbs z₂ _) (hp_nonneg k hk)
      _ = (∑ k ∈ Finset.range N, p k) * complexAbs z₂ := (Finset.sum_mul _ _ _).symm
      _ ≤ u * complexAbs z₂ :=
          BanachLatticeAlgebra.mul_le_mul_of_nonneg_right hp_sum (complexAbs_nonneg z₂)
  have herr1 := err_mul_rot_le hre_err (Real.abs_cos_le_one φ) (Real.abs_sin_le_one φ)
    (x₂ := z₂.re) (y₂ := z₂.im)
  have herr2 := err_mul_rot_le (β := -Real.cos φ) him_err (Real.abs_sin_le_one φ)
    (by rw [abs_neg]; exact Real.abs_cos_le_one φ) (x₂ := z₂.re) (y₂ := z₂.im)
  have herr : ex * (Real.cos φ • z₂.re + Real.sin φ • z₂.im) +
      ey * (Real.sin φ • z₂.re + (-Real.cos φ) • z₂.im) ≤ ε • (u * (|z₂.re| + |z₂.im|)) :=
    (add_le_add herr1 herr2).trans <|
      (show (2 * Real.pi / (N : ℝ)) • (u * (|z₂.re| + |z₂.im|)) +
          (2 * Real.pi / (N : ℝ)) • (u * (|z₂.re| + |z₂.im|)) =
          (4 * Real.pi / (N : ℝ)) • (u * (|z₂.re| + |z₂.im|)) by
        rw [← add_smul]; congr 1; ring).trans_le
        (smul_le_smul_of_nonneg_right h4pi_le hwErr_nonneg)
  rw [hsplit]; exact add_le_add hmain herr

/-- **Submultiplicativity of the complex Banach lattice algebra norm**: `‖z₁ * z₂‖ ≤ ‖z₁‖ * ‖z₂‖`.
-/
theorem norm_mul_le (z₁ z₂ : BanachLatticeComplexification A) : ‖z₁ * z₂‖ ≤ ‖z₁‖ * ‖z₂‖ :=
  (norm_le_norm_of_nonneg_of_le (complexAbs_nonneg (z₁ * z₂)) (complexAbs_mul_le z₁ z₂)).trans
    (NonUnitalNormedRing.norm_mul_le (complexAbs z₁) (complexAbs z₂))

/-- `NonUnitalNormedRing` structure on `BanachLatticeComplexification A` for any complete real
Banach lattice algebra `A`. -/
noncomputable instance instNonUnitalNormedRing :
    NonUnitalNormedRing (BanachLatticeComplexification A) :=
  { instNonUnitalRing, instNormedAddCommGroup with norm_mul_le := norm_mul_le }

end HuijsmansInequality

section UnitalComplexBanachLatticeAlgebra
variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsLatticeOrderedRing A]

/-- `NormedRing` structure on `BanachLatticeComplexification A` for a unital real Banach lattice
algebra `A`. -/
noncomputable instance instNormedRing : NormedRing (BanachLatticeComplexification A) :=
  { instRing, instNormedAddCommGroup with norm_mul_le := norm_mul_le }

/-- `NormedAlgebra ℂ` structure on `BanachLatticeComplexification A` for a unital real Banach
lattice algebra `A`. -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℂ (BanachLatticeComplexification A) where
  norm_smul_le := norm_smul_le

/-- When `[NormOneClass A]`, `complexAbs 1 = 1` by Bernau–Huijsmans positivity of `(1 : A)`. -/
@[simp, grind =] theorem complexAbs_one [NormOneClass A] :
    complexAbs (1 : BanachLatticeComplexification A) = 1 := by
  rw [← ofReal_one, complexAbs_ofReal, abs_of_nonneg BanachLatticeAlgebra.one_nonneg]

/-- `NormOneClass` on `BanachLatticeComplexification A` when `A` has `‖(1 : A)‖ = 1`. -/
instance instNormOneClass [NormOneClass A] :
    NormOneClass (BanachLatticeComplexification A) where
  norm_one := by rw [norm_def, complexAbs_one, norm_one]

end UnitalComplexBanachLatticeAlgebra

section CommComplexBanachLatticeAlgebra
variable {A : Type u} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsLatticeOrderedRing A]

/-- `NormedCommRing` structure on `BanachLatticeComplexification A` when `A` is commutative. -/
noncomputable instance instNormedCommRing : NormedCommRing (BanachLatticeComplexification A) :=
  { instCommRing, instNormedRing with }

end CommComplexBanachLatticeAlgebra

/-! ### Section 4: Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma complex_norm_mk_eq {x y r : ℝ} (hr : 0 ≤ r) (h : x * x + y * y = r ^ 2) :
    ‖(⟨x, y⟩ : ℂ)‖ = r := by rw [Complex.norm_def, Complex.normSq_mk, h, Real.sqrt_sq hr]

/-- Concrete scalar witness: on `BanachLatticeComplexification ℝ`, `⟨3, 4⟩` has complex modulus `5`
and complex Banach lattice norm `5`. -/
theorem complexAbs_three_four_real :
    complexAbs (⟨3, 4⟩ : BanachLatticeComplexification ℝ) = 5 ∧
      ‖(⟨3, 4⟩ : BanachLatticeComplexification ℝ)‖ = 5 := by
  have habs : complexAbs (⟨3, 4⟩ : BanachLatticeComplexification ℝ) = 5 := by
    rw [complexAbs_eq_norm_equivComplex, equivComplex_def]
    exact complex_norm_mk_eq (by norm_num) (by norm_num)
  exact ⟨habs, by rw [norm_def, habs, Real.norm_eq_abs]; norm_num⟩

/-- Concrete coordinatewise `AM`-algebra witness on `Fin 2 → ℝ` with supremum norm:
`complexAbs ⟨![3, 0], ![4, 2]⟩ = ![5, 2]` and `‖⟨![3, 0], ![4, 2]⟩‖ = 5`. -/
theorem complexAbs_fin_two_witness :
    complexAbs (⟨![3, 0], ![4, 2]⟩ : BanachLatticeComplexification (Fin 2 → ℝ)) = ![5, 2] ∧
      ‖(⟨![3, 0], ![4, 2]⟩ : BanachLatticeComplexification (Fin 2 → ℝ))‖ = 5 := by
  have habs :
      complexAbs (⟨![3, 0], ![4, 2]⟩ : BanachLatticeComplexification (Fin 2 → ℝ)) = ![5, 2] := by
    ext i; rw [complexAbs_pi_apply]; fin_cases i
    · exact complex_norm_mk_eq (by norm_num) (by norm_num)
    · exact complex_norm_mk_eq (by norm_num) (by norm_num)
  refine ⟨habs, ?_⟩; rw [norm_def, habs]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> norm_num
  · simpa using norm_le_pi_norm (![5, 2] : Fin 2 → ℝ) 0

/-- Separation witness on $\ell^1_2 = \mathrm{PiLp}\ 1\ (\mathrm{Fin}\ 2 \to \mathbb{R})$: for
`z = ⟨toLp 1 ![1, 0], toLp 1 ![0, 1]⟩`, `max ‖z.re‖ ‖z.im‖ = 1` whereas `‖z‖ = 2`. -/
theorem norm_piLp_one_fin_two_witness :
    let z : BanachLatticeComplexification (PiLp 1 fun _ : Fin 2 ↦ ℝ) :=
      ⟨WithLp.toLp 1 ![1, 0], WithLp.toLp 1 ![0, 1]⟩
    max ‖z.re‖ ‖z.im‖ = 1 ∧ ‖z‖ = 2 := by
  intro z
  have hre : ‖z.re‖ = 1 := by simp [z, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  have him : ‖z.im‖ = 1 := by simp [z, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  let iso : (Fin 2 → ℝ) ≃L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  let w : BanachLatticeComplexification (Fin 2 → ℝ) := ⟨![1, 0], ![0, 1]⟩
  have habs_w : complexAbs w = ![1, 1] := by
    ext i; rw [complexAbs_pi_apply]; dsimp only [w]; fin_cases i
    · exact complex_norm_mk_eq (by norm_num) (by norm_num)
    · exact complex_norm_mk_eq (by norm_num) (by norm_num)
  have habs_z : complexAbs z = WithLp.toLp 1 ![1, 1] := by
    change complexAbs (complexify iso.toContinuousLinearMap w) = _
    rw [complexAbs_complexify_equiv iso (fun _ _ ↦ rfl) w, habs_w]; rfl
  have hnorm_z : ‖z‖ = 2 := by
    rw [norm_def, habs_z, PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num
  exact ⟨by rw [hre, him, max_self], hnorm_z⟩

/-- Non-commutative unital Banach lattice algebra witness on
`RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)`: two non-commuting complexified operators satisfying
`Z₁ * Z₂ ≠ Z₂ * Z₁` and Huijsmans's submultiplicativity `complexAbs (Z₁ * Z₂) ≤
complexAbs Z₁ * complexAbs Z₂`. -/
theorem noncomm_regularOperator_huijsmans_witness :
    ∃ Z₁ Z₂ : BanachLatticeComplexification (RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)),
      Z₁ * Z₂ ≠ Z₂ * Z₁ ∧ complexAbs (Z₁ * Z₂) ≤ complexAbs Z₁ * complexAbs Z₂ := by
  let S₁_clm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight ![1, 1]
  let S₂_clm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight ![1, 0]
  have hS₁_pos : IsPositiveLinearMap S₁_clm :=
    (isPositiveLinearMap_iff _).mpr fun x hx i ↦ by fin_cases i <;> simpa [S₁_clm] using hx 0
  have hS₂_pos : IsPositiveLinearMap S₂_clm :=
    (isPositiveLinearMap_iff _).mpr fun x hx i ↦ by
      fin_cases i
      · simpa [S₂_clm] using hx 1
      · simp [S₂_clm]
  let R₁ : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ) := ⟨S₁_clm, .of_isPositiveLinearMap hS₁_pos⟩
  let R₂ : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ) := ⟨S₂_clm, .of_isPositiveLinearMap hS₂_pos⟩
  let Z₁ : BanachLatticeComplexification (RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)) := ofReal R₁
  let Z₂ : BanachLatticeComplexification (RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)) :=
    Complex.I • ofReal R₂
  refine ⟨Z₁, Z₂, fun hcomm ↦ ?_, complexAbs_mul_le Z₁ Z₂⟩
  have him := congrArg (fun W ↦ (W.im ![0, 1]) 1) hcomm
  simp [Z₁, Z₂, R₁, R₂, S₁_clm, S₂_clm] at him

end Witnesses

end BanachLatticeAlgebra.BanachLatticeComplexification
