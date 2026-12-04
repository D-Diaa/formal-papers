module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Jacobowitz Jordan Decompositions of Local Hermitian Lattices
Following R. Jacobowitz (1962), *Hermitian forms over local fields*, Amer. J. Math. 84, 441–465,
this module develops sesquilinear and Hermitian forms, scale and norm ideals, orthogonal rank-one
and rank-two sublattice splittings, unramified vs. wildly ramified dyadic diagonalization,
canonical modular Jordan decompositions, and dyadic sharpness counterexamples over commutative rings
and local rings equipped with an involutive ring endomorphism. All declarations verify down to
standard Lean axioms.
-/

@[expose] public section
namespace NumberTheory.QuadraticForms
open Finset Matrix

/-! ### 1. Involutive Commutative Rings, Trace–Norm Calculus, and Quadratic Extensions -/
section InvolutiveCalculus
variable {R : Type*} [CommRing R] [StarRing R]
/-- Involution trace $x + x^\star$ (`\label{def:qf-jh-invol-trace-norm}`). -/
def involTrace (x : R) : R := x + star x
/-- Involution norm $x \cdot x^\star$ (`\label{def:qf-jh-invol-trace-norm}`). -/
def involNorm (x : R) : R := x * star x
/-- Fixed-point predicate $x^\star = x$ (`\label{def:qf-jh-invol-trace-norm}`). -/
def IsInvolFixed (x : R) : Prop := star x = x
/-- Skew predicate $x^\star = -x$ (`\label{def:qf-jh-invol-trace-norm}`). -/
def IsSkewInvol (x : R) : Prop := star x = -x
/-- Unit-trace condition (`\label{def:qf-jh-invol-trace-norm}`). -/
def HasUnitInvolTrace (S : Type*) [CommRing S] [StarRing S] : Prop := ∃ α : S, involTrace α = 1
/-- Defining formula for `involTrace` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involTrace_def (x : R) : involTrace x = x + star x := rfl
/-- Defining formula for `involNorm` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involNorm_def (x : R) : involNorm x = x * star x := rfl
/-- `star` fixes `involTrace x` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem star_involTrace (x : R) : star (involTrace x) = involTrace x :=
  (star_add x (star x)).trans ((congrArg (star x + ·) (star_star x)).trans (add_comm _ _))
/-- `star` fixes `involNorm x` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem star_involNorm (x : R) : star (involNorm x) = involNorm x :=
  (star_mul x (star x)).trans (congrArg (· * star x) (star_star x))
/-- `IsInvolFixed` holds for `involTrace x` (`\label{def:qf-jh-invol-trace-norm}`). -/
theorem isInvolFixed_involTrace (x : R) : IsInvolFixed (involTrace x) := star_involTrace x
/-- `IsInvolFixed` holds for `involNorm x` (`\label{def:qf-jh-invol-trace-norm}`). -/
theorem isInvolFixed_involNorm (x : R) : IsInvolFixed (involNorm x) := star_involNorm x
/-- Additivity of `involTrace` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involTrace_add (x y : R) :
    involTrace (x + y) = involTrace x + involTrace y := by simp [involTrace, add_add_add_comm]
/-- `involTrace 0 = 0` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involTrace_zero : involTrace (0 : R) = 0 := by simp [involTrace]
/-- Negation law for `involTrace` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involTrace_neg (x : R) : involTrace (-x) = -involTrace x := by
  simp [involTrace, neg_add_rev, add_comm]
/-- Involution invariance of `involTrace` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involTrace_star (x : R) : involTrace (star x) = involTrace x := by
  simp [involTrace, add_comm]
/-- `involNorm 0 = 0` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involNorm_zero : involNorm (0 : R) = 0 := zero_mul _
/-- `involNorm 1 = 1` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involNorm_one : involNorm (1 : R) = 1 := by rw [involNorm, star_one, mul_one]
/-- Multiplicativity of `involNorm` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involNorm_mul (x y : R) : involNorm (x * y) = involNorm x * involNorm y := by
  simp [involNorm, mul_mul_mul_comm]
/-- Involution invariance of `involNorm` (`\label{def:qf-jh-invol-trace-norm}`). -/
@[scoped simp] theorem involNorm_star (x : R) : involNorm (star x) = involNorm x := by
  simp [involNorm, mul_comm]
/-- Linearity of `involTrace` over $\sigma$-fixed scalars (`\label{def:qf-jh-invol-trace-norm}`). -/
theorem involTrace_mul_of_isInvolFixed {c : R} (hc : IsInvolFixed c) (x : R) :
    involTrace (c * x) = c * involTrace x := by
  rw [involTrace, involTrace, star_mul, mul_comm (star x), hc, mul_add]
end InvolutiveCalculus
/-- Ground witness: `2 : GaussianInt` is $\sigma$-fixed (`\label{def:qf-jh-invol-trace-norm}`). -/
theorem isInvolFixed_two_gaussianInt : IsInvolFixed (2 : GaussianInt) := by simp [IsInvolFixed]
/-- Ground witness: `i : GaussianInt` is $\sigma$-skew (`\label{def:qf-jh-invol-trace-norm}`). -/
theorem isSkewInvol_gaussianInt_I : IsSkewInvol (⟨0, 1⟩ : GaussianInt) := rfl
section QuadInvolRing
/-- Quadratic involutive extension (`\label{def:qf-jh-quad-invol-ring}`). -/
@[ext]
structure QuadInvolRing (R₀ : Type*) (t n : R₀) where
  /-- Constant coordinate in `R₀`. -/
  re : R₀
  /-- Generator $\theta$-coordinate in `R₀`. -/
  im : R₀
  deriving DecidableEq
/-- Coordinate bijection with `R₀ × R₀` (`\label{def:qf-jh-quad-invol-ring}`). -/
def QuadInvolRing.equivProd (R₀ : Type*) (t n : R₀) : QuadInvolRing R₀ t n ≃ R₀ × R₀ :=
  ⟨fun z ↦ (z.re, z.im), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Forward formula for `QuadInvolRing.equivProd` (`\label{def:qf-jh-quad-invol-ring}`). -/
@[scoped simp] theorem QuadInvolRing.equivProd_apply {R₀ : Type*} {t n : R₀}
    (z : QuadInvolRing R₀ t n) : QuadInvolRing.equivProd R₀ t n z = (z.re, z.im) := rfl
/-- Inverse formula for `QuadInvolRing.equivProd` (`\label{def:qf-jh-quad-invol-ring}`). -/
@[scoped simp] theorem QuadInvolRing.equivProd_symm_apply {R₀ : Type*} {t n : R₀} (p : R₀ × R₀) :
    (QuadInvolRing.equivProd R₀ t n).symm p = ⟨p.1, p.2⟩ := rfl
section QuadInvolOps
variable (R₀ : Type*) (t n : R₀)
/-- Finite-type instance on `QuadInvolRing R₀ t n` (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instFintypeQuadInvolRing [Fintype R₀] : Fintype (QuadInvolRing R₀ t n) :=
  Fintype.ofEquiv _ (QuadInvolRing.equivProd R₀ t n).symm
/-- Zero element of `QuadInvolRing` (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instZeroQuadInvolRing [Zero R₀] : Zero (QuadInvolRing R₀ t n) := ⟨⟨0, 0⟩⟩
/-- Default inhabited instance (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instInhabitedQuadInvolRing [Zero R₀] : Inhabited (QuadInvolRing R₀ t n) := ⟨0⟩
/-- One element of `QuadInvolRing` (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instOneQuadInvolRing [Zero R₀] [One R₀] : One (QuadInvolRing R₀ t n) := ⟨⟨1, 0⟩⟩
/-- Addition on `QuadInvolRing` (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instAddQuadInvolRing [Add R₀] : Add (QuadInvolRing R₀ t n) :=
  ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
/-- Negation on `QuadInvolRing` (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instNegQuadInvolRing [Neg R₀] : Neg (QuadInvolRing R₀ t n) := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
/-- Subtraction on `QuadInvolRing` (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instSubQuadInvolRing [Sub R₀] : Sub (QuadInvolRing R₀ t n) :=
  ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
end QuadInvolOps
/-- Multiplication on `QuadInvolRing` (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instMulQuadInvolRing (R₀ : Type*) [CommRing R₀] (t n : R₀) : Mul (QuadInvolRing R₀ t n) :=
  ⟨fun x y ↦ ⟨x.re * y.re - n * x.im * y.im, x.re * y.im + x.im * y.re + t * x.im * y.im⟩⟩
/-- Commutative ring structure on `QuadInvolRing R₀ t n` (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instCommRingQuadInvolRing (R₀ : Type*) [CommRing R₀] (t n : R₀) :
    CommRing (QuadInvolRing R₀ t n) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul k x := ⟨k • x.re, k • x.im⟩
  zsmul k x := ⟨k • x.re, k • x.im⟩
  natCast k := ⟨k, 0⟩
  intCast k := ⟨k, 0⟩
  add_assoc a b c := QuadInvolRing.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := QuadInvolRing.ext (zero_add a.re) (zero_add a.im)
  add_zero a := QuadInvolRing.ext (add_zero a.re) (add_zero a.im)
  nsmul_zero a := QuadInvolRing.ext (zero_nsmul a.re) (zero_nsmul a.im)
  nsmul_succ k a := QuadInvolRing.ext (succ_nsmul a.re k) (succ_nsmul a.im k)
  sub_eq_add_neg a b := QuadInvolRing.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  zsmul_zero' a := QuadInvolRing.ext (zero_zsmul a.re) (zero_zsmul a.im)
  zsmul_succ' k a :=
    QuadInvolRing.ext (SubNegMonoid.zsmul_succ' k a.re) (SubNegMonoid.zsmul_succ' k a.im)
  zsmul_neg' k a :=
    QuadInvolRing.ext (SubNegMonoid.zsmul_neg' k a.re) (SubNegMonoid.zsmul_neg' k a.im)
  neg_add_cancel a := QuadInvolRing.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  add_comm a b := QuadInvolRing.ext (add_comm a.re b.re) (add_comm a.im b.im)
  mul_assoc a b c := QuadInvolRing.ext
    (show (a.re * b.re - n * a.im * b.im) * c.re - n * (a.re * b.im + a.im * b.re +
      t * a.im * b.im) * c.im = a.re * (b.re * c.re - n * b.im * c.im) -
        n * a.im * (b.re * c.im + b.im * c.re + t * b.im * c.im) by ring)
    (show (a.re * b.re - n * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re +
      t * a.im * b.im) * c.re + t * (a.re * b.im + a.im * b.re + t * a.im * b.im) * c.im =
        a.re * (b.re * c.im + b.im * c.re + t * b.im * c.im) + a.im * (b.re * c.re -
          n * b.im * c.im) + t * a.im * (b.re * c.im + b.im * c.re + t * b.im * c.im) by ring)
  one_mul a := QuadInvolRing.ext (show 1 * a.re - n * 0 * a.im = a.re by ring)
    (show 1 * a.im + 0 * a.re + t * 0 * a.im = a.im by ring)
  mul_one a := QuadInvolRing.ext (show a.re * 1 - n * a.im * 0 = a.re by ring)
    (show a.re * 0 + a.im * 1 + t * a.im * 0 = a.im by ring)
  zero_mul a := QuadInvolRing.ext (show 0 * a.re - n * 0 * a.im = 0 by ring)
    (show 0 * a.im + 0 * a.re + t * 0 * a.im = 0 by ring)
  mul_zero a := QuadInvolRing.ext (show a.re * 0 - n * a.im * 0 = 0 by ring)
    (show a.re * 0 + a.im * 0 + t * a.im * 0 = 0 by ring)
  left_distrib a b c := QuadInvolRing.ext
    (show a.re * (b.re + c.re) - n * a.im * (b.im + c.im) =
      (a.re * b.re - n * a.im * b.im) + (a.re * c.re - n * a.im * c.im) by ring)
    (show a.re * (b.im + c.im) + a.im * (b.re + c.re) + t * a.im * (b.im + c.im) = (a.re * b.im +
      a.im * b.re + t * a.im * b.im) + (a.re * c.im + a.im * c.re + t * a.im * c.im) by ring)
  right_distrib a b c := QuadInvolRing.ext
    (show (a.re + b.re) * c.re - n * (a.im + b.im) * c.im =
      (a.re * c.re - n * a.im * c.im) + (b.re * c.re - n * b.im * c.im) by ring)
    (show (a.re + b.re) * c.im + (a.im + b.im) * c.re + t * (a.im + b.im) * c.im = (a.re * c.im +
      a.im * c.re + t * a.im * c.im) + (b.re * c.im + b.im * c.re + t * b.im * c.im) by ring)
  mul_comm a b := QuadInvolRing.ext
    (show a.re * b.re - n * a.im * b.im = b.re * a.re - n * b.im * a.im by ring)
    (show a.re * b.im + a.im * b.re + t * a.im * b.im =
      b.re * a.im + b.im * a.re + t * b.im * a.im by ring)
  natCast_zero := QuadInvolRing.ext Nat.cast_zero rfl
  natCast_succ k := QuadInvolRing.ext (Nat.cast_succ k) (add_zero 0).symm
  intCast_ofNat k := QuadInvolRing.ext (Int.cast_natCast k) rfl
  intCast_negSucc k := QuadInvolRing.ext (Int.cast_negSucc k) neg_zero.symm
/-- Galois star-ring structure (`\label{def:qf-jh-quad-invol-ring}`). -/
instance instStarRingQuadInvolRing (R₀ : Type*) [CommRing R₀] (t n : R₀) :
    StarRing (QuadInvolRing R₀ t n) where
  star z := ⟨z.re + t * z.im, -z.im⟩
  star_involutive z := QuadInvolRing.ext
    (show (z.re + t * z.im) + t * (-z.im) = z.re by ring) (neg_neg z.im)
  star_mul x y := QuadInvolRing.ext
    (show (x.re * y.re - n * x.im * y.im) + t * (x.re * y.im + x.im * y.re + t * x.im * y.im) =
      (y.re + t * y.im) * (x.re + t * x.im) - n * (-y.im) * (-x.im) by ring)
    (show -(x.re * y.im + x.im * y.re + t * x.im * y.im) =
      (y.re + t * y.im) * (-x.im) + (-y.im) * (x.re + t * x.im) + t * (-y.im) * (-x.im) by ring)
  star_add x y := QuadInvolRing.ext
    (show (x.re + y.re) + t * (x.im + y.im) = (x.re + t * x.im) + (y.re + t * y.im) by ring)
    (show -(x.im + y.im) = -x.im + -y.im by ring)
/-- Canonical base embedding `R₀ →+* QuadInvolRing R₀ t n` (`\label{def:qf-jh-quad-invol-ring}`). -/
def QuadInvolRing.ofBase {R₀ : Type*} [CommRing R₀] (t n : R₀) : R₀ →+* QuadInvolRing R₀ t n where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := QuadInvolRing.ext (show a * b = a * b - n * 0 * 0 by ring)
    (show (0 : R₀) = a * 0 + 0 * b + t * 0 * 0 by ring)
  map_zero' := rfl
  map_add' _ _ := QuadInvolRing.ext rfl (add_zero 0).symm
/-- Adjoined root $\theta = 0 + 1 \cdot \theta$ (`\label{def:qf-jh-quad-invol-ring}`). -/
def QuadInvolRing.theta {R₀ : Type*} [CommRing R₀] (t n : R₀) : QuadInvolRing R₀ t n := ⟨0, 1⟩
/-- Split quadratic ring $R_0[\theta]/(\theta^2 - \theta)$ (`\label{def:qf-jh-quad-invol-ring}`). -/
abbrev splitQuadRing (R₀ : Type*) [CommRing R₀] : Type _ := QuadInvolRing R₀ 1 0
/-- Dyadic unramified quotient (`\label{def:qf-jh-quad-invol-ring}`). -/
abbrev dyadicUnramifiedMod (k : ℕ) : Type := QuadInvolRing (ZMod (2 ^ k)) 1 1
/-- Wild dyadic Gaussian quotient (`\label{def:qf-jh-quad-invol-ring}`). -/
abbrev dyadicWildGaussianMod (k : ℕ) : Type := QuadInvolRing (ZMod (2 ^ k)) 0 1
/-- Wild prime-dyadic quotient (`\label{def:qf-jh-quad-invol-ring}`). -/
abbrev dyadicWildPrimeRamMod (k : ℕ) : Type := QuadInvolRing (ZMod (2 ^ k)) 0 2
/-- Cardinality equals $|R_0|^2$ (`\label{prop:qf-jh-quad-invol-props}`). -/
@[scoped simp] theorem QuadInvolRing.card_eq_sq (R₀ : Type*) [Fintype R₀] (t n : R₀) :
    Fintype.card (QuadInvolRing R₀ t n) = Fintype.card R₀ ^ 2 := by
  rw [Fintype.card_congr (QuadInvolRing.equivProd R₀ t n), Fintype.card_prod, sq]
section QuadInvolProps
variable {R₀ : Type*} [CommRing R₀] {t n : R₀}
/-- Coordinate formula for `star` (`\label{prop:qf-jh-quad-invol-props}`). -/
@[scoped simp] theorem QuadInvolRing.star_def (z : QuadInvolRing R₀ t n) :
    star z = ⟨z.re + t * z.im, -z.im⟩ := rfl
/-- Conjugate of $\theta$ is $t - \theta$ (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem QuadInvolRing.star_theta (t n : R₀) : star (QuadInvolRing.theta t n) = ⟨t, -1⟩ :=
  QuadInvolRing.ext (show 0 + t * 1 = t by ring) rfl
/-- Defining quadratic relation (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem QuadInvolRing.theta_sq (t n : R₀) : QuadInvolRing.theta t n ^ 2 = ⟨-n, t⟩ := by
  rw [sq]
  exact QuadInvolRing.ext (show 0 * 0 - n * 1 * 1 = -n by ring)
    (show 0 * 1 + 1 * 0 + t * 1 * 1 = t by ring)
/-- Explicit trace formula (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem QuadInvolRing.involTrace_eq (z : QuadInvolRing R₀ t n) :
    involTrace z = ⟨2 * z.re + t * z.im, 0⟩ := by
  rw [involTrace, QuadInvolRing.star_def]
  exact QuadInvolRing.ext (show z.re + (z.re + t * z.im) = 2 * z.re + t * z.im by ring)
    (add_neg_cancel z.im)
/-- Explicit norm formula (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem QuadInvolRing.involNorm_eq (z : QuadInvolRing R₀ t n) :
    involNorm z = ⟨z.re ^ 2 + t * z.re * z.im + n * z.im ^ 2, 0⟩ := by
  rw [involNorm, QuadInvolRing.star_def]
  exact QuadInvolRing.ext
    (show z.re * (z.re + t * z.im) - n * z.im * (-z.im) =
      z.re ^ 2 + t * z.re * z.im + n * z.im ^ 2 by ring)
    (show z.re * (-z.im) + z.im * (z.re + t * z.im) + t * z.im * (-z.im) = 0 by ring)
end QuadInvolProps
/-- Unit-trace witness when $t = 1$ (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem QuadInvolRing.hasUnitInvolTrace_one (R₀ : Type*) [CommRing R₀] (n : R₀) :
    HasUnitInvolTrace (QuadInvolRing R₀ 1 n) := by
  refine ⟨QuadInvolRing.theta 1 n, ?_⟩
  rw [QuadInvolRing.involTrace_eq]
  exact QuadInvolRing.ext (show 2 * (0 : R₀) + 1 * 1 = 1 by ring) rfl
/-- Unit discriminant in `splitQuadRing R₀` (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem QuadInvolRing.isUnit_star_theta_sub_theta_split (R₀ : Type*) [CommRing R₀] :
    IsUnit (star (QuadInvolRing.theta (1 : R₀) 0) - QuadInvolRing.theta 1 0) := by
  let δ := star (QuadInvolRing.theta (1 : R₀) 0) - QuadInvolRing.theta 1 0
  have hsq : δ * δ = 1 := QuadInvolRing.ext
    (show ((0 + 1 * 1) - 0) * ((0 + 1 * 1) - 0) - 0 * (-1 - 1) * (-1 - 1) = (1 : R₀) by ring)
    (show ((0 + 1 * 1) - 0) * (-1 - 1) + (-1 - 1) * ((0 + 1 * 1) - 0) +
      1 * (-1 - 1) * (-1 - 1) = (0 : R₀) by ring)
  exact (Units.mkOfMulEqOne δ δ hsq).isUnit
/-- Adjoined generator $\theta \in \mathbb{F}_4$ (`\label{def:qf-jh-quad-invol-ring}`). -/
def f4Root : dyadicUnramifiedMod 1 := QuadInvolRing.theta 1 1
/-- Adjoined generator $i \in (\mathbb{Z}/8\mathbb{Z})[i]$ (`\label{def:qf-jh-quad-invol-ring}`). -/
def dyadicGaussianRoot : dyadicWildGaussianMod 3 := QuadInvolRing.theta 0 1
/-- `HasUnitInvolTrace` on `dyadicUnramifiedMod k` (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem hasUnitInvolTrace_dyadicUnramifiedMod (k : ℕ) :
    HasUnitInvolTrace (dyadicUnramifiedMod k) := QuadInvolRing.hasUnitInvolTrace_one _ 1
/-- Ground witness on `splitQuadRing ℤ` (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem hasUnitInvolTrace_splitInt : HasUnitInvolTrace (splitQuadRing ℤ) :=
  QuadInvolRing.hasUnitInvolTrace_one ℤ 0
/-- Ground witness on $\mathbb{F}_4$ (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem hasUnitInvolTrace_F4 : HasUnitInvolTrace (dyadicUnramifiedMod 1) :=
  hasUnitInvolTrace_dyadicUnramifiedMod 1
/-- Ground fixed witness in `dyadicUnramifiedMod 3` (`\label{def:qf-jh-invol-trace-norm}`). -/
theorem isInvolFixed_two_dyadicUnramifiedMod : IsInvolFixed (2 : dyadicUnramifiedMod 3) := by
  simp [IsInvolFixed]
/-- Ground skew witness in `splitQuadRing ℤ` (`\label{def:qf-jh-invol-trace-norm}`). -/
theorem isSkewInvol_splitDiscr_int : IsSkewInvol (⟨1, -2⟩ : splitQuadRing ℤ) :=
  QuadInvolRing.ext (by decide) (by decide)
/-- On `dyadicWildGaussianMod 1`, `involTrace` vanishes (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem involTrace_eq_zero_dyadicWildGaussianMod_one (z : dyadicWildGaussianMod 1) :
    involTrace z = 0 := by
  rw [QuadInvolRing.involTrace_eq]
  refine QuadInvolRing.ext ?_ rfl
  change (0 : ZMod 2) * z.re + 0 * z.im = 0
  ring
/-- Real part of `involNorm` on `GaussianInt` (`\label{prop:qf-jh-quad-invol-props}`). -/
theorem involNorm_gaussianInt_re (z : GaussianInt) : (involNorm z).re = z.re ^ 2 + z.im ^ 2 := by
  change z.re * z.re + (-1) * z.im * (-z.im) = z.re ^ 2 + z.im ^ 2
  ring
end QuadInvolRing
/-! ### 2. Sesquilinear Hermitian Forms, Scale and Norm Ideals, and Orthogonal Complements -/
section HermitianForms
/-- Module-level $\sigma$-Hermitian form (`\label{def:qf-jh-hermitian-form}`). -/
structure HermitianForm (R M : Type*) [CommRing R] [StarRing R]
    [AddCommGroup M] [Module R M] where
  /-- Sesquilinear pairing $M \times M \to R$. -/
  pair : M → M → R
  /-- Left additivity. -/
  add_left : ∀ x x' y, pair (x + x') y = pair x y + pair x' y
  /-- Right additivity. -/
  add_right : ∀ x y y', pair x (y + y') = pair x y + pair x y'
  /-- Left conjugate-linearity. -/
  smul_left : ∀ (r : R) (x y : M), pair (r • x) y = star r * pair x y
  /-- Right linearity. -/
  smul_right : ∀ (r : R) (x y : M), pair x (r • y) = r * pair x y
  /-- $\sigma$-Hermitian symmetry. -/
  herm_symm : ∀ x y, pair y x = star (pair x y)
/-- Zero Hermitian form providing `Inhabited` (`\label{def:qf-jh-hermitian-form}`). -/
instance instInhabitedHermitianForm (R M : Type*) [CommRing R] [StarRing R]
    [AddCommGroup M] [Module R M] : Inhabited (HermitianForm R M) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ _ ↦ (add_zero 0).symm, fun _ _ _ ↦ (add_zero 0).symm,
    fun r _ _ ↦ (mul_zero (star r)).symm, fun r _ _ ↦ (mul_zero r).symm,
    fun _ _ ↦ (@star_zero R _).symm⟩⟩
namespace HermitianForm
variable {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]
variable (H : HermitianForm R M)
/-- Associated Hermitian self-norm $Q_H(x) = H(x, x)$ (`\label{def:qf-jh-hermitian-form}`). -/
def quadNorm (x : M) : R := H.pair x x
/-- Orthogonality predicate $H(x, y) = 0$ (`\label{def:qf-jh-hermitian-form}`). -/
def IsOrtho (x y : M) : Prop := H.pair x y = 0
/-- $H(0, y) = 0$ (`\label{lem:qf-jh-polar-ortho}`). -/
@[scoped simp] theorem pair_zero_left (y : M) : H.pair 0 y = 0 := by
  simpa using H.smul_left (0 : R) 0 y
/-- $H(x, 0) = 0$ (`\label{lem:qf-jh-polar-ortho}`). -/
@[scoped simp] theorem pair_zero_right (x : M) : H.pair x 0 = 0 := by
  simpa using H.smul_right (0 : R) x 0
/-- $H(-x, y) = -H(x, y)$ (`\label{lem:qf-jh-polar-ortho}`). -/
@[scoped simp] theorem pair_neg_left (x y : M) : H.pair (-x) y = -H.pair x y := by
  simpa using H.smul_left (-1 : R) x y
/-- $H(x, -y) = -H(x, y)$ (`\label{lem:qf-jh-polar-ortho}`). -/
@[scoped simp] theorem pair_neg_right (x y : M) : H.pair x (-y) = -H.pair x y := by
  simpa using H.smul_right (-1 : R) x y
/-- $H(x - x', y) = H(x, y) - H(x', y)$ (`\label{lem:qf-jh-polar-ortho}`). -/
theorem pair_sub_left (x x' y : M) : H.pair (x - x') y = H.pair x y - H.pair x' y := by
  simp [sub_eq_add_neg, H.add_left]
/-- $H(x, y - y') = H(x, y) - H(x, y')$ (`\label{lem:qf-jh-polar-ortho}`). -/
theorem pair_sub_right (x y y' : M) : H.pair x (y - y') = H.pair x y - H.pair x y' := by
  simp [sub_eq_add_neg, H.add_right]
/-- Every self-norm $Q_H(x)$ is fixed by $\sigma$ (`\label{lem:qf-jh-polar-ortho}`). -/
@[scoped simp] theorem star_quadNorm (x : M) : star (H.quadNorm x) = H.quadNorm x :=
  (H.herm_symm x x).symm
/-- $Q_H(0) = 0$ (`\label{lem:qf-jh-polar-ortho}`). -/
@[scoped simp] theorem quadNorm_zero : H.quadNorm 0 = 0 := H.pair_zero_left 0
/-- $Q_H(-x) = Q_H(x)$ (`\label{lem:qf-jh-polar-ortho}`). -/
@[scoped simp] theorem quadNorm_neg (x : M) : H.quadNorm (-x) = H.quadNorm x := by simp [quadNorm]
/-- Scalar norm law $Q_H(rx) = \mathrm{nm}_\sigma(r) Q_H(x)$ (`\label{lem:qf-jh-polar-ortho}`). -/
theorem quadNorm_smul (r : R) (x : M) : H.quadNorm (r • x) = involNorm r * H.quadNorm x := by
  rw [quadNorm, H.smul_left, H.smul_right, involNorm, quadNorm]
  ring
/-- Polar expansion of $Q_H(x + y)$ (`\label{lem:qf-jh-polar-ortho}`). -/
theorem quadNorm_add (x y : M) :
    H.quadNorm (x + y) = H.quadNorm x + H.quadNorm y + involTrace (H.pair x y) := by
  rw [quadNorm, H.add_left, H.add_right, H.add_right, H.herm_symm x y, involTrace, quadNorm,
    quadNorm]
  ring
/-- Symmetry of $H$-orthogonality (`\label{lem:qf-jh-polar-ortho}`). -/
theorem isOrtho_symm {x y : M} (h : H.IsOrtho x y) : H.IsOrtho y x := by
  rw [IsOrtho, H.herm_symm, h, star_zero]
/-- Orthogonal complement submodule $S^\perp$ (`\label{def:qf-jh-hermitian-form}`). -/
def orthoSubmodule (S : Set M) : Submodule R M where
  carrier := {y : M | ∀ x ∈ S, H.pair x y = 0}
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by rw [H.add_right, hy₁ x hx, hy₂ x hx, add_zero]
  zero_mem' x _ := H.pair_zero_right x
  smul_mem' r {y} hy x hx := by rw [H.smul_right, hy x hx, mul_zero]
/-- Membership characterization for `orthoSubmodule` (`\label{lem:qf-jh-polar-ortho}`). -/
@[scoped simp] theorem mem_orthoSubmodule_iff {S : Set M} {y : M} :
    y ∈ H.orthoSubmodule S ↔ ∀ x ∈ S, H.pair x y = 0 := Iff.rfl
/-- Scale ideal $\mathfrak{s}_H(L)$ (`\label{def:qf-jh-scale-norm-ideal}`). -/
def scaleIdeal (L : Submodule R M) : Ideal R :=
  Ideal.span {c : R | ∃ x ∈ L, ∃ y ∈ L, H.pair x y = c}
/-- Norm ideal $\mathfrak{n}_H(L)$ (`\label{def:qf-jh-scale-norm-ideal}`). -/
def normIdeal (L : Submodule R M) : Ideal R := Ideal.span {c : R | ∃ x ∈ L, H.quadNorm x = c}
/-- Every pairing $H(x, y)$ on $L$ belongs to `scaleIdeal` (`\label{thm:qf-jh-norm-eq-scale}`). -/
theorem pair_mem_scaleIdeal {L : Submodule R M} {x y : M} (hx : x ∈ L) (hy : y ∈ L) :
    H.pair x y ∈ H.scaleIdeal L := Ideal.subset_span ⟨x, hx, y, hy, rfl⟩
/-- Every self-norm $Q_H(x)$ on $L$ belongs to `normIdeal` (`\label{thm:qf-jh-norm-eq-scale}`). -/
theorem quadNorm_mem_normIdeal {L : Submodule R M} {x : M} (hx : x ∈ L) :
    H.quadNorm x ∈ H.normIdeal L := Ideal.subset_span ⟨x, hx, rfl⟩
/-- Inclusion $\mathfrak{n}_H(L) \le \mathfrak{s}_H(L)$ (`\label{thm:qf-jh-norm-eq-scale}`). -/
theorem normIdeal_le_scaleIdeal (L : Submodule R M) : H.normIdeal L ≤ H.scaleIdeal L :=
  Ideal.span_le.mpr fun _ ⟨_, hx, h⟩ ↦ h ▸ H.pair_mem_scaleIdeal hx hx
/-- Trace values lie in `normIdeal` (`\label{thm:qf-jh-norm-eq-scale}`). -/
theorem involTrace_pair_mem_normIdeal {L : Submodule R M} {x y : M} (hx : x ∈ L) (hy : y ∈ L) :
    involTrace (H.pair x y) ∈ H.normIdeal L := by
  have hsum : H.quadNorm (x + y) - H.quadNorm x - H.quadNorm y = involTrace (H.pair x y) := by
    rw [H.quadNorm_add]
    ring
  exact hsum ▸ Ideal.sub_mem _ (Ideal.sub_mem _ (H.quadNorm_mem_normIdeal (L.add_mem hx hy))
    (H.quadNorm_mem_normIdeal hx)) (H.quadNorm_mem_normIdeal hy)
/-- **Jacobowitz Norm–Scale Equality** (`\label{thm:qf-jh-norm-eq-scale}`). -/
theorem normIdeal_eq_scaleIdeal_of_isUnit_sub_star (L : Submodule R M)
    (hα : ∃ α : R, IsUnit (star α - α)) : H.normIdeal L = H.scaleIdeal L := by
  refine le_antisymm (H.normIdeal_le_scaleIdeal L) (Ideal.span_le.mpr ?_)
  rcases hα with ⟨α, u, hu⟩
  rintro c ⟨x, hx, y, hy, rfl⟩
  have hu₁ := H.involTrace_pair_mem_normIdeal hx hy
  have hu₂ := H.involTrace_pair_mem_normIdeal hx (L.smul_mem α hy)
  have hcomb : star α * involTrace (H.pair x y) - involTrace (H.pair x (α • y)) =
      (star α - α) * H.pair x y := by
    rw [H.smul_right, involTrace, involTrace, star_mul]
    ring
  have hmem := hcomb ▸ Ideal.sub_mem _ (Ideal.mul_mem_left _ (star α) hu₁) hu₂
  have hinv : (↑u⁻¹ : R) * ((star α - α) * H.pair x y) = H.pair x y := by
    rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  exact hinv ▸ Ideal.mul_mem_left _ (↑u⁻¹ : R) hmem
/-- Unit norm ideal under `HasUnitInvolTrace R` (`\label{thm:qf-jh-norm-eq-scale}`). -/
theorem normIdeal_eq_top_of_hasUnitInvolTrace {L : Submodule R M}
    (htr : HasUnitInvolTrace R) {x y : M} (hx : x ∈ L) (hy : y ∈ L) (hxy : H.pair x y = 1) :
    H.normIdeal L = ⊤ := by
  rcases htr with ⟨α, hα⟩
  have hmem := H.involTrace_pair_mem_normIdeal hx (L.smul_mem α hy)
  rw [H.smul_right, hxy, mul_one, hα] at hmem
  exact (Ideal.eq_top_iff_one _).mpr hmem
/-! ### 3. Orthogonal Splitting of Rank-One Units and Rank-Two Unimodular Planes -/
/-- Unique rank-one orthogonal projection scalar (`\label{thm:qf-jh-rank1-split}`). -/
theorem existsUnique_rank1_ortho_decomp {v : M} (hv : IsUnit (H.quadNorm v)) (x : M) :
    ∃! c : R, x - c • v ∈ H.orthoSubmodule (Submodule.span R ({v} : Set M)) := by
  rcases hv with ⟨u, hu⟩
  refine ⟨(↑u⁻¹ : R) * H.pair v x, ?_, ?_⟩
  · intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    rw [H.smul_left, H.pair_sub_right, H.smul_right]
    change star r * (H.pair v x - ((↑u⁻¹ : R) * H.pair v x) * H.quadNorm v) = 0
    rw [← hu]
    have hcancel : ((↑u⁻¹ : R) * H.pair v x) * u.val = H.pair v x := by
      calc
        ((↑u⁻¹ : R) * H.pair v x) * u.val = H.pair v x * ((↑u⁻¹ : R) * u.val) := by ring
        _ = H.pair v x := by rw [Units.inv_mul, mul_one]
    rw [hcancel, sub_self, mul_zero]
  · intro c' hc'
    have h0 : H.pair v (x - c' • v) = 0 := hc' v (Submodule.subset_span (Set.mem_singleton v))
    rw [H.pair_sub_right, H.smul_right, sub_eq_zero] at h0
    change H.pair v x = c' * H.quadNorm v at h0
    rw [← hu] at h0
    calc
      c' = (c' * u.val) * (↑u⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (↑u⁻¹ : R) * H.pair v x := by
        rw [← h0]
        ring
/-- Disjointness $(R v) \cap (R v)^\perp = \perp$ (`\label{thm:qf-jh-rank1-split}`). -/
theorem rank1_disjoint_ortho {v : M} (hv : IsUnit (H.quadNorm v)) :
    Submodule.span R ({v} : Set M) ⊓ H.orthoSubmodule (Submodule.span R ({v} : Set M)) = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨hspan, horth⟩ ↦ ?_
  rcases Submodule.mem_span_singleton.mp hspan with ⟨c, rfl⟩
  have hc : -c = 0 := (H.existsUnique_rank1_ortho_decomp hv 0).unique (by simpa using horth)
    (by simp)
  rw [neg_eq_zero.mp hc, zero_smul]
  exact Submodule.zero_mem ⊥
/-- Orthogonal sublattice splitting when $Q_H(v) \in R^\times$ (`\label{thm:qf-jh-rank1-split}`). -/
theorem sublattice_sup_ortho_eq_of_isUnit_quadNorm {L : Submodule R M} {v : M} (hvL : v ∈ L)
    (hv : IsUnit (H.quadNorm v)) :
    (L ⊓ Submodule.span R ({v} : Set M)) ⊔
      (L ⊓ H.orthoSubmodule (Submodule.span R ({v} : Set M))) = L := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
  rcases (H.existsUnique_rank1_ortho_decomp hv x).exists with ⟨c, hc⟩
  rw [← add_sub_cancel (c • v) x]
  exact Submodule.add_mem_sup ⟨L.smul_mem c hvL, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
    ⟨L.sub_mem hx (L.smul_mem c hvL), hc⟩
/-- Rank-two plane determinant $\Delta(e_1, e_2)$ (`\label{thm:qf-jh-rank2-split}`). -/
def planeDet (e₁ e₂ : M) : R := H.quadNorm e₁ * H.quadNorm e₂ - H.pair e₁ e₂ * H.pair e₂ e₁
/-- Unique rank-two plane orthogonal projection (`\label{thm:qf-jh-rank2-split}`). -/
theorem existsUnique_rank2_ortho_decomp {e₁ e₂ : M} (hΔ : IsUnit (H.planeDet e₁ e₂)) (x : M) :
    ∃! c : R × R,
      x - (c.1 • e₁ + c.2 • e₂) ∈ H.orthoSubmodule (Submodule.span R ({e₁, e₂} : Set M)) := by
  rcases hΔ with ⟨u, hu⟩
  let dinv : R := ↑u⁻¹
  let c₁ : R := dinv * (H.quadNorm e₂ * H.pair e₁ x - H.pair e₁ e₂ * H.pair e₂ x)
  let c₂ : R := dinv * (H.quadNorm e₁ * H.pair e₂ x - H.pair e₂ e₁ * H.pair e₁ x)
  have hdu : dinv * H.planeDet e₁ e₂ = 1 := hu ▸ Units.inv_mul u
  have heq₁ : H.pair e₁ (x - (c₁ • e₁ + c₂ • e₂)) = 0 := by
    rw [H.pair_sub_right, H.add_right, H.smul_right, H.smul_right]
    have halg : c₁ * H.pair e₁ e₁ + c₂ * H.pair e₁ e₂ =
        (dinv * H.planeDet e₁ e₂) * H.pair e₁ x := by
      dsimp only [c₁, c₂, planeDet, quadNorm]
      ring
    rw [halg, hdu, one_mul, sub_self]
  have heq₂ : H.pair e₂ (x - (c₁ • e₁ + c₂ • e₂)) = 0 := by
    rw [H.pair_sub_right, H.add_right, H.smul_right, H.smul_right]
    have halg : c₁ * H.pair e₂ e₁ + c₂ * H.pair e₂ e₂ =
        (dinv * H.planeDet e₁ e₂) * H.pair e₂ x := by
      dsimp only [c₁, c₂, planeDet, quadNorm]
      ring
    rw [halg, hdu, one_mul, sub_self]
  refine ⟨(c₁, c₂), ?_, ?_⟩
  · intro z hz
    rcases Submodule.mem_span_pair.mp hz with ⟨r₁, r₂, rfl⟩
    rw [H.add_left, H.smul_left, H.smul_left, heq₁, heq₂, mul_zero, mul_zero, add_zero]
  · intro c' hc'
    have h1' := hc' e₁ (Submodule.subset_span (by simp))
    have h2' := hc' e₂ (Submodule.subset_span (by simp))
    rw [H.pair_sub_right, H.add_right, H.smul_right, H.smul_right, sub_eq_zero] at h1' h2'
    have k₁ : H.planeDet e₁ e₂ * c'.1 =
        H.quadNorm e₂ * H.pair e₁ x - H.pair e₁ e₂ * H.pair e₂ x := by
      rw [h1', h2']
      dsimp only [planeDet, quadNorm]
      ring
    have k₂ : H.planeDet e₁ e₂ * c'.2 =
        H.quadNorm e₁ * H.pair e₂ x - H.pair e₂ e₁ * H.pair e₁ x := by
      rw [h1', h2']
      dsimp only [planeDet, quadNorm]
      ring
    ext
    · change c'.1 = dinv * (H.quadNorm e₂ * H.pair e₁ x - H.pair e₁ e₂ * H.pair e₂ x)
      rw [← k₁, ← mul_assoc, hdu, one_mul]
    · change c'.2 = dinv * (H.quadNorm e₁ * H.pair e₂ x - H.pair e₂ e₁ * H.pair e₁ x)
      rw [← k₂, ← mul_assoc, hdu, one_mul]
/-- Disjointness $P \cap P^\perp = \perp$ (`\label{thm:qf-jh-rank2-split}`). -/
theorem rank2_disjoint_ortho {e₁ e₂ : M} (hΔ : IsUnit (H.planeDet e₁ e₂)) :
    Submodule.span R ({e₁, e₂} : Set M) ⊓
      H.orthoSubmodule (Submodule.span R ({e₁, e₂} : Set M)) = ⊥ := by
  refine eq_bot_iff.mpr fun w ⟨hspan, horth⟩ ↦ ?_
  rcases Submodule.mem_span_pair.mp hspan with ⟨c₁, c₂, rfl⟩
  have hpair : (-c₁, -c₂) = ((0 : R), (0 : R)) :=
    (H.existsUnique_rank2_ortho_decomp hΔ 0).unique
      (by simpa [neg_smul, neg_add_rev, add_comm] using horth) (by simp)
  rw [neg_eq_zero.mp (Prod.mk.inj hpair).1, neg_eq_zero.mp (Prod.mk.inj hpair).2, zero_smul,
    zero_smul, add_zero]
  exact Submodule.zero_mem ⊥
/-- Orthogonal sublattice splitting for a unimodular plane (`\label{thm:qf-jh-rank2-split}`). -/
theorem sublattice_sup_rank2_ortho_eq {L : Submodule R M} {e₁ e₂ : M}
    (he₁ : e₁ ∈ L) (he₂ : e₂ ∈ L) (hΔ : IsUnit (H.planeDet e₁ e₂)) :
    (L ⊓ Submodule.span R ({e₁, e₂} : Set M)) ⊔
      (L ⊓ H.orthoSubmodule (Submodule.span R ({e₁, e₂} : Set M))) = L := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
  rcases (H.existsUnique_rank2_ortho_decomp hΔ x).exists with ⟨⟨c₁, c₂⟩, hc⟩
  let p : M := c₁ • e₁ + c₂ • e₂
  have hpL : p ∈ L := L.add_mem (L.smul_mem c₁ he₁) (L.smul_mem c₂ he₂)
  rw [← add_sub_cancel p x]
  exact Submodule.add_mem_sup ⟨hpL, Submodule.mem_span_pair.mpr ⟨c₁, c₂, rfl⟩⟩
    ⟨L.sub_mem hx hpL, hc⟩
end HermitianForm
private theorem mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext fun i j ↦ match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01 | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11
/-- Gram $\sigma$-Hermitian form on $R^n$ (`\label{def:qf-jh-hermitian-form}`). -/
def gramHermitianForm {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) R) (hG : G.IsHermitian) : HermitianForm R (Fin n → R) where
  pair x y := ∑ i : Fin n, ∑ j : Fin n, star (x i) * G i j * y j
  add_left x x' y := by
    simp only [Pi.add_apply, star_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  add_right x y y' := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  smul_left r x y := by
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  smul_right r x y := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  herm_symm x y := by
    simp only [star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hG.apply j i]
    ring
/-- Evaluation of `gramHermitianForm` on standard basis (`\label{lem:qf-jh-polar-ortho}`). -/
theorem gramHermitianForm_pair_single {R : Type*} [CommRing R] [StarRing R]
    {n : ℕ} (G : Matrix (Fin n) (Fin n) R) (hG : G.IsHermitian) (i j : Fin n) :
    (gramHermitianForm G hG).pair (Pi.single i 1) (Pi.single j 1) = G i j := by
  change (∑ a : Fin n, ∑ b : Fin n,
    star ((Pi.single i (1 : R) : Fin n → R) a) * G a b *
      (Pi.single j (1 : R) : Fin n → R) b) = G i j
  rw [Fintype.sum_eq_single i fun a ha ↦
    Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_eq_of_ne ha]]
  rw [Fintype.sum_eq_single j fun b hb ↦ by simp [Pi.single_eq_of_ne hb]]
  simp
/-- Standard unit diagonal Hermitian form $I_n$ (`\label{def:qf-jh-hermitian-form}`). -/
def unitDiagHermitianForm (R : Type*) [CommRing R] [StarRing R] (n : ℕ) :
    HermitianForm R (Fin n → R) := gramHermitianForm 1 Matrix.isHermitian_one
/-- Subnormal dyadic plane Gram matrix $S(a, c)$ (`\label{def:qf-jh-gram-congruence}`). -/
def subnormalPlaneGram {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, 1], ![1, c]]
/-- `subnormalPlaneGram a c` is Hermitian (`\label{def:qf-jh-gram-congruence}`). -/
theorem isHermitian_subnormalPlaneGram {R : Type*} [CommRing R] [StarRing R] {a c : R}
    (ha : IsInvolFixed a) (hc : IsInvolFixed c) : (subnormalPlaneGram a c).IsHermitian :=
  mat2_ext ha (by simp [subnormalPlaneGram]) (by simp [subnormalPlaneGram]) hc
/-- Hyperbolic plane Gram matrix $H_2 = S(0, 0)$ (`\label{def:qf-jh-gram-congruence}`). -/
def hyperbolicGram (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := subnormalPlaneGram 0 0
/-- `hyperbolicGram R` is $\sigma$-Hermitian (`\label{def:qf-jh-gram-congruence}`). -/
theorem isHermitian_hyperbolicGram (R : Type*) [CommRing R] [StarRing R] :
    (hyperbolicGram R).IsHermitian := isHermitian_subnormalPlaneGram (star_zero R) (star_zero R)
/-- Hyperbolic plane Hermitian form on $R^2$ (`\label{def:qf-jh-hermitian-form}`). -/
def hyperbolicPlaneForm (R : Type*) [CommRing R] [StarRing R] : HermitianForm R (Fin 2 → R) :=
  gramHermitianForm (hyperbolicGram R) (isHermitian_hyperbolicGram R)
/-- Rank-two hyperbolic Hermitian form over `GaussianInt` (`\label{def:qf-jh-hermitian-form}`). -/
def gaussianHyperbolicForm : HermitianForm GaussianInt (Fin 2 → GaussianInt) :=
  hyperbolicPlaneForm GaussianInt
/-- Rank-two hyperbolic form over `dyadicWildGaussianMod 3` (`\label{def:qf-jh-hermitian-form}`). -/
def dyadicWildHyperbolicForm :
    HermitianForm (dyadicWildGaussianMod 3) (Fin 2 → dyadicWildGaussianMod 3) :=
  hyperbolicPlaneForm (dyadicWildGaussianMod 3)
/-- Rank-one Gaussian Hermitian form on `GaussianInt` (`\label{def:qf-jh-hermitian-form}`). -/
def gaussianRankOneForm : HermitianForm GaussianInt GaussianInt where
  pair (x y : GaussianInt) := star x * y
  add_left x x' y := by simp [add_mul]
  add_right x y y' := mul_add (star x) y y'
  smul_left (r x y : GaussianInt) := by
    change star (r * x) * y = star r * (star x * y)
    simp [mul_assoc]
  smul_right (r x y : GaussianInt) := mul_left_comm (star x) r y
  herm_symm x y := by rw [star_mul, star_star]
/-- Standard basis of $\mathbb{Z}[i]^2$ is $I_2$-orthogonal (`\label{lem:qf-jh-polar-ortho}`). -/
theorem isOrtho_unitDiag_basis_gaussianInt :
    (unitDiagHermitianForm GaussianInt 2).IsOrtho ![1, 0] ![0, 1] := by
  simp [HermitianForm.IsOrtho, unitDiagHermitianForm, gramHermitianForm, Fin.sum_univ_two]
/-- $(1, 0) \in \mathbb{Z}[i]^2$ is $H_2$-self-orthogonal (`\label{lem:qf-jh-polar-ortho}`). -/
theorem isOrtho_hyperbolic_isotropic_gaussianInt :
    (hyperbolicPlaneForm GaussianInt).IsOrtho ![1, 0] ![1, 0] := by
  simp [HermitianForm.IsOrtho, hyperbolicPlaneForm, gramHermitianForm, Fin.sum_univ_two,
    hyperbolicGram, subnormalPlaneGram]
end HermitianForms
/-! ### 4. Gram Congruence, Unramified Diagonalization, and Dyadic Subnormal Planes -/
section GramCongruenceAndLocalSplitting
section CongruenceAPI
variable {R : Type*} [CommRing R] [StarRing R]
/-- Hermitian Gram congruence $U^{\mathrm{H}} G_1 U = G_2$ (`\label{def:qf-jh-gram-congruence}`). -/
def IsHermitianCongruent {n : ℕ} (G₁ G₂ : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ U : GL (Fin n) R, U.valᴴ * G₁ * U.val = G₂
/-- Reflexivity of `IsHermitianCongruent` (`\label{def:qf-jh-gram-congruence}`). -/
theorem IsHermitianCongruent.refl {n : ℕ} (G : Matrix (Fin n) (Fin n) R) :
    IsHermitianCongruent G G := ⟨1, by simp⟩
/-- Symmetry of `IsHermitianCongruent` (`\label{def:qf-jh-gram-congruence}`). -/
theorem IsHermitianCongruent.symm {n : ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) R}
    (h : IsHermitianCongruent G₁ G₂) : IsHermitianCongruent G₂ G₁ := by
  rcases h with ⟨U, rfl⟩
  have h1 : (U⁻¹ : GL (Fin n) R).valᴴ * U.valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  refine ⟨U⁻¹, ?_⟩
  calc
    (U⁻¹ : GL (Fin n) R).valᴴ * (U.valᴴ * G₁ * U.val) * (U⁻¹ : GL (Fin n) R).val
        = ((U⁻¹ : GL (Fin n) R).valᴴ * U.valᴴ) * G₁ * (U.val * (U⁻¹ : GL (Fin n) R).val) := by
          simp only [Matrix.mul_assoc]
    _ = G₁ := by rw [h1, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
/-- Transitivity of `IsHermitianCongruent` (`\label{def:qf-jh-gram-congruence}`). -/
theorem IsHermitianCongruent.trans {n : ℕ} {G₁ G₂ G₃ : Matrix (Fin n) (Fin n) R}
    (h₁₂ : IsHermitianCongruent G₁ G₂) (h₂₃ : IsHermitianCongruent G₂ G₃) :
    IsHermitianCongruent G₁ G₃ := by
  rcases h₁₂ with ⟨U, rfl⟩
  rcases h₂₃ with ⟨V, rfl⟩
  exact ⟨U * V, by simp [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
/-- `IsHermitianCongruent` preserves `Matrix.IsHermitian` (`\label{def:qf-jh-gram-congruence}`). -/
theorem IsHermitianCongruent.isHermitian {n : ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) R}
    (hG₁ : G₁.IsHermitian) (h : IsHermitianCongruent G₁ G₂) : G₂.IsHermitian := by
  rcases h with ⟨U, rfl⟩
  simp [Matrix.IsHermitian, hG₁.eq, Matrix.mul_assoc]
/-- Determinant law for `Mᴴ * G * M` (`\label{def:qf-jh-gram-congruence}`). -/
theorem conjTranspose_mul_det {n : ℕ} (M G : Matrix (Fin n) (Fin n) R) :
    (Mᴴ * G * M).det = involNorm M.det * G.det := by
  simp [involNorm, mul_assoc, mul_left_comm, mul_comm]
/-- `IsHermitianCongruent` preserves unimodularity (`\label{def:qf-jh-gram-congruence}`). -/
theorem IsHermitianCongruent.isUnit_det_iff {n : ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) R}
    (h : IsHermitianCongruent G₁ G₂) : IsUnit G₁.det ↔ IsUnit G₂.det := by
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · rcases h with ⟨U, rfl⟩
    have hu : IsUnit U.val.det := (Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit
    simpa [conjTranspose_mul_det, involNorm] using (hu.mul hu.star).mul h₁
  · rcases h.symm with ⟨V, rfl⟩
    have hv : IsUnit V.val.det := (Matrix.isUnit_iff_isUnit_det V.val).mp V.isUnit
    simpa [conjTranspose_mul_det, involNorm] using (hv.mul hv.star).mul h₂
end CongruenceAPI
/-- Determinant of `subnormalPlaneGram` equals $ac - 1$ (`\label{def:qf-jh-gram-congruence}`). -/
@[scoped simp] theorem det_subnormalPlaneGram {R : Type*} [CommRing R] (a c : R) :
    (subnormalPlaneGram a c).det = a * c - 1 := by simp [subnormalPlaneGram]
/-- Determinant of `hyperbolicGram R` equals $-1$ (`\label{def:qf-jh-gram-congruence}`). -/
@[scoped simp] theorem det_hyperbolicGram (R : Type*) [CommRing R] :
    (hyperbolicGram R).det = -1 := by simp [hyperbolicGram, det_subnormalPlaneGram]
/-- `hyperbolicGram R` is unimodular (`\label{def:qf-jh-gram-congruence}`). -/
theorem isUnit_det_hyperbolicGram (R : Type*) [CommRing R] : IsUnit (hyperbolicGram R).det :=
  (det_hyperbolicGram R).symm ▸ isUnit_one.neg
/-- Local unimodularity of $S(a, c)$ (`\label{thm:qf-jh-general-plane-decomp}`). -/
theorem isUnit_det_subnormalPlaneGram_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {a c : R} (ha : a ∈ IsLocalRing.maximalIdeal R) (hc : c ∈ IsLocalRing.maximalIdeal R) :
    IsUnit (subnormalPlaneGram a c).det := by
  have hac : a * c ∈ IsLocalRing.maximalIdeal R := Ideal.mul_le_right (Ideal.mul_mem_mul ha hc)
  have hd : (subnormalPlaneGram a c).det = -(1 - a * c) := by
    rw [det_subnormalPlaneGram]
    ring
  rw [hd]
  refine (IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ ?_).neg
  have hone : (1 : R) ∈ IsLocalRing.maximalIdeal R :=
    sub_add_cancel 1 (a * c) ▸ Ideal.add_mem _ hmem hac
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hone)
/-- Change-of-basis matrix $P_\alpha \in \mathrm{GL}_2(R)$ (`\label{thm:qf-jh-unramified-diag}`). -/
def unramifiedHyperbolicChangeGL {R : Type*} [CommRing R] [StarRing R] (α : R)
    (hα : involTrace α = 1) : GL (Fin 2) R where
  val := Matrix.of ![![α, star α], ![1, -1]]
  inv := Matrix.of ![![1, star α], ![1, -α]]
  val_inv := by
    rw [Matrix.mul_fin_two]
    have h1 : α * 1 + star α * 1 = 1 := by simpa [involTrace] using hα
    have h4 : 1 * star α + -1 * -α = 1 := by simpa [involTrace, add_comm] using hα
    rw [h1, show α * star α + star α * -α = 0 by ring, show (1 : R) * 1 + -1 * 1 = 0 by ring, h4,
      Matrix.one_fin_two]
  inv_val := by
    rw [Matrix.mul_fin_two]
    have h1 : 1 * α + star α * 1 = 1 := by simpa [involTrace] using hα
    have h4 : 1 * star α + -α * -1 = 1 := by simpa [involTrace, add_comm] using hα
    rw [h1, show 1 * star α + star α * -1 = 0 by ring, show 1 * α + -α * 1 = 0 by ring, h4,
      Matrix.one_fin_two]
/-- **Jacobowitz Unramified Hyperbolic Diagonalization** (`\label{thm:qf-jh-unramified-diag}`). -/
theorem hyperbolicGram_congruent_diag_of_involTrace_eq_one {R : Type*} [CommRing R] [StarRing R]
    {α : R} (hα : involTrace α = 1) :
    IsHermitianCongruent (hyperbolicGram R) (Matrix.diagonal ![1, -1]) := by
  refine ⟨unramifiedHyperbolicChangeGL α hα, ?_⟩
  have hct : (unramifiedHyperbolicChangeGL α hα).valᴴ = Matrix.of ![![star α, 1], ![α, -1]] :=
    mat2_ext (by simp [unramifiedHyperbolicChangeGL]) (by simp [unramifiedHyperbolicChangeGL])
      (by simp [unramifiedHyperbolicChangeGL]) (by simp [unramifiedHyperbolicChangeGL])
  rw [hct]
  change Matrix.of ![![star α, 1], ![α, -1]] * Matrix.of ![![(0 : R), 1], ![1, 0]] *
      Matrix.of ![![α, star α], ![1, -1]] = Matrix.diagonal ![1, -1]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  have h1 : (star α * 0 + 1 * 1) * α + (star α * 1 + 1 * 0) * 1 = 1 := by
    simpa [involTrace, add_comm] using hα
  have h4 : (α * 0 + -1 * 1) * star α + (α * 1 + -1 * 0) * -1 = -1 := by
    calc
      (α * 0 + -1 * 1) * star α + (α * 1 + -1 * 0) * -1 = -(α + star α) := by ring
      _ = -1 := by rw [← involTrace_def, hα]
  rw [h1, show (star α * 0 + 1 * 1) * star α + (star α * 1 + 1 * 0) * -1 = 0 by ring,
    show (α * 0 + -1 * 1) * α + (α * 1 + -1 * 0) * 1 = 0 by ring, h4]
  exact mat2_ext rfl rfl rfl rfl
/-- Unramified dyadic diagonalization of $H_2$ (`\label{thm:qf-jh-unramified-diag}`). -/
theorem hyperbolicGram_congruent_diag_dyadicUnramifiedMod (k : ℕ) :
    IsHermitianCongruent (hyperbolicGram (dyadicUnramifiedMod k)) (Matrix.diagonal ![1, -1]) :=
  let ⟨_, hα⟩ := hasUnitInvolTrace_dyadicUnramifiedMod k
  hyperbolicGram_congruent_diag_of_involTrace_eq_one hα
/-- $H_2 \simeq \mathrm{diag}(1, -1)$ on `splitQuadRing ℤ` (`\label{thm:qf-jh-unramified-diag}`). -/
theorem hyperbolicGram_congruent_diag_splitInt :
    IsHermitianCongruent (hyperbolicGram (splitQuadRing ℤ)) (Matrix.diagonal ![1, -1]) :=
  let ⟨_, hα⟩ := hasUnitInvolTrace_splitInt
  hyperbolicGram_congruent_diag_of_involTrace_eq_one hα
/-- $H_2 \simeq \mathrm{diag}(1, -1)$ over $\mathbb{F}_4$ (`\label{thm:qf-jh-unramified-diag}`). -/
theorem hyperbolicGram_congruent_diag_F4 :
    IsHermitianCongruent (hyperbolicGram (dyadicUnramifiedMod 1)) (Matrix.diagonal ![1, -1]) :=
  hyperbolicGram_congruent_diag_dyadicUnramifiedMod 1
/-- Row-$0$ unit entry of a local invertible matrix (`\label{thm:qf-jh-unramified-diag}`). -/
theorem exists_unit_entry_of_isUnit_det_local {R : Type*} [CommRing R] [IsLocalRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hdet : IsUnit G.det) :
    ∃ j : Fin (m + 1), IsUnit (G 0 j) := by
  by_contra hnone
  simp only [not_exists] at hnone
  have hmem_row : ∀ j : Fin (m + 1), G 0 j ∈ IsLocalRing.maximalIdeal R := fun j ↦
    not_imp_comm.mp IsLocalRing.notMem_maximalIdeal.mp (hnone j)
  have hdet_mem : G.det ∈ IsLocalRing.maximalIdeal R := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem (IsLocalRing.maximalIdeal R) fun σ _ ↦ ?_
    have hprod_mem : (∏ i : Fin (m + 1), G (σ i) i) ∈ IsLocalRing.maximalIdeal R := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm 0)),
        Equiv.apply_symm_apply σ 0]
      exact Ideal.mul_mem_right _ _ (hmem_row (σ.symm 0))
    rw [Units.smul_def]
    exact (IsLocalRing.maximalIdeal R).toAddSubgroup.zsmul_mem hprod_mem _
  exact IsLocalRing.notMem_maximalIdeal.mpr hdet hdet_mem
section SchurHelpers
variable {R : Type*} [CommRing R] [StarRing R]
private theorem congr_reindex_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {G₁ G₂ : Matrix m m R} (U : GL m R)
    (hU : U.valᴴ * G₁ * U.val = G₂) :
    (GeneralLinearGroup.reindex R e U).valᴴ * G₁.reindex e e *
      (GeneralLinearGroup.reindex R e U).val = G₂.reindex e e := by
  change (U.val.reindex e e)ᴴ * G₁.reindex e e * U.val.reindex e e = G₂.reindex e e
  rw [Matrix.conjTranspose_reindex, ← Matrix.coe_reindexRingEquiv, ← map_mul, ← map_mul, hU]
private theorem isHermitianCongruent_reindex {m n : ℕ} (e : Fin m ≃ Fin n)
    {G₁ G₂ : Matrix (Fin m) (Fin m) R} (h : IsHermitianCongruent G₁ G₂) :
    IsHermitianCongruent (G₁.reindex e e) (G₂.reindex e e) :=
  let ⟨U, hU⟩ := h
  ⟨GeneralLinearGroup.reindex R e U, congr_reindex_equiv e U hU⟩
private theorem isHermitianCongruent_of_reindex {m n : ℕ} (e : Fin m ≃ Fin n)
    {G : Matrix (Fin m) (Fin m) R} {M : Matrix (Fin n) (Fin n) R}
    (h : IsHermitianCongruent (G.reindex e e) M) :
    IsHermitianCongruent G (M.reindex e.symm e.symm) :=
  (Matrix.ext fun _ _ ↦ by simp : (G.reindex e e).reindex e.symm e.symm = G) ▸
    isHermitianCongruent_reindex e.symm h
private def permMat {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = π j then 1 else 0
omit [StarRing R] in
private theorem permMat_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    permMat (R := R) π₁ * permMat (R := R) π₂ = permMat (π₂.trans π₁) := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Equiv.trans_apply]
  rw [Fintype.sum_eq_single (π₂ j) fun k hk ↦ by simp [hk]]
  simp only [↓reduceIte, mul_one]
  rfl
private def permGL {n : ℕ} (π : Equiv.Perm (Fin n)) : GL (Fin n) R :=
  ⟨permMat π, permMat π.symm,
    (permMat_mul π π.symm).trans (Matrix.ext fun i j ↦ by simp [permMat, Matrix.one_apply]),
    (permMat_mul π.symm π).trans (Matrix.ext fun i j ↦ by simp [permMat, Matrix.one_apply])⟩
private theorem isHermitianCongruent_submatrix_perm {n : ℕ} (G : Matrix (Fin n) (Fin n) R)
    (π : Equiv.Perm (Fin n)) : IsHermitianCongruent G (G.submatrix π π) := ⟨permGL π, by
  ext i j
  simp only [permGL, permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.submatrix_apply]
  rw [Fintype.sum_eq_single (π j) fun k hk ↦ by simp [hk],
    Fintype.sum_eq_single (π i) fun k hk ↦ by simp [hk]]
  simp⟩
private theorem isHermitianCongruent_blockDiag {m k : ℕ}
    {A₁ A₂ : Matrix (Fin m) (Fin m) R} {D₁ D₂ : Matrix (Fin k) (Fin k) R}
    (hA : IsHermitianCongruent A₁ A₂) (hD : IsHermitianCongruent D₁ D₂) :
    IsHermitianCongruent
      ((Matrix.fromBlocks A₁ 0 0 D₁).reindex finSumFinEquiv finSumFinEquiv)
      ((Matrix.fromBlocks A₂ 0 0 D₂).reindex finSumFinEquiv finSumFinEquiv) := by
  rcases hA with ⟨U₁, rfl⟩
  rcases hD with ⟨U₂, rfl⟩
  let U₀ : GL (Fin m ⊕ Fin k) R :=
    ⟨Matrix.fromBlocks U₁.val 0 0 U₂.val,
     Matrix.fromBlocks (U₁⁻¹ : GL (Fin m) R).val 0 0 (U₂⁻¹ : GL (Fin k) R).val,
     by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  exact ⟨GeneralLinearGroup.reindex R finSumFinEquiv U₀, congr_reindex_equiv finSumFinEquiv U₀
    (by simp [U₀, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply])⟩
private theorem block_schur_split {r k : ℕ}
    (G : Matrix (Fin (r + k)) (Fin (r + k)) R) (hG : G.IsHermitian) (hdet : IsUnit G.det)
    (hA_det : IsUnit (Matrix.of fun i j : Fin r ↦
      G (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))).det) :
    ∃ G' : Matrix (Fin k) (Fin k) R, G'.IsHermitian ∧ IsUnit G'.det ∧
      IsHermitianCongruent G
        ((Matrix.fromBlocks (Matrix.of fun i j : Fin r ↦
          G (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))) 0 0 G').reindex
            finSumFinEquiv finSumFinEquiv) := by
  let G₀ := G.submatrix finSumFinEquiv finSumFinEquiv
  have hG₀_herm : G₀.IsHermitian := hG.submatrix finSumFinEquiv
  let A : Matrix (Fin r) (Fin r) R := Matrix.of fun i j ↦ G₀ (Sum.inl i) (Sum.inl j)
  let B : Matrix (Fin r) (Fin k) R := fun i j ↦ G₀ (Sum.inl i) (Sum.inr j)
  let D : Matrix (Fin k) (Fin k) R := fun i j ↦ G₀ (Sum.inr i) (Sum.inr j)
  have hA_herm : A.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ hG₀_herm.apply (.inl i) (.inl j)
  have hG₀_eq : G₀ = Matrix.fromBlocks A B Bᴴ D := Matrix.ext fun x y ↦ match x, y with
    | .inl _, .inl _ => rfl | .inl _, .inr _ => rfl
    | .inr i, .inl j => (hG₀_herm.apply (.inr i) (.inl j)).symm | .inr _, .inr _ => rfl
  rcases (Matrix.isUnit_iff_isUnit_det A).mpr hA_det with ⟨Au, hAu⟩
  let X : Matrix (Fin r) (Fin k) R := -((Au⁻¹ : (Matrix (Fin r) (Fin r) R)ˣ).val * B)
  let P₀ : GL (Fin r ⊕ Fin k) R := ⟨Matrix.fromBlocks 1 X 0 1, Matrix.fromBlocks 1 (-X) 0 1,
    by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  have hAX : A * X = -B := by
    rw [show X = _ from rfl, ← hAu, Matrix.mul_neg, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul]
  have hXA : Xᴴ * A = -Bᴴ := by
    simpa [Matrix.conjTranspose_mul, hA_herm.eq] using congrArg Matrix.conjTranspose hAX
  let S : Matrix (Fin k) (Fin k) R := Xᴴ * B + D
  have hprod : P₀.valᴴ * G₀ * P₀.val = Matrix.fromBlocks A 0 0 S := by
    rw [hG₀_eq]
    simp only [P₀, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hAX, hXA, neg_add_cancel]
    rfl
  have hcongr : IsHermitianCongruent G
      ((Matrix.fromBlocks A 0 0 S).reindex finSumFinEquiv finSumFinEquiv) :=
    ⟨GeneralLinearGroup.reindex R finSumFinEquiv P₀,
      (Matrix.ext fun _ _ ↦ by simp [G₀] : G₀.reindex finSumFinEquiv finSumFinEquiv = G) ▸
        congr_reindex_equiv finSumFinEquiv P₀ hprod⟩
  have hS_herm : S.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simpa [Matrix.reindex_apply] using
      (hcongr.isHermitian hG).apply (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
  have hS_det : IsUnit S.det := by
    have hd := hcongr.isUnit_det_iff.mp hdet
    rw [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁] at hd
    exact isUnit_of_mul_isUnit_right hd
  exact ⟨S, hS_herm, hS_det, hcongr⟩
private theorem unit_diag_schur_step {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hG : G.IsHermitian) (hdet : IsUnit G.det)
    (i : Fin (m + 1)) (hi : IsUnit (G i i)) :
    ∃ (u : R) (G' : Matrix (Fin m) (Fin m) R),
      IsInvolFixed u ∧ IsUnit u ∧ G'.IsHermitian ∧ IsUnit G'.det ∧
      IsHermitianCongruent G
        (((Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ u) 0 0 G').reindex
          finSumFinEquiv finSumFinEquiv).reindex (finCongr (Nat.add_comm 1 m))
            (finCongr (Nat.add_comm 1 m))) := by
  let π := Equiv.swap (0 : Fin (m + 1)) i
  let G₁ := G.submatrix π π
  have hcongr₁ : IsHermitianCongruent G G₁ := isHermitianCongruent_submatrix_perm G π
  let h1 : 1 + m = m + 1 := Nat.add_comm 1 m
  let G₂ := G₁.reindex (finCongr h1).symm (finCongr h1).symm
  have hG₂_herm : G₂.IsHermitian := (hcongr₁.isHermitian hG).reindex (finCongr h1).symm
  have hG₂_det : IsUnit G₂.det := by
    simpa [G₂, Matrix.reindex_apply, Matrix.det_submatrix_equiv_self] using
      hcongr₁.isUnit_det_iff.mp hdet
  let u : R := G₂ (finSumFinEquiv (Sum.inl 0)) (finSumFinEquiv (Sum.inl 0))
  have hu_unit : IsUnit u := by
    have hc0 : (finCongr h1) (finSumFinEquiv (Sum.inl 0)) = 0 := Fin.ext rfl
    change IsUnit (G₁ ((finCongr h1) (finSumFinEquiv (Sum.inl 0)))
      ((finCongr h1) (finSumFinEquiv (Sum.inl 0))))
    rw [hc0]
    simpa [G₁, π] using hi
  have hA_det : IsUnit (Matrix.of fun a b : Fin 1 ↦
      G₂ (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))).det := by
    rw [Matrix.det_unique]
    exact hu_unit
  rcases block_schur_split G₂ hG₂_herm hG₂_det hA_det with ⟨G', hG'_herm, hG'_det, hG₂_split⟩
  have hA_eq : (Matrix.of fun a b : Fin 1 ↦
      G₂ (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) =
      Matrix.of fun _ _ : Fin 1 ↦ u := Matrix.ext fun a b ↦ match a, b with | ⟨0, _⟩, ⟨0, _⟩ => rfl
  rw [hA_eq] at hG₂_split
  exact ⟨u, G', hG₂_herm.apply _ _, hu_unit, hG'_herm, hG'_det,
    hcongr₁.trans (by simpa using isHermitianCongruent_of_reindex (finCongr h1).symm hG₂_split)⟩
omit [StarRing R] in
private theorem single_shear_mul_neg {m : ℕ} (j : Fin (m + 1)) (hj : j ≠ 0) (β : R) :
    (1 + Matrix.single j (0 : Fin (m + 1)) β) * (1 + Matrix.single j (0 : Fin (m + 1)) (-β)) =
      1 := by
  have hmul : (1 + Matrix.single j (0 : Fin (m + 1)) β) *
      (1 + Matrix.single j (0 : Fin (m + 1)) (-β)) =
      1 + (Matrix.single j (0 : Fin (m + 1)) β + Matrix.single j (0 : Fin (m + 1)) (-β)) +
        Matrix.single j (0 : Fin (m + 1)) β * Matrix.single j (0 : Fin (m + 1)) (-β) := by
    noncomm_ring
  have hnil : Matrix.single j (0 : Fin (m + 1)) β *
      Matrix.single j (0 : Fin (m + 1)) (-β) = 0 := by simp [hj.symm]
  rw [hmul, hnil, add_zero, ← Matrix.singleAddMonoidHom_apply,
    ← Matrix.singleAddMonoidHom_apply, ← map_add, add_neg_cancel, map_zero, add_zero]
private def shearZeroGL {m : ℕ} (j : Fin (m + 1)) (hj : j ≠ 0) (β : R) : GL (Fin (m + 1)) R :=
  ⟨1 + Matrix.single j 0 β, 1 + Matrix.single j 0 (-β), single_shear_mul_neg j hj β,
   by simpa using single_shear_mul_neg j hj (-β)⟩
private theorem shearZeroGL_entry_zero_zero {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (j : Fin (m + 1)) (hj : j ≠ 0) (β : R) :
    ((shearZeroGL j hj β).valᴴ * G * (shearZeroGL j hj β).val) 0 0 =
      G 0 0 + star β * G j 0 + β * G 0 j + star β * G j j * β := by
  have hexp : (shearZeroGL j hj β).valᴴ * G * (shearZeroGL j hj β).val =
      G + Matrix.single (0 : Fin (m + 1)) j (star β) * G +
        G * Matrix.single j (0 : Fin (m + 1)) β +
        Matrix.single (0 : Fin (m + 1)) j (star β) * G * Matrix.single j (0 : Fin (m + 1)) β := by
    dsimp only [shearZeroGL]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_single]
    noncomm_ring
  rw [hexp, Matrix.single_mul_mul_single]
  simp only [Matrix.add_apply, Matrix.single_apply_same, Matrix.single_mul_apply_same]
  have hmul_r : (G * Matrix.single j (0 : Fin (m + 1)) β) 0 0 = G 0 j * β := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single j fun k hk ↦ by simp [Matrix.single, hk.symm]]
    simp
  rw [hmul_r]
  ring
end SchurHelpers
/-- **Jacobowitz Unramified Local Diagonalization** (`\label{thm:qf-jh-unramified-diag}`). -/
theorem exists_diagonal_congruent_of_local_unit_trace {R : Type*} [CommRing R] [IsLocalRing R]
    [StarRing R] (htr : HasUnitInvolTrace R) :
    ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) R), G.IsHermitian → IsUnit G.det →
      ∃ d : Fin n → R, (∀ i, IsInvolFixed (d i) ∧ IsUnit (d i)) ∧
        IsHermitianCongruent G (Matrix.diagonal d)
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, ⟨1, Matrix.ext fun i ↦ i.elim0⟩⟩
  | m + 1, G, hG, hdet => by
    have hex : ∃ (G₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)),
        IsHermitianCongruent G G₁ ∧ G₁.IsHermitian ∧ IsUnit G₁.det ∧ IsUnit (G₁ i i) := by
      by_cases hdiag : ∃ i : Fin (m + 1), IsUnit (G i i)
      · exact let ⟨i, hi⟩ := hdiag
          ⟨G, i, IsHermitianCongruent.refl G, hG, hdet, hi⟩
      · simp only [not_exists] at hdiag
        rcases htr with ⟨α, hα⟩
        rcases exists_unit_entry_of_isUnit_det_local G hdet with ⟨j, hj_unit⟩
        have hj0 : j ≠ 0 := fun h ↦ hdiag 0 (h ▸ hj_unit)
        rcases hj_unit with ⟨w, hw⟩
        let β : R := α * (↑w⁻¹ : R)
        let S := shearZeroGL j hj0 β
        let G₁ := S.valᴴ * G * S.val
        have hcongr : IsHermitianCongruent G G₁ := ⟨S, rfl⟩
        have hG00_mem := not_imp_comm.mp IsLocalRing.notMem_maximalIdeal.mp (hdiag 0)
        have hGjj_mem := not_imp_comm.mp IsLocalRing.notMem_maximalIdeal.mp (hdiag j)
        have hβw : β * G 0 j = α := by
          dsimp only [β]
          rw [← hw, mul_assoc, Units.inv_mul, mul_one]
        have hβw_star : star β * G j 0 = star α := by
          rw [← hG.apply j 0, ← star_mul, mul_comm (G 0 j) β, hβw]
        have h00_eq : G₁ 0 0 = 1 + (G 0 0 + star β * G j j * β) := by
          change ((shearZeroGL j hj0 β).valᴴ * G * (shearZeroGL j hj0 β).val) 0 0 = _
          rw [shearZeroGL_entry_zero_zero, hβw, hβw_star]
          calc
            G 0 0 + star α + α + star β * G j j * β
                = (α + star α) + (G 0 0 + star β * G j j * β) := by ring
            _ = 1 + (G 0 0 + star β * G j j * β) := by rw [← involTrace_def, hα]
        have hm_mem := Ideal.add_mem _ hG00_mem
          (Ideal.mul_mem_right β _ (Ideal.mul_mem_left _ (star β) hGjj_mem))
        have h1_not_mem : G₁ 0 0 ∉ IsLocalRing.maximalIdeal R := by
          rw [h00_eq]
          intro hbad
          have hsub := Ideal.sub_mem _ hbad hm_mem
          rw [add_sub_cancel_right] at hsub
          exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hsub)
        exact ⟨G₁, 0, hcongr, hcongr.isHermitian hG, hcongr.isUnit_det_iff.mp hdet,
          IsLocalRing.notMem_maximalIdeal.mp h1_not_mem⟩
    rcases hex with ⟨G₁, idx, hG_G₁, hG₁_herm, hG₁_det, hG₁_ii⟩
    rcases unit_diag_schur_step G₁ hG₁_herm hG₁_det idx hG₁_ii with
      ⟨u, G', hu_fix, hu_unit, hG'_herm, hG'_det, hG₁_split⟩
    rcases exists_diagonal_congruent_of_local_unit_trace htr G' hG'_herm hG'_det with
      ⟨d', hd'_props, hG'_diag⟩
    let c1 : Fin (1 + m) ≃ Fin (m + 1) := finCongr (Nat.add_comm 1 m)
    have hblk := isHermitianCongruent_reindex c1 (isHermitianCongruent_blockDiag
      (IsHermitianCongruent.refl (Matrix.of fun _ _ : Fin 1 ↦ u)) hG'_diag)
    have h1_diag : (Matrix.of fun _ _ : Fin 1 ↦ u) = Matrix.diagonal (fun _ : Fin 1 ↦ u) :=
      Matrix.ext fun a b ↦ match a, b with | ⟨0, _⟩, ⟨0, _⟩ => rfl
    let d_out : Fin (m + 1) → R := (Sum.elim (fun _ : Fin 1 ↦ u) d') ∘ finSumFinEquiv.symm ∘ c1.symm
    have hre_diag :
        (((Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ u) 0 0 (Matrix.diagonal d')).reindex
          finSumFinEquiv finSumFinEquiv).reindex c1 c1) = Matrix.diagonal d_out := by
      rw [h1_diag, Matrix.fromBlocks_diagonal, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_diagonal_equiv, Matrix.submatrix_diagonal_equiv]
      rfl
    refine ⟨d_out, fun i ↦ ?_, hG_G₁.trans (hG₁_split.trans (hre_diag ▸ hblk))⟩
    dsimp only [d_out, Function.comp_apply]
    cases finSumFinEquiv.symm (c1.symm i) with
    | inl _ => exact ⟨hu_fix, hu_unit⟩
    | inr k => exact hd'_props k
/-- Elementary unimodular Hermitian block (`\label{thm:qf-jh-general-plane-decomp}`). -/
inductive UnimodularPlaneBlock (R : Type*) [CommRing R] [StarRing R] where
  /-- Rank-one $\sigma$-fixed unit block $\langle u \rangle$. -/
  | rankOne (u : R) (hu_fix : IsInvolFixed u) (hu_unit : IsUnit u)
  /-- Rank-two unimodular subnormal plane $S(a, c)$. -/
  | subnormalTwo (a c : R) (ha_fix : IsInvolFixed a) (hc_fix : IsInvolFixed c)
      (hdet : IsUnit (subnormalPlaneGram a c).det)
namespace UnimodularPlaneBlock
variable {R : Type*} [CommRing R] [StarRing R]
/-- Rank of an elementary unimodular Hermitian block (`\label{thm:qf-jh-general-plane-decomp}`). -/
def rk : UnimodularPlaneBlock R → ℕ | rankOne .. => 1 | subnormalTwo .. => 2
/-- Underlying Hermitian unimodular Gram matrix (`\label{thm:qf-jh-general-plane-decomp}`). -/
def toMatrix : (B : UnimodularPlaneBlock R) → Matrix (Fin B.rk) (Fin B.rk) R
  | rankOne u .. => Matrix.of fun _ _ ↦ u | subnormalTwo a c .. => subnormalPlaneGram a c
/-- Upper-left subnormal diagonal coordinate (`\label{thm:qf-jh-general-plane-decomp}`). -/
def subnormalDiagLeft : UnimodularPlaneBlock R → R | rankOne .. => 0 | subnormalTwo a _ .. => a
/-- Lower-right subnormal diagonal coordinate (`\label{thm:qf-jh-general-plane-decomp}`). -/
def subnormalDiagRight : UnimodularPlaneBlock R → R | rankOne .. => 0 | subnormalTwo _ c .. => c
/-- `B.toMatrix` is $\sigma$-Hermitian (`\label{thm:qf-jh-general-plane-decomp}`). -/
theorem isHermitian : (B : UnimodularPlaneBlock R) → B.toMatrix.IsHermitian
  | rankOne _ hu_fix _ => Matrix.IsHermitian.ext fun _ _ ↦ hu_fix
  | subnormalTwo _ _ ha_fix hc_fix _ => isHermitian_subnormalPlaneGram ha_fix hc_fix
/-- `B.toMatrix` is unimodular (`\label{thm:qf-jh-general-plane-decomp}`). -/
theorem isUnit_det : (B : UnimodularPlaneBlock R) → IsUnit B.toMatrix.det
  | rankOne u _ hu_unit => (Matrix.det_unique (Matrix.of fun _ _ : Fin 1 ↦ u)).symm ▸ hu_unit
  | subnormalTwo _ _ _ _ hdet => hdet
end UnimodularPlaneBlock
/-- Rank-one unit block $\langle 1 \rangle$ (`\label{thm:qf-jh-general-plane-decomp}`). -/
def unitOneBlock (R : Type*) [CommRing R] [StarRing R] : UnimodularPlaneBlock R :=
  .rankOne 1 (star_one R) isUnit_one
/-- Default unit block (`\label{thm:qf-jh-general-plane-decomp}`). -/
instance instInhabitedUnimodularPlaneBlock (R : Type*) [CommRing R] [StarRing R] :
    Inhabited (UnimodularPlaneBlock R) := ⟨unitOneBlock R⟩
/-- Rank-two hyperbolic plane block $H_2$ (`\label{thm:qf-jh-general-plane-decomp}`). -/
def hyperbolicPlaneBlock (R : Type*) [CommRing R] [StarRing R] : UnimodularPlaneBlock R :=
  .subnormalTwo 0 0 (star_zero R) (star_zero R) (isUnit_det_hyperbolicGram R)
/-- Ground producer: unit block over `GaussianInt` (`\label{thm:qf-jh-general-plane-decomp}`). -/
def gaussianUnitBlock : UnimodularPlaneBlock GaussianInt := unitOneBlock GaussianInt
/-- Ground $S(2, 2)$ over `dyadicWildGaussianMod 3` (`\label{thm:qf-jh-general-plane-decomp}`). -/
def dyadicWildSubnormalPlane : UnimodularPlaneBlock (dyadicWildGaussianMod 3) :=
  .subnormalTwo 2 2 (by simp [IsInvolFixed]) (by simp [IsInvolFixed]) (by
    rw [det_subnormalPlaneGram]
    exact (Units.mkOfMulEqOne (2 * 2 - 1 : dyadicWildGaussianMod 3) 3
      (QuadInvolRing.ext (by decide) (by decide))).isUnit)
section PlaneBlockList
variable {R : Type*} [CommRing R] [StarRing R]
/-- Total rank of a list of elementary blocks (`\label{thm:qf-jh-general-plane-decomp}`). -/
def planeBlockListRank : List (UnimodularPlaneBlock R) → ℕ
  | [] => 0 | B :: Bs => B.rk + planeBlockListRank Bs
/-- Orthogonal block-diagonal matrix of a block list (`\label{thm:qf-jh-general-plane-decomp}`). -/
def planeBlockListGram : (Bs : List (UnimodularPlaneBlock R)) →
    Matrix (Fin (planeBlockListRank Bs)) (Fin (planeBlockListRank Bs)) R
  | [] => 1
  | B :: Bs => (Matrix.fromBlocks B.toMatrix 0 0 (planeBlockListGram Bs)).reindex
      finSumFinEquiv finSumFinEquiv
/-- `planeBlockListGram Bs` is Hermitian (`\label{thm:qf-jh-general-plane-decomp}`). -/
theorem planeBlockListGram_isHermitian : (Bs : List (UnimodularPlaneBlock R)) →
    (planeBlockListGram Bs).IsHermitian
  | [] => Matrix.isHermitian_one
  | B :: Bs => by
    change ((Matrix.fromBlocks B.toMatrix 0 0 (planeBlockListGram Bs)).reindex
      finSumFinEquiv finSumFinEquiv)ᴴ = _
    simp only [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, B.isHermitian.eq, (planeBlockListGram_isHermitian Bs).eq]
    rfl
/-- `planeBlockListGram Bs` is unimodular (`\label{thm:qf-jh-general-plane-decomp}`). -/
theorem planeBlockListGram_isUnit_det : (Bs : List (UnimodularPlaneBlock R)) →
    IsUnit (planeBlockListGram Bs).det
  | [] => by simp [planeBlockListGram]
  | B :: Bs => by
    change IsUnit (((Matrix.fromBlocks B.toMatrix 0 0 (planeBlockListGram Bs)).reindex
      finSumFinEquiv finSumFinEquiv).det)
    rw [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
    exact B.isUnit_det.mul (planeBlockListGram_isUnit_det Bs)
omit [StarRing R] in
private theorem diag_scale_mul_eq_one {n : ℕ} (idx : Fin n) (u v : R) (huv : u * v = 1) :
    Matrix.diagonal (fun i ↦ if i = idx then u else 1) *
      Matrix.diagonal (fun i ↦ if i = idx then v else 1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  refine Matrix.ext fun i r ↦ ?_
  by_cases hir : i = r
  · subst hir
    by_cases hi : i = idx
    · simp [hi, huv]
    · simp [hi]
  · simp [Matrix.diagonal_apply_ne _ hir, Matrix.one_apply_ne hir]
private theorem rank2_schur_split [IsLocalRing R] {k : ℕ}
    (G : Matrix (Fin (2 + k)) (Fin (2 + k)) R) (hG : G.IsHermitian) (hdet : IsUnit G.det)
    (hdiag : ∀ i : Fin (2 + k), ¬ IsUnit (G i i)) :
    ∃ (a c : R) (G' : Matrix (Fin k) (Fin k) R),
      IsInvolFixed a ∧ IsInvolFixed c ∧
        a ∈ IsLocalRing.maximalIdeal R ∧ c ∈ IsLocalRing.maximalIdeal R ∧
        G'.IsHermitian ∧ IsUnit G'.det ∧
        IsHermitianCongruent G
          ((Matrix.fromBlocks (subnormalPlaneGram a c) 0 0 G').reindex
            finSumFinEquiv finSumFinEquiv) := by
  let castEq : Fin (k + 2) ≃ Fin (2 + k) := finCongr (Nat.add_comm k 2)
  have hGc_det : IsUnit (G.submatrix castEq castEq).det := by rwa [Matrix.det_submatrix_equiv_self]
  rcases exists_unit_entry_of_isUnit_det_local (G.submatrix castEq castEq) hGc_det with ⟨j₀, hj₀⟩
  let j : Fin (2 + k) := castEq j₀
  have hcast0 : castEq 0 = 0 := Fin.ext rfl
  have hj_unit : IsUnit (G 0 j) := by
    change IsUnit (G (castEq 0) (castEq j₀)) at hj₀
    rwa [hcast0] at hj₀
  have hj_ne0 : j ≠ 0 := fun h ↦ hdiag 0 (h ▸ hj_unit)
  let idx1 : Fin (2 + k) := finSumFinEquiv (Sum.inl 1)
  have hidx0 : finSumFinEquiv (Sum.inl (0 : Fin 2)) = (0 : Fin (2 + k)) := rfl
  have h1_ne0 : idx1 ≠ 0 := fun h ↦
    absurd (Sum.inl.inj (finSumFinEquiv.injective (hidx0 ▸ h))) (by decide)
  let π := Equiv.swap idx1 j
  have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne h1_ne0.symm hj_ne0.symm
  have hπ1 : π idx1 = j := Equiv.swap_apply_left idx1 j
  let G₁ := G.submatrix π π
  have hcongr₁ : IsHermitianCongruent G G₁ := isHermitianCongruent_submatrix_perm G π
  rcases (show IsUnit (G₁ 0 idx1) by simpa [G₁, hπ0, hπ1] using hj_unit) with ⟨w, hw⟩
  let d_scale : Fin (2 + k) → R := fun i ↦ if i = idx1 then ↑w⁻¹ else 1
  let D_GL : GL (Fin (2 + k)) R :=
    ⟨Matrix.diagonal d_scale, Matrix.diagonal (fun i ↦ if i = idx1 then w.val else 1),
     diag_scale_mul_eq_one idx1 (↑w⁻¹) w.val (Units.inv_mul w),
     diag_scale_mul_eq_one idx1 w.val (↑w⁻¹) (Units.mul_inv w)⟩
  let G₂ := D_GL.valᴴ * G₁ * D_GL.val
  have hcongr₂ : IsHermitianCongruent G G₂ := hcongr₁.trans ⟨D_GL, rfl⟩
  have hG₂_herm : G₂.IsHermitian := hcongr₂.isHermitian hG
  have hG₂_det : IsUnit G₂.det := hcongr₂.isUnit_det_iff.mp hdet
  have hG₂_entry : ∀ x y : Fin (2 + k), G₂ x y = star (d_scale x) * G₁ x y * d_scale y := by
    intro x y
    change ((Matrix.diagonal d_scale)ᴴ * G₁ * Matrix.diagonal d_scale) x y = _
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_apply,
      Fintype.sum_eq_single y fun z hz ↦ by simp [Matrix.diagonal_apply_ne _ hz],
      Matrix.diagonal_apply_eq, Matrix.mul_apply,
      Fintype.sum_eq_single x fun z hz ↦ by simp [Matrix.diagonal_apply_ne _ hz.symm]]
    simp [Pi.star_apply, mul_assoc]
  let a : R := G₂ 0 0
  let c : R := G₂ idx1 idx1
  have ha_eq : a = G₁ 0 0 := by simp [a, hG₂_entry, d_scale, h1_ne0.symm]
  have hc_eq : c = star (↑w⁻¹ : R) * G₁ idx1 idx1 * (↑w⁻¹ : R) := by simp [c, hG₂_entry, d_scale]
  have hG₂_01 : G₂ 0 idx1 = 1 := by simp [hG₂_entry, d_scale, h1_ne0.symm, ← hw]
  have hG₂_10 : G₂ idx1 0 = 1 := by
    have hsym := hG₂_herm.apply idx1 0
    rw [hG₂_01, star_one] at hsym
    exact hsym.symm
  have ha_mem : a ∈ IsLocalRing.maximalIdeal R :=
    ha_eq ▸ not_imp_comm.mp IsLocalRing.notMem_maximalIdeal.mp (by simpa [G₁, hπ0] using hdiag 0)
  have hc_mem : c ∈ IsLocalRing.maximalIdeal R := hc_eq ▸ Ideal.mul_mem_right _ _
    (Ideal.mul_mem_left _ _
      (not_imp_comm.mp IsLocalRing.notMem_maximalIdeal.mp (by simpa [G₁, hπ1] using hdiag j)))
  have hA_eq : (Matrix.of fun i r : Fin 2 ↦
      G₂ (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl r))) =
      subnormalPlaneGram a c := mat2_ext rfl hG₂_01 hG₂_10 rfl
  have hA_det : IsUnit (Matrix.of fun i r : Fin 2 ↦
      G₂ (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl r))).det :=
    hA_eq.symm ▸ isUnit_det_subnormalPlaneGram_of_mem_maximalIdeal ha_mem hc_mem
  rcases block_schur_split G₂ hG₂_herm hG₂_det hA_det with ⟨S, hS_herm, hS_det, hG₂_split⟩
  rw [hA_eq] at hG₂_split
  exact ⟨a, c, S, hG₂_herm.apply 0 0, hG₂_herm.apply idx1 idx1, ha_mem, hc_mem, hS_herm, hS_det,
    hcongr₂.trans hG₂_split⟩
omit [StarRing R] in
private theorem blockDiag_reindex_finCongr_eq {r m k n : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (M : Matrix (Fin m) (Fin m) R)
    (hm : m = k) (htot : r + k = n) (htot' : r + m = n) :
    (((Matrix.fromBlocks A 0 0 (M.reindex (finCongr hm) (finCongr hm))).reindex
      finSumFinEquiv finSumFinEquiv).reindex (finCongr htot) (finCongr htot)) =
      ((Matrix.fromBlocks A 0 0 M).reindex finSumFinEquiv finSumFinEquiv).reindex
        (finCongr htot') (finCongr htot') := by
  subst hm
  subst htot
  ext x y
  simp [Matrix.reindex_apply]
private theorem cons_planeBlockListGram_congr {n k : ℕ}
    (B : UnimodularPlaneBlock R) (Bs : List (UnimodularPlaneBlock R))
    (hrk : planeBlockListRank Bs = k) (htot : B.rk + k = n)
    (htot' : planeBlockListRank (B :: Bs) = n) {G : Matrix (Fin n) (Fin n) R}
    (h : IsHermitianCongruent G
      (((Matrix.fromBlocks B.toMatrix 0 0
        ((planeBlockListGram Bs).reindex (finCongr hrk) (finCongr hrk))).reindex
          finSumFinEquiv finSumFinEquiv).reindex (finCongr htot) (finCongr htot))) :
    IsHermitianCongruent G
      ((planeBlockListGram (B :: Bs)).reindex (finCongr htot') (finCongr htot')) := by
  have heq : (((Matrix.fromBlocks B.toMatrix 0 0
      ((planeBlockListGram Bs).reindex (finCongr hrk) (finCongr hrk))).reindex
        finSumFinEquiv finSumFinEquiv).reindex (finCongr htot) (finCongr htot)) =
      (planeBlockListGram (B :: Bs)).reindex (finCongr htot') (finCongr htot') :=
    blockDiag_reindex_finCongr_eq B.toMatrix (planeBlockListGram Bs) hrk htot htot'
  exact heq ▸ h
/-- **General Local Orthogonal Block Decomposition** (`\label{thm:qf-jh-general-plane-decomp}`). -/
theorem exists_planeBlockList_congruent_of_local [IsLocalRing R] :
    ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) R), G.IsHermitian → IsUnit G.det →
      ∃ (Bs : List (UnimodularPlaneBlock R)) (hrk : planeBlockListRank Bs = n),
        (∀ B ∈ Bs, B.subnormalDiagLeft ∈ IsLocalRing.maximalIdeal R ∧
          B.subnormalDiagRight ∈ IsLocalRing.maximalIdeal R) ∧
        IsHermitianCongruent G ((planeBlockListGram Bs).reindex (finCongr hrk) (finCongr hrk))
  | 0, _, _, _ =>
    ⟨[], rfl, ⟨fun _ h ↦ False.elim (List.not_mem_nil h), ⟨1, Matrix.ext fun i ↦ i.elim0⟩⟩⟩
  | 1, G, hG, hdet => by
    let B : UnimodularPlaneBlock R := .rankOne (G 0 0) (hG.apply 0 0) (Matrix.det_unique G ▸ hdet)
    refine ⟨[B], rfl, ⟨fun X hX ↦ ?_, ⟨1, ?_⟩⟩⟩
    · rcases List.mem_singleton.mp hX with rfl
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · ext i j
      fin_cases i
      fin_cases j
      rw [Units.val_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      change G 0 0 = (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ G 0 0) 0 0
        (1 : Matrix (Fin 0) (Fin 0) R))
          (finSumFinEquiv.symm (0 : Fin (1 + 0))) (finSumFinEquiv.symm (0 : Fin (1 + 0)))
      have hs0 : (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin (1 + 0)).symm 0 = Sum.inl 0 :=
        finSumFinEquiv.injective (Equiv.apply_symm_apply _ _)
      rw [hs0]
      rfl
  | k + 2, G, hG, hdet => by
    by_cases hdiag : ∃ i : Fin (k + 2), IsUnit (G i i)
    · rcases hdiag with ⟨i, hi⟩
      rcases unit_diag_schur_step G hG hdet i hi with
        ⟨u, G', hu_fix, hu_unit, hG'_herm, hG'_det, hG_split⟩
      rcases exists_planeBlockList_congruent_of_local (k + 1) G' hG'_herm hG'_det with
        ⟨Bs', hrk', hmem', hG'_Bs⟩
      let B₁ : UnimodularPlaneBlock R := .rankOne u hu_fix hu_unit
      have hrk_tot : planeBlockListRank (B₁ :: Bs') = k + 2 := by
        change 1 + planeBlockListRank Bs' = k + 2
        omega
      refine ⟨B₁ :: Bs', hrk_tot, ⟨fun X hX ↦ ?_, cons_planeBlockListGram_congr B₁ Bs' hrk'
        (Nat.add_comm 1 (k + 1)) hrk_tot (hG_split.trans ?_)⟩⟩
      · rcases List.mem_cons.mp hX with rfl | hBs'
        · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
        · exact hmem' X hBs'
      · exact isHermitianCongruent_reindex (finCongr (Nat.add_comm 1 (k + 1)))
          (isHermitianCongruent_blockDiag (IsHermitianCongruent.refl _) hG'_Bs)
    · simp only [not_exists] at hdiag
      have h2 : 2 + k = k + 2 := Nat.add_comm 2 k
      let G₂ := G.reindex (finCongr h2).symm (finCongr h2).symm
      have hG₂_det : IsUnit G₂.det := (Matrix.det_submatrix_equiv_self (finCongr h2) G).symm ▸ hdet
      rcases rank2_schur_split G₂ (hG.reindex (finCongr h2).symm) hG₂_det
        (fun i ↦ hdiag (finCongr h2 i)) with
        ⟨a, c, G', ha_fix, hc_fix, ha_mem, hc_mem, hG'_herm, hG'_det, hG₂_split⟩
      rcases exists_planeBlockList_congruent_of_local k G' hG'_herm hG'_det with
        ⟨Bs', hrk', hmem', hG'_Bs⟩
      let B₂ : UnimodularPlaneBlock R := .subnormalTwo a c ha_fix hc_fix
        (isUnit_det_subnormalPlaneGram_of_mem_maximalIdeal ha_mem hc_mem)
      have hrk_tot : planeBlockListRank (B₂ :: Bs') = k + 2 := h2 ▸ congrArg (2 + ·) hrk'
      refine ⟨B₂ :: Bs', hrk_tot, ⟨fun X hX ↦ ?_, cons_planeBlockListGram_congr B₂ Bs' hrk' h2
        hrk_tot ?_⟩⟩
      · rcases List.mem_cons.mp hX with rfl | hBs'
        · exact ⟨ha_mem, hc_mem⟩
        · exact hmem' X hBs'
      · exact (Equiv.symm_symm (finCongr h2)) ▸ isHermitianCongruent_of_reindex (finCongr h2).symm
          (hG₂_split.trans (isHermitianCongruent_blockDiag
            (IsHermitianCongruent.refl (subnormalPlaneGram a c)) hG'_Bs))
end PlaneBlockList
end GramCongruenceAndLocalSplitting
/-! ### 5. Canonical Modular Jordan Decompositions, Invariants, and Dyadic Sharpness -/
section JordanDecompositionsAndSharpness
/-- Modular Jordan component $(r, e, G)$ (`\label{def:qf-jh-jordan-decomp}`). -/
structure JordanComponent (R : Type*) [CommRing R] [StarRing R] where
  /-- Rank of the modular Jordan block. -/
  rk : ℕ
  /-- Scale-power exponent $e \in \mathbb{N}$. -/
  scaleExp : ℕ
  /-- Unimodular Hermitian Gram matrix. -/
  gram : Matrix (Fin rk) (Fin rk) R
  /-- Hermitian symmetry. -/
  isHermitian : gram.IsHermitian
  /-- Unimodularity. -/
  isUnit_det : IsUnit gram.det
/-- Default rank-$0$ Jordan component (`\label{def:qf-jh-jordan-decomp}`). -/
instance instInhabitedJordanComponent (R : Type*) [CommRing R] [StarRing R] :
    Inhabited (JordanComponent R) := ⟨⟨0, 0, 1, Matrix.isHermitian_one, by simp⟩⟩
/-- Rank-one unit Jordan block at scale exponent $e$ (`\label{def:qf-jh-jordan-decomp}`). -/
def unitRankOneJordanComponent (R : Type*) [CommRing R] [StarRing R] (e : ℕ) :
    JordanComponent R := ⟨1, e, 1, Matrix.isHermitian_one, by simp⟩
/-- Rank-two hyperbolic Jordan block at scale exponent $e$ (`\label{def:qf-jh-jordan-decomp}`). -/
def hyperbolicJordanComponent (R : Type*) [CommRing R] [StarRing R] (e : ℕ) : JordanComponent R :=
  ⟨2, e, hyperbolicGram R, isHermitian_hyperbolicGram R, isUnit_det_hyperbolicGram R⟩
/-- Ground unit Jordan block on `GaussianInt` (`\label{def:qf-jh-jordan-decomp}`). -/
def gaussianUnitJordanComponent : JordanComponent GaussianInt :=
  unitRankOneJordanComponent GaussianInt 0
/-- Ground hyperbolic block on `dyadicWildGaussianMod 3` (`\label{def:qf-jh-jordan-decomp}`). -/
def dyadicWildHyperbolicComponent : JordanComponent (dyadicWildGaussianMod 3) :=
  hyperbolicJordanComponent (dyadicWildGaussianMod 3) 1
/-- Scaled modular Gram matrix $\varpi^e G_C$ (`\label{thm:qf-jh-jordan-invariants}`). -/
def JordanComponent.scaledGram {R : Type*} [CommRing R] [StarRing R] (C : JordanComponent R)
    (ϖ : R) : Matrix (Fin C.rk) (Fin C.rk) R := (ϖ ^ C.scaleExp) • C.gram
/-- Hermitian symmetry of `C.scaledGram ϖ` (`\label{thm:qf-jh-jordan-invariants}`). -/
theorem JordanComponent.scaledGram_isHermitian {R : Type*} [CommRing R] [StarRing R]
    (C : JordanComponent R) {ϖ : R} (hϖ : IsInvolFixed ϖ) : (C.scaledGram ϖ).IsHermitian := by
  have hϖ' : star ϖ = ϖ := hϖ
  rw [JordanComponent.scaledGram, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_pow, hϖ',
    C.isHermitian.eq]
/-- Determinant law for `C.scaledGram ϖ` (`\label{thm:qf-jh-jordan-invariants}`). -/
theorem JordanComponent.det_scaledGram {R : Type*} [CommRing R] [StarRing R]
    (C : JordanComponent R) (ϖ : R) :
    (C.scaledGram ϖ).det = ϖ ^ (C.scaleExp * C.rk) * C.gram.det := by
  rw [JordanComponent.scaledGram, Matrix.det_smul, Fintype.card_fin, ← pow_mul]
/-- Canonical Jordan Hermitian decomposition (`\label{def:qf-jh-jordan-decomp}`). -/
structure JordanHermitianDecomposition (R : Type*) [CommRing R] [StarRing R] where
  /-- Fixed scale generator $\varpi \in R$. -/
  scaleParam : R
  /-- Proof that `scaleParam` is fixed by $\sigma$. -/
  isFixed_scaleParam : IsInvolFixed scaleParam
  /-- Ordered list of modular Jordan components. -/
  components : List (JordanComponent R)
/-- Default empty Jordan decomposition (`\label{def:qf-jh-jordan-decomp}`). -/
instance instInhabitedJordanHermitianDecomposition (R : Type*) [CommRing R] [StarRing R] :
    Inhabited (JordanHermitianDecomposition R) := ⟨⟨1, star_one R, []⟩⟩
namespace JordanHermitianDecomposition
variable {R : Type*} [CommRing R] [StarRing R]
/-- Total rank $\sum_i r_i$ (`\label{def:qf-jh-jordan-decomp}`). -/
def totalRank (J : JordanHermitianDecomposition R) : ℕ :=
  J.components.foldr (fun C acc ↦ C.rk + acc) 0
/-- Determinant scale-valuation (`\label{def:qf-jh-jordan-decomp}`). -/
def detScaleValuation (J : JordanHermitianDecomposition R) : ℕ :=
  J.components.foldr (fun C acc ↦ C.scaleExp * C.rk + acc) 0
/-- Recursive block-diagonal assembly of scaled blocks (`\label{def:qf-jh-jordan-decomp}`). -/
def assembleScaledGram (ϖ : R) : (Cs : List (JordanComponent R)) →
      Matrix (Fin (Cs.foldr (fun C acc ↦ C.rk + acc) 0))
        (Fin (Cs.foldr (fun C acc ↦ C.rk + acc) 0)) R
  | [] => 1
  | C :: Cs =>
    (Matrix.fromBlocks (C.scaledGram ϖ) 0 0 (assembleScaledGram ϖ Cs)).reindex
      finSumFinEquiv finSumFinEquiv
/-- Assembled block-diagonal Hermitian Gram matrix (`\label{def:qf-jh-jordan-decomp}`). -/
def totalGram (J : JordanHermitianDecomposition R) :
    Matrix (Fin J.totalRank) (Fin J.totalRank) R := assembleScaledGram J.scaleParam J.components
/-- Product of unimodular block determinants (`\label{thm:qf-jh-jordan-invariants}`). -/
def unitProdDet (J : JordanHermitianDecomposition R) : R :=
  J.components.foldr (fun C acc ↦ C.gram.det * acc) 1
private theorem assembleScaledGram_isHermitian {ϖ : R} (hϖ : IsInvolFixed ϖ) :
    (Cs : List (JordanComponent R)) → (assembleScaledGram ϖ Cs).IsHermitian
  | [] => Matrix.isHermitian_one
  | C :: Cs => by
    change ((Matrix.fromBlocks (C.scaledGram ϖ) 0 0
      (assembleScaledGram ϖ Cs)).reindex finSumFinEquiv finSumFinEquiv)ᴴ = _
    simp only [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, (C.scaledGram_isHermitian hϖ).eq,
      (assembleScaledGram_isHermitian hϖ Cs).eq]
    rfl
/-- `J.totalGram` is always $\sigma$-Hermitian (`\label{thm:qf-jh-jordan-invariants}`). -/
theorem totalGram_isHermitian (J : JordanHermitianDecomposition R) :
    J.totalGram.IsHermitian := assembleScaledGram_isHermitian J.isFixed_scaleParam J.components
/-- `J.unitProdDet` is always a unit in `R` (`\label{thm:qf-jh-jordan-invariants}`). -/
theorem isUnit_unitProdDet (J : JordanHermitianDecomposition R) : IsUnit J.unitProdDet := by
  dsimp only [unitProdDet]
  induction J.components with
  | nil => exact isUnit_one
  | cons C _ ih => exact C.isUnit_det.mul ih
private theorem det_assembleScaledGram (ϖ : R) : (Cs : List (JordanComponent R)) →
    (assembleScaledGram ϖ Cs).det =
      ϖ ^ (Cs.foldr (fun C acc ↦ C.scaleExp * C.rk + acc) 0) *
        Cs.foldr (fun C acc ↦ C.gram.det * acc) 1
  | [] => by
    change (1 : Matrix (Fin 0) (Fin 0) R).det = ϖ ^ 0 * 1
    simp
  | C :: Cs => by
    change (((Matrix.fromBlocks (C.scaledGram ϖ) 0 0 (assembleScaledGram ϖ Cs)).reindex
      finSumFinEquiv finSumFinEquiv).det) = _
    rw [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      C.det_scaledGram, det_assembleScaledGram ϖ Cs, List.foldr_cons, List.foldr_cons, pow_add]
    ring
/-- Exact determinant factorization of `J.totalGram` (`\label{thm:qf-jh-jordan-invariants}`). -/
theorem det_totalGram_eq (J : JordanHermitianDecomposition R) :
    J.totalGram.det = J.scaleParam ^ J.detScaleValuation * J.unitProdDet :=
  det_assembleScaledGram J.scaleParam J.components
/-- Orthogonal concatenation of Jordan decompositions (`\label{thm:qf-jh-jordan-invariants}`). -/
def append (J₁ J₂ : JordanHermitianDecomposition R) : JordanHermitianDecomposition R :=
  ⟨J₁.scaleParam, J₁.isFixed_scaleParam, J₁.components ++ J₂.components⟩
/-- Rank additivity under orthogonal concatenation (`\label{thm:qf-jh-jordan-invariants}`). -/
theorem totalRank_append (J₁ J₂ : JordanHermitianDecomposition R) :
    (J₁.append J₂).totalRank = J₁.totalRank + J₂.totalRank := by
  dsimp only [append, totalRank]
  induction J₁.components with
  | nil => simp
  | cons C _ ih => simpa [Nat.add_assoc] using congrArg (C.rk + ·) ih
/-- Determinant scale-valuation additivity (`\label{thm:qf-jh-jordan-invariants}`). -/
theorem detScaleValuation_append (J₁ J₂ : JordanHermitianDecomposition R) :
    (J₁.append J₂).detScaleValuation = J₁.detScaleValuation + J₂.detScaleValuation := by
  dsimp only [append, detScaleValuation]
  induction J₁.components with
  | nil => simp
  | cons C _ ih => simpa [Nat.add_assoc] using congrArg (C.scaleExp * C.rk + ·) ih
end JordanHermitianDecomposition
/-- Rank-$2$ Jordan lattice over `dyadicUnramifiedMod 3` (`\label{def:qf-jh-jordan-decomp}`). -/
def dyadicUnramifiedJordanTwo : JordanHermitianDecomposition (dyadicUnramifiedMod 3) :=
  ⟨2, by simp [IsInvolFixed], [unitRankOneJordanComponent _ 0, unitRankOneJordanComponent _ 1]⟩
/-- Rank-$3$ Jordan lattice over `dyadicWildGaussianMod 3` (`\label{def:qf-jh-jordan-decomp}`). -/
def dyadicWildJordanThree : JordanHermitianDecomposition (dyadicWildGaussianMod 3) :=
  ⟨2, by simp [IsInvolFixed], [unitRankOneJordanComponent _ 0, hyperbolicJordanComponent _ 1]⟩
/-- Integral two-component Jordan lattice over `GaussianInt` (`\label{def:qf-jh-jordan-decomp}`). -/
def gaussianJordanTwo : JordanHermitianDecomposition GaussianInt := ⟨2, by simp [IsInvolFixed],
   [unitRankOneJordanComponent GaussianInt 0, hyperbolicJordanComponent GaussianInt 1]⟩
/-- Non-unit norm on `dyadicWildGaussianMod k` (`\label{thm:qf-jh-dyadic-counterexample}`). -/
theorem quadNorm_hyperbolic_dyadicWildGaussianMod_not_isUnit {k : ℕ} (hk : 1 ≤ k)
    (v : Fin 2 → dyadicWildGaussianMod k) :
    ¬ IsUnit ((hyperbolicPlaneForm (dyadicWildGaussianMod k)).quadNorm v) := by
  have hnorm_eq : (hyperbolicPlaneForm (dyadicWildGaussianMod k)).quadNorm v =
      involTrace (star (v 0) * v 1) := by
    change (∑ i : Fin 2, ∑ j : Fin 2,
      star (v i) * hyperbolicGram (dyadicWildGaussianMod k) i j * v j) =
        involTrace (star (v 0) * v 1)
    simp only [Fin.sum_univ_two, hyperbolicGram, subnormalPlaneGram, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, involTrace, star_mul, star_star]
    ring
  set w := star (v 0) * v 1
  rw [hnorm_eq, QuadInvolRing.involTrace_eq]
  rintro ⟨u, hu⟩
  have hre : (u.val * (↑u⁻¹ : dyadicWildGaussianMod k)).re = 1 :=
    congrArg QuadInvolRing.re (Units.mul_inv u)
  have hmul_re : ((⟨2 * w.re + 0 * w.im, 0⟩ : dyadicWildGaussianMod k) *
      (↑u⁻¹ : dyadicWildGaussianMod k)).re = 2 * w.re * (↑u⁻¹ : dyadicWildGaussianMod k).re := by
    change (2 * w.re + 0 * w.im) * (↑u⁻¹ : dyadicWildGaussianMod k).re -
      1 * 0 * (↑u⁻¹ : dyadicWildGaussianMod k).im = _
    ring
  rw [hu, hmul_re] at hre
  let π : ZMod (2 ^ k) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt hk)) (ZMod 2)
  have hπ1 : π (2 * w.re * (↑u⁻¹ : dyadicWildGaussianMod k).re) = π 1 := congrArg π hre
  have htwo0 : (2 : ZMod 2) = 0 := rfl
  rw [map_mul, map_mul, map_ofNat, map_one, htwo0, zero_mul, zero_mul] at hπ1
  exact zero_ne_one hπ1
/-- **Wild Dyadic Non-Diagonalizability** (`\label{thm:qf-jh-dyadic-counterexample}`). -/
theorem not_exists_diagonal_congruent_dyadicWildHyperbolic {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ d : Fin 2 → dyadicWildGaussianMod k,
      IsHermitianCongruent (hyperbolicGram (dyadicWildGaussianMod k)) (Matrix.diagonal d) := by
  rintro ⟨d, U, hU⟩
  let col0 : Fin 2 → dyadicWildGaussianMod k := fun i ↦ U.val i 0
  have hd0 : d 0 = (hyperbolicPlaneForm (dyadicWildGaussianMod k)).quadNorm col0 := by
    have h00 := congrArg (fun M ↦ M 0 0) hU.symm
    simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at h00
    rw [h00]
    change _ = ∑ i : Fin 2, ∑ j : Fin 2,
      star (col0 i) * hyperbolicGram (dyadicWildGaussianMod k) i j * col0 j
    simp only [Fin.sum_univ_two, col0]
    ring
  have hdet_unit : IsUnit (Matrix.diagonal d).det :=
    (IsHermitianCongruent.isUnit_det_iff ⟨U, hU⟩).mp (isUnit_det_hyperbolicGram _)
  rw [Matrix.det_diagonal, Fin.prod_univ_two] at hdet_unit
  exact quadNorm_hyperbolic_dyadicWildGaussianMod_not_isUnit hk col0
    (hd0 ▸ isUnit_of_mul_isUnit_left hdet_unit)
/-- **Dyadic Hyperbolic Diagonalization Dichotomy** (`\label{thm:qf-jh-dyadic-counterexample}`). -/
theorem dyadic_unramified_vs_wild_hyperbolic_dichotomy {k : ℕ} (hk : 1 ≤ k) :
    (∃ d : Fin 2 → dyadicUnramifiedMod k,
      IsHermitianCongruent (hyperbolicGram (dyadicUnramifiedMod k)) (Matrix.diagonal d)) ∧
    ¬ ∃ d : Fin 2 → dyadicWildGaussianMod k,
      IsHermitianCongruent (hyperbolicGram (dyadicWildGaussianMod k)) (Matrix.diagonal d) :=
  ⟨⟨![1, -1], hyperbolicGram_congruent_diag_dyadicUnramifiedMod k⟩,
   not_exists_diagonal_congruent_dyadicWildHyperbolic hk⟩
end JordanDecompositionsAndSharpness
end NumberTheory.QuadraticForms
