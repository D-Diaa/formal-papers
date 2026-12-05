module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Eisenstein Integers, Positive-Definite Hermitian Lattices, and Unimodular Masses

This module develops the concrete arithmetic of the Eisenstein integers `EisensteinInt = ℤ[ω]`
(`ω² + ω + 1 = 0`), discrete complex star-rings with finite bounded-norm fibers, positive-definite
integral Hermitian Gram matrices, unconditional finiteness of integral unitary automorphism groups,
strict positivity of Siegel–Minkowski–Braun rational genus masses, and the monomial wreath-product
structure `C_6 ≀ S_n` of unimodular Eisenstein lattices `I_n` for all ranks `n ≥ 0`, following
G. Shimura, *Arithmetic and Analytic Theories of Quadratic Forms and Clifford Groups*, Amer. Math.
Soc. (2004), R. Schiemann, *J. Symbolic Comput.* **26** (1998), 487–508, and B. H. Gross,
*Invent. Math.* **130** (1997), 287–313, §§5–6.

## Main declarations

* `NumberTheory.HermitianLattices.EisensteinInt`,
  `NumberTheory.HermitianLattices.EisensteinInt.omega`,
  `NumberTheory.HermitianLattices.EisensteinInt.eisensteinNorm`,
  `NumberTheory.HermitianLattices.EisensteinInt.toComplex`,
  `NumberTheory.HermitianLattices.DiscreteComplexStarRing`:
  concrete ring `ℤ[ω]` with Galois involution `star ⟨a, b⟩ = ⟨a - b, -b⟩`, algebraic norm
  `a² - a b + b² ≥ 0`, star-preserving complex embedding, and the class of discrete star-subrings
  of `ℂ` with finite bounded-norm fibers.
* `NumberTheory.HermitianLattices.EisensteinInt.unitsEquivFin6`,
  `NumberTheory.HermitianLattices.card_eisensteinInt_units`,
  `NumberTheory.HermitianLattices.EisensteinInt.finite_norm_sq_le`:
  exact six-element unit classification `|ℤ[ω]ˣ| = 6` and bounded-norm fiber finiteness.
* `NumberTheory.HermitianLattices.IntegralHermitianLattice`,
  `NumberTheory.HermitianLattices.matrixUnitaryAut`,
  `NumberTheory.HermitianLattices.integralUnitaryAut`,
  `NumberTheory.HermitianLattices.IsIsometricHermitianLattice`,
  `NumberTheory.HermitianLattices.concreteGenusMass`:
  positive-definite integral Hermitian lattices, integral unitary automorphism subgroups of
  `GL_n(R)`, integral lattice isometry, and rational genus mass `∑_{L ∈ G} |Aut(L)|⁻¹ ∈ ℚ`.
* `NumberTheory.HermitianLattices.exists_pos_rayleigh_lower_bound`,
  `NumberTheory.HermitianLattices.finite_integralUnitaryAut`,
  `NumberTheory.HermitianLattices.card_integralUnitaryAut_pos`,
  `NumberTheory.HermitianLattices.concreteGenusMass_pos`:
  spectral Rayleigh lower bound for `Matrix.PosDef` over `ℂ`, unconditional finiteness of
  `integralUnitaryAut L`, strict positivity of `Nat.card (integralUnitaryAut L)`, and strict
  positivity of `concreteGenusMass G` for any nonempty finite genus set `G`.
* `NumberTheory.HermitianLattices.stdHermitianLattice`,
  `NumberTheory.HermitianLattices.stdEisensteinLattice`,
  `NumberTheory.HermitianLattices.monomialUnitaryMatrix`,
  `NumberTheory.HermitianLattices.monomialUnitaryAutEquiv`,
  `NumberTheory.HermitianLattices.stdEisensteinAutEquiv`,
  `NumberTheory.HermitianLattices.card_integralUnitaryAut_stdEisensteinLattice`,
  `NumberTheory.HermitianLattices.concreteGenusMass_stdEisensteinLattice`:
  general monomial wreath-product equivalence and exact Eisenstein order `6^n * n!` and rational
  masses `1/6, 1/72, 1/1296` in ranks `1, 2, 3`.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

open Matrix Complex
open scoped ComplexConjugate ComplexOrder

/-! ### 1. Eisenstein Integers and Discrete Complex Star-Rings -/

/-- Positive integer factor bound: if `a * b = 1` with `0 ≤ a` and `0 ≤ b` in `ℤ`, then `a = 1`. -/
theorem int_eq_one_of_mul_eq_one {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : a * b = 1) : a = 1 := by
  have hb1 : 1 ≤ b := by
    by_contra hnb
    have hb0 : b = 0 := by omega
    rw [hb0, mul_zero] at hm
    omega
  nlinarith

/-- Elementary integer square dominance `a ≤ a²` and `-a ≤ a²` for all `a : ℤ`. -/
theorem int_abs_le_sq {a : ℤ} : a ≤ a ^ 2 ∧ -a ≤ a ^ 2 := by
  have hcases : a ≤ -1 ∨ a = 0 ∨ 1 ≤ a := by omega
  rcases hcases with ha | rfl | ha
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by nlinarith, by nlinarith⟩

/-- Finiteness criterion via an injective integer coordinate map into `[-K, K] × [-K, K]`. -/
theorem finite_of_inj_into_int_box {α : Type*} {S : Set α} (K : ℤ)
    (coords : α → ℤ × ℤ) (hcoords_inj : Function.Injective coords)
    (hmem : ∀ x ∈ S, -K ≤ (coords x).1 ∧ (coords x).1 ≤ K ∧
      -K ≤ (coords x).2 ∧ (coords x).2 ≤ K) : S.Finite := by
  let box : Set (ℤ × ℤ) := Set.Icc (-K) K ×ˢ Set.Icc (-K) K
  have hbox : box.Finite := (Set.finite_Icc (-K) K).prod (Set.finite_Icc (-K) K)
  refine Set.Finite.of_finite_image (Set.Finite.subset hbox ?_) hcoords_inj.injOn
  rintro _ ⟨x, hx, rfl⟩
  rcases hmem x hx with ⟨h1, h2, h3, h4⟩
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- Concrete ring of Eisenstein integers `ℤ[ω]`, represented by integer coordinate pairs
`(re, im)` corresponding to `re + im * ω` where `ω² + ω + 1 = 0`
(`\label{def:hl-eisenstein-int}`). -/
@[ext]
structure EisensteinInt where
  /-- Rational integer coordinate along `1`. -/
  re : ℤ
  /-- Rational integer coordinate along the primitive cube root `ω`. -/
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

/-- The primitive cube root of unity `ω = ⟨0, 1⟩` in `EisensteinInt`
(`\label{def:hl-eisenstein-int}`). -/
def omega : EisensteinInt := ⟨0, 1⟩

instance instZero : Zero EisensteinInt := ⟨⟨0, 0⟩⟩

instance instOne : One EisensteinInt := ⟨⟨1, 0⟩⟩

instance instAdd : Add EisensteinInt := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩

instance instNeg : Neg EisensteinInt := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

instance instSub : Sub EisensteinInt := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

instance instMul : Mul EisensteinInt :=
  ⟨fun z w ↦ ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩⟩

instance instNatCast : NatCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

instance instIntCast : IntCast EisensteinInt := ⟨fun k ↦ ⟨k, 0⟩⟩

@[simp] theorem omega_re : omega.re = 0 := rfl

@[simp] theorem omega_im : omega.im = 1 := rfl

@[simp] theorem zero_re : (0 : EisensteinInt).re = 0 := rfl

@[simp] theorem zero_im : (0 : EisensteinInt).im = 0 := rfl

@[simp] theorem one_re : (1 : EisensteinInt).re = 1 := rfl

@[simp] theorem one_im : (1 : EisensteinInt).im = 0 := rfl

@[simp] theorem add_re (z w : EisensteinInt) : (z + w).re = z.re + w.re := rfl

@[simp] theorem add_im (z w : EisensteinInt) : (z + w).im = z.im + w.im := rfl

@[simp] theorem neg_re (z : EisensteinInt) : (-z).re = -z.re := rfl

@[simp] theorem neg_im (z : EisensteinInt) : (-z).im = -z.im := rfl

@[simp] theorem sub_re (z w : EisensteinInt) : (z - w).re = z.re - w.re := rfl

@[simp] theorem sub_im (z w : EisensteinInt) : (z - w).im = z.im - w.im := rfl

@[simp] theorem mul_re (z w : EisensteinInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl

@[simp] theorem mul_im (z w : EisensteinInt) :
    (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl

@[simp] theorem natCast_re (n : ℕ) : (n : EisensteinInt).re = n := rfl

@[simp] theorem natCast_im (n : ℕ) : (n : EisensteinInt).im = 0 := rfl

@[simp] theorem intCast_re (k : ℤ) : (k : EisensteinInt).re = k := rfl

@[simp] theorem intCast_im (k : ℤ) : (k : EisensteinInt).im = 0 := rfl

instance instCommRing : CommRing EisensteinInt where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  natCast := Nat.cast
  intCast := Int.cast
  add_assoc a b c := EisensteinInt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := EisensteinInt.ext (zero_add _) (zero_add _)
  add_zero a := EisensteinInt.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  add_comm a b := EisensteinInt.ext (add_comm _ _) (add_comm _ _)
  left_distrib a b c := EisensteinInt.ext
    (by simp only [mul_re, add_re, add_im]
        ring)
    (by simp only [mul_im, add_re, add_im]
        ring)
  right_distrib a b c := EisensteinInt.ext
    (by simp only [mul_re, add_re, add_im]
        ring)
    (by simp only [mul_im, add_re, add_im]
        ring)
  zero_mul a := EisensteinInt.ext (by simp) (by simp)
  mul_zero a := EisensteinInt.ext (by simp) (by simp)
  mul_assoc a b c := EisensteinInt.ext
    (by simp only [mul_re, mul_im]
        ring)
    (by simp only [mul_re, mul_im]
        ring)
  one_mul a := EisensteinInt.ext (by simp) (by simp)
  mul_one a := EisensteinInt.ext (by simp) (by simp)
  natCast_zero := EisensteinInt.ext rfl rfl
  natCast_succ n := EisensteinInt.ext (by simp) (by simp)
  npow := npowRec
  zsmul := zsmulRec
  neg_add_cancel a := EisensteinInt.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := EisensteinInt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  intCast_ofNat _ := EisensteinInt.ext rfl rfl
  intCast_negSucc _ := EisensteinInt.ext rfl rfl
  mul_comm a b := EisensteinInt.ext
    (by simp only [mul_re]
        ring)
    (by simp only [mul_im]
        ring)

instance instNontrivial : Nontrivial EisensteinInt :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg re h)⟩⟩

instance instCharZero : CharZero EisensteinInt where
  cast_injective m n h := by
    have hre : ((m : EisensteinInt).re : ℤ) = (n : EisensteinInt).re := congrArg re h
    exact Int.ofNat.inj hre

/-- Galois conjugation on `EisensteinInt`, mapping `a + b ω` to `(a - b) - b ω`
(`\label{def:hl-eisenstein-int}`). -/
instance instStar : Star EisensteinInt where
  star z := ⟨z.re - z.im, -z.im⟩

@[simp] theorem star_re (z : EisensteinInt) : (star z).re = z.re - z.im := rfl

@[simp] theorem star_im (z : EisensteinInt) : (star z).im = -z.im := rfl

instance instStarRing : StarRing EisensteinInt where
  star_involutive z := EisensteinInt.ext (by simp) (by simp)
  star_mul z w := EisensteinInt.ext
    (by simp only [star_re, mul_re, mul_im, star_im]
        ring)
    (by simp only [star_im, mul_im, star_re]
        ring)
  star_add z w := EisensteinInt.ext
    (by simp only [star_re, add_re, add_im]
        ring)
    (by simp only [star_im, add_im]
        ring)

/-- Algebraic norm `N(a + b ω) = a² - a b + b²` on `EisensteinInt`
(`\label{def:hl-eisenstein-int}`). -/
def eisensteinNorm (z : EisensteinInt) : ℤ :=
  z.re ^ 2 - z.re * z.im + z.im ^ 2

@[simp] theorem eisensteinNorm_zero : eisensteinNorm 0 = 0 := rfl

@[simp] theorem eisensteinNorm_one : eisensteinNorm 1 = 1 := rfl

/-- Cyclotomic relation `ω² + ω + 1 = 0` in `EisensteinInt`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 :=
  EisensteinInt.ext (by simp [sq]) (by simp [sq])

/-- Cube relation `ω³ = 1` in `EisensteinInt` (`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem omega_pow_three : omega ^ 3 = 1 :=
  EisensteinInt.ext (by simp [pow_succ]) (by simp [pow_succ])

/-- Completing the square for the Eisenstein norm: `4 N(a + b ω) = (2a - b)² + 3b²`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem four_mul_eisensteinNorm (z : EisensteinInt) :
    4 * eisensteinNorm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  unfold eisensteinNorm
  ring

/-- Nonnegativity of `eisensteinNorm` (`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem eisensteinNorm_nonneg (z : EisensteinInt) : 0 ≤ eisensteinNorm z := by
  have h := four_mul_eisensteinNorm z
  have h1 : 0 ≤ (2 * z.re - z.im) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 3 * z.im ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  omega

/-- Definite vanishing `eisensteinNorm z = 0 ↔ z = 0`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
@[simp]
theorem eisensteinNorm_eq_zero_iff (z : EisensteinInt) : eisensteinNorm z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h4 := four_mul_eisensteinNorm z
    rw [hz, mul_zero] at h4
    have h1 : 0 ≤ (2 * z.re - z.im) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ z.im ^ 2 := sq_nonneg _
    have him : z.im = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hlin : 2 * z.re - z.im = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hre : z.re = 0 := by omega
    exact EisensteinInt.ext hre him
  · rintro rfl
    rfl

/-- Multiplicativity of `eisensteinNorm` (`\label{prop:hl-eisenstein-units-fibers}`). -/
@[simp]
theorem eisensteinNorm_mul (z w : EisensteinInt) :
    eisensteinNorm (z * w) = eisensteinNorm z * eisensteinNorm w := by
  unfold eisensteinNorm
  simp only [mul_re, mul_im]
  ring

/-- Conjugation-invariance of `eisensteinNorm`. -/
@[simp]
theorem eisensteinNorm_star (z : EisensteinInt) :
    eisensteinNorm (star z) = eisensteinNorm z := by
  unfold eisensteinNorm
  simp only [star_re, star_im]
  ring

/-- Product `z * star z` equals `(eisensteinNorm z : EisensteinInt)`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem mul_star_eq_eisensteinNorm (z : EisensteinInt) :
    z * star z = (eisensteinNorm z : EisensteinInt) :=
  EisensteinInt.ext
    (by simp only [mul_re, star_re, star_im, intCast_re, eisensteinNorm]
        ring)
    (by simp only [mul_im, star_re, star_im, intCast_im]
        ring)

/-- Product `star z * z` equals `(eisensteinNorm z : EisensteinInt)`. -/
theorem star_mul_eq_eisensteinNorm (z : EisensteinInt) :
    star z * z = (eisensteinNorm z : EisensteinInt) := by
  rw [mul_comm, mul_star_eq_eisensteinNorm]

instance instNoZeroDivisors : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {z w} h := by
    have hn : eisensteinNorm (z * w) = 0 := by rw [h, eisensteinNorm_zero]
    rw [eisensteinNorm_mul, mul_eq_zero] at hn
    exact hn.imp (eisensteinNorm_eq_zero_iff z).mp (eisensteinNorm_eq_zero_iff w).mp

instance instIsDomain : IsDomain EisensteinInt :=
  NoZeroDivisors.to_isDomain EisensteinInt

/-- An Eisenstein integer is a unit if and only if its norm equals `1`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem isUnit_iff_eisensteinNorm_eq_one (z : EisensteinInt) :
    IsUnit z ↔ eisensteinNorm z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hm : eisensteinNorm (u.val * u.inv) = 1 := by rw [u.val_inv, eisensteinNorm_one]
    rw [eisensteinNorm_mul] at hm
    exact int_eq_one_of_mul_eq_one (eisensteinNorm_nonneg u.val) (eisensteinNorm_nonneg u.inv) hm
  · intro hz
    refine IsUnit.of_mul_eq_one (star z) ?_
    rw [mul_star_eq_eisensteinNorm, hz, Int.cast_one]

private lemma mem_six_coords_of_eisensteinNorm_eq_one {z : EisensteinInt}
    (hz : eisensteinNorm z = 1) :
    z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, 1⟩ ∨ z = ⟨-1, -1⟩ := by
  have h4 := four_mul_eisensteinNorm z
  rw [hz, mul_one] at h4
  have hsq1 : 0 ≤ (2 * z.re - z.im) ^ 2 := sq_nonneg _
  have him_sq : z.im ^ 2 ≤ 1 := by nlinarith
  have him_bounds : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have him_cases : z.im = 0 ∨ z.im = 1 ∨ z.im = -1 := by omega
  rcases him_cases with him0 | him1 | him_neg1
  · rw [him0] at h4
    rcases sq_eq_one_iff.mp (show z.re ^ 2 = 1 by nlinarith) with hre1 | hre_neg1
    · exact Or.inl (EisensteinInt.ext hre1 him0)
    · exact Or.inr (Or.inl (EisensteinInt.ext hre_neg1 him0))
  · rw [him1] at h4
    rcases sq_eq_one_iff.mp (show (2 * z.re - 1) ^ 2 = 1 by nlinarith) with h1 | h2
    · have hre1 : z.re = 1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (EisensteinInt.ext hre1 him1)))))
    · have hre0 : z.re = 0 := by omega
      exact Or.inr (Or.inr (Or.inl (EisensteinInt.ext hre0 him1)))
  · rw [him_neg1] at h4
    rcases sq_eq_one_iff.mp (show (2 * z.re + 1) ^ 2 = 1 by nlinarith) with h1 | h2
    · have hre0 : z.re = 0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl (EisensteinInt.ext hre0 him_neg1))))
    · have hre_neg1 : z.re = -1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (EisensteinInt.ext hre_neg1 him_neg1)))))

/-- Explicit enumeration of the six units `{±1, ±ω, ±(1 + ω)}` of `EisensteinInt`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
def unitOfFin6 : Fin 6 → EisensteinIntˣ
  | 0 => ⟨⟨1, 0⟩, ⟨1, 0⟩, by decide, by decide⟩
  | 1 => ⟨⟨-1, 0⟩, ⟨-1, 0⟩, by decide, by decide⟩
  | 2 => ⟨⟨0, 1⟩, ⟨-1, -1⟩, by decide, by decide⟩
  | 3 => ⟨⟨0, -1⟩, ⟨1, 1⟩, by decide, by decide⟩
  | 4 => ⟨⟨1, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  | 5 => ⟨⟨-1, -1⟩, ⟨0, 1⟩, by decide, by decide⟩

/-- Bijection between `EisensteinIntˣ` and `Fin 6` (`\label{prop:hl-eisenstein-units-fibers}`). -/
def unitsEquivFin6 : EisensteinIntˣ ≃ Fin 6 where
  toFun u :=
    if u.1 = ⟨1, 0⟩ then 0
    else if u.1 = ⟨-1, 0⟩ then 1
    else if u.1 = ⟨0, 1⟩ then 2
    else if u.1 = ⟨0, -1⟩ then 3
    else if u.1 = ⟨1, 1⟩ then 4
    else 5
  invFun := unitOfFin6
  left_inv u := by
    have hn : eisensteinNorm u.1 = 1 := (isUnit_iff_eisensteinNorm_eq_one u.1).mp u.isUnit
    rcases mem_six_coords_of_eisensteinNorm_eq_one hn with h0 | h1 | h2 | h3 | h4 | h5
    · exact Units.ext (by simp [h0, unitOfFin6])
    · exact Units.ext (by simp [h1, unitOfFin6])
    · exact Units.ext (by simp [h2, unitOfFin6])
    · exact Units.ext (by simp [h3, unitOfFin6])
    · exact Units.ext (by simp [h4, unitOfFin6])
    · exact Units.ext (by simp [h5, unitOfFin6])
  right_inv k := by
    fin_cases k
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- Complex primitive cube root `ω_ℂ = -1/2 + (√3/2) i`
(`\label{def:hl-eisenstein-int}`). -/
noncomputable def omegaComplex : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩

@[simp] theorem omegaComplex_re : omegaComplex.re = -(1 / 2) := rfl

@[simp] theorem omegaComplex_im : omegaComplex.im = Real.sqrt 3 / 2 := rfl

private lemma omegaComplex_sq : omegaComplex * omegaComplex = -1 - omegaComplex := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine Complex.ext ?_ ?_
  · simp only [Complex.mul_re, omegaComplex_re, omegaComplex_im, Complex.sub_re,
      Complex.neg_re, Complex.one_re]
    nlinarith [hsq3]
  · simp only [Complex.mul_im, omegaComplex_re, omegaComplex_im, Complex.sub_im,
      Complex.neg_im, Complex.one_im]
    ring

/-- Canonical ring embedding `EisensteinInt →+* ℂ` sending `a + b ω` to `a + b ω_ℂ`
(`\label{def:hl-eisenstein-int}`). -/
noncomputable def toComplex : EisensteinInt →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * omegaComplex
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by
    simp only [add_re, add_im, Int.cast_add]
    ring
  map_mul' z w := by
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_add, Int.cast_mul]
    calc
      ((z.re : ℂ) * w.re - z.im * w.im) + (z.re * w.im + z.im * w.re - z.im * w.im) * omegaComplex
        = (z.re : ℂ) * w.re + (z.re * w.im + z.im * w.re) * omegaComplex +
            z.im * w.im * (-1 - omegaComplex) := by ring
      _ = (z.re : ℂ) * w.re + (z.re * w.im + z.im * w.re) * omegaComplex +
            z.im * w.im * (omegaComplex * omegaComplex) := by rw [omegaComplex_sq]
      _ = ((z.re : ℂ) + z.im * omegaComplex) * (w.re + w.im * omegaComplex) := by ring

@[scoped simp]
theorem toComplex_re (z : EisensteinInt) :
    (toComplex z).re = (z.re : ℝ) - (z.im : ℝ) / 2 := by
  simp only [toComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.add_re,
    Complex.intCast_re, Complex.mul_re, Complex.intCast_im, omegaComplex_re, zero_mul, sub_zero]
  ring

@[scoped simp]
theorem toComplex_im (z : EisensteinInt) :
    (toComplex z).im = (z.im : ℝ) * (Real.sqrt 3 / 2) := by
  simp only [toComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.add_im,
    Complex.intCast_im, Complex.mul_im, Complex.intCast_re, omegaComplex_im, zero_mul, add_zero,
    zero_add]

/-- Star-compatibility of `EisensteinInt.toComplex`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
@[scoped simp]
theorem toComplex_star (z : EisensteinInt) :
    toComplex (star z) = star (toComplex z) := by
  refine Complex.ext ?_ ?_
  · simp only [toComplex_re, star_re, star_im, Int.cast_sub, Int.cast_neg, RCLike.star_def,
      Complex.conj_re]
    ring
  · simp only [toComplex_im, star_im, Int.cast_neg, RCLike.star_def, Complex.conj_im]
    ring

/-- Injectivity of `EisensteinInt.toComplex` (`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem toComplex_injective : Function.Injective toComplex := by
  intro z w h
  have him_eq : (toComplex z).im = (toComplex w).im := congrArg Complex.im h
  simp only [toComplex_im] at him_eq
  have hs3 : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have him : z.im = w.im := Int.cast_injective (mul_right_cancel₀ hs3 him_eq)
  have hre_eq : (toComplex z).re = (toComplex w).re := congrArg Complex.re h
  simp only [toComplex_re, him] at hre_eq
  have hre_R : (z.re : ℝ) = (w.re : ℝ) := by linarith
  exact EisensteinInt.ext (Int.cast_injective hre_R) him

/-- Squared complex norm of `EisensteinInt.toComplex z` equals `(eisensteinNorm z : ℝ)`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
@[scoped simp]
theorem norm_sq_toComplex (z : EisensteinInt) :
    ‖toComplex z‖ ^ 2 = (eisensteinNorm z : ℝ) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toComplex_re, toComplex_im,
    eisensteinNorm]
  push_cast
  nlinarith [hsq3]

/-- Finiteness of bounded-norm fibers `{z : EisensteinInt | ‖toComplex z‖ ^ 2 ≤ B}`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem finite_norm_sq_le (B : ℝ) : Set.Finite {z : EisensteinInt | ‖toComplex z‖ ^ 2 ≤ B} := by
  rcases lt_or_ge B 0 with hB | hB
  · refine Set.Finite.subset Set.finite_empty fun z hz ↦ ?_
    change ‖toComplex z‖ ^ 2 ≤ B at hz
    linarith [sq_nonneg ‖toComplex z‖]
  · let K : ℤ := (Nat.ceil (4 * B) : ℤ)
    have hBK : 4 * B ≤ (K : ℝ) := by exact_mod_cast Nat.le_ceil (4 * B)
    refine finite_of_inj_into_int_box K (fun z ↦ (z.re, z.im))
      (fun z w hzw ↦ EisensteinInt.ext (Prod.mk.inj hzw).1 (Prod.mk.inj hzw).2) fun z hz ↦ ?_
    change ‖toComplex z‖ ^ 2 ≤ B at hz
    rw [norm_sq_toComplex] at hz
    have h4R : ((4 * eisensteinNorm z : ℤ) : ℝ) ≤ (K : ℝ) := by
      push_cast
      linarith
    have h4Z : 4 * eisensteinNorm z ≤ K := Int.cast_le.mp h4R
    rw [four_mul_eisensteinNorm] at h4Z
    have hsq1 : (2 * z.re - z.im) ^ 2 ≤ K := by nlinarith [sq_nonneg z.im]
    have hsq2 : z.im ^ 2 ≤ K := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have hb_im := int_abs_le_sq (a := z.im)
    have hb_lin := int_abs_le_sq (a := 2 * z.re - z.im)
    dsimp
    exact ⟨by omega, by omega, by omega, by omega⟩

end EisensteinInt

/-- Order of the unit group of `EisensteinInt` is `6`
(`\label{prop:hl-eisenstein-units-fibers}`). -/
theorem card_eisensteinInt_units : Nat.card EisensteinIntˣ = 6 := by
  rw [Nat.card_congr EisensteinInt.unitsEquivFin6, Nat.card_fin]

/-- Commutative star-ring equipped with an injective star-preserving ring homomorphism into `ℂ`
whose bounded-norm fibers `{r : R | ‖toComplex r‖ ^ 2 ≤ B}` are finite for every real bound `B`
(`\label{def:hl-eisenstein-int}`). -/
class DiscreteComplexStarRing (R : Type*) [CommRing R] [StarRing R] where
  /-- Star-preserving ring embedding of `R` into `ℂ`. -/
  toComplex : R →+* ℂ
  /-- Compatibility of `toComplex` with `star`. -/
  map_star' : ∀ r : R, toComplex (star r) = star (toComplex r)
  /-- Injectivity of `toComplex`. -/
  injective' : Function.Injective toComplex
  /-- Finiteness of bounded-norm fibers in `R`. -/
  finite_norm_sq_le' : ∀ B : ℝ, Set.Finite {r : R | ‖toComplex r‖ ^ 2 ≤ B}

namespace DiscreteComplexStarRing

@[scoped simp]
theorem map_star {R : Type*} [CommRing R] [StarRing R] [DiscreteComplexStarRing R] (r : R) :
    toComplex (star r) = star (toComplex r) :=
  map_star' r

theorem toComplex_injective {R : Type*} [CommRing R] [StarRing R] [DiscreteComplexStarRing R] :
    Function.Injective (toComplex (R := R)) :=
  injective'

theorem finite_norm_sq_le {R : Type*} [CommRing R] [StarRing R] [DiscreteComplexStarRing R]
    (B : ℝ) : Set.Finite {r : R | ‖toComplex r‖ ^ 2 ≤ B} :=
  finite_norm_sq_le' B

/-- Matrix conjugation commutes with entrywise mapping under `DiscreteComplexStarRing.toComplex`. -/
theorem map_conjTranspose {R : Type*} [CommRing R] [StarRing R] [DiscreteComplexStarRing R]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    Mᴴ.map toComplex = (M.map toComplex)ᴴ := by
  ext i j
  simp [conjTranspose_apply]

end DiscreteComplexStarRing

open scoped EisensteinInt DiscreteComplexStarRing

noncomputable instance instDiscreteComplexStarRingEisensteinInt :
    DiscreteComplexStarRing EisensteinInt where
  toComplex := EisensteinInt.toComplex
  map_star' := EisensteinInt.toComplex_star
  injective' := EisensteinInt.toComplex_injective
  finite_norm_sq_le' := EisensteinInt.finite_norm_sq_le

/-! ### 2. Integral Hermitian Lattices, Unitary Automorphisms, Finiteness, and Genus Mass -/

/-- A positive-definite integral Hermitian lattice of rank `n` over an embedded discrete
star-ring `R`, represented by its Gram matrix `gram : Matrix (Fin n) (Fin n) R` whose complex
image is Hermitian positive-definite (`\label{def:hl-integral-hermitian-lattice}`). -/
@[ext]
structure IntegralHermitianLattice (R : Type*) [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] (n : ℕ) where
  /-- Integral Gram matrix of the Hermitian lattice in an `R`-basis. -/
  gram : Matrix (Fin n) (Fin n) R
  /-- Positive-definiteness of the complexified Gram matrix. -/
  posDef_complex : Matrix.PosDef (gram.map DiscreteComplexStarRing.toComplex)

namespace IntegralHermitianLattice

/-- The integral Gram matrix of an `IntegralHermitianLattice` is Hermitian over `R`. -/
theorem isHermitian_gram {R : Type*} [CommRing R] [StarRing R] [DiscreteComplexStarRing R]
    {n : ℕ} (L : IntegralHermitianLattice R n) : L.gram.IsHermitian := by
  refine Matrix.ext fun i j ↦ DiscreteComplexStarRing.toComplex_injective ?_
  have hC := congrFun (congrFun L.posDef_complex.isHermitian i) j
  simpa [← DiscreteComplexStarRing.map_conjTranspose] using hC

end IntegralHermitianLattice

/-- Subgroup of `GL_n(R)` preserving an `R`-valued matrix `H` under conjugate transposition
`g.1ᴴ * H * g.1 = H` (`\label{def:hl-integral-hermitian-lattice}`). -/
def matrixUnitaryAut {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) : Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin n) R | g.1ᴴ * H * g.1 = H}
  one_mem' := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change (g₁.1 * g₂.1)ᴴ * H * (g₁.1 * g₂.1) = H
    calc
      (g₁.1 * g₂.1)ᴴ * H * (g₁.1 * g₂.1)
        = g₂.1ᴴ * (g₁.1ᴴ * H * g₁.1) * g₂.1 := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = g₂.1ᴴ * H * g₂.1 := by rw [hg₁]
      _ = H := hg₂
  inv_mem' {g} hg := by
    change (g⁻¹).1ᴴ * H * (g⁻¹).1 = H
    have hmul_right : g.1 * (g⁻¹).1 = 1 := g.val_inv
    have hmul_left : (g⁻¹).1ᴴ * g.1ᴴ = 1 := by
      rw [← conjTranspose_mul, hmul_right, conjTranspose_one]
    calc
      (g⁻¹).1ᴴ * H * (g⁻¹).1
        = (g⁻¹).1ᴴ * (g.1ᴴ * H * g.1) * (g⁻¹).1 :=
          congrArg (fun M ↦ (g⁻¹).1ᴴ * M * (g⁻¹).1) hg.symm
      _ = ((g⁻¹).1ᴴ * g.1ᴴ) * H * (g.1 * (g⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [hmul_left, hmul_right, Matrix.one_mul, Matrix.mul_one]

@[scoped simp]
theorem mem_matrixUnitaryAut_iff {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ matrixUnitaryAut H ↔ g.1ᴴ * H * g.1 = H :=
  Iff.rfl

/-- Concrete integral unitary automorphism group `{g ∈ GL_n(R) | gᴴ H g = H}` of a
positive-definite `IntegralHermitianLattice` (`\label{def:hl-integral-hermitian-lattice}`). -/
def integralUnitaryAut {R : Type*} [CommRing R] [StarRing R] [DiscreteComplexStarRing R]
    {n : ℕ} (L : IntegralHermitianLattice R n) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  matrixUnitaryAut L.gram

@[scoped simp]
theorem mem_integralUnitaryAut_iff {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} {L : IntegralHermitianLattice R n}
    {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ integralUnitaryAut L ↔ g.1ᴴ * L.gram * g.1 = L.gram :=
  Iff.rfl

/-- Integral isometry between two `IntegralHermitianLattice`s of rank `n` over `R`
(`\label{def:hl-integral-hermitian-lattice}`). -/
def IsIsometricHermitianLattice {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} (L₁ L₂ : IntegralHermitianLattice R n) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup (Fin n) R, g.1ᴴ * L₁.gram * g.1 = L₂.gram

theorem IsIsometricHermitianLattice.refl {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} (L : IntegralHermitianLattice R n) :
    IsIsometricHermitianLattice L L :=
  ⟨1, by simp⟩

theorem IsIsometricHermitianLattice.symm {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} {L₁ L₂ : IntegralHermitianLattice R n}
    (h : IsIsometricHermitianLattice L₁ L₂) : IsIsometricHermitianLattice L₂ L₁ := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  have hmul_right : g.1 * (g⁻¹).1 = 1 := g.val_inv
  have hmul_left : (g⁻¹).1ᴴ * g.1ᴴ = 1 := by
    rw [← conjTranspose_mul, hmul_right, conjTranspose_one]
  calc
    (g⁻¹).1ᴴ * L₂.gram * (g⁻¹).1
      = (g⁻¹).1ᴴ * (g.1ᴴ * L₁.gram * g.1) * (g⁻¹).1 :=
        congrArg (fun M ↦ (g⁻¹).1ᴴ * M * (g⁻¹).1) hg.symm
    _ = ((g⁻¹).1ᴴ * g.1ᴴ) * L₁.gram * (g.1 * (g⁻¹).1) := by simp only [Matrix.mul_assoc]
    _ = L₁.gram := by rw [hmul_left, hmul_right, Matrix.one_mul, Matrix.mul_one]

theorem IsIsometricHermitianLattice.trans {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} {L₁ L₂ L₃ : IntegralHermitianLattice R n}
    (h₁₂ : IsIsometricHermitianLattice L₁ L₂) (h₂₃ : IsIsometricHermitianLattice L₂ L₃) :
    IsIsometricHermitianLattice L₁ L₃ := by
  rcases h₁₂ with ⟨g₁, hg₁⟩
  rcases h₂₃ with ⟨g₂, hg₂⟩
  refine ⟨g₁ * g₂, ?_⟩
  change (g₁.1 * g₂.1)ᴴ * L₁.gram * (g₁.1 * g₂.1) = L₃.gram
  calc
    (g₁.1 * g₂.1)ᴴ * L₁.gram * (g₁.1 * g₂.1)
      = g₂.1ᴴ * (g₁.1ᴴ * L₁.gram * g₁.1) * g₂.1 := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = g₂.1ᴴ * L₂.gram * g₂.1 := by rw [hg₁]
    _ = L₃.gram := hg₂

/-- Basis-change congruence of an `IntegralHermitianLattice` along `g ∈ GL_n(R)` with Gram matrix
`g.1ᴴ * L.gram * g.1` (`\label{def:hl-integral-hermitian-lattice}`). -/
def IntegralHermitianLattice.congr {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} (L : IntegralHermitianLattice R n)
    (g : Matrix.GeneralLinearGroup (Fin n) R) : IntegralHermitianLattice R n where
  gram := g.1ᴴ * L.gram * g.1
  posDef_complex := by
    let f := DiscreteComplexStarRing.toComplex (R := R)
    let U : Matrix (Fin n) (Fin n) ℂ := g.1.map f
    let V : Matrix (Fin n) (Fin n) ℂ := (g⁻¹).1.map f
    have hmap_one : (1 : Matrix (Fin n) (Fin n) R).map f = 1 := by
      ext i j
      simp [Matrix.one_apply]
    have hUV : U * V = 1 := by
      dsimp [U, V]
      rw [← Matrix.map_mul, Units.mul_inv g, hmap_one]
    have hVU : V * U = 1 := by
      dsimp [U, V]
      rw [← Matrix.map_mul, Units.inv_mul g, hmap_one]
    have hU : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
    have hgram :
        (g.1ᴴ * L.gram * g.1).map f =
          star U * L.gram.map DiscreteComplexStarRing.toComplex * U := by
      dsimp [U, f]
      rw [Matrix.map_mul, Matrix.map_mul, DiscreteComplexStarRing.map_conjTranspose,
        Matrix.star_eq_conjTranspose]
    rw [hgram]
    exact hU.posDef_star_left_conjugate_iff.mpr L.posDef_complex

/-- Every `IntegralHermitianLattice` `L` is integrally isometric to its basis-change congruence
`L.congr g` (`\label{def:hl-integral-hermitian-lattice}`). -/
theorem isIsometric_congr {R : Type*} [CommRing R] [StarRing R] [DiscreteComplexStarRing R]
    {n : ℕ} (L : IntegralHermitianLattice R n) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    IsIsometricHermitianLattice L (L.congr g) :=
  ⟨g, rfl⟩

/-- Concrete Siegel–Minkowski–Braun rational arithmetic mass of a finite set of genus
representatives `G : Finset (IntegralHermitianLattice R n)`
(`\label{def:hl-integral-hermitian-lattice}`). -/
noncomputable def concreteGenusMass {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} (G : Finset (IntegralHermitianLattice R n)) : ℚ :=
  ∑ L ∈ G, (Nat.card (integralUnitaryAut L) : ℚ)⁻¹

@[simp]
theorem concreteGenusMass_singleton {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} (L : IntegralHermitianLattice R n) :
    concreteGenusMass {L} = (Nat.card (integralUnitaryAut L) : ℚ)⁻¹ := by
  simp [concreteGenusMass]

theorem concreteGenusMass_pair {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} [DecidableEq (IntegralHermitianLattice R n)]
    {L₁ L₂ : IntegralHermitianLattice R n} (hne : L₁ ≠ L₂) :
    concreteGenusMass {L₁, L₂} =
      (Nat.card (integralUnitaryAut L₁) : ℚ)⁻¹ +
        (Nat.card (integralUnitaryAut L₂) : ℚ)⁻¹ := by
  simp [concreteGenusMass, Finset.sum_pair hne]

/-- Spectral Rayleigh quotient lower bound for a positive-definite complex Hermitian matrix `P`:
there exists `c > 0` with `c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (P *ᵥ v)).re` for every `v : Fin n → ℂ`
(`\label{lem:hl-posdef-spectral-coercivity}`). -/
theorem exists_pos_rayleigh_lower_bound {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ∀ v : Fin n → ℂ, c * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (P *ᵥ v)).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact Finset.univ_nonempty
    let hH := hP.isHermitian
    let U := hH.eigenvectorUnitary
    let c := Finset.univ.inf' hne hH.eigenvalues
    have hc_pos : 0 < c := Finset.lt_inf'_iff hne |>.mpr fun i _ ↦ hP.eigenvalues_pos i
    refine ⟨c, hc_pos, fun v ↦ ?_⟩
    let w : Fin n → ℂ := U.1ᴴ *ᵥ v
    have hU_mul : U.1 * U.1ᴴ = 1 := (Unitary.mem_iff.mp U.2).2
    have hw_norm : ∑ k : Fin n, ‖w k‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
      have hdot : star w ⬝ᵥ w = star v ⬝ᵥ v := by
        dsimp [w]
        rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul, hU_mul,
          vecMul_one]
      have hre : ∀ u : Fin n → ℂ, (star u ⬝ᵥ u).re = ∑ i : Fin n, ‖u i‖ ^ 2 := by
        intro u
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [← hre w, ← hre v, hdot]
    have hquad : (star v ⬝ᵥ (P *ᵥ v)).re = ∑ k : Fin n, hH.eigenvalues k * ‖w k‖ ^ 2 := by
      have hdot : star v ⬝ᵥ (P *ᵥ v) =
          star w ⬝ᵥ (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) := by
        conv_lhs => rw [hH.spectral_theorem]
        rw [Unitary.conjStarAlgAut_apply]
        change star v ⬝ᵥ ((U.1 * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.1ᴴ) *ᵥ v) = _
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        dsimp [w]
        rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
      rw [hdot]
      simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Pi.star_apply,
        RCLike.star_def, RCLike.ofReal_eq_complex_ofReal, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : conj (w k) * (↑(hH.eigenvalues k) * w k) =
          ↑(hH.eigenvalues k * ‖w k‖ ^ 2) := by
        calc
          conj (w k) * (↑(hH.eigenvalues k) * w k)
            = ↑(hH.eigenvalues k) * (w k * conj (w k)) := by ring
          _ = ↑(hH.eigenvalues k) * ↑(Complex.normSq (w k)) := by rw [Complex.mul_conj]
          _ = ↑(hH.eigenvalues k * ‖w k‖ ^ 2) := by
            rw [Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      rw [hterm, Complex.ofReal_re]
    rw [← hw_norm, hquad, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (sq_nonneg _)

/-- Every positive-definite `IntegralHermitianLattice` over a `DiscreteComplexStarRing` has a
finite integral unitary automorphism group (`\label{thm:hl-finite-unitary-aut-pos-mass}`). -/
theorem finite_integralUnitaryAut {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} (L : IntegralHermitianLattice R n) :
    Finite (integralUnitaryAut L) := by
  let ι : R →+* ℂ := DiscreteComplexStarRing.toComplex
  let P : Matrix (Fin n) (Fin n) ℂ := L.gram.map ι
  rcases exists_pos_rayleigh_lower_bound L.posDef_complex with ⟨c, hc_pos, hcoerc⟩
  have hentry_bound : ∀ (g : integralUnitaryAut L) (i j : Fin n),
      ‖ι (g.1.1 i j)‖ ^ 2 ≤ (P j j).re / c := by
    intro g i j
    let col_j : Fin n → ℂ := fun k ↦ ι (g.1.1 k j)
    have hmat_C : (g.1.1.map ι)ᴴ * P * (g.1.1.map ι) = P := by
      calc
        (g.1.1.map ι)ᴴ * P * (g.1.1.map ι)
          = (g.1.1ᴴ.map ι) * (L.gram.map ι) * (g.1.1.map ι) := by
            rw [DiscreteComplexStarRing.map_conjTranspose]
        _ = (g.1.1ᴴ * L.gram * g.1.1).map ι := by rw [← Matrix.map_mul, ← Matrix.map_mul]
        _ = P := by rw [g.2]
    have hdiag : (star col_j ⬝ᵥ (P *ᵥ col_j)).re = (P j j).re := by
      have hentry : ((g.1.1.map ι)ᴴ * P * (g.1.1.map ι)) j j = P j j :=
        congrFun (congrFun hmat_C j) j
      have hexpand : ((g.1.1.map ι)ᴴ * P * (g.1.1.map ι)) j j = star col_j ⬝ᵥ (P *ᵥ col_j) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, dotProduct, mulVec,
          Pi.star_apply, col_j, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [← hexpand, hentry]
    have hsingle : ‖col_j i‖ ^ 2 ≤ ∑ k : Fin n, ‖col_j k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖col_j k‖) (Finset.mem_univ i)
    have hmul : c * ‖col_j i‖ ^ 2 ≤ (P j j).re := by
      calc
        c * ‖col_j i‖ ^ 2 ≤ c * ∑ k : Fin n, ‖col_j k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsingle hc_pos.le
        _ ≤ (star col_j ⬝ᵥ (P *ᵥ col_j)).re := hcoerc col_j
        _ = (P j j).re := hdiag
    exact (le_div_iff₀' hc_pos).mpr hmul
  let Fiber : Fin n → Type _ := fun j ↦ {r : R // ‖ι r‖ ^ 2 ≤ (P j j).re / c}
  have hFiber_fin : ∀ j : Fin n, Finite (Fiber j) := fun j ↦
    (DiscreteComplexStarRing.finite_norm_sq_le ((P j j).re / c)).to_subtype
  let entryMap : integralUnitaryAut L → ∀ (_i j : Fin n), Fiber j :=
    fun g i j ↦ ⟨g.1.1 i j, hentry_bound g i j⟩
  have hinj : Function.Injective entryMap := by
    intro g₁ g₂ h
    exact Subtype.ext (Units.ext (Matrix.ext fun i j ↦
      congrArg Subtype.val (congrFun (congrFun h i) j)))
  exact Finite.of_injective entryMap hinj

theorem instFiniteIntegralUnitaryAut {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} (L : IntegralHermitianLattice R n) :
    Finite (integralUnitaryAut L) :=
  finite_integralUnitaryAut L

attribute [local instance] instFiniteIntegralUnitaryAut

/-- Strict positivity of `Nat.card (integralUnitaryAut L)` for every positive-definite
`IntegralHermitianLattice` (`\label{thm:hl-finite-unitary-aut-pos-mass}`). -/
theorem card_integralUnitaryAut_pos {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} (L : IntegralHermitianLattice R n) :
    0 < Nat.card (integralUnitaryAut L) :=
  Nat.card_pos

/-- Strict positivity of the rational genus mass `concreteGenusMass G` for any nonempty finite
set `G` of positive-definite integral Hermitian lattices
(`\label{thm:hl-finite-unitary-aut-pos-mass}`). -/
theorem concreteGenusMass_pos {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] {n : ℕ} {G : Finset (IntegralHermitianLattice R n)}
    (hG : G.Nonempty) : 0 < concreteGenusMass G := by
  refine Finset.sum_pos (fun L _ ↦ ?_) hG
  have hpos : (0 : ℚ) < (Nat.card (integralUnitaryAut L) : ℚ) := by
    exact_mod_cast card_integralUnitaryAut_pos L
  exact inv_pos.mpr hpos

/-! ### 3. Monomial Wreath-Product Automorphisms and Unimodular Eisenstein Masses -/

/-- Standard unimodular identity Hermitian lattice `I_n` of rank `n` over `R`
(`\label{thm:hl-eisenstein-wreath-mass}`). -/
def stdHermitianLattice (R : Type*) [CommRing R] [StarRing R] [DiscreteComplexStarRing R]
    (n : ℕ) : IntegralHermitianLattice R n where
  gram := 1
  posDef_complex := by
    have hmap : (1 : Matrix (Fin n) (Fin n) R).map DiscreteComplexStarRing.toComplex = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [hmap]
    exact Matrix.PosDef.one

/-- Standard unimodular Eisenstein Hermitian lattice `I_n` over `EisensteinInt`
(`\label{thm:hl-eisenstein-wreath-mass}`). -/
noncomputable abbrev stdEisensteinLattice (n : ℕ) : IntegralHermitianLattice EisensteinInt n :=
  stdHermitianLattice EisensteinInt n

/-- Monomial matrix attached to a tuple of units `u : Fin n → Rˣ` and a coordinate permutation
`σ : Equiv.Perm (Fin n)` (`\label{thm:hl-eisenstein-wreath-mass}`). -/
def monomialUnitaryMatrix {R : Type*} [CommRing R] {n : ℕ}
    (u : Fin n → Rˣ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = σ j then (u j : R) else 0

@[simp]
theorem monomialUnitaryMatrix_apply {R : Type*} [CommRing R] {n : ℕ}
    (u : Fin n → Rˣ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    monomialUnitaryMatrix u σ i j = if i = σ j then (u j : R) else 0 :=
  rfl

/-- General monomial wreath-product equivalence `(Fin n → Rˣ) × Perm (Fin n) ≃ Aut(I_n)` for any
characteristic-zero discrete complex star-ring `R` equipped with a positive integer norm
characterizing `0` and `Rˣ` (`\label{thm:hl-eisenstein-wreath-mass}`). -/
noncomputable def monomialUnitaryAutEquiv {R : Type*} [CommRing R] [StarRing R]
    [DiscreteComplexStarRing R] [CharZero R] (natNorm : R → ℕ)
    (hzero : ∀ r : R, natNorm r = 0 ↔ r = 0)
    (hone : ∀ r : R, natNorm r = 1 ↔ IsUnit r)
    (hmul : ∀ r : R, star r * r = (natNorm r : R)) (n : ℕ) :
    ((Fin n → Rˣ) × Equiv.Perm (Fin n)) ≃ integralUnitaryAut (stdHermitianLattice R n) := by
  classical
  have hunit_conj : ∀ u : Rˣ, star (u : R) * (u : R) = 1 := fun u ↦ by
    rw [hmul (u : R), (hone (u : R)).mpr u.isUnit, Nat.cast_one]
  have hconj_mul : ∀ (u : Fin n → Rˣ) (σ : Equiv.Perm (Fin n)),
      (monomialUnitaryMatrix u σ)ᴴ * monomialUnitaryMatrix u σ = 1 := by
    intro u σ
    refine Matrix.ext fun j₁ j₂ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, monomialUnitaryMatrix_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ j₁)]
    · simp only [↓reduceIte]
      by_cases hjj : j₁ = j₂
      · subst hjj
        simpa using hunit_conj (u j₁)
      · have hσ : σ j₁ ≠ σ j₂ := fun h ↦ hjj (σ.injective h)
        simp [hσ, hjj]
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact absurd (Finset.mem_univ (σ j₁)) hmem
  have hmul_conj : ∀ (u : Fin n → Rˣ) (σ : Equiv.Perm (Fin n)),
      monomialUnitaryMatrix u σ * (monomialUnitaryMatrix u σ)ᴴ = 1 := by
    intro u σ
    refine Matrix.ext fun i₁ i₂ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, monomialUnitaryMatrix_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i₁)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      by_cases hii : i₁ = i₂
      · subst hii
        simpa [mul_comm] using hunit_conj (u (σ.symm i₁))
      · have hsym : i₂ ≠ i₁ := Ne.symm hii
        simp [hii, hsym]
    · intro j _ hj
      have hij : i₁ ≠ σ j := fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])
      simp [hij]
    · intro hmem
      exact absurd (Finset.mem_univ (σ.symm i₁)) hmem
  have hcol_unique : ∀ (g : integralUnitaryAut (stdHermitianLattice R n)) (j : Fin n),
      ∃ i : Fin n, IsUnit (g.1.1 i j) ∧ ∀ k : Fin n, k ≠ i → g.1.1 k j = 0 := by
    intro g j
    have hg1 : g.1.1ᴴ * g.1.1 = 1 := by
      have hmem : g.1.1ᴴ * (1 : Matrix (Fin n) (Fin n) R) * g.1.1 = 1 := g.2
      simpa using hmem
    have hdiag : ∑ i : Fin n, star (g.1.1 i j) * g.1.1 i j = 1 := by
      have hjj := congrFun (congrFun hg1 j) j
      simpa [Matrix.mul_apply, conjTranspose_apply] using hjj
    have hnatR : ((∑ i : Fin n, natNorm (g.1.1 i j) : ℕ) : R) = ((1 : ℕ) : R) := by
      rw [Nat.cast_sum, Nat.cast_one, ← hdiag]
      exact Finset.sum_congr rfl fun i _ ↦ (hmul (g.1.1 i j)).symm
    have hnat : ∑ i : Fin n, natNorm (g.1.1 i j) = 1 := Nat.cast_injective hnatR
    let f : Fin n → ℕ := fun i ↦ natNorm (g.1.1 i j)
    change ∑ i : Fin n, f i = 1 at hnat
    have hex : ∃ i : Fin n, f i ≠ 0 := by
      by_contra hzero_all
      push Not at hzero_all
      have h0 : ∑ i : Fin n, f i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero_all i
      omega
    rcases hex with ⟨i, hfi⟩
    have hsplit : f i + ∑ k ∈ Finset.univ.erase i, f k = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hnat]
    have hfi1 : f i = 1 := by omega
    have hrest : ∑ k ∈ Finset.univ.erase i, f k = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hrest
    exact ⟨i, (hone _).mp hfi1, fun k hk ↦
      (hzero _).mp (hrest k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))⟩
  let colIdx : integralUnitaryAut (stdHermitianLattice R n) → Fin n → Fin n :=
    fun g j ↦ Classical.choose (hcol_unique g j)
  have hcolIdx_spec : ∀ (g : integralUnitaryAut (stdHermitianLattice R n)) (j : Fin n),
      IsUnit (g.1.1 (colIdx g j) j) ∧ ∀ k : Fin n, k ≠ colIdx g j → g.1.1 k j = 0 :=
    fun g j ↦ Classical.choose_spec (hcol_unique g j)
  have hcolIdx_inj : ∀ g : integralUnitaryAut (stdHermitianLattice R n),
      Function.Injective (colIdx g) := by
    intro g j₁ j₂ hcol
    by_contra hne
    have hg1 : g.1.1ᴴ * g.1.1 = 1 := by
      have hmem : g.1.1ᴴ * (1 : Matrix (Fin n) (Fin n) R) * g.1.1 = 1 := g.2
      simpa using hmem
    have hoff : ∑ i : Fin n, star (g.1.1 i j₁) * g.1.1 i j₂ = 0 := by
      have h12 := congrFun (congrFun hg1 j₁) j₂
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hne] using h12
    rw [Finset.sum_eq_single (colIdx g j₁)] at hoff
    · rw [hcol] at hoff
      have hu₁ : IsUnit (star (g.1.1 (colIdx g j₂) j₁)) := by
        rw [← hcol]
        exact (hcolIdx_spec g j₁).1.star
      exact (hu₁.mul (hcolIdx_spec g j₂).1).ne_zero hoff
    · intro k _ hk
      rw [(hcolIdx_spec g j₁).2 k hk, star_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (colIdx g j₁)) hmem
  let mkAut : (Fin n → Rˣ) → Equiv.Perm (Fin n) →
      integralUnitaryAut (stdHermitianLattice R n) := fun u σ ↦
    ⟨⟨monomialUnitaryMatrix u σ, (monomialUnitaryMatrix u σ)ᴴ,
        hmul_conj u σ, hconj_mul u σ⟩,
      by
        change (monomialUnitaryMatrix u σ)ᴴ * 1 * monomialUnitaryMatrix u σ = 1
        rw [Matrix.mul_one]
        exact hconj_mul u σ⟩
  refine
    { toFun := fun p ↦ mkAut p.1 p.2
      invFun := fun g ↦
        (fun j ↦ (hcolIdx_spec g j).1.unit,
          Equiv.ofBijective (colIdx g) (Finite.injective_iff_bijective.mp (hcolIdx_inj g)))
      left_inv := fun p ↦ ?_
      right_inv := fun g ↦ ?_ }
  · rcases p with ⟨u, σ⟩
    have hidx_eq : ∀ j : Fin n, colIdx (mkAut u σ) j = σ j := by
      intro j
      by_contra hne
      have hu : IsUnit (monomialUnitaryMatrix u σ (colIdx (mkAut u σ) j) j) :=
        (hcolIdx_spec (mkAut u σ) j).1
      simp only [monomialUnitaryMatrix_apply, hne, ↓reduceIte] at hu
      exact not_isUnit_zero hu
    refine Prod.ext (funext fun j ↦ Units.ext ?_) (Equiv.ext fun j ↦ ?_)
    · change ((hcolIdx_spec (mkAut u σ) j).1.unit : R) = (u j : R)
      rw [IsUnit.unit_spec]
      change monomialUnitaryMatrix u σ (colIdx (mkAut u σ) j) j = (u j : R)
      rw [hidx_eq j]
      simp [monomialUnitaryMatrix_apply]
    · exact hidx_eq j
  · refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    change monomialUnitaryMatrix (fun k ↦ (hcolIdx_spec g k).1.unit)
      (Equiv.ofBijective (colIdx g) (Finite.injective_iff_bijective.mp (hcolIdx_inj g))) i j =
      g.1.1 i j
    simp only [monomialUnitaryMatrix_apply, Equiv.ofBijective_apply]
    by_cases hi : i = colIdx g j
    · subst hi
      simp [IsUnit.unit_spec]
    · simp [hi, (hcolIdx_spec g j).2 i hi]

/-- Monomial wreath-product bijection `(Fin n → EisensteinIntˣ) × Perm (Fin n) ≃ Aut(I_n)` over
`EisensteinInt` (`\label{thm:hl-eisenstein-wreath-mass}`). -/
noncomputable def stdEisensteinAutEquiv (n : ℕ) :
    ((Fin n → EisensteinIntˣ) × Equiv.Perm (Fin n)) ≃
      integralUnitaryAut (stdEisensteinLattice n) :=
  monomialUnitaryAutEquiv
    (fun z ↦ (EisensteinInt.eisensteinNorm z).natAbs)
    (fun z ↦ by rw [Int.natAbs_eq_zero, EisensteinInt.eisensteinNorm_eq_zero_iff])
    (fun z ↦ by
      constructor
      · intro h
        rw [EisensteinInt.isUnit_iff_eisensteinNorm_eq_one]
        have habs : ((EisensteinInt.eisensteinNorm z).natAbs : ℤ) =
            EisensteinInt.eisensteinNorm z :=
          Int.natAbs_of_nonneg (EisensteinInt.eisensteinNorm_nonneg z)
        omega
      · intro h
        rw [(EisensteinInt.isUnit_iff_eisensteinNorm_eq_one z).mp h]
        rfl)
    (fun z ↦ by
      rw [EisensteinInt.star_mul_eq_eisensteinNorm]
      refine EisensteinInt.ext ?_ rfl
      simp only [EisensteinInt.intCast_re, EisensteinInt.natCast_re]
      exact (Int.natAbs_of_nonneg (EisensteinInt.eisensteinNorm_nonneg z)).symm)
    n

/-- Exact order `|Aut(I_n)| = 6^n * n!` of the integral unitary automorphism group of the
standard unimodular Eisenstein lattice for every rank `n : ℕ`
(`\label{thm:hl-eisenstein-wreath-mass}`). -/
theorem card_integralUnitaryAut_stdEisensteinLattice (n : ℕ) :
    Nat.card (integralUnitaryAut (stdEisensteinLattice n)) = 6 ^ n * n.factorial := by
  let _ : Fintype EisensteinIntˣ := Fintype.ofEquiv (Fin 6) EisensteinInt.unitsEquivFin6.symm
  have hcard_u : Fintype.card EisensteinIntˣ = 6 := by
    rw [← Nat.card_eq_fintype_card, card_eisensteinInt_units]
  rw [Nat.card_congr (stdEisensteinAutEquiv n).symm, Nat.card_prod]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hcard_u]
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Single-class genus mass `((6 : ℚ)^n * n!)⁻¹` of `stdEisensteinLattice n` for all `n : ℕ`
(`\label{thm:hl-eisenstein-wreath-mass}`). -/
theorem concreteGenusMass_stdEisensteinLattice (n : ℕ) :
    concreteGenusMass {stdEisensteinLattice n} = ((6 : ℚ) ^ n * (n.factorial : ℚ))⁻¹ := by
  rw [concreteGenusMass_singleton, card_integralUnitaryAut_stdEisensteinLattice]
  push_cast
  rfl

/-- Rank-`1` Eisenstein unimodular mass `1 / 6` (`\label{thm:hl-eisenstein-wreath-mass}`). -/
theorem concreteGenusMass_stdEisensteinLattice_one :
    concreteGenusMass {stdEisensteinLattice 1} = 1 / 6 := by
  rw [concreteGenusMass_stdEisensteinLattice]
  norm_num

/-- Rank-`2` Eisenstein unimodular mass `1 / 72` (`\label{thm:hl-eisenstein-wreath-mass}`). -/
theorem concreteGenusMass_stdEisensteinLattice_two :
    concreteGenusMass {stdEisensteinLattice 2} = 1 / 72 := by
  rw [concreteGenusMass_stdEisensteinLattice]
  norm_num [Nat.factorial]

/-- Rank-`3` Eisenstein unimodular mass `1 / 1296` (`\label{thm:hl-eisenstein-wreath-mass}`). -/
theorem concreteGenusMass_stdEisensteinLattice_three :
    concreteGenusMass {stdEisensteinLattice 3} = 1 / 1296 := by
  rw [concreteGenusMass_stdEisensteinLattice]
  norm_num [Nat.factorial]

/-- Unipotent shear `((1, 1), (0, 1)) ∈ GL_2(EisensteinInt)`
(`\label{thm:hl-eisenstein-wreath-mass}`). -/
def eisensteinUnipotentShear : Matrix.GeneralLinearGroup (Fin 2) EisensteinInt :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
    by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Concrete non-identity rank-`2` integral isometry between `stdEisensteinLattice 2` and its
sheared unimodular lattice along `eisensteinUnipotentShear`
(`\label{thm:hl-eisenstein-wreath-mass}`). -/
theorem isIsometric_stdEisensteinLattice_two_shear :
    IsIsometricHermitianLattice (stdEisensteinLattice 2)
      ((stdEisensteinLattice 2).congr eisensteinUnipotentShear) :=
  isIsometric_congr (stdEisensteinLattice 2) eisensteinUnipotentShear

end NumberTheory.HermitianLattices
