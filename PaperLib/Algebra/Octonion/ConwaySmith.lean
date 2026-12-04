module

public import TauCeti.Analysis.CayleyDickson.Quaternion

import TauCeti.Algebra.CayleyDickson.Artin
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# Conway--Smith Doubling, 16-ons, $2^n$-ons, and Niners

Conway--Smith modified Cayley--Dickson doubling `PaperLib.ConwaySmith`, its sixteen-dimensional
real realization `PaperLib.SixteenOnReal := ConwaySmith DivisionOctonionReal` (the **16-ons**),
the $2^n$-on tower `PaperLib.TwoPowOnReal`, the inductive mixin
`PaperLib.ConwaySmith.IsTwoPowOnAlgebra` capturing Smith's ten algebraic laws for all $n \ge 0$,
and the `9`-dimensional **niner** subspace `PaperLib.SixteenOnReal.ninerSubmodule` with separation
witnesses for failure of general right distributivity and right alternativity.

## Main definitions

- `PaperLib.ConwaySmith`: Conway--Smith double with additive, module, `L²` normed/inner-product,
  `Star`, `StarModule`, `Inv`, and twisted `Mul` structures.
- `PaperLib.ConwaySmith.IsTwoPowOnAlgebra`: inductive `Prop` mixin preserved under doubling.
- `PaperLib.SixteenOnReal`, `PaperLib.SixteenOnReal.linearIsometryEquivTuple`,
  `PaperLib.SixteenOnReal.IsNiner`, `PaperLib.SixteenOnReal.ninerSubmodule`: the 16-ons, their
  `EuclideanSpace ℝ (Fin 16)` model, and their `9`-dimensional niner subspace.
- `PaperLib.TwoPowOnReal`: the $2^n$-dimensional real $2^n$-on tower (`0 ↦ ℝ`,
  `n + 1 ↦ ConwaySmith (TwoPowOnReal n)`).

## Main results

- `PaperLib.CayleyDickson.*`: division-octonion inversion, adjunction, and Moufang helpers.
- `PaperLib.ConwaySmith.IsTwoPowOnAlgebra.smith_ten_properties`,
  `PaperLib.ConwaySmith.instIsTwoPowOnAlgebra`: inductive preservation of Smith's ten laws under
  Conway--Smith doubling, under standard Lean axioms.
- `PaperLib.SixteenOnReal.finrank_eq_sixteen`, `PaperLib.SixteenOnReal.finrank_ninerSubmodule`,
  `PaperLib.SixteenOnReal.add_mul_of_isNiner_right`,
  `PaperLib.SixteenOnReal.add_mul_of_isNiner_left`, `PaperLib.SixteenOnReal.exists_add_mul_ne`,
  `PaperLib.SixteenOnReal.exists_mul_mul_self_ne`: dimension counts, niner right distributivity,
  and non-distributivity / non-right-alternativity witnesses.
- `PaperLib.TwoPowOnReal.finrank_eq`, `PaperLib.TwoPowOnReal.smith_ten_properties`: real
  dimension `2 ^ n` and all ten Conway--Smith laws for every $n \ge 0$.

## References

- J. H. Conway and D. A. Smith, *On Quaternions and Octonions*, A K Peters, 2003.
- J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145--205.
- R. D. Schafer, *On the algebras formed by the Cayley--Dickson process*, Amer. J. Math. **76**
  (1954), 435--446.
- W. D. Smith, *Quaternions, octonions, and now, 16-ons and $2^n$-ons; new kinds of numbers*,
  2004.

## Tags

cayley-dickson, conway-smith, 16-ons, sedenions, niners, nonassociative algebra
-/

namespace PaperLib

public section

open scoped InnerProductSpace Quaternion
open TauCeti (DivisionOctonionReal)

/-! ### 1. Octonion inversion, inner-product adjunction, and Moufang cancellation helpers -/

namespace CayleyDickson

open TauCeti.CayleyDickson (normSq inv_def normSq_smul normSq_star normSq_neg normSq_ne_zero
  moufang_right flexible mul_mul_star_right real_inner_eq_re_mul_star re_mul_comm re_mul_mul
  norm_sq_eq_normSq inv_mul_cancel_right₀ mul_inv_cancel_right₀)

section FieldInv

variable {R : Type*} [Field R]

/-- Conjugation commutes with octonion inversion over any field. -/
@[scoped simp, scoped grind =] theorem star_inv (x : TauCeti.CayleyDickson ℍ[R]) :
    star x⁻¹ = (star x)⁻¹ := by
  rw [inv_def, inv_def, TauCeti.CayleyDickson.star_smul, star_star, normSq_star]

/-- Negation commutes with inversion on `TauCeti.CayleyDickson ℍ[R]` over any field. -/
@[scoped simp, scoped grind =] theorem inv_neg (x : TauCeti.CayleyDickson ℍ[R]) :
    (-x)⁻¹ = -x⁻¹ := by
  rw [inv_def, inv_def, normSq_neg, star_neg, smul_neg]

end FieldInv

section LinearOrderedFieldInv

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over a linearly ordered field, `normSq x⁻¹ = (normSq x)⁻¹`. -/
@[scoped simp, scoped grind =] theorem normSq_inv (x : TauCeti.CayleyDickson ℍ[R]) :
    normSq x⁻¹ = (normSq x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [inv_def, normSq_smul, normSq_star, inv_pow, sq, mul_inv_rev, mul_assoc,
      _root_.inv_mul_cancel₀ (normSq_ne_zero.mpr hx), mul_one]

/-- Over a linearly ordered field, inversion on `TauCeti.CayleyDickson ℍ[R]` is involutive. -/
@[scoped simp, scoped grind =] theorem inv_inv₀ (x : TauCeti.CayleyDickson ℍ[R]) :
    (x⁻¹)⁻¹ = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [inv_def x⁻¹, normSq_inv, inv_inv, inv_def, TauCeti.CayleyDickson.star_smul, star_star,
      smul_smul, _root_.mul_inv_cancel₀ (normSq_ne_zero.mpr hx), one_smul]

/-- Over a linearly ordered field, inversion on `TauCeti.CayleyDickson ℍ[R]` is injective. -/
theorem inv_injective :
    Function.Injective (Inv.inv : TauCeti.CayleyDickson ℍ[R] → TauCeti.CayleyDickson ℍ[R]) :=
  Function.Involutive.injective inv_inv₀

/-- Moufang inverse-cancellation identity `((x * b⁻¹) * (b * d)) * star b = x * (d * star b)`. -/
theorem mul_inv_mul_mul_star {x b d : TauCeti.CayleyDickson ℍ[R]} (hb : b ≠ 0) :
    ((x * b⁻¹) * (b * d)) * star b = x * (d * star b) := by
  rw [inv_def, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← moufang_right x (b * d) (star b),
    TauCeti.CayleyDickson.star_mul_mul_left, smul_mul_assoc, mul_smul_comm, smul_smul,
    _root_.inv_mul_cancel₀ (normSq_ne_zero.mpr hb), one_smul]

/-- Moufang right-cancellation identity `(x * b⁻¹) * (b * (c * b)) = (x * c) * b`. -/
theorem mul_inv_mul_mul_right {x b c : TauCeti.CayleyDickson ℍ[R]} (hb : b ≠ 0) :
    (x * b⁻¹) * (b * (c * b)) = (x * c) * b := by
  rw [← flexible b c, moufang_right (x * b⁻¹) c b, inv_mul_cancel_right₀ x hb]

/-- Moufang transport `(x * b⁻¹) * (b * d) = (x * (d * b⁻¹)) * b` for `b ≠ 0`. -/
theorem mul_inv_mul_mul_eq {x b d : TauCeti.CayleyDickson ℍ[R]} (hb : b ≠ 0) :
    (x * b⁻¹) * (b * d) = (x * (d * b⁻¹)) * b := by
  have hsb : star b ≠ 0 := fun h ↦ hb (by simpa using congrArg star h)
  rw [← mul_inv_cancel_right₀ ((x * b⁻¹) * (b * d)) hsb,
    ← mul_inv_cancel_right₀ ((x * (d * b⁻¹)) * b) hsb]
  congr 1; rw [mul_inv_mul_mul_star hb, mul_mul_star_right]
  simp only [inv_def, mul_smul_comm, smul_smul, _root_.mul_inv_cancel₀ (normSq_ne_zero.mpr hb),
    one_smul]

end LinearOrderedFieldInv

section DivisionOctonionRealHelpers

/-- Conjugation preserves the real inner product on `DivisionOctonionReal`. -/
@[scoped simp, scoped grind =] theorem inner_star_star (u v : DivisionOctonionReal) :
    ⟪star u, star v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [real_inner_eq_re_mul_star, real_inner_eq_re_mul_star, star_star, re_mul_comm (star u) v,
    ← Quaternion.re_star (u * star v).fst, ← TauCeti.CayleyDickson.star_fst, star_mul, star_star]

/-- Right-multiplication adjunction `⟪u * b, v⟫_ℝ = ⟪u, v * star b⟫_ℝ` on `DivisionOctonionReal`. -/
theorem inner_mul_right_conj (u b v : DivisionOctonionReal) :
    ⟪u * b, v⟫_ℝ = ⟪u, v * star b⟫_ℝ := by
  rw [real_inner_eq_re_mul_star, real_inner_eq_re_mul_star, star_mul, star_star, re_mul_mul]

/-- Left-multiplication adjunction `⟪a * u, v⟫_ℝ = ⟪u, star a * v⟫_ℝ` on `DivisionOctonionReal`. -/
theorem inner_mul_left_conj (a u v : DivisionOctonionReal) :
    ⟪a * u, v⟫_ℝ = ⟪u, star a * v⟫_ℝ := by
  rw [real_inner_eq_re_mul_star, real_inner_eq_re_mul_star, star_mul, star_star, re_mul_mul,
    re_mul_comm a (u * star v), re_mul_mul]

/-- Scaling commutes with inversion via reciprocal scalars on `DivisionOctonionReal`. -/
@[scoped simp, scoped grind =] theorem inv_smul (r : ℝ) (x : DivisionOctonionReal) :
    (r • x)⁻¹ = r⁻¹ • x⁻¹ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [inv_def, inv_def, normSq_smul, TauCeti.CayleyDickson.star_smul, mul_inv_rev, smul_smul,
      smul_smul]
    congr 1; field_simp

/-- Conjugated Moufang left cancellation on `DivisionOctonionReal`:
`(star a * b⁻¹) * (b * ((a * b⁻¹) * (b * d))) = ‖a‖ ^ 2 • d`. -/
theorem mul_inv_mul_mul_left_cancel {a b d : DivisionOctonionReal} (hb : b ≠ 0) :
    (star a * b⁻¹) * (b * ((a * b⁻¹) * (b * d))) = ‖a‖ ^ 2 • d := by
  have hsb : star b ≠ 0 := fun h ↦ hb (by simpa using congrArg star h)
  rw [← mul_inv_cancel_right₀ ((star a * b⁻¹) * (b * ((a * b⁻¹) * (b * d)))) hsb,
    ← mul_inv_cancel_right₀ (‖a‖ ^ 2 • d) hsb]
  congr 1; rw [mul_inv_mul_mul_star hb, mul_inv_mul_mul_star hb,
    TauCeti.CayleyDickson.star_mul_mul_left, norm_sq_eq_normSq, smul_mul_assoc]

end DivisionOctonionRealHelpers

end CayleyDickson

/-! ### 2. General Conway--Smith doubling `ConwaySmith A` -/

/-- The **Conway--Smith double** of a base algebra `A`: ordered pairs `⟨fst, snd⟩` equipped with
the `L²` normed-space structure, conjugation `star ⟨a, b⟩ = ⟨star a, -b⟩`, inversion
`x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x`, and the Conway--Smith twisted product. -/
@[ext]
structure ConwaySmith (A : Type*) where
  /-- The first coordinate of an element of the Conway--Smith double. -/
  fst : A
  /-- The second coordinate of an element of the Conway--Smith double. -/
  snd : A

namespace ConwaySmith

section Operations

variable {𝕜 R A : Type*}

section Additive

/-- Zero element `⟨0, 0⟩` of `ConwaySmith A`. -/
instance [Zero A] : Zero (ConwaySmith A) := ⟨⟨0, 0⟩⟩

@[simp, grind =] theorem zero_fst [Zero A] : (0 : ConwaySmith A).fst = 0 := rfl

@[simp, grind =] theorem zero_snd [Zero A] : (0 : ConwaySmith A).snd = 0 := rfl

/-- `Inhabited` instance for `ConwaySmith A`. -/
instance [Zero A] : Inhabited (ConwaySmith A) := ⟨0⟩

/-- Multiplicative unit `⟨1, 0⟩` of `ConwaySmith A`. -/
instance [Zero A] [One A] : One (ConwaySmith A) := ⟨⟨1, 0⟩⟩

@[simp, grind =] theorem one_fst [Zero A] [One A] : (1 : ConwaySmith A).fst = 1 := rfl

@[simp, grind =] theorem one_snd [Zero A] [One A] : (1 : ConwaySmith A).snd = 0 := rfl

/-- Componentwise addition on `ConwaySmith A`. -/
instance [Add A] : Add (ConwaySmith A) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

@[simp, grind =] theorem add_fst [Add A] (x y : ConwaySmith A) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd [Add A] (x y : ConwaySmith A) : (x + y).snd = x.snd + y.snd := rfl

/-- Componentwise negation on `ConwaySmith A`. -/
instance [Neg A] : Neg (ConwaySmith A) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

@[simp, grind =] theorem neg_fst [Neg A] (x : ConwaySmith A) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd [Neg A] (x : ConwaySmith A) : (-x).snd = -x.snd := rfl

/-- Componentwise subtraction on `ConwaySmith A`. -/
instance [Sub A] : Sub (ConwaySmith A) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp, grind =] theorem sub_fst [Sub A] (x y : ConwaySmith A) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem sub_snd [Sub A] (x y : ConwaySmith A) : (x - y).snd = x.snd - y.snd := rfl

/-- Componentwise scalar action on `ConwaySmith A`. -/
instance [SMul R A] : SMul R (ConwaySmith A) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

@[simp, grind =] theorem smul_fst [SMul R A] (r : R) (x : ConwaySmith A) :
    (r • x).fst = r • x.fst := rfl

@[simp, grind =] theorem smul_snd [SMul R A] (r : R) (x : ConwaySmith A) :
    (r • x).snd = r • x.snd := rfl

/-- Additive commutative monoid structure on `ConwaySmith A`. -/
instance [AddCommMonoid A] : AddCommMonoid (ConwaySmith A) :=
  Function.Injective.addCommMonoid (fun x : ConwaySmith A ↦ (x.fst, x.snd))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Additive commutative group structure on `ConwaySmith A`. -/
instance [AddCommGroup A] : AddCommGroup (ConwaySmith A) :=
  Function.Injective.addCommGroup (fun x : ConwaySmith A ↦ (x.fst, x.snd))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Distributive scalar action on `ConwaySmith A`. -/
instance [Monoid R] [AddCommMonoid A] [DistribMulAction R A] :
    DistribMulAction R (ConwaySmith A) :=
  Function.Injective.distribMulAction
    ⟨⟨fun x : ConwaySmith A ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) fun _ _ ↦ rfl

/-- Module structure on `ConwaySmith A`. -/
instance [Semiring R] [AddCommMonoid A] [Module R A] : Module R (ConwaySmith A) :=
  Function.Injective.module R ⟨⟨fun x : ConwaySmith A ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) fun _ _ ↦ rfl

/-- Natural-number cast `n ↦ ⟨n, 0⟩` on `ConwaySmith A`. -/
instance [Zero A] [NatCast A] : NatCast (ConwaySmith A) := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp, grind =] theorem natCast_fst [Zero A] [NatCast A] (n : ℕ) :
    (n : ConwaySmith A).fst = n := rfl

@[simp, grind =] theorem natCast_snd [Zero A] [NatCast A] (n : ℕ) :
    (n : ConwaySmith A).snd = 0 := rfl

/-- Integer cast `z ↦ ⟨z, 0⟩` on `ConwaySmith A`. -/
instance [Zero A] [IntCast A] : IntCast (ConwaySmith A) := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp, grind =] theorem intCast_fst [Zero A] [IntCast A] (z : ℤ) :
    (z : ConwaySmith A).fst = z := rfl

@[simp, grind =] theorem intCast_snd [Zero A] [IntCast A] (z : ℤ) :
    (z : ConwaySmith A).snd = 0 := rfl

/-- Natural-number and integer casts of `ConwaySmith A` sit in the first coordinate. -/
instance [AddCommGroupWithOne A] : AddCommGroupWithOne (ConwaySmith A) where
  __ := (inferInstance : AddCommGroup (ConwaySmith A))
  one := 1
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]

@[simp] theorem ofNat_fst [AddCommGroupWithOne A] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ConwaySmith A).fst = ofNat(n) := rfl

@[simp] theorem ofNat_snd [AddCommGroupWithOne A] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ConwaySmith A).snd = 0 := rfl

/-- `ConwaySmith A` is nontrivial whenever `A` is nontrivial. -/
instance [Nontrivial A] : Nontrivial (ConwaySmith A) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨⟨⟨a, a⟩, ⟨b, a⟩, fun h ↦ hab (congrArg fst h)⟩⟩

variable (R A) in
/-- Coordinate linear equivalence `ConwaySmith A ≃ₗ[R] A × A` over any semiring `R`. -/
@[expose] def linearEquivProd [Semiring R] [AddCommMonoid A] [Module R A] :
    ConwaySmith A ≃ₗ[R] A × A where
  toFun x := (x.fst, x.snd); invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem linearEquivProd_apply [Semiring R] [AddCommMonoid A] [Module R A]
    (x : ConwaySmith A) : linearEquivProd R A x = (x.fst, x.snd) := rfl

@[simp, grind =] theorem linearEquivProd_symm_apply [Semiring R] [AddCommMonoid A] [Module R A]
    (p : A × A) : (linearEquivProd R A).symm p = ⟨p.1, p.2⟩ := rfl

/-- `ConwaySmith A` is a free `R`-module whenever `A` is. -/
instance [Semiring R] [AddCommMonoid A] [Module R A] [Module.Free R A] :
    Module.Free R (ConwaySmith A) := Module.Free.of_equiv (linearEquivProd R A).symm

/-- `ConwaySmith A` is finitely generated over `R` whenever `A` is. -/
instance [Semiring R] [AddCommMonoid A] [Module R A] [Module.Finite R A] :
    Module.Finite R (ConwaySmith A) := Module.Finite.equiv (linearEquivProd R A).symm

variable (R A) in
/-- **The Conway--Smith double has twice the rank of `A`**. -/
@[grind =] theorem finrank_eq [Semiring R] [StrongRankCondition R] [AddCommMonoid A]
    [Module R A] [Module.Free R A] :
    Module.finrank R (ConwaySmith A) = 2 * Module.finrank R A := by
  rw [(linearEquivProd R A).finrank_eq, Module.finrank_prod_self]

end Additive

section StarNormInner

/-- Conjugation `star ⟨a, b⟩ = ⟨star a, -b⟩` on the Conway--Smith double. -/
instance [Star A] [Neg A] : Star (ConwaySmith A) := ⟨fun x ↦ ⟨star x.fst, -x.snd⟩⟩

@[simp, grind =] theorem star_fst [Star A] [Neg A] (x : ConwaySmith A) :
    (star x).fst = star x.fst := rfl

@[simp, grind =] theorem star_snd [Star A] [Neg A] (x : ConwaySmith A) :
    (star x).snd = -x.snd := rfl

/-- Involutive star instance on `ConwaySmith A`. -/
instance [InvolutiveStar A] [InvolutiveNeg A] : InvolutiveStar (ConwaySmith A) where
  star_involutive x := by ext <;> simp

/-- Additive star-monoid structure on `ConwaySmith A`. -/
instance [AddCommGroup A] [StarAddMonoid A] : StarAddMonoid (ConwaySmith A) where
  star_add x y := by ext <;> simp [add_comm]

/-- Scalar-conjugation compatibility on `ConwaySmith A` over any trivially-starred monoid `R`. -/
instance [Monoid R] [Star R] [TrivialStar R] [AddCommGroup A] [DistribMulAction R A]
    [Star A] [StarModule R A] : StarModule R (ConwaySmith A) where
  star_smul r x := by ext <;> simp [star_smul, star_trivial]

variable (A) in
/-- Additive isomorphism identifying `ConwaySmith A` with the `L²` product `WithLp 2 (A × A)`. -/
@[expose] def addEquivWithLp [AddCommGroup A] : ConwaySmith A ≃+ WithLp 2 (A × A) where
  toFun x := WithLp.toLp 2 (x.fst, x.snd); invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

@[simp, grind =] theorem addEquivWithLp_apply [AddCommGroup A] (x : ConwaySmith A) :
    addEquivWithLp A x = WithLp.toLp 2 (x.fst, x.snd) := rfl

@[simp, grind =] theorem addEquivWithLp_symm_apply [AddCommGroup A] (p : WithLp 2 (A × A)) :
    (addEquivWithLp A).symm p = ⟨p.fst, p.snd⟩ := rfl

section Normed

variable [NormedAddCommGroup A]

/-- The Conway--Smith double carries the `L²` product norm `‖⟨a, b⟩‖ = √(‖a‖ ^ 2 + ‖b‖ ^ 2)`. -/
noncomputable instance : NormedAddCommGroup (ConwaySmith A) :=
  NormedAddCommGroup.induced (ConwaySmith A) (WithLp 2 (A × A)) (addEquivWithLp A)
    (addEquivWithLp A).injective

/-- Definitional expression of the norm on `ConwaySmith A` via `WithLp 2 (A × A)`. -/
theorem norm_def (x : ConwaySmith A) : ‖x‖ = ‖WithLp.toLp 2 (x.fst, x.snd)‖ := rfl

/-- **The norm of `ConwaySmith A` is the `L²` norm of its coordinates**. -/
theorem norm_eq_sqrt (x : ConwaySmith A) : ‖x‖ = √(‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by
  rw [norm_def, WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]

/-- The square of the norm of `ConwaySmith A` is the sum of the squared coordinate norms. -/
@[simp, grind =] theorem norm_sq_eq (x : ConwaySmith A) : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
  rw [norm_def, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]

/-- Norm preservation of `addEquivWithLp`. -/
theorem norm_addEquivWithLp (x : ConwaySmith A) : ‖addEquivWithLp A x‖ = ‖x‖ := rfl

/-- `addEquivWithLp A` is an isometry. -/
theorem isometry_addEquivWithLp : Isometry (addEquivWithLp A) :=
  AddMonoidHomClass.isometry_of_norm _ norm_addEquivWithLp

/-- Normed space structure on `ConwaySmith A` induced from `A × A`. -/
noncomputable instance [NormedField 𝕜] [NormedSpace 𝕜 A] : NormedSpace 𝕜 (ConwaySmith A) where
  norm_smul_le r x := le_of_eq <| by
    rw [norm_eq_sqrt, smul_fst, smul_snd, norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_eq_sqrt]

variable (𝕜 A) in
/-- Linear isometry equivalence `ConwaySmith A ≃ₗᵢ[𝕜] WithLp 2 (A × A)`. -/
noncomputable def linearIsometryEquivWithLp [NormedField 𝕜] [NormedSpace 𝕜 A] :
    ConwaySmith A ≃ₗᵢ[𝕜] WithLp 2 (A × A) where
  __ := addEquivWithLp A; map_smul' _ _ := rfl; norm_map' := norm_addEquivWithLp

@[simp, grind =] theorem linearIsometryEquivWithLp_apply [NormedField 𝕜] [NormedSpace 𝕜 A]
    (x : ConwaySmith A) : linearIsometryEquivWithLp 𝕜 A x = WithLp.toLp 2 (x.fst, x.snd) := by
  exact Eq.trans rfl rfl

@[simp, grind =] theorem linearIsometryEquivWithLp_symm_apply [NormedField 𝕜] [NormedSpace 𝕜 A]
    (p : WithLp 2 (A × A)) : (linearIsometryEquivWithLp 𝕜 A).symm p = ⟨p.fst, p.snd⟩ := by
  exact Eq.trans rfl rfl

/-- Completeness of `ConwaySmith A` inherited from `A`. -/
instance [CompleteSpace A] : CompleteSpace (ConwaySmith A) :=
  (completeSpace_congr (e := (addEquivWithLp A).toEquiv)
    isometry_addEquivWithLp.isUniformEmbedding).mpr inferInstance

/-- Inner product space structure on `ConwaySmith A` given by `⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫`. -/
noncomputable instance [RCLike 𝕜] [InnerProductSpace 𝕜 A] :
    InnerProductSpace 𝕜 (ConwaySmith A) where
  inner x y := ⟪x.fst, y.fst⟫_𝕜 + ⟪x.snd, y.snd⟫_𝕜
  norm_sq_eq_re_inner x := by
    rw [norm_sq_eq, map_add, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) x.fst,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) x.snd]
  conj_inner_symm x y := by
    simp only [map_add, InnerProductSpace.conj_inner_symm (𝕜 := 𝕜)]
  add_left x y z := by
    simp only [add_fst, add_snd, inner_add_left]; ring
  smul_left x y r := by
    simp only [smul_fst, smul_snd, inner_smul_left]; ring

/-- **Inner product on `ConwaySmith A`**: the sum of the coordinate inner products. -/
@[grind =] theorem inner_def [RCLike 𝕜] [InnerProductSpace 𝕜 A] (x y : ConwaySmith A) :
    ⟪x, y⟫_𝕜 = ⟪x.fst, y.fst⟫_𝕜 + ⟪x.snd, y.snd⟫_𝕜 := rfl

/-- `NormedStarGroup` instance on `ConwaySmith A` when `star` on `A` is norm-preserving. -/
instance [StarAddMonoid A] [NormedStarGroup A] : NormedStarGroup (ConwaySmith A) where
  norm_star_le x := by rw [norm_eq_sqrt, norm_eq_sqrt, star_fst, star_snd, norm_star, norm_neg]

/-- `NormOneClass` instance on `ConwaySmith A` when `‖(1 : A)‖ = 1`. -/
instance [One A] [NormOneClass A] : NormOneClass (ConwaySmith A) where
  norm_one := by simp [norm_eq_sqrt]

/-- Inversion `x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x` on `ConwaySmith A`. -/
noncomputable instance [Star A] [SMul ℝ A] : Inv (ConwaySmith A) :=
  ⟨fun x ↦ (‖x‖ ^ 2)⁻¹ • star x⟩

/-- Definitional formula `x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x` for Conway--Smith inversion. -/
@[grind =] theorem inv_def [Star A] [SMul ℝ A] (x : ConwaySmith A) :
    x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x := rfl

end Normed

/-- The **Conway--Smith twisted product** on `ConwaySmith A`: `(a * c, star a * d)` if `b = 0`,
and `(a * c - star (b * star d), star (star b * star c) + star (star b * star (star a * star`
`(star b⁻¹ * star d))))` otherwise. -/
noncomputable instance [Zero A] [Add A] [Sub A] [Mul A] [Star A] [Inv A] :
    Mul (ConwaySmith A) where
  mul x y := by
    classical
    exact if x.snd = 0 then ⟨x.fst * y.fst, star x.fst * y.snd⟩
    else ⟨x.fst * y.fst - star (x.snd * star y.snd),
      star (star x.snd * star y.fst) +
        star (star x.snd * star (star x.fst * star (star x.snd⁻¹ * star y.snd)))⟩

/-- Multiplication in `ConwaySmith A` when `x.snd = 0`. -/
@[simp, grind =] theorem mul_of_snd_eq_zero [Zero A] [Add A] [Sub A] [Mul A] [Star A] [Inv A]
    {x y : ConwaySmith A} (hx : x.snd = 0) :
    x * y = ⟨x.fst * y.fst, star x.fst * y.snd⟩ := by
  dsimp only [HMul.hMul, Mul.mul]; simp [hx]

/-- Multiplication in `ConwaySmith A` when `x.snd ≠ 0`. -/
@[simp, grind =] theorem mul_of_snd_ne_zero [Zero A] [Add A] [Sub A] [Mul A] [Star A] [Inv A]
    {x y : ConwaySmith A} (hx : x.snd ≠ 0) :
    x * y = ⟨x.fst * y.fst - star (x.snd * star y.snd),
      star (star x.snd * star y.fst) +
        star (star x.snd * star (star x.fst * star (star x.snd⁻¹ * star y.snd)))⟩ := by
  dsimp only [HMul.hMul, Mul.mul]; simp [hx]

end StarNormInner

end Operations

/-! ### 3. Inductive algebra mixin `ConwaySmith.IsTwoPowOnAlgebra` and doubling theorem -/

/-- Inductive `Prop` mixin for Conway--Smith $2^n$-on algebras over $\mathbb{R}$, bundling the
Hilbert-space, conjugation, scalar, distributivity, and left-cancellation laws preserved under
`A ↦ ConwaySmith A` and implying all ten properties of Smith (2004, Theorem 15). -/
class IsTwoPowOnAlgebra (A : Type*) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [One A] [StarAddMonoid A] [NormedStarGroup A]
    [Mul A] [Inv A] [NormOneClass A] : Prop where
  /-- Left multiplicative identity `1 * x = x`. -/
  one_mul : ∀ x : A, 1 * x = x
  /-- Right multiplicative identity `x * 1 = x`. -/
  mul_one : ∀ x : A, x * 1 = x
  /-- Left absorbing zero `0 * x = 0`. -/
  zero_mul : ∀ x : A, 0 * x = 0
  /-- Right absorbing zero `x * 0 = 0`. -/
  mul_zero : ∀ x : A, x * 0 = 0
  /-- Conjugation commutes with real scalar multiplication. -/
  star_smul : ∀ (r : ℝ) (x : A), star (r • x) = r • star x
  /-- Conjugation of `1` is `1`. -/
  star_one : star (1 : A) = 1
  /-- Inversion formula `x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x`. -/
  inv_eq : ∀ x : A, x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x
  /-- Left scalar associativity `(r • x) * y = r • (x * y)`. -/
  smul_mul_assoc : ∀ (r : ℝ) (x y : A), (r • x) * y = r • (x * y)
  /-- Right scalar commutativity `x * (r • y) = r • (x * y)`. -/
  mul_smul_comm : ∀ (r : ℝ) (x y : A), x * (r • y) = r • (x * y)
  /-- Left distributivity `x * (y + z) = x * y + x * z`. -/
  mul_add : ∀ x y z : A, x * (y + z) = x * y + x * z
  /-- Weak left linearity `(x + s • 1) * y = x * y + s • y`. -/
  add_smul_one_mul : ∀ (x y : A) (s : ℝ), (x + s • (1 : A)) * y = x * y + s • y
  /-- Trace-conjugation law `x + star x = (2 * ⟪x, 1⟫_ℝ) • 1`. -/
  self_add_star : ∀ x : A, x + star x = (2 * ⟪x, (1 : A)⟫_ℝ) • (1 : A)
  /-- Left conjugate cancellation `star x * (x * y) = ‖x‖ ^ 2 • y`. -/
  star_mul_mul_left : ∀ x y : A, star x * (x * y) = (‖x‖ ^ 2) • y
  /-- Left-multiplication Hilbert-space adjunction `⟪a * u, v⟫_ℝ = ⟪u, star a * v⟫_ℝ`. -/
  inner_mul_left_conj : ∀ a u v : A, ⟪a * u, v⟫_ℝ = ⟪u, star a * v⟫_ℝ

namespace IsTwoPowOnAlgebra

section NormedStarHelpers

/-- `1 ≠ 0` whenever `‖(1 : A)‖ = 1`. -/
theorem one_ne_zero {A : Type*} [NormedAddCommGroup A] [One A] [NormOneClass A] : (1 : A) ≠ 0 :=
  fun h ↦ by have hn := congrArg norm h; simp at hn

/-- Conjugation preserves the real inner product `⟪star x, star y⟫_ℝ = ⟪x, y⟫_ℝ`. -/
theorem inner_star_star {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [StarAddMonoid A] [NormedStarGroup A] (x y : A) :
    ⟪star x, star y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h := norm_add_sq_real (star x) (star y)
  rw [← star_add, norm_star, norm_star, norm_star, norm_add_sq_real x y] at h
  linarith

/-- Symmetric conjugation inner-product law `⟪star x, y⟫_ℝ = ⟪x, star y⟫_ℝ`. -/
theorem inner_star_left {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [StarAddMonoid A] [NormedStarGroup A] (x y : A) :
    ⟪star x, y⟫_ℝ = ⟪x, star y⟫_ℝ := by
  simpa only [star_star] using inner_star_star x (star y)

end NormedStarHelpers

section Consequences

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [One A]
  [StarAddMonoid A] [NormedStarGroup A] [Mul A] [Inv A] [NormOneClass A] [IsTwoPowOnAlgebra A]

/-- Conjugate left cancellation `x * (star x * y) = ‖x‖ ^ 2 • y`. -/
theorem mul_star_mul_left (x y : A) : x * (star x * y) = (‖x‖ ^ 2) • y := by
  simpa only [star_star, norm_star] using star_mul_mul_left (star x) y

/-- Left norm-conjugation law `star x * x = ‖x‖ ^ 2 • 1`. -/
theorem star_mul_self (x : A) : star x * x = (‖x‖ ^ 2) • (1 : A) := by
  simpa only [mul_one] using star_mul_mul_left x 1

/-- Right norm-conjugation law `x * star x = ‖x‖ ^ 2 • 1`. -/
theorem self_mul_star (x : A) : x * star x = (‖x‖ ^ 2) • (1 : A) := by
  simpa only [star_star, norm_star] using star_mul_self (star x)

/-- Norm multiplicativity `‖x * y‖ = ‖x‖ * ‖y‖` in any `IsTwoPowOnAlgebra`. -/
theorem norm_mul (x y : A) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    ← real_inner_self_eq_norm_sq, inner_mul_left_conj, star_mul_mul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Absence of zero divisors in any `IsTwoPowOnAlgebra`. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero {x y : A} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : ‖x‖ * ‖y‖ = 0 := by rw [← norm_mul, h, norm_zero]
  exact (mul_eq_zero.mp hn).imp norm_eq_zero.mp norm_eq_zero.mp

/-- Left negation homogeneity `(-x) * y = -(x * y)`. -/
theorem neg_mul (x y : A) : (-x) * y = -(x * y) := by
  rw [← neg_one_smul ℝ x, smul_mul_assoc, neg_one_smul]

/-- Right negation homogeneity `x * (-y) = -(x * y)`. -/
theorem mul_neg (x y : A) : x * (-y) = -(x * y) := by
  rw [← neg_one_smul ℝ y, mul_smul_comm, neg_one_smul]

/-- Left distributivity over subtraction `x * (y - z) = x * y - x * z`. -/
theorem mul_sub (x y z : A) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

/-- Weak right linearity `x * (y + s • 1) = x * y + s • x`. -/
theorem mul_add_smul_one (x y : A) (s : ℝ) : x * (y + s • (1 : A)) = x * y + s • x := by
  rw [mul_add, mul_smul_comm, mul_one]

/-- Inverse of `0` is `0`. -/
theorem inv_zero : (0 : A)⁻¹ = 0 := by simp [inv_eq]

/-- Inverse of `1` is `1`. -/
theorem inv_one : (1 : A)⁻¹ = 1 := by simp [inv_eq, star_one]

/-- Norm of the inverse `‖x⁻¹‖ = ‖x‖⁻¹`. -/
theorem norm_inv (x : A) : ‖x⁻¹‖ = ‖x‖⁻¹ := by
  rw [inv_eq, norm_smul, norm_star, Real.norm_eq_abs, abs_inv, abs_sq]
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · simp [hx]
  · field_simp

/-- Conjugation commutes with inversion: `star x⁻¹ = (star x)⁻¹`. -/
theorem star_inv (x : A) : star x⁻¹ = (star x)⁻¹ := by
  rw [inv_eq x, inv_eq (star x), star_smul, star_star, norm_star]

/-- Scaling commutes with inversion via reciprocal scalars. -/
theorem inv_smul (r : ℝ) (x : A) : (r • x)⁻¹ = r⁻¹ • x⁻¹ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [inv_zero]
  · rw [inv_eq (r • x), inv_eq x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, star_smul,
      mul_inv, smul_smul, smul_smul]
    congr 1; field_simp

/-- Negation commutes with inversion: `(-x)⁻¹ = -x⁻¹`. -/
theorem inv_neg (x : A) : (-x)⁻¹ = -x⁻¹ := by simpa using inv_smul (-1) x

/-- Inversion is involutive: `(x⁻¹)⁻¹ = x`. -/
theorem inv_inv₀ (x : A) : (x⁻¹)⁻¹ = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [inv_zero]
  · rw [inv_eq x⁻¹, norm_inv, inv_pow, inv_inv, inv_eq x, star_smul, star_star, smul_smul,
      _root_.mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul]

/-- Left inverse cancellation `x⁻¹ * (x * y) = y` for `x ≠ 0`. -/
theorem inv_mul_cancel_left₀ {x : A} (hx : x ≠ 0) (y : A) : x⁻¹ * (x * y) = y := by
  rw [inv_eq x, smul_mul_assoc, star_mul_mul_left,
    inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

/-- Conjugate left inverse cancellation `x * (x⁻¹ * y) = y` for `x ≠ 0`. -/
theorem mul_inv_cancel_left₀ {x : A} (hx : x ≠ 0) (y : A) : x * (x⁻¹ * y) = y := by
  rw [inv_eq x, smul_mul_assoc, mul_smul_comm, mul_star_mul_left,
    inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

/-- Left inverse law `x⁻¹ * x = 1` for `x ≠ 0`. -/
theorem inv_mul_cancel₀ {x : A} (hx : x ≠ 0) : x⁻¹ * x = 1 := by
  simpa only [mul_one] using inv_mul_cancel_left₀ hx 1

/-- Right inverse law `x * x⁻¹ = 1` for `x ≠ 0`. -/
theorem mul_inv_cancel₀ {x : A} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  simpa only [mul_one] using mul_inv_cancel_left₀ hx 1

/-- Uniqueness of left identity on any nonzero element: `e * x = x` (`x ≠ 0`) implies `e = 1`. -/
theorem eq_one_of_mul_eq_self {e x : A} (h : e * x = x) (hx : x ≠ 0) : e = 1 := by
  have hsub : (e - 1) * x = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (1 : A), add_smul_one_mul, h, neg_one_smul,
      add_neg_cancel]
  exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero hsub).resolve_right hx)

/-- Uniqueness of right identity on any nonzero element: `x * e = x` (`x ≠ 0`) implies `e = 1`. -/
theorem eq_one_of_self_mul_eq {e x : A} (h : x * e = x) (hx : x ≠ 0) : e = 1 := by
  have hsub : x * (e - 1) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (1 : A), mul_add_smul_one, h, neg_one_smul,
      add_neg_cancel]
  exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero hsub).resolve_left hx)

/-- Uniqueness of right inverse: `a * b = 1` implies `b = a⁻¹`. -/
theorem eq_inv_of_mul_eq_one_right {a b : A} (h : a * b = 1) : b = a⁻¹ := by
  have ha : a ≠ 0 := by rintro rfl; exact one_ne_zero ((zero_mul b).symm.trans h).symm
  rw [← inv_mul_cancel_left₀ ha b, h, mul_one]

/-- Uniqueness of left inverse: `a * b = 1` implies `a = b⁻¹`. -/
theorem eq_inv_of_mul_eq_one_left {a b : A} (h : a * b = 1) : a = b⁻¹ := by
  rw [eq_inv_of_mul_eq_one_right h, inv_inv₀]

/-- Rank-two quadratic equation `x * x = (2 * ⟪x, 1⟫_ℝ) • x - ‖x‖ ^ 2 • 1`. -/
theorem mul_self (x : A) : x * x = (2 * ⟪x, (1 : A)⟫_ℝ) • x - (‖x‖ ^ 2) • (1 : A) := by
  have hst : star x = -x + (2 * ⟪x, (1 : A)⟫_ℝ) • (1 : A) := by rw [← self_add_star x]; abel
  have h1 : (‖x‖ ^ 2) • (1 : A) = -(x * x) + (2 * ⟪x, (1 : A)⟫_ℝ) • x := by
    rw [← star_mul_self x, hst, add_smul_one_mul, neg_mul]
  rw [eq_sub_iff_add_eq, h1]; abel

/-- Left alternativity `x * (x * y) = (x * x) * y` in any `IsTwoPowOnAlgebra`. -/
theorem left_alternative (x y : A) : x * (x * y) = (x * x) * y := by
  have hst : star x = -x + (2 * ⟪x, (1 : A)⟫_ℝ) • (1 : A) := by rw [← self_add_star x]; abel
  have h1 : star x * (x * y) = -(x * (x * y)) + (2 * ⟪x, (1 : A)⟫_ℝ) • (x * y) := by
    rw [hst, add_smul_one_mul, neg_mul]
  have h2 : (x * x) * y = (2 * ⟪x, (1 : A)⟫_ℝ) • (x * y) - (‖x‖ ^ 2) • y := by
    rw [mul_self, sub_eq_add_neg, ← neg_smul, add_smul_one_mul, smul_mul_assoc, neg_smul,
      ← sub_eq_add_neg]
  rw [h2, ← star_mul_mul_left, h1]; abel

/-- **Smith's Ten Properties (Smith 2004, Theorem 15)** for any `IsTwoPowOnAlgebra A`. -/
theorem smith_ten_properties (x y z : A) (s : ℝ) :
    ((1 * x = x ∧ x * 1 = x) ∧
      ∀ e : A, (∀ w, e * w = w ∧ w * e = w) → e = 1) ∧
    ((0 + x = x ∧ x + 0 = x ∧ 0 * x = 0 ∧ x * 0 = 0) ∧
      ∀ z₀ : A, (∀ w, z₀ + w = w ∧ w + z₀ = w) → z₀ = 0) ∧
    (x + y = y + x ∧ (x + y) + z = x + (y + z) ∧ x + (-x) = 0 ∧ x - x = 0) ∧
    (x * star x = (‖x‖ ^ 2) • (1 : A) ∧ star x * x = (‖x‖ ^ 2) • (1 : A) ∧
      ‖x‖ ^ 2 * ‖y‖ ^ 2 = ‖x * y‖ ^ 2 ∧ ‖x * y‖ = ‖x‖ * ‖y‖) ∧
    (s • (x * y) = (s • x) * y ∧ (s • x) * y = (x * (s • (1 : A))) * y ∧
      (s • x) * y = x * (s • y) ∧ x * (s • y) = x * (y * (s • (1 : A)))) ∧
    ((x + s • (1 : A)) * y = x * y + s • y ∧
      x * (y + s • (1 : A)) = x * y + s • x) ∧
    (x * (y + z) = x * y + x * z) ∧
    ((x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x ∧ star x⁻¹ = (star x)⁻¹) ∧
      (x ≠ 0 → x⁻¹ * x = 1 ∧ x * x⁻¹ = 1 ∧
        ∀ u : A, u * x = 1 ∨ x * u = 1 → u = x⁻¹)) ∧
    (x * (x * y) = (x * x) * y) ∧
    (x ≠ 0 → x * (x⁻¹ * y) = y ∧ x⁻¹ * (x * y) = y) := by
  have hxs : ∀ w : A, w * (s • (1 : A)) = s • w := fun w ↦ by rw [mul_smul_comm, mul_one]
  refine ⟨⟨⟨one_mul x, mul_one x⟩, fun e he ↦ eq_one_of_mul_eq_self (he 1).1 one_ne_zero⟩,
    ⟨⟨zero_add x, add_zero x, zero_mul x, mul_zero x⟩, fun z₀ hz₀ ↦ by simpa using (hz₀ 0).2⟩,
    ⟨add_comm x y, add_assoc x y z, add_neg_cancel x, sub_self x⟩,
    ⟨self_mul_star x, star_mul_self x, by rw [norm_mul, mul_pow], norm_mul x y⟩,
    ⟨(smul_mul_assoc s x y).symm, by rw [hxs x],
      (smul_mul_assoc s x y).trans (mul_smul_comm s x y).symm, by rw [hxs y]⟩,
    ⟨add_smul_one_mul x y s, mul_add_smul_one x y s⟩, mul_add x y z,
    ⟨⟨inv_eq x, star_inv x⟩, fun hx ↦ ⟨inv_mul_cancel₀ hx, mul_inv_cancel₀ hx,
      fun _ hu ↦ hu.elim eq_inv_of_mul_eq_one_left eq_inv_of_mul_eq_one_right⟩⟩,
    left_alternative x y, fun hx ↦ ⟨mul_inv_cancel_left₀ hx y, inv_mul_cancel_left₀ hx y⟩⟩

end Consequences

end IsTwoPowOnAlgebra

/-- Base `IsTwoPowOnAlgebra` instance on `ℝ` ($2^0$-ons). -/
instance instIsTwoPowOnAlgebraReal : IsTwoPowOnAlgebra ℝ where
  one_mul := _root_.one_mul; mul_one := _root_.mul_one
  zero_mul := MulZeroClass.zero_mul; mul_zero := MulZeroClass.mul_zero
  star_smul _ _ := by simp only [star_trivial]
  star_one := by simp only [star_trivial]
  inv_eq x := by
    simp only [star_trivial, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [inv_zero, mul_zero]
    · field_simp
  smul_mul_assoc _ _ _ := by simp only [smul_eq_mul, mul_assoc]
  mul_smul_comm _ _ _ := by simp only [smul_eq_mul, mul_left_comm]
  mul_add := _root_.mul_add
  add_smul_one_mul _ _ _ := by simp only [smul_eq_mul, _root_.mul_one, _root_.add_mul]
  self_add_star x := by
    simp only [star_trivial, RCLike.inner_apply, conj_trivial, _root_.mul_one, smul_eq_mul]; ring
  star_mul_mul_left _ _ := by
    simp only [star_trivial, smul_eq_mul, Real.norm_eq_abs, sq_abs, ← mul_assoc, ← sq]
  inner_mul_left_conj _ _ _ := by
    simp only [RCLike.inner_apply, conj_trivial, star_trivial]; ring

/-- `IsTwoPowOnAlgebra` instance on `DivisionOctonionReal` (implying `IsTwoPowOnAlgebra` on
`SixteenOnReal = ConwaySmith DivisionOctonionReal`). -/
instance instIsTwoPowOnAlgebraDivisionOctonionReal :
    IsTwoPowOnAlgebra DivisionOctonionReal where
  one_mul := _root_.one_mul; mul_one := _root_.mul_one
  zero_mul := MulZeroClass.zero_mul; mul_zero := MulZeroClass.mul_zero
  star_smul r x := TauCeti.CayleyDickson.star_smul x r
  star_one := star_one _
  inv_eq x := by rw [TauCeti.CayleyDickson.inv_def, TauCeti.CayleyDickson.norm_sq_eq_normSq]
  smul_mul_assoc := _root_.smul_mul_assoc; mul_smul_comm := _root_.mul_smul_comm
  mul_add := _root_.mul_add
  add_smul_one_mul x y s := by rw [_root_.add_mul, _root_.smul_mul_assoc, _root_.one_mul]
  self_add_star x := by
    rw [TauCeti.CayleyDickson.self_add_star, TauCeti.CayleyDickson.real_inner_eq_re_mul_star,
      star_one, _root_.mul_one, TauCeti.CayleyDickson.trace_apply]
  star_mul_mul_left x y := by
    rw [TauCeti.CayleyDickson.star_mul_mul_left, TauCeti.CayleyDickson.norm_sq_eq_normSq]
  inner_mul_left_conj := CayleyDickson.inner_mul_left_conj

section DoublingStep

open IsTwoPowOnAlgebra (inv_eq add_smul_one_mul self_add_star star_mul_mul_left
  mul_star_mul_left inner_mul_left_conj inner_star_left inv_mul_cancel_left₀ mul_inv_cancel_left₀)

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [One A]
  [StarAddMonoid A] [NormedStarGroup A] [Mul A] [Inv A] [NormOneClass A] [IsTwoPowOnAlgebra A]

private lemma cs_twist_scale (a b d : A) (hb : b ≠ 0) :
    (‖b‖ ^ 2) • (star a * star (star b⁻¹ * star d)) = star a * star (b * star d) := by
  have hb_norm : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hbinv : star b⁻¹ = (‖b‖ ^ 2)⁻¹ • b := by
    rw [inv_eq, IsTwoPowOnAlgebra.star_smul, star_star]
  rw [hbinv, IsTwoPowOnAlgebra.smul_mul_assoc, IsTwoPowOnAlgebra.star_smul,
    IsTwoPowOnAlgebra.mul_smul_comm, smul_smul, _root_.mul_inv_cancel₀ hb_norm, _root_.one_smul]

/-- **Conway--Smith Doubling Theorem (Smith 2004, Theorem 15)**: if `A` satisfies
`IsTwoPowOnAlgebra`, then so does its Conway--Smith double `ConwaySmith A`. -/
instance instIsTwoPowOnAlgebra : IsTwoPowOnAlgebra (ConwaySmith A) where
  one_mul x := by
    refine ConwaySmith.ext ?_ ?_ <;>
      simp [IsTwoPowOnAlgebra.one_mul, IsTwoPowOnAlgebra.star_one]
  mul_one x := by
    by_cases hx : x.snd = 0
    · refine ConwaySmith.ext ?_ ?_ <;>
        simp [hx, IsTwoPowOnAlgebra.mul_one, IsTwoPowOnAlgebra.mul_zero]
    · rw [mul_of_snd_ne_zero hx]; refine ConwaySmith.ext ?_ ?_ <;>
        simp [IsTwoPowOnAlgebra.star_one, IsTwoPowOnAlgebra.mul_one, IsTwoPowOnAlgebra.mul_zero]
  zero_mul x := by refine ConwaySmith.ext ?_ ?_ <;> simp [IsTwoPowOnAlgebra.zero_mul]
  mul_zero x := by
    by_cases hx : x.snd = 0
    · refine ConwaySmith.ext ?_ ?_ <;> simp [hx, IsTwoPowOnAlgebra.mul_zero]
    · rw [mul_of_snd_ne_zero hx]
      refine ConwaySmith.ext ?_ ?_ <;> simp [IsTwoPowOnAlgebra.mul_zero]
  star_smul r x := by refine ConwaySmith.ext ?_ ?_ <;> simp [IsTwoPowOnAlgebra.star_smul]
  star_one := by refine ConwaySmith.ext ?_ ?_ <;> simp [IsTwoPowOnAlgebra.star_one]
  inv_eq _ := rfl
  smul_mul_assoc r x y := by
    rcases eq_or_ne r 0 with rfl | hr
    · refine ConwaySmith.ext ?_ ?_ <;> simp [IsTwoPowOnAlgebra.zero_mul]
    · by_cases hx : x.snd = 0
      · rw [mul_of_snd_eq_zero (by simp [hx]), mul_of_snd_eq_zero hx]
        refine ConwaySmith.ext ?_ ?_ <;>
          simp [IsTwoPowOnAlgebra.smul_mul_assoc, IsTwoPowOnAlgebra.star_smul]
      · rw [mul_of_snd_ne_zero (by simp [hr, hx]), mul_of_snd_ne_zero hx]
        refine ConwaySmith.ext ?_ ?_
        · simp only [smul_fst, smul_snd, IsTwoPowOnAlgebra.smul_mul_assoc,
            IsTwoPowOnAlgebra.star_smul, smul_sub]
        · simp only [smul_fst, smul_snd, IsTwoPowOnAlgebra.star_smul,
            IsTwoPowOnAlgebra.inv_smul, IsTwoPowOnAlgebra.smul_mul_assoc,
            IsTwoPowOnAlgebra.mul_smul_comm, smul_add, smul_smul]
          congr 2; field_simp
  mul_smul_comm r x y := by
    by_cases hx : x.snd = 0
    · rw [mul_of_snd_eq_zero hx, mul_of_snd_eq_zero hx]
      refine ConwaySmith.ext ?_ ?_ <;> simp [IsTwoPowOnAlgebra.mul_smul_comm]
    · rw [mul_of_snd_ne_zero hx, mul_of_snd_ne_zero hx]
      refine ConwaySmith.ext ?_ ?_
      · simp only [smul_fst, smul_snd, IsTwoPowOnAlgebra.mul_smul_comm,
          IsTwoPowOnAlgebra.star_smul, smul_sub]
      · simp only [smul_fst, smul_snd, IsTwoPowOnAlgebra.star_smul,
          IsTwoPowOnAlgebra.mul_smul_comm, smul_add]
  mul_add x y z := by
    by_cases hx : x.snd = 0
    · rw [mul_of_snd_eq_zero hx, mul_of_snd_eq_zero hx, mul_of_snd_eq_zero hx]
      refine ConwaySmith.ext ?_ ?_ <;> simp [IsTwoPowOnAlgebra.mul_add]
    · rw [mul_of_snd_ne_zero hx, mul_of_snd_ne_zero hx, mul_of_snd_ne_zero hx]
      refine ConwaySmith.ext ?_ ?_
      · simp only [add_fst, add_snd, IsTwoPowOnAlgebra.mul_add, star_add]; abel
      · simp only [add_fst, add_snd, star_add, IsTwoPowOnAlgebra.mul_add]; abel
  add_smul_one_mul x y s := by
    have hxs_snd : (x + s • (1 : ConwaySmith A)).snd = x.snd := by simp
    by_cases hx : x.snd = 0
    · rw [mul_of_snd_eq_zero (hxs_snd.trans hx), mul_of_snd_eq_zero hx]
      refine ConwaySmith.ext ?_ ?_
      · simp [add_smul_one_mul]
      · simp [star_add, IsTwoPowOnAlgebra.star_smul, IsTwoPowOnAlgebra.star_one,
          add_smul_one_mul]
    · have hsb : star x.snd ≠ 0 := fun h ↦ hx (by simpa using congrArg star h)
      rw [mul_of_snd_ne_zero (by rw [hxs_snd]; exact hx), mul_of_snd_ne_zero hx, hxs_snd]
      refine ConwaySmith.ext ?_ ?_
      · simp only [add_fst, smul_fst, one_fst, add_smul_one_mul]; abel
      · simp only [add_snd, smul_snd, add_fst, smul_fst, one_fst, star_add,
          IsTwoPowOnAlgebra.star_smul, IsTwoPowOnAlgebra.star_one, add_smul_one_mul,
          IsTwoPowOnAlgebra.mul_add, IsTwoPowOnAlgebra.mul_smul_comm, star_star]
        rw [show star (star x.snd * (star x.snd⁻¹ * star y.snd)) = y.snd by
          rw [IsTwoPowOnAlgebra.star_inv, mul_inv_cancel_left₀ hsb, star_star]]; abel
  self_add_star x := by
    refine ConwaySmith.ext ?_ (by simp)
    simp only [add_fst, star_fst, smul_fst, one_fst, inner_def, one_snd, inner_zero_right,
      add_zero, self_add_star]
  star_mul_mul_left x y := by
    by_cases hx : x.snd = 0
    · refine ConwaySmith.ext ?_ ?_ <;> simp [hx, star_mul_mul_left, mul_star_mul_left]
    · have hnx : (star x).snd ≠ 0 := by simpa using neg_ne_zero.mpr hx
      have hsb : star x.snd ≠ 0 := fun h ↦ hx (by simpa using congrArg star h)
      rw [mul_of_snd_ne_zero hx, mul_of_snd_ne_zero hnx]
      set a := x.fst; set b := x.snd; set c := y.fst; set d := y.snd
      set u : A := star (star a * star (star b⁻¹ * star d))
      have hu_scale : (‖b‖ ^ 2) • star u = star a * star (b * star d) := by
        simpa only [u, star_star] using cs_twist_scale a b d hx
      refine ConwaySmith.ext ?_ ?_
      · simp only [star_fst, star_snd, star_neg, IsTwoPowOnAlgebra.neg_mul, sub_neg_eq_add,
          smul_fst, norm_sq_eq]
        rw [IsTwoPowOnAlgebra.mul_sub, star_mul_mul_left, star_add, star_star, star_star,
          ← IsTwoPowOnAlgebra.mul_add, mul_star_mul_left, IsTwoPowOnAlgebra.star_smul, star_add,
          star_star, smul_add, hu_scale, add_smul]
        abel
      · simp only [star_fst, star_snd, star_star, IsTwoPowOnAlgebra.inv_neg, star_neg,
          IsTwoPowOnAlgebra.neg_mul, smul_snd, norm_sq_eq]
        have hst_sum : star (star (star b * star c) + star (star b * u)) =
            star b * star c + star b * u := by rw [star_add, star_star, star_star]
        have hbinv_mul : star b⁻¹ * (star b * star c + star b * u) = star c + u := by
          rw [← IsTwoPowOnAlgebra.mul_add, IsTwoPowOnAlgebra.star_inv, inv_mul_cancel_left₀ hsb]
        have ha_u : a * star u = (‖a‖ ^ 2) • star (star b⁻¹ * star d) := by
          dsimp only [u]; rw [star_star, mul_star_mul_left]
        rw [hst_sum, hbinv_mul, star_add, star_star, IsTwoPowOnAlgebra.mul_neg,
          IsTwoPowOnAlgebra.mul_add, ha_u, star_neg, star_add, IsTwoPowOnAlgebra.star_smul,
          star_star, IsTwoPowOnAlgebra.mul_neg, IsTwoPowOnAlgebra.mul_add,
          IsTwoPowOnAlgebra.mul_smul_comm, IsTwoPowOnAlgebra.star_inv, mul_inv_cancel_left₀ hsb,
          star_neg, star_add, IsTwoPowOnAlgebra.star_smul, star_star, star_sub, star_star,
          IsTwoPowOnAlgebra.mul_sub, star_mul_mul_left, star_sub, IsTwoPowOnAlgebra.star_smul,
          star_star, add_smul]
        abel
  inner_mul_left_conj x y z := by
    by_cases hx : x.snd = 0
    · rw [mul_of_snd_eq_zero hx, mul_of_snd_eq_zero (by simp [hx]), inner_def, inner_def]
      simp only [star_fst, inner_mul_left_conj, star_star]
    · have hnx : (star x).snd ≠ 0 := by simpa using neg_ne_zero.mpr hx
      rw [mul_of_snd_ne_zero hx, mul_of_snd_ne_zero hnx, inner_def, inner_def]
      set a := x.fst; set b := x.snd; set c := y.fst; set d := y.snd
      set e := z.fst; set f := z.snd
      simp only [star_fst, star_snd, star_star, IsTwoPowOnAlgebra.inv_neg, star_neg,
        IsTwoPowOnAlgebra.neg_mul, IsTwoPowOnAlgebra.mul_neg, neg_neg, sub_neg_eq_add]
      rw [inner_sub_left, inner_add_left, inner_add_right, inner_add_right, inner_neg_right,
        inner_mul_left_conj a c e]
      have h2 : ⟪star (star b * star c), f⟫_ℝ = ⟪c, star (b * star f)⟫_ℝ := by
        rw [inner_star_left, inner_mul_left_conj, star_star, inner_star_left]
      have h3 : ⟪star (b * star d), e⟫_ℝ = ⟪d, star (star b * star e)⟫_ℝ := by
        rw [inner_star_left, inner_mul_left_conj, inner_star_left]
      have hstep : ∀ (w₁ w₂ v₁ v₂ : A),
          ⟪star (w₁ * star (w₂ * star (star b⁻¹ * star v₁))), v₂⟫_ℝ =
            (‖b‖ ^ 2)⁻¹ * ⟪b * star v₁, star (star w₂ * star (star w₁ * star v₂))⟫_ℝ :=
        fun w₁ w₂ v₁ v₂ ↦ by
          rw [inner_star_left, inner_mul_left_conj, inner_star_left, inner_mul_left_conj,
            inner_star_left, inv_eq, IsTwoPowOnAlgebra.star_smul, star_star,
            IsTwoPowOnAlgebra.smul_mul_assoc, real_inner_smul_left]
      have h4 : ⟪star (star b * star (star a * star (star b⁻¹ * star d))), f⟫_ℝ =
          ⟪d, star (star b * star (a * star (star b⁻¹ * star f)))⟫_ℝ := by
        rw [hstep (star b) (star a) d f]; conv_rhs => rw [real_inner_comm, hstep (star b) a f d]
        simp only [star_star]; congr 1
        rw [← inner_star_left, real_inner_comm, inner_mul_left_conj, inner_star_left]
      rw [h2, h3, h4]; ring

end DoublingStep

end ConwaySmith

/-! ### 4. The 16-ons `SixteenOnReal`, Conway--Smith laws, niners, and separation witnesses -/

/-- The real **16-ons** (`SixteenOnReal`), obtained as the Conway--Smith double of
`DivisionOctonionReal`. -/
abbrev SixteenOnReal : Type := ConwaySmith DivisionOctonionReal

namespace SixteenOnReal

open ConwaySmith

/-- Euclidean norm equality between a 16-on and its 16-coordinate `L²` tuple. -/
theorem norm_toLp_sixteen (x : SixteenOnReal) :
    ‖WithLp.toLp 2 (fun i : Fin 16 ↦
      if h : i.val < 8 then DivisionOctonionReal.linearIsometryEquivTuple x.fst ⟨i.val, h⟩
      else DivisionOctonionReal.linearIsometryEquivTuple x.snd ⟨i.val - 8, by omega⟩)‖ = ‖x‖ := by
  let e := DivisionOctonionReal.linearIsometryEquivTuple
  let f : Fin 16 → ℝ :=
    fun i ↦ if h : i.val < 8 then e x.fst ⟨i.val, h⟩ else e x.snd ⟨i.val - 8, by omega⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ConwaySmith.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have heq : (∑ i : Fin 16, ‖f i‖ ^ 2) = ∑ i : Fin (8 + 8), ‖f (finCongr rfl i)‖ ^ 2 :=
    Fintype.sum_equiv (finCongr rfl).symm _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_add]
  have h1 : (∑ k : Fin 8, ‖f (finCongr rfl (Fin.castAdd 8 k))‖ ^ 2) =
      ∑ k : Fin 8, ‖e x.fst k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by simp [f]
  have h2 : (∑ k : Fin 8, ‖f (finCongr rfl (Fin.natAdd 8 k))‖ ^ 2) =
      ∑ k : Fin 8, ‖e x.snd k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by simp [f]
  rw [h1, h2, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, e.norm_map, e.norm_map]

/-- **The sixteen-coordinate Euclidean model of `SixteenOnReal`**: coordinates `0..7` from
`x.fst` followed by coordinates `8..15` from `x.snd`, as a linear isometry equivalence with
`EuclideanSpace ℝ (Fin 16)`. -/
noncomputable def linearIsometryEquivTuple : SixteenOnReal ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 16) where
  toFun x := WithLp.toLp 2 fun i : Fin 16 ↦
    if h : i.val < 8 then DivisionOctonionReal.linearIsometryEquivTuple x.fst ⟨i.val, h⟩
    else DivisionOctonionReal.linearIsometryEquivTuple x.snd ⟨i.val - 8, by omega⟩
  invFun v :=
    ⟨DivisionOctonionReal.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 fun i : Fin 8 ↦ v (Fin.castAdd 8 i)),
      DivisionOctonionReal.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 fun i : Fin 8 ↦ v (Fin.natAdd 8 i))⟩
  map_add' x y := by
    ext i; simp only [PiLp.add_apply, add_fst, add_snd, map_add]; split_ifs <;> simp
  map_smul' r x := by
    ext i; simp only [PiLp.smul_apply, smul_fst, smul_snd, map_smul, RingHom.id_apply]
    split_ifs <;> simp
  left_inv x := by
    let e := DivisionOctonionReal.linearIsometryEquivTuple
    refine ConwaySmith.ext ?_ ?_ <;> apply e.injective <;> rw [e.apply_symm_apply] <;>
      ext i <;> simp [e]
  right_inv v := by
    let e := DivisionOctonionReal.linearIsometryEquivTuple
    ext i; simp only; split_ifs with hi
    · rw [e.apply_symm_apply]; rfl
    · rw [e.apply_symm_apply]; exact congrArg (fun j ↦ v.ofLp j) (Fin.ext (by simp; omega))
  norm_map' := norm_toLp_sixteen

@[simp, grind =] theorem linearIsometryEquivTuple_apply (x : SixteenOnReal) (i : Fin 16) :
    linearIsometryEquivTuple x i =
      if h : i.val < 8 then DivisionOctonionReal.linearIsometryEquivTuple x.fst ⟨i.val, h⟩
      else DivisionOctonionReal.linearIsometryEquivTuple x.snd ⟨i.val - 8, by omega⟩ := by
  exact Eq.trans rfl rfl

@[simp, grind =] theorem linearIsometryEquivTuple_symm_apply (v : EuclideanSpace ℝ (Fin 16)) :
    linearIsometryEquivTuple.symm v =
      ⟨DivisionOctonionReal.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 fun i : Fin 8 ↦ v (Fin.castAdd 8 i)),
        DivisionOctonionReal.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 fun i : Fin 8 ↦ v (Fin.natAdd 8 i))⟩ := by
  exact Eq.trans rfl rfl

/-- Conjugation on `SixteenOnReal` commutes with `ℝ`-scalar multiplication. -/
instance : StarModule ℝ SixteenOnReal where
  star_smul r x := by refine ConwaySmith.ext ?_ ?_ <;> simp [TauCeti.CayleyDickson.star_smul]

/-- **The real 16-ons are sixteen-dimensional.** -/
theorem finrank_eq_sixteen : Module.finrank ℝ SixteenOnReal = 16 := by
  rw [ConwaySmith.finrank_eq, DivisionOctonionReal.finrank_eq_eight]

private lemma mul_of_snd_ne_zero_eq {x y : SixteenOnReal} (hx : x.snd ≠ 0) :
    x * y = ⟨x.fst * y.fst - y.snd * star x.snd,
      y.fst * x.snd + (star x.fst * x.snd⁻¹) * (x.snd * y.snd)⟩ := by
  rw [mul_of_snd_ne_zero hx]; refine ConwaySmith.ext (by simp) ?_
  simp only [star_mul, star_star]; congr 1; rw [CayleyDickson.mul_inv_mul_mul_eq hx]

private lemma two_inner_one_eq_trace (x : SixteenOnReal) :
    2 * ⟪x, (1 : SixteenOnReal)⟫_ℝ = TauCeti.CayleyDickson.trace x.fst := by
  rw [inner_def, one_fst, one_snd, inner_zero_right, add_zero,
    TauCeti.CayleyDickson.real_inner_eq_re_mul_star, star_one, _root_.mul_one,
    TauCeti.CayleyDickson.trace_apply]

/-- Left multiplicative identity in `SixteenOnReal`: `1 * x = x`. -/
@[grind =] theorem one_mul (x : SixteenOnReal) : 1 * x = x := IsTwoPowOnAlgebra.one_mul x

/-- Right multiplicative identity in `SixteenOnReal`: `x * 1 = x`. -/
@[simp, grind =] theorem mul_one (x : SixteenOnReal) : x * 1 = x := IsTwoPowOnAlgebra.mul_one x

/-- Left absorbing zero in `SixteenOnReal`: `0 * x = 0`. -/
@[grind =] theorem zero_mul (x : SixteenOnReal) : 0 * x = 0 := IsTwoPowOnAlgebra.zero_mul x

/-- Right absorbing zero in `SixteenOnReal`: `x * 0 = 0`. -/
@[simp, grind =] theorem mul_zero (x : SixteenOnReal) : x * 0 = 0 := IsTwoPowOnAlgebra.mul_zero x

/-- Right norm conjugation identity in `SixteenOnReal`: `x * star x = (‖x‖ ^ 2) • 1`. -/
theorem self_mul_star (x : SixteenOnReal) : x * star x = (‖x‖ ^ 2) • 1 :=
  IsTwoPowOnAlgebra.self_mul_star x

/-- Left norm conjugation identity in `SixteenOnReal`: `star x * x = (‖x‖ ^ 2) • 1`. -/
theorem star_mul_self (x : SixteenOnReal) : star x * x = (‖x‖ ^ 2) • 1 :=
  IsTwoPowOnAlgebra.star_mul_self x

/-- **Multiplicativity of the Euclidean norm on `SixteenOnReal`**: `‖x * y‖ = ‖x‖ * ‖y‖`. -/
instance : NormMulClass SixteenOnReal := ⟨IsTwoPowOnAlgebra.norm_mul⟩

/-- Absence of zero divisors in `SixteenOnReal`, following immediately from `NormMulClass`. -/
instance : NoZeroDivisors SixteenOnReal := ⟨IsTwoPowOnAlgebra.eq_zero_or_eq_zero_of_mul_eq_zero⟩

/-- Left scalar associativity in `SixteenOnReal`: `(r • x) * y = r • (x * y)`. -/
theorem smul_mul_assoc (r : ℝ) (x y : SixteenOnReal) : (r • x) * y = r • (x * y) := by
  convert IsTwoPowOnAlgebra.smul_mul_assoc r x y

/-- Right scalar commutativity in `SixteenOnReal`: `x * (r • y) = r • (x * y)`. -/
theorem mul_smul_comm (r : ℝ) (x y : SixteenOnReal) : x * (r • y) = r • (x * y) := by
  convert IsTwoPowOnAlgebra.mul_smul_comm r x y

/-- Left scalar tower instance on `SixteenOnReal`. -/
instance : IsScalarTower ℝ SixteenOnReal SixteenOnReal where smul_assoc := smul_mul_assoc

/-- Right scalar commutativity instance on `SixteenOnReal`. -/
instance : SMulCommClass ℝ SixteenOnReal SixteenOnReal where
  smul_comm r x y := (mul_smul_comm r x y).symm

/-- Left distributivity in `SixteenOnReal`: `x * (y + z) = x * y + x * z`. -/
theorem mul_add (x y z : SixteenOnReal) : x * (y + z) = x * y + x * z := by
  convert IsTwoPowOnAlgebra.mul_add x y z

/-- Left negation homogeneity in `SixteenOnReal`: `(-x) * y = -(x * y)`. -/
@[simp, grind =] theorem neg_mul (x y : SixteenOnReal) : (-x) * y = -(x * y) :=
  IsTwoPowOnAlgebra.neg_mul x y

/-- Right negation homogeneity in `SixteenOnReal`: `x * (-y) = -(x * y)`. -/
@[simp, grind =] theorem mul_neg (x y : SixteenOnReal) : x * (-y) = -(x * y) :=
  IsTwoPowOnAlgebra.mul_neg x y

/-- Left distributivity over subtraction in `SixteenOnReal`: `x * (y - z) = x * y - x * z`. -/
theorem mul_sub (x y z : SixteenOnReal) : x * (y - z) = x * y - x * z :=
  IsTwoPowOnAlgebra.mul_sub x y z

/-- **Weak left linearity in `SixteenOnReal`**: `(x + s • 1) * y = x * y + s • y`. -/
theorem add_smul_one_mul (x y : SixteenOnReal) (s : ℝ) :
    (x + s • (1 : SixteenOnReal)) * y = x * y + s • y := by
  convert IsTwoPowOnAlgebra.add_smul_one_mul x y s

/-- **Weak right linearity in `SixteenOnReal`**: `x * (y + s • 1) = x * y + s • x`. -/
theorem mul_add_smul_one (x y : SixteenOnReal) (s : ℝ) :
    x * (y + s • (1 : SixteenOnReal)) = x * y + s • x :=
  IsTwoPowOnAlgebra.mul_add_smul_one x y s

/-- Uniqueness of left identity on `x ≠ 0` in `SixteenOnReal`: `e * x = x` implies `e = 1`. -/
theorem eq_one_of_mul_eq_self {e x : SixteenOnReal} (h : e * x = x) (hx : x ≠ 0) : e = 1 :=
  IsTwoPowOnAlgebra.eq_one_of_mul_eq_self h hx

/-- Uniqueness of right identity on `x ≠ 0` in `SixteenOnReal`: `x * e = x` implies `e = 1`. -/
theorem eq_one_of_self_mul_eq {e x : SixteenOnReal} (h : x * e = x) (hx : x ≠ 0) : e = 1 :=
  IsTwoPowOnAlgebra.eq_one_of_self_mul_eq h hx

/-- Inverse of `0` in `SixteenOnReal` is `0`. -/
@[simp, grind =] theorem inv_zero : (0 : SixteenOnReal)⁻¹ = 0 := IsTwoPowOnAlgebra.inv_zero

/-- Norm of the inverse in `SixteenOnReal`: `‖x⁻¹‖ = ‖x‖⁻¹`. -/
@[simp, grind =] theorem norm_inv (x : SixteenOnReal) : ‖x⁻¹‖ = ‖x‖⁻¹ :=
  IsTwoPowOnAlgebra.norm_inv x

/-- Conjugation commutes with inversion in `SixteenOnReal`: `star x⁻¹ = (star x)⁻¹`. -/
@[simp, grind =] theorem star_inv (x : SixteenOnReal) : star x⁻¹ = (star x)⁻¹ :=
  IsTwoPowOnAlgebra.star_inv x

/-- Inversion on `SixteenOnReal` is an involution: `(x⁻¹)⁻¹ = x`. -/
@[simp, grind =] theorem inv_inv₀ (x : SixteenOnReal) : (x⁻¹)⁻¹ = x :=
  IsTwoPowOnAlgebra.inv_inv₀ x

/-- Inversion on `SixteenOnReal` is injective. -/
theorem inv_injective : Function.Injective (Inv.inv : SixteenOnReal → SixteenOnReal) :=
  Function.Involutive.injective inv_inv₀

/-- Left inverse cancellation in `SixteenOnReal`: `x⁻¹ * x = 1` for `x ≠ 0`. -/
@[simp, grind =] theorem inv_mul_cancel₀ {x : SixteenOnReal} (hx : x ≠ 0) : x⁻¹ * x = 1 :=
  IsTwoPowOnAlgebra.inv_mul_cancel₀ hx

/-- Right inverse cancellation in `SixteenOnReal`: `x * x⁻¹ = 1` for `x ≠ 0`. -/
@[simp, grind =] theorem mul_inv_cancel₀ {x : SixteenOnReal} (hx : x ≠ 0) : x * x⁻¹ = 1 :=
  IsTwoPowOnAlgebra.mul_inv_cancel₀ hx

/-- Left inverse cancellation in `SixteenOnReal`: `star x * (x * y) = ‖x‖ ^ 2 • y`. -/
theorem star_mul_mul_left (x y : SixteenOnReal) : star x * (x * y) = (‖x‖ ^ 2) • y := by
  convert IsTwoPowOnAlgebra.star_mul_mul_left x y

/-- Conjugate left inverse cancellation in `SixteenOnReal`: `x * (star x * y) = ‖x‖ ^ 2 • y`. -/
theorem mul_star_mul_left (x y : SixteenOnReal) : x * (star x * y) = (‖x‖ ^ 2) • y := by
  convert IsTwoPowOnAlgebra.mul_star_mul_left x y

/-- Left inverse cancellation in `SixteenOnReal`: `x⁻¹ * (x * y) = y` for `x ≠ 0`. -/
@[simp, grind =] theorem inv_mul_cancel_left₀ {x : SixteenOnReal} (hx : x ≠ 0)
    (y : SixteenOnReal) : x⁻¹ * (x * y) = y :=
  IsTwoPowOnAlgebra.inv_mul_cancel_left₀ hx y

/-- Left inverse cancellation in `SixteenOnReal`: `x * (x⁻¹ * y) = y` for `x ≠ 0`. -/
@[simp, grind =] theorem mul_inv_cancel_left₀ {x : SixteenOnReal} (hx : x ≠ 0)
    (y : SixteenOnReal) : x * (x⁻¹ * y) = y :=
  IsTwoPowOnAlgebra.mul_inv_cancel_left₀ hx y

/-- Uniqueness of right inverse in `SixteenOnReal`: if `a * b = 1`, then `b = a⁻¹`. -/
theorem eq_inv_of_mul_eq_one_right {a b : SixteenOnReal} (h : a * b = 1) : b = a⁻¹ :=
  IsTwoPowOnAlgebra.eq_inv_of_mul_eq_one_right h

/-- Uniqueness of left inverse in `SixteenOnReal`: if `a * b = 1`, then `a = b⁻¹`. -/
theorem eq_inv_of_mul_eq_one_left {a b : SixteenOnReal} (h : a * b = 1) : a = b⁻¹ :=
  IsTwoPowOnAlgebra.eq_inv_of_mul_eq_one_left h

/-- Trace-conjugation identity in `SixteenOnReal`. -/
theorem self_add_star (x : SixteenOnReal) :
    x + star x = TauCeti.CayleyDickson.trace x.fst • (1 : SixteenOnReal) := by
  rw [IsTwoPowOnAlgebra.self_add_star, two_inner_one_eq_trace]

/-- **Rank-two quadratic law in `SixteenOnReal`**. -/
theorem mul_self (x : SixteenOnReal) :
    x * x = TauCeti.CayleyDickson.trace x.fst • x - (‖x‖ ^ 2) • (1 : SixteenOnReal) := by
  rw [IsTwoPowOnAlgebra.mul_self, two_inner_one_eq_trace]

/-- **Left alternativity in `SixteenOnReal`**: `x * (x * y) = (x * x) * y`. -/
theorem left_alternative (x y : SixteenOnReal) : x * (x * y) = (x * x) * y :=
  IsTwoPowOnAlgebra.left_alternative x y

/-- A 16-on `x : SixteenOnReal` is a **niner** if its coordinates `9..15` vanish. -/
def IsNiner (x : SixteenOnReal) : Prop :=
  ∀ i : Fin 16, 9 ≤ i.val → linearIsometryEquivTuple x i = 0

/-- Characterization of niners: `IsNiner x ↔ ∃ s : ℝ, x.snd = s • 1`. -/
theorem isNiner_iff_snd_eq_smul_one {x : SixteenOnReal} :
    IsNiner x ↔ ∃ s : ℝ, x.snd = s • (1 : DivisionOctonionReal) := by
  let e := DivisionOctonionReal.linearIsometryEquivTuple
  have h1k : ∀ k : Fin 8, 1 ≤ k.val → e (1 : DivisionOctonionReal) k = 0 := by
    intro k hk; fin_cases k <;> simp_all [e]
  constructor
  · intro hx
    refine ⟨x.snd.fst.re, e.injective ?_⟩
    ext k
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp [e]
    · have hxk := hx (Fin.natAdd 8 k) (by simp; omega)
      rw [linearIsometryEquivTuple_apply, dite_eq_right (fun h ↦ absurd h (by simp))] at hxk
      have hxk' : e x.snd k = 0 := by simpa [e, Fin.eta] using hxk
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, hxk', h1k k hk, MulZeroClass.mul_zero]
  · rintro ⟨s, hs⟩ i hi
    rw [linearIsometryEquivTuple_apply, dite_eq_right (fun h ↦ absurd h (by omega)), hs, map_smul,
      PiLp.smul_apply, smul_eq_mul, h1k ⟨i.val - 8, by omega⟩ (by simp; omega),
      MulZeroClass.mul_zero]

/-- Explicit characterization of niners: `IsNiner x ↔ x.snd = x.snd.fst.re • 1`. -/
@[grind =] theorem isNiner_iff_snd_eq {x : SixteenOnReal} :
    IsNiner x ↔ x.snd = x.snd.fst.re • (1 : DivisionOctonionReal) := by
  rw [isNiner_iff_snd_eq_smul_one]
  exact ⟨fun ⟨s, hs⟩ ↦ by simpa [show x.snd.fst.re = s by simp [hs]] using hs,
    fun h ↦ ⟨x.snd.fst.re, h⟩⟩

/-- Any 16-on with `x.snd = 0` is a niner. -/
theorem isNiner_of_snd_eq_zero {x : SixteenOnReal} (hx : x.snd = 0) : IsNiner x :=
  isNiner_iff_snd_eq_smul_one.mpr ⟨0, by simp [hx]⟩

/-- Any 16-on of the form `⟨a, s • 1⟩` is a niner. -/
theorem isNiner_snd_smul_one (a : DivisionOctonionReal) (s : ℝ) :
    IsNiner (⟨a, s • (1 : DivisionOctonionReal)⟩ : SixteenOnReal) :=
  isNiner_iff_snd_eq_smul_one.mpr ⟨s, rfl⟩

/-- `0 : SixteenOnReal` is a niner. -/
@[simp, grind =] theorem isNiner_zero : IsNiner 0 := isNiner_of_snd_eq_zero rfl

/-- `1 : SixteenOnReal` is a niner. -/
@[simp, grind =] theorem isNiner_one : IsNiner 1 := isNiner_of_snd_eq_zero rfl

/-- Sum of two niners is a niner. -/
theorem IsNiner.add {x y : SixteenOnReal} (hx : IsNiner x) (hy : IsNiner y) : IsNiner (x + y) :=
  isNiner_iff_snd_eq_smul_one.mpr
    ⟨_, by rw [add_snd, isNiner_iff_snd_eq.mp hx, isNiner_iff_snd_eq.mp hy, ← add_smul]⟩

/-- Negation of a niner is a niner. -/
theorem IsNiner.neg {x : SixteenOnReal} (hx : IsNiner x) : IsNiner (-x) :=
  isNiner_iff_snd_eq_smul_one.mpr ⟨_, by rw [neg_snd, isNiner_iff_snd_eq.mp hx, ← neg_smul]⟩

/-- Difference of two niners is a niner. -/
theorem IsNiner.sub {x y : SixteenOnReal} (hx : IsNiner x) (hy : IsNiner y) : IsNiner (x - y) :=
  (sub_eq_add_neg x y) ▸ hx.add hy.neg

/-- Scalar multiple of a niner is a niner. -/
theorem IsNiner.smul (r : ℝ) {x : SixteenOnReal} (hx : IsNiner x) : IsNiner (r • x) :=
  isNiner_iff_snd_eq_smul_one.mpr ⟨_, by rw [smul_snd, isNiner_iff_snd_eq.mp hx, smul_smul]⟩

/-- Conjugate of a niner is a niner. -/
theorem IsNiner.star {x : SixteenOnReal} (hx : IsNiner x) : IsNiner (star x) :=
  isNiner_iff_snd_eq_smul_one.mpr ⟨_, by rw [star_snd, isNiner_iff_snd_eq.mp hx, ← neg_smul]⟩

/-- Inverse of a niner is a niner. -/
theorem IsNiner.inv {x : SixteenOnReal} (hx : IsNiner x) : IsNiner x⁻¹ := by
  rw [inv_def]; exact hx.star.smul _

/-- The `9`-dimensional `ℝ`-submodule of niners in `SixteenOnReal`. -/
def ninerSubmodule : Submodule ℝ SixteenOnReal where
  carrier := {x | IsNiner x}; add_mem' := IsNiner.add; zero_mem' := isNiner_zero
  smul_mem' _ _ h := h.smul _

@[simp, grind =] theorem mem_ninerSubmodule {x : SixteenOnReal} :
    x ∈ ninerSubmodule ↔ IsNiner x := Iff.rfl

private noncomputable def ninerLinearEquiv : ninerSubmodule ≃ₗ[ℝ] DivisionOctonionReal × ℝ where
  toFun x := (x.1.fst, x.1.snd.fst.re)
  invFun p := ⟨⟨p.1, p.2 • (1 : DivisionOctonionReal)⟩, isNiner_snd_smul_one p.1 p.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv x := by ext1; exact ConwaySmith.ext rfl (isNiner_iff_snd_eq.mp x.2).symm
  right_inv p := by ext <;> simp

/-- **The niner subspace of `SixteenOnReal` has real dimension `9`.** -/
theorem finrank_ninerSubmodule : Module.finrank ℝ ninerSubmodule = 9 := by
  rw [ninerLinearEquiv.finrank_eq, Module.finrank_prod, DivisionOctonionReal.finrank_eq_eight,
    Module.finrank_self]

private lemma mul_of_isNiner_right {x : SixteenOnReal} (hx : IsNiner x) (y : SixteenOnReal) :
    y * x = ⟨y.fst * x.fst - x.snd.fst.re • star y.snd,
      x.fst * y.snd + x.snd.fst.re • star y.fst⟩ := by
  obtain ⟨s, hs⟩ := isNiner_iff_snd_eq_smul_one.mp hx
  rw [show x.snd.fst.re = s by simp [hs]]
  by_cases hy : y.snd = 0
  · refine ConwaySmith.ext ?_ ?_ <;> simp [hy, hs, _root_.mul_smul_comm]
  · rw [mul_of_snd_ne_zero hy]; refine ConwaySmith.ext ?_ ?_
    · simp [hs, TauCeti.CayleyDickson.star_smul, _root_.mul_smul_comm]
    · simp only [hs, TauCeti.CayleyDickson.star_smul, star_one, _root_.mul_smul_comm,
        _root_.mul_one, star_mul, star_star,
        TauCeti.CayleyDickson.inv_mul_cancel_right₀ (star y.fst) hy]

private lemma mul_of_isNiner_left {x : SixteenOnReal} (hx : IsNiner x) (y : SixteenOnReal) :
    x * y = ⟨x.fst * y.fst - x.snd.fst.re • y.snd,
      x.snd.fst.re • y.fst + star x.fst * y.snd⟩ := by
  obtain ⟨s, hs⟩ := isNiner_iff_snd_eq_smul_one.mp hx
  rw [show x.snd.fst.re = s by simp [hs]]
  by_cases hs0 : s = 0
  · refine ConwaySmith.ext ?_ ?_ <;> simp [show x.snd = 0 by rw [hs, hs0, zero_smul], hs0]
  · have h1 : (1 : DivisionOctonionReal) ≠ 0 :=
      fun h ↦ _root_.one_ne_zero (congrArg (fun w : DivisionOctonionReal ↦ w.fst.re) h)
    have h1inv : (1 : DivisionOctonionReal)⁻¹ = 1 := by simp [TauCeti.CayleyDickson.inv_def]
    rw [mul_of_snd_ne_zero_eq (by rw [hs]; exact smul_ne_zero hs0 h1)]; refine ConwaySmith.ext ?_ ?_
    · simp [hs, TauCeti.CayleyDickson.star_smul, _root_.mul_smul_comm]
    · simp [hs, CayleyDickson.inv_smul, h1inv, _root_.smul_mul_assoc, _root_.mul_smul_comm,
        smul_smul, hs0]

/-- **Right distributivity over addition when the right factor is a niner**. -/
theorem add_mul_of_isNiner_right {x : SixteenOnReal} (hx : IsNiner x) (y z : SixteenOnReal) :
    (y + z) * x = y * x + z * x := by
  rw [mul_of_isNiner_right hx (y + z), mul_of_isNiner_right hx y, mul_of_isNiner_right hx z]
  refine ConwaySmith.ext ?_ ?_ <;> simp [_root_.add_mul, _root_.mul_add, smul_add] <;> abel

/-- **Right distributivity over subtraction when the right factor is a niner**. -/
theorem sub_mul_of_isNiner_right {x : SixteenOnReal} (hx : IsNiner x) (y z : SixteenOnReal) :
    (y - z) * x = y * x - z * x := by
  rw [sub_eq_add_neg, add_mul_of_isNiner_right hx, neg_mul, ← sub_eq_add_neg]

/-- **Right distributivity over addition when both left factors are niners**. -/
theorem add_mul_of_isNiner_left {y z : SixteenOnReal} (hy : IsNiner y) (hz : IsNiner z)
    (x : SixteenOnReal) : (y + z) * x = y * x + z * x := by
  rw [mul_of_isNiner_left (hy.add hz) x, mul_of_isNiner_left hy x, mul_of_isNiner_left hz x]
  refine ConwaySmith.ext ?_ ?_ <;> simp [_root_.add_mul, add_smul] <;> abel

/-- **Right distributivity over subtraction when both left factors are niners**. -/
theorem sub_mul_of_isNiner_left {y z : SixteenOnReal} (hy : IsNiner y) (hz : IsNiner z)
    (x : SixteenOnReal) : (y - z) * x = y * x - z * x := by
  rw [sub_eq_add_neg, add_mul_of_isNiner_left hy hz.neg, neg_mul, ← sub_eq_add_neg]

/-- **Failure of general right distributivity in `SixteenOnReal`**. -/
theorem exists_add_mul_ne : ∃ y z x : SixteenOnReal, (y + z) * x ≠ y * x + z * x := by
  let e₁ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
  let e₂ : DivisionOctonionReal := ⟨⟨0, 0, 1, 0⟩, 0⟩; let e₄ : DivisionOctonionReal := ⟨0, 1⟩
  let y : SixteenOnReal := ⟨0, e₄⟩; let z : SixteenOnReal := ⟨e₁, 0⟩
  let x : SixteenOnReal := ⟨0, e₂⟩
  refine ⟨y, z, x, fun h ↦ ?_⟩
  have he4 : e₄ ≠ 0 :=
    fun h0 ↦ _root_.one_ne_zero (congrArg (fun w : DivisionOctonionReal ↦ w.snd.re) h0)
  have he4_inv : e₄⁻¹ = ⟨0, -1⟩ := by
    rw [TauCeti.CayleyDickson.inv_def]
    ext <;> simp [e₄, TauCeti.CayleyDickson.normSq_def, Quaternion.normSq_def']
  have h1 : ((y + z) * x).snd.fst.imK = 1 := by
    have hys : (y + z).snd = e₄ := by simp [y, z]
    rw [mul_of_snd_ne_zero (by rw [hys]; exact he4)]
    simp only [y, z, x, ConwaySmith.add_fst, zero_add, hys, he4_inv]; simp [e₁, e₂, e₄]
  have h2 : (y * x + z * x).snd.fst.imK = -1 := by
    simp only [ConwaySmith.add_snd, mul_of_snd_ne_zero (by simp [y, he4] : y.snd ≠ 0),
      mul_of_snd_eq_zero (rfl : z.snd = 0)]
    simp [y, z, x, e₁, e₂, e₄]
  linarith [congrArg (fun w : SixteenOnReal ↦ w.snd.fst.imK) h]

/-- **Failure of right alternativity in `SixteenOnReal`**. -/
theorem exists_mul_mul_self_ne : ∃ x y : SixteenOnReal, (x * y) * y ≠ x * (y * y) := by
  let e₁ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
  let e₂ : DivisionOctonionReal := ⟨⟨0, 0, 1, 0⟩, 0⟩; let e₄ : DivisionOctonionReal := ⟨0, 1⟩
  let e₅ : DivisionOctonionReal := ⟨0, ⟨0, 1, 0, 0⟩⟩
  let e₆ : DivisionOctonionReal := ⟨0, ⟨0, 0, 1, 0⟩⟩
  let x : SixteenOnReal := ⟨0, e₄⟩; let y : SixteenOnReal := ⟨e₁, e₂⟩
  refine ⟨x, y, fun h ↦ ?_⟩
  have he4 : e₄ ≠ 0 :=
    fun h0 ↦ _root_.one_ne_zero (congrArg (fun w : DivisionOctonionReal ↦ w.snd.re) h0)
  have he5 : e₅ ≠ 0 :=
    fun h0 ↦ _root_.one_ne_zero (congrArg (fun w : DivisionOctonionReal ↦ w.snd.imI) h0)
  have hxy : x * y = ⟨e₆, e₅⟩ := by
    rw [mul_of_snd_ne_zero (by simp [x, he4])]; ext <;> simp [x, y, e₁, e₂, e₄, e₅, e₆]
  have hyy : y * y = (-2 : ℝ) • (1 : SixteenOnReal) := by
    rw [mul_self, show TauCeti.CayleyDickson.trace y.fst = 0 by simp [y, e₁]]
    have hn : ‖y‖ ^ 2 = 2 := by
      rw [ConwaySmith.norm_sq_eq, TauCeti.CayleyDickson.norm_sq_eq_normSq,
        TauCeti.CayleyDickson.norm_sq_eq_normSq]
      simp only [y, e₁, e₂, TauCeti.CayleyDickson.normSq_def, Quaternion.normSq_def',
        Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]
      norm_num
    rw [hn, zero_smul, zero_sub, neg_smul]
  have h1 : ((x * y) * y).fst.snd.imK = 2 := by
    have : (⟨e₆, e₅⟩ * y : SixteenOnReal).fst.snd.imK = 1 + 1 := by
      rw [mul_of_snd_ne_zero (by simp [he5])]; simp [y, e₁, e₂, e₅, e₆]
    rw [hxy, this]; norm_num
  have h2 : (x * (y * y)).fst.snd.imK = 0 := by rw [hyy, mul_smul_comm, mul_one]; simp [x]
  linarith [congrArg (fun w : SixteenOnReal ↦ w.fst.snd.imK) h]

end SixteenOnReal

/-! ### 5. The $2^n$-ons `TwoPowOnReal n` and Smith's ten properties -/

/-- The $2^n$-dimensional real **Conway--Smith $2^n$-on algebra** `TwoPowOnReal n`, defined
recursively by `TwoPowOnReal 0 = ℝ` and `TwoPowOnReal (n + 1) = ConwaySmith (TwoPowOnReal n)`. -/
@[expose] def TwoPowOnReal : ℕ → Type
  | 0 => ℝ
  | n + 1 => ConwaySmith (TwoPowOnReal n)

namespace TwoPowOnReal

/-- Recursive `NormedAddCommGroup` instance on `TwoPowOnReal n`. -/
noncomputable instance instNormedAddCommGroup : ∀ n, NormedAddCommGroup (TwoPowOnReal n)
  | 0 => inferInstanceAs (NormedAddCommGroup ℝ)
  | n + 1 =>
    let _ := instNormedAddCommGroup n
    (inferInstance : NormedAddCommGroup (ConwaySmith (TwoPowOnReal n)))

/-- Recursive `One` instance on `TwoPowOnReal n`. -/
noncomputable instance instOne : ∀ n, One (TwoPowOnReal n)
  | 0 => inferInstanceAs (One ℝ)
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instOne n
    (inferInstance : One (ConwaySmith (TwoPowOnReal n)))

/-- Recursive `InnerProductSpace ℝ` instance on `TwoPowOnReal n`. -/
noncomputable instance instInnerProductSpace : ∀ n, InnerProductSpace ℝ (TwoPowOnReal n)
  | 0 => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instInnerProductSpace n
    (inferInstance : InnerProductSpace ℝ (ConwaySmith (TwoPowOnReal n)))

/-- Recursive `StarAddMonoid` instance on `TwoPowOnReal n`. -/
noncomputable instance instStarAddMonoid : ∀ n, StarAddMonoid (TwoPowOnReal n)
  | 0 => inferInstanceAs (StarAddMonoid ℝ)
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instStarAddMonoid n
    (inferInstance : StarAddMonoid (ConwaySmith (TwoPowOnReal n)))

/-- Recursive `NormedStarGroup` instance on `TwoPowOnReal n`. -/
noncomputable instance instNormedStarGroup : ∀ n, NormedStarGroup (TwoPowOnReal n)
  | 0 => inferInstanceAs (NormedStarGroup ℝ)
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instStarAddMonoid n; let _ := instNormedStarGroup n
    (inferInstance : NormedStarGroup (ConwaySmith (TwoPowOnReal n)))

/-- Recursive `NormOneClass` instance on `TwoPowOnReal n`. -/
noncomputable instance instNormOneClass : ∀ n, NormOneClass (TwoPowOnReal n)
  | 0 => inferInstanceAs (NormOneClass ℝ)
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instOne n; let _ := instNormOneClass n
    (inferInstance : NormOneClass (ConwaySmith (TwoPowOnReal n)))

/-- Recursive `Inv` instance on `TwoPowOnReal n`. -/
noncomputable instance instInv : ∀ n, Inv (TwoPowOnReal n)
  | 0 => inferInstanceAs (Inv ℝ)
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instInnerProductSpace n
    let _ := instStarAddMonoid n; (inferInstance : Inv (ConwaySmith (TwoPowOnReal n)))

/-- Recursive `Mul` instance on `TwoPowOnReal n`. -/
noncomputable instance instMul : ∀ n, Mul (TwoPowOnReal n)
  | 0 => inferInstanceAs (Mul ℝ)
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instStarAddMonoid n; let _ := instMul n
    let _ := instInv n; (inferInstance : Mul (ConwaySmith (TwoPowOnReal n)))

/-- Recursive `IsTwoPowOnAlgebra` instance on `TwoPowOnReal n` for every `n : ℕ`. -/
instance instIsTwoPowOnAlgebra : ∀ n, ConwaySmith.IsTwoPowOnAlgebra (TwoPowOnReal n)
  | 0 => ConwaySmith.instIsTwoPowOnAlgebraReal
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instInnerProductSpace n; let _ := instOne n
    let _ := instStarAddMonoid n; let _ := instNormedStarGroup n; let _ := instMul n
    let _ := instInv n; let _ := instNormOneClass n; let _ := instIsTwoPowOnAlgebra n
    (inferInstance : ConwaySmith.IsTwoPowOnAlgebra (ConwaySmith (TwoPowOnReal n)))

/-- Multiplicative norm instance on `TwoPowOnReal n` for every `n : ℕ`. -/
instance instNormMulClass (n : ℕ) : NormMulClass (TwoPowOnReal n) :=
  ⟨ConwaySmith.IsTwoPowOnAlgebra.norm_mul⟩

/-- Absence of zero divisors on `TwoPowOnReal n` for every `n : ℕ`. -/
instance instNoZeroDivisors (n : ℕ) : NoZeroDivisors (TwoPowOnReal n) :=
  ⟨ConwaySmith.IsTwoPowOnAlgebra.eq_zero_or_eq_zero_of_mul_eq_zero⟩

/-- Conjugation commutes with `ℝ`-scalar multiplication on `TwoPowOnReal n`. -/
instance instStarModule (n : ℕ) : StarModule ℝ (TwoPowOnReal n) :=
  ⟨fun r x ↦ by simpa only [star_trivial] using ConwaySmith.IsTwoPowOnAlgebra.star_smul r x⟩

/-- `TwoPowOnReal n` is a free `ℝ`-module for every `n : ℕ`. -/
instance instModuleFree : ∀ n, Module.Free ℝ (TwoPowOnReal n)
  | 0 => Module.Free.self ℝ
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instInnerProductSpace n; let _ := instModuleFree n
    (inferInstance : Module.Free ℝ (ConwaySmith (TwoPowOnReal n)))

/-- `TwoPowOnReal n` is a finitely generated `ℝ`-module for every `n : ℕ`. -/
instance instModuleFinite : ∀ n, Module.Finite ℝ (TwoPowOnReal n)
  | 0 => Module.Finite.self ℝ
  | n + 1 =>
    let _ := instNormedAddCommGroup n; let _ := instInnerProductSpace n; let _ := instModuleFinite n
    (inferInstance : Module.Finite ℝ (ConwaySmith (TwoPowOnReal n)))

/-- **Real dimension of the $2^n$-ons**: `Module.finrank ℝ (TwoPowOnReal n) = 2 ^ n`. -/
theorem finrank_eq (n : ℕ) : Module.finrank ℝ (TwoPowOnReal n) = 2 ^ n := by
  induction n with
  | zero => exact Module.finrank_self ℝ
  | succ m ih =>
    change Module.finrank ℝ (ConwaySmith (TwoPowOnReal m)) = 2 ^ (m + 1)
    rw [ConwaySmith.finrank_eq, ih, pow_succ']

/-- **Smith's Ten Properties of the $2^n$-ons (Smith 2004, Theorem 15)** for all `n : ℕ`. -/
theorem smith_ten_properties (n : ℕ) (x y z : TwoPowOnReal n) (s : ℝ) :
    ((1 * x = x ∧ x * 1 = x) ∧
      ∀ e : TwoPowOnReal n, (∀ w, e * w = w ∧ w * e = w) → e = 1) ∧
    ((0 + x = x ∧ x + 0 = x ∧ 0 * x = 0 ∧ x * 0 = 0) ∧
      ∀ z₀ : TwoPowOnReal n, (∀ w, z₀ + w = w ∧ w + z₀ = w) → z₀ = 0) ∧
    (x + y = y + x ∧ (x + y) + z = x + (y + z) ∧ x + (-x) = 0 ∧ x - x = 0) ∧
    (x * star x = (‖x‖ ^ 2) • (1 : TwoPowOnReal n) ∧
      star x * x = (‖x‖ ^ 2) • (1 : TwoPowOnReal n) ∧
      ‖x‖ ^ 2 * ‖y‖ ^ 2 = ‖x * y‖ ^ 2 ∧ ‖x * y‖ = ‖x‖ * ‖y‖) ∧
    (s • (x * y) = (s • x) * y ∧ (s • x) * y = (x * (s • (1 : TwoPowOnReal n))) * y ∧
      (s • x) * y = x * (s • y) ∧ x * (s • y) = x * (y * (s • (1 : TwoPowOnReal n)))) ∧
    ((x + s • (1 : TwoPowOnReal n)) * y = x * y + s • y ∧
      x * (y + s • (1 : TwoPowOnReal n)) = x * y + s • x) ∧
    (x * (y + z) = x * y + x * z) ∧
    ((x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x ∧ star x⁻¹ = (star x)⁻¹) ∧
      (x ≠ 0 → x⁻¹ * x = 1 ∧ x * x⁻¹ = 1 ∧
        ∀ u : TwoPowOnReal n, u * x = 1 ∨ x * u = 1 → u = x⁻¹)) ∧
    (x * (x * y) = (x * x) * y) ∧
    (x ≠ 0 → x * (x⁻¹ * y) = y ∧ x⁻¹ * (x * y) = y) :=
  ConwaySmith.IsTwoPowOnAlgebra.smith_ten_properties x y z s

end TwoPowOnReal

end

end PaperLib
