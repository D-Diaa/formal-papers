module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Invertible.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Taylor-Wiles Pseudorepresentations and Cayley-Hamilton Trace Kernels

This module develops the algebraic theory of Taylor-Wiles pseudorepresentations on monoids,
groups, and associative algebras over arbitrary commutative rings, together with recovered
quadratic determinants, Cayley-Hamilton trace kernels, general degree-`d` Frobenius-Amitsur
identities, character-sum traces, and concrete sharpness counterexamples.

## Main declarations

* `GaloisRepresentations.TaylorWilesTrace.CentralTrace`: central functions `T : G → R` on a
  monoid `G` valued in a commutative ring `R`, satisfying `T (x * y) = T (y * x)`.
* `GaloisRepresentations.TaylorWilesTrace.DegreeOnePseudorep`: degree-one Taylor-Wiles
  pseudorepresentations `T : G → R`, equipped with equivalence `equivMonoidHom` to `G →* R`,
  pullback, base change, character twist, `trivialDegreeOne`, `ofMonoidHom`, and
  `permSignDegreeOne`.
* `GaloisRepresentations.TaylorWilesTrace.QuadraticPseudorep`: degree-two Taylor-Wiles
  pseudorepresentations satisfying `trace 1 = 2`, centrality, and `frob_three`, together with
  recovered 2-scaled determinant `twoQuadDet`, unscaled determinant `quadDet`, true
  multiplicativity `two_mul_twoQuadDet_mul`, the quadratic Cayley-Hamilton trace relation
  `cayley_hamilton_trace`, discriminant `quadDiscr`, functoriality, twists, `sumOfTwoChars`,
  and `ofMatrixTwoRep`.
* `GaloisRepresentations.TaylorWilesTrace.AlgebraQuadraticTrace`: `R`-linear degree-two
  Taylor-Wiles traces on an `R`-algebra `A` and their formal Cayley-Hamilton elements.
* `GaloisRepresentations.TaylorWilesTrace.traceKernel` and `traceKernelSubmodule`: the two-sided
  Cayley-Hamilton trace kernel ideal `{a : A | ∀ x y : A, T (x * a * y) = 0}` and descended
  quotient trace functional `quotientTraceLinearMap`.
* `GaloisRepresentations.TaylorWilesTrace.frobPoly`, `DegreeDPseudorep`, and
  `CharSumPseudorep`: recursive `(d + 1)`-variable Frobenius-Amitsur trace polynomials, general
  degree-`d` pseudorepresentations, permutation-invariant character sums, `newtonPowerTrace`,
  and multiplicative trace faithfulness `IsTraceFaithful`.
* Sharpness counterexamples: `scaled_matrix_trace_not_quadratic_pseudorep`,
  `char_two_trace_collision_distinct_dets`, `char_two_unipotent_trace_collision`,
  `noncentral_entry_fails_comm`, and `degree_three_char_sum_not_quadratic_pseudorep`.

## Source correspondence

* G. Chenevier and M. Harris (2013), *Construction of automorphic Galois representations, II*,
  Cambridge J. Math. 1, 53--73, Section 1.
* R. Taylor (1991), *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63, 281--332.
* J. Bellaiche and G. Chenevier (2009), *Families of Galois representations and Selmer groups*,
  Asterisque 324, Chapter 1.
-/

@[expose] public section

namespace GaloisRepresentations.TaylorWilesTrace

/-! ### Central functions and degree-one pseudorepresentations -/

/-- A central trace function on a monoid `G` valued in a commutative ring `R`, satisfying
`trace (x * y) = trace (y * x)` for all `x, y : G`. -/
structure CentralTrace (G R : Type*) [Monoid G] [CommRing R] where
  /-- Underlying trace evaluation map `G → R`. -/
  trace : G → R
  /-- Centrality on products: `trace (x * y) = trace (y * x)`. -/
  trace_comm : ∀ x y : G, trace (x * y) = trace (y * x)

namespace CentralTrace

variable {G H R S : Type*} [Monoid G] [Monoid H] [CommRing R] [CommRing S]

/-- Two central trace functions are equal if and only if they agree pointwise on `G`. -/
theorem ext {T₁ T₂ : CentralTrace G R} (h : ∀ g : G, T₁.trace g = T₂.trace g) : T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only [mk.injEq]
  exact funext h

/-- Cyclic invariance of a central trace on triple products `x * y * z`. -/
theorem trace_mul_three_cycle (T : CentralTrace G R) (x y z : G) :
    T.trace (x * y * z) = T.trace (y * z * x) := by
  rw [mul_assoc, T.trace_comm, mul_assoc]

/-- Cyclic invariance of a central trace on quadruple products `w * x * y * z`. -/
theorem trace_mul_four_cycle (T : CentralTrace G R) (w x y z : G) :
    T.trace (w * x * y * z) = T.trace (x * y * z * w) := by
  have hassoc : w * x * y * z = w * (x * y * z) := by
    rw [mul_assoc (w * x) y z, mul_assoc w x (y * z), ← mul_assoc x y z]
  rw [hassoc, T.trace_comm w (x * y * z)]

/-- Square-commutation identity `trace ((x * y) * (x * y)) = trace ((y * x) * (y * x))`. -/
theorem trace_mul_self_comm (T : CentralTrace G R) (x y : G) :
    T.trace ((x * y) * (x * y)) = T.trace ((y * x) * (y * x)) := by
  calc
    T.trace ((x * y) * (x * y)) = T.trace (x * (y * (x * y))) := by rw [mul_assoc]
    _ = T.trace ((y * (x * y)) * x) := T.trace_comm x (y * (x * y))
    _ = T.trace ((y * x) * (y * x)) := by rw [← mul_assoc, ← mul_assoc]

/-- Conjugation invariance `trace (g * x * g⁻¹) = trace x` on any group. -/
theorem trace_conj {Γ : Type*} [Group Γ] (T : CentralTrace Γ R) (g x : Γ) :
    T.trace (g * x * g⁻¹) = T.trace x := by
  calc
    T.trace (g * x * g⁻¹) = T.trace (g⁻¹ * (g * x)) := T.trace_comm (g * x) g⁻¹
    _ = T.trace ((g⁻¹ * g) * x) := by rw [← mul_assoc]
    _ = T.trace x := by rw [inv_mul_cancel, one_mul]

/-- Pointwise sum of two central traces. -/
def add (T₁ T₂ : CentralTrace G R) : CentralTrace G R where
  trace g := T₁.trace g + T₂.trace g
  trace_comm x y := by rw [T₁.trace_comm, T₂.trace_comm]

/-- Scalar multiple `r • T` of a central trace by `r : R`. -/
def smul (r : R) (T : CentralTrace G R) : CentralTrace G R where
  trace g := r * T.trace g
  trace_comm x y := by rw [T.trace_comm]

/-- Pullback of a central trace along `φ : H →* G`. -/
def comap (φ : H →* G) (T : CentralTrace G R) : CentralTrace H R where
  trace h := T.trace (φ h)
  trace_comm x y := by rw [map_mul, map_mul, T.trace_comm]

/-- Pushforward of a central trace along `f : R →+* S`. -/
def map (f : R →+* S) (T : CentralTrace G R) : CentralTrace G S where
  trace g := f (T.trace g)
  trace_comm x y := by rw [T.trace_comm]

/-- Twist of a central trace `T` by a multiplicative character `χ : G →* R`. -/
def twist (χ : G →* R) (T : CentralTrace G R) : CentralTrace G R where
  trace g := χ g * T.trace g
  trace_comm x y := by rw [map_mul, map_mul, mul_comm (χ x) (χ y), T.trace_comm]

/-- Addition instance on `CentralTrace G R`. -/
instance instAdd : Add (CentralTrace G R) := ⟨add⟩

/-- Scalar multiplication instance of `R` on `CentralTrace G R`. -/
instance instSMulScalar : SMul R (CentralTrace G R) := ⟨smul⟩

/-- Character-twist action `(χ • T) g = χ g * T g` of `G →* R` on `CentralTrace G R`. -/
instance instSMulChar : SMul (G →* R) (CentralTrace G R) := ⟨twist⟩

/-- Multiplicative action of characters `G →* R` on `CentralTrace G R` via twisting. -/
instance instMulActionChar : MulAction (G →* R) (CentralTrace G R) where
  one_smul T := ext fun g ↦ one_mul (T.trace g)
  mul_smul χ₁ χ₂ T := ext fun g ↦ mul_assoc (χ₁ g) (χ₂ g) (T.trace g)

end CentralTrace

/-- A degree-one Taylor-Wiles pseudorepresentation `T : G → R` on a monoid `G` over a
commutative ring `R`, defined by normalization `trace 1 = 1` and the two-variable
Frobenius-Amitsur relation `trace (x * y) - trace x * trace y = 0`. -/
structure DegreeOnePseudorep (G R : Type*) [Monoid G] [CommRing R] where
  /-- Underlying trace function `G → R`. -/
  trace : G → R
  /-- Normalization at the identity: `trace 1 = 1`. -/
  trace_one : trace 1 = 1
  /-- Two-variable Frobenius-Amitsur relation `trace (x * y) - trace x * trace y = 0`. -/
  frob_two : ∀ x y : G, trace (x * y) - trace x * trace y = 0

namespace DegreeOnePseudorep

section CentralAndDegreeOne

variable {G H K R S T₀ : Type*} [Monoid G] [Monoid H] [Monoid K]
  [CommRing R] [CommRing S] [CommRing T₀]

/-- Extensionality for degree-one pseudorepresentations. -/
theorem ext {T₁ T₂ : DegreeOnePseudorep G R} (h : ∀ g : G, T₁.trace g = T₂.trace g) :
    T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only [mk.injEq]
  exact funext h

/-- Strict multiplicativity `T.trace (x * y) = T.trace x * T.trace y`. -/
theorem trace_mul (T : DegreeOnePseudorep G R) (x y : G) :
    T.trace (x * y) = T.trace x * T.trace y :=
  sub_eq_zero.mp (T.frob_two x y)

/-- Centrality `T.trace (x * y) = T.trace (y * x)` derived from `frob_two` and commutativity. -/
theorem trace_comm (T : DegreeOnePseudorep G R) (x y : G) :
    T.trace (x * y) = T.trace (y * x) := by
  rw [T.trace_mul, T.trace_mul, mul_comm]

/-- Power-compatibility `T.trace (x ^ n) = T.trace x ^ n` for any `n : ℕ`. -/
theorem trace_pow (T : DegreeOnePseudorep G R) (x : G) (n : ℕ) :
    T.trace (x ^ n) = T.trace x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, T.trace_one]
  | succ k ih => rw [pow_succ, pow_succ, T.trace_mul, ih]

/-- Underlying central trace associated to a degree-one pseudorepresentation. -/
def toCentralTrace (T : DegreeOnePseudorep G R) : CentralTrace G R where
  trace := T.trace
  trace_comm := T.trace_comm

/-- Canonical monoid homomorphism `G →* R` extracted from a degree-one pseudorepresentation. -/
def toMonoidHom (T : DegreeOnePseudorep G R) : G →* R where
  toFun := T.trace
  map_one' := T.trace_one
  map_mul' := T.trace_mul

/-- Ground producer: any monoid homomorphism `χ : G →* R` defines a degree-one Taylor-Wiles
pseudorepresentation. -/
def ofMonoidHom (χ : G →* R) : DegreeOnePseudorep G R where
  trace := χ
  trace_one := map_one χ
  frob_two x y := by rw [map_mul, sub_self]

/-- Pointwise evaluation of `ofMonoidHom χ`. -/
@[scoped simp]
theorem ofMonoidHom_trace (χ : G →* R) (g : G) :
    (ofMonoidHom χ).trace g = χ g := rfl

/-- Canonical bijection between degree-one Taylor-Wiles pseudorepresentations `G → R` and
multiplicative monoid homomorphisms `G →* R`. -/
def equivMonoidHom : DegreeOnePseudorep G R ≃ (G →* R) where
  toFun := toMonoidHom
  invFun := ofMonoidHom
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := MonoidHom.ext fun _ ↦ rfl

/-- Ground producer: the trivial degree-one pseudorepresentation `g ↦ 1`. -/
def trivialDegreeOne : DegreeOnePseudorep G R where
  trace _ := 1
  trace_one := rfl
  frob_two _ _ := by ring

/-- Pointwise evaluation of `trivialDegreeOne`. -/
@[scoped simp]
theorem trivialDegreeOne_trace (g : G) :
    (trivialDegreeOne (G := G) (R := R)).trace g = 1 := rfl

/-- Pullback of a degree-one pseudorepresentation along a monoid homomorphism `φ : H →* G`. -/
def comap (φ : H →* G) (T : DegreeOnePseudorep G R) : DegreeOnePseudorep H R where
  trace h := T.trace (φ h)
  trace_one := by rw [map_one, T.trace_one]
  frob_two x y := by rw [map_mul, T.frob_two]

/-- Pointwise evaluation of `DegreeOnePseudorep.comap`. -/
@[scoped simp]
theorem comap_trace (φ : H →* G) (T : DegreeOnePseudorep G R) (h : H) :
    (T.comap φ).trace h = T.trace (φ h) := rfl

/-- Pullback along the identity monoid homomorphism is the identity. -/
theorem comap_id (T : DegreeOnePseudorep G R) : T.comap (MonoidHom.id G) = T := ext fun _ ↦ rfl

/-- Contravariant composition law for `DegreeOnePseudorep.comap`. -/
theorem comap_comp (ψ : K →* H) (φ : H →* G) (T : DegreeOnePseudorep G R) :
    T.comap (φ.comp ψ) = (T.comap φ).comap ψ := ext fun _ ↦ rfl

/-- Pushforward (ring base change) of a degree-one pseudorepresentation along `f : R →+* S`. -/
def map (f : R →+* S) (T : DegreeOnePseudorep G R) : DegreeOnePseudorep G S where
  trace g := f (T.trace g)
  trace_one := by rw [T.trace_one, map_one]
  frob_two x y := by rw [← map_mul, ← map_sub, T.frob_two, map_zero]

/-- Pointwise evaluation of `DegreeOnePseudorep.map`. -/
@[scoped simp]
theorem map_trace (f : R →+* S) (T : DegreeOnePseudorep G R) (g : G) :
    (T.map f).trace g = f (T.trace g) := rfl

/-- Pushforward along `RingHom.id R` is the identity. -/
theorem map_id (T : DegreeOnePseudorep G R) : T.map (RingHom.id R) = T := ext fun _ ↦ rfl

/-- Covariant composition law for `DegreeOnePseudorep.map`. -/
theorem map_comp (g : S →+* T₀) (f : R →+* S) (T : DegreeOnePseudorep G R) :
    T.map (g.comp f) = (T.map f).map g := ext fun _ ↦ rfl

/-- Twist of a degree-one pseudorepresentation `T` by a character `χ : G →* R`. -/
def twist (χ : G →* R) (T : DegreeOnePseudorep G R) : DegreeOnePseudorep G R where
  trace g := χ g * T.trace g
  trace_one := by rw [map_one, T.trace_one, mul_one]
  frob_two x y := by
    rw [map_mul, T.trace_mul]
    ring

/-- Character-twist scalar action `(χ • T) g = χ g * T g` on `DegreeOnePseudorep G R`. -/
instance instSMulChar : SMul (G →* R) (DegreeOnePseudorep G R) := ⟨twist⟩

/-- Multiplicative action of `G →* R` on `DegreeOnePseudorep G R` via character twisting. -/
instance instMulActionChar : MulAction (G →* R) (DegreeOnePseudorep G R) where
  one_smul T := ext fun g ↦ one_mul (T.trace g)
  mul_smul χ₁ χ₂ T := ext fun g ↦ mul_assoc (χ₁ g) (χ₂ g) (T.trace g)

/-- Pointwise evaluation of a character-twisted degree-one pseudorepresentation. -/
@[scoped simp]
theorem smul_trace (χ : G →* R) (T : DegreeOnePseudorep G R) (g : G) :
    (χ • T).trace g = χ g * T.trace g := rfl

/-- Twisting `trivialDegreeOne` by `χ` yields `ofMonoidHom χ`. -/
theorem twist_trivialDegreeOne (χ : G →* R) :
    (trivialDegreeOne (G := G) (R := R)).twist χ = ofMonoidHom χ :=
  ext fun g ↦ mul_one (χ g)

/-- On a group, the trace of any element and its inverse multiply to `1`. -/
theorem trace_mul_trace_inv {Γ : Type*} [Group Γ] (T : DegreeOnePseudorep Γ R) (g : Γ) :
    T.trace g * T.trace g⁻¹ = 1 := by
  rw [← T.trace_mul, mul_inv_cancel, T.trace_one]

/-- Ground producer: the alternating sign character on `Equiv.Perm (Fin n)` valued in `R`. -/
def permSignDegreeOne (n : ℕ) : DegreeOnePseudorep (Equiv.Perm (Fin n)) R :=
  ofMonoidHom
    (((Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign)

/-- Pointwise formula for `permSignDegreeOne n` as the coerced permutation sign. -/
theorem permSignDegreeOne_trace (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permSignDegreeOne (R := R) n).trace σ = ((Equiv.Perm.sign σ : ℤ) : R) := rfl

/-- On any transposition `Equiv.swap i j` with `i ≠ j`, `permSignDegreeOne n` evaluates to `-1`. -/
theorem permSignDegreeOne_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (permSignDegreeOne (R := R) n).trace (Equiv.swap i j) = -1 := by
  rw [permSignDegreeOne_trace, Equiv.Perm.sign_swap hij]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

/-- For `n ≥ 2`, `permSignDegreeOne (n + 2)` over `ℤ` is distinct from `trivialDegreeOne`. -/
theorem permSignDegreeOne_ne_trivial (n : ℕ) :
    permSignDegreeOne (R := ℤ) (n + 2) ≠ trivialDegreeOne := by
  intro h
  have hne : (0 : Fin (n + 2)) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
  have hswap := congrArg (fun T ↦ T.trace (Equiv.swap (0 : Fin (n + 2)) 1)) h
  rw [permSignDegreeOne_swap hne, trivialDegreeOne_trace] at hswap
  omega

end CentralAndDegreeOne

end DegreeOnePseudorep

/-! ### Degree-two Taylor-Wiles pseudorepresentations and recovered quadratic determinants -/

/-- Three-variable Frobenius-Amitsur polynomial expression evaluated on `(x, y, z)`. -/
def frobThreeExpr {G R : Type*} [Monoid G] [CommRing R] (t : G → R) (x y z : G) : R :=
  t (x * y * z) + t (x * z * y) - t x * t (y * z) - t y * t (x * z) - t z * t (x * y) +
    t x * t y * t z

/-- Explicit unfolding equation for `frobThreeExpr`. -/
theorem frobThreeExpr_def {G R : Type*} [Monoid G] [CommRing R] (t : G → R) (x y z : G) :
    frobThreeExpr t x y z =
      t (x * y * z) + t (x * z * y) - t x * t (y * z) - t y * t (x * z) - t z * t (x * y) +
        t x * t y * t z := rfl

/-- A degree-two Taylor-Wiles pseudorepresentation on a monoid `G` over a commutative ring `R`,
consisting of a central function `trace : G → R` normalized by `trace 1 = 2` and satisfying the
three-variable Frobenius-Amitsur relation `frob_three`. -/
structure QuadraticPseudorep (G R : Type*) [Monoid G] [CommRing R] where
  /-- Underlying trace map `G → R`. -/
  trace : G → R
  /-- Normalization at the identity: `trace 1 = 2`. -/
  trace_one : trace 1 = 2
  /-- Centrality on products: `trace (x * y) = trace (y * x)`. -/
  trace_comm : ∀ x y : G, trace (x * y) = trace (y * x)
  /-- Three-variable Frobenius-Amitsur trace identity of degree two. -/
  frob_three : ∀ x y z : G,
    trace (x * y * z) + trace (x * z * y) - trace x * trace (y * z) -
      trace y * trace (x * z) - trace z * trace (x * y) +
      trace x * trace y * trace z = 0

section DegreeTwo

variable {G H K R S T₀ : Type*} [Monoid G] [Monoid H] [Monoid K]
  [CommRing R] [CommRing S] [CommRing T₀]

namespace QuadraticPseudorep

/-- Extensionality for degree-two Taylor-Wiles pseudorepresentations. -/
theorem ext {T₁ T₂ : QuadraticPseudorep G R} (h : ∀ g : G, T₁.trace g = T₂.trace g) :
    T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only [mk.injEq]
  exact funext h

/-- Underlying `CentralTrace` of a degree-two pseudorepresentation. -/
def toCentralTrace (T : QuadraticPseudorep G R) : CentralTrace G R where
  trace := T.trace
  trace_comm := T.trace_comm

/-- Conjugation invariance `T.trace (g * x * g⁻¹) = T.trace x` when `G` is a group. -/
theorem trace_conj {Γ : Type*} [Group Γ] (T : QuadraticPseudorep Γ R) (g x : Γ) :
    T.trace (g * x * g⁻¹) = T.trace x :=
  T.toCentralTrace.trace_conj g x

/-- Cubic Newton-power trace relation `2 * trace(x^3) - 3 * trace(x) * trace(x^2) + trace(x)^3 = 0`
obtained by specializing `frob_three` along `(x, x, x)`. -/
theorem cubic_newton_trace (T : QuadraticPseudorep G R) (x : G) :
    2 * T.trace (x * x * x) - 3 * T.trace x * T.trace (x * x) + T.trace x ^ 3 = 0 := by
  have h := T.frob_three x x x
  linear_combination h

/-- The 2-scaled quadratic determinant `twoQuadDet T x = trace x * trace x - trace (x * x)`,
defined over every commutative ring `R` without requiring `2` to be invertible. -/
def twoQuadDet (T : QuadraticPseudorep G R) (x : G) : R :=
  T.trace x * T.trace x - T.trace (x * x)

/-- Unfolding formula for `twoQuadDet`. -/
theorem twoQuadDet_def (T : QuadraticPseudorep G R) (x : G) :
    T.twoQuadDet x = T.trace x * T.trace x - T.trace (x * x) := rfl

/-- Normalization `T.twoQuadDet 1 = 2` at the identity element. -/
theorem twoQuadDet_one (T : QuadraticPseudorep G R) :
    T.twoQuadDet 1 = 2 := by
  rw [twoQuadDet_def, mul_one, T.trace_one]
  ring

/-- Centrality `T.twoQuadDet (x * y) = T.twoQuadDet (y * x)` for all `x, y : G`. -/
theorem twoQuadDet_comm (T : QuadraticPseudorep G R) (x y : G) :
    T.twoQuadDet (x * y) = T.twoQuadDet (y * x) := by
  have hsq : T.trace ((x * y) * (x * y)) = T.trace ((y * x) * (y * x)) :=
    T.toCentralTrace.trace_mul_self_comm x y
  rw [twoQuadDet_def, twoQuadDet_def, T.trace_comm x y, hsq]

/-- Universal 2-scaled quadratic Cayley-Hamilton trace identity over any commutative ring `R`:
`2 * trace (x * x * w) - 2 * trace x * trace (x * w) + twoQuadDet x * trace w = 0`. -/
theorem two_cayley_hamilton_trace (T : QuadraticPseudorep G R) (x w : G) :
    2 * T.trace (x * x * w) - 2 * T.trace x * T.trace (x * w) +
      T.twoQuadDet x * T.trace w = 0 := by
  have hcomm : T.trace (x * w * x) = T.trace (x * x * w) := by
    rw [T.trace_comm (x * w) x, ← mul_assoc]
  have hf := T.frob_three x x w
  rw [hcomm] at hf
  rw [twoQuadDet_def]
  linear_combination hf

/-- True 2-scaled multiplicativity of the recovered quadratic determinant over any commutative
ring `R`: `2 * T.twoQuadDet (x * y) = T.twoQuadDet x * T.twoQuadDet y`. -/
theorem two_mul_twoQuadDet_mul (T : QuadraticPseudorep G R) (x y : G) :
    2 * T.twoQuadDet (x * y) = T.twoQuadDet x * T.twoQuadDet y := by
  have hc1 : T.trace (x * (y * y) * x) = T.trace (x * x * (y * y)) := by
    rw [T.trace_comm (x * (y * y)) x, ← mul_assoc]
  have hc2 : T.trace (x * (x * y) * y) = T.trace (x * x * (y * y)) := by
    rw [← mul_assoc, mul_assoc (x * x) y y]
  have hc3 : T.trace (y * (x * y)) = T.trace (x * (y * y)) := by
    rw [T.trace_comm y (x * y), mul_assoc]
  have hc4 : T.trace (x * (x * y)) = T.trace (x * x * y) := by rw [mul_assoc]
  have hc5 : T.trace (x * y * x) = T.trace (x * x * y) := by
    rw [T.trace_comm (x * y) x, ← mul_assoc]
  have hf1 := T.frob_three x x (y * y)
  rw [hc1] at hf1
  have hf2 := T.frob_three x y (x * y)
  rw [hc2, hc3, hc4] at hf2
  have hf3 := T.frob_three x x y
  rw [hc5] at hf3
  have hzero : 2 * T.twoQuadDet (x * y) - T.twoQuadDet x * T.twoQuadDet y = 0 := by
    rw [twoQuadDet_def, twoQuadDet_def, twoQuadDet_def]
    linear_combination hf1 - 2 * hf2 - T.trace y * hf3
  exact sub_eq_zero.mp hzero

/-- On a group, `T.twoQuadDet x * T.trace x⁻¹ = 2 * T.trace x` over any commutative ring. -/
theorem twoQuadDet_mul_trace_inv {Γ : Type*} [Group Γ] (T : QuadraticPseudorep Γ R) (x : Γ) :
    T.twoQuadDet x * T.trace x⁻¹ = 2 * T.trace x := by
  have hch := T.two_cayley_hamilton_trace x x⁻¹
  rw [mul_assoc x x x⁻¹, mul_inv_cancel, mul_one, T.trace_one] at hch
  linear_combination hch

/-- The recovered unscaled quadratic determinant `quadDet T x = ⅟2 * (trace x ^ 2 - trace (x^2))`
defined whenever `2` is invertible in `R`. -/
def quadDet (T : QuadraticPseudorep G R) [Invertible (2 : R)] (x : G) : R :=
  ⅟(2 : R) * T.twoQuadDet x

/-- Doubling `quadDet` recovers `twoQuadDet`. -/
theorem two_mul_quadDet (T : QuadraticPseudorep G R) [Invertible (2 : R)] (x : G) :
    2 * T.quadDet x = T.twoQuadDet x := by
  rw [quadDet, ← mul_assoc, mul_invOf_self, one_mul]

/-- Normalization `T.quadDet 1 = 1` when `2` is invertible in `R`. -/
theorem quadDet_one (T : QuadraticPseudorep G R) [Invertible (2 : R)] :
    T.quadDet 1 = 1 := by
  rw [quadDet, twoQuadDet_one, invOf_mul_self]

/-- Centrality `T.quadDet (x * y) = T.quadDet (y * x)` when `2` is invertible in `R`. -/
theorem quadDet_comm (T : QuadraticPseudorep G R) [Invertible (2 : R)] (x y : G) :
    T.quadDet (x * y) = T.quadDet (y * x) := by
  rw [quadDet, quadDet, twoQuadDet_comm]

/-- Exact multiplicativity `T.quadDet (x * y) = T.quadDet x * T.quadDet y` when `2` is invertible
in `R`. -/
theorem quadDet_mul (T : QuadraticPseudorep G R) [Invertible (2 : R)] (x y : G) :
    T.quadDet (x * y) = T.quadDet x * T.quadDet y := by
  calc
    T.quadDet (x * y) = ⅟(2 : R) * (⅟(2 : R) * (2 * T.twoQuadDet (x * y))) := by
      rw [← mul_assoc (⅟(2 : R)) 2, invOf_mul_self, one_mul, quadDet]
    _ = ⅟(2 : R) * (⅟(2 : R) * (T.twoQuadDet x * T.twoQuadDet y)) := by
      rw [T.two_mul_twoQuadDet_mul]
    _ = T.quadDet x * T.quadDet y := by
      rw [quadDet, quadDet]
      ring

/-- Bundled multiplicative character `quadDetMonoidHom : G →* R` attached to a degree-two
pseudorepresentation when `2` is invertible in `R`. -/
def quadDetMonoidHom (T : QuadraticPseudorep G R) [Invertible (2 : R)] : G →* R where
  toFun := T.quadDet
  map_one' := T.quadDet_one
  map_mul' := T.quadDet_mul

/-- The quadratic Cayley-Hamilton trace relation:
`trace (x * x * w) - trace x * trace (x * w) + quadDet x * trace w = 0` whenever `2` is invertible
in `R`. -/
theorem cayley_hamilton_trace (T : QuadraticPseudorep G R) [Invertible (2 : R)] (x w : G) :
    T.trace (x * x * w) - T.trace x * T.trace (x * w) + T.quadDet x * T.trace w = 0 := by
  have h2 := T.two_cayley_hamilton_trace x w
  have hhalf : ⅟(2 : R) * (2 * T.trace (x * x * w) - 2 * T.trace x * T.trace (x * w) +
      T.twoQuadDet x * T.trace w) = 0 := by rw [h2, mul_zero]
  have hrew : ⅟(2 : R) * (2 * T.trace (x * x * w) - 2 * T.trace x * T.trace (x * w) +
      T.twoQuadDet x * T.trace w) =
      (⅟(2 : R) * 2) * T.trace (x * x * w) - (⅟(2 : R) * 2) * (T.trace x * T.trace (x * w)) +
      T.quadDet x * T.trace w := by
    rw [quadDet]
    ring
  rw [hrew, invOf_mul_self, one_mul, one_mul] at hhalf
  exact hhalf

/-- Classical `GL_2`-type inversion trace identity `quadDet x * trace x⁻¹ = trace x` on any
group when `2` is invertible in `R`. -/
theorem quadDet_mul_trace_inv {Γ : Type*} [Group Γ] (T : QuadraticPseudorep Γ R)
    [Invertible (2 : R)] (x : Γ) :
    T.quadDet x * T.trace x⁻¹ = T.trace x := by
  calc
    T.quadDet x * T.trace x⁻¹ = ⅟(2 : R) * (T.twoQuadDet x * T.trace x⁻¹) := by
      rw [quadDet, mul_assoc]
    _ = ⅟(2 : R) * (2 * T.trace x) := by rw [T.twoQuadDet_mul_trace_inv]
    _ = T.trace x := by rw [← mul_assoc, invOf_mul_self, one_mul]

/-- The quadratic trace discriminant `quadDiscr T x = 2 * trace (x * x) - trace x ^ 2`, which
evaluates to `(λ₁ - λ₂) ^ 2` on split traces `λ₁ + λ₂`. -/
def quadDiscr (T : QuadraticPseudorep G R) (x : G) : R :=
  2 * T.trace (x * x) - T.trace x ^ 2

/-- Unfolding formula for `quadDiscr`. -/
theorem quadDiscr_def (T : QuadraticPseudorep G R) (x : G) :
    T.quadDiscr x = 2 * T.trace (x * x) - T.trace x ^ 2 := rfl

/-- The quadratic discriminant vanishes at `1`. -/
theorem quadDiscr_one (T : QuadraticPseudorep G R) :
    T.quadDiscr 1 = 0 := by
  rw [quadDiscr_def, mul_one, T.trace_one]
  ring

/-- Centrality `T.quadDiscr (x * y) = T.quadDiscr (y * x)` for all `x, y : G`. -/
theorem quadDiscr_comm (T : QuadraticPseudorep G R) (x y : G) :
    T.quadDiscr (x * y) = T.quadDiscr (y * x) := by
  have hsq : T.trace ((x * y) * (x * y)) = T.trace ((y * x) * (y * x)) :=
    T.toCentralTrace.trace_mul_self_comm x y
  rw [quadDiscr_def, quadDiscr_def, T.trace_comm x y, hsq]

/-- Universal relation `quadDiscr x + 2 * twoQuadDet x = trace x ^ 2` over any commutative ring. -/
theorem quadDiscr_add_two_mul_twoQuadDet (T : QuadraticPseudorep G R) (x : G) :
    T.quadDiscr x + 2 * T.twoQuadDet x = T.trace x ^ 2 := by
  rw [quadDiscr_def, twoQuadDet_def]
  ring

/-- Classical discriminant identity `quadDiscr x = trace x ^ 2 - 4 * quadDet x` when `2` is
invertible in `R`. -/
theorem quadDiscr_eq_sq_sub_four_quadDet (T : QuadraticPseudorep G R) [Invertible (2 : R)]
    (x : G) :
    T.quadDiscr x = T.trace x ^ 2 - 4 * T.quadDet x := by
  have h2 : 4 * T.quadDet x = 2 * (2 * T.quadDet x) := by ring
  rw [h2, T.two_mul_quadDet, ← T.quadDiscr_add_two_mul_twoQuadDet]
  ring

/-- Pullback of a degree-two Taylor-Wiles pseudorepresentation along `φ : H →* G`. -/
def comap (φ : H →* G) (T : QuadraticPseudorep G R) : QuadraticPseudorep H R where
  trace h := T.trace (φ h)
  trace_one := by rw [map_one, T.trace_one]
  trace_comm x y := by rw [map_mul, map_mul, T.trace_comm]
  frob_three x y z := by
    simp only [map_mul]
    exact T.frob_three (φ x) (φ y) (φ z)

/-- Pointwise evaluation of `QuadraticPseudorep.comap`. -/
@[scoped simp]
theorem comap_trace (φ : H →* G) (T : QuadraticPseudorep G R) (h : H) :
    (T.comap φ).trace h = T.trace (φ h) := rfl

/-- Pullback along `MonoidHom.id G` is the identity. -/
theorem comap_id (T : QuadraticPseudorep G R) : T.comap (MonoidHom.id G) = T := ext fun _ ↦ rfl

/-- Contravariant functoriality of `QuadraticPseudorep.comap`. -/
theorem comap_comp (ψ : K →* H) (φ : H →* G) (T : QuadraticPseudorep G R) :
    T.comap (φ.comp ψ) = (T.comap φ).comap ψ := ext fun _ ↦ rfl

/-- Compatibility of `twoQuadDet` with monoid pullback. -/
theorem twoQuadDet_comap (φ : H →* G) (T : QuadraticPseudorep G R) (h : H) :
    (T.comap φ).twoQuadDet h = T.twoQuadDet (φ h) := by
  rw [twoQuadDet_def, twoQuadDet_def, comap_trace, comap_trace, map_mul]

/-- Ring base change of a degree-two Taylor-Wiles pseudorepresentation along `f : R →+* S`. -/
def map (f : R →+* S) (T : QuadraticPseudorep G R) : QuadraticPseudorep G S where
  trace g := f (T.trace g)
  trace_one := by rw [T.trace_one, map_ofNat]
  trace_comm x y := by rw [T.trace_comm]
  frob_three x y z := by
    simpa only [map_add, map_sub, map_mul, map_zero] using congrArg f (T.frob_three x y z)

/-- Pointwise evaluation of `QuadraticPseudorep.map`. -/
@[scoped simp]
theorem map_trace (f : R →+* S) (T : QuadraticPseudorep G R) (g : G) :
    (T.map f).trace g = f (T.trace g) := rfl

/-- Base change along `RingHom.id R` is the identity. -/
theorem map_id (T : QuadraticPseudorep G R) : T.map (RingHom.id R) = T := ext fun _ ↦ rfl

/-- Covariant functoriality of `QuadraticPseudorep.map`. -/
theorem map_comp (g : S →+* T₀) (f : R →+* S) (T : QuadraticPseudorep G R) :
    T.map (g.comp f) = (T.map f).map g := ext fun _ ↦ rfl

/-- Compatibility of `twoQuadDet` with ring base change. -/
theorem twoQuadDet_map (f : R →+* S) (T : QuadraticPseudorep G R) (x : G) :
    (T.map f).twoQuadDet x = f (T.twoQuadDet x) := by
  rw [twoQuadDet_def, twoQuadDet_def, map_trace, map_trace, map_sub, map_mul]

/-- Character twist `T.twist χ` of a degree-two Taylor-Wiles pseudorepresentation `T` by
`χ : G →* R`, with `(T.twist χ).trace g = χ g * T.trace g`. -/
def twist (χ : G →* R) (T : QuadraticPseudorep G R) : QuadraticPseudorep G R where
  trace g := χ g * T.trace g
  trace_one := by rw [map_one, T.trace_one, one_mul]
  trace_comm x y := by rw [map_mul, map_mul, mul_comm (χ x) (χ y), T.trace_comm]
  frob_three x y z := by
    simp only [map_mul]
    linear_combination (χ x * χ y * χ z) * T.frob_three x y z

/-- Pointwise evaluation of `QuadraticPseudorep.twist`. -/
@[scoped simp]
theorem twist_trace (χ : G →* R) (T : QuadraticPseudorep G R) (g : G) :
    (T.twist χ).trace g = χ g * T.trace g := rfl

/-- Scalar-action instance `(χ • T) = T.twist χ` of `G →* R` on `QuadraticPseudorep G R`. -/
instance instSMulChar : SMul (G →* R) (QuadraticPseudorep G R) := ⟨twist⟩

/-- Multiplicative action of `G →* R` on `QuadraticPseudorep G R` by character twisting. -/
instance instMulActionChar : MulAction (G →* R) (QuadraticPseudorep G R) where
  one_smul T := ext fun g ↦ one_mul (T.trace g)
  mul_smul χ₁ χ₂ T := ext fun g ↦ mul_assoc (χ₁ g) (χ₂ g) (T.trace g)

/-- Twisting scales `twoQuadDet` by `χ x ^ 2`. -/
theorem twoQuadDet_twist (χ : G →* R) (T : QuadraticPseudorep G R) (x : G) :
    (T.twist χ).twoQuadDet x = χ x ^ 2 * T.twoQuadDet x := by
  rw [twoQuadDet_def, twoQuadDet_def, twist_trace, twist_trace, map_mul]
  ring

/-- Twisting scales `quadDet` by `χ x ^ 2` when `2` is invertible in `R`. -/
theorem quadDet_twist (χ : G →* R) (T : QuadraticPseudorep G R) [Invertible (2 : R)] (x : G) :
    (T.twist χ).quadDet x = χ x ^ 2 * T.quadDet x := by
  rw [quadDet, quadDet, twoQuadDet_twist]
  ring

/-- Twisting scales `quadDiscr` by `χ x ^ 2`. -/
theorem quadDiscr_twist (χ : G →* R) (T : QuadraticPseudorep G R) (x : G) :
    (T.twist χ).quadDiscr x = χ x ^ 2 * T.quadDiscr x := by
  rw [quadDiscr_def, quadDiscr_def, twist_trace, twist_trace, map_mul]
  ring

end QuadraticPseudorep

/-! ### Ground producers for degree-two pseudorepresentations and algebra traces -/

/-- Ground producer: the sum `χ₁ + χ₂` of any two multiplicative characters `χ₁, χ₂ : G →* R`
forms a split degree-two Taylor-Wiles pseudorepresentation. -/
def sumOfTwoChars (χ₁ χ₂ : G →* R) : QuadraticPseudorep G R where
  trace g := χ₁ g + χ₂ g
  trace_one := by
    rw [map_one, map_one]
    norm_num
  trace_comm x y := by
    rw [map_mul, map_mul, map_mul, map_mul, mul_comm (χ₁ x), mul_comm (χ₂ x)]
  frob_three x y z := by
    simp only [map_mul]
    ring

/-- Pointwise evaluation of `sumOfTwoChars`. -/
@[scoped simp]
theorem sumOfTwoChars_trace (χ₁ χ₂ : G →* R) (g : G) :
    (sumOfTwoChars χ₁ χ₂).trace g = χ₁ g + χ₂ g := rfl

/-- Symmetry `sumOfTwoChars χ₁ χ₂ = sumOfTwoChars χ₂ χ₁` under swapping the two characters. -/
theorem sumOfTwoChars_comm (χ₁ χ₂ : G →* R) :
    sumOfTwoChars χ₁ χ₂ = sumOfTwoChars χ₂ χ₁ :=
  QuadraticPseudorep.ext fun g ↦ add_comm (χ₁ g) (χ₂ g)

/-- The 2-scaled determinant of `sumOfTwoChars χ₁ χ₂` equals `2 * χ₁ g * χ₂ g`. -/
theorem twoQuadDet_sumOfTwoChars (χ₁ χ₂ : G →* R) (g : G) :
    (sumOfTwoChars χ₁ χ₂).twoQuadDet g = 2 * χ₁ g * χ₂ g := by
  rw [QuadraticPseudorep.twoQuadDet_def, sumOfTwoChars_trace, sumOfTwoChars_trace, map_mul, map_mul]
  ring

/-- When `2` is invertible, `quadDet` of `sumOfTwoChars χ₁ χ₂` equals `χ₁ g * χ₂ g`. -/
theorem quadDet_sumOfTwoChars (χ₁ χ₂ : G →* R) [Invertible (2 : R)] (g : G) :
    (sumOfTwoChars χ₁ χ₂).quadDet g = χ₁ g * χ₂ g := by
  rw [QuadraticPseudorep.quadDet, twoQuadDet_sumOfTwoChars, ← mul_assoc, ← mul_assoc,
    invOf_mul_self, one_mul]

/-- The quadratic discriminant of `sumOfTwoChars χ₁ χ₂` equals `(χ₁ g - χ₂ g) ^ 2`. -/
theorem quadDiscr_sumOfTwoChars (χ₁ χ₂ : G →* R) (g : G) :
    (sumOfTwoChars χ₁ χ₂).quadDiscr g = (χ₁ g - χ₂ g) ^ 2 := by
  rw [QuadraticPseudorep.quadDiscr_def, sumOfTwoChars_trace, sumOfTwoChars_trace, map_mul, map_mul]
  ring

/-- Twisting `sumOfTwoChars χ₁ χ₂` by `ψ` distributes across both summand characters. -/
theorem twist_sumOfTwoChars (ψ χ₁ χ₂ : G →* R) :
    (sumOfTwoChars χ₁ χ₂).twist ψ = sumOfTwoChars (ψ * χ₁) (ψ * χ₂) :=
  QuadraticPseudorep.ext fun g ↦ mul_add (ψ g) (χ₁ g) (χ₂ g)

/-- Trace of the `2 × 2` identity matrix over `R` equals `2`. -/
theorem matrix_two_trace_one :
    Matrix.trace (1 : Matrix (Fin 2) (Fin 2) R) = 2 := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.one_apply_eq]
  norm_num

/-- Universal three-variable Frobenius-Amitsur trace identity for arbitrary `2 × 2` matrices
`X Y Z : Matrix (Fin 2) (Fin 2) R` over any commutative ring `R`. -/
theorem matrix_two_frob_three (X Y Z : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (X * Y * Z) + Matrix.trace (X * Z * Y) -
      Matrix.trace X * Matrix.trace (Y * Z) -
      Matrix.trace Y * Matrix.trace (X * Z) -
      Matrix.trace Z * Matrix.trace (X * Y) +
      Matrix.trace X * Matrix.trace Y * Matrix.trace Z = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Universal `2 × 2` trace-determinant formula `trace(X)^2 - trace(X^2) = 2 * det(X)`. -/
theorem matrix_two_twoQuadDet (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace X * Matrix.trace X - Matrix.trace (X * X) = 2 * Matrix.det X := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Universal `2 × 2` matrix discriminant formula in terms of matrix entries. -/
theorem matrix_two_quadDiscr (X : Matrix (Fin 2) (Fin 2) R) :
    2 * Matrix.trace (X * X) - Matrix.trace X ^ 2 =
      (X 0 0 - X 1 1) ^ 2 + 4 * X 0 1 * X 1 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Ground producer: any `2 × 2` matrix representation `ρ : G →* Matrix (Fin 2) (Fin 2) R`
induces a genuine degree-two Taylor-Wiles pseudorepresentation via `g ↦ Matrix.trace (ρ g)`. -/
def ofMatrixTwoRep (ρ : G →* Matrix (Fin 2) (Fin 2) R) : QuadraticPseudorep G R where
  trace g := Matrix.trace (ρ g)
  trace_one := by rw [map_one, matrix_two_trace_one]
  trace_comm x y := by rw [map_mul, map_mul, Matrix.trace_mul_comm]
  frob_three x y z := by
    simp only [map_mul]
    exact matrix_two_frob_three (ρ x) (ρ y) (ρ z)

/-- Pointwise evaluation of `ofMatrixTwoRep`. -/
@[scoped simp]
theorem ofMatrixTwoRep_trace (ρ : G →* Matrix (Fin 2) (Fin 2) R) (g : G) :
    (ofMatrixTwoRep ρ).trace g = Matrix.trace (ρ g) := rfl

/-- For `ofMatrixTwoRep ρ`, `twoQuadDet` equals `2 * Matrix.det (ρ g)` over every commutative
ring `R`. -/
theorem twoQuadDet_ofMatrixTwoRep (ρ : G →* Matrix (Fin 2) (Fin 2) R) (g : G) :
    (ofMatrixTwoRep ρ).twoQuadDet g = 2 * Matrix.det (ρ g) := by
  rw [QuadraticPseudorep.twoQuadDet_def, ofMatrixTwoRep_trace, ofMatrixTwoRep_trace, map_mul,
    matrix_two_twoQuadDet]

/-- When `2` is invertible in `R`, `quadDet` of `ofMatrixTwoRep ρ` recovers `Matrix.det (ρ g)`. -/
theorem quadDet_ofMatrixTwoRep (ρ : G →* Matrix (Fin 2) (Fin 2) R) [Invertible (2 : R)]
    (g : G) :
    (ofMatrixTwoRep ρ).quadDet g = Matrix.det (ρ g) := by
  rw [QuadraticPseudorep.quadDet, twoQuadDet_ofMatrixTwoRep, ← mul_assoc, invOf_mul_self, one_mul]

/-- Ground producer from a `GL_2(R)` group representation `ρ : G →* GL (Fin 2) R`. -/
def ofGL2Rep (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) : QuadraticPseudorep G R :=
  ofMatrixTwoRep ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ)

end DegreeTwo

/-- An `R`-linear degree-two Taylor-Wiles / Cayley-Hamilton trace on an associative `R`-algebra
`A`, packaging `R`-linearity alongside `map_one = 2`, centrality, and `frob_three`. -/
structure AlgebraQuadraticTrace (A R : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- Underlying `R`-linear trace functional `A →ₗ[R] R`. -/
  toLinearMap : A →ₗ[R] R
  /-- Normalization on the algebra unit: `toLinearMap 1 = 2`. -/
  map_one : toLinearMap 1 = 2
  /-- Centrality on algebra products: `toLinearMap (x * y) = toLinearMap (y * x)`. -/
  map_mul_comm : ∀ x y : A, toLinearMap (x * y) = toLinearMap (y * x)
  /-- Three-variable Frobenius-Amitsur relation on `A`. -/
  frob_three : ∀ x y z : A,
    toLinearMap (x * y * z) + toLinearMap (x * z * y) -
      toLinearMap x * toLinearMap (y * z) -
      toLinearMap y * toLinearMap (x * z) -
      toLinearMap z * toLinearMap (x * y) +
      toLinearMap x * toLinearMap y * toLinearMap z = 0

namespace AlgebraQuadraticTrace

variable {G R A : Type*} [Monoid G] [CommRing R] [Ring A] [Algebra R A]

/-- Extensionality for `AlgebraQuadraticTrace`. -/
theorem ext {T₁ T₂ : AlgebraQuadraticTrace A R}
    (h : ∀ a : A, T₁.toLinearMap a = T₂.toLinearMap a) : T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only [mk.injEq]
  exact LinearMap.ext h

/-- Underlying multiplicative `QuadraticPseudorep A R` obtained by forgetting `R`-linearity. -/
def toQuadraticPseudorep (T : AlgebraQuadraticTrace A R) : QuadraticPseudorep A R where
  trace := T.toLinearMap
  trace_one := T.map_one
  trace_comm := T.map_mul_comm
  frob_three := T.frob_three

/-- Pullback of an algebra quadratic trace along any multiplicative representation `ρ : G →* A`. -/
def pullbackMonoidHom (T : AlgebraQuadraticTrace A R) (ρ : G →* A) : QuadraticPseudorep G R :=
  T.toQuadraticPseudorep.comap ρ

/-- Formal 2-scaled quadratic Cayley-Hamilton element in `A`. -/
def twoCayleyHamiltonElem (T : AlgebraQuadraticTrace A R) (a : A) : A :=
  (2 : R) • (a * a) - ((2 : R) * T.toLinearMap a) • a +
    T.toQuadraticPseudorep.twoQuadDet a • (1 : A)

/-- Formal unscaled quadratic Cayley-Hamilton element in `A` when `2` is invertible in `R`. -/
def cayleyHamiltonElem (T : AlgebraQuadraticTrace A R) [Invertible (2 : R)] (a : A) : A :=
  a * a - T.toLinearMap a • a + T.toQuadraticPseudorep.quadDet a • (1 : A)

end AlgebraQuadraticTrace

/-- Canonical `AlgebraQuadraticTrace` on the matrix algebra `Matrix (Fin 2) (Fin 2) R`. -/
def matrixTwoAlgebraTrace (R : Type*) [CommRing R] :
    AlgebraQuadraticTrace (Matrix (Fin 2) (Fin 2) R) R where
  toLinearMap := Matrix.traceLinearMap (Fin 2) R R
  map_one := matrix_two_trace_one
  map_mul_comm := Matrix.trace_mul_comm
  frob_three := matrix_two_frob_three

/-! ### Cayley-Hamilton trace kernels and general degree-`d` Frobenius-Amitsur traces -/

section TraceKernel

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The two-sided Cayley-Hamilton trace kernel ideal `{a : A | ∀ x y : A, T (x * a * y) = 0}`
associated to any `R`-linear functional `T : A →ₗ[R] R` on an `R`-algebra `A`. -/
def traceKernel (T : A →ₗ[R] R) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk'
    {a : A | ∀ x y : A, T (x * a * y) = 0}
    (fun x y ↦ by simp only [mul_zero, zero_mul, map_zero])
    (fun {a b} ha hb x y ↦ by
      change T (x * (a + b) * y) = 0
      rw [mul_add, add_mul, map_add, ha x y, hb x y, add_zero])
    (fun {a} ha x y ↦ by
      change T (x * (-a) * y) = 0
      rw [mul_neg, neg_mul, map_neg, ha x y, neg_zero])
    (fun {u a} ha x y ↦ by
      change T (x * (u * a) * y) = 0
      rw [← mul_assoc x u a]
      exact ha (x * u) y)
    (fun {a v} ha x y ↦ by
      change T (x * (a * v) * y) = 0
      rw [← mul_assoc x a v, mul_assoc (x * a) v y]
      exact ha x (v * y))

/-- Membership criterion for `traceKernel T`. -/
@[scoped simp]
theorem mem_traceKernel (T : A →ₗ[R] R) (a : A) :
    a ∈ traceKernel T ↔ ∀ x y : A, T (x * a * y) = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- When `T : A →ₗ[R] R` is central (`∀ x y, T (x * y) = T (y * x)`), membership in
`traceKernel T` simplifies to the one-sided pairing test `∀ x : A, T (a * x) = 0`. -/
theorem mem_traceKernel_of_central {T : A →ₗ[R] R}
    (hT : ∀ x y : A, T (x * y) = T (y * x)) (a : A) :
    a ∈ traceKernel T ↔ ∀ x : A, T (a * x) = 0 := by
  rw [mem_traceKernel]
  refine ⟨fun ha x ↦ by simpa only [one_mul] using ha 1 x, fun ha x y ↦ ?_⟩
  calc
    T (x * a * y) = T (x * (a * y)) := by rw [mul_assoc]
    _ = T ((a * y) * x) := hT x (a * y)
    _ = T (a * (y * x)) := by rw [mul_assoc]
    _ = 0 := ha (y * x)

/-- The `R`-submodule underlying `{a : A | ∀ x y : A, T (x * a * y) = 0}`. -/
def traceKernelSubmodule (T : A →ₗ[R] R) : Submodule R A where
  carrier := {a : A | ∀ x y : A, T (x * a * y) = 0}
  zero_mem' x y := by simp only [mul_zero, zero_mul, map_zero]
  add_mem' {a b} ha hb x y := by
    change T (x * (a + b) * y) = 0
    rw [mul_add, add_mul, map_add, ha x y, hb x y, add_zero]
  smul_mem' r {a} ha x y := by
    change T (x * (r • a) * y) = 0
    rw [mul_smul_comm, smul_mul_assoc, map_smul, ha x y, smul_zero]

/-- `traceKernelSubmodule T` is closed under left multiplication by arbitrary elements of `A`. -/
theorem mul_left_mem_traceKernelSubmodule (T : A →ₗ[R] R) (u : A) {a : A}
    (ha : a ∈ traceKernelSubmodule T) : u * a ∈ traceKernelSubmodule T := by
  intro x y
  rw [← mul_assoc x u a]
  exact ha (x * u) y

/-- `traceKernelSubmodule T` is closed under right multiplication by arbitrary elements of `A`. -/
theorem mul_right_mem_traceKernelSubmodule (T : A →ₗ[R] R) (v : A) {a : A}
    (ha : a ∈ traceKernelSubmodule T) : a * v ∈ traceKernelSubmodule T := by
  intro x y
  rw [← mul_assoc x a v, mul_assoc (x * a) v y]
  exact ha x (v * y)

/-- Every element of `traceKernelSubmodule T` lies in `LinearMap.ker T`. -/
theorem traceKernelSubmodule_le_ker (T : A →ₗ[R] R) :
    traceKernelSubmodule T ≤ LinearMap.ker T := fun a ha ↦ by
  rw [LinearMap.mem_ker]
  simpa only [one_mul, mul_one] using ha 1 1

/-- Descent of `T : A →ₗ[R] R` to the Cayley-Hamilton quotient `R`-module
`A ⧸ traceKernelSubmodule T`. -/
def quotientTraceLinearMap (T : A →ₗ[R] R) :
    (A ⧸ traceKernelSubmodule T) →ₗ[R] R :=
  Submodule.liftQ (traceKernelSubmodule T) T (traceKernelSubmodule_le_ker T)

/-- Evaluation of `quotientTraceLinearMap T` on `Submodule.Quotient.mk a`. -/
@[scoped simp]
theorem quotientTraceLinearMap_mkQ (T : A →ₗ[R] R) (a : A) :
    quotientTraceLinearMap T (Submodule.Quotient.mk a) = T a := rfl

/-- For any central linear functional `T`, every commutator `u * v - v * u` lies in the kernel
of the descended trace `quotientTraceLinearMap T` on `A ⧸ traceKernelSubmodule T`. -/
theorem commutator_mem_ker_quotientTraceLinearMap {T : A →ₗ[R] R}
    (hT : ∀ x y : A, T (x * y) = T (y * x)) (u v : A) :
    Submodule.Quotient.mk (u * v - v * u) ∈ LinearMap.ker (quotientTraceLinearMap T) := by
  rw [LinearMap.mem_ker, quotientTraceLinearMap_mkQ, map_sub, hT u v, sub_self]

/-- When `T : A →ₗ[R] R` is multiplicative (`∀ x y, T (x * y) = T x * T y`), every commutator
`u * v - v * u` lies inside the two-sided ideal `traceKernel T`. -/
theorem commutator_mem_traceKernel_of_map_mul {T : A →ₗ[R] R}
    (hmul : ∀ x y : A, T (x * y) = T x * T y) (u v : A) :
    u * v - v * u ∈ traceKernel T := by
  rw [mem_traceKernel]
  intro x y
  rw [hmul, hmul x (u * v - v * u), map_sub, hmul, hmul]
  ring

/-- Every `AlgebraQuadraticTrace` annihilates its 2-scaled Cayley-Hamilton elements modulo
`traceKernel T.toLinearMap`. -/
theorem AlgebraQuadraticTrace.twoCayleyHamiltonElem_mem_traceKernel
    (T : AlgebraQuadraticTrace A R) (a : A) :
    T.twoCayleyHamiltonElem a ∈ traceKernel T.toLinearMap := by
  rw [mem_traceKernel_of_central T.map_mul_comm]
  intro w
  rw [AlgebraQuadraticTrace.twoCayleyHamiltonElem, add_mul, sub_mul, smul_mul_assoc,
    smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_sub, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact T.toQuadraticPseudorep.two_cayley_hamilton_trace a w

/-- When `2` is invertible in `R`, every formal quadratic Cayley-Hamilton element
`a * a - T(a) • a + quadDet(a) • 1` belongs to `traceKernel T.toLinearMap`. -/
theorem AlgebraQuadraticTrace.cayleyHamiltonElem_mem_traceKernel
    (T : AlgebraQuadraticTrace A R) [Invertible (2 : R)] (a : A) :
    T.cayleyHamiltonElem a ∈ traceKernel T.toLinearMap := by
  rw [mem_traceKernel_of_central T.map_mul_comm]
  intro w
  rw [AlgebraQuadraticTrace.cayleyHamiltonElem, add_mul, sub_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact T.toQuadraticPseudorep.cayley_hamilton_trace a w

/-- Nondegeneracy of `Matrix.trace` on `Matrix (Fin 2) (Fin 2) R`: its two-sided Cayley-Hamilton
trace kernel is `⊥`. -/
theorem matrix_two_traceKernel_eq_bot :
    traceKernel (Matrix.traceLinearMap (Fin 2) R R) = ⊥ := by
  ext M
  rw [mem_traceKernel_of_central Matrix.trace_mul_comm, TwoSidedIdeal.mem_bot]
  refine ⟨fun hM ↦ ?_, ?_⟩
  · ext i j
    have hij := hM (Matrix.single j i 1)
    change Matrix.trace (M * Matrix.single j i 1) = 0 at hij
    fin_cases i
    · fin_cases j
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.single, Matrix.of_apply] at hij
        simpa using hij
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.single, Matrix.of_apply] at hij
        simpa using hij
    · fin_cases j
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.single, Matrix.of_apply] at hij
        simpa using hij
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.single, Matrix.of_apply] at hij
        simpa using hij
  · rintro rfl x
    simp only [zero_mul, map_zero]

end TraceKernel

section DegreeDAndFaithfulness

private lemma removeNth_update_same {α : Type*} {n : ℕ} (u : Fin (n + 1) → α)
    (j : Fin (n + 1)) (v : α) :
    Fin.removeNth j (Function.update u j v) = Fin.removeNth j u := by
  ext p
  simp only [Fin.removeNth_apply, Function.update_of_ne (Fin.succAbove_ne j p)]

private lemma succ_succAbove_succ {n : ℕ} (j : Fin (n + 1)) (r : Fin n) :
    j.succ.succAbove r.succ = (j.succAbove r).succ := by
  rcases lt_or_ge r.castSucc j with hlt | hge
  · have hlt' : r.succ.castSucc < j.succ := by
      change r.castSucc.succ < j.succ
      exact Fin.succ_lt_succ_iff.mpr hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
    rfl
  · have hge' : j.succ ≤ r.succ.castSucc := by
      change j.succ ≤ r.castSucc.succ
      exact Fin.succ_le_succ_iff.mpr hge
    rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']

section MonoidDegreeD

variable {G R : Type*} [Monoid G] [CommRing R]

private lemma removeNth_succ_update_tail {n : ℕ} (x : Fin (n + 2) → G) (j : Fin (n + 1))
    (p : Fin n) :
    Fin.removeNth j (Function.update (Fin.tail x) (j.succAbove p) (x 0 * x (j.succAbove p).succ)) =
      Function.update (Fin.tail (Fin.removeNth j.succ x)) p
        (Fin.removeNth j.succ x 0 * (Fin.removeNth j.succ x) p.succ) := by
  ext q
  simp only [Fin.removeNth_apply]
  have h0 : j.succ.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)
  rw [h0, succ_succAbove_succ j p]
  by_cases hqp : q = p
  · subst hqp
    simp only [Function.update_self]
  · have hne : j.succAbove q ≠ j.succAbove p := fun h ↦ hqp (Fin.succAbove_right_injective h)
    rw [Function.update_of_ne hne, Function.update_of_ne hqp]
    simp only [Fin.tail, Fin.removeNth_apply, succ_succAbove_succ]

/-- Recursive `n`-variable Frobenius-Amitsur trace polynomial attached to `T : G → R`. -/
def frobPoly (T : G → R) : (n : ℕ) → (Fin n → G) → R
  | 0, _ => 1
  | n + 1, x =>
      T (x 0) * frobPoly T n (Fin.tail x) -
        ∑ i : Fin n, frobPoly T n (Function.update (Fin.tail x) i (x 0 * x i.succ))

private lemma frobPoly_succ (T : G → R) (n : ℕ) (x : Fin (n + 1) → G) :
    frobPoly T (n + 1) x =
      T (x 0) * frobPoly T n (Fin.tail x) -
        ∑ i : Fin n, frobPoly T n (Function.update (Fin.tail x) i (x 0 * x i.succ)) := rfl

/-- If `frobPoly T n` vanishes identically, then `frobPoly T (n + 1)` also vanishes identically. -/
theorem frobPoly_succ_eq_zero_of_eq_zero {T : G → R} {n : ℕ}
    (h : ∀ y : Fin n → G, frobPoly T n y = 0) (x : Fin (n + 1) → G) :
    frobPoly T (n + 1) x = 0 := by
  simp only [frobPoly, h, mul_zero, Finset.sum_const_zero, sub_self]

/-- Universal character-addition formula for `frobPoly`: adding any multiplicative character
`χ : G →* R` shifts `frobPoly` by `∑ k, χ (x k) * frobPoly T n (Fin.removeNth k x)`. -/
theorem frobPoly_add_monoidHom (T : G → R) (χ : G →* R) :
    ∀ (n : ℕ) (x : Fin (n + 1) → G),
      frobPoly (fun g ↦ T g + χ g) (n + 1) x =
        frobPoly T (n + 1) x +
          ∑ k : Fin (n + 1), χ (x k) * frobPoly T n (Fin.removeNth k x)
  | 0, x => by
      rw [Fin.sum_univ_one]
      simp only [frobPoly, Fin.sum_univ_zero]
      ring
  | n + 1, x => by
      have ih := frobPoly_add_monoidHom T χ n
      rw [frobPoly_succ (fun g ↦ T g + χ g), frobPoly_succ T, ih (Fin.tail x)]
      have hsum :
          (∑ i : Fin (n + 1),
            frobPoly (fun g ↦ T g + χ g) (n + 1)
              (Function.update (Fin.tail x) i (x 0 * x i.succ))) =
          (∑ i : Fin (n + 1),
            frobPoly T (n + 1) (Function.update (Fin.tail x) i (x 0 * x i.succ))) +
          ∑ j : Fin (n + 1),
            (χ (x 0) * χ (x j.succ) * frobPoly T n (Fin.removeNth j (Fin.tail x)) +
              ∑ p : Fin n,
                χ (x j.succ) *
                  frobPoly T n
                    (Function.update (Fin.tail (Fin.removeNth j.succ x)) p
                      (Fin.removeNth j.succ x 0 * (Fin.removeNth j.succ x) p.succ))) := by
        simp_rw [ih]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Fin.add_sum_removeNth j]
        congr 1
        · simp only [Function.update_self, map_mul, removeNth_update_same, mul_assoc]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Fin.removeNth_apply]
          have hne : j ≠ j.succAbove p := (Fin.succAbove_ne j p).symm
          simp only [Function.update_of_ne hne, Fin.tail, removeNth_succ_update_tail]
      rw [hsum,
        Fin.sum_univ_succ (fun k : Fin (n + 2) ↦ χ (x k) * frobPoly T (n + 1) (Fin.removeNth k x)),
        Fin.removeNth_zero]
      have h0 : ∀ j : Fin (n + 1), Fin.removeNth j.succ x 0 = x 0 := fun j ↦ by
        rw [Fin.removeNth_apply, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)]
      have htail : ∀ j : Fin (n + 1), Fin.tail (Fin.removeNth j.succ x) =
          Fin.removeNth j (Fin.tail x) := fun j ↦ by
        ext q
        simp only [Fin.tail, Fin.removeNth_apply, succ_succAbove_succ]
      have hrhs :
          (∑ j : Fin (n + 1),
            χ (x j.succ) * frobPoly T (n + 1) (Fin.removeNth j.succ x)) =
          (∑ j : Fin (n + 1),
            T (x 0) * (χ (x j.succ) * frobPoly T n (Fin.removeNth j (Fin.tail x)))) -
          ∑ j : Fin (n + 1), ∑ p : Fin n,
            χ (x j.succ) *
              frobPoly T n
                (Function.update (Fin.tail (Fin.removeNth j.succ x)) p
                  (Fin.removeNth j.succ x 0 * Fin.removeNth j.succ x p.succ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [frobPoly_succ T, mul_sub, Finset.mul_sum, h0 j, htail j]
        ring
      rw [hrhs]
      simp only [add_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib, Fin.tail]
      have hcanc :
          (∑ j : Fin (n + 1),
            χ (x 0) * (χ (x j.succ) * frobPoly T n (Fin.removeNth j (Fin.tail x)))) =
          ∑ j : Fin (n + 1),
            χ (x 0) * χ (x j.succ) * frobPoly T n (Fin.removeNth j (Fin.tail x)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcanc]
      abel

end MonoidDegreeD

/-- A general degree-`d` Taylor-Wiles pseudorepresentation on `G` over `R`, characterized by
`trace 1 = d`, centrality, and vanishing of `frobPoly trace (d + 1)`. -/
structure DegreeDPseudorep (d : ℕ) (G R : Type*) [Monoid G] [CommRing R] where
  /-- Underlying trace function `G → R`. -/
  trace : G → R
  /-- Normalization at the identity: `trace 1 = d`. -/
  trace_one : trace 1 = d
  /-- Centrality `trace (x * y) = trace (y * x)`. -/
  trace_comm : ∀ x y : G, trace (x * y) = trace (y * x)
  /-- Vanishing of the `(d + 1)`-variable Frobenius-Amitsur trace polynomial. -/
  frob_vanish : ∀ x : Fin (d + 1) → G, frobPoly trace (d + 1) x = 0

/-- Adding a multiplicative character `χ : G →* R` promotes a `DegreeDPseudorep d G R` to a
`DegreeDPseudorep (d + 1) G R`. -/
def DegreeDPseudorep.addMonoidHom {G R : Type*} [Monoid G] [CommRing R] {d : ℕ}
    (T : DegreeDPseudorep d G R) (χ : G →* R) : DegreeDPseudorep (d + 1) G R where
  trace g := T.trace g + χ g
  trace_one := by rw [T.trace_one, map_one, Nat.cast_add, Nat.cast_one]
  trace_comm x y := by rw [T.trace_comm, map_mul, map_mul, mul_comm (χ x) (χ y)]
  frob_vanish x := by
    rw [frobPoly_add_monoidHom, frobPoly_succ_eq_zero_of_eq_zero T.frob_vanish]
    simp only [T.frob_vanish, mul_zero, Finset.sum_const_zero, add_zero]

/-- A split character-sum pseudorepresentation of degree `d`, specified by `Fin d → (G →* R)`. -/
structure CharSumPseudorep (d : ℕ) (G R : Type*) [Monoid G] [CommRing R] where
  /-- Component characters `Fin d → (G →* R)`. -/
  chars : Fin d → (G →* R)

namespace CharSumPseudorep

variable {G R : Type*} [Monoid G] [CommRing R]

/-- Trace `∑ i : Fin d, S.chars i g` of a `CharSumPseudorep`. -/
def trace {d : ℕ} (S : CharSumPseudorep d G R) (g : G) : R :=
  ∑ i : Fin d, S.chars i g

/-- Vanishing of the `(d + 1)`-variable Frobenius-Amitsur polynomial on any `CharSumPseudorep`. -/
theorem frob_vanish_trace : ∀ {d : ℕ} (S : CharSumPseudorep d G R) (x : Fin (d + 1) → G),
    frobPoly S.trace (d + 1) x = 0
  | 0, _, _ => by simp only [frobPoly, trace, Fin.sum_univ_zero, zero_mul, sub_zero]
  | d + 1, S, x => by
      let tailS : CharSumPseudorep d G R := ⟨fun i ↦ S.chars i.castSucc⟩
      have htr : S.trace = fun g ↦ tailS.trace g + S.chars (Fin.last d) g := by
        ext g
        exact Fin.sum_univ_castSucc (fun i ↦ S.chars i g)
      rw [htr, frobPoly_add_monoidHom, frobPoly_succ_eq_zero_of_eq_zero (frob_vanish_trace tailS)]
      simp only [frob_vanish_trace tailS, mul_zero, Finset.sum_const_zero, add_zero]

/-- Every `CharSumPseudorep d G R` defines a genuine `DegreeDPseudorep d G R`. -/
def toDegreeDPseudorep {d : ℕ} (S : CharSumPseudorep d G R) : DegreeDPseudorep d G R where
  trace := S.trace
  trace_one := by
    rw [trace]
    simp only [map_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  trace_comm x y := by
    simp only [trace, map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  frob_vanish := S.frob_vanish_trace

/-- Reindexing a `CharSumPseudorep` along a permutation `σ : Equiv.Perm (Fin d)`. -/
def reindex {d : ℕ} (σ : Equiv.Perm (Fin d)) (S : CharSumPseudorep d G R) :
    CharSumPseudorep d G R where
  chars i := S.chars (σ i)

/-- Permutation invariance of `CharSumPseudorep.trace` under `Equiv.Perm (Fin d)`. -/
theorem trace_reindex {d : ℕ} (σ : Equiv.Perm (Fin d)) (S : CharSumPseudorep d G R) (g : G) :
    (S.reindex σ).trace g = S.trace g :=
  Equiv.sum_comp σ (fun i ↦ S.chars i g)

/-- Direct sum of two character-sum pseudorepresentations of degrees `d₁` and `d₂`. -/
def directSum {d₁ d₂ : ℕ} (S₁ : CharSumPseudorep d₁ G R) (S₂ : CharSumPseudorep d₂ G R) :
    CharSumPseudorep (d₁ + d₂) G R where
  chars := Fin.addCases S₁.chars S₂.chars

/-- Additivity of trace under `CharSumPseudorep.directSum`. -/
theorem trace_directSum {d₁ d₂ : ℕ} (S₁ : CharSumPseudorep d₁ G R)
    (S₂ : CharSumPseudorep d₂ G R) (g : G) :
    (S₁.directSum S₂).trace g = S₁.trace g + S₂.trace g := by
  simp only [trace, directSum, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

end CharSumPseudorep

/-- The `k`-th Newton power-sum trace `newtonPowerTrace T k g = T (g ^ k)` of `T : G → R`. -/
def newtonPowerTrace {G R : Type*} [Monoid G] (T : G → R) (k : ℕ) (g : G) : R :=
  T (g ^ k)

/-- At `k = 1`, `newtonPowerTrace` recovers `T` itself. -/
theorem newtonPowerTrace_one {G R : Type*} [Monoid G] (T : G → R) (g : G) :
    newtonPowerTrace T 1 g = T g := by
  rw [newtonPowerTrace, pow_one]

/-- On a `CharSumPseudorep`, `newtonPowerTrace` equals `∑ i, χ_i(g)^k`. -/
theorem newtonPowerTrace_charSumPseudorep {G R : Type*} [Monoid G] [CommRing R] {d : ℕ}
    (S : CharSumPseudorep d G R) (k : ℕ) (g : G) :
    newtonPowerTrace S.trace k g = ∑ i : Fin d, S.chars i g ^ k := by
  simp only [newtonPowerTrace, CharSumPseudorep.trace, map_pow]

/-- Permutation invariance of `newtonPowerTrace` under `Equiv.Perm (Fin d)`. -/
theorem newtonPowerTrace_reindex {G R : Type*} [Monoid G] [CommRing R] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (S : CharSumPseudorep d G R) (k : ℕ) (g : G) :
    newtonPowerTrace (S.reindex σ).trace k g = newtonPowerTrace S.trace k g := by
  rw [newtonPowerTrace, newtonPowerTrace, S.trace_reindex]

/-- Additivity of `newtonPowerTrace` across `CharSumPseudorep.directSum`. -/
theorem newtonPowerTrace_directSum {G R : Type*} [Monoid G] [CommRing R] {d₁ d₂ : ℕ}
    (S₁ : CharSumPseudorep d₁ G R) (S₂ : CharSumPseudorep d₂ G R) (k : ℕ) (g : G) :
    newtonPowerTrace (S₁.directSum S₂).trace k g =
      newtonPowerTrace S₁.trace k g + newtonPowerTrace S₂.trace k g := by
  rw [newtonPowerTrace, newtonPowerTrace, newtonPowerTrace, S₁.trace_directSum]

/-- Multiplicative trace faithfulness: `T : G → R` separates elements of `G` via right-translation
test pairings `x ↦ T (g * x)`. -/
def IsTraceFaithful {G R : Type*} [Mul G] (T : G → R) : Prop :=
  ∀ g h : G, (∀ x : G, T (g * x) = T (h * x)) → g = h

/-- Multiplicative trace radical `{g : G | ∀ x : G, T.trace (g * x) = T.trace x}` as a submonoid
of `G`. -/
def traceRadical {G R : Type*} [Monoid G] [CommRing R] (T : CentralTrace G R) : Submonoid G where
  carrier := {g : G | ∀ x : G, T.trace (g * x) = T.trace x}
  one_mem' x := by rw [one_mul]
  mul_mem' {a b} ha hb x := by rw [mul_assoc, ha (b * x), hb x]

/-- On a group, `IsTraceFaithful T.trace` holds if and only if `traceRadical T = ⊥`. -/
theorem isTraceFaithful_iff_traceRadical_eq_bot {Γ R : Type*} [Group Γ] [CommRing R]
    (T : CentralTrace Γ R) :
    IsTraceFaithful T.trace ↔ traceRadical T = ⊥ := by
  constructor
  · intro hfaith
    ext g
    rw [Submonoid.mem_bot]
    refine ⟨fun hg ↦ hfaith g 1 fun x ↦ by rw [one_mul, hg x], ?_⟩
    rintro rfl x
    rw [one_mul]
  · intro hbot g h hgh
    have hmem : h⁻¹ * g ∈ traceRadical T := fun x ↦ by
      calc
        T.trace (h⁻¹ * g * x) = T.trace (h⁻¹ * (g * x)) := by rw [mul_assoc]
        _ = T.trace ((g * x) * h⁻¹) := T.trace_comm h⁻¹ (g * x)
        _ = T.trace (g * (x * h⁻¹)) := by rw [mul_assoc]
        _ = T.trace (h * (x * h⁻¹)) := hgh (x * h⁻¹)
        _ = T.trace ((x * h⁻¹) * h) := T.trace_comm h (x * h⁻¹)
        _ = T.trace x := by rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hbot, Submonoid.mem_bot] at hmem
    exact (inv_mul_eq_one.mp hmem).symm

/-- `Matrix.trace` on `Matrix (Fin 2) (Fin 2) R` satisfies `IsTraceFaithful` over every
commutative ring `R`. -/
theorem isTraceFaithful_matrix_two_trace {R : Type*} [CommRing R] :
    IsTraceFaithful (Matrix.trace : Matrix (Fin 2) (Fin 2) R → R) := by
  intro A B hAB
  have hdiff : A - B ∈ traceKernel (Matrix.traceLinearMap (Fin 2) R R) := by
    rw [mem_traceKernel_of_central Matrix.trace_mul_comm]
    intro X
    change Matrix.trace ((A - B) * X) = 0
    rw [sub_mul, Matrix.trace_sub, hAB X, sub_self]
  rw [matrix_two_traceKernel_eq_bot, TwoSidedIdeal.mem_bot] at hdiff
  exact sub_eq_zero.mp hdiff

end DegreeDAndFaithfulness

/-! ### Sharpness counterexamples -/

section Counterexamples

/-- Sharpness counterexample 1: scaling `Matrix.trace` on `Matrix (Fin 2) (Fin 2) ℤ` by `2`
preserves centrality `f (X * Y) = f (Y * X)`, yet violates `trace 1 = 2`, fails `frob_three` at
`(1, 1, 1)`, and admits no `QuadraticPseudorep` structure. -/
theorem scaled_matrix_trace_not_quadratic_pseudorep :
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      2 * Matrix.trace (X * Y) = 2 * Matrix.trace (Y * X)) ∧
    2 * Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2 ∧
    frobThreeExpr (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ 2 * Matrix.trace M) 1 1 1 ≠ 0 ∧
    ¬ ∃ T : QuadraticPseudorep (Matrix (Fin 2) (Fin 2) ℤ) ℤ,
        T.trace = fun M ↦ 2 * Matrix.trace M := by
  have h1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℤ) = 2 := matrix_two_trace_one
  refine ⟨fun X Y ↦ by rw [Matrix.trace_mul_comm], ?_, ?_, ?_⟩
  · rw [h1]
    norm_num
  · rw [frobThreeExpr_def, mul_one, mul_one, h1]
    norm_num
  · rintro ⟨T, hT⟩
    have hone : (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ 2 * Matrix.trace M) 1 = 2 := by
      rw [← hT, T.trace_one]
    dsimp only at hone
    rw [h1] at hone
    norm_num at hone

/-- Trivial `2 × 2` matrix representation `x ↦ 1` of the multiplicative monoid `ZMod 2`. -/
def charTwoTrivRep : ZMod 2 →* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- Scalar `2 × 2` matrix representation `x ↦ algebraMap (ZMod 2) _ x` of `ZMod 2`. -/
def charTwoScalarRep : ZMod 2 →* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  (algebraMap (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))).toMonoidHom

/-- Sharpness counterexample 2a: in characteristic `2`, `charTwoTrivRep` and `charTwoScalarRep`
induce identical `QuadraticPseudorep` traces on `ZMod 2`, while their true matrix determinants at
`0` are `1` versus `0` (`1 ≠ 0` in `ZMod 2`). -/
theorem char_two_trace_collision_distinct_dets :
    (∀ x : ZMod 2,
      (ofMatrixTwoRep charTwoTrivRep).trace x =
        (ofMatrixTwoRep charTwoScalarRep).trace x) ∧
    Matrix.det (charTwoTrivRep 0) = 1 ∧
    Matrix.det (charTwoScalarRep 0) = 0 ∧
    Matrix.det (charTwoTrivRep 0) ≠ Matrix.det (charTwoScalarRep 0) := by
  decide

/-- Permutation swap representation of `Multiplicative (ZMod 2)` into
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
def charTwoSwapGroupRep : Multiplicative (ZMod 2) →* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else Matrix.of ![![0, 1], ![1, 0]]
  map_one' := rfl
  map_mul' x y := by
    revert x y
    decide

/-- Sharpness counterexample 2b: on the group `Multiplicative (ZMod 2)` over `ZMod 2`, the
trivial representation and `charTwoSwapGroupRep` are distinct representations whose induced
`QuadraticPseudorep (Multiplicative (ZMod 2)) (ZMod 2)` traces are identically equal. -/
theorem char_two_unipotent_trace_collision :
    charTwoSwapGroupRep ≠ 1 ∧
    ∀ g : Multiplicative (ZMod 2),
      (ofMatrixTwoRep charTwoSwapGroupRep).trace g =
        (ofMatrixTwoRep
          (1 : Multiplicative (ZMod 2) →* Matrix (Fin 2) (Fin 2) (ZMod 2))).trace g := by
  refine ⟨?_, by decide⟩
  intro h
  have hval := congrArg (fun ρ ↦ ρ (Multiplicative.ofAdd (1 : ZMod 2)) 0 1) h
  revert hval
  decide

/-- Sharpness counterexample 3: the functional `M ↦ M 0 0 + M 0 1 + M 1 1` on
`Matrix (Fin 2) (Fin 2) ℤ` satisfies `f 1 = 2` (and `M ↦ M 0 0 + M 0 1` satisfies `f 1 = 1`),
yet both fail centrality on elementary matrices `E₀₁` and `E₁₁`. -/
theorem noncentral_entry_fails_comm :
    (let f : Matrix (Fin 2) (Fin 2) ℤ → ℤ := fun M ↦ M 0 0 + M 0 1 + M 1 1
     f 1 = 2 ∧
     f (Matrix.single 0 1 1 * Matrix.single 1 1 1) ≠
       f (Matrix.single 1 1 1 * Matrix.single 0 1 1) ∧
     ¬ ∃ T : QuadraticPseudorep (Matrix (Fin 2) (Fin 2) ℤ) ℤ, T.trace = f) ∧
    (let f₁ : Matrix (Fin 2) (Fin 2) ℤ → ℤ := fun M ↦ M 0 0 + M 0 1
     f₁ 1 = 1 ∧
     f₁ (Matrix.single 0 1 1 * Matrix.single 1 1 1) ≠
       f₁ (Matrix.single 1 1 1 * Matrix.single 0 1 1)) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide⟩⟩
  rintro ⟨T, hT⟩
  have hc := T.trace_comm (Matrix.single 0 1 1) (Matrix.single 1 1 1)
  rw [hT] at hc
  revert hc
  decide

/-- Sum of three trivial characters on `Multiplicative ℤ` over `ℤ`. -/
def threeTrivialCharSum : CharSumPseudorep 3 (Multiplicative ℤ) ℤ where
  chars _ := 1

/-- Sharpness counterexample 4: `threeTrivialCharSum` is a genuine `DegreeDPseudorep 3`, yet
violates `trace 1 = 2` and fails `frob_three` at `(1, 1, 1)`. -/
theorem degree_three_char_sum_not_quadratic_pseudorep :
    (∀ x : Fin 4 → Multiplicative ℤ, frobPoly threeTrivialCharSum.trace 4 x = 0) ∧
    threeTrivialCharSum.trace 1 ≠ 2 ∧
    frobThreeExpr threeTrivialCharSum.trace 1 1 1 ≠ 0 := by
  have htr : ∀ g : Multiplicative ℤ, threeTrivialCharSum.trace g = 3 := fun g ↦ by
    simp only [threeTrivialCharSum, CharSumPseudorep.trace, MonoidHom.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨threeTrivialCharSum.toDegreeDPseudorep.frob_vanish, ?_, ?_⟩
  · rw [htr]
    norm_num
  · simp only [frobThreeExpr_def, htr]
    norm_num

end Counterexamples

/-- Concrete integral `2 × 2` matrix algebra quadratic trace. -/
def matrixTwoIntAlgebraTrace : AlgebraQuadraticTrace (Matrix (Fin 2) (Fin 2) ℤ) ℤ :=
  matrixTwoAlgebraTrace ℤ

/-- Concrete rational `2 × 2` matrix algebra quadratic trace. -/
def matrixTwoRatAlgebraTrace : AlgebraQuadraticTrace (Matrix (Fin 2) (Fin 2) ℚ) ℚ :=
  matrixTwoAlgebraTrace ℚ

/-- Concrete integral `2 × 2` matrix quadratic pseudorepresentation. -/
def matrixTwoIntQuadratic : QuadraticPseudorep (Matrix (Fin 2) (Fin 2) ℤ) ℤ :=
  matrixTwoIntAlgebraTrace.toQuadraticPseudorep

/-- Concrete rational `2 × 2` matrix quadratic pseudorepresentation. -/
def matrixTwoRatQuadratic : QuadraticPseudorep (Matrix (Fin 2) (Fin 2) ℚ) ℚ :=
  matrixTwoRatAlgebraTrace.toQuadraticPseudorep

/-- Concrete integral `2 × 2` matrix central trace functional. -/
def matrixTwoIntCentralTrace : CentralTrace (Matrix (Fin 2) (Fin 2) ℤ) ℤ :=
  matrixTwoIntQuadratic.toCentralTrace

/-- Concrete rational `2 × 2` matrix central trace functional. -/
def matrixTwoRatCentralTrace : CentralTrace (Matrix (Fin 2) (Fin 2) ℚ) ℚ :=
  matrixTwoRatQuadratic.toCentralTrace

/-- Sign degree-one pseudorepresentation on `Equiv.Perm (Fin 3)` over `ℤ`. -/
def permThreeSignDegreeOne : DegreeOnePseudorep (Equiv.Perm (Fin 3)) ℤ :=
  DegreeOnePseudorep.permSignDegreeOne 3

/-- Sign degree-one pseudorepresentation on `Equiv.Perm (Fin 4)` over `ℤ`. -/
def permFourSignDegreeOne : DegreeOnePseudorep (Equiv.Perm (Fin 4)) ℤ :=
  DegreeOnePseudorep.permSignDegreeOne 4

/-- Rank-two split character-sum pseudorepresentation `sign + 1` on `Equiv.Perm (Fin 3)`. -/
def permThreeSignCharSum : CharSumPseudorep 2 (Equiv.Perm (Fin 3)) ℤ :=
  ⟨![DegreeOnePseudorep.equivMonoidHom permThreeSignDegreeOne, 1]⟩

/-- Degree-three trivial character-sum `DegreeDPseudorep` on `Multiplicative ℤ` over `ℤ`. -/
def threeTrivialDegreeD : DegreeDPseudorep 3 (Multiplicative ℤ) ℤ :=
  threeTrivialCharSum.toDegreeDPseudorep

/-- Degree-two `sign + 1` `DegreeDPseudorep` on `Equiv.Perm (Fin 3)` over `ℤ`. -/
def permThreeSignDegreeTwo : DegreeDPseudorep 2 (Equiv.Perm (Fin 3)) ℤ :=
  permThreeSignCharSum.toDegreeDPseudorep

end GaloisRepresentations.TaylorWilesTrace
