module

public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Finite Quadratic Extensions, Norm-One Tori of Order `p + 1`, and Inertial `ℓ`-Divisibility

At a rational prime `p` where a quaternion algebra `B / ℚ` ramifies, the maximal order `𝒪_{D_p}` of
the local division algebra `D_p / ℚ_p` has quadratic residue field `𝔽_{p²}`, and the depth-zero
discrete-series inertial quotient `𝒪_{D_p}ˣ / ℤ_pˣ (1 + Π_p 𝒪_{D_p}) ≃ 𝔽_{p²}ˣ / 𝔽_pˣ` is
canonically isomorphic by Hilbert's Theorem 90 to the finite norm-one torus
`T¹(𝔽_p) = ker(N : 𝔽_{p²}ˣ → 𝔽_pˣ)` of exact cardinality `p + 1`. By contrast, on split `GL₂(ℚ_p)`
the tame Nebentypus quotient `U₀(p) / U₁(p) ≃ 𝔽_pˣ` has order `p - 1`.

This module constructs `QuadFieldFp p d` on concrete coordinate pairs over `ZMod p` together with
its `2 × 2` regular matrix embedding `toMatrixRingHom`, proves the Frobenius conjugation law
`x ^ p = conj x` and surjectivity of `normUnitsHom`, establishes that `NormOneTorusFp p d` is a
cyclic group of exact cardinality `p + 1` parametrized by `(p - 1)`-st powers (alongside the
characteristic-`2` companion `GF4Field` of torus order `3 = 2 + 1` and explicit evaluations at
`p = 3, 5, 7, 11`), and proves the local inertial `ℓ`-divisibility dichotomy and odd-`ℓ` mutual
exclusivity, following K. A. Ribet (1990, *Invent. Math.* 100, 431-476) and F. Diamond and
R. Taylor (1994, *Invent. Math.* 115, 435-462, §1 and §3).

## Main declarations

* `NumberTheory.GaloisRepresentations.NormOneTorus.QuadFieldFp`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.QuadFieldFp.toMatrixRingHom`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.QuadFieldFp.conj`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.QuadFieldFp.quadNorm`: concrete quadratic
  extension `(ZMod p)[√d]`, `2 × 2` regular matrix representation, Galois conjugation, and norm.
* `NumberTheory.GaloisRepresentations.NormOneTorus.QuadFieldFp.pow_prime_eq_conj`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.normUnitsHom_surjective`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.card_normOneTorusFp`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.mem_normOneTorusFp_iff_exists_pow_sub_one`:
  Frobenius conjugation identity, surjectivity of the quadratic norm, exact cardinality `p + 1` of
  `NormOneTorusFp p d`, cyclicity, and Hilbert's Theorem 90 parametrization.
* `NumberTheory.GaloisRepresentations.NormOneTorus.GF4Field`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.NormOneTorusGF4`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.card_normOneTorusGF4`: characteristic-`2`
  companion `𝔽₄` with norm-one torus of exact cardinality `3 = 2 + 1`.
* `NumberTheory.GaloisRepresentations.NormOneTorus.dvd_card_zmod_units_iff_modEq_one`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.dvd_card_normOneTorusFp_iff_add_one_modEq_zero`,
  `NumberTheory.GaloisRepresentations.NormOneTorus.not_both_split_and_torus_dvd_of_odd_prime`:
  local inertial `ℓ`-divisibility dichotomy and mutual exclusivity for odd primes `ℓ`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.NormOneTorus

/-! ### Euler's Non-Square Criterion over `ZMod p` -/

/-- If `d : ZMod p` is not a square for a prime `p`, then `p ≠ 2`. -/
theorem prime_ne_two_of_not_isSquare {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hd : ¬ IsSquare d) : p ≠ 2 := by
  rintro rfl
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  exact hd (FiniteField.isSquare_of_char_two hchar d)

/-- Euler's criterion for a non-square `d : ZMod p`: `d ^ (p / 2) = -1`. -/
theorem nonsquare_pow_half_eq_neg_one {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hd : ¬ IsSquare d) : d ^ (p / 2) = -1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_not_isSquare hd
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd IsSquare.zero
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hdich := FiniteField.pow_dichotomy hchar hd0
  have hsq := (FiniteField.isSquare_iff hchar hd0).not.mp hd
  rw [hcard] at hdich hsq
  exact hdich.resolve_left hsq

/-! ### Quadratic Extension `QuadFieldFp p d` and `2 × 2` Matrix Realization -/

/-- Quadratic extension `(ZMod p)[√d]` represented on concrete coordinate pairs `(re, im)`. -/
@[ext]
structure QuadFieldFp (p : ℕ) (d : ZMod p) where
  /-- Base component `a` in `a + b √d`. -/
  re : ZMod p
  /-- Radical component `b` in `a + b √d`. -/
  im : ZMod p

/-- Equivalence between `QuadFieldFp p d` and `ZMod p × ZMod p`. -/
def QuadFieldFp.equivProd (p : ℕ) (d : ZMod p) : QuadFieldFp p d ≃ ZMod p × ZMod p where
  toFun x := (x.re, x.im)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scoped decidable equality on `QuadFieldFp p d`. -/
scoped instance instDecidableEqQuadFieldFp (p : ℕ) (d : ZMod p) :
    DecidableEq (QuadFieldFp p d) :=
  fun x y =>
    decidable_of_iff (QuadFieldFp.equivProd p d x = QuadFieldFp.equivProd p d y)
      (QuadFieldFp.equivProd p d).injective.eq_iff

/-- Scoped `Fintype` structure on `QuadFieldFp p d` when `p ≠ 0`. -/
scoped instance instFintypeQuadFieldFp (p : ℕ) [NeZero p] (d : ZMod p) :
    Fintype (QuadFieldFp p d) :=
  Fintype.ofEquiv (ZMod p × ZMod p) (QuadFieldFp.equivProd p d).symm

/-- Scoped commutative ring structure on `QuadFieldFp p d` with `(0, 1)² = (d, 0)`. -/
scoped instance instCommRingQuadFieldFp (p : ℕ) (d : ZMod p) :
    CommRing (QuadFieldFp p d) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc a b c := QuadFieldFp.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := QuadFieldFp.ext (zero_add a.re) (zero_add a.im)
  add_zero a := QuadFieldFp.ext (add_zero a.re) (add_zero a.im)
  add_comm a b := QuadFieldFp.ext (add_comm a.re b.re) (add_comm a.im b.im)
  neg_add_cancel a := QuadFieldFp.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  sub_eq_add_neg a b := QuadFieldFp.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  nsmul_zero a := QuadFieldFp.ext (zero_smul ℕ a.re) (zero_smul ℕ a.im)
  nsmul_succ n a := QuadFieldFp.ext (succ_nsmul a.re n) (succ_nsmul a.im n)
  zsmul_zero' a := QuadFieldFp.ext (zero_smul ℤ a.re) (zero_smul ℤ a.im)
  zsmul_succ' n a :=
    QuadFieldFp.ext (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a :=
    QuadFieldFp.ext (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.im)
  natCast_zero := QuadFieldFp.ext Nat.cast_zero rfl
  natCast_succ n := QuadFieldFp.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := QuadFieldFp.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := QuadFieldFp.ext (Int.cast_negSucc n) neg_zero.symm
  mul_assoc a b c := by
    ext
    · change (a.re * b.re + d * a.im * b.im) * c.re + d * (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re + d * b.im * c.im) + d * a.im * (b.re * c.im + b.im * c.re)
      ring
    · change (a.re * b.re + d * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + d * b.im * c.im)
      ring
  one_mul a := by
    ext
    · change 1 * a.re + d * 0 * a.im = a.re
      ring
    · change 1 * a.im + 0 * a.re = a.im
      ring
  mul_one a := by
    ext
    · change a.re * 1 + d * a.im * 0 = a.re
      ring
    · change a.re * 0 + a.im * 1 = a.im
      ring
  left_distrib a b c := by
    ext
    · change a.re * (b.re + c.re) + d * a.im * (b.im + c.im) =
        (a.re * b.re + d * a.im * b.im) + (a.re * c.re + d * a.im * c.im)
      ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
      ring
  right_distrib a b c := by
    ext
    · change (a.re + b.re) * c.re + d * (a.im + b.im) * c.im =
        (a.re * c.re + d * a.im * c.im) + (b.re * c.re + d * b.im * c.im)
      ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
        (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)
      ring
  zero_mul a := by
    ext
    · change 0 * a.re + d * 0 * a.im = 0
      ring
    · change 0 * a.im + 0 * a.re = 0
      ring
  mul_zero a := by
    ext
    · change a.re * 0 + d * a.im * 0 = 0
      ring
    · change a.re * 0 + a.im * 0 = 0
      ring
  mul_comm a b := by
    ext
    · change a.re * b.re + d * a.im * b.im = b.re * a.re + d * b.im * a.im
      ring
    · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
      ring

/-- Scoped characteristic-`p` instance on `QuadFieldFp p d`. -/
scoped instance instCharPQuadFieldFp (p : ℕ) (d : ZMod p) :
    CharP (QuadFieldFp p d) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : (n : ZMod p) = 0 := congr_arg QuadFieldFp.re hn
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    exact QuadFieldFp.ext ((ZMod.natCast_eq_zero_iff n p).mpr hdvd) rfl

namespace QuadFieldFp

@[simp] lemma zero_re (p : ℕ) (d : ZMod p) : (0 : QuadFieldFp p d).re = 0 := rfl

@[simp] lemma zero_im (p : ℕ) (d : ZMod p) : (0 : QuadFieldFp p d).im = 0 := rfl

@[simp] lemma one_re (p : ℕ) (d : ZMod p) : (1 : QuadFieldFp p d).re = 1 := rfl

@[simp] lemma one_im (p : ℕ) (d : ZMod p) : (1 : QuadFieldFp p d).im = 0 := rfl

@[simp] lemma add_re {p : ℕ} {d : ZMod p} (x y : QuadFieldFp p d) :
    (x + y).re = x.re + y.re := rfl

@[simp] lemma add_im {p : ℕ} {d : ZMod p} (x y : QuadFieldFp p d) :
    (x + y).im = x.im + y.im := rfl

@[simp] lemma neg_re {p : ℕ} {d : ZMod p} (x : QuadFieldFp p d) : (-x).re = -x.re := rfl

@[simp] lemma neg_im {p : ℕ} {d : ZMod p} (x : QuadFieldFp p d) : (-x).im = -x.im := rfl

@[simp] lemma mul_re {p : ℕ} {d : ZMod p} (x y : QuadFieldFp p d) :
    (x * y).re = x.re * y.re + d * x.im * y.im := rfl

@[simp] lemma mul_im {p : ℕ} {d : ZMod p} (x y : QuadFieldFp p d) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- Regular `2 × 2` matrix representation `((a, b), (d b, a))` of `QuadFieldFp p d`. -/
def toMatrixRingHom (p : ℕ) (d : ZMod p) :
    QuadFieldFp p d →+* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun x := Matrix.of ![![x.re, x.im], ![d * x.im, x.re]]
  map_one' := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · simp
      · rfl
  map_zero' := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · simp
      · rfl
  map_add' x y := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · simp [mul_add]
      · rfl
  map_mul' x y := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring

/-- Base-field inclusion `ZMod p →+* QuadFieldFp p d` sending `a ↦ ⟨a, 0⟩`. -/
def baseMap (p : ℕ) (d : ZMod p) : ZMod p →+* QuadFieldFp p d where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := QuadFieldFp.ext rfl (add_zero 0).symm
  map_mul' a b := QuadFieldFp.ext (by simp) (by simp)

/-- Galois conjugation `(a, b) ↦ (a, -b)` on `QuadFieldFp p d` as a ring endomorphism. -/
def conj (p : ℕ) (d : ZMod p) : QuadFieldFp p d →+* QuadFieldFp p d where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := QuadFieldFp.ext rfl neg_zero
  map_zero' := QuadFieldFp.ext rfl neg_zero
  map_add' x y := QuadFieldFp.ext rfl (neg_add x.im y.im)
  map_mul' x y := by
    ext
    · simp
    · simp
      ring

/-- Multiplicative quadratic norm `N(a, b) = a² - d b²` on `QuadFieldFp p d`. -/
def quadNorm (p : ℕ) (d : ZMod p) : QuadFieldFp p d →*₀ ZMod p where
  toFun x := x.re ^ 2 - d * x.im ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im]
    ring

@[simp]
lemma quadNorm_apply (p : ℕ) (d : ZMod p) (x : QuadFieldFp p d) :
    quadNorm p d x = x.re ^ 2 - d * x.im ^ 2 := rfl

/-- The `2 × 2` matrix representation `toMatrixRingHom p d` is injective. -/
theorem toMatrix_injective (p : ℕ) (d : ZMod p) :
    Function.Injective (toMatrixRingHom p d) := by
  intro x y h
  have h00 : toMatrixRingHom p d x 0 0 = toMatrixRingHom p d y 0 0 :=
    congr_fun (congr_fun h 0) 0
  have h01 : toMatrixRingHom p d x 0 1 = toMatrixRingHom p d y 0 1 :=
    congr_fun (congr_fun h 0) 1
  exact QuadFieldFp.ext h00 h01

/-- Determinant of `toMatrixRingHom p d x` coincides with `quadNorm p d x`. -/
theorem det_toMatrix_eq_quadNorm (p : ℕ) (d : ZMod p) (x : QuadFieldFp p d) :
    Matrix.det (toMatrixRingHom p d x) = quadNorm p d x := by
  rw [Matrix.det_fin_two]
  simp only [toMatrixRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, quadNorm_apply]
  ring

/-- Product `x * conj x` equals the scalar image `baseMap (quadNorm x)`. -/
theorem mul_conj_eq_baseMap_quadNorm (p : ℕ) (d : ZMod p) (x : QuadFieldFp p d) :
    x * conj p d x = baseMap p d (quadNorm p d x) := by
  ext
  · simp [conj, baseMap, quadNorm_apply]
    ring
  · simp [conj, baseMap]
    ring

/-- The base-field inclusion `baseMap p d` is injective. -/
theorem baseMap_injective (p : ℕ) (d : ZMod p) :
    Function.Injective (baseMap p d) :=
  fun _ _ h => congr_arg QuadFieldFp.re h

/-- Cardinality of `QuadFieldFp p d` equals `p ^ 2` for every `p ≠ 0`. -/
theorem card_eq_sq (p : ℕ) [NeZero p] (d : ZMod p) :
    Fintype.card (QuadFieldFp p d) = p ^ 2 := by
  rw [Fintype.card_congr (equivProd p d), Fintype.card_prod, ZMod.card, sq]

/-- Anisotropy of `quadNorm p d` when `p` is prime and `d` is a non-square in `ZMod p`. -/
theorem quadNorm_eq_zero_iff (p : ℕ) [Fact p.Prime] {d : ZMod p}
    (hd : ¬ IsSquare d) (x : QuadFieldFp p d) :
    quadNorm p d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [quadNorm_apply, sub_eq_zero] at h
    by_cases him : x.im = 0
    · rw [him, zero_pow two_ne_zero, mul_zero] at h
      exact QuadFieldFp.ext (sq_eq_zero_iff.mp h) him
    · exfalso
      apply hd
      refine ⟨x.re * x.im⁻¹, ?_⟩
      have him2 : x.im ^ 2 ≠ 0 := pow_ne_zero 2 him
      calc
        d = d * x.im ^ 2 * (x.im ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ him2, mul_one]
        _ = x.re ^ 2 * (x.im ^ 2)⁻¹ := by rw [← h]
        _ = (x.re * x.im⁻¹) * (x.re * x.im⁻¹) := by
            rw [← inv_pow]
            ring
  · rintro rfl
    exact map_zero (quadNorm p d)

end QuadFieldFp

/-- Scoped `Field` structure on `QuadFieldFp p d` when `p` is prime and `¬ IsSquare d`. -/
scoped instance instFieldQuadFieldFp (p : ℕ) [Fact p.Prime] (d : ZMod p)
    [hd : Fact (¬ IsSquare d)] :
    Field (QuadFieldFp p d) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congr_arg QuadFieldFp.re h)⟩
  inv x := ⟨x.re * (QuadFieldFp.quadNorm p d x)⁻¹, -(x.im * (QuadFieldFp.quadNorm p d x)⁻¹)⟩
  inv_zero := by
    ext
    · simp
    · simp
  mul_inv_cancel x hx := by
    have hnorm : QuadFieldFp.quadNorm p d x ≠ 0 :=
      mt (QuadFieldFp.quadNorm_eq_zero_iff p hd.out x).mp hx
    ext
    · simp only [QuadFieldFp.mul_re, QuadFieldFp.one_re]
      calc
        x.re * (x.re * (QuadFieldFp.quadNorm p d x)⁻¹) +
            d * x.im * -(x.im * (QuadFieldFp.quadNorm p d x)⁻¹)
            = (x.re ^ 2 - d * x.im ^ 2) * (QuadFieldFp.quadNorm p d x)⁻¹ := by ring
        _ = QuadFieldFp.quadNorm p d x * (QuadFieldFp.quadNorm p d x)⁻¹ := rfl
        _ = 1 := mul_inv_cancel₀ hnorm
    · simp only [QuadFieldFp.mul_im, QuadFieldFp.one_im]
      ring
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

namespace QuadFieldFp

/-- Cardinality of `(QuadFieldFp p d)ˣ` equals `p ^ 2 - 1`. -/
theorem card_units (p : ℕ) [Fact p.Prime] (d : ZMod p) [Fact (¬ IsSquare d)] :
    Fintype.card (QuadFieldFp p d)ˣ = p ^ 2 - 1 := by
  rw [Fintype.card_units, card_eq_sq]

/-- Radical basis element `√d = ⟨0, 1⟩` in `QuadFieldFp p d`. -/
def sqrtElem (p : ℕ) (d : ZMod p) : QuadFieldFp p d := ⟨0, 1⟩

private lemma sqrtElem_sq (p : ℕ) (d : ZMod p) :
    sqrtElem p d ^ 2 = baseMap p d d := by
  rw [sq]
  ext
  · simp [sqrtElem, baseMap]
  · simp [sqrtElem, baseMap]

/-- Frobenius conjugation law: for `¬ IsSquare d`, raising any `x : QuadFieldFp p d` to the
`p`-th power coincides with Galois conjugation `conj p d x`. -/
theorem pow_prime_eq_conj (p : ℕ) [hp : Fact p.Prime] {d : ZMod p}
    (hd : ¬ IsSquare d) (x : QuadFieldFp p d) :
    x ^ p = conj p d x := by
  have hp_ne_two : p ≠ 2 := prime_ne_two_of_not_isSquare hd
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp_ne_two
  have hp_decomp : 2 * (p / 2) + 1 = p := by omega
  have hx_split : x = baseMap p d x.re + baseMap p d x.im * sqrtElem p d := by
    ext
    · simp [baseMap, sqrtElem]
    · simp [baseMap, sqrtElem]
  have hexp : ExpChar (QuadFieldFp p d) p := ExpChar.prime hp.out
  have hsqrt_p : sqrtElem p d ^ p = -sqrtElem p d := by
    calc
      sqrtElem p d ^ p
          = sqrtElem p d ^ (2 * (p / 2) + 1) := by rw [hp_decomp]
      _ = (sqrtElem p d ^ 2) ^ (p / 2) * sqrtElem p d := by
          rw [pow_add, pow_mul, pow_one]
      _ = baseMap p d (d ^ (p / 2)) * sqrtElem p d := by
          rw [sqrtElem_sq, ← map_pow (baseMap p d)]
      _ = baseMap p d (-1) * sqrtElem p d := by
          rw [nonsquare_pow_half_eq_neg_one hd]
      _ = -sqrtElem p d := by
          ext
          · simp [baseMap, sqrtElem]
          · simp [baseMap, sqrtElem]
  calc
    x ^ p
        = (baseMap p d x.re + baseMap p d x.im * sqrtElem p d) ^ p := by
            nth_rw 1 [hx_split]
    _ = (baseMap p d x.re) ^ p + (baseMap p d x.im * sqrtElem p d) ^ p :=
        add_pow_expChar (baseMap p d x.re) (baseMap p d x.im * sqrtElem p d) p
    _ = baseMap p d (x.re ^ p) + baseMap p d (x.im ^ p) * (sqrtElem p d ^ p) := by
        rw [mul_pow, ← map_pow (baseMap p d), ← map_pow (baseMap p d)]
    _ = baseMap p d x.re + baseMap p d x.im * (-sqrtElem p d) := by
        rw [ZMod.pow_card, ZMod.pow_card, hsqrt_p]
    _ = conj p d x := by
        ext
        · simp [baseMap, sqrtElem, conj]
        · simp [baseMap, sqrtElem, conj]

/-- Raising any `x : QuadFieldFp p d` to the `(p + 1)`-st power yields `baseMap (quadNorm x)`. -/
theorem pow_prime_add_one_eq_baseMap_quadNorm (p : ℕ) [Fact p.Prime] {d : ZMod p}
    (hd : ¬ IsSquare d) (x : QuadFieldFp p d) :
    x ^ (p + 1) = baseMap p d (quadNorm p d x) := by
  rw [pow_succ, pow_prime_eq_conj p hd x, mul_comm, mul_conj_eq_baseMap_quadNorm]

end QuadFieldFp

/-! ### Norm-One Torus `NormOneTorusFp p d` of Exact Cardinality `p + 1` -/

/-- Unit-group quadratic norm homomorphism `(QuadFieldFp p d)ˣ →* (ZMod p)ˣ`. -/
def normUnitsHom (p : ℕ) (d : ZMod p) : (QuadFieldFp p d)ˣ →* (ZMod p)ˣ :=
  Units.map (QuadFieldFp.quadNorm p d).toMonoidHom

/-- The finite quadratic norm-one torus `T¹(𝔽_p) = ker(N : 𝔽_{p²}ˣ → 𝔽_pˣ)`. -/
def NormOneTorusFp (p : ℕ) (d : ZMod p) : Subgroup (QuadFieldFp p d)ˣ :=
  (normUnitsHom p d).ker

/-- Scoped `Fintype` structure on `NormOneTorusFp p d`. -/
noncomputable scoped instance instFintypeNormOneTorusFp (p : ℕ) [NeZero p] (d : ZMod p) :
    Fintype (NormOneTorusFp p d) :=
  Fintype.ofFinite (NormOneTorusFp p d)

/-- Membership in `NormOneTorusFp p d` holds iff `normUnitsHom p d u = 1`. -/
@[scoped simp]
lemma mem_normOneTorusFp_iff (p : ℕ) (d : ZMod p) (u : (QuadFieldFp p d)ˣ) :
    u ∈ NormOneTorusFp p d ↔ normUnitsHom p d u = 1 :=
  Iff.rfl

private lemma sq_sub_one_eq_mul {p : ℕ} (hp : 1 ≤ p) :
    p ^ 2 - 1 = (p - 1) * (p + 1) := by
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  zify [hp, hp2]
  ring

/-- Exponent-`(p + 1)` characterization: `u ∈ NormOneTorusFp p d ↔ u ^ (p + 1) = 1`. -/
theorem mem_normOneTorusFp_iff_pow_eq_one (p : ℕ) [Fact p.Prime] (d : ZMod p)
    [hd : Fact (¬ IsSquare d)] (u : (QuadFieldFp p d)ˣ) :
    u ∈ NormOneTorusFp p d ↔ u ^ (p + 1) = 1 := by
  have hval :
      ((u ^ (p + 1) : (QuadFieldFp p d)ˣ) : QuadFieldFp p d) =
        QuadFieldFp.baseMap p d ((normUnitsHom p d u : (ZMod p)ˣ) : ZMod p) := by
    rw [Units.val_pow_eq_pow_val, QuadFieldFp.pow_prime_add_one_eq_baseMap_quadNorm p hd.out]
    rfl
  rw [mem_normOneTorusFp_iff, ← Units.val_inj, ← Units.val_inj, hval]
  simp only [Units.val_one]
  exact ⟨fun h => by rw [h, map_one], fun h => QuadFieldFp.baseMap_injective p d h⟩

/-- The unit norm homomorphism `normUnitsHom p d : (QuadFieldFp p d)ˣ →* (ZMod p)ˣ` is
surjective for every prime `p` and non-square `d : ZMod p`. -/
theorem normUnitsHom_surjective (p : ℕ) [hp : Fact p.Prime] (d : ZMod p)
    [hd : Fact (¬ IsSquare d)] :
    Function.Surjective (normUnitsHom p d) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (QuadFieldFp p d)ˣ)
  have hcard_K : Nat.card (QuadFieldFp p d)ˣ = (p - 1) * (p + 1) := by
    rw [Nat.card_eq_fintype_card, QuadFieldFp.card_units p d, sq_sub_one_eq_mul hp.out.one_le]
  have hord_g : orderOf g = (p - 1) * (p + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard_K]
  have hp_pos : 0 < p + 1 := Nat.succ_pos p
  have hord_pow : orderOf (g ^ (p + 1)) = p - 1 := by
    rw [orderOf_pow' g hp_pos.ne', hord_g]
    have hgcd : Nat.gcd ((p - 1) * (p + 1)) (p + 1) = p + 1 :=
      Nat.gcd_mul_left_left (p - 1) (p + 1)
    rw [hgcd, Nat.mul_div_cancel _ hp_pos]
  let baseUnits : (ZMod p)ˣ →* (QuadFieldFp p d)ˣ :=
    Units.map (QuadFieldFp.baseMap p d).toMonoidHom
  have hbase_inj : Function.Injective baseUnits :=
    Units.map_injective (QuadFieldFp.baseMap_injective p d)
  have hg_pow_eq : g ^ (p + 1) = baseUnits (normUnitsHom p d g) := by
    apply Units.ext
    change ((g ^ (p + 1) : (QuadFieldFp p d)ˣ) : QuadFieldFp p d) =
      QuadFieldFp.baseMap p d ((normUnitsHom p d g : (ZMod p)ˣ) : ZMod p)
    rw [Units.val_pow_eq_pow_val, QuadFieldFp.pow_prime_add_one_eq_baseMap_quadNorm p hd.out]
    rfl
  have hord_im : orderOf (normUnitsHom p d g) = p - 1 := by
    rw [← orderOf_injective baseUnits hbase_inj (normUnitsHom p d g), ← hg_pow_eq, hord_pow]
  let H : Subgroup (ZMod p)ˣ := Subgroup.zpowers (normUnitsHom p d g)
  have hcard_H : Nat.card H = p - 1 := by
    rw [Nat.card_zpowers, hord_im]
  have hcard_Z : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
  have hH_top : H = ⊤ := Subgroup.eq_top_of_card_eq H (hcard_H.trans hcard_Z.symm)
  intro y
  have hy : y ∈ H := by
    rw [hH_top]
    trivial
  rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
  exact ⟨g ^ k, map_zpow (normUnitsHom p d) g k⟩

/-- The quadratic norm `quadNorm p d : QuadFieldFp p d → ZMod p` is surjective onto `ZMod p`. -/
theorem quadNorm_surjective (p : ℕ) [Fact p.Prime] {d : ZMod p}
    (hd : ¬ IsSquare d) :
    Function.Surjective (QuadFieldFp.quadNorm p d) := by
  have hdf : Fact (¬ IsSquare d) := ⟨hd⟩
  intro y
  by_cases hy : y = 0
  · subst hy
    exact ⟨0, map_zero (QuadFieldFp.quadNorm p d)⟩
  · obtain ⟨u, hu⟩ := normUnitsHom_surjective p d (Units.mk0 y hy)
    refine ⟨u.val, ?_⟩
    have hval : ((normUnitsHom p d u : (ZMod p)ˣ) : ZMod p) = y := by
      rw [hu, Units.val_mk0]
    exact hval

/-- Exact cardinality theorem: `Fintype.card (NormOneTorusFp p d) = p + 1` for every prime `p`
and non-square `d : ZMod p`. -/
theorem card_normOneTorusFp (p : ℕ) [hp : Fact p.Prime] (d : ZMod p)
    [Fact (¬ IsSquare d)] :
    Fintype.card (NormOneTorusFp p d) = p + 1 := by
  have hlagrange :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup (NormOneTorusFp p d)
  have hquot :
      Nat.card ((QuadFieldFp p d)ˣ ⧸ NormOneTorusFp p d) = Nat.card (ZMod p)ˣ :=
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective (normUnitsHom p d)
        (normUnitsHom_surjective p d)).toEquiv
  rw [hquot, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units p, QuadFieldFp.card_units p d] at hlagrange
  have hp_sub_pos : 0 < p - 1 := by
    have hp2 : 2 ≤ p := hp.out.two_le
    omega
  have hlhs : p ^ 2 - 1 = (p - 1) * (p + 1) := sq_sub_one_eq_mul hp.out.one_le
  rw [hlhs] at hlagrange
  exact (Nat.mul_left_cancel hp_sub_pos hlagrange).symm

/-- `NormOneTorusFp p d` is a cyclic group. -/
theorem isCyclic_normOneTorusFp (p : ℕ) [Fact p.Prime] (d : ZMod p)
    [Fact (¬ IsSquare d)] :
    IsCyclic (NormOneTorusFp p d) :=
  inferInstance

/-- Hilbert's Theorem 90 on `QuadFieldFp p d`: a unit `u` has norm `1` if and only if
`u = v ^ (p - 1)` for some `v : (QuadFieldFp p d)ˣ`. -/
theorem mem_normOneTorusFp_iff_exists_pow_sub_one (p : ℕ) [hp : Fact p.Prime]
    (d : ZMod p) [Fact (¬ IsSquare d)] (u : (QuadFieldFp p d)ˣ) :
    u ∈ NormOneTorusFp p d ↔ ∃ v : (QuadFieldFp p d)ˣ, v ^ (p - 1) = u := by
  rw [mem_normOneTorusFp_iff_pow_eq_one]
  have hprod : (p - 1) * (p + 1) = p ^ 2 - 1 := (sq_sub_one_eq_mul hp.out.one_le).symm
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (QuadFieldFp p d)ˣ)
    have hord_g : orderOf g = (p - 1) * (p + 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        QuadFieldFp.card_units p d, hprod]
    have hmem_pow : u ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      exact hg u
    rcases hmem_pow with ⟨k, rfl⟩
    rw [← pow_mul] at hu
    have hdvd : (p - 1) * (p + 1) ∣ k * (p + 1) := by
      rw [← hord_g]
      exact orderOf_dvd_of_pow_eq_one hu
    have hdvd_k : p - 1 ∣ k :=
      Nat.dvd_of_mul_dvd_mul_right (Nat.succ_pos p) hdvd
    rcases hdvd_k with ⟨m, rfl⟩
    refine ⟨g ^ m, ?_⟩
    rw [← pow_mul, mul_comm]
  · rintro ⟨v, rfl⟩
    rw [← pow_mul, hprod, ← QuadFieldFp.card_units p d, pow_card_eq_one]

/-! ### Characteristic-2 Companion `GF4Field` and Norm-One Torus of Order `3 = 2 + 1` -/

/-- The finite field `𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1)` in characteristic `2`. -/
@[ext]
structure GF4Field where
  /-- Constant coordinate in `1, ω` basis over `ZMod 2`. -/
  re : ZMod 2
  /-- `ω`-coordinate in `1, ω` basis over `ZMod 2`. -/
  im : ZMod 2

/-- Equivalence between `GF4Field` and `ZMod 2 × ZMod 2`. -/
def gf4EquivProd : GF4Field ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.re, x.im)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scoped decidable equality on `GF4Field`. -/
scoped instance instDecidableEqGF4Field : DecidableEq GF4Field :=
  fun x y => decidable_of_iff (gf4EquivProd x = gf4EquivProd y) gf4EquivProd.injective.eq_iff

/-- Scoped `Fintype` structure on `GF4Field`. -/
scoped instance instFintypeGF4Field : Fintype GF4Field :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) gf4EquivProd.symm

/-- Scoped commutative ring structure on `GF4Field` with `ω² = ω + 1`. -/
scoped instance instCommRingGF4Field : CommRing GF4Field where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc a b c := GF4Field.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := GF4Field.ext (zero_add a.re) (zero_add a.im)
  add_zero a := GF4Field.ext (add_zero a.re) (add_zero a.im)
  add_comm a b := GF4Field.ext (add_comm a.re b.re) (add_comm a.im b.im)
  neg_add_cancel a := GF4Field.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  sub_eq_add_neg a b := GF4Field.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  nsmul_zero a := GF4Field.ext (zero_smul ℕ a.re) (zero_smul ℕ a.im)
  nsmul_succ n a := GF4Field.ext (succ_nsmul a.re n) (succ_nsmul a.im n)
  zsmul_zero' a := GF4Field.ext (zero_smul ℤ a.re) (zero_smul ℤ a.im)
  zsmul_succ' n a :=
    GF4Field.ext (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a :=
    GF4Field.ext (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.im)
  natCast_zero := GF4Field.ext Nat.cast_zero rfl
  natCast_succ n := GF4Field.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := GF4Field.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := GF4Field.ext (Int.cast_negSucc n) neg_zero.symm
  mul_assoc a b c := by
    ext
    · change (a.re * b.re + a.im * b.im) * c.re + (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
        a.re * (b.re * c.re + b.im * c.im) + a.im * (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
    · change (a.re * b.re + a.im * b.im) * c.im +
          (a.re * b.im + a.im * b.re + a.im * b.im) * c.re +
          (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
        a.re * (b.re * c.im + b.im * c.re + b.im * c.im) +
          a.im * (b.re * c.re + b.im * c.im) +
          a.im * (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
  one_mul a := by
    ext
    · change 1 * a.re + 0 * a.im = a.re
      ring
    · change 1 * a.im + 0 * a.re + 0 * a.im = a.im
      ring
  mul_one a := by
    ext
    · change a.re * 1 + a.im * 0 = a.re
      ring
    · change a.re * 0 + a.im * 1 + a.im * 0 = a.im
      ring
  left_distrib a b c := by
    ext
    · change a.re * (b.re + c.re) + a.im * (b.im + c.im) =
        (a.re * b.re + a.im * b.im) + (a.re * c.re + a.im * c.im)
      ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) + a.im * (b.im + c.im) =
        (a.re * b.im + a.im * b.re + a.im * b.im) + (a.re * c.im + a.im * c.re + a.im * c.im)
      ring
  right_distrib a b c := by
    ext
    · change (a.re + b.re) * c.re + (a.im + b.im) * c.im =
        (a.re * c.re + a.im * c.im) + (b.re * c.re + b.im * c.im)
      ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re + (a.im + b.im) * c.im =
        (a.re * c.im + a.im * c.re + a.im * c.im) + (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
  zero_mul a := by
    ext
    · change 0 * a.re + 0 * a.im = 0
      ring
    · change 0 * a.im + 0 * a.re + 0 * a.im = 0
      ring
  mul_zero a := by
    ext
    · change a.re * 0 + a.im * 0 = 0
      ring
    · change a.re * 0 + a.im * 0 + a.im * 0 = 0
      ring
  mul_comm a b := by
    ext
    · change a.re * b.re + a.im * b.im = b.re * a.re + b.im * a.im
      ring
    · change a.re * b.im + a.im * b.re + a.im * b.im =
        b.re * a.im + b.im * a.re + b.im * a.im
      ring

/-- Scoped `Field` structure on `GF4Field` with inverse `⟨x.re + x.im, x.im⟩` (`= x²`). -/
scoped instance instFieldGF4Field : Field GF4Field where
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv x := ⟨x.re + x.im, x.im⟩
  inv_zero := by decide
  mul_inv_cancel x hx := by
    revert hx
    rcases x with ⟨a, b⟩
    fin_cases a
    · fin_cases b
      · intro h
        exact False.elim (h rfl)
      · intro _
        decide
    · fin_cases b
      · intro _
        decide
      · intro _
        decide
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Unit norm homomorphism `GF4Fieldˣ →* (ZMod 2)ˣ`. -/
def gf4NormUnitsHom : GF4Fieldˣ →* (ZMod 2)ˣ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- The norm-one torus `NormOneTorusGF4` of `GF4Fieldˣ`. -/
def NormOneTorusGF4 : Subgroup GF4Fieldˣ :=
  gf4NormUnitsHom.ker

/-- Scoped `Fintype` structure on `NormOneTorusGF4`. -/
noncomputable scoped instance instFintypeNormOneTorusGF4 : Fintype NormOneTorusGF4 :=
  Fintype.ofFinite NormOneTorusGF4

/-- `GF4Field` has exact cardinality `4 = 2 ^ 2`. -/
theorem card_gf4Field : Fintype.card GF4Field = 4 := by
  rw [Fintype.card_congr gf4EquivProd]
  decide

/-- `GF4Fieldˣ` has exact cardinality `3`. -/
theorem card_units_gf4Field : Fintype.card GF4Fieldˣ = 3 := by
  rw [Fintype.card_units, card_gf4Field]

/-- `NormOneTorusGF4` has exact cardinality `3 = 2 + 1`. -/
theorem card_normOneTorusGF4 : Fintype.card NormOneTorusGF4 = 3 := by
  have htop : NormOneTorusGF4 = ⊤ := by
    ext u
    simp [NormOneTorusGF4, gf4NormUnitsHom]
  rw [← Nat.card_eq_fintype_card, htop, Subgroup.card_top, Nat.card_eq_fintype_card,
    card_units_gf4Field]

/-! ### Explicit Small-Prime Evaluations (`p = 3, 5, 7, 11`) -/

/-- `2` is a quadratic non-residue in `ZMod 3`. -/
theorem not_isSquare_two_zmod_three : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨x, hx⟩
  revert hx
  fin_cases x
  · decide
  · decide
  · decide

/-- `2` is a quadratic non-residue in `ZMod 5`. -/
theorem not_isSquare_two_zmod_five : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨x, hx⟩
  revert hx
  fin_cases x
  · decide
  · decide
  · decide
  · decide
  · decide

/-- `3` is a quadratic non-residue in `ZMod 7`. -/
theorem not_isSquare_three_zmod_seven : ¬ IsSquare (3 : ZMod 7) := by
  rintro ⟨x, hx⟩
  revert hx
  fin_cases x
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- `2` is a quadratic non-residue in `ZMod 11`. -/
theorem not_isSquare_two_zmod_eleven : ¬ IsSquare (2 : ZMod 11) := by
  rintro ⟨x, hx⟩
  revert hx
  fin_cases x
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- At `p = 3, d = 2`, `NormOneTorusFp 3 2` has exact cardinality `4 = 3 + 1`. -/
theorem card_normOneTorusFp_three :
    Fintype.card (NormOneTorusFp 3 2) = 4 := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : Fact (¬ IsSquare (2 : ZMod 3)) := ⟨not_isSquare_two_zmod_three⟩
  exact card_normOneTorusFp 3 2

/-- At `p = 5, d = 2`, `NormOneTorusFp 5 2` has exact cardinality `6 = 5 + 1`. -/
theorem card_normOneTorusFp_five :
    Fintype.card (NormOneTorusFp 5 2) = 6 := by
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : Fact (¬ IsSquare (2 : ZMod 5)) := ⟨not_isSquare_two_zmod_five⟩
  exact card_normOneTorusFp 5 2

/-- At `p = 7, d = 3`, `NormOneTorusFp 7 3` has exact cardinality `8 = 7 + 1`. -/
theorem card_normOneTorusFp_seven :
    Fintype.card (NormOneTorusFp 7 3) = 8 := by
  have hp : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hd : Fact (¬ IsSquare (3 : ZMod 7)) := ⟨not_isSquare_three_zmod_seven⟩
  exact card_normOneTorusFp 7 3

/-- At `p = 11, d = 2`, `NormOneTorusFp 11 2` has exact cardinality `12 = 11 + 1`. -/
theorem card_normOneTorusFp_eleven :
    Fintype.card (NormOneTorusFp 11 2) = 12 := by
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hd : Fact (¬ IsSquare (2 : ZMod 11)) := ⟨not_isSquare_two_zmod_eleven⟩
  exact card_normOneTorusFp 11 2

/-! ### Local Inertial `ℓ`-Divisibility Dichotomy -/

/-- Split principal-series switch criterion: `ℓ` divides `|(ZMod p)ˣ|` iff `p ≡ 1 [MOD ℓ]`. -/
theorem dvd_card_zmod_units_iff_modEq_one (p : ℕ) [hp : Fact p.Prime] (ℓ : ℕ) :
    ℓ ∣ Fintype.card (ZMod p)ˣ ↔ p ≡ 1 [MOD ℓ] := by
  rw [ZMod.card_units p]
  have hp1 : 1 ≤ p := hp.out.one_le
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hp1]

/-- Supercuspidal discrete-series switch criterion: `ℓ` divides `|NormOneTorusFp p d|` iff
`p + 1 ≡ 0 [MOD ℓ]`. -/
theorem dvd_card_normOneTorusFp_iff_add_one_modEq_zero (p : ℕ) [Fact p.Prime]
    (d : ZMod p) [Fact (¬ IsSquare d)] (ℓ : ℕ) :
    ℓ ∣ Fintype.card (NormOneTorusFp p d) ↔ p + 1 ≡ 0 [MOD ℓ] := by
  rw [card_normOneTorusFp p d, Nat.modEq_zero_iff_dvd]

/-- Cauchy-Lagrange characterization of elements of prime order `ℓ` in `(ZMod p)ˣ`. -/
theorem exists_orderOf_eq_in_zmod_units_iff (p : ℕ) [Fact p.Prime] {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) :
    (∃ u : (ZMod p)ˣ, orderOf u = ℓ) ↔ p ≡ 1 [MOD ℓ] := by
  have hf : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← dvd_card_zmod_units_iff_modEq_one p ℓ]
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact orderOf_dvd_card
  · intro hdvd
    exact exists_prime_orderOf_dvd_card ℓ hdvd

/-- Cauchy-Lagrange characterization of elements of prime order `ℓ` in `NormOneTorusFp p d`. -/
theorem exists_orderOf_eq_in_normOneTorusFp_iff (p : ℕ) [Fact p.Prime]
    (d : ZMod p) [Fact (¬ IsSquare d)] {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    (∃ u : NormOneTorusFp p d, orderOf u = ℓ) ↔ p + 1 ≡ 0 [MOD ℓ] := by
  have hf : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← dvd_card_normOneTorusFp_iff_add_one_modEq_zero p d ℓ]
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact orderOf_dvd_card
  · intro hdvd
    exact exists_prime_orderOf_dvd_card ℓ hdvd

/-- Mutual exclusivity for odd primes `ℓ ≥ 3`: `ℓ` cannot divide both the split quotient order
`|(ZMod p)ˣ| = p - 1` and the norm-one torus order `|NormOneTorusFp p d| = p + 1`. -/
theorem not_both_split_and_torus_dvd_of_odd_prime (p : ℕ) [hp : Fact p.Prime]
    (d : ZMod p) [Fact (¬ IsSquare d)] {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_odd : ℓ ≠ 2) :
    ¬ (ℓ ∣ Fintype.card (ZMod p)ˣ ∧ ℓ ∣ Fintype.card (NormOneTorusFp p d)) := by
  rintro ⟨h_split, h_torus⟩
  rw [ZMod.card_units p] at h_split
  rw [card_normOneTorusFp p d] at h_torus
  have hdiff : (p + 1) - (p - 1) = 2 := by
    have hp1 : 1 ≤ p := hp.out.one_le
    omega
  have hdvd_two : ℓ ∣ 2 := by
    rw [← hdiff]
    exact Nat.dvd_sub h_torus h_split
  have heq : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hdvd_two
  exact hℓ_odd heq

/-- Sharpness at `ℓ = 2` (`p = 3, d = 2`): `2` divides both `|(ZMod 3)ˣ| = 2` and
`|NormOneTorusFp 3 2| = 4`, showing `ℓ ≠ 2` is indispensable in mutual exclusivity. -/
theorem two_dvd_both_split_and_torus_three :
    2 ∣ Fintype.card (ZMod 3)ˣ ∧ 2 ∣ Fintype.card (NormOneTorusFp 3 2) := by
  constructor
  · decide
  · rw [card_normOneTorusFp_three]
    decide

/-- Prime `ℓ`-divisibility of `|(QuadFieldFp p d)ˣ| = p² - 1` splits into the two local regimes. -/
theorem dvd_card_units_quadFieldFp_iff (p : ℕ) [hp : Fact p.Prime]
    (d : ZMod p) [Fact (¬ IsSquare d)] {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    ℓ ∣ Fintype.card (QuadFieldFp p d)ˣ ↔ p ≡ 1 [MOD ℓ] ∨ p + 1 ≡ 0 [MOD ℓ] := by
  rw [QuadFieldFp.card_units p d, ← dvd_card_zmod_units_iff_modEq_one p ℓ,
    ← dvd_card_normOneTorusFp_iff_add_one_modEq_zero p d ℓ, ZMod.card_units p,
    card_normOneTorusFp p d, sq_sub_one_eq_mul hp.out.one_le]
  exact hℓ.dvd_mul

end NumberTheory.GaloisRepresentations.NormOneTorus
