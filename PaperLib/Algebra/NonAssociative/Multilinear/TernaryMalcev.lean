module

public import PaperLib.Algebra.NonAssociative.Multilinear.Filippov
public import TauCeti.Algebra.CayleyDickson.Quaternion
import TauCeti.Algebra.CayleyDickson.Artin
import TauCeti.Algebra.CayleyDickson.Imaginary
import Mathlib.Tactic.LinearCombination

/-!
# Ternary Malcev Algebras from Cayley–Dickson Octonions

Following Pozhidaev (2001) and Pozhidaev–Saraiva (2006), any composition algebra $\mathbf{A}$
with involution $x \mapsto \bar{x}$ and symmetric bilinear form
$\langle x, y \rangle = \frac{1}{2}(x\bar{y} + y\bar{x})$ becomes a ternary Malcev algebra
$M(\mathbf{A})$ under the ternary bracket
$$[x, y, z] = (x\bar{y})z - \langle y, z \rangle x + \langle x, z \rangle y -
\langle x, y \rangle z.$$
Specializing $\mathbf{A}$ to the Cayley–Dickson octonions `TauCeti.CayleyDickson ℍ[R]` yields the
$8$-dimensional ternary Malcev algebra $M_8(R)$ (`PaperLib.MultilinearMap.ternaryMalcevMul R`):

1. *Symmetric octonion pairing and standard orthonormal basis*: `octonionBilin R`,
   `octonionBasisVec R`, `octonionLinearEquivPi R`, `octonionBasis R`, orthonormality, and
   Pozhidaev–Saraiva's orthonormal octonion identities (`star_mul_mul_star_of_orth`,
   `mul_star_mul_anti_of_orth`, `mul_star_mul_right_anti_of_orth`, `mul_mul_mul_of_orth`).
2. *Structure and simplicity of $M_8$*: `ternaryMalcevMul R`, alternation and anticommutativity
   over every commutative ring, failure of the $3$-Lie (Filippov) identity
   `not_isFilippov_ternaryMalcevMul`, perfection `derivedSubmodule_ternaryMalcevMul_eq_top`,
   simplicity `isSimple_ternaryMalcevMul` over characteristic-zero fields, and transport of
   *-preserving octonion ring automorphisms to `AlgEquiv (ternaryMalcevMul R) (ternaryMalcevMul R)`.

## Main definitions

* `PaperLib.MultilinearMap.octonionBilin`, `PaperLib.MultilinearMap.octonionBasisVec`,
  `PaperLib.MultilinearMap.octonionLinearEquivPi`, `PaperLib.MultilinearMap.octonionBasis`:
  canonical symmetric bilinear form and $8$-element orthonormal basis on
  `TauCeti.CayleyDickson ℍ[R]`.
* `PaperLib.MultilinearMap.ternaryMalcevMul`: Pozhidaev's $8$-dimensional ternary Malcev algebra
  $M_8(R)$ on `TauCeti.CayleyDickson ℍ[R]`.
* `PaperLib.MultilinearMap.AlgEquiv.ofCayleyDicksonStarRingEquiv`: transport of *-preserving
  octonion ring automorphisms to automorphisms of $M_8(R)$.

## Main results

* `PaperLib.MultilinearMap.octonionBilin_octonionBasisVec`,
  `PaperLib.MultilinearMap.octonionBilin_separatingLeft`,
  `PaperLib.MultilinearMap.star_mul_mul_star_of_orth`,
  `PaperLib.MultilinearMap.mul_star_mul_anti_of_orth`,
  `PaperLib.MultilinearMap.mul_star_mul_right_anti_of_orth`,
  `PaperLib.MultilinearMap.mul_mul_mul_of_orth`: orthonormality, nondegeneracy, and
  Pozhidaev–Saraiva orthonormal octonion identities.
* `PaperLib.MultilinearMap.isAlternatingMul_ternaryMalcevMul`,
  `PaperLib.MultilinearMap.isAnticommutativeMul_ternaryMalcevMul`,
  `PaperLib.MultilinearMap.not_isFilippov_ternaryMalcevMul`,
  `PaperLib.MultilinearMap.derivedSubmodule_ternaryMalcevMul_eq_top`,
  `PaperLib.MultilinearMap.isSimple_ternaryMalcevMul`: alternation, anticommutativity, non-$3$-Lie
  witness, perfection, and simplicity of $M_8$.

## References

* A. P. Pozhidaev, *$n$-Ary Mal'tsev Algebras*, Algebra and Logic **40** (2001), no. 3, 170–182,
  DOI `10.1023/a:1010212318874`.
* A. P. Pojidaev and P. Saraiva, *On Derivations of the Ternary Malcev Algebra $M_8$*, Comm.
  Algebra **34** (2006), no. 10, 3593–3608, DOI `10.1080/00927870600850743`.
* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press, 1966.
* K. A. Zhevlakov, A. M. Slin'ko, I. P. Shestakov, and A. I. Shirshov, *Rings that are nearly
  associative*, Academic Press, 1982.
-/

public section

open Function Finset TauCeti.CayleyDickson
open scoped Matrix Quaternion

namespace PaperLib.MultilinearMap

/-! ### 1. Symmetric octonion bilinear form and standard orthonormal basis -/

section OctonionBilinAndBasis
variable (R : Type*) [CommRing R]

/-- The canonical symmetric bilinear form $\langle x, y \rangle = \mathrm{Re}(x \bar{y})$ on the
Cayley–Dickson octonions `TauCeti.CayleyDickson ℍ[R]`, satisfying
$2\langle x, y \rangle \cdot 1 = x\bar{y} + y\bar{x}$ over any commutative ring `R`. -/
def octonionBilin : LinearMap.BilinForm R (TauCeti.CayleyDickson ℍ[R]) :=
  LinearMap.mk₂ R (fun x y ↦ (x * star y).fst.re)
    (fun x₁ x₂ y ↦ by simp [add_mul])
    (fun r x y ↦ by
      simp only [smul_mul_assoc, smul_fst, Quaternion.re_smul, smul_eq_mul])
    (fun x y₁ y₂ ↦ by simp [mul_add])
    (fun r x y ↦ by
      simp only [TauCeti.CayleyDickson.star_smul, mul_smul_comm, smul_fst,
        Quaternion.re_smul, smul_eq_mul])

@[simp, grind =] theorem octonionBilin_apply (x y : TauCeti.CayleyDickson ℍ[R]) :
    octonionBilin R x y = (x * star y).fst.re := by rfl

/-- Explicit coordinate formula for `PaperLib.MultilinearMap.octonionBilin`. -/
theorem octonionBilin_eq_sum_coords (x y : TauCeti.CayleyDickson ℍ[R]) :
    octonionBilin R x y =
      x.fst.re * y.fst.re + x.fst.imI * y.fst.imI +
      x.fst.imJ * y.fst.imJ + x.fst.imK * y.fst.imK +
      x.snd.re * y.snd.re + x.snd.imI * y.snd.imI +
      x.snd.imJ * y.snd.imJ + x.snd.imK * y.snd.imK := by
  simp only [octonionBilin_apply, mul_fst, star_fst, star_snd]
  simp only [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg,
    Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

/-- Symmetry of `PaperLib.MultilinearMap.octonionBilin`. -/
theorem octonionBilin_comm (x y : TauCeti.CayleyDickson ℍ[R]) :
    octonionBilin R x y = octonionBilin R y x := by
  rw [octonionBilin_eq_sum_coords, octonionBilin_eq_sum_coords]
  ring

/-- `PaperLib.MultilinearMap.octonionBilin R` is symmetric as a `LinearMap.BilinForm`. -/
theorem octonionBilin_isSymm : (octonionBilin R).IsSymm :=
  ⟨octonionBilin_comm R⟩

/-- Diagonal evaluation `⟪x, x⟫ = normSq x`. -/
@[grind =] theorem octonionBilin_self (x : TauCeti.CayleyDickson ℍ[R]) :
    octonionBilin R x x = normSq x := by
  rw [octonionBilin_eq_sum_coords, normSq_def, Quaternion.normSq_def', Quaternion.normSq_def']
  ring

/-- Characteristic-free polarization identity
$(2 \langle x, y \rangle) \cdot 1 = x \bar{y} + y \bar{x}$. -/
theorem two_smul_octonionBilin_smul_one (x y : TauCeti.CayleyDickson ℍ[R]) :
    (2 * octonionBilin R x y) • (1 : TauCeti.CayleyDickson ℍ[R]) = x * star y + y * star x := by
  have hstar : star (x * star y) = y * star x := by simp [star_mul]
  rw [← hstar, self_add_star, trace_apply, octonionBilin_apply]

/-- When `2` is invertible in `R`,
$\langle x, y \rangle \cdot 1 = \frac{1}{2}(x\bar{y} + y\bar{x})$. -/
theorem octonionBilin_smul_one_eq_half [Invertible (2 : R)]
    (x y : TauCeti.CayleyDickson ℍ[R]) :
    octonionBilin R x y • (1 : TauCeti.CayleyDickson ℍ[R]) =
      ⅟(2 : R) • (x * star y + y * star x) := by
  rw [← two_smul_octonionBilin_smul_one, smul_smul, ← mul_assoc, invOf_mul_self, one_mul]

/-- Standard orthonormal basis vectors $e_1, \dots, e_8$ (`0`-indexed `Fin 8`) of
`TauCeti.CayleyDickson ℍ[R]`:
$e_1 = 1, e_2 = a, e_3 = b, e_4 = ab, e_5 = c, e_6 = ac, e_7 = bc, e_8 = abc$. -/
@[expose] def octonionBasisVec : Fin 8 → TauCeti.CayleyDickson ℍ[R]
  | 0 => ⟨1, 0⟩
  | 1 => ⟨⟨0, 1, 0, 0⟩, 0⟩
  | 2 => ⟨⟨0, 0, 1, 0⟩, 0⟩
  | 3 => ⟨⟨0, 0, 0, 1⟩, 0⟩
  | 4 => ⟨0, 1⟩
  | 5 => ⟨0, ⟨0, 1, 0, 0⟩⟩
  | 6 => ⟨0, ⟨0, 0, 1, 0⟩⟩
  | 7 => ⟨0, ⟨0, 0, 0, 1⟩⟩

/-- Coordinate linear equivalence `TauCeti.CayleyDickson ℍ[R] ≃ₗ[R] (Fin 8 → R)`. -/
def octonionLinearEquivPi : TauCeti.CayleyDickson ℍ[R] ≃ₗ[R] (Fin 8 → R) where
  toFun x := ![x.fst.re, x.fst.imI, x.fst.imJ, x.fst.imK,
    x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK]
  invFun v := ⟨⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

/-- The standard $8$-element orthonormal $R$-basis of `TauCeti.CayleyDickson ℍ[R]`. -/
noncomputable def octonionBasis : Module.Basis (Fin 8) R (TauCeti.CayleyDickson ℍ[R]) :=
  Module.Basis.ofEquivFun (octonionLinearEquivPi R)

@[simp, grind =] theorem octonionBasis_apply (i : Fin 8) :
    octonionBasis R i = octonionBasisVec R i := by
  simp only [octonionBasis, Module.Basis.coe_ofEquivFun]
  fin_cases i <;> rfl

@[simp, grind =] theorem octonionBasis_repr_apply (x : TauCeti.CayleyDickson ℍ[R]) (i : Fin 8) :
    (octonionBasis R).repr x i = octonionLinearEquivPi R x i := by
  simp [octonionBasis]

/-- Coordinate expansion of `PaperLib.MultilinearMap.octonionBilin` in `octonionBasis R`. -/
theorem octonionBilin_eq_sum_repr (x y : TauCeti.CayleyDickson ℍ[R]) :
    octonionBilin R x y = ∑ i : Fin 8, (octonionBasis R).repr x i * (octonionBasis R).repr y i := by
  rw [octonionBilin_eq_sum_coords, Fin.sum_univ_eight]
  simp only [octonionBasis_repr_apply, octonionLinearEquivPi, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  rfl

/-- Orthonormality of the standard basis `octonionBasisVec R` with respect to `octonionBilin R`. -/
@[grind =] theorem octonionBilin_octonionBasisVec (i j : Fin 8) :
    octonionBilin R (octonionBasisVec R i) (octonionBasisVec R j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [octonionBasisVec]

/-- Left-nondegeneracy of `PaperLib.MultilinearMap.octonionBilin K` over any field `K`. -/
theorem octonionBilin_separatingLeft (K : Type*) [Field K] :
    (octonionBilin K).SeparatingLeft := by
  intro x hx
  apply (octonionBasis K).repr.injective
  ext i
  have h := hx (octonionBasisVec K i)
  rw [octonionBilin_eq_sum_repr, Finset.sum_eq_single i] at h
  · have hii : (octonionBasis K).repr (octonionBasisVec K i) i = 1 := by
      rw [← octonionBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    simpa [hii] using h
  · intro j _ hji
    have hcoord : (octonionBasis K).repr (octonionBasisVec K i) j = 0 := by
      rw [← octonionBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hji]
    rw [hcoord, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Multiplicative relations among the standard basis elements $e_1, \dots, e_8$:
$e_4 = e_2 e_3$, $e_6 = e_2 e_5$, $e_7 = e_3 e_5$, $e_8 = e_4 e_5 = (e_2 e_3) e_5$, and
$e_3 e_6 = e_8$. -/
theorem octonionBasisVec_mul_relations :
    octonionBasisVec R 1 * octonionBasisVec R 2 = octonionBasisVec R 3 ∧
    octonionBasisVec R 1 * octonionBasisVec R 4 = octonionBasisVec R 5 ∧
    octonionBasisVec R 2 * octonionBasisVec R 4 = octonionBasisVec R 6 ∧
    octonionBasisVec R 3 * octonionBasisVec R 4 = octonionBasisVec R 7 ∧
    (octonionBasisVec R 1 * octonionBasisVec R 2) * octonionBasisVec R 4 = octonionBasisVec R 7 ∧
    octonionBasisVec R 2 * octonionBasisVec R 5 = octonionBasisVec R 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [octonionBasisVec]

end OctonionBilinAndBasis

/-! ### 2. Orthonormal octonion identities -/

section OrthonormalIdentities
variable {R : Type*} [CommRing R]

/-- An element `u : TauCeti.CayleyDickson ℍ[R]` orthogonal to `1` (`u.fst.re = 0`) satisfies
`star u = -u`. -/
theorem star_eq_neg_of_octonionBilin_one {u : TauCeti.CayleyDickson ℍ[R]}
    (hu1 : octonionBilin R 1 u = 0) : star u = -u := by
  have hre : u.fst.re = 0 := by simpa [octonionBilin_eq_sum_coords] using hu1
  ext <;> simp [hre]

/-- If `u` is orthogonal to `1` and `octonionBilin R u u = 1`, then `u * u = -1`. -/
theorem mul_self_eq_neg_one_of_orth {u : TauCeti.CayleyDickson ℍ[R]}
    (hu1 : octonionBilin R 1 u = 0) (huu : octonionBilin R u u = 1) :
    u * u = -1 := by
  have htr : trace u = 0 := by
    rw [trace_apply]
    have hre : u.fst.re = 0 := by simpa [octonionBilin_eq_sum_coords] using hu1
    simp [hre]
  have hnorm : normSq u = 1 := by
    rwa [← octonionBilin_self R u]
  rw [mul_self, htr, hnorm, zero_smul, one_smul, zero_sub]

/-- Orthogonal imaginary octonions anticommute: if `1, u, v` are mutually orthogonal, then
`u * v = -(v * u)`. -/
theorem mul_eq_neg_mul_of_orth {u v : TauCeti.CayleyDickson ℍ[R]}
    (hu1 : octonionBilin R 1 u = 0) (hv1 : octonionBilin R 1 v = 0)
    (huv : octonionBilin R u v = 0) : u * v = -(v * u) := by
  have hsu : star u = -u := star_eq_neg_of_octonionBilin_one hu1
  have h0 := two_smul_octonionBilin_smul_one R u v
  rw [huv, mul_zero, zero_smul] at h0
  have h1 : u * star v + v * star u = 0 := h0.symm
  have hsv : star v = -v := star_eq_neg_of_octonionBilin_one hv1
  rw [hsv, hsu, mul_neg, mul_neg] at h1
  have h2 : u * v + v * u = 0 := by
    have h1' := congrArg Neg.neg h1
    simpa [neg_add_rev, add_comm] using h1'
  exact eq_neg_of_add_eq_zero_left h2

/-- First Pozhidaev–Saraiva orthonormal identity (`\eqref{uvw}`): if `1, u, v` are mutually
orthogonal and `octonionBilin R u u = 1`, then `star u * v * star u = -star v`. -/
theorem star_mul_mul_star_of_orth {u v : TauCeti.CayleyDickson ℍ[R]}
    (hu1 : octonionBilin R 1 u = 0) (hv1 : octonionBilin R 1 v = 0)
    (huu : octonionBilin R u u = 1) (huv : octonionBilin R u v = 0) :
    star u * v * star u = -star v := by
  have hsu : star u = -u := star_eq_neg_of_octonionBilin_one hu1
  have hsv : star v = -v := star_eq_neg_of_octonionBilin_one hv1
  have hanti : u * v = -(v * u) := mul_eq_neg_mul_of_orth hu1 hv1 huv
  have hu2 : u * u = -1 := mul_self_eq_neg_one_of_orth hu1 huu
  rw [hsu, hsv, neg_mul, mul_neg, neg_neg, hanti, neg_neg]
  calc
    -((v * u) * u) = -(v * (u * u)) := by rw [right_alternative]
    _ = -(v * (-1)) := by rw [hu2]
    _ = v := by simp

/-- Second Pozhidaev–Saraiva orthonormal identity (`\eqref{uvw}`): if `1, u, v, w` are mutually
orthogonal, then `(u * star v) * w = -((u * star w) * v)`. -/
theorem mul_star_mul_anti_of_orth {u v w : TauCeti.CayleyDickson ℍ[R]}
    (_hu1 : octonionBilin R 1 u = 0) (hv1 : octonionBilin R 1 v = 0)
    (hw1 : octonionBilin R 1 w = 0) (_huv : octonionBilin R u v = 0)
    (_huw : octonionBilin R u w = 0) (hvw : octonionBilin R v w = 0) :
    (u * star v) * w = -((u * star w) * v) := by
  have hsv : star v = -v := star_eq_neg_of_octonionBilin_one hv1
  have hsw : star w = -w := star_eq_neg_of_octonionBilin_one hw1
  rw [hsv, hsw, mul_neg, neg_mul, mul_neg, neg_mul, neg_inj]
  have hvw_anti : v * w = -(w * v) := mul_eq_neg_mul_of_orth hv1 hw1 hvw
  have hswap : associator u w v = -associator u v w := associator_swap_right u v w
  have hsub : associator u v w + associator u w v = 0 := by rw [hswap]; abel
  unfold associator at hsub
  have hsum : u * (v * w) + u * (w * v) = 0 := by rw [hvw_anti, mul_neg]; abel
  calc
    (u * v) * w = ((u * v) * w - u * (v * w)) + u * (v * w) := by abel
    _ = -((u * w) * v - u * (w * v)) + (-(u * (w * v))) := by
      rw [eq_neg_of_add_eq_zero_left hsub, eq_neg_of_add_eq_zero_left hsum]
    _ = -((u * w) * v) := by abel

/-- Third Pozhidaev–Saraiva orthonormal identity (`\eqref{uvw}`): if `1, u, v, w` are mutually
orthogonal, then `u * (star v * w) = -(v * (star u * w))`. -/
theorem mul_star_mul_right_anti_of_orth {u v w : TauCeti.CayleyDickson ℍ[R]}
    (hu1 : octonionBilin R 1 u = 0) (hv1 : octonionBilin R 1 v = 0)
    (_hw1 : octonionBilin R 1 w = 0) (huv : octonionBilin R u v = 0)
    (_huw : octonionBilin R u w = 0) (_hvw : octonionBilin R v w = 0) :
    u * (star v * w) = -(v * (star u * w)) := by
  have hsu : star u = -u := star_eq_neg_of_octonionBilin_one hu1
  have hsv : star v = -v := star_eq_neg_of_octonionBilin_one hv1
  rw [hsu, hsv, neg_mul, mul_neg, neg_mul, mul_neg, neg_inj]
  have huv_anti : u * v = -(v * u) := mul_eq_neg_mul_of_orth hu1 hv1 huv
  have hswap : associator v u w = -associator u v w := associator_swap_left u v w
  have hsub : associator u v w + associator v u w = 0 := by rw [hswap]; abel
  unfold associator at hsub
  have hassoc : (v * u) * w - v * (u * w) = -((u * v) * w - u * (v * w)) :=
    eq_neg_of_add_eq_zero_right hsub
  calc
    u * (v * w) = (u * v) * w - ((u * v) * w - u * (v * w)) := by abel
    _ = (u * v) * w + ((v * u) * w - v * (u * w)) := by
      rw [hassoc]; abel
    _ = -(v * u) * w + ((v * u) * w - v * (u * w)) := by rw [huv_anti]
    _ = -(v * (u * w)) := by rw [neg_mul]; abel

/-- Product of two orthogonal imaginary octonions is orthogonal to `1`. -/
theorem octonionBilin_one_mul_eq_zero_of_orth {v w : TauCeti.CayleyDickson ℍ[R]}
    (hv1 : octonionBilin R 1 v = 0) (hw1 : octonionBilin R 1 w = 0)
    (hvw : octonionBilin R v w = 0) : octonionBilin R 1 (v * w) = 0 := by
  have hv_re : v.fst.re = 0 := by simpa [octonionBilin_eq_sum_coords] using hv1
  have hw_re : w.fst.re = 0 := by simpa [octonionBilin_eq_sum_coords] using hw1
  rw [octonionBilin_eq_sum_coords] at hvw ⊢
  simp only [one_fst, one_snd, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero, one_mul, zero_mul, add_zero, mul_fst, Quaternion.re_sub,
    Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  rw [hv_re, hw_re] at hvw ⊢
  linear_combination -hvw

/-- Cyclic invariance `⟪u, v * w⟫ = ⟪w, u * v⟫` for imaginary octonions `u, v, w`. -/
theorem octonionBilin_mul_cycle_of_orth {u v w : TauCeti.CayleyDickson ℍ[R]}
    (hu1 : octonionBilin R 1 u = 0) (hv1 : octonionBilin R 1 v = 0)
    (hw1 : octonionBilin R 1 w = 0) :
    octonionBilin R u (v * w) = octonionBilin R w (u * v) := by
  have hsu : star u = -u := star_eq_neg_of_octonionBilin_one hu1
  have hsv : star v = -v := star_eq_neg_of_octonionBilin_one hv1
  have hsw : star w = -w := star_eq_neg_of_octonionBilin_one hw1
  simp only [octonionBilin_apply, star_mul, hsu, hsv, hsw, neg_mul, mul_neg, neg_neg]
  exact (re_mul_comm u (w * v)).trans (re_mul_mul w v u)

/-- General Moufang orthonormal identity on imaginary octonions: if `1, u, v, w` are pairwise
orthogonal and `octonionBilin R u u = 1`, then
`(u * v) * (w * u) = v * w - (2 * octonionBilin R u (v * w)) • u`. -/
theorem mul_mul_mul_eq_sub_orth {u v w : TauCeti.CayleyDickson ℍ[R]}
    (hu1 : octonionBilin R 1 u = 0) (hv1 : octonionBilin R 1 v = 0)
    (hw1 : octonionBilin R 1 w = 0) (huu : octonionBilin R u u = 1)
    (hvw : octonionBilin R v w = 0) :
    (u * v) * (w * u) = v * w - (2 * octonionBilin R u (v * w)) • u := by
  have hsu : star u = -u := star_eq_neg_of_octonionBilin_one hu1
  have hvw1 : octonionBilin R 1 (v * w) = 0 := octonionBilin_one_mul_eq_zero_of_orth hv1 hw1 hvw
  have hsvw : star (v * w) = -(v * w) := star_eq_neg_of_octonionBilin_one hvw1
  have hpol := two_smul_octonionBilin_smul_one R u (v * w)
  rw [hsvw, hsu, mul_neg, mul_neg] at hpol
  have hpol_mul : ((2 * octonionBilin R u (v * w)) • (1 : TauCeti.CayleyDickson ℍ[R])) * u =
      (-(u * (v * w)) + -(v * w * u)) * u := congrArg (· * u) hpol
  rw [smul_mul_assoc, one_mul, add_mul, neg_mul, neg_mul, right_alternative,
    mul_self_eq_neg_one_of_orth hu1 huu, mul_neg_one, neg_neg] at hpol_mul
  calc
    (u * v) * (w * u) = u * (v * w) * u := moufang_middle v w u
    _ = v * w - (-((u * (v * w)) * u) + v * w) := by abel
    _ = v * w - (2 * octonionBilin R u (v * w)) • u := by rw [← hpol_mul]

/-- Moufang orthonormal identity (`\eqref{mou}`): if `1, u, v, w` are mutually orthogonal,
`octonionBilin R u u = 1`, and `octonionBilin R u (v * w) = 0`, then
`(u * v) * (w * u) = v * w`. -/
theorem mul_mul_mul_of_orth {u v w : TauCeti.CayleyDickson ℍ[R]}
    (hu1 : octonionBilin R 1 u = 0) (hv1 : octonionBilin R 1 v = 0)
    (hw1 : octonionBilin R 1 w = 0) (huu : octonionBilin R u u = 1)
    (hvw : octonionBilin R v w = 0) (huvw : octonionBilin R u (v * w) = 0) :
    (u * v) * (w * u) = v * w := by
  rw [mul_mul_mul_eq_sub_orth hu1 hv1 hw1 huu hvw, huvw, mul_zero, zero_smul, sub_zero]

end OrthonormalIdentities

/-! ### 3. Pozhidaev's ternary Malcev algebra $M_8$ -/

section TernaryMalcevM8
variable (R : Type*) [CommRing R]

/-- Pozhidaev's ternary Malcev multiplication on `TauCeti.CayleyDickson ℍ[R]`:
$[x, y, z] = (x\bar{y})z - \langle y, z \rangle x + \langle x, z \rangle y -
\langle x, y \rangle z$. -/
def ternaryMalcevMul :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ TauCeti.CayleyDickson ℍ[R])
      (TauCeti.CayleyDickson ℍ[R]) where
  toFun x :=
    (x 0 * star (x 1)) * x 2 -
      octonionBilin R (x 1) (x 2) • x 0 +
      octonionBilin R (x 0) (x 2) • x 1 -
      octonionBilin R (x 0) (x 1) • x 2
  map_update_add' x i a b := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;>
      simp [add_mul, mul_add, star_add, smul_add, add_smul] <;>
      abel
  map_update_smul' x i r a := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;>
      simp [smul_mul_assoc, mul_smul_comm, TauCeti.CayleyDickson.star_smul,
        smul_sub, smul_add, smul_smul, mul_comm r]

/-- Explicit evaluation formula for `PaperLib.MultilinearMap.ternaryMalcevMul`. -/
theorem ternaryMalcevMul_apply (x : Fin 3 → TauCeti.CayleyDickson ℍ[R]) :
    ternaryMalcevMul R x =
      (x 0 * star (x 1)) * x 2 -
        octonionBilin R (x 1) (x 2) • x 0 +
        octonionBilin R (x 0) (x 2) • x 1 -
        octonionBilin R (x 0) (x 1) • x 2 := by rfl

private theorem octonion_triple_cancel_outer (a b : TauCeti.CayleyDickson ℍ[R]) :
    (a * star b) * a - octonionBilin R b a • a +
      normSq a • b - octonionBilin R a b • a = 0 := by
  have hflex : (a * star b) * a = a * (star b * a) := flexible a (star b)
  have hpol := two_smul_octonionBilin_smul_one R a b
  have hpol_mul : a * ((2 * octonionBilin R a b) • (1 : TauCeti.CayleyDickson ℍ[R])) =
      a * (a * star b + b * star a) := congrArg (a * ·) hpol
  rw [mul_smul_comm, mul_one, mul_add, ← left_alternative] at hpol_mul
  have hcomm_sum : a * star b + b * star a = star b * a + star a * b := by
    have h2 := two_smul_octonionBilin_smul_one R (star b) (star a)
    rw [star_star, star_star] at h2
    have hbil : octonionBilin R (star b) (star a) = octonionBilin R a b := by
      rw [octonionBilin_eq_sum_coords, octonionBilin_eq_sum_coords]
      simp only [star_fst, star_snd, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg,
        Quaternion.imJ_neg, Quaternion.imK_neg]
      ring
    rw [hbil] at h2
    exact hpol.symm.trans h2
  have h1 : a * (star b * a) =
      (2 * octonionBilin R a b) • a - normSq a • b := by
    have hmul2 : a * (star a * b) = normSq a • b := mul_star_mul_left (x := a) (y := b)
    have hadd := congrArg (a * ·) hcomm_sum
    rw [mul_add, mul_add, ← left_alternative, hmul2] at hadd
    have hadd2 : a * (star b * a) + normSq a • b = (2 * octonionBilin R a b) • a :=
      hadd.symm.trans hpol_mul.symm
    exact eq_sub_of_add_eq hadd2
  rw [hflex, h1, two_mul, add_smul, octonionBilin_comm R b a]
  abel

/-- `PaperLib.MultilinearMap.ternaryMalcevMul R` is alternating over every commutative ring `R`. -/
theorem isAlternatingMul_ternaryMalcevMul : IsAlternatingMul (ternaryMalcevMul R) := by
  rw [isAlternatingMul_iff]
  intro x i j hij hEq
  have hpair : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨
      (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ternaryMalcevMul_apply, hEq, self_mul_star, smul_mul_assoc, one_mul, octonionBilin_self,
      octonionBilin_comm R (x 1) (x 2)]
    abel
  · rw [ternaryMalcevMul_apply, hEq, self_mul_star, smul_mul_assoc, one_mul, octonionBilin_self,
      octonionBilin_comm R (x 0) (x 2)]
    abel
  · rw [ternaryMalcevMul_apply, ← hEq, octonionBilin_self]
    exact octonion_triple_cancel_outer R (x 0) (x 1)
  · rw [ternaryMalcevMul_apply, hEq, octonionBilin_self]
    exact octonion_triple_cancel_outer R (x 0) (x 1)
  · rw [ternaryMalcevMul_apply, hEq, mul_star_mul_right, octonionBilin_self]
    abel
  · rw [ternaryMalcevMul_apply, hEq, mul_star_mul_right, octonionBilin_self]
    abel

/-- `PaperLib.MultilinearMap.ternaryMalcevMul R` is anticommutative over every commutative ring
`R`. -/
theorem isAnticommutativeMul_ternaryMalcevMul : IsAnticommutativeMul (ternaryMalcevMul R) :=
  (isAlternatingMul_ternaryMalcevMul R).isAnticommutativeMul

/-- Basic basis evaluations of `ternaryMalcevMul R` on `octonionBasisVec R`. -/
theorem ternaryMalcevMul_basis_examples :
    ternaryMalcevMul R ![octonionBasisVec R 0, octonionBasisVec R 1, octonionBasisVec R 2] =
      -octonionBasisVec R 3 ∧
    ternaryMalcevMul R ![octonionBasisVec R 0, octonionBasisVec R 1, octonionBasisVec R 4] =
      -octonionBasisVec R 5 ∧
    ternaryMalcevMul R ![octonionBasisVec R 0, octonionBasisVec R 2, octonionBasisVec R 4] =
      -octonionBasisVec R 6 ∧
    ternaryMalcevMul R ![octonionBasisVec R 0, octonionBasisVec R 3, octonionBasisVec R 4] =
      -octonionBasisVec R 7 ∧
    ternaryMalcevMul R ![octonionBasisVec R 1, octonionBasisVec R 2, octonionBasisVec R 4] =
      -octonionBasisVec R 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [ternaryMalcevMul_apply, octonionBasisVec]

/-- Over every commutative ring `R` with `(3 : R) ≠ 0`, $M_8(R)$ is **not** a $3$-Lie (Filippov)
algebra:
$[[e_1, e_2, e_3], e_2, e_5] \neq [[e_1, e_2, e_5], e_2, e_3] + [e_1, [e_2, e_2, e_5], e_3] +
[e_1, e_2, [e_3, e_2, e_5]]$. -/
theorem not_isFilippov_ternaryMalcevMul (h3 : (3 : R) ≠ 0) :
    ¬ IsFilippov (ternaryMalcevMul R) := by
  intro hFil
  have h := hFil.filippov_identity
    ![octonionBasisVec R 0, octonionBasisVec R 1, octonionBasisVec R 2]
    ![octonionBasisVec R 1, octonionBasisVec R 4]
  have hb1 :
      ternaryMalcevMul R ![octonionBasisVec R 0, octonionBasisVec R 1, octonionBasisVec R 2] =
        -octonionBasisVec R 3 := by ext <;> simp [ternaryMalcevMul_apply, octonionBasisVec]
  have hb2 :
      ternaryMalcevMul R ![-octonionBasisVec R 3, octonionBasisVec R 1, octonionBasisVec R 4] =
        octonionBasisVec R 6 := by ext <;> simp [ternaryMalcevMul_apply, octonionBasisVec]
  have hb3 :
      ternaryMalcevMul R ![octonionBasisVec R 0, octonionBasisVec R 1, octonionBasisVec R 4] =
        -octonionBasisVec R 5 := by ext <;> simp [ternaryMalcevMul_apply, octonionBasisVec]
  have hb4 :
      ternaryMalcevMul R ![-octonionBasisVec R 5, octonionBasisVec R 1, octonionBasisVec R 2] =
        -octonionBasisVec R 6 := by ext <;> simp [ternaryMalcevMul_apply, octonionBasisVec]
  have hb5 :
      ternaryMalcevMul R ![octonionBasisVec R 1, octonionBasisVec R 1, octonionBasisVec R 4] = 0 :=
    isAlternatingMul_iff.mp (isAlternatingMul_ternaryMalcevMul R) _ 0 1 (by decide) rfl
  have hb6 : ternaryMalcevMul R
      ![octonionBasisVec R 0, (0 : TauCeti.CayleyDickson ℍ[R]), octonionBasisVec R 2] = 0 := by
    ext <;> simp [ternaryMalcevMul_apply, octonionBasisVec]
  have hb7 :
      ternaryMalcevMul R ![octonionBasisVec R 2, octonionBasisVec R 1, octonionBasisVec R 4] =
        octonionBasisVec R 7 := by ext <;> simp [ternaryMalcevMul_apply, octonionBasisVec]
  have hb8 :
      ternaryMalcevMul R ![octonionBasisVec R 0, octonionBasisVec R 1, octonionBasisVec R 7] =
        -octonionBasisVec R 6 := by ext <;> simp [ternaryMalcevMul_apply, octonionBasisVec]
  have hcons (a b c : TauCeti.CayleyDickson ℍ[R]) :
      Fin.cons a ![b, c] = ![a, b, c] := by funext m; fin_cases m <;> rfl
  have hup0 (a b c d : TauCeti.CayleyDickson ℍ[R]) :
      Function.update ![a, b, c] 0 d = ![d, b, c] := by funext m; fin_cases m <;> rfl
  have hup1 (a b c d : TauCeti.CayleyDickson ℍ[R]) :
      Function.update ![a, b, c] 1 d = ![a, d, c] := by funext m; fin_cases m <;> rfl
  have hup2 (a b c d : TauCeti.CayleyDickson ℍ[R]) :
      Function.update ![a, b, c] 2 d = ![a, b, d] := by funext m; fin_cases m <;> rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  rw [hcons, hcons, hcons, hcons, hup0, hup1, hup2, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8] at h
  have hval := congrArg (fun z ↦ z.snd.imJ) h
  simp [octonionBasisVec] at hval
  apply h3
  linear_combination hval

/-- Signed basis lookup `(coeff, index)` for `octonionBasisVec R i * octonionBasisVec R j`. -/
private def octMulPair : Fin 8 → Fin 8 → ℤ × Fin 8
  | 0, 0 => (1, 0) | 0, 1 => (1, 1) | 0, 2 => (1, 2) | 0, 3 => (1, 3)
  | 0, 4 => (1, 4) | 0, 5 => (1, 5) | 0, 6 => (1, 6) | 0, 7 => (1, 7)
  | 1, 0 => (1, 1) | 1, 1 => (-1, 0) | 1, 2 => (1, 3) | 1, 3 => (-1, 2)
  | 1, 4 => (1, 5) | 1, 5 => (-1, 4) | 1, 6 => (-1, 7) | 1, 7 => (1, 6)
  | 2, 0 => (1, 2) | 2, 1 => (-1, 3) | 2, 2 => (-1, 0) | 2, 3 => (1, 1)
  | 2, 4 => (1, 6) | 2, 5 => (1, 7) | 2, 6 => (-1, 4) | 2, 7 => (-1, 5)
  | 3, 0 => (1, 3) | 3, 1 => (1, 2) | 3, 2 => (-1, 1) | 3, 3 => (-1, 0)
  | 3, 4 => (1, 7) | 3, 5 => (-1, 6) | 3, 6 => (1, 5) | 3, 7 => (-1, 4)
  | 4, 0 => (1, 4) | 4, 1 => (-1, 5) | 4, 2 => (-1, 6) | 4, 3 => (-1, 7)
  | 4, 4 => (-1, 0) | 4, 5 => (1, 1) | 4, 6 => (1, 2) | 4, 7 => (1, 3)
  | 5, 0 => (1, 5) | 5, 1 => (1, 4) | 5, 2 => (-1, 7) | 5, 3 => (1, 6)
  | 5, 4 => (-1, 1) | 5, 5 => (-1, 0) | 5, 6 => (-1, 3) | 5, 7 => (1, 2)
  | 6, 0 => (1, 6) | 6, 1 => (1, 7) | 6, 2 => (1, 4) | 6, 3 => (-1, 5)
  | 6, 4 => (-1, 2) | 6, 5 => (1, 3) | 6, 6 => (-1, 0) | 6, 7 => (-1, 1)
  | 7, 0 => (1, 7) | 7, 1 => (-1, 6) | 7, 2 => (1, 5) | 7, 3 => (1, 4)
  | 7, 4 => (-1, 3) | 7, 5 => (-1, 2) | 7, 6 => (1, 1) | 7, 7 => (-1, 0)

private theorem octMul_lo (i : Fin 4) (j : Fin 8) :
    octonionBasisVec R (Fin.castAdd 4 i) * octonionBasisVec R j =
      ((octMulPair (Fin.castAdd 4 i) j).1 : R) •
        octonionBasisVec R (octMulPair (Fin.castAdd 4 i) j).2 := by
  fin_cases i <;> fin_cases j <;> ext <;> simp [octonionBasisVec, octMulPair]

private theorem octMul_hi (i : Fin 4) (j : Fin 8) :
    octonionBasisVec R (i.natAdd 4) * octonionBasisVec R j =
      ((octMulPair (i.natAdd 4) j).1 : R) •
        octonionBasisVec R (octMulPair (i.natAdd 4) j).2 := by
  fin_cases i <;> fin_cases j <;> ext <;> simp [octonionBasisVec, octMulPair]

private theorem octonionBasisVec_mul_eq (i j : Fin 8) :
    octonionBasisVec R i * octonionBasisVec R j =
      ((octMulPair i j).1 : R) • octonionBasisVec R (octMulPair i j).2 := by
  by_cases hi : i.val < 4
  · have h4 : i = Fin.castAdd 4 ⟨i.val, hi⟩ := by ext; rfl
    rw [h4]; exact octMul_lo R ⟨i.val, hi⟩ j
  · have h4 : i = (⟨i.val - 4, by omega⟩ : Fin 4).natAdd 4 := by ext; simp; omega
    rw [h4]; exact octMul_hi R ⟨i.val - 4, by omega⟩ j

private theorem star_octonionBasisVec (j : Fin 8) :
    star (octonionBasisVec R j) =
      ((if j = 0 then (1 : ℤ) else -1 : ℤ) : R) • octonionBasisVec R j := by
  fin_cases j <;> ext <;> simp [octonionBasisVec]

/-- Lookup table for `ternaryMalcevMul` on strictly ordered standard basis triples `i < j < k`. -/
private def tmalOrderedPair : Fin 8 → Fin 8 → Fin 8 → ℤ × Fin 8
  | 0, 1, 2 => (-1, 3) | 0, 1, 3 => (1, 2) | 0, 1, 4 => (-1, 5) | 0, 1, 5 => (1, 4)
  | 0, 1, 6 => (1, 7) | 0, 1, 7 => (-1, 6) | 0, 2, 3 => (-1, 1) | 0, 2, 4 => (-1, 6)
  | 0, 2, 5 => (-1, 7) | 0, 2, 6 => (1, 4) | 0, 2, 7 => (1, 5) | 0, 3, 4 => (-1, 7)
  | 0, 3, 5 => (1, 6) | 0, 3, 6 => (-1, 5) | 0, 3, 7 => (1, 4) | 0, 4, 5 => (-1, 1)
  | 0, 4, 6 => (-1, 2) | 0, 4, 7 => (-1, 3) | 0, 5, 6 => (1, 3) | 0, 5, 7 => (-1, 2)
  | 0, 6, 7 => (1, 1) | 1, 2, 3 => (1, 0) | 1, 2, 4 => (-1, 7) | 1, 2, 5 => (1, 6)
  | 1, 2, 6 => (-1, 5) | 1, 2, 7 => (1, 4) | 1, 3, 4 => (1, 6) | 1, 3, 5 => (1, 7)
  | 1, 3, 6 => (-1, 4) | 1, 3, 7 => (-1, 5) | 1, 4, 5 => (1, 0) | 1, 4, 6 => (1, 3)
  | 1, 4, 7 => (-1, 2) | 1, 5, 6 => (1, 2) | 1, 5, 7 => (1, 3) | 1, 6, 7 => (-1, 0)
  | 2, 3, 4 => (-1, 5) | 2, 3, 5 => (1, 4) | 2, 3, 6 => (1, 7) | 2, 3, 7 => (-1, 6)
  | 2, 4, 5 => (-1, 3) | 2, 4, 6 => (1, 0) | 2, 4, 7 => (1, 1) | 2, 5, 6 => (-1, 1)
  | 2, 5, 7 => (1, 0) | 2, 6, 7 => (1, 3) | 3, 4, 5 => (1, 2) | 3, 4, 6 => (-1, 1)
  | 3, 4, 7 => (1, 0) | 3, 5, 6 => (-1, 0) | 3, 5, 7 => (-1, 1) | 3, 6, 7 => (-1, 2)
  | 4, 5, 6 => (1, 7) | 4, 5, 7 => (-1, 6) | 4, 6, 7 => (1, 5) | 5, 6, 7 => (-1, 4)
  | _, _, _ => (0, 0)

/-- Signed basis lookup `(coeff, index)` for `ternaryMalcevMul R ![e i, e j, e k]`. -/
private def tmalPair (i j k : Fin 8) : ℤ × Fin 8 :=
  if i = j ∨ j = k ∨ i = k then (0, 0)
  else
    let (i₁, j₁, s₁) := if j < i then (j, i, (-1 : ℤ)) else (i, j, (1 : ℤ))
    let (j₂, k₂, s₂) := if k < j₁ then (k, j₁, -s₁) else (j₁, k, s₁)
    let (i₃, j₃, s₃) := if j₂ < i₁ then (j₂, i₁, -s₂) else (i₁, j₂, s₂)
    let p := tmalOrderedPair i₃ j₃ k₂
    (s₃ * p.1, p.2)

private theorem tmal_ordered_pair_check :
    ∀ p : {p : Fin 8 × Fin 8 × Fin 8 // p.1 < p.2.1 ∧ p.2.1 < p.2.2},
      let (i, j, k) := p.1
      let s := if j = 0 then (1 : ℤ) else -1
      let m1 := octMulPair i j
      let m2 := octMulPair m1.2 k
      (s * m1.1 * m2.1, m2.2) = tmalOrderedPair i j k := by
  decide

private theorem tmal_ordered_eq (i j k : Fin 8) (hij : i < j) (hjk : j < k) :
    ternaryMalcevMul R ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k] =
      ((tmalOrderedPair i j k).1 : R) • octonionBasisVec R (tmalOrderedPair i j k).2 := by
  simp only [ternaryMalcevMul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    octonionBilin_octonionBasisVec, ne_of_lt hij, ne_of_lt hjk,
    ne_of_lt (lt_trans hij hjk), ↓reduceIte, zero_smul, sub_zero, add_zero]
  rw [star_octonionBasisVec R j, mul_smul_comm, smul_mul_assoc,
    octonionBasisVec_mul_eq R i j, smul_mul_assoc,
    octonionBasisVec_mul_eq R (octMulPair i j).2 k, smul_smul, smul_smul]
  have hchk := tmal_ordered_pair_check ⟨(i, j, k), hij, hjk⟩
  dsimp only at hchk
  have h1 : (((if j = 0 then (1 : ℤ) else -1 : ℤ) : R) *
      ((octMulPair i j).1 : R) * ((octMulPair (octMulPair i j).2 k).1 : R)) =
      ((tmalOrderedPair i j k).1 : R) := by
    have h0 := congrArg (fun z : ℤ × Fin 8 ↦ (z.1 : R)) hchk
    simpa [mul_assoc] using h0
  rw [h1, congrArg Prod.snd hchk]

private theorem tmal_pair_eq (i j k : Fin 8) :
    ternaryMalcevMul R ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k] =
      ((tmalPair i j k).1 : R) • octonionBasisVec R (tmalPair i j k).2 := by
  have halt := isAlternatingMul_iff.mp (isAlternatingMul_ternaryMalcevMul R)
  have hanti := isAnticommutativeMul_ternaryMalcevMul R
  by_cases hdup : i = j ∨ j = k ∨ i = k
  · simp only [tmalPair, hdup, ↓reduceIte, Int.cast_zero, zero_smul]
    rcases hdup with rfl | rfl | rfl
    · exact halt _ 0 1 (by decide) rfl
    · exact halt _ 1 2 (by decide) rfl
    · exact halt _ 0 2 (by decide) rfl
  · push Not at hdup
    rcases hdup with ⟨hij_ne, hjk_ne, hik_ne⟩
    have hsw01 (a b c : Fin 8) :
        ternaryMalcevMul R ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          (-1 : ℤ) • ternaryMalcevMul R
            ![octonionBasisVec R b, octonionBasisVec R a, octonionBasisVec R c] := by
      have hs : ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          ![octonionBasisVec R b, octonionBasisVec R a, octonionBasisVec R c] ∘
            Equiv.swap 0 1 := by funext m; fin_cases m <;> rfl
      rw [hs, hanti.map_swap _ (by decide : (0 : Fin 3) ≠ 1)]; simp
    have hsw12 (a b c : Fin 8) :
        ternaryMalcevMul R ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          (-1 : ℤ) • ternaryMalcevMul R
            ![octonionBasisVec R a, octonionBasisVec R c, octonionBasisVec R b] := by
      have hs : ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          ![octonionBasisVec R a, octonionBasisVec R c, octonionBasisVec R b] ∘
            Equiv.swap 1 2 := by funext m; fin_cases m <;> rfl
      rw [hs, hanti.map_swap _ (by decide : (1 : Fin 3) ≠ 2)]; simp
    simp only [tmalPair, hij_ne, hjk_ne, hik_ne, or_self, ↓reduceIte]
    by_cases h1 : j < i
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k < i
      · simp only [h2, ↓reduceIte]
        by_cases h3 : k < j
        · simp only [h3, ↓reduceIte]
          rw [hsw01 i j k, hsw12 j i k, hsw01 j k i, smul_smul, smul_smul,
            tmal_ordered_eq R k j i h3 h1, ← Int.cast_smul_eq_zsmul R, smul_smul]
          simp
        · have hjk_lt : j < k := lt_of_le_of_ne (not_lt.mp h3) hjk_ne
          simp only [h3, ↓reduceIte]
          rw [hsw01 i j k, hsw12 j i k, tmal_ordered_eq R j k i hjk_lt h2]
          simp
      · have hik_lt : i < k := lt_of_le_of_ne (not_lt.mp h2) hik_ne
        have h3 : ¬ (i < j) := not_lt.mpr (le_of_lt h1)
        simp only [h2, h3, ↓reduceIte]
        rw [hsw01 i j k, tmal_ordered_eq R j i k h1 hik_lt]
        simp
    · have hij_lt : i < j := lt_of_le_of_ne (not_lt.mp h1) hij_ne
      simp only [h1, ↓reduceIte]
      by_cases h2 : k < j
      · simp only [h2, ↓reduceIte]
        by_cases h3 : k < i
        · simp only [h3, ↓reduceIte]
          rw [hsw12 i j k, hsw01 i k j, tmal_ordered_eq R k i j h3 hij_lt]
          simp
        · have hik_lt : i < k := lt_of_le_of_ne (not_lt.mp h3) hik_ne
          simp only [h3, ↓reduceIte]
          rw [hsw12 i j k, tmal_ordered_eq R i k j hik_lt h2]
          simp
      · have hjk_lt : j < k := lt_of_le_of_ne (not_lt.mp h2) hjk_ne
        have h3 : ¬ (j < i) := not_lt.mpr (le_of_lt hij_lt)
        simp only [h2, h3, ↓reduceIte]
        rw [tmal_ordered_eq R i j k hij_lt hjk_lt]
        simp

private theorem tmal_double_pair_check (a : Fin 8) :
    ∀ b q : Fin 8, a ≠ b →
      let p1 := tmalPair q a b
      let p2 := tmalPair p1.2 a b
      if q = a ∨ q = b then p1.1 * p2.1 = 0 else p1.1 * p2.1 = -1 ∧ p2.2 = q := by
  fin_cases a <;> decide

private theorem tmal_double_basisVec (a b q : Fin 8) (hab : a ≠ b) :
    ternaryMalcevMul R
      ![ternaryMalcevMul R ![octonionBasisVec R q, octonionBasisVec R a, octonionBasisVec R b],
        octonionBasisVec R a, octonionBasisVec R b] =
      if q = a ∨ q = b then 0 else -octonionBasisVec R q := by
  have hup0 : ∀ (x y z : TauCeti.CayleyDickson ℍ[R]) (s : R),
      ternaryMalcevMul R ![s • x, y, z] = s • ternaryMalcevMul R ![x, y, z] := by
    intro x y z s
    have hf : ![s • x, y, z] = Function.update ![x, y, z] 0 (s • x) := by
      funext m; fin_cases m <;> rfl
    have hms := (ternaryMalcevMul R).map_update_smul ![x, y, z] 0 s x
    have hf0 : Function.update ![x, y, z] 0 x = ![x, y, z] := by funext m; fin_cases m <;> rfl
    rw [hf, hms, hf0, RingHom.id_apply]
  rw [tmal_pair_eq R q a b, hup0, tmal_pair_eq R (tmalPair q a b).2 a b, smul_smul]
  have hchk := tmal_double_pair_check a b q hab
  dsimp only at hchk
  by_cases hq : q = a ∨ q = b
  · simp only [hq, ↓reduceIte] at hchk ⊢
    have hc : (((tmalPair q a b).1 : R) *
        ((tmalPair (tmalPair q a b).2 a b).1 : R)) = 0 := by
      rw [← Int.cast_mul, hchk, Int.cast_zero]
    rw [hc, zero_smul]
  · simp only [hq, ↓reduceIte] at hchk ⊢
    have hc : (((tmalPair q a b).1 : R) *
        ((tmalPair (tmalPair q a b).2 a b).1 : R)) = -1 := by
      rw [← Int.cast_mul, hchk.1, Int.cast_neg, Int.cast_one]
    rw [hc, hchk.2, neg_one_smul]

private def tmalFromZeroPair : Fin 8 → Fin 8 × Fin 8
  | 0 => (0, 0) | 1 => (3, 2) | 2 => (1, 3) | 3 => (2, 1)
  | 4 => (1, 5) | 5 => (4, 1) | 6 => (4, 2) | 7 => (4, 3)

private theorem tmal_from_zero_ok :
    ∀ j : Fin 8, j ≠ 0 →
      tmalPair 0 (tmalFromZeroPair j).1 (tmalFromZeroPair j).2 = (1, j) := by
  decide

private def tmalToZeroPair : Fin 8 → Fin 8 × Fin 8
  | 0 => (0, 0) | 1 => (2, 3) | 2 => (3, 1) | 3 => (1, 2)
  | 4 => (5, 1) | 5 => (1, 4) | 6 => (2, 4) | 7 => (3, 4)

private theorem tmal_to_zero_ok :
    ∀ p : Fin 8, p ≠ 0 →
      tmalPair p (tmalToZeroPair p).1 (tmalToZeroPair p).2 = (1, 0) := by
  decide

/-- Over any commutative ring `R`, `ternaryMalcevMul R` is perfect (`derivedSubmodule = ⊤`). -/
theorem derivedSubmodule_ternaryMalcevMul_eq_top :
    derivedSubmodule (ternaryMalcevMul R) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← (octonionBasis R).sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hspan : ∀ j : Fin 8, octonionBasisVec R j ∈ derivedSubmodule (ternaryMalcevMul R) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h0 : ternaryMalcevMul R
          ![octonionBasisVec R 1, octonionBasisVec R 2, octonionBasisVec R 3] =
          octonionBasisVec R 0 := by
        rw [tmal_pair_eq R 1 2 3]; simp [tmalPair, tmalOrderedPair]
      rw [← h0]; exact apply_mem_derivedSubmodule _ _
    · have heq : ternaryMalcevMul R
          ![octonionBasisVec R 0, octonionBasisVec R (tmalFromZeroPair j).1,
            octonionBasisVec R (tmalFromZeroPair j).2] = octonionBasisVec R j := by
        rw [tmal_pair_eq R, tmal_from_zero_ok j hj]; simp
      rw [← heq]; exact apply_mem_derivedSubmodule _ _
  simpa [octonionBasis_apply] using hspan i

/-- Over any characteristic-zero field `K`, $M_8(K)$ (`ternaryMalcevMul K`) is a simple ternary
algebra. -/
theorem isSimple_ternaryMalcevMul (K : Type*) [Field K] [CharZero K] :
    IsSimple (ternaryMalcevMul K) := by
  rw [isSimple_iff]
  have hnt : Nontrivial (TauCeti.CayleyDickson ℍ[K]) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg (fun z ↦ z.fst.re) h)⟩⟩
  refine ⟨hnt, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun z ↦ z.snd.imK)
      (_root_.MultilinearMap.congr_fun h0
        ![octonionBasisVec K 1, octonionBasisVec K 2, octonionBasisVec K 4])
    simp [ternaryMalcevMul_apply, octonionBasisVec] at hval
  · intro I hI
    have hI' := isIdeal_iff.mp hI
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hcoord : ∃ p : Fin 8, (octonionBasis K).repr v p ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv0
        apply (octonionBasis K).repr.injective
        ext p
        simpa using hall p
      obtain ⟨p, hp⟩ := hcoord
      have hlin0 : ∀ (a b : Fin 8) (c : Fin 8 → K) (f : Fin 8 → TauCeti.CayleyDickson ℍ[K]),
          ternaryMalcevMul K
            ![∑ q : Fin 8, c q • f q, octonionBasisVec K a, octonionBasisVec K b] =
          ∑ q : Fin 8,
            c q • ternaryMalcevMul K ![f q, octonionBasisVec K a, octonionBasisVec K b] := by
        intro a b c f
        have hf1 : ![∑ q : Fin 8, c q • f q, octonionBasisVec K a, octonionBasisVec K b] =
            Function.update ![0, octonionBasisVec K a, octonionBasisVec K b] 0
              (∑ q : Fin 8, c q • f q) := by funext m; fin_cases m <;> rfl
        rw [hf1, (ternaryMalcevMul K).map_update_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hf2 :
            Function.update ![0, octonionBasisVec K a, octonionBasisVec K b] 0 (c q • f q) =
            Function.update ![f q, octonionBasisVec K a, octonionBasisVec K b] 0 (c q • f q) := by
          funext m; fin_cases m <;> rfl
        have hf3 : ![f q, octonionBasisVec K a, octonionBasisVec K b] =
            Function.update ![f q, octonionBasisVec K a, octonionBasisVec K b] 0 (f q) := by
          funext m; fin_cases m <;> rfl
        rw [hf2, (ternaryMalcevMul K).map_update_smul, ← hf3, RingHom.id_apply]
      have hdouble_sum : ∀ (u : TauCeti.CayleyDickson ℍ[K]) (a b : Fin 8), a ≠ b →
          u + ternaryMalcevMul K
            ![ternaryMalcevMul K ![u, octonionBasisVec K a, octonionBasisVec K b],
              octonionBasisVec K a, octonionBasisVec K b] =
          ∑ q : Fin 8,
            (if q = a ∨ q = b then (octonionBasis K).repr u q else 0) • octonionBasisVec K q := by
        intro u a b hab
        have hu : u = ∑ q : Fin 8, (octonionBasis K).repr u q • octonionBasisVec K q := by
          simpa [octonionBasis_apply] using ((octonionBasis K).sum_repr u).symm
        conv_lhs => rw [hu]
        rw [hlin0, hlin0, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [tmal_double_basisVec K a b q hab]
        by_cases hq : q = a ∨ q = b
        · simp [hq]
        · simp [hq, smul_neg]
      have hdouble_mem : ∀ {u : TauCeti.CayleyDickson ℍ[K]}, u ∈ I → ∀ a b : Fin 8,
          u + ternaryMalcevMul K
            ![ternaryMalcevMul K ![u, octonionBasisVec K a, octonionBasisVec K b],
              octonionBasisVec K a, octonionBasisVec K b] ∈ I := by
        intro u hu a b
        refine I.add_mem hu ?_
        have h1 : ternaryMalcevMul K ![u, octonionBasisVec K a, octonionBasisVec K b] ∈ I := by
          simpa using hI' 0 ![u, octonionBasisVec K a, octonionBasisVec K b] hu
        simpa using hI' 0 ![_, octonionBasisVec K a, octonionBasisVec K b] h1
      have hrepr_sum (c : Fin 8 → K) (q : Fin 8) :
          (octonionBasis K).repr (∑ x : Fin 8, c x • octonionBasisVec K x) q = c q := by
        have hc : ∑ x : Fin 8, c x • octonionBasisVec K x =
            ∑ x : Fin 8, c x • octonionBasis K x := by simp [octonionBasis_apply]
        rw [hc, Module.Basis.repr_sum_self]
      let b1 : Fin 8 := if p = 1 then 2 else 1
      let b2 : Fin 8 := if p = 1 ∨ p = 2 then 3 else 2
      have hpb1 : p ≠ b1 := by fin_cases p <;> decide
      have hpb2 : p ≠ b2 := by fin_cases p <;> decide
      have hb12 : b1 ≠ b2 := by fin_cases p <;> decide
      let u1 := v + ternaryMalcevMul K
        ![ternaryMalcevMul K ![v, octonionBasisVec K p, octonionBasisVec K b1],
          octonionBasisVec K p, octonionBasisVec K b1]
      have hu1_mem : u1 ∈ I := hdouble_mem hvI p b1
      let u2 := u1 + ternaryMalcevMul K
        ![ternaryMalcevMul K ![u1, octonionBasisVec K p, octonionBasisVec K b2],
          octonionBasisVec K p, octonionBasisVec K b2]
      have hu2_mem : u2 ∈ I := hdouble_mem hu1_mem p b2
      have hu2_eq : u2 = ((octonionBasis K).repr v p) • octonionBasisVec K p := by
        have h1 := hdouble_sum v p b1 hpb1
        have h2 := hdouble_sum u1 p b2 hpb2
        have hrepr : ∀ q : Fin 8, (octonionBasis K).repr u1 q =
            if q = p ∨ q = b1 then (octonionBasis K).repr v q else 0 := by
          intro q; dsimp only [u1]; rw [h1, hrepr_sum]
        dsimp only [u2]; rw [h2, Finset.sum_eq_single p]
        · simp [hrepr p]
        · intro q _ hqp
          rw [hrepr q]
          by_cases hq2 : q = b2 <;> by_cases hq1 : q = b1
          · exact False.elim (hb12 (hq1.symm.trans hq2))
          · simp only [hq1, hqp, or_self, ↓reduceIte, ite_self, zero_smul]
          · simp only [hq2, hqp, or_self, ↓reduceIte, zero_smul]
          · simp only [hq2, hqp, or_self, ↓reduceIte, zero_smul]
        · intro hp_univ; exact False.elim (hp_univ (Finset.mem_univ p))
      rw [hu2_eq] at hu2_mem
      have hep : octonionBasisVec K p ∈ I := by
        have hsm := I.smul_mem ((octonionBasis K).repr v p)⁻¹ hu2_mem
        rwa [smul_smul, inv_mul_cancel₀ hp, one_smul] at hsm
      have he0 : octonionBasisVec K 0 ∈ I := by
        by_cases hp0 : p = 0
        · rwa [← hp0]
        · have h1 := hI' 0 ![octonionBasisVec K p, octonionBasisVec K (tmalToZeroPair p).1,
              octonionBasisVec K (tmalToZeroPair p).2] hep
          have heq : ternaryMalcevMul K
              ![octonionBasisVec K p, octonionBasisVec K (tmalToZeroPair p).1,
                octonionBasisVec K (tmalToZeroPair p).2] = octonionBasisVec K 0 := by
            rw [tmal_pair_eq K, tmal_to_zero_ok p hp0]; simp
          rw [← heq]; exact h1
      have hall_basis : ∀ j : Fin 8, octonionBasisVec K j ∈ I := by
        intro j
        by_cases hj0 : j = 0
        · rwa [hj0]
        · have h1 := hI' 0 ![octonionBasisVec K 0, octonionBasisVec K (tmalFromZeroPair j).1,
              octonionBasisVec K (tmalFromZeroPair j).2] he0
          have heq : ternaryMalcevMul K
              ![octonionBasisVec K 0, octonionBasisVec K (tmalFromZeroPair j).1,
                octonionBasisVec K (tmalFromZeroPair j).2] = octonionBasisVec K j := by
            rw [tmal_pair_eq K, tmal_from_zero_ok j hj0]; simp
          rw [← heq]; exact h1
      intro w _
      rw [← (octonionBasis K).sum_repr w]
      refine Submodule.sum_mem _ fun j _ ↦ I.smul_mem _ ?_
      simpa [octonionBasis_apply] using hall_basis j

/-- Any `R`-linear ring automorphism of `TauCeti.CayleyDickson ℍ[R]` that commutes with `star`
preserves `octonionBilin R` and therefore defines a ternary multilinear algebra automorphism of
`ternaryMalcevMul R` (`Aut(M₈)`). -/
def AlgEquiv.ofCayleyDicksonStarRingEquiv [IsAddTorsionFree R]
    (Φ : TauCeti.CayleyDickson ℍ[R] ≃+* TauCeti.CayleyDickson ℍ[R])
    (hsmul : ∀ (r : R) (x : TauCeti.CayleyDickson ℍ[R]), Φ (r • x) = r • Φ x)
    (hstar : ∀ x : TauCeti.CayleyDickson ℍ[R], Φ (star x) = star (Φ x)) :
    AlgEquiv (ternaryMalcevMul R) (ternaryMalcevMul R) where
  toFun := Φ
  invFun := Φ.symm
  left_inv := Φ.left_inv
  right_inv := Φ.right_inv
  map_add' := Φ.map_add
  map_smul' := hsmul
  map_multilinear' x := by
    have hre : ∀ z : TauCeti.CayleyDickson ℍ[R], (Φ z).fst.re = z.fst.re := by
      intro z
      have htr : trace (Φ z) = trace z := by
        have h1 : (Φ z + star (Φ z)).fst.re = (Φ (z + star z)).fst.re := by
          rw [map_add, hstar]
        rw [self_add_star, self_add_star, hsmul, map_one, smul_fst, smul_fst,
          Quaternion.re_smul, Quaternion.re_smul, one_fst, Quaternion.re_one,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
        exact h1
      simp only [trace_apply] at htr
      have h2 : (2 : ℕ) • (Φ z).fst.re = (2 : ℕ) • z.fst.re := by
        simpa [two_nsmul, two_mul] using htr
      have : HasUniqueDiv R := IsAddTorsionFree.hasUniqueDiv
      exact nsmul_right_injective (by decide : 2 ≠ 0) h2
    have hbil : ∀ u v : TauCeti.CayleyDickson ℍ[R],
        octonionBilin R (Φ u) (Φ v) = octonionBilin R u v := by
      intro u v
      simp only [octonionBilin_apply, ← hstar, ← map_mul, hre]
    change Φ (ternaryMalcevMul R x) = ternaryMalcevMul R (Φ ∘ x)
    simp only [ternaryMalcevMul_apply, Function.comp_apply, map_sub, map_add, map_mul,
      hstar, hsmul, hbil]

@[simp, grind =] theorem AlgEquiv.ofCayleyDicksonStarRingEquiv_apply [IsAddTorsionFree R]
    (Φ : TauCeti.CayleyDickson ℍ[R] ≃+* TauCeti.CayleyDickson ℍ[R])
    (hsmul : ∀ (r : R) (x : TauCeti.CayleyDickson ℍ[R]), Φ (r • x) = r • Φ x)
    (hstar : ∀ x : TauCeti.CayleyDickson ℍ[R], Φ (star x) = star (Φ x))
    (x : TauCeti.CayleyDickson ℍ[R]) :
    AlgEquiv.ofCayleyDicksonStarRingEquiv R Φ hsmul hstar x = Φ x := by rfl

end TernaryMalcevM8

end PaperLib.MultilinearMap
