module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Algebra.Ring.Identities
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.LinearCombination

/-!
# Complex Matrix Representation, Primitive Pythagorean Products, and Quartic Obstructions

Foundational arithmetic infrastructure for Euler bricks and rational cuboids:

1. **$2 \times 2$ real matrix representation of $\mathbb{C}$ and Brahmagupta–Fibonacci
   identities**: `Complex.complexBlock` and `Complex.complexBlockRingHom` realize
   $x + y i \mapsto \begin{pmatrix} x & y \\ -y & x \end{pmatrix}$ as an injective ring
   homomorphism $\mathbb{C} \hookrightarrow M_2(\mathbb{R})$ intertwining conjugation with
   transposition and `Complex.normSq` with `Matrix.det`. Determinant multiplicativity recovers
   both Brahmagupta–Fibonacci identities, paired with ring-polymorphic `brahmagupta_fibonacci_sub`
   and `brahmagupta_fibonacci_add`.
2. **Primitive positive Pythagorean triples and scaled Euclid parametrization**:
   `PythagoreanTriple.IsPosPrimitive`, equivalence with $\gcd(x, y, z) = 1$, parity and bound
   properties, normalization of arbitrary positive triples, Euclid's bidirectional classification
   (`PythagoreanTriple.isPosPrimitive_iff_euclid`), and scaled Euclid parametrizations.
3. **Brahmagupta–Sierpiński product and sharp primitivity**: multiplying $(a, b, c)$ and
   $(d, e, f)$ gives two triples of hypotenuse $c f$ whose leg-gcds divide $\gcd(c^2, f^2)$, so
   $\gcd(c, f) = 1$ yields two distinct positive primitive triples, with sharpness witnessed by
   $(4, 3, 5)$ and $(24, 7, 25)$.
4. **Coprime square splitting, Fermat quartic descent, and Fauquembergue's identity**: coprime
   square splitting on $\mathbb{Z}_{\ge 0}$, Fermat's nonexistence theorems for
   $a^4 + b^4 = c^2$, $x^4 - y^4 = z^2$, and simultaneous $u^2 \pm v^2 = \square$, and
   Fauquembergue's identity $(a b)^4 + (a c)^4 + (b c)^4 = (c^4 - a^2 b^2)^2$ for $a^2 + b^2 = c^2$.

## Main declarations

* `Complex.complexBlock`, `Complex.complexBlockRingHom`, `Complex.det_complexBlock`,
  `Complex.det_complexBlock_mul`, `Complex.det_complexBlock_mul_conj`,
  `brahmagupta_fibonacci_sub`, `brahmagupta_fibonacci_add`.
* `PythagoreanTriple.IsPosPrimitive`, `PythagoreanTriple.isPosPrimitive_iff_gcd_three`,
  `PythagoreanTriple.exists_pos_mul_isPosPrimitive`,
  `PythagoreanTriple.isPosPrimitive_iff_euclid`, `PythagoreanTriple.exists_scaled_euclid`,
  `PythagoreanTriple.exists_scaled_euclid_of_odd_left`.
* `PythagoreanTriple.prod_sub`, `PythagoreanTriple.prod_add`,
  `PythagoreanTriple.IsPosPrimitive.gcd_prod_sub_dvd_gcd_sq`,
  `PythagoreanTriple.IsPosPrimitive.prod_abs_sub`,
  `PythagoreanTriple.IsPosPrimitive.prod_add_abs_sub`,
  `PythagoreanTriple.IsPosPrimitive.prod_legs_ne`,
  `PythagoreanTriple.exists_isPosPrimitive_not_isPosPrimitive_prod`.
* `Int.isSquare_of_mul_sq_left`, `Int.isSquare_mul_iff_of_gcd_eq_one`,
  `Int.isSquare_and_isSquare_of_isSquare_mul_pairs`, `Int.not_isSquare_pow_four_add_pow_four`,
  `PythagoreanTriple.not_sq_legs`, `Int.not_pow_four_sub_pow_four_eq_sq`,
  `Int.not_sq_add_sq_and_sq_sub_sq`, `fauquembergue_quartic_identity`,
  `PythagoreanTriple.fauquembergue_quartic_sum`.
-/

@[expose] public section

open scoped Matrix

/-! ### Section 1: $2 \times 2$ Real Matrix Representation of $\mathbb{C}$ -/

namespace Complex

/-- The standard $2 \times 2$ real matrix representation of $z = x + y i \in \mathbb{C}$,
sending $z$ to $\begin{pmatrix} x & y \\ -y & x \end{pmatrix}$. -/
def complexBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => z.re
    | 0, 1 => z.im
    | 1, 0 => -z.im
    | 1, 1 => z.re

/-- Defining formula for `Complex.complexBlock`. -/
theorem complexBlock_def (z : ℂ) :
    complexBlock z = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => z.re
      | 0, 1 => z.im
      | 1, 0 => -z.im
      | 1, 1 => z.re :=
  rfl

@[simp] theorem complexBlock_apply_00 (z : ℂ) : complexBlock z 0 0 = z.re := rfl

@[simp] theorem complexBlock_apply_01 (z : ℂ) : complexBlock z 0 1 = z.im := rfl

@[simp] theorem complexBlock_apply_10 (z : ℂ) : complexBlock z 1 0 = -z.im := rfl

@[simp] theorem complexBlock_apply_11 (z : ℂ) : complexBlock z 1 1 = z.re := rfl

@[simp]
theorem complexBlock_zero : complexBlock 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem complexBlock_one : complexBlock 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem complexBlock_add (z w : ℂ) :
    complexBlock (z + w) = complexBlock z + complexBlock w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

@[simp]
theorem complexBlock_neg (z : ℂ) : complexBlock (-z) = -complexBlock z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem complexBlock_sub (z w : ℂ) :
    complexBlock (z - w) = complexBlock z - complexBlock w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

@[simp]
theorem complexBlock_mul (z w : ℂ) :
    complexBlock (z * w) = complexBlock z * complexBlock w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

@[simp]
theorem complexBlock_conj (z : ℂ) :
    complexBlock (starRingEnd ℂ z) = (complexBlock z)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `Complex.complexBlock` is injective on $\mathbb{C}$. -/
theorem complexBlock_injective : Function.Injective complexBlock := by
  intro z w h
  apply Complex.ext
  · simpa using congrArg (fun M ↦ M 0 0) h
  · simpa using congrArg (fun M ↦ M 0 1) h

/-- The injective ring homomorphism $\mathbb{C} \to M_2(\mathbb{R})$ induced by
`Complex.complexBlock`. -/
def complexBlockRingHom : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun := complexBlock
  map_one' := complexBlock_one
  map_mul' := complexBlock_mul
  map_zero' := complexBlock_zero
  map_add' := complexBlock_add

@[simp]
theorem complexBlockRingHom_apply (z : ℂ) : complexBlockRingHom z = complexBlock z :=
  rfl

/-- `Complex.complexBlockRingHom` is injective. -/
theorem complexBlockRingHom_injective : Function.Injective complexBlockRingHom :=
  complexBlock_injective

/-- The determinant of `complexBlock z` equals $z.\mathrm{re}^2 + z.\mathrm{im}^2$. -/
theorem det_complexBlock (z : ℂ) : (complexBlock z).det = z.re ^ 2 + z.im ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [complexBlock_apply_00, complexBlock_apply_11, complexBlock_apply_01,
    complexBlock_apply_10]
  ring

/-- The determinant of `complexBlock z` equals `Complex.normSq z`. -/
theorem det_complexBlock_eq_normSq (z : ℂ) : (complexBlock z).det = Complex.normSq z := by
  rw [det_complexBlock, Complex.normSq_apply]; ring

/-- Minus-sign Brahmagupta–Fibonacci identity recovered from $\det(M(z) M(w)) = \det(M(z w))$. -/
theorem det_complexBlock_mul (z w : ℂ) :
    (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) =
      (z.re * w.re - z.im * w.im) ^ 2 + (z.re * w.im + z.im * w.re) ^ 2 := by
  have h := congrArg Matrix.det (complexBlock_mul z w)
  rw [Matrix.det_mul, det_complexBlock, det_complexBlock, det_complexBlock] at h
  simpa [Complex.mul_re, Complex.mul_im] using h.symm

/-- Plus-sign Brahmagupta–Fibonacci identity recovered from
$\det(M(z) M(\overline{w})) = \det(M(z \overline{w}))$ and $\det(M(w)^T) = \det(M(w))$. -/
theorem det_complexBlock_mul_conj (z w : ℂ) :
    (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) =
      (z.re * w.re + z.im * w.im) ^ 2 + (z.im * w.re - z.re * w.im) ^ 2 := by
  have h := congrArg Matrix.det (complexBlock_mul z (starRingEnd ℂ w))
  rw [Matrix.det_mul, complexBlock_conj, Matrix.det_transpose,
    det_complexBlock, det_complexBlock, det_complexBlock] at h
  have hre : (z * starRingEnd ℂ w).re = z.re * w.re + z.im * w.im := by simp [Complex.mul_re]
  have him : (z * starRingEnd ℂ w).im = z.im * w.re - z.re * w.im := by
    simp [Complex.mul_im]; ring
  rw [hre, him] at h
  exact h.symm

/-- Positive witness for `Complex.complexBlock`: the image of `Complex.I` squares to `-1`. -/
theorem complexBlock_I_sq : complexBlock Complex.I * complexBlock Complex.I = -1 := by
  rw [← complexBlock_mul, Complex.I_mul_I, complexBlock_neg, complexBlock_one]

/-- Negative witness: not every $2 \times 2$ real matrix lies in the range of `complexBlock`. -/
theorem exists_not_mem_range_complexBlock :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M ∉ Set.range complexBlock := by
  refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, ?_⟩
  rintro ⟨z, hz⟩
  have h00 : z.re = 1 := by simpa using congrArg (fun M ↦ M 0 0) hz
  have h11 : z.re = 0 := by simpa using congrArg (fun M ↦ M 1 1) hz
  linarith

end Complex

section BrahmaguptaFibonacci

variable {R : Type*} [CommRing R]

/-- The minus-sign Brahmagupta–Fibonacci identity in Safin leg ordering over any commutative ring:
$(a^2 + b^2)(d^2 + e^2) = (a e - b d)^2 + (a d + b e)^2$. -/
theorem brahmagupta_fibonacci_sub (a b d e : R) :
    (a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2) = (a * e - b * d) ^ 2 + (a * d + b * e) ^ 2 := by
  simpa only [add_comm (d ^ 2) (e ^ 2), add_comm (a * d) (b * e)] using
    sq_add_sq_mul_sq_add_sq (x₁ := a) (x₂ := b) (y₁ := e) (y₂ := d)

/-- The plus-sign Brahmagupta–Fibonacci identity in Safin leg ordering over any commutative ring:
$(a^2 + b^2)(d^2 + e^2) = (a e + b d)^2 + (a d - b e)^2$. -/
theorem brahmagupta_fibonacci_add (a b d e : R) :
    (a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2) = (a * e + b * d) ^ 2 + (a * d - b * e) ^ 2 := by
  ring

end BrahmaguptaFibonacci

/-! ### Section 2: Primitive Positive Pythagorean Triples and Scaled Euclid Parametrization -/

private lemma int_sq_emod_two (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> decide

namespace PythagoreanTriple

/-- A Pythagorean triple $(x, y, z)$ of integers is positive and primitive if $x > 0$, $y > 0$,
$z > 0$, and $\gcd(x, y) = 1$. -/
def IsPosPrimitive (x y z : ℤ) : Prop :=
  PythagoreanTriple x y z ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Int.gcd x y = 1

/-- Defining equation for `PythagoreanTriple.IsPosPrimitive`. -/
theorem isPosPrimitive_def (x y z : ℤ) :
    IsPosPrimitive x y z = (PythagoreanTriple x y z ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Int.gcd x y = 1) :=
  rfl

@[simp]
theorem isPosPrimitive_iff {x y z : ℤ} :
    IsPosPrimitive x y z ↔ PythagoreanTriple x y z ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Int.gcd x y = 1 :=
  Iff.rfl

section BasicPrimitive

variable {x y z : ℤ}

/-- Underlying `PythagoreanTriple` proof of a positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.pythagoreanTriple (h : IsPosPrimitive x y z) : PythagoreanTriple x y z :=
  h.1

/-- Quadratic identity $x^2 + y^2 = z^2$ for a positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.sq_add_sq (h : IsPosPrimitive x y z) : x ^ 2 + y ^ 2 = z ^ 2 := by
  simpa only [sq] using h.1.eq

/-- Positivity of the first leg of a positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.pos_left (h : IsPosPrimitive x y z) : 0 < x := h.2.1

/-- Positivity of the second leg of a positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.pos_right (h : IsPosPrimitive x y z) : 0 < y := h.2.2.1

/-- Positivity of the hypotenuse of a positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.pos_hyp (h : IsPosPrimitive x y z) : 0 < z := h.2.2.2.1

/-- Coprimality $\gcd(x, y) = 1$ of the legs of a positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.gcd_legs (h : IsPosPrimitive x y z) : Int.gcd x y = 1 := h.2.2.2.2

/-- Swapping the two legs preserves `PythagoreanTriple.IsPosPrimitive`. -/
@[symm]
theorem IsPosPrimitive.symm (h : IsPosPrimitive x y z) : IsPosPrimitive y x z :=
  ⟨h.1.symm, h.pos_right, h.pos_left, h.pos_hyp, by rw [Int.gcd_comm]; exact h.gcd_legs⟩

/-- Leg-swap equivalence for `PythagoreanTriple.IsPosPrimitive`. -/
theorem isPosPrimitive_comm : IsPosPrimitive x y z ↔ IsPosPrimitive y x z :=
  ⟨IsPosPrimitive.symm, IsPosPrimitive.symm⟩

/-- In a positive primitive Pythagorean triple, the second leg and hypotenuse are coprime. -/
theorem IsPosPrimitive.coprime_yz (h : IsPosPrimitive x y z) : Int.gcd y z = 1 :=
  h.1.coprime_of_coprime h.gcd_legs

/-- In a positive primitive Pythagorean triple, the first leg and hypotenuse are coprime. -/
theorem IsPosPrimitive.coprime_xz (h : IsPosPrimitive x y z) : Int.gcd x z = 1 :=
  h.symm.coprime_yz

/-- For a positive Pythagorean triple, $\gcd(x, y) = 1$ is equivalent to
$\gcd(\gcd(x, y), z) = 1$. -/
theorem isPosPrimitive_iff_gcd_three :
    IsPosPrimitive x y z ↔
      PythagoreanTriple x y z ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Int.gcd (Int.gcd x y : ℤ) z = 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.pos_left, h.pos_right, h.pos_hyp, by simp [h.gcd_legs]⟩, ?_⟩
  rintro ⟨ht, hx, hy, hz, h3⟩
  have hdvd : Int.gcd x y ∣ z.natAbs := Int.natCast_dvd.mp ht.gcd_dvd
  have heq : Int.gcd (Int.gcd x y : ℤ) z = Int.gcd x y := by
    simpa [Int.gcd_eq_natAbs] using Nat.gcd_eq_left hdvd
  exact ⟨ht, hx, hy, hz, by rwa [heq] at h3⟩

/-- In a positive primitive Pythagorean triple, one leg is even and the other is odd. -/
theorem IsPosPrimitive.even_odd (h : IsPosPrimitive x y z) :
    x % 2 = 0 ∧ y % 2 = 1 ∨ x % 2 = 1 ∧ y % 2 = 0 :=
  h.1.even_odd_of_coprime h.gcd_legs

/-- The two legs of a positive primitive Pythagorean triple cannot both be even. -/
theorem IsPosPrimitive.not_both_even (h : IsPosPrimitive x y z) :
    ¬ (x % 2 = 0 ∧ y % 2 = 0) := by
  rcases h.even_odd with ⟨_, hy⟩ | ⟨hx, _⟩ <;> omega

/-- The hypotenuse of a positive primitive Pythagorean triple is odd. -/
theorem IsPosPrimitive.odd_hypotenuse (h : IsPosPrimitive x y z) : z % 2 = 1 := by
  have hsq : z ^ 2 % 2 = (x ^ 2 + y ^ 2) % 2 := congrArg (· % 2) h.sq_add_sq.symm
  rw [int_sq_emod_two, Int.add_emod, int_sq_emod_two, int_sq_emod_two] at hsq
  rcases h.even_odd with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] at hsq <;> omega

/-- The first leg of a positive primitive Pythagorean triple is strictly less than $z$. -/
theorem IsPosPrimitive.lt_hypotenuse_left (h : IsPosPrimitive x y z) : x < z := by
  have hsq : x ^ 2 < z ^ 2 := by rw [← h.sq_add_sq]; nlinarith [h.pos_right]
  nlinarith [h.pos_left, h.pos_hyp]

/-- The second leg of a positive primitive Pythagorean triple is strictly less than $z$. -/
theorem IsPosPrimitive.lt_hypotenuse_right (h : IsPosPrimitive x y z) : y < z :=
  h.symm.lt_hypotenuse_left

/-- The hypotenuse of a positive primitive Pythagorean triple exceeds $1$. -/
theorem IsPosPrimitive.one_lt_hypotenuse (h : IsPosPrimitive x y z) : 1 < z := by
  have := h.lt_hypotenuse_left; have := h.pos_left; omega

/-- The two legs of a positive primitive Pythagorean triple are distinct. -/
theorem IsPosPrimitive.legs_ne (h : IsPosPrimitive x y z) : x ≠ y := by
  rintro rfl
  rcases h.even_odd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

end BasicPrimitive

/-- Positive witness for `PythagoreanTriple.IsPosPrimitive`: $(3, 4, 5)$. -/
theorem isPosPrimitive_three_four_five : IsPosPrimitive 3 4 5 :=
  ⟨by norm_num [PythagoreanTriple], by decide, by decide, by decide, by decide⟩

/-- Negative witness: $(6, 8, 10)$ is not primitive. -/
theorem not_isPosPrimitive_six_eight_ten : ¬ IsPosPrimitive 6 8 10 := by
  intro h; have hgcd := h.gcd_legs; norm_num at hgcd

/-- Negative witness: $(3, 4, 6)$ is not a Pythagorean triple. -/
theorem not_isPosPrimitive_three_four_six : ¬ IsPosPrimitive 3 4 6 := by
  intro h; have heq := h.sq_add_sq; norm_num at heq

/-- Every positive Pythagorean triple factors as a positive scalar multiple of a positive primitive
Pythagorean triple. -/
theorem exists_pos_mul_isPosPrimitive {x y z : ℤ} (h : PythagoreanTriple x y z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ d x₀ y₀ z₀ : ℤ,
      0 < d ∧ IsPosPrimitive x₀ y₀ z₀ ∧ x = d * x₀ ∧ y = d * y₀ ∧ z = d * z₀ := by
  let g : ℕ := Int.gcd x y
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    have := (Int.gcd_eq_zero_iff.mp h0).1; omega
  have hd_pos : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
  have hx_eq : (g : ℤ) * (x / (g : ℤ)) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
  have hy_eq : (g : ℤ) * (y / (g : ℤ)) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
  have hz_eq : (g : ℤ) * (z / (g : ℤ)) = z := Int.mul_ediv_cancel' h.gcd_dvd
  refine ⟨(g : ℤ), x / (g : ℤ), y / (g : ℤ), z / (g : ℤ), hd_pos,
    ⟨h.normalize, by nlinarith, by nlinarith, by nlinarith, Int.gcd_div_gcd_div_gcd hg_pos⟩,
    hx_eq.symm, hy_eq.symm, hz_eq.symm⟩

/-- Euclid parametrization for a positive primitive Pythagorean triple with odd first leg. -/
theorem IsPosPrimitive.exists_euclid_of_odd_left {x y z : ℤ} (h : IsPosPrimitive x y z)
    (hx : x % 2 = 1) :
    ∃ m n : ℤ,
      0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
        x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n ∧ z = m ^ 2 + n ^ 2 := by
  obtain ⟨m, n, hx_eq, hy_eq, hz_eq, hcop, hpar, hm0⟩ :=
    h.1.coprime_classification' h.gcd_legs hx h.pos_hyp
  have hm_pos : 0 < m := by
    apply lt_of_le_of_ne hm0
    rintro rfl
    nlinarith [h.pos_right]
  have hn_pos : 0 < n := by nlinarith [h.pos_right]
  have hnm : n < m := by nlinarith [h.pos_left]
  have hpar' : (m + n) % 2 = 1 := by rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact ⟨m, n, hn_pos, hnm, hcop, hpar', hx_eq, hy_eq, hz_eq⟩

/-- Euclid parametrization for a positive primitive Pythagorean triple with even first leg. -/
theorem IsPosPrimitive.exists_euclid_of_even_left {x y z : ℤ} (h : IsPosPrimitive x y z)
    (hx : x % 2 = 0) :
    ∃ m n : ℤ,
      0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
        x = 2 * m * n ∧ y = m ^ 2 - n ^ 2 ∧ z = m ^ 2 + n ^ 2 := by
  have hy : y % 2 = 1 := by rcases h.even_odd with ⟨_, hy⟩ | ⟨hx', _⟩ <;> omega
  obtain ⟨m, n, hn, hnm, hcop, hpar, hy_eq, hx_eq, hz_eq⟩ := h.symm.exists_euclid_of_odd_left hy
  exact ⟨m, n, hn, hnm, hcop, hpar, hx_eq, hy_eq, hz_eq⟩

/-- Euclid parametrization for any positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.exists_euclid {x y z : ℤ} (h : IsPosPrimitive x y z) :
    ∃ m n : ℤ,
      0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
        ((x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n) ∨ (x = 2 * m * n ∧ y = m ^ 2 - n ^ 2)) ∧
        z = m ^ 2 + n ^ 2 := by
  rcases h.even_odd with ⟨hx, _⟩ | ⟨hx, _⟩
  · obtain ⟨m, n, hn, hnm, hcop, hpar, hx_eq, hy_eq, hz_eq⟩ := h.exists_euclid_of_even_left hx
    exact ⟨m, n, hn, hnm, hcop, hpar, Or.inr ⟨hx_eq, hy_eq⟩, hz_eq⟩
  · obtain ⟨m, n, hn, hnm, hcop, hpar, hx_eq, hy_eq, hz_eq⟩ := h.exists_euclid_of_odd_left hx
    exact ⟨m, n, hn, hnm, hcop, hpar, Or.inl ⟨hx_eq, hy_eq⟩, hz_eq⟩

/-- Converse Euclid parametrization: coprime $m > n > 0$ of opposite parity produce a positive
primitive Pythagorean triple $(m^2 - n^2, 2 m n, m^2 + n^2)$. -/
theorem isPosPrimitive_euclid_odd_left {m n : ℤ} (hn : 0 < n) (hnm : n < m)
    (hcop : Int.gcd m n = 1) (hpar : (m + n) % 2 = 1) :
    IsPosPrimitive (m ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) := by
  have hpar' : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0 := by omega
  have hcl := PythagoreanTriple.coprime_classification.mpr
    ⟨m, n, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, hcop, hpar'⟩
  refine ⟨hcl.1, ?_, ?_, ?_, hcl.2⟩ <;> nlinarith

/-- Converse Euclid parametrization (even first leg): $(2 m n, m^2 - n^2, m^2 + n^2)$. -/
theorem isPosPrimitive_euclid_even_left {m n : ℤ} (hn : 0 < n) (hnm : n < m)
    (hcop : Int.gcd m n = 1) (hpar : (m + n) % 2 = 1) :
    IsPosPrimitive (2 * m * n) (m ^ 2 - n ^ 2) (m ^ 2 + n ^ 2) :=
  (isPosPrimitive_euclid_odd_left hn hnm hcop hpar).symm

/-- Complete bidirectional Euclid classification of positive primitive Pythagorean triples. -/
theorem isPosPrimitive_iff_euclid {x y z : ℤ} :
    IsPosPrimitive x y z ↔
      ∃ m n : ℤ,
        0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
          ((x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n) ∨ (x = 2 * m * n ∧ y = m ^ 2 - n ^ 2)) ∧
          z = m ^ 2 + n ^ 2 := by
  refine ⟨IsPosPrimitive.exists_euclid, ?_⟩
  rintro ⟨m, n, hn, hnm, hcop, hpar, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
  · exact isPosPrimitive_euclid_odd_left hn hnm hcop hpar
  · exact isPosPrimitive_euclid_even_left hn hnm hcop hpar

/-- Scaled Euclid parametrization for any positive Pythagorean triple. -/
theorem exists_scaled_euclid {x y z : ℤ} (h : PythagoreanTriple x y z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ d m n : ℤ,
      0 < d ∧ 0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
        ((x = d * (m ^ 2 - n ^ 2) ∧ y = d * (2 * m * n)) ∨
          (x = d * (2 * m * n) ∧ y = d * (m ^ 2 - n ^ 2))) ∧
        z = d * (m ^ 2 + n ^ 2) := by
  obtain ⟨d, x₀, y₀, z₀, hd, hp, rfl, rfl, rfl⟩ := exists_pos_mul_isPosPrimitive h hx hy hz
  obtain ⟨m, n, hn, hnm, hcop, hpar, hxy, hz₀⟩ := hp.exists_euclid
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨d, m, n, hd, hn, hnm, hcop, hpar, Or.inl ⟨rfl, rfl⟩, by rw [hz₀]⟩
  · exact ⟨d, m, n, hd, hn, hnm, hcop, hpar, Or.inr ⟨rfl, rfl⟩, by rw [hz₀]⟩

/-- Scaled Euclid parametrization when the first leg is odd: the scale factor $d$ is odd and
$(x, y, z) = (d (m^2 - n^2), d (2 m n), d (m^2 + n^2))$. -/
theorem exists_scaled_euclid_of_odd_left {x y z : ℤ} (h : PythagoreanTriple x y z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hodd : x % 2 = 1) :
    ∃ d m n : ℤ,
      0 < d ∧ d % 2 = 1 ∧ 0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
        x = d * (m ^ 2 - n ^ 2) ∧ y = d * (2 * m * n) ∧ z = d * (m ^ 2 + n ^ 2) := by
  obtain ⟨d, x₀, y₀, z₀, hd, hp, rfl, rfl, rfl⟩ := exists_pos_mul_isPosPrimitive h hx hy hz
  have hdx : d % 2 = 1 ∧ x₀ % 2 = 1 := by
    have hmul : (d * x₀) % 2 = 1 := hodd
    rw [Int.mul_emod] at hmul
    rcases Int.emod_two_eq_zero_or_one d with hd2 | hd2 <;>
      rcases Int.emod_two_eq_zero_or_one x₀ with hx2 | hx2
    · rw [hd2, hx2] at hmul; simp at hmul
    · rw [hd2, hx2] at hmul; simp at hmul
    · rw [hd2, hx2] at hmul; simp at hmul
    · exact ⟨hd2, hx2⟩
  obtain ⟨m, n, hn, hnm, hcop, hpar, rfl, rfl, rfl⟩ := hp.exists_euclid_of_odd_left hdx.2
  exact ⟨d, m, n, hd, hdx.1, hn, hnm, hcop, hpar, rfl, rfl, rfl⟩

/-- Two positive primitive Pythagorean triples satisfy $a e = b d$ if and only if they coincide. -/
theorem IsPosPrimitive.mul_eq_mul_iff {a b c d e f : ℤ}
    (h₁ : IsPosPrimitive a b c) (h₂ : IsPosPrimitive d e f) :
    a * e = b * d ↔ a = d ∧ b = e ∧ c = f := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, _⟩; ring⟩
  have had : a ∣ d :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h₁.gcd_legs).dvd_of_dvd_mul_left ⟨e, heq.symm⟩
  have hda : d ∣ a :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h₂.gcd_legs).dvd_of_dvd_mul_left ⟨b, by linarith⟩
  have ha_eq : a = d := Int.dvd_antisymm h₁.pos_left.le h₂.pos_left.le had hda
  have hb_eq : b = e := by
    subst ha_eq
    exact mul_left_cancel₀ h₁.pos_left.ne' (by linarith)
  have hc_eq : c = f := by
    have hsq : c ^ 2 = f ^ 2 := by rw [← h₁.sq_add_sq, ← h₂.sq_add_sq, ha_eq, hb_eq]
    nlinarith [h₁.pos_hyp, h₂.pos_hyp]
  exact ⟨ha_eq, hb_eq, hc_eq⟩

/-- Two positive primitive Pythagorean triples satisfy $a d = b e$ if and only if one is obtained
from the other by swapping legs. -/
theorem IsPosPrimitive.mul_eq_mul_swap_iff {a b c d e f : ℤ}
    (h₁ : IsPosPrimitive a b c) (h₂ : IsPosPrimitive d e f) :
    a * d = b * e ↔ a = e ∧ b = d ∧ c = f :=
  h₁.mul_eq_mul_iff h₂.symm

/-! ### Section 3: Brahmagupta–Sierpiński Product and Sharp Primitivity Theorem -/

/-- Minus-sign Brahmagupta product of two Pythagorean triples. -/
theorem prod_sub {a b c d e f : ℤ}
    (h₁ : PythagoreanTriple a b c) (h₂ : PythagoreanTriple d e f) :
    PythagoreanTriple (a * e - b * d) (a * d + b * e) (c * f) := by
  change (a * e - b * d) * (a * e - b * d) + (a * d + b * e) * (a * d + b * e) =
    (c * f) * (c * f)
  have h1 : a ^ 2 + b ^ 2 = c ^ 2 := by simpa only [sq] using h₁.eq
  have h2 : d ^ 2 + e ^ 2 = f ^ 2 := by simpa only [sq] using h₂.eq
  have hbf := brahmagupta_fibonacci_sub a b d e
  rw [h1, h2] at hbf
  nlinarith

/-- Plus-sign Brahmagupta product of two Pythagorean triples. -/
theorem prod_add {a b c d e f : ℤ}
    (h₁ : PythagoreanTriple a b c) (h₂ : PythagoreanTriple d e f) :
    PythagoreanTriple (a * e + b * d) (a * d - b * e) (c * f) := by
  simpa only [add_comm (b * d) (a * e)] using (h₁.prod_sub h₂.symm).symm

/-- Nonnegative-leg version of `PythagoreanTriple.prod_sub`. -/
theorem prod_abs_sub {a b c d e f : ℤ}
    (h₁ : PythagoreanTriple a b c) (h₂ : PythagoreanTriple d e f) :
    PythagoreanTriple |a * e - b * d| (a * d + b * e) (c * f) := by
  have h := h₁.prod_sub h₂
  change |a * e - b * d| * |a * e - b * d| + (a * d + b * e) * (a * d + b * e) =
    (c * f) * (c * f)
  rw [← sq |a * e - b * d|, sq_abs, sq]
  exact h.eq

/-- Nonnegative-leg version of `PythagoreanTriple.prod_add`. -/
theorem prod_add_abs_sub {a b c d e f : ℤ}
    (h₁ : PythagoreanTriple a b c) (h₂ : PythagoreanTriple d e f) :
    PythagoreanTriple (a * e + b * d) |a * d - b * e| (c * f) := by
  have h := h₁.prod_add h₂
  change (a * e + b * d) * (a * e + b * d) + |a * d - b * e| * |a * d - b * e| =
    (c * f) * (c * f)
  rw [← sq |a * d - b * e|, sq_abs, sq]
  exact h.eq

/-- For two positive primitive Pythagorean triples, the leg-gcd of their minus-sign Brahmagupta
product divides $\gcd(c^2, f^2)$. -/
theorem IsPosPrimitive.gcd_prod_sub_dvd_gcd_sq {a b c d e f : ℤ}
    (h₁ : IsPosPrimitive a b c) (h₂ : IsPosPrimitive d e f) :
    Int.gcd (a * e - b * d) (a * d + b * e) ∣ Int.gcd (c ^ 2) (f ^ 2) := by
  set g : ℕ := Int.gcd (a * e - b * d) (a * d + b * e)
  have hg1 : (g : ℤ) ∣ a * e - b * d := Int.gcd_dvd_left _ _
  have hg2 : (g : ℤ) ∣ a * d + b * e := Int.gcd_dvd_right _ _
  have hce : (g : ℤ) ∣ c ^ 2 * e := by
    rw [show c ^ 2 * e = a * (a * e - b * d) + b * (a * d + b * e) by rw [← h₁.sq_add_sq]; ring]
    exact dvd_add (hg1.mul_left a) (hg2.mul_left b)
  have hcd : (g : ℤ) ∣ c ^ 2 * d := by
    rw [show c ^ 2 * d = a * (a * d + b * e) - b * (a * e - b * d) by rw [← h₁.sq_add_sq]; ring]
    exact dvd_sub (hg2.mul_left a) (hg1.mul_left b)
  have haf : (g : ℤ) ∣ a * f ^ 2 := by
    rw [show a * f ^ 2 = d * (a * d + b * e) + e * (a * e - b * d) by rw [← h₂.sq_add_sq]; ring]
    exact dvd_add (hg2.mul_left d) (hg1.mul_left e)
  have hbf : (g : ℤ) ∣ b * f ^ 2 := by
    rw [show b * f ^ 2 = e * (a * d + b * e) - d * (a * e - b * d) by rw [← h₂.sq_add_sq]; ring]
    exact dvd_sub (hg2.mul_left e) (hg1.mul_left d)
  have hgc : g ∣ (c ^ 2).natAbs := by
    have hd : g ∣ Int.gcd (c ^ 2 * d) (c ^ 2 * e) :=
      Int.natCast_dvd.mp (Int.dvd_coe_gcd hcd hce)
    rwa [Int.gcd_mul_left, h₂.gcd_legs, mul_one] at hd
  have hgf : g ∣ (f ^ 2).natAbs := by
    have hd : g ∣ Int.gcd (a * f ^ 2) (b * f ^ 2) :=
      Int.natCast_dvd.mp (Int.dvd_coe_gcd haf hbf)
    rwa [Int.gcd_mul_right, h₁.gcd_legs, one_mul] at hd
  exact Nat.dvd_gcd hgc hgf

/-- For two positive primitive Pythagorean triples, the leg-gcd of their plus-sign Brahmagupta
product divides $\gcd(c^2, f^2)$. -/
theorem IsPosPrimitive.gcd_prod_add_dvd_gcd_sq {a b c d e f : ℤ}
    (h₁ : IsPosPrimitive a b c) (h₂ : IsPosPrimitive d e f) :
    Int.gcd (a * e + b * d) (a * d - b * e) ∣ Int.gcd (c ^ 2) (f ^ 2) := by
  simpa only [Int.gcd_comm, add_comm (b * d) (a * e)] using
    h₁.gcd_prod_sub_dvd_gcd_sq h₂.symm

/-- Every prime divisor of the leg-gcd of the Brahmagupta product of two positive primitive
Pythagorean triples divides $\gcd(c, f)$. -/
theorem IsPosPrimitive.prime_dvd_gcd_of_dvd_prod_sub {a b c d e f : ℤ} {p : ℕ}
    (h₁ : IsPosPrimitive a b c) (h₂ : IsPosPrimitive d e f) (hp : Nat.Prime p)
    (hpdvd : p ∣ Int.gcd (a * e - b * d) (a * d + b * e)) :
    p ∣ Int.gcd c f := by
  have hsq : p ∣ Int.gcd (c ^ 2) (f ^ 2) := dvd_trans hpdvd (h₁.gcd_prod_sub_dvd_gcd_sq h₂)
  have hpc : p ∣ c.natAbs := by
    apply hp.dvd_of_dvd_pow (n := 2)
    simpa [Int.gcd_eq_natAbs, Int.natAbs_pow] using dvd_trans hsq (Nat.gcd_dvd_left _ _)
  have hpf : p ∣ f.natAbs := by
    apply hp.dvd_of_dvd_pow (n := 2)
    simpa [Int.gcd_eq_natAbs, Int.natAbs_pow] using dvd_trans hsq (Nat.gcd_dvd_right _ _)
  exact Nat.dvd_gcd hpc hpf

/-- **Sierpiński–Brahmagupta Primitivity Theorem (minus-sign product)**: if $(a, b, c)$ and
$(d, e, f)$ are positive primitive Pythagorean triples with $\gcd(c, f) = 1$, then
$(|a e - b d|, a d + b e, c f)$ is positive and primitive. -/
theorem IsPosPrimitive.prod_abs_sub {a b c d e f : ℤ}
    (h₁ : IsPosPrimitive a b c) (h₂ : IsPosPrimitive d e f) (hcf : Int.gcd c f = 1) :
    IsPosPrimitive |a * e - b * d| (a * d + b * e) (c * f) := by
  have hne_cf : c ≠ f := by
    rintro rfl; have := h₁.one_lt_hypotenuse; rw [Int.gcd_self] at hcf; omega
  have hne_leg : a * e - b * d ≠ 0 := fun h0 ↦
    hne_cf ((h₁.mul_eq_mul_iff h₂).mp (sub_eq_zero.mp h0)).2.2
  have hcop_sq : Int.gcd (c ^ 2) (f ^ 2) = 1 := by
    simpa [Int.gcd_eq_natAbs, Int.natAbs_pow, Nat.coprime_iff_gcd_eq_one] using
      (Nat.coprime_iff_gcd_eq_one.mpr hcf).pow 2 2
  have hgcd : Int.gcd |a * e - b * d| (a * d + b * e) = 1 := by
    have hdvd := h₁.gcd_prod_sub_dvd_gcd_sq h₂
    rw [hcop_sq] at hdvd
    simpa [Int.gcd_eq_natAbs, Int.natAbs_abs] using Nat.eq_one_of_dvd_one hdvd
  refine ⟨h₁.1.prod_abs_sub h₂.1, abs_pos.mpr hne_leg, ?_, ?_, hgcd⟩
  · nlinarith [h₁.pos_left, h₁.pos_right, h₂.pos_left, h₂.pos_right]
  · nlinarith [h₁.pos_hyp, h₂.pos_hyp]

/-- **Sierpiński–Brahmagupta Primitivity Theorem (plus-sign product)**: if $(a, b, c)$ and
$(d, e, f)$ are positive primitive Pythagorean triples with $\gcd(c, f) = 1$, then
$(a e + b d, |a d - b e|, c f)$ is positive and primitive. -/
theorem IsPosPrimitive.prod_add_abs_sub {a b c d e f : ℤ}
    (h₁ : IsPosPrimitive a b c) (h₂ : IsPosPrimitive d e f) (hcf : Int.gcd c f = 1) :
    IsPosPrimitive (a * e + b * d) |a * d - b * e| (c * f) := by
  simpa only [add_comm (b * d) (a * e)] using (h₁.prod_abs_sub h₂.symm hcf).symm

/-- The two Brahmagupta product triples of any two positive primitive Pythagorean triples have
distinct unordered leg pairs. -/
theorem IsPosPrimitive.prod_legs_ne {a b c d e f : ℤ}
    (h₁ : IsPosPrimitive a b c) (h₂ : IsPosPrimitive d e f) :
    ({|a * e - b * d|, a * d + b * e} : Set ℤ) ≠ {a * e + b * d, |a * d - b * e|} := by
  intro heq
  have hmem : a * e + b * d ∈ ({|a * e - b * d|, a * d + b * e} : Set ℤ) := by
    rw [heq]; exact Set.mem_insert _ _
  rcases hmem with h1 | h2
  · have hlt : |a * e - b * d| < a * e + b * d := by
      rw [abs_lt]
      constructor <;> nlinarith [h₁.pos_left, h₁.pos_right, h₂.pos_left, h₂.pos_right]
    linarith
  · have hfac : (a - b) * (e - d) = 0 := by
      have h2' : a * e + b * d = a * d + b * e := h2
      linarith
    rcases mul_eq_zero.mp hfac with hab | hed
    · exact h₁.legs_ne (sub_eq_zero.mp hab)
    · exact h₂.legs_ne (sub_eq_zero.mp hed).symm

/-- **Sharpness of $\gcd(c, f) = 1$**: $(4, 3, 5)$ and $(24, 7, 25)$ are distinct positive
primitive triples with $5 \neq 25$ whose minus-sign product $(44, 117, 125)$ is primitive while
their plus-sign product $(100, 75, 125)$ fails to be primitive. -/
theorem exists_isPosPrimitive_not_isPosPrimitive_prod :
    ∃ a b c d e f : ℤ,
      IsPosPrimitive a b c ∧ IsPosPrimitive d e f ∧ c ≠ f ∧
        IsPosPrimitive |a * e - b * d| (a * d + b * e) (c * f) ∧
        ¬ IsPosPrimitive (a * e + b * d) |a * d - b * e| (c * f) := by
  refine ⟨4, 3, 5, 24, 7, 25,
    ⟨by norm_num [PythagoreanTriple], by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num [PythagoreanTriple], by decide, by decide, by decide, by decide⟩,
    by decide,
    ⟨by norm_num [PythagoreanTriple], by decide, by decide, by decide, by decide⟩, ?_⟩
  intro h; have hgcd := h.gcd_legs; norm_num at hgcd

end PythagoreanTriple

/-! ### Section 4: Coprime Square Splitting, Fermat Quartic Descent, and Fauquembergue -/

namespace Int

/-- If $a \neq 0$ and $a^2 b$ is a square in $\mathbb{Z}$, then $b$ is a square in $\mathbb{Z}$. -/
theorem isSquare_of_mul_sq_left {a b : ℤ} (ha : a ≠ 0) (h : IsSquare (a ^ 2 * b)) :
    IsSquare b := by
  obtain ⟨c, hc⟩ := h
  rw [← sq] at hc
  have hdvd : a ∣ c := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨b, hc.symm⟩
  obtain ⟨k, rfl⟩ := hdvd
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination hc

/-- If $a, b \ge 0$ are coprime integers whose product $a b$ is a square, then both $a$ and $b$
are squares. -/
theorem isSquare_and_isSquare_of_gcd_eq_one {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcop : Int.gcd a b = 1) (hsq : IsSquare (a * b)) :
    IsSquare a ∧ IsSquare b := by
  obtain ⟨c, hc⟩ := hsq
  have heq : a * b = c ^ 2 := by simpa only [sq] using hc
  have sq_of_nonneg : ∀ {u v : ℤ}, 0 ≤ u → Int.gcd u v = 1 → u * v = c ^ 2 → IsSquare u := by
    intro u v hu huv hmul
    obtain ⟨r, hr | hr⟩ := Int.sq_of_gcd_eq_one huv hmul
    · exact ⟨r, by simpa only [sq] using hr⟩
    · have hr0 : r = 0 := by nlinarith [sq_nonneg r]
      exact ⟨0, by simp [hr, hr0]⟩
  exact ⟨sq_of_nonneg ha hcop heq,
    sq_of_nonneg hb (by rwa [Int.gcd_comm]) (by rwa [mul_comm])⟩

/-- For coprime nonnegative integers $a, b \ge 0$, $a b$ is a square iff $a$ and $b$ are. -/
theorem isSquare_mul_iff_of_gcd_eq_one {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcop : Int.gcd a b = 1) :
    IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b :=
  ⟨isSquare_and_isSquare_of_gcd_eq_one ha hb hcop, fun ⟨ha', hb'⟩ ↦ ha'.mul hb'⟩

/-- Sharpness witness for `Int.isSquare_mul_iff_of_gcd_eq_one`: $2$ is not a square in
$\mathbb{Z}$, though $2 \cdot 2$ is. -/
theorem not_isSquare_two : ¬ IsSquare (2 : ℤ) := by
  rintro ⟨r, hr⟩
  rcases le_or_gt 2 r with h | h
  · nlinarith
  · rcases le_or_gt r (-2) with h' | h'
    · nlinarith
    · have : r = -1 ∨ r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl | rfl <;> omega

/-- If $(a, b)$ and $(d, e)$ are positive coprime pairs with $a e, a d, b e$ squares, then
$a, b, d, e$ are all squares. -/
theorem isSquare_and_isSquare_of_isSquare_mul_pairs {a b d e : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hab : Int.gcd a b = 1) (hde : Int.gcd d e = 1)
    (hae : IsSquare (a * e)) (had : IsSquare (a * d)) (hbe : IsSquare (b * e)) :
    IsSquare a ∧ IsSquare b ∧ IsSquare d ∧ IsSquare e := by
  have hde_sq : IsSquare (d * e) :=
    isSquare_of_mul_sq_left ha.ne' (by convert had.mul hae using 1; ring)
  have hab_sq : IsSquare (a * b) :=
    isSquare_of_mul_sq_left he.ne' (by convert hae.mul hbe using 1; ring)
  obtain ⟨ha_sq, hb_sq⟩ := isSquare_and_isSquare_of_gcd_eq_one ha.le hb.le hab hab_sq
  obtain ⟨hd_sq, he_sq⟩ := isSquare_and_isSquare_of_gcd_eq_one hd.le he.le hde hde_sq
  exact ⟨ha_sq, hb_sq, hd_sq, he_sq⟩

/-- Fermat's theorem ($a^4 + b^4 = c^2$): for nonzero integers $a, b$, $a^4 + b^4$ is not a
square. -/
theorem not_isSquare_pow_four_add_pow_four {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare (a ^ 4 + b ^ 4) := by
  rintro ⟨c, hc⟩
  exact not_fermat_42 ha hb (by simpa only [sq] using hc)

end Int

/-- No Pythagorean triple has two nonzero square legs $(r^2, s^2, c)$. -/
theorem PythagoreanTriple.not_sq_legs {r s c : ℤ} (hr : r ≠ 0) (hs : s ≠ 0) :
    ¬ PythagoreanTriple (r ^ 2) (s ^ 2) c := fun h ↦
  not_fermat_42 (c := c) hr hs (by linear_combination h.eq)

private theorem descent_step_odd_even {x y a b : ℤ}
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hcop : Int.gcd a b = 1) (ha_odd : a % 2 = 1) (hb_even : b % 2 = 0)
    (hy_eq : y ^ 2 = 2 * a * b) (hx_eq : x ^ 2 = a ^ 2 + b ^ 2) :
    ∃ r s u : ℤ, 0 < r ∧ 0 < s ∧ 0 < u ∧ r < x ∧ r ^ 4 - s ^ 4 = u ^ 2 := by
  obtain ⟨b', rfl⟩ := Int.dvd_of_emod_eq_zero hb_even
  have hb'_pos : 0 < b' := by omega
  have hy_even : 2 ∣ y :=
    Int.Prime.dvd_pow' (k := 2) Nat.prime_two (by rw [hy_eq]; exact ⟨a * b' * 2, by ring⟩)
  obtain ⟨y', rfl⟩ := hy_even
  have hcop' : Int.gcd a b' = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_gcd_eq_one.mpr hcop).of_mul_right_right
  obtain ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩⟩ :=
    Int.isSquare_and_isSquare_of_gcd_eq_one ha.le hb'_pos.le hcop' ⟨y', by nlinarith⟩
  let u := |u0|; let v := |v0|
  have hu_sq : a = u ^ 2 := by rw [sq_abs, sq]; exact hu0
  have hv_sq : b' = v ^ 2 := by rw [sq_abs, sq]; exact hv0
  have hu_pos : 0 < u := abs_pos.mpr fun h0 ↦ by simp [h0] at hu0; omega
  have hv_pos : 0 < v := abs_pos.mpr fun h0 ↦ by simp [h0] at hv0; omega
  have hprim : PythagoreanTriple.IsPosPrimitive (u ^ 2) (2 * v ^ 2) x := by
    refine ⟨?_, by positivity, by positivity, hx, by rwa [← hu_sq, ← hv_sq]⟩
    change (u ^ 2) * (u ^ 2) + (2 * v ^ 2) * (2 * v ^ 2) = x * x
    nlinarith [hx_eq, hu_sq, hv_sq]
  obtain ⟨p, q, hq_pos, _, hpq_cop, _, hu2_eq, hv2_eq, hx_pq⟩ :=
    hprim.exists_euclid_of_odd_left (by rwa [← hu_sq])
  have hp_pos : 0 < p := by nlinarith [hu_pos]
  obtain ⟨⟨r0, hr0⟩, ⟨s0, hs0⟩⟩ :=
    Int.isSquare_and_isSquare_of_gcd_eq_one hp_pos.le hq_pos.le hpq_cop ⟨v, by linarith⟩
  let r := |r0|; let s := |s0|
  have hr_sq : p = r ^ 2 := by rw [sq_abs, sq]; exact hr0
  have hs_sq : q = s ^ 2 := by rw [sq_abs, sq]; exact hs0
  have hr_pos : 0 < r := abs_pos.mpr fun h0 ↦ by simp [h0] at hr0; omega
  have hs_pos : 0 < s := abs_pos.mpr fun h0 ↦ by simp [h0] at hs0; omega
  have hr_lt : r < x := by
    have h1 : r ≤ r ^ 2 := Int.le_self_sq r
    have h2 : p ≤ p ^ 2 := Int.le_self_sq p
    have h3 : 0 < q ^ 2 := sq_pos_of_pos hq_pos
    linarith
  refine ⟨r, s, u, hr_pos, hs_pos, hu_pos, hr_lt, ?_⟩
  rw [hr_sq, hs_sq] at hu2_eq
  linear_combination -hu2_eq

private theorem not_exists_pos_pow_four_sub_eq_sq :
    ¬ ∃ n : ℕ, ∃ y z : ℤ, 0 < n ∧ 0 < y ∧ 0 < z ∧ (n : ℤ) ^ 4 - y ^ 4 = z ^ 2 := by
  classical
  intro hex
  let n : ℕ := Nat.find hex
  obtain ⟨y, z, hn_pos, hy_pos, hz_pos, heq⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, (∃ y' z' : ℤ, 0 < m ∧ 0 < y' ∧ 0 < z' ∧ (m : ℤ) ^ 4 - y' ^ 4 = z' ^ 2) →
      n ≤ m := fun m hm ↦ Nat.find_min' hex hm
  let x : ℤ := (n : ℤ)
  have hx_pos : 0 < x := Int.natCast_pos.mpr hn_pos
  have hcop_xy : Int.gcd x y = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    obtain ⟨x', hx'⟩ := Int.natCast_dvd.mpr hpx
    obtain ⟨y', hy'⟩ := Int.natCast_dvd.mpr hpy
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hp2_dvd_z : (p : ℤ) ^ 2 ∣ z := by
      rw [← Int.pow_dvd_pow_iff two_ne_zero]
      refine ⟨x' ^ 4 - y' ^ 4, ?_⟩
      have h1 : x ^ 4 - y ^ 4 = (p : ℤ) ^ 4 * (x' ^ 4 - y' ^ 4) := by rw [hx', hy']; ring
      linear_combination -heq + h1
    obtain ⟨z', hz'⟩ := hp2_dvd_z
    have hx'_pos : 0 < x' := by nlinarith
    have hy'_pos : 0 < y' := by nlinarith
    have hz'_pos : 0 < z' := by nlinarith
    have heq' : x' ^ 4 - y' ^ 4 = z' ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hp_pos.ne')
      have h1 : (p : ℤ) ^ 4 * (x' ^ 4 - y' ^ 4) = x ^ 4 - y ^ 4 := by rw [hx', hy']; ring
      have h2 : (p : ℤ) ^ 4 * z' ^ 2 = z ^ 2 := by rw [hz']; ring
      linarith
    have hx'_lt : x'.natAbs < n := by
      have : x' < x := by nlinarith [hp.one_lt]
      have : (x'.natAbs : ℤ) = x' := Int.natAbs_of_nonneg hx'_pos.le
      omega
    have hle := hmin x'.natAbs ⟨y', z', Int.natAbs_pos.mpr hx'_pos.ne', hy'_pos, hz'_pos, by
      rwa [Int.natAbs_of_nonneg hx'_pos.le]⟩
    omega
  have hprim : PythagoreanTriple.IsPosPrimitive (y ^ 2) z (x ^ 2) := by
    refine ⟨?_, by positivity, hz_pos, by positivity, ?_⟩
    · change y ^ 2 * y ^ 2 + z * z = x ^ 2 * x ^ 2
      linear_combination -heq
    · by_contra hne
      obtain ⟨p, hp, hpy2, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
      have hpy : p ∣ y.natAbs := hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using hpy2)
      have hpx4 : (p : ℤ) ∣ x ^ 4 := by
        rw [show x ^ 4 = y ^ 4 + z ^ 2 by linarith]
        exact dvd_add ((Int.natCast_dvd.mpr hpy).pow (by norm_num))
          ((Int.natCast_dvd.mpr hpz).pow (by norm_num))
      have hpx : p ∣ x.natAbs :=
        hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hpx4)
      exact hp.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hpx hpy)
  rcases Int.emod_two_eq_zero_or_one y with hy2 | hy2
  · obtain ⟨m, k, hk_pos, hkm, hmk_cop, hmk_par, hy_eq, _, hx_eq⟩ :=
      hprim.exists_euclid_of_even_left (by rw [int_sq_emod_two, hy2])
    have hm_pos : 0 < m := by omega
    have hstep : ∃ r s u : ℤ, 0 < r ∧ 0 < s ∧ 0 < u ∧ r < x ∧ r ^ 4 - s ^ 4 = u ^ 2 := by
      rcases Int.emod_two_eq_zero_or_one m with hm2 | hm2
      · exact descent_step_odd_even (y := y) hx_pos hk_pos hm_pos
          (by rwa [Int.gcd_comm]) (by omega) hm2 (by linarith) (by linarith)
      · exact descent_step_odd_even (y := y) hx_pos hm_pos hk_pos hmk_cop hm2 (by omega) hy_eq hx_eq
    obtain ⟨r, s, u, hr_pos, hs_pos, hu_pos, hr_lt, hr_eq⟩ := hstep
    have hle := hmin r.natAbs ⟨s, u, Int.natAbs_pos.mpr hr_pos.ne', hs_pos, hu_pos, by
      rwa [Int.natAbs_of_nonneg hr_pos.le]⟩
    have : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr_pos.le
    omega
  · obtain ⟨m, k, hk_pos, hkm, _, _, hy_eq, _, hx_eq⟩ :=
      hprim.exists_euclid_of_odd_left (by rw [int_sq_emod_two, hy2])
    have hm_pos : 0 < m := by omega
    have hm_lt : m < x := by nlinarith
    have hmk_eq : m ^ 4 - k ^ 4 = (x * y) ^ 2 := by
      have : (m ^ 2 + k ^ 2) * (m ^ 2 - k ^ 2) = x ^ 2 * y ^ 2 := by rw [← hx_eq, ← hy_eq]
      linear_combination this
    have hle := hmin m.natAbs ⟨k, x * y, Int.natAbs_pos.mpr hm_pos.ne', hk_pos,
      mul_pos hx_pos hy_pos, by rwa [Int.natAbs_of_nonneg hm_pos.le]⟩
    have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
    omega

namespace Int

/-- **Fermat's right-triangle / quartic-difference theorem**: there are no nonzero integers
$x, y, z$ satisfying $x^4 - y^4 = z^2$. -/
theorem not_pow_four_sub_pow_four_eq_sq {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro h
  apply not_exists_pos_pow_four_sub_eq_sq
  refine ⟨x.natAbs, |y|, |z|, Int.natAbs_pos.mpr hx, abs_pos.mpr hy, abs_pos.mpr hz, ?_⟩
  have hx4 : ((x.natAbs : ℤ) ^ 4) = x ^ 4 := by
    calc ((x.natAbs : ℤ) ^ 4) = ((x.natAbs : ℤ) ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [Int.natAbs_sq]
      _ = x ^ 4 := by ring
  have hy4 : |y| ^ 4 = y ^ 4 := by
    calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
      _ = (y ^ 2) ^ 2 := by rw [sq_abs]
      _ = y ^ 4 := by ring
  rw [hx4, hy4, sq_abs]
  exact h

/-- **Fermat's simultaneous sum-and-difference of squares obstruction**: no nonzero integers
$u, v$ can satisfy both $u^2 + v^2 = w^2$ and $u^2 - v^2 = t^2$ in $\mathbb{Z}$. -/
theorem not_sq_add_sq_and_sq_sub_sq {u v w t : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ (u ^ 2 + v ^ 2 = w ^ 2 ∧ u ^ 2 - v ^ 2 = t ^ 2) := by
  rintro ⟨hadd, hsub⟩
  by_cases ht : t = 0
  · subst ht
    have hw : u ^ 2 * 2 = w ^ 2 := by linarith
    exact not_isSquare_two (isSquare_of_mul_sq_left hu ⟨w, by simpa only [sq] using hw⟩)
  · have hw : w ≠ 0 := by
      rintro rfl
      nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    apply not_pow_four_sub_pow_four_eq_sq hu hv (mul_ne_zero hw ht)
    linear_combination (u ^ 2 - v ^ 2) * hadd + w ^ 2 * hsub

end Int

section Fauquembergue

variable {R : Type*} [CommRing R]

/-- **Fauquembergue's quartic identity**: whenever $a^2 + b^2 = c^2$ in a commutative ring,
$(a b)^4 + (a c)^4 + (b c)^4 = (c^4 - a^2 b^2)^2$. -/
theorem fauquembergue_quartic_identity {a b c : R} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    (a * b) ^ 4 + (a * c) ^ 4 + (b * c) ^ 4 = (c ^ 4 - a ^ 2 * b ^ 2) ^ 2 := by
  have hc4 : c ^ 4 = (a ^ 2 + b ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, ← h]
  calc
    (a * b) ^ 4 + (a * c) ^ 4 + (b * c) ^ 4
        = a ^ 4 * b ^ 4 + (a ^ 4 + b ^ 4) * c ^ 4 := by ring
    _ = a ^ 4 * b ^ 4 + (a ^ 4 + b ^ 4) * (a ^ 2 + b ^ 2) ^ 2 := by rw [hc4]
    _ = ((a ^ 2 + b ^ 2) ^ 2 - a ^ 2 * b ^ 2) ^ 2 := by ring
    _ = (c ^ 4 - a ^ 2 * b ^ 2) ^ 2 := by rw [← hc4]

/-- Equivalent form of `fauquembergue_quartic_identity`:
$(a b)^4 + (a c)^4 + (b c)^4 = (a^4 + a^2 b^2 + b^4)^2$ whenever $a^2 + b^2 = c^2$. -/
theorem fauquembergue_quartic_identity_alt {a b c : R} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    (a * b) ^ 4 + (a * c) ^ 4 + (b * c) ^ 4 = (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) ^ 2 := by
  rw [fauquembergue_quartic_identity h]
  have hc4 : c ^ 4 = (a ^ 2 + b ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, ← h]
  rw [hc4]
  ring

/-- Homogeneous scaling of solutions to $x^4 + y^4 + z^4 = w^2$. -/
theorem fauquembergue_quartic_scale {x y z w : R} (h : x ^ 4 + y ^ 4 + z ^ 4 = w ^ 2) (k : R) :
    (k * x) ^ 4 + (k * y) ^ 4 + (k * z) ^ 4 = (k ^ 2 * w) ^ 2 := by
  linear_combination k ^ 4 * h

end Fauquembergue

/-- Specialization of Fauquembergue's quartic identity to an integral `PythagoreanTriple`. -/
theorem PythagoreanTriple.fauquembergue_quartic_sum {a b c : ℤ} (h : PythagoreanTriple a b c) :
    (a * b) ^ 4 + (a * c) ^ 4 + (b * c) ^ 4 = (c ^ 4 - a ^ 2 * b ^ 2) ^ 2 :=
  fauquembergue_quartic_identity (by simpa only [sq] using h.eq)

/-- Concrete Fauquembergue witness from $(3, 4, 5)$: $12^4 + 15^4 + 20^4 = 481^2$. -/
theorem fauquembergue_12_15_20_481 : (12 : ℤ) ^ 4 + 15 ^ 4 + 20 ^ 4 = 481 ^ 2 := by
  convert
    PythagoreanTriple.isPosPrimitive_three_four_five.pythagoreanTriple.fauquembergue_quartic_sum
    using 1 <;> norm_num

/-- Scaled Fauquembergue witness ($k = 8$): $96^4 + 120^4 + 160^4 = 30784^2$. -/
theorem fauquembergue_96_120_160_30784 : (96 : ℤ) ^ 4 + 120 ^ 4 + 160 ^ 4 = 30784 ^ 2 := by
  convert fauquembergue_quartic_scale fauquembergue_12_15_20_481 8 using 1 <;> norm_num

end
