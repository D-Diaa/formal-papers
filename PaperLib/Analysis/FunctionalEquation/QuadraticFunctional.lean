module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Quadratic Functional Equation

Foundational algebraic and normed-space theory of the **quadratic functional equation**
(Euler–Lagrange / parallelogram identity; Skof 1983, Cholewa 1984)
$$f(x + y) + f(x - y) = 2 f(x) + 2 f(y)$$
for mappings $f \colon G \to H$ between additive commutative groups.

We define `IsQuadraticFunctional`, prove zero-preservation, evenness, natural-number, integer, and
rational quadratic homogeneity $f(q \cdot x) = q^2 f(x)$ (including the dyadic and triadic scaling
laws $4 f(x / 2) = f(x)$ and $9 f(x / 3) = f(x)$), establish vector-space closure of quadratic
mappings, construct canonical examples from inner-product squared norms and complex squared moduli,
and provide a linear non-quadratic sharpness witness.

## Main declarations

- `IsQuadraticFunctional`, `isQuadraticFunctional_def`, `isQuadraticFunctional_iff`:
  predicate characterizing solutions of $f(x + y) + f(x - y) = 2 f(x) + 2 f(y)$.
- `IsQuadraticFunctional.map_zero`, `IsQuadraticFunctional.even`,
  `IsQuadraticFunctional.map_two_nsmul`, `IsQuadraticFunctional.map_nsmul`,
  `IsQuadraticFunctional.map_zsmul`, `IsQuadraticFunctional.map_rat_smul`,
  `IsQuadraticFunctional.map_div_two`, `IsQuadraticFunctional.map_div_three`:
  algebraic and rational-homogeneity identities for quadratic mappings.
- `IsQuadraticFunctional.zero`, `IsQuadraticFunctional.add`, `IsQuadraticFunctional.neg`,
  `IsQuadraticFunctional.sub`, `IsQuadraticFunctional.smul`:
  closure of quadratic mappings under pointwise operations.
- `isQuadraticFunctional_norm_sq`, `isQuadraticFunctional_complex_normSq_ofReal`,
  `not_isQuadraticFunctional_id_real`:
  positive Hilbert-space and complex norm-squared witnesses and a negative real identity witness.
-/

public section

universe u v

/-- A mapping `f : G → H` between additive commutative groups satisfies the **quadratic functional
equation** if `f (x + y) + f (x - y) = 2 • f x + 2 • f y` for all `x, y : G`. -/
@[expose]
def IsQuadraticFunctional {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G → H) : Prop :=
  ∀ x y : G, f (x + y) + f (x - y) = 2 • f x + 2 • f y

/-- Definitional equality for `IsQuadraticFunctional`. -/
theorem isQuadraticFunctional_def {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G → H) :
    IsQuadraticFunctional f = ∀ x y : G, f (x + y) + f (x - y) = 2 • f x + 2 • f y :=
  rfl

/-- Characterization of `IsQuadraticFunctional`. -/
theorem isQuadraticFunctional_iff {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G → H) :
    IsQuadraticFunctional f ↔ ∀ x y : G, f (x + y) + f (x - y) = 2 • f x + 2 • f y :=
  Iff.rfl

namespace IsQuadraticFunctional

section GroupAndRationalProperties

variable {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]

/-- If `2` is cancellative in `H` (for example in a `ℚ`-vector space), every quadratic map
`f : G → H` satisfies `f 0 = 0`. -/
theorem map_zero {f : G → H} (hf : IsQuadraticFunctional f)
    (h2 : ∀ y : H, 2 • y = 0 → y = 0) : f 0 = 0 := by
  have h0 := hf 0 0
  simp only [add_zero, sub_self, two_nsmul] at h0
  have heq : (f 0 + f 0) + (f 0 + f 0) = (f 0 + f 0) + 0 := by
    rw [add_zero]
    exact h0.symm
  apply h2
  rw [two_nsmul]
  exact add_left_cancel heq

/-- Every quadratic map `f : G → H` with `f 0 = 0` is even: `f (-x) = f x`. -/
theorem even {f : G → H} (hf : IsQuadraticFunctional f) (hf0 : f 0 = 0) (x : G) :
    f (-x) = f x := by
  have h := hf 0 x
  simp only [zero_add, zero_sub, hf0, nsmul_zero] at h
  rw [two_nsmul] at h
  exact add_left_cancel h

/-- Every quadratic map `f : G → H` with `f 0 = 0` satisfies `f (2 • x) = 4 • f x`. -/
theorem map_two_nsmul {f : G → H} (hf : IsQuadraticFunctional f) (hf0 : f 0 = 0) (x : G) :
    f (2 • x) = 4 • f x := by
  have h := hf x x
  rw [← two_nsmul, sub_self, hf0, add_zero, ← add_nsmul] at h
  exact h

/-- Every quadratic map `f : G → H` with `f 0 = 0` satisfies `f (n • x) = n ^ 2 • f x` for all
`n : ℕ`. -/
theorem map_nsmul {f : G → H} (hf : IsQuadraticFunctional f) (hf0 : f 0 = 0) (n : ℕ) (x : G) :
    f (n • x) = (n ^ 2) • f x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [hf0]
    · simp
    · have hstep := hf ((m + 1) • x) x
      have hplus : (m + 1) • x + x = (m + 2) • x := (succ_nsmul x (m + 1)).symm
      have hminus : (m + 1) • x - x = m • x := by
        rw [succ_nsmul, add_sub_cancel_right]
      rw [hplus, hminus, ih (m + 1) (by omega), ih m (by omega)] at hstep
      have hrel : f ((m + 2) • x) + (m ^ 2) • f x =
          (2 * (m + 1) ^ 2) • f x + 2 • f x := by
        rw [mul_nsmul']
        exact hstep
      have hcoeff : (m + 2) ^ 2 + m ^ 2 = 2 * (m + 1) ^ 2 + 2 := by ring
      apply add_right_cancel (b := (m ^ 2) • f x)
      rw [hrel, ← add_nsmul, ← hcoeff, add_nsmul]

/-- Every quadratic map `f : G → H` with `f 0 = 0` satisfies `f (k • x) = k ^ 2 • f x` for all
`k : ℤ`. -/
theorem map_zsmul {f : G → H} (hf : IsQuadraticFunctional f) (hf0 : f 0 = 0) (k : ℤ) (x : G) :
    f (k • x) = (k ^ 2) • f x := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, hf.map_nsmul hf0 n x, ← Int.natCast_pow,
      natCast_zsmul]
  | negSucc n =>
    rw [negSucc_zsmul, hf.even hf0, hf.map_nsmul hf0 (n + 1) x]
    have hsq : Int.negSucc n ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) := by
      have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [this, neg_sq, Int.natCast_pow]
    rw [hsq, natCast_zsmul]

end GroupAndRationalProperties

section VectorSpaceOperations

variable {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]

/-- The zero map is quadratic. -/
theorem zero : IsQuadraticFunctional (0 : G → H) := by
  intro _ _
  simp

/-- The pointwise sum of two quadratic maps is quadratic. -/
theorem add {f g : G → H} (hf : IsQuadraticFunctional f) (hg : IsQuadraticFunctional g) :
    IsQuadraticFunctional (f + g) := by
  intro x y
  calc (f + g) (x + y) + (f + g) (x - y)
      = (f (x + y) + f (x - y)) + (g (x + y) + g (x - y)) := by
          simp only [Pi.add_apply]; abel
    _ = (2 • f x + 2 • f y) + (2 • g x + 2 • g y) := by rw [hf x y, hg x y]
    _ = 2 • (f + g) x + 2 • (f + g) y := by
          simp only [Pi.add_apply, nsmul_add]; abel

/-- The pointwise negation of a quadratic map is quadratic. -/
theorem neg {f : G → H} (hf : IsQuadraticFunctional f) :
    IsQuadraticFunctional (-f) := by
  intro x y
  calc (-f) (x + y) + (-f) (x - y)
      = -(f (x + y) + f (x - y)) := by simp only [Pi.neg_apply]; abel
    _ = -(2 • f x + 2 • f y) := by rw [hf x y]
    _ = 2 • (-f) x + 2 • (-f) y := by
          simp only [Pi.neg_apply]; abel

/-- The pointwise difference of two quadratic maps is quadratic. -/
theorem sub {f g : G → H} (hf : IsQuadraticFunctional f) (hg : IsQuadraticFunctional g) :
    IsQuadraticFunctional (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Scalar multiples of a quadratic map are quadratic. -/
theorem smul {R : Type*} [Ring R] [Module R H] (c : R) {f : G → H}
    (hf : IsQuadraticFunctional f) : IsQuadraticFunctional (c • f) := by
  intro x y
  calc (c • f) (x + y) + (c • f) (x - y)
      = c • (f (x + y) + f (x - y)) := by simp only [Pi.smul_apply, smul_add]
    _ = c • (2 • f x + 2 • f y) := by rw [hf x y]
    _ = 2 • (c • f) x + 2 • (c • f) y := by
          simp only [Pi.smul_apply, smul_add, smul_comm c (2 : ℕ)]

end VectorSpaceOperations

section RationalHomogeneity

/-- In a `ℚ`-vector space, every quadratic map satisfies `f 0 = 0`. -/
theorem map_zero_of_module_rat {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] [Module ℚ H]
    {f : G → H} (hf : IsQuadraticFunctional f) : f 0 = 0 :=
  hf.map_zero fun y hy ↦ by
    have hy' : (2 : ℚ) • y = 0 := by simpa only [two_smul, two_nsmul] using hy
    exact (smul_eq_zero.mp hy').resolve_left (by norm_num)

variable {G : Type u} {H : Type v} [AddCommGroup G] [Module ℚ G] [AddCommGroup H] [Module ℚ H]

/-- Every quadratic map between `ℚ`-vector spaces is `ℚ`-quadratic homogeneous:
`f (q • x) = (q ^ 2) • f x`. -/
theorem map_rat_smul {f : G → H} (hf : IsQuadraticFunctional f) (q : ℚ) (x : G) :
    f (q • x) = (q ^ 2) • f x := by
  have hf0 : f 0 = 0 := hf.map_zero_of_module_rat
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℚ) ^ 2) • f (q • x) = f ((q.den : ℕ) • (q • x)) := by
    rw [hf.map_nsmul hf0, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow]
  have h2 : (q.den : ℕ) • (q • x) = q.num • x := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
  rw [h2, hf.map_zsmul hf0, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow] at h1
  have hnum : (q.num : ℚ) = (q.den : ℚ) * q := by
    rw [mul_comm, ← Rat.mul_den_eq_num]
  apply smul_right_injective H (pow_ne_zero 2 hden)
  calc ((q.den : ℚ) ^ 2) • f (q • x)
      = ((q.num : ℚ) ^ 2) • f x := h1
    _ = (((q.den : ℚ) ^ 2) * q ^ 2) • f x := by
        congr 1
        rw [hnum]
        ring
    _ = ((q.den : ℚ) ^ 2) • (q ^ 2 • f x) := mul_smul _ _ _

/-- Dyadic halving law `4 • f ((2 : ℚ)⁻¹ • x) = f x` for quadratic maps between `ℚ`-vector
spaces. -/
theorem map_div_two {f : G → H} (hf : IsQuadraticFunctional f) (x : G) :
    (4 : ℚ) • f ((2 : ℚ)⁻¹ • x) = f x := by
  rw [hf.map_rat_smul, smul_smul]
  norm_num

/-- Triadic trisection law `9 • f ((3 : ℚ)⁻¹ • x) = f x` for quadratic maps between `ℚ`-vector
spaces. -/
theorem map_div_three {f : G → H} (hf : IsQuadraticFunctional f) (x : G) :
    (9 : ℚ) • f ((3 : ℚ)⁻¹ • x) = f x := by
  rw [hf.map_rat_smul, smul_smul]
  norm_num

end RationalHomogeneity

end IsQuadraticFunctional

section Witnesses

/-- On any real inner product space `E`, the squared norm `x ↦ ‖x‖ ^ 2` satisfies the quadratic
functional equation (the parallelogram law). -/
theorem isQuadraticFunctional_norm_sq {E : Type u} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsQuadraticFunctional (fun x : E ↦ ‖x‖ ^ 2) := by
  intro x y
  have hp := parallelogram_law_with_norm ℝ x y
  simp only [two_nsmul]
  linarith

/-- On `ℂ`, the complex-valued squared modulus `z ↦ (‖z‖ ^ 2 : ℂ)` satisfies the quadratic
functional equation. -/
theorem isQuadraticFunctional_complex_normSq_ofReal :
    IsQuadraticFunctional (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  intro x y
  have hp := parallelogram_law_with_norm ℝ x y
  have hpc : (((‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 : ℝ)) : ℂ) =
      (((2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) : ℝ)) : ℂ) := congrArg Complex.ofReal hp
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, two_nsmul] at hpc ⊢
  linear_combination hpc

/-- The identity function `id : ℝ → ℝ` does not satisfy the quadratic functional equation
(`2 + 0 ≠ 2 * 1 + 2 * 1`). -/
theorem not_isQuadraticFunctional_id_real : ¬ IsQuadraticFunctional (id : ℝ → ℝ) := by
  intro h
  have h1 : (1 : ℝ) + 1 + ((1 : ℝ) - 1) = 2 • (1 : ℝ) + 2 • (1 : ℝ) := h 1 1
  simp only [nsmul_eq_mul] at h1
  norm_num at h1

end Witnesses
