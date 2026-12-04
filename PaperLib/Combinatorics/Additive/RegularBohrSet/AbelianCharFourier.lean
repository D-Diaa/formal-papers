module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Finite Abelian Fourier Analysis, Parseval Spectrum, and Subgroup Poisson Summation

This module develops expectation-normalized Fourier analysis on finite abelian groups `G`
using complex additive characters `AddChar G ℂ`, providing the analytic foundation for
regular Bohr sets and Bourgain-style density-increment arguments.

## Main declarations

* `expectMean`, `fourierCoeff`, `expectInner`, `expectConv`: expectation-normalized mean,
  Fourier transform, Hermitian inner product, and convolution on `G → ℂ`.
* `expectInner_addChar`, `sum_addChar_mul_conj`: primal and dual character orthogonality.
* `fourier_inversion`, `plancherel_expectInner`, `parseval_l2`: Fourier inversion formula,
  Plancherel identity, and Parseval $L^2$ energy identity.
* `fourierCoeff_expectConv`, `expectConv_comm`, `expectConv_assoc`, `parseval_expectConv`:
  convolution-multiplication theorem, algebraic laws, and Parseval convolution energy.
* `setIndicatorC`, `setDensity`, `balancedIndicator`, `largeSpectrum`: subset indicators,
  normalized density, balanced mean-zero indicators, Parseval variance, and the
  Chang-Parseval large-spectrum cardinality bound.
* `subgroupAnnihilator`, `sum_addChar_subgroup`, `card_mul_card_subgroupAnnihilator`,
  `coset_poisson_summation`: subgroup annihilators in `AddChar G ℂ`, character sum dichotomy,
  exact index duality, and finite coset Poisson summation.
* Concrete evaluations and Parseval spectrum sharpness examples on `ZMod 3`, `ZMod 5`, and
  `Fin 2 → ZMod 3`.

## Source correspondence

* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge University Press, Chapter 4
  (Sections 4.1-4.3, Lemma 4.8).
* J. Bourgain (1999), "On triples in arithmetic progression", *Geom. Funct. Anal.* 9, 968-984.
-/

@[expose] public section

namespace RegularBohrSet.AbelianCharFourier

open scoped BigOperators ComplexConjugate

/-!
### Section 1. Expectation Normalization and the Finite Abelian Fourier Transform
-/

/-- Expectation-normalized mean `|G|⁻¹ * ∑ x, f x` of a complex-valued function on a finite
ambient type `G`. -/
noncomputable def expectMean {G : Type*} [Fintype G] (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x

/-- Expectation-normalized Fourier coefficient `|G|⁻¹ * ∑ x, f x * conj (ψ x)` of `f : G → ℂ`
at an additive character `ψ : AddChar G ℂ`. -/
noncomputable def fourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * starRingEnd ℂ (ψ x)

/-- Expectation-normalized Hermitian inner product `|G|⁻¹ * ∑ x, conj (f x) * g x` on `G → ℂ`,
conjugate-linear in the first argument and linear in the second argument. -/
noncomputable def expectInner {G : Type*} [Fintype G] (f g : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, starRingEnd ℂ (f x) * g x

/-- Expectation-normalized convolution `(f ∗ g)(x) = |G|⁻¹ * ∑ y, f y * g (x - y)` on a finite
abelian group `G`. -/
noncomputable def expectConv {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * g (x - y)

/-- The expectation mean of the identically zero function vanishes. -/
@[scoped simp]
theorem expectMean_zero (G : Type*) [Fintype G] :
    expectMean (0 : G → ℂ) = 0 := by
  unfold expectMean
  simp

/-- Additivity of the expectation mean `expectMean`. -/
theorem expectMean_add {G : Type*} [Fintype G] (f g : G → ℂ) :
    expectMean (f + g) = expectMean f + expectMean g := by
  unfold expectMean
  simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `expectMean`. -/
theorem expectMean_sub {G : Type*} [Fintype G] (f g : G → ℂ) :
    expectMean (f - g) = expectMean f - expectMean g := by
  unfold expectMean
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Complex scalar homogeneity of `expectMean`. -/
theorem expectMean_smul {G : Type*} [Fintype G] (c : ℂ) (f : G → ℂ) :
    expectMean (c • f) = c * expectMean f := by
  unfold expectMean
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- On a nonempty finite type, the expectation mean of a constant function equals that
constant. -/
@[scoped simp]
theorem expectMean_const (G : Type*) [Fintype G] [Nonempty G] (c : ℂ) :
    expectMean (fun _ : G ↦ c) = c := by
  unfold expectMean
  have hcard : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Representation of `fourierCoeff f ψ` as the expectation inner product `expectInner ψ f`. -/
theorem fourierCoeff_eq_expectInner {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff f ψ = expectInner (fun x ↦ (ψ x : ℂ)) f := by
  unfold fourierCoeff expectInner
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _hx
  ring

/-- The Fourier transform of the zero function vanishes identically. -/
@[scoped simp]
theorem fourierCoeff_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ : AddChar G ℂ) :
    fourierCoeff (0 : G → ℂ) ψ = 0 := by
  unfold fourierCoeff
  simp

/-- Additivity of the Fourier transform in the function argument. -/
theorem fourierCoeff_add {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (f + g) ψ = fourierCoeff f ψ + fourierCoeff g ψ := by
  unfold fourierCoeff
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of the Fourier transform. -/
theorem fourierCoeff_sub {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (f - g) ψ = fourierCoeff f ψ - fourierCoeff g ψ := by
  unfold fourierCoeff
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of the Fourier transform. -/
theorem fourierCoeff_smul {G : Type*} [AddCommGroup G] [Fintype G]
    (c : ℂ) (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (c • f) ψ = c * fourierCoeff f ψ := by
  unfold fourierCoeff
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Evaluation of the Fourier transform at the trivial character `ψ = 0` yields
`expectMean f`. -/
@[scoped simp]
theorem fourierCoeff_apply_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) :
    fourierCoeff f 0 = expectMean f := by
  unfold fourierCoeff expectMean
  simp

/-- Fourier transform of a constant function: `c` at `ψ = 0` and `0` at every nontrivial `ψ`. -/
theorem fourierCoeff_const {G : Type*} [AddCommGroup G] [Fintype G]
    (c : ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (fun _ : G ↦ c) ψ = if ψ = 0 then c else 0 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold fourierCoeff
  have hterm : ∀ x : G, c * starRingEnd ℂ (ψ x) = c * (-ψ) x := by
    intro x
    rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]
  simp_rw [hterm, ← Finset.mul_sum, AddChar.sum_eq_ite (-ψ), neg_eq_zero]
  split_ifs with hψ
  · rw [← mul_assoc, mul_comm (Fintype.card G : ℂ)⁻¹ c, mul_assoc]
    rw [inv_mul_cancel₀ hcard, mul_one]
  · simp

/-- Orthonormality of complex additive characters with respect to `expectInner`. -/
theorem expectInner_addChar {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ₁ ψ₂ : AddChar G ℂ) :
    expectInner (fun x ↦ (ψ₁ x : ℂ)) (fun x ↦ (ψ₂ x : ℂ)) =
      if ψ₁ = ψ₂ then 1 else 0 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold expectInner
  have hprod : ∀ x : G, starRingEnd ℂ (ψ₁ x) * ψ₂ x = (ψ₂ - ψ₁) x := by
    intro x
    rw [AddChar.sub_apply, AddChar.map_neg_eq_conj, mul_comm]
  simp_rw [hprod, AddChar.sum_eq_ite (ψ₂ - ψ₁), sub_eq_zero, eq_comm (a := ψ₂) (b := ψ₁)]
  split_ifs with h₁₂
  · exact inv_mul_cancel₀ hcard
  · exact mul_zero _

/-- Fourier coefficient of an additive character `ψ₁` at `ψ₂`: Kronecker delta `δ_{ψ₁, ψ₂}`. -/
theorem fourierCoeff_addChar {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ₁ ψ₂ : AddChar G ℂ) :
    fourierCoeff (fun x ↦ (ψ₁ x : ℂ)) ψ₂ = if ψ₁ = ψ₂ then 1 else 0 := by
  simp only [fourierCoeff_eq_expectInner, expectInner_addChar, eq_comm]

/-- Dual character orthogonality summing over all characters `ψ : AddChar G ℂ`. -/
theorem sum_addChar_mul_conj {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x y : G) :
    ∑ ψ : AddChar G ℂ, ψ x * starRingEnd ℂ (ψ y) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
  have hterm : ∀ ψ : AddChar G ℂ, ψ x * starRingEnd ℂ (ψ y) = ψ (x - y) := by
    intro ψ
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp_rw [hterm, AddChar.sum_apply_eq_ite (x - y), sub_eq_zero]

/-- Translation by `-a` modulates Fourier coefficients by `conj (ψ a)`. -/
theorem fourierCoeff_sub_right {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (a : G) (ψ : AddChar G ℂ) :
    fourierCoeff (fun x ↦ f (x - a)) ψ = starRingEnd ℂ (ψ a) * fourierCoeff f ψ := by
  unfold fourierCoeff
  have hsum :
      (∑ x : G, f (x - a) * starRingEnd ℂ (ψ x)) =
        ∑ y : G, f y * starRingEnd ℂ (ψ (y + a)) := by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ ?_
    intro x
    simp [Equiv.subRight_apply]
  rw [hsum]
  have hterm :
      ∀ y : G,
        f y * starRingEnd ℂ (ψ (y + a)) =
          starRingEnd ℂ (ψ a) * (f y * starRingEnd ℂ (ψ y)) := by
    intro y
    rw [AddChar.map_add_eq_mul, map_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Combined reflection and complex conjugation `x ↦ conj (f (-x))` conjugates Fourier
coefficients pointwise. -/
theorem fourierCoeff_conj_neg {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (fun x ↦ starRingEnd ℂ (f (-x))) ψ =
      starRingEnd ℂ (fourierCoeff f ψ) := by
  unfold fourierCoeff
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg G) _ _ ?_
  intro x
  simp only [Equiv.neg_apply, map_mul, starRingEnd_self_apply, AddChar.map_neg_eq_conj]

/-- Uniform $L^\infty$-$L^1$ bound on Fourier coefficients:
`‖fourierCoeff f ψ‖ ≤ |G|⁻¹ * ∑ x, ‖f x‖`. -/
theorem norm_fourierCoeff_le {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (ψ : AddChar G ℂ) :
    ‖fourierCoeff f ψ‖ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ := by
  unfold fourierCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le Finset.univ _).trans ?_
  refine le_of_eq ?_
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [norm_mul, RCLike.norm_conj, ψ.norm_apply, mul_one]

/-!
### Section 2. Fourier Inversion, Plancherel, Parseval, and Convolution
-/

/-- Hermitian conjugate-symmetry of `expectInner`. -/
theorem expectInner_conj_symm {G : Type*} [Fintype G] (f g : G → ℂ) :
    starRingEnd ℂ (expectInner f g) = expectInner g f := by
  unfold expectInner
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [map_mul, starRingEnd_self_apply, mul_comm]

/-- Self inner product `expectInner f f` equals the cast of the normalized $L^2$ norm squared. -/
theorem expectInner_self_eq_ofReal {G : Type*} [Fintype G] (f : G → ℂ) :
    expectInner f f = (((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  unfold expectInner
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [Complex.ofReal_pow]
  exact RCLike.conj_mul (f x)

/-- **Fourier Inversion Theorem** on a finite abelian group `G`: every function `f : G → ℂ`
is reconstructed pointwise from its character expansion `∑ ψ, fourierCoeff f ψ * ψ x`. -/
theorem fourier_inversion {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (x : G) :
    ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x = f x := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold fourierCoeff
  have hswap :
      (∑ ψ : AddChar G ℂ,
          ((Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * starRingEnd ℂ (ψ y)) * ψ x) =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ y : G, f y * ∑ ψ : AddChar G ℂ, ψ x * starRingEnd ℂ (ψ y) := by
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _hy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ψ _hψ
    ring
  rw [hswap]
  simp_rw [sum_addChar_mul_conj x]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, mul_comm (Fintype.card G : ℂ)⁻¹ (f x), mul_assoc]
  rw [inv_mul_cancel₀ hcard, mul_one]

/-- Injectivity of the Fourier transform `fourierCoeff` on `G → ℂ`. -/
theorem fourierCoeff_injective (G : Type*) [AddCommGroup G] [Fintype G] :
    Function.Injective (fourierCoeff (G := G)) := by
  intro f g hfg
  funext x
  rw [← fourier_inversion f x, ← fourier_inversion g x, hfg]

/-- **Plancherel Identity** for expectation-normalized inner products on a finite abelian group:
`expectInner f g = ∑ ψ, conj (fourierCoeff f ψ) * fourierCoeff g ψ`. -/
theorem plancherel_expectInner {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) :
    expectInner f g =
      ∑ ψ : AddChar G ℂ, starRingEnd ℂ (fourierCoeff f ψ) * fourierCoeff g ψ := by
  have hstep :
      expectInner f g =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ x : G, starRingEnd ℂ (f x) * ∑ ψ : AddChar G ℂ, fourierCoeff g ψ * ψ x := by
    unfold expectInner
    congr 1
    refine Finset.sum_congr rfl ?_
    intro x _hx
    rw [fourier_inversion g x]
  rw [hstep]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro ψ _hψ
  have hconj :
      starRingEnd ℂ (fourierCoeff f ψ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ x : G, starRingEnd ℂ (f x) * ψ x := by
    unfold fourierCoeff
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro x _hx
    rw [map_mul, starRingEnd_self_apply]
  rw [hconj]
  have hpull :
      ∀ x : G,
        (Fintype.card G : ℂ)⁻¹ * (starRingEnd ℂ (f x) * (fourierCoeff g ψ * ψ x)) =
          ((Fintype.card G : ℂ)⁻¹ * (starRingEnd ℂ (f x) * ψ x)) * fourierCoeff g ψ := by
    intro x
    ring
  simp_rw [hpull, ← Finset.sum_mul, ← Finset.mul_sum]

/-- **Parseval $L^2$ Identity** on a finite abelian group `G`:
`|G|⁻¹ * ∑ x, ‖f x‖ ^ 2 = ∑ ψ, ‖fourierCoeff f ψ‖ ^ 2`. -/
theorem parseval_l2 {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2 =
      ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← expectInner_self_eq_ofReal f, plancherel_expectInner f f, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro ψ _hψ
  rw [Complex.ofReal_pow]
  exact RCLike.conj_mul (fourierCoeff f ψ)

/-- **Convolution-Multiplication Theorem**: expectation-normalized convolution in physical
space corresponds to pointwise multiplication of Fourier coefficients. -/
theorem fourierCoeff_expectConv {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (expectConv f g) ψ = fourierCoeff f ψ * fourierCoeff g ψ := by
  have hswap :
      fourierCoeff (expectConv f g) ψ =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ y : G, f y * fourierCoeff (fun x ↦ g (x - y)) ψ := by
    unfold fourierCoeff expectConv
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _hy
    refine Finset.sum_congr rfl ?_
    intro x _hx
    ring
  rw [hswap]
  have hmod :
      (∑ y : G, f y * fourierCoeff (fun x ↦ g (x - y)) ψ) =
        (∑ y : G, f y * starRingEnd ℂ (ψ y)) * fourierCoeff g ψ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro y _hy
    rw [fourierCoeff_sub_right]
    ring
  rw [hmod]
  unfold fourierCoeff
  ring

/-- Commutativity of expectation-normalized convolution `expectConv`. -/
theorem expectConv_comm {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) :
    expectConv f g = expectConv g f := by
  apply fourierCoeff_injective G
  funext ψ
  rw [fourierCoeff_expectConv, fourierCoeff_expectConv, mul_comm]

/-- Associativity of expectation-normalized convolution `expectConv`. -/
theorem expectConv_assoc {G : Type*} [AddCommGroup G] [Fintype G]
    (f g h : G → ℂ) :
    expectConv (expectConv f g) h = expectConv f (expectConv g h) := by
  apply fourierCoeff_injective G
  funext ψ
  simp only [fourierCoeff_expectConv, mul_assoc]

/-- **Parseval Convolution Energy Identity**:
`|G|⁻¹ * ∑ x, ‖(f ∗ g)(x)‖ ^ 2 = ∑ ψ, ‖fourierCoeff f ψ‖ ^ 2 * ‖fourierCoeff g ψ‖ ^ 2`. -/
theorem parseval_expectConv {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖expectConv f g x‖ ^ 2 =
      ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 * ‖fourierCoeff g ψ‖ ^ 2 := by
  rw [parseval_l2 (expectConv f g)]
  refine Finset.sum_congr rfl ?_
  intro ψ _hψ
  rw [fourierCoeff_expectConv, norm_mul, mul_pow]

/-!
### Section 3. Set Indicators, Balanced Indicators, and the Chang-Parseval Large Spectrum
-/

/-- Complex-valued indicator function `1_A : G → ℂ` of a finite subset `A : Finset G`. -/
def setIndicatorC {G : Type*} [DecidableEq G] (A : Finset G) (x : G) : ℂ :=
  if x ∈ A then 1 else 0

/-- Normalized density `|A| / |G|` of a finite subset `A : Finset G` in a finite ambient
type `G`. -/
noncomputable def setDensity {G : Type*} [Fintype G] (A : Finset G) : ℝ :=
  (A.card : ℝ) / (Fintype.card G : ℝ)

/-- Mean-zero balanced indicator `f_A(x) = 1_A(x) - α` of `A : Finset G`, where
`α = setDensity A = |A| / |G|`. -/
noncomputable def balancedIndicator {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) : ℂ :=
  setIndicatorC A x - (setDensity A : ℂ)

/-- Nonnegativity of `setDensity A`. -/
theorem setDensity_nonneg {G : Type*} [Fintype G] (A : Finset G) :
    0 ≤ setDensity A := by
  unfold setDensity
  positivity

/-- Upper bound `setDensity A ≤ 1` for every finite subset `A : Finset G`. -/
theorem setDensity_le_one {G : Type*} [Fintype G] (A : Finset G) :
    setDensity A ≤ 1 := by
  unfold setDensity
  have hle : (A.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_le_univ A
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

/-- Sum of `setIndicatorC A` over `G` equals `(A.card : ℂ)`. -/
theorem sum_setIndicatorC {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) :
    ∑ x : G, setIndicatorC A x = (A.card : ℂ) := by
  unfold setIndicatorC
  simp

/-- Sum of squared norms of `setIndicatorC A` over `G` equals `(A.card : ℝ)`. -/
theorem sum_norm_setIndicatorC_sq {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) :
    ∑ x : G, ‖setIndicatorC A x‖ ^ 2 = (A.card : ℝ) := by
  have hterm :
      ∀ x : G, ‖setIndicatorC A x‖ ^ 2 = if x ∈ A then (1 : ℝ) else 0 := by
    intro x
    unfold setIndicatorC
    split_ifs
    · simp
    · simp
  simp_rw [hterm]
  simp

/-- Expectation mean of `setIndicatorC A` equals `(setDensity A : ℂ)`. -/
theorem expectMean_setIndicatorC {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) :
    expectMean (setIndicatorC A) = (setDensity A : ℂ) := by
  unfold expectMean setDensity
  rw [sum_setIndicatorC, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [Complex.ofReal_natCast, div_eq_inv_mul]

/-- Zero-frequency Fourier coefficient of `setIndicatorC A` equals `(setDensity A : ℂ)`. -/
@[scoped simp]
theorem fourierCoeff_setIndicatorC_zero
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    fourierCoeff (setIndicatorC A) 0 = (setDensity A : ℂ) := by
  rw [fourierCoeff_apply_zero, expectMean_setIndicatorC]

/-- Explicit subset-sum formula for `fourierCoeff (setIndicatorC A) ψ`. -/
theorem fourierCoeff_setIndicatorC_apply
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    fourierCoeff (setIndicatorC A) ψ =
      (Fintype.card G : ℂ)⁻¹ * ∑ x ∈ A, starRingEnd ℂ (ψ x) := by
  unfold fourierCoeff setIndicatorC
  congr 1
  simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- On a nonempty finite type, the balanced indicator `balancedIndicator A` has mean zero. -/
theorem expectMean_balancedIndicator
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (A : Finset G) :
    expectMean (balancedIndicator A) = 0 := by
  have hsub :
      balancedIndicator A = setIndicatorC A - fun _ : G ↦ (setDensity A : ℂ) := rfl
  rw [hsub, expectMean_sub, expectMean_setIndicatorC, expectMean_const, sub_self]

/-- Zero-frequency Fourier coefficient of `balancedIndicator A` vanishes. -/
@[scoped simp]
theorem fourierCoeff_balancedIndicator_zero
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    fourierCoeff (balancedIndicator A) 0 = 0 := by
  rw [fourierCoeff_apply_zero, expectMean_balancedIndicator]

/-- At every nontrivial character `ψ ≠ 0`, `balancedIndicator A` and `setIndicatorC A` share
identical Fourier coefficients. -/
theorem fourierCoeff_balancedIndicator_of_ne_zero
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    fourierCoeff (balancedIndicator A) ψ = fourierCoeff (setIndicatorC A) ψ := by
  have hsub :
      balancedIndicator A = setIndicatorC A - fun _ : G ↦ (setDensity A : ℂ) := rfl
  rw [hsub, fourierCoeff_sub, fourierCoeff_const, ite_eq_right hψ, sub_zero]

/-- Exact Parseval $L^2$ identity for `setIndicatorC A`:
`∑ ψ, ‖fourierCoeff (setIndicatorC A) ψ‖ ^ 2 = setDensity A`. -/
theorem parseval_setIndicatorC {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖fourierCoeff (setIndicatorC A) ψ‖ ^ 2 = setDensity A := by
  rw [← parseval_l2 (setIndicatorC A), sum_norm_setIndicatorC_sq]
  unfold setDensity
  rw [div_eq_inv_mul]

/-- Exact Parseval variance identity for `balancedIndicator A`:
`∑ ψ, ‖fourierCoeff (balancedIndicator A) ψ‖ ^ 2 = setDensity A * (1 - setDensity A)`. -/
theorem parseval_balancedIndicator
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖fourierCoeff (balancedIndicator A) ψ‖ ^ 2 =
      setDensity A * (1 - setDensity A) := by
  have hbal :
      ∑ ψ : AddChar G ℂ, ‖fourierCoeff (balancedIndicator A) ψ‖ ^ 2 =
        ∑ ψ ∈ Finset.univ.erase 0, ‖fourierCoeff (setIndicatorC A) ψ‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AddChar G ℂ))]
    rw [fourierCoeff_balancedIndicator_zero, norm_zero, sq, mul_zero, zero_add]
    refine Finset.sum_congr rfl ?_
    intro ψ hψ
    rw [fourierCoeff_balancedIndicator_of_ne_zero A (Finset.ne_of_mem_erase hψ)]
  have hind :
      setDensity A =
        setDensity A ^ 2 +
          ∑ ψ ∈ Finset.univ.erase 0, ‖fourierCoeff (setIndicatorC A) ψ‖ ^ 2 := by
    conv_lhs =>
      rw [← parseval_setIndicatorC A]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AddChar G ℂ))]
    congr 1
    rw [fourierCoeff_setIndicatorC_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hbal]
  linarith [hind]

/-- The `η`-large Fourier spectrum `{ψ : AddChar G ℂ | η ≤ ‖fourierCoeff f ψ‖}` of `f : G → ℂ`. -/
noncomputable def largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (η : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun ψ ↦ η ≤ ‖fourierCoeff f ψ‖)

/-- Membership characterization for `largeSpectrum f η`. -/
@[scoped simp]
theorem mem_largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℂ} {η : ℝ} {ψ : AddChar G ℂ} :
    ψ ∈ largeSpectrum f η ↔ η ≤ ‖fourierCoeff f ψ‖ := by
  unfold largeSpectrum
  simp

/-- Antitonicity of `largeSpectrum f η` in the threshold parameter `η`. -/
theorem largeSpectrum_anti {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    largeSpectrum f η₂ ⊆ largeSpectrum f η₁ := by
  intro ψ hψ
  rw [mem_largeSpectrum] at hψ ⊢
  exact hη.trans hψ

/-- Antitonicity of `(largeSpectrum f η).card` in the threshold parameter `η`. -/
theorem card_largeSpectrum_anti {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    (largeSpectrum f η₂).card ≤ (largeSpectrum f η₁).card :=
  Finset.card_le_card (largeSpectrum_anti f hη)

/-- Characterization of when the trivial character `0` belongs to `largeSpectrum f η`. -/
theorem zero_mem_largeSpectrum_iff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (η : ℝ) :
    (0 : AddChar G ℂ) ∈ largeSpectrum f η ↔ η ≤ ‖expectMean f‖ := by
  rw [mem_largeSpectrum, fourierCoeff_apply_zero]

/-- Containment of the trivial character `0` in `largeSpectrum f η` whenever
`η ≤ ‖expectMean f‖`. -/
theorem zero_mem_largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) {η : ℝ} (hη : η ≤ ‖expectMean f‖) :
    (0 : AddChar G ℂ) ∈ largeSpectrum f η :=
  (zero_mem_largeSpectrum_iff f η).mpr hη

/-- **Parseval Large-Spectrum Cardinality Bound** (Tao-Vu Lemma 4.36(i)): for `0 < η`,
`|(largeSpectrum f η)| * η ^ 2 ≤ |G|⁻¹ * ∑ x, ‖f x‖ ^ 2`. -/
theorem card_largeSpectrum_mul_sq_le {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) {η : ℝ} (hη : 0 < η) :
    ((largeSpectrum f η).card : ℝ) * η ^ 2 ≤
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2 := by
  have hlow :
      ((largeSpectrum f η).card : ℝ) * η ^ 2 ≤
        ∑ ψ ∈ largeSpectrum f η, ‖fourierCoeff f ψ‖ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro ψ hψ
    rw [mem_largeSpectrum] at hψ
    exact pow_le_pow_left₀ hη.le hψ 2
  have hsub :
      ∑ ψ ∈ largeSpectrum f η, ‖fourierCoeff f ψ‖ ^ 2 ≤
        ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun ψ ↦ sq_nonneg ‖fourierCoeff f ψ‖)
  rw [parseval_l2 f]
  exact hlow.trans hsub

/-- **Parseval Large-Spectrum Bound for Subset Indicators**: for `0 < η`,
`|(largeSpectrum (setIndicatorC A) η)| * η ^ 2 ≤ setDensity A`. -/
theorem card_largeSpectrum_setIndicatorC_mul_sq_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) {η : ℝ} (hη : 0 < η) :
    ((largeSpectrum (setIndicatorC A) η).card : ℝ) * η ^ 2 ≤ setDensity A := by
  refine (card_largeSpectrum_mul_sq_le (setIndicatorC A) hη).trans ?_
  rw [parseval_l2 (setIndicatorC A), parseval_setIndicatorC A]

/-- **Parseval Large-Spectrum Bound for Balanced Indicators**: for `0 < η`,
`|(largeSpectrum (balancedIndicator A) η)| * η ^ 2 ≤ setDensity A * (1 - setDensity A)`. -/
theorem card_largeSpectrum_balancedIndicator_mul_sq_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) {η : ℝ} (hη : 0 < η) :
    ((largeSpectrum (balancedIndicator A) η).card : ℝ) * η ^ 2 ≤
      setDensity A * (1 - setDensity A) := by
  refine (card_largeSpectrum_mul_sq_le (balancedIndicator A) hη).trans ?_
  rw [parseval_l2 (balancedIndicator A), parseval_balancedIndicator A]

/-!
### Section 4. Subgroup Annihilator, Index Duality, and Finite Coset Poisson Summation
-/

/-- The annihilator `H^⊥ = {ψ : AddChar G ℂ | ∀ x ∈ H, ψ x = 1}` of an additive subgroup
`H : AddSubgroup G` inside the dual character group `AddChar G ℂ`. -/
def subgroupAnnihilator {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) : AddSubgroup (AddChar G ℂ) where
  carrier := {ψ : AddChar G ℂ | ∀ x ∈ H, ψ x = 1}
  zero_mem' := by
    intro x _hx
    exact AddChar.zero_apply x
  add_mem' := by
    intro ψ₁ ψ₂ h₁ h₂ x hx
    rw [AddChar.add_apply, h₁ x hx, h₂ x hx, mul_one]
  neg_mem' := by
    intro ψ hψ x hx
    rw [AddChar.neg_apply]
    exact hψ (-x) (H.neg_mem hx)

/-- Scoped classical decidability of membership in `subgroupAnnihilator H`. -/
noncomputable scoped instance instDecidablePredMemSubgroupAnnihilator
    {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    DecidablePred (· ∈ subgroupAnnihilator H) :=
  Classical.decPred _

/-- Membership characterization for `subgroupAnnihilator H`. -/
@[scoped simp]
theorem mem_subgroupAnnihilator {G : Type*} [AddCommGroup G]
    {H : AddSubgroup G} {ψ : AddChar G ℂ} :
    ψ ∈ subgroupAnnihilator H ↔ ∀ x ∈ H, ψ x = 1 :=
  Iff.rfl

/-- Antitonicity of `subgroupAnnihilator` under subgroup inclusion. -/
theorem subgroupAnnihilator_antitone {G : Type*} [AddCommGroup G]
    {H₁ H₂ : AddSubgroup G} (hH : H₁ ≤ H₂) :
    subgroupAnnihilator H₂ ≤ subgroupAnnihilator H₁ := by
  intro ψ hψ x hx
  exact hψ x (hH hx)

/-- The annihilator of the trivial subgroup `⊥` is the entire character group `⊤`. -/
@[scoped simp]
theorem subgroupAnnihilator_bot (G : Type*) [AddCommGroup G] :
    subgroupAnnihilator (⊥ : AddSubgroup G) = ⊤ := by
  ext ψ
  simp only [mem_subgroupAnnihilator, AddSubgroup.mem_bot, AddSubgroup.mem_top, iff_true]
  intro x hx
  rw [hx, AddChar.map_zero_eq_one]

/-- The annihilator of the whole group `⊤` is the trivial character subgroup `⊥`. -/
@[scoped simp]
theorem subgroupAnnihilator_top (G : Type*) [AddCommGroup G] :
    subgroupAnnihilator (⊤ : AddSubgroup G) = ⊥ := by
  ext ψ
  simp only [mem_subgroupAnnihilator, AddSubgroup.mem_top, forall_true_left,
    AddSubgroup.mem_bot, AddChar.eq_zero_iff]

/-- **Character Sum Dichotomy over a Subgroup**: summing `ψ` over `H` yields `|H|` if
`ψ ∈ subgroupAnnihilator H` and `0` otherwise. -/
theorem sum_addChar_subgroup {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) [Fintype H] (ψ : AddChar G ℂ) :
    ∑ x : H, ψ (x : G) =
      if ψ ∈ subgroupAnnihilator H then (Fintype.card H : ℂ) else 0 := by
  let ψH : AddChar H ℂ := ψ.compAddMonoidHom H.subtype
  have hval : ∀ x : H, ψ (x : G) = ψH x := fun _ ↦ rfl
  have hzero : ψH = 0 ↔ ψ ∈ subgroupAnnihilator H := by
    rw [AddChar.eq_zero_iff, mem_subgroupAnnihilator]
    exact Subtype.forall
  simp_rw [hval]
  rw [AddChar.sum_eq_ite ψH]
  by_cases hψ : ψ ∈ subgroupAnnihilator H
  · have h₀ : ψH = 0 := hzero.mpr hψ
    rw [ite_eq_left h₀, ite_eq_left hψ]
  · have h₀ : ψH ≠ 0 := mt hzero.mp hψ
    rw [ite_eq_right h₀, ite_eq_right hψ]

/-- **Exact Subgroup-Annihilator Index Duality**:
`Fintype.card H * Fintype.card (subgroupAnnihilator H) = Fintype.card G`. -/
theorem card_mul_card_subgroupAnnihilator {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] :
    Fintype.card H * Fintype.card (subgroupAnnihilator H) = Fintype.card G := by
  classical
  have hway1 :
      (∑ ψ : AddChar G ℂ, ∑ x : H, ψ (x : G)) =
        (Fintype.card (subgroupAnnihilator H) : ℂ) * (Fintype.card H : ℂ) := by
    simp_rw [sum_addChar_subgroup H]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Fintype.card_subtype (· ∈ subgroupAnnihilator H)).symm
  have hway2 :
      (∑ ψ : AddChar G ℂ, ∑ x : H, ψ (x : G)) = (Fintype.card G : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite]
    have hzero : ∀ x : H, ((x : G) = 0) ↔ x = 0 := by
      intro x
      constructor
      · intro hx
        exact Subtype.ext hx
      · intro hx
        subst hx
        rfl
    simp_rw [hzero]
    simp
  have heqC :
      ((Fintype.card H * Fintype.card (subgroupAnnihilator H) : ℕ) : ℂ) =
        (Fintype.card G : ℂ) := by
    push_cast
    rw [mul_comm, ← hway1, hway2]
  exact Nat.cast_injective heqC

/-- Pre-annihilator of a character subgroup `K : AddSubgroup (AddChar G ℂ)` inside `G`. -/
private def doubleAnnihilator {G : Type*} [AddCommGroup G]
    (K : AddSubgroup (AddChar G ℂ)) : AddSubgroup G where
  carrier := {x : G | ∀ ψ ∈ K, ψ x = 1}
  zero_mem' := by
    intro ψ _hψ
    exact ψ.map_zero_eq_one
  add_mem' := by
    intro x y hx hy ψ hψ
    rw [ψ.map_add_eq_mul, hx ψ hψ, hy ψ hψ, mul_one]
  neg_mem' := by
    intro x hx ψ hψ
    rw [← AddChar.neg_apply]
    exact hx (-ψ) (K.neg_mem hψ)

private lemma card_doubleAnnihilator_mul {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup (AddChar G ℂ)) [Fintype K]
    [DecidablePred (· ∈ doubleAnnihilator K)] :
    Fintype.card (doubleAnnihilator K) * Fintype.card K = Fintype.card G := by
  classical
  have hdich :
      ∀ x : G,
        ∑ ψ : K, (ψ : AddChar G ℂ) x =
          if x ∈ doubleAnnihilator K then (Fintype.card K : ℂ) else 0 := by
    intro x
    let χx : AddChar K ℂ := (AddChar.doubleDualEmb x).compAddMonoidHom K.subtype
    have hval : ∀ ψ : K, (ψ : AddChar G ℂ) x = χx ψ := fun _ ↦ rfl
    have hzero : χx = 0 ↔ x ∈ doubleAnnihilator K := by
      rw [AddChar.eq_zero_iff]
      exact Subtype.forall
    simp_rw [hval]
    rw [AddChar.sum_eq_ite χx]
    by_cases hx : x ∈ doubleAnnihilator K
    · have h₀ : χx = 0 := hzero.mpr hx
      rw [ite_eq_left h₀, ite_eq_left hx]
    · have h₀ : χx ≠ 0 := mt hzero.mp hx
      rw [ite_eq_right h₀, ite_eq_right hx]
  have hway1 :
      (∑ x : G, ∑ ψ : K, (ψ : AddChar G ℂ) x) =
        (Fintype.card (doubleAnnihilator K) : ℂ) * (Fintype.card K : ℂ) := by
    simp_rw [hdich]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Fintype.card_subtype (· ∈ doubleAnnihilator K)).symm
  have hway2 :
      (∑ x : G, ∑ ψ : K, (ψ : AddChar G ℂ) x) = (Fintype.card G : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_eq_ite]
    have hzero : ∀ ψ : K, ((ψ : AddChar G ℂ) = 0) ↔ ψ = 0 := by
      intro ψ
      constructor
      · intro hψ
        exact Subtype.ext hψ
      · intro hψ
        subst hψ
        rfl
    simp_rw [hzero]
    simp
  have heqC :
      ((Fintype.card (doubleAnnihilator K) * Fintype.card K : ℕ) : ℂ) =
        (Fintype.card G : ℂ) := by
    push_cast
    rw [← hway1, hway2]
  exact Nat.cast_injective heqC

/-- **Pontryagin Subgroup Double-Annihilator Theorem**: an element `x : G` is killed by every
character in `subgroupAnnihilator H` if and only if `x ∈ H`. -/
theorem forall_mem_subgroupAnnihilator_apply_eq_one_iff
    {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (x : G) :
    (∀ ψ ∈ subgroupAnnihilator H, ψ x = 1) ↔ x ∈ H := by
  classical
  cases nonempty_fintype G
  change x ∈ doubleAnnihilator (subgroupAnnihilator H) ↔ x ∈ H
  have hle : H ≤ doubleAnnihilator (subgroupAnnihilator H) := by
    intro y hy ψ hψ
    exact hψ y hy
  have hcard1 :
      Fintype.card H * Fintype.card (subgroupAnnihilator H) = Fintype.card G :=
    card_mul_card_subgroupAnnihilator H
  have hcard2 :
      Fintype.card (doubleAnnihilator (subgroupAnnihilator H)) *
        Fintype.card (subgroupAnnihilator H) = Fintype.card G :=
    card_doubleAnnihilator_mul (subgroupAnnihilator H)
  have hpos : 0 < Fintype.card (subgroupAnnihilator H) := Fintype.card_pos
  have hcardEq :
      Fintype.card H = Fintype.card (doubleAnnihilator (subgroupAnnihilator H)) :=
    Nat.mul_right_cancel hpos (hcard1.trans hcard2.symm)
  have hfinSub :
      Finset.univ.filter (· ∈ H) ⊆
        Finset.univ.filter (· ∈ doubleAnnihilator (subgroupAnnihilator H)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hle hy
  have hfinCard :
      (Finset.univ.filter (· ∈ doubleAnnihilator (subgroupAnnihilator H))).card ≤
        (Finset.univ.filter (· ∈ H)).card := by
    rw [← Fintype.card_subtype (· ∈ doubleAnnihilator (subgroupAnnihilator H))]
    rw [← Fintype.card_subtype (· ∈ H)]
    exact hcardEq.symm.le
  have hfinEq := Finset.eq_of_subset_of_card_le hfinSub hfinCard
  have hmem := Finset.ext_iff.mp hfinEq x
  simpa using hmem.symm

/-- **Dual Character Sum Dichotomy over `subgroupAnnihilator H`**: summing `ψ x` over all
`ψ ∈ subgroupAnnihilator H` yields `|subgroupAnnihilator H|` if `x ∈ H` and `0` otherwise. -/
theorem sum_subgroupAnnihilator_apply
    {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) [DecidablePred (· ∈ H)] (x : G) :
    ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), ψ x =
      if x ∈ H then (Fintype.card (subgroupAnnihilator H) : ℂ) else 0 := by
  let χx : AddChar (subgroupAnnihilator H) ℂ :=
    (AddChar.doubleDualEmb x).compAddMonoidHom (subgroupAnnihilator H).subtype
  have hsub :
      ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), ψ x =
        ∑ ψ : subgroupAnnihilator H, χx ψ :=
    Finset.sum_subtype (Finset.univ.filter (· ∈ subgroupAnnihilator H))
      (fun ψ ↦ by simp) (fun ψ : AddChar G ℂ ↦ ψ x)
  rw [hsub, AddChar.sum_eq_ite χx]
  have hzero : χx = 0 ↔ x ∈ H := by
    rw [AddChar.eq_zero_iff, Subtype.forall]
    exact forall_mem_subgroupAnnihilator_apply_eq_one_iff H x
  by_cases hx : x ∈ H
  · have h₀ : χx = 0 := hzero.mpr hx
    rw [ite_eq_left h₀, ite_eq_left hx]
  · have h₀ : χx ≠ 0 := mt hzero.mp hx
    rw [ite_eq_right h₀, ite_eq_right hx]

/-- **Finite Coset Poisson Summation Formula** (Tao-Vu Lemma 4.8): for any finite abelian
group `G`, subgroup `H : AddSubgroup G`, function `f : G → ℂ`, and shift `x : G`, the coset
average `|H|⁻¹ * ∑ h : H, f (x + h)` equals `∑ ψ ∈ H^⊥, fourierCoeff f ψ * ψ x`. -/
theorem coset_poisson_summation
    {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [instFH : Fintype H] (f : G → ℂ) (x : G) :
    (Fintype.card H : ℂ)⁻¹ * ∑ h : H, f (x + (h : G)) =
      ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), fourierCoeff f ψ * ψ x := by
  have hcardIdx :
      (Fintype.card G : ℂ) =
        (@Fintype.card H instFH : ℂ) * (Fintype.card (subgroupAnnihilator H) : ℂ) := by
    exact_mod_cast (@card_mul_card_subgroupAnnihilator G _ _ H instFH).symm
  classical
  have hswap :
      (∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), fourierCoeff f ψ * ψ x) =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ z : G, f z *
            ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), ψ (x - z) := by
    unfold fourierCoeff
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro z _hz
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ψ _hψ
    rw [sub_eq_add_neg, ψ.map_add_eq_mul, AddChar.map_neg_eq_conj]
    ring
  rw [hswap]
  have hshift :
      (∑ z : G, f z *
          ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), ψ (x - z)) =
        ∑ u : G, f (x + u) *
          ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), ψ (-u) := by
    refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ ?_).symm
    intro u
    change f (x + u) * ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), ψ (-u) =
      f (x + u) * ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), ψ (x - (x + u))
    rw [sub_add_cancel_left]
  rw [hshift]
  simp_rw [sum_subgroupAnnihilator_apply H, H.neg_mem_iff]
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
  have hsumSub :
      (∑ u ∈ Finset.univ.filter (· ∈ H), f (x + u)) =
        ∑ h : H, f (x + (h : G)) :=
    @Finset.sum_subtype G ℂ _ (· ∈ H) instFH (Finset.univ.filter (· ∈ H))
      (fun u ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u)))
      (fun u : G ↦ f (x + u))
  rw [hsumSub]
  have hcardAnn : (Fintype.card (subgroupAnnihilator H) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcardIdx, mul_inv]
  calc
    (@Fintype.card H instFH : ℂ)⁻¹ *
        @Finset.sum H ℂ _ (@Finset.univ H instFH) (fun h : H ↦ f (x + (h : G)))
      = (@Fintype.card H instFH : ℂ)⁻¹ *
          (((Fintype.card (subgroupAnnihilator H) : ℂ)⁻¹ *
            (Fintype.card (subgroupAnnihilator H) : ℂ)) *
            @Finset.sum H ℂ _ (@Finset.univ H instFH) (fun h : H ↦ f (x + (h : G)))) := by
        rw [inv_mul_cancel₀ hcardAnn, one_mul]
    _ = ((@Fintype.card H instFH : ℂ)⁻¹ *
          (Fintype.card (subgroupAnnihilator H) : ℂ)⁻¹) *
          ((@Finset.sum H ℂ _ (@Finset.univ H instFH) (fun h : H ↦ f (x + (h : G)))) *
            (Fintype.card (subgroupAnnihilator H) : ℂ)) := by
        ring

/-- **Subgroup Poisson Summation Formula** at the identity coset `x = 0`:
`|H|⁻¹ * ∑ h : H, f h = ∑ ψ ∈ H^⊥, fourierCoeff f ψ`. -/
theorem subgroup_poisson_summation {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] (f : G → ℂ) :
    (Fintype.card H : ℂ)⁻¹ * ∑ h : H, f (h : G) =
      ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H), fourierCoeff f ψ := by
  have h := coset_poisson_summation H f 0
  simpa only [zero_add, AddChar.map_zero_eq_one, mul_one] using h

/-!
### Section 5. Concrete Evaluations and Parseval Sharpness Examples
-/

/-- General **Single-Character Large-Spectrum Identity**: for any `ψ₀ : AddChar G ℂ`,
the `1`-large spectrum of the pure character wave `x ↦ ψ₀ x` is `{ψ₀}`. -/
theorem largeSpectrum_addChar_one {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ₀ : AddChar G ℂ) :
    largeSpectrum (fun x ↦ (ψ₀ x : ℂ)) 1 = {ψ₀} := by
  ext ψ
  rw [mem_largeSpectrum, Finset.mem_singleton, fourierCoeff_addChar]
  split_ifs with h
  · subst h
    simp
  · have hne : ψ ≠ ψ₀ := Ne.symm h
    simp [hne]

/-- General **Single-Character Parseval Sharpness**: `f = ψ₀` achieves exact equality in
`card_largeSpectrum_mul_sq_le` at threshold `η = 1`. -/
theorem card_largeSpectrum_addChar_sharp {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ₀ : AddChar G ℂ) :
    ((largeSpectrum (fun x ↦ (ψ₀ x : ℂ)) 1).card : ℝ) * (1 : ℝ) ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖(ψ₀ x : ℂ)‖ ^ 2 := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [largeSpectrum_addChar_one ψ₀, Finset.card_singleton]
  simp only [Nat.cast_one, one_pow, mul_one, ψ₀.norm_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [inv_mul_cancel₀ hcard]

/-- Fourier coefficients of the origin indicator `setIndicatorC {0}` are uniformly `|G|⁻¹`
across all characters `ψ : AddChar G ℂ`. -/
theorem fourierCoeff_setIndicatorC_singleton_zero
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ψ : AddChar G ℂ) :
    fourierCoeff (setIndicatorC ({0} : Finset G)) ψ = (Fintype.card G : ℂ)⁻¹ := by
  rw [fourierCoeff_setIndicatorC_apply]
  simp

/-- General **Origin-Indicator Large-Spectrum Equality**: at `η = |G|⁻¹`, the large spectrum
of `setIndicatorC {0}` is the entire character group `Finset.univ`. -/
theorem largeSpectrum_setIndicatorC_singleton_zero
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    largeSpectrum (setIndicatorC ({0} : Finset G)) (Fintype.card G : ℝ)⁻¹ = Finset.univ := by
  ext ψ
  simp [fourierCoeff_setIndicatorC_singleton_zero]

/-- General **Origin-Indicator Parseval Sharpness**: `A = {0}` achieves exact equality in
`card_largeSpectrum_setIndicatorC_mul_sq_le` at `η = |G|⁻¹`. -/
theorem card_largeSpectrum_setIndicatorC_singleton_zero_sharp
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ((largeSpectrum (setIndicatorC ({0} : Finset G)) (Fintype.card G : ℝ)⁻¹).card : ℝ) *
        ((Fintype.card G : ℝ)⁻¹) ^ 2 =
      setDensity ({0} : Finset G) := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [largeSpectrum_setIndicatorC_singleton_zero, Finset.card_univ, AddChar.card_eq]
  unfold setDensity
  rw [Finset.card_singleton, Nat.cast_one, one_div]
  rw [sq, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- The standard additive character `ZMod.stdAddChar` on `ZMod 3` is nontrivial. -/
theorem zmod3_stdAddChar_ne_zero :
    (ZMod.stdAddChar (N := 3)) ≠ 0 := by
  intro h
  have h1 :
      (ZMod.stdAddChar (N := 3)) (1 : ZMod 3) =
        (ZMod.stdAddChar (N := 3)) (0 : ZMod 3) := by
    rw [h]
    rfl
  have h10 : (1 : ZMod 3) = 0 := ZMod.injective_stdAddChar h1
  exact absurd h10 (by decide)

/-- The standard additive character `ZMod.stdAddChar` on `ZMod 5` is nontrivial. -/
theorem zmod5_stdAddChar_ne_zero :
    (ZMod.stdAddChar (N := 5)) ≠ 0 := by
  intro h
  have h1 :
      (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) =
        (ZMod.stdAddChar (N := 5)) (0 : ZMod 5) := by
    rw [h]
    rfl
  have h10 : (1 : ZMod 5) = 0 := ZMod.injective_stdAddChar h1
  exact absurd h10 (by decide)

/-- On `ZMod 3`, the expectation mean of `ZMod.stdAddChar` is `0`. -/
theorem zmod3_expectMean_stdAddChar :
    expectMean (fun x : ZMod 3 ↦ (ZMod.stdAddChar x : ℂ)) = 0 := by
  rw [← fourierCoeff_apply_zero, fourierCoeff_addChar]
  exact ite_eq_right zmod3_stdAddChar_ne_zero

/-- On `Fin 2 → ZMod 3`, the expectation mean of `setIndicatorC {0}` is `1 / 9`. -/
theorem fin2_zmod3_expectMean_origin :
    expectMean (setIndicatorC ({0} : Finset (Fin 2 → ZMod 3))) = (9 : ℂ)⁻¹ := by
  rw [expectMean_setIndicatorC]
  unfold setDensity
  have hcard : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    simp [ZMod.card]
  rw [hcard, Finset.card_singleton]
  norm_num

/-- On `ZMod 3`, `fourierCoeff (setIndicatorC {0}) ZMod.stdAddChar = 1 / 3`. -/
theorem zmod3_fourierCoeff_origin_stdAddChar :
    fourierCoeff (setIndicatorC ({0} : Finset (ZMod 3))) (ZMod.stdAddChar (N := 3)) =
      (3 : ℂ)⁻¹ := by
  rw [fourierCoeff_setIndicatorC_singleton_zero, ZMod.card]
  norm_num

/-- On `ZMod 5`, the Fourier self-coefficient of `ZMod.stdAddChar` equals `1`. -/
theorem zmod5_fourierCoeff_stdAddChar_self :
    fourierCoeff (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ))
      (ZMod.stdAddChar (N := 5)) = 1 := by
  rw [fourierCoeff_addChar]
  exact ite_eq_left rfl

/-- On `ZMod 3`, the trivial character `0` and `ZMod.stdAddChar` are orthogonal with respect
to `expectInner`. -/
theorem zmod3_expectInner_one_stdAddChar :
    expectInner (fun x : ZMod 3 ↦ ((0 : AddChar (ZMod 3) ℂ) x : ℂ))
      (fun x : ZMod 3 ↦ (ZMod.stdAddChar x : ℂ)) = 0 := by
  rw [expectInner_addChar]
  exact ite_eq_right zmod3_stdAddChar_ne_zero.symm

/-- On `ZMod 5`, `ZMod.stdAddChar` has unit norm with respect to `expectInner`. -/
theorem zmod5_expectInner_stdAddChar_self :
    expectInner (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ))
      (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ)) = 1 := by
  rw [expectInner_addChar]
  exact ite_eq_left rfl

/-- On `ZMod 5`, the self-convolution of `ZMod.stdAddChar` evaluated at `0` equals `1`. -/
theorem zmod5_expectConv_stdAddChar_self :
    expectConv (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ))
      (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ)) 0 = 1 := by
  rw [← fourier_inversion
    (expectConv (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ))
      (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ))) 0]
  simp_rw [fourierCoeff_expectConv, fourierCoeff_addChar, AddChar.map_zero_eq_one, mul_one]
  simp

/-- On `Fin 2 → ZMod 3`, the self-convolution of `setIndicatorC {0}` at `0` equals `1 / 9`. -/
theorem fin2_zmod3_expectConv_origin_self :
    expectConv (setIndicatorC ({0} : Finset (Fin 2 → ZMod 3)))
      (setIndicatorC ({0} : Finset (Fin 2 → ZMod 3))) 0 = (9 : ℂ)⁻¹ := by
  unfold expectConv setIndicatorC
  have hcard : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    simp [ZMod.card]
  rw [hcard]
  simp

/-- On `ZMod 3`, `setIndicatorC {0}` evaluates to `1` at `0` and `0` at `1`. -/
theorem zmod3_setIndicatorC_eval :
    setIndicatorC ({0} : Finset (ZMod 3)) 0 = 1 ∧
      setIndicatorC ({0} : Finset (ZMod 3)) 1 = 0 := by
  constructor
  · unfold setIndicatorC
    simp
  · unfold setIndicatorC
    have hne : (1 : ZMod 3) ≠ 0 := by decide
    simp [hne]

/-- On `Fin 2 → ZMod 3`, `setIndicatorC {0}` evaluates to `1` at `0` and `0` at `(1, 0)`. -/
theorem fin2_zmod3_setIndicatorC_eval :
    setIndicatorC ({0} : Finset (Fin 2 → ZMod 3)) 0 = 1 ∧
      setIndicatorC ({0} : Finset (Fin 2 → ZMod 3))
        (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else 0) = 0 := by
  constructor
  · unfold setIndicatorC
    simp
  · unfold setIndicatorC
    have hne : (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else 0) ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp at h0
    simp [hne]

/-- On `ZMod 3`, `setDensity {0} = 1 / 3`. -/
theorem zmod3_setDensity_origin :
    setDensity ({0} : Finset (ZMod 3)) = 1 / 3 := by
  unfold setDensity
  rw [ZMod.card, Finset.card_singleton]
  norm_num

/-- On `ZMod 5`, `setDensity {0, 1} = 2 / 5`. -/
theorem zmod5_setDensity_pair :
    setDensity ({0, 1} : Finset (ZMod 5)) = 2 / 5 := by
  unfold setDensity
  have hcard : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
  rw [ZMod.card, hcard]
  norm_num

/-- On `ZMod 3`, the Parseval variance of `balancedIndicator {0}` equals `2 / 9`. -/
theorem zmod3_balancedIndicator_parseval :
    ∑ ψ : AddChar (ZMod 3) ℂ,
        ‖fourierCoeff (balancedIndicator ({0} : Finset (ZMod 3))) ψ‖ ^ 2 = 2 / 9 := by
  rw [parseval_balancedIndicator, zmod3_setDensity_origin]
  norm_num

/-- On `ZMod 5`, the Parseval variance of `balancedIndicator {0, 1}` equals `6 / 25`. -/
theorem zmod5_balancedIndicator_parseval :
    ∑ ψ : AddChar (ZMod 5) ℂ,
        ‖fourierCoeff (balancedIndicator ({0, 1} : Finset (ZMod 5))) ψ‖ ^ 2 = 6 / 25 := by
  rw [parseval_balancedIndicator, zmod5_setDensity_pair]
  norm_num

/-- **Parseval Sharpness Example** on `ZMod 3`: for `A = {0}` at `η = 1 / 3`,
`|(largeSpectrum (setIndicatorC {0}) (1 / 3))| = 3` and
`3 * (1 / 3) ^ 2 = 1 / 3 = setDensity {0}`. -/
theorem zmod3_largeSpectrum_origin_sharp :
    (largeSpectrum (setIndicatorC ({0} : Finset (ZMod 3))) (1 / 3)).card = 3 ∧
      ((largeSpectrum (setIndicatorC ({0} : Finset (ZMod 3))) (1 / 3)).card : ℝ) *
          (1 / 3 : ℝ) ^ 2 =
        setDensity ({0} : Finset (ZMod 3)) := by
  have hinv : (1 / 3 : ℝ) = (Fintype.card (ZMod 3) : ℝ)⁻¹ := by
    rw [ZMod.card]
    norm_num
  constructor
  · rw [hinv, largeSpectrum_setIndicatorC_singleton_zero, Finset.card_univ, AddChar.card_eq]
    exact ZMod.card 3
  · rw [hinv]
    exact card_largeSpectrum_setIndicatorC_singleton_zero_sharp (ZMod 3)

/-- **Single-Wave Sharpness Example** on `ZMod 5`: for `f = ZMod.stdAddChar`,
`largeSpectrum f 1 = {ZMod.stdAddChar}` and `|(largeSpectrum f 1)| * 1 ^ 2 = 1`. -/
theorem zmod5_largeSpectrum_stdAddChar_sharp :
    largeSpectrum (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ)) 1 = {ZMod.stdAddChar} ∧
      ((largeSpectrum (fun x : ZMod 5 ↦ (ZMod.stdAddChar x : ℂ)) 1).card : ℝ) *
          (1 : ℝ) ^ 2 = 1 := by
  constructor
  · exact largeSpectrum_addChar_one (ZMod.stdAddChar (N := 5))
  · rw [largeSpectrum_addChar_one, Finset.card_singleton]
    norm_num

/-- **Parseval Sharpness Example** on `Fin 2 → ZMod 3`: at `η = 1 / 9`,
`(largeSpectrum (setIndicatorC {0}) (1 / 9)).card = 9`, achieving Parseval equality. -/
theorem fin2_zmod3_largeSpectrum_origin_sharp :
    (largeSpectrum (setIndicatorC ({0} : Finset (Fin 2 → ZMod 3))) (1 / 9)).card = 9 ∧
      ((largeSpectrum (setIndicatorC ({0} : Finset (Fin 2 → ZMod 3))) (1 / 9)).card : ℝ) *
          (1 / 9 : ℝ) ^ 2 =
        setDensity ({0} : Finset (Fin 2 → ZMod 3)) := by
  have hcard : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    simp [ZMod.card]
  have hinv : (1 / 9 : ℝ) = (Fintype.card (Fin 2 → ZMod 3) : ℝ)⁻¹ := by
    rw [hcard]
    norm_num
  constructor
  · rw [hinv, largeSpectrum_setIndicatorC_singleton_zero, Finset.card_univ, AddChar.card_eq]
    exact hcard
  · rw [hinv]
    exact card_largeSpectrum_setIndicatorC_singleton_zero_sharp (Fin 2 → ZMod 3)

/-- On `ZMod 3`, `Fintype.card (subgroupAnnihilator ⊥) = 3`. -/
theorem zmod3_card_subgroupAnnihilator_bot :
    Fintype.card (subgroupAnnihilator (⊥ : AddSubgroup (ZMod 3))) = 3 := by
  have h := card_mul_card_subgroupAnnihilator (⊥ : AddSubgroup (ZMod 3))
  have hbot : Fintype.card (⊥ : AddSubgroup (ZMod 3)) = 1 := Fintype.card_unique
  rw [hbot, one_mul, ZMod.card] at h
  exact h

/-- On `ZMod 5`, `Fintype.card (subgroupAnnihilator ⊥) = 5` and
`Fintype.card (subgroupAnnihilator ⊤) = 1`. -/
theorem zmod5_card_subgroupAnnihilator_bot_and_top :
    Fintype.card (subgroupAnnihilator (⊥ : AddSubgroup (ZMod 5))) = 5 ∧
      Fintype.card (subgroupAnnihilator (⊤ : AddSubgroup (ZMod 5))) = 1 := by
  constructor
  · have h := card_mul_card_subgroupAnnihilator (⊥ : AddSubgroup (ZMod 5))
    have hbot : Fintype.card (⊥ : AddSubgroup (ZMod 5)) = 1 := Fintype.card_unique
    rw [hbot, one_mul, ZMod.card] at h
    exact h
  · refine Fintype.card_eq_one_iff.mpr ?_
    refine ⟨⟨0, (subgroupAnnihilator _).zero_mem⟩, ?_⟩
    rintro ⟨ψ, hψ⟩
    apply Subtype.ext
    rw [AddChar.eq_zero_iff]
    intro x
    exact hψ x trivial

/-- Unconditional producer 3 for `subgroupAnnihilator` on `Fin 2 → ZMod 3`: the coordinate
axis subgroup `ker (eval 0)` of order `3` inside `(ZMod 3)^2` has annihilator of order `3`. -/
theorem fin2_zmod3_card_subgroupAnnihilator_ker_eval0 :
    Fintype.card
      (subgroupAnnihilator
        (AddMonoidHom.ker (Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ ZMod 3) 0))) = 3 := by
  classical
  let H : AddSubgroup (Fin 2 → ZMod 3) :=
    AddMonoidHom.ker (Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ ZMod 3) 0)
  change Fintype.card (subgroupAnnihilator H) = 3
  have hequiv : H ≃ ZMod 3 :=
    { toFun := fun v ↦ v.1 1
      invFun := fun a ↦
        ⟨fun i ↦ if i = 0 then 0 else a, by
          change (if (0 : Fin 2) = 0 then (0 : ZMod 3) else a) = 0
          simp⟩
      left_inv := by
        intro v
        ext i
        fin_cases i
        · exact v.2.symm
        · simp
      right_inv := by
        intro a
        simp }
  have hcardH : Fintype.card H = 3 := by
    rw [Fintype.card_congr hequiv, ZMod.card]
  have hcardG : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    simp [ZMod.card]
  have hmul := card_mul_card_subgroupAnnihilator H
  rw [hcardH, hcardG] at hmul
  omega

/-- Concrete unconditional verification of `coset_poisson_summation` on `Fin 2 → ZMod 3` over
`H = ker (eval 0)` of order `3` for `f = setIndicatorC {0}` at `x = 0`. -/
theorem fin2_zmod3_poisson_summation_ker_eval0 :
    ∑ ψ ∈ Finset.univ.filter
        (· ∈ subgroupAnnihilator
          (AddMonoidHom.ker (Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ ZMod 3) 0))),
      fourierCoeff (setIndicatorC ({0} : Finset (Fin 2 → ZMod 3))) ψ = (3 : ℂ)⁻¹ := by
  classical
  let H : AddSubgroup (Fin 2 → ZMod 3) :=
    AddMonoidHom.ker (Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ ZMod 3) 0)
  change ∑ ψ ∈ Finset.univ.filter (· ∈ subgroupAnnihilator H),
    fourierCoeff (setIndicatorC ({0} : Finset (Fin 2 → ZMod 3))) ψ = (3 : ℂ)⁻¹
  rw [← subgroup_poisson_summation H (setIndicatorC ({0} : Finset (Fin 2 → ZMod 3)))]
  have hmul := card_mul_card_subgroupAnnihilator H
  have hcardAnn : Fintype.card (subgroupAnnihilator H) = 3 :=
    fin2_zmod3_card_subgroupAnnihilator_ker_eval0
  have hcardG : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    simp [ZMod.card]
  rw [hcardAnn, hcardG] at hmul
  have hcardH : Fintype.card H = 3 := by omega
  have hsum :
      ∑ h : H, setIndicatorC ({0} : Finset (Fin 2 → ZMod 3)) (h : Fin 2 → ZMod 3) = 1 := by
    unfold setIndicatorC
    have hzero :
        ∀ h : H, ((h : Fin 2 → ZMod 3) ∈ ({0} : Finset (Fin 2 → ZMod 3))) ↔ h = 0 := by
      intro h
      rw [Finset.mem_singleton]
      constructor
      · intro hh
        exact Subtype.ext hh
      · intro hh
        subst hh
        rfl
    simp_rw [hzero]
    simp
  rw [hcardH, hsum]
  norm_num

end RegularBohrSet.AbelianCharFourier
