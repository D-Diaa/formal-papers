module

public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacterExt
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sine Addition, Twisted Cosine–Sine, and Twisted d'Alembert Functional Equations on Semigroups

Foundational theory of the sine addition law $\varphi(xy) = \varphi(x)\psi(y) + \psi(x)\varphi(y)$,
the cosine–sine addition law $f(xy) = f(x)g(y) + g(x)f(y) + h(x)h(y)$, the special
$(\chi, \sigma, \varphi)$-cosine–sine equation
$\psi(x\sigma(y)) = \psi(x)\chi(y) + \chi(x)\psi(y) + \varphi(x)\varphi(y)$, and the twisted
d'Alembert functional equation $f(xy) + f(\sigma(y)x) = 2f(x)f(y)$ on semigroups.

Includes full proofs of Stetkær (2013), Theorem 4.1(b) expressing nonzero complex solutions of
the sine addition law on a semigroup in terms of two multiplicative characters, and of
Elqorachi–Redouani (2018), Lemma 3.2 expressing complex solutions of the twisted d'Alembert
equation on a semigroup with an involutive endomorphism as $\tfrac{1}{2}(m + m \circ \sigma)$.

## Main declarations

- `Function.IsSineAddition`, `Function.isSineAddition_def`, `Function.isSineAddition_iff`,
  `Function.isSineAddition_congr`, `Function.IsSineAddition.isCentralMap`:
  predicate and basic properties for the sine addition law on a magma/semigroup.
- `Function.IsCosineSineAddition`, `Function.isCosineSineAddition_def`,
  `Function.isCosineSineAddition_iff`, `Function.isCosineSineAddition_congr`,
  `Function.IsCosineSineAddition.isCentralMap`:
  predicate and centrality for the ordinary cosine–sine functional equation on a magma.
- `Function.IsTwistedCosineSine`, `Function.isTwistedCosineSine_def`,
  `Function.isTwistedCosineSine_iff`, `Function.isTwistedCosineSine_congr`,
  `Function.IsCosineSineType`, `Function.isCosineSineType_def`,
  `Function.isCosineSineType_iff`, `Function.isTwistedCosineSine_id_iff`:
  special $(\chi, \sigma, \varphi)$- and $(\chi, \varphi)$-cosine–sine types.
- `Function.IsTwistedDAlembert`, `Function.isTwistedDAlembert_def`,
  `Function.isTwistedDAlembert_iff`, `Function.isTwistedDAlembert_congr`:
  twisted d'Alembert functional equation on a magma with self-map `σ`.
- `Function.IsSineAddition.exists_isSemigroupMultiplicative`:
  Stetkær (2013), Theorem 4.1(b) decomposing nonzero complex solutions of the sine addition law
  into multiplicative characters.
- `Function.IsTwistedDAlembert.exists_isSemigroupMultiplicative`:
  Elqorachi–Redouani (2018), Lemma 3.2 representing complex solutions of the twisted d'Alembert
  equation via a multiplicative character $m$ as $(m + m \circ \sigma)/2$.
- `Function.isSineAddition_add_nat_witness`,
  `Function.exists_isSineAddition_zero_not_multiplicative`:
  positive and hypothesis-sharpness witnesses.
-/

@[expose] public section

namespace Function

section Definitions

/-- A pair `(φ, ψ)` of functions `S → R` satisfies the **sine addition law** if
`φ (x * y) = φ x * ψ y + ψ x * φ y` for all `x, y : S`. -/
def IsSineAddition {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (φ ψ : S → R) : Prop :=
  ∀ x y : S, φ (x * y) = φ x * ψ y + ψ x * φ y

/-- Definitional equality for `Function.IsSineAddition`. -/
theorem isSineAddition_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (φ ψ : S → R) :
    IsSineAddition φ ψ = ∀ x y : S, φ (x * y) = φ x * ψ y + ψ x * φ y :=
  rfl

/-- Characterization of `Function.IsSineAddition`. -/
@[simp, grind =]
theorem isSineAddition_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (φ ψ : S → R) :
    IsSineAddition φ ψ ↔ ∀ x y : S, φ (x * y) = φ x * ψ y + ψ x * φ y :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsSineAddition`. -/
theorem isSineAddition_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {φ₁ φ₂ ψ₁ ψ₂ : S → R} (hφ : ∀ x : S, φ₁ x = φ₂ x) (hψ : ∀ x : S, ψ₁ x = ψ₂ x) :
    IsSineAddition φ₁ ψ₁ ↔ IsSineAddition φ₂ ψ₂ := by
  simp only [isSineAddition_iff, hφ, hψ]

/-- Every first component of a sine addition pair into a commutative semiring is central. -/
theorem IsSineAddition.isCentralMap {S R : Type*} [Mul S] [CommSemiring R] {φ ψ : S → R}
    (h : IsSineAddition φ ψ) : IsCentralMap φ := by
  intro x y
  rw [h x y, h y x]
  ring

/-- A triple `(f, g, h)` of functions `S → R` satisfies the **cosine–sine addition law** if
`f (x * y) = f x * g y + g x * f y + h x * h y` for all `x, y : S`. -/
def IsCosineSineAddition {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (f g h : S → R) : Prop :=
  ∀ x y : S, f (x * y) = f x * g y + g x * f y + h x * h y

/-- Definitional equality for `Function.IsCosineSineAddition`. -/
theorem isCosineSineAddition_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (f g h : S → R) :
    IsCosineSineAddition f g h = ∀ x y : S, f (x * y) = f x * g y + g x * f y + h x * h y :=
  rfl

/-- Characterization of `Function.IsCosineSineAddition`. -/
@[simp, grind =]
theorem isCosineSineAddition_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (f g h : S → R) :
    IsCosineSineAddition f g h ↔ ∀ x y : S, f (x * y) = f x * g y + g x * f y + h x * h y :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsCosineSineAddition`. -/
theorem isCosineSineAddition_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {f₁ f₂ g₁ g₂ h₁ h₂ : S → R}
    (hf : ∀ x : S, f₁ x = f₂ x) (hg : ∀ x : S, g₁ x = g₂ x) (hh : ∀ x : S, h₁ x = h₂ x) :
    IsCosineSineAddition f₁ g₁ h₁ ↔ IsCosineSineAddition f₂ g₂ h₂ := by
  simp only [isCosineSineAddition_iff, hf, hg, hh]

/-- Every first component of a cosine–sine addition triple into a commutative semiring is
central. -/
theorem IsCosineSineAddition.isCentralMap {S R : Type*} [Mul S] [CommSemiring R]
    {f g h : S → R} (heq : IsCosineSineAddition f g h) : IsCentralMap f := by
  intro x y
  rw [heq x y, heq y x]
  ring

/-- A function `ψ : S → R` is of **type `(χ, σ, φ)`-cosine–sine** if `φ` is `χ`-additive and
`ψ (x * σ y) = ψ x * χ y + χ x * ψ y + φ x * φ y` for all `x, y : S`. -/
def IsTwistedCosineSine {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ : S → R) (σ : S → S) (φ ψ : S → R) : Prop :=
  IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * σ y) = ψ x * χ y + χ x * ψ y + φ x * φ y

/-- Definitional equality for `Function.IsTwistedCosineSine`. -/
theorem isTwistedCosineSine_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ : S → R) (σ : S → S) (φ ψ : S → R) :
    IsTwistedCosineSine χ σ φ ψ =
      (IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * σ y) = ψ x * χ y + χ x * ψ y + φ x * φ y) :=
  rfl

/-- Characterization of `Function.IsTwistedCosineSine`. -/
@[simp, grind =]
theorem isTwistedCosineSine_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ : S → R) (σ : S → S) (φ ψ : S → R) :
    IsTwistedCosineSine χ σ φ ψ ↔
      (IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * σ y) = ψ x * χ y + χ x * ψ y + φ x * φ y) :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsTwistedCosineSine`. -/
theorem isTwistedCosineSine_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {χ₁ χ₂ φ₁ φ₂ ψ₁ ψ₂ : S → R} {σ₁ σ₂ : S → S}
    (hχ : ∀ x : S, χ₁ x = χ₂ x) (hσ : ∀ x : S, σ₁ x = σ₂ x)
    (hφ : ∀ x : S, φ₁ x = φ₂ x) (hψ : ∀ x : S, ψ₁ x = ψ₂ x) :
    IsTwistedCosineSine χ₁ σ₁ φ₁ ψ₁ ↔ IsTwistedCosineSine χ₂ σ₂ φ₂ ψ₂ := by
  simp only [isTwistedCosineSine_iff, isChiAdditive_iff, isSemigroupMultiplicative_iff,
    hχ, hσ, hφ, hψ]

/-- A function `ψ : S → R` is of **type `(χ, φ)`-cosine–sine** if `φ` is `χ`-additive and
`ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y` for all `x, y : S`. -/
def IsCosineSineType {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ φ ψ : S → R) : Prop :=
  IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y

/-- Definitional equality for `Function.IsCosineSineType`. -/
theorem isCosineSineType_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ φ ψ : S → R) :
    IsCosineSineType χ φ ψ =
      (IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y) :=
  rfl

/-- Characterization of `Function.IsCosineSineType`. -/
@[simp, grind =]
theorem isCosineSineType_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ φ ψ : S → R) :
    IsCosineSineType χ φ ψ ↔
      (IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y) :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsCosineSineType`. -/
theorem isCosineSineType_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {χ₁ χ₂ φ₁ φ₂ ψ₁ ψ₂ : S → R}
    (hχ : ∀ x : S, χ₁ x = χ₂ x) (hφ : ∀ x : S, φ₁ x = φ₂ x) (hψ : ∀ x : S, ψ₁ x = ψ₂ x) :
    IsCosineSineType χ₁ φ₁ ψ₁ ↔ IsCosineSineType χ₂ φ₂ ψ₂ := by
  simp only [isCosineSineType_iff, isChiAdditive_iff, isSemigroupMultiplicative_iff, hχ, hφ, hψ]

/-- Type `(χ, id, φ)`-cosine–sine coincides with type `(χ, φ)`-cosine–sine. -/
theorem isTwistedCosineSine_id_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ φ ψ : S → R) :
    IsTwistedCosineSine χ id φ ψ ↔ IsCosineSineType χ φ ψ :=
  Iff.rfl

/-- A function `f : S → R` satisfies the **twisted d'Alembert functional equation** with respect
to `σ : S → S` if `f (x * y) + f (σ y * x) = 2 * f x * f y` for all `x, y : S`. -/
def IsTwistedDAlembert {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] [OfNat R 2]
    (σ : S → S) (f : S → R) : Prop :=
  ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y

/-- Definitional equality for `Function.IsTwistedDAlembert`. -/
theorem isTwistedDAlembert_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] [OfNat R 2]
    (σ : S → S) (f : S → R) :
    IsTwistedDAlembert σ f = ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y :=
  rfl

/-- Characterization of `Function.IsTwistedDAlembert`. -/
@[simp, grind =]
theorem isTwistedDAlembert_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] [OfNat R 2]
    (σ : S → S) (f : S → R) :
    IsTwistedDAlembert σ f ↔ ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsTwistedDAlembert`. -/
theorem isTwistedDAlembert_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] [OfNat R 2]
    {σ₁ σ₂ : S → S} {f₁ f₂ : S → R}
    (hσ : ∀ x : S, σ₁ x = σ₂ x) (hf : ∀ x : S, f₁ x = f₂ x) :
    IsTwistedDAlembert σ₁ f₁ ↔ IsTwistedDAlembert σ₂ f₂ := by
  simp only [isTwistedDAlembert_iff, hσ, hf]

end Definitions

section ClassicalClassification

/-- **Sine Addition Law on Semigroups** (Stetkær 2013, Theorem 4.1(b)): if `φ, ψ : S → ℂ`
satisfy `φ (x * y) = φ x * ψ y + ψ x * φ y` for all `x, y : S` with `φ ≠ 0`, then there exist a
constant `c : ℂ` and two multiplicative functions `χ₁, χ₂ : S → ℂ` such that
`ψ x = (χ₁ x + χ₂ x) / 2` and `2 * c * φ x = χ₁ x - χ₂ x` for all `x : S`. -/
theorem IsSineAddition.exists_isSemigroupMultiplicative {S : Type*} [Semigroup S]
    {φ ψ : S → ℂ} (h : IsSineAddition φ ψ) (hφ : φ ≠ 0) :
    ∃ (c : ℂ) (χ₁ χ₂ : S → ℂ),
      IsSemigroupMultiplicative χ₁ ∧
      IsSemigroupMultiplicative χ₂ ∧
      (∀ x : S, ψ x = (χ₁ x + χ₂ x) / 2) ∧
      (∀ x : S, 2 * c * φ x = χ₁ x - χ₂ x) := by
  have hex : ∃ x₀ : S, φ x₀ ≠ 0 := by
    by_contra! h0
    exact hφ (funext h0)
  obtain ⟨x₀, hx₀⟩ := hex
  let Δ : S → S → ℂ := fun x y ↦ ψ (x * y) - ψ x * ψ y
  have hcocycle : ∀ x y z : S, φ x * Δ y z = φ z * Δ x y := by
    intro x y z
    have hassoc : φ ((x * y) * z) = φ (x * (y * z)) := by rw [mul_assoc]
    rw [h (x * y) z, h x y, h x (y * z), h y z] at hassoc
    dsimp only [Δ]
    linear_combination -hassoc
  have hΔ_left : ∀ x y : S, Δ x y = (Δ y x₀ / φ x₀) * φ x := by
    intro x y
    have h1 := hcocycle x y x₀
    calc
      Δ x y = (φ x₀ * Δ x y) / φ x₀ := by field_simp [hx₀]
      _ = (φ x * Δ y x₀) / φ x₀ := by rw [h1]
      _ = (Δ y x₀ / φ x₀) * φ x := by ring
  have hΔ_symm : ∀ y : S, Δ x₀ y = Δ y x₀ := by
    intro y
    have h1 := hΔ_left x₀ y
    calc
      Δ x₀ y = (Δ y x₀ / φ x₀) * φ x₀ := h1
      _ = Δ y x₀ := div_mul_cancel₀ _ hx₀
  let k : ℂ := Δ x₀ x₀ / (φ x₀) ^ 2
  have hΔ_quad : ∀ x y : S, Δ x y = k * φ x * φ y := by
    intro x y
    rw [hΔ_left x y, hΔ_left y x₀]
    dsimp only [k]
    field_simp [hx₀]
  let c : ℂ := if k = 0 then 0 else Complex.exp (Complex.log k / 2)
  have hc : c * c = k := by
    by_cases hk0 : k = 0
    · simp [c, hk0]
    · simp only [c, hk0, ↓reduceIte]
      rw [← Complex.exp_add, add_halves, Complex.exp_log hk0]
  let χ₁ : S → ℂ := fun x ↦ ψ x + c * φ x
  let χ₂ : S → ℂ := fun x ↦ ψ x - c * φ x
  refine ⟨c, χ₁, χ₂, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hψxy : ψ (x * y) = ψ x * ψ y + k * φ x * φ y := by
      have := hΔ_quad x y
      dsimp only [Δ] at this
      linear_combination this
    dsimp only [χ₁]
    rw [hψxy, h x y, ← hc]
    ring
  · intro x y
    have hψxy : ψ (x * y) = ψ x * ψ y + k * φ x * φ y := by
      have := hΔ_quad x y
      dsimp only [Δ] at this
      linear_combination this
    dsimp only [χ₂]
    rw [hψxy, h x y, ← hc]
    ring
  · intro x
    dsimp only [χ₁, χ₂]
    ring
  · intro x
    dsimp only [χ₁, χ₂]
    ring

/-- **Twisted d'Alembert Functional Equation on Semigroups** (Elqorachi–Redouani 2018, Lemma 3.2):
if `σ : S →ₙ* S` is an involutive semigroup endomorphism (`Function.Involutive σ`) and `f : S → ℂ`
satisfies `f (x * y) + f (σ y * x) = 2 * f x * f y` for all `x, y : S`, then there exists a
multiplicative function `m : S → ℂ` such that `f x = (m x + m (σ x)) / 2` for all `x : S`. -/
theorem IsTwistedDAlembert.exists_isSemigroupMultiplicative {S : Type*} [Semigroup S]
    {σ : S →ₙ* S} (hσ : Function.Involutive σ) {f : S → ℂ} (hf : IsTwistedDAlembert σ f) :
    ∃ m : S → ℂ, IsSemigroupMultiplicative m ∧ ∀ x : S, f x = (m x + m (σ x)) / 2 := by
  classical
  let Δ : S → S → ℂ := fun x y ↦ f (x * y) - f (σ x * y)
  let δ : S → S → ℂ := fun x y ↦ f (x * y) - f (y * x)
  have hΔ_symm : ∀ x y : S, Δ x y = Δ y x := by
    intro x y
    have hxy := hf x y
    have hyx := hf y x
    dsimp only [Δ]
    linear_combination hxy - hyx
  have hδ_skew : ∀ x y : S, δ x y = -δ y x := fun x y ↦ by
    dsimp only [δ]; ring
  have htriple : ∀ x y z : S, f (x * y * z) - f (x * z * y) = f x * δ y z := by
    intro x y z
    have h1 := hf (x * y) z
    have h2 := hf (σ y * x) z
    have h3 := hf (x * z) y
    have h4 := hf (σ z * x) y
    have h5 := hf x (y * z)
    have h6 := hf x (z * y)
    have hσyz : σ (y * z) * x = σ y * (σ z * x) := by rw [map_mul, mul_assoc]
    have hσzy : σ (z * y) * x = σ z * (σ y * x) := by rw [map_mul, mul_assoc]
    rw [hσyz] at h5
    rw [hσzy] at h6
    have hassoc1 : x * y * z = x * (y * z) := mul_assoc x y z
    have hassoc2 : x * z * y = x * (z * y) := mul_assoc x z y
    have hassoc3 : σ z * (x * y) = σ z * x * y := (mul_assoc (σ z) x y).symm
    have hassoc4 : σ y * (x * z) = σ y * x * z := (mul_assoc (σ y) x z).symm
    have hassoc5 : σ y * (σ z * x) = σ y * σ z * x := (mul_assoc (σ y) (σ z) x).symm
    have hassoc6 : σ z * (σ y * x) = σ z * σ y * x := (mul_assoc (σ z) (σ y) x).symm
    rw [hassoc1] at h1
    rw [hassoc2] at h3
    rw [hassoc3] at h1
    rw [hassoc4] at h3
    rw [hassoc5] at h4 h5
    rw [hassoc6] at h2 h6
    have hrhs : 2 * f (x * y) * f z + 2 * f (σ y * x) * f z -
        (2 * f (x * z) * f y + 2 * f (σ z * x) * f y) = 0 := by
      have hxy := hf x y
      have hxz := hf x z
      calc
        2 * f (x * y) * f z + 2 * f (σ y * x) * f z -
            (2 * f (x * z) * f y + 2 * f (σ z * x) * f y)
            = 2 * (f (x * y) + f (σ y * x)) * f z -
              2 * (f (x * z) + f (σ z * x)) * f y := by ring
        _ = 2 * (2 * f x * f y) * f z - 2 * (2 * f x * f z) * f y := by rw [hxy, hxz]
        _ = 0 := by ring
    have htwo : 2 * (f (x * (y * z)) - f (x * (z * y))) =
        2 * f x * (f (y * z) - f (z * y)) := by
      linear_combination h1 + h2 - h3 - h4 + h5 - h6 + hrhs
    rw [← hassoc1, ← hassoc2] at htwo
    dsimp only [δ]
    linear_combination htwo / 2
  have hswap12 : ∀ a b c : S, f (a * b * c) - f (b * a * c) = (2 * f c - f (σ c)) * δ a b := by
    intro a b c
    have h1 := hf (a * b) c
    have h2 := hf (b * a) c
    have h3 := htriple (σ c) a b
    rw [← mul_assoc (σ c)] at h1 h2
    dsimp only [δ] at h3 ⊢
    linear_combination h1 - h2 - h3
  have hδ_mul_left : ∀ x y z : S,
      δ (x * y) z = f x * δ y z + (2 * f y - f (σ y)) * δ x z := by
    intro x y z
    have h1 := htriple x y z
    have h2 := hswap12 x z y
    dsimp only [δ] at h1 h2 ⊢
    rw [mul_assoc z x y] at h2
    linear_combination h1 + h2
  have hdual : ∀ x y z : S, f x * δ y z = (2 * f x - f (σ x)) * δ (σ y) (σ z) := by
    intro x y z
    have h1 := hf x (y * z)
    have h2 := hf x (z * y)
    have h3 := htriple x y z
    have h4 := hswap12 (σ y) (σ z) x
    have hσyz : σ (y * z) * x = σ y * σ z * x := by rw [map_mul]
    have hσzy : σ (z * y) * x = σ z * σ y * x := by rw [map_mul]
    rw [hσyz, ← mul_assoc x y z] at h1
    rw [hσzy, ← mul_assoc x z y] at h2
    dsimp only [δ] at h3 h4 ⊢
    linear_combination -h1 + h2 + h3 + h4
  have hδ_ne_σ : ∀ x z : S, f x ≠ f (σ x) → δ x z = 0 := by
    intro x z hσx
    have hA := hdual x x z
    have hB := hdual (σ x) x z
    have hC := hdual x (σ x) (σ z)
    have hD := hdual (σ x) (σ x) (σ z)
    simp only [hσ _] at hB hC hD
    have hquad : -4 * (f x - f (σ x)) ^ 2 * δ x z = 0 := by
      linear_combination
        f x * hA + (2 * f x - f (σ x)) * hC + f (σ x) * hB + (2 * f (σ x) - f x) * hD
    exact (mul_eq_zero.mp hquad).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hσx)))
  have hδ_zero : ∀ y z : S, δ y z = 0 := by
    intro y z
    by_cases hσy : f y ≠ f (σ y)
    · exact hδ_ne_σ y z hσy
    by_cases hσz : f z ≠ f (σ z)
    · rw [hδ_skew y z, hδ_ne_σ z y hσz, neg_zero]
    have hσy_eq : f (σ y) = f y := (Classical.not_not.mp hσy).symm
    have hσz_eq : f (σ z) = f z := (Classical.not_not.mp hσz).symm
    have hδ_σyz : δ (σ y) (σ z) = δ y z := by
      by_cases hfy0 : f y = 0
      · have hσy0 : f (σ y) = 0 := by rw [hσy_eq, hfy0]
        have hyb_eq : ∀ b : S, f (σ y * σ b) = f (y * b) := by
          intro b
          have h1 := hf (y * b) (y * b)
          have h2 := hf y (b * y * b)
          have h3 := hf (σ b * σ y * σ b) y
          have h4 := hf (σ y * σ b) (y * b)
          rw [hfy0] at h2 h3
          simp only [map_mul, mul_assoc] at h1 h2 h3 h4
          have hsq : 2 * f (y * b) ^ 2 = 2 * f (σ y * σ b) * f (y * b) := by
            linear_combination -(h1 - h2 + h3 - h4)
          by_cases hyb0 : f (y * b) = 0
          · have h5 := hf (σ y * σ b) (σ y * σ b)
            have h7 := hf y (b * σ y * σ b)
            have h8 := hf (σ b * y * b) y
            rw [hyb0] at h1
            rw [hfy0] at h7 h8
            simp only [map_mul, mul_assoc, hσ _] at h1 h2 h3 h5 h7 h8
            have hsq' : 2 * f (σ y * σ b) ^ 2 = 0 := by
              linear_combination -(h5 - h7 + h8 - h1 + h2 - h3)
            have h0 : f (σ y * σ b) * f (σ y * σ b) = 0 := by linear_combination hsq' / 2
            rw [hyb0, mul_self_eq_zero.mp h0]
          · have hd : 2 * f (y * b) * (f (y * b) - f (σ y * σ b)) = 0 := by linear_combination hsq
            have hsub := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero two_ne_zero hyb0)
            linear_combination -hsub
        have hyz_eq : f (σ y * σ z) = f (y * z) := hyb_eq z
        have hzy_eq : f (σ z * σ y) = f (z * y) := by
          have h1 := hf z y
          have h2 := hf (σ z) (σ y)
          have h3 := hyb_eq (σ z)
          rw [hfy0, mul_zero] at h1
          rw [hσy0, mul_zero] at h2
          simp only [hσ _] at h2 h3
          linear_combination h2 - h1 + h3
        dsimp only [δ]
        rw [hyz_eq, hzy_eq]
      · have hd1 := hdual y y z
        rw [hσy_eq] at hd1
        have h : f y * (δ (σ y) (σ z) - δ y z) = 0 := by
          linear_combination -hd1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfy0)
    have hδ_σu_u : ∀ u : S, f (σ u) = f u → δ (σ u) u = 0 := by
      intro u hu
      have h9 := hf u u
      have h10 := hf (σ u) (σ u)
      have h11 := hf (σ u) u
      have h12 := hf u (σ u)
      simp only [hσ _, hu] at h9 h10 h11 h12
      dsimp only [δ]
      linear_combination (h11 - h12 - h10 + h9) / 2
    have hprod_eq : ∀ a b : S, f (σ a) = f a → f (σ b) = f b → δ (σ b) b = 0 →
        f (σ a * σ b) * δ b a = f b * f a * δ b a := by
      intro a b ha hb hdb
      have h1 := htriple (σ a) (σ b * b) a
      have h2 := hδ_mul_left (σ b) b a
      rw [hb] at h2
      rw [h2, ha] at h1
      have h3 := htriple (σ a) (σ b) (a * b)
      have h5 := hδ_mul_left a b (σ b)
      have hb_σb : δ b (σ b) = 0 := by rw [hδ_skew b (σ b), hdb, neg_zero]
      rw [hb, hb_σb, mul_zero, zero_add] at h5
      rw [hδ_skew (σ b) (a * b), h5, ha, hδ_skew a (σ b)] at h3
      have h6 := htriple (σ a * a) b (σ b)
      rw [hb_σb, mul_zero] at h6
      have h7 := htriple (σ a * σ b) b a
      simp only [mul_assoc] at h1 h3 h6 h7
      linear_combination -h7 + h1 - h6 - h3
    have h1 := hprod_eq z y hσz_eq hσy_eq (hδ_σu_u y hσy_eq)
    have h2 := hprod_eq y z hσy_eq hσz_eq (hδ_σu_u z hσz_eq)
    rw [hδ_skew z y] at h2
    have hsq : δ y z * δ y z = 0 := by
      have hdiff : f (σ y * σ z) - f (σ z * σ y) = δ y z := hδ_σyz
      dsimp only [δ] at h1 h2 hdiff ⊢
      linear_combination -h2 - h1 - (f (y * z) - f (z * y)) * hdiff
    exact mul_self_eq_zero.mp hsq
  have hcentral : ∀ u v : S, f (u * v) = f (v * u) := fun u v ↦
    sub_eq_zero.mp (hδ_zero u v)
  have hswap23 : ∀ u v w : S, f (u * v * w) = f (u * w * v) := by
    intro u v w
    have h := htriple u v w
    rw [hδ_zero v w, mul_zero] at h
    exact sub_eq_zero.mp h
  have hcyc : ∀ u v w : S, f (u * v * w) = f (v * w * u) := by
    intro u v w
    rw [mul_assoc u v w, hcentral u (v * w)]
  have htriple_σ : ∀ a b c : S, f (σ a * σ b * σ c) = f (a * b * c) := by
    intro a b c
    have hshift : ∀ u v w : S, f (σ v * σ w * σ u) = f (u * v * w) := by
      intro u v w
      have h1 := hf (σ u) (v * w)
      have h2 := hf (v * w) (σ u)
      rw [map_mul, mul_assoc] at h1
      rw [hσ u] at h2
      have hc1 : f (σ u * (v * w)) = f (v * w * σ u) := hcentral (σ u) (v * w)
      have hc2 : f (σ v * (σ w * σ u)) = f (σ v * σ w * σ u) := by rw [mul_assoc]
      have hstep : f (σ v * σ w * σ u) = f (u * (v * w)) := by
        rw [← hc2]
        linear_combination h1 - h2 - hc1
      rw [hstep, ← mul_assoc u v w]
    calc
      f (σ a * σ b * σ c) = f (c * a * b) := hshift c a b
      _ = f (a * b * c) := hcyc c a b
  have hΔ_cocycle : ∀ x y z : S, Δ (x * y) z = f x * Δ y z + Δ x z * f y := by
    intro x y z
    have h1 := hf (x * z) y
    have h2 := hf (σ x * z) y
    have h3 := hf x (y * z)
    have h4 := hf x (σ y * z)
    have hσyz : σ (y * z) * x = σ y * (σ z * x) := by rw [map_mul, mul_assoc]
    have hσσyz : σ (σ y * z) * x = y * (σ z * x) := by rw [map_mul, hσ y, mul_assoc]
    rw [hσyz] at h3
    rw [hσσyz] at h4
    have hcomm1 : f (x * z * y) = f (x * y * z) := hswap23 x z y
    have hcomm2 : f (σ y * (x * z)) = f (x * (σ y * z)) := by
      rw [← mul_assoc (σ y) x z, hcyc (σ y) x z, hswap23 x z (σ y), mul_assoc x (σ y) z]
    have hcomm3 : f (σ y * (σ z * x)) = f (σ x * y * z) := by
      rw [← mul_assoc (σ y) (σ z) x]
      have ha1 := htriple_σ (σ y) (σ z) x
      rw [hσ y, hσ z] at ha1
      rw [← ha1, hcyc y z (σ x), hcyc z (σ x) y]
    have hcomm4 : f (σ y * (σ x * z)) = f (σ x * σ y * z) := by
      rw [← mul_assoc (σ y) (σ x) z, hcyc (σ y) (σ x) z, hswap23 (σ x) z (σ y)]
    have hcomm5 : f (σ x * z * y) = f (σ x * y * z) := hswap23 (σ x) z y
    have hcomm6 : f (y * (σ z * x)) = f (σ x * σ y * z) := by
      rw [← mul_assoc y (σ z) x]
      have ha1 := htriple_σ y (σ z) x
      rw [hσ z] at ha1
      rw [← ha1, hcyc (σ y) z (σ x), hcyc z (σ x) (σ y)]
    have hassoc_xyz : f (x * (y * z)) = f (x * y * z) := by rw [mul_assoc]
    dsimp only [Δ]
    rw [map_mul]
    linear_combination
      (h1 - h2 + h3 - h4 - hcomm1 - hcomm2 - hcomm3 + hcomm4 + hcomm5 + hcomm6 - hassoc_xyz) / 2
  by_cases hΔ_zero : ∀ x y : S, Δ x y = 0
  · refine ⟨f, ?_, ?_⟩
    · intro x y
      have h1 := hf y x
      have h2 := hΔ_zero x y
      dsimp only [Δ] at h2
      have h3 := hcentral x y
      linear_combination (h1 + h2 + h3) / 2
    · intro x
      by_cases hf0 : f = 0
      · subst hf0; simp
      · have hex : ∃ x₀ : S, f x₀ ≠ 0 := by
          by_contra! h0
          exact hf0 (funext h0)
        obtain ⟨x₀, hx₀⟩ := hex
        have hmul : IsSemigroupMultiplicative f := by
          intro a b
          have h1 := hf b a
          have h2 := hΔ_zero a b
          dsimp only [Δ] at h2
          have hc := hcentral a b
          linear_combination (h1 + h2 + hc) / 2
        have hσx : f (σ x) = f x := by
          have h1 := hΔ_zero x x₀
          dsimp only [Δ] at h1
          rw [hmul x x₀, hmul (σ x) x₀] at h1
          have hdiff : (f x - f (σ x)) * f x₀ = 0 := by linear_combination h1
          have heq0 := (mul_eq_zero.mp hdiff).resolve_right hx₀
          linear_combination -heq0
        rw [hσx]
        ring
  · push Not at hΔ_zero
    obtain ⟨x₀, y₀, hx₀y₀⟩ := hΔ_zero
    let g : S → ℂ := fun x ↦ Δ x y₀
    have hg_ne : g ≠ 0 := fun h0 ↦ hx₀y₀ (congrFun h0 x₀)
    have hg_sine : IsSineAddition g f := by
      intro x y
      dsimp only [g]
      rw [hΔ_cocycle x y y₀]
      ring
    obtain ⟨c, m₁, m₂, hm₁, hm₂, hf_avg, hg_diff⟩ :=
      hg_sine.exists_isSemigroupMultiplicative hg_ne
    have hm_ne : m₁ ≠ m₂ := by
      intro heq
      subst heq
      have hf_eq : f = m₁ := funext fun x ↦ by
        rw [hf_avg x]
        ring
      have hΔ_all0 : Δ x₀ y₀ = 0 := by
        have h1 := hf y₀ x₀
        dsimp only [Δ]
        rw [hf_eq] at h1 ⊢
        rw [hm₁ y₀ x₀, hm₁ (σ x₀) y₀] at h1
        rw [hm₁ x₀ y₀, hm₁ (σ x₀) y₀]
        have hcomm : m₁ y₀ * m₁ x₀ = m₁ x₀ * m₁ y₀ := mul_comm _ _
        linear_combination -h1 + hcomm
      exact hx₀y₀ hΔ_all0
    have hm₁_ne : m₁ ≠ 0 := by
      intro h0
      subst h0
      have hm₂_0 : m₂ = 0 := by
        ext y
        have h1 := hf y (σ y)
        rw [hf_avg (y * σ y), hf_avg (σ (σ y) * y), hf_avg y, hf_avg (σ y), hσ y] at h1
        simp only [Pi.zero_apply, zero_add] at h1
        rw [hm₂ y (σ y), hm₂ y y] at h1
        have hself : m₂ y * m₂ y = 0 := by linear_combination 2 * h1
        exact mul_self_eq_zero.mp hself
      exact hm_ne hm₂_0.symm
    have hm₂_ne : m₂ ≠ 0 := by
      intro h0
      subst h0
      have hm₁_0 : m₁ = 0 := by
        ext y
        have h1 := hf y (σ y)
        rw [hf_avg (y * σ y), hf_avg (σ (σ y) * y), hf_avg y, hf_avg (σ y), hσ y] at h1
        simp only [Pi.zero_apply, add_zero] at h1
        rw [hm₁ y (σ y), hm₁ y y] at h1
        have hself : m₁ y * m₁ y = 0 := by linear_combination 2 * h1
        exact mul_self_eq_zero.mp hself
      exact hm_ne hm₁_0
    let M : Type _ := {m : S → ℂ // IsSemigroupMultiplicative m ∧ m ≠ 0}
    let u₁ : M := ⟨m₁, hm₁, hm₁_ne⟩
    let u₂ : M := ⟨m₂, hm₂, hm₂_ne⟩
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hm_ne (congrArg Subtype.val h)
    have hli : LinearIndependent ℂ (fun u : M ↦ u.1) :=
      linearIndependent_isSemigroupMultiplicative Subtype.val_injective
        (fun u ↦ u.2.1) (fun u ↦ u.2.2)
    have hm₂_eq : m₂ = m₁ ∘ σ := by
      ext y
      let s : Finset M := insert u₁ {u₂}
      let coeff : M → ℂ := fun u ↦
        if u = u₁ then m₁ (σ y) - m₂ y else m₂ (σ y) - m₁ y
      have hsum : ∑ u ∈ s, coeff u • u.1 = 0 := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Finset.sum_pair hu_ne]
        simp only [coeff, ↓reduceIte, hu_ne.symm, u₁, u₂]
        have hxy := hf x y
        rw [hf_avg (x * y), hf_avg (σ y * x), hf_avg x, hf_avg y,
          hm₁ x y, hm₂ x y, hm₁ (σ y) x, hm₂ (σ y) x] at hxy
        linear_combination 2 * hxy
      have hc₁ := linearIndependent_iff'.mp hli s coeff hsum u₁ (Finset.mem_insert_self _ _)
      simp only [coeff, ↓reduceIte, u₁] at hc₁
      exact (sub_eq_zero.mp hc₁).symm
    refine ⟨m₁, hm₁, fun x ↦ ?_⟩
    rw [hf_avg x, hm₂_eq, Function.comp_apply]

end ClassicalClassification

section Witnesses

/-- **Positive Witness**: On the additive semigroup `Multiplicative ℕ`, the functions
`φ n = ((2 : ℂ) ^ Multiplicative.toAdd n - 1) / 2` and
`ψ n = ((2 : ℂ) ^ Multiplicative.toAdd n + 1) / 2` satisfy `IsSineAddition φ ψ` with `φ ≠ 0`. -/
theorem isSineAddition_add_nat_witness :
    ∃ φ ψ : Multiplicative ℕ → ℂ, φ ≠ 0 ∧ IsSineAddition φ ψ := by
  let φ : Multiplicative ℕ → ℂ := fun n ↦ ((2 : ℂ) ^ Multiplicative.toAdd n - 1) / 2
  let ψ : Multiplicative ℕ → ℂ := fun n ↦ ((2 : ℂ) ^ Multiplicative.toAdd n + 1) / 2
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 (Multiplicative.ofAdd 1)
    norm_num [φ] at h1
  · intro x y
    simp only [φ, ψ, toAdd_mul, pow_add]
    ring

/-- **Sharpness Witness**: When `φ = 0`, `IsSineAddition 0 ψ` holds for every function `ψ`,
including non-multiplicative functions, demonstrating that `φ ≠ 0` is essential in
`Function.IsSineAddition.exists_isSemigroupMultiplicative`. -/
theorem exists_isSineAddition_zero_not_multiplicative :
    ∃ ψ : Unit → ℂ,
      IsSineAddition (fun _ : Unit ↦ (0 : ℂ)) ψ ∧ ¬ IsSemigroupMultiplicative ψ := by
  refine ⟨fun _ ↦ 2, fun _ _ ↦ by ring, fun hmul ↦ ?_⟩
  have h := hmul () ()
  norm_num at h

end Witnesses

end Function
