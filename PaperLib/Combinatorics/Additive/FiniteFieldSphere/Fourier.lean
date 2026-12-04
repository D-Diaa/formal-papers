module

public import PaperLib.Combinatorics.Additive.FiniteFieldSphere.Basic
public import PaperLib.NumberTheory.Kloosterman.Defs

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import PaperLib.NumberTheory.Kloosterman.DiscriminantSum
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Discrete Fourier Analysis on Finite-Field Vector Spaces and Iosevich–Rudnev Bounds

Normalized discrete Fourier transform on `Fin d → F`, exact Kloosterman and Salié evaluations of
nondegenerate quadric Fourier transforms, Weil oscillation bounds, and the Iosevich–Rudnev single-
and multiple-radius sphere incidence bounds.

## Main definitions

* `PaperLib.FiniteFieldSphere.vecIndicator`: complex-valued indicator function of a finite subset
  of a type.
* `PaperLib.FiniteFieldSphere.quadricIndicator`: complex-valued indicator function of a level set
  `{x : Fin d → F | Q x = r}` of a quadratic form.
* `PaperLib.FiniteFieldSphere.vecFourier`: normalized `d`-dimensional discrete Fourier transform
  on `Fin d → F` with respect to an additive character `ψ : AddChar F ℂ`.

## Main results

* `PaperLib.FiniteFieldSphere.sum_addChar_dotProduct`,
  `PaperLib.FiniteFieldSphere.vecFourier_inversion`,
  `PaperLib.FiniteFieldSphere.sum_vecFourier_mul_conj`,
  `PaperLib.FiniteFieldSphere.sum_norm_vecFourier_vecIndicator_sq`: additive character
  orthogonality, Fourier inversion, Plancherel's identity, and Parseval's identity for indicators.
* `PaperLib.FiniteFieldSphere.exists_vecFourier_quadricIndicator_of_even`,
  `PaperLib.FiniteFieldSphere.exists_vecFourier_quadricIndicator_of_odd`: exact Kloosterman-sum
  (`Even d`) and Salié-sum (`Odd d`) evaluations of quadric Fourier transforms.
* `PaperLib.FiniteFieldSphere.norm_vecFourier_quadricIndicator_sub_le`,
  `PaperLib.FiniteFieldSphere.norm_vecFourier_quadricIndicator_sub_sq_le`: uniform
  `2 * q ^ (-(d + 1) / 2)` Weil oscillation bound for nonzero-radius quadrics.
* `PaperLib.FiniteFieldSphere.sq_sub_sphereIncidences_le_iosevichRudnev`,
  `PaperLib.FiniteFieldSphere.abs_sphereIncidences_sub_le_iosevichRudnev`,
  `PaperLib.FiniteFieldSphere.sq_sub_sphereIncidences_le_iosevichRudnev_multipleRadii`,
  `PaperLib.FiniteFieldSphere.abs_sphereIncidences_sub_le_iosevichRudnev_multipleRadii`,
  `PaperLib.FiniteFieldSphere.abs_sphereIncidences_sub_le_iosevichRudnev_multipleRadii_zpow`:
  single- and multiple-radius Iosevich–Rudnev incidence bounds.

## References

* A. Iosevich and M. Rudnev, *Erdős distance problem in vector spaces over finite fields*,
  Trans. Amer. Math. Soc. 359 (2007), 6127–6142.
* D. Hart, A. Iosevich, D. Koh, and M. Rudnev, *Averages over hyperplanes, sum-product theory in
  vector spaces over finite fields and the Erdős–Falconer distance conjecture*, Trans. Amer. Math.
  Soc. 363 (2011), 3255–3275 (published electronically 2010).
* A. Iosevich and D. Koh, *Extension theorems for the Fourier transform associated with
  nondegenerate quadratic surfaces in vector spaces over finite fields*, Illinois J. Math. 52
  (2008), 611–628.
* J. Chapman, M. B. Erdoğan, D. Hart, A. Iosevich, and D. Koh, *Pinned distance sets,
  k-simplices, Wolff's exponent in finite fields and sum-product estimates*, Math. Z. 271 (2012),
  63–93 (published electronically 2011).
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, 2004.
-/

public section

namespace PaperLib.FiniteFieldSphere

open Finset Matrix

/-! ### 1. Vector indicators and normalized discrete Fourier transform -/

section Indicators

variable {α : Type*} [DecidableEq α]

/-- Complex-valued indicator function `1_A : α → ℂ` of a finite subset `A : Finset α`, taking value
`1` on `A` and `0` outside `A`. -/
noncomputable def vecIndicator (A : Finset α) (x : α) : ℂ := if x ∈ A then 1 else 0

/-- Defining `if`-expression for `PaperLib.FiniteFieldSphere.vecIndicator`. -/
theorem vecIndicator_def (A : Finset α) (x : α) :
    vecIndicator A x = if x ∈ A then 1 else 0 := by rfl

@[simp, grind =] theorem vecIndicator_of_mem {A : Finset α} {x : α} (hx : x ∈ A) :
    vecIndicator A x = 1 := by rw [vecIndicator_def]; exact ite_eq_left hx

@[simp, grind =] theorem vecIndicator_of_not_mem {A : Finset α} {x : α} (hx : x ∉ A) :
    vecIndicator A x = 0 := by rw [vecIndicator_def]; exact ite_eq_right hx

/-- Indicator of the empty `Finset` vanishes identically. -/
@[grind =] theorem vecIndicator_empty (x : α) : vecIndicator (∅ : Finset α) x = 0 := by simp

@[simp, grind =] theorem conj_vecIndicator (A : Finset α) (x : α) :
    starRingEnd ℂ (vecIndicator A x) = vecIndicator A x := by by_cases hx : x ∈ A <;> simp [hx]

@[simp, grind =] theorem norm_vecIndicator_sq (A : Finset α) (x : α) :
    ‖vecIndicator A x‖ ^ 2 = if x ∈ A then 1 else 0 := by by_cases hx : x ∈ A <;> simp [hx]

/-- Summing `vecIndicator A` over a finite ambient type yields the cardinality of `A`. -/
@[simp, grind =] theorem sum_vecIndicator [Fintype α] (A : Finset α) :
    ∑ x : α, vecIndicator A x = A.card := by simp [vecIndicator_def]

end Indicators

section QuadricIndicator

variable {F : Type*} [CommSemiring F] [DecidableEq F] {d : ℕ}

/-- Complex-valued indicator function `1_{Q = r} : (Fin d → F) → ℂ` of the level set
`{x : Fin d → F | Q x = r}` of a quadratic form `Q` at scalar `r : F`. -/
noncomputable def quadricIndicator (Q : QuadraticForm F (Fin d → F)) (r : F) (x : Fin d → F) : ℂ :=
  if Q x = r then 1 else 0

/-- Defining `if`-expression for `PaperLib.FiniteFieldSphere.quadricIndicator`. -/
theorem quadricIndicator_def (Q : QuadraticForm F (Fin d → F)) (r : F) (x : Fin d → F) :
    quadricIndicator Q r x = if Q x = r then 1 else 0 := by rfl

@[simp, grind =] theorem quadricIndicator_of_eq {Q : QuadraticForm F (Fin d → F)} {r : F}
    {x : Fin d → F} (hx : Q x = r) : quadricIndicator Q r x = 1 := by
  rw [quadricIndicator_def]; exact ite_eq_left hx

@[simp, grind =] theorem quadricIndicator_of_ne {Q : QuadraticForm F (Fin d → F)} {r : F}
    {x : Fin d → F} (hx : Q x ≠ r) : quadricIndicator Q r x = 0 := by
  rw [quadricIndicator_def]; exact ite_eq_right hx

@[simp, grind =] theorem conj_quadricIndicator (Q : QuadraticForm F (Fin d → F)) (r : F)
    (x : Fin d → F) : starRingEnd ℂ (quadricIndicator Q r x) = quadricIndicator Q r x := by
  by_cases hx : Q x = r <;> simp [hx]

/-- Over a finite semiring `F`, `quadricIndicator Q r` agrees with `vecIndicator` of the filtered
level set `{x : Fin d → F | Q x = r}`. -/
theorem quadricIndicator_eq_vecIndicator [Fintype F] (Q : QuadraticForm F (Fin d → F)) (r : F) :
    quadricIndicator Q r = vecIndicator (Finset.univ.filter fun x : Fin d → F ↦ Q x = r) := by
  ext x; by_cases hx : Q x = r <;> simp [hx]

/-- Pointwise evaluation bridge between `quadricIndicator Q r x` and `vecIndicator`. -/
theorem quadricIndicator_apply_eq_vecIndicator [Fintype F] (Q : QuadraticForm F (Fin d → F))
    (r : F) (x : Fin d → F) :
    quadricIndicator Q r x = vecIndicator (Finset.univ.filter fun y : Fin d → F ↦ Q y = r) x :=
  congrFun (quadricIndicator_eq_vecIndicator Q r) x

end QuadricIndicator

section VecFourier

variable {F : Type*} [CommRing F] [Fintype F] {d : ℕ}

/-- Normalized `d`-dimensional discrete Fourier transform on `Fin d → F` with respect to an
additive character `ψ : AddChar F ℂ`:
`vecFourier ψ f m = (|F| ^ d)⁻¹ * ∑ x : Fin d → F, f x * ψ (-(x ⬝ᵥ m))`. -/
noncomputable def vecFourier (ψ : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * ψ (-(x ⬝ᵥ m))

/-- Defining formula for `PaperLib.FiniteFieldSphere.vecFourier`. -/
theorem vecFourier_def (ψ : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) :
    vecFourier ψ f m =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * ψ (-(x ⬝ᵥ m)) := by rfl

@[simp, grind =] theorem vecFourier_zero (ψ : AddChar F ℂ) (m : Fin d → F) :
    vecFourier ψ (0 : (Fin d → F) → ℂ) m = 0 := by simp [vecFourier_def]

@[simp, grind =] theorem vecFourier_add (ψ : AddChar F ℂ) (f g : (Fin d → F) → ℂ)
    (m : Fin d → F) : vecFourier ψ (f + g) m = vecFourier ψ f m + vecFourier ψ g m := by
  simp only [vecFourier_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp, grind =] theorem vecFourier_sub (ψ : AddChar F ℂ) (f g : (Fin d → F) → ℂ)
    (m : Fin d → F) : vecFourier ψ (f - g) m = vecFourier ψ f m - vecFourier ψ g m := by
  simp only [vecFourier_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

@[simp, grind =] theorem vecFourier_smul (ψ : AddChar F ℂ) (c : ℂ) (f : (Fin d → F) → ℂ)
    (m : Fin d → F) : vecFourier ψ (c • f) m = c * vecFourier ψ f m := by
  simp only [vecFourier_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- At zero frequency `m = 0`, `vecFourier ψ f 0` is the normalized average of `f`. -/
theorem vecFourier_apply_zero (ψ : AddChar F ℂ) (f : (Fin d → F) → ℂ) :
    vecFourier ψ f 0 = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x := by
  simp [vecFourier_def]

/-- At zero frequency `m = 0`, `vecFourier ψ (vecIndicator A) 0 = |A| / |F| ^ d`. -/
@[simp, grind =] theorem vecFourier_vecIndicator_zero [DecidableEq F] (ψ : AddChar F ℂ)
    (A : Finset (Fin d → F)) :
    vecFourier ψ (vecIndicator A) 0 = ((Fintype.card F : ℂ) ^ d)⁻¹ * (A.card : ℂ) := by
  rw [vecFourier_apply_zero, sum_vecIndicator]

/-- Complex conjugation of `vecFourier`: `conj (vecFourier ψ f m)` replaces `f` by `conj ∘ f` and
negates the frequency `m`. -/
theorem conj_vecFourier (ψ : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) :
    starRingEnd ℂ (vecFourier ψ f m) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, starRingEnd ℂ (f x) * ψ (x ⬝ᵥ m) := by
  rw [vecFourier_def, map_mul, map_inv₀, map_pow, map_natCast, map_sum]
  exact congrArg (((Fintype.card F : ℂ) ^ d)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ by
    rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg])

/-- Norm invariance `‖vecFourier ψ (vecIndicator A) (-m)‖ = ‖vecFourier ψ (vecIndicator A) m‖` for
real-valued indicators. -/
theorem norm_vecFourier_vecIndicator_neg [DecidableEq F] (ψ : AddChar F ℂ)
    (A : Finset (Fin d → F)) (m : Fin d → F) :
    ‖vecFourier ψ (vecIndicator A) (-m)‖ = ‖vecFourier ψ (vecIndicator A) m‖ := by
  have hconj : starRingEnd ℂ (vecFourier ψ (vecIndicator A) m) =
      vecFourier ψ (vecIndicator A) (-m) := by
    rw [conj_vecFourier, vecFourier_def]; simp [dotProduct_neg]
  rw [← hconj, Complex.norm_conj]

end VecFourier

/-! ### 2. Fourier inversion, Plancherel, and Parseval identities -/

section FourierInversion

variable {F : Type*} [CommRing F] [Fintype F] {d : ℕ} {ψ : AddChar F ℂ}

/-- Orthogonality of additive characters on `Fin d → F`: for a primitive additive character `ψ`,
`∑ m : Fin d → F, ψ (y ⬝ᵥ m)` equals `|F| ^ d` when `y = 0` and `0` otherwise. -/
theorem sum_addChar_dotProduct [DecidableEq F] (hψ : ψ.IsPrimitive) (y : Fin d → F) :
    ∑ m : Fin d → F, ψ (y ⬝ᵥ m) = if y = 0 then (Fintype.card F : ℂ) ^ d else 0 := by
  simpa [Fintype.card_fin] using AddChar.sum_apply_dotProduct hψ y

/-- **Fourier inversion on `Fin d → F`**: for a primitive additive character `ψ` on a finite
commutative ring `F`, `∑ m : Fin d → F, vecFourier ψ f m * ψ (m ⬝ᵥ x) = f x`. -/
theorem vecFourier_inversion (hψ : ψ.IsPrimitive) (f : (Fin d → F) → ℂ) (x : Fin d → F) :
    ∑ m : Fin d → F, vecFourier ψ f m * ψ (m ⬝ᵥ x) = f x := by
  classical
  have hq0 : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hexpand : (∑ m : Fin d → F, vecFourier ψ f m * ψ (m ⬝ᵥ x)) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y * ∑ m : Fin d → F, ψ ((x - y) ⬝ᵥ m) := by
    simp_rw [vecFourier_def, mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact congrArg (f y * ·) (Finset.sum_congr rfl fun m _ ↦ by
      rw [← ψ.map_add_eq_mul, dotProduct_comm m x, sub_dotProduct]; exact congrArg ψ (by ring))
  rw [hexpand]; simp_rw [sum_addChar_dotProduct hψ]
  have hsub (y : Fin d → F) : (x - y = 0) ↔ (y = x) := sub_eq_zero.trans eq_comm
  simp_rw [hsub, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; field_simp [hq0]

/-- **Plancherel's identity on `Fin d → F`**: for a primitive additive character `ψ`,
`∑ m, vecFourier ψ f m * conj (vecFourier ψ g m) = (|F| ^ d)⁻¹ * ∑ x, f x * conj (g x)`. -/
theorem sum_vecFourier_mul_conj (hψ : ψ.IsPrimitive) (f g : (Fin d → F) → ℂ) :
    ∑ m : Fin d → F, vecFourier ψ f m * starRingEnd ℂ (vecFourier ψ g m) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * starRingEnd ℂ (g x) := by
  simp_rw [conj_vecFourier]
  have hpull (m : Fin d → F) :
      vecFourier ψ f m * (((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ x : Fin d → F, starRingEnd ℂ (g x) * ψ (x ⬝ᵥ m)) =
        ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ x : Fin d → F, starRingEnd ℂ (g x) * (vecFourier ψ f m * ψ (m ⬝ᵥ x)) := by
    rw [← mul_assoc, mul_comm (vecFourier ψ f m), mul_assoc, Finset.mul_sum]
    exact congrArg (((Fintype.card F : ℂ) ^ d)⁻¹ * ·)
      (Finset.sum_congr rfl fun x _ ↦ by rw [dotProduct_comm x m]; ring)
  simp_rw [hpull, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [← Finset.mul_sum, vecFourier_inversion hψ f x, mul_comm]

/-- **Parseval's identity** for complex-valued functions on `Fin d → F`. -/
theorem sum_norm_vecFourier_sq (hψ : ψ.IsPrimitive) (f : (Fin d → F) → ℂ) :
    ∑ m : Fin d → F, ‖vecFourier ψ f m‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ 2 := by
  have hC := sum_vecFourier_mul_conj hψ f f; simp_rw [Complex.mul_conj'] at hC
  exact Complex.ofReal_injective (by push_cast; exact hC)

/-- **Parseval's identity for set indicators**: for every `A : Finset (Fin d → F)` and primitive
additive character `ψ`, `∑ m, ‖vecFourier ψ (vecIndicator A) m‖ ^ 2 = |A| / |F| ^ d`. -/
theorem sum_norm_vecFourier_vecIndicator_sq [DecidableEq F] (hψ : ψ.IsPrimitive)
    (A : Finset (Fin d → F)) :
    ∑ m : Fin d → F, ‖vecFourier ψ (vecIndicator A) m‖ ^ 2 =
      (A.card : ℝ) / (Fintype.card F : ℝ) ^ d := by
  rw [sum_norm_vecFourier_sq hψ]; simp [div_eq_inv_mul]

end FourierInversion

/-! ### 3. Exact Kloosterman and Salié evaluation of quadric transforms -/

section QuadricFourierEval

private noncomputable def quadCharC (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

private lemma quadCharC_ne_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : quadCharC F ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)

private lemma sum_addChar_sq_eq_gaussSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ∑ y : F, ψ (y ^ 2) = gaussSum (quadCharC F) ψ := by
  have hsum0 : ∑ a : F, ψ a = 0 := by simpa using AddChar.sum_mulShift 1 hψ
  have h1 := TauCeti.sum_comp_mul_sq (F := F) hF (a := (1 : F)) one_ne_zero (fun a ↦ ψ a)
  simp only [one_mul, zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, Finset.sum_add_distrib,
    hsum0, zero_add] at h1
  rw [h1, gaussSum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma sum_addChar_linQuad_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) (c : F) :
    ∑ y : F, ψ (a * y ^ 2 + c * y) =
      ψ (-(c ^ 2 * (4 * a)⁻¹)) * (quadraticChar F a : ℂ) * gaussSum (quadCharC F) ψ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  let s : F := c * (2 * a)⁻¹
  have hs_sq (y : F) : a * y ^ 2 + c * y = -(c ^ 2 * (4 * a)⁻¹) + a * (y + s) ^ 2 := by
    dsimp only [s]; field_simp [h2, h4, ha]; ring
  have hreidx : ∑ y : F, ψ (a * (y + s) ^ 2) = ∑ z : F, ψ (a * z ^ 2) :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ ↦ rfl
  simp_rw [hs_sq, ψ.map_add_eq_mul, ← Finset.mul_sum, hreidx,
    TauCeti.sum_addChar_mul_sq hF hψ ha, sum_addChar_sq_eq_gaussSum hF hψ, mul_assoc]

private lemma addChar_sum_eq_prod {F : Type*} [CommRing F] {ι : Type*} (ψ : AddChar F ℂ)
    (s : Finset ι) (g : ι → F) : ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, ψ.map_zero_eq_one]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, ψ.map_add_eq_mul, ih]

private lemma exists_vecFourier_quadricIndicator_raw {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {d : ℕ}
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (r : F) (m : Fin d → F) :
    ∃ (ε : ℤ) (b : F), (ε = 1 ∨ ε = -1) ∧
      vecFourier ψ (quadricIndicator Q r) m =
        (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) +
          ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ * (ε : ℂ) * gaussSum (quadCharC F) ψ ^ d *
            ∑ u : Fˣ, (quadraticChar F (-(u : F)) : ℂ) ^ d * ψ (r * (u : F) + b * ↑u⁻¹) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdet : Q.toMatrix'.det ≠ 0 := (nondegenerate_iff_discr'_ne_zero Q).mp hQ
  obtain ⟨P, w, hP, hPQP⟩ := Q.isSymm_toMatrix'.exists_isUnit_transpose_mul_mul_eq_diagonal
  have hPdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
  have hw_prod : ∏ i, w i ≠ 0 := by
    have hdet_eq : ∏ i, w i = P.det ^ 2 * Q.toMatrix'.det := by
      rw [← Matrix.det_diagonal, ← hPQP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [hdet_eq]; exact mul_ne_zero (pow_ne_zero 2 hPdet) hdet
  have hw_ne (i : Fin d) : w i ≠ 0 := Finset.prod_ne_zero_iff.mp hw_prod i (Finset.mem_univ i)
  let c : Fin d → F := m ᵥ* P
  let b : F := ∑ i : Fin d, c i ^ 2 * (4 * w i)⁻¹
  let ε : ℤ := quadraticChar F (∏ i : Fin d, w i)
  refine ⟨ε, b, quadraticChar_dichotomy hw_prod, ?_⟩
  have hind (x : Fin d → F) :
      quadricIndicator Q r x = (Fintype.card F : ℂ)⁻¹ * ∑ t : F, ψ (t * (r - Q x)) := by
    have hsum := AddChar.sum_mulShift (r - Q x) hψ (R' := ℂ)
    rw [quadricIndicator_def]
    by_cases hQx : Q x = r
    · have hsub0 : r - Q x = 0 := sub_eq_zero.mpr hQx.symm
      rw [ite_eq_left hQx]; rw [ite_eq_left hsub0] at hsum; rw [hsum, inv_mul_cancel₀ hq_ne]
    · have hne : r - Q x ≠ 0 := sub_ne_zero.mpr (Ne.symm hQx)
      rw [ite_eq_right hQx]; rw [ite_eq_right hne, Nat.cast_zero] at hsum; rw [hsum, mul_zero]
  have hfourier : vecFourier ψ (quadricIndicator Q r) m = ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ *
      ∑ t : F, ∑ x : Fin d → F, ψ (t * (r - Q x) - x ⬝ᵥ m) := by
    rw [vecFourier_def]
    have hterm (x : Fin d → F) : quadricIndicator Q r x * ψ (-(x ⬝ᵥ m)) =
        (Fintype.card F : ℂ)⁻¹ * ∑ t : F, ψ (t * (r - Q x) - x ⬝ᵥ m) := by
      rw [hind x, mul_assoc, Finset.sum_mul]
      exact congrArg ((Fintype.card F : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ by
        rw [← ψ.map_add_eq_mul]; exact congrArg ψ (sub_eq_add_neg _ _).symm)
    simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm, pow_succ, mul_inv, ← mul_assoc]
  rw [hfourier, Fintype.sum_eq_zero_add_sum_units
    (fun t : F ↦ ∑ x : Fin d → F, ψ (t * (r - Q x) - x ⬝ᵥ m))]
  have ht0 : ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ * ∑ x : Fin d → F, ψ (0 * (r - Q x) - x ⬝ᵥ m) =
      if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0 := by
    have hpt (x : Fin d → F) : ψ (0 * (r - Q x) - x ⬝ᵥ m) = ψ ((-m) ⬝ᵥ x) := by
      rw [zero_mul, zero_sub, dotProduct_comm x m, neg_dotProduct]
    simp_rw [hpt, sum_addChar_dotProduct hψ, neg_eq_zero]
    split_ifs with hm
    · rw [pow_succ]; have hqd_ne := pow_ne_zero d hq_ne; field_simp [hq_ne, hqd_ne]
    · rw [mul_zero]
  have hunit (u : Fˣ) : (∑ x : Fin d → F, ψ ((u : F) * (r - Q x) - x ⬝ᵥ m)) =
      (ε : ℂ) * gaussSum (quadCharC F) ψ ^ d *
        ((quadraticChar F (-(u : F)) : ℂ) ^ d * ψ (r * (u : F) + b * ↑u⁻¹)) := by
    have hbij_P : (∑ x : Fin d → F, ψ ((u : F) * (r - Q x) - x ⬝ᵥ m)) =
        ∑ y : Fin d → F, ψ ((u : F) * r + ∑ i : Fin d, (-(u : F) * w i * y i ^ 2 - c i * y i)) := by
      refine (Fintype.sum_bijective P.mulVec
        ⟨Matrix.mulVec_injective_of_isUnit hP, Matrix.mulVec_surjective_iff_isUnit.mpr hP⟩
        _ _ fun y ↦ ?_).symm
      have hQy : Q (P *ᵥ y) = ∑ i : Fin d, w i * y i ^ 2 := by
        rw [← dotProduct_toMatrix'_mulVec]
        have hcongr : y ⬝ᵥ (Pᵀ * Q.toMatrix' * P) *ᵥ y = (P *ᵥ y) ⬝ᵥ Q.toMatrix' *ᵥ (P *ᵥ y) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose]
        rw [← hcongr, hPQP]; simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hlin : (P *ᵥ y) ⬝ᵥ m = ∑ i : Fin d, c i * y i := by
        dsimp only [c]; rw [dotProduct_comm (P *ᵥ y) m, Matrix.dotProduct_mulVec, dotProduct]
      rw [hQy, hlin]; refine congrArg ψ ?_; rw [mul_sub, Finset.mul_sum]
      have hcomb : ∑ i : Fin d, (-(u : F) * w i * y i ^ 2 - c i * y i) =
          -(∑ i : Fin d, (u : F) * (w i * y i ^ 2)) - ∑ i : Fin d, c i * y i := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcomb]; ring
    have hsplit_r : (∑ y : Fin d → F,
          ψ ((u : F) * r + ∑ i : Fin d, (-(u : F) * w i * y i ^ 2 - c i * y i))) =
        ψ (r * (u : F)) * ∏ i : Fin d, ∑ t : F, ψ ((-(u : F) * w i) * t ^ 2 + (-c i) * t) := by
      have hpt (y : Fin d → F) :
          ψ ((u : F) * r + ∑ i : Fin d, (-(u : F) * w i * y i ^ 2 - c i * y i)) =
            ψ (r * (u : F)) * ∏ i : Fin d, ψ ((-(u : F) * w i) * y i ^ 2 + (-c i) * y i) := by
        rw [ψ.map_add_eq_mul, mul_comm (u : F) r, addChar_sum_eq_prod]
        exact congrArg (ψ (r * (u : F)) * ·)
          (Finset.prod_congr rfl fun i _ ↦ congrArg ψ (by ring))
      simp_rw [hpt, ← Finset.mul_sum]
      exact congrArg (ψ (r * (u : F)) * ·) (Fintype.prod_sum (fun (i : Fin d) (t : F) ↦
        ψ ((-(u : F) * w i) * t ^ 2 + (-c i) * t))).symm
    have hfactor (i : Fin d) : (∑ t : F, ψ ((-(u : F) * w i) * t ^ 2 + (-c i) * t)) =
        ψ (c i ^ 2 * (4 * w i)⁻¹ * ↑u⁻¹) * (quadraticChar F (-(u : F)) : ℂ) *
          (quadraticChar F (w i) : ℂ) * gaussSum (quadCharC F) ψ := by
      have ha_ne : -(u : F) * w i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr u.ne_zero) (hw_ne i)
      rw [sum_addChar_linQuad_eq hF hψ ha_ne (-c i)]
      have hphase : -((-c i) ^ 2 * (4 * (-(u : F) * w i))⁻¹) = c i ^ 2 * (4 * w i)⁻¹ * ↑u⁻¹ := by
        have hu_inv : (u : F)⁻¹ = ↑u⁻¹ := (Units.val_inv_eq_inv_val u).symm
        have hwi := hw_ne i; have hu0 := u.ne_zero; rw [← hu_inv]; field_simp [h4, hwi, hu0]
      rw [hphase, map_mul (quadraticChar F), Int.cast_mul]; ring
    rw [hbij_P, hsplit_r]; simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_psi : (∏ i : Fin d, ψ (c i ^ 2 * (4 * w i)⁻¹ * ↑u⁻¹)) = ψ (b * ↑u⁻¹) := by
      rw [← addChar_sum_eq_prod, ← Finset.sum_mul]
    have hprod_w : (∏ i : Fin d, (quadraticChar F (w i) : ℂ)) = (ε : ℂ) := by
      dsimp only [ε]; rw [← Int.cast_prod, ← map_prod]
    rw [hprod_psi, hprod_w]
    have hpsi_comb : ψ (r * (u : F)) * ψ (b * ↑u⁻¹) = ψ (r * (u : F) + b * ↑u⁻¹) :=
      (ψ.map_add_eq_mul _ _).symm
    linear_combination (ε : ℂ) * gaussSum (quadCharC F) ψ ^ d *
      (quadraticChar F (-(u : F)) : ℂ) ^ d * hpsi_comb
  rw [mul_add, ht0]; congr 1; simp_rw [hunit, ← Finset.mul_sum, ← mul_assoc]

/-- **Exact Kloosterman evaluation of quadric Fourier transforms (`Even d`)**: over a finite field
`F` of odd characteristic with primitive additive character `ψ` and nondegenerate quadratic form
`Q` on `Fin d → F` with `Even d`, there exist `ε ∈ {1, -1}` and `b : F` expressing
`vecFourier ψ (quadricIndicator Q r) m` in terms of `AddChar.kloostermanSum ψ r b`. -/
theorem exists_vecFourier_quadricIndicator_of_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {d : ℕ}
    (hd : Even d) {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (r : F) (m : Fin d → F) :
    ∃ (ε : ℤ) (b : F), (ε = 1 ∨ ε = -1) ∧
      vecFourier ψ (quadricIndicator Q r) m =
        (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) +
          ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ * (ε : ℂ) *
            gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ ^ d *
            AddChar.kloostermanSum ψ r b := by
  obtain ⟨ε, b, hε, hraw⟩ := exists_vecFourier_quadricIndicator_raw hF hψ hQ r m
  obtain ⟨k, rfl⟩ := hd; refine ⟨ε, b, hε, ?_⟩
  rw [hraw, AddChar.kloostermanSum_def]; congr 1
  have hunit_sq (u : Fˣ) : (quadraticChar F (-(u : F)) : ℂ) ^ (k + k) = 1 := by
    rw [← two_mul, pow_mul, ← Int.cast_pow,
      quadraticChar_sq_one (neg_ne_zero.mpr u.ne_zero), Int.cast_one, one_pow]
  simp_rw [hunit_sq, one_mul]; rfl

/-- **Exact Salié evaluation of quadric Fourier transforms (`Odd d`)**: over a finite field `F` of
odd characteristic with primitive additive character `ψ` and nondegenerate quadratic form `Q` on
`Fin d → F` with `Odd d`, there exist `ε ∈ {1, -1}` and `b : F` expressing
`vecFourier ψ (quadricIndicator Q r) m` in terms of `AddChar.salieSum ψ r b`. -/
theorem exists_vecFourier_quadricIndicator_of_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {d : ℕ}
    (hd : Odd d) {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (r : F) (m : Fin d → F) :
    ∃ (ε : ℤ) (b : F), (ε = 1 ∨ ε = -1) ∧
      vecFourier ψ (quadricIndicator Q r) m =
        (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) +
          ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ * (ε : ℂ) *
            gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ ^ d *
            AddChar.salieSum ψ r b := by
  obtain ⟨ε₀, b, hε₀, hraw⟩ := exists_vecFourier_quadricIndicator_raw hF hψ hQ r m
  obtain ⟨k, rfl⟩ := hd
  let ε : ℤ := ε₀ * quadraticChar F (-1)
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hε₀ with h1 | h1 <;>
      rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F))) with h2 | h2 <;>
      simp [ε, h1, h2]
  refine ⟨ε, b, hε, ?_⟩; rw [hraw, AddChar.salieSum_eq_sum]; congr 1
  have hunit_odd (u : Fˣ) : (quadraticChar F (-(u : F)) : ℂ) ^ (2 * k + 1) =
      (quadraticChar F (-1) : ℂ) * (quadraticChar F (u : F) : ℂ) := by
    rw [pow_succ, pow_mul, ← Int.cast_pow,
      quadraticChar_sq_one (neg_ne_zero.mpr u.ne_zero), Int.cast_one, one_pow, one_mul,
      show -(u : F) = (-1 : F) * (u : F) by ring, map_mul, Int.cast_mul]
  simp_rw [hunit_odd, mul_assoc, ← Finset.mul_sum]; dsimp only [ε, quadCharC]; push_cast; ring

end QuadricFourierEval

/-! ### 4. Uniform Weil oscillation bound for quadrics -/

section WeilOscillation

/-- **Uniform Weil oscillation bound (squared norm form)**: for any nondegenerate quadratic form `Q`
over a finite field `F` of odd characteristic, primitive additive character `ψ`, nonzero radius
`r ≠ 0`, and frequency `m : Fin d → F`,
`‖vecFourier ψ (quadricIndicator Q r) m - (if m = 0 then |F|⁻¹ else 0)‖ ^ 2 ≤ 4 / |F| ^ (d + 1)`. -/
theorem norm_vecFourier_quadricIndicator_sub_sq_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {d : ℕ}
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) {r : F} (hr : r ≠ 0) (m : Fin d → F) :
    ‖vecFourier ψ (quadricIndicator Q r) m -
        (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)‖ ^ 2 ≤
      4 / (Fintype.card F : ℝ) ^ (d + 1) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hψ_ne : ψ ≠ 1 := AddChar.IsPrimitive.ne_one hψ
  have hg_norm : ‖gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ‖ = Real.sqrt q :=
    TauCeti.norm_gaussSum (quadCharC_ne_one hF) hψ
  have hbound : ‖vecFourier ψ (quadricIndicator Q r) m -
      (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)‖ ≤
      q⁻¹ ^ (d + 1) * Real.sqrt q ^ d * (2 * Real.sqrt q) := by
    rcases Nat.even_or_odd d with hd | hd
    · obtain ⟨ε, b, hε, heval⟩ := exists_vecFourier_quadricIndicator_of_even hF hψ hd hQ r m
      have hsub : vecFourier ψ (quadricIndicator Q r) m -
          (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) =
          ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ * (ε : ℂ) *
            gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ ^ d *
            AddChar.kloostermanSum ψ r b := by linear_combination heval
      have hε_norm : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
      rw [hsub, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hε_norm,
        mul_one, norm_pow, hg_norm, inv_pow]
      exact mul_le_mul_of_nonneg_left
        (AddChar.norm_kloostermanSum_le_two_mul_sqrt_card hψ_ne (Or.inl hr)) (by positivity)
    · obtain ⟨ε, b, hε, heval⟩ := exists_vecFourier_quadricIndicator_of_odd hF hψ hd hQ r m
      have hsub : vecFourier ψ (quadricIndicator Q r) m -
          (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) =
          ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ * (ε : ℂ) *
            gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ ^ d *
            AddChar.salieSum ψ r b := by linear_combination heval
      have hε_norm : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
      rw [hsub, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hε_norm,
        mul_one, norm_pow, hg_norm, inv_pow]
      exact mul_le_mul_of_nonneg_left
        (AddChar.norm_salieSum_le_two_mul_sqrt_card hF hψ_ne r b) (by positivity)
  have hsq_rhs : (q⁻¹ ^ (d + 1) * Real.sqrt q ^ d * (2 * Real.sqrt q)) ^ 2 = 4 / q ^ (d + 1) := by
    have h1 : (Real.sqrt q ^ d * Real.sqrt q) ^ 2 = q ^ (d + 1) := by
      rw [← pow_succ, ← pow_mul, mul_comm (d + 1) 2, pow_mul, Real.sq_sqrt hq_pos.le]
    calc (q⁻¹ ^ (d + 1) * Real.sqrt q ^ d * (2 * Real.sqrt q)) ^ 2
        = 4 * (q⁻¹ ^ (d + 1)) ^ 2 * (Real.sqrt q ^ d * Real.sqrt q) ^ 2 := by ring
      _ = 4 * (q ^ (d + 1))⁻¹ * (q ^ (d + 1))⁻¹ * q ^ (d + 1) := by rw [h1, inv_pow, sq]; ring
      _ = 4 / q ^ (d + 1) := by
          rw [mul_assoc (4 * (q ^ (d + 1))⁻¹), inv_mul_cancel₀ (pow_ne_zero _ hq_pos.ne'),
            mul_one, div_eq_mul_inv]
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq hsq_rhs

/-- **Uniform Weil oscillation bound for quadrics**: for any nondegenerate quadratic form `Q` over a
finite field `F` of odd characteristic, primitive additive character `ψ`, nonzero radius `r ≠ 0`,
and frequency `m : Fin d → F`,
`‖vecFourier ψ (quadricIndicator Q r) m - (if m = 0 then |F|⁻¹ else 0)‖` is at most
`2 * |F| ^ (-(d + 1) / 2)`. -/
theorem norm_vecFourier_quadricIndicator_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {d : ℕ}
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) {r : F} (hr : r ≠ 0) (m : Fin d → F) :
    ‖vecFourier ψ (quadricIndicator Q r) m -
        (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)‖ ≤
      2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) + 1) / 2)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsq := norm_vecFourier_quadricIndicator_sub_sq_le hF hψ hQ hr m
  have hrhs_sq : (2 * q ^ (-(((d : ℝ) + 1) / 2))) ^ 2 = 4 / q ^ (d + 1) := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast (q ^ _),
      ← Real.rpow_mul hq_pos.le]
    have hexp : -(((d : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = -((d + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg hq_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  rw [← hrhs_sq] at hsq; exact le_of_sq_le_sq hsq (by positivity)

end WeilOscillation

/-! ### 5. Iosevich–Rudnev single-radius and multiple-radii bounds -/

section IosevichRudnev

private noncomputable def fieldTraceAddChar (F : Type*) [Field F] [Fintype F] : AddChar F ℂ :=
  let p := ringChar F; let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : CharP F p := ringChar.charP F; FiniteField.traceAddChar p F

private lemma isPrimitive_fieldTraceAddChar (F : Type*) [Field F] [Fintype F] :
    (fieldTraceAddChar F).IsPrimitive := by
  let p := ringChar F; let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : CharP F p := ringChar.charP F; exact FiniteField.isPrimitive_traceAddChar p F

private lemma abs_le_two_mul_sqrt_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ 4 * y) :
    |x| ≤ 2 * Real.sqrt y := by
  have hrhs_sq : (2 * Real.sqrt y) ^ 2 = 4 * y := by rw [mul_pow, Real.sq_sqrt hy]; ring
  rw [← sq_abs, ← hrhs_sq] at h; exact le_of_sq_le_sq h (by positivity)

private lemma sub_sphereIncidences_eq_fourier_sum {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {d : ℕ}
    {Q : QuadraticForm F (Fin d → F)} {r : F} (P : Finset (Fin d → F))
    (S : Finset (AffineSphere Q)) (hS : ∀ s ∈ S, s.radius = r) :
    (((sphereIncidences P S : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ) : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F, vecFourier ψ (vecIndicator P) (-m) *
          vecFourier ψ (vecIndicator (S.image AffineSphere.center)) m *
          (vecFourier ψ (quadricIndicator Q r) m -
            if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) := by
  set C : Finset (Fin d → F) := S.image AffineSphere.center
  have hqd_ne : (Fintype.card F : ℂ) ^ d ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hinj : Set.InjOn AffineSphere.center (S : Set (AffineSphere Q)) :=
    fun s₁ hs₁ s₂ hs₂ hc ↦ AffineSphere.ext hc ((hS s₁ hs₁).trans (hS s₂ hs₂).symm)
  have hcardC : C.card = S.card := Finset.card_image_of_injOn hinj
  have hincC : (sphereIncidences P S : ℂ) = ∑ x ∈ P, ∑ c ∈ C, quadricIndicator Q r (x - c) := by
    rw [sphereIncidences_def, Nat.cast_sum, Finset.sum_comm]
    dsimp only [C]; rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxs : x ∈ s
    · simp [hxs, ((AffineSphere.mem_iff s x).mp hxs).trans (hS s hs)]
    · have hQne : Q (x - s.center) ≠ r := fun h ↦
        hxs ((AffineSphere.mem_iff s x).mpr (h.trans (hS s hs).symm))
      simp [hxs, hQne]
  have hfull_sum : (sphereIncidences P S : ℂ) =
      ∑ x : Fin d → F, ∑ c : Fin d → F,
        vecIndicator P x * vecIndicator C c * quadricIndicator Q r (x - c) := by
    rw [hincC]
    have h1 (x : Fin d → F) :
        (∑ c : Fin d → F, vecIndicator P x * vecIndicator C c * quadricIndicator Q r (x - c)) =
          vecIndicator P x * ∑ c ∈ C, quadricIndicator Q r (x - c) := by
      rw [← Finset.sum_subset (Finset.subset_univ C), Finset.mul_sum]
      · exact Finset.sum_congr rfl fun c hc ↦ by rw [vecIndicator_of_mem hc, mul_one]
      · intro c _ hc; rw [vecIndicator_of_not_mem hc, mul_zero, zero_mul]
    simp_rw [h1]; rw [← Finset.sum_subset (Finset.subset_univ P)]
    · exact Finset.sum_congr rfl fun x hx ↦ by rw [vecIndicator_of_mem hx, one_mul]
    · intro x _ hx; rw [vecIndicator_of_not_mem hx, zero_mul]
  have hconv : (sphereIncidences P S : ℂ) = (Fintype.card F : ℂ) ^ (2 * d) *
      ∑ m : Fin d → F, vecFourier ψ (vecIndicator P) (-m) *
        vecFourier ψ (vecIndicator C) m * vecFourier ψ (quadricIndicator Q r) m := by
    rw [hfull_sum]
    have hinv (x c : Fin d → F) :
        vecIndicator P x * vecIndicator C c * quadricIndicator Q r (x - c) =
          ∑ m : Fin d → F, vecFourier ψ (quadricIndicator Q r) m *
            ((vecIndicator P x * ψ (-(x ⬝ᵥ (-m)))) * (vecIndicator C c * ψ (-(c ⬝ᵥ m)))) := by
      rw [← vecFourier_inversion hψ (quadricIndicator Q r) (x - c), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show ψ (m ⬝ᵥ (x - c)) = ψ (-(x ⬝ᵥ (-m))) * ψ (-(c ⬝ᵥ m)) by
        rw [← ψ.map_add_eq_mul, dotProduct_sub, dotProduct_neg, neg_neg, dotProduct_comm m x,
          dotProduct_comm m c, sub_eq_add_neg]]; ring
    simp_rw [hinv]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfact_m : (∑ x : Fin d → F, ∑ c : Fin d → F,
          vecFourier ψ (quadricIndicator Q r) m *
            ((vecIndicator P x * ψ (-(x ⬝ᵥ (-m)))) * (vecIndicator C c * ψ (-(c ⬝ᵥ m))))) =
        vecFourier ψ (quadricIndicator Q r) m *
          ((∑ x : Fin d → F, vecIndicator P x * ψ (-(x ⬝ᵥ (-m)))) *
            ∑ c : Fin d → F, vecIndicator C c * ψ (-(c ⬝ᵥ m))) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact_m, vecFourier_def ψ (vecIndicator P) (-m), vecFourier_def ψ (vecIndicator C) m,
      two_mul, pow_add]; field_simp [hqd_ne]
  have hspike : (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F, vecFourier ψ (vecIndicator P) (-m) * vecFourier ψ (vecIndicator C) m *
          (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) =
      (Fintype.card F : ℂ)⁻¹ * (P.card : ℂ) * (S.card : ℂ) := by
    simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_zero,
      vecFourier_vecIndicator_zero, hcardC, two_mul, pow_add]; field_simp [hqd_ne]
  push_cast; rw [hconv, ← hspike, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg ((Fintype.card F : ℂ) ^ (2 * d) * ·) (Finset.sum_congr rfl fun m _ ↦ by ring)

private theorem sq_sub_sphereIncidences_le_iosevichRudnev_zpow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ} {Q : QuadraticForm F (Fin d → F)}
    (hQ : Q.Nondegenerate) {r : F} (hr : r ≠ 0) (P : Finset (Fin d → F))
    (S : Finset (AffineSphere Q)) (hS : ∀ s ∈ S, s.radius = r) :
    ((sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)) ^ 2 ≤
      4 * (Fintype.card F : ℝ) ^ ((d : ℤ) - 1) * (P.card : ℝ) * (S.card : ℝ) := by
  let ψ : AddChar F ℂ := fieldTraceAddChar F
  have hψ : ψ.IsPrimitive := isPrimitive_fieldTraceAddChar F
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set C : Finset (Fin d → F) := S.image AffineSphere.center
  have hcardC : C.card = S.card := Finset.card_image_of_injOn
    (fun s₁ hs₁ s₂ hs₂ hc ↦ AffineSphere.ext hc ((hS s₁ hs₁).trans (hS s₂ hs₂).symm))
  set E : ℂ := ∑ m : Fin d → F,
    vecFourier ψ (vecIndicator P) (-m) * vecFourier ψ (vecIndicator C) m *
      (vecFourier ψ (quadricIndicator Q r) m - if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)
  set M : ℝ := ∑ m : Fin d → F, ‖vecFourier ψ (vecIndicator P) (-m)‖ *
    ‖vecFourier ψ (vecIndicator C) m‖
  have hsum_le : ‖E‖ ≤ (2 * q ^ (-(((d : ℝ) + 1) / 2))) * M := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [norm_mul, norm_mul, mul_comm (2 * q ^ (-(((d : ℝ) + 1) / 2)))]
    exact mul_le_mul_of_nonneg_left
      (norm_vecFourier_quadricIndicator_sub_le hF hψ hQ hr m) (by positivity)
  have hcs : M ^ 2 ≤ ((P.card : ℝ) / q ^ d) * ((S.card : ℝ) / q ^ d) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m : Fin d → F ↦ ‖vecFourier ψ (vecIndicator P) (-m)‖)
      (fun m : Fin d → F ↦ ‖vecFourier ψ (vecIndicator C) m‖)
    have hP : (∑ m : Fin d → F, ‖vecFourier ψ (vecIndicator P) (-m)‖ ^ 2) =
        (P.card : ℝ) / q ^ d := by
      simp_rw [norm_vecFourier_vecIndicator_neg]; exact sum_norm_vecFourier_vecIndicator_sq hψ P
    rwa [hP, sum_norm_vecFourier_vecIndicator_sq hψ C, hcardC] at h1
  set K : ℝ := q ^ (2 * d) * (2 * q ^ (-(((d : ℝ) + 1) / 2)))
  have habs_sq : ((sphereIncidences P S : ℝ) - q⁻¹ * (P.card : ℝ) * (S.card : ℝ)) ^ 2 ≤
      K ^ 2 * (((P.card : ℝ) / q ^ d) * ((S.card : ℝ) / q ^ d)) := by
    rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real,
      sub_sphereIncidences_eq_fourier_sum hψ P S hS, norm_mul, norm_pow, Complex.norm_natCast]
    have hle1 : q ^ (2 * d) * ‖E‖ ≤ K * M := by
      dsimp only [K]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hle2 : (q ^ (2 * d) * ‖E‖) ^ 2 ≤ K ^ 2 * M ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hle1 2
    exact hle2.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg K))
  refine habs_sq.trans_eq ?_; dsimp only [K]
  have hw_sq : (2 * q ^ (-(((d : ℝ) + 1) / 2))) ^ 2 = 4 * (q ^ (d + 1))⁻¹ := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast (q ^ _),
      ← Real.rpow_mul hq_pos.le]
    have hexp : -(((d : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = -((d + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
  rw [mul_pow, hw_sq]
  have hqd_ne : q ^ d ≠ 0 := pow_ne_zero d hq_pos.ne'
  have hq_ne : q ≠ 0 := hq_pos.ne'
  rw [zpow_sub₀ hq_ne, zpow_natCast, zpow_one, div_eq_mul_inv, pow_succ q d,
    show 2 * d = d + d by ring, pow_add q d d]
  field_simp [hqd_ne, hq_ne]

/-- **Iosevich–Rudnev single-radius incidence bound (squared form)**: for `1 ≤ d`, a nondegenerate
quadratic form `Q` over a finite field `F` of odd characteristic, and spheres `S` of common nonzero
radius `r ≠ 0`, `(I(P, S) - |F|⁻¹ * |P| * |S|) ^ 2 ≤ 4 * |F| ^ (d - 1) * |P| * |S|`. -/
theorem sq_sub_sphereIncidences_le_iosevichRudnev {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ} (hd : 1 ≤ d)
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) {r : F} (hr : r ≠ 0)
    (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q)) (hS : ∀ s ∈ S, s.radius = r) :
    ((sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)) ^ 2 ≤
      4 * (Fintype.card F : ℝ) ^ (d - 1) * (P.card : ℝ) * (S.card : ℝ) := by
  have hz := sq_sub_sphereIncidences_le_iosevichRudnev_zpow hF hQ hr P S hS
  rwa [show ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) by omega, zpow_natCast] at hz

/-- **Iosevich–Rudnev single-radius incidence bound**: for `1 ≤ d`, a nondegenerate quadratic form
`Q` over a finite field `F` of odd characteristic, and spheres `S` of common nonzero radius `r ≠ 0`,
`|I(P, S) - |F|⁻¹ * |P| * |S|| ≤ 2 * √(|F| ^ (d - 1) * |P| * |S|)`. -/
theorem abs_sphereIncidences_sub_le_iosevichRudnev {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ} (hd : 1 ≤ d)
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) {r : F} (hr : r ≠ 0)
    (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q)) (hS : ∀ s ∈ S, s.radius = r) :
    |(sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| ≤
      2 * Real.sqrt ((Fintype.card F : ℝ) ^ (d - 1) * (P.card : ℝ) * (S.card : ℝ)) := by
  refine abs_le_two_mul_sqrt_of_sq_le (by positivity) ?_
  simpa only [mul_assoc] using sq_sub_sphereIncidences_le_iosevichRudnev hF hd hQ hr P S hS

private theorem sq_sub_sphereIncidences_le_iosevichRudnev_multipleRadii_zpow {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ}
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) {R : Finset F}
    (hR : ∀ r ∈ R, r ≠ 0) (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q))
    (hS : ∀ s ∈ S, s.radius ∈ R) :
    ((sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)) ^ 2 ≤
      4 * (Fintype.card F : ℝ) ^ ((d : ℤ) - 1) * (R.card : ℝ) * (P.card : ℝ) * (S.card : ℝ) := by
  let fiber : F → Finset (AffineSphere Q) := fun r ↦ S.filter (fun s ↦ s.radius = r)
  have hcard_sum : (S.card : ℝ) = ∑ r ∈ R, ((fiber r).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := AffineSphere.radius) (s := S) (t := R)
      (fun s hs ↦ hS s hs)
  have hinc_sum : (sphereIncidences P S : ℝ) = ∑ r ∈ R, (sphereIncidences P (fiber r) : ℝ) := by
    have hnat : sphereIncidences P S = ∑ r ∈ R, sphereIncidences P (fiber r) := by
      simp_rw [sphereIncidences_def]
      exact (Finset.sum_fiberwise_of_maps_to (fun s hs ↦ hS s hs)
        (fun s ↦ (P.filter (fun x ↦ x ∈ s)).card)).symm
    exact_mod_cast hnat
  rw [show (sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ) =
      ∑ r ∈ R, ((sphereIncidences P (fiber r) : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * ((fiber r).card : ℝ)) by
    rw [hinc_sum, hcard_sum, Finset.mul_sum, Finset.sum_sub_distrib]]
  have hcs : (∑ r ∈ R, ((sphereIncidences P (fiber r) : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * ((fiber r).card : ℝ))) ^ 2 ≤
      (R.card : ℝ) * ∑ r ∈ R, ((sphereIncidences P (fiber r) : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * ((fiber r).card : ℝ)) ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ))
      (fun r ↦ (sphereIncidences P (fiber r) : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * ((fiber r).card : ℝ))
  have hfib_le := Finset.sum_le_sum fun r (hr : r ∈ R) ↦
    sq_sub_sphereIncidences_le_iosevichRudnev_zpow hF hQ (hR r hr) P (fiber r)
      (fun s hs ↦ (Finset.mem_filter.mp hs).2)
  refine hcs.trans ((mul_le_mul_of_nonneg_left hfib_le (Nat.cast_nonneg _)).trans_eq ?_)
  rw [← Finset.mul_sum, ← hcard_sum]; ring

/-- **Multiple nonzero radii Iosevich–Rudnev bound (squared form)**: for `1 ≤ d`, nonzero radii
`R ⊆ Fˣ`, and spheres `S` with radii in `R`,
`(I(P, S) - |F|⁻¹ * |P| * |S|) ^ 2 ≤ 4 * |F| ^ (d - 1) * |R| * |P| * |S|`. -/
theorem sq_sub_sphereIncidences_le_iosevichRudnev_multipleRadii {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ} (hd : 1 ≤ d)
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) {R : Finset F}
    (hR : ∀ r ∈ R, r ≠ 0) (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q))
    (hS : ∀ s ∈ S, s.radius ∈ R) :
    ((sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)) ^ 2 ≤
      4 * (Fintype.card F : ℝ) ^ (d - 1) * (R.card : ℝ) * (P.card : ℝ) * (S.card : ℝ) := by
  have hz := sq_sub_sphereIncidences_le_iosevichRudnev_multipleRadii_zpow hF hQ hR P S hS
  rwa [show ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) by omega, zpow_natCast] at hz

/-- **Multiple nonzero radii Iosevich–Rudnev bound**: for `1 ≤ d`, nonzero radii `R ⊆ Fˣ`, and
spheres `S` with radii in `R`,
`|I(P, S) - |F|⁻¹ * |P| * |S|| ≤ 2 * √(|F| ^ (d - 1) * |R| * |P| * |S|)`. -/
theorem abs_sphereIncidences_sub_le_iosevichRudnev_multipleRadii {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ} (hd : 1 ≤ d)
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) {R : Finset F}
    (hR : ∀ r ∈ R, r ≠ 0) (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q))
    (hS : ∀ s ∈ S, s.radius ∈ R) :
    |(sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| ≤
      2 * Real.sqrt
        ((Fintype.card F : ℝ) ^ (d - 1) * (R.card : ℝ) * (P.card : ℝ) * (S.card : ℝ)) := by
  refine abs_le_two_mul_sqrt_of_sq_le (by positivity) ?_
  simpa only [mul_assoc] using
    sq_sub_sphereIncidences_le_iosevichRudnev_multipleRadii hF hd hQ hR P S hS

/-- **Unconditional `zpow` multiple nonzero radii Iosevich–Rudnev bound**: valid for all `d : ℕ`
(without `1 ≤ d`), replacing `|F| ^ (d - 1)` by `(Fintype.card F : ℝ) ^ ((d : ℤ) - 1)`. -/
theorem abs_sphereIncidences_sub_le_iosevichRudnev_multipleRadii_zpow {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ}
    {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) {R : Finset F}
    (hR : ∀ r ∈ R, r ≠ 0) (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q))
    (hS : ∀ s ∈ S, s.radius ∈ R) :
    |(sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| ≤
      2 * Real.sqrt
        ((Fintype.card F : ℝ) ^ ((d : ℤ) - 1) * (R.card : ℝ) * (P.card : ℝ) * (S.card : ℝ)) := by
  refine abs_le_two_mul_sqrt_of_sq_le (by positivity) ?_
  simpa only [mul_assoc] using
    sq_sub_sphereIncidences_le_iosevichRudnev_multipleRadii_zpow hF hQ hR P S hS

end IosevichRudnev

/-! ### 6. Concrete witnesses and `r ≠ 0` hypothesis-sharpness counterexamples -/

section Witnesses

private theorem zmod_weighted_nondegenerate_of_ne_zero {p d : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2)
    {w : Fin d → ZMod p} (hw : ∀ i, w i ≠ 0) :
    (QuadraticMap.weightedSumSquares (ZMod p) w).Nondegenerate := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (Ring.two_ne_zero hF)
  exact QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ isRegular_iff_ne_zero.mpr (hw i)

-- Non-vacuous witness on `ZMod 3` (`d = 3`, unit radius `r = 1`) for both the uniform Weil
-- oscillation bound and the single-radius Iosevich–Rudnev incidence bound.
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
    let P : Finset (Fin 3 → ZMod 3) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
    let S : Finset (AffineSphere Q) := {⟨0, 1⟩, ⟨![1, 1, 0], 1⟩}
    ‖vecFourier ZMod.stdAddChar (quadricIndicator Q 1) ![1, 0, 0] - 0‖ ≤
        2 * (Fintype.card (ZMod 3) : ℝ) ^ (-(((3 : ℝ) + 1) / 2)) ∧
      |(sphereIncidences P S : ℝ) - (Fintype.card (ZMod 3) : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| ≤
        2 * Real.sqrt ((Fintype.card (ZMod 3) : ℝ) ^ (3 - 1) * (P.card : ℝ) * (S.card : ℝ)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set Q : QuadraticForm (ZMod 3) (Fin 3 → ZMod 3) :=
    QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
  let P : Finset (Fin 3 → ZMod 3) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
  let S : Finset (AffineSphere Q) := {⟨0, 1⟩, ⟨![1, 1, 0], 1⟩}
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hQ : Q.Nondegenerate := zmod_weighted_nondegenerate_of_ne_zero (by decide) (by decide)
  have hm : (![1, 0, 0] : Fin 3 → ZMod 3) ≠ 0 := fun h ↦ absurd (congrFun h 0) (by decide)
  refine ⟨?_, abs_sphereIncidences_sub_le_iosevichRudnev hF (by decide) hQ one_ne_zero P S
    (fun s hs ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> rfl)⟩
  simpa [ite_eq_right hm] using norm_vecFourier_quadricIndicator_sub_le hF
    (ZMod.isPrimitive_stdAddChar 3) hQ (one_ne_zero (α := ZMod 3)) ![1, 0, 0]

-- Non-vacuous witness on `ZMod 5` (`d = 2`) for the uniform Weil oscillation bound and the
-- multiple-radii Iosevich–Rudnev bound (`R = {1, 2}`).
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
    let R : Finset (ZMod 5) := {1, 2}
    let P : Finset (Fin 2 → ZMod 5) := {![1, 0], ![0, 1], ![1, 1]}
    let S : Finset (AffineSphere Q) := {⟨0, 1⟩, ⟨0, 2⟩}
    ‖vecFourier ZMod.stdAddChar (quadricIndicator Q 1) 0 - (Fintype.card (ZMod 5) : ℂ)⁻¹‖ ≤
        2 * (Fintype.card (ZMod 5) : ℝ) ^ (-(((2 : ℝ) + 1) / 2)) ∧
      |(sphereIncidences P S : ℝ) - (Fintype.card (ZMod 5) : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| ≤
        2 * Real.sqrt ((Fintype.card (ZMod 5) : ℝ) ^ (2 - 1) * (R.card : ℝ) * (P.card : ℝ) *
          (S.card : ℝ)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set Q : QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
    QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
  let P : Finset (Fin 2 → ZMod 5) := {![1, 0], ![0, 1], ![1, 1]}
  let S : Finset (AffineSphere Q) := {⟨0, 1⟩, ⟨0, 2⟩}
  have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hQ : Q.Nondegenerate := zmod_weighted_nondegenerate_of_ne_zero (by decide) (by decide)
  refine ⟨?_, abs_sphereIncidences_sub_le_iosevichRudnev_multipleRadii hF (by decide) hQ
    (by decide) P S (fun s hs ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> decide)⟩
  simpa using norm_vecFourier_quadricIndicator_sub_le hF (ZMod.isPrimitive_stdAddChar 5) hQ
    (one_ne_zero (α := ZMod 5)) 0

-- Zero-radius sharpness counterexample for `norm_vecFourier_quadricIndicator_sub_le`: on
-- `ZMod 7` (`d = 2`) for `Q(x) = x₀ ^ 2 + x₁ ^ 2` at `r = 0, m = 0`,
-- `‖vecFourier ψ (quadricIndicator Q 0) 0 - 7⁻¹‖ = 6 / 49 > 2 * 7 ^ (-3 / 2)`.
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 7) (![1, 1] : Fin 2 → ZMod 7)
    ringChar (ZMod 7) ≠ 2 ∧ Q.Nondegenerate ∧
      ‖vecFourier ZMod.stdAddChar (quadricIndicator Q 0) 0 -
          (Fintype.card (ZMod 7) : ℂ)⁻¹‖ = 6 / 49 ∧
      2 * (Fintype.card (ZMod 7) : ℝ) ^ (-(((2 : ℝ) + 1) / 2)) <
        ‖vecFourier ZMod.stdAddChar (quadricIndicator Q 0) 0 - (Fintype.card (ZMod 7) : ℂ)⁻¹‖ := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  set Q : QuadraticForm (ZMod 7) (Fin 2 → ZMod 7) :=
    QuadraticMap.weightedSumSquares (ZMod 7) (![1, 1] : Fin 2 → ZMod 7)
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hQ : Q.Nondegenerate := zmod_weighted_nondegenerate_of_ne_zero (by decide) (by decide)
  have hcard0 : (Finset.univ.filter fun x : Fin 2 → ZMod 7 ↦ Q x = 0).card = 1 := by
    let _ : Invertible (2 : ZMod 7) := invertibleOfNonzero (Ring.two_ne_zero hF)
    have hdiscr : Q.discr' = 1 := by simp [Q]
    have hχ : quadraticChar (ZMod 7) ((-1 : ZMod 7) ^ (0 + 1) * 1) = -1 := by decide
    have hev := card_filter_eq_of_even Q hQ (m := 0) rfl 0
    rw [hdiscr, ZMod.card, hχ] at hev; norm_num at hev; omega
  have hval : vecFourier ZMod.stdAddChar (quadricIndicator Q 0) 0 -
      (Fintype.card (ZMod 7) : ℂ)⁻¹ = (-6 / 49 : ℂ) := by
    rw [quadricIndicator_eq_vecIndicator, vecFourier_vecIndicator_zero, hcard0, ZMod.card]; norm_num
  have hnorm : ‖vecFourier ZMod.stdAddChar (quadricIndicator Q 0) 0 -
      (Fintype.card (ZMod 7) : ℂ)⁻¹‖ = 6 / 49 := by rw [hval]; norm_num
  refine ⟨hF, hQ, hnorm, ?_⟩; rw [hnorm, ZMod.card, Nat.cast_ofNat]
  have hrpow_sq : (2 * (7 : ℝ) ^ (-(((2 : ℝ) + 1) / 2))) ^ 2 = 4 / 343 := by
    rw [mul_pow, ← Real.rpow_natCast ((7 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
    have hexp : -(((2 : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hrpow_sq]; norm_num)

-- Zero-radius sharpness counterexample for `abs_sphereIncidences_sub_le_iosevichRudnev`: on
-- `ZMod 7` (`d = 2`) for hyperbolic `Q(x) = x₀ ^ 2 - x₁ ^ 2`, placing `P = {(t, t) | t : ZMod 7}`
-- and `S = {⟨c, 0⟩ | c ∈ P}` gives `I(P, S) = 49` and discrepancy `42 > 2 * √(7 ^ 1 * 7 * 7)`.
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 7) (![1, -1] : Fin 2 → ZMod 7)
    let P : Finset (Fin 2 → ZMod 7) := Finset.univ.image (fun t : ZMod 7 ↦ ![t, t])
    let S : Finset (AffineSphere Q) := P.image (fun c ↦ ⟨c, 0⟩)
    ringChar (ZMod 7) ≠ 2 ∧ Q.Nondegenerate ∧ (∀ s ∈ S, s.radius = 0) ∧
      |(sphereIncidences P S : ℝ) -
          (Fintype.card (ZMod 7) : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| = 42 ∧
      2 * Real.sqrt ((Fintype.card (ZMod 7) : ℝ) ^ (2 - 1) * (P.card : ℝ) * (S.card : ℝ)) <
        |(sphereIncidences P S : ℝ) -
          (Fintype.card (ZMod 7) : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  set Q : QuadraticForm (ZMod 7) (Fin 2 → ZMod 7) :=
    QuadraticMap.weightedSumSquares (ZMod 7) (![1, -1] : Fin 2 → ZMod 7)
  let P : Finset (Fin 2 → ZMod 7) := Finset.univ.image (fun t : ZMod 7 ↦ ![t, t])
  let S : Finset (AffineSphere Q) := P.image (fun c ↦ ⟨c, 0⟩)
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hQ : Q.Nondegenerate := zmod_weighted_nondegenerate_of_ne_zero (by decide) (by decide)
  have hrad : ∀ s ∈ S, s.radius = 0 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨_, _, rfl⟩; rfl
  have hcardP : P.card = 7 := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ congrFun h 0), Finset.card_univ, ZMod.card]
  have hcardS : S.card = 7 := by
    rw [Finset.card_image_of_injective _ (fun c₁ c₂ h ↦ congrArg AffineSphere.center h), hcardP]
  have hall_mem : ∀ x ∈ P, ∀ s ∈ S, x ∈ s := fun x hx s hs ↦ by
    rcases Finset.mem_image.mp hx with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨t₂, _, rfl⟩
    rw [AffineSphere.mem_iff]; simp [Q]
  have hinc : sphereIncidences P S = 49 := by
    rw [sphereIncidences_def]
    have hfilt (s : AffineSphere Q) (hs : s ∈ S) : (P.filter (fun x ↦ x ∈ s)).card = 7 := by
      rw [Finset.filter_true_of_mem (fun x hx ↦ hall_mem x hx s hs), hcardP]
    rw [Finset.sum_congr rfl hfilt, Finset.sum_const, hcardS]; rfl
  have hdisc : |(sphereIncidences P S : ℝ) -
      (Fintype.card (ZMod 7) : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| = 42 := by
    rw [hinc, hcardP, hcardS, ZMod.card]; norm_num
  refine ⟨hF, hQ, hrad, hdisc, ?_⟩; rw [hdisc, hcardP, hcardS, ZMod.card]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)

end Witnesses

end PaperLib.FiniteFieldSphere
