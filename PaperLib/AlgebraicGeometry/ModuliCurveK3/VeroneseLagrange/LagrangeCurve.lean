module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.VeroneseQuadric
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.Roots

/-!
# Symmetric-Power `GL₂` Action and Lagrange Parametrization of Rational Normal Curves

Defines the degree-`d` symmetric-power representation `symPowMat` of `2 × 2` matrices on
`veroneseHom`, the Lagrange basis matrix `lagrangeBasisMat`, and the Lagrange parametrization
`lagrangeCurveMat` of degree-`r` rational normal curves through `r + 2` points in general linear
position, together with its determinant nonvanishing and uniqueness up to scalar multiple.

## Main declarations

* `AlgebraicGeometry.symPowMat`: `GL₂` symmetric-power action on degree-`d` Veronese vectors.
* `AlgebraicGeometry.symPowMat_mulVec_veroneseHom`, `AlgebraicGeometry.symPowMat_mul`,
  `AlgebraicGeometry.symPowMat_one`, `AlgebraicGeometry.symPowMat_det_ne_zero`: multiplicative
  functoriality and invertibility of `symPowMat`.
* `AlgebraicGeometry.lagrangeBasisMat`, `AlgebraicGeometry.lagrangeBasisMat_mulVec_veroneseHom`,
  `AlgebraicGeometry.lagrangeBasisMat_map`, `AlgebraicGeometry.lagrangeBasisMat_det_ne_zero`:
  Lagrange interpolation basis matrix in the Veronese basis.
* `AlgebraicGeometry.lagrangeCurveMat`, `AlgebraicGeometry.lagrangeCurveMat_at_param`,
  `AlgebraicGeometry.lagrangeCurveMat_at_inf`, `AlgebraicGeometry.lagrangeCurveMat_det_ne_zero`,
  `AlgebraicGeometry.eq_smul_lagrangeCurveMat`: existence, evaluation, invertibility, and
  uniqueness of the Lagrange rational normal curve through `r + 2` points in general position.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section LagrangeCurve

/-- Degree bound for `(C a + C b * X)^n` over any commutative ring. -/
private theorem natDegree_linear_pow_le {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ n).natDegree ≤ n := by
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hlin : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    simpa [Polynomial.natDegree_C] using (Polynomial.natDegree_X_le (R := R))
  calc
    n * (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree
        ≤ n * 1 := Nat.mul_le_mul_left n hlin
    _ = n := mul_one n

/-- The `GL₂`-action `symPowMat d A` sending `veroneseHom d u v` to
`veroneseHom d (A 0 0 * u + A 0 1 * v) (A 1 0 * u + A 1 1 * v)`. -/
noncomputable def symPowMat {R : Type*} [CommRing R] (d : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun m j ↦
    (((Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X) ^ (d - m.val) *
      (Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X) ^ m.val).coeff j.val)

/-- Action of `symPowMat d A` on a homogeneous degree-`d` Veronese vector. -/
theorem symPowMat_mulVec_veroneseHom {R : Type*} [CommRing R] (d : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (u v : R) :
    (symPowMat d A).mulVec (veroneseHom d u v) =
      veroneseHom d (A 0 0 * u + A 0 1 * v) (A 1 0 * u + A 1 1 * v) := by
  ext m
  have hhom : ∀ (q₁ q₂ : R[X]) (d₁ d₂ : ℕ), q₁.natDegree ≤ d₁ → q₂.natDegree ≤ d₂ →
      ∑ j ∈ Finset.range (d₁ + d₂ + 1), (q₁ * q₂).coeff j * (u ^ (d₁ + d₂ - j) * v ^ j) =
        (∑ j ∈ Finset.range (d₁ + 1), q₁.coeff j * (u ^ (d₁ - j) * v ^ j)) *
        (∑ j ∈ Finset.range (d₂ + 1), q₂.coeff j * (u ^ (d₂ - j) * v ^ j)) := by
    intro q₁ q₂ d₁ d₂ h1 h2
    rw [Finset.sum_mul_sum]
    have hpair : ∀ a ∈ Finset.range (d₁ + 1), ∀ b ∈ Finset.range (d₂ + 1),
        q₁.coeff a * (u ^ (d₁ - a) * v ^ a) * (q₂.coeff b * (u ^ (d₂ - b) * v ^ b)) =
        q₁.coeff a * q₂.coeff b * (u ^ (d₁ + d₂ - (a + b)) * v ^ (a + b)) := by
      intro a ha b hb
      rw [Finset.mem_range] at ha hb
      have hsub : d₁ - a + (d₂ - b) = d₁ + d₂ - (a + b) := by omega
      rw [← hsub, pow_add, pow_add]
      ring
    trans ∑ a ∈ Finset.range (d₁ + 1), ∑ b ∈ Finset.range (d₂ + 1),
        q₁.coeff a * q₂.coeff b * (u ^ (d₁ + d₂ - (a + b)) * v ^ (a + b))
    · simp only [Polynomial.coeff_mul, Finset.sum_mul]
      rw [← Finset.sum_product']
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1))
        (t := Finset.range (d₁ + d₂ + 1))
        (g := fun ab : ℕ × ℕ ↦ ab.1 + ab.2)
        (fun ⟨a, b⟩ hab ↦ by
          simp only [Finset.mem_product, Finset.mem_range] at hab ⊢; omega)
        (fun ab ↦
          q₁.coeff ab.1 * q₂.coeff ab.2 * (u ^ (d₁ + d₂ - (ab.1 + ab.2)) * v ^ (ab.1 + ab.2)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      refine Finset.sum_bij_ne_zero (fun ab _ _ ↦ ab) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hab hnz
        have hab' : a + b = j := Finset.mem_antidiagonal.mp hab
        have ha : a ≤ d₁ := by
          by_contra hlt
          push Not at hlt
          have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hlt)
          simp [this] at hnz
        have hb : b ≤ d₂ := by
          by_contra hlt
          push Not at hlt
          have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 hlt)
          simp [this] at hnz
        simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hab',
          Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb]
      · intro _ _ _ _ _ _ h; exact h
      · intro ⟨a, b⟩ hab hnz
        simp only [Finset.mem_filter] at hab
        exact ⟨(a, b), Finset.mem_antidiagonal.mpr hab.2, by rwa [← hab.2], rfl⟩
      · intro ⟨a, b⟩ hab _
        rw [Finset.mem_antidiagonal.mp hab]
    · exact Eq.symm (Finset.sum_congr rfl fun a ha ↦
        Finset.sum_congr rfl fun b hb ↦ hpair a ha b hb)
  have hpow : ∀ (a b : R) (n : ℕ),
      ∑ j ∈ Finset.range (n + 1),
          ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ n).coeff j *
            (u ^ (n - j) * v ^ j) = (a * u + b * v) ^ n := by
    intro a b n
    induction n with
    | zero => simp
    | succ n ih =>
      have hdeg1 := natDegree_linear_pow_le a b n
      have hdeg2 := natDegree_linear_pow_le a b 1
      rw [pow_one] at hdeg2
      rw [pow_succ, hhom _ _ n 1 hdeg1 hdeg2, ih, pow_succ]
      congr 1
      simp [Finset.sum_range_succ]
  have hm : d - m.val + m.val = d := Nat.sub_add_cancel (Nat.le_of_lt_succ m.isLt)
  have hres := hhom _ _ (d - m.val) m.val
    (natDegree_linear_pow_le (A 0 0) (A 0 1) (d - m.val))
    (natDegree_linear_pow_le (A 1 0) (A 1 1) m.val)
  rw [hpow, hpow, hm] at hres
  simp only [symPowMat, Matrix.mulVec, dotProduct, Matrix.of_apply, veroneseHom_apply]
  rw [← hres, ← Fin.sum_univ_eq_sum_range]

/-- Multiplicativity of `symPowMat d` over an infinite field. -/
theorem symPowMat_mul {k : Type*} [Field k] [Infinite k] (d : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) k) :
    symPowMat d (A * B) = symPowMat d A * symPowMat d B := by
  let pts : Fin (d + 1) → k := fun i ↦ (Infinite.natEmbedding k) i.val
  have hpts : Function.Injective pts :=
    fun i j hij ↦ Fin.ext ((Infinite.natEmbedding k).injective hij)
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) k := (Matrix.vandermonde pts).transpose
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hpts
  have hmul : symPowMat d (A * B) * V = (symPowMat d A * symPowMat d B) * V := by
    ext i j
    have h1 : (symPowMat d (A * B) * V) i j =
        ((symPowMat d (A * B)).mulVec (veroneseHom d 1 (pts j))) i := by
      simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vandermonde, veroneseHom_apply]
    have h2 : ((symPowMat d A * symPowMat d B) * V) i j =
        ((symPowMat d A * symPowMat d B).mulVec (veroneseHom d 1 (pts j))) i := by
      simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vandermonde, veroneseHom_apply]
    rw [h1, h2, ← Matrix.mulVec_mulVec, symPowMat_mulVec_veroneseHom,
      symPowMat_mulVec_veroneseHom, symPowMat_mulVec_veroneseHom]
    congr 1 <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hinv := congrArg (· * V⁻¹) hmul
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV_det)] using hinv

/-- `symPowMat d` sends the `2 × 2` identity matrix to the `(d + 1) × (d + 1)` identity. -/
@[simp]
theorem symPowMat_one {k : Type*} [Field k] [Infinite k] (d : ℕ) :
    symPowMat d (1 : Matrix (Fin 2) (Fin 2) k) = 1 := by
  let pts : Fin (d + 1) → k := fun i ↦ (Infinite.natEmbedding k) i.val
  have hpts : Function.Injective pts :=
    fun i j hij ↦ Fin.ext ((Infinite.natEmbedding k).injective hij)
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) k := (Matrix.vandermonde pts).transpose
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hpts
  have hmul : symPowMat d (1 : Matrix (Fin 2) (Fin 2) k) * V = 1 * V := by
    ext i j
    rw [Matrix.one_mul]
    have h1 : (symPowMat d (1 : Matrix (Fin 2) (Fin 2) k) * V) i j =
        ((symPowMat d (1 : Matrix (Fin 2) (Fin 2) k)).mulVec (veroneseHom d 1 (pts j))) i := by
      simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vandermonde, veroneseHom_apply]
    rw [h1, symPowMat_mulVec_veroneseHom]
    simp [V, Matrix.vandermonde, veroneseHom_apply]
  have hinv := congrArg (· * V⁻¹) hmul
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV_det)] using hinv

/-- Nonsingularity of `symPowMat d A` when `A` has nonzero determinant over an infinite field. -/
theorem symPowMat_det_ne_zero {k : Type*} [Field k] [Infinite k] (d : ℕ)
    (A : Matrix (Fin 2) (Fin 2) k) (hA : A.det ≠ 0) :
    (symPowMat d A).det ≠ 0 := by
  have hmul : symPowMat d A * symPowMat d A⁻¹ = 1 := by
    rw [← symPowMat_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), symPowMat_one]
  intro h0
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- Matrix whose `m`-th row gives the coefficients of the Lagrange basis polynomial
`∏_{l ≠ m} (u - a_l * v)` in the Veronese basis `veroneseHom r u v`. -/
noncomputable def lagrangeBasisMat {R : Type*} [CommRing R] (r : ℕ) (a : Fin (r + 1) → R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun m j ↦
    (∏ l ∈ Finset.univ.erase m, (1 - Polynomial.C (a l) * Polynomial.X)).coeff j.val

/-- Action of `lagrangeBasisMat r a` on a homogeneous degree-`r` Veronese vector. -/
theorem lagrangeBasisMat_mulVec_veroneseHom {R : Type*} [CommRing R] (r : ℕ)
    (a : Fin (r + 1) → R) (u v : R) :
    (lagrangeBasisMat r a).mulVec (veroneseHom r u v) =
      fun m ↦ ∏ l ∈ Finset.univ.erase m, (u - a l * v) := by
  ext m
  have hlin_deg : ∀ c : R, (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
    intro c
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    simpa [Polynomial.natDegree_C] using (Polynomial.natDegree_X_le (R := R))
  have hprod : ∀ (s : Finset (Fin (r + 1))),
      ∑ j ∈ Finset.range (s.card + 1),
          (∏ l ∈ s, (1 - Polynomial.C (a l) * Polynomial.X)).coeff j *
            (u ^ (s.card - j) * v ^ j) = ∏ l ∈ s, (u - a l * v) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x t hxt ih =>
      rw [Finset.card_insert_of_notMem hxt, Finset.prod_insert hxt, Finset.prod_insert hxt]
      let q₁ : R[X] := 1 - Polynomial.C (a x) * Polynomial.X
      let q₂ : R[X] := ∏ l ∈ t, (1 - Polynomial.C (a l) * Polynomial.X)
      have hdeg2 : q₂.natDegree ≤ t.card := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc
          ∑ l ∈ t, (1 - Polynomial.C (a l) * Polynomial.X).natDegree
              ≤ ∑ _l ∈ t, 1 := Finset.sum_le_sum
                (f := fun l ↦ (1 - Polynomial.C (a l) * Polynomial.X).natDegree)
                fun l _ ↦ hlin_deg (a l)
          _ = t.card := by simp
      have hcoeff : ∀ j : ℕ, (q₁ * q₂).coeff j =
          q₂.coeff j - (if j = 0 then 0 else a x * q₂.coeff (j - 1)) := by
        intro j
        rw [show q₁ * q₂ = q₂ - Polynomial.C (a x) * (Polynomial.X * q₂) by dsimp [q₁]; ring]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases j with
        | zero => simp
        | succ j => simp
      trans (∑ j ∈ Finset.range (t.card + 1 + 1),
          q₂.coeff j * (u ^ (t.card + 1 - j) * v ^ j)) -
        (∑ j ∈ Finset.range (t.card + 1 + 1),
          (if j = 0 then 0 else a x * q₂.coeff (j - 1)) * (u ^ (t.card + 1 - j) * v ^ j))
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcoeff j]; ring
      · have hpart1 : ∑ j ∈ Finset.range (t.card + 1 + 1),
            q₂.coeff j * (u ^ (t.card + 1 - j) * v ^ j) =
            u * (∑ j ∈ Finset.range (t.card + 1), q₂.coeff j * (u ^ (t.card - j) * v ^ j)) := by
          rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt
            (Nat.lt_succ_of_le hdeg2), zero_mul, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hsub : t.card + 1 - j = (t.card - j) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have hpart2 : ∑ j ∈ Finset.range (t.card + 1 + 1),
            (if j = 0 then 0 else a x * q₂.coeff (j - 1)) * (u ^ (t.card + 1 - j) * v ^ j) =
            (a x * v) * (∑ j ∈ Finset.range (t.card + 1),
              q₂.coeff j * (u ^ (t.card - j) * v ^ j)) := by
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show t.card + 1 - (j + 1) = t.card - j by omega, pow_succ]
          ring
        rw [hpart1, hpart2, ih]; ring
  have hcard : (Finset.univ.erase m : Finset (Fin (r + 1))).card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
    omega
  have hres := hprod (Finset.univ.erase m)
  rw [hcard] at hres
  simp only [lagrangeBasisMat, Matrix.mulVec, dotProduct, Matrix.of_apply, veroneseHom_apply]
  rw [← hres, ← Fin.sum_univ_eq_sum_range]

/-- Ring-homomorphism compatibility of `lagrangeBasisMat`. -/
theorem lagrangeBasisMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ℕ) (a : Fin (r + 1) → R) :
    (lagrangeBasisMat r a).map f = lagrangeBasisMat r (fun m ↦ f (a m)) := by
  ext m j
  simp only [Matrix.map_apply, lagrangeBasisMat, Matrix.of_apply]
  have hmap : Polynomial.map f (∏ l ∈ Finset.univ.erase m,
      (1 - Polynomial.C (a l) * Polynomial.X)) =
      ∏ l ∈ Finset.univ.erase m, (1 - Polynomial.C (f (a l)) * Polynomial.X) := by
    simp [Polynomial.map_prod]
  rw [← Polynomial.coeff_map, hmap]

/-- Nonsingularity of `lagrangeBasisMat r a` for pairwise distinct nodes `a`. -/
theorem lagrangeBasisMat_det_ne_zero {k : Type*} [Field k] (r : ℕ)
    (a : Fin (r + 1) → k) (ha : Function.Injective a) :
    (lagrangeBasisMat r a).det ≠ 0 := by
  let W : Matrix (Fin (r + 1)) (Fin (r + 1)) k := Matrix.of fun i j ↦ veroneseHom r (a j) 1 i
  have hprod : lagrangeBasisMat r a * W =
      Matrix.diagonal (fun m ↦ ∏ l ∈ Finset.univ.erase m, (a m - a l)) := by
    ext m j
    have h1 : (lagrangeBasisMat r a * W) m j =
        ((lagrangeBasisMat r a).mulVec (veroneseHom r (a j) 1)) m := by
      simp [W, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, lagrangeBasisMat_mulVec_veroneseHom]
    simp only [mul_one, Matrix.diagonal_apply]
    split_ifs with hmj
    · subst hmj; rfl
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hmj, Finset.mem_univ j⟩) (sub_self _)
  have hdet_prod : (lagrangeBasisMat r a * W).det ≠ 0 := by
    rw [hprod, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (ha h).symm
  rw [Matrix.det_mul] at hdet_prod
  exact left_ne_zero_of_mul hdet_prod

/-- The Lagrange parametrization matrix `e * diag(α) * lagrangeBasisMat r a` of a degree-`r`
rational normal curve passing through columns of `e` at `(a m, 1)` and `e *ᵥ α` at `(1, 0)`. -/
noncomputable def lagrangeCurveMat {R : Type*} [CommRing R] (r : ℕ)
    (e : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (α a : Fin (r + 1) → R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  e * Matrix.diagonal α * lagrangeBasisMat r a

/-- Definitional expansion of `lagrangeCurveMat`. -/
theorem lagrangeCurveMat_def {R : Type*} [CommRing R] (r : ℕ)
    (e : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (α a : Fin (r + 1) → R) :
    lagrangeCurveMat r e α a = e * Matrix.diagonal α * lagrangeBasisMat r a :=
  rfl

/-- Expansion of `(lagrangeCurveMat r e α a) *ᵥ veroneseHom r u v` in the column basis of `e`. -/
theorem lagrangeCurveMat_mulVec_veroneseHom {R : Type*} [CommRing R] (r : ℕ)
    (e : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (α a : Fin (r + 1) → R) (u v : R) :
    (lagrangeCurveMat r e α a).mulVec (veroneseHom r u v) =
      ∑ m : Fin (r + 1), (α m * ∏ l ∈ Finset.univ.erase m, (u - a l * v)) • e.col m := by
  rw [lagrangeCurveMat, ← Matrix.mulVec_mulVec, lagrangeBasisMat_mulVec_veroneseHom,
    ← Matrix.mulVec_mulVec]
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Evaluation of `lagrangeCurveMat r e α a` at the finite node `(a m, 1)`. -/
theorem lagrangeCurveMat_at_param {R : Type*} [CommRing R] (r : ℕ)
    (e : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (α a : Fin (r + 1) → R) (m : Fin (r + 1)) :
    (lagrangeCurveMat r e α a).mulVec (veroneseHom r (a m) 1) =
      (α m * ∏ l ∈ Finset.univ.erase m, (a m - a l)) • e.col m := by
  rw [lagrangeCurveMat_mulVec_veroneseHom, Finset.sum_eq_single m]
  · simp
  · intro j _ hjm
    have h0 : ∏ l ∈ Finset.univ.erase j, (a m - a l * 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩) (by simp)
    rw [h0, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- Evaluation of `lagrangeCurveMat r e α a` at infinity `(1, 0)`. -/
theorem lagrangeCurveMat_at_inf {R : Type*} [CommRing R] (r : ℕ)
    (e : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (α a : Fin (r + 1) → R) :
    (lagrangeCurveMat r e α a).mulVec (veroneseHom r 1 0) = e.mulVec α := by
  rw [lagrangeCurveMat_mulVec_veroneseHom]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]

/-- Nonsingularity of `lagrangeCurveMat r e α a` for invertible `e`, nonzero weights `α`, and
distinct nodes `a`. -/
theorem lagrangeCurveMat_det_ne_zero {k : Type*} [Field k] (r : ℕ)
    (e : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (α a : Fin (r + 1) → k)
    (he : e.det ≠ 0) (hα : ∀ m, α m ≠ 0) (ha : Function.Injective a) :
    (lagrangeCurveMat r e α a).det ≠ 0 := by
  simp only [lagrangeCurveMat, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero he (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα m))
    (lagrangeBasisMat_det_ne_zero r a ha)

/-- Ring-homomorphism compatibility of `lagrangeCurveMat`. -/
theorem lagrangeCurveMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)
    (e : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (α a : Fin (r + 1) → R) :
    (lagrangeCurveMat r e α a).map f =
      lagrangeCurveMat r (e.map f) (fun m ↦ f (α m)) (fun m ↦ f (a m)) := by
  simp only [lagrangeCurveMat, Matrix.map_mul, lagrangeBasisMat_map]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply, apply_ite f]

/-- Uniqueness of the Lagrange parametrization of a degree-`r` RNC through `r + 2` points in
general linear position. -/
theorem eq_smul_lagrangeCurveMat {k : Type*} [Field k] [Infinite k] (r : ℕ)
    (g e : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (α a : Fin (r + 1) → k)
    (he : e.det ≠ 0) (ha : Function.Injective a)
    (hfin : ∀ m : Fin (r + 1), ∃ c : k, g.mulVec (veroneseHom r (a m) 1) = c • e.col m)
    {cstar : k} (hinf : g.mulVec (veroneseHom r 1 0) = cstar • e.mulVec α) :
    g = cstar • lagrangeCurveMat r e α a := by
  classical
  let h : Matrix (Fin (r + 1)) (Fin (r + 1)) k := e⁻¹ * g
  have heinv : e⁻¹ * e = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he)
  have hmul : ∀ m : Fin (r + 1),
      h.row m = (cstar * α m) • (lagrangeBasisMat r a).row m := by
    intro m
    let p : k[X] := ∑ j : Fin (r + 1), Polynomial.C (h m j) * Polynomial.X ^ (r - j.val)
    let q : k[X] := Polynomial.C (cstar * α m) *
      ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (a l))
    have hdeg_p : p.natDegree ≤ r :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (Polynomial.natDegree_mul_le).trans (by simp)
    have hdeg_q : q.natDegree ≤ r := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        ∑ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (a l)).natDegree
            ≤ ∑ _l ∈ Finset.univ.erase m, 1 := Finset.sum_le_sum
              (f := fun l ↦ (Polynomial.X - Polynomial.C (a l)).natDegree)
              fun l _ ↦ (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        _ = r := by
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
          omega
    have hlead_p : p.coeff r = cstar * α m := by
      have h0vec : h.mulVec (veroneseHom r 1 0) = cstar • α := by
        rw [show h = e⁻¹ * g from rfl, ← Matrix.mulVec_mulVec, hinf, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, heinv, Matrix.one_mulVec]
      have h0 : (h.mulVec (veroneseHom r 1 0)) m = cstar * α m := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun h0vec m
      have h1 : (h.mulVec (veroneseHom r 1 0)) m = h m 0 := by
        simp only [Matrix.mulVec, dotProduct, veroneseHom_apply]
        rw [Finset.sum_eq_single (0 : Fin (r + 1))]
        · simp
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          simp [zero_pow hj0]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have h2 : p.coeff r = h m 0 := by
        change (Polynomial.lcoeff k r) p = h m 0
        dsimp only [p]
        rw [map_sum, Finset.sum_eq_single (0 : Fin (r + 1))]
        · simp [Polynomial.coeff_X_pow]
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          have hne : r ≠ r - j.val := by omega
          simp [Polynomial.coeff_X_pow, hne]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [h2, ← h1, h0]
    have hlead_q : q.coeff r = cstar * α m := by
      let prodP : k[X] := ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (a l))
      have hmon : prodP.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (a l)
      have hnd : prodP.natDegree = r := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun l _ ↦ Polynomial.monic_X_sub_C (a l))]
        simp [Finset.card_erase_of_mem (Finset.mem_univ m)]
      have hlc : prodP.coeff r = 1 := by
        rw [← hnd]
        exact hmon.leadingCoeff
      change (Polynomial.C (cstar * α m) * prodP).coeff r = cstar * α m
      rw [Polynomial.coeff_C_mul, hlc, mul_one]
    have hdiff_deg : (p - q).natDegree < r ∨ p - q = 0 := by
      by_cases h0 : p - q = 0
      · exact Or.inr h0
      · left
        have hle : (p - q).natDegree ≤ r :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_p hdeg_q)
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hlc : (p - q).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hlead_p, hlead_q, sub_self]
        exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have hroots : ∀ l ∈ Finset.univ.erase m, (p - q).eval (a l) = 0 := by
      intro l hl
      have hlm : l ≠ m := (Finset.mem_erase.mp hl).1
      have hp_l : p.eval (a l) = 0 := by
        obtain ⟨cl, hcl⟩ := hfin l
        have hv_vec : h.mulVec (veroneseHom r (a l) 1) = cl • Pi.single l 1 := by
          rw [show h = e⁻¹ * g from rfl, ← Matrix.mulVec_mulVec, hcl, Matrix.mulVec_smul]
          congr 1
          ext i
          have := congrFun (congrFun heinv i) l
          simpa [Matrix.mulVec, dotProduct, Matrix.col, Matrix.mul_apply, Matrix.one_apply,
            Pi.single_apply, eq_comm] using this
        have hv : (h.mulVec (veroneseHom r (a l) 1)) m = 0 := by
          rw [hv_vec, Pi.smul_apply, Pi.single_eq_of_ne hlm.symm, smul_zero]
        have hev : p.eval (a l) = (h.mulVec (veroneseHom r (a l) 1)) m := by
          change Polynomial.evalRingHom (a l) p = _
          dsimp only [p]
          rw [map_sum]
          simp [Matrix.mulVec, dotProduct, veroneseHom_apply]
        rw [hev, hv]
      have hq_l : q.eval (a l) = 0 := by
        simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        rw [Finset.prod_eq_zero hl (by simp), mul_zero]
      simp [Polynomial.eval_sub, hp_l, hq_l]
    have hpq : p = q := by
      apply sub_eq_zero.mp
      rcases hdiff_deg with hlt | h0
      · by_contra hne
        have hsub : ((Finset.univ.erase m).image a).val ⊆ (p - q).roots := by
          intro x hx
          rw [Finset.mem_val, Finset.mem_image] at hx
          obtain ⟨l, hl, rfl⟩ := hx
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
          exact hroots l hl
        have hcard : ((Finset.univ.erase m).image a).card ≤ (p - q).roots.card :=
          Multiset.card_le_card
            ((Multiset.le_iff_subset ((Finset.univ.erase m).image a).nodup).mpr hsub)
        rw [Finset.card_image_of_injective _ ha, Finset.card_erase_of_mem (Finset.mem_univ m),
          Finset.card_fin] at hcard
        have hrt := Polynomial.card_roots' (p - q)
        omega
      · exact h0
    let q' : k[X] := ∑ i : Fin (r + 1),
      Polynomial.C (cstar * α m * lagrangeBasisMat r a m i) * Polynomial.X ^ (r - i.val)
    have hqq' : q = q' := by
      apply Polynomial.funext
      intro t
      have h1 : q.eval t = cstar * α m * ∏ l ∈ Finset.univ.erase m, (t - a l * 1) := by
        simp [q, Polynomial.eval_prod]
      have h2 : q'.eval t = cstar * α m *
          ((lagrangeBasisMat r a).mulVec (veroneseHom r t 1)) m := by
        change Polynomial.evalRingHom t q' = _
        dsimp only [q']
        rw [map_sum]
        simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Matrix.mulVec, dotProduct, veroneseHom_apply, one_pow, mul_one,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2, lagrangeBasisMat_mulVec_veroneseHom]
    ext j
    have hcoeff_p : p.coeff (r - j.val) = h m j := by
      change (Polynomial.lcoeff k (r - j.val)) p = _
      dsimp only [p]
      rw [map_sum, Finset.sum_eq_single j]
      · simp [Polynomial.coeff_X_pow]
      · intro i _ hij
        have hne : r - j.val ≠ r - i.val := by
          intro heq; apply hij; ext; have := i.isLt; have := j.isLt; omega
        simp [Polynomial.coeff_X_pow, hne]
      · intro hx; exact absurd (Finset.mem_univ j) hx
    have hcoeff_q' : q'.coeff (r - j.val) = cstar * α m * lagrangeBasisMat r a m j := by
      change (Polynomial.lcoeff k (r - j.val)) q' = _
      dsimp only [q']
      rw [map_sum, Finset.sum_eq_single j]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp
      · intro i _ hij
        have hne : r - j.val ≠ r - i.val := by
          intro heq; apply hij; ext; have := i.isLt; have := j.isLt; omega
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [hne]
      · intro hx; exact absurd (Finset.mem_univ j) hx
    have hres : h m j = cstar * α m * lagrangeBasisMat r a m j := by
      rw [← hcoeff_p, hpq, hqq', hcoeff_q']
    simpa [Matrix.row, Pi.smul_apply, smul_eq_mul] using hres
  have hh : h = cstar • (Matrix.diagonal α * lagrangeBasisMat r a) := by
    ext m j
    have hm := congrFun (hmul m) j
    simpa [Matrix.row, Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul, mul_assoc] using hm
  calc
    g = e * h := by
      simp only [h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he),
        Matrix.one_mul]
    _ = cstar • lagrangeCurveMat r e α a := by
      rw [hh, Matrix.mul_smul, lagrangeCurveMat, Matrix.mul_assoc]

end LagrangeCurve

end AlgebraicGeometry
