module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Canonical Symplectic Poisson Bracket on Multivariate Polynomials

Defines the canonical symplectic Poisson bracket
$$[f, g] = \sum_{i \in \iota} \left(
  \frac{\partial f}{\partial q_i} \frac{\partial g}{\partial p_i}
  - \frac{\partial f}{\partial p_i} \frac{\partial g}{\partial q_i}\right)$$
on `MvPolynomial (ι ⊕ ι) R` over any commutative ring `R`, together with its Lie and Poisson
algebra structure, symplectic matrix invariance, homogeneous degree grading (`m + n - 2`),
and truncated adjoint exponential operators.

## Main declarations

- `MvPolynomial.canonicalPoissonBracket`: the canonical bilinear Poisson bracket on
  `MvPolynomial (ι ⊕ ι) R`.
- `MvPolynomial.isPoissonBracket_canonicalPoissonBracket`: proof that `canonicalPoissonBracket`
  satisfies `LinearMap.IsPoissonBracket` (alternating, skew-symmetric, Jacobi identity, and
  Leibniz derivation rules).
- `MvPolynomial.canonicalPoissonBracket_linear_symplectic`: invariance of the canonical
  commutation relations under `Matrix.symplecticGroup ι R` (modulo Mathlib's sign convention
  `Matrix.J ι R = Matrix.fromBlocks 0 (-1) 1 0`).
- `MvPolynomial.IsHomogeneous.canonicalPoissonBracket`: degree formula `m + n - 2` for the
  bracket of homogeneous polynomials of degrees `m, n ≥ 1`.
- `MvPolynomial.poissonAdIterate` and `MvPolynomial.lieExpTrunc`: iterated adjoint action
  `[f, ·]^k` and truncated Lie exponential `∑_{k=0}^N (k!)⁻¹ [f, ·]^k` on `MvPolynomial (ι ⊕ ι) R`.
- `MvPolynomial.IsHomogeneous.poissonAdIterate`: iterated degree formula `n + k * (m - 2)` for
  `[f, ·]^k g` with homogeneous `f, g` of degrees `m ≥ 2, n ≥ 1`.
- `MvPolynomial.homogeneousComponent_lieExpTrunc_eq_add` and
  `MvPolynomial.homogeneousComponent_lieExpTrunc_comp`: first-order stabilization and truncated
  Baker–Campbell–Hausdorff composition of `lieExpTrunc` in degrees `d < n + 2 * (m - 2)`.
-/

public section

namespace MvPolynomial

section CommRing

variable (ι : Type*) [Fintype ι]
variable (R : Type*) [CommRing R]

private noncomputable def canonicalPoissonLeft (f : MvPolynomial (ι ⊕ ι) R) :
    MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R where
  toFun g := ∑ i : ι,
    (pderiv (Sum.inl i) f * pderiv (Sum.inr i) g -
      pderiv (Sum.inr i) f * pderiv (Sum.inl i) g)
  map_add' g₁ g₂ := by
    simp only [map_add, mul_add, add_sub_add_comm, Finset.sum_add_distrib]
  map_smul' r g := by
    simp only [Derivation.map_smul, mul_smul_comm, ← smul_sub, ← Finset.smul_sum,
      RingHom.id_apply]

/-- The canonical symplectic Poisson bracket on `MvPolynomial (ι ⊕ ι) R`, pairing position
variables `Sum.inl i` with conjugate momentum variables `Sum.inr i`. -/
noncomputable def canonicalPoissonBracket :
    MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R where
  toFun := canonicalPoissonLeft ι R
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [canonicalPoissonLeft, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      map_add, add_mul, add_sub_add_comm, Finset.sum_add_distrib]
  map_smul' r f := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [canonicalPoissonLeft, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Derivation.map_smul, smul_mul_assoc, ← smul_sub, ← Finset.smul_sum, RingHom.id_apply]

theorem canonicalPoissonBracket_apply (f g : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f g = ∑ i : ι,
      (pderiv (Sum.inl i) f * pderiv (Sum.inr i) g -
        pderiv (Sum.inr i) f * pderiv (Sum.inl i) g) := by
  unfold canonicalPoissonBracket canonicalPoissonLeft
  rfl

theorem canonicalPoissonBracket_def (f g : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f g = ∑ i : ι,
      (pderiv (Sum.inl i) f * pderiv (Sum.inr i) g -
        pderiv (Sum.inr i) f * pderiv (Sum.inl i) g) :=
  canonicalPoissonBracket_apply ι R f g

@[simp]
theorem canonicalPoissonBracket_self (f : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f f = 0 := by
  simp [canonicalPoissonBracket_apply, mul_comm]

theorem canonicalPoissonBracket_skew (f g : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f g = -canonicalPoissonBracket ι R g f := by
  simp only [canonicalPoissonBracket_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
theorem canonicalPoissonBracket_C_left (a : R) (g : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R (C a) g = 0 := by
  simp [canonicalPoissonBracket_apply]

@[simp]
theorem canonicalPoissonBracket_C_right (f : MvPolynomial (ι ⊕ ι) R) (a : R) :
    canonicalPoissonBracket ι R f (C a) = 0 := by
  simp [canonicalPoissonBracket_apply]

@[simp]
theorem canonicalPoissonBracket_one_left (g : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R 1 g = 0 := by
  simp [canonicalPoissonBracket_apply]

@[simp]
theorem canonicalPoissonBracket_one_right (f : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f 1 = 0 := by
  simp [canonicalPoissonBracket_apply]

@[simp]
theorem canonicalPoissonBracket_X_inl_inl (i j : ι) :
    canonicalPoissonBracket ι R (X (Sum.inl i)) (X (Sum.inl j)) = 0 := by
  classical
  simp [canonicalPoissonBracket_apply, pderiv_X]

@[simp]
theorem canonicalPoissonBracket_X_inr_inr (i j : ι) :
    canonicalPoissonBracket ι R (X (Sum.inr i)) (X (Sum.inr j)) = 0 := by
  classical
  simp [canonicalPoissonBracket_apply, pderiv_X]

@[simp]
theorem canonicalPoissonBracket_X_inl_inr [DecidableEq ι] (i j : ι) :
    canonicalPoissonBracket ι R (X (Sum.inl i)) (X (Sum.inr j)) =
      if i = j then 1 else 0 := by
  simp only [canonicalPoissonBracket_apply, pderiv_X, Pi.single_apply, reduceCtorEq, ↓reduceIte,
    Sum.inl.injEq, mul_zero, sub_zero, Sum.inr.injEq, mul_ite, mul_one]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

@[simp]
theorem canonicalPoissonBracket_X_inr_inl [DecidableEq ι] (i j : ι) :
    canonicalPoissonBracket ι R (X (Sum.inr i)) (X (Sum.inl j)) =
      if i = j then -1 else 0 := by
  rw [canonicalPoissonBracket_skew, canonicalPoissonBracket_X_inl_inr]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem canonicalPoissonBracket_mul_right (f g h : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f (g * h) =
      canonicalPoissonBracket ι R f g * h + g * canonicalPoissonBracket ι R f h := by
  simp only [canonicalPoissonBracket_apply, pderiv_mul, ← Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem canonicalPoissonBracket_mul_left (f g h : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R (f * g) h =
      f * canonicalPoissonBracket ι R g h + canonicalPoissonBracket ι R f h * g := by
  rw [canonicalPoissonBracket_skew, canonicalPoissonBracket_mul_right,
    canonicalPoissonBracket_skew ι R h f, canonicalPoissonBracket_skew ι R h g]
  ring

private lemma canonicalPoissonBracket_double (f g h : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f (canonicalPoissonBracket ι R g h) =
      (∑ i : ι, ∑ j : ι,
        (pderiv (Sum.inl i) f *
            (pderiv (Sum.inr i) (pderiv (Sum.inl j) g) * pderiv (Sum.inr j) h -
              pderiv (Sum.inr i) (pderiv (Sum.inr j) g) * pderiv (Sum.inl j) h) -
          pderiv (Sum.inr i) f *
            (pderiv (Sum.inl i) (pderiv (Sum.inl j) g) * pderiv (Sum.inr j) h -
              pderiv (Sum.inl i) (pderiv (Sum.inr j) g) * pderiv (Sum.inl j) h))) +
      (∑ j : ι, ∑ i : ι,
        (pderiv (Sum.inl i) f *
            (pderiv (Sum.inl j) g * pderiv (Sum.inr i) (pderiv (Sum.inr j) h) -
              pderiv (Sum.inr j) g * pderiv (Sum.inr i) (pderiv (Sum.inl j) h)) -
          pderiv (Sum.inr i) f *
            (pderiv (Sum.inl j) g * pderiv (Sum.inl i) (pderiv (Sum.inr j) h) -
              pderiv (Sum.inr j) g * pderiv (Sum.inl i) (pderiv (Sum.inl j) h)))) := by
  have h1 : canonicalPoissonBracket ι R f (canonicalPoissonBracket ι R g h) =
      ∑ i : ι, ∑ j : ι,
        ((pderiv (Sum.inl i) f *
            (pderiv (Sum.inr i) (pderiv (Sum.inl j) g) * pderiv (Sum.inr j) h -
              pderiv (Sum.inr i) (pderiv (Sum.inr j) g) * pderiv (Sum.inl j) h) -
          pderiv (Sum.inr i) f *
            (pderiv (Sum.inl i) (pderiv (Sum.inl j) g) * pderiv (Sum.inr j) h -
              pderiv (Sum.inl i) (pderiv (Sum.inr j) g) * pderiv (Sum.inl j) h)) +
         (pderiv (Sum.inl i) f *
            (pderiv (Sum.inl j) g * pderiv (Sum.inr i) (pderiv (Sum.inr j) h) -
              pderiv (Sum.inr j) g * pderiv (Sum.inr i) (pderiv (Sum.inl j) h)) -
          pderiv (Sum.inr i) f *
            (pderiv (Sum.inl j) g * pderiv (Sum.inl i) (pderiv (Sum.inr j) h) -
              pderiv (Sum.inr j) g * pderiv (Sum.inl i) (pderiv (Sum.inl j) h)))) := by
    rw [canonicalPoissonBracket_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [canonicalPoissonBracket_apply]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_sub, pderiv_mul]
    ring
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦
    pderiv (Sum.inl i) f *
        (pderiv (Sum.inl j) g * pderiv (Sum.inr i) (pderiv (Sum.inr j) h) -
          pderiv (Sum.inr j) g * pderiv (Sum.inr i) (pderiv (Sum.inl j) h)) -
      pderiv (Sum.inr i) f *
        (pderiv (Sum.inl j) g * pderiv (Sum.inl i) (pderiv (Sum.inr j) h) -
          pderiv (Sum.inr j) g * pderiv (Sum.inl i) (pderiv (Sum.inl j) h)))]

theorem canonicalPoissonBracket_jacobi (f g h : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f (canonicalPoissonBracket ι R g h) +
      canonicalPoissonBracket ι R g (canonicalPoissonBracket ι R h f) +
      canonicalPoissonBracket ι R h (canonicalPoissonBracket ι R f g) = 0 := by
  rw [canonicalPoissonBracket_double ι R f g h, canonicalPoissonBracket_double ι R g h f,
    canonicalPoissonBracket_double ι R h f g]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hcomm : ∀ (p : MvPolynomial (ι ⊕ ι) R),
      pderiv (Sum.inr j) (pderiv (Sum.inl i) p) = pderiv (Sum.inl i) (pderiv (Sum.inr j) p) ∧
      pderiv (Sum.inl j) (pderiv (Sum.inr i) p) = pderiv (Sum.inr i) (pderiv (Sum.inl j) p) ∧
      pderiv (Sum.inl j) (pderiv (Sum.inl i) p) = pderiv (Sum.inl i) (pderiv (Sum.inl j) p) ∧
      pderiv (Sum.inr j) (pderiv (Sum.inr i) p) = pderiv (Sum.inr i) (pderiv (Sum.inr j) p) :=
    fun p ↦ ⟨pderiv_comm _ _ p, pderiv_comm _ _ p, pderiv_comm _ _ p, pderiv_comm _ _ p⟩
  rcases hcomm f with ⟨hf1, hf2, hf3, hf4⟩
  rcases hcomm g with ⟨hg1, hg2, hg3, hg4⟩
  rcases hcomm h with ⟨hh1, hh2, hh3, hh4⟩
  rw [hf1, hf2, hf3, hf4, hg1, hg2, hg3, hg4, hh1, hh2, hh3, hh4]
  ring

/-- The canonical symplectic Poisson bracket satisfies the Poisson algebra axioms. -/
theorem isPoissonBracket_canonicalPoissonBracket :
    (canonicalPoissonBracket ι R).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  exact ⟨canonicalPoissonBracket_self ι R,
    canonicalPoissonBracket_jacobi ι R,
    canonicalPoissonBracket_mul_right ι R⟩

open scoped Matrix in
/-- Matrix representation `[f, g] = -∑_{a, b} (∂f/∂w_a) J_{ab} (∂g/∂w_b)` using Mathlib's
symplectic matrix `Matrix.J ι R = fromBlocks 0 (-1) 1 0`. -/
theorem canonicalPoissonBracket_eq_sum_J [DecidableEq ι] (f g : MvPolynomial (ι ⊕ ι) R) :
    canonicalPoissonBracket ι R f g =
      -∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, pderiv a f * (Matrix.J ι R a b • pderiv b g) := by
  simp only [canonicalPoissonBracket_apply, Fintype.sum_sum_type, Matrix.J,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, Matrix.one_apply, ite_smul, one_smul, Matrix.neg_apply, neg_smul,
    mul_ite, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have h1 : ∀ i : ι, (∑ b : ι, if i = b then
      pderiv (Sum.inl i) f * pderiv (Sum.inr b) g else 0) =
      pderiv (Sum.inl i) f * pderiv (Sum.inr i) g := by
    intro i; simp
  have h2 : ∀ i : ι, (∑ b : ι, if i = b then
      pderiv (Sum.inr i) f * pderiv (Sum.inl b) g else 0) =
      pderiv (Sum.inr i) f * pderiv (Sum.inl i) g := by
    intro i; simp
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

open scoped Matrix in
/-- A linear change of variables `W_a = ∑_b M_{ab} X_b` by a symplectic matrix
`M ∈ Matrix.symplecticGroup ι R` preserves the canonical Poisson bracket relations
`[W_a, W_b] = -(Matrix.J ι R)_{ab}`. -/
theorem canonicalPoissonBracket_linear_symplectic [DecidableEq ι]
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (hM : M ∈ Matrix.symplecticGroup ι R) (a b : ι ⊕ ι) :
    canonicalPoissonBracket ι R
      (∑ k : ι ⊕ ι, M a k • X k) (∑ l : ι ⊕ ι, M b l • X l) =
      C (-Matrix.J ι R a b) := by
  rw [canonicalPoissonBracket_eq_sum_J]
  have hp : ∀ (u v : ι ⊕ ι),
      pderiv v (∑ k : ι ⊕ ι, M u k • X k) = C (M u v) := by
    intro u v
    rw [map_sum]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, pderiv_C_mul, pderiv_X,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hMJ : (M * Matrix.J ι R * Mᵀ) a b = Matrix.J ι R a b := by
    rw [(SymplecticGroup.mem_iff).mp hM]
  simp_rw [hp, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul, ← map_sum]
  rw [← map_neg]
  congr 2
  calc
    ∑ x : ι ⊕ ι, ∑ x_1 : ι ⊕ ι, M a x * (Matrix.J ι R x x_1 * M b x_1)
        = ∑ x_1 : ι ⊕ ι, ∑ x : ι ⊕ ι, (M a x * Matrix.J ι R x x_1) * M b x_1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [mul_assoc]
    _ = (M * Matrix.J ι R * Mᵀ) a b := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    _ = Matrix.J ι R a b := hMJ

/-- If `f` is homogeneous of degree `m ≥ 1` and `g` is homogeneous of degree `n ≥ 1`, then
`[f, g]` is homogeneous of degree `m + n - 2`. -/
theorem IsHomogeneous.canonicalPoissonBracket
    {f g : MvPolynomial (ι ⊕ ι) R} {m n : ℕ}
    (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (MvPolynomial.canonicalPoissonBracket ι R f g).IsHomogeneous (m + n - 2) := by
  have hdeg : m - 1 + (n - 1) = m + n - 2 := by omega
  rw [canonicalPoissonBracket_apply]
  refine IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ ?_
  refine IsHomogeneous.sub ?_ ?_
  · rw [← hdeg]
    exact hf.pderiv.mul hg.pderiv
  · rw [← hdeg]
    exact hf.pderiv.mul hg.pderiv

/-- The bracket of a quadratic homogeneous polynomial with a homogeneous polynomial of degree
`n` is homogeneous of degree `n`. -/
theorem IsHomogeneous.canonicalPoissonBracket_two
    {f g : MvPolynomial (ι ⊕ ι) R} {n : ℕ}
    (hf : f.IsHomogeneous 2) (hg : g.IsHomogeneous n) :
    (MvPolynomial.canonicalPoissonBracket ι R f g).IsHomogeneous n := by
  rcases n with _ | n
  · classical
    have hgC : g = C (g.coeff 0) := by
      ext d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [hg.coeff_eq_zero (by simpa [Finsupp.degree_eq_zero_iff] using hd), coeff_C]
        simp [Ne.symm hd]
    rw [hgC]
    simp [isHomogeneous_zero]
  · simpa using IsHomogeneous.canonicalPoissonBracket ι R hf hg (by omega) (by omega)

/-- The bracket of a quartic homogeneous polynomial with a linear homogeneous polynomial is
homogeneous of degree `3`. -/
theorem IsHomogeneous.canonicalPoissonBracket_four_one
    {f g : MvPolynomial (ι ⊕ ι) R}
    (hf : f.IsHomogeneous 4) (hg : g.IsHomogeneous 1) :
    (MvPolynomial.canonicalPoissonBracket ι R f g).IsHomogeneous 3 := by
  simpa using IsHomogeneous.canonicalPoissonBracket ι R hf hg (by omega) (by omega)

/-- The bracket of two quartic homogeneous polynomials is homogeneous of degree `6`. -/
theorem IsHomogeneous.canonicalPoissonBracket_four_four
    {f g : MvPolynomial (ι ⊕ ι) R}
    (hf : f.IsHomogeneous 4) (hg : g.IsHomogeneous 4) :
    (MvPolynomial.canonicalPoissonBracket ι R f g).IsHomogeneous 6 := by
  simpa using IsHomogeneous.canonicalPoissonBracket ι R hf hg (by omega) (by omega)

/-- Iterated adjoint Lie operator `[f, ·]^k` on `MvPolynomial (ι ⊕ ι) R`. -/
noncomputable def poissonAdIterate (f : MvPolynomial (ι ⊕ ι) R) :
    ℕ → MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R
  | 0 => LinearMap.id
  | k + 1 => (MvPolynomial.canonicalPoissonBracket ι R f).comp (poissonAdIterate f k)

@[simp]
theorem poissonAdIterate_zero (f g : MvPolynomial (ι ⊕ ι) R) :
    poissonAdIterate ι R f 0 g = g := by
  rw [poissonAdIterate]
  rfl

@[simp]
theorem poissonAdIterate_succ (f : MvPolynomial (ι ⊕ ι) R) (k : ℕ)
    (g : MvPolynomial (ι ⊕ ι) R) :
    poissonAdIterate ι R f (k + 1) g =
      MvPolynomial.canonicalPoissonBracket ι R f (poissonAdIterate ι R f k g) := by
  rw [poissonAdIterate]
  rfl

@[simp]
theorem poissonAdIterate_C (f : MvPolynomial (ι ⊕ ι) R) (k : ℕ) (a : R) :
    poissonAdIterate ι R f k (C a) = if k = 0 then C a else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [poissonAdIterate_succ, ih, Nat.succ_ne_zero, ↓reduceIte]
    split_ifs <;> simp

theorem IsHomogeneous.poissonAdIterate_two
    {f g : MvPolynomial (ι ⊕ ι) R} {n : ℕ}
    (hf : f.IsHomogeneous 2) (hg : g.IsHomogeneous n) (k : ℕ) :
    (poissonAdIterate ι R f k g).IsHomogeneous n := by
  induction k with
  | zero => simpa using hg
  | succ k ih => exact IsHomogeneous.canonicalPoissonBracket_two ι R hf ih

/-- If `f` is homogeneous of degree `m ≥ 2` and `g` is homogeneous of degree `n ≥ 1`, then the
`k`-th iterated adjoint `[f, ·]^k g` is homogeneous of degree `n + k * (m - 2)`. -/
theorem IsHomogeneous.poissonAdIterate
    {f g : MvPolynomial (ι ⊕ ι) R} {m n : ℕ}
    (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n) (hm : 2 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    (MvPolynomial.poissonAdIterate ι R f k g).IsHomogeneous (n + k * (m - 2)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have h := IsHomogeneous.canonicalPoissonBracket ι R hf ih (by omega) (by omega)
    have heq : m + (n + k * (m - 2)) - 2 = n + (k + 1) * (m - 2) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rwa [heq] at h

theorem IsHomogeneous.poissonAdIterate_four_deg
    {f g : MvPolynomial (ι ⊕ ι) R}
    (hf : f.IsHomogeneous 4) (hg : g.IsHomogeneous 1) (k : ℕ) :
    (MvPolynomial.poissonAdIterate ι R f k g).IsHomogeneous (1 + 2 * k) := by
  have h := IsHomogeneous.poissonAdIterate ι R hf hg (by omega) (by omega) k
  rwa [show 1 + k * (4 - 2) = 1 + 2 * k by omega] at h

end CommRing

section RationalAlgebra

variable (ι : Type*) [Fintype ι]
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Truncated Lie exponential `∑_{k=0}^N (k!)⁻¹ [f, ·]^k` on `MvPolynomial (ι ⊕ ι) R`. -/
noncomputable def lieExpTrunc (N : ℕ) (f : MvPolynomial (ι ⊕ ι) R) :
    MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R :=
  ∑ k ∈ Finset.range (N + 1), ((Nat.factorial k : ℚ)⁻¹) • poissonAdIterate ι R f k

theorem lieExpTrunc_apply (N : ℕ) (f g : MvPolynomial (ι ⊕ ι) R) :
    lieExpTrunc ι R N f g =
      ∑ k ∈ Finset.range (N + 1), ((Nat.factorial k : ℚ)⁻¹) • poissonAdIterate ι R f k g := by
  simp [lieExpTrunc]

private lemma sum_range_split_two {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 1 ≤ N) (u : ℕ → M) :
    ∑ k ∈ Finset.range (N + 1), u k =
      u 0 + u 1 + ∑ k ∈ Finset.range (N - 1), u (k + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h1 : 1 + m + 1 = m + 2 := by omega
  have h2 : 1 + m - 1 = m := by omega
  rw [h1, h2, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [add_assoc, add_comm, add_left_comm]

private lemma sum_range_split_one {M : Type*} [AddCommMonoid M] (N : ℕ) (u : ℕ → M) :
    ∑ k ∈ Finset.range (N + 1), u k = u 0 + ∑ k ∈ Finset.range N, u (k + 1) := by
  rw [Finset.sum_range_succ']
  simp [add_comm]

omit [Fintype ι] [Algebra ℚ R] in
private lemma homogeneousComponent_eq_zero_of_isHomogeneous
    {p : MvPolynomial (ι ⊕ ι) R} {m d : ℕ}
    (hp : p.IsHomogeneous m) (hdm : d < m) :
    homogeneousComponent d p = 0 := by
  ext c
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hc
  · exact hp.coeff_eq_zero (by omega)
  · rfl

/-- When `[f, [f, g]] = 0`, the truncated Lie exponential stabilizes at first order:
`exp_N([f, ·]) g = g + [f, g]` for every `N ≥ 1`. -/
theorem lieExpTrunc_eq_add_of_ad_sq_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {f g : MvPolynomial (ι ⊕ ι) R} (h2 : poissonAdIterate ι R f 2 g = 0) :
    lieExpTrunc ι R N f g = g + MvPolynomial.canonicalPoissonBracket ι R f g := by
  have had : ∀ m : ℕ, poissonAdIterate ι R f (m + 2) g = 0 := by
    intro m
    induction m with
    | zero => simpa using h2
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, poissonAdIterate_succ, ih, map_zero]
  rw [lieExpTrunc_apply, sum_range_split_two hN]
  have hrest : ∑ k ∈ Finset.range (N - 1),
      ((Nat.factorial (k + 2) : ℚ)⁻¹) • poissonAdIterate ι R f (k + 2) g = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [had k, smul_zero]
  rw [hrest, add_zero]
  simp [one_smul]

/-- For a quartic homogeneous generator `f` and linear homogeneous `g`, all terms of order
`k ≥ 2` in `exp_N([f, ·]) g` have degree `1 + 2k ≥ 5`, so the homogeneous components of
degree `d ≤ 3` coincide with `g + [f, g]`. -/
theorem homogeneousComponent_lieExpTrunc_four_one {N d : ℕ} (hN : 1 ≤ N) (hd : d ≤ 3)
    {f g : MvPolynomial (ι ⊕ ι) R}
    (hf : f.IsHomogeneous 4) (hg : g.IsHomogeneous 1) :
    homogeneousComponent d (lieExpTrunc ι R N f g) =
      homogeneousComponent d (g + MvPolynomial.canonicalPoissonBracket ι R f g) := by
  rw [lieExpTrunc_apply, map_sum, sum_range_split_two hN]
  have hrest : ∑ k ∈ Finset.range (N - 1),
      homogeneousComponent d
        (((Nat.factorial (k + 2) : ℚ)⁻¹) • poissonAdIterate ι R f (k + 2) g) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← IsScalarTower.algebraMap_smul R, map_smul,
      homogeneousComponent_eq_zero_of_isHomogeneous (ι := ι) (R := R)
        (IsHomogeneous.poissonAdIterate_four_deg ι R hf hg (k + 2)) (by omega),
      smul_zero]
  rw [hrest, add_zero]
  simp [map_add]

/-- Composition of two quartic truncated Lie exponentials on a linear variable agrees up to
third order (`d ≤ 3`) with the truncated exponential of their sum `f₁ + f₂` (truncated BCH). -/
theorem homogeneousComponent_lieExpTrunc_four_comp {N d : ℕ} (hN : 1 ≤ N) (hd : d ≤ 3)
    {f₁ f₂ g : MvPolynomial (ι ⊕ ι) R}
    (hf₁ : f₁.IsHomogeneous 4) (hf₂ : f₂.IsHomogeneous 4) (hg : g.IsHomogeneous 1) :
    homogeneousComponent d (lieExpTrunc ι R N f₁ (lieExpTrunc ι R N f₂ g)) =
      homogeneousComponent d (lieExpTrunc ι R N (f₁ + f₂) g) := by
  rw [homogeneousComponent_lieExpTrunc_four_one ι R hN hd (hf₁.add hf₂) hg, map_add, map_add]
  have hinner : lieExpTrunc ι R N f₂ g =
      g + MvPolynomial.canonicalPoissonBracket ι R f₂ g +
        ∑ k ∈ Finset.range (N - 1),
          ((Nat.factorial (k + 2) : ℚ)⁻¹) • poissonAdIterate ι R f₂ (k + 2) g := by
    rw [lieExpTrunc_apply, sum_range_split_two hN]
    simp
  rw [hinner, map_add, map_add, map_add, map_add,
    homogeneousComponent_lieExpTrunc_four_one ι R hN hd hf₁ hg]
  have hbrack2 : homogeneousComponent d
      (lieExpTrunc ι R N f₁ (MvPolynomial.canonicalPoissonBracket ι R f₂ g)) =
      homogeneousComponent d (MvPolynomial.canonicalPoissonBracket ι R f₂ g) := by
    rw [lieExpTrunc_apply, map_sum, sum_range_split_one N]
    have hzero : ∑ k ∈ Finset.range N,
        homogeneousComponent d
          (((Nat.factorial (k + 1) : ℚ)⁻¹) •
            poissonAdIterate ι R f₁ (k + 1) (MvPolynomial.canonicalPoissonBracket ι R f₂ g)) =
          0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← IsScalarTower.algebraMap_smul R, map_smul]
      have h3 : (MvPolynomial.canonicalPoissonBracket ι R f₂ g).IsHomogeneous 3 :=
        IsHomogeneous.canonicalPoissonBracket_four_one ι R hf₂ hg
      have hdeg : ∀ m,
          (poissonAdIterate ι R f₁ (m + 1)
            (MvPolynomial.canonicalPoissonBracket ι R f₂ g)).IsHomogeneous
            (3 + 2 * (m + 1)) := by
        intro m
        induction m with
        | zero =>
          simpa using IsHomogeneous.canonicalPoissonBracket ι R hf₁ h3 (by omega) (by omega)
        | succ m ihm =>
          have hstep := IsHomogeneous.canonicalPoissonBracket ι R hf₁ ihm (by omega) (by omega)
          have heq : 4 + (3 + 2 * (m + 1)) - 2 = 3 + 2 * (m + 1 + 1) := by omega
          rwa [heq] at hstep
      rw [homogeneousComponent_eq_zero_of_isHomogeneous (ι := ι) (R := R) (hdeg k) (by omega),
        smul_zero]
    rw [hzero, add_zero]
    simp
  have htail : homogeneousComponent d
      (lieExpTrunc ι R N f₁
        (∑ k ∈ Finset.range (N - 1),
          ((Nat.factorial (k + 2) : ℚ)⁻¹) • poissonAdIterate ι R f₂ (k + 2) g)) = 0 := by
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← IsScalarTower.algebraMap_smul R, map_smul, ← IsScalarTower.algebraMap_smul R,
      map_smul, lieExpTrunc_apply, map_sum]
    have hk_hom : (poissonAdIterate ι R f₂ (k + 2) g).IsHomogeneous (1 + 2 * (k + 2)) :=
      IsHomogeneous.poissonAdIterate_four_deg ι R hf₂ hg (k + 2)
    have hsum_zero : ∑ m ∈ Finset.range (N + 1),
        homogeneousComponent d
          (((Nat.factorial m : ℚ)⁻¹) •
            poissonAdIterate ι R f₁ m (poissonAdIterate ι R f₂ (k + 2) g)) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [← IsScalarTower.algebraMap_smul R, map_smul]
      have hm_hom : ∀ r,
          (poissonAdIterate ι R f₁ r (poissonAdIterate ι R f₂ (k + 2) g)).IsHomogeneous
            (1 + 2 * (k + 2) + 2 * r) := by
        intro r
        induction r with
        | zero => simpa using hk_hom
        | succ r ihr =>
          have hstep := IsHomogeneous.canonicalPoissonBracket ι R hf₁ ihr (by omega) (by omega)
          have heq : 4 + (1 + 2 * (k + 2) + 2 * r) - 2 = 1 + 2 * (k + 2) + 2 * (r + 1) := by omega
          rwa [heq] at hstep
      rw [homogeneousComponent_eq_zero_of_isHomogeneous (ι := ι) (R := R) (hm_hom m) (by omega),
        smul_zero]
    rw [hsum_zero, smul_zero]
  rw [hbrack2, htail, add_zero, LinearMap.add_apply, map_add, map_add]
  abel

end RationalAlgebra

end MvPolynomial
