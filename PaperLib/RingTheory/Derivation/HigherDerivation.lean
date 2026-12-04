module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.MakarLimanov
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Derivation.Lie

import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Derivation.Basic

/-!
# Hasse–Schmidt Higher Derivations: Constructors, Product Leibniz Rule, and Exponentials

This module extends the canonical Layer 3 theory of Hasse–Schmidt higher derivations
`Algebra.HigherDerivation` (`PaperLib.AlgebraicGeometry.AffineSurfaceFibration.MakarLimanov`)
with general commutative-algebraic infrastructure:

1. **Range-indexed Leibniz rule and normalized constructor**
   (`Algebra.HigherDerivation.apply_mul_eq_sum_range`,
   `Algebra.HigherDerivation.apply_one_eq_zero_of_normalized_leibniz`,
   `Algebra.HigherDerivation.ofNormalizedLeibniz`):
   over any commutative semiring `A` with additive cancellation, normalization `f 0 = LinearMap.id`
   together with the Leibniz rule `f n (a * b) = ∑ i ∈ Finset.range (n + 1), f i a * f (n - i) b`
   automatically forces `f n 1 = 0` for all `n > 0`, yielding `ofNormalizedLeibniz`.
2. **Degree-1 derivation and generalized finite-product Leibniz rule**
   (`Algebra.HigherDerivation.IsNormalized.toDerivation`,
   `Algebra.HigherDerivation.apply_prod_piAntidiag`,
   `Algebra.HigherDerivation.apply_prod_finset`,
   `Algebra.HigherDerivation.apply_prod`,
   `Algebra.HigherDerivation.apply_prod_finAntidiagonal`,
   `Algebra.HigherDerivation.apply_pow`):
   for a normalized higher derivation `D`, `D 1` forms a genuine `Derivation R A A`; for an
   arbitrary `D : HigherDerivation R A`, `D n (∏ i ∈ s, f i)` expands over `Finset.piAntidiag`
   and `Finset.finsuppAntidiag` without requiring normalization.
3. **Trivial, index-dilated, and exponential higher derivations**
   (`Algebra.HigherDerivation.trivial`, `Algebra.HigherDerivation.dilate`,
   `Algebra.HigherDerivation.exp`):
   construction of the identity higher derivation (`0 ↦ id`, `n + 1 ↦ 0`), index dilation by a
   positive integer `k`, and the exponential higher derivation `exp d n = (n!)⁻¹ • d ^ n` of an
   ordinary `R`-derivation `d : Derivation R A A` over any `ℚ`-algebra `R`, establishing
   normalization, iterativity, `(isNormalized_exp d).toDerivation = d`, and equivalence between
   local finiteness of `exp d` and local nilpotency of `d`.
4. **Composition and monoid structure**
   (`Algebra.HigherDerivation.comp`, `Algebra.HigherDerivation.instMonoid`,
   `Algebra.HigherDerivation.IsNormalized.toDerivation_comp`):
   convolution composition `(D.comp E) n = ∑_{i+j=n} D i ∘ E j` equips `HigherDerivation R A`
   with a monoid structure preserving normalization and local finiteness and realizing degree-1
   additivity.
5. **Non-vacuity and sharpness witnesses** (`[Nontrivial R]`):
   `exp Polynomial.derivative'` on `R[X]` as an explicit nontrivial LFI higher derivation,
   failure of `apply_zero_one` for the zero sequence satisfying the Leibniz rule, a non-normalized
   higher derivation on `R[X]`, and `dilate (exp Polynomial.derivative') 2` as a normalized,
   locally finite, non-iterative higher derivation.

## Main declarations

- `Derivation.toEndLieHom`
- `Algebra.HigherDerivation.apply_mul_eq_sum_range`
- `Algebra.HigherDerivation.apply_one_eq_zero_of_normalized_leibniz`
- `Algebra.HigherDerivation.ofNormalizedLeibniz`
- `Algebra.HigherDerivation.IsNormalized.toDerivation`
- `Algebra.HigherDerivation.apply_prod_piAntidiag`
- `Algebra.HigherDerivation.apply_prod_finset`
- `Algebra.HigherDerivation.apply_prod`
- `Algebra.HigherDerivation.apply_prod_finAntidiagonal`
- `Algebra.HigherDerivation.apply_pow`
- `Algebra.HigherDerivation.trivial`
- `Algebra.HigherDerivation.dilate`
- `Algebra.HigherDerivation.exp`
- `Algebra.HigherDerivation.isNormalized_exp`
- `Algebra.HigherDerivation.isIterative_exp`
- `Algebra.HigherDerivation.exp_toDerivation_eq`
- `Algebra.HigherDerivation.comp`
- `Algebra.HigherDerivation.instMonoid`
-/

@[expose] public section

open scoped Polynomial

namespace Derivation

section ToEndLieHom

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical Lie algebra homomorphism `Derivation R A A →ₗ⁅R⁆ Module.End R A` sending a
derivation to its underlying `R`-linear endomorphism of `A`. -/
def toEndLieHom : Derivation R A A →ₗ⁅R⁆ Module.End R A where
  toFun d := d.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

/-- Definitional unfolding of `Derivation.toEndLieHom`. -/
theorem toEndLieHom_def (d : Derivation R A A) :
    (toEndLieHom (R := R) (A := A)) d = d.toLinearMap := rfl

@[simp, grind =] theorem toEndLieHom_apply (d : Derivation R A A) :
    (toEndLieHom (R := R) (A := A)) d = d.toLinearMap := rfl

end ToEndLieHom

end Derivation

namespace Algebra
namespace HigherDerivation

/-! ### 1. Range-indexed Leibniz rule and normalized constructor -/

section NormalizedLeibniz

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Range-indexed form of the Hasse–Schmidt Leibniz rule:
`D n (a * b) = ∑ i ∈ Finset.range (n + 1), D i a * D (n - i) b`. -/
theorem apply_mul_eq_sum_range (D : HigherDerivation R A) (n : ℕ) (a b : A) :
    D n (a * b) = ∑ i ∈ Finset.range (n + 1), D i a * D (n - i) b := by
  rw [D.apply_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ D i a * D j b)]

/-- Degree-1 Leibniz expansion for a normalized higher derivation. -/
theorem IsNormalized.apply_one_mul {D : HigherDerivation R A} (hN : D.IsNormalized) (a b : A) :
    D 1 (a * b) = a * D 1 b + b * D 1 a := by
  rw [hN.apply_succ_mul 0 a b]
  simp [hN.apply_zero, mul_comm]

/-- Over a commutative semiring with additive cancellation, any sequence of `R`-linear
endomorphisms `f` with `f 0 = LinearMap.id` satisfying the Leibniz rule satisfies `f n 1 = 0` for
all `n > 0`. -/
theorem apply_one_eq_zero_of_normalized_leibniz [IsCancelAdd A]
    {f : ℕ → (A →ₗ[R] A)} (h0 : f 0 = LinearMap.id)
    (hleib : ∀ n a b, f n (a * b) = ∑ i ∈ Finset.range (n + 1), f i a * f (n - i) b) :
    ∀ {n : ℕ}, 0 < n → f n 1 = 0 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hmul := hleib (m + 1) 1 1
    rw [one_mul, Finset.sum_range_succ', Finset.sum_range_succ] at hmul
    have hmid : ∑ i ∈ Finset.range m, f (i + 1) 1 * f (m + 1 - (i + 1)) 1 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [ih (i + 1) (by omega) (Nat.succ_pos i), zero_mul]
    have hf0 : f 0 1 = 1 := by rw [h0, LinearMap.id_apply]
    simp only [Nat.sub_zero, Nat.sub_self, hf0, one_mul, mul_one, hmid, zero_add] at hmul
    exact (add_eq_left.mp hmul.symm)

/-- Construct a `HigherDerivation R A` from a sequence `f : ℕ → (A →ₗ[R] A)` satisfying
`f 0 = LinearMap.id` and the range-indexed Leibniz rule, automatically deducing `f n 1 = 0` for
`n > 0`. -/
def ofNormalizedLeibniz [IsCancelAdd A] (f : ℕ → (A →ₗ[R] A)) (h0 : f 0 = LinearMap.id)
    (hleib : ∀ n a b, f n (a * b) = ∑ i ∈ Finset.range (n + 1), f i a * f (n - i) b) :
    HigherDerivation R A where
  toFun := f
  map_one' n := by
    cases n with
    | zero => simp [h0]
    | succ n =>
      simp [apply_one_eq_zero_of_normalized_leibniz h0 hleib (Nat.succ_pos n)]
  leibniz' n a b := by
    rw [hleib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i a * f j b)]

/-- Underlying linear map formula for `Algebra.HigherDerivation.ofNormalizedLeibniz`. -/
theorem ofNormalizedLeibniz_linearMap [IsCancelAdd A] (f : ℕ → (A →ₗ[R] A))
    (h0 : f 0 = LinearMap.id)
    (hleib : ∀ n a b, f n (a * b) = ∑ i ∈ Finset.range (n + 1), f i a * f (n - i) b)
    (n : ℕ) : ofNormalizedLeibniz f h0 hleib n = f n := rfl

@[simp, grind =] theorem ofNormalizedLeibniz_apply [IsCancelAdd A] (f : ℕ → (A →ₗ[R] A))
    (h0 : f 0 = LinearMap.id)
    (hleib : ∀ n a b, f n (a * b) = ∑ i ∈ Finset.range (n + 1), f i a * f (n - i) b)
    (n : ℕ) (a : A) : ofNormalizedLeibniz f h0 hleib n a = f n a := rfl

/-- Any higher derivation built via `ofNormalizedLeibniz` is normalized. -/
theorem isNormalized_ofNormalizedLeibniz [IsCancelAdd A] (f : ℕ → (A →ₗ[R] A))
    (h0 : f 0 = LinearMap.id)
    (hleib : ∀ n a b, f n (a * b) = ∑ i ∈ Finset.range (n + 1), f i a * f (n - i) b) :
    (ofNormalizedLeibniz f h0 hleib).IsNormalized :=
  (isNormalized_iff _).mpr h0

end NormalizedLeibniz

/-! ### 2. Degree-1 derivation and generalized finite-product Leibniz rule -/

section ProductLeibniz

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The degree-1 component `D 1` of a normalized higher derivation `D` is an ordinary
`R`-derivation `A → A`. -/
def IsNormalized.toDerivation {D : HigherDerivation R A} (hN : D.IsNormalized) :
    Derivation R A A where
  toLinearMap := D 1
  map_one_eq_zero' := D.apply_succ_one 0
  leibniz' a b := by
    rw [hN.apply_one_mul a b, smul_eq_mul, smul_eq_mul]

/-- Underlying linear map of `IsNormalized.toDerivation`. -/
theorem IsNormalized.toDerivation_toLinearMap {D : HigherDerivation R A} (hN : D.IsNormalized) :
    (hN.toDerivation : A →ₗ[R] A) = D 1 := rfl

@[simp, grind =] theorem IsNormalized.toDerivation_apply {D : HigherDerivation R A}
    (hN : D.IsNormalized) (a : A) : hN.toDerivation a = D 1 a := rfl

/-- Generalized finite-product Leibniz rule over `Finset.piAntidiag` for an arbitrary (not
necessarily normalized) higher derivation. -/
theorem apply_prod_piAntidiag (D : HigherDerivation R A) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → A) (n : ℕ) :
    D n (∏ i ∈ s, f i) = ∑ p ∈ Finset.piAntidiag s n, ∏ i ∈ s, D (p i) (f i) := by
  induction s using Finset.cons_induction generalizing n with
  | empty =>
    rw [Finset.prod_empty, D.apply_one, Finset.piAntidiag_empty]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, D.apply_mul, Finset.piAntidiag_cons ha n, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [ih ij.2, Finset.mul_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpa : p a = 0 := by
      by_contra hne
      exact ha ((Finset.mem_piAntidiag.mp hp).2 a hne)
    rw [Finset.prod_cons, addRightEmbedding_apply, Pi.add_apply, ite_eq_left rfl, hpa, zero_add]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    simp [hia]

private lemma sum_finsuppAntidiag_eq_sum_piAntidiag {ι M : Type*} [DecidableEq ι]
    [AddCommMonoid M] (s : Finset ι) (n : ℕ) (F : (ι → ℕ) → M) :
    ∑ p ∈ Finset.finsuppAntidiag s n, F p = ∑ p ∈ Finset.piAntidiag s n, F p := by
  refine Finset.sum_bij (fun p _ ↦ (p : ι → ℕ)) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun g hg ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_finsuppAntidiag] at hp
    exact Finset.mem_piAntidiag.mpr ⟨hp.1, fun i hi ↦ hp.2 (Finsupp.mem_support_iff.mpr hi)⟩
  · exact DFunLike.coe_injective h
  · rw [Finset.mem_piAntidiag] at hg
    refine ⟨⟨s.filter (g · ≠ 0), g, fun i ↦ by
      simp only [Finset.mem_filter, ne_eq, and_iff_right_iff_imp]
      exact hg.2 i⟩, Finset.mem_finsuppAntidiag.mpr ⟨hg.1, Finset.filter_subset _ _⟩, rfl⟩

/-- Generalized finite-product Leibniz rule over `Finset.finsuppAntidiag` for an arbitrary (not
necessarily normalized) higher derivation. -/
theorem apply_prod_finset (D : HigherDerivation R A) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → A) (n : ℕ) :
    D n (∏ i ∈ s, f i) = ∑ p ∈ Finset.finsuppAntidiag s n, ∏ i ∈ s, D (p i) (f i) := by
  rw [D.apply_prod_piAntidiag s f n]
  exact (sum_finsuppAntidiag_eq_sum_piAntidiag s n (fun p ↦ ∏ i ∈ s, D (p i) (f i))).symm

/-- Generalized finite-product Leibniz rule for a `Fintype`-indexed product over
`Finset.piAntidiag Finset.univ`. -/
theorem apply_prod (D : HigherDerivation R A) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → A) (n : ℕ) :
    D n (∏ i : ι, f i) = ∑ p ∈ Finset.piAntidiag Finset.univ n, ∏ i : ι, D (p i) (f i) :=
  D.apply_prod_piAntidiag Finset.univ f n

/-- Generalized finite-product Leibniz rule for `Fin d`-indexed tuples using
`Finset.finAntidiagonal`. -/
theorem apply_prod_finAntidiagonal (D : HigherDerivation R A) {d : ℕ}
    (f : Fin d → A) (n : ℕ) :
    D n (∏ i : Fin d, f i) = ∑ p ∈ Finset.finAntidiagonal d n, ∏ i : Fin d, D (p i) (f i) := by
  rw [D.apply_prod f n]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext p
  simp

/-- Power Leibniz rule `D n (a ^ k) = ∑_{p_0 + ... + p_{k-1} = n} ∏_i D (p i) a`. -/
theorem apply_pow (D : HigherDerivation R A) (a : A) (k n : ℕ) :
    D n (a ^ k) = ∑ p ∈ Finset.finAntidiagonal k n, ∏ i : Fin k, D (p i) a := by
  simpa using D.apply_prod_finAntidiagonal (fun _ : Fin k ↦ a) n

end ProductLeibniz

/-! ### 3. Trivial, index-dilated, and exponential higher derivations -/

section TrivialAndDilate

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

variable (R A) in
/-- The trivial higher derivation on `A` over `R`: degree `0` acts as `LinearMap.id` and every
positive degree acts as `0`. -/
def trivial : HigherDerivation R A where
  toFun
    | 0 => LinearMap.id
    | _ + 1 => 0
  map_one' n := by cases n <;> simp
  leibniz' n a b := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [LinearMap.zero_apply]
      symm
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rcases eq_or_ne ij.1 0 with h1 | h1
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ij.2 ≠ 0)
        simp [hk]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        simp [hk]

@[simp, grind =] theorem trivial_zero (a : A) : trivial R A 0 a = a := rfl

@[simp, grind =] theorem trivial_succ (n : ℕ) (a : A) : trivial R A (n + 1) a = 0 := rfl

/-- Pointwise formula for `Algebra.HigherDerivation.trivial`. -/
theorem trivial_apply (n : ℕ) (a : A) : trivial R A n a = if n = 0 then a else 0 := by
  cases n <;> rfl

variable (R A) in
/-- The trivial higher derivation is normalized. -/
theorem isNormalized_trivial : (trivial R A).IsNormalized := by rw [isNormalized_iff]; ext a; simp

variable (R A) in
/-- The trivial higher derivation is locally finite. -/
theorem isLocallyFinite_trivial : (trivial R A).IsLocallyFinite := fun _ ↦
  ⟨1, fun n hn ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn; simp⟩

variable (R A) in
/-- The trivial higher derivation is iterative. -/
theorem isIterative_trivial : (trivial R A).IsIterative := fun i j a ↦ by
  rcases i with _ | i <;> rcases j with _ | j
  · simp
  · simp
  · simp
  · simp only [trivial_succ, map_zero]
    rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by omega, trivial_succ, smul_zero]

variable (R A) in
/-- The trivial higher derivation is locally finite iterative (LFI). -/
theorem isLFI_trivial : (trivial R A).IsLFI :=
  ⟨isNormalized_trivial R A, isLocallyFinite_trivial R A, isIterative_trivial R A⟩

@[simp] theorem toDerivation_trivial : (isNormalized_trivial R A).toDerivation = 0 := by ext a; simp

@[simp] theorem kerSubalgebra_trivial :
    (trivial R A).kerSubalgebra (isNormalized_trivial R A) = ⊤ := by
  ext a
  simp only [mem_kerSubalgebra_iff, Algebra.mem_top, iff_true]
  exact fun n hn ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn; simp

/-- Index dilation of a higher derivation `D` by a positive integer `k`: degree `k * m` acts as
`D m`, and all indices not divisible by `k` act as `0`. -/
def dilate (D : HigherDerivation R A) (k : ℕ) (hk : 0 < k) : HigherDerivation R A where
  toFun n := if k ∣ n then D (n / k) else 0
  map_one' n := by
    by_cases hd : k ∣ n
    · simp only [hd, ↓reduceIte, D.apply_one]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hdiv : n / k ≠ 0 :=
          Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd) hk)
        simp [hn0, hdiv]
    · have hn0 : n ≠ 0 := fun h0 ↦ hd (h0 ▸ dvd_zero k)
      simp [hd, hn0]
  leibniz' n a b := by
    classical
    by_cases hd : k ∣ n
    · rcases hd with ⟨m, rfl⟩
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ hk, D.apply_mul]
      have hfilt : ∑ ij ∈ Finset.antidiagonal (k * m),
          (if k ∣ ij.1 then D (ij.1 / k) else 0) a * (if k ∣ ij.2 then D (ij.2 / k) else 0) b =
          ∑ ij ∈ (Finset.antidiagonal (k * m)).filter (fun ij : ℕ × ℕ ↦ k ∣ ij.1 ∧ k ∣ ij.2),
            D (ij.1 / k) a * D (ij.2 / k) b := by
        rw [← Finset.sum_filter_of_ne (p := fun ij : ℕ × ℕ ↦ k ∣ ij.1 ∧ k ∣ ij.2)]
        · exact Finset.sum_congr rfl fun ij hij ↦ by
            rcases (Finset.mem_filter.mp hij).2 with ⟨h1, h2⟩; simp [h1, h2]
        · intro ij _ hne; by_contra hnot; rw [not_and_or] at hnot
          rcases hnot with h1 | h2
          · exact hne (by simp [h1])
          · exact hne (by simp [h2])
      rw [hfilt]
      refine Finset.sum_bij' (fun p _ ↦ (k * p.1, k * p.2)) (fun ij _ ↦ (ij.1 / k, ij.2 / k))
        ?_ ?_ ?_ ?_ (fun p _ ↦ by rw [Nat.mul_div_right _ hk, Nat.mul_div_right _ hk])
      · intro p hp; rw [Finset.mem_antidiagonal] at hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨by rw [← mul_add, hp], dvd_mul_right _ _, dvd_mul_right _ _⟩
      · intro ij hij; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
        rw [Finset.mem_antidiagonal]
        rcases hij.2 with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        rw [hu, hv, Nat.mul_div_right _ hk, Nat.mul_div_right _ hk]; nlinarith [hij.1]
      · exact fun _ _ ↦ Prod.ext (Nat.mul_div_right _ hk) (Nat.mul_div_right _ hk)
      · intro ij hij; rcases (Finset.mem_filter.mp hij).2 with ⟨h1, h2⟩
        exact Prod.ext (Nat.mul_div_cancel' h1) (Nat.mul_div_cancel' h2)
    · simp only [hd, ↓reduceIte, LinearMap.zero_apply]
      symm
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      by_cases h1 : k ∣ ij.1
      · have h2 : ¬ k ∣ ij.2 := fun h2 ↦ hd (hij ▸ dvd_add h1 h2); simp [h2]
      · simp [h1]

@[simp, grind =] theorem dilate_apply (D : HigherDerivation R A) (k : ℕ) (hk : 0 < k)
    (n : ℕ) (a : A) : D.dilate k hk n a = if k ∣ n then D (n / k) a else 0 := by
  change (if k ∣ n then D (n / k) else 0) a = _; split_ifs <;> rfl

/-- Evaluation of `D.dilate k hk` at a multiple `k * m` recovers `D m`. -/
theorem dilate_mul_self (D : HigherDerivation R A) (k : ℕ) (hk : 0 < k) (m : ℕ) (a : A) :
    D.dilate k hk (k * m) a = D m a := by simp [Nat.mul_div_right _ hk]

/-- Normalization is invariant under positive index dilation. -/
theorem isNormalized_dilate_iff (D : HigherDerivation R A) (k : ℕ) (hk : 0 < k) :
    (D.dilate k hk).IsNormalized ↔ D.IsNormalized := by
  simp only [isNormalized_iff, LinearMap.ext_iff, dilate_apply, dvd_zero, ↓reduceIte, Nat.zero_div,
    LinearMap.id_apply]

/-- Local finiteness is invariant under positive index dilation. -/
theorem isLocallyFinite_dilate_iff (D : HigherDerivation R A) (k : ℕ) (hk : 0 < k) :
    (D.dilate k hk).IsLocallyFinite ↔ D.IsLocallyFinite := by
  simp only [isLocallyFinite_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h a
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [← dilate_mul_self D k hk m a]
    exact hN (k * m) (le_trans hm (Nat.le_mul_of_pos_left m hk))
  · obtain ⟨N, hN⟩ := h a
    refine ⟨k * N, fun n hn ↦ ?_⟩
    rw [dilate_apply]
    split_ifs with hd
    · exact hN (n / k) ((Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hn))
    · rfl

end TrivialAndDilate

section Exponential

variable {R A : Type*} [CommSemiring R] [Algebra ℚ R] [CommSemiring A] [Algebra R A]

private lemma algebraMap_inv_factorial_mul_choose (i j : ℕ) :
    algebraMap ℚ R ((i + j).factorial : ℚ)⁻¹ * (((i + j).choose i : ℕ) : R) =
      algebraMap ℚ R (i.factorial : ℚ)⁻¹ * algebraMap ℚ R (j.factorial : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
  congr 1
  have h : ((i + j).choose i * i.factorial * j.factorial : ℚ) = ((i + j).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have hc : ((i + j).choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]; field_simp

/-- The exponential higher derivation `exp d` associated to an ordinary `R`-derivation
`d : Derivation R A A` over a `ℚ`-algebra `R`, defined by
`(exp d) n = algebraMap ℚ R (n! : ℚ)⁻¹ • (d.toLinearMap ^ n)`. -/
def exp (d : Derivation R A A) : HigherDerivation R A where
  toFun n := algebraMap ℚ R (n.factorial : ℚ)⁻¹ • (d.toLinearMap ^ n)
  map_one' n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [LinearMap.smul_apply, pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe,
        d.map_one_eq_zero, map_zero, smul_zero]; simp
  leibniz' n a b := by
    rw [LinearMap.smul_apply, pow_apply_eq_iterate]
    change algebraMap ℚ R (n.factorial : ℚ)⁻¹ • d^[n] (a * b) = _
    rw [d.iterate_apply_mul n a b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij; subst n
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, algebraMap_inv_factorial_mul_choose]
    simp only [LinearMap.smul_apply, pow_apply_eq_iterate, Derivation.coeFn_coe]
    rw [smul_mul_smul_comm]

/-- Underlying linear-map formula for `Algebra.HigherDerivation.exp`. -/
theorem exp_linearMap (d : Derivation R A A) (n : ℕ) :
    exp d n = algebraMap ℚ R (n.factorial : ℚ)⁻¹ • (d.toLinearMap ^ n) := rfl

@[simp, grind =] theorem exp_apply (d : Derivation R A A) (n : ℕ) (a : A) :
    exp d n a = algebraMap ℚ R (n.factorial : ℚ)⁻¹ • (d^[n] a) := by
  change (algebraMap ℚ R (n.factorial : ℚ)⁻¹ • (d.toLinearMap ^ n)) a = _
  rw [LinearMap.smul_apply, pow_apply_eq_iterate, Derivation.coeFn_coe]

@[simp] theorem exp_zero (d : Derivation R A A) : exp d 0 = LinearMap.id := by ext a; simp

@[simp] theorem exp_one (d : Derivation R A A) : exp d 1 = d.toLinearMap := by ext a; simp

/-- The exponential higher derivation `exp d` is normalized. -/
theorem isNormalized_exp (d : Derivation R A A) : (exp d).IsNormalized := by
  rw [isNormalized_iff, exp_zero]

/-- The exponential higher derivation `exp d` is iterative. -/
theorem isIterative_exp (d : Derivation R A A) : (exp d).IsIterative := by
  rw [isIterative_iff]
  intro i j a
  change algebraMap ℚ R (i.factorial : ℚ)⁻¹ •
      (d.toLinearMap ^ i) (algebraMap ℚ R (j.factorial : ℚ)⁻¹ • (d.toLinearMap ^ j) a) =
    ((i + j).choose i) •
      (algebraMap ℚ R ((i + j).factorial : ℚ)⁻¹ • (d.toLinearMap ^ (i + j)) a)
  rw [LinearMap.map_smul, ← mul_apply_eq_comp, ← pow_add, smul_smul,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm (((i + j).choose i : ℕ) : R),
    algebraMap_inv_factorial_mul_choose]

@[simp] theorem exp_toDerivation_eq (d : Derivation R A A) :
    (isNormalized_exp d).toDerivation = d := by ext a; simp

@[simp] theorem exp_zero_derivation : exp (0 : Derivation R A A) = trivial R A := by
  ext n a
  cases n with
  | zero => simp
  | succ n =>
    rw [exp_apply, Function.iterate_succ_apply, zero_apply, iterate_map_zero, smul_zero,
      trivial_succ]

/-- Over a `ℚ`-algebra `R`, `exp d` is locally finite iff `d` is locally nilpotent. -/
theorem isLocallyFinite_exp_iff (d : Derivation R A A) :
    (exp d).IsLocallyFinite ↔ ∀ a : A, ∃ N : ℕ, d^[N] a = 0 := by
  rw [isLocallyFinite_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h a
    refine ⟨N, ?_⟩
    have h0 : exp d N a = 0 := hN N le_rfl
    rw [exp_apply] at h0
    have hfac := congr_arg (fun x : A ↦ algebraMap ℚ R (N.factorial : ℚ) • x) h0
    rw [smul_zero, smul_smul, ← map_mul,
      mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N), map_one, one_smul] at hfac
    exact hfac
  · obtain ⟨N, hN⟩ := h a
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [exp_apply, Function.iterate_add_apply, hN, iterate_map_zero, smul_zero]

/-- Over a `ℚ`-algebra `R`, `exp d` is LFI iff `d` is locally nilpotent. -/
theorem isLFI_exp_iff (d : Derivation R A A) :
    (exp d).IsLFI ↔ ∀ a : A, ∃ N : ℕ, d^[N] a = 0 := by
  rw [isLFI_iff, isLocallyFinite_exp_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨isNormalized_exp d, h, isIterative_exp d⟩⟩

/-- The kernel subalgebra of `exp d` coincides with the kernel `d a = 0` of `d`. -/
theorem mem_kerSubalgebra_exp_iff (d : Derivation R A A) {a : A} :
    a ∈ (exp d).kerSubalgebra (isNormalized_exp d) ↔ d a = 0 := by
  rw [mem_kerSubalgebra_iff]
  refine ⟨fun h ↦ by simpa using h 1 le_rfl, fun ha n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [exp_apply, Function.iterate_succ_apply, ha, iterate_map_zero, smul_zero]

end Exponential

/-! ### 4. Composition and monoid structure -/

section Composition

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

private lemma sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, ∑ pq ∈ Finset.antidiagonal ij.1, f pq.1 pq.2 ij.2 =
      ∑ ab ∈ Finset.antidiagonal n, ∑ qr ∈ Finset.antidiagonal ab.2, f ab.1 qr.1 qr.2 := by
  rw [Finset.sum_sigma' (s := Finset.antidiagonal n) (t := fun ij ↦ Finset.antidiagonal ij.1)
      (f := fun ij pq ↦ f pq.1 pq.2 ij.2),
    Finset.sum_sigma' (s := Finset.antidiagonal n) (t := fun ab ↦ Finset.antidiagonal ab.2)
      (f := fun ab qr ↦ f ab.1 qr.1 qr.2)]
  refine Finset.sum_bij'
    (fun s _ ↦ ⟨(s.2.1, s.2.2 + s.1.2), (s.2.2, s.1.2)⟩)
    (fun t _ ↦ ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨i, j⟩, ⟨p, q⟩⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs ⊢; exact ⟨by omega, True.intro⟩
  · rintro ⟨⟨a, b⟩, ⟨q, r⟩⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht ⊢; exact ⟨by omega, True.intro⟩
  · rintro ⟨⟨i, j⟩, ⟨p, q⟩⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
    refine Sigma.ext (Prod.ext ?_ rfl) (heq_of_eq (Prod.ext rfl rfl)); dsimp only; omega
  · rintro ⟨⟨a, b⟩, ⟨q, r⟩⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht
    refine Sigma.ext (Prod.ext rfl ?_) (heq_of_eq (Prod.ext rfl rfl)); dsimp only; omega

private lemma sum_antidiagonal_swap_middle {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → M) (m : ℕ) :
    ∑ qk ∈ Finset.antidiagonal m, ∑ kl ∈ Finset.antidiagonal qk.2, f qk.1 kl.1 kl.2 =
      ∑ ab ∈ Finset.antidiagonal m, ∑ qr ∈ Finset.antidiagonal ab.2, f qr.1 ab.1 qr.2 := by
  have hswap : ∀ uv ∈ Finset.antidiagonal m,
      ∑ pq ∈ Finset.antidiagonal uv.1, f pq.1 pq.2 uv.2 =
      ∑ pq ∈ Finset.antidiagonal uv.1, f pq.2 pq.1 uv.2 :=
    fun uv _ ↦ (Finset.Nat.sum_antidiagonal_swap (f := fun pq : ℕ × ℕ ↦ f pq.1 pq.2 uv.2)).symm
  rw [← sum_antidiagonal_assoc, Finset.sum_congr rfl hswap]
  exact sum_antidiagonal_assoc (fun a b c ↦ f b a c) m

/-- Convolution composition of higher derivations:
`(D.comp E) n = ∑ ij ∈ Finset.antidiagonal n, (D ij.1).comp (E ij.2)`. -/
def comp (D E : HigherDerivation R A) : HigherDerivation R A where
  toFun n := ∑ ij ∈ Finset.antidiagonal n, (D ij.1).comp (E ij.2)
  map_one' n := by
    rw [LinearMap.sum_apply]
    cases n with
    | zero => simp [D.apply_one, E.apply_one]
    | succ n =>
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [LinearMap.comp_apply, E.apply_one]
      split_ifs with h2
      · have h1 : ij.1 ≠ 0 := by omega
        simp [D.apply_one, h1]
      · simp
  leibniz' n a b := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, E.apply_mul, map_sum, D.apply_mul,
      Finset.sum_mul, Finset.mul_sum]
    have hswapL : ∀ ij ∈ Finset.antidiagonal n,
        ∑ kl ∈ Finset.antidiagonal ij.2,
          ∑ pq ∈ Finset.antidiagonal ij.1, D pq.1 (E kl.1 a) * D pq.2 (E kl.2 b) =
        ∑ pq ∈ Finset.antidiagonal ij.1,
          ∑ kl ∈ Finset.antidiagonal ij.2, D pq.1 (E kl.1 a) * D pq.2 (E kl.2 b) :=
      fun _ _ ↦ Finset.sum_comm
    have hswapR : ∀ uv ∈ Finset.antidiagonal n,
        ∑ ql ∈ Finset.antidiagonal uv.2,
          ∑ pk ∈ Finset.antidiagonal uv.1, D pk.1 (E pk.2 a) * D ql.1 (E ql.2 b) =
        ∑ pk ∈ Finset.antidiagonal uv.1,
          ∑ ql ∈ Finset.antidiagonal uv.2, D pk.1 (E pk.2 a) * D ql.1 (E ql.2 b) :=
      fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hswapL, Finset.sum_congr rfl hswapR,
      sum_antidiagonal_assoc (fun p q m ↦ ∑ kl ∈ Finset.antidiagonal m,
        D p (E kl.1 a) * D q (E kl.2 b))]
    have hmid : ∀ ab ∈ Finset.antidiagonal n,
        ∑ qr ∈ Finset.antidiagonal ab.2, ∑ kl ∈ Finset.antidiagonal qr.2,
          D ab.1 (E kl.1 a) * D qr.1 (E kl.2 b) =
        ∑ qr ∈ Finset.antidiagonal ab.2, ∑ kl ∈ Finset.antidiagonal qr.2,
          D ab.1 (E qr.1 a) * D kl.1 (E kl.2 b) :=
      fun ab _ ↦ sum_antidiagonal_swap_middle (fun q k l ↦ D ab.1 (E k a) * D q (E l b)) ab.2
    rw [Finset.sum_congr rfl hmid,
      ← sum_antidiagonal_assoc (fun p k m ↦ ∑ ql ∈ Finset.antidiagonal m,
        D p (E k a) * D ql.1 (E ql.2 b))]

/-- Underlying linear-map formula for `Algebra.HigherDerivation.comp`. -/
theorem comp_linearMap (D E : HigherDerivation R A) (n : ℕ) :
    D.comp E n = ∑ ij ∈ Finset.antidiagonal n, (D ij.1).comp (E ij.2) := rfl

@[simp, grind =] theorem comp_apply (D E : HigherDerivation R A) (n : ℕ) (a : A) :
    D.comp E n a = ∑ ij ∈ Finset.antidiagonal n, D ij.1 (E ij.2 a) := by simp [comp_linearMap]

/-- Composition of higher derivations is associative. -/
theorem comp_assoc (D E F : HigherDerivation R A) :
    (D.comp E).comp F = D.comp (E.comp F) := by
  ext n a; simp only [comp_apply, map_sum]
  exact sum_antidiagonal_assoc (fun i j k ↦ D i (E j (F k a))) n

/-- Left identity law `(trivial R A).comp D = D`. -/
@[simp] theorem trivial_comp (D : HigherDerivation R A) : (trivial R A).comp D = D := by
  ext n a
  rw [comp_apply, Finset.sum_eq_single (0, n)]
  · simp
  · intro ij hij hne; rw [Finset.mem_antidiagonal] at hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ hne (Prod.ext h0 (by omega)))
    simp [hk]
  · exact fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hmem

/-- Right identity law `D.comp (trivial R A) = D`. -/
@[simp] theorem comp_trivial (D : HigherDerivation R A) : D.comp (trivial R A) = D := by
  ext n a
  rw [comp_apply, Finset.sum_eq_single (n, 0)]
  · simp
  · intro ij hij hne; rw [Finset.mem_antidiagonal] at hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ hne (Prod.ext (by omega) h0))
    simp [hk]
  · exact fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hmem

/-- Convolution composition gives `HigherDerivation R A` a monoid structure with identity
`trivial R A`. -/
instance instMonoid : Monoid (HigherDerivation R A) where
  one := trivial R A
  mul := comp
  one_mul := trivial_comp
  mul_one := comp_trivial
  mul_assoc := comp_assoc

@[simp] theorem one_eq_trivial : (1 : HigherDerivation R A) = trivial R A := rfl

@[simp] theorem mul_eq_comp (D E : HigherDerivation R A) : D * E = D.comp E := rfl

/-- Composition preserves normalization of higher derivations. -/
theorem IsNormalized.comp {D E : HigherDerivation R A}
    (hD : D.IsNormalized) (hE : E.IsNormalized) : (D.comp E).IsNormalized := by
  rw [isNormalized_iff]; ext a; simp [hD.apply_zero, hE.apply_zero]

/-- Composition preserves local finiteness of higher derivations. -/
theorem IsLocallyFinite.comp {D E : HigherDerivation R A}
    (hD : D.IsLocallyFinite) (hE : E.IsLocallyFinite) : (D.comp E).IsLocallyFinite := by
  rw [isLocallyFinite_iff]; intro a
  obtain ⟨M, hM⟩ := hE a
  classical
  let bound : ℕ := (Finset.range M).sup fun j ↦ Classical.choose (hD (E j a))
  refine ⟨M + bound, fun n hn ↦ ?_⟩
  rw [comp_apply]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases hj : M ≤ ij.2
  · rw [hM ij.2 hj, map_zero]
  · have hle : Classical.choose (hD (E ij.2 a)) ≤ bound :=
      Finset.le_sup (f := fun j ↦ Classical.choose (hD (E j a)))
        (Finset.mem_range.mpr (Nat.not_le.mp hj))
    exact Classical.choose_spec (hD (E ij.2 a)) ij.1 (by omega)

theorem IsNormalized.toDerivation_comp {D E : HigherDerivation R A}
    (hD : D.IsNormalized) (hE : E.IsNormalized) :
    (hD.comp hE).toDerivation = hD.toDerivation + hE.toDerivation := by
  ext a
  rw [IsNormalized.toDerivation_apply, comp_apply, Finset.Nat.sum_antidiagonal_succ]
  simp [hD.apply_zero, hE.apply_zero, add_comm]

end Composition

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Over any commutative `ℚ`-algebra `R`, `exp Polynomial.derivative'` is an LFI higher
derivation on `R[X]`. -/
theorem exp_derivative'_isLFI (R : Type*) [CommRing R] [Algebra ℚ R] :
    (exp (Polynomial.derivative' : Derivation R R[X] R[X])).IsLFI :=
  (isLFI_exp_iff _).mpr fun p ↦ by
    simpa using Polynomial.exists_iterate_smul_derivative'_apply_eq_zero 1 p

/-- On `R[X]` over a nontrivial commutative `ℚ`-algebra `R`, `(exp derivative') 1 X = 1 ≠ 0`. -/
theorem exp_derivative'_apply_one_X (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    exp (Polynomial.derivative' : Derivation R R[X] R[X]) 1 Polynomial.X = 1 ∧
    exp (Polynomial.derivative' : Derivation R R[X] R[X]) 1 Polynomial.X ≠ 0 := by
  have h1 : exp (Polynomial.derivative' : Derivation R R[X] R[X]) 1 Polynomial.X = 1 := by simp
  exact ⟨h1, by rw [h1]; exact one_ne_zero⟩

/-- On `R[X]` over a nontrivial commutative `ℚ`-algebra `R`, `(exp derivative') 2 (X^2) = 1 ≠ 0`. -/
theorem exp_derivative'_apply_two_X_sq (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    exp (Polynomial.derivative' : Derivation R R[X] R[X]) 2 (Polynomial.X ^ 2) = 1 ∧
    exp (Polynomial.derivative' : Derivation R R[X] R[X]) 2 (Polynomial.X ^ 2) ≠ 0 := by
  have h2 : exp (Polynomial.derivative' : Derivation R R[X] R[X]) 2 (Polynomial.X ^ 2) = 1 := by
    rw [exp_apply]
    have hd : (Polynomial.derivative' : Derivation R R[X] R[X])^[2] (Polynomial.X ^ 2) = 2 := by
      simp [Function.iterate_succ_apply']
    rw [hd, show (2 : R[X]) = algebraMap ℚ R (2 : ℚ) • (1 : R[X]) by
      rw [Algebra.smul_def, map_ofNat (algebraMap ℚ R) 2,
        map_ofNat (algebraMap R R[X]) 2, mul_one], smul_smul, ← map_mul]
    norm_num
  exact ⟨h2, by rw [h2]; exact one_ne_zero⟩

/-- Normalization sharpness: the zero sequence `f _ = 0` satisfies the Leibniz rule everywhere,
yet over any nontrivial algebra fails `f 0 1 = 1` and cannot be realized as a `HigherDerivation`. -/
theorem exists_zero_leibniz_not_higherDerivation (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] [Nontrivial A] :
    ∃ f : ℕ → (A →ₗ[R] A),
      (∀ n a b, f n (a * b) = ∑ i ∈ Finset.range (n + 1), f i a * f (n - i) b) ∧
      (∀ n, f n 1 = 0) ∧
      ¬ ∃ D : HigherDerivation R A, ∀ n, D n = f n := by
  refine ⟨fun _ ↦ 0, fun _ _ _ ↦ by simp, fun _ ↦ rfl, ?_⟩
  rintro ⟨D, hD⟩
  have h1 : D 0 1 = 1 := D.apply_zero_one
  rw [hD 0] at h1; exact one_ne_zero h1.symm

/-- Non-normalized higher derivation witness on `R[X]`: sending `p` to `C (p.eval 0)` in degree `0`
and `0` in positive degrees gives a `HigherDerivation` (`D 0 1 = 1`) that is not normalized. -/
theorem exists_nontrivial_higherDerivation_not_isNormalized (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ D : HigherDerivation R R[X], D 0 1 = 1 ∧ ¬ D.IsNormalized := by
  let σ : R[X] →ₐ[R] R[X] := Polynomial.aeval (0 : R[X])
  let D : HigherDerivation R R[X] :=
    { toFun
        | 0 => σ.toLinearMap
        | _ + 1 => 0
      map_one' n := by cases n <;> simp
      leibniz' n a b := by
        cases n with
        | zero => simp [σ]
        | succ n =>
          simp only [LinearMap.zero_apply]; symm
          refine Finset.sum_eq_zero fun ij hij ↦ ?_
          rw [Finset.mem_antidiagonal] at hij
          rcases eq_or_ne ij.1 0 with h1 | h1
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ij.2 ≠ 0); simp [hk]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1; simp [hk] }
  refine ⟨D, D.apply_zero_one, fun hN ↦ ?_⟩
  have hX := hN.apply_zero Polynomial.X
  have h0 : D 0 Polynomial.X = 0 := by simp [D, σ]
  rw [h0] at hX; exact Polynomial.X_ne_zero hX.symm

/-- Non-iterative normalized LFI-adjacent witness via index doubling:
`D := (exp Polynomial.derivative').dilate 2` is normalized and locally finite, satisfies
`D 1 X = 0` and `D 2 X = 1`, and is not iterative. -/
theorem exists_nontrivial_normalized_locallyFinite_not_isIterative (R : Type*)
    [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    ∃ D : HigherDerivation R R[X],
      D.IsNormalized ∧ D.IsLocallyFinite ∧ ¬ D.IsIterative ∧
      D 1 Polynomial.X = 0 ∧ D 2 Polynomial.X = 1 := by
  let d : Derivation R R[X] R[X] := Polynomial.derivative'
  let D : HigherDerivation R R[X] := (exp d).dilate 2 (by omega)
  have hN : D.IsNormalized :=
    (isNormalized_dilate_iff (exp d) 2 (by omega)).mpr (isNormalized_exp d)
  have hLF : D.IsLocallyFinite :=
    (isLocallyFinite_dilate_iff (exp d) 2 (by omega)).mpr (exp_derivative'_isLFI R).2.1
  have h1 : D 1 Polynomial.X = 0 := by simp [D]
  have h2 : D 2 Polynomial.X = 1 := by simp [D, d]
  refine ⟨D, hN, hLF, fun hIt ↦ ?_, h1, h2⟩
  have heq := (isIterative_iff D).mp hIt 1 1 Polynomial.X
  rw [h1, map_zero, h2] at heq
  have hC : (2 : R) = 0 := by
    have := congr_arg (fun p : R[X] ↦ p.coeff 0) (show (2 : R[X]) = 0 by simpa using heq.symm)
    simpa using this
  have htwo : (2 : R) * algebraMap ℚ R (2 : ℚ)⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [hC, zero_mul] at htwo; exact one_ne_zero htwo.symm

end Witnesses

end HigherDerivation
end Algebra
