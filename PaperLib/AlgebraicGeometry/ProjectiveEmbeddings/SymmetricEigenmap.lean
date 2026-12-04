module

public import PaperLib.AlgebraicGeometry.Variety.ProjectiveZariski
public import PaperLib.RingTheory.Kaehler.MvPoincare

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Symmetric Gradient-Determinant Maps and Eigenvector Characterizations

This module develops the symmetric gradient-determinant map `f ↦ (x_i ∂_j f - x_j ∂_i f)_{i < j}`
on multivariate polynomials, classifies its homogeneous kernel over characteristic-zero fields,
characterizes symmetric tensor eigenvectors via gradient minors, and establishes unconditional
non-uniqueness and sharpness witnesses in degree `2` and positive characteristic.

## Main declarations

* **Monomial coordinates and gradient-determinant operators**:
  `AlgebraicGeometry.SymGradPairIdx`, `AlgebraicGeometry.HomogMonomIdx`,
  `AlgebraicGeometry.finite_homogMonomIdx`, `AlgebraicGeometry.nonempty_homogMonomIdx`,
  `AlgebraicGeometry.symPolyOfCoeffs`, `AlgebraicGeometry.coeff_symPolyOfCoeffs`,
  `AlgebraicGeometry.symPolyOfCoeffs_symm_apply`,
  `AlgebraicGeometry.isHomogeneous_symPolyOfCoeffs`,
  `AlgebraicGeometry.symGradDetTuple`, `AlgebraicGeometry.symGradDetTuple_def`,
  `AlgebraicGeometry.symGradDetTuple_apply`, `AlgebraicGeometry.symGradDetTuple_self`,
  `AlgebraicGeometry.symGradDetTuple_skew`,
  `AlgebraicGeometry.isHomogeneous_symGradDetTuple`,
  `AlgebraicGeometry.symGradDetLinearMap`, `AlgebraicGeometry.symGradDetLinearMap_def`,
  `AlgebraicGeometry.symGradDetLinearMap_apply`,
  `AlgebraicGeometry.symGradDetLinearMap_smul_ne_zero_iff`,
  `AlgebraicGeometry.symGradDetHomogLinearMap`,
  `AlgebraicGeometry.coe_symGradDetHomogLinearMap_apply`,
  `AlgebraicGeometry.sumSquaresPoly`, `AlgebraicGeometry.sumSquaresPoly_def`,
  `AlgebraicGeometry.isHomogeneous_sumSquaresPoly`,
  `AlgebraicGeometry.pderiv_sumSquaresPoly`,
  `AlgebraicGeometry.symGradDetLinearMap_C_mul_sumSquaresPoly_pow`,
  `AlgebraicGeometry.symGradDetLinearMap_sumSquaresPoly_pow`.
* **Kernel classification over characteristic-zero fields**:
  `AlgebraicGeometry.ker_symGradDetLinearMap_odd`,
  `AlgebraicGeometry.ker_symGradDetLinearMap_even`,
  `AlgebraicGeometry.mem_ker_symGradDetLinearMap_odd_iff`,
  `AlgebraicGeometry.mem_ker_symGradDetLinearMap_even_iff`.
* **Symmetric eigenvectors**:
  `AlgebraicGeometry.IsSymEigenvector`, `AlgebraicGeometry.isSymEigenvector_def`,
  `AlgebraicGeometry.isSymEigenvector_iff`, `AlgebraicGeometry.isSymEigenvector_smul_iff`,
  `AlgebraicGeometry.isSymEigenvector_iff_forall_symGradDetTuple_eval_eq_zero`,
  `AlgebraicGeometry.isSymEigenvector_iff_forall_symGradDetLinearMap_eval_eq_zero`.
* **Degree-`2`, positive-characteristic, and positive witnesses**:
  `AlgebraicGeometry.exists_deg_two_same_symEigenvectors_not_mem_span`,
  `AlgebraicGeometry.exists_symGradDetLinearMap_ker_ne_zero_charP`,
  `AlgebraicGeometry.exists_symGradDetLinearMap_even_ker_not_span_sumSquares_charTwo`,
  `AlgebraicGeometry.exists_symGradDetLinearMap_ker_odd_fin_one`,
  `AlgebraicGeometry.symGradDetLinearMap_witness_rat`.
-/

public section

namespace AlgebraicGeometry

noncomputable section

open MvPolynomial
open scoped LinearAlgebra.Projectivization Matrix

universe u

/-! ### 1. Monomial coordinates and the symmetric gradient-determinant map -/

section Definitions

/-- Strictly ordered index pairs `(i, j)` with `0 ≤ i < j ≤ n`. -/
abbrev SymGradPairIdx (n : ℕ) : Type :=
  {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

/-- Monomial exponent vectors in `n + 1` variables of total degree `d`. -/
abbrev HomogMonomIdx (n d : ℕ) : Type :=
  {s : Fin (n + 1) →₀ ℕ // s.degree = d}

/-- There are finitely many monomial exponents in `n + 1` variables of total degree `d`. -/
theorem finite_homogMonomIdx (n d : ℕ) : Finite (HomogMonomIdx n d) := by
  have hfin : {s : Fin (n + 1) →₀ ℕ | Finsupp.weight (1 : Fin (n + 1) → ℕ) s = d}.Finite :=
    Finsupp.finite_of_nat_weight_eq (1 : Fin (n + 1) → ℕ) (by simp) d
  have hsub : {s : Fin (n + 1) →₀ ℕ | s.degree = d} =
      {s : Fin (n + 1) →₀ ℕ | Finsupp.weight (1 : Fin (n + 1) → ℕ) s = d} := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Finsupp.degree_eq_weight_one]
    rfl
  exact (hsub ▸ hfin).to_subtype

/-- `HomogMonomIdx n d` is nonempty for all `n, d : ℕ`, witnessed by `d • e_0`. -/
theorem nonempty_homogMonomIdx (n d : ℕ) : Nonempty (HomogMonomIdx n d) :=
  ⟨⟨Finsupp.single 0 d, by simp⟩⟩

/-- Canonical `K`-linear isomorphism between coefficient vectors `HomogMonomIdx n d → K` and the
degree-`d` homogeneous submodule `MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d`. -/
def symPolyOfCoeffs (K : Type*) [CommSemiring K] (n d : ℕ) :
    (HomogMonomIdx n d → K) ≃ₗ[K] MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d :=
  let _ : Finite (HomogMonomIdx n d) := finite_homogMonomIdx n d
  let _ : Fintype (HomogMonomIdx n d) := Fintype.ofFinite _
  { toFun := fun c ↦
      ⟨∑ s : HomogMonomIdx n d, monomial s.1 (c s),
        IsHomogeneous.sum Finset.univ _ d fun s _ ↦ isHomogeneous_monomial (c s) s.2⟩
    map_add' := fun c₁ c₂ ↦ by
      ext m
      simp [Finset.sum_add_distrib, map_add]
    map_smul' := fun a c ↦ by
      ext m
      simp [Finset.smul_sum, smul_monomial]
    invFun := fun f s ↦ (f : MvPolynomial (Fin (n + 1)) K).coeff s.1
    left_inv := fun c ↦ by
      classical
      ext s
      simp only [coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts
        exact ite_eq_right fun h ↦ hts (Subtype.ext h)
      · intro hs
        exact False.elim (hs (Finset.mem_univ s))
    right_inv := fun f ↦ by
      classical
      ext m
      simp only [coeff_sum, coeff_monomial]
      by_cases hm : m.degree = d
      · let s : HomogMonomIdx n d := ⟨m, hm⟩
        rw [Finset.sum_eq_single s]
        · simp [s]
        · intro t _ hts
          exact ite_eq_right fun h ↦ hts (Subtype.ext h)
        · intro hs
          exact False.elim (hs (Finset.mem_univ s))
      · rw [Finset.sum_eq_zero]
        · exact (f.2.coeff_eq_zero hm).symm
        · intro t _
          exact ite_eq_right fun h ↦ hm (by rw [← h]; exact t.2) }

/-- Extracting the `s`-coefficient of `symPolyOfCoeffs K n d c` recovers `c s`. -/
@[simp, grind =]
theorem coeff_symPolyOfCoeffs {K : Type*} [CommSemiring K] {n d : ℕ}
    (c : HomogMonomIdx n d → K) (s : HomogMonomIdx n d) :
    (symPolyOfCoeffs K n d c : MvPolynomial (Fin (n + 1)) K).coeff s.1 = c s := by
  classical
  have h : (symPolyOfCoeffs K n d).symm (symPolyOfCoeffs K n d c) s = c s := by
    rw [LinearEquiv.symm_apply_apply]
  change (symPolyOfCoeffs K n d c : MvPolynomial (Fin (n + 1)) K).coeff s.1 = c s
  exact h

/-- Evaluating `(symPolyOfCoeffs K n d).symm f` at `s` returns the `s.1`-coefficient of `f`. -/
@[simp, grind =]
theorem symPolyOfCoeffs_symm_apply {K : Type*} [CommSemiring K] {n d : ℕ}
    (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) (s : HomogMonomIdx n d) :
    (symPolyOfCoeffs K n d).symm f s = (f : MvPolynomial (Fin (n + 1)) K).coeff s.1 := by rfl

/-- Every polynomial produced by `symPolyOfCoeffs` is homogeneous of degree `d`. -/
theorem isHomogeneous_symPolyOfCoeffs {K : Type*} [CommSemiring K] {n d : ℕ}
    (c : HomogMonomIdx n d → K) :
    (symPolyOfCoeffs K n d c : MvPolynomial (Fin (n + 1)) K).IsHomogeneous d :=
  (symPolyOfCoeffs K n d c).2

/-- The `(i, j)`-th symmetric gradient-determinant entry `X i * pderiv j f - X j * pderiv i f`. -/
def symGradDetTuple {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
    (i j : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K :=
  X i * pderiv j f - X j * pderiv i f

/-- Definitional unfolding of `symGradDetTuple`. -/
theorem symGradDetTuple_def {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
    (i j : Fin (n + 1)) :
    symGradDetTuple f i j = X i * pderiv j f - X j * pderiv i f := by rfl

/-- Characterization of `symGradDetTuple`. -/
@[simp, grind =]
theorem symGradDetTuple_apply {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
    (i j : Fin (n + 1)) :
    symGradDetTuple f i j = X i * pderiv j f - X j * pderiv i f := by rfl

/-- Diagonal entries of `symGradDetTuple` vanish. -/
theorem symGradDetTuple_self {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
    (i : Fin (n + 1)) : symGradDetTuple f i i = 0 := by
  simp [symGradDetTuple_apply]

/-- Skew-symmetry of `symGradDetTuple`. -/
theorem symGradDetTuple_skew {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
    (i j : Fin (n + 1)) : symGradDetTuple f j i = -symGradDetTuple f i j := by
  simp only [symGradDetTuple_apply]
  ring

/-- `symGradDetTuple` preserves degree-`d` homogeneity for all `d : ℕ`. -/
theorem isHomogeneous_symGradDetTuple {K : Type*} [CommRing K] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    (symGradDetTuple f i j).IsHomogeneous d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, rfl⟩ : ∃ c : K, f = C c := by
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
      exact ⟨f.coeff 0, hf⟩
    simp [symGradDetTuple_apply, isHomogeneous_zero]
  · have hmul (a b : Fin (n + 1)) : (X a * pderiv b f).IsHomogeneous d := by
      have hm := (isHomogeneous_X K a).mul (hf.pderiv (i := b))
      rwa [Nat.add_sub_of_le hd] at hm
    exact (hmul i j).sub (hmul j i)

/-- The `K`-linear map `f ↦ (X i * pderiv j f - X j * pderiv i f)_{i < j}`. -/
def symGradDetLinearMap (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₗ[K] (SymGradPairIdx n → MvPolynomial (Fin (n + 1)) K) where
  toFun f p := symGradDetTuple f p.1.1 p.1.2
  map_add' f g := by
    funext p
    simp only [symGradDetTuple_apply, map_add, Pi.add_apply]
    ring
  map_smul' c f := by
    funext p
    simp only [symGradDetTuple_apply, Derivation.map_smul, Pi.smul_apply, RingHom.id_apply]
    simp only [Algebra.smul_def, algebraMap_eq]
    ring

/-- Definitional unfolding of `symGradDetLinearMap`. -/
theorem symGradDetLinearMap_def (K : Type*) [CommRing K] (n : ℕ)
    (f : MvPolynomial (Fin (n + 1)) K) (p : SymGradPairIdx n) :
    symGradDetLinearMap K n f p = symGradDetTuple f p.1.1 p.1.2 := by rfl

/-- Evaluation of `symGradDetLinearMap` at an ordered pair `p`. -/
@[simp, grind =]
theorem symGradDetLinearMap_apply (K : Type*) [CommRing K] (n : ℕ)
    (f : MvPolynomial (Fin (n + 1)) K) (p : SymGradPairIdx n) :
    symGradDetLinearMap K n f p = symGradDetTuple f p.1.1 p.1.2 := by rfl

/-- Nonzero scalar multiples do not affect vanishing of `symGradDetLinearMap` over a field. -/
theorem symGradDetLinearMap_smul_ne_zero_iff {K : Type*} [Field K] {n : ℕ} {c : K}
    (hc : c ≠ 0) (f : MvPolynomial (Fin (n + 1)) K) :
    symGradDetLinearMap K n (c • f) ≠ 0 ↔ symGradDetLinearMap K n f ≠ 0 := by
  rw [map_smul, ne_eq, ne_eq, smul_eq_zero, or_iff_right hc]

/-- Restriction of `symGradDetLinearMap` to homogeneous degree-`d` polynomials. -/
def symGradDetHomogLinearMap (K : Type*) [CommRing K] (n d : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d →ₗ[K]
      (SymGradPairIdx n → MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) where
  toFun f p := ⟨symGradDetTuple f.1 p.1.1 p.1.2, isHomogeneous_symGradDetTuple f.2 _ _⟩
  map_add' f g := by
    funext p
    apply Subtype.ext
    simp only [symGradDetTuple_apply, Submodule.coe_add, map_add, Pi.add_apply]
    ring
  map_smul' c f := by
    funext p
    apply Subtype.ext
    simp only [symGradDetTuple_apply, SetLike.val_smul, Derivation.map_smul, Pi.smul_apply,
      RingHom.id_apply]
    simp only [Algebra.smul_def, algebraMap_eq]
    ring

/-- Underlying polynomial of `symGradDetHomogLinearMap K n d f p`. -/
@[simp, grind =]
theorem coe_symGradDetHomogLinearMap_apply (K : Type*) [CommRing K] (n d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) (p : SymGradPairIdx n) :
    (symGradDetHomogLinearMap K n d f p : MvPolynomial (Fin (n + 1)) K) =
      symGradDetLinearMap K n f.1 p := by rfl

/-- The quadratic sum-of-squares polynomial `Q_n = ∑_{i=0}^n X_i^2`. -/
def sumSquaresPoly (K : Type*) [CommSemiring K] (n : ℕ) : MvPolynomial (Fin (n + 1)) K :=
  ∑ i : Fin (n + 1), X i ^ 2

/-- Definitional unfolding of `sumSquaresPoly`. -/
theorem sumSquaresPoly_def (K : Type*) [CommSemiring K] (n : ℕ) :
    sumSquaresPoly K n = ∑ i : Fin (n + 1), X i ^ 2 := by rfl

/-- `sumSquaresPoly K n` is homogeneous of degree `2`. -/
theorem isHomogeneous_sumSquaresPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    (sumSquaresPoly K n).IsHomogeneous 2 :=
  IsHomogeneous.sum Finset.univ (fun i ↦ X i ^ 2) 2 fun i _ ↦ isHomogeneous_X_pow i 2

/-- Coordinate partial derivative of `sumSquaresPoly`: `pderiv i (∑ X_j^2) = (2 : K) • X i`. -/
@[simp, grind =]
theorem pderiv_sumSquaresPoly {K : Type*} [CommSemiring K] {n : ℕ} (i : Fin (n + 1)) :
    pderiv i (sumSquaresPoly K n) = (2 : K) • X i := by
  classical
  rw [sumSquaresPoly_def, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, Nat.cast_ofNat, pow_one, mul_one, Algebra.smul_def,
      algebraMap_eq, ← map_ofNat C 2]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Any scalar multiple of `(sumSquaresPoly K n)^m` lies in `ker (symGradDetLinearMap K n)`. -/
theorem symGradDetLinearMap_C_mul_sumSquaresPoly_pow {K : Type*} [CommRing K] (n m : ℕ) (c : K) :
    symGradDetLinearMap K n (C c * sumSquaresPoly K n ^ m) = 0 := by
  funext p
  simp only [symGradDetLinearMap_apply, symGradDetTuple_apply, pderiv_C_mul, pderiv_pow,
    pderiv_sumSquaresPoly, Pi.zero_apply, Algebra.smul_def, algebraMap_eq]
  ring

/-- `(sumSquaresPoly K n)^m` lies in `ker (symGradDetLinearMap K n)`. -/
theorem symGradDetLinearMap_sumSquaresPoly_pow {K : Type*} [CommRing K] (n m : ℕ) :
    symGradDetLinearMap K n (sumSquaresPoly K n ^ m) = 0 := by
  simpa using symGradDetLinearMap_C_mul_sumSquaresPoly_pow (K := K) n m 1

end Definitions

/-! ### 2. Kernel classification of the symmetric gradient-determinant map -/

section KernelClassification

private lemma ker_symGradDetLinearMap_classification {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d : ℕ) {f : MvPolynomial (Fin (n + 1)) K},
      f.IsHomogeneous d →
      symGradDetLinearMap K n f = 0 →
      (Odd d → f = 0) ∧ (∀ m : ℕ, d = 2 * m → ∃ c : K, f = C c * sumSquaresPoly K n ^ m) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hf hker
    have hcomm_X : ∀ i j : Fin (n + 1), X i * pderiv j f = X j * pderiv i f := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h0 := congr_fun hker ⟨(i, j), hij⟩
        simp only [symGradDetLinearMap_apply, symGradDetTuple_apply, Pi.zero_apply] at h0
        exact sub_eq_zero.mp h0
      · rfl
      · have h0 := congr_fun hker ⟨(j, i), hji⟩
        simp only [symGradDetLinearMap_apply, symGradDetTuple_apply, Pi.zero_apply] at h0
        exact (sub_eq_zero.mp h0).symm
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine ⟨fun hodd ↦ by simp at hodd, fun m hm ↦ ?_⟩
      obtain rfl : m = 0 := by omega
      refine ⟨constantCoeff f, ?_⟩
      rw [pow_zero, mul_one]
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
      simpa [constantCoeff_eq] using hf
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd2
      · have hpd0 : ∀ i : Fin (n + 1), pderiv i f = 0 := fun i ↦
          eq_zero_of_isHomogeneous_zero_of_X_mul_eq hn
            (fun j ↦ by simpa using hf.pderiv (i := j)) hcomm_X i
        have hf0 : f = 0 := by
          have heul := sum_X_mul_pderiv_eq_smul hf
          simp only [hpd0, mul_zero, Finset.sum_const_zero, one_nsmul] at heul
          exact heul.symm
        refine ⟨fun _ ↦ hf0, fun m hm ↦ by omega⟩
      · have hpd_hom : ∀ i : Fin (n + 1), (pderiv i f).IsHomogeneous (d - 1) :=
          fun i ↦ hf.pderiv
        obtain ⟨h, hh_hom, hh_eq⟩ :=
          exists_isHomogeneous_eq_X_mul_of_X_mul_eq hn (by omega : 2 ≤ d) hpd_hom hcomm_X
        have hh_ker : symGradDetLinearMap K n h = 0 := by
          funext p
          simp only [symGradDetLinearMap_apply, symGradDetTuple_apply, Pi.zero_apply]
          have hij : p.1.1 ≠ p.1.2 := ne_of_lt p.2
          have hpc := pderiv_comm p.1.1 p.1.2 f
          rw [hh_eq p.1.2, hh_eq p.1.1] at hpc
          simp only [pderiv_mul, pderiv_X_of_ne hij, pderiv_X_of_ne hij.symm] at hpc
          linear_combination -hpc
        have heul_sq : (d : K) • f = sumSquaresPoly K n * h := by
          have heul := sum_X_mul_pderiv_eq_smul hf
          rw [Nat.cast_smul_eq_nsmul, ← heul]
          simp_rw [hh_eq, sumSquaresPoly_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        obtain ⟨ih_odd, ih_even⟩ := ih (d - 2) (by omega) hh_hom hh_ker
        refine ⟨fun hodd ↦ ?_, fun m hm ↦ ?_⟩
        · have hodd' : Odd (d - 2) := by
            rcases hodd with ⟨k, rfl⟩
            exact ⟨k - 1, by omega⟩
          have hh0 : h = 0 := ih_odd hodd'
          rw [hh0, mul_zero] at heul_sq
          have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact (smul_eq_zero.mp heul_sq).resolve_left hd_ne
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
          obtain ⟨c₀, hc₀⟩ := ih_even k (by omega)
          have hd_ne : ((2 * (k + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          refine ⟨c₀ / ((2 * (k + 1) : ℕ) : K), ?_⟩
          have hmul_eq : ((2 * (k + 1) : ℕ) : K) • f = C c₀ * sumSquaresPoly K n ^ (k + 1) := by
            rw [← hm, heul_sq, hc₀, pow_succ']
            ring
          calc
            f = (((2 * (k + 1) : ℕ) : K))⁻¹ • (((2 * (k + 1) : ℕ) : K) • f) := by
              rw [inv_smul_smul₀ hd_ne]
            _ = (((2 * (k + 1) : ℕ) : K))⁻¹ • (C c₀ * sumSquaresPoly K n ^ (k + 1)) := by
              rw [hmul_eq]
            _ = C (c₀ / ((2 * (k + 1) : ℕ) : K)) * sumSquaresPoly K n ^ (k + 1) := by
              rw [div_eq_inv_mul, map_mul, Algebra.smul_def, algebraMap_eq, mul_assoc]

/-- Odd-degree injectivity of `symGradDetLinearMap` over characteristic-zero fields (`1 ≤ n`). -/
theorem ker_symGradDetLinearMap_odd {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    (hn : 1 ≤ n) (hodd : Odd d) {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d)
    (hker : symGradDetLinearMap K n f = 0) : f = 0 :=
  (ker_symGradDetLinearMap_classification hn d hf hker).1 hodd

/-- Even-degree kernel classification of `symGradDetLinearMap` over characteristic-zero fields
(`1 ≤ n`): every kernel element of degree `2 * m` is a scalar multiple of `(∑ X_i^2)^m`. -/
theorem ker_symGradDetLinearMap_even {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (hn : 1 ≤ n) {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous (2 * m))
    (hker : symGradDetLinearMap K n f = 0) : ∃ c : K, f = C c * sumSquaresPoly K n ^ m :=
  (ker_symGradDetLinearMap_classification hn (2 * m) hf hker).2 m rfl

/-- Characterization of odd-degree elements in `ker (symGradDetLinearMap K n)` over
characteristic-zero fields (`1 ≤ n`). -/
theorem mem_ker_symGradDetLinearMap_odd_iff {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    (hn : 1 ≤ n) (hodd : Odd d) {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) :
    symGradDetLinearMap K n f = 0 ↔ f = 0 :=
  ⟨ker_symGradDetLinearMap_odd hn hodd hf, fun h ↦ by rw [h, map_zero]⟩

/-- Characterization of even-degree elements in `ker (symGradDetLinearMap K n)` over
characteristic-zero fields (`1 ≤ n`). -/
theorem mem_ker_symGradDetLinearMap_even_iff {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (hn : 1 ≤ n) {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous (2 * m)) :
    symGradDetLinearMap K n f = 0 ↔ ∃ c : K, f = C c * sumSquaresPoly K n ^ m :=
  ⟨ker_symGradDetLinearMap_even hn hf, fun ⟨c, hc⟩ ↦ by
    rw [hc]
    exact symGradDetLinearMap_C_mul_sumSquaresPoly_pow n m c⟩

end KernelClassification

/-! ### 3. Symmetric eigenvectors and gradient-minor characterization -/

section SymmetricEigenmap

/-- A nonzero vector `v : Fin (n + 1) → K` is a symmetric eigenvector of `f` if the gradient
vector `(eval v (pderiv i f))_i` is a scalar multiple `lam • v`. -/
def IsSymEigenvector {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
    (v : Fin (n + 1) → K) : Prop :=
  v ≠ 0 ∧ ∃ lam : K, ∀ i : Fin (n + 1), eval v (pderiv i f) = lam * v i

/-- Definitional unfolding of `IsSymEigenvector`. -/
theorem isSymEigenvector_def {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
    (v : Fin (n + 1) → K) :
    IsSymEigenvector f v =
      (v ≠ 0 ∧ ∃ lam : K, ∀ i : Fin (n + 1), eval v (pderiv i f) = lam * v i) := by rfl

/-- Characterization of `IsSymEigenvector`. -/
@[simp, grind =]
theorem isSymEigenvector_iff {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
    (v : Fin (n + 1) → K) :
    IsSymEigenvector f v ↔
      v ≠ 0 ∧ ∃ lam : K, ∀ i : Fin (n + 1), eval v (pderiv i f) = lam * v i := by rfl

/-- Nonzero scalar multiplication preserves symmetric eigenvectors over a field. -/
theorem isSymEigenvector_smul_iff {K : Type*} [Field K] {n : ℕ} {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin (n + 1)) K) (v : Fin (n + 1) → K) :
    IsSymEigenvector (c • f) v ↔ IsSymEigenvector f v := by
  have hpd (i : Fin (n + 1)) : eval v (pderiv i (c • f)) = c * eval v (pderiv i f) := by
    rw [Derivation.map_smul, smul_eq_C_mul, map_mul, eval_C]
  simp only [isSymEigenvector_iff, hpd]
  refine and_congr_right fun _ ↦ ⟨fun ⟨lam, hlam⟩ ↦ ⟨c⁻¹ * lam, fun i ↦ ?_⟩,
    fun ⟨lam, hlam⟩ ↦ ⟨c * lam, fun i ↦ ?_⟩⟩
  · calc
      eval v (pderiv i f) = c⁻¹ * (c * eval v (pderiv i f)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = c⁻¹ * (lam * v i) := by rw [hlam i]
      _ = c⁻¹ * lam * v i := (mul_assoc _ _ _).symm
  · rw [hlam i, mul_assoc]

/-- Over a field `K`, a nonzero vector `v` is a symmetric eigenvector of `f` if and only if
every `symGradDetTuple f i j` vanishes at `v`. -/
theorem isSymEigenvector_iff_forall_symGradDetTuple_eval_eq_zero {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    IsSymEigenvector f v ↔ ∀ i j : Fin (n + 1), eval v (symGradDetTuple f i j) = 0 := by
  refine ⟨fun ⟨_, lam, hlam⟩ i j ↦ ?_, fun hdet ↦ ?_⟩
  · simp only [symGradDetTuple_apply, map_sub, map_mul, eval_X, hlam]
    ring
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    refine ⟨hv, eval v (pderiv i₀ f) / v i₀, fun j ↦ ?_⟩
    have h0 := hdet i₀ j
    simp only [symGradDetTuple_apply, map_sub, map_mul, eval_X, sub_eq_zero] at h0
    calc
      eval v (pderiv j f) = (v i₀)⁻¹ * (v i₀ * eval v (pderiv j f)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
      _ = (v i₀)⁻¹ * (v j * eval v (pderiv i₀ f)) := by rw [h0]
      _ = eval v (pderiv i₀ f) / v i₀ * v j := by ring

/-- Over a field `K`, a nonzero vector `v` is a symmetric eigenvector of `f` if and only if
`eval v (symGradDetLinearMap K n f p) = 0` for every ordered pair `p : SymGradPairIdx n`. -/
theorem isSymEigenvector_iff_forall_symGradDetLinearMap_eval_eq_zero {K : Type*} [Field K]
    {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    IsSymEigenvector f v ↔ ∀ p : SymGradPairIdx n, eval v (symGradDetLinearMap K n f p) = 0 := by
  rw [isSymEigenvector_iff_forall_symGradDetTuple_eval_eq_zero f hv]
  refine ⟨fun h p ↦ h p.1.1 p.1.2, fun h i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h ⟨(i, j), hij⟩
  · rw [symGradDetTuple_self, map_zero]
  · have hp := h ⟨(j, i), hji⟩
    simp only [symGradDetLinearMap_apply] at hp
    rw [symGradDetTuple_skew, map_neg, hp, neg_zero]

end SymmetricEigenmap

/-! ### 4. Unconditional degree-2, characteristic-p, and positive witnesses -/

section Witnesses

private def degTwoPairIdx {n : ℕ} (i j : Fin (n + 1)) : HomogMonomIdx n 2 :=
  ⟨Finsupp.single i 1 + Finsupp.single j 1, by simp [map_add]⟩

private def quadSymMatrixPoly (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (HomogMonomIdx n 2) K) :=
  Matrix.of fun i j ↦
    if i = j then (2 : K) • X (degTwoPairIdx i i) else X (degTwoPairIdx i j)

private def degTwoResPoly (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial (HomogMonomIdx n 2) K :=
  let P := (quadSymMatrixPoly K n).charpoly
  Polynomial.resultant P (P.comp (-Polynomial.X)) (n + 1) (n + 1)

private def degTwoMinor3Poly (K : Type*) [CommRing K] {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial (HomogMonomIdx n 2) K :=
  let A := quadSymMatrixPoly K n
  let M : Matrix (Fin 3) (Fin 3) (MvPolynomial (HomogMonomIdx n 2) K) :=
    Matrix.of fun r s : Fin 3 ↦
      let j : Fin (n + 1) := ⟨s.1, by omega⟩
      if r = 0 then 1 else if r = 1 then A j j else (A * A) j j
  M.det

private lemma eval_matrix_mul_apply {K ι σ : Type*} [CommRing K] [Fintype ι]
    (c : σ → K) (M N : Matrix ι ι (MvPolynomial σ K)) (i j : ι) :
    eval c ((M * N) i j) = (M.map (eval c) * N.map (eval c)) i j := by
  classical
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma pderiv_pderiv_symPolyOfCoeffs_degTwo {K : Type*} [CommRing K] {n : ℕ}
    (c : HomogMonomIdx n 2 → K) (i j : Fin (n + 1)) :
    pderiv j (pderiv i (symPolyOfCoeffs K n 2 c : MvPolynomial (Fin (n + 1)) K)) =
      C (eval c (quadSymMatrixPoly K n i j)) := by
  classical
  have hsum : (symPolyOfCoeffs K n 2 c : MvPolynomial (Fin (n + 1)) K) =
      let _ : Finite (HomogMonomIdx n 2) := finite_homogMonomIdx n 2
      let _ : Fintype (HomogMonomIdx n 2) := Fintype.ofFinite _
      ∑ s : HomogMonomIdx n 2, monomial s.1 (c s) := rfl
  let _ : Finite (HomogMonomIdx n 2) := finite_homogMonomIdx n 2
  let _ : Fintype (HomogMonomIdx n 2) := Fintype.ofFinite _
  change pderiv j (pderiv i (∑ s : HomogMonomIdx n 2, monomial s.1 (c s))) = _
  rw [map_sum, map_sum]
  have hterm (s : HomogMonomIdx n 2) :
      pderiv j (pderiv i (monomial s.1 (c s))) =
        if s = degTwoPairIdx i j then C (eval c (quadSymMatrixPoly K n i j)) else 0 := by
    by_cases hs : s = degTwoPairIdx i j
    · subst hs
      rw [ite_eq_left rfl]
      by_cases hij : i = j
      · subst hij
        have hm : (monomial (degTwoPairIdx i i).1 (c (degTwoPairIdx i i)) :
            MvPolynomial (Fin (n + 1)) K) = C (c (degTwoPairIdx i i)) * X i ^ 2 := by
          have hidx : (degTwoPairIdx i i).1 = Finsupp.single i 2 := by
            ext a
            simp only [degTwoPairIdx, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
            split_ifs <;> rfl
          rw [X_pow_eq_monomial, C_mul_monomial, mul_one, hidx]
        have hp2 : pderiv i (X i ^ 2 : MvPolynomial (Fin (n + 1)) K) = 2 * X i := by
          rw [pderiv_pow, pderiv_X_self, Nat.cast_ofNat, pow_one, mul_one]
        have hp22 : pderiv i (2 * X i : MvPolynomial (Fin (n + 1)) K) = 2 := by
          rw [← map_ofNat C 2, pderiv_C_mul, pderiv_X_self, mul_one, map_ofNat]
        rw [hm, pderiv_C_mul, hp2, pderiv_C_mul, hp22, quadSymMatrixPoly, Matrix.of_apply,
          ite_eq_left rfl, smul_eq_C_mul, map_mul, eval_C, eval_X, map_mul]
        simp only [map_ofNat]
        ring
      · have hXX : (X i * X j : MvPolynomial (Fin (n + 1)) K) =
            monomial (degTwoPairIdx i j).1 1 := by
          change monomial (Finsupp.single i 1) 1 * monomial (Finsupp.single j 1) 1 = _
          rw [monomial_mul_monomial, mul_one]
          rfl
        have hm : (monomial (degTwoPairIdx i j).1 (c (degTwoPairIdx i j)) :
            MvPolynomial (Fin (n + 1)) K) = C (c (degTwoPairIdx i j)) * (X i * X j) := by
          rw [hXX, C_mul_monomial, mul_one]
        have hpij : pderiv i (X i * X j : MvPolynomial (Fin (n + 1)) K) = X j := by
          rw [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (Ne.symm hij), one_mul, mul_zero, add_zero]
        rw [hm, pderiv_C_mul, hpij, pderiv_C_mul, pderiv_X_self, mul_one, quadSymMatrixPoly,
          Matrix.of_apply, ite_eq_right hij, eval_X]
    · rw [ite_eq_right hs, pderiv_monomial, pderiv_monomial]
      have hzero : s.1 i = 0 ∨ (s.1 - Finsupp.single i (1 : ℕ)) j = 0 := by
        by_contra hnot
        rw [not_or] at hnot
        apply hs
        have hle : (degTwoPairIdx i j).1 ≤ s.1 := by
          intro a
          have h1 : (Finsupp.single i (1 : ℕ)) a ≤ s.1 a := by
            by_cases hai : a = i
            · subst hai
              rw [Finsupp.single_eq_same]
              exact Nat.pos_of_ne_zero hnot.1
            · rw [Finsupp.single_eq_of_ne hai]
              exact Nat.zero_le _
          have h2 : (Finsupp.single j (1 : ℕ)) a ≤ (s.1 - Finsupp.single i (1 : ℕ)) a := by
            by_cases haj : a = j
            · subst haj
              rw [Finsupp.single_eq_same]
              exact Nat.pos_of_ne_zero hnot.2
            · rw [Finsupp.single_eq_of_ne haj]
              exact Nat.zero_le _
          have hsum_a : (degTwoPairIdx i j).1 a =
              (Finsupp.single i (1 : ℕ)) a + (Finsupp.single j 1) a := rfl
          have hsub_a : (s.1 - Finsupp.single i (1 : ℕ)) a =
              s.1 a - (Finsupp.single i (1 : ℕ)) a := rfl
          rw [hsum_a]
          rw [hsub_a] at h2
          omega
        have hdiff := tsub_add_cancel_of_le hle
        have hdeg := congrArg Finsupp.degree hdiff
        rw [map_add, s.2, (degTwoPairIdx i j).2] at hdeg
        have hdiff_deg : (s.1 - (degTwoPairIdx i j).1).degree = 0 := by omega
        rw [Finsupp.degree_eq_zero_iff] at hdiff_deg
        rw [hdiff_deg, zero_add] at hdiff
        exact Subtype.ext hdiff.symm
      rcases hzero with hsi | hsj
      · simp [hsi]
      · simp [hsj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

private lemma eval_pderiv_degTwo {K : Type*} [CommRing K] {n : ℕ}
    (c : HomogMonomIdx n 2 → K) (i : Fin (n + 1)) (v : Fin (n + 1) → K) :
    eval v (pderiv i (symPolyOfCoeffs K n 2 c : MvPolynomial (Fin (n + 1)) K)) =
      ((quadSymMatrixPoly K n).map (eval c) *ᵥ v) i := by
  let f : MvPolynomial (Fin (n + 1)) K := (symPolyOfCoeffs K n 2 c : MvPolynomial (Fin (n + 1)) K)
  have hf1 : (pderiv i f).IsHomogeneous 1 := by
    simpa using (isHomogeneous_symPolyOfCoeffs c).pderiv (i := i)
  have heul := sum_X_mul_pderiv_eq_smul hf1
  rw [one_nsmul] at heul
  have hev := congr_arg (eval v) heul
  rw [map_sum] at hev
  rw [← hev, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, eval_X, pderiv_pderiv_symPolyOfCoeffs_degTwo, eval_C, Matrix.map_apply, mul_comm]

private lemma quadSymMatrixPoly_symm {K : Type*} [CommRing K] {n : ℕ} (i j : Fin (n + 1)) :
    quadSymMatrixPoly K n i j = quadSymMatrixPoly K n j i := by
  have hpair : degTwoPairIdx i j = degTwoPairIdx j i := by
    ext k
    simp [degTwoPairIdx, add_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [quadSymMatrixPoly, hij, Ne.symm hij, hpair]

private lemma eval_pderiv_sumSqGrad_degTwo {K : Type*} [CommRing K] {n : ℕ}
    (c : HomogMonomIdx n 2 → K) (i : Fin (n + 1)) (v : Fin (n + 1) → K) :
    let f : MvPolynomial (Fin (n + 1)) K := (symPolyOfCoeffs K n 2 c : MvPolynomial (Fin (n + 1)) K)
    let g : MvPolynomial (Fin (n + 1)) K := ∑ k : Fin (n + 1), pderiv k f ^ 2
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (quadSymMatrixPoly K n).map (eval c)
    eval v (pderiv i g) = 2 * ((A * A) *ᵥ v) i := by
  intro f g A
  dsimp only [g]
  rw [map_sum, map_sum]
  have hterm (k : Fin (n + 1)) :
      eval v (pderiv i (pderiv k f ^ 2)) = 2 * (A i k * (A *ᵥ v) k) := by
    rw [pderiv_pow, Nat.cast_ofNat, pow_one, map_mul, map_mul, map_ofNat,
      pderiv_pderiv_symPolyOfCoeffs_degTwo, eval_C, eval_pderiv_degTwo]
    have hsym : eval c (quadSymMatrixPoly K n k i) = A i k := by
      rw [quadSymMatrixPoly_symm]
      rfl
    rw [hsym]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  change (A *ᵥ (A *ᵥ v)) i = ((A * A) *ᵥ v) i
  rw [Matrix.mulVec_mulVec]

private lemma pderiv_pderiv_sumSqGrad_degTwo {K : Type*} [CommRing K] {n : ℕ}
    (c : HomogMonomIdx n 2 → K) (i j : Fin (n + 1)) :
    let f : MvPolynomial (Fin (n + 1)) K := (symPolyOfCoeffs K n 2 c : MvPolynomial (Fin (n + 1)) K)
    let g : MvPolynomial (Fin (n + 1)) K := ∑ k : Fin (n + 1), pderiv k f ^ 2
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (quadSymMatrixPoly K n).map (eval c)
    pderiv j (pderiv i g) = C (2 * (A * A) i j) := by
  intro f g A
  dsimp only [g]
  rw [map_sum, map_sum]
  have hterm (k : Fin (n + 1)) :
      pderiv j (pderiv i (pderiv k f ^ 2)) = C (2 * (A i k * A k j)) := by
    have hki : pderiv i (pderiv k f) = C (A i k) := by
      rw [pderiv_pderiv_symPolyOfCoeffs_degTwo, quadSymMatrixPoly_symm]
      rfl
    have h1 : pderiv i (pderiv k f ^ 2) = C (2 * A i k) * pderiv k f := by
      rw [pderiv_pow, Nat.cast_ofNat, pow_one, hki, ← map_ofNat C 2, map_mul]
      ring
    rw [h1, pderiv_C_mul, pderiv_pderiv_symPolyOfCoeffs_degTwo, ← map_mul]
    congr 1
    change 2 * A i k * A k j = 2 * (A i k * A k j)
    ring
  simp_rw [hterm, ← map_sum, ← Finset.mul_sum]
  rfl

private lemma charpoly_quad_dvd_of_sq_mulVec {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) {v : Fin (n + 1) → K} (hv : v ≠ 0)
    (mu : K) (hsq : (A * A) *ᵥ v = mu • v) (hnot : ¬ ∃ lam : K, A *ᵥ v = lam • v) :
    Polynomial.X ^ 2 - Polynomial.C mu ∣ A.charpoly := by
  classical
  let m : Polynomial K := minpoly K A
  let q : Polynomial K := Polynomial.X ^ 2 - Polynomial.C mu
  let g : Polynomial K := EuclideanDomain.gcd m q
  have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C mu (by decide)
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  have hm_ne : m ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  have hg_ne : g ≠ 0 := fun h ↦ hq_ne (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  have hgq : g ∣ q := EuclideanDomain.gcd_dvd_right m q
  have hgm : g ∣ m := EuclideanDomain.gcd_dvd_left m q
  have hq_eval : (Polynomial.aeval A q) *ᵥ v = 0 := by
    dsimp only [q]
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, sq, Matrix.smul_mulVec,
      Matrix.one_mulVec, hsq, sub_self]
  have hm_eval : Polynomial.aeval A m = 0 := minpoly.aeval K A
  have hg_eval : (Polynomial.aeval A g) *ᵥ v = 0 := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab m q
    change g = m * EuclideanDomain.gcdA m q + q * EuclideanDomain.gcdB m q at hbez
    rw [hbez, mul_comm q (EuclideanDomain.gcdB m q), map_add, map_mul, map_mul, hm_eval,
      zero_mul, zero_add, ← Matrix.mulVec_mulVec, hq_eval, Matrix.mulVec_zero]
  have hdeg_le : g.natDegree ≤ 2 := by
    simpa [q] using Polynomial.natDegree_le_of_dvd hgq hq_ne
  rcases Nat.lt_trichotomy g.natDegree 1 with hdeg0 | hdeg1 | hdeg_gt
  · have hg_deg0 : g.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hg_deg0
    obtain ⟨c, hc⟩ := hg_deg0
    have hc0 : c ≠ 0 := fun h ↦ hg_ne (by rw [← hc, h, map_zero])
    rw [← hc, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_eq_zero] at hg_eval
    exact False.elim (hg_eval.elim hc0 hv)
  · exfalso
    apply hnot
    have hg_eq : g = Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
    have hgc1 : g.coeff 1 = g.leadingCoeff := by
      rw [← hdeg1]
      rfl
    have hlc : g.coeff 1 ≠ 0 := by
      rw [hgc1]
      exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    rw [hg_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.add_mulVec,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      at hg_eval
    refine ⟨-(g.coeff 0 / g.coeff 1), ?_⟩
    have hsm : g.coeff 1 • (A *ᵥ v) = -(g.coeff 0 • v) := eq_neg_of_add_eq_zero_left hg_eval
    calc
      A *ᵥ v = (g.coeff 1)⁻¹ • (g.coeff 1 • (A *ᵥ v)) := by rw [inv_smul_smul₀ hlc]
      _ = (g.coeff 1)⁻¹ • -(g.coeff 0 • v) := by rw [hsm]
      _ = -(g.coeff 0 / g.coeff 1) • v := by
        rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  · have hq_deg : q.natDegree = 2 := by simp [q]
    have hg_deg2 : g.natDegree = 2 := by omega
    obtain ⟨r, hr⟩ := hgq
    have hr0 : r ≠ 0 := fun h ↦ hq_ne (by rw [hr, h, mul_zero])
    have hr_deg : r.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hr
      rw [hq_deg, Polynomial.natDegree_mul hg_ne hr0, hg_deg2] at this
      omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hr_deg
    have hc0 : c ≠ 0 := fun h ↦ hr0 (by rw [← hc, h, map_zero])
    have hqg : q ∣ g := ⟨Polynomial.C c⁻¹, by
      rw [hr, ← hc, mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, mul_one]⟩
    exact hqg.trans (hgm.trans (Matrix.minpoly_dvd_charpoly A))

private lemma eval_degTwoResPoly_eq {K : Type*} [Field K] {n : ℕ}
    (c : HomogMonomIdx n 2 → K) :
    let A := (quadSymMatrixPoly K n).map (eval c)
    eval c (degTwoResPoly K n) =
      Polynomial.resultant A.charpoly (A.charpoly.comp (-Polynomial.X)) := by
  intro A
  dsimp only [degTwoResPoly]
  rw [← Polynomial.resultant_map_map _ _ (n + 1) (n + 1) (eval c), ← Matrix.charpoly_map]
  have hcomp : ((quadSymMatrixPoly K n).charpoly.comp (-Polynomial.X)).map (eval c) =
      A.charpoly.comp (-Polynomial.X) := by
    rw [Polynomial.map_comp, ← Matrix.charpoly_map]
    simp [A]
  rw [hcomp]
  have hdegP : A.charpoly.natDegree = n + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdegQ : (A.charpoly.comp (-Polynomial.X)).natDegree = n + 1 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one,
      hdegP]
  have hres : ∀ a b,
      a = A.charpoly.natDegree → b = (A.charpoly.comp (-Polynomial.X)).natDegree →
      Polynomial.resultant A.charpoly (A.charpoly.comp (-Polynomial.X)) a b =
        Polynomial.resultant A.charpoly (A.charpoly.comp (-Polynomial.X)) := by
    rintro _ _ rfl rfl
    rfl
  exact hres _ _ hdegP.symm hdegQ.symm

private lemma eval_degTwo_witness_nonvanish {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) :
    let f₀ : MvPolynomial (Fin (n + 1)) K := ∑ i : Fin (n + 1), C ((i : K) + 1) * X i ^ 2
    have hf₀ : f₀.IsHomogeneous 2 :=
      IsHomogeneous.sum Finset.univ _ 2 fun i _ ↦ isHomogeneous_C_mul_X_pow _ i 2
    let c₀ : HomogMonomIdx n 2 → K := (symPolyOfCoeffs K n 2).symm ⟨f₀, hf₀⟩
    c₀ ≠ 0 ∧ eval c₀ (degTwoResPoly K n) ≠ 0 ∧ eval c₀ (degTwoMinor3Poly K hn) ≠ 0 := by
  classical
  intro f₀ hf₀ c₀
  have hcoe : (symPolyOfCoeffs K n 2 c₀ : MvPolynomial (Fin (n + 1)) K) = f₀ := by
    simp [c₀]
  have hA₀ : (quadSymMatrixPoly K n).map (eval c₀) =
      Matrix.diagonal (fun i : Fin (n + 1) ↦ 2 * ((i : K) + 1)) := by
    ext i j
    rw [Matrix.map_apply]
    have hpp := pderiv_pderiv_symPolyOfCoeffs_degTwo c₀ i j
    rw [hcoe] at hpp
    have hp_i : pderiv i f₀ = C ((i : K) + 1) * (2 * X i) := by
      simp only [f₀, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, Nat.cast_ofNat, pow_one, mul_one]
      · intro k _ hki
        rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hki, mul_zero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hp_i, pderiv_C_mul, pderiv_mul, ← map_ofNat C 2, pderiv_C, zero_mul, zero_add] at hpp
    by_cases hij : i = j
    · subst hij
      rw [pderiv_X_self, mul_one, ← map_mul, C_inj] at hpp
      rw [Matrix.diagonal_apply_eq, ← hpp, mul_comm]
    · rw [pderiv_X_of_ne hij, mul_zero, mul_zero, ← map_zero C, C_inj] at hpp
      rw [Matrix.diagonal_apply_ne _ hij, ← hpp]
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    have h00 := congr_fun (congr_fun hA₀ 0) 0
    have hzero : eval (0 : HomogMonomIdx n 2 → K) (quadSymMatrixPoly K n 0 0) = 0 := by
      simp [quadSymMatrixPoly]
    rw [Matrix.map_apply, hc0, hzero, Matrix.diagonal_apply_eq] at h00
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one] at h00
    norm_num at h00
  have hres : eval c₀ (degTwoResPoly K n) ≠ 0 := by
    rw [eval_degTwoResPoly_eq c₀, hA₀]
    set A₀ := Matrix.diagonal (fun i : Fin (n + 1) ↦ (2 : K) * ((i : K) + 1))
    rw [← isUnit_iff_ne_zero,
      Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic A₀),
      Matrix.charpoly_diagonal]
    have hcomp : (∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C ((2 : K) * ((i : K) + 1)))).comp
        (-Polynomial.X) =
        ∏ i : Fin (n + 1), (-Polynomial.X - Polynomial.C ((2 : K) * ((i : K) + 1))) := by
      simp [Polynomial.prod_comp]
    rw [hcomp]
    refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
    let s : K := 2 * ((i : K) + 1) + 2 * ((j : K) + 1)
    have hs : s ≠ 0 := by
      have hpos : (0 : ℕ) < 2 * (i.1 + 1) + 2 * (j.1 + 1) := by omega
      have hcast : s = ((2 * (i.1 + 1) + 2 * (j.1 + 1) : ℕ) : K) := by
        simp [s, Nat.cast_add, Nat.cast_mul]
      rw [hcast]
      exact Nat.cast_ne_zero.mpr hpos.ne'
    refine ⟨Polynomial.C (-s⁻¹), Polynomial.C (-s⁻¹), ?_⟩
    have hadd : (Polynomial.X - Polynomial.C (2 * ((i : K) + 1))) +
        (-Polynomial.X - Polynomial.C (2 * ((j : K) + 1))) = -Polynomial.C s := by
      simp only [s, map_add, map_mul, map_ofNat]
      ring
    calc
      Polynomial.C (-s⁻¹) * (Polynomial.X - Polynomial.C (2 * ((i : K) + 1))) +
          Polynomial.C (-s⁻¹) * (-Polynomial.X - Polynomial.C (2 * ((j : K) + 1))) =
        Polynomial.C (-s⁻¹) * (-Polynomial.C s) := by rw [← mul_add, hadd]
      _ = 1 := by
        rw [mul_neg, ← map_mul, neg_mul, inv_mul_cancel₀ hs, map_neg, neg_neg, map_one]
  have hmin : eval c₀ (degTwoMinor3Poly K hn) ≠ 0 := by
    dsimp only [degTwoMinor3Poly]
    rw [RingHom.map_det]
    have hM : (eval c₀).mapMatrix
        (Matrix.of fun r s : Fin 3 ↦
          let j : Fin (n + 1) := ⟨s.1, by omega⟩
          if r = 0 then 1 else if r = 1 then quadSymMatrixPoly K n j j else
            (quadSymMatrixPoly K n * quadSymMatrixPoly K n) j j) =
        Matrix.of fun r s : Fin 3 ↦
          if r = 0 then (1 : K) else if r = 1 then 2 * ((s : K) + 1) else
            (2 * ((s : K) + 1)) ^ 2 := by
      ext r s
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · rw [ite_eq_left rfl, map_one, ite_eq_left rfl]
      · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
        have hentry := congr_fun (congr_fun hA₀ ⟨s.1, by omega⟩) ⟨s.1, by omega⟩
        simp only [Matrix.map_apply, Matrix.diagonal_apply_eq] at hentry
        exact hentry
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide)]
        have hsq : ((quadSymMatrixPoly K n).map (eval c₀) *
              (quadSymMatrixPoly K n).map (eval c₀)) ⟨s.1, by omega⟩ ⟨s.1, by omega⟩ =
              (2 * ((s : K) + 1)) ^ 2 := by
          rw [hA₀, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
          simp [sq]
        rw [eval_matrix_mul_apply, hsq]
    rw [hM, Matrix.det_fin_three]
    norm_num
  exact ⟨hc₀_ne, hres, hmin⟩

private lemma eval_zero_degTwoMinor3Poly {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) :
    eval (0 : HomogMonomIdx n 2 → K) (degTwoMinor3Poly K hn) = 0 := by
  dsimp only [degTwoMinor3Poly]
  rw [RingHom.map_det]
  have hrow1 : ∀ s : Fin 3, ((eval (0 : HomogMonomIdx n 2 → K)).mapMatrix
      (Matrix.of fun r s : Fin 3 ↦
        let j : Fin (n + 1) := ⟨s.1, by omega⟩
        if r = 0 then 1 else if r = 1 then quadSymMatrixPoly K n j j else
          (quadSymMatrixPoly K n * quadSymMatrixPoly K n) j j)) 1 s = 0 := fun s ↦ by
    simp [quadSymMatrixPoly]
  exact Matrix.det_eq_zero_of_row_eq_zero 1 hrow1

/-- Generic failure of eigenvector uniqueness in degree `2` (`2 ≤ n`): for every characteristic-zero
field `K` and every nonempty projective Zariski-open subset `U` of `ℙ K (HomogMonomIdx n 2 → K)`,
there exist `[f] ∈ U` and `[g]` sharing the exact same symmetric eigenvectors (`g` proportional to
`∑ k, (pderiv k f)^2`) such that `g` does not lie in `span {f, sumSquaresPoly K n}`. -/
theorem exists_deg_two_same_symEigenvectors_not_mem_span {K : Type u} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) (U : Set (ℙ K (HomogMonomIdx n 2 → K)))
    (hU_open : @IsOpen (ℙ K (HomogMonomIdx n 2 → K))
      (Projectivization.projZariskiTopology K (HomogMonomIdx n 2)) U)
    (hU_ne : U.Nonempty) :
    ∃ x y : ℙ K (HomogMonomIdx n 2 → K), x ∈ U ∧
      (∀ w : Fin (n + 1) → K,
        IsSymEigenvector (symPolyOfCoeffs K n 2 y.rep : MvPolynomial (Fin (n + 1)) K) w ↔
          IsSymEigenvector (symPolyOfCoeffs K n 2 x.rep : MvPolynomial (Fin (n + 1)) K) w) ∧
      ¬ ∃ a b : K,
        (symPolyOfCoeffs K n 2 y.rep : MvPolynomial (Fin (n + 1)) K) =
          a • (symPolyOfCoeffs K n 2 x.rep : MvPolynomial (Fin (n + 1)) K) +
            b • sumSquaresPoly K n := by
  let P : MvPolynomial (HomogMonomIdx n 2) K := degTwoResPoly K n * degTwoMinor3Poly K hn
  let f₀ : MvPolynomial (Fin (n + 1)) K := ∑ i : Fin (n + 1), C ((i : K) + 1) * X i ^ 2
  have hf₀ : f₀.IsHomogeneous 2 :=
    IsHomogeneous.sum Finset.univ _ 2 fun i _ ↦ isHomogeneous_C_mul_X_pow _ i 2
  let c₀ : HomogMonomIdx n 2 → K := (symPolyOfCoeffs K n 2).symm ⟨f₀, hf₀⟩
  obtain ⟨hc₀_ne, hc₀_res, hc₀_min⟩ := eval_degTwo_witness_nonvanish (K := K) hn
  have hc₀_not_hyp : Projectivization.mk K c₀ hc₀_ne ∉ P.hypersurfaceLocus := by
    intro hmem
    rw [mem_hypersurfaceLocus_iff] at hmem
    have h0 := hmem c₀ (Submodule.mem_span_singleton_self c₀)
    have hP0 : eval c₀ P = eval c₀ (degTwoResPoly K n) * eval c₀ (degTwoMinor3Poly K hn) :=
      map_mul _ _ _
    rw [h0] at hP0
    exact (mul_ne_zero hc₀_res hc₀_min) hP0.symm
  have hirr : @IsIrreducible (ℙ K (HomogMonomIdx n 2 → K))
      (Projectivization.projZariskiTopology K (HomogMonomIdx n 2)) Set.univ := by
    refine (Projectivization.isIrreducible_projZariski_iff_isPrime_projVanishingIdeal
      ⟨Projectivization.mk K c₀ hc₀_ne, Set.mem_univ _⟩).mpr ?_
    rw [Projectivization.projVanishingIdeal_univ]
    exact inferInstance
  have hinter : (U ∩ (P.hypersurfaceLocus)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⊆ P.hypersurfaceLocus := fun x hxU ↦ by
      by_contra hxP
      exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxU, hxP⟩
    have hcov : Set.univ ⊆ Uᶜ ∪ P.hypersurfaceLocus := fun x _ ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inr (hsub hxU)
      · exact Or.inl hxU
    let _ : TopologicalSpace (ℙ K (HomogMonomIdx n 2 → K)) :=
      Projectivization.projZariskiTopology K (HomogMonomIdx n 2)
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible)
        Uᶜ P.hypersurfaceLocus hU_open.isClosed_compl
        (Projectivization.isClosed_projZariski_hypersurfaceLocus P) hcov with hc | hp
    · obtain ⟨x, hxU⟩ := hU_ne
      exact hc (Set.mem_univ x) hxU
    · exact hc₀_not_hyp (hp (Set.mem_univ _))
  obtain ⟨x, hxU, hxP⟩ := hinter
  rw [Set.mem_compl_iff, mem_hypersurfaceLocus_iff] at hxP
  push Not at hxP
  obtain ⟨c, hc_sub, hc_eval_ne⟩ := hxP
  have hc_res : eval c (degTwoResPoly K n) ≠ 0 :=
    left_ne_zero_of_mul (by rwa [← map_mul] : eval c (degTwoResPoly K n) *
      eval c (degTwoMinor3Poly K hn) ≠ 0)
  have hc_min : eval c (degTwoMinor3Poly K hn) ≠ 0 :=
    right_ne_zero_of_mul (by rwa [← map_mul] : eval c (degTwoResPoly K n) *
      eval c (degTwoMinor3Poly K hn) ≠ 0)
  rw [x.submodule_eq, Submodule.mem_span_singleton] at hc_sub
  obtain ⟨t, ht⟩ := hc_sub
  have ht0 : t ≠ 0 := by
    intro h0
    subst h0
    rw [zero_smul] at ht
    subst ht
    exact hc_min (eval_zero_degTwoMinor3Poly hn)
  let f₁ : MvPolynomial (Fin (n + 1)) K :=
    (symPolyOfCoeffs K n 2 c : MvPolynomial (Fin (n + 1)) K)
  let fx : MvPolynomial (Fin (n + 1)) K :=
    (symPolyOfCoeffs K n 2 x.rep : MvPolynomial (Fin (n + 1)) K)
  have hf₁_eq : f₁ = t • fx := by
    simp only [f₁, fx, ← ht, map_smul, SetLike.val_smul]
  let g₁ : MvPolynomial (Fin (n + 1)) K := ∑ k : Fin (n + 1), pderiv k f₁ ^ 2
  have hg₁_hom : g₁.IsHomogeneous 2 :=
    IsHomogeneous.sum Finset.univ _ 2 fun k _ ↦ by
      simpa using ((isHomogeneous_symPolyOfCoeffs c).pderiv (i := k)).pow 2
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (quadSymMatrixPoly K n).map (eval c)
  have hA_sq_ne : A * A ≠ 0 := by
    intro h0
    have hrow2 : ∀ s : Fin 3, ((eval c).mapMatrix
        (Matrix.of fun r s : Fin 3 ↦
          let j : Fin (n + 1) := ⟨s.1, by omega⟩
          if r = 0 then 1 else if r = 1 then quadSymMatrixPoly K n j j else
            (quadSymMatrixPoly K n * quadSymMatrixPoly K n) j j)) 2 s = 0 := fun s ↦ by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Fin.reduceEq, ↓reduceIte, eval_matrix_mul_apply]
      change (A * A) ⟨s.1, by omega⟩ ⟨s.1, by omega⟩ = 0
      rw [h0]
      rfl
    exact hc_min (by rw [degTwoMinor3Poly, RingHom.map_det]; exact
      Matrix.det_eq_zero_of_row_eq_zero 2 hrow2)
  have hg₁_ne : g₁ ≠ 0 := by
    intro h0
    apply hA_sq_ne
    ext i j
    have hpp := pderiv_pderiv_sumSqGrad_degTwo c i j
    change pderiv j (pderiv i g₁) = C (2 * (A * A) i j) at hpp
    rw [h0, map_zero (pderiv i), map_zero (pderiv j), ← map_zero C, C_inj] at hpp
    exact (mul_eq_zero.mp hpp.symm).resolve_left (by norm_num)
  let c' : HomogMonomIdx n 2 → K := (symPolyOfCoeffs K n 2).symm ⟨g₁, hg₁_hom⟩
  have hc'_ne : c' ≠ 0 := by
    intro h0
    apply hg₁_ne
    have hcoe : (symPolyOfCoeffs K n 2 c' : MvPolynomial (Fin (n + 1)) K) = g₁ := by
      simp [c']
    rw [← hcoe, h0, map_zero, ZeroMemClass.coe_zero]
  let y : ℙ K (HomogMonomIdx n 2 → K) := Projectivization.mk K c' hc'_ne
  obtain ⟨r, hr_rep⟩ := (Projectivization.mk_eq_mk_iff K y.rep c' y.rep_ne_zero hc'_ne).mp
    y.mk_rep
  have hfy_eq : (symPolyOfCoeffs K n 2 y.rep : MvPolynomial (Fin (n + 1)) K) = (r : K) • g₁ := by
    have hcoe : (symPolyOfCoeffs K n 2 c' : MvPolynomial (Fin (n + 1)) K) = g₁ := by
      simp [c']
    calc
      (symPolyOfCoeffs K n 2 y.rep : MvPolynomial (Fin (n + 1)) K) =
        (symPolyOfCoeffs K n 2 ((r : K) • c') : MvPolynomial (Fin (n + 1)) K) := by
          rw [← hr_rep, Units.smul_def]
      _ = (r : K) • g₁ := by rw [map_smul, SetLike.val_smul, hcoe]
  have heig : ∀ w : Fin (n + 1) → K,
      IsSymEigenvector (symPolyOfCoeffs K n 2 y.rep : MvPolynomial (Fin (n + 1)) K) w ↔
        IsSymEigenvector fx w := by
    intro w
    rw [hfy_eq, isSymEigenvector_smul_iff r.ne_zero, ← (isSymEigenvector_smul_iff ht0 fx w),
      ← hf₁_eq]
    constructor
    · rintro ⟨hw0, mu, hmu⟩
      by_contra hnot
      have hnot_lam : ¬ ∃ lam : K, A *ᵥ w = lam • w := by
        rintro ⟨lam, hlam⟩
        apply hnot
        refine ⟨hw0, lam, fun i ↦ ?_⟩
        rw [eval_pderiv_degTwo c i w, hlam, Pi.smul_apply, smul_eq_mul]
      have hsq : (A * A) *ᵥ w = (mu / 2) • w := by
        ext i
        have hi := hmu i
        rw [eval_pderiv_sumSqGrad_degTwo c i w] at hi
        rw [Pi.smul_apply, smul_eq_mul]
        have h2 : (2 : K) ≠ 0 := by norm_num
        calc
          ((A * A) *ᵥ w) i = (2 * ((A * A) *ᵥ w) i) / 2 := by field_simp [h2]
          _ = (mu * w i) / 2 := by rw [hi]
          _ = mu / 2 * w i := by ring
      have hdvd := charpoly_quad_dvd_of_sq_mulVec A hw0 (mu / 2) hsq hnot_lam
      have hdvd_comp : Polynomial.X ^ 2 - Polynomial.C (mu / 2) ∣
          A.charpoly.comp (-Polynomial.X) := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q.comp (-Polynomial.X), ?_⟩
        rw [hq, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.C_comp, neg_sq]
      have hcop : IsCoprime A.charpoly (A.charpoly.comp (-Polynomial.X)) := by
        rw [← Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic A),
          isUnit_iff_ne_zero, ← eval_degTwoResPoly_eq c]
        exact hc_res
      have hunit := hcop.isUnit_of_dvd' hdvd hdvd_comp
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
      simp at hdeg
    · rintro ⟨hw0, lam, hlam⟩
      refine ⟨hw0, 2 * lam ^ 2, fun i ↦ ?_⟩
      rw [eval_pderiv_sumSqGrad_degTwo c i w]
      have hAw : A *ᵥ w = lam • w := by
        ext j
        rw [← eval_pderiv_degTwo c j w, hlam j, Pi.smul_apply, smul_eq_mul]
      rw [← Matrix.mulVec_mulVec]
      change 2 * (A *ᵥ (A *ᵥ w)) i = 2 * lam ^ 2 * w i
      rw [hAw, Matrix.mulVec_smul, hAw, smul_smul, Pi.smul_apply, smul_eq_mul]
      ring
  refine ⟨x, y, hxU, heig, ?_⟩
  rintro ⟨a, b, hab⟩
  rw [hfy_eq] at hab
  have hg₁_span : g₁ = ((r : K)⁻¹ * a * t⁻¹) • f₁ + ((r : K)⁻¹ * b) • sumSquaresPoly K n := by
    have hfx : fx = t⁻¹ • f₁ := by rw [hf₁_eq, inv_smul_smul₀ ht0]
    calc
      g₁ = (r : K)⁻¹ • ((r : K) • g₁) := (inv_smul_smul₀ r.ne_zero g₁).symm
      _ = (r : K)⁻¹ • (a • fx + b • sumSquaresPoly K n) := by rw [hab]
      _ = ((r : K)⁻¹ * a) • fx + ((r : K)⁻¹ * b) • sumSquaresPoly K n := by
        rw [smul_add, smul_smul, smul_smul]
      _ = ((r : K)⁻¹ * a * t⁻¹) • f₁ + ((r : K)⁻¹ * b) • sumSquaresPoly K n := by
        rw [hfx, smul_smul, mul_assoc]
  have hrel (i j : Fin (n + 1)) :
      (A * A) i j =
        (((r : K)⁻¹ * a * t⁻¹) / 2) * A i j + ((r : K)⁻¹ * b) * (if i = j then 1 else 0) := by
    have hpp := congr_arg (fun p : MvPolynomial (Fin (n + 1)) K ↦ pderiv j (pderiv i p)) hg₁_span
    change pderiv j (pderiv i g₁) = _ at hpp
    rw [pderiv_pderiv_sumSqGrad_degTwo c i j, map_add, map_add, Derivation.map_smul,
      Derivation.map_smul, Derivation.map_smul, Derivation.map_smul,
      pderiv_pderiv_symPolyOfCoeffs_degTwo c i j, pderiv_sumSquaresPoly, Derivation.map_smul,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul] at hpp
    by_cases hij : i = j
    · subst hij
      rw [pderiv_X_self, mul_one, ← map_mul, ← map_mul, ← map_add, C_inj] at hpp
      have h2 : (2 : K) ≠ 0 := by norm_num
      change 2 * (A * A) i i = (r : K)⁻¹ * a * t⁻¹ * A i i + (r : K)⁻¹ * b * 2 at hpp
      simp only [↓reduceIte, mul_one]
      field_simp [h2] at hpp ⊢
      linear_combination hpp
    · rw [pderiv_X_of_ne hij, mul_zero, mul_zero, add_zero, ← map_mul, C_inj] at hpp
      have h2 : (2 : K) ≠ 0 := by norm_num
      change 2 * (A * A) i j = (r : K)⁻¹ * a * t⁻¹ * A i j at hpp
      simp only [ite_eq_right hij, mul_zero, add_zero]
      field_simp [h2] at hpp ⊢
      linear_combination hpp
  apply hc_min
  dsimp only [degTwoMinor3Poly]
  rw [RingHom.map_det]
  let α : K := ((r : K)⁻¹ * a * t⁻¹) / 2
  let β : K := (r : K)⁻¹ * b
  let M' : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r s : Fin 3 ↦
    let j : Fin (n + 1) := ⟨s.1, by omega⟩
    if r = 0 then 1 else if r = 1 then A j j else α * A j j + β
  have hM' : ((eval c).mapMatrix
      (Matrix.of fun r s : Fin 3 ↦
        let j : Fin (n + 1) := ⟨s.1, by omega⟩
        if r = 0 then 1 else if r = 1 then quadSymMatrixPoly K n j j else
          (quadSymMatrixPoly K n * quadSymMatrixPoly K n) j j)) = M' := by
    ext r s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M']
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · rw [ite_eq_left rfl, map_one, ite_eq_left rfl]
    · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), eval_matrix_mul_apply]
      change (A * A) ⟨s.1, by omega⟩ ⟨s.1, by omega⟩ =
        α * A ⟨s.1, by omega⟩ ⟨s.1, by omega⟩ + β
      simpa [α, β] using hrel ⟨s.1, by omega⟩ ⟨s.1, by omega⟩
  have hM00 : M' 0 0 = 1 := rfl
  have hM01 : M' 0 1 = 1 := rfl
  have hM02 : M' 0 2 = 1 := rfl
  have hM10 : M' 1 0 = A ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
  have hM11 : M' 1 1 = A ⟨1, by omega⟩ ⟨1, by omega⟩ := rfl
  have hM12 : M' 1 2 = A ⟨2, by omega⟩ ⟨2, by omega⟩ := rfl
  have hM20 : M' 2 0 = α * A ⟨0, by omega⟩ ⟨0, by omega⟩ + β := rfl
  have hM21 : M' 2 1 = α * A ⟨1, by omega⟩ ⟨1, by omega⟩ + β := rfl
  have hM22 : M' 2 2 = α * A ⟨2, by omega⟩ ⟨2, by omega⟩ + β := rfl
  rw [hM', Matrix.det_fin_three, hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22]
  ring

/-- Sharpness of `[CharZero K]` in `ker_symGradDetLinearMap_odd`: over `ZMod p` for any odd prime
`p`, `X 0 ^ p` is nonzero and homogeneous of odd degree `p`, yet lies in
`ker (symGradDetLinearMap (ZMod p) n)`. -/
theorem exists_symGradDetLinearMap_ker_ne_zero_charP (n p : ℕ) [Fact p.Prime] (hp : Odd p) :
    ∃ d : ℕ, ∃ f : MvPolynomial (Fin (n + 1)) (ZMod p),
      Odd d ∧ f ≠ 0 ∧ f.IsHomogeneous d ∧ symGradDetLinearMap (ZMod p) n f = 0 := by
  refine ⟨p, X 0 ^ p, hp, ?_, isHomogeneous_X_pow 0 p, ?_⟩
  · intro h0
    have hc := congr_arg (fun q : MvPolynomial (Fin (n + 1)) (ZMod p) ↦
      q.coeff (Finsupp.single 0 p)) h0
    rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
    exact one_ne_zero hc
  · funext q
    have hpd : ∀ i : Fin (n + 1), pderiv i (X (0 : Fin (n + 1)) ^ p :
        MvPolynomial (Fin (n + 1)) (ZMod p)) = 0 := fun i ↦ by
      rw [pderiv_pow, ← C_eq_natCast, CharP.cast_eq_zero (ZMod p) p, map_zero, zero_mul, zero_mul]
    simp [symGradDetLinearMap_apply, symGradDetTuple_apply, hpd]

/-- Sharpness of `[CharZero K]` in `ker_symGradDetLinearMap_even`: in `(ZMod 2)[X₀, X₁]`,
`X 0 ^ 2` is homogeneous of degree `2` and lies in `ker (symGradDetLinearMap (ZMod 2) 1)`, yet is
not a scalar multiple of `sumSquaresPoly (ZMod 2) 1`. -/
theorem exists_symGradDetLinearMap_even_ker_not_span_sumSquares_charTwo :
    ∃ f : MvPolynomial (Fin 2) (ZMod 2),
      f.IsHomogeneous 2 ∧ symGradDetLinearMap (ZMod 2) 1 f = 0 ∧
        ¬ ∃ c : ZMod 2, f = C c * sumSquaresPoly (ZMod 2) 1 ^ 1 := by
  refine ⟨X 0 ^ 2, isHomogeneous_X_pow 0 2, ?_, ?_⟩
  · funext q
    have hpd : ∀ i : Fin 2, pderiv i (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 :=
      fun i ↦ by
        rw [pderiv_pow, ← C_eq_natCast]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2, map_zero, zero_mul, zero_mul]
    simp [symGradDetLinearMap_apply, symGradDetTuple_apply, hpd]
  · rintro ⟨c, hc⟩
    have hc1 := congr_arg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦
      p.coeff (Finsupp.single 1 2)) hc
    have h01 : (Finsupp.single (0 : Fin 2) 2) ≠ Finsupp.single 1 2 := by
      intro h
      have hv := congr_arg (fun s : Fin 2 →₀ ℕ ↦ s 0) h
      simp at hv
    have hL : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod 2)).coeff
        (Finsupp.single 1 2) = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right h01]
    have hR : (C c * sumSquaresPoly (ZMod 2) 1 ^ 1).coeff (Finsupp.single 1 2) = c := by
      rw [pow_one, sumSquaresPoly_def, Fin.sum_univ_two, mul_add,
        X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, C_mul_monomial, mul_one,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial,
        ite_eq_right h01, ite_eq_left rfl, zero_add]
    rw [hL, hR] at hc1
    subst hc1
    have hc0 := congr_arg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦
      p.coeff (Finsupp.single 0 2)) hc
    simp [X_pow_eq_monomial] at hc0

/-- Sharpness of `1 ≤ n` in `ker_symGradDetLinearMap_odd`: in one variable (`n = 0`), `X 0` is
nonzero and homogeneous of odd degree `1`, yet `symGradDetLinearMap ℚ 0 (X 0) = 0`. -/
theorem exists_symGradDetLinearMap_ker_odd_fin_one :
    ∃ f : MvPolynomial (Fin 1) ℚ,
      f ≠ 0 ∧ f.IsHomogeneous 1 ∧ symGradDetLinearMap ℚ 0 f = 0 := by
  refine ⟨X 0, X_ne_zero 0, isHomogeneous_X ℚ 0, ?_⟩
  funext ⟨⟨i, j⟩, hij⟩
  omega

/-- Positive witness in `ℚ[X₀, X₁, X₂]`: `X 0 ^ 2 * X 1` is homogeneous of odd degree `3` and has
`symGradDetLinearMap ℚ 2 (X 0 ^ 2 * X 1) ≠ 0`, while `[1, 0, 0]` and `[1, 1, 0]` are symmetric
eigenvectors of `X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3` and `[1, 2, 0]` is not. -/
theorem symGradDetLinearMap_witness_rat :
    symGradDetLinearMap ℚ 2 (X 0 ^ 2 * X 1) ≠ 0 ∧
      IsSymEigenvector (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ)
        ![1, 0, 0] ∧
      IsSymEigenvector (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ)
        ![1, 1, 0] ∧
      ¬ IsSymEigenvector (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ)
        ![1, 2, 0] := by
  have hker : symGradDetLinearMap ℚ 2 (X 0 ^ 2 * X 1) ≠ 0 := by
    intro h0
    have hf0 := ker_symGradDetLinearMap_odd (K := ℚ) (n := 2) (d := 3) (by omega)
      (by decide : Odd 3) ((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℚ 1)) h0
    have hc := congr_arg (fun p : MvPolynomial (Fin 3) ℚ ↦
      p.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) hf0
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_left rfl,
      AddMonoidAlgebra.coeff_zero] at hc
    exact one_ne_zero hc
  have he1 : IsSymEigenvector (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ)
      ![1, 0, 0] := by
    refine ⟨fun h ↦ one_ne_zero (congr_fun h 0), 3, fun i ↦ ?_⟩
    fin_cases i <;> simp [pderiv_X]
  have he2 : IsSymEigenvector (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ)
      ![1, 1, 0] := by
    refine ⟨fun h ↦ one_ne_zero (congr_fun h 0), 3, fun i ↦ ?_⟩
    fin_cases i <;> simp [pderiv_X]
  have hne : ¬ IsSymEigenvector (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ)
      ![1, 2, 0] := by
    rintro ⟨_, lam, hlam⟩
    have h0 := hlam 0
    have h1 := hlam 1
    simp [pderiv_X] at h0 h1
    linarith
  exact ⟨hker, he1, he2, hne⟩

end Witnesses

end

end AlgebraicGeometry
