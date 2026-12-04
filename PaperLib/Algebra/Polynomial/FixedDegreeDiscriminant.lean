module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.Polynomial.Reverse

/-!
# Fixed-Degree Sylvester Derivative Matrices and Homogeneous Discriminants

This module develops the functorial commutative-ring theory of fixed-degree Sylvester derivative
matrices `Polynomial.sylvesterDerivDeg n f` and homogeneous formal-degree-`n` polynomial
discriminants `Polynomial.discDeg n f` over an arbitrary commutative ring `R`.

Unlike `Polynomial.discr f`, whose matrix size depends on `f.natDegree` and therefore fails to
commute with ring homomorphisms that kill the leading coefficient, `Polynomial.discDeg n f` fixes
the formal degree `n : ℕ` in advance:

1. **Base change and comparison (`sylvesterDerivDeg_map`, `discDeg_map`, `discDeg_eq_discr`,
   `mul_coeff_discDeg_eq_resultant`)**: `discDeg n` commutes with every ring homomorphism
   `φ : R →+* S`, agrees with `Polynomial.discr f` when `f.natDegree = n`, and satisfies
   `(-1) ^ (n * (n - 1) / 2) * f.coeff n * discDeg n f = f.resultant f.derivative n (n - 1)`
   whenever `1 ≤ n` and `f.natDegree ≤ n`.
2. **Covariance under affine, scaling, and reciprocal transformations (`discDeg_C_mul`,
   `discDeg_taylor`, `discDeg_scale`, `discDeg_reflect`)**: proved over arbitrary commutative rings
   by specializing universal identities from the generic degree-`n` polynomial `univPolyDeg n` over
   `MvPolynomial _ ℤ`.

## Main declarations

* `Polynomial.sylvesterDerivDeg`, `Polynomial.sylvesterDerivDeg_map`,
  `Polynomial.sylvesterDerivDeg_updateRow`.
* `Polynomial.discDeg`, `Polynomial.discDeg_map`, `Polynomial.discDeg_eq_discr`,
  `Polynomial.mul_coeff_discDeg_eq_resultant`, `Polynomial.discDeg_zero`.
* `Polynomial.univPolyDeg`, `Polynomial.map_eval₂Hom_univPolyDeg`.
* `Polynomial.discDeg_C_mul`, `Polynomial.discDeg_taylor`, `Polynomial.discDeg_scale`,
  `Polynomial.discDeg_reflect`.

## Source correspondence

* Literature: I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, Chapter 12, Section 1.B; N. Bourbaki,
  *Algebra II*, Chapters 4--7, Springer, Chapter IV, §6, no. 7.
-/

@[expose] public section

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Fixed-degree modified Sylvester matrix of `f` and `f.derivative` at formal degree `n`.
When `n ≥ 1`, the bottom row of `f.derivative.sylvester f (n - 1) n` is divided formally by
`f.coeff n`, matching `Polynomial.sylvesterDeriv` whenever `f.natDegree = n`. -/
noncomputable def sylvesterDerivDeg (n : ℕ) (f : R[X]) :
    Matrix (Fin ((n - 1) + n)) (Fin ((n - 1) + n)) R :=
  if hn : n = 0 then 0
  else (f.derivative.sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by omega⟩
    (fun j ↦ if (j : ℕ) = n - 2 then 1 else if (j : ℕ) = 2 * n - 2 then (n : R) else 0)

/-- Definitional unfolding of `Polynomial.sylvesterDerivDeg`. -/
theorem sylvesterDerivDeg_def (n : ℕ) (f : R[X]) :
    sylvesterDerivDeg n f =
      if hn : n = 0 then 0
      else (f.derivative.sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by omega⟩
        (fun j ↦ if (j : ℕ) = n - 2 then 1 else if (j : ℕ) = 2 * n - 2 then (n : R) else 0) :=
  rfl

/-- `Polynomial.sylvesterDerivDeg` commutes with every ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem sylvesterDerivDeg_map (n : ℕ) (f : R[X]) (φ : R →+* S) :
    sylvesterDerivDeg n (f.map φ) = φ.mapMatrix (sylvesterDerivDeg n f) := by
  by_cases hn : n = 0
  · subst hn
    ext i j
    exact Fin.elim0 i
  · ext i j
    rw [sylvesterDerivDeg_def, sylvesterDerivDeg_def, dite_eq_right hn, dite_eq_right hn,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    rcases eq_or_ne i ⟨2 * n - 2, by omega⟩ with rfl | hi
    · simp only [Matrix.updateRow_self]
      split_ifs <;> simp
    · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi, derivative_map, sylvester_map_map,
        RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The homogeneous degree-`n` discriminant of a polynomial `f : R[X]` of formal degree `n`. -/
noncomputable def discDeg (n : ℕ) (f : R[X]) : R :=
  (sylvesterDerivDeg n f).det * (-1) ^ (n * (n - 1) / 2)

/-- Definitional unfolding of `Polynomial.discDeg`. -/
theorem discDeg_def (n : ℕ) (f : R[X]) :
    discDeg n f = (sylvesterDerivDeg n f).det * (-1) ^ (n * (n - 1) / 2) :=
  rfl

/-- At formal degree `0`, `Polynomial.discDeg 0 f = 1`. -/
@[simp]
theorem discDeg_zero_deg (f : R[X]) : discDeg 0 f = 1 := by
  simp [discDeg_def, sylvesterDerivDeg_def]

/-- At formal degree `1`, `Polynomial.discDeg 1 f = 1`. -/
@[simp]
theorem discDeg_one_deg (f : R[X]) : discDeg 1 f = 1 := by
  let e : Fin ((1 - 1) + 1) ≃ Fin 1 := finCongr rfl
  have hmat : (sylvesterDerivDeg 1 f).reindex e e = Matrix.of (fun _ _ : Fin 1 ↦ (1 : R)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [e, sylvesterDerivDeg_def]
  rw [discDeg_def, ← Matrix.det_reindex_self e, hmat]
  simp

/-- `Polynomial.discDeg` commutes with every ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem discDeg_map (n : ℕ) (f : R[X]) (φ : R →+* S) :
    discDeg n (f.map φ) = φ (discDeg n f) := by
  rw [discDeg_def, sylvesterDerivDeg_map, ← RingHom.map_det, discDeg_def, map_mul, map_pow,
    map_neg, map_one]

/-- When `f.natDegree = n`, `Polynomial.discDeg n f` agrees with `Polynomial.discr f`. -/
theorem discDeg_eq_discr {n : ℕ} {f : R[X]} (hf : f.natDegree = n) :
    discDeg n f = f.discr := by
  subst hf
  simp only [discDeg_def, discr, sylvesterDerivDeg_def, sylvesterDeriv]

/-- Updating the bottom row of `sylvesterDerivDeg n f` by multiplying by `f.coeff n` recovers
`f.derivative.sylvester f (n - 1) n` whenever `1 ≤ n` and `f.natDegree ≤ n`. -/
theorem sylvesterDerivDeg_updateRow {n : ℕ} (hn : 1 ≤ n) {f : R[X]} (hf : f.natDegree ≤ n) :
    (sylvesterDerivDeg n f).updateRow ⟨2 * n - 2, by omega⟩
      (f.coeff n • sylvesterDerivDeg n f ⟨2 * n - 2, by omega⟩) =
      f.derivative.sylvester f (n - 1) n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · ext i j
    fin_cases i
    fin_cases j
    simp [sylvesterDerivDeg_def, sylvester, Fin.addCases, coeff_derivative]
  have hn0 : n ≠ 0 := by omega
  ext i j
  rw [sylvesterDerivDeg_def, dite_eq_right hn0]
  rcases ne_or_eq i ⟨2 * n - 2, by omega⟩ with hi' | rfl
  · rw [Matrix.updateRow_ne hi', Matrix.updateRow_ne hi']
  · simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sylvester, Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      have hj1_lt : (j₁ : ℕ) < n - 1 := j₁.isLt
      simp only [Fin.addCases_left, Fin.val_castAdd, Set.mem_Icc]
      rcases eq_or_ne (j₁ : ℕ) (n - 2) with hj1 | hj1
      · rw [ite_eq_left hj1, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right hj1, ite_eq_right (by omega), ite_eq_right]
        rintro ⟨_, hle⟩
        omega
    | right j₂ =>
      simp only [Fin.addCases_right, Fin.val_natAdd, Set.mem_Icc]
      have hne1 : n - 1 + (j₂ : ℕ) ≠ n - 2 := by omega
      rw [ite_eq_right hne1]
      rcases eq_or_ne (n - 1 + (j₂ : ℕ)) (2 * n - 2) with hj2 | hj2
      · rw [ite_eq_left hj2, ite_eq_left (by omega)]
        have hsub : 2 * n - 2 - (j₂ : ℕ) = n - 1 := by omega
        rw [hsub, coeff_derivative, show n - 1 + 1 = n by omega, Nat.cast_sub hn]
        push_cast
        ring
      · rw [ite_eq_right hj2]
        split_ifs with hmem
        · have hgt : n < 2 * n - 2 - (j₂ : ℕ) + 1 := by omega
          rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (hf.trans_lt hgt), zero_mul]
        · rfl

/-- Fundamental resultant relation for `Polynomial.discDeg`: if `1 ≤ n` and `f.natDegree ≤ n`, then
`(-1) ^ (n * (n - 1) / 2) * f.coeff n * discDeg n f = f.resultant f.derivative n (n - 1)`. -/
theorem mul_coeff_discDeg_eq_resultant {n : ℕ} (hn : 1 ≤ n) {f : R[X]} (hf : f.natDegree ≤ n) :
    (-1) ^ (n * (n - 1) / 2) * f.coeff n * discDeg n f =
      f.resultant f.derivative n (n - 1) := by
  rw [resultant_comm, resultant, ← sylvesterDerivDeg_updateRow hn hf, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, discDeg_def]
  have heven : Even (n * (n - 1)) := by
    rcases n with _ | m
    · omega
    · simpa [Nat.mul_comm] using Nat.even_mul_succ_self m
  obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp heven
  have h1 : (-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have h2 : (-1 : R) ^ (n * (n - 1)) = 1 := by
    rw [hk, pow_mul]
    simp
  calc (-1 : R) ^ (n * (n - 1) / 2) * f.coeff n *
        ((sylvesterDerivDeg n f).det * (-1) ^ (n * (n - 1) / 2))
      = f.coeff n * (sylvesterDerivDeg n f).det *
          ((-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2)) := by ring
    _ = (-1 : R) ^ (n * (n - 1)) * (f.coeff n * (sylvesterDerivDeg n f).det) := by
          rw [h1, h2, mul_one, one_mul]

/-- When `2 ≤ n`, the homogeneous degree-`n` discriminant of the zero polynomial is `0`. -/
@[simp]
theorem discDeg_zero {n : ℕ} (hn : 2 ≤ n) : discDeg n (0 : R[X]) = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hrow : ∀ j : Fin ((n - 1) + n), sylvesterDerivDeg n (0 : R[X]) ⟨0, by omega⟩ j = 0 := by
    intro j
    rw [sylvesterDerivDeg_def, dite_eq_right hn0,
      Matrix.updateRow_ne (Fin.ne_of_val_ne (by omega : (0 : ℕ) ≠ 2 * n - 2))]
    induction j using Fin.addCases <;> simp [sylvester]
  rw [discDeg_def, Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ hrow, zero_mul]

/-- The generic univariate polynomial `∑ i : Fin (n + 1), X i * X^i` over
`MvPolynomial (Fin (n + 1)) ℤ` of exact degree `n`. -/
noncomputable def univPolyDeg (n : ℕ) : (MvPolynomial (Fin (n + 1)) ℤ)[X] :=
  ∑ i : Fin (n + 1), monomial (i : ℕ) (MvPolynomial.X i)

@[simp]
theorem coeff_univPolyDeg (n k : ℕ) :
    (univPolyDeg n).coeff k =
      if hk : k < n + 1 then MvPolynomial.X ⟨k, hk⟩ else 0 := by
  rw [univPolyDeg, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right (Fin.val_ne_of_ne hb)
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right ?_
    omega

@[simp]
theorem natDegree_univPolyDeg (n : ℕ) : (univPolyDeg n).natDegree = n := by
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_univPolyDeg, dite_eq_right (by omega)]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_univPolyDeg, dite_eq_left (by omega)]
    exact MvPolynomial.X_ne_zero _

theorem coeff_top_univPolyDeg_ne_zero (n : ℕ) :
    (univPolyDeg n).coeff n ≠ 0 := by
  rw [coeff_univPolyDeg, dite_eq_left (by omega)]
  exact MvPolynomial.X_ne_zero _

/-- Evaluating `univPolyDeg n` along coefficient assignments reproduces any polynomial `f : R[X]`
with `f.natDegree ≤ n`. -/
theorem map_eval₂Hom_univPolyDeg {n : ℕ} {f : R[X]} (hf : f.natDegree ≤ n) :
    (univPolyDeg n).map
      (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin (n + 1) ↦ f.coeff i)) = f := by
  ext k
  rw [coeff_map, coeff_univPolyDeg]
  split_ifs with hk
  · simp
  · rw [map_zero, eq_comm]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Scalar homogeneity of `Polynomial.discDeg`: for `1 ≤ n` and `f.natDegree ≤ n`,
`discDeg n (C c * f) = c ^ (2 * n - 2) * discDeg n f`. -/
theorem discDeg_C_mul {n : ℕ} (hn : 1 ≤ n) (c : R) {f : R[X]} (hf : f.natDegree ≤ n) :
    discDeg n (C c * f) = c ^ (2 * n - 2) * discDeg n f := by
  let σ := Option (Fin (n + 1))
  let A := MvPolynomial σ ℤ
  let cU : A := MvPolynomial.X none
  let fU : A[X] := (univPolyDeg n).map (MvPolynomial.rename (R := ℤ) some).toRingHom
  have hfU_deg : fU.natDegree ≤ n := natDegree_map_le.trans (natDegree_univPolyDeg n).le
  have hfU_top : fU.coeff n = MvPolynomial.X (some ⟨n, by omega⟩) := by
    rw [coeff_map, coeff_univPolyDeg, dite_eq_left (by omega)]
    simp
  have htop_ne : fU.coeff n ≠ 0 := by
    rw [hfU_top]
    exact MvPolynomial.X_ne_zero _
  have hcU_ne : cU ≠ 0 := MvPolynomial.X_ne_zero none
  have hkey : discDeg n (C cU * fU) = cU ^ (2 * n - 2) * discDeg n fU := by
    have hmul_ne : (-1 : A) ^ (n * (n - 1) / 2) * cU * fU.coeff n ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) hcU_ne) htop_ne
    apply mul_left_cancel₀ hmul_ne
    have hcf_deg : (C cU * fU).natDegree ≤ n :=
      (natDegree_C_mul_le cU fU).trans hfU_deg
    have hderiv : (C cU * fU).derivative = C cU * fU.derivative := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add]
    have h1 := mul_coeff_discDeg_eq_resultant hn hcf_deg
    rw [coeff_C_mul, hderiv, resultant_C_mul_left, resultant_C_mul_right] at h1
    have h2 := mul_coeff_discDeg_eq_resultant hn hfU_deg
    calc (-1 : A) ^ (n * (n - 1) / 2) * cU * fU.coeff n * discDeg n (C cU * fU)
        = (-1 : A) ^ (n * (n - 1) / 2) * (cU * fU.coeff n) * discDeg n (C cU * fU) := by ring
      _ = cU ^ (n - 1) * (cU ^ n * fU.resultant fU.derivative n (n - 1)) := h1
      _ = cU ^ (n - 1) *
            (cU ^ n * ((-1 : A) ^ (n * (n - 1) / 2) * fU.coeff n * discDeg n fU)) := by
            rw [← h2]
      _ = cU ^ (2 * n - 2) * cU *
            ((-1 : A) ^ (n * (n - 1) / 2) * fU.coeff n * discDeg n fU) := by
            rw [← mul_assoc (cU ^ (n - 1)), ← pow_add,
              show n - 1 + n = (2 * n - 2) + 1 by omega, pow_succ]
      _ = (-1 : A) ^ (n * (n - 1) / 2) * cU * fU.coeff n *
            (cU ^ (2 * n - 2) * discDeg n fU) := by ring
  let φ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun o ↦ Option.elim o c (fun i ↦ f.coeff i))
  have hmap_f : fU.map φ = f := by
    ext k
    rw [coeff_map, coeff_map, coeff_univPolyDeg]
    split_ifs with hk
    · simp [φ]
    · rw [map_zero, map_zero, eq_comm]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hmap_c : φ cU = c := by simp [φ, cU]
  have h := congrArg φ hkey
  simpa only [← discDeg_map, Polynomial.map_mul, map_C, hmap_c, hmap_f, map_mul, map_pow] using h

/-- Translation invariance of `Polynomial.discDeg`: for `f.natDegree ≤ n` and `a : R`,
`discDeg n (taylor a f) = discDeg n f`. -/
theorem discDeg_taylor {n : ℕ} (a : R) {f : R[X]} (hf : f.natDegree ≤ n) :
    discDeg n (taylor a f) = discDeg n f := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : 1 ≤ n := by omega
  let σ := Option (Fin (n + 1))
  let A := MvPolynomial σ ℤ
  let aU : A := MvPolynomial.X none
  let fU : A[X] := (univPolyDeg n).map (MvPolynomial.rename (R := ℤ) some).toRingHom
  have hfU_top : fU.coeff n = MvPolynomial.X (some ⟨n, by omega⟩) := by
    rw [coeff_map, coeff_univPolyDeg, dite_eq_left (by omega)]
    simp
  have hfU_deg : fU.natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_map_le.trans (natDegree_univPolyDeg n).le) ?_
    rw [hfU_top]
    exact MvPolynomial.X_ne_zero _
  have htop_ne : (-1 : A) ^ (n * (n - 1) / 2) * fU.coeff n ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by simp)) ?_
    rw [hfU_top]
    exact MvPolynomial.X_ne_zero _
  have htaylor_deg : (taylor aU fU).natDegree ≤ n := by
    rw [natDegree_taylor, hfU_deg]
  have htaylor_top : (taylor aU fU).coeff n = fU.coeff n := by
    rw [← hfU_deg, coeff_taylor_natDegree, coeff_natDegree]
  have hderiv_taylor : (taylor aU fU).derivative = taylor aU fU.derivative := by
    rw [taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero,
      one_mul, ← taylor_apply]
  have hderiv_deg : fU.derivative.natDegree ≤ n - 1 :=
    (natDegree_derivative_le fU).trans (by omega)
  have hkey : discDeg n (taylor aU fU) = discDeg n fU := by
    apply mul_left_cancel₀ htop_ne
    have h1 := mul_coeff_discDeg_eq_resultant hn htaylor_deg
    rw [htaylor_top, hderiv_taylor] at h1
    have h2 := mul_coeff_discDeg_eq_resultant hn hfU_deg.le
    rw [h1, h2]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hderiv_deg
    have hdt_deg : (taylor aU fU.derivative).natDegree = fU.derivative.natDegree :=
      natDegree_taylor fU.derivative aU
    have hres_t := resultant_taylor fU fU.derivative aU
    rw [natDegree_taylor, hfU_deg, hdt_deg] at hres_t
    have hexp1 : (taylor aU fU).resultant (taylor aU fU.derivative) n (n - 1) =
        ((taylor aU fU).coeff n) ^ k *
          (taylor aU fU).resultant (taylor aU fU.derivative) n fU.derivative.natDegree := by
      conv_lhs => rw [hk]
      exact resultant_add_right_deg (taylor aU fU) (taylor aU fU.derivative) n
        fU.derivative.natDegree k hdt_deg.le
    have hexp2 : fU.resultant fU.derivative n (n - 1) =
        (fU.coeff n) ^ k * fU.resultant fU.derivative n fU.derivative.natDegree := by
      conv_lhs => rw [hk]
      exact resultant_add_right_deg fU fU.derivative n fU.derivative.natDegree k le_rfl
    rw [hexp1, htaylor_top, hres_t, ← hfU_deg]
    simpa [hfU_deg] using hexp2.symm
  let φ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun o ↦ Option.elim o a (fun i ↦ f.coeff i))
  have hmap_f : fU.map φ = f := by
    ext k
    rw [coeff_map, coeff_map, coeff_univPolyDeg]
    split_ifs with hk
    · simp [φ]
    · rw [map_zero, map_zero, eq_comm]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hmap_a : φ aU = a := by simp [φ, aU]
  have h := congrArg φ hkey
  rw [← discDeg_map, ← discDeg_map, map_taylor, hmap_a, hmap_f] at h
  exact h

/-- Scaling law for `Polynomial.discDeg` under `X ↦ C a * X`: for `f.natDegree ≤ n`,
`discDeg n (f.comp (C a * X)) = a ^ (n * (n - 1)) * discDeg n f`. -/
theorem discDeg_scale {n : ℕ} (a : R) {f : R[X]} (hf : f.natDegree ≤ n) :
    discDeg n (f.comp (C a * X)) = a ^ (n * (n - 1)) * discDeg n f := by
  rcases le_or_gt n 1 with hn1 | hn2
  · interval_cases n <;> simp
  let σ := Option (Fin (n + 1))
  let A := MvPolynomial σ ℤ
  let aU : A := MvPolynomial.X none
  let fU : A[X] := (univPolyDeg n).map (MvPolynomial.rename (R := ℤ) some).toRingHom
  have hfU_top : fU.coeff n = MvPolynomial.X (some ⟨n, by omega⟩) := by
    rw [coeff_map, coeff_univPolyDeg, dite_eq_left (by omega)]
    simp
  have hfU_deg : fU.natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_map_le.trans (natDegree_univPolyDeg n).le) ?_
    rw [hfU_top]
    exact MvPolynomial.X_ne_zero _
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := FaithfulSMul.algebraMap_injective A K
  have hkey : discDeg n (fU.comp (C aU * X)) = aU ^ (n * (n - 1)) * discDeg n fU := by
    apply hinj
    rw [map_mul, map_pow, ← discDeg_map, ← discDeg_map, Polynomial.map_comp, Polynomial.map_mul,
      map_C, map_X]
    set aK : K := algebraMap A K aU
    set fK : K[X] := fU.map (algebraMap A K)
    have haK : aK ≠ 0 := (map_ne_zero_iff _ hinj).mpr (MvPolynomial.X_ne_zero none)
    have hfK_deg : fK.natDegree = n := (natDegree_map_eq_of_injective hinj fU).trans hfU_deg
    have htopK : fK.coeff n ≠ 0 := by
      rw [coeff_map, hfU_top]
      exact (map_ne_zero_iff _ hinj).mpr (MvPolynomial.X_ne_zero _)
    have hfKd_deg : fK.derivative.natDegree = n - 1 := by
      refine natDegree_eq_of_le_of_coeff_ne_zero
        ((natDegree_derivative_le fK).trans (by omega)) ?_
      rw [coeff_derivative, show n - 1 + 1 = n by omega, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one, sub_add_cancel]
      have hchar : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero htopK hchar
    have hcomp_eq : fK.comp (C aK * X) = C (aK ^ n) * fK.scaleRoots aK⁻¹ := by
      ext k
      rw [coeff_C_mul]
      by_cases hk : k ≤ n
      · rw [coeff_scaleRoots, hfK_deg]
        have hcomp_k : (fK.comp (C aK * X)).coeff k = aK ^ k * fK.coeff k := by
          have hc : fK.comp (C aK * X) = fK.sum (fun i c ↦ monomial i (c * aK ^ i)) := by
            rw [comp_eq_sum_left]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only
            rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
          rw [hc, coeff_sum, Polynomial.sum]
          simp only [coeff_monomial_apply]
          by_cases hmem : k ∈ fK.support
          · rw [Finset.sum_eq_single k (fun b _ hb ↦ ite_eq_right hb)
              (fun habs ↦ False.elim (habs hmem)), ite_eq_left rfl, mul_comm]
          · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hbk : b = k ↦ hmem (hbk ▸ hb),
              notMem_support_iff.mp hmem, mul_zero]
        have hpow : aK ^ n * (aK⁻¹) ^ (n - k) = aK ^ k := by
          rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ haK), ← pow_add,
            Nat.add_sub_of_le hk]
        rw [hcomp_k, ← hpow]
        ring
      · have hgt : fK.natDegree < k := by omega
        have hcomp_le : (fK.comp (C aK * X)).natDegree ≤ n := by
          have hd1 : (C aK * X : K[X]).natDegree ≤ 1 := by compute_degree!
          calc (fK.comp (C aK * X)).natDegree
              ≤ fK.natDegree * (C aK * X).natDegree := natDegree_comp_le
            _ ≤ n * 1 := by rw [hfK_deg]; exact Nat.mul_le_mul_left n hd1
            _ = n := Nat.mul_one n
        rw [coeff_eq_zero_of_natDegree_lt (hcomp_le.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (natDegree_scaleRoots fK aK⁻¹ ▸ hgt), mul_zero]
    have hsr_deg : (fK.scaleRoots aK⁻¹).natDegree = n :=
      (natDegree_scaleRoots fK aK⁻¹).trans hfK_deg
    have hderiv_sr : (fK.scaleRoots aK⁻¹).derivative = fK.derivative.scaleRoots aK⁻¹ := by
      ext k
      rw [coeff_derivative]
      by_cases hk1 : k + 1 ≤ n
      · rw [coeff_scaleRoots, coeff_scaleRoots, hfK_deg, hfKd_deg, coeff_derivative,
          show n - 1 - k = n - (k + 1) by omega]
        ring
      · have hgt : n < k + 1 := by omega
        rw [coeff_eq_zero_of_natDegree_lt (hsr_deg ▸ hgt), zero_mul,
          coeff_eq_zero_of_natDegree_lt]
        rw [natDegree_scaleRoots]
        exact (natDegree_derivative_le fK).trans_lt (by omega)
    rw [hcomp_eq, discDeg_C_mul (by omega) (aK ^ n) hsr_deg.le]
    have htop_sr : (fK.scaleRoots aK⁻¹).coeff n = fK.coeff n := by
      rw [← hsr_deg, coeff_natDegree, leadingCoeff_scaleRoots, hsr_deg, ← hfK_deg, coeff_natDegree]
    have htopK_ne : (-1 : K) ^ (n * (n - 1) / 2) * fK.coeff n ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by simp)) htopK
    have hsr_disc : discDeg n (fK.scaleRoots aK⁻¹) =
        (aK⁻¹) ^ (n * (n - 1)) * discDeg n fK := by
      apply mul_left_cancel₀ htopK_ne
      have h1 := mul_coeff_discDeg_eq_resultant (by omega) hsr_deg.le
      rw [htop_sr, hderiv_sr] at h1
      have hsr_res := resultant_scaleRoots fK fK.derivative aK⁻¹
      rw [natDegree_scaleRoots, natDegree_scaleRoots, hfK_deg, hfKd_deg] at hsr_res
      rw [hsr_res, ← mul_coeff_discDeg_eq_resultant (by omega) hfK_deg.le] at h1
      linear_combination h1
    rw [hsr_disc, ← mul_assoc, ← pow_mul, inv_pow]
    congr 1
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ haK), ← pow_add]
    congr 1
    have hexp_n : n * (2 * n - 2) = n * (n - 1) + n * (n - 1) := by
      rw [← mul_add, show (n - 1) + (n - 1) = 2 * n - 2 by omega]
    exact hexp_n
  let φ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun o ↦ Option.elim o a (fun i ↦ f.coeff i))
  have hmap_f : fU.map φ = f := by
    ext k
    rw [coeff_map, coeff_map, coeff_univPolyDeg]
    split_ifs with hk
    · simp [φ]
    · rw [map_zero, map_zero, eq_comm]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hmap_a : φ aU = a := by simp [φ, aU]
  have h := congrArg φ hkey
  rw [map_mul, map_pow, ← discDeg_map, ← discDeg_map, Polynomial.map_comp, Polynomial.map_mul,
    map_C, map_X, hmap_a, hmap_f] at h
  exact h

private theorem discDeg_prod_X_sub_C {n : ℕ} (hn : 1 ≤ n) (β : Fin n → R) :
    discDeg n (∏ i : Fin n, (X - C (β i))) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· < i), (β i - β j) ^ 2 := by
  let KB := FractionRing (MvPolynomial (Fin n) ℤ)
  have hinjB : Function.Injective (algebraMap (MvPolynomial (Fin n) ℤ) KB) :=
    FaithfulSMul.algebraMap_injective _ KB
  have huniv : discDeg n (∏ i : Fin n, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· < i),
        ((MvPolynomial.X i : MvPolynomial (Fin n) ℤ) - MvPolynomial.X j) ^ 2 := by
    apply hinjB
    rw [← discDeg_map, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, map_prod, map_pow, map_sub]
    set bK : Fin n → KB := fun i ↦ algebraMap (MvPolynomial (Fin n) ℤ) KB (MvPolynomial.X i)
    set P : KB[X] := ∏ i : Fin n, (X - C (bK i))
    have hP_monic : P.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (bK i)
    have hP_deg : P.natDegree = n := by
      rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (bK i)]
      simp
    have hP_splits : P.Splits := Splits.prod fun i _ ↦ Splits.X_sub_C (bK i)
    have hP_roots : P.roots = Finset.univ.val.map bK := by
      dsimp [P]
      rw [Finset.prod_eq_multiset_prod,
        show Finset.univ.val.map (fun i ↦ X - C (bK i)) =
          (Finset.univ.val.map bK).map (fun a ↦ X - C a) by rw [Multiset.map_map]; rfl,
        roots_multiset_prod_X_sub_C]
    have hP_top : P.coeff n = 1 := by
      simpa only [hP_deg] using (show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff)
    have h1 := mul_coeff_discDeg_eq_resultant hn hP_deg.le
    rw [hP_top, mul_one] at h1
    have hdP_deg : P.derivative.natDegree ≤ n - 1 :=
      (natDegree_derivative_le P).trans (by omega)
    have hres := resultant_eq_prod_eval P P.derivative (n - 1) hdP_deg hP_splits
    rw [hP_deg, hP_monic.leadingCoeff, one_pow, one_mul, hP_roots, Multiset.map_map] at hres
    have heval_deriv : ∀ i : Fin n, P.derivative.eval (bK i) =
        ∏ j ∈ Finset.univ.erase i, (bK i - bK j) := by
      intro i
      have hsplit_i : P = (X - C (bK i)) * ∏ j ∈ Finset.univ.erase i, (X - C (bK j)) := by
        dsimp [P]
        exact (Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (bK j))
          (Finset.mem_univ i)).symm
      conv_lhs => rw [hsplit_i, derivative_mul, derivative_X_sub_C, one_mul]
      simp [eval_add, eval_mul, eval_prod]
    have hprod_eval : (Finset.univ.val.map (P.derivative.eval ∘ bK)).prod =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (bK i - bK j) := by
      rw [← Finset.prod_eq_multiset_prod]
      exact Finset.prod_congr rfl fun i _ ↦ heval_deriv i
    rw [hres, hprod_eval] at h1
    have hpair : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (bK i - bK j)) =
        (-1 : KB) ^ (n * (n - 1) / 2) *
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· < i), (bK i - bK j) ^ 2 := by
      have hsplit_erase : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.erase i, (bK i - bK j)) =
            (∏ j ∈ Finset.univ.filter (· < i), (bK i - bK j)) *
              (∏ j ∈ Finset.univ.filter (i < ·), (bK i - bK j)) := by
        intro i
        rw [← Finset.prod_union]
        · congr 1
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and]
          exact ne_iff_lt_or_gt
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact lt_asymm hj1 hj2
      simp_rw [hsplit_erase, Finset.prod_mul_distrib]
      have hswap : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (bK i - bK j)) =
          (∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j), (-(bK j - bK i))) := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
          exact hp
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          cases h
          rfl
        · intro q hq
          refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
          exact hq
        · intro p _
          ring
      rw [hswap]
      have hneg_out : (∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j), (-(bK j - bK i))) =
          (∏ j : Fin n, (-1 : KB) ^ (Finset.univ.filter (· < j)).card) *
            (∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j), (bK j - bK i)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Finset.prod_neg]
      have hcard_lt : (∑ j : Fin n, (Finset.univ.filter (· < j)).card) = n * (n - 1) / 2 := by
        have hcf : ∀ j : Fin n, (Finset.univ.filter (· < j)).card = (j : ℕ) := by
          intro j
          rw [show Finset.univ.filter (· < j) = Finset.Iio j by ext x; simp, Fin.card_Iio]
        simp_rw [hcf, Finset.sum_fin_eq_sum_range]
        rw [Finset.sum_congr rfl fun x hx ↦ dite_eq_left (Finset.mem_range.mp hx)]
        exact Finset.sum_range_id n
      rw [hneg_out, Finset.prod_pow_eq_pow_sum, hcard_lt]
      have hcomm_sign :
          (∏ x : Fin n, ∏ j ∈ Finset.univ.filter (· < x), (bK x - bK j)) *
            ((-1 : KB) ^ (n * (n - 1) / 2) *
              ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j), (bK j - bK i)) =
          (-1 : KB) ^ (n * (n - 1) / 2) *
            ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· < i), (bK i - bK j)) *
              (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (· < i), (bK i - bK j))) := by
        ring
      rw [hcomm_sign, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (sq (bK i - bK j)).symm
    rw [hpair] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (by simp)) h1
  let ψ : MvPolynomial (Fin n) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) β
  have h := congrArg ψ huniv
  rw [← discDeg_map, Polynomial.map_prod] at h
  simp only [Polynomial.map_sub, map_X, map_C, map_prod, map_pow, map_sub] at h
  simpa [ψ] using h

private theorem discDeg_reflect_split_field {L : Type*} [Field L] {n : ℕ} (hn : 1 ≤ n)
    (c : L) (α : Fin n → L) (hα_ne : ∀ i : Fin n, α i ≠ 0) :
    discDeg n ((C c * ∏ i : Fin n, (X - C (α i))).reflect n) =
      discDeg n (C c * ∏ i : Fin n, (X - C (α i))) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hd_prod1 : (∏ i : Fin n, (X - C (α i))).natDegree ≤ n :=
    (natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ natDegree_X_sub_C_le (α i)).trans
        (by simp))
  have hd_prod2 : (∏ i : Fin n, (X - C (α i)⁻¹)).natDegree ≤ n :=
    (natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ natDegree_X_sub_C_le (α i)⁻¹).trans
        (by simp))
  have hdeg_eq : (C c * ∏ i : Fin n, (X - C (α i))).natDegree = n := by
    rw [natDegree_C_mul hc0, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]
    simp
  have href_prod : (C c * ∏ i : Fin n, (X - C (α i))).reflect n =
      C (c * (-1) ^ n * ∏ i : Fin n, α i) * ∏ i : Fin n, (X - C (α i)⁻¹) := by
    have hrev : (C c * ∏ i : Fin n, (X - C (α i))).reflect n =
        (C c * ∏ i : Fin n, (X - C (α i))).reverse := by
      rw [reverse, hdeg_eq]
    rw [hrev, reverse_C_mul_prod_X_sub_C Finset.univ α c (fun i _ ↦ hα_ne i), Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
    congr 2
    ring
  rw [href_prod, discDeg_C_mul hn _ hd_prod2, discDeg_C_mul hn _ hd_prod1,
    discDeg_prod_X_sub_C hn α, discDeg_prod_X_sub_C hn (fun i ↦ (α i)⁻¹)]
  have hsign1 : ((-1 : L) ^ n) ^ (2 * n - 2) = 1 := by
    rw [← pow_mul, show 2 * n - 2 = 2 * (n - 1) by omega, ← mul_assoc, mul_comm n 2, mul_assoc,
      pow_mul]
    simp
  rw [mul_pow, mul_pow, hsign1, mul_one, mul_assoc]
  congr 1
  have hinv_diff : ∀ i j : Fin n,
      ((α i)⁻¹ - (α j)⁻¹) ^ 2 = (α i - α j) ^ 2 * ((α i) ^ 2 * (α j) ^ 2)⁻¹ := by
    intro i j
    have hi := hα_ne i
    have hj := hα_ne j
    field_simp
    ring
  simp_rw [hinv_diff, Finset.prod_mul_distrib]
  rw [← mul_assoc, mul_comm ((∏ i : Fin n, α i) ^ (2 * n - 2)), mul_assoc]
  suffices hcancel :
      (∏ x : Fin n, ∏ j ∈ Finset.univ.filter (· < x), ((α x) ^ 2 * (α j) ^ 2)⁻¹) *
        (∏ i : Fin n, α i) ^ (2 * n - 2) = 1 by
    rw [mul_comm ((∏ i : Fin n, α i) ^ (2 * n - 2)), hcancel, mul_one]
  have hprod_den :
      (∏ x : Fin n, ∏ j ∈ Finset.univ.filter (· < x), ((α x) ^ 2 * (α j) ^ 2)) =
        (∏ i : Fin n, α i) ^ (2 * n - 2) := by
    have hsym :
        ((∏ x : Fin n, ∏ j ∈ Finset.univ.filter (· < x), ((α x) ^ 2 * (α j) ^ 2))) =
          ∏ x : Fin n, ∏ j ∈ Finset.univ.erase x, (α x) ^ 2 := by
      simp_rw [Finset.prod_mul_distrib]
      have hswap2 :
          (∏ x : Fin n, ∏ j ∈ Finset.univ.filter (· < x), (α j) ^ 2) =
            ∏ j : Fin n, ∏ x ∈ Finset.univ.filter (j < ·), (α j) ^ 2 := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
          exact hp
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          cases h
          rfl
        · intro q hq
          refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
          exact hq
      rw [hswap2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [← Finset.prod_union]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        exact ne_iff_lt_or_gt.symm
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact lt_asymm hj1 hj2
    rw [hsym]
    have herase : ∀ x : Fin n,
        (∏ _j ∈ Finset.univ.erase x, (α x) ^ 2) = (α x) ^ (2 * n - 2) := by
      intro x
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Fintype.card_fin, ← pow_mul, show 2 * (n - 1) = 2 * n - 2 by omega]
    simp_rw [herase, Finset.prod_pow]
  have hinv_prod :
      (∏ x : Fin n, ∏ j ∈ Finset.univ.filter (· < x), ((α x) ^ 2 * (α j) ^ 2)⁻¹) =
        (∏ x : Fin n, ∏ j ∈ Finset.univ.filter (· < x), ((α x) ^ 2 * (α j) ^ 2))⁻¹ := by
    simp_rw [Finset.prod_inv_distrib]
  rw [hinv_prod, hprod_den, inv_mul_cancel₀ (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
    fun i _ ↦ hα_ne i))]

/-- Reflection invariance of `Polynomial.discDeg`: for any `f : R[X]` with `f.natDegree ≤ n`,
`discDeg n (f.reflect n) = discDeg n f`. -/
theorem discDeg_reflect {n : ℕ} {f : R[X]} (hf : f.natDegree ≤ n) :
    discDeg n (f.reflect n) = discDeg n f := by
  rcases le_or_gt n 1 with hn1 | hn2
  · interval_cases n <;> simp
  let fU := univPolyDeg n
  have hkey : discDeg n (fU.reflect n) = discDeg n fU := by
    let K := FractionRing (MvPolynomial (Fin (n + 1)) ℤ)
    have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 1)) ℤ) K) :=
      FaithfulSMul.algebraMap_injective _ K
    apply hinj
    have hmap_ref : (fU.reflect n).map (algebraMap _ K) = (fU.map (algebraMap _ K)).reflect n :=
      (reflect_map (algebraMap _ K) fU n).symm
    rw [← discDeg_map, ← discDeg_map, hmap_ref]
    set fK : K[X] := fU.map (algebraMap _ K)
    let L := fK.SplittingField
    apply (algebraMap K L).injective
    have hmap_refL : (fK.reflect n).map (algebraMap K L) = (fK.map (algebraMap K L)).reflect n :=
      (reflect_map (algebraMap K L) fK n).symm
    rw [← discDeg_map, ← discDeg_map, hmap_refL]
    set fL : L[X] := fK.map (algebraMap K L)
    have hfL_splits : fL.Splits := SplittingField.splits fK
    have hfL_deg : fL.natDegree = n := by
      rw [natDegree_map, natDegree_map_eq_of_injective hinj, natDegree_univPolyDeg]
    have hfU_c0 : fU.coeff 0 ≠ 0 := by
      dsimp [fU]
      rw [coeff_univPolyDeg, dite_eq_left (by omega)]
      exact MvPolynomial.X_ne_zero _
    have hfK_c0 : fK.coeff 0 ≠ 0 := by
      rw [coeff_map]
      exact (map_ne_zero_iff _ hinj).mpr hfU_c0
    have hfL_c0 : fL.coeff 0 ≠ 0 := by
      rw [coeff_map]
      exact (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hfK_c0
    have hfac := hfL_splits.eq_prod_roots
    have hroots_ne : ∀ r ∈ fL.roots, r ≠ 0 := by
      intro r hr h0
      subst h0
      exact hfL_c0 (coeff_zero_eq_eval_zero fL ▸ isRoot_of_mem_roots hr)
    have hcard : fL.roots.card = n := hfL_splits.natDegree_eq_card_roots.symm.trans hfL_deg
    obtain ⟨l, hl_eq⟩ := Quotient.exists_rep fL.roots
    change (l : Multiset L) = fL.roots at hl_eq
    have hlen : l.length = n := by rw [← Multiset.coe_card, hl_eq, hcard]
    let α : Fin n → L := fun i ↦ l.get (i.cast hlen.symm)
    have hl_fn : l = List.ofFn α := List.ext_get (by simp [hlen]) (fun i h1 h2 ↦ by simp [α])
    have hroots_eq : fL.roots = Finset.univ.val.map α := by
      rw [← hl_eq, hl_fn, List.ofFn_eq_map]
      have huniv_val : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) :=
        rfl
      rw [huniv_val, Multiset.map_coe]
    have hfL_prod : fL = C fL.leadingCoeff * ∏ i : Fin n, (X - C (α i)) := by
      conv_lhs => rw [hfac]
      rw [hroots_eq, Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    have hα_ne : ∀ i : Fin n, α i ≠ 0 := by
      intro i
      apply hroots_ne (α i)
      rw [hroots_eq]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, rfl⟩
    conv_lhs => rw [hfL_prod]
    conv_rhs => rw [hfL_prod]
    exact discDeg_reflect_split_field (by omega) fL.leadingCoeff α hα_ne
  let φ : MvPolynomial (Fin (n + 1)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin (n + 1) ↦ f.coeff i)
  have hmap_f : fU.map φ = f := map_eval₂Hom_univPolyDeg hf
  have h := congrArg φ hkey
  rw [← discDeg_map, ← discDeg_map, ← reflect_map, hmap_f] at h
  exact h

end Polynomial
