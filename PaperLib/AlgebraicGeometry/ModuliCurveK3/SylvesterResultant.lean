module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.LagrangeCurve
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.MatrixRank
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.VeroneseQuadric
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Binary Homogeneous Forms and Sylvester Resultant

This module defines evaluation of binary homogeneous forms and the `(2 * D) × (2 * D)` Sylvester
matrix of two binary homogeneous forms of degree `D`, and proves the exact resultant criterion for
the absence of common projective zeros.

## Main declarations

* `AlgebraicGeometry.evalBinaryForm`, `AlgebraicGeometry.evalBinaryForm_map`: evaluation of a
  degree-`D` binary homogeneous form and its ring-homomorphism compatibility.
* `AlgebraicGeometry.sylvesterMat`, `AlgebraicGeometry.sylvesterMat_map`: the `(2 * D) × (2 * D)`
  Sylvester matrix of two degree-`D` binary forms and its ring-homomorphism compatibility.
* `AlgebraicGeometry.no_common_zero_of_sylvesterMat_det_ne_zero`: over any field `K`, nonzero
  Sylvester determinant implies no common projective zero in `K² \ {(0, 0)}`.
* `AlgebraicGeometry.sylvesterMat_det_ne_zero_of_no_common_zero`: over an algebraically closed
  field `k`, no common projective zero implies nonzero Sylvester determinant.
* `AlgebraicGeometry.sylvesterMat_det_ne_zero_witness`,
  `AlgebraicGeometry.sylvesterMat_det_eq_zero_witness`: positive and negative witnesses over `ℚ`
  at degree `D = 1`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section SylvesterResultant

/-- Evaluation of a binary homogeneous form of degree `D` given by coefficients
`f : Fin (D + 1) → R`: `evalBinaryForm D f u v = ∑ j, f j * u^(D - j) * v^j`. -/
def evalBinaryForm {R : Type*} [CommSemiring R] (D : ℕ) (f : Fin (D + 1) → R) (u v : R) : R :=
  f ⬝ᵥ veroneseHom D u v

/-- Ring-homomorphism compatibility of `evalBinaryForm`. -/
theorem evalBinaryForm_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (D : ℕ) (f : Fin (D + 1) → R) (u v : R) :
    φ (evalBinaryForm D f u v) = evalBinaryForm D (fun j ↦ φ (f j)) (φ u) (φ v) := by
  simp only [evalBinaryForm, dotProduct, map_sum, map_mul, veroneseHom_map]

/-- The `(2 * D) × (2 * D)` Sylvester matrix of two degree-`D` binary forms `f, g`:
column `c < D` multiplies `f` by `u^(D - 1 - c) v^c`; column `c ≥ D` multiplies `g` by
`u^(2 * D - 1 - c) v^(c - D)`. -/
def sylvesterMat {R : Type*} [CommSemiring R] (D : ℕ) (f g : Fin (D + 1) → R) :
    Matrix (Fin (2 * D)) (Fin (2 * D)) R :=
  Matrix.of fun r c ↦
    if hc : c.val < D then
      if h : c.val ≤ r.val ∧ r.val - c.val ≤ D then f ⟨r.val - c.val, by omega⟩ else 0
    else
      if h : c.val - D ≤ r.val ∧ r.val - (c.val - D) ≤ D then
        g ⟨r.val - (c.val - D), by omega⟩
      else 0

/-- Ring-homomorphism compatibility of `sylvesterMat`. -/
theorem sylvesterMat_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (D : ℕ) (f g : Fin (D + 1) → R) :
    (sylvesterMat D f g).map φ = sylvesterMat D (fun j ↦ φ (f j)) (fun j ↦ φ (g j)) := by
  ext r c
  simp only [Matrix.map_apply, sylvesterMat, Matrix.of_apply]
  split_ifs <;> simp

/-- Helper: contracting `w r = u^(2*D - 1 - r) v^r` against one Sylvester column yields
`u^(D - 1 - c') v^c' * evalBinaryForm D h u v`. -/
private theorem sylvesterCol_dotProduct {K : Type*} [Field K] {D : ℕ} (h : Fin (D + 1) → K)
    (u v : K) (c' : ℕ) (hc' : c' < D) :
    ∑ r : Fin (2 * D), (u ^ (2 * D - 1 - r.val) * v ^ r.val) *
      (if hcond : c' ≤ r.val ∧ r.val - c' ≤ D then h ⟨r.val - c', by omega⟩ else 0) =
    u ^ (D - 1 - c') * v ^ c' * evalBinaryForm D h u v := by
  rw [evalBinaryForm, dotProduct, Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun r _ hnz ↦ ⟨r.val - c', by
      have hcond : c' ≤ r.val ∧ r.val - c' ≤ D := by
        by_contra hn
        simp only [ne_eq, mul_eq_zero, not_or] at hnz
        split_ifs at hnz
        exact hnz.2 rfl
      omega⟩) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro r₁ _ hnz₁ r₂ _ hnz₂ hEq
    have h1 : c' ≤ r₁.val := by
      by_contra hn
      simp only [ne_eq, mul_eq_zero, not_or] at hnz₁
      split_ifs at hnz₁ with h
      · exact hn h.1
      · exact hnz₁.2 rfl
    have h2 : c' ≤ r₂.val := by
      by_contra hn
      simp only [ne_eq, mul_eq_zero, not_or] at hnz₂
      split_ifs at hnz₂ with h
      · exact hn h.1
      · exact hnz₂.2 rfl
    have hval : r₁.val - c' = r₂.val - c' := congrArg Fin.val hEq
    exact Fin.ext (by omega)
  · intro j _ hnz
    let r : Fin (2 * D) := ⟨c' + j.val, by omega⟩
    have hr_cond : c' ≤ r.val ∧ r.val - c' ≤ D := by dsimp [r]; omega
    refine ⟨r, Finset.mem_univ r, ?_, ?_⟩
    · intro h0
      have hjD : j.val ≤ D := Nat.le_of_lt_succ j.isLt
      have h0' : u ^ (2 * D - 1 - (c' + j.val)) * v ^ (c' + j.val) * h j = 0 := by
        simpa [r, hr_cond, hjD] using h0
      apply hnz
      have he1 : 2 * D - 1 - (c' + j.val) = (D - 1 - c') + (D - j.val) := by omega
      rw [he1, pow_add, pow_add] at h0'
      have hmul : u ^ (D - 1 - c') * v ^ c' * (h j * veroneseHom D u v j) =
          u ^ (D - 1 - c') * u ^ (D - j.val) * (v ^ c' * v ^ j.val) * h j := by
        simp [veroneseHom_apply]; ring
      rw [hmul, h0']
    · ext; dsimp [r]; omega
  · intro r _ hnz
    have hr_cond : c' ≤ r.val ∧ r.val - c' ≤ D := by
      by_contra hn
      simp only [ne_eq, mul_eq_zero, not_or] at hnz
      split_ifs at hnz
      exact hnz.2 rfl
    split_ifs
    have hu : u ^ (2 * D - 1 - r.val) = u ^ (D - 1 - c') * u ^ (D - (r.val - c')) := by
      rw [← pow_add, show (D - 1 - c') + (D - (r.val - c')) = 2 * D - 1 - r.val by omega]
    have hv : v ^ r.val = v ^ c' * v ^ (r.val - c') := by
      rw [← pow_add, show c' + (r.val - c') = r.val by omega]
    simp only [veroneseHom_apply]
    linear_combination (h ⟨r.val - c', by omega⟩) *
      (v ^ r.val * hu + u ^ (D - 1 - c') * u ^ (D - (r.val - c')) * hv)

/-- If the Sylvester determinant of two degree-`D` binary forms (`D ≥ 1`) is nonzero over any
field `K`, they have no common nonzero zero in `K²`. -/
theorem no_common_zero_of_sylvesterMat_det_ne_zero {K : Type*} [Field K] {D : ℕ} (hD : 1 ≤ D)
    (f g : Fin (D + 1) → K) (hdet : (sylvesterMat D f g).det ≠ 0) :
    ∀ u v : K, (u ≠ 0 ∨ v ≠ 0) →
      evalBinaryForm D f u v = 0 → evalBinaryForm D g u v = 0 → False := by
  intro u v huv hf hg
  let w : Fin (2 * D) → K := fun r ↦ u ^ (2 * D - 1 - r.val) * v ^ r.val
  have hw_ne : w ≠ 0 := by
    intro hw0
    rcases huv with hu | hv
    · have h0 := congrFun hw0 ⟨0, by omega⟩
      simp [w, hu] at h0
    · have hlast := congrFun hw0 ⟨2 * D - 1, by omega⟩
      simp [w, hv] at hlast
  have hvm : Matrix.vecMul w (sylvesterMat D f g) = 0 := by
    ext c
    simp only [Matrix.vecMul, dotProduct, sylvesterMat, Matrix.of_apply, Pi.zero_apply]
    by_cases hc : c.val < D
    · simp only [hc, ↓reduceDIte]
      rw [sylvesterCol_dotProduct f u v c.val hc, hf, mul_zero]
    · simp only [hc, ↓reduceDIte]
      rw [sylvesterCol_dotProduct g u v (c.val - D) (by omega), hg, mul_zero]
  have hdet' : (sylvesterMat D f g).transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have h0 : (sylvesterMat D f g).transpose.mulVec w = 0 := by rwa [Matrix.mulVec_transpose]
  exact hw_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet' h0)

/-- Helper: coefficient of a polynomial `∑ i : Fin n, C (a i) * X ^ i`. -/
private theorem coeff_finSum_C_mul_X_pow {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (j : ℕ) :
    (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val).coeff j =
      if h : j < n then a ⟨j, h⟩ else 0 := by
  change (Polynomial.lcoeff R j) (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val) = _
  rw [map_sum]
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp [Polynomial.coeff_X_pow]
    · intro i _ hi
      have hne : j ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
      simp [Polynomial.coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j ≠ i.val := by omega
    simp [Polynomial.coeff_X_pow, hne]

/-- Helper: `coeff r` of `(∑ c : Fin D, C (a c) * X^c) * (∑ j : Fin (D + 1), C (h j) * X^j)`. -/
private theorem coeff_mul_sylvesterBlock {R : Type*} [CommSemiring R] {D : ℕ}
    (a : Fin D → R) (h : Fin (D + 1) → R) (r : ℕ) :
    ((∑ c : Fin D, Polynomial.C (a c) * Polynomial.X ^ c.val) *
      (∑ j : Fin (D + 1), Polynomial.C (h j) * Polynomial.X ^ j.val)).coeff r =
    ∑ c : Fin D, (if hc : c.val ≤ r ∧ r - c.val ≤ D then h ⟨r - c.val, by omega⟩ else 0) * a c := by
  classical
  rw [Polynomial.coeff_mul]
  trans ∑ c : Fin D,
      (if hc : c.val ≤ r then
        (∑ c : Fin D, Polynomial.C (a c) * Polynomial.X ^ c.val).coeff c.val *
        (∑ j : Fin (D + 1), Polynomial.C (h j) * Polynomial.X ^ j.val).coeff (r - c.val)
      else 0)
  · refine Finset.sum_bij_ne_zero (fun ab _ hnz ↦ ⟨ab.1, by
        by_contra hlt
        rw [coeff_finSum_C_mul_X_pow] at hnz
        simp only [hlt, ↓reduceDIte, zero_mul] at hnz
        exact hnz rfl⟩) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro ⟨a₁, b₁⟩ h1 _ ⟨a₂, b₂⟩ h2 _ hEq
      have ha : a₁ = a₂ := congrArg Fin.val hEq
      have hb1 := Finset.mem_antidiagonal.mp h1
      have hb2 := Finset.mem_antidiagonal.mp h2
      ext <;> dsimp <;> omega
    · intro c _ hnz
      have hcr : c.val ≤ r := by
        by_contra h
        simp only [h, ↓reduceDIte] at hnz
        exact hnz rfl
      refine ⟨(c.val, r - c.val), Finset.mem_antidiagonal.mpr (by omega), ?_, ?_⟩
      · simpa [hcr] using hnz
      · ext; rfl
    · intro ⟨x, y⟩ hab _
      have hab' := Finset.mem_antidiagonal.mp hab
      have hxr : x ≤ r := by omega
      have hsub : r - x = y := by omega
      simp [hxr, hsub]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [coeff_finSum_C_mul_X_pow, coeff_finSum_C_mul_X_pow]
    simp only [c.isLt, ↓reduceDIte]
    by_cases h1 : c.val ≤ r
    · by_cases h2 : r - c.val ≤ D
      · have h3 : r - c.val < D + 1 := by omega
        simp [h1, h2, h3, mul_comm]
      · have h3 : ¬ r - c.val < D + 1 := by omega
        simp [h1, h2, h3]
    · simp [h1]

/-- Over an algebraically closed field `k`, two degree-`D` binary forms (`D ≥ 1`) with no common
nonzero zero in `k²` have nonzero Sylvester determinant. -/
theorem sylvesterMat_det_ne_zero_of_no_common_zero {k : Type*} [Field k] [IsAlgClosed k]
    {D : ℕ} (hD : 1 ≤ D) (f g : Fin (D + 1) → k)
    (hno : ∀ u v : k, (u ≠ 0 ∨ v ≠ 0) →
      evalBinaryForm D f u v = 0 → evalBinaryForm D g u v = 0 → False) :
    (sylvesterMat D f g).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨z, hz_ne, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let a : Fin D → k := fun c ↦ z ⟨c.val, by omega⟩
  let b : Fin D → k := fun c ↦ z ⟨D + c.val, by omega⟩
  let F : k[X] := ∑ j : Fin (D + 1), Polynomial.C (f j) * Polynomial.X ^ j.val
  let G : k[X] := ∑ j : Fin (D + 1), Polynomial.C (g j) * Polynomial.X ^ j.val
  let A : k[X] := ∑ c : Fin D, Polynomial.C (a c) * Polynomial.X ^ c.val
  let B : k[X] := ∑ c : Fin D, Polynomial.C (b c) * Polynomial.X ^ c.val
  have hdegF_le : F.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_mul_le).trans (by simp; omega)
  have hdegG_le : G.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_mul_le).trans (by simp; omega)
  have hdegA_le : A.natDegree ≤ D - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ ↦
      (Polynomial.natDegree_mul_le).trans (by simp; omega)
  have hdegB_le : B.natDegree ≤ D - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ ↦
      (Polynomial.natDegree_mul_le).trans (by simp; omega)
  have hAFBG : A * F + B * G = 0 := by
    ext r
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    by_cases hr : r < 2 * D
    · have hzr := congrFun hz ⟨r, hr⟩
      simp only [Matrix.mulVec, dotProduct, sylvesterMat, Matrix.of_apply, Pi.zero_apply] at hzr
      rw [coeff_mul_sylvesterBlock a f r, coeff_mul_sylvesterBlock b g r]
      refine Eq.trans ?_ hzr
      have heq : 2 * D = D + D := two_mul D
      symm
      rw [← (finCongr heq.symm).sum_comp, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hidx : Fin.cast heq.symm (Fin.castAdd D c) = ⟨c.val, by omega⟩ := by ext; simp
        simp [a, c.isLt, hidx]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hidx : Fin.cast heq.symm (c.addNat D) = ⟨D + c.val, by omega⟩ := by
          ext; simp [add_comm]
        simp [b, hidx]
    · have hAF : (A * F).natDegree ≤ A.natDegree + F.natDegree := Polynomial.natDegree_mul_le
      have hBG : (B * G).natDegree ≤ B.natDegree + G.natDegree := Polynomial.natDegree_mul_le
      have hlt1 : (A * F).natDegree < r := by omega
      have hlt2 : (B * G).natDegree < r := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt2, add_zero]
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hA0, hB0⟩ := hboth
    apply hz_ne
    ext c
    by_cases hc : c.val < D
    · have h := congrArg (fun p : k[X] ↦ p.coeff c.val) hA0
      rw [coeff_finSum_C_mul_X_pow, Polynomial.coeff_zero] at h
      simpa [hc, a] using h
    · have hc' : c.val - D < D := by omega
      have h := congrArg (fun p : k[X] ↦ p.coeff (c.val - D)) hB0
      rw [coeff_finSum_C_mul_X_pow, Polynomial.coeff_zero] at h
      have heq : D + (c.val - D) = c.val := by omega
      simpa [hc', b, heq] using h
  have hcop : IsCoprime F G := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnu
    have hdeg_pos : 0 < (EuclideanDomain.gcd F G).natDegree := by
      have hg0 : EuclideanDomain.gcd F G ≠ 0 := by
        intro hg0
        have hF0 : F = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
        have hG0 : G = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp hg0).2
        have hevF : evalBinaryForm D f 1 0 = F.eval 0 := by
          change _ = Polynomial.evalRingHom 0 F
          dsimp only [F]; rw [map_sum]; simp [evalBinaryForm, dotProduct, veroneseHom_apply]
        have hevG : evalBinaryForm D g 1 0 = G.eval 0 := by
          change _ = Polynomial.evalRingHom 0 G
          dsimp only [G]; rw [map_sum]; simp [evalBinaryForm, dotProduct, veroneseHom_apply]
        exact hno 1 0 (Or.inl one_ne_zero) (by rw [hevF, hF0, Polynomial.eval_zero])
          (by rw [hevG, hG0, Polynomial.eval_zero])
      by_contra hle0
      have h0 : (EuclideanDomain.gcd F G).natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hnu hg0
      have hc0 : (EuclideanDomain.gcd F G).coeff 0 ≠ 0 := fun h ↦ hg0 (by simp [h])
      exact hnu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd F G) (by
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hdeg_pos)]
      exact_mod_cast (ne_of_gt hdeg_pos))
    have htF : F.eval t = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left F G
      rw [hq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp ht, zero_mul]
    have htG : G.eval t = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right F G
      rw [hq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp ht, zero_mul]
    have hevF : evalBinaryForm D f 1 t = F.eval t := by
      change _ = Polynomial.evalRingHom t F
      dsimp only [F]; rw [map_sum]; simp [evalBinaryForm, dotProduct, veroneseHom_apply]
    have hevG : evalBinaryForm D g 1 t = G.eval t := by
      change _ = Polynomial.evalRingHom t G
      dsimp only [G]; rw [map_sum]; simp [evalBinaryForm, dotProduct, veroneseHom_apply]
    exact hno 1 t (Or.inl one_ne_zero) (by rw [hevF, htF]) (by rw [hevG, htG])
  have htop : f (Fin.last D) ≠ 0 ∨ g (Fin.last D) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hev0 : ∀ h : Fin (D + 1) → k, evalBinaryForm D h 0 1 = h (Fin.last D) := by
      intro h
      simp only [evalBinaryForm, dotProduct, veroneseHom_apply]
      rw [Finset.sum_eq_single (Fin.last D)]
      · simp
      · intro j _ hj
        have hlt : D - j.val ≠ 0 := by
          have := j.isLt
          have hne : j.val ≠ D := fun hEq ↦ hj (Fin.ext hEq)
          omega
        simp [zero_pow hlt]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    exact hno 0 1 (Or.inr one_ne_zero) (by rw [hev0, hboth.1]) (by rw [hev0, hboth.2])
  have hF_dvd_B : F ∣ B :=
    hcop.dvd_of_dvd_mul_right ⟨-A, by linear_combination hAFBG⟩
  have hG_dvd_A : G ∣ A :=
    hcop.symm.dvd_of_dvd_mul_right ⟨-B, by linear_combination hAFBG⟩
  rcases htop with hfD | hgD
  · have hdegF : F.natDegree = D := by
      have hge : D ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero (by
        rw [coeff_finSum_C_mul_X_pow]
        simpa [Nat.lt_succ_self D, Fin.last] using hfD)
      omega
    have hB0 : B = 0 := by
      by_contra hBne
      have := Polynomial.natDegree_le_of_dvd hF_dvd_B hBne
      omega
    have hFne : F ≠ 0 := fun h0 ↦ by simp [h0] at hdegF; omega
    have hA0 : A = 0 := by
      rw [hB0, zero_mul, add_zero] at hAFBG
      exact (mul_eq_zero.mp hAFBG).resolve_right hFne
    rcases hAB_ne with h | h <;> exact h (by assumption)
  · have hdegG : G.natDegree = D := by
      have hge : D ≤ G.natDegree := Polynomial.le_natDegree_of_ne_zero (by
        rw [coeff_finSum_C_mul_X_pow]
        simpa [Nat.lt_succ_self D, Fin.last] using hgD)
      omega
    have hA0 : A = 0 := by
      by_contra hAne
      have := Polynomial.natDegree_le_of_dvd hG_dvd_A hAne
      omega
    have hGne : G ≠ 0 := fun h0 ↦ by simp [h0] at hdegG; omega
    have hB0 : B = 0 := by
      rw [hA0, zero_mul, zero_add] at hAFBG
      exact (mul_eq_zero.mp hAFBG).resolve_right hGne
    rcases hAB_ne with h | h <;> exact h (by assumption)

/-- Positive witness at `D = 1` over `ℚ`: the coordinate forms `u` (`![1, 0]`) and `v`
(`![0, 1]`) have nonzero Sylvester determinant and no common nonzero zero in `ℚ²`. -/
theorem sylvesterMat_det_ne_zero_witness :
    let f : Fin 2 → ℚ := ![1, 0]
    let g : Fin 2 → ℚ := ![0, 1]
    (sylvesterMat 1 f g).det ≠ 0 ∧
      ∀ u v : ℚ, (u ≠ 0 ∨ v ≠ 0) →
        evalBinaryForm 1 f u v = 0 → evalBinaryForm 1 g u v = 0 → False := by
  intro f g
  have hmat : sylvesterMat 1 f g = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sylvesterMat, f, g]
  have hdet : (sylvesterMat 1 f g).det ≠ 0 := by
    rw [hmat, Matrix.det_one]
    exact one_ne_zero
  exact ⟨hdet, no_common_zero_of_sylvesterMat_det_ne_zero le_rfl f g hdet⟩

/-- Negative witness at `D = 1` over `ℚ`: the identical linear forms `u` (`![1, 0]`) have
vanishing Sylvester determinant and share the nonzero zero `(0, 1)` in `ℚ²`. -/
theorem sylvesterMat_det_eq_zero_witness :
    let f : Fin 2 → ℚ := ![1, 0]
    (sylvesterMat 1 f f).det = 0 ∧
      ∃ u v : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ evalBinaryForm 1 f u v = 0 := by
  intro f
  refine ⟨?_, 0, 1, Or.inr one_ne_zero, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [sylvesterMat, f]
  · simp [evalBinaryForm, dotProduct, veroneseHom_apply, Fin.sum_univ_two, f]

end SylvesterResultant

end AlgebraicGeometry
