module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Binomial

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symmetric Jordan Blocks and Nilpotent Matrix Square Roots

Foundational infrastructure for complex symmetric Jordan normal forms:
1. The standard isotropic-pair complex Jordan basis `Matrix.symmJordanBasis` of `Fin p → ℂ`,
   satisfying `wᵣ ⬝ᵥ wₛ = δ_{s, r.rev}` (`Matrix.symmJordanBasis_dotProduct`), and its column
   matrix `Matrix.symmJordanBasisMatrix`.
2. The standard complex symmetric nilpotent Jordan block `Matrix.symmJordanBlock p`, satisfying
   `Aᵀ = A`, `A *ᵥ w₀ = 0`, `A *ᵥ wᵣ = w_{r-1}`, `A ^ p = 0`, and `A ^ (p - 1) ≠ 0` for `p ≥ 2`.
3. The truncated binomial square root `Matrix.nilpotentSqrt` and `Matrix.symmJordanSqrt`,
   preserving symmetry, commutativity, and invertibility (`Matrix.nilpotentSqrt_sq`,
   `Matrix.eq_nilpotentSqrt_of_sq_eq`).

## Main declarations

- `Matrix.symmJordanBasis`, `Matrix.symmJordanBasis_dotProduct`, `Matrix.symmJordanBasisMatrix`,
  `Matrix.isUnit_symmJordanBasisMatrix`, `Matrix.isUnit_det_symmJordanBasisMatrix`.
- `Matrix.symmJordanBlock`, `Matrix.symmJordanBlock_def`, `Matrix.isSymm_symmJordanBlock`,
  `Matrix.symmJordanBlock_two_eq`, `Matrix.symmJordanBlock_three_eq`,
  `Matrix.symmJordanBlock_mulVec_eq`, `Matrix.symmJordanBlock_pow_self`,
  `Matrix.symmJordanBlock_pow_pred_ne_zero`.
- `Matrix.nilpotentSqrt`, `Matrix.nilpotentSqrt_sq`, `Matrix.nilpotentSqrt_isSymm`,
  `Matrix.commute_nilpotentSqrt`, `Matrix.isUnit_det_nilpotentSqrt`,
  `Matrix.eq_of_sq_eq_of_commute_of_isUnit_add`, `Matrix.eq_nilpotentSqrt_of_sq_eq`,
  `Matrix.symmJordanSqrt`, `Matrix.symmJordanSqrt_def`, `Matrix.symmJordanSqrt_sq`.
-/

@[expose] public section

namespace Matrix

open Finset

/-! ### Part 1: Isotropic Jordan Basis -/

section SymmJordanBasis

/-- Standard isotropic-pair complex Jordan basis `w₀, ..., w_{p-1}` of `Fin p → ℂ`.
For `j < p / 2`, `wⱼ = (e_{2j} - i e_{2j+1}) / √2` and `w_{p-1-j} = (e_{2j} + i e_{2j+1}) / √2`;
when `p` is odd, the middle vector is `e_{p-1}`. -/
noncomputable def symmJordanBasis (p : ℕ) (r : Fin p) : Fin p → ℂ :=
  if (r : ℕ) < p / 2 then
    fun k : Fin p ↦
      if (k : ℕ) = 2 * (r : ℕ) then (Complex.ofReal (Real.sqrt 2))⁻¹
      else if (k : ℕ) = 2 * (r : ℕ) + 1 then -Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹
      else 0
  else if (r.rev : ℕ) < p / 2 then
    fun k : Fin p ↦
      if (k : ℕ) = 2 * (r.rev : ℕ) then (Complex.ofReal (Real.sqrt 2))⁻¹
      else if (k : ℕ) = 2 * (r.rev : ℕ) + 1 then Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹
      else 0
  else
    fun k : Fin p ↦ if (k : ℕ) = p - 1 then 1 else 0

theorem symmJordanBasis_def (p : ℕ) (r : Fin p) :
    symmJordanBasis p r =
      if (r : ℕ) < p / 2 then
        fun k : Fin p ↦
          if (k : ℕ) = 2 * (r : ℕ) then (Complex.ofReal (Real.sqrt 2))⁻¹
          else if (k : ℕ) = 2 * (r : ℕ) + 1 then -Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹
          else 0
      else if (r.rev : ℕ) < p / 2 then
        fun k : Fin p ↦
          if (k : ℕ) = 2 * (r.rev : ℕ) then (Complex.ofReal (Real.sqrt 2))⁻¹
          else if (k : ℕ) = 2 * (r.rev : ℕ) + 1 then Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹
          else 0
      else
        fun k : Fin p ↦ if (k : ℕ) = p - 1 then 1 else 0 :=
  rfl

@[simp]
theorem symmJordanBasis_one (r k : Fin 1) : symmJordanBasis 1 r k = 1 := by
  fin_cases r; fin_cases k
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_two_zero_zero :
    symmJordanBasis 2 0 0 = (Complex.ofReal (Real.sqrt 2))⁻¹ := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_two_zero_one :
    symmJordanBasis 2 0 1 = -Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹ := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_two_one_zero :
    symmJordanBasis 2 1 0 = (Complex.ofReal (Real.sqrt 2))⁻¹ := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_two_one_one :
    symmJordanBasis 2 1 1 = Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹ := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_zero_zero :
    symmJordanBasis 3 0 0 = (Complex.ofReal (Real.sqrt 2))⁻¹ := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_zero_one :
    symmJordanBasis 3 0 1 = -Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹ := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_zero_two : symmJordanBasis 3 0 2 = 0 := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_one_zero : symmJordanBasis 3 1 0 = 0 := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_one_one : symmJordanBasis 3 1 1 = 0 := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_one_two : symmJordanBasis 3 1 2 = 1 := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_two_zero :
    symmJordanBasis 3 2 0 = (Complex.ofReal (Real.sqrt 2))⁻¹ := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_two_one :
    symmJordanBasis 3 2 1 = Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹ := by
  simp [symmJordanBasis]

@[simp]
theorem symmJordanBasis_three_two_two : symmJordanBasis 3 2 2 = 0 := by
  simp [symmJordanBasis]

private noncomputable def isoPairVec (p j : ℕ) (σ : ℂ) : Fin p → ℂ :=
  fun k ↦
    if (k : ℕ) = 2 * j then (Complex.ofReal (Real.sqrt 2))⁻¹
    else if (k : ℕ) = 2 * j + 1 then σ * (Complex.ofReal (Real.sqrt 2))⁻¹
    else 0

private lemma isoPairVec_dotProduct_left (p j : ℕ) (hj : 2 * j + 1 < p) (σ : ℂ)
    (v : Fin p → ℂ) :
    isoPairVec p j σ ⬝ᵥ v =
      (Complex.ofReal (Real.sqrt 2))⁻¹ * v ⟨2 * j, by omega⟩ +
        (σ * (Complex.ofReal (Real.sqrt 2))⁻¹) * v ⟨2 * j + 1, hj⟩ := by
  let a : Fin p := ⟨2 * j, by omega⟩
  let b : Fin p := ⟨2 * j + 1, hj⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hzero : ∀ k ∈ univ.erase a, k ≠ b → isoPairVec p j σ k * v k = 0 := by
    intro k hk hkb
    have hka : k ≠ a := (mem_erase.mp hk).1
    have h1 : (k : ℕ) ≠ 2 * j := fun h ↦ hka (Fin.ext h)
    have h2 : (k : ℕ) ≠ 2 * j + 1 := fun h ↦ hkb (Fin.ext h)
    simp [isoPairVec, h1, h2]
  calc
    isoPairVec p j σ ⬝ᵥ v
        = ∑ k ∈ univ, isoPairVec p j σ k * v k := rfl
    _ = isoPairVec p j σ a * v a + ∑ k ∈ univ.erase a, isoPairVec p j σ k * v k :=
        (add_sum_erase univ (fun k ↦ isoPairVec p j σ k * v k) (mem_univ a)).symm
    _ = isoPairVec p j σ a * v a + isoPairVec p j σ b * v b := by
        congr 1
        exact sum_eq_single b (fun k hk hkb ↦ hzero k hk hkb)
          (fun hb ↦ absurd (mem_erase.mpr ⟨hab.symm, mem_univ b⟩) hb)
    _ = _ := by simp [isoPairVec, a, b]

private lemma inv_ofReal_sqrt_two_mul_self :
    (Complex.ofReal (Real.sqrt 2))⁻¹ * (Complex.ofReal (Real.sqrt 2))⁻¹ = (2 : ℂ)⁻¹ := by
  have hsq : (Complex.ofReal (Real.sqrt 2)) * (Complex.ofReal (Real.sqrt 2)) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_num
  rw [← mul_inv, hsq]

private lemma isoPairVec_dotProduct_isoPairVec (p j₁ j₂ : ℕ) (h1 : 2 * j₁ + 1 < p)
    (h2 : 2 * j₂ + 1 < p) (σ₁ σ₂ : ℂ) :
    isoPairVec p j₁ σ₁ ⬝ᵥ isoPairVec p j₂ σ₂ =
      if j₁ = j₂ then (1 + σ₁ * σ₂) * (2 : ℂ)⁻¹ else 0 := by
  rw [isoPairVec_dotProduct_left p j₁ h1 σ₁]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [isoPairVec, ↓reduceIte, show 2 * j₁ + 1 ≠ 2 * j₁ by omega]
    calc
      (Complex.ofReal (Real.sqrt 2))⁻¹ * (Complex.ofReal (Real.sqrt 2))⁻¹ +
          σ₁ * (Complex.ofReal (Real.sqrt 2))⁻¹ * (σ₂ * (Complex.ofReal (Real.sqrt 2))⁻¹)
          = (1 + σ₁ * σ₂) *
              ((Complex.ofReal (Real.sqrt 2))⁻¹ * (Complex.ofReal (Real.sqrt 2))⁻¹) := by ring
      _ = (1 + σ₁ * σ₂) * (2 : ℂ)⁻¹ := by rw [inv_ofReal_sqrt_two_mul_self]
  · simp [isoPairVec, hj, show 2 * j₁ ≠ 2 * j₂ + 1 by omega,
      show 2 * j₁ + 1 ≠ 2 * j₂ by omega]

private lemma isoPairVec_dotProduct_last (p j : ℕ) (hj : 2 * j + 1 < p - 1) (σ : ℂ) :
    isoPairVec p j σ ⬝ᵥ (fun k : Fin p ↦ if (k : ℕ) = p - 1 then 1 else 0) = 0 := by
  rw [isoPairVec_dotProduct_left p j (by omega) σ]
  simp [show 2 * j ≠ p - 1 by omega, show 2 * j + 1 ≠ p - 1 by omega]

private lemma symmJordanBasis_eq_isoPairVec_of_lt {p : ℕ} {r : Fin p} (hr : (r : ℕ) < p / 2) :
    symmJordanBasis p r = isoPairVec p r (-Complex.I) := by
  ext k
  simp only [symmJordanBasis, hr, ↓reduceIte]
  rfl

private lemma symmJordanBasis_eq_isoPairVec_of_rev_lt {p : ℕ} {r : Fin p}
    (hr : ¬ (r : ℕ) < p / 2) (hrv : (r.rev : ℕ) < p / 2) :
    symmJordanBasis p r = isoPairVec p r.rev Complex.I := by
  ext k
  simp only [symmJordanBasis, hr, ↓reduceIte, hrv]
  rfl

private lemma symmJordanBasis_eq_last_of_mid {p : ℕ} {r : Fin p}
    (hr : ¬ (r : ℕ) < p / 2) (hrv : ¬ (r.rev : ℕ) < p / 2) :
    symmJordanBasis p r = fun k : Fin p ↦ if (k : ℕ) = p - 1 then (1 : ℂ) else 0 := by
  ext k
  simp only [symmJordanBasis, hr, ↓reduceIte, hrv]

private lemma mid_eq_odd {p : ℕ} {r : Fin p} (hr : ¬ (r : ℕ) < p / 2)
    (hrv : ¬ (r.rev : ℕ) < p / 2) : p % 2 = 1 ∧ (r : ℕ) = p / 2 ∧ (r.rev : ℕ) = p / 2 := by
  have hval := Fin.val_rev r
  have hlt := r.isLt
  omega

private lemma isoPairVec_dotProduct_symmJordanBasis (p j : ℕ) (hj : j < p / 2)
    (σ : ℂ) (hσ : σ = Complex.I ∨ σ = -Complex.I) (s : Fin p) :
    isoPairVec p j σ ⬝ᵥ symmJordanBasis p s =
      if σ = -Complex.I then (if (s.rev : ℕ) = j then 1 else 0)
      else (if (s : ℕ) = j then 1 else 0) := by
  have hslt := s.isLt
  have hsv := Fin.val_rev s
  have hzero_I : (1 + Complex.I * Complex.I) * (2 : ℂ)⁻¹ = 0 := by
    rw [Complex.I_mul_I]; norm_num
  have hzero_negI : (1 + (-Complex.I) * (-Complex.I)) * (2 : ℂ)⁻¹ = 0 := by
    rw [neg_mul_neg, Complex.I_mul_I]; norm_num
  have hone_opp : (1 + Complex.I * (-Complex.I)) * (2 : ℂ)⁻¹ = 1 := by
    rw [mul_neg, Complex.I_mul_I]; norm_num
  have hone_opp' : (1 + (-Complex.I) * Complex.I) * (2 : ℂ)⁻¹ = 1 := by
    rw [neg_mul, Complex.I_mul_I]; norm_num
  have hI_ne : Complex.I ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; simp only [Complex.I_im, Complex.neg_im] at this
    linarith
  by_cases hs1 : (s : ℕ) < p / 2
  · rw [symmJordanBasis_eq_isoPairVec_of_lt hs1,
      isoPairVec_dotProduct_isoPairVec p j s (by omega) (by omega)]
    rcases hσ with rfl | rfl
    · simp only [hI_ne, ↓reduceIte, hone_opp, eq_comm]
    · have hne : (s.rev : ℕ) ≠ j := by omega
      simp only [↓reduceIte, hzero_negI, ite_self, hne]
  · by_cases hs2 : (s.rev : ℕ) < p / 2
    · rw [symmJordanBasis_eq_isoPairVec_of_rev_lt hs1 hs2,
        isoPairVec_dotProduct_isoPairVec p j s.rev (by omega) (by omega)]
      rcases hσ with rfl | rfl
      · have hne : (s : ℕ) ≠ j := by omega
        simp only [hI_ne, ↓reduceIte, hzero_I, ite_self, hne]
      · simp only [↓reduceIte, hone_opp', eq_comm]
    · obtain ⟨_, _, _⟩ := mid_eq_odd hs1 hs2
      rw [symmJordanBasis_eq_last_of_mid hs1 hs2, isoPairVec_dotProduct_last p j (by omega)]
      by_cases hσ' : σ = -Complex.I
      · simp only [hσ', ↓reduceIte, show (s.rev : ℕ) ≠ j by omega]
      · simp only [hσ', ↓reduceIte, show (s : ℕ) ≠ j by omega]

@[simp]
theorem symmJordanBasis_dotProduct (p : ℕ) (r s : Fin p) :
    symmJordanBasis p r ⬝ᵥ symmJordanBasis p s = if s = r.rev then 1 else 0 := by
  have hrlt := r.isLt
  have hslt := s.isLt
  have hrv := Fin.val_rev r
  have hsv := Fin.val_rev s
  have hI_ne : Complex.I ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; simp only [Complex.I_im, Complex.neg_im] at this
    linarith
  by_cases hr1 : (r : ℕ) < p / 2
  · rw [symmJordanBasis_eq_isoPairVec_of_lt hr1,
      isoPairVec_dotProduct_symmJordanBasis p r hr1 (-Complex.I) (Or.inr rfl) s]
    simp only [↓reduceIte]
    refine if_congr ?_ rfl rfl
    rw [← Fin.ext_iff, Fin.rev_eq_iff, eq_comm]
  · by_cases hr2 : (r.rev : ℕ) < p / 2
    · rw [symmJordanBasis_eq_isoPairVec_of_rev_lt hr1 hr2,
        isoPairVec_dotProduct_symmJordanBasis p r.rev hr2 Complex.I (Or.inl rfl) s]
      simp only [hI_ne, ↓reduceIte]
      refine if_congr ?_ rfl rfl
      rw [← Fin.ext_iff, eq_comm]
    · obtain ⟨_, _, _⟩ := mid_eq_odd hr1 hr2
      by_cases hs1 : (s : ℕ) < p / 2
      · rw [dotProduct_comm, symmJordanBasis_eq_isoPairVec_of_lt hs1,
          isoPairVec_dotProduct_symmJordanBasis p s hs1 (-Complex.I) (Or.inr rfl) r]
        have hne1 : (r.rev : ℕ) ≠ (s : ℕ) := by omega
        have hne2 : s ≠ r.rev := by intro h; rw [Fin.ext_iff] at h; omega
        simp only [↓reduceIte, hne1, hne2]
      · by_cases hs2 : (s.rev : ℕ) < p / 2
        · rw [dotProduct_comm, symmJordanBasis_eq_isoPairVec_of_rev_lt hs1 hs2,
            isoPairVec_dotProduct_symmJordanBasis p s.rev hs2 Complex.I (Or.inl rfl) r]
          have hne1 : (r : ℕ) ≠ (s.rev : ℕ) := by omega
          have hne2 : s ≠ r.rev := by intro h; rw [Fin.ext_iff] at h; omega
          simp only [hI_ne, ↓reduceIte, hne1, hne2]
        · obtain ⟨_, _, _⟩ := mid_eq_odd hs1 hs2
          have heq : s = r.rev := Fin.ext (by omega)
          rw [symmJordanBasis_eq_last_of_mid hr1 hr2, symmJordanBasis_eq_last_of_mid hs1 hs2]
          simp only [heq, ↓reduceIte]
          let lastIdx : Fin p := ⟨p - 1, by omega⟩
          change (∑ k : Fin p,
              (if (k : ℕ) = p - 1 then (1 : ℂ) else 0) *
                (if (k : ℕ) = p - 1 then (1 : ℂ) else 0)) = 1
          rw [Fintype.sum_eq_single lastIdx]
          · simp [lastIdx]
          · intro k hk
            have hne : (k : ℕ) ≠ p - 1 := fun h ↦ hk (Fin.ext h)
            simp [hne]

theorem symmJordanBasis_ne_zero (p : ℕ) (r : Fin p) : symmJordanBasis p r ≠ 0 := by
  intro h
  have h1 := congrArg (· ⬝ᵥ symmJordanBasis p r.rev) h
  simp at h1

theorem linearIndependent_symmJordanBasis (p : ℕ) :
    LinearIndependent ℂ (symmJordanBasis p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have hdot := congrArg (symmJordanBasis p r.rev ⬝ᵥ ·) hc
  simp only [dotProduct_sum, dotProduct_smul, symmJordanBasis_dotProduct,
    dotProduct_zero, smul_eq_mul, Fin.rev_rev, mul_ite, mul_one, mul_zero] at hdot
  simpa using hdot

/-- Matrix whose columns are the vectors `symmJordanBasis p r`. -/
noncomputable def symmJordanBasisMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i r ↦ symmJordanBasis p r i

@[simp]
theorem symmJordanBasisMatrix_apply (p : ℕ) (i r : Fin p) :
    symmJordanBasisMatrix p i r = symmJordanBasis p r i :=
  rfl

theorem col_symmJordanBasisMatrix (p : ℕ) (r : Fin p) :
    (symmJordanBasisMatrix p).col r = symmJordanBasis p r :=
  rfl

@[simp]
theorem transpose_mul_symmJordanBasisMatrix (p : ℕ) :
    (symmJordanBasisMatrix p)ᵀ * symmJordanBasisMatrix p =
      Matrix.of (fun r s : Fin p ↦ if s = r.rev then 1 else 0) := by
  ext r s
  change symmJordanBasis p r ⬝ᵥ symmJordanBasis p s = _
  simp

theorem isUnit_symmJordanBasisMatrix (p : ℕ) : IsUnit (symmJordanBasisMatrix p) := by
  let W := symmJordanBasisMatrix p
  let J : Matrix (Fin p) (Fin p) ℂ := Matrix.of (fun r s : Fin p ↦ if s = r.rev then 1 else 0)
  have hWJ : Wᵀ * W = J := transpose_mul_symmJordanBasisMatrix p
  have hJJ : J * J = 1 := by
    ext r s
    simp only [J, Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single r.rev]
    · simp [eq_comm]
    · intro k _ hk
      simp [hk]
    · intro hr
      exact absurd (Finset.mem_univ r.rev) hr
  have hleft : (J * Wᵀ) * W = 1 := by rw [Matrix.mul_assoc, hWJ, hJJ]
  exact ⟨⟨W, J * Wᵀ, mul_eq_one_comm.mp hleft, hleft⟩, rfl⟩

theorem isUnit_det_symmJordanBasisMatrix (p : ℕ) : IsUnit (symmJordanBasisMatrix p).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_symmJordanBasisMatrix p)

end SymmJordanBasis

/-! ### Part 2: Symmetric Nilpotent Jordan Block -/

section SymmJordanBlock

/-- Standard complex symmetric nilpotent Jordan block of size `p`:
`∑ r : Fin (p - 1), wᵣ w_{p-1-(r+1)}ᵀ` for `p ≥ 1`, and `0` for `p = 0`. -/
noncomputable def symmJordanBlock : (p : ℕ) → Matrix (Fin p) (Fin p) ℂ
  | 0 => 0
  | p + 1 =>
    ∑ r : Fin p,
      Matrix.vecMulVec (symmJordanBasis (p + 1) r.castSucc)
        (symmJordanBasis (p + 1) r.succ.rev)

theorem symmJordanBlock_def (p : ℕ) :
    symmJordanBlock p =
      ∑ r : Fin (p - 1),
        Matrix.vecMulVec (symmJordanBasis p ⟨r, by omega⟩)
          (symmJordanBasis p (Fin.rev ⟨r + 1, by omega⟩)) := by
  cases p with
  | zero => simp [symmJordanBlock]
  | succ p => rfl

@[simp]
theorem symmJordanBlock_zero : symmJordanBlock 0 = 0 :=
  rfl

@[simp]
theorem symmJordanBlock_one : symmJordanBlock 1 = 0 := by
  simp [symmJordanBlock]

theorem symmJordanBlock_succ (p : ℕ) :
    symmJordanBlock (p + 1) =
      ∑ r : Fin p,
        Matrix.vecMulVec (symmJordanBasis (p + 1) r.castSucc)
          (symmJordanBasis (p + 1) r.succ.rev) :=
  rfl

theorem isSymm_symmJordanBlock (p : ℕ) : (symmJordanBlock p).IsSymm := by
  cases p with
  | zero => simp
  | succ p =>
    rw [IsSymm, symmJordanBlock_succ, transpose_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ ?_
    ext i j
    simp only [transpose_apply, vecMulVec_apply, Fin.revPerm_apply,
      Fin.rev_succ, Fin.rev_rev, mul_comm]

theorem symmJordanBlock_two :
    symmJordanBlock 2 =
      Matrix.vecMulVec (symmJordanBasis 2 0) (symmJordanBasis 2 0) := by
  simp [symmJordanBlock]

theorem symmJordanBlock_two_eq :
    symmJordanBlock 2 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (2 : ℂ)⁻¹
        | 0, 1 => -Complex.I * (2 : ℂ)⁻¹
        | 1, 0 => -Complex.I * (2 : ℂ)⁻¹
        | 1, 1 => -(2 : ℂ)⁻¹ := by
  ext i j
  rw [symmJordanBlock_two, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;>
    dsimp [Matrix.of_apply] <;>
    simp only [symmJordanBasis_two_zero_zero, symmJordanBasis_two_zero_one]
  · exact inv_ofReal_sqrt_two_mul_self
  · rw [mul_comm, mul_assoc, inv_ofReal_sqrt_two_mul_self, mul_comm]
  · rw [mul_assoc, inv_ofReal_sqrt_two_mul_self]
  · calc
      -Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹ *
          (-Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹)
          = (Complex.I * Complex.I) *
              ((Complex.ofReal (Real.sqrt 2))⁻¹ * (Complex.ofReal (Real.sqrt 2))⁻¹) := by ring
      _ = -(2 : ℂ)⁻¹ := by rw [Complex.I_mul_I, inv_ofReal_sqrt_two_mul_self]; ring

theorem symmJordanBlock_three :
    symmJordanBlock 3 =
      Matrix.vecMulVec (symmJordanBasis 3 0) (symmJordanBasis 3 1) +
        Matrix.vecMulVec (symmJordanBasis 3 1) (symmJordanBasis 3 0) := by
  simp [symmJordanBlock, Fin.sum_univ_two]

theorem symmJordanBlock_three_eq :
    symmJordanBlock 3 =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 2 => (Complex.ofReal (Real.sqrt 2))⁻¹
        | 2, 0 => (Complex.ofReal (Real.sqrt 2))⁻¹
        | 1, 2 => -Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹
        | 2, 1 => -Complex.I * (Complex.ofReal (Real.sqrt 2))⁻¹
        | _, _ => 0 := by
  ext i j
  rw [symmJordanBlock_three]
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]

private lemma mulVec_vecMulVec {m n R : Type*} [Fintype n] [CommSemiring R]
    (u : m → R) (v x : n → R) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_left_comm, mul_comm]

@[simp]
theorem symmJordanBlock_mulVec_zero (p : ℕ) :
    symmJordanBlock (p + 1) *ᵥ symmJordanBasis (p + 1) 0 = 0 := by
  rw [symmJordanBlock_succ, sum_mulVec]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [mulVec_vecMulVec, symmJordanBasis_dotProduct, Fin.rev_rev]
  have hne : (0 : Fin (p + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
  simp [hne]

@[simp]
theorem symmJordanBlock_mulVec_succ (p : ℕ) (r : Fin p) :
    symmJordanBlock (p + 1) *ᵥ symmJordanBasis (p + 1) r.succ =
      symmJordanBasis (p + 1) r.castSucc := by
  rw [symmJordanBlock_succ, sum_mulVec]
  rw [Fintype.sum_eq_single r]
  · simp [mulVec_vecMulVec]
  · intro s hs
    rw [mulVec_vecMulVec, symmJordanBasis_dotProduct, Fin.rev_rev]
    have hne : r.succ ≠ s.succ := fun h ↦ hs (Fin.succ_inj.mp h).symm
    simp [hne]

theorem symmJordanBlock_mulVec_eq (p : ℕ) (r : Fin p) :
    symmJordanBlock p *ᵥ symmJordanBasis p r =
      if h : (r : ℕ) = 0 then 0 else symmJordanBasis p ⟨(r : ℕ) - 1, by omega⟩ := by
  cases p with
  | zero => exact Fin.elim0 r
  | succ p =>
    cases r using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_one_sub_one, symmJordanBlock_mulVec_succ]
      rfl

theorem symmJordanBlock_pow_mulVec (p k : ℕ) (r : Fin p) :
    (symmJordanBlock p ^ k) *ᵥ symmJordanBasis p r =
      if h : k ≤ (r : ℕ) then symmJordanBasis p ⟨(r : ℕ) - k, by omega⟩ else 0 := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    by_cases hk1 : k ≤ (r : ℕ)
    · simp only [hk1, ↓reduceDIte, symmJordanBlock_mulVec_eq]
      by_cases hk2 : k + 1 ≤ (r : ℕ)
      · have hne0 : (r : ℕ) - k ≠ 0 := by omega
        simp only [hk2, ↓reduceDIte, hne0]
        congr 1
      · have heq0 : (r : ℕ) - k = 0 := by omega
        simp [hk2, heq0]
    · have hk2 : ¬ k + 1 ≤ (r : ℕ) := by omega
      simp [hk1, hk2]

private lemma eq_zero_of_mulVec_symmJordanBasis {p : ℕ} {M : Matrix (Fin p) (Fin p) ℂ}
    (hM : ∀ r : Fin p, M *ᵥ symmJordanBasis p r = 0) : M = 0 := by
  have hMW : M * symmJordanBasisMatrix p = 0 := by
    ext i r
    have := congrFun (hM r) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, symmJordanBasisMatrix] using this
  have hunit := isUnit_symmJordanBasisMatrix p
  calc
    M = M * 1 := (Matrix.mul_one M).symm
    _ = M * (symmJordanBasisMatrix p * hunit.unit⁻¹.1) := by rw [hunit.mul_val_inv]
    _ = (M * symmJordanBasisMatrix p) * hunit.unit⁻¹.1 := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [hMW, Matrix.zero_mul]

@[simp]
theorem symmJordanBlock_pow_self (p : ℕ) : symmJordanBlock p ^ p = 0 := by
  refine eq_zero_of_mulVec_symmJordanBasis fun r ↦ ?_
  rw [symmJordanBlock_pow_mulVec]
  split_ifs with hr
  · exfalso; have := r.isLt; omega
  · rfl

theorem symmJordanBlock_pow_mulVec_last (p : ℕ) :
    (symmJordanBlock (p + 1) ^ p) *ᵥ symmJordanBasis (p + 1) (Fin.last p) =
      symmJordanBasis (p + 1) 0 := by
  rw [symmJordanBlock_pow_mulVec]
  split_ifs with hp
  · congr 1; ext; simp
  · simp at hp

theorem symmJordanBlock_pow_pred_ne_zero {p : ℕ} (hp : 2 ≤ p) :
    symmJordanBlock p ^ (p - 1) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  intro h
  have hmv := congrArg (· *ᵥ symmJordanBasis (m + 1) (Fin.last m)) h
  rw [Nat.succ_sub_one, symmJordanBlock_pow_mulVec_last, zero_mulVec] at hmv
  exact symmJordanBasis_ne_zero (m + 1) 0 hmv

theorem isNilpotent_symmJordanBlock (p : ℕ) : IsNilpotent (symmJordanBlock p) :=
  ⟨p, symmJordanBlock_pow_self p⟩

end SymmJordanBlock

/-! ### Part 3: Truncated Binomial Nilpotent Square Root -/

section NilpotentSqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Truncated binomial series square root `sqa • ∑_{j < p} binom(1/2, j) a⁻ʲ Nʲ` of `a • 1 + N`
for a nilpotent matrix `N` with `N ^ p = 0`. -/
noncomputable def nilpotentSqrt (a sqa : ℂ) (N : Matrix ι ι ℂ) (p : ℕ) : Matrix ι ι ℂ :=
  sqa • ∑ j ∈ Finset.range p, (Ring.choose (1 / 2 : ℂ) j * a⁻¹ ^ j) • N ^ j

theorem nilpotentSqrt_def (a sqa : ℂ) (N : Matrix ι ι ℂ) (p : ℕ) :
    nilpotentSqrt a sqa N p =
      sqa • ∑ j ∈ Finset.range p, (Ring.choose (1 / 2 : ℂ) j * a⁻¹ ^ j) • N ^ j :=
  rfl

@[simp]
theorem nilpotentSqrt_zero (a sqa : ℂ) (N : Matrix ι ι ℂ) :
    nilpotentSqrt a sqa N 0 = 0 := by
  simp [nilpotentSqrt]

@[simp]
theorem nilpotentSqrt_one (a sqa : ℂ) (N : Matrix ι ι ℂ) :
    nilpotentSqrt a sqa N 1 = sqa • (1 : Matrix ι ι ℂ) := by
  simp [nilpotentSqrt]

theorem nilpotentSqrt_isSymm (a sqa : ℂ) {N : Matrix ι ι ℂ} (hN : N.IsSymm) (p : ℕ) :
    (nilpotentSqrt a sqa N p).IsSymm := by
  rw [nilpotentSqrt, IsSymm, transpose_smul, transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_smul, (hN.pow j).eq]

theorem commute_nilpotentSqrt (a sqa : ℂ) {M N : Matrix ι ι ℂ} (p : ℕ) (hM : Commute M N) :
    Commute M (nilpotentSqrt a sqa N p) := by
  rw [nilpotentSqrt]
  refine Commute.smul_right (Commute.sum_right _ _ _ fun j _ ↦ ?_) _
  exact Commute.smul_right (hM.pow_right j) _

theorem commute_nilpotentSqrt_self (a sqa : ℂ) (N : Matrix ι ι ℂ) (p : ℕ) :
    Commute (nilpotentSqrt a sqa N p) (a • 1 + N) :=
  (Commute.add_right (Commute.smul_right (Commute.one_right _) _)
    (commute_nilpotentSqrt a sqa p (Commute.refl N)).symm)

private lemma sum_range_mul_sum_range_of_pow_eq_zero (c : ℕ → ℂ) (N : Matrix ι ι ℂ) {m : ℕ}
    (hN : N ^ m = 0) :
    (∑ i ∈ Finset.range m, c i • N ^ i) * (∑ j ∈ Finset.range m, c j • N ^ j) =
      ∑ k ∈ Finset.range m, (∑ ij ∈ Finset.antidiagonal k, c ij.1 * c ij.2) • N ^ k := by
  have hpow_ge : ∀ k, m ≤ k → N ^ k = 0 := fun k hk ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hN, Matrix.zero_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  have htrunc :
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (c i * c j) • N ^ (i + j)) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i + j < m then (c i * c j) • N ^ (i + j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [hpow_ge _ (not_lt.mp h), smul_zero]
  rw [htrunc]
  symm
  calc
    ∑ k ∈ Finset.range m, (∑ ij ∈ Finset.antidiagonal k, c ij.1 * c ij.2) • N ^ k
        = ∑ k ∈ Finset.range m, ∑ ij ∈ Finset.antidiagonal k, (c ij.1 * c ij.2) • N ^ k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul
    _ = ∑ k ∈ Finset.range m, ∑ ij ∈ Finset.antidiagonal k,
          (c ij.1 * c ij.2) • N ^ (ij.1 + ij.2) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun ij hij ↦ by
            rw [Finset.mem_antidiagonal.mp hij]
    _ = ∑ x ∈ (Finset.range m).sigma Finset.antidiagonal,
          (c x.2.1 * c x.2.2) • N ^ (x.2.1 + x.2.2) :=
          (Finset.sum_sigma (Finset.range m) Finset.antidiagonal
            (fun x ↦ (c x.2.1 * c x.2.2) • N ^ (x.2.1 + x.2.2))).symm
    _ = ∑ x ∈ Finset.range m ×ˢ Finset.range m,
          if x.1 + x.2 < m then (c x.1 * c x.2) • N ^ (x.1 + x.2) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun x _ ↦ (x.2.1, x.2.2)) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · intro x hx y hy hxy
            rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
            have hfst : x.2.1 = y.2.1 := congrArg Prod.fst hxy
            have hsnd : x.2.2 = y.2.2 := congrArg Prod.snd hxy
            exact Sigma.ext (by omega) (heq_of_eq (Prod.ext hfst hsnd))
          · intro y hy
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hy
            refine ⟨⟨y.1 + y.2, y⟩, ?_, rfl⟩
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
            exact ⟨hy.2, rfl⟩
          · intro _ _; rfl
    _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i + j < m then (c i * c j) • N ^ (i + j) else 0 := Finset.sum_product _ _ _

theorem nilpotentSqrt_sq {a sqa : ℂ} (ha : a ≠ 0) (hsq : sqa ^ 2 = a)
    {N : Matrix ι ι ℂ} {p : ℕ} (hN : N ^ p = 0) :
    (nilpotentSqrt a sqa N p) ^ 2 = a • 1 + N := by
  cases p with
  | zero =>
    have h1 : (1 : Matrix ι ι ℂ) = 0 := by simpa using hN
    have hzero : ∀ M : Matrix ι ι ℂ, M = 0 := fun M ↦ by
      rw [← Matrix.mul_one M, h1, Matrix.mul_zero]
    rw [hzero (nilpotentSqrt a sqa N 0 ^ 2), hzero (a • 1 + N)]
  | succ p =>
    cases p with
    | zero =>
      have hN0 : N = 0 := by simpa using hN
      rw [nilpotentSqrt_one, hN0, add_zero, smul_pow, one_pow, hsq]
    | succ p =>
      let c : ℕ → ℂ := fun j ↦ Ring.choose (1 / 2 : ℂ) j * a⁻¹ ^ j
      let m := p + 2
      have hcoeff : ∀ k : ℕ,
          (∑ ij ∈ Finset.antidiagonal k, c ij.1 * c ij.2) =
            if k = 0 then 1 else if k = 1 then a⁻¹ else 0 := by
        intro k
        calc
          ∑ ij ∈ Finset.antidiagonal k, c ij.1 * c ij.2
              = ∑ ij ∈ Finset.antidiagonal k,
                  a⁻¹ ^ k * (Ring.choose (1 / 2 : ℂ) ij.1 * Ring.choose (1 / 2 : ℂ) ij.2) := by
                refine Finset.sum_congr rfl fun ij hij ↦ ?_
                have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
                simp only [c]
                calc
                  Ring.choose (1 / 2 : ℂ) ij.1 * a⁻¹ ^ ij.1 *
                      (Ring.choose (1 / 2 : ℂ) ij.2 * a⁻¹ ^ ij.2)
                      = (a⁻¹ ^ ij.1 * a⁻¹ ^ ij.2) *
                          (Ring.choose (1 / 2 : ℂ) ij.1 * Ring.choose (1 / 2 : ℂ) ij.2) := by ring
                  _ = a⁻¹ ^ k *
                        (Ring.choose (1 / 2 : ℂ) ij.1 * Ring.choose (1 / 2 : ℂ) ij.2) := by
                        rw [← pow_add, hsum]
          _ = a⁻¹ ^ k * Ring.choose (1 / 2 + 1 / 2 : ℂ) k := by
                rw [← Finset.mul_sum, Ring.add_choose_eq k (Commute.all _ _)]
          _ = a⁻¹ ^ k * ((Nat.choose 1 k : ℕ) : ℂ) := by
                rw [show (1 / 2 : ℂ) + 1 / 2 = ((1 : ℕ) : ℂ) by norm_num, Ring.choose_natCast]
          _ = if k = 0 then 1 else if k = 1 then a⁻¹ else 0 := by
                rcases k with _ | _ | k <;> simp [Nat.choose_eq_zero_of_lt]
      calc
        (nilpotentSqrt a sqa N m) ^ 2
            = a • ((∑ i ∈ Finset.range m, c i • N ^ i) *
                (∑ j ∈ Finset.range m, c j • N ^ j)) := by
              rw [nilpotentSqrt, smul_pow, hsq, sq]
        _ = a • ∑ k ∈ Finset.range m,
              (if k = 0 then (1 : ℂ) else if k = 1 then a⁻¹ else 0) • N ^ k := by
              rw [sum_range_mul_sum_range_of_pow_eq_zero c N hN]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]
        _ = a • ((1 : Matrix ι ι ℂ) + a⁻¹ • N) := by
              congr 1
              rw [Finset.sum_eq_add 0 1 (by decide)
                (fun k _ hkne ↦ by simp [hkne.1, hkne.2]) (by simp [m]) (by simp [m])]
              simp
        _ = a • 1 + N := by
              rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]

theorem isUnit_nilpotentSqrt {a sqa : ℂ} (ha : a ≠ 0) (hsq : sqa ^ 2 = a)
    {N : Matrix ι ι ℂ} {p : ℕ} (hN : N ^ p = 0) :
    IsUnit (nilpotentSqrt a sqa N p) := by
  have hnil : IsNilpotent (a⁻¹ • N) := ⟨p, by rw [smul_pow, hN, smul_zero]⟩
  have hunit1 : IsUnit ((1 : Matrix ι ι ℂ) + a⁻¹ • N) := hnil.isUnit_one_add
  have hunit2 : IsUnit (a • (1 : Matrix ι ι ℂ) + N) := by
    have hu : IsUnit (a • ((1 : Matrix ι ι ℂ) + a⁻¹ • N)) := by
      rw [Algebra.smul_def]
      exact (ha.isUnit.map (algebraMap ℂ (Matrix ι ι ℂ))).mul hunit1
    convert hu using 1
    rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [← nilpotentSqrt_sq ha hsq hN, sq] at hunit2
  exact isUnit_of_mul_isUnit_left hunit2

theorem isUnit_det_nilpotentSqrt {a sqa : ℂ} (ha : a ≠ 0) (hsq : sqa ^ 2 = a)
    {N : Matrix ι ι ℂ} {p : ℕ} (hN : N ^ p = 0) :
    IsUnit (nilpotentSqrt a sqa N p).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nilpotentSqrt ha hsq hN)

theorem isNilpotent_nilpotentSqrt_sub (a sqa : ℂ) {N : Matrix ι ι ℂ} {p : ℕ}
    (hN : N ^ p = 0) (hp : 1 ≤ p) :
    IsNilpotent (nilpotentSqrt a sqa N p - sqa • (1 : Matrix ι ι ℂ)) := by
  let D : Matrix ι ι ℂ :=
    sqa • ∑ j ∈ Finset.Ico 1 p, (Ring.choose (1 / 2 : ℂ) j * a⁻¹ ^ j) • N ^ j
  have hsub : nilpotentSqrt a sqa N p - sqa • (1 : Matrix ι ι ℂ) = D := by
    rw [nilpotentSqrt_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp]
    simp [D, smul_add]
  rw [hsub]
  have hdvd : ∃ Q : Matrix ι ι ℂ, D = N * Q ∧ Commute N Q := by
    refine ⟨sqa • ∑ j ∈ Finset.Ico 1 p, (Ring.choose (1 / 2 : ℂ) j * a⁻¹ ^ j) • N ^ (j - 1), ?_, ?_⟩
    · simp only [D, Matrix.mul_smul, Matrix.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [← pow_succ', Nat.sub_add_cancel hj.1]
    · refine Commute.smul_right (Commute.sum_right _ _ _ fun j _ ↦ ?_) _
      exact Commute.smul_right (Commute.pow_right (Commute.refl N) _) _
  obtain ⟨Q, hDQ, hNQ⟩ := hdvd
  refine ⟨p, ?_⟩
  rw [hDQ, hNQ.mul_pow, hN, Matrix.zero_mul]

theorem eq_of_sq_eq_of_commute_of_isUnit_add {A S T : Matrix ι ι ℂ}
    (hS : S ^ 2 = A) (hT : T ^ 2 = A) (hST : Commute S T) (hadd : IsUnit (S + T)) :
    S = T := by
  have hmul : (S - T) * (S + T) = 0 := by
    calc
      (S - T) * (S + T) = S ^ 2 + S * T - T * S - T ^ 2 := by
        rw [sub_mul, mul_add, mul_add, ← sq, ← sq]; abel
      _ = 0 := by rw [hST.eq, hS, hT]; abel
  exact sub_eq_zero.mp (hadd.mul_left_eq_zero.mp hmul)

theorem eq_nilpotentSqrt_of_sq_eq {a sqa : ℂ} (ha : a ≠ 0) (hsq : sqa ^ 2 = a)
    {N : Matrix ι ι ℂ} {p : ℕ} (hN : N ^ p = 0) (hp : 1 ≤ p) {T : Matrix ι ι ℂ}
    (hT : T ^ 2 = a • 1 + N) (hTN : Commute T N) (hTnil : IsNilpotent (T - sqa • 1)) :
    T = nilpotentSqrt a sqa N p := by
  let S := nilpotentSqrt a sqa N p
  have hST : Commute T S := commute_nilpotentSqrt a sqa p hTN
  have hSnil : IsNilpotent (S - sqa • 1) := isNilpotent_nilpotentSqrt_sub a sqa hN hp
  have hcomm_sub : Commute (T - sqa • 1) (S - sqa • 1) :=
    (hST.sub_right (Commute.smul_right (Commute.one_right T) _)).sub_left
      (Commute.smul_left (Commute.one_left _) _)
  have hsum_nil : IsNilpotent ((T - sqa • 1) + (S - sqa • 1)) :=
    hcomm_sub.isNilpotent_add hTnil hSnil
  have h2sqa : 2 * sqa ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    intro h0
    apply ha
    rw [← hsq, h0, zero_pow two_ne_zero]
  have hscaled_nil : IsNilpotent ((2 * sqa)⁻¹ • ((T - sqa • 1) + (S - sqa • 1))) := by
    obtain ⟨m, hm⟩ := hsum_nil
    exact ⟨m, by rw [smul_pow, hm, smul_zero]⟩
  have hadd_unit : IsUnit (T + S) := by
    have h1 := hscaled_nil.isUnit_one_add
    have hu : IsUnit ((2 * sqa) • ((1 : Matrix ι ι ℂ) +
        (2 * sqa)⁻¹ • ((T - sqa • 1) + (S - sqa • 1)))) := by
      rw [Algebra.smul_def]
      exact (h2sqa.isUnit.map (algebraMap ℂ (Matrix ι ι ℂ))).mul h1
    have heq : (2 * sqa) • ((1 : Matrix ι ι ℂ) +
        (2 * sqa)⁻¹ • ((T - sqa • 1) + (S - sqa • 1))) = T + S := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ h2sqa, one_smul]
      have h2 : (2 * sqa) • (1 : Matrix ι ι ℂ) = sqa • (1 : Matrix ι ι ℂ) + sqa • 1 := by
        rw [two_mul, add_smul]
      rw [h2]
      abel
    rwa [heq] at hu
  exact eq_of_sq_eq_of_commute_of_isUnit_add hT (nilpotentSqrt_sq ha hsq hN) hST hadd_unit

/-- Truncated binomial square root of `a • 1 + symmJordanBlock p`. -/
noncomputable def symmJordanSqrt (p : ℕ) (a sqa : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  nilpotentSqrt a sqa (symmJordanBlock p) p

@[simp]
theorem symmJordanSqrt_def (p : ℕ) (a sqa : ℂ) :
    symmJordanSqrt p a sqa = nilpotentSqrt a sqa (symmJordanBlock p) p :=
  rfl

theorem isSymm_symmJordanSqrt (p : ℕ) (a sqa : ℂ) :
    (symmJordanSqrt p a sqa).IsSymm :=
  nilpotentSqrt_isSymm a sqa (isSymm_symmJordanBlock p) p

theorem symmJordanSqrt_sq (p : ℕ) {a sqa : ℂ} (ha : a ≠ 0) (hsq : sqa ^ 2 = a) :
    (symmJordanSqrt p a sqa) ^ 2 = a • 1 + symmJordanBlock p :=
  nilpotentSqrt_sq ha hsq (symmJordanBlock_pow_self p)

theorem isUnit_det_symmJordanSqrt (p : ℕ) {a sqa : ℂ} (ha : a ≠ 0) (hsq : sqa ^ 2 = a) :
    IsUnit (symmJordanSqrt p a sqa).det :=
  isUnit_det_nilpotentSqrt ha hsq (symmJordanBlock_pow_self p)

end NilpotentSqrt

end Matrix
