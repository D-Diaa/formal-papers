module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.AlgebraicGeometry.Modules.Oper.Basic

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Determinant
import TauCeti.RingTheory.Derivation.Matrix

/-!
# Last-Row Parabolic Subgroups, Curvature Annihilators, and Algebraic Gauge Transformations

This module develops the matrix-theoretic and differential-algebraic foundation for last-row
parabolic subgroups $P \subset \mathrm{SL}_n(R)$, their trace-orthogonal last-column curvature
spaces, parabolic companion normal forms, and algebraic gauge transformations driven by a ring
derivation $d : R \to R$.

## Main declarations

- `Matrix.IsLastRowParabolic`, `Matrix.isLastRowParabolic_iff`,
  `Matrix.det_of_isLastRowParabolic`, `Matrix.isLastRowParabolic_of_mul_eq_one`,
  `Matrix.isLastRowParabolic_inv`, `Matrix.lastRowParabolicSubgroup`,
  `Matrix.mem_lastRowParabolicSubgroup_iff`:
  matrices whose last row vanishes off the diagonal and the resulting parabolic subgroup of
  `Matrix.SpecialLinearGroup (Fin n) R`.
- `Matrix.IsLastColCurvature`, `Matrix.isLastColCurvature_iff`,
  `Matrix.trace_eq_zero_of_isLastColCurvature`,
  `Matrix.trace_mul_eq_zero_of_isLastRowParabolic_of_isLastColCurvature`,
  `Matrix.isLastColCurvature_iff_forall_trace_mul_eq_zero`,
  `Matrix.isLastColCurvature_of_trace_eq_zero_of_forall_traceless`:
  last-column curvature matrices and their exact trace-pairing duality with the last-row
  parabolic Lie algebra (both in $\mathfrak{gl}_n$ and, when $n$ is left-regular in $R$, in
  $\mathfrak{sl}_n$).
- `Matrix.parabolicCompanion`, `Matrix.parabolicCompanion_def`, `Matrix.parabolicCompanion_apply`,
  `Matrix.parabolicCompanion_apply_castSucc`, `Matrix.parabolicCompanion_apply_last`,
  `Matrix.parabolicCompanion_zero_eq_principalNilpotentSubdiag`,
  `Matrix.trace_parabolicCompanion`, `Matrix.charpoly_parabolicCompanion`,
  `Matrix.det_parabolicCompanion`:
  Frobenius companion matrices indexed from the bottom of the final column, linking
  `Matrix.companion` to `Matrix.principalNilpotentSubdiag`.
- `Matrix.map_derivation_one`, `Matrix.mul_map_derivation_of_mul_eq_one`,
  `Matrix.mul_map_derivation_inv`, `Matrix.map_derivation_inv_mul`,
  `Matrix.mul_map_derivation_inv_gl`, `Matrix.trace_map_derivation_mul_inv`,
  `Matrix.gaugeTransform`, `Matrix.gaugeTransform_def`, `Matrix.gaugeTransform_one`,
  `Matrix.gaugeTransform_mul`, `Matrix.gaugeTransform_eq_iff`, `Matrix.trace_gaugeTransform`:
  inverse-derivation and Maurer–Cartan identities for `Matrix.map d` (built on
  `Derivation.map_matrix_mul` and `Derivation.leibniz_det`) and the left gauge action of
  `Matrix.SpecialLinearGroup (Fin n) R`.
- `Matrix.exists_ne_one_mem_lastRowParabolicSubgroup_two`,
  `Matrix.exists_ne_one_mem_lastRowParabolicSubgroup_three`,
  `Matrix.exists_not_mem_lastRowParabolicSubgroup_two`,
  `Matrix.exists_ne_zero_isLastColCurvature_two`,
  `Matrix.exists_ne_zero_isLastColCurvature_three`,
  `Matrix.exists_not_isLastColCurvature_two`,
  `Matrix.exists_gaugeTransform_ne_conj_poly`,
  `Matrix.parabolicCompanion_two`, `Matrix.parabolicCompanion_three`:
  explicit positive, negative, and nonzero-derivation witnesses in dimensions $2$ and $3$.
-/

public section


open PaperLib PaperLib.Matrix
open Polynomial

namespace Matrix

/-! ### Section 1: Last-row parabolic matrices and the parabolic subgroup of `SL_n` -/

section LastRowParabolic

/-- A square `n × n` matrix `P` is *last-row parabolic* if every entry in its last row
(row `n - 1`) strictly to the left of the diagonal vanishes. -/
def IsLastRowParabolic {n : ℕ} {R : Type*} [Zero R] (P : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i.1 + 1 = n → j.1 + 1 < n → P i j = 0

/-- Definitional unfolding of `Matrix.IsLastRowParabolic`. -/
lemma isLastRowParabolic_iff {n : ℕ} {R : Type*} [Zero R] (P : Matrix (Fin n) (Fin n) R) :
    IsLastRowParabolic P ↔ ∀ i j : Fin n, i.1 + 1 = n → j.1 + 1 < n → P i j = 0 :=
  Iff.rfl

/-- The zero matrix is last-row parabolic. -/
@[simp]
lemma isLastRowParabolic_zero {n : ℕ} {R : Type*} [Zero R] :
    IsLastRowParabolic (0 : Matrix (Fin n) (Fin n) R) := by
  intro i j _ _
  rfl

/-- The identity matrix is last-row parabolic. -/
@[simp]
lemma isLastRowParabolic_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    IsLastRowParabolic (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j hi hj
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [Matrix.one_apply_ne hne]

/-- The sum of two last-row parabolic matrices is last-row parabolic. -/
lemma isLastRowParabolic_add {n : ℕ} {R : Type*} [AddZeroClass R]
    {P Q : Matrix (Fin n) (Fin n) R} (hP : IsLastRowParabolic P) (hQ : IsLastRowParabolic Q) :
    IsLastRowParabolic (P + Q) := by
  intro i j hi hj
  simp [hP i j hi hj, hQ i j hi hj]

/-- The negation of a last-row parabolic matrix is last-row parabolic. -/
lemma isLastRowParabolic_neg {n : ℕ} {R : Type*} [AddGroup R]
    {P : Matrix (Fin n) (Fin n) R} (hP : IsLastRowParabolic P) :
    IsLastRowParabolic (-P) := by
  intro i j hi hj
  simp [hP i j hi hj]

/-- The difference of two last-row parabolic matrices is last-row parabolic. -/
lemma isLastRowParabolic_sub {n : ℕ} {R : Type*} [AddGroup R]
    {P Q : Matrix (Fin n) (Fin n) R} (hP : IsLastRowParabolic P) (hQ : IsLastRowParabolic Q) :
    IsLastRowParabolic (P - Q) := by
  intro i j hi hj
  simp [hP i j hi hj, hQ i j hi hj]

/-- A scalar multiple of a last-row parabolic matrix is last-row parabolic. -/
lemma isLastRowParabolic_smul {n : ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) {P : Matrix (Fin n) (Fin n) R} (hP : IsLastRowParabolic P) :
    IsLastRowParabolic (c • P) := by
  intro i j hi hj
  simp [hP i j hi hj]

/-- The product of two last-row parabolic matrices is last-row parabolic. -/
lemma isLastRowParabolic_mul {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {P Q : Matrix (Fin n) (Fin n) R} (hP : IsLastRowParabolic P) (hQ : IsLastRowParabolic Q) :
    IsLastRowParabolic (P * Q) := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 + 1 < n
  · rw [hP i k hi hk, zero_mul]
  · have hkeq : k.1 + 1 = n := by omega
    rw [hQ k j hkeq hj, mul_zero]

/-- Determinant expansion along the last row for a last-row parabolic `(m + 1) × (m + 1)` matrix. -/
theorem det_of_isLastRowParabolic {m : ℕ} {R : Type*} [CommRing R]
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hP : IsLastRowParabolic P) :
    P.det = P (Fin.last m) (Fin.last m) * (P.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row P (Fin.last m)]
  rw [Finset.sum_eq_single (Fin.last m)]
  · have hpow : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow, one_mul, Fin.succAbove_last]
  · intro j _ hj
    have hjlt : j.1 + 1 < m + 1 := by
      have : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
      omega
    rw [hP (Fin.last m) j (by simp) hjlt, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- If `P` is last-row parabolic and `P * Q = 1` over a commutative ring, then `Q` is also
last-row parabolic. -/
theorem isLastRowParabolic_of_mul_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {P Q : Matrix (Fin n) (Fin n) R} (hP : IsLastRowParabolic P) (hPQ : P * Q = 1) :
    IsLastRowParabolic Q := by
  intro i j hi hj
  have hdiag : P i i * Q i i = 1 := by
    have h1 := congr_fun (congr_fun hPQ i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i] at h1
    · exact h1
    · intro k _ hki
      have hklt : k.1 + 1 < n := by
        have : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
        omega
      rw [hP i k hi hklt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hoff : P i i * Q i j = 0 := by
    have h0 := congr_fun (congr_fun hPQ i) j
    have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [Matrix.mul_apply, Matrix.one_apply_ne hij] at h0
    rw [Finset.sum_eq_single i] at h0
    · exact h0
    · intro k _ hki
      have hklt : k.1 + 1 < n := by
        have : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
        omega
      rw [hP i k hi hklt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc
    Q i j = (Q i i * P i i) * Q i j := by rw [mul_comm (Q i i), hdiag, one_mul]
    _ = Q i i * (P i i * Q i j) := by rw [mul_assoc]
    _ = 0 := by rw [hoff, mul_zero]

/-- The inverse of a last-row parabolic element of `SL_n(R)` is last-row parabolic. -/
theorem isLastRowParabolic_inv {n : ℕ} {R : Type*} [CommRing R]
    {P : SpecialLinearGroup (Fin n) R}
    (hP : IsLastRowParabolic (P : Matrix (Fin n) (Fin n) R)) :
    IsLastRowParabolic ((P⁻¹ : SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  refine isLastRowParabolic_of_mul_eq_one hP ?_
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, P.2, one_smul]

/-- The last-row parabolic subgroup of `SL_n(R)`, consisting of special linear matrices whose
last row vanishes strictly to the left of the diagonal. -/
def lastRowParabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (SpecialLinearGroup (Fin n) R) where
  carrier := {P | IsLastRowParabolic (P : Matrix (Fin n) (Fin n) R)}
  one_mem' := isLastRowParabolic_one
  mul_mem' hP hQ := by
    simpa using isLastRowParabolic_mul hP hQ
  inv_mem' hP := isLastRowParabolic_inv hP

/-- Membership characterization for `Matrix.lastRowParabolicSubgroup`. -/
@[simp, grind =]
lemma mem_lastRowParabolicSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    (P : SpecialLinearGroup (Fin n) R) :
    P ∈ lastRowParabolicSubgroup n R ↔ IsLastRowParabolic (P : Matrix (Fin n) (Fin n) R) :=
  Iff.rfl

end LastRowParabolic

/-! ### Section 2: Last-column curvature matrices and trace-pairing duality -/

section LastColCurvature

/-- A square `n × n` matrix `F` is a *last-column curvature matrix* if all columns strictly before
the last column vanish and the bottom-right corner entry also vanishes. -/
def IsLastColCurvature {n : ℕ} {R : Type*} [Zero R] (F : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j : Fin n, j.1 + 1 < n → F i j = 0) ∧ (∀ i : Fin n, i.1 + 1 = n → F i i = 0)

/-- Definitional unfolding of `Matrix.IsLastColCurvature`. -/
lemma isLastColCurvature_iff {n : ℕ} {R : Type*} [Zero R] (F : Matrix (Fin n) (Fin n) R) :
    IsLastColCurvature F ↔
      (∀ i j : Fin n, j.1 + 1 < n → F i j = 0) ∧ (∀ i : Fin n, i.1 + 1 = n → F i i = 0) :=
  Iff.rfl

/-- The zero matrix is a last-column curvature matrix. -/
@[simp]
lemma isLastColCurvature_zero {n : ℕ} {R : Type*} [Zero R] :
    IsLastColCurvature (0 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The sum of two last-column curvature matrices is a last-column curvature matrix. -/
lemma isLastColCurvature_add {n : ℕ} {R : Type*} [AddZeroClass R]
    {F G : Matrix (Fin n) (Fin n) R} (hF : IsLastColCurvature F) (hG : IsLastColCurvature G) :
    IsLastColCurvature (F + G) :=
  ⟨fun i j hj ↦ by simp [hF.1 i j hj, hG.1 i j hj],
   fun i hi ↦ by simp [hF.2 i hi, hG.2 i hi]⟩

/-- The negation of a last-column curvature matrix is a last-column curvature matrix. -/
lemma isLastColCurvature_neg {n : ℕ} {R : Type*} [AddGroup R]
    {F : Matrix (Fin n) (Fin n) R} (hF : IsLastColCurvature F) :
    IsLastColCurvature (-F) :=
  ⟨fun i j hj ↦ by simp [hF.1 i j hj], fun i hi ↦ by simp [hF.2 i hi]⟩

/-- The difference of two last-column curvature matrices is a last-column curvature matrix. -/
lemma isLastColCurvature_sub {n : ℕ} {R : Type*} [AddGroup R]
    {F G : Matrix (Fin n) (Fin n) R} (hF : IsLastColCurvature F) (hG : IsLastColCurvature G) :
    IsLastColCurvature (F - G) :=
  ⟨fun i j hj ↦ by simp [hF.1 i j hj, hG.1 i j hj],
   fun i hi ↦ by simp [hF.2 i hi, hG.2 i hi]⟩

/-- A scalar multiple of a last-column curvature matrix is a last-column curvature matrix. -/
lemma isLastColCurvature_smul {n : ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) {F : Matrix (Fin n) (Fin n) R} (hF : IsLastColCurvature F) :
    IsLastColCurvature (c • F) :=
  ⟨fun i j hj ↦ by simp [hF.1 i j hj], fun i hi ↦ by simp [hF.2 i hi]⟩

/-- Every last-column curvature matrix has trace zero. -/
theorem trace_eq_zero_of_isLastColCurvature {n : ℕ} {R : Type*} [AddCommMonoid R]
    {F : Matrix (Fin n) (Fin n) R} (hF : IsLastColCurvature F) :
    F.trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i.1 + 1 < n
  · exact hF.1 i i hi
  · exact hF.2 i (by omega)

/-- Trace orthogonality: any last-row parabolic matrix `X` and last-column curvature matrix `F`
satisfy `trace (X * F) = 0`. -/
theorem trace_mul_eq_zero_of_isLastRowParabolic_of_isLastColCurvature
    {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X F : Matrix (Fin n) (Fin n) R}
    (hX : IsLastRowParabolic X) (hF : IsLastColCurvature F) :
    (X * F).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hi : i.1 + 1 < n
  · rw [hF.1 k i hi, mul_zero]
  · have hieq : i.1 + 1 = n := by omega
    by_cases hk : k.1 + 1 < n
    · rw [hX i k hieq hk, zero_mul]
    · have hki : k = i := Fin.ext (by omega)
      subst hki
      rw [hF.2 k hieq, mul_zero]

/-- Exact `gl_n` trace-pairing characterization: `F` is a last-column curvature matrix if and
only if `trace (X * F) = 0` for every last-row parabolic matrix `X`. -/
theorem isLastColCurvature_iff_forall_trace_mul_eq_zero
    {n : ℕ} {R : Type*} [Semiring R] (F : Matrix (Fin n) (Fin n) R) :
    IsLastColCurvature F ↔
      ∀ X : Matrix (Fin n) (Fin n) R, IsLastRowParabolic X → (X * F).trace = 0 := by
  constructor
  · intro hF X hX
    exact trace_mul_eq_zero_of_isLastRowParabolic_of_isLastColCurvature hX hF
  · intro h
    refine ⟨fun i j hj ↦ ?_, fun i hi ↦ ?_⟩
    · have hX : IsLastRowParabolic (Matrix.single j i (1 : R)) := by
        intro a b ha _
        have hja : j ≠ a := fun h ↦ by subst h; omega
        simp [Matrix.single, hja]
      have h0 := h (Matrix.single j i 1) hX
      rwa [Matrix.trace_single_mul, one_smul] at h0
    · have hX : IsLastRowParabolic (Matrix.single i i (1 : R)) := by
        intro a b _ hb
        have hib : i ≠ b := fun h ↦ by subst h; omega
        simp [Matrix.single, hib]
      have h0 := h (Matrix.single i i 1) hX
      rwa [Matrix.trace_single_mul, one_smul] at h0

/-- Exact `sl_n` trace-pairing sharpness: over a ring `R` in which `n = m + 1` is left-regular,
any traceless matrix `F` orthogonal to all traceless last-row parabolic matrices is a last-column
curvature matrix. -/
theorem isLastColCurvature_of_trace_eq_zero_of_forall_traceless
    {m : ℕ} {R : Type*} [Ring R] {F : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hreg : IsLeftRegular ((m + 1 : ℕ) : R))
    (htr : F.trace = 0)
    (hpair : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) R,
      IsLastRowParabolic X → X.trace = 0 → (X * F).trace = 0) :
    IsLastColCurvature F := by
  have hdiag_eq : ∀ j : Fin (m + 1), F j j = F (Fin.last m) (Fin.last m) := by
    intro j
    by_cases hjl : j = Fin.last m
    · rw [hjl]
    · let X : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
        Matrix.single j j 1 - Matrix.single (Fin.last m) (Fin.last m) 1
      have hXpar : IsLastRowParabolic X := by
        intro a b ha hb
        have hne : a ≠ b := fun h ↦ by subst h; omega
        have h1 : Matrix.single j j (1 : R) a b = 0 := by
          by_cases hja : j = a
          · subst hja; simp [Matrix.single, hne]
          · simp [Matrix.single, hja]
        have h2 : Matrix.single (Fin.last m) (Fin.last m) (1 : R) a b = 0 := by
          have hlb : Fin.last m ≠ b := fun h ↦ by subst h; simp at hb
          simp [Matrix.single, hlb]
        simp [X, h1, h2]
      have hXtr : X.trace = 0 := by
        have ht1 : (Matrix.single j j (1 : R)).trace = 1 := by simp
        have ht2 : (Matrix.single (Fin.last m) (Fin.last m) (1 : R)).trace = 1 := by simp
        simp [X, Matrix.trace_sub, ht1, ht2]
      have h0 := hpair X hXpar hXtr
      have hexp : (X * F).trace = F j j - F (Fin.last m) (Fin.last m) := by
        rw [show X * F = Matrix.single j j 1 * F - Matrix.single (Fin.last m) (Fin.last m) 1 * F
          by simp [X, sub_mul], Matrix.trace_sub, Matrix.trace_single_mul,
          Matrix.trace_single_mul, one_smul, one_smul]
      rw [hexp, sub_eq_zero] at h0
      exact h0
  have hlast : F (Fin.last m) (Fin.last m) = 0 := by
    have hsum : ((m + 1 : ℕ) : R) * F (Fin.last m) (Fin.last m) = 0 := by
      have h1 : F.trace = ∑ j : Fin (m + 1), F (Fin.last m) (Fin.last m) := by
        rw [Matrix.trace]
        exact Finset.sum_congr rfl fun j _ ↦ hdiag_eq j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rw [← h1, htr]
    exact hreg (by simpa using hsum)
  refine ⟨fun i j hj ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [hdiag_eq i, hlast]
    · have hXpar : IsLastRowParabolic (Matrix.single j i (1 : R)) := by
        intro a b ha _
        have hja : j ≠ a := fun h ↦ by subst h; omega
        simp [Matrix.single, hja]
      have hXtr : (Matrix.single j i (1 : R)).trace = 0 := by
        rw [Matrix.trace]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          simp [Matrix.single, hij]
        · simp [Matrix.single, hjk]
      have h0 := hpair (Matrix.single j i 1) hXpar hXtr
      rwa [Matrix.trace_single_mul, one_smul] at h0
  · have hil : i = Fin.last m := Fin.ext (by simp; omega)
    rw [hil, hlast]

/-- Over an additively torsion-free ring `R`, `sl_n` trace-pairing sharpness holds in every
dimension `n : ℕ`. -/
theorem isLastColCurvature_of_trace_eq_zero_of_forall_traceless_of_torsionFree
    {n : ℕ} {R : Type*} [Ring R] [IsAddTorsionFree R] {F : Matrix (Fin n) (Fin n) R}
    (htr : F.trace = 0)
    (hpair : ∀ X : Matrix (Fin n) (Fin n) R,
      IsLastRowParabolic X → X.trace = 0 → (X * F).trace = 0) :
    IsLastColCurvature F := by
  cases n with
  | zero =>
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    refine isLastColCurvature_of_trace_eq_zero_of_forall_traceless ?_ htr hpair
    intro a b hab
    have hns : (m + 1) • a = (m + 1) • b := by simpa [nsmul_eq_mul] using hab
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero m)
      (AddCommute.all a b) hns

end LastColCurvature

/-! ### Section 3: Parabolic companion matrices -/

section ParabolicCompanion

/-- The `n × n` parabolic companion matrix associated to `t : Fin n → R`, defined as the
Frobenius companion matrix of `X ^ n - ∑ i : Fin n, C (t i) * X ^ (n - 1 - i.1)`. Its subdiagonal
entries equal `1`, and its last column has entries `t (Fin.rev i)` from top to bottom, so the
bottom-right diagonal entry is `t 0`. -/
noncomputable def parabolicCompanion {n : ℕ} {R : Type*} [Ring R] (t : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.companion n (X ^ n - ∑ i : Fin n, C (t i) * X ^ (n - 1 - i.1))

/-- Definitional unfolding of `Matrix.parabolicCompanion`. -/
lemma parabolicCompanion_def {n : ℕ} {R : Type*} [Ring R] (t : Fin n → R) :
    parabolicCompanion t =
      Matrix.companion n (X ^ n - ∑ i : Fin n, C (t i) * X ^ (n - 1 - i.1)) := by
  unfold parabolicCompanion
  rfl

/-- Coefficient evaluation of the characteristic polynomial defining `Matrix.parabolicCompanion`. -/
private lemma coeff_parabolicCompanionPoly {n : ℕ} {R : Type*} [Ring R]
    (t : Fin n → R) (i : Fin n) :
    (X ^ n - ∑ k : Fin n, C (t k) * X ^ (n - 1 - k.1)).coeff i.1 = -t i.rev := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_lt i.2)), zero_sub,
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single i.rev]
  · rw [Polynomial.coeff_C_mul_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [Fin.val_rev]; omega) h)]
  · intro k _ hki
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr]
    intro heq
    exfalso
    apply hki
    apply Fin.ext
    rw [Fin.val_rev]
    omega
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entrywise evaluation of `Matrix.parabolicCompanion`. -/
@[simp, grind =]
lemma parabolicCompanion_apply {n : ℕ} {R : Type*} [Ring R]
    (t : Fin n → R) (i j : Fin n) :
    parabolicCompanion t i j =
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else t i.rev := by
  rw [parabolicCompanion_def, Matrix.companion_apply, coeff_parabolicCompanionPoly, neg_neg]

/-- Non-final columns of `Matrix.parabolicCompanion` form the standard subdiagonal shift. -/
@[simp high]
lemma parabolicCompanion_apply_castSucc {m : ℕ} {R : Type*} [Ring R]
    (t : Fin (m + 1) → R) (i : Fin (m + 1)) (j : Fin m) :
    parabolicCompanion t i j.castSucc = if i = j.succ then 1 else 0 := by
  rw [parabolicCompanion_def, Matrix.companion_castSucc_apply]

/-- The final column of `Matrix.parabolicCompanion` holds the reversed parameter vector
`t ∘ Fin.rev`. -/
@[simp high]
lemma parabolicCompanion_apply_last {m : ℕ} {R : Type*} [Ring R]
    (t : Fin (m + 1) → R) (i : Fin (m + 1)) :
    parabolicCompanion t i (Fin.last m) = t i.rev := by
  rw [parabolicCompanion_def, Matrix.companion_last_apply, coeff_parabolicCompanionPoly, neg_neg]

/-- At `t = 0`, `Matrix.parabolicCompanion` coincides with the principal nilpotent subdiagonal
matrix `Matrix.principalNilpotentSubdiag`. -/
@[simp]
theorem parabolicCompanion_zero_eq_principalNilpotentSubdiag {n : ℕ} {R : Type*} [Ring R] :
    parabolicCompanion (0 : Fin n → R) = PaperLib.Matrix.principalNilpotentSubdiag R n := by
  ext i j
  rw [parabolicCompanion_apply, PaperLib.Matrix.principalNilpotentSubdiag_apply]
  by_cases hj : j.1 + 1 < n
  · simp [hj]
  · have hne : i.1 ≠ j.1 + 1 := by omega
    simp [hj, hne]

/-- The trace of `Matrix.parabolicCompanion t` in dimension `m + 1` equals `t 0`. -/
@[simp]
theorem trace_parabolicCompanion {m : ℕ} {R : Type*} [Ring R] (t : Fin (m + 1) → R) :
    (parabolicCompanion t).trace = t 0 := by
  rw [parabolicCompanion_def, Matrix.trace_companion]
  have h := coeff_parabolicCompanionPoly t (Fin.last m)
  rw [Fin.val_last, Fin.rev_last] at h
  rw [h, neg_neg]

/-- The characteristic polynomial of `Matrix.parabolicCompanion t` equals its defining monic
polynomial `X ^ n - ∑ i : Fin n, C (t i) * X ^ (n - 1 - i.1)`. -/
theorem charpoly_parabolicCompanion {n : ℕ} {R : Type*} [CommRing R] (t : Fin n → R) :
    (parabolicCompanion t).charpoly =
      X ^ n - ∑ i : Fin n, C (t i) * X ^ (n - 1 - i.1) := by
  rw [parabolicCompanion_def, Matrix.charpoly_companion_of_coeff]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have h0 : ∑ i : Fin n, (C (t i) * X ^ (n - 1 - i.1)).coeff n = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [h0, sub_zero]
  · refine Polynomial.degree_sub_le _ _ |>.trans (max_le (Polynomial.degree_X_pow_le n) ?_)
    refine Polynomial.degree_sum_le _ _ |>.trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    exact (Polynomial.degree_C_mul_X_pow_le (n - 1 - i.1) (t i)).trans
      (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega)))

/-- The determinant of `Matrix.parabolicCompanion t` in dimension `m + 1` equals
`(-1) ^ m * t (Fin.last m)`. -/
theorem det_parabolicCompanion {m : ℕ} {R : Type*} [CommRing R] (t : Fin (m + 1) → R) :
    (parabolicCompanion t).det = (-1 : R) ^ m * t (Fin.last m) := by
  rw [parabolicCompanion_def, Matrix.det_companion,
    show (0 : ℕ) = (0 : Fin (m + 1)).1 from rfl, coeff_parabolicCompanionPoly, Fin.rev_zero]
  ring

end ParabolicCompanion

/-! ### Section 4: Entrywise algebraic derivations and gauge transformations -/

section DerivationAndGauge

/-- Entrywise application of a derivation `d : Derivation k R R` annihilates the identity matrix. -/
lemma map_derivation_one {k R : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {ι : Type*} [DecidableEq ι] (d : Derivation k R R) :
    (1 : Matrix ι ι R).map d = 0 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]

/-- Differentiation identity for a pair of inverse matrices `P * Q = 1`. -/
theorem mul_map_derivation_of_mul_eq_one {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Derivation k R R)
    {P Q : Matrix ι ι R} (hPQ : P * Q = 1) :
    P * Q.map d = -(P.map d * Q) := by
  have h := congr_arg (fun M : Matrix ι ι R ↦ M.map d) hPQ
  rw [Derivation.map_matrix_mul, map_derivation_one] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Inverse-derivation identity `P * d(P⁻¹) = -(d(P) * P⁻¹)` in `SL_n(R)`. -/
theorem mul_map_derivation_inv {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R) :
    P.1 * (P⁻¹).1.map d = -(P.1.map d * (P⁻¹).1) := by
  refine mul_map_derivation_of_mul_eq_one d ?_
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, P.2, one_smul]

/-- Inverse-derivation identity `d(P⁻¹) * P = -(P⁻¹ * d(P))` in `SL_n(R)`. -/
theorem map_derivation_inv_mul {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R) :
    (P⁻¹).1.map d * P.1 = -((P⁻¹).1 * P.1.map d) := by
  have h := mul_map_derivation_inv d P⁻¹
  rw [inv_inv] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Inverse-derivation identity `P * d(P⁻¹) = -(d(P) * P⁻¹)` in `GL_ι(R)`. -/
theorem mul_map_derivation_inv_gl {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Derivation k R R)
    (P : GeneralLinearGroup ι R) :
    (P : Matrix ι ι R) * (↑P⁻¹ : Matrix ι ι R).map d =
      -((P : Matrix ι ι R).map d * (↑P⁻¹ : Matrix ι ι R)) := by
  refine mul_map_derivation_of_mul_eq_one d ?_
  exact P.mul_inv

/-- For every `P : SL_n(R)`, the Maurer–Cartan form `d(P) * P⁻¹` is traceless, directly from the
algebraic Jacobi identity `Derivation.leibniz_det`. -/
theorem trace_map_derivation_mul_inv {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R) :
    (P.1.map d * (P⁻¹).1).trace = 0 := by
  have hinv : (P⁻¹).1 = P.1.adjugate := Matrix.SpecialLinearGroup.coe_inv P
  rw [hinv, Matrix.trace_mul_comm, ← Derivation.leibniz_det d P.1, P.2,
    Derivation.map_one_eq_zero]

/-- Algebraic gauge transformation of a connection matrix `A` by `P : SL_n(R)` with respect to a
derivation `d : Derivation k R R`, given by `P A P⁻¹ - d(P) P⁻¹`. -/
def gaugeTransform {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  P.1 * A * (P⁻¹).1 - P.1.map d * (P⁻¹).1

/-- Definitional unfolding of `Matrix.gaugeTransform`. -/
lemma gaugeTransform_def {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) :
    gaugeTransform d P A = P.1 * A * (P⁻¹).1 - P.1.map d * (P⁻¹).1 := by
  unfold gaugeTransform
  rfl

/-- The identity element of `SL_n(R)` acts trivially by gauge transformation. -/
@[simp]
theorem gaugeTransform_one {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (d : Derivation k R R) (A : Matrix (Fin n) (Fin n) R) :
    gaugeTransform d 1 A = A := by
  rw [gaugeTransform_def]
  simp [map_derivation_one]

/-- Left group-action law for algebraic gauge transformations. -/
theorem gaugeTransform_mul {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (d : Derivation k R R) (P Q : SpecialLinearGroup (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) :
    gaugeTransform d (P * Q) A = gaugeTransform d P (gaugeTransform d Q A) := by
  have hQQinv : Q.1 * (Q⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, Q.2, one_smul]
  rw [gaugeTransform_def, gaugeTransform_def, gaugeTransform_def]
  have hcoe : (P * Q).1 = P.1 * Q.1 := Matrix.SpecialLinearGroup.coe_mul P Q
  have hinv_eq : (P * Q)⁻¹ = Q⁻¹ * P⁻¹ := _root_.mul_inv_rev P Q
  have hinv : ((P * Q)⁻¹).1 = (Q⁻¹).1 * (P⁻¹).1 := by
    rw [hinv_eq]
    exact Matrix.SpecialLinearGroup.coe_mul Q⁻¹ P⁻¹
  rw [hcoe, hinv, Derivation.map_matrix_mul]
  calc
    P.1 * Q.1 * A * ((Q⁻¹).1 * (P⁻¹).1) -
        (P.1.map d * Q.1 + P.1 * Q.1.map d) * ((Q⁻¹).1 * (P⁻¹).1)
      = P.1 * Q.1 * A * (Q⁻¹).1 * (P⁻¹).1 -
          (P.1.map d * (Q.1 * (Q⁻¹).1) * (P⁻¹).1 +
            P.1 * Q.1.map d * (Q⁻¹).1 * (P⁻¹).1) := by
        simp only [add_mul, Matrix.mul_assoc]
    _ = P.1 * (Q.1 * A * (Q⁻¹).1 - Q.1.map d * (Q⁻¹).1) * (P⁻¹).1 -
          P.1.map d * (P⁻¹).1 := by
        rw [hQQinv, Matrix.mul_one]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel

/-- Equivalent linear differential form of the gauge transformation equation:
`gaugeTransform d P A = B ↔ P A - d(P) = B P`. -/
theorem gaugeTransform_eq_iff {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R)
    (A B : Matrix (Fin n) (Fin n) R) :
    gaugeTransform d P A = B ↔ P.1 * A - P.1.map d = B * P.1 := by
  have hmul : P.1 * (P⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, P.2, one_smul]
  have hmul' : (P⁻¹).1 * P.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, P.2, one_smul]
  rw [gaugeTransform_def]
  constructor
  · intro h
    rw [← h, sub_mul, Matrix.mul_assoc (P.1 * A), Matrix.mul_assoc (P.1.map d),
      hmul', Matrix.mul_one, Matrix.mul_one]
  · intro h
    calc
      P.1 * A * (P⁻¹).1 - P.1.map d * (P⁻¹).1
        = (P.1 * A - P.1.map d) * (P⁻¹).1 := (sub_mul _ _ _).symm
      _ = (B * P.1) * (P⁻¹).1 := by rw [h]
      _ = B := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- Gauge transformations by `SL_n(R)` preserve the trace of a connection matrix. -/
@[simp]
theorem trace_gaugeTransform {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) :
    (gaugeTransform d P A).trace = A.trace := by
  have hmul : (P⁻¹).1 * P.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, P.2, one_smul]
  rw [gaugeTransform_def, Matrix.trace_sub, trace_map_derivation_mul_inv, sub_zero,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hmul, Matrix.one_mul]

end DerivationAndGauge

/-! ### Section 5: Low-dimensional positive, negative, and differential witnesses -/

section Witnesses

/-- Non-vacuity witness in dimension `2`: `lastRowParabolicSubgroup 2 ℤ` contains a non-identity
matrix. -/
theorem exists_ne_one_mem_lastRowParabolicSubgroup_two :
    ∃ P : SpecialLinearGroup (Fin 2) ℤ, P ∈ lastRowParabolicSubgroup 2 ℤ ∧ P ≠ 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
  have hdet : M.det = 1 := by decide
  let P : SpecialLinearGroup (Fin 2) ℤ := ⟨M, hdet⟩
  refine ⟨P, ?_, ?_⟩
  · rw [mem_lastRowParabolicSubgroup_iff, isLastRowParabolic_iff]
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [P, M]
  · intro h
    have h01 : P.1 0 1 = (1 : SpecialLinearGroup (Fin 2) ℤ).1 0 1 := by rw [h]
    simp [P, M] at h01

/-- Non-vacuity witness in dimension `3`: `lastRowParabolicSubgroup 3 ℤ` contains a non-identity,
non-upper-triangular matrix. -/
theorem exists_ne_one_mem_lastRowParabolicSubgroup_three :
    ∃ P : SpecialLinearGroup (Fin 3) ℤ,
      P ∈ lastRowParabolicSubgroup 3 ℤ ∧ P ≠ 1 ∧ P.1 1 0 ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 2; 1, 0, 3; 0, 0, 1]
  have hdet : M.det = 1 := by decide
  let P : SpecialLinearGroup (Fin 3) ℤ := ⟨M, hdet⟩
  refine ⟨P, ?_, ?_, by simp [P, M]⟩
  · rw [mem_lastRowParabolicSubgroup_iff, isLastRowParabolic_iff]
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [P, M]
  · intro h
    have h10 : P.1 1 0 = (1 : SpecialLinearGroup (Fin 3) ℤ).1 1 0 := by rw [h]
    simp [P, M] at h10

/-- Negative witness in dimension `2`: the rotation matrix `!![0, -1; 1, 0] ∈ SL_2(ℤ)` does not
belong to `lastRowParabolicSubgroup 2 ℤ`. -/
theorem exists_not_mem_lastRowParabolicSubgroup_two :
    ∃ P : SpecialLinearGroup (Fin 2) ℤ, P ∉ lastRowParabolicSubgroup 2 ℤ := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
  have hdet : M.det = 1 := by decide
  refine ⟨⟨M, hdet⟩, fun h ↦ ?_⟩
  have h10 := h 1 0 rfl (by decide)
  simp [M] at h10

/-- Non-vacuity witness in dimension `2`: there exists a nonzero last-column curvature matrix. -/
theorem exists_ne_zero_isLastColCurvature_two :
    ∃ F : Matrix (Fin 2) (Fin 2) ℤ, IsLastColCurvature F ∧ F ≠ 0 := by
  let F : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all [F]
  · intro i hi
    fin_cases i <;> simp_all [F]
  · intro h
    have h01 : F 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by rw [h]
    simp [F] at h01

/-- Non-vacuity witness in dimension `3`: there exists a nonzero last-column curvature matrix. -/
theorem exists_ne_zero_isLastColCurvature_three :
    ∃ F : Matrix (Fin 3) (Fin 3) ℤ, IsLastColCurvature F ∧ F ≠ 0 := by
  let F : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 2; 0, 0, 0]
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all [F]
  · intro i hi
    fin_cases i <;> simp_all [F]
  · intro h
    have h02 : F 0 2 = (0 : Matrix (Fin 3) (Fin 3) ℤ) 0 2 := by rw [h]
    simp [F] at h02

/-- Negative witness in dimension `2`: the traceless diagonal matrix `!![1, 0; 0, -1]` is not a
last-column curvature matrix. -/
theorem exists_not_isLastColCurvature_two :
    ∃ F : Matrix (Fin 2) (Fin 2) ℤ, F.trace = 0 ∧ ¬ IsLastColCurvature F := by
  let F : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
  refine ⟨F, by simp [F, Matrix.trace, Fin.sum_univ_two], fun h ↦ ?_⟩
  have h00 := h.1 0 0 (by decide)
  simp [F] at h00

/-- Nonzero-derivation witness for `Matrix.gaugeTransform`: over `ℤ[X]` with the polynomial
derivative `d/dX`, the unipotent matrix `P = !![1, X; 0, 1] ∈ SL_2(ℤ[X])` maps `A = 0` to a
nonzero traceless connection distinct from pure conjugation `P A P⁻¹ = 0`. -/
theorem exists_gaugeTransform_ne_conj_poly :
    ∃ (d : Derivation ℤ ℤ[X] ℤ[X]) (P : SpecialLinearGroup (Fin 2) ℤ[X])
      (A : Matrix (Fin 2) (Fin 2) ℤ[X]),
      d ≠ 0 ∧ gaugeTransform d P A ≠ P.1 * A * (P⁻¹).1 ∧
        (gaugeTransform d P A).trace = A.trace := by
  let d : Derivation ℤ ℤ[X] ℤ[X] := Polynomial.derivative'
  let M : Matrix (Fin 2) (Fin 2) ℤ[X] := !![1, X; 0, 1]
  have hdet : M.det = 1 := by simp [M, Matrix.det_fin_two]
  let P : SpecialLinearGroup (Fin 2) ℤ[X] := ⟨M, hdet⟩
  refine ⟨d, P, 0, ?_, ?_, trace_gaugeTransform d P 0⟩
  · intro hd
    have hx : d X = (0 : Derivation ℤ ℤ[X] ℤ[X]) X := by rw [hd]
    simp [d] at hx
  · intro h
    rw [gaugeTransform_def, sub_eq_self] at h
    have h01 : (P.1.map d * (P⁻¹).1) 0 1 = 0 := by rw [h]; rfl
    have hinv : (P⁻¹).1 = !![1, -X; 0, 1] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, M, Matrix.adjugate_fin_two]
    rw [hinv] at h01
    simp [P, M, d, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit `2 × 2` form of `Matrix.parabolicCompanion`. -/
theorem parabolicCompanion_two {R : Type*} [Ring R] (a b : R) :
    parabolicCompanion ![a, b] = !![0, b; 1, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `3 × 3` form of `Matrix.parabolicCompanion`. -/
theorem parabolicCompanion_three {R : Type*} [Ring R] (a b c : R) :
    parabolicCompanion ![a, b, c] = !![0, 0, c; 1, 0, b; 0, 1, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Witnesses

end Matrix
