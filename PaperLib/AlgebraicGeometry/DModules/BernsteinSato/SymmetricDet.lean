module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.SymmetricDet.CayleyCapelli

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Kimura's Theorem for the Bernstein–Sato Polynomial of Generic Symmetric Determinants

This module completes the proof of Kimura's theorem over every characteristic-zero
field `K`: for every `n : ℕ`, the Bernstein–Sato polynomial of the determinant
`WeylAlgebra.genericSymDet K n` of the generic `n × n` symmetric matrix in
`MvPolynomial (Sym2 (Fin n)) K` equals

`WeylAlgebra.symDetBPoly K n = ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C ((j + 2) / 2))`.

Upper divisibility (`bernsteinSatoPolynomial ∣ symDetBPoly`) is proved in
`PaperLib.AlgebraicGeometry.DModules.BernsteinSato.SymmetricDet.CayleyCapelli`. Here we prove
the sharp lower divisibility (`symDetBPoly ∣ b` for every `b ∈ bernsteinSatoIdeal`) by constructing
a purely algebraic Cholesky–Gamma functional `Ψ_n` on the Laurent–polynomial algebra over
`RatFunc K` in the lower-triangular Cholesky coordinates `L` (`Φ(L) = L Lᵀ`). Using
one-dimensional algebraic integration by parts in each Cholesky variable together with the
divergence-free Piola identity for the adjugate of the triangular Cholesky Jacobian `J = ∂Φ/∂L`, we
show that `Ψ_n` intertwines every partial derivative `D_{ij}` on `ParametricFsModule` with scalar
multiplication by `δ_{ij}`. Passing through the trace-twisted formal adjoint reduces any functional
equation `P • fsShiftGen = b • fsGen` with `P ∈ parametricSubalgebra` to a polynomial expectation
divisible by `symDetBPoly K n`, establishing exact equality.

## Main declarations

- `WeylAlgebra.symDetBPoly_dvd_of_mem_bernsteinSatoIdeal`: lower divisibility — every polynomial in
  `bernsteinSatoIdeal K (Sym2 (Fin n)) (genericSymDet K n)` is divisible by `symDetBPoly K n`.
- `WeylAlgebra.bernsteinSatoIdeal_genericSymDet`: exact ideal identity
  `bernsteinSatoIdeal K (Sym2 (Fin n)) (genericSymDet K n) = Ideal.span {symDetBPoly K n}`.
- `WeylAlgebra.bernsteinSatoPolynomial_genericSymDet`: **Kimura's theorem** —
  `bernsteinSatoPolynomial K (Sym2 (Fin n)) (genericSymDet K n) = symDetBPoly K n`.
- `WeylAlgebra.bernsteinSatoPolynomial_genericSymDet_zero`,
  `WeylAlgebra.bernsteinSatoPolynomial_genericSymDet_one`,
  `WeylAlgebra.bernsteinSatoPolynomial_genericSymDet_two`: explicit specializations for
  `n = 0, 1, 2`.
- `WeylAlgebra.exists_nontrivial_bernsteinSatoIdeal_genericSymDet_mem_and_notMem`: explicit
  membership and non-membership example over `ℚ` for `n = 2`.
-/

public section

open scoped Polynomial Matrix

namespace WeylAlgebra

section CholeskyGammaFunctional

/-! ### Lower-triangular Cholesky coordinates and the algebraic Cholesky–Gamma functional -/

private abbrev StrictLowerIdx (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

private abbrev LowerIdx (n : ℕ) := {p : Fin n × Fin n // p.2 ≤ p.1}

private abbrev CholeskyMon (n : ℕ) := (Fin n → ℤ) × (StrictLowerIdx n → ℕ)

private abbrev CholeskyAlg (K : Type*) [Field K] (n : ℕ) :=
  AddMonoidAlgebra (RatFunc K) (CholeskyMon n)

private def lowerIdxEquivSym2 (n : ℕ) : LowerIdx n ≃ Sym2 (Fin n) where
  toFun p := s(p.1.1, p.1.2)
  invFun := Sym2.lift ⟨fun i j ↦
      if h : j ≤ i then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩,
    fun i j ↦ by
      by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
      · have hij : i = j := le_antisymm h2 h1; subst hij; simp
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (le_total i j) (by simp [h1, h2])⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hji⟩; simp [hji]
  right_inv u := by
    induction u using Sym2.ind with
    | _ i j => by_cases h : j ≤ i <;> simp [h, Sym2.eq_swap]

private lemma lowerIdxEquivSym2_apply (n : ℕ) (p : LowerIdx n) :
    lowerIdxEquivSym2 n p = s(p.1.1, p.1.2) := rfl

private lemma lowerIdx_isDiag_iff {n : ℕ} (p : LowerIdx n) :
    (lowerIdxEquivSym2 n p).IsDiag ↔ p.1.1 = p.1.2 := by
  simp [lowerIdxEquivSym2_apply]

private noncomputable def cholT (K : Type*) [Field K] {n : ℕ} (i : Fin n) : CholeskyAlg K n :=
  AddMonoidAlgebra.single (Pi.single i 1, 0) 1

private noncomputable def cholTInv (K : Type*) [Field K] {n : ℕ} (i : Fin n) : CholeskyAlg K n :=
  AddMonoidAlgebra.single (Pi.single i (-1), 0) 1

private noncomputable def cholU (K : Type*) [Field K] {n : ℕ} (e : StrictLowerIdx n) :
    CholeskyAlg K n :=
  AddMonoidAlgebra.single (0, Pi.single e 1) 1

private noncomputable def cholVar (K : Type*) [Field K] {n : ℕ} (p : LowerIdx n) :
    CholeskyAlg K n :=
  if h : p.1.2 < p.1.1 then cholU K ⟨p.1, h⟩ else cholT K p.1.1

private lemma cholT_mul_cholTInv (K : Type*) [Field K] {n : ℕ} (i : Fin n) :
    cholT K i * cholTInv K i = 1 := by
  rw [cholT, cholTInv, AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : ((Pi.single i (1 : ℤ), (0 : StrictLowerIdx n → ℕ)) : CholeskyMon n) +
      (Pi.single i (-1 : ℤ), 0) = 0 := by
    ext j
    · by_cases hj : j = i <;> simp [hj]
    · simp
  rw [h0]; rfl

private lemma cholT_isUnit (K : Type*) [Field K] {n : ℕ} (i : Fin n) : IsUnit (cholT K i) :=
  IsUnit.of_mul_eq_one _ (cholT_mul_cholTInv K i)

private noncomputable def cholDerivT (K : Type*) [Field K] {n : ℕ} (i : Fin n) :
    Derivation (RatFunc K) (CholeskyAlg K n) (CholeskyAlg K n) where
  toLinearMap :=
    (Finsupp.lsum (RatFunc K) fun m : CholeskyMon n ↦
      LinearMap.smulRight (LinearMap.id (R := RatFunc K))
        (AddMonoidAlgebra.single (m.1 - Pi.single i 1, m.2) (m.1 i : RatFunc K))).comp
      (AddMonoidAlgebra.coeffLinearEquiv (RatFunc K)).toLinearMap
  map_one_eq_zero' := by
    change (Finsupp.lsum (RatFunc K) _)
      (AddMonoidAlgebra.single (0 : CholeskyMon n) (1 : RatFunc K)).coeff = 0
    simp
  leibniz' f g := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [map_add, add_mul, mul_add, smul_eq_mul, ih₁, ih₂]; ring
    | single m₁ c₁ =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ ih₁ ih₂ => simp only [map_add, mul_add, smul_eq_mul, ih₁, ih₂]; ring
      | single m₂ c₂ =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.coeff_single, Finsupp.lsum_single, LinearMap.smulRight_apply,
          LinearMap.id_apply, AddMonoidAlgebra.smul_single, smul_eq_mul,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
        have h1 : (m₁.1 + m₂.1 - Pi.single i 1, m₁.2 + m₂.2) =
            (m₁.1, m₁.2) + (m₂.1 - Pi.single i 1, m₂.2) := by ext j <;> simp [add_sub_assoc]
        have h2 : (m₁.1 + m₂.1 - Pi.single i 1, m₁.2 + m₂.2) =
            (m₂.1, m₂.2) + (m₁.1 - Pi.single i 1, m₁.2) := by
          ext j
          · change m₁.1 j + m₂.1 j - (Pi.single i (1 : ℤ) : Fin n → ℤ) j =
              m₂.1 j + (m₁.1 j - (Pi.single i (1 : ℤ) : Fin n → ℤ) j)
            omega
          · simp [add_comm]
        rw [← h1, ← h2, ← AddMonoidAlgebra.single_add]; congr 1; ring

private noncomputable def cholDerivU (K : Type*) [Field K] {n : ℕ} (e : StrictLowerIdx n) :
    Derivation (RatFunc K) (CholeskyAlg K n) (CholeskyAlg K n) where
  toLinearMap :=
    (Finsupp.lsum (RatFunc K) fun m : CholeskyMon n ↦
      LinearMap.smulRight (LinearMap.id (R := RatFunc K))
        (if m.2 e = 0 then 0
         else AddMonoidAlgebra.single (m.1, Function.update m.2 e (m.2 e - 1))
          (m.2 e : RatFunc K))).comp
      (AddMonoidAlgebra.coeffLinearEquiv (RatFunc K)).toLinearMap
  map_one_eq_zero' := by
    change (Finsupp.lsum (RatFunc K) _)
      (AddMonoidAlgebra.single (0 : CholeskyMon n) (1 : RatFunc K)).coeff = 0
    simp
  leibniz' f g := by
    have hupd : ∀ (a b : CholeskyMon n), b.2 e ≠ 0 →
        (a.1 + b.1, Function.update (a.2 + b.2) e (a.2 e + b.2 e - 1)) =
          a + (b.1, Function.update b.2 e (b.2 e - 1)) := fun a b hb ↦ by
      ext j
      · rfl
      · by_cases hj : j = e
        · subst hj; simp; omega
        · simp [hj]
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [map_add, add_mul, mul_add, smul_eq_mul, ih₁, ih₂]; ring
    | single m₁ c₁ =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ ih₁ ih₂ => simp only [map_add, mul_add, smul_eq_mul, ih₁, ih₂]; ring
      | single m₂ c₂ =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.coeff_single, Finsupp.lsum_single, LinearMap.smulRight_apply,
          LinearMap.id_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, Nat.cast_add]
        by_cases h1 : m₁.2 e = 0 <;> by_cases h2 : m₂.2 e = 0
        · simp [h1, h2]
        · have hu := hupd m₁ m₂ h2; rw [h1, zero_add] at hu
          simp only [h1, h2, ↓reduceIte, AddMonoidAlgebra.smul_single, smul_zero, mul_zero,
            add_zero, AddMonoidAlgebra.single_mul_single, Nat.cast_zero, zero_add, smul_eq_mul, hu]
          congr 1; ring
        · have hu : (m₁.1 + m₂.1, Function.update (m₁.2 + m₂.2) e (m₁.2 e - 1)) =
              m₂ + (m₁.1, Function.update m₁.2 e (m₁.2 e - 1)) := by
            have := hupd m₂ m₁ h1
            rwa [h2, zero_add, add_comm m₂.1, add_comm m₂.2] at this
          simp only [h1, h2, ↓reduceIte, AddMonoidAlgebra.smul_single, smul_zero, mul_zero,
            zero_add, AddMonoidAlgebra.single_mul_single, Nat.cast_zero, add_zero, smul_eq_mul, hu]
          congr 1; ring
        · have hne : m₁.2 e + m₂.2 e ≠ 0 := by omega
          have hu2 : (m₁.1 + m₂.1, Function.update (m₁.2 + m₂.2) e (m₁.2 e + m₂.2 e - 1)) =
              m₂ + (m₁.1, Function.update m₁.2 e (m₁.2 e - 1)) := by
            rw [add_comm m₁.1, add_comm m₁.2, add_comm (m₁.2 e)]; exact hupd m₂ m₁ h1
          simp only [hne, h1, h2, ↓reduceIte, AddMonoidAlgebra.smul_single, smul_eq_mul,
            AddMonoidAlgebra.single_mul_single, ← hupd m₁ m₂ h2, ← hu2,
            ← AddMonoidAlgebra.single_add]
          congr 1; ring

private noncomputable def cholDeriv (K : Type*) [Field K] {n : ℕ} (p : LowerIdx n) :
    Derivation (RatFunc K) (CholeskyAlg K n) (CholeskyAlg K n) :=
  if h : p.1.2 < p.1.1 then cholDerivU K ⟨p.1, h⟩ else cholDerivT K p.1.1

private lemma cholDerivT_single (K : Type*) [Field K] {n : ℕ} (i : Fin n) (m : CholeskyMon n)
    (c : RatFunc K) :
    cholDerivT K i (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (m.1 - Pi.single i 1, m.2) (c * (m.1 i : RatFunc K)) := by
  change (Finsupp.lsum (RatFunc K) _) (AddMonoidAlgebra.single m c).coeff = _
  simp [AddMonoidAlgebra.smul_single]

private lemma cholDerivU_single (K : Type*) [Field K] {n : ℕ} (e : StrictLowerIdx n)
    (m : CholeskyMon n) (c : RatFunc K) :
    cholDerivU K e (AddMonoidAlgebra.single m c) =
      if m.2 e = 0 then 0
      else AddMonoidAlgebra.single (m.1, Function.update m.2 e (m.2 e - 1))
        (c * (m.2 e : RatFunc K)) := by
  change (Finsupp.lsum (RatFunc K) _) (AddMonoidAlgebra.single m c).coeff = _
  split_ifs with h <;> simp [h, AddMonoidAlgebra.smul_single]

private lemma cholDerivT_cholT (K : Type*) [Field K] {n : ℕ} (i j : Fin n) :
    cholDerivT K i (cholT K j) = if i = j then 1 else 0 := by
  rw [cholT, cholDerivT_single]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, Pi.single_eq_same, sub_self, Int.cast_one, mul_one]; rfl
  · simp [h]

private lemma cholDerivT_cholU (K : Type*) [Field K] {n : ℕ} (i : Fin n) (e : StrictLowerIdx n) :
    cholDerivT K i (cholU K e) = 0 := by
  rw [cholU, cholDerivT_single]; simp

private lemma cholDerivU_cholT (K : Type*) [Field K] {n : ℕ} (e : StrictLowerIdx n) (i : Fin n) :
    cholDerivU K e (cholT K i) = 0 := by
  rw [cholT, cholDerivU_single]; simp

private lemma cholDerivU_cholU (K : Type*) [Field K] {n : ℕ} (e₁ e₂ : StrictLowerIdx n) :
    cholDerivU K e₁ (cholU K e₂) = if e₁ = e₂ then 1 else 0 := by
  rw [cholU, cholDerivU_single]
  by_cases h : e₁ = e₂
  · subst h
    have h0 : Function.update (Pi.single e₁ 1) e₁ (1 - 1) = (0 : StrictLowerIdx n → ℕ) := by
      ext x; by_cases hx : x = e₁ <;> simp [hx]
    simp only [↓reduceIte, Pi.single_eq_same, Nat.one_ne_zero, h0, Nat.cast_one, mul_one]; rfl
  · simp [h]

private lemma cholDeriv_cholVar (K : Type*) [Field K] {n : ℕ} (p q : LowerIdx n) :
    cholDeriv K p (cholVar K q) = if p = q then 1 else 0 := by
  rw [cholDeriv, cholVar]
  by_cases hp : p.1.2 < p.1.1 <;> by_cases hq : q.1.2 < q.1.1
  · simp only [hp, hq, ↓reduceDIte, cholDerivU_cholU]
    have hiff : (⟨p.1, hp⟩ : StrictLowerIdx n) = ⟨q.1, hq⟩ ↔ p = q :=
      ⟨fun h ↦ Subtype.ext (congrArg (fun x : StrictLowerIdx n ↦ x.1) h),
       fun h ↦ Subtype.ext (congrArg (fun x : LowerIdx n ↦ x.1) h)⟩
    simp [hiff]
  · simp only [hp, hq, ↓reduceDIte, cholDerivU_cholT]
    have hne : p ≠ q := fun h ↦ hq (h ▸ hp)
    simp [hne]
  · simp only [hp, hq, ↓reduceDIte, cholDerivT_cholU]
    have hne : p ≠ q := fun h ↦ hp (h ▸ hq)
    simp [hne]
  · simp only [hp, hq, ↓reduceDIte, cholDerivT_cholT]
    have hpe : p.1.2 = p.1.1 := le_antisymm p.2 (not_lt.mp hp)
    have hqe : q.1.2 = q.1.1 := le_antisymm q.2 (not_lt.mp hq)
    have hiff : p.1.1 = q.1.1 ↔ p = q := ⟨fun h ↦ Subtype.ext (Prod.ext h (by omega)),
      fun h ↦ congrArg (fun x : LowerIdx n ↦ x.1.1) h⟩
    simp [hiff]

private lemma cholDeriv_comm (K : Type*) [Field K] {n : ℕ} (p q : LowerIdx n)
    (H : CholeskyAlg K n) :
    cholDeriv K p (cholDeriv K q H) = cholDeriv K q (cholDeriv K p H) := by
  induction H using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | single m c =>
    rw [cholDeriv, cholDeriv]
    by_cases hp : p.1.2 < p.1.1 <;> by_cases hq : q.1.2 < q.1.1
    · simp only [hp, hq, ↓reduceDIte]
      generalize (⟨p.1, hp⟩ : StrictLowerIdx n) = ep
      generalize (⟨q.1, hq⟩ : StrictLowerIdx n) = eq'
      by_cases he : ep = eq'
      · rw [he]
      · rw [cholDerivU_single, cholDerivU_single]
        by_cases hq0 : m.2 eq' = 0 <;> by_cases hp0 : m.2 ep = 0
        · simp [hq0, hp0]
        · simp only [hq0, hp0, ↓reduceIte, map_zero, cholDerivU_single]
          simp [Function.update_of_ne (Ne.symm he), hq0]
        · simp only [hq0, hp0, ↓reduceIte, map_zero, cholDerivU_single]
          simp [Function.update_of_ne he, hp0]
        · simp only [hq0, hp0, ↓reduceIte, cholDerivU_single]
          rw [Function.update_of_ne he, Function.update_of_ne (Ne.symm he)]
          simp only [hp0, hq0, ↓reduceIte, Function.update_comm he]
          congr 1; ring
    · simp only [hp, hq, ↓reduceDIte, cholDerivU_single, cholDerivT_single]
      by_cases hp0 : m.2 ⟨p.1, hp⟩ = 0
      · simp [hp0]
      · simp only [hp0, ↓reduceIte, cholDerivT_single]; congr 1; ring
    · simp only [hp, hq, ↓reduceDIte, cholDerivT_single, cholDerivU_single]
      by_cases hq0 : m.2 ⟨q.1, hq⟩ = 0
      · simp [hq0]
      · simp only [hq0, ↓reduceIte, cholDerivT_single]; congr 1; ring
    · simp only [hp, hq, ↓reduceDIte, cholDerivT_single]
      by_cases hij : p.1.1 = q.1.1
      · rw [hij]
      · have hsub : m.1 - Pi.single q.1.1 1 - Pi.single p.1.1 1 =
            m.1 - Pi.single p.1.1 1 - Pi.single q.1.1 1 := sub_right_comm _ _ _
        simp only [Pi.sub_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij),
          sub_zero, hsub]
        congr 1; ring

/-! ### Cholesky map `Φ(L) = L Lᵀ`, triangular Jacobian, and Piola's identity -/

private noncomputable def cholMat (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (CholeskyAlg K n) :=
  Matrix.of fun i j ↦ if h : j ≤ i then cholVar K ⟨(i, j), h⟩ else 0

private lemma cholMat_isLowerTriangular (K : Type*) [Field K] (n : ℕ) :
    (cholMat K n).IsLowerTriangular := fun i j (hij : i < j) ↦ by
  simp [cholMat, not_le.mpr hij]

private lemma cholMat_diag (K : Type*) [Field K] (n : ℕ) (i : Fin n) :
    cholMat K n i i = cholT K i := by
  simp [cholMat, cholVar]

private lemma cholMat_det (K : Type*) [Field K] (n : ℕ) :
    (cholMat K n).det = ∏ i : Fin n, cholT K i := by
  rw [Matrix.det_of_isLowerTriangular (cholMat K n) (cholMat_isLowerTriangular K n)]
  exact Finset.prod_congr rfl fun i _ ↦ cholMat_diag K n i

private noncomputable def cholPhiMat (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (CholeskyAlg K n) :=
  cholMat K n * (cholMat K n)ᵀ

private lemma cholPhiMat_isSymm (K : Type*) [Field K] (n : ℕ) : (cholPhiMat K n).IsSymm := by
  rw [Matrix.IsSymm, cholPhiMat, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma cholPhiMat_det (K : Type*) [Field K] (n : ℕ) :
    (cholPhiMat K n).det = ∏ i : Fin n, cholT K i ^ 2 := by
  rw [cholPhiMat, Matrix.det_mul, Matrix.det_transpose, cholMat_det, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (sq _).symm

private noncomputable def cholAlgHom (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial (Sym2 (Fin n)) (RatFunc K) →ₐ[RatFunc K] CholeskyAlg K n :=
  MvPolynomial.aeval (Sym2.lift ⟨cholPhiMat K n, fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (cholPhiMat_isSymm K n) j) i⟩)

private lemma cholAlgHom_X (K : Type*) [Field K] (n : ℕ) (i j : Fin n) :
    cholAlgHom K n (MvPolynomial.X s(i, j)) = cholPhiMat K n i j := by
  simp [cholAlgHom]

private lemma cholAlgHom_genericSymDet (K : Type*) [Field K] (n : ℕ) :
    cholAlgHom K n (MvPolynomial.map (algebraMap K (RatFunc K)) (genericSymDet K n)) =
      ∏ i : Fin n, cholT K i ^ 2 := by
  rw [map_genericSymDet, cholAlgHom, aeval_genericSymDet (cholPhiMat_isSymm K n), cholPhiMat_det]

private lemma isUnit_cholAlgHom_genericSymDet (K : Type*) [Field K] (n : ℕ) :
    IsUnit (cholAlgHom K n (MvPolynomial.map (algebraMap K (RatFunc K)) (genericSymDet K n))) := by
  rw [cholAlgHom_genericSymDet]
  exact IsUnit.prod_univ_iff.mpr fun i ↦ (cholT_isUnit K i).pow 2

private noncomputable def cholLocAlgHom (K : Type*) [Field K] (n : ℕ) :
    Localization.Away
        (MvPolynomial.map (algebraMap K (RatFunc K)) (genericSymDet K n)) →ₐ[RatFunc K]
      CholeskyAlg K n :=
  IsLocalization.Away.liftAlgHom
    (x := MvPolynomial.map (algebraMap K (RatFunc K)) (genericSymDet K n))
    (f := cholAlgHom K n) (isUnit_cholAlgHom_genericSymDet K n)

private lemma cholLocAlgHom_algebraMap (K : Type*) [Field K] (n : ℕ)
    (p : MvPolynomial (Sym2 (Fin n)) (RatFunc K)) :
    cholLocAlgHom K n (algebraMap _ _ p) = cholAlgHom K n p :=
  IsLocalization.Away.lift_eq _ (isUnit_cholAlgHom_genericSymDet K n) p

private noncomputable def cholJac (K : Type*) [Field K] (n : ℕ) :
    Matrix (LowerIdx n) (LowerIdx n) (CholeskyAlg K n) :=
  Matrix.of fun α β ↦ cholDeriv K β (cholPhiMat K n α.1.1 α.1.2)

private lemma cholDeriv_cholPhiMat (K : Type*) [Field K] (n : ℕ) (i j : Fin n) (β : LowerIdx n) :
    cholDeriv K β (cholPhiMat K n i j) =
      (if β.1.1 = i then cholMat K n j β.1.2 else 0) +
      (if β.1.1 = j then cholMat K n i β.1.2 else 0) := by
  rw [cholPhiMat, Matrix.mul_apply, map_sum]
  have hterm : ∀ k : Fin n, cholDeriv K β (cholMat K n i k * (cholMat K n)ᵀ k j) =
      (if β.1.1 = i ∧ β.1.2 = k then cholMat K n j k else 0) +
      (if β.1.1 = j ∧ β.1.2 = k then cholMat K n i k else 0) := fun k ↦ by
    rw [Matrix.transpose_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hL : ∀ a : Fin n, cholDeriv K β (cholMat K n a k) =
        if β.1.1 = a ∧ β.1.2 = k then 1 else 0 := fun a ↦ by
      simp only [cholMat, Matrix.of_apply]
      by_cases hka : k ≤ a
      · simp only [hka, ↓reduceDIte, cholDeriv_cholVar]
        have hiff : β = ⟨(a, k), hka⟩ ↔ β.1.1 = a ∧ β.1.2 = k :=
          ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
           fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2)⟩
        simp [hiff]
      · simp only [hka, ↓reduceDIte, map_zero]
        have hne : ¬ (β.1.1 = a ∧ β.1.2 = k) := fun ⟨h1, h2⟩ ↦ hka (h1 ▸ h2 ▸ β.2)
        simp [hne]
    rw [hL i, hL j]; split_ifs <;> simp [add_comm]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1 <;>
  · rw [Finset.sum_eq_single β.1.2 (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma cholJac_det (K : Type*) [Field K] (n : ℕ) :
    (cholJac K n).det =
      ((2 : RatFunc K) ^ n) • ∏ i : Fin n, cholT K i ^ (n - i.val) := by
  let leq : LinearOrder (LowerIdx n) := LinearOrder.lift'
    (fun p : LowerIdx n ↦ toLex (p.1.2, p.1.1))
    (fun p q h ↦ by
      have h1 : (p.1.2, p.1.1) = (q.1.2, q.1.1) := ofLex.congr_arg h
      exact Subtype.ext (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)))
  have hlower : ∀ α β : LowerIdx n, @LT.lt _ leq.toLT α β → cholJac K n α β = 0 := by
    intro α β hlt
    have hlt' : (α.1.2 < β.1.2) ∨ (α.1.2 = β.1.2 ∧ α.1.1 < β.1.1) := by
      have hlex : toLex (α.1.2, α.1.1) < toLex (β.1.2, β.1.1) := hlt
      exact Prod.Lex.lt_iff.mp hlex
    rw [cholJac, Matrix.of_apply, cholDeriv_cholPhiMat]
    have h1 : (if β.1.1 = α.1.1 then cholMat K n α.1.2 β.1.2 else 0) = 0 := by
      split_ifs with h
      · rcases hlt' with hcol | ⟨_, hrow⟩
        · simp [cholMat, not_le.mpr hcol]
        · exact absurd h (ne_of_gt hrow)
      · rfl
    have h2 : (if β.1.1 = α.1.2 then cholMat K n α.1.1 β.1.2 else 0) = 0 := by
      split_ifs with h
      · rcases hlt' with hcol | ⟨hcol, hrow⟩
        · exact absurd (le_trans β.2 (le_of_eq h)) (not_le.mpr hcol)
        · have hα2 : α.1.2 ≤ α.1.1 := α.2
          have hβ2 : β.1.2 ≤ β.1.1 := β.2
          omega
      · rfl
    rw [h1, h2, add_zero]
  have hdet : (cholJac K n).det = ∏ α : LowerIdx n, cholJac K n α α := by
    let _ : LinearOrder (LowerIdx n) := leq
    exact Matrix.det_of_isLowerTriangular (cholJac K n) hlower
  have hdiag : ∀ α : LowerIdx n, cholJac K n α α =
      (if α.1.1 = α.1.2 then (2 : RatFunc K) • cholT K α.1.2 else cholT K α.1.2) := fun α ↦ by
    rw [cholJac, Matrix.of_apply, cholDeriv_cholPhiMat]
    by_cases h : α.1.1 = α.1.2
    · simp [h, cholMat_diag, two_smul]
    · simp [h, cholMat_diag]
  rw [hdet]; simp_rw [hdiag]
  have hsplit : (∏ α : LowerIdx n, if α.1.1 = α.1.2 then (2 : RatFunc K) • cholT K α.1.2
        else cholT K α.1.2) =
      (∏ α : LowerIdx n, if α.1.1 = α.1.2 then (2 : RatFunc K) else 1) •
        ∏ α : LowerIdx n, cholT K α.1.2 := by
    have hpt : ∀ α : LowerIdx n,
        (if α.1.1 = α.1.2 then (2 : RatFunc K) • cholT K α.1.2 else cholT K α.1.2) =
        algebraMap (RatFunc K) (CholeskyAlg K n) (if α.1.1 = α.1.2 then 2 else 1) *
          cholT K α.1.2 := fun α ↦ by
      by_cases h : α.1.1 = α.1.2
      · simp [h, Algebra.smul_def]
      · simp only [h, ↓reduceIte, map_one, one_mul]
    simp_rw [hpt, Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def]
  have hpow2 : (∏ α : LowerIdx n, if α.1.1 = α.1.2 then (2 : RatFunc K) else 1) =
      (2 : RatFunc K) ^ n := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter fun α : LowerIdx n ↦ α.1.1 = α.1.2).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun α _ ↦ α.1.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ ?_) (fun i _ ↦ ⟨⟨(i, i), le_rfl⟩, by simp, rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Subtype.ext (Prod.ext hab (by omega))
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hpowT : (∏ α : LowerIdx n, cholT K α.1.2) = ∏ i : Fin n, cholT K i ^ (n - i.val) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun α : LowerIdx n ↦ α.1.2)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2], Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter fun α : LowerIdx n ↦ α.1.2 = i).card =
        (Finset.Ico i.val n).card :=
      Finset.card_bij (fun α _ ↦ α.1.1.val)
        (fun α hα ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hα).2 ▸ α.2, α.1.1.isLt⟩)
        (fun a ha b hb hab ↦ Subtype.ext (Prod.ext (Fin.ext hab)
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)))
        (fun k hk ↦ ⟨⟨(⟨k, (Finset.mem_Ico.mp hk).2⟩, i), (Finset.mem_Ico.mp hk).1⟩, by simp, rfl⟩)
    rw [hcard, Nat.card_Ico]
  rw [hsplit, hpow2, hpowT]

private lemma isUnit_cholJac_det (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    IsUnit (cholJac K n).det := by
  rw [cholJac_det, Algebra.smul_def]
  exact ((IsUnit.mk0 ((2 : RatFunc K) ^ n) (pow_ne_zero n (by norm_num))).map _).mul
    (IsUnit.prod_univ_iff.mpr fun i ↦ (cholT_isUnit K i).pow _)

private lemma cholDeriv_prod {K : Type*} [Field K] {n : ℕ} {ι : Type*} [DecidableEq ι]
    (d : Derivation (RatFunc K) (CholeskyAlg K n) (CholeskyAlg K n))
    (s : Finset ι) (f : ι → CholeskyAlg K n) :
    d (∏ i ∈ s, f i) = ∑ i ∈ s, d (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (∏ x ∈ s, f x), add_comm,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h : a = i ↦ ha (h ▸ hi)), Finset.prod_insert (by simp [ha]),
      mul_left_comm]

private lemma cholDeriv_prod_cholT_pow (K : Type*) [Field K] (n : ℕ) (e : Fin n → ℕ)
    (he : ∀ i, 0 < e i) (β : LowerIdx n) :
    cholDeriv K β (∏ i : Fin n, cholT K i ^ e i) =
      if β.1.2 < β.1.1 then 0
      else (e β.1.1 : RatFunc K) • (cholTInv K β.1.1 * ∏ i : Fin n, cholT K i ^ e i) := by
  rw [cholDeriv_prod]
  split_ifs with hlt
  · simp [Derivation.leibniz_pow, cholDeriv, hlt, cholDerivU_cholT]
  · have hterm : ∀ i : Fin n, cholDeriv K β (cholT K i ^ e i) =
        if i = β.1.1 then (e i : RatFunc K) • (cholTInv K i * cholT K i ^ e i) else 0 := fun i ↦ by
      rw [Derivation.leibniz_pow, cholDeriv]; simp only [hlt, ↓reduceDIte, cholDerivT_cholT]
      by_cases hi : i = β.1.1
      · have hpow : cholT K i ^ (e i - 1) = cholTInv K i * cholT K i ^ e i := by
          have := he i
          conv_rhs => rw [show e i = (e i - 1) + 1 by omega, pow_succ']
          rw [← mul_assoc, mul_comm (cholTInv K i), cholT_mul_cholTInv, one_mul]
        simp only [hi, ↓reduceIte, smul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul (RatFunc K)]
        rw [← hi, hpow]
      · simp [hi, Ne.symm hi]
    simp_rw [hterm]
    rw [Finset.sum_eq_single β.1.1 (fun i _ hi ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, smul_mul_assoc, mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ cholT K i ^ e i) (Finset.mem_univ β.1.1)]

private lemma cholDeriv_cholJac_det (K : Type*) [Field K] (n : ℕ) (β : LowerIdx n) :
    cholDeriv K β (cholJac K n).det =
      if β.1.2 < β.1.1 then 0
      else ((n - β.1.1.val : ℕ) : RatFunc K) • (cholTInv K β.1.1 * (cholJac K n).det) := by
  rw [cholJac_det, Derivation.map_smul, cholDeriv_prod_cholT_pow K n (fun i ↦ n - i.val)
    (fun i ↦ Nat.sub_pos_of_lt i.isLt)]
  split_ifs <;> simp [smul_comm ((2 : RatFunc K) ^ n)]

private lemma cholDeriv_cholDet (K : Type*) [Field K] (n : ℕ) (β : LowerIdx n) :
    cholDeriv K β (∏ i : Fin n, cholT K i ^ 2) =
      if β.1.2 < β.1.1 then 0
      else (2 : RatFunc K) • (cholTInv K β.1.1 * ∏ i : Fin n, cholT K i ^ 2) := by
  simpa using cholDeriv_prod_cholT_pow K n (fun _ ↦ 2) (fun _ ↦ by decide) β

/-- **Piola identity** for the Cholesky Jacobian: `∑ β, ∂_β (adj(J)_{β α}) = 0`. -/
private lemma piola_cholJac (K : Type*) [Field K] [CharZero K] (n : ℕ) (α : LowerIdx n) :
    ∑ β : LowerIdx n, cholDeriv K β ((cholJac K n).adjugate β α) = 0 := by
  have hadj_expand : ∀ β : LowerIdx n,
      cholDeriv K β ((cholJac K n).adjugate β α) =
        ∑ σ : Equiv.Perm (LowerIdx n),
          if σ α = β then Equiv.Perm.sign σ •
            ∑ γ ∈ Finset.univ.erase α,
              cholDeriv K β (cholJac K n γ (σ γ)) *
                ∏ η ∈ (Finset.univ.erase α).erase γ, cholJac K n η (σ η)
          else 0 := fun β ↦ by
    rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply]
    rw [Units.smul_def, map_zsmul, ← Units.smul_def,
      ← Finset.mul_prod_erase Finset.univ
        (fun γ ↦ ((cholJac K n).updateRow α (Pi.single β 1)) γ (σ γ))
        (Finset.mem_univ α), Matrix.updateRow_self]
    by_cases hσ : σ α = β
    · simp only [hσ, ↓reduceIte, Pi.single_eq_same, one_mul]
      rw [Finset.prod_congr rfl fun γ hγ ↦ by rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hγ)],
        cholDeriv_prod]
    · simp [hσ]
  simp_rw [hadj_expand]; rw [Finset.sum_comm]
  have hsumβ : ∀ σ : Equiv.Perm (LowerIdx n),
      (∑ β : LowerIdx n,
        if σ α = β then Equiv.Perm.sign σ •
          ∑ γ ∈ Finset.univ.erase α,
            cholDeriv K β (cholJac K n γ (σ γ)) *
              ∏ η ∈ (Finset.univ.erase α).erase γ, cholJac K n η (σ η)
        else 0) =
      ∑ γ ∈ Finset.univ.erase α,
        Equiv.Perm.sign σ •
          (cholDeriv K (σ α) (cholJac K n γ (σ γ)) *
            ∏ η ∈ (Finset.univ.erase α).erase γ, cholJac K n η (σ η)) := fun σ ↦ by
    rw [Finset.sum_eq_single (σ α) (fun β _ hβ ↦ by simp [Ne.symm hβ])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.smul_sum]
  simp_rw [hsumβ]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hγα : γ ≠ α := Finset.ne_of_mem_erase hγ
  let F : Equiv.Perm (LowerIdx n) → CholeskyAlg K n := fun σ ↦
    Equiv.Perm.sign σ • (cholDeriv K (σ α) (cholJac K n γ (σ γ)) *
      ∏ η ∈ (Finset.univ.erase α).erase γ, cholJac K n η (σ η))
  change ∑ σ : Equiv.Perm (LowerIdx n), F σ = 0
  have hswap : ∀ σ : Equiv.Perm (LowerIdx n), F (σ * Equiv.swap α γ) = -F σ := fun σ ↦ by
    dsimp only [F]
    rw [map_mul, Equiv.Perm.sign_swap (Ne.symm hγα), Units.smul_def, Units.smul_def,
      Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, neg_zsmul]
    congr 1; congr 1
    · congr 1
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          cholJac, Matrix.of_apply]
        exact cholDeriv_comm K (σ γ) (σ α) _
      · refine Finset.prod_congr rfl fun η hη ↦ ?_
        have hηγ : η ≠ γ := Finset.ne_of_mem_erase hη
        have hηα : η ≠ α := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hη)
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hηα hηγ]
  have hneg : ∑ σ : Equiv.Perm (LowerIdx n), F σ = -(∑ σ : Equiv.Perm (LowerIdx n), F σ) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap α γ))]
    simp_rw [Equiv.coe_mulRight, hswap, Finset.sum_neg_distrib]
  have h2 : (2 : RatFunc K) • (∑ σ : Equiv.Perm (LowerIdx n), F σ) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  have h2ne : (2 : RatFunc K) ≠ 0 := by norm_num
  simpa [h2ne] using congrArg ((2 : RatFunc K)⁻¹ • ·) h2

private lemma chol_chain_rule (K : Type*) [Field K] (n : ℕ)
    (w : Localization.Away (MvPolynomial.map (algebraMap K (RatFunc K)) (genericSymDet K n)))
    (β : LowerIdx n) :
    cholDeriv K β (cholLocAlgHom K n w) =
      ∑ α : LowerIdx n,
        cholJac K n α β *
          cholLocAlgHom K n (locPderiv (RatFunc K)
            (MvPolynomial.map (algebraMap K (RatFunc K)) (genericSymDet K n))
            (lowerIdxEquivSym2 n α) w) := by
  have hpoly : ∀ p : MvPolynomial (Sym2 (Fin n)) (RatFunc K),
      cholDeriv K β (cholAlgHom K n p) =
        ∑ α : LowerIdx n, cholJac K n α β *
          cholAlgHom K n (MvPolynomial.pderiv (lowerIdxEquivSym2 n α) p) := by
    intro p; induction p using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
      simp_rw [Derivation.map_algebraMap, map_zero, mul_zero, Finset.sum_const_zero]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add, Finset.sum_add_distrib]
    | mul_X p u ih =>
      rw [map_mul, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      let α₀ : LowerIdx n := (lowerIdxEquivSym2 n).symm u
      have hu : lowerIdxEquivSym2 n α₀ = u := (lowerIdxEquivSym2 n).apply_symm_apply u
      have hX : cholDeriv K β (cholAlgHom K n (MvPolynomial.X u)) = cholJac K n α₀ β := by
        rw [← hu, lowerIdxEquivSym2_apply, cholAlgHom_X, cholJac, Matrix.of_apply]
      have hsingle : cholAlgHom K n p * cholJac K n α₀ β =
          ∑ α : LowerIdx n, cholJac K n α β * (cholAlgHom K n p *
            cholAlgHom K n (MvPolynomial.pderiv (lowerIdxEquivSym2 n α) (MvPolynomial.X u))) := by
        rw [Finset.sum_eq_single α₀
          (fun α _ hα ↦ by
            have hne : u ≠ lowerIdxEquivSym2 n α := fun h ↦
              hα ((lowerIdxEquivSym2 n).injective (hu.trans h).symm)
            rw [MvPolynomial.pderiv_X_of_ne hne, map_zero, mul_zero, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [hu, MvPolynomial.pderiv_X_self, map_one, mul_one, mul_comm]
      rw [hX, hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring
  let f := MvPolynomial.map (algebraMap K (RatFunc K)) (genericSymDet K n)
  obtain ⟨⟨g, ⟨_, k, rfl⟩⟩, hw⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) w
  have hspec : algebraMap _ _ (f ^ k) * w = algebraMap _ _ g := by
    rw [← hw]
    exact IsLocalization.mk'_spec' (Localization.Away f) g (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
  have h1 := congrArg (fun z ↦ cholDeriv K β (cholLocAlgHom K n z)) hspec
  rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, cholLocAlgHom_algebraMap,
    cholLocAlgHom_algebraMap, hpoly g, hpoly (f ^ k)] at h1
  have h2 : ∀ α : LowerIdx n,
      cholAlgHom K n (MvPolynomial.pderiv (lowerIdxEquivSym2 n α) g) =
        cholAlgHom K n (f ^ k) *
          cholLocAlgHom K n (locPderiv (RatFunc K) f (lowerIdxEquivSym2 n α) w) +
        cholLocAlgHom K n w *
          cholAlgHom K n (MvPolynomial.pderiv (lowerIdxEquivSym2 n α) (f ^ k)) := fun α ↦ by
    have hα := congrArg
      (fun z ↦ cholLocAlgHom K n (locPderiv (RatFunc K) f (lowerIdxEquivSym2 n α) z)) hspec
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, locPderiv_algebraMap, locPderiv_algebraMap,
      map_add, map_mul, map_mul, cholLocAlgHom_algebraMap, cholLocAlgHom_algebraMap,
      cholLocAlgHom_algebraMap] at hα
    exact hα.symm
  simp_rw [h2, mul_add, Finset.sum_add_distrib] at h1
  have hcancel : cholAlgHom K n (f ^ k) * cholDeriv K β (cholLocAlgHom K n w) =
      cholAlgHom K n (f ^ k) * ∑ α : LowerIdx n,
        cholJac K n α β *
          cholLocAlgHom K n (locPderiv (RatFunc K) f (lowerIdxEquivSym2 n α) w) := by
    rw [Finset.mul_sum]
    have hsub : cholAlgHom K n (f ^ k) * cholDeriv K β (cholLocAlgHom K n w) +
        cholLocAlgHom K n w * ∑ α : LowerIdx n,
          cholJac K n α β * cholAlgHom K n (MvPolynomial.pderiv (lowerIdxEquivSym2 n α) (f ^ k)) =
        (∑ α : LowerIdx n, cholAlgHom K n (f ^ k) *
            (cholJac K n α β *
              cholLocAlgHom K n (locPderiv (RatFunc K) f (lowerIdxEquivSym2 n α) w))) +
        cholLocAlgHom K n w * ∑ α : LowerIdx n,
          cholJac K n α β *
            cholAlgHom K n (MvPolynomial.pderiv (lowerIdxEquivSym2 n α) (f ^ k)) := by
      rw [h1, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun α _ ↦ by ring
      · exact Finset.sum_congr rfl fun α _ ↦ by ring
    exact add_right_cancel hsub
  have hu_fk : IsUnit (cholAlgHom K n (f ^ k)) := by
    rw [map_pow]; exact (isUnit_cholAlgHom_genericSymDet K n).pow k
  exact hu_fk.mul_left_cancel hcancel

private lemma chol_trace_chain (K : Type*) [Field K] (n : ℕ) (β : LowerIdx n) :
    ∑ α : LowerIdx n, (if α.1.1 = α.1.2 then (1 : CholeskyAlg K n) else 0) * cholJac K n α β =
      (2 : RatFunc K) • cholVar K β := by
  have htr : (∑ α : LowerIdx n, if α.1.1 = α.1.2 then cholPhiMat K n α.1.1 α.1.2 else 0) =
      ∑ γ : LowerIdx n, cholVar K γ ^ 2 := by
    have hL : (∑ α : LowerIdx n, if α.1.1 = α.1.2 then cholPhiMat K n α.1.1 α.1.2 else 0) =
        ∑ i : Fin n, cholPhiMat K n i i := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun α _ ↦ α.1.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ Subtype.ext (Prod.ext hab (by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2; omega)))
        (fun i _ ↦ ⟨⟨(i, i), le_rfl⟩, by simp, rfl⟩)
        (fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2])
    rw [hL]
    have hdiag : ∀ i : Fin n, cholPhiMat K n i i =
        ∑ j : Fin n, if h : j ≤ i then cholVar K ⟨(i, j), h⟩ ^ 2 else 0 := fun i ↦ by
      rw [cholPhiMat, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_apply, cholMat, Matrix.of_apply]
      split_ifs <;> simp [sq]
    simp_rw [hdiag]
    rw [← Fintype.sum_prod_type']
    have hfilt : (∑ x : Fin n × Fin n, if h : x.2 ≤ x.1 then cholVar K ⟨(x.1, x.2), h⟩ ^ 2 else 0) =
        ∑ x ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 ≤ p.1),
          if h : x.2 ≤ x.1 then cholVar K ⟨x, h⟩ ^ 2 else 0 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by rcases x with ⟨i, j⟩; split_ifs <;> rfl
    rw [hfilt]
    refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun γ _ ↦ ⟨γ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.2⟩, rfl⟩)
      (fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2])
  have hderiv := congrArg (cholDeriv K β) htr
  rw [map_sum, map_sum] at hderiv
  have hL : (∑ α : LowerIdx n,
        cholDeriv K β (if α.1.1 = α.1.2 then cholPhiMat K n α.1.1 α.1.2 else 0)) =
      ∑ α : LowerIdx n, (if α.1.1 = α.1.2 then (1 : CholeskyAlg K n) else 0) * cholJac K n α β :=
    Finset.sum_congr rfl fun α _ ↦ by
      by_cases h : α.1.1 = α.1.2
      · simp [h, cholJac]
      · simp [h]
  have hR : (∑ γ : LowerIdx n, cholDeriv K β (cholVar K γ ^ 2)) =
      (2 : RatFunc K) • cholVar K β := by
    have ht : ∀ γ : LowerIdx n, cholDeriv K β (cholVar K γ ^ 2) =
        if β = γ then (2 : RatFunc K) • cholVar K β else 0 := fun γ ↦ by
      rw [Derivation.leibniz_pow, pow_one, smul_eq_mul, cholDeriv_cholVar]
      by_cases h : β = γ
      · subst h
        simp only [↓reduceIte, mul_one, ← Nat.cast_smul_eq_nsmul (RatFunc K) 2, Nat.cast_ofNat]
      · simp [h]
    simp_rw [ht]
    rw [Finset.sum_eq_single β (fun γ _ hγ ↦ by simp [Ne.symm hγ])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [← hL, ← hR]; exact hderiv

/-! ### The algebraic Cholesky–Gamma functional `Ψ_n` and 1D integration by parts -/

private noncomputable def oddDoubleFact (K : Type*) [Field K] : ℕ → RatFunc K
  | 0 => 1
  | r + 1 => ((2 * r + 1 : ℕ) : RatFunc K) / 2 * oddDoubleFact K r

private lemma oddDoubleFact_succ (K : Type*) [Field K] (r : ℕ) :
    oddDoubleFact K (r + 1) = ((2 * r + 1 : ℕ) : RatFunc K) / 2 * oddDoubleFact K r := rfl

private noncomputable def pochRat (K : Type*) [Field K] (a : RatFunc K) : ℤ → RatFunc K
  | Int.ofNat m => ∏ c ∈ Finset.range m, (a + (c : RatFunc K))
  | Int.negSucc m => (∏ c ∈ Finset.range (m + 1), (a - ((c + 1 : ℕ) : RatFunc K)))⁻¹

private lemma pochRat_zero (K : Type*) [Field K] (a : RatFunc K) : pochRat K a 0 = 1 := by
  simp [pochRat]

private lemma pochRat_ofNat (K : Type*) [Field K] (a : RatFunc K) (m : ℕ) :
    pochRat K a (m : ℤ) = ∏ c ∈ Finset.range m, (a + (c : RatFunc K)) := rfl

private lemma pochRat_add_one (K : Type*) [Field K] (a : RatFunc K)
    (ha : ∀ z : ℤ, a + (z : RatFunc K) ≠ 0) (m : ℤ) :
    pochRat K a (m + 1) = (a + (m : RatFunc K)) * pochRat K a m := by
  cases m with
  | ofNat m =>
    change pochRat K a ((m + 1 : ℕ) : ℤ) = (a + (m : RatFunc K)) * pochRat K a (m : ℤ)
    rw [pochRat_ofNat, pochRat_ofNat, Finset.prod_range_succ, mul_comm]
  | negSucc m =>
    cases m with
    | zero =>
      have hne : a - ((1 : ℕ) : RatFunc K) ≠ 0 := by simpa [sub_eq_add_neg] using ha (-1)
      change pochRat K a 0 =
        (a + (-1 : ℤ)) * (∏ c ∈ Finset.range 1, (a - ((c + 1 : ℕ) : RatFunc K)))⁻¹
      rw [pochRat_zero, Finset.prod_range_one]
      have h1 : a + ((-1 : ℤ) : RatFunc K) = a - ((1 : ℕ) : RatFunc K) := by
        simp [sub_eq_add_neg]
      rw [h1, mul_inv_cancel₀ hne]
    | succ m =>
      have hne : a - ((m + 2 : ℕ) : RatFunc K) ≠ 0 := by
        simpa [sub_eq_add_neg, Int.cast_neg, Int.cast_natCast] using ha (-(m + 2 : ℤ))
      change pochRat K a (Int.negSucc m) =
        (a + (Int.negSucc (m + 1) : RatFunc K)) * pochRat K a (Int.negSucc (m + 1))
      simp only [pochRat, Finset.prod_range_succ, mul_inv]
      have h1 : a + (Int.negSucc (m + 1) : RatFunc K) = a - ((m + 2 : ℕ) : RatFunc K) := by
        simp [Int.negSucc_eq, sub_eq_add_neg]; ring
      rw [h1, ← mul_assoc, mul_comm (a - _), mul_assoc, mul_inv_cancel₀ hne, mul_one]

private noncomputable def cholShift (K : Type*) [Field K] (n : ℕ) (i : Fin n) : RatFunc K :=
  RatFunc.X + algebraMap K (RatFunc K) (((n + 1 - i.val : ℕ) : K) / 2)

private lemma algebraMap_C_ratFunc {K : Type*} [Field K] (c : K) :
    algebraMap K[X] (RatFunc K) (Polynomial.C c) = algebraMap K (RatFunc K) c := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]

private lemma cholShift_add_int_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) (i : Fin n)
    (z : ℤ) : cholShift K n i + (z : RatFunc K) ≠ 0 := by
  intro h0
  let c : K := (((n + 1 - i.val : ℕ) : K) / 2) + (z : K)
  have hX : RatFunc.X + algebraMap K (RatFunc K) c = 0 := by
    rw [show algebraMap K (RatFunc K) c =
        algebraMap K (RatFunc K) (((n + 1 - i.val : ℕ) : K) / 2) + (z : RatFunc K) by
      simp [c, map_add, map_intCast]]
    simpa [cholShift, add_assoc] using h0
  have hpoly : algebraMap K[X] (RatFunc K) (Polynomial.X + Polynomial.C c) = 0 := by
    rw [map_add, RatFunc.algebraMap_X, algebraMap_C_ratFunc]; exact hX
  have hp0 : Polynomial.X + Polynomial.C c = 0 :=
    (FaithfulSMul.algebraMap_injective K[X] (RatFunc K)) (hpoly.trans (map_zero _).symm)
  have hdeg := congrArg Polynomial.natDegree hp0
  rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_zero] at hdeg
  exact one_ne_zero hdeg

private noncomputable def cholMonVal (K : Type*) [Field K] (n : ℕ) (m : CholeskyMon n) :
    RatFunc K :=
  if (∀ i : Fin n, Even (m.1 i)) ∧ (∀ e : StrictLowerIdx n, Even (m.2 e)) then
    (∏ e : StrictLowerIdx n, oddDoubleFact K (m.2 e / 2)) *
      ∏ i : Fin n, pochRat K (cholShift K n i) (m.1 i / 2)
  else 0

private lemma cholMonVal_of_even (K : Type*) [Field K] (n : ℕ) {m : CholeskyMon n}
    (h : (∀ i : Fin n, Even (m.1 i)) ∧ (∀ e : StrictLowerIdx n, Even (m.2 e))) :
    cholMonVal K n m =
      (∏ e : StrictLowerIdx n, oddDoubleFact K (m.2 e / 2)) *
        ∏ i : Fin n, pochRat K (cholShift K n i) (m.1 i / 2) := by
  unfold cholMonVal; rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private lemma cholMonVal_of_not_even (K : Type*) [Field K] (n : ℕ) {m : CholeskyMon n}
    (h : ¬ ((∀ i : Fin n, Even (m.1 i)) ∧ (∀ e : StrictLowerIdx n, Even (m.2 e)))) :
    cholMonVal K n m = 0 := by
  unfold cholMonVal; rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

private lemma cholMonVal_zero (K : Type*) [Field K] (n : ℕ) : cholMonVal K n 0 = 1 := by
  rw [cholMonVal_of_even K n ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩]
  simp [oddDoubleFact, pochRat_zero]

private noncomputable def cholGamma (K : Type*) [Field K] (n : ℕ) :
    CholeskyAlg K n →ₗ[RatFunc K] RatFunc K :=
  (Finsupp.lsum (RatFunc K) fun m : CholeskyMon n ↦
      LinearMap.smulRight LinearMap.id (cholMonVal K n m)).comp
    (AddMonoidAlgebra.coeffLinearEquiv (RatFunc K)).toLinearMap

private lemma cholGamma_single (K : Type*) [Field K] (n : ℕ) (m : CholeskyMon n) (c : RatFunc K) :
    cholGamma K n (AddMonoidAlgebra.single m c) = c * cholMonVal K n m := by
  change (Finsupp.lsum (RatFunc K) _) (AddMonoidAlgebra.single m c).coeff = _
  simp

private lemma cholGamma_one (K : Type*) [Field K] (n : ℕ) : cholGamma K n 1 = 1 := by
  change cholGamma K n (AddMonoidAlgebra.single 0 1) = 1
  rw [cholGamma_single, one_mul, cholMonVal_zero]

private lemma cholGamma_ibp_u (K : Type*) [Field K] [CharZero K] (n : ℕ) (e : StrictLowerIdx n)
    (H : CholeskyAlg K n) :
    cholGamma K n (cholDerivU K e H) = cholGamma K n ((2 : RatFunc K) • (cholU K e * H)) := by
  induction H using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
  | single m c =>
    rw [cholDerivU_single, cholU, AddMonoidAlgebra.single_mul_single, one_mul,
      AddMonoidAlgebra.smul_single, smul_eq_mul, cholGamma_single]
    by_cases hm0 : m.2 e = 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm0 hn), map_zero,
        cholMonVal_of_not_even K n (fun h ↦ by
          have he := h.2 e
          have heq : (((0 : Fin n → ℤ), Pi.single e 1) + m).2 e = 1 := by simp [hm0]
          rw [heq] at he; exact absurd he (by decide)), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hm0), cholGamma_single]
      set m₁ : CholeskyMon n := (m.1, Function.update m.2 e (m.2 e - 1))
      set m₂ : CholeskyMon n := ((0 : Fin n → ℤ), Pi.single e 1) + m
      have hm1e_eq : m₁.2 e = m.2 e - 1 := by simp [m₁]
      have hm2e_eq : m₂.2 e = 1 + m.2 e := by simp [m₂]
      have hcond : ((∀ i, Even (m₁.1 i)) ∧ ∀ e', Even (m₁.2 e')) ↔
          ((∀ i, Even (m₂.1 i)) ∧ ∀ e', Even (m₂.2 e')) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by simpa [m₁, m₂] using h1, fun e' ↦ ?_⟩
        · by_cases he : e' = e
          · subst he; obtain ⟨r, hr⟩ := h2 e'; refine ⟨r + 1, ?_⟩; omega
          · simpa [m₁, m₂, he] using h2 e'
        · by_cases he : e' = e
          · subst he; obtain ⟨r, hr⟩ := h2 e'; refine ⟨r - 1, ?_⟩; omega
          · simpa [m₁, m₂, he] using h2 e'
      by_cases hc : (∀ i, Even (m₁.1 i)) ∧ ∀ e', Even (m₁.2 e')
      · rw [cholMonVal_of_even K n hc, cholMonVal_of_even K n (hcond.mp hc)]
        have hrest : ∀ e' ∈ Finset.univ.erase e,
            oddDoubleFact K (m₁.2 e' / 2) = oddDoubleFact K (m₂.2 e' / 2) := fun e' he' ↦ by
          simp [m₁, m₂, Finset.ne_of_mem_erase he']
        have hT : (∏ i : Fin n, pochRat K (cholShift K n i) (m₁.1 i / 2)) =
            ∏ i : Fin n, pochRat K (cholShift K n i) (m₂.1 i / 2) := by simp [m₁, m₂]
        rw [← Finset.mul_prod_erase Finset.univ (fun e' ↦ oddDoubleFact K (m₁.2 e' / 2))
            (Finset.mem_univ e),
          ← Finset.mul_prod_erase Finset.univ (fun e' ↦ oddDoubleFact K (m₂.2 e' / 2))
            (Finset.mem_univ e),
          Finset.prod_congr rfl hrest, hT]
        obtain ⟨r, hr⟩ := hc.2 e
        have hme : m.2 e = 2 * r + 1 := by omega
        have hm1e : m₁.2 e / 2 = r := by omega
        have hm2e : m₂.2 e / 2 = r + 1 := by omega
        rw [hm1e, hm2e, oddDoubleFact_succ, hme]
        have h2ne : (2 : RatFunc K) ≠ 0 := by norm_num
        field_simp [h2ne]
      · rw [cholMonVal_of_not_even K n hc, cholMonVal_of_not_even K n (hcond.not.mp hc),
          mul_zero, mul_zero]

private lemma cholGamma_ibp_t (K : Type*) [Field K] [CharZero K] (n : ℕ) (i : Fin n)
    (H : CholeskyAlg K n) :
    cholGamma K n (cholDerivT K i H +
        (((n - i.val : ℕ) : RatFunc K) + 2 * RatFunc.X) • (cholTInv K i * H)) =
      cholGamma K n ((2 : RatFunc K) • (cholT K i * H)) := by
  induction H using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ =>
    simp only [map_add, mul_add, smul_add] at ih₁ ih₂ ⊢; linear_combination ih₁ + ih₂
  | single m c =>
    rw [cholDerivT_single, cholTInv, cholT, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, map_add,
      cholGamma_single, cholGamma_single, cholGamma_single]
    set m₁ : CholeskyMon n := (m.1 - Pi.single i 1, m.2)
    set m₂ : CholeskyMon n := (Pi.single i 1, 0) + m
    have hm1i_eq : m₁.1 i = m.1 i - 1 := by simp [m₁]
    have hm2i_eq : m₂.1 i = 1 + m.1 i := by simp [m₂]
    have hm1_eq : (Pi.single i (-1 : ℤ), (0 : StrictLowerIdx n → ℕ)) + m = m₁ := by
      ext j
      · by_cases hj : j = i <;> simp [m₁, hj]; omega
      · simp [m₁]
    rw [hm1_eq]
    have hcond : ((∀ j, Even (m₁.1 j)) ∧ ∀ e, Even (m₁.2 e)) ↔
        ((∀ j, Even (m₂.1 j)) ∧ ∀ e, Even (m₂.2 e)) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun j ↦ ?_, by simpa [m₁, m₂] using h2⟩
      · by_cases hj : j = i
        · subst hj; obtain ⟨r, hr⟩ := h1 j; refine ⟨r + 1, ?_⟩; omega
        · simpa [m₁, m₂, hj] using h1 j
      · by_cases hj : j = i
        · subst hj; obtain ⟨r, hr⟩ := h1 j; refine ⟨r - 1, ?_⟩; omega
        · simpa [m₁, m₂, hj] using h1 j
    by_cases hc : (∀ j, Even (m₁.1 j)) ∧ ∀ e, Even (m₁.2 e)
    · rw [cholMonVal_of_even K n hc, cholMonVal_of_even K n (hcond.mp hc)]
      have hU : (∏ e : StrictLowerIdx n, oddDoubleFact K (m₁.2 e / 2)) =
          ∏ e : StrictLowerIdx n, oddDoubleFact K (m₂.2 e / 2) := by simp [m₁, m₂]
      have hrest : ∀ j ∈ Finset.univ.erase i,
          pochRat K (cholShift K n j) (m₁.1 j / 2) =
            pochRat K (cholShift K n j) (m₂.1 j / 2) := fun j hj ↦ by
        simp [m₁, m₂, Finset.ne_of_mem_erase hj]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ pochRat K (cholShift K n j) (m₁.1 j / 2))
          (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ pochRat K (cholShift K n j) (m₂.1 j / 2))
          (Finset.mem_univ i),
        hU, Finset.prod_congr rfl hrest]
      obtain ⟨r, hr⟩ := hc.1 i
      have hmi : m.1 i = 2 * r + 1 := by omega
      have hm1i : m₁.1 i / 2 = r := by omega
      have hm2i : m₂.1 i / 2 = r + 1 := by omega
      rw [hm1i, hm2i, pochRat_add_one K _ (cholShift_add_int_ne_zero K n i) r, hmi]
      have hcoeff : ((2 * r + 1 : ℤ) : RatFunc K) +
            (((n - i.val : ℕ) : RatFunc K) + 2 * RatFunc.X) =
          2 * (cholShift K n i + (r : RatFunc K)) := by
        rw [cholShift, map_div₀, map_natCast, map_ofNat]
        have hsub : ((n + 1 - i.val : ℕ) : RatFunc K) = ((n - i.val : ℕ) : RatFunc K) + 1 := by
          rw [show n + 1 - i.val = (n - i.val) + 1 by omega, Nat.cast_add, Nat.cast_one]
        rw [hsub]; push_cast
        have h2ne : (2 : RatFunc K) ≠ 0 := by norm_num
        field_simp [h2ne]; ring
      rw [← add_mul]
      have hfac : c * ((2 * r + 1 : ℤ) : RatFunc K) +
            (((n - i.val : ℕ) : RatFunc K) + 2 * RatFunc.X) * c =
          2 * c * (cholShift K n i + (r : RatFunc K)) := by
        linear_combination c * hcoeff
      rw [hfac]; ring
    · rw [cholMonVal_of_not_even K n hc, cholMonVal_of_not_even K n (hcond.not.mp hc),
        mul_zero, mul_zero, mul_zero, add_zero]

/-! ### Action of `D_{pq}` under `cholGamma` and trace-adjoint reduction -/

private lemma cholGamma_D_smul (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (α : LowerIdx n)
    (u : ParametricFsModule K (Sym2 (Fin n)) (genericSymDet K n)) :
    cholGamma K n (cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n α) • u).val) =
      (if α.1.1 = α.1.2 then (1 : RatFunc K) else 0) * cholGamma K n (cholLocAlgHom K n u.val) := by
  let H : CholeskyAlg K n := cholLocAlgHom K n u.val
  let J := cholJac K n
  obtain ⟨uJ, huJ⟩ := isUnit_cholJac_det K n
  set detJInv : CholeskyAlg K n := ↑(uJ⁻¹)
  have hdetJ_mul : detJInv * J.det = 1 := by rw [← huJ]; exact_mod_cast uJ.inv_mul
  have hma : ∀ γ : LowerIdx n, ∑ β : LowerIdx n, J γ β * J.adjugate β α =
      if γ = α then J.det else 0 := fun γ ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (Matrix.mul_adjugate J) γ) α
  have hderiv_detJInv : ∀ β : LowerIdx n,
      cholDeriv K β detJInv = -(detJInv * detJInv * cholDeriv K β J.det) := fun β ↦ by
    have h0 : cholDeriv K β (detJInv * J.det) = 0 := by rw [hdetJ_mul, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have h1 := congrArg (detJInv * ·) h0
    rw [mul_add, mul_zero, ← mul_assoc, ← mul_assoc, hdetJ_mul, one_mul] at h1
    exact eq_neg_of_add_eq_zero_right (by simpa [mul_assoc, mul_left_comm, mul_comm] using h1)
  have hstep : ∀ β : LowerIdx n,
      cholGamma K n ((2 : RatFunc K) • (cholVar K β * (detJInv * J.adjugate β α * H))) =
        cholGamma K n (detJInv * cholDeriv K β (J.adjugate β α) * H +
          detJInv * J.adjugate β α *
            (cholDeriv K β H +
              (if β.1.2 < β.1.1 then 0
               else (2 * (RatFunc.X : RatFunc K)) • (cholTInv K β.1.1 * H)))) := fun β ↦ by
    set G := detJInv * J.adjugate β α * H
    have hG_ibp : cholGamma K n ((2 : RatFunc K) • (cholVar K β * G)) =
        cholGamma K n (cholDeriv K β G +
          (if β.1.2 < β.1.1 then 0
           else (((n - β.1.1.val : ℕ) : RatFunc K) + 2 * RatFunc.X) • (cholTInv K β.1.1 * G))) := by
      rw [cholVar, cholDeriv]; split_ifs with hlt
      · rw [add_zero]; exact (cholGamma_ibp_u K n ⟨β.1, hlt⟩ G).symm
      · exact (cholGamma_ibp_t K n β.1.1 G).symm
    rw [hG_ibp]; congr 1
    have hleib : cholDeriv K β G = cholDeriv K β detJInv * (J.adjugate β α * H) +
        detJInv * cholDeriv K β (J.adjugate β α) * H +
        detJInv * J.adjugate β α * cholDeriv K β H := by
      dsimp only [G]
      rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]; ring
    rw [hleib, hderiv_detJInv β, cholDeriv_cholJac_det]; split_ifs with hlt
    · simp
    · dsimp only [G]
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_add]
      linear_combination -(cholTInv K β.1.1 * (detJInv * J.adjugate β α * H)) *
        algebraMap (RatFunc K) (CholeskyAlg K n) ((n - β.1.1.val : ℕ) : RatFunc K) * hdetJ_mul
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (LowerIdx n))) rfl fun β _ ↦ hstep β
  rw [← map_sum, ← map_sum] at hsum
  have hLHS : (∑ β : LowerIdx n, (2 : RatFunc K) • (cholVar K β * (detJInv * J.adjugate β α * H))) =
      (if α.1.1 = α.1.2 then (1 : RatFunc K) else 0) • H := by
    have h1 : (∑ β : LowerIdx n, (2 : RatFunc K) • (cholVar K β * (detJInv * J.adjugate β α * H))) =
        detJInv * (∑ β : LowerIdx n, J.adjugate β α * ((2 : RatFunc K) • cholVar K β)) * H := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc]; congr 1; ring
    rw [h1]; simp_rw [← chol_trace_chain K n]
    have hmul : ∀ γ : LowerIdx n,
        ∑ β : LowerIdx n, J.adjugate β α *
          ((if γ.1.1 = γ.1.2 then (1 : CholeskyAlg K n) else 0) * cholJac K n γ β) =
        (if γ.1.1 = γ.1.2 then (1 : CholeskyAlg K n) else 0) *
          (if γ = α then J.det else 0) := fun γ ↦ by
      rw [← hma γ, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [Finset.sum_congr rfl fun β _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm,
      Finset.sum_congr rfl fun γ _ ↦ hmul γ,
      Finset.sum_eq_single α (fun γ _ hγ ↦ by simp [hγ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]; split_ifs <;> simp [hdetJ_mul]
  have hRHS_piola : ∑ β : LowerIdx n, detJInv * cholDeriv K β (J.adjugate β α) * H = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, piola_cholJac K n α, mul_zero, zero_mul]
  have hRHS_conn : ∀ β : LowerIdx n,
      cholDeriv K β H +
          (if β.1.2 < β.1.1 then 0 else (2 * (RatFunc.X : RatFunc K)) • (cholTInv K β.1.1 * H)) =
        ∑ γ : LowerIdx n, J γ β *
          cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n γ) • u).val := fun β ↦ by
    let f := MvPolynomial.map (algebraMap K (RatFunc K)) (genericSymDet K n)
    have hlog : ∀ γ : LowerIdx n,
        cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n γ) • u).val =
          cholLocAlgHom K n (locPderiv (RatFunc K) f (lowerIdxEquivSym2 n γ) u.val) +
          RatFunc.X • (cholLocAlgHom K n
            (logDeriv (RatFunc K) (Sym2 (Fin n)) f (lowerIdxEquivSym2 n γ)) * H) := fun γ ↦ by
      rw [val_D_smul_twistedLoc, map_add, AlgHom.map_smul_of_tower, map_mul]
    simp_rw [hlog, mul_add, Finset.sum_add_distrib]; rw [chol_chain_rule K n u.val β]; congr 1
    have hf_unit : IsUnit (cholAlgHom K n f) := isUnit_cholAlgHom_genericSymDet K n
    have hlog_eq : ∀ γ : LowerIdx n,
        cholAlgHom K n f * cholLocAlgHom K n
          (logDeriv (RatFunc K) (Sym2 (Fin n)) f (lowerIdxEquivSym2 n γ)) =
        cholAlgHom K n (MvPolynomial.pderiv (lowerIdxEquivSym2 n γ) f) := fun γ ↦ by
      rw [logDeriv_def, ← cholLocAlgHom_algebraMap, ← map_mul,
        IsLocalization.mk'_spec' (Localization.Away f) _ ⟨f, Submonoid.mem_powers f⟩,
        cholLocAlgHom_algebraMap]
    have hchain_f : cholDeriv K β (cholAlgHom K n f) =
        ∑ γ : LowerIdx n,
          J γ β * cholAlgHom K n (MvPolynomial.pderiv (lowerIdxEquivSym2 n γ) f) := by
      have hc := chol_chain_rule K n (algebraMap _ _ f) β
      rw [cholLocAlgHom_algebraMap] at hc
      rw [hc]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [locPderiv_algebraMap, cholLocAlgHom_algebraMap]
    refine hf_unit.mul_left_cancel ?_
    have hR : cholAlgHom K n f * ∑ γ : LowerIdx n, J γ β *
        ((RatFunc.X : RatFunc K) • (cholLocAlgHom K n
          (logDeriv (RatFunc K) (Sym2 (Fin n)) f (lowerIdxEquivSym2 n γ)) * H)) =
        (RatFunc.X : RatFunc K) • (cholDeriv K β (cholAlgHom K n f) * H) := by
      rw [Finset.mul_sum, hchain_f, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [mul_smul_comm, mul_smul_comm, ← hlog_eq γ]; congr 1; ring
    rw [hR, cholAlgHom_genericSymDet, cholDeriv_cholDet]; split_ifs with hlt
    · simp
    · rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (RatFunc.X) 2]; congr 1; ring
  rw [hLHS, Finset.sum_add_distrib, hRHS_piola, zero_add] at hsum
  simp_rw [hRHS_conn, Finset.mul_sum] at hsum; rw [Finset.sum_comm] at hsum
  have hcollapse : (∑ γ : LowerIdx n, ∑ β : LowerIdx n,
        detJInv * J.adjugate β α *
          (J γ β * cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n γ) • u).val)) =
      cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n α) • u).val := by
    have hinner : ∀ γ : LowerIdx n,
        (∑ β : LowerIdx n, detJInv * J.adjugate β α *
          (J γ β * cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n γ) • u).val)) =
        if γ = α then cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n γ) • u).val else 0 := by
      intro γ
      have hrw : (∑ β : LowerIdx n, detJInv * J.adjugate β α *
            (J γ β * cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n γ) • u).val)) =
          detJInv * (∑ β : LowerIdx n, J γ β * J.adjugate β α) *
            cholLocAlgHom K n (D (RatFunc K) (lowerIdxEquivSym2 n γ) • u).val := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      rw [hrw, hma γ]; split_ifs <;> simp [hdetJ_mul]
    simp_rw [hinner]
    rw [Finset.sum_eq_single α (fun γ _ hγ ↦ by simp [hγ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hcollapse, map_smul, smul_eq_mul] at hsum; exact hsum.symm

private lemma cholGamma_D_smul_sym2 (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (v : Sym2 (Fin n)) (u : ParametricFsModule K (Sym2 (Fin n)) (genericSymDet K n)) :
    cholGamma K n (cholLocAlgHom K n (D (RatFunc K) v • u).val) =
      (if v.IsDiag then (1 : RatFunc K) else 0) * cholGamma K n (cholLocAlgHom K n u.val) := by
  let α : LowerIdx n := (lowerIdxEquivSym2 n).symm v
  have hv : lowerIdxEquivSym2 n α = v := (lowerIdxEquivSym2 n).apply_symm_apply v
  rw [← hv, cholGamma_D_smul K n α u]; simp [lowerIdx_isDiag_iff]

private noncomputable def traceAdjointHom (K : Type*) [Field K] (n : ℕ) :
    WeylAlgebra K[X] (Sym2 (Fin n)) →ₐ[K[X]]
      (Module.End K[X] (MvPolynomial (Sym2 (Fin n)) K[X]))ᵐᵒᵖ :=
  let mulX : Sym2 (Fin n) → Module.End K[X] (MvPolynomial (Sym2 (Fin n)) K[X]) := fun v ↦
    LinearMap.mulLeft K[X] (MvPolynomial.X v)
  let trD : Sym2 (Fin n) → Module.End K[X] (MvPolynomial (Sym2 (Fin n)) K[X]) := fun v ↦
    (MvPolynomial.pderiv v).toLinearMap -
      LinearMap.mulLeft K[X] (if v.IsDiag then (1 : MvPolynomial (Sym2 (Fin n)) K[X]) else 0)
  have hpair : IsWeylPair mulX trD := by
    refine ⟨fun v w ↦ LinearMap.ext fun p ↦ ?_, fun v w ↦ LinearMap.ext fun p ↦ ?_,
      fun v w hvw ↦ LinearMap.ext fun p ↦ ?_, fun v ↦ LinearMap.ext fun p ↦ ?_⟩
    · simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, mulX]; exact mul_left_comm _ _ p
    · simp only [mul_apply_eq_comp, LinearMap.sub_apply, Derivation.coeFn_coe,
        LinearMap.mulLeft_apply, trD, map_sub, Derivation.leibniz, smul_eq_mul]
      have hc : ∀ (a b : Sym2 (Fin n)),
          MvPolynomial.pderiv a
            (if b.IsDiag then (1 : MvPolynomial (Sym2 (Fin n)) K[X]) else 0) = 0 :=
        fun a b ↦ by split_ifs <;> simp
      rw [hc, hc, MvPolynomial.pderiv_comm]; ring
    · simp only [mul_apply_eq_comp, LinearMap.sub_apply, Derivation.coeFn_coe,
        LinearMap.mulLeft_apply, mulX, trD, Derivation.leibniz, smul_eq_mul,
        MvPolynomial.pderiv_X_of_ne hvw.symm]
      ring
    · simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
        one_apply_eq_self, Derivation.coeFn_coe, LinearMap.mulLeft_apply, mulX, trD,
        Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X_self]
      ring
  (WeylAlgebra.lift K[X] ⟨(mulX, trD), hpair⟩).op.comp
    (transposeAlgEquiv K[X] (Sym2 (Fin n))).toAlgHom

private lemma traceAdjointHom_X (K : Type*) [Field K] (n : ℕ) (v : Sym2 (Fin n))
    (g : MvPolynomial (Sym2 (Fin n)) K[X]) :
    (MulOpposite.unop (traceAdjointHom K n (X K[X] v))) g = MvPolynomial.X v * g := by
  simp [traceAdjointHom, transposeAlgEquiv_X]

private lemma traceAdjointHom_D (K : Type*) [Field K] (n : ℕ) (v : Sym2 (Fin n))
    (g : MvPolynomial (Sym2 (Fin n)) K[X]) :
    (MulOpposite.unop (traceAdjointHom K n (D K[X] v))) g =
      (if v.IsDiag then (1 : MvPolynomial (Sym2 (Fin n)) K[X]) else 0) * g -
        MvPolynomial.pderiv v g := by
  simp [traceAdjointHom, transposeAlgEquiv_D]

private lemma cholGamma_polyOp_smul (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : WeylAlgebra K[X] (Sym2 (Fin n))) (g : MvPolynomial (Sym2 (Fin n)) K[X])
    (u : ParametricFsModule K (Sym2 (Fin n)) (genericSymDet K n)) :
    cholGamma K n (cholLocAlgHom K n
      (ofMvPolynomialX (RatFunc K) (Sym2 (Fin n))
          (MvPolynomial.map (algebraMap K[X] (RatFunc K)) g) •
        (polyToRatFuncWeylAlgHom K (Sym2 (Fin n)) P • u)).val) =
      cholGamma K n (cholLocAlgHom K n
        (ofMvPolynomialX (RatFunc K) (Sym2 (Fin n))
            (MvPolynomial.map (algebraMap K[X] (RatFunc K))
              ((MulOpposite.unop (traceAdjointHom K n P)) g)) • u).val) := by
  induction P using WeylAlgebra.induction_on generalizing g u with
  | halg c =>
    have h1 : polyToRatFuncWeylAlgHom K (Sym2 (Fin n)) (algebraMap K[X] _ c) =
        algebraMap (RatFunc K) (WeylAlgebra (RatFunc K) _) (algebraMap K[X] (RatFunc K) c) := by
      rw [AlgHom.commutes,
        IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) _)]
    have h2 : (MulOpposite.unop (traceAdjointHom K n (algebraMap K[X] _ c))) g = c • g := by
      rw [AlgHom.commutes]; rfl
    rw [h1, h2, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, AlgHom.map_smul_of_tower, ← mul_smul,
      Algebra.smul_def, Algebra.commutes]
  | hX v =>
    rw [polyToRatFuncWeylAlgHom_X, traceAdjointHom_X, map_mul, MvPolynomial.map_X,
      ← ofMvPolynomialX_X, ← mul_smul, ← map_mul, mul_comm (MvPolynomial.X v)]
  | hD v =>
    rw [polyToRatFuncWeylAlgHom_D, traceAdjointHom_D]
    set gR : MvPolynomial (Sym2 (Fin n)) (RatFunc K) :=
      MvPolynomial.map (algebraMap K[X] (RatFunc K)) g
    have hcomm : ofMvPolynomialX (RatFunc K) (Sym2 (Fin n)) gR * D (RatFunc K) v =
        D (RatFunc K) v * ofMvPolynomialX (RatFunc K) (Sym2 (Fin n)) gR -
          ofMvPolynomialX (RatFunc K) (Sym2 (Fin n)) (MvPolynomial.pderiv v gR) := by
      have hDcomm := D_mul_ofMvPolynomialX (RatFunc K) v gR
      exact eq_sub_of_add_eq (by simpa [add_comm] using hDcomm.symm)
    rw [← mul_smul, hcomm, sub_smul, TwistedLoc.val_sub, map_sub, map_sub, mul_smul,
      cholGamma_D_smul_sym2 K n v, MvPolynomial.pderiv_map]
    have hdiag : (if v.IsDiag then (1 : RatFunc K) else 0) *
        cholGamma K n (cholLocAlgHom K n
          (ofMvPolynomialX (RatFunc K) (Sym2 (Fin n)) gR • u).val) =
        cholGamma K n (cholLocAlgHom K n
          (ofMvPolynomialX (RatFunc K) (Sym2 (Fin n))
            (MvPolynomial.map (algebraMap K[X] (RatFunc K))
              ((if v.IsDiag then (1 : MvPolynomial (Sym2 (Fin n)) K[X]) else 0) * g)) •
            u).val) := by
      by_cases hv : v.IsDiag
      · simp [hv, gR]
      · simp only [hv, ↓reduceIte, zero_mul, map_zero, zero_smul, TwistedLoc.val_zero]
    rw [hdiag, map_sub, map_sub, sub_smul, TwistedLoc.val_sub, map_sub, map_sub]
  | hadd P₁ P₂ ih₁ ih₂ =>
    rw [map_add, add_smul, smul_add, TwistedLoc.val_add, map_add, map_add, ih₁, ih₂, map_add,
      MulOpposite.unop_add, LinearMap.add_apply, map_add, map_add, add_smul,
      TwistedLoc.val_add, map_add, map_add]
  | hmul P₁ P₂ ih₁ ih₂ =>
    rw [map_mul, mul_smul, ih₁, ih₂, map_mul, MulOpposite.unop_mul]; rfl

private lemma cholMon_mem_nonneg_of_cholAlgHom_poly (K : Type*) [Field K] (n : ℕ)
    (p : MvPolynomial (Sym2 (Fin n)) K[X]) :
    ∃ q : K[X],
      cholGamma K n
          (cholAlgHom K n (MvPolynomial.map (algebraMap K[X] (RatFunc K)) p) *
            ∏ i : Fin n, cholT K i ^ 2) =
        algebraMap K[X] (RatFunc K) (symDetBPoly K n * q) := by
  have hshift_prod : (∏ i : Fin n, cholShift K n i) =
      algebraMap K[X] (RatFunc K) (symDetBPoly K n) := by
    rw [symDetBPoly_def, map_prod]
    refine Finset.prod_bij (fun (i : Fin n) _ ↦ n - 1 - i.val)
      (fun i _ ↦ Finset.mem_range.mpr (by omega)) (fun a _ b _ hab ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨n - 1 - j, by rw [Finset.mem_range] at hj; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_range] at hj; dsimp; omega⟩)
      (fun i _ ↦ ?_)
    rw [cholShift, map_add, RatFunc.algebraMap_X, algebraMap_C_ratFunc]
    congr 2; congr 1; rw [show n - 1 - i.val + 2 = n + 1 - i.val by omega]
  have hmon_div : ∀ (m : CholeskyMon n), (∀ i : Fin n, 0 ≤ m.1 i) →
      ∃ q : K[X], cholMonVal K n (m + (fun _ ↦ 2, 0)) =
          algebraMap K[X] (RatFunc K) (symDetBPoly K n * q) := fun m hm ↦ by
    by_cases hc : (∀ i : Fin n, Even ((m + (fun _ ↦ 2, 0)).1 i)) ∧
        (∀ e : StrictLowerIdx n, Even ((m + (fun _ ↦ 2, 0)).2 e))
    · rw [cholMonVal_of_even K n hc]
      have hU : ∃ cU : K,
          (∏ e : StrictLowerIdx n, oddDoubleFact K ((m + (fun _ ↦ 2, 0)).2 e / 2)) =
            algebraMap K (RatFunc K) cU := by
        have h1 : ∀ r : ℕ, ∃ c : K, oddDoubleFact K r = algebraMap K (RatFunc K) c := by
          intro r; induction r with
          | zero => exact ⟨1, by simp [oddDoubleFact]⟩
          | succ r ihr =>
            obtain ⟨c, hc⟩ := ihr
            exact ⟨((2 * r + 1 : ℕ) : K) / 2 * c, by
              rw [oddDoubleFact_succ, hc, map_mul, map_div₀, map_natCast, map_ofNat]⟩
        choose f hf using fun e : StrictLowerIdx n ↦ h1 ((m + (fun _ ↦ 2, 0)).2 e / 2)
        exact ⟨∏ e, f e, by rw [map_prod]; exact Finset.prod_congr rfl fun e _ ↦ hf e⟩
      obtain ⟨cU, hcU⟩ := hU
      have hT : ∀ i : Fin n, ∃ qᵢ : K[X],
          pochRat K (cholShift K n i) ((m + (fun _ ↦ 2, 0)).1 i / 2) =
            cholShift K n i * algebraMap K[X] (RatFunc K) qᵢ := fun i ↦ by
        have hge : 1 ≤ (m + (fun _ ↦ 2, 0)).1 i / 2 := by
          have := hm i; change 1 ≤ (m.1 i + 2) / 2; omega
        obtain ⟨k, hk⟩ : ∃ k : ℕ, (m + (fun _ ↦ 2, 0)).1 i / 2 = ((k + 1 : ℕ) : ℤ) :=
          ⟨((m + (fun _ ↦ 2, 0)).1 i / 2 - 1).toNat, by omega⟩
        rw [hk, pochRat_ofNat, Finset.prod_range_succ', Nat.cast_zero, add_zero]
        refine ⟨∏ c ∈ Finset.range k,
          (Polynomial.X + Polynomial.C ((((n + 1 - i.val : ℕ) : K) / 2) + ((c + 1 : ℕ) : K))), ?_⟩
        rw [mul_comm, map_prod]; congr 1
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        rw [map_add, RatFunc.algebraMap_X, algebraMap_C_ratFunc, map_add, map_natCast,
          cholShift, add_assoc]
      choose qT hqT using hT
      refine ⟨Polynomial.C cU * ∏ i : Fin n, qT i, ?_⟩
      simp_rw [hcU, hqT, Finset.prod_mul_distrib, hshift_prod]
      rw [map_mul, map_mul, map_prod, algebraMap_C_ratFunc]; ring
    · exact ⟨0, by rw [cholMonVal_of_not_even K n hc, mul_zero, map_zero]⟩
  let S : Subalgebra K[X] (CholeskyAlg K n) :=
    { carrier := {H | ∀ m ∈ H.coeff.support,
        (∀ i, 0 ≤ m.1 i) ∧ ∃ r : K[X], H.coeff m = algebraMap K[X] (RatFunc K) r}
      mul_mem' := fun {a b} ha hb m hm ↦ by
        obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ :=
          Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset a b hm)
        refine ⟨fun i ↦ add_nonneg ((ha m₁ hm₁).1 i) ((hb m₂ hm₂).1 i), ?_⟩
        rw [AddMonoidAlgebra.coeff_mul]
        have hfin : ∀ (s : Finset (CholeskyMon n)) (f : CholeskyMon n → RatFunc K),
            (∀ x ∈ s, ∃ r : K[X], f x = algebraMap K[X] (RatFunc K) r) →
            ∃ r : K[X], ∑ x ∈ s, f x = algebraMap K[X] (RatFunc K) r := fun s f hf ↦ by
          classical induction s using Finset.induction_on with
          | empty => exact ⟨0, by simp⟩
          | @insert u s hu ih =>
            obtain ⟨r₁, hr₁⟩ := hf u (Finset.mem_insert_self u s)
            obtain ⟨r₂, hr₂⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
            exact ⟨r₁ + r₂, by rw [Finset.sum_insert hu, hr₁, hr₂, map_add]⟩
        refine hfin a.coeff.support _ fun x hx ↦ hfin b.coeff.support _ fun y hy ↦ ?_
        dsimp only
        obtain ⟨rx, hrx⟩ := (ha x hx).2; obtain ⟨ry, hry⟩ := (hb y hy).2
        split_ifs
        · exact ⟨rx * ry, by rw [hrx, hry, map_mul]⟩
        · exact ⟨0, (map_zero _).symm⟩
      one_mem' := fun m hm ↦ by
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
        exact ⟨fun _ ↦ le_rfl, 1, by simp⟩
      add_mem' := fun {a b} ha hb m hm ↦ by
        have hmem := Finset.mem_union.mp (Finsupp.support_add hm)
        refine ⟨fun i ↦ hmem.elim (fun h ↦ (ha m h).1 i) (fun h ↦ (hb m h).1 i), ?_⟩
        obtain ⟨ra, hra⟩ : ∃ r : K[X], a.coeff m = algebraMap K[X] (RatFunc K) r :=
          if h : m ∈ a.coeff.support then (ha m h).2
          else ⟨0, by simp [Finsupp.notMem_support_iff.mp h]⟩
        obtain ⟨rb, hrb⟩ : ∃ r : K[X], b.coeff m = algebraMap K[X] (RatFunc K) r :=
          if h : m ∈ b.coeff.support then (hb m h).2
          else ⟨0, by simp [Finsupp.notMem_support_iff.mp h]⟩
        exact ⟨ra + rb, by simp [hra, hrb]⟩
      zero_mem' := fun _ hm ↦ absurd hm (by simp)
      algebraMap_mem' := fun r m hm ↦ by
        have h1 : algebraMap K[X] (CholeskyAlg K n) r =
            AddMonoidAlgebra.single 0 (algebraMap K[X] (RatFunc K) r) := rfl
        rw [h1, AddMonoidAlgebra.coeff_single] at hm ⊢
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
        exact ⟨fun _ ↦ le_rfl, r, by simp⟩ }
  have hvar_mem : ∀ γ : LowerIdx n, cholVar K γ ∈ S := fun γ m hm ↦ by
    change m ∈ (cholVar K γ).coeff.support at hm
    unfold cholVar at hm ⊢
    split_ifs at hm ⊢ with hlt
    · rw [cholU, AddMonoidAlgebra.coeff_single] at hm ⊢
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
      exact ⟨fun _ ↦ le_rfl, 1, by simp⟩
    · rw [cholT, AddMonoidAlgebra.coeff_single] at hm ⊢
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
      exact ⟨fun i ↦ by by_cases hi : i = γ.1.1 <;> simp [hi], 1, by simp⟩
  have hmat_mem : ∀ i j : Fin n, cholMat K n i j ∈ S := fun i j ↦ by
    rw [cholMat, Matrix.of_apply]; split_ifs with h
    · exact hvar_mem ⟨(i, j), h⟩
    · exact S.zero_mem
  have hp_mem : cholAlgHom K n (MvPolynomial.map (algebraMap K[X] (RatFunc K)) p) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact S.algebraMap_mem r
    | add _ _ ih₁ ih₂ => rw [map_add, map_add]; exact S.add_mem ih₁ ih₂
    | mul_X p v ih =>
      rw [map_mul, MvPolynomial.map_X, map_mul]
      refine S.mul_mem ih ?_
      induction v using Sym2.ind with
      | _ i j =>
        rw [cholAlgHom_X, cholPhiMat, Matrix.mul_apply]
        exact S.sum_mem fun k _ ↦ S.mul_mem (hmat_mem i k) (hmat_mem j k)
  have hprod_t2 : (∏ i : Fin n, cholT K i ^ 2) =
      AddMonoidAlgebra.single ((fun _ ↦ 2 : Fin n → ℤ), (0 : StrictLowerIdx n → ℕ)) 1 := by
    have hs : ∀ s : Finset (Fin n),
        (∏ i ∈ s, cholT K i ^ 2) =
          AddMonoidAlgebra.single ((fun j ↦ if j ∈ s then 2 else 0), 0) 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        have h0 : ((fun _ : Fin n ↦ (0 : ℤ)), (0 : StrictLowerIdx n → ℕ)) = 0 := rfl
        simp [h0]; rfl
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, sq, cholT, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
        congr 1; ext j
        · by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
        · simp
    simpa using hs Finset.univ
  set H := cholAlgHom K n (MvPolynomial.map (algebraMap K[X] (RatFunc K)) p)
  have hH_eq : H = ∑ m ∈ H.coeff.support, AddMonoidAlgebra.single m (H.coeff m) := by
    simpa [Finsupp.sum] using (AddMonoidAlgebra.sum_coeff_single H).symm
  have hsum_all : ∀ s : Finset (CholeskyMon n),
      (∀ m ∈ s, ∃ q : K[X],
        cholGamma K n (AddMonoidAlgebra.single m (H.coeff m) * ∏ i : Fin n, cholT K i ^ 2) =
          algebraMap K[X] (RatFunc K) (symDetBPoly K n * q)) →
      ∃ q : K[X],
        cholGamma K n ((∑ m ∈ s, AddMonoidAlgebra.single m (H.coeff m)) *
            ∏ i : Fin n, cholT K i ^ 2) =
          algebraMap K[X] (RatFunc K) (symDetBPoly K n * q) := fun s hs ↦ by
    classical induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨q₁, hq₁⟩ := hs a (Finset.mem_insert_self a s)
      obtain ⟨q₂, hq₂⟩ := ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
      exact ⟨q₁ + q₂, by rw [Finset.sum_insert ha, add_mul, map_add, hq₁, hq₂, ← map_add, mul_add]⟩
  simpa [← hH_eq] using hsum_all H.coeff.support fun m hm ↦ by
    obtain ⟨hm_nn, r, hr⟩ := hp_mem m hm
    obtain ⟨qm, hqm⟩ := hmon_div m hm_nn
    refine ⟨r * qm, ?_⟩
    rw [hprod_t2, AddMonoidAlgebra.single_mul_single, mul_one, cholGamma_single, hr, hqm, ← map_mul]
    congr 1; ring

end CholeskyGammaFunctional

section KimuraTheorem

/-- **Lower divisibility for Kimura's theorem**: over any characteristic-zero field `K` and
`n : ℕ`, every polynomial in `bernsteinSatoIdeal K (Sym2 (Fin n)) (genericSymDet K n)` is
divisible by `symDetBPoly K n`. -/
theorem symDetBPoly_dvd_of_mem_bernsteinSatoIdeal (K : Type*) [Field K] [CharZero K] (n : ℕ)
    {b : K[X]} (hb : b ∈ bernsteinSatoIdeal K (Sym2 (Fin n)) (genericSymDet K n)) :
    symDetBPoly K n ∣ b := by
  obtain ⟨Q, hQ, hrel⟩ := (mem_bernsteinSatoIdeal_iff (f := genericSymDet K n) (b := b)).mp hb
  obtain ⟨P, rfl⟩ := (mem_parametricSubalgebra_iff K (Sym2 (Fin n))).mp hQ
  have h1 := congrArg (fun u ↦ cholGamma K n (cholLocAlgHom K n u.val)) hrel
  have hR : cholGamma K n (cholLocAlgHom K n
        (algebraMap K[X] (RatFunc K) b • fsGen K (Sym2 (Fin n)) (genericSymDet K n)).val) =
      algebraMap K[X] (RatFunc K) b := by
    rw [TwistedLoc.val_smul, fsGen_def, AlgHom.map_smul_of_tower, map_one, map_smul,
      cholGamma_one, smul_eq_mul, mul_one]
  have hL : cholGamma K n (cholLocAlgHom K n
        (polyToRatFuncWeylAlgHom K (Sym2 (Fin n)) P •
          fsShiftGen K (Sym2 (Fin n)) (genericSymDet K n)).val) =
      cholGamma K n
        (cholAlgHom K n (MvPolynomial.map (algebraMap K[X] (RatFunc K))
            ((MulOpposite.unop (traceAdjointHom K n P)) 1)) *
          ∏ i : Fin n, cholT K i ^ 2) := by
    have hstep := cholGamma_polyOp_smul K n P 1
      (fsShiftGen K (Sym2 (Fin n)) (genericSymDet K n))
    simp only [map_one, one_smul] at hstep
    rw [hstep, val_ofMvPolynomialX_smul_twistedLoc, fsShiftGen_def, map_mul,
      cholLocAlgHom_algebraMap, cholLocAlgHom_algebraMap, cholAlgHom_genericSymDet]
  rw [hL, hR] at h1
  obtain ⟨q, hq⟩ := cholMon_mem_nonneg_of_cholAlgHom_poly K n
    ((MulOpposite.unop (traceAdjointHom K n P)) 1)
  rw [hq] at h1
  exact ⟨q, (FaithfulSMul.algebraMap_injective K[X] (RatFunc K)) h1.symm⟩

/-- Exact characterization of the Bernstein–Sato ideal of the generic `n × n` symmetric
determinant over any characteristic-zero field `K`: it is generated by `symDetBPoly K n`. -/
theorem bernsteinSatoIdeal_genericSymDet (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    bernsteinSatoIdeal K (Sym2 (Fin n)) (genericSymDet K n) = Ideal.span {symDetBPoly K n} := by
  refine le_antisymm ?_ ?_
  · intro b hb
    exact Ideal.mem_span_singleton.mpr (symDetBPoly_dvd_of_mem_bernsteinSatoIdeal K n hb)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (symDetBPoly_mem_bernsteinSatoIdeal K n))

/-- **Kimura's theorem (Bernstein–Sato polynomial of the generic symmetric determinant)**:
over any characteristic-zero field `K` and any `n : ℕ`, the Bernstein–Sato polynomial of
`genericSymDet K n` equals `symDetBPoly K n = ∏_{j=0}^{n-1} (X + (j + 2) / 2)`. -/
theorem bernsteinSatoPolynomial_genericSymDet (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    bernsteinSatoPolynomial K (Sym2 (Fin n)) (genericSymDet K n) = symDetBPoly K n :=
  (eq_bernsteinSatoPolynomial_of_monic_of_span (monic_symDetBPoly K n)
    (bernsteinSatoIdeal_genericSymDet K n).symm).symm

/-- For `n = 0`, `bernsteinSatoPolynomial K (Sym2 (Fin 0)) (genericSymDet K 0) = 1`. -/
@[grind =] theorem bernsteinSatoPolynomial_genericSymDet_zero (K : Type*) [Field K]
    [CharZero K] :
    bernsteinSatoPolynomial K (Sym2 (Fin 0)) (genericSymDet K 0) = 1 := by
  rw [bernsteinSatoPolynomial_genericSymDet, symDetBPoly_zero]

/-- For `n = 1`, `bernsteinSatoPolynomial K (Sym2 (Fin 1)) (genericSymDet K 1) = X + 1`. -/
theorem bernsteinSatoPolynomial_genericSymDet_one (K : Type*) [Field K] [CharZero K] :
    bernsteinSatoPolynomial K (Sym2 (Fin 1)) (genericSymDet K 1) = Polynomial.X + 1 := by
  rw [bernsteinSatoPolynomial_genericSymDet, symDetBPoly_one]

/-- For `n = 2`,
`bernsteinSatoPolynomial K (Sym2 (Fin 2)) (genericSymDet K 2) = (X + 1) * (X + C (3 / 2))`. -/
theorem bernsteinSatoPolynomial_genericSymDet_two (K : Type*) [Field K] [CharZero K] :
    bernsteinSatoPolynomial K (Sym2 (Fin 2)) (genericSymDet K 2) =
      (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (3 / 2 : K)) := by
  rw [bernsteinSatoPolynomial_genericSymDet, symDetBPoly_two]

/-- Non-vacuity and sharpness witness for `n = 2` over `ℚ`:
`(X + 1) * (X + C (3 / 2))` belongs to the Bernstein–Sato ideal of `genericSymDet ℚ 2`, whereas
`X + 1` alone does not. -/
theorem exists_nontrivial_bernsteinSatoIdeal_genericSymDet_mem_and_notMem :
    ∃ p q : ℚ[X],
      p ∈ bernsteinSatoIdeal ℚ (Sym2 (Fin 2)) (genericSymDet ℚ 2) ∧
      q ∉ bernsteinSatoIdeal ℚ (Sym2 (Fin 2)) (genericSymDet ℚ 2) := by
  refine ⟨symDetBPoly ℚ 2, Polynomial.X + 1, symDetBPoly_mem_bernsteinSatoIdeal ℚ 2, ?_⟩
  intro hmem
  have hdvd : symDetBPoly ℚ 2 ∣ Polynomial.X + Polynomial.C (1 : ℚ) := by
    simpa using symDetBPoly_dvd_of_mem_bernsteinSatoIdeal ℚ 2 hmem
  have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_add_C_ne_zero (1 : ℚ))
  rw [natDegree_symDetBPoly, Polynomial.natDegree_X_add_C] at hle
  omega

end KimuraTheorem

end WeylAlgebra
