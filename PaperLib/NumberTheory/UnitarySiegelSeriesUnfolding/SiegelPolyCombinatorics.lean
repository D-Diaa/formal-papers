module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.LocalSiegelSeries
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.InertFrameCount
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Shimura–Ikeda Local Hermitian Siegel Polynomials and Intertwining Functional Equation

This module constructs the canonical Shimura–Ikeda local Hermitian Siegel polynomial
`UnitarySiegel.siegelPoly` for all ranks `n` over an unramified quadratic étale algebra
`E/F` (both split and inert), proves its universal structural properties, closed forms for
`n = 1` and `n = 2`, and deduces palindromic coefficient symmetry and integer-weight
integrality/reciprocity from the intertwining-operator functional equation.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-! ### Section 1: Finite Integral Divisor Sublattices -/

section DivisorSublattices

/-- Predicate characterizing integral divisor sublattices of `O_E^n` modulo `ϖ^(v(det B) + 1)`. -/
def IsDivisorSublattice (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E)
    (M : Submodule (QuotOE U (hermDetVal U B + 1)) (Fin n → QuotOE U (hermDetVal U B + 1))) :
    Prop :=
  ∃ (G B' : Matrix (Fin n) (Fin n) O_E), B'.IsHermitian ∧ Gᴴ * B' * G = B ∧
    M = LinearMap.range (G.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin

theorem isDivisorSublattice_iff (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E)
    (M : Submodule (QuotOE U (hermDetVal U B + 1)) (Fin n → QuotOE U (hermDetVal U B + 1))) :
    IsDivisorSublattice U B M ↔
      ∃ (G B' : Matrix (Fin n) (Fin n) O_E), B'.IsHermitian ∧ Gᴴ * B' * G = B ∧
        M = LinearMap.range (G.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin := by rfl

/-- Finite subtype of integral divisor sublattices associated to `B`. -/
abbrev DivisorSublattice (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) :=
  { M : Submodule (QuotOE U (hermDetVal U B + 1)) (Fin n → QuotOE U (hermDetVal U B + 1)) //
    IsDivisorSublattice U B M }

/-- `DivisorSublattice U B` is finite for every `B`. -/
theorem finite_divisorSublattice (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : Finite (DivisorSublattice U B) :=
  have : Finite (Submodule (QuotOE U (hermDetVal U B + 1))
      (Fin n → QuotOE U (hermDetVal U B + 1))) :=
    Finite.of_injective (SetLike.coe : Submodule _ _ → Set _) SetLike.coe_injective
  Subtype.finite

private theorem mul_pow_varpi_cancel_OE (U : UnramifiedQuadEtale O F O_E E) (k : ℕ) {x y : O_E}
    (h : algebraMap O O_E (U.ϖ ^ k) * x = algebraMap O O_E (U.ϖ ^ k) * y) : x = y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    exact ih (U.mul_varpi_cancel_OE (by simpa [pow_succ', map_mul, mul_assoc] using h))

private theorem mul_cancel_of_quadNormInt_ne_zero (U : UnramifiedQuadEtale O F O_E E) {z : O_E}
    (hz : U.quadNormInt z ≠ 0) {x y : O_E} (h : z * x = z * y) : x = y := by
  rcases exists_unit_mul_pow_varpi U hz with ⟨k, u, hu⟩
  apply mul_pow_varpi_cancel_OE U k
  have h1 : algebraMap O O_E (U.quadNormInt z) * x = algebraMap O O_E (U.quadNormInt z) * y := by
    rw [U.algebraMap_O_OE_quadNormInt]
    calc z * star z * x = star z * (z * x) := by ring
      _ = star z * (z * y) := by rw [h]
      _ = z * star z * y := by ring
  rw [hu] at h1
  simpa only [map_mul, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] using
    congrArg (algebraMap O O_E ((u⁻¹ : Oˣ) : O) * ·) h1

private theorem matrix_mul_right_cancel (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {G A₁ A₂ : Matrix (Fin n) (Fin n) O_E} (hG : U.quadNormInt G.det ≠ 0)
    (h : A₁ * G = A₂ * G) : A₁ = A₂ := by
  have h1 := congrArg (· * G.adjugate) h
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h1
  ext i j; exact mul_cancel_of_quadNormInt_ne_zero U hG
    (by simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h1 i) j)

private theorem matrix_mul_left_cancel (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {G A₁ A₂ : Matrix (Fin n) (Fin n) O_E} (hG : U.quadNormInt G.det ≠ 0)
    (h : G * A₁ = G * A₂) : A₁ = A₂ := by
  have h1 := congrArg (G.adjugate * ·) h
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h1
  ext i j; exact mul_cancel_of_quadNormInt_ne_zero U hG
    (by simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h1 i) j)

private theorem isUnit_quadNormInt_iff (U : UnramifiedQuadEtale O F O_E E) (x : O_E) :
    IsUnit (U.quadNormInt x) ↔ IsUnit x :=
  ⟨fun h ↦ isUnit_of_mul_isUnit_left (U.algebraMap_O_OE_quadNormInt x ▸ h.map (algebraMap O O_E)),
    fun h ↦ h.map U.quadNormInt⟩

private theorem hermDetInt_factor (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B G B' : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hB' : B'.IsHermitian)
    (hG : Gᴴ * B' * G = B) :
    hermDetInt U B = U.quadNormInt G.det * hermDetInt U B' := by
  apply U.algebraMap_O_OE_inj
  rw [algebraMap_hermDetInt U hB, map_mul, U.algebraMap_O_OE_quadNormInt,
    algebraMap_hermDetInt U hB', ← hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

private theorem exists_mul_eq_pow_varpi_smul_one (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B G B' : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (hB' : B'.IsHermitian) (hG : Gᴴ * B' * G = B) :
    ∃ A : Matrix (Fin n) (Fin n) O_E,
      A * G = algebraMap O O_E (U.ϖ ^ hermDetVal U B) • (1 : Matrix (Fin n) (Fin n) O_E) := by
  rcases exists_unit_mul_pow_varpi U hdet with ⟨k, u, hu⟩
  have hk : k = hermDetVal U B := by
    rw [hermDetVal_def]; exact ((valO_eq_iff U hdet k).mpr ⟨u, hu⟩).symm
  have hpow : U.ϖ ^ hermDetVal U B =
      ((u⁻¹ : Oˣ) : O) * hermDetInt U B' * U.quadNormInt G.det := by
    rw [← hk, ← one_mul (U.ϖ ^ k), ← Units.inv_mul u, mul_assoc, ← hu,
      hermDetInt_factor U hB hB' hG]; ring
  refine ⟨(algebraMap O O_E (((u⁻¹ : Oˣ) : O) * hermDetInt U B') * star G.det) • G.adjugate, ?_⟩
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]; congr 1
  simp only [hpow, map_mul, U.algebraMap_O_OE_quadNormInt]; ring

private theorem exists_left_mul_of_range_le (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B G₁ B₁' G₂ : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (hB₁' : B₁'.IsHermitian) (hG₁ : G₁ᴴ * B₁' * G₁ = B)
    (hle : LinearMap.range (G₂.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin ≤
      LinearMap.range (G₁.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin) :
    ∃ W : Matrix (Fin n) (Fin n) O_E, G₂ = W * G₁ := by
  set d := hermDetVal U B; set π := QuotOE.mk U (d + 1)
  have hrow : ∀ i : Fin n, ∃ v : Fin n → QuotOE U (d + 1),
      (G₁.map π)ᵀ.mulVec v = fun j ↦ π (G₂ i j) := fun i ↦ by
    rcases hle ⟨Pi.single i 1, rfl⟩ with ⟨v, hv⟩
    refine ⟨v, funext fun j ↦ ?_⟩
    have hj := congrFun hv j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.map_apply] at hj ⊢
    rw [hj, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  choose v hv using hrow
  choose U₁ hU₁ using fun p : Fin n × Fin n ↦ Ideal.Quotient.mk_surjective (v p.1 p.2)
  let Umat : Matrix (Fin n) (Fin n) O_E := Matrix.of fun i k ↦ U₁ (i, k)
  have hmod : ∀ i j : Fin n,
      G₂ i j - (Umat * G₁) i j ∈ Ideal.span {algebraMap O O_E (U.ϖ ^ (d + 1))} := fun i j ↦ by
    apply Ideal.Quotient.eq.mp
    have h1 := congrFun (hv i) j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply] at h1
    change π (G₂ i j) = π ((Umat * G₁) i j)
    rw [Matrix.mul_apply, map_sum, ← h1]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_comm]; congr 1; exact (hU₁ (i, k)).symm
  choose R hR using fun p : Fin n × Fin n ↦ Ideal.mem_span_singleton.mp (hmod p.1 p.2)
  let Rmat : Matrix (Fin n) (Fin n) O_E := Matrix.of fun i j ↦ R (i, j)
  have hG₂_eq : G₂ = Umat * G₁ + algebraMap O O_E (U.ϖ ^ (d + 1)) • Rmat := Matrix.ext fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Rmat, Matrix.of_apply]
    linear_combination hR (i, j)
  rcases exists_mul_eq_pow_varpi_smul_one U hB hdet hB₁' hG₁ with ⟨A₁, hA₁⟩
  refine ⟨Umat + algebraMap O O_E U.ϖ • (Rmat * A₁), ?_⟩
  rw [add_mul, Matrix.smul_mul, Matrix.mul_assoc, hA₁, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, ← map_mul, ← pow_succ', hG₂_eq]

/-- **Coset uniqueness and witness invariance** for `DivisorSublattice`: any two integral
factorizations `(G₁, B₁')` and `(G₂, B₂')` of a nondegenerate Hermitian matrix `B` that
determine the same submodule modulo `ϖ^(v(det B) + 1)` differ by a unique left `GL_n(O_E)`
action `G₂ = u * G₁` and `B₁' = uᴴ * B₂' * u`. -/
theorem divisorSublattice_coset_unique (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B G₁ B₁' G₂ B₂' : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (hB₁' : B₁'.IsHermitian) (hG₁ : G₁ᴴ * B₁' * G₁ = B)
    (hB₂' : B₂'.IsHermitian) (hG₂ : G₂ᴴ * B₂' * G₂ = B)
    (hM : LinearMap.range (G₁.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin =
      LinearMap.range (G₂.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin) :
    ∃ u : GL (Fin n) O_E, G₂ = u.val * G₁ ∧ B₁' = u.valᴴ * B₂' * u.val := by
  obtain ⟨W₁, hW₁⟩ := exists_left_mul_of_range_le U hB hdet hB₁' hG₁ hM.symm.le
  obtain ⟨W₂, hW₂⟩ := exists_left_mul_of_range_le U hB hdet hB₂' hG₂ hM.le
  have hn₁ : U.quadNormInt G₁.det ≠ 0 :=
    fun h ↦ hdet (by rw [hermDetInt_factor U hB hB₁' hG₁, h, zero_mul])
  have hn₂ : U.quadNormInt G₂.det ≠ 0 :=
    fun h ↦ hdet (by rw [hermDetInt_factor U hB hB₂' hG₂, h, zero_mul])
  let u : GL (Fin n) O_E := ⟨W₁, W₂,
    matrix_mul_right_cancel U hn₂ (by rw [Matrix.mul_assoc, ← hW₂, ← hW₁, Matrix.one_mul]),
    matrix_mul_right_cancel U hn₁ (by rw [Matrix.mul_assoc, ← hW₁, ← hW₂, Matrix.one_mul])⟩
  refine ⟨u, hW₁, ?_⟩
  have hconj : G₁ᴴ * B₁' * G₁ = G₁ᴴ * (u.valᴴ * B₂' * u.val) * G₁ := by
    rw [hG₁, ← hG₂, hW₁, Matrix.conjTranspose_mul]; simp only [u, Matrix.mul_assoc]
  have hn₁H : U.quadNormInt G₁ᴴ.det ≠ 0 := by rwa [Matrix.det_conjTranspose, U.quadNormInt_star]
  exact matrix_mul_left_cancel U hn₁H
    (matrix_mul_right_cancel U hn₁ (by simpa only [Matrix.mul_assoc] using hconj))

/-- Chosen integral matrix `G` witnessing `M : DivisorSublattice U B`. -/
noncomputable def divisorSublatticeMat {U : UnramifiedQuadEtale O F O_E E} {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B) :
    Matrix (Fin n) (Fin n) O_E := M.2.choose

/-- Chosen integral Hermitian matrix `B'` witnessing `M : DivisorSublattice U B`. -/
noncomputable def divisorSublatticeHerm {U : UnramifiedQuadEtale O F O_E E} {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B) :
    Matrix (Fin n) (Fin n) O_E := M.2.choose_spec.choose

/-- Specification of the chosen witness `(divisorSublatticeMat M, divisorSublatticeHerm M)`. -/
theorem divisorSublattice_witness_spec {U : UnramifiedQuadEtale O F O_E E} {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B) :
    (divisorSublatticeHerm M).IsHermitian ∧
    (divisorSublatticeMat M)ᴴ * divisorSublatticeHerm M * divisorSublatticeMat M = B ∧
    M.1 = LinearMap.range
      ((divisorSublatticeMat M).map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin :=
  M.2.choose_spec.choose_spec

/-- Determinant-norm exponent `valO U (U.quadNormInt G.det)` of a divisor sublattice. -/
noncomputable def divisorExp (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) (M : DivisorSublattice U B) : ℕ :=
  valO U (U.quadNormInt (divisorSublatticeMat M).det)

/-- Residue-field rank `denomExpQuot U (B' mod ϖ)` of a divisor sublattice. -/
noncomputable def divisorResRank (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) (M : DivisorSublattice U B) : ℕ :=
  denomExpQuot U ((divisorSublatticeHerm M).map (QuotOE.mk U 1))

/-- `divisorExp U B M` is independent of the choice of witness `(G, B')`. -/
theorem divisorExp_eq (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B G B' : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (hB' : B'.IsHermitian) (hG : Gᴴ * B' * G = B)
    (hM : M.1 = LinearMap.range (G.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin) :
    divisorExp U B M = valO U (U.quadNormInt G.det) := by
  obtain ⟨hB₀, hG₀, hM₀⟩ := divisorSublattice_witness_spec M
  obtain ⟨u, hu, _⟩ := divisorSublattice_coset_unique U hB hdet hB₀ hG₀ hB' hG (hM₀.symm.trans hM)
  have hn₀ : U.quadNormInt (divisorSublatticeMat M).det ≠ 0 :=
    fun h ↦ hdet (by rw [hermDetInt_factor U hB hB₀ hG₀, h, zero_mul])
  have hnu : IsUnit (U.quadNormInt u.val.det) :=
    (Matrix.isUnit_det_of_invertible u.val).map U.quadNormInt
  rw [divisorExp, hu, Matrix.det_mul, map_mul, valO_mul U hnu.ne_zero hn₀, valO_unit U hnu,
    zero_add]

/-- `divisorResRank U B M` is independent of the choice of witness `(G, B')`. -/
theorem divisorResRank_eq (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B G B' : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (hB' : B'.IsHermitian) (hG : Gᴴ * B' * G = B)
    (hM : M.1 = LinearMap.range (G.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin) :
    divisorResRank U B M = denomExpQuot U (B'.map (QuotOE.mk U 1)) := by
  obtain ⟨hB₀, hG₀, hM₀⟩ := divisorSublattice_witness_spec M
  obtain ⟨u, _, huB⟩ := divisorSublattice_coset_unique U hB hdet hB₀ hG₀ hB' hG (hM₀.symm.trans hM)
  let uq : GL (Fin n) (QuotOE U 1) := Matrix.GeneralLinearGroup.map (QuotOE.mk U 1) u
  have hmap : (u.valᴴ * B' * u.val).map (QuotOE.mk U 1) =
      uq.valᴴ * B'.map (QuotOE.mk U 1) * uq.val := by rw [Matrix.map_mul, Matrix.map_mul]; rfl
  rw [divisorResRank, huB, hmap, denomExpQuot_conj_gl]

/-- `hermDetVal U B = divisorExp U B M + hermDetVal U (divisorSublatticeHerm M)`. -/
theorem hermDetVal_eq_divisorExp_add (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    hermDetVal U B = divisorExp U B M + hermDetVal U (divisorSublatticeHerm M) := by
  obtain ⟨hB₀, hG₀, _⟩ := divisorSublattice_witness_spec M
  have hfac := hermDetInt_factor U hB hB₀ hG₀
  rw [hermDetVal_def, hermDetVal_def, divisorExp, hfac, valO_mul U
    (fun h ↦ hdet (by rw [hfac, h, zero_mul])) (fun h ↦ hdet (by rw [hfac, h, mul_zero]))]

/-- `divisorExp U B M ≤ hermDetVal U B`. -/
theorem divisorExp_le_hermDetVal (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    divisorExp U B M ≤ hermDetVal U B := by
  rw [hermDetVal_eq_divisorExp_add U M hB hdet]; exact Nat.le_add_right _ _

private theorem range_one_eq_top (U : UnramifiedQuadEtale O F O_E E) {n e : ℕ} :
    LinearMap.range ((1 : Matrix (Fin n) (Fin n) O_E).map (QuotOE.mk U e))ᵀ.mulVecLin = ⊤ :=
  LinearMap.range_eq_top.mpr fun v ↦ ⟨v, by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one,
      Matrix.mulVecLin_apply, Matrix.one_mulVec]⟩

/-- The top submodule `⊤` is always a divisor sublattice (witnessed by `G = 1, B' = B`). -/
theorem top_isDivisorSublattice (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) : IsDivisorSublattice U B ⊤ :=
  ⟨1, B, hB, by simp, (range_one_eq_top U).symm⟩

/-- `divisorExp U B M = 0` iff `M = ⊤` (equivalently `G.det` is a unit). -/
theorem divisorExp_eq_zero_iff (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    divisorExp U B M = 0 ↔ M.1 = ⊤ := by
  obtain ⟨hB₀, hG₀, hM₀⟩ := divisorSublattice_witness_spec M
  have hn : U.quadNormInt (divisorSublatticeMat M).det ≠ 0 :=
    fun h ↦ hdet (by rw [hermDetInt_factor U hB hB₀ hG₀, h, zero_mul])
  refine ⟨fun h0 ↦ ?_, fun htop ↦ by
    rw [divisorExp_eq U M hB hdet hB (by simp) (htop.trans (range_one_eq_top U).symm),
      Matrix.det_one, map_one, valO_one]⟩
  rw [divisorExp, valO_eq_zero_iff_isUnit U hn, isUnit_quadNormInt_iff] at h0
  rw [hM₀, LinearMap.range_eq_top]
  intro v
  let Gq := (divisorSublatticeMat M).map (QuotOE.mk U (hermDetVal U B + 1))
  let Giq := (divisorSublatticeMat M)⁻¹.map (QuotOE.mk U (hermDetVal U B + 1))
  have hmul : Gqᵀ * Giqᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ h0,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
  exact ⟨Giqᵀ.mulVec v, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]⟩

private theorem exists_unit_mul_pow_varpi_inert (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) {x : O_E} (hx : x ≠ 0) :
    ∃ (m : ℕ) (u : O_Eˣ), x = (u : O_E) * algebraMap O O_E (U.ϖ ^ m) := by
  let _ : IsDomain O_E := U.inert_isDomain hinert
  let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
  set ϖE : O_E := algebraMap O O_E U.ϖ
  have hϖE : Irreducible ϖE := U.inert_irr hinert
  set m : ℕ := (IsDiscreteValuationRing.addVal O_E x).toNat
  have hm : (m : ENat) = IsDiscreteValuationRing.addVal O_E x :=
    ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hx)
  have hpow : IsDiscreteValuationRing.addVal O_E (ϖE ^ m) = m := by
    rw [IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖE, nsmul_one]
  rcases IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (show IsDiscreteValuationRing.addVal O_E (ϖE ^ m) ≤
        IsDiscreteValuationRing.addVal O_E x by rw [hpow, hm]) with ⟨c, hc⟩
  rcases IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (show IsDiscreteValuationRing.addVal O_E x ≤
        IsDiscreteValuationRing.addVal O_E (ϖE ^ m) by rw [hpow, hm]) with ⟨d, hd⟩
  have hcd : c * d = 1 := mul_left_cancel₀ (pow_ne_zero m hϖE.ne_zero)
    (by rw [mul_one, ← mul_assoc, ← hc, ← hd])
  exact ⟨m, ⟨c, d, hcd, mul_comm c d ▸ hcd⟩, by
    change x = c * algebraMap O O_E (U.ϖ ^ m); rw [hc, map_pow, mul_comm]⟩

/-- In the inert case `U.quadSign = -1`, every element of `O_E` has even norm valuation. -/
theorem even_valO_quadNormInt_of_inert (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) (x : O_E) : Even (valO U (U.quadNormInt x)) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : U.quadNormInt 0 = 0 :=
      U.algebraMap_O_OE_inj (by rw [U.algebraMap_O_OE_quadNormInt, zero_mul, map_zero])
    rw [h0, valO_zero]; exact ⟨0, rfl⟩
  · rcases exists_unit_mul_pow_varpi_inert U hinert hx with ⟨m, u, rfl⟩
    have hnu : IsUnit (U.quadNormInt (u : O_E)) := u.isUnit.map U.quadNormInt
    rw [map_mul, U.quadNormInt_algebraMap, ← pow_mul, mul_comm m 2,
      valO_mul U hnu.ne_zero (pow_ne_zero _ U.hϖ.ne_zero), valO_unit U hnu, zero_add,
      valO_pow, valO_varpi, mul_one]
    exact ⟨m, by omega⟩

/-- In the inert case `U.quadSign = -1`, `divisorExp U B M` is always even. -/
theorem even_divisorExp_of_inert (U : UnramifiedQuadEtale O F O_E E) (hinert : U.quadSign = -1)
    {n : ℕ} (B : Matrix (Fin n) (Fin n) O_E) (M : DivisorSublattice U B) :
    Even (divisorExp U B M) :=
  even_valO_quadNormInt_of_inert U hinert (divisorSublatticeMat M).det

private theorem denomExpQuot_one_diag_pow (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (a : Fin n → ℕ) :
    denomExpQuot U
        ((Matrix.diagonal fun i ↦ algebraMap O O_E (U.ϖ ^ a i)).map (QuotOE.mk U 1)) =
      ∑ i : Fin n, if a i = 0 then 1 else 0 := by
  classical
  rw [denomExpQuot_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pow_ne_zero _ U.hϖ.ne_zero, ↓reduceIte, valO_pow, valO_varpi, mul_one]
  cases a i <;> simp

private theorem card_fin_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)).card = k := by
  classical
  have h : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)).card = (Finset.range k).card :=
    Finset.card_bij (fun (j : Fin n) _ ↦ (j : ℕ))
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  exact h.trans (Finset.card_range k)

private theorem monotone_eq_zero_iff_lt_card {n : ℕ} {a : Fin n → ℕ} (ha : Monotone a) :
    let r := (Finset.univ.filter (fun i : Fin n ↦ a i = 0)).card
    ∀ i : Fin n, a i = 0 ↔ (i : ℕ) < r := by
  classical
  intro r i; constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) ⊆
        Finset.univ.filter (fun j : Fin n ↦ a j = 0) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.eq_zero_of_le_zero
        (hi ▸ ha (Nat.le_of_lt_succ (Finset.mem_filter.mp hj).2))⟩
    have := Finset.card_le_card hsub; rw [card_fin_lt _ (Nat.succ_le_of_lt i.2)] at this; omega
  · intro hlt; by_contra hne
    have hsub : Finset.univ.filter (fun j : Fin n ↦ a j = 0) ⊆
        Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        by_contra hge
        have := ha (Nat.le_of_not_lt hge); have := (Finset.mem_filter.mp hj).2; omega⟩
    have := Finset.card_le_card hsub; rw [card_fin_lt _ (le_of_lt i.2)] at this; omega

/-- General bounds for `denomExpQuot U (B' mod ϖ)` on any nondegenerate Hermitian `B'`. -/
theorem denomExpQuot_one_bounds (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B' : Matrix (Fin n) (Fin n) O_E} (hB' : B'.IsHermitian) (hdet' : B'.det ≠ 0) :
    denomExpQuot U (B'.map (QuotOE.mk U 1)) ≤ n ∧
    n - denomExpQuot U (B'.map (QuotOE.mk U 1)) ≤ hermDetVal U B' ∧
    (denomExpQuot U (B'.map (QuotOE.mk U 1)) = n ↔ IsUnit B'.det) := by
  classical
  obtain ⟨g, a, _, hdiag⟩ := jacobowitz_diag_varpi_pow U hB' hdet'
  have hval : hermDetVal U B' = ∑ i : Fin n, a i := by
    rw [← hermDetVal_conj_gl U g hB', hdiag, hermDetVal_diagonal_pow]
  have hr : denomExpQuot U (B'.map (QuotOE.mk U 1)) = ∑ i : Fin n, if a i = 0 then 1 else 0 := by
    let gq : GL (Fin n) (QuotOE U 1) := Matrix.GeneralLinearGroup.map (QuotOE.mk U 1) g
    have hmap : (g.valᴴ * B' * g.val).map (QuotOE.mk U 1) =
        gq.valᴴ * B'.map (QuotOE.mk U 1) * gq.val := by rw [Matrix.map_mul, Matrix.map_mul]; rfl
    rw [← denomExpQuot_conj_gl U gq, ← hmap, hdiag, denomExpQuot_one_diag_pow]
  have hle_n : denomExpQuot U (B'.map (QuotOE.mk U 1)) ≤ n := by
    rw [hr]
    exact le_trans
      (Finset.sum_le_sum (g := fun _ : Fin n ↦ 1) fun i _ ↦ by split_ifs <;> omega) (by simp)
  have hsub : n - denomExpQuot U (B'.map (QuotOE.mk U 1)) ≤ hermDetVal U B' := by
    have hadd : (∑ i : Fin n, if a i = 0 then 1 else 0) +
        (∑ i : Fin n, if a i = 0 then 0 else 1) = n := by
      rw [← Finset.sum_add_distrib]
      simpa using Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
        (by split_ifs <;> omega : (if a i = 0 then 1 else 0) + (if a i = 0 then 0 else 1) = 1)
    have hcomp : ∑ i : Fin n, (if a i = 0 then 0 else 1) ≤ ∑ i : Fin n, a i :=
      Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    rw [hr, hval]; omega
  refine ⟨hle_n, hsub, ?_⟩
  rw [← hermDetVal_eq_zero_iff_isUnit U hB' hdet', hr, hval]
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by
    have hall := Finset.sum_eq_zero_iff.mp h0
    exact (Finset.sum_congr rfl fun i hi ↦ show (if a i = 0 then 1 else 0) = 1 by
      simp [hall i hi]).trans (by simp)⟩
  have hall : ∀ i : Fin n, a i = 0 := fun i ↦ by
    by_contra hi
    have hlt : ∑ j : Fin n, (if a j = 0 then 1 else 0) < ∑ _j : Fin n, 1 :=
      Finset.sum_lt_sum (fun j _ ↦ by split_ifs <;> omega) ⟨i, Finset.mem_univ i, by simp [hi]⟩
    rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    exact lt_irrefl _ hlt
  simp [hall]

/-- Unified residue-field primitive representation density for any nondegenerate Hermitian `B'`. -/
theorem primRepDensity_eq_prod_denomExpQuot (U : UnramifiedQuadEtale O F O_E E)
    {n k : ℕ} (hnk : n ≤ k) {B' : Matrix (Fin n) (Fin n) O_E}
    (hB' : B'.IsHermitian) (hdet' : B'.det ≠ 0) :
    primRepDensity U 1 k B' =
      ∏ j ∈ Finset.range (2 * n - denomExpQuot U (B'.map (QuotOE.mk U 1))),
        (1 - ((U.quadSign : ℂ) * (U.resCard : ℂ)) ^ j *
          (((U.quadSign : ℂ) * (U.resCard : ℂ))⁻¹) ^ k) := by
  classical
  obtain ⟨g, a, hmono, hdiag⟩ := jacobowitz_diag_varpi_pow U hB' hdet'
  set r := denomExpQuot U (B'.map (QuotOE.mk U 1))
  have hr_card : r = (Finset.univ.filter (fun i : Fin n ↦ a i = 0)).card := by
    let gq : GL (Fin n) (QuotOE U 1) := Matrix.GeneralLinearGroup.map (QuotOE.mk U 1) g
    have hmap : (g.valᴴ * B' * g.val).map (QuotOE.mk U 1) =
        gq.valᴴ * B'.map (QuotOE.mk U 1) * gq.val := by rw [Matrix.map_mul, Matrix.map_mul]; rfl
    change denomExpQuot U (B'.map (QuotOE.mk U 1)) = _
    rw [← denomExpQuot_conj_gl U gq, ← hmap, hdiag, denomExpQuot_one_diag_pow, Finset.card_filter]
  have hiff : ∀ i : Fin n, a i = 0 ↔ (i : ℕ) < r := hr_card ▸ monotone_eq_zero_iff_lt_card hmono
  have hmod : (g.valᴴ * B' * g.val).map (QuotOE.mk U 1) =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < r then (1 : QuotOE U 1) else 0) := by
    rw [hdiag]; ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hi : (i : ℕ) < r
      · simp [hi, (hiff i).mpr hi]
      · simp only [hi, ↓reduceIte]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [Ideal.mem_span_singleton, pow_one]
        exact map_dvd (algebraMap O O_E) (dvd_pow_self U.ϖ (fun h ↦ hi ((hiff i).mp h)))
    · simp [hij]
  rw [← primRepDensity_conj_gl U 1 k g B']
  exact primRepDensity_diag U (denomExpQuot_one_bounds U hB' hdet').1 hnk hmod

private theorem divisorSublatticeHerm_spec (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (divisorSublatticeHerm M).IsHermitian ∧ (divisorSublatticeHerm M).det ≠ 0 := by
  obtain ⟨hB₀, hG₀, _⟩ := divisorSublattice_witness_spec M
  exact ⟨hB₀, (hermDetInt_eq_zero_iff U hB₀).not.mp
    (fun h ↦ hdet (by rw [hermDetInt_factor U hB hB₀ hG₀, h, mul_zero]))⟩

/-- `divisorResRank U B M ≤ n`. -/
theorem divisorResRank_le (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) : divisorResRank U B M ≤ n :=
  let ⟨hB₀, hdet'⟩ := divisorSublatticeHerm_spec U M hB hdet
  (denomExpQuot_one_bounds U hB₀ hdet').1

/-- `n - divisorResRank U B M ≤ hermDetVal U B - divisorExp U B M`. -/
theorem sub_divisorResRank_le (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    n - divisorResRank U B M ≤ hermDetVal U B - divisorExp U B M := by
  obtain ⟨hB₀, hdet'⟩ := divisorSublatticeHerm_spec U M hB hdet
  have := (denomExpQuot_one_bounds U hB₀ hdet').2.1
  have := hermDetVal_eq_divisorExp_add U M hB hdet
  rw [divisorResRank]; omega

/-- `divisorResRank U B M = n` iff `(divisorSublatticeHerm M).det` is a unit. -/
theorem divisorResRank_eq_iff_isUnit (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    divisorResRank U B M = n ↔ IsUnit (divisorSublatticeHerm M).det :=
  let ⟨hB₀, hdet'⟩ := divisorSublatticeHerm_spec U M hB hdet
  (denomExpQuot_one_bounds U hB₀ hdet').2.2

/-- Primitive representation density of `divisorSublatticeHerm M` in terms of `divisorResRank`. -/
theorem primRepDensity_divisorSublatticeHerm (U : UnramifiedQuadEtale O F O_E E) {n k : ℕ}
    (hnk : n ≤ k) {B : Matrix (Fin n) (Fin n) O_E} (M : DivisorSublattice U B)
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    primRepDensity U 1 k (divisorSublatticeHerm M) =
      ∏ j ∈ Finset.range (2 * n - divisorResRank U B M),
        (1 - ((U.quadSign : ℂ) * (U.resCard : ℂ)) ^ j *
          (((U.quadSign : ℂ) * (U.resCard : ℂ))⁻¹) ^ k) :=
  let ⟨hB₀, hdet'⟩ := divisorSublatticeHerm_spec U M hB hdet
  primRepDensity_eq_prod_denomExpQuot U hnk hB₀ hdet'

end DivisorSublattices

/-! ### Section 2: Canonical Shimura–Ikeda Local Hermitian Siegel Polynomial -/

section SiegelPolyDef

/-- Local unitary Siegel Euler factor `∏_{j=0}^{n-1} (1 - (ε q)^j X)` in `ℤ[X]`. -/
noncomputable def siegelEulerPoly (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n,
    (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X)

@[simp] theorem siegelEulerPoly_zero (U : UnramifiedQuadEtale O F O_E E) :
    siegelEulerPoly U 0 = 1 := by simp [siegelEulerPoly]

@[simp] theorem siegelEulerPoly_succ (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) :
    siegelEulerPoly U (n + 1) = siegelEulerPoly U n *
      (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ n) * Polynomial.X) := by
  simp [siegelEulerPoly, Finset.prod_range_succ]

@[simp] theorem siegelEulerPoly_eval_zero (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) :
    (siegelEulerPoly U n).eval 0 = 1 := by simp [siegelEulerPoly, Polynomial.eval_prod]

/-- Canonical Shimura–Ikeda local Hermitian Siegel polynomial `F_B(X) ∈ ℤ[X]` defined as the
explicit finite sum over integral divisor sublattices of `B`. -/
noncomputable def siegelPoly (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : Polynomial ℤ :=
  let _ : Finite (DivisorSublattice U B) := finite_divisorSublattice U B
  let _ : Fintype (DivisorSublattice U B) := Fintype.ofFinite (DivisorSublattice U B)
  ∑ M : DivisorSublattice U B,
    (Polynomial.C ((U.resCard : ℤ) ^ n) * Polynomial.X) ^ divisorExp U B M *
      ∏ j ∈ Finset.Ico n (2 * n - divisorResRank U B M),
        (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X)

/-- Unfolding formula for `siegelPoly U B` with respect to any `Fintype` instance on
`DivisorSublattice U B`. -/
theorem siegelPoly_eq_sum (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) [Fintype (DivisorSublattice U B)] :
    siegelPoly U B =
      ∑ M : DivisorSublattice U B,
        (Polynomial.C ((U.resCard : ℤ) ^ n) * Polynomial.X) ^ divisorExp U B M *
          ∏ j ∈ Finset.Ico n (2 * n - divisorResRank U B M),
            (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X) := by
  unfold siegelPoly; convert rfl

/-- Constant term normalization: `(siegelPoly U B).eval 0 = 1`. -/
theorem siegelPoly_eval_zero (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (siegelPoly U B).eval 0 = 1 := by
  let _ := finite_divisorSublattice U B; let _ := Fintype.ofFinite (DivisorSublattice U B)
  let Mtop : DivisorSublattice U B := ⟨⊤, top_isDivisorSublattice U hB⟩
  rw [siegelPoly_eq_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single Mtop]
  · simp [(divisorExp_eq_zero_iff U Mtop hB hdet).mpr rfl]
  · intro M _ hne
    have h0 : divisorExp U B M ≠ 0 :=
      fun h ↦ hne (Subtype.ext ((divisorExp_eq_zero_iff U M hB hdet).mp h))
    simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow h0]
  · exact fun h ↦ absurd (Finset.mem_univ Mtop) h

/-- Unimodular normalization: if `IsUnit B.det`, then `siegelPoly U B = 1`. -/
theorem siegelPoly_unimodular (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hunit : IsUnit B.det) :
    siegelPoly U B = 1 := by
  let _ := finite_divisorSublattice U B; let _ := Fintype.ofFinite (DivisorSublattice U B)
  have h10 : (1 : O_E) ≠ 0 := fun h ↦
    one_ne_zero (U.algebraMap_O_OE_inj (by rw [map_one, map_zero, h]))
  have hdet0 : B.det ≠ 0 := fun h ↦ by
    rcases hunit with ⟨u, hu⟩; have := u.mul_inv; rw [hu, h, zero_mul] at this; exact h10 this.symm
  have hdet := (hermDetInt_eq_zero_iff U hB).not.mpr hdet0
  have hval0 := (hermDetVal_eq_zero_iff_isUnit U hB hdet0).mpr hunit
  let Mtop : DivisorSublattice U B := ⟨⊤, top_isDivisorSublattice U hB⟩
  rw [siegelPoly_eq_sum, Finset.sum_eq_single Mtop]
  · have hrank : divisorResRank U B Mtop = n := by
      rw [divisorResRank_eq U Mtop hB hdet hB (by simp) (range_one_eq_top U).symm]
      exact (denomExpQuot_one_bounds U hB hdet0).2.2.mpr hunit
    rw [(divisorExp_eq_zero_iff U Mtop hB hdet).mpr rfl, hrank, show 2 * n - n = n by omega,
      Finset.Ico_self, Finset.prod_empty, pow_zero, mul_one]
  · exact fun M _ hne ↦ absurd (Subtype.ext ((divisorExp_eq_zero_iff U M hB hdet).mp
      (Nat.eq_zero_of_le_zero (hval0 ▸ divisorExp_le_hermDetVal U M hB hdet)))) hne
  · exact fun h ↦ absurd (Finset.mem_univ Mtop) h

private def transportLin (U : UnramifiedQuadEtale O F O_E E) {n e₁ e₂ : ℕ} (h : e₂ ≤ e₁)
    (A : Matrix (Fin n) (Fin n) O_E) :
    (Fin n → QuotOE U e₁) →ₛₗ[QuotOE.projLe U h] (Fin n → QuotOE U e₂) where
  toFun v := (A.map (QuotOE.mk U e₂))ᵀ.mulVec (fun i ↦ QuotOE.projLe U h (v i))
  map_add' u v := by
    rw [show (fun i ↦ QuotOE.projLe U h ((u + v) i)) =
      (fun i ↦ QuotOE.projLe U h (u i)) + (fun i ↦ QuotOE.projLe U h (v i)) from
      funext fun _ ↦ map_add _ _ _, Matrix.mulVec_add]
  map_smul' c v := by
    rw [show (fun i ↦ QuotOE.projLe U h ((c • v) i)) =
      QuotOE.projLe U h c • (fun i ↦ QuotOE.projLe U h (v i)) from
      funext fun _ ↦ map_mul _ _ _, Matrix.mulVec_smul]

private theorem transportLin_comp (U : UnramifiedQuadEtale O F O_E E) {n e₁ e₂ : ℕ}
    (h₁₂ : e₂ ≤ e₁) (h₂₁ : e₁ ≤ e₂) (A B : Matrix (Fin n) (Fin n) O_E) (hAB : A * B = 1)
    (v : Fin n → QuotOE U e₁) :
    transportLin U h₂₁ B (transportLin U h₁₂ A v) = v := by
  funext i
  trans ((A * B).map (QuotOE.mk U e₁))ᵀ.mulVec v i
  · simp only [transportLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
      QuotOE.projLe_mk, QuotOE.projLe_comp, QuotOE.projLe_refl, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [hAB, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.one_mulVec]

private theorem map_transportLin_range (U : UnramifiedQuadEtale O F O_E E) {n e₁ e₂ : ℕ}
    (h₁₂ : e₂ ≤ e₁) (h₂₁ : e₁ ≤ e₂) (A G : Matrix (Fin n) (Fin n) O_E) :
    let _ : RingHomSurjective (QuotOE.projLe U h₁₂) := ⟨QuotOE.projLe_surjective U h₁₂⟩
    Submodule.map (transportLin U h₁₂ A)
        (LinearMap.range (G.map (QuotOE.mk U e₁))ᵀ.mulVecLin) =
      LinearMap.range ((G * A).map (QuotOE.mk U e₂))ᵀ.mulVecLin := by
  let _ : RingHomSurjective (QuotOE.projLe U h₁₂) := ⟨QuotOE.projLe_surjective U h₁₂⟩
  ext w; simp only [Submodule.mem_map, LinearMap.mem_range]; constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨fun i ↦ QuotOE.projLe U h₁₂ (u i), funext fun i ↦ ?_⟩
    simp only [transportLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply,
      map_sum, map_mul, QuotOE.projLe_mk, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rintro ⟨u, rfl⟩
    refine ⟨(G.map (QuotOE.mk U e₁))ᵀ.mulVecLin (fun i ↦ QuotOE.projLe U h₂₁ (u i)),
      ⟨fun i ↦ QuotOE.projLe U h₂₁ (u i), rfl⟩, funext fun i ↦ ?_⟩
    simp only [transportLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply,
      map_sum, map_mul, QuotOE.projLe_mk, QuotOE.projLe_comp, QuotOE.projLe_refl,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `GL_n(O_E)`-invariance of the local Siegel polynomial:
`siegelPoly U (gᴴ * B * g) = siegelPoly U B`. -/
theorem siegelPoly_conj_gl (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (g : GL (Fin n) O_E) {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    siegelPoly U (g.valᴴ * B * g.val) = siegelPoly U B := by
  let B₁ := g.valᴴ * B * g.val
  have hB₁ : B₁.IsHermitian := by
    change (g.valᴴ * B * g.val)ᴴ = g.valᴴ * B * g.val
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.eq, Matrix.mul_assoc]
  have hdet₁ : hermDetInt U B₁ ≠ 0 := by
    rcases hermDetInt_conj_gl U g hB with ⟨u, hu⟩; rw [hu]; exact mul_ne_zero u.ne_zero hdet
  have hval : hermDetVal U B₁ = hermDetVal U B := hermDetVal_conj_gl U g hB
  have h₁₂ : hermDetVal U B₁ + 1 ≤ hermDetVal U B + 1 := by omega
  have h₂₁ : hermDetVal U B + 1 ≤ hermDetVal U B₁ + 1 := by omega
  let _ : RingHomSurjective (QuotOE.projLe U h₁₂) := ⟨QuotOE.projLe_surjective U h₁₂⟩
  let _ : RingHomSurjective (QuotOE.projLe U h₂₁) := ⟨QuotOE.projLe_surjective U h₂₁⟩
  let φ₁ := transportLin U h₁₂ g.val; let φ₂ := transportLin U h₂₁ g.inv
  let e : DivisorSublattice U B ≃ DivisorSublattice U B₁ :=
    { toFun := fun M ↦ ⟨Submodule.map φ₁ M.1, by
        rcases M.2 with ⟨G, B', hB', hG, hM⟩
        refine ⟨G * g.val, B', hB', ?_, hM ▸ map_transportLin_range U h₁₂ h₂₁ g.val G⟩
        rw [Matrix.conjTranspose_mul]; simp only [B₁, ← hG, Matrix.mul_assoc]⟩
      invFun := fun M ↦ ⟨Submodule.map φ₂ M.1, by
        rcases M.2 with ⟨G, B', hB', hG, hM⟩
        refine ⟨G * g.inv, B', hB', ?_, hM ▸ map_transportLin_range U h₂₁ h₁₂ g.inv G⟩
        rw [Matrix.conjTranspose_mul]
        calc g.invᴴ * Gᴴ * B' * (G * g.inv) = g.invᴴ * (Gᴴ * B' * G) * g.inv := by
              simp only [Matrix.mul_assoc]
          _ = (g.val * g.inv)ᴴ * B * (g.val * g.inv) := by
              rw [hG, Matrix.conjTranspose_mul]; simp only [B₁, Matrix.mul_assoc]
          _ = B := by rw [g.val_inv, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩
      left_inv := fun M ↦ Subtype.ext (SetLike.ext fun v ↦ by
        simp only [Submodule.mem_map]
        have hc := transportLin_comp U h₁₂ h₂₁ g.val g.inv g.val_inv
        exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hv⟩ ↦ (hc w ▸ hv) ▸ hw,
          fun hv ↦ ⟨φ₁ v, ⟨v, hv, rfl⟩, hc v⟩⟩)
      right_inv := fun M ↦ Subtype.ext (SetLike.ext fun v ↦ by
        simp only [Submodule.mem_map]
        have hc := transportLin_comp U h₂₁ h₁₂ g.inv g.val g.inv_val
        exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hv⟩ ↦ (hc w ▸ hv) ▸ hw,
          fun hv ↦ ⟨φ₂ v, ⟨v, hv, rfl⟩, hc v⟩⟩) }
  let _ : Finite (DivisorSublattice U B) := finite_divisorSublattice U B
  let _ : Fintype (DivisorSublattice U B) := Fintype.ofFinite (DivisorSublattice U B)
  let _ : Finite (DivisorSublattice U B₁) := finite_divisorSublattice U B₁
  let _ : Fintype (DivisorSublattice U B₁) := Fintype.ofFinite (DivisorSublattice U B₁)
  rw [siegelPoly_eq_sum U B₁, siegelPoly_eq_sum U B]; symm
  refine Fintype.sum_equiv e _ _ fun M ↦ ?_
  obtain ⟨hB₀, hG₀, hM₀⟩ := divisorSublattice_witness_spec M
  have hfac₁ : (divisorSublatticeMat M * g.val)ᴴ * divisorSublatticeHerm M *
      (divisorSublatticeMat M * g.val) = B₁ := by
    rw [Matrix.conjTranspose_mul]; simp only [B₁, ← hG₀, Matrix.mul_assoc]
  have heM : (e M).1 = LinearMap.range
      ((divisorSublatticeMat M * g.val).map (QuotOE.mk U (hermDetVal U B₁ + 1)))ᵀ.mulVecLin := by
    change Submodule.map φ₁ M.1 = _; rw [hM₀]; exact map_transportLin_range U h₁₂ h₂₁ g.val _
  have hexp : divisorExp U B₁ (e M) = divisorExp U B M := by
    rw [divisorExp_eq U (e M) hB₁ hdet₁ hB₀ hfac₁ heM, Matrix.det_mul, map_mul]
    have hu : IsUnit (U.quadNormInt g.val.det) :=
      (Matrix.isUnit_det_of_invertible g.val).map U.quadNormInt
    rw [valO_mul U (fun h ↦ hdet (by rw [hermDetInt_factor U hB hB₀ hG₀, h, zero_mul]))
      hu.ne_zero, valO_unit U hu, add_zero, divisorExp]
  rw [hexp, divisorResRank_eq U (e M) hB₁ hdet₁ hB₀ hfac₁ heM, divisorResRank]

/-- Degree bound: `(siegelPoly U B).natDegree ≤ hermDetVal U B`. -/
theorem siegelPoly_natDegree_le (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (siegelPoly U B).natDegree ≤ hermDetVal U B := by
  let _ : Finite (DivisorSublattice U B) := finite_divisorSublattice U B
  let _ : Fintype (DivisorSublattice U B) := Fintype.ofFinite (DivisorSublattice U B)
  rw [siegelPoly_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun M _ ↦ ?_
  have hlin : ∀ c : ℤ, (Polynomial.C c * Polynomial.X).natDegree ≤ 1 := fun c ↦
    le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
  have h1 : ((Polynomial.C ((U.resCard : ℤ) ^ n) * Polynomial.X) ^
      divisorExp U B M).natDegree ≤ divisorExp U B M :=
    le_trans Polynomial.natDegree_pow_le
      (le_trans (Nat.mul_le_mul_left _ (hlin _)) (by rw [mul_one]))
  have h2 : (∏ j ∈ Finset.Ico n (2 * n - divisorResRank U B M),
      (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) *
        Polynomial.X)).natDegree ≤ n - divisorResRank U B M := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) (le_trans (Finset.sum_le_sum
      (f := fun j ↦ (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) *
        Polynomial.X).natDegree) (g := fun _ ↦ 1) fun _ _ ↦
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (hlin _))) ?_)
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have := divisorResRank_le U M hB hdet; omega
  have hsum : divisorExp U B M + (n - divisorResRank U B M) ≤ hermDetVal U B := by
    have := divisorExp_le_hermDetVal U M hB hdet; have := sub_divisorResRank_le U M hB hdet; omega
  exact le_trans Polynomial.natDegree_mul_le (le_trans (Nat.add_le_add h1 h2) hsum)

/-- Evaluation of `siegelEulerPoly U n * siegelPoly U B` at `T = (ε q⁻¹)^k` (`k ≥ n`) equals
the weighted divisor-sublattice sum of primitive representation densities. -/
theorem siegelPoly_eval_primRep_sum (U : UnramifiedQuadEtale O F O_E E) {n k : ℕ}
    (hnk : n ≤ k) {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) [Fintype (DivisorSublattice U B)] :
    let T : ℂ := ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ k
    ((siegelEulerPoly U n * siegelPoly U B).map (Int.castRingHom ℂ)).eval T =
      ∑ M : DivisorSublattice U B,
        ((U.resCard : ℂ) ^ n * T) ^ divisorExp U B M *
          primRepDensity U 1 k (divisorSublatticeHerm M) := by
  intro T
  have hT : T = (((U.quadSign : ℂ) * (U.resCard : ℂ))⁻¹) ^ k := by
    dsimp only [T]; congr 1; rw [mul_inv]; rcases U.quadSign_eq with h | h <;> simp [h]
  rw [Polynomial.map_mul, Polynomial.eval_mul, siegelPoly_eq_sum, Polynomial.map_sum,
    ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom]
  rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_pow, Polynomial.eval_pow,
    Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C,
    Polynomial.map_X, Polynomial.eval_X, siegelEulerPoly, Polynomial.map_prod,
    Polynomial.eval_prod, Polynomial.map_prod, Polynomial.eval_prod]
  rw [show (Int.castRingHom ℂ) ((U.resCard : ℤ) ^ n) = (U.resCard : ℂ) ^ n by simp, mul_left_comm]
  congr 1
  have hr : n ≤ 2 * n - divisorResRank U B M := by have := divisorResRank_le U M hB hdet; omega
  have hterm : ∀ j : ℕ,
      ((1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X).map
          (Int.castRingHom ℂ)).eval T =
        1 - ((U.quadSign : ℂ) * (U.resCard : ℂ)) ^ j *
          (((U.quadSign : ℂ) * (U.resCard : ℂ))⁻¹) ^ k := fun j ↦ by simp [hT]
  simp_rw [hterm]
  rw [Finset.prod_range_mul_prod_Ico _ hr, primRepDensity_divisorSublatticeHerm U hnk M hB hdet]

end SiegelPolyDef

/-! ### Section 3: Closed-Form `n = 1` Formula and Explicit `n = 2` Polynomial -/

section ClosedForms

/-- Explicit closed-form local Hermitian Siegel polynomial for `n = 1` and valuation `a`:
`∑_{j=0}^{a} (q X)^j`. -/
noncomputable def siegelPolyOne (q a : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (a + 1), (Polynomial.C (q : ℤ) * Polynomial.X) ^ j

private theorem coeff_geom_poly (c : ℤ) (a j : ℕ) :
    (∑ k ∈ Finset.range (a + 1), (Polynomial.C c * Polynomial.X) ^ k).coeff j =
      if j ≤ a then c ^ j else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ k : ℕ, (Polynomial.lcoeff ℤ j) ((Polynomial.C c * Polynomial.X) ^ k) =
      if k = j then c ^ k else 0 := fun k ↦ by
    rw [Polynomial.lcoeff_apply, mul_pow, ← map_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = j <;> simp [h, Ne.symm]
  simp_rw [hterm]
  by_cases hj : j ≤ a
  · rw [Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h)]; simp [hj]
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) (by omega)

private theorem eval_geom_poly_map (c : ℤ) (m : ℕ) (z : ℂ) :
    ((∑ j ∈ Finset.range (m + 1), (Polynomial.C c * Polynomial.X) ^ j).map
        (Int.castRingHom ℂ)).eval z =
      ∑ j ∈ Finset.range (m + 1), ((c : ℂ) * z) ^ j := by
  rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

@[simp] theorem siegelPolyOne_eval_zero (q a : ℕ) : (siegelPolyOne q a).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, siegelPolyOne, coeff_geom_poly]; simp

theorem siegelPolyOne_coeff (q a j : ℕ) :
    (siegelPolyOne q a).coeff j = if j ≤ a then (q : ℤ) ^ j else 0 :=
  coeff_geom_poly (q : ℤ) a j

theorem siegelPolyOne_natDegree {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (siegelPolyOne q a).natDegree = a :=
  le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rw [siegelPolyOne_coeff]; simp [not_le.mpr hj])
    (Polynomial.le_natDegree_of_ne_zero (by rw [siegelPolyOne_coeff]; simp [hq]))

theorem siegelPolyOne_leadingCoeff {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (siegelPolyOne q a).leadingCoeff = (q : ℤ) ^ a := by
  rw [Polynomial.leadingCoeff, siegelPolyOne_natDegree hq a, siegelPolyOne_coeff]; simp

/-- Functional equation for `siegelPolyOne`: `F(q^{-2} z^{-1}) = (q z)^{-a} F(z)`. -/
theorem siegelPolyOne_funcEq {q : ℕ} (hq : q ≠ 0) (a : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ((siegelPolyOne q a).map (Int.castRingHom ℂ)).eval ((q : ℂ) ^ (-2 : ℤ) * z⁻¹) =
      ((q : ℂ) * z) ^ (-(a : ℤ)) * ((siegelPolyOne q a).map (Int.castRingHom ℂ)).eval z := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hqz : (q : ℂ) * z ≠ 0 := mul_ne_zero hqC hz
  rw [siegelPolyOne, eval_geom_poly_map, eval_geom_poly_map, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (q : ℂ) * ((q : ℂ) ^ (-2 : ℤ) * z⁻¹) = ((q : ℂ) * z)⁻¹ := by
    rw [zpow_neg, zpow_two]; field_simp [hqC, hz]
  simp only [Int.cast_natCast, show a + 1 - 1 - j = a - j by omega]
  rw [h1, inv_pow, zpow_neg, zpow_natCast]
  have hpow : ((q : ℂ) * z) ^ a = ((q : ℂ) * z) ^ j * ((q : ℂ) * z) ^ (a - j) := by
    rw [← pow_add, Nat.add_sub_of_le hja]
  field_simp [hqz, pow_ne_zero _ hqz]; rw [hpow]; ring

/-- Shifted norm-sign evaluation of `siegelPolyOne`. -/
theorem siegelPolyOne_eval_shifted {q : ℕ} (hq : q ≠ 0) (a : ℕ) (ε : ℤ) (Y : ℂ) :
    ((siegelPolyOne q a).map (Int.castRingHom ℂ)).eval ((ε : ℂ) * (q : ℂ)⁻¹ * Y) =
      ∑ j ∈ Finset.range (a + 1), ((ε : ℂ) * Y) ^ j := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [siegelPolyOne, eval_geom_poly_map]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Int.cast_natCast]; congr 1; field_simp [hqC]

/-- Vanishing at `-q⁻¹`: `siegelPolyOne q a` vanishes at `-q⁻¹` iff `Odd a`. -/
theorem siegelPolyOne_eval_neg_inv_eq_zero_iff {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    ((siegelPolyOne q a).map (Int.castRingHom ℂ)).eval (-(q : ℂ)⁻¹) = 0 ↔ Odd a := by
  have h := siegelPolyOne_eval_shifted hq a (-1) 1
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, mul_one] at h; rw [h]
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j) =
      if Even m then 1 else 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · simp [hk, Nat.even_add_one, hk.neg_one_pow, pow_succ]
      · simp [hk, Nat.even_add_one, (Nat.not_even_iff_odd.mp hk).neg_one_pow, pow_succ]
  rw [hsum a]
  rcases Nat.even_or_odd a with ha | ha <;> simp [ha, Nat.not_odd_iff_even, Nat.not_even_iff_odd]

private theorem sum_telescoping_split {R : Type*} [CommRing R] (t : R) :
    ∀ a : ℕ, ∑ s ∈ Finset.range (a + 1),
        ((s + 1 : ℕ) : R) * (t ^ s * if s = a then 1 else 1 - t) =
      ∑ j ∈ Finset.range (a + 1), t ^ j := fun a ↦ by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j ↦ t ^ j)]
    have hsplit : ∑ s ∈ Finset.range (a + 1),
          ((s + 1 : ℕ) : R) * (t ^ s * if s = a + 1 then 1 else 1 - t) =
        (∑ s ∈ Finset.range (a + 1),
          ((s + 1 : ℕ) : R) * (t ^ s * if s = a then 1 else 1 - t)) -
        ((a + 1 : ℕ) : R) * t ^ (a + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pow_succ]
      have hpre : ∑ s ∈ Finset.range a, ((s + 1 : ℕ) : R) *
            (t ^ s * if s = a + 1 then 1 else 1 - t) =
          ∑ s ∈ Finset.range a, ((s + 1 : ℕ) : R) * (t ^ s * if s = a then 1 else 1 - t) :=
        Finset.sum_congr rfl fun s hs ↦ by
          have := Finset.mem_range.mp hs; simp [show s ≠ a by omega, show s ≠ a + 1 by omega]
      rw [hpre]; ring
    rw [hsplit, ih, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; push_cast; ring

private theorem sum_telescoping_inert {R : Type*} [CommRing R] (t : R) (a : ℕ) :
    ∑ c ∈ Finset.range (a / 2 + 1), t ^ (2 * c) * (if 2 * c = a then 1 else 1 + t) =
      ∑ j ∈ Finset.range (a + 1), t ^ j := by
  have hodd : ∀ m : ℕ, ∑ c ∈ Finset.range m, t ^ (2 * c) * (1 + t) =
      ∑ j ∈ Finset.range (2 * m), t ^ j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]; ring
  rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega, Finset.sum_range_succ,
      Finset.sum_range_succ (fun j ↦ t ^ j), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
      ← hodd m]
    congr 1; exact Finset.sum_congr rfl fun c hc ↦ by
      have := Finset.mem_range.mp hc; simp [show 2 * c ≠ 2 * m by omega]
  · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      ← hodd (m + 1)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [show 2 * c ≠ 2 * m + 1 by omega]

section RankOneBridge

private theorem diag1_eq_const {R : Type*} [Zero R] (x : R) :
    Matrix.diagonal ![x] = Matrix.diagonal (fun _ : Fin 1 ↦ x) := by
  ext i j; fin_cases i; fin_cases j; rfl

private theorem diag1_isHermitian (U : UnramifiedQuadEtale O F O_E E) (a : O) :
    (Matrix.diagonal ![algebraMap O O_E a]).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by fin_cases i; fin_cases j; simp [U.star_algebraMap_O_OE]

private theorem diag1_hermDetVal (U : UnramifiedQuadEtale O F O_E E) (a : ℕ) :
    hermDetVal U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a)]) = a := by
  rw [diag1_eq_const, hermDetVal_diagonal_pow]; simp

private theorem range_diag1_eq_of_unit (U : UnramifiedQuadEtale O F O_E E) {e : ℕ}
    (u : O_Eˣ) (x : O_E) :
    LinearMap.range ((Matrix.diagonal ![(u : O_E) * x]).map (QuotOE.mk U e))ᵀ.mulVecLin =
      LinearMap.range ((Matrix.diagonal ![x]).map (QuotOE.mk U e))ᵀ.mulVecLin := by
  ext v; simp only [LinearMap.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun i ↦ QuotOE.mk U e (u : O_E) * w i, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨fun i ↦ QuotOE.mk U e ((u⁻¹ : O_Eˣ) : O_E) * w i, ?_⟩⟩
  · funext i; rcases Fin.eq_zero i with rfl; have := congrFun hw 0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      map_mul] at this ⊢
    rw [← this]; ring
  · funext i; rcases Fin.eq_zero i with rfl; have := congrFun hw 0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero] at this ⊢
    rw [← this, map_mul, show QuotOE.mk U e (u : O_E) * QuotOE.mk U e x *
        (QuotOE.mk U e ((u⁻¹ : O_Eˣ) : O_E) * w 0) =
      QuotOE.mk U e ((u : O_E) * ((u⁻¹ : O_Eˣ) : O_E)) * (QuotOE.mk U e x * w 0) by
        rw [map_mul]; ring, Units.mul_inv, map_one, one_mul]

private theorem valO_unit_mul_pow (U : UnramifiedQuadEtale O F O_E E) {u : O} (hu : IsUnit u)
    (k : ℕ) : valO U (u * U.ϖ ^ k) = k := by
  rw [valO_mul U hu.ne_zero (pow_ne_zero k U.hϖ.ne_zero), valO_unit U hu, zero_add,
    valO_pow, valO_varpi, mul_one]

private theorem diag1_hermDetInt_ne (U : UnramifiedQuadEtale O F O_E E) (a : ℕ) :
    hermDetInt U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a)]) ≠ 0 := by
  rw [diag1_eq_const, hermDetInt_diagonal]; simpa using pow_ne_zero a U.hϖ.ne_zero

private theorem denomExpQuot_one_diag1_pow (U : UnramifiedQuadEtale O F O_E E) (k : ℕ) :
    denomExpQuot U ((Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ k)]).map (QuotOE.mk U 1)) =
      if k = 0 then 1 else 0 := by
  rw [diag1_eq_const, denomExpQuot_one_diag_pow, Fin.sum_univ_one]

private theorem siegelPoly_one_diag_pow_split (U : UnramifiedQuadEtale O F O_E E)
    (hsplit : U.quadSign = 1) (a : ℕ) :
    siegelPoly U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a)]) = siegelPolyOne U.resCard a := by
  rcases U.split_compat hsplit with ⟨eO, _, _⟩
  let B : Matrix (Fin 1) (Fin 1) O_E := Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a)]
  have hB := diag1_isHermitian U (U.ϖ ^ a); have hvalB := diag1_hermDetVal U a
  have hdetB := diag1_hermDetInt_ne U a
  let Idx := { p : Fin (a + 1) × Fin (a + 1) // p.1.1 + p.2.1 ≤ a }
  let gElt : Idx → O_E := fun p ↦ eO.symm ⟨U.ϖ ^ p.1.1.1, U.ϖ ^ p.1.2.1⟩
  let Gmat : Idx → Matrix (Fin 1) (Fin 1) O_E := fun p ↦ Matrix.diagonal ![gElt p]
  let B'mat : Idx → Matrix (Fin 1) (Fin 1) O_E :=
    fun p ↦ Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ (a - (p.1.1.1 + p.1.2.1)))]
  have hfac : ∀ p : Idx, (Gmat p)ᴴ * B'mat p * Gmat p = B := fun p ↦ by
    ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
    simp only [Gmat, B'mat, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    apply eO.injective
    change eO (star (gElt p) * algebraMap O O_E (U.ϖ ^ (a - (p.1.1.1 + p.1.2.1))) * gElt p) =
      eO (algebraMap O O_E (U.ϖ ^ a))
    rw [map_mul, map_mul, map_star, AlgHomClass.commutes, AlgHomClass.commutes]
    change star (eO (gElt p)) * algebraMap O (SwapProd O) (U.ϖ ^ (a - (p.1.1.1 + p.1.2.1))) *
      eO (gElt p) = algebraMap O (SwapProd O) (U.ϖ ^ a)
    rw [show eO (gElt p) = ⟨U.ϖ ^ p.1.1.1, U.ϖ ^ p.1.2.1⟩ from eO.apply_symm_apply _]
    ext <;> simp only [SwapProd.fst_mul, SwapProd.snd_mul, SwapProd.fst_star, SwapProd.snd_star,
      SwapProd.fst_algebraMap, SwapProd.snd_algebraMap, Algebra.algebraMap_self,
      RingHom.id_apply] <;>
      rw [← pow_add, ← pow_add] <;> exact congrArg (U.ϖ ^ ·) (by have := p.2; omega)
  have hnorm_eO : ∀ x : O_E, U.quadNormInt x = (eO x).fst * (eO x).snd := fun x ↦ by
    apply U.algebraMap_O_OE_inj; apply eO.injective
    change eO (algebraMap O O_E (U.quadNormInt x)) =
      eO (algebraMap O O_E ((eO x).fst * (eO x).snd))
    rw [U.algebraMap_O_OE_quadNormInt, map_mul, map_star, AlgHomClass.commutes]
    ext <;> simp [mul_comm]
  let toDiv : Idx → DivisorSublattice U B := fun p ↦
    ⟨LinearMap.range ((Gmat p).map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin,
      ⟨Gmat p, B'mat p, diag1_isHermitian U _, hfac p, rfl⟩⟩
  have hbij : Function.Bijective toDiv := by
    refine ⟨fun p₁ p₂ heq ↦ ?_, fun M ↦ ?_⟩
    · obtain ⟨u, hu, _⟩ := divisorSublattice_coset_unique U hB hdetB (diag1_isHermitian U _)
        (hfac p₁) (diag1_isHermitian U _) (hfac p₂) (congrArg Subtype.val heq)
      have h00 := congrArg eO (congrFun (congrFun hu 0) 0)
      simp only [Gmat, gElt, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero, map_mul, eO.apply_symm_apply] at h00
      rcases ((show u.val 0 0 = u.val.det from (Matrix.det_fin_one u.val).symm) ▸
        (Matrix.isUnit_det_of_invertible u.val).map eO.toRingHom) with ⟨w, hw⟩
      have huf : IsUnit (eO (u.val 0 0)).fst := isUnit_iff_exists_inv.mpr
        ⟨(w⁻¹ : (SwapProd O)ˣ).val.fst, by
          have := congrArg SwapProd.fst w.mul_inv; rwa [hw] at this⟩
      have hus : IsUnit (eO (u.val 0 0)).snd := isUnit_iff_exists_inv.mpr
        ⟨(w⁻¹ : (SwapProd O)ˣ).val.snd, by
          have := congrArg SwapProd.snd w.mul_inv; rwa [hw] at this⟩
      have hc : p₂.1.1.1 = p₁.1.1.1 := by
        have hv := congrArg (fun x ↦ valO U x.fst) h00
        simpa only [SwapProd.fst_mul, valO_pow, valO_varpi, mul_one, valO_unit_mul_pow U huf]
          using hv
      have hd : p₂.1.2.1 = p₁.1.2.1 := by
        have hv := congrArg (fun x ↦ valO U x.snd) h00
        simpa only [SwapProd.snd_mul, valO_pow, valO_varpi, mul_one, valO_unit_mul_pow U hus]
          using hv
      exact Subtype.ext (Prod.ext (Fin.ext hc.symm) (Fin.ext hd.symm))
    · obtain ⟨hB₀, hG₀, hM₀⟩ := divisorSublattice_witness_spec M; set G := divisorSublatticeMat M
      have hn : (eO (G 0 0)).fst * (eO (G 0 0)).snd ≠ 0 := by
        rw [← hnorm_eO, ← Matrix.det_fin_one G]
        exact fun h ↦ hdetB (by rw [hermDetInt_factor U hB hB₀ hG₀, h, zero_mul])
      rcases exists_unit_mul_pow_varpi U (left_ne_zero_of_mul hn) with ⟨c, u₁, hu₁⟩
      rcases exists_unit_mul_pow_varpi U (right_ne_zero_of_mul hn) with ⟨d, u₂, hu₂⟩
      have hcd : c + d ≤ a := by
        have hle := divisorExp_le_hermDetVal U M hB hdetB
        rwa [divisorExp, Matrix.det_fin_one, hnorm_eO, hu₁, hu₂, hvalB,
          show (u₁ : O) * U.ϖ ^ c * ((u₂ : O) * U.ϖ ^ d) =
            ((u₁ * u₂ : Oˣ) : O) * U.ϖ ^ (c + d) by rw [pow_add]; simp; ring,
          valO_unit_mul_pow U (u₁ * u₂).isUnit] at hle
      let p : Idx := ⟨(⟨c, by omega⟩, ⟨d, by omega⟩), hcd⟩
      let w : O_Eˣ := ⟨eO.symm ⟨(u₁ : O), (u₂ : O)⟩,
        eO.symm ⟨((u₁⁻¹ : Oˣ) : O), ((u₂⁻¹ : Oˣ) : O)⟩,
        eO.injective (by
          change eO (eO.symm _ * eO.symm _) = eO 1
          rw [map_mul, eO.apply_symm_apply, eO.apply_symm_apply, map_one]; ext <;> simp),
        eO.injective (by
          change eO (eO.symm _ * eO.symm _) = eO 1
          rw [map_mul, eO.apply_symm_apply, eO.apply_symm_apply, map_one]; ext <;> simp)⟩
      have hGeq : G = Matrix.diagonal ![(w : O_E) * gElt p] := by
        ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl; apply eO.injective
        change eO (G 0 0) = eO ((w : O_E) * gElt p)
        rw [map_mul, eO.apply_symm_apply, eO.apply_symm_apply]; exact SwapProd.ext hu₁ hu₂
      refine ⟨p, Subtype.ext ?_⟩
      change LinearMap.range ((Gmat p).map _)ᵀ.mulVecLin = M.1
      rw [hM₀, hGeq]; exact (range_diag1_eq_of_unit U w (gElt p)).symm
  let _ : Finite (DivisorSublattice U B) := finite_divisorSublattice U B
  let _ : Fintype (DivisorSublattice U B) := Fintype.ofFinite (DivisorSublattice U B)
  have hterm : ∀ p : Idx,
      (Polynomial.C (U.resCard : ℤ) * Polynomial.X) ^ (p.1.1.1 + p.1.2.1) *
        (if p.1.1.1 + p.1.2.1 = a then 1 else 1 - Polynomial.C (U.resCard : ℤ) * Polynomial.X) =
      (Polynomial.C ((U.resCard : ℤ) ^ 1) * Polynomial.X) ^ divisorExp U B (toDiv p) *
        ∏ j ∈ Finset.Ico 1 (2 * 1 - divisorResRank U B (toDiv p)),
          (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X) := fun p ↦ by
    have hexp : divisorExp U B (toDiv p) = p.1.1.1 + p.1.2.1 := by
      rw [divisorExp_eq U (toDiv p) hB hdetB (diag1_isHermitian U _) (hfac p) rfl,
        Matrix.det_fin_one]
      change valO U (U.quadNormInt (gElt p)) = _
      rw [hnorm_eO, show eO (gElt p) = ⟨U.ϖ ^ p.1.1.1, U.ϖ ^ p.1.2.1⟩ from eO.apply_symm_apply _,
        ← pow_add, valO_pow, valO_varpi, mul_one]
    have hrank : divisorResRank U B (toDiv p) = if p.1.1.1 + p.1.2.1 = a then 1 else 0 := by
      rw [divisorResRank_eq U (toDiv p) hB hdetB (diag1_isHermitian U _) (hfac p) rfl,
        denomExpQuot_one_diag1_pow]
      by_cases h : p.1.1.1 + p.1.2.1 = a <;>
        simp [h, show ¬p.1.1.1 + p.1.2.1 = a → a - (p.1.1.1 + p.1.2.1) ≠ 0 by
          intro hne; have := p.2; omega]
    rw [hexp, hrank, pow_one, hsplit]
    by_cases h : p.1.1.1 + p.1.2.1 = a
    · simp [h]
    · simp only [h, ↓reduceIte, show Finset.Ico 1 (2 * 1 - 0) = {1} by decide,
        Finset.prod_singleton, pow_one, one_mul]
  rw [siegelPoly_eq_sum U B, ← Fintype.sum_equiv (Equiv.ofBijective toDiv hbij) _ _ hterm]
  let eIdx : Idx ≃ Σ s : Fin (a + 1), Fin (s.1 + 1) :=
    { toFun := fun p ↦ ⟨⟨p.1.1.1 + p.1.2.1, Nat.lt_succ_of_le p.2⟩,
        ⟨p.1.1.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      invFun := fun ⟨s, c⟩ ↦ ⟨(⟨c.1, by omega⟩, ⟨s.1 - c.1, by omega⟩), by dsimp only; omega⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega)))
      right_inv := fun ⟨s, c⟩ ↦ Sigma.ext (Fin.ext (by dsimp only; omega))
        ((Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl) }
  rw [Fintype.sum_equiv eIdx _ (fun x : Σ s : Fin (a + 1), Fin (s.1 + 1) ↦
    (Polynomial.C (U.resCard : ℤ) * Polynomial.X) ^ x.1.1 *
      if x.1.1 = a then 1 else 1 - Polynomial.C (U.resCard : ℤ) * Polynomial.X)
    (fun p ↦ by simp [eIdx]), Fintype.sum_sigma]
  have hinner : ∑ s : Fin (a + 1), ∑ _c : Fin (s.1 + 1),
        (Polynomial.C (U.resCard : ℤ) * Polynomial.X) ^ s.1 *
          (if s.1 = a then 1 else 1 - Polynomial.C (U.resCard : ℤ) * Polynomial.X) =
      ∑ s : Fin (a + 1), ((s.1 + 1 : ℕ) : Polynomial ℤ) *
        ((Polynomial.C (U.resCard : ℤ) * Polynomial.X) ^ s.1 *
          if s.1 = a then 1 else 1 - Polynomial.C (U.resCard : ℤ) * Polynomial.X) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner, Fin.sum_univ_eq_sum_range (fun s ↦ ((s + 1 : ℕ) : Polynomial ℤ) *
    ((Polynomial.C (U.resCard : ℤ) * Polynomial.X) ^ s *
      if s = a then 1 else 1 - Polynomial.C (U.resCard : ℤ) * Polynomial.X))]
  exact sum_telescoping_split (Polynomial.C (U.resCard : ℤ) * Polynomial.X) a

private theorem siegelPoly_one_diag_pow_inert (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) (a : ℕ) :
    siegelPoly U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a)]) = siegelPolyOne U.resCard a := by
  let B : Matrix (Fin 1) (Fin 1) O_E := Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a)]
  have hB := diag1_isHermitian U (U.ϖ ^ a); have hvalB := diag1_hermDetVal U a
  have hdetB := diag1_hermDetInt_ne U a
  let Gmat : Fin (a / 2 + 1) → Matrix (Fin 1) (Fin 1) O_E :=
    fun c ↦ Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ c.1)]
  let B'mat : Fin (a / 2 + 1) → Matrix (Fin 1) (Fin 1) O_E :=
    fun c ↦ Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ (a - 2 * c.1))]
  have hfac : ∀ c : Fin (a / 2 + 1), (Gmat c)ᴴ * B'mat c * Gmat c = B := fun c ↦ by
    ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
    simp only [Gmat, B'mat, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [U.star_algebraMap_O_OE, ← map_mul, ← map_mul, ← pow_add, ← pow_add]
    exact congrArg (algebraMap O O_E) (congrArg (U.ϖ ^ ·) (by omega))
  let toDiv : Fin (a / 2 + 1) → DivisorSublattice U B := fun c ↦
    ⟨LinearMap.range ((Gmat c).map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin,
      ⟨Gmat c, B'mat c, diag1_isHermitian U _, hfac c, rfl⟩⟩
  have hbij : Function.Bijective toDiv := by
    refine ⟨fun c₁ c₂ heq ↦ ?_, fun M ↦ ?_⟩
    · obtain ⟨u, hu, _⟩ := divisorSublattice_coset_unique U hB hdetB (diag1_isHermitian U _)
        (hfac c₁) (diag1_isHermitian U _) (hfac c₂) (congrArg Subtype.val heq)
      have h00 := congrArg (fun x ↦ valO U (U.quadNormInt x)) (congrFun (congrFun hu 0) 0)
      have hu0 : IsUnit (U.quadNormInt (u.val 0 0)) :=
        Matrix.det_fin_one u.val ▸ (Matrix.isUnit_det_of_invertible u.val).map U.quadNormInt
      simp only [Gmat, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero, map_mul, U.quadNormInt_algebraMap, ← pow_mul,
        valO_pow, valO_varpi, mul_one, valO_unit_mul_pow U hu0] at h00
      exact Fin.ext (by omega)
    · obtain ⟨hB₀, hG₀, hM₀⟩ := divisorSublattice_witness_spec M; set G := divisorSublatticeMat M
      have hn : U.quadNormInt (G 0 0) ≠ 0 := by
        rw [← Matrix.det_fin_one G]
        exact fun h ↦ hdetB (by rw [hermDetInt_factor U hB hB₀ hG₀, h, zero_mul])
      have hx0 : G 0 0 ≠ 0 := fun h ↦ hn (U.algebraMap_O_OE_inj (by
        rw [U.algebraMap_O_OE_quadNormInt, h, zero_mul, map_zero]))
      rcases exists_unit_mul_pow_varpi_inert U hinert hx0 with ⟨c, w, hw⟩
      have hle : 2 * c ≤ a := by
        have h1 := divisorExp_le_hermDetVal U M hB hdetB
        rw [divisorExp, Matrix.det_fin_one, hvalB] at h1
        change valO U (U.quadNormInt (G 0 0)) ≤ a at h1
        rwa [hw, map_mul, U.quadNormInt_algebraMap, ← pow_mul, mul_comm c 2,
          valO_unit_mul_pow U (w.isUnit.map U.quadNormInt)] at h1
      let cf : Fin (a / 2 + 1) := ⟨c, by omega⟩
      have hGeq : G = Matrix.diagonal ![(w : O_E) * algebraMap O O_E (U.ϖ ^ cf.1)] := by
        ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl; exact hw
      refine ⟨cf, Subtype.ext ?_⟩
      change LinearMap.range ((Gmat cf).map _)ᵀ.mulVecLin = M.1
      rw [hM₀, hGeq]; exact (range_diag1_eq_of_unit U w _).symm
  let _ : Finite (DivisorSublattice U B) := finite_divisorSublattice U B
  let _ : Fintype (DivisorSublattice U B) := Fintype.ofFinite (DivisorSublattice U B)
  have hterm : ∀ c : Fin (a / 2 + 1),
      (Polynomial.C (U.resCard : ℤ) * Polynomial.X) ^ (2 * c.1) *
        (if 2 * c.1 = a then 1 else 1 + Polynomial.C (U.resCard : ℤ) * Polynomial.X) =
      (Polynomial.C ((U.resCard : ℤ) ^ 1) * Polynomial.X) ^ divisorExp U B (toDiv c) *
        ∏ j ∈ Finset.Ico 1 (2 * 1 - divisorResRank U B (toDiv c)),
          (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X) := fun c ↦ by
    have hexp : divisorExp U B (toDiv c) = 2 * c.1 := by
      rw [divisorExp_eq U (toDiv c) hB hdetB (diag1_isHermitian U _) (hfac c) rfl,
        Matrix.det_fin_one]
      change valO U (U.quadNormInt (algebraMap O O_E (U.ϖ ^ c.1))) = _
      rw [U.quadNormInt_algebraMap, ← pow_mul, mul_comm c.1 2, valO_pow, valO_varpi, mul_one]
    have hrank : divisorResRank U B (toDiv c) = if 2 * c.1 = a then 1 else 0 := by
      rw [divisorResRank_eq U (toDiv c) hB hdetB (diag1_isHermitian U _) (hfac c) rfl,
        denomExpQuot_one_diag1_pow]
      by_cases h : 2 * c.1 = a <;> simp [h, show ¬2 * c.1 = a → a - 2 * c.1 ≠ 0 by intro _; omega]
    rw [hexp, hrank, pow_one, hinert]
    by_cases h : 2 * c.1 = a
    · simp [h]
    · simp only [h, ↓reduceIte, show Finset.Ico 1 (2 * 1 - 0) = {1} by decide,
        Finset.prod_singleton, pow_one, map_neg, neg_mul, one_mul, sub_neg_eq_add]
  rw [siegelPoly_eq_sum U B, ← Fintype.sum_equiv (Equiv.ofBijective toDiv hbij) _ _ hterm,
    Fin.sum_univ_eq_sum_range (fun c ↦
      (Polynomial.C (U.resCard : ℤ) * Polynomial.X) ^ (2 * c) *
        if 2 * c = a then 1 else 1 + Polynomial.C (U.resCard : ℤ) * Polynomial.X)]
  exact sum_telescoping_inert (Polynomial.C (U.resCard : ℤ) * Polynomial.X) a

/-- Exact closed form of `siegelPoly U B` for rank `n = 1` and `B = diag(ϖ^a)`, valid in
both split and inert cases. -/
theorem siegelPoly_one_diag_pow (U : UnramifiedQuadEtale O F O_E E) (a : ℕ) :
    siegelPoly U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a)]) = siegelPolyOne U.resCard a := by
  rcases U.quadSign_eq with hsplit | hinert
  · exact siegelPoly_one_diag_pow_split U hsplit a
  · exact siegelPoly_one_diag_pow_inert U hinert a

end RankOneBridge

/-- Explicit `n = 2` polynomial `∑_{k=0}^a (q^3 X)^k ∑_{j=0}^{a+b-2k} (ε q^2 X)^j`
associated with valuation exponents `a ≤ b` and quadratic sign `ε ∈ {1, -1}`. -/
noncomputable def siegelPolyTwo (ε : ℤ) (q a b : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (a + 1),
    (Polynomial.C ((q : ℤ) ^ 3) * Polynomial.X) ^ k *
      ∑ j ∈ Finset.range (a + b - 2 * k + 1),
        (Polynomial.C (ε * (q : ℤ) ^ 2) * Polynomial.X) ^ j

theorem siegelPolyTwo_def (ε : ℤ) (q a b : ℕ) :
    siegelPolyTwo ε q a b = ∑ k ∈ Finset.range (a + 1),
      (Polynomial.C ((q : ℤ) ^ 3) * Polynomial.X) ^ k *
        ∑ j ∈ Finset.range (a + b - 2 * k + 1),
          (Polynomial.C (ε * (q : ℤ) ^ 2) * Polynomial.X) ^ j := by rfl

@[simp] theorem siegelPolyTwo_zero (ε : ℤ) (q b : ℕ) :
    siegelPolyTwo ε q 0 b =
      ∑ j ∈ Finset.range (b + 1), (Polynomial.C (ε * (q : ℤ) ^ 2) * Polynomial.X) ^ j := by
  simp [siegelPolyTwo]

@[simp] theorem siegelPolyTwo_eval_zero (ε : ℤ) (q a b : ℕ) :
    (siegelPolyTwo ε q a b).eval 0 = 1 := by
  rw [siegelPolyTwo, ← Polynomial.coe_evalRingHom, map_sum,
    Finset.sum_eq_single 0 (fun _ _ hk ↦ by simp [Polynomial.eval_mul, Polynomial.eval_pow,
      zero_pow hk]) (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos a)) h)]
  simp only [Polynomial.coe_evalRingHom, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_geom_poly, Nat.zero_le, ↓reduceIte, pow_zero]

/-- Shift recursion for `siegelPolyTwo`. -/
theorem siegelPolyTwo_recursion (ε : ℤ) (q a b : ℕ) :
    siegelPolyTwo ε q (a + 1) (b + 1) =
      (∑ j ∈ Finset.range (a + b + 3), (Polynomial.C (ε * (q : ℤ) ^ 2) * Polynomial.X) ^ j) +
        Polynomial.C ((q : ℤ) ^ 3) * Polynomial.X * siegelPolyTwo ε q a b := by
  rw [siegelPolyTwo, Finset.sum_range_succ', siegelPolyTwo]
  simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero]
  rw [add_comm, show a + 1 + (b + 1) + 1 = a + b + 3 by omega, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show a + 1 + (b + 1) - 2 * (k + 1) + 1 = a + b - 2 * k + 1 by omega, pow_succ', mul_assoc]

private theorem siegelPolyTwo_term_deg_le (ε : ℤ) (q a b k : ℕ) :
    ((Polynomial.C ((q : ℤ) ^ 3) * Polynomial.X) ^ k *
      ∑ j ∈ Finset.range (a + b - 2 * k + 1),
        (Polynomial.C (ε * (q : ℤ) ^ 2) * Polynomial.X) ^ j).natDegree ≤
      k + (a + b - 2 * k) := by
  have h1 : ((Polynomial.C ((q : ℤ) ^ 3) * Polynomial.X) ^ k).natDegree ≤ k :=
    le_trans Polynomial.natDegree_pow_le
      (le_trans (Nat.mul_le_mul_left k (le_trans Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]))) (by omega))
  have h2 : (∑ j ∈ Finset.range (a + b - 2 * k + 1),
      (Polynomial.C (ε * (q : ℤ) ^ 2) * Polynomial.X) ^ j).natDegree ≤ a + b - 2 * k :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rw [coeff_geom_poly]; simp [not_le.mpr hj]
  exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1 h2)

private theorem siegelPolyTwo_coeff_top (ε : ℤ) (q a b : ℕ) (hab : a ≤ b) :
    (siegelPolyTwo ε q a b).coeff (a + b) = ε ^ (a + b) * (q : ℤ) ^ (2 * (a + b)) := by
  rw [siegelPolyTwo, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range a,
      (Polynomial.lcoeff ℤ (a + b)) ((Polynomial.C ((q : ℤ) ^ 3) * Polynomial.X) ^ (k + 1) *
        ∑ j ∈ Finset.range (a + b - 2 * (k + 1) + 1),
          (Polynomial.C (ε * (q : ℤ) ^ 2) * Polynomial.X) ^ j) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hka : k + 1 ≤ a := Finset.mem_range.mp hk
      rw [Polynomial.lcoeff_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (siegelPolyTwo_term_deg_le ε q a b (k + 1)) (by omega))
  rw [htail, zero_add, Polynomial.lcoeff_apply, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero,
    coeff_geom_poly, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), mul_pow, ← pow_mul]

theorem siegelPolyTwo_natDegree {ε : ℤ} (hε : ε ≠ 0) {q : ℕ} (hq : q ≠ 0) {a b : ℕ}
    (hab : a ≤ b) : (siegelPolyTwo ε q a b).natDegree = a + b :=
  le_antisymm
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      le_trans (siegelPolyTwo_term_deg_le ε q a b k)
        (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega))
    (Polynomial.le_natDegree_of_ne_zero (by
      rw [siegelPolyTwo_coeff_top ε q a b hab]
      exact mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ (Int.natCast_ne_zero.mpr hq))))

theorem siegelPolyTwo_leadingCoeff {ε : ℤ} (hε : ε ≠ 0) {q : ℕ} (hq : q ≠ 0) {a b : ℕ}
    (hab : a ≤ b) :
    (siegelPolyTwo ε q a b).leadingCoeff = ε ^ (a + b) * (q : ℤ) ^ (2 * (a + b)) := by
  rw [Polynomial.leadingCoeff, siegelPolyTwo_natDegree hε hq hab,
    siegelPolyTwo_coeff_top ε q a b hab]

/-- Functional equation for `siegelPolyTwo`:
`F(q^{-4} z^{-1}) = ε^(a + b) * (q^2 z)^{-(a + b)} * F(z)` for `ε = ±1` and `a ≤ b`. -/
theorem siegelPolyTwo_funcEq {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {q : ℕ} (hq : q ≠ 0) {a b : ℕ}
    (hab : a ≤ b) {z : ℂ} (hz : z ≠ 0) :
    ((siegelPolyTwo ε q a b).map (Int.castRingHom ℂ)).eval ((q : ℂ) ^ (-4 : ℤ) * z⁻¹) =
      (ε : ℂ) ^ (a + b) * ((q : ℂ) ^ 2 * z) ^ (-((a + b : ℕ) : ℤ)) *
        ((siegelPolyTwo ε q a b).map (Int.castRingHom ℂ)).eval z := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hεsq : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have heval : ∀ w : ℂ, ((siegelPolyTwo ε q a b).map (Int.castRingHom ℂ)).eval w =
      ∑ k ∈ Finset.range (a + 1), (((q : ℂ) ^ 3 * w) ^ k *
        ∑ j ∈ Finset.range (a + b - 2 * k + 1), ((ε : ℂ) * (q : ℂ) ^ 2 * w) ^ j) := fun w ↦ by
    rw [siegelPolyTwo, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.eval_mul, eval_geom_poly_map]
      simp
  rw [heval, heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  set m := a + b - 2 * k; have hm : m + 2 * k = a + b := by omega
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show m + 1 - 1 - j = m - j by omega]
  have hε_eq : (ε : ℂ) ^ j = (ε : ℂ) ^ (a + b) * (ε : ℂ) ^ (m - j) := by
    rw [← pow_add, ← hm, show m + 2 * k + (m - j) = 2 * (m + k - j) + j by omega,
      pow_add, pow_mul, hεsq, one_pow, one_mul]
  have hz_eq : (z⁻¹) ^ k * (z⁻¹) ^ j = (z ^ (a + b))⁻¹ * (z ^ k * z ^ (m - j)) := by
    rw [inv_pow, inv_pow, ← mul_inv, ← pow_add, ← pow_add]
    have hpow : z ^ (a + b) = z ^ (k + j) * z ^ (k + (m - j)) := by rw [← pow_add]; congr 1; omega
    field_simp [hz, pow_ne_zero _ hz]; rw [hpow]
  have hq4 : (q : ℂ) ^ (-4 : ℤ) = ((q : ℂ) ^ 4)⁻¹ := by
    rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
  have hq_eq : ((q : ℂ) ^ 3 * (q : ℂ) ^ (-4 : ℤ)) ^ k *
        ((q : ℂ) ^ 2 * (q : ℂ) ^ (-4 : ℤ)) ^ j =
      (((q : ℂ) ^ 2) ^ (a + b))⁻¹ * (((q : ℂ) ^ 3) ^ k * ((q : ℂ) ^ 2) ^ (m - j)) := by
    have h34 : (q : ℂ) ^ 3 * (q : ℂ) ^ (-4 : ℤ) = (q : ℂ)⁻¹ := by rw [hq4]; field_simp [hqC]
    have h24 : (q : ℂ) ^ 2 * (q : ℂ) ^ (-4 : ℤ) = ((q : ℂ) ^ 2)⁻¹ := by rw [hq4]; field_simp [hqC]
    rw [h34, h24, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_inv,
      ← pow_add, ← pow_add]
    have hpow : (q : ℂ) ^ (2 * (a + b)) =
        (q : ℂ) ^ (k + 2 * j) * (q : ℂ) ^ (3 * k + 2 * (m - j)) := by rw [← pow_add]; congr 1; omega
    field_simp [hqC, pow_ne_zero _ hqC]; rw [hpow]
  have hab_z : ((q : ℂ) ^ 2 * z) ^ (-((a + b : ℕ) : ℤ)) =
      (((q : ℂ) ^ 2) ^ (a + b))⁻¹ * (z ^ (a + b))⁻¹ := by
    rw [zpow_neg, zpow_natCast, mul_pow, mul_inv]
  rw [hab_z, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
  calc _ = (ε : ℂ) ^ j * (((q : ℂ) ^ 3 * (q : ℂ) ^ (-4 : ℤ)) ^ k *
            ((q : ℂ) ^ 2 * (q : ℂ) ^ (-4 : ℤ)) ^ j) * ((z⁻¹) ^ k * (z⁻¹) ^ j) := by
          rw [mul_pow, mul_pow]; ring
    _ = _ := by rw [hε_eq, hq_eq, hz_eq]; ring

end ClosedForms

/-! ### Section 4: Intertwining-Operator Functional Equation and Integer-Weight Reciprocity -/

section IntertwiningFuncEq

private theorem poly_eq_of_eval_eq_nonzero {A B : Polynomial ℂ}
    (h : ∀ z : ℂ, z ≠ 0 → A.eval z = B.eval z) : A = B := by
  by_contra hne; have hsub : A - B ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℂ := (Finset.range ((A - B).roots.card + 1)).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ))
  have hSsub : S ⊆ (A - B).roots.toFinset := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), sub_self]
  have hScard : S.card = (A - B).roots.card + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ hab ↦ Nat.succ.inj (Nat.cast_injective hab)),
      Finset.card_range]
  have := le_trans (Finset.card_le_card hSsub) (Multiset.toFinset_card_le _); omega

/-- **Intertwining-operator deduction of Ikeda's functional equation**: if `F : Polynomial ℤ` has
`F.eval 0 = 1` and satisfies `F(q^{-2n} z^{-1}) = γ (q^n z)^{-d} F(z)` for all `z ≠ 0` with
`γ ∈ {1, -1}` and `q ≥ 2`, then `F.natDegree = d`, `(F.leadingCoeff : ℂ) = γ q^{nd}`, and the
coefficients satisfy palindromic symmetry `F.coeff (d - j) = γ q^{n(d - 2j)} F.coeff j`. -/
theorem ikeda_funcEq_of_intertwining {F : Polynomial ℤ} {n d q : ℕ} {γ : ℂ}
    (hq : 2 ≤ q) (hγ : γ = 1 ∨ γ = -1) (h0 : F.eval 0 = 1)
    (hfe : ∀ z : ℂ, z ≠ 0 →
      (F.map (Int.castRingHom ℂ)).eval ((q : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
        γ * ((q : ℂ) ^ n * z) ^ (-(d : ℤ)) * (F.map (Int.castRingHom ℂ)).eval z) :
    F.natDegree = d ∧
    (F.leadingCoeff : ℂ) = γ * (q : ℂ) ^ (n * d) ∧
    ∀ j ≤ d, (F.coeff (d - j) : ℂ) =
      γ * (q : ℂ) ^ ((n : ℤ) * ((d : ℤ) - 2 * (j : ℤ))) * (F.coeff j : ℂ) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγ0 : γ ≠ 0 := by rcases hγ with rfl | rfl <;> norm_num
  set P : Polynomial ℂ := F.map (Int.castRingHom ℂ)
  have hP_coeff : ∀ k, P.coeff k = (F.coeff k : ℂ) := fun k ↦ by simp [P]
  have hP0 : P.coeff 0 = 1 := by rw [hP_coeff, Polynomial.coeff_zero_eq_eval_zero, h0, Int.cast_one]
  have hP_ne : P ≠ 0 := fun h ↦ one_ne_zero (by rw [← hP0, h, Polynomial.coeff_zero])
  have hP_deg : P.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
  set D : ℕ := P.natDegree
  let Q : Polynomial ℂ := ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (P.coeff k * ((q : ℂ) ^ (2 * n * k))⁻¹) * Polynomial.X ^ (D - k)
  have hQ_eval : ∀ z : ℂ, z ≠ 0 →
      Q.eval z = z ^ D * P.eval ((q : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) := fun z hz ↦ by
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_pow, zpow_neg, inv_pow]
    have hqk : (((q : ℂ) ^ (2 * n : ℤ)) ^ k)⁻¹ = ((q : ℂ) ^ (2 * n * k))⁻¹ := by
      rw [show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, ← pow_mul]
    have hzk : z ^ D * (z ^ k)⁻¹ = z ^ (D - k) := by
      field_simp [hz, pow_ne_zero _ hz]; rw [← pow_add, Nat.add_sub_of_le hkD]
    rw [hqk, ← hzk]; ring
  let A : Polynomial ℂ := Polynomial.C ((q : ℂ) ^ (n * d)) * Polynomial.X ^ d * Q
  let B : Polynomial ℂ := Polynomial.C γ * Polynomial.X ^ D * P
  have hAB : A = B := poly_eq_of_eval_eq_nonzero fun z hz ↦ by
    simp only [A, B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hQ_eval z hz, hfe z hz, zpow_neg, zpow_natCast, mul_pow, ← pow_mul, mul_inv]
    field_simp [pow_ne_zero (n * d) hqC, pow_ne_zero d hz]
  have hQ_coeff : ∀ j ≤ D, Q.coeff j = P.coeff (D - j) * ((q : ℂ) ^ (2 * n * (D - j)))⁻¹ :=
    fun j hj ↦ by
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (D - j)]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      · intro k hk hne; have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hne)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hA_coeff : ∀ m : ℕ, A.coeff m =
      if d ≤ m then (q : ℂ) ^ (n * d) * Q.coeff (m - d) else 0 := fun m ↦ by
    simp only [A, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']; split_ifs <;> simp
  have hB_coeff : ∀ m : ℕ, B.coeff m =
      if D ≤ m then γ * P.coeff (m - D) else 0 := fun m ↦ by
    simp only [B, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']; split_ifs <;> simp
  have hD_le : D ≤ d := by
    by_contra hlt; have h1 := congrArg (·.coeff d) hAB
    rw [hA_coeff, hB_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), Nat.sub_self, hQ_coeff 0 (Nat.zero_le D),
      Nat.sub_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ hqC)
      (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) (inv_ne_zero (pow_ne_zero _ hqC))) h1
  have hd_le : d ≤ D := by
    by_contra hlt; have h1 := congrArg (·.coeff D) hAB
    rw [hA_coeff, hB_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self, hP0, mul_one] at h1
    exact hγ0 h1.symm
  have hDd : D = d := le_antisymm hD_le hd_le
  have hsym : ∀ j ≤ d, (F.coeff (d - j) : ℂ) =
      γ * (q : ℂ) ^ ((n : ℤ) * ((d : ℤ) - 2 * (j : ℤ))) * (F.coeff j : ℂ) := fun j hj ↦ by
    have h1 := congrArg (·.coeff (d + j)) hAB
    simp only [hA_coeff, hB_coeff, hDd, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left] at h1
    rw [hQ_coeff j (hDd ▸ hj), hDd, hP_coeff, hP_coeff] at h1
    have hexp : (q : ℂ) ^ ((n : ℤ) * ((d : ℤ) - 2 * (j : ℤ))) =
        (q : ℂ) ^ (2 * n * (d - j)) * ((q : ℂ) ^ (n * d))⁻¹ := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hqC]
      congr 1; push_cast [hj]; ring
    have h2 : (F.coeff (d - j) : ℂ) * (q : ℂ) ^ (n * d) =
        γ * (F.coeff j : ℂ) * (q : ℂ) ^ (2 * n * (d - j)) := by
      field_simp [pow_ne_zero (2 * n * (d - j)) hqC] at h1; linear_combination h1
    rw [hexp]; field_simp [pow_ne_zero (n * d) hqC]; linear_combination h2
  refine ⟨hP_deg.symm.trans hDd, ?_, hsym⟩
  have h0s := hsym 0 (Nat.zero_le d)
  rw [Nat.sub_zero, Polynomial.coeff_zero_eq_eval_zero, h0, Int.cast_one, mul_one] at h0s
  rw [Polynomial.leadingCoeff, hP_deg.symm.trans hDd, h0s]; simp [← zpow_natCast]

/-- **Integer-weight integrality**: for any `F : Polynomial ℤ` of degree `≤ d`, clearing
denominators by `q^(k d)` at `z = χ q^(-k)` yields an exact integer. -/
theorem ikeda_integer_weight_integrality {F : Polynomial ℤ} {d q : ℕ}
    (hq : q ≠ 0) (hdeg : F.natDegree ≤ d) (k : ℕ) (χ : ℤ) :
    (q : ℂ) ^ (k * d) *
        (F.map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (q : ℂ) ^ (-(k : ℤ))) =
      ((∑ j ∈ Finset.range (d + 1), F.coeff j * χ ^ j * (q : ℤ) ^ (k * (d - j)) : ℤ) : ℂ) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg),
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow, zpow_neg,
    zpow_natCast, inv_pow, ← pow_mul]
  have hpow : (q : ℂ) ^ (k * d) = (q : ℂ) ^ (k * (d - j)) * (q : ℂ) ^ (k * j) := by
    rw [← pow_add, ← mul_add, Nat.sub_add_cancel hjd]
  field_simp [pow_ne_zero (k * j) hqC]; rw [hpow]; ring

/-- **Integer-weight reciprocity**: evaluating an Ikeda functional equation at `z = χ q^(-k)`
(`χ = ±1`) relates `F(χ q^(k - 2n))` to `F(χ q^(-k))`. -/
theorem ikeda_integer_weight_reciprocity {F : Polynomial ℤ} {n d q : ℕ} {γ : ℂ}
    (hq : q ≠ 0)
    (hfe : ∀ z : ℂ, z ≠ 0 →
      (F.map (Int.castRingHom ℂ)).eval ((q : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
        γ * ((q : ℂ) ^ n * z) ^ (-(d : ℤ)) * (F.map (Int.castRingHom ℂ)).eval z)
    (k : ℤ) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) :
    (F.map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (q : ℂ) ^ (k - 2 * n)) =
      γ * (χ : ℂ) ^ d * (q : ℂ) ^ ((k - n) * d) *
        (F.map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (q : ℂ) ^ (-k)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hχ0 : (χ : ℂ) ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
  have hχinv : (χ : ℂ)⁻¹ = (χ : ℂ) := by rcases hχ with rfl | rfl <;> norm_num
  have h1 := hfe ((χ : ℂ) * (q : ℂ) ^ (-k)) (mul_ne_zero hχ0 (zpow_ne_zero _ hqC))
  have harg : (q : ℂ) ^ (-(2 * n : ℤ)) * ((χ : ℂ) * (q : ℂ) ^ (-k))⁻¹ =
      (χ : ℂ) * (q : ℂ) ^ (k - 2 * n) := by
    rw [mul_inv, hχinv, ← zpow_neg, neg_neg, mul_comm ((χ : ℂ)), ← mul_assoc,
      ← zpow_add₀ hqC, mul_comm]; congr 2; ring
  have hfac : ((q : ℂ) ^ n * ((χ : ℂ) * (q : ℂ) ^ (-k))) ^ (-(d : ℤ)) =
      (χ : ℂ) ^ d * (q : ℂ) ^ ((k - n) * d) := by
    rw [mul_left_comm, ← zpow_natCast (q : ℂ) n, ← zpow_add₀ hqC, mul_zpow, zpow_neg,
      zpow_natCast, ← inv_pow, hχinv, ← zpow_mul]; congr 2; ring
  rwa [harg, hfac, ← mul_assoc] at h1

/-- **Central-point vanishing**: if `γ χ^d = -1`, then `F(χ q^(-n)) = 0`. -/
theorem ikeda_central_vanishing {F : Polynomial ℤ} {n d q : ℕ} {γ : ℂ}
    (hq : q ≠ 0)
    (hfe : ∀ z : ℂ, z ≠ 0 →
      (F.map (Int.castRingHom ℂ)).eval ((q : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
        γ * ((q : ℂ) ^ n * z) ^ (-(d : ℤ)) * (F.map (Int.castRingHom ℂ)).eval z)
    {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) (hsign : γ * (χ : ℂ) ^ d = -1) :
    (F.map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (q : ℂ) ^ (-(n : ℤ))) = 0 := by
  have h := ikeda_integer_weight_reciprocity hq hfe (n : ℤ) hχ
  rw [show (n : ℤ) - 2 * (n : ℕ) = -(n : ℤ) by omega, sub_self, zero_mul, zpow_zero, mul_one,
    hsign, neg_one_mul] at h
  exact (mul_eq_zero.mp (show (2 : ℂ) * (F.map (Int.castRingHom ℂ)).eval
    ((χ : ℂ) * (q : ℂ) ^ (-(n : ℤ))) = 0 by linear_combination h)).resolve_left (by norm_num)

end IntertwiningFuncEq

end UnitarySiegel
