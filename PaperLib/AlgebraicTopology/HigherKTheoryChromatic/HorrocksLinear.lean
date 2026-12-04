module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.QuillenPatching.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Linearized Affine Horrocks Reduction

Pure matrix-algebraic core of the linearized Affine Horrocks theorem over local commutative rings,
used in the proof of the Affine Horrocks theorem and the Quillen–Suslin theorem.

## Main declarations

- `Matrix.linMat`: the `(r + d) × d` linear polynomial matrix `[-C B; X I - C T]`, with
  `Matrix.linMat_def`, `Matrix.linMat_inl`, and `Matrix.linMat_inr`.
- `Matrix.stdCol`: the standard `(r + d) × d` column block `[0; 1]`, with `Matrix.stdCol_def`,
  `Matrix.stdCol_inl`, and `Matrix.stdCol_inr`.
- `Matrix.exists_gl_mul_linMat_eq_stdCol`: over a local commutative ring `A`, if `linMat B T` has
  a left inverse over `A[X]`, then `U * linMat B T = stdCol A r d` for some `U ∈ GL_{r+d}(A[X])`.
- `Matrix.exists_gl_conj_eq_const_of_idempotent_factors`: over a nontrivial commutative ring `B`,
  if both `E` and `1 - E` factor as `U * V` with `V * U = 1` over `B[X]`, then `E` is conjugate in
  `GL_m(B[X])` to `(constAtZero B).mapMatrix E`.
- `Matrix.linMat_one_zero_ne_stdCol`, `Matrix.exists_left_inv_linMat_one_zero`, and
  `Matrix.exists_gl_mul_linMat_one_zero_eq_stdCol`: non-vacuity witnesses for `linMat`, `stdCol`,
  and `exists_gl_mul_linMat_eq_stdCol` on a nontrivial `2 × 1` linear matrix.
-/

public section

noncomputable section

universe u

namespace Matrix

/-- The `(r + d) × d` linear matrix `[-C B; X I - C T]` over `Polynomial A`. -/
def linMat {A : Type u} [CommRing A] {r d : ℕ} (B : Matrix (Fin r) (Fin d) A)
    (T : Matrix (Fin d) (Fin d) A) : Matrix (Fin r ⊕ Fin d) (Fin d) (Polynomial A) :=
  Matrix.of fun x j ↦ match x with
    | Sum.inl i => -Polynomial.C (B i j)
    | Sum.inr i => Matrix.charmatrix T i j

/-- Explicit definition of `Matrix.linMat`. -/
theorem linMat_def {A : Type u} [CommRing A] {r d : ℕ} (B : Matrix (Fin r) (Fin d) A)
    (T : Matrix (Fin d) (Fin d) A) :
    linMat B T = Matrix.of fun x j ↦ match x with
      | Sum.inl i => -Polynomial.C (B i j)
      | Sum.inr i => Matrix.charmatrix T i j := by
  rfl

/-- Top-block entry of `Matrix.linMat`. -/
@[simp, grind =]
theorem linMat_inl {A : Type u} [CommRing A] {r d : ℕ} (B : Matrix (Fin r) (Fin d) A)
    (T : Matrix (Fin d) (Fin d) A) (i : Fin r) (j : Fin d) :
    linMat B T (Sum.inl i) j = -Polynomial.C (B i j) := by rfl

/-- Bottom-block entry of `Matrix.linMat`. -/
@[simp, grind =]
theorem linMat_inr {A : Type u} [CommRing A] {r d : ℕ} (B : Matrix (Fin r) (Fin d) A)
    (T : Matrix (Fin d) (Fin d) A) (i j : Fin d) :
    linMat B T (Sum.inr i) j = Matrix.charmatrix T i j := by rfl

/-- The standard `(r + d) × d` column block `[0; 1]` over `Polynomial A`. -/
def stdCol (A : Type u) [CommRing A] (r d : ℕ) :
    Matrix (Fin r ⊕ Fin d) (Fin d) (Polynomial A) :=
  Matrix.of fun x j ↦ match x with
    | Sum.inl _ => 0
    | Sum.inr i => if i = j then 1 else 0

/-- Explicit definition of `Matrix.stdCol`. -/
theorem stdCol_def (A : Type u) [CommRing A] (r d : ℕ) :
    stdCol A r d = Matrix.of fun x j ↦ match x with
      | Sum.inl _ => 0
      | Sum.inr i => if i = j then 1 else 0 := by
  rfl

/-- Top-block entry of `Matrix.stdCol`. -/
@[simp, grind =]
theorem stdCol_inl (A : Type u) [CommRing A] (r d : ℕ) (i : Fin r) (j : Fin d) :
    stdCol A r d (Sum.inl i) j = 0 := by rfl

/-- Bottom-block entry of `Matrix.stdCol`. -/
@[simp, grind =]
theorem stdCol_inr (A : Type u) [CommRing A] (r d : ℕ) (i j : Fin d) :
    stdCol A r d (Sum.inr i) j = if i = j then 1 else 0 := by rfl

section HorrocksLinearHelpers

private def mapGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {α : Type*} [Fintype α] [DecidableEq α] :
    GeneralLinearGroup α R →* GeneralLinearGroup α S :=
  Units.map (f.mapMatrix (m := α)).toMonoidHom

private theorem mapGL_val {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {α : Type*} [Fintype α] [DecidableEq α] (U : GeneralLinearGroup α R) :
    (mapGL f U).1 = U.1.map f := rfl

private def permGL {R : Type u} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) : GeneralLinearGroup α R where
  val := Matrix.of fun i j ↦ if e i = j then (1 : R) else 0
  inv := Matrix.of fun i j ↦ if e.symm i = j then (1 : R) else 0
  val_inv := by
    refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, e.symm_apply_apply]
  inv_val := by
    refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, e.apply_symm_apply]

private theorem permGL_mul_apply {R : Type u} [CommRing R] {α β : Type*} [Fintype α]
    [DecidableEq α] (e : Equiv.Perm α) (M : Matrix α β R) (i : α) (j : β) :
    ((permGL (R := R) e).1 * M) i j = M (e i) j := by
  simp [permGL, Matrix.mul_apply]

private theorem mul_permGL_apply {R : Type u} [CommRing R] {α β : Type*} [Fintype β]
    [DecidableEq β] (M : Matrix α β R) (e : Equiv.Perm β) (i : α) (j : β) :
    (M * (permGL (R := R) e).1) i j = M i (e.symm j) := by
  simp only [permGL, Units.val_mk, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro k _ hk; simp only [ite_eq_right_iff]; intro he; exact (hk (e.eq_symm_apply.mpr he)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private def diagUnitGL {R : Type u} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → Rˣ) : GeneralLinearGroup α R where
  val := Matrix.diagonal fun i ↦ (d i : R)
  inv := Matrix.diagonal fun i ↦ ((d i)⁻¹ : Rˣ).1
  val_inv := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  inv_val := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem diagUnitGL_mul_apply {R : Type u} [CommRing R] {α β : Type*} [Fintype α]
    [DecidableEq α] (d : α → Rˣ) (M : Matrix α β R) (i : α) (j : β) :
    ((diagUnitGL (R := R) d).1 * M) i j = (d i : R) * M i j := by
  simp [diagUnitGL, Matrix.diagonal_mul]

private def transvectionRowGL {R : Type u} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (r₀ : α) (c : α → R) (hc : c r₀ = 0) : GeneralLinearGroup α R where
  val := Matrix.of fun i j ↦ (if i = j then (1 : R) else 0) + if j = r₀ then c i else 0
  inv := Matrix.of fun i j ↦ (if i = j then (1 : R) else 0) - if j = r₀ then c i else 0
  val_inv := by
    refine Matrix.ext fun i k ↦ ?_
    by_cases hk : k = r₀
    · subst hk
      simp [Matrix.mul_apply, Matrix.one_apply, add_mul, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, hc]
    · simp [Matrix.mul_apply, Matrix.one_apply, hk]
  inv_val := by
    refine Matrix.ext fun i k ↦ ?_
    by_cases hk : k = r₀
    · subst hk
      simp [Matrix.mul_apply, Matrix.one_apply, sub_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, hc]
    · simp [Matrix.mul_apply, Matrix.one_apply, hk]

private theorem transvectionRowGL_mul_apply {R : Type u} [CommRing R] {α β : Type*} [Fintype α]
    [DecidableEq α] (r₀ : α) (c : α → R) (hc : c r₀ = 0) (M : Matrix α β R) (i : α) (j : β) :
    ((transvectionRowGL (R := R) r₀ c hc).1 * M) i j = M i j + c i * M r₀ j := by
  simp [transvectionRowGL, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]

private def transvectionColGL {R : Type u} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (c₀ : α) (c : α → R) (hc : c c₀ = 0) : GeneralLinearGroup α R where
  val := Matrix.of fun i j ↦ (if i = j then (1 : R) else 0) + if i = c₀ then c j else 0
  inv := Matrix.of fun i j ↦ (if i = j then (1 : R) else 0) - if i = c₀ then c j else 0
  val_inv := by
    refine Matrix.ext fun i k ↦ ?_
    by_cases hi : i = c₀
    · subst hi
      simp [Matrix.mul_apply, Matrix.one_apply, add_mul, mul_sub, Finset.sum_sub_distrib, hc]
    · simp [Matrix.mul_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib, hi]
  inv_val := by
    refine Matrix.ext fun i k ↦ ?_
    by_cases hi : i = c₀
    · subst hi
      simp [Matrix.mul_apply, Matrix.one_apply, sub_mul, mul_add, Finset.sum_add_distrib, hc]
    · simp [Matrix.mul_apply, Matrix.one_apply, mul_add, Finset.sum_add_distrib, hi]

private theorem mul_transvectionColGL_apply {R : Type u} [CommRing R] {α β : Type*} [Fintype β]
    [DecidableEq β] (M : Matrix α β R) (c₀ : β) (c : β → R) (hc : c c₀ = 0) (i : α) (j : β) :
    (M * (transvectionColGL (R := R) c₀ c hc).1) i j = M i j + M i c₀ * c j := by
  simp [transvectionColGL, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]

private def blockDiagGL {R : Type u} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (U : GeneralLinearGroup α R) (V : GeneralLinearGroup β R) :
    GeneralLinearGroup (α ⊕ β) R where
  val := Matrix.fromBlocks U.1 0 0 V.1
  inv := Matrix.fromBlocks (U⁻¹).1 0 0 (V⁻¹).1
  val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

private def reindexGL {R : Type u} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (U : GeneralLinearGroup α R) :
    GeneralLinearGroup β R where
  val := Matrix.reindex e e U.1
  inv := Matrix.reindex e e (U⁻¹).1
  val_inv := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Units.mul_inv,
      Matrix.submatrix_one_equiv]
  inv_val := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Units.inv_mul,
      Matrix.submatrix_one_equiv]

private theorem matrix_map_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {l m n : Type*} [Fintype m] (M : Matrix l m R) (N : Matrix m n R) :
    (M * N).map f = M.map f * N.map f := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply, map_sum, map_mul]

private theorem matrix_map_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : Type*} [DecidableEq n] : (1 : Matrix n n R).map f = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem charmatrix_conj {A : Type u} [CommRing A] {d : ℕ} (T : Matrix (Fin d) (Fin d) A)
    (R : GeneralLinearGroup (Fin d) A) :
    (R⁻¹).1.map Polynomial.C * Matrix.charmatrix T * R.1.map Polynomial.C =
      Matrix.charmatrix ((R⁻¹).1 * T * R.1) := by
  have hcomm :
      (R⁻¹).1.map Polynomial.C * Matrix.scalar (Fin d) (Polynomial.X : Polynomial A) =
        Matrix.scalar (Fin d) (Polynomial.X : Polynomial A) * (R⁻¹).1.map Polynomial.C :=
    (Matrix.scalar_comm Polynomial.X (Commute.all Polynomial.X) _).symm
  rw [Matrix.charmatrix, Matrix.charmatrix, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.mul_sub, Matrix.sub_mul, hcomm, Matrix.mul_assoc (Matrix.scalar (Fin d) Polynomial.X),
    ← matrix_map_mul, Units.inv_mul, matrix_map_one, Matrix.mul_one, ← matrix_map_mul,
    ← matrix_map_mul]

private theorem blockDiagGL_mul_linMat {A : Type u} [CommRing A] {r d : ℕ}
    (B : Matrix (Fin r) (Fin d) A) (T : Matrix (Fin d) (Fin d) A)
    (L : GeneralLinearGroup (Fin r) A) (R : GeneralLinearGroup (Fin d) A) :
    (blockDiagGL (mapGL Polynomial.C L) (mapGL Polynomial.C R⁻¹)).1 * linMat B T *
      R.1.map Polynomial.C = linMat (L.1 * B * R.1) ((R⁻¹).1 * T * R.1) := by
  refine Matrix.ext fun x j ↦ ?_
  cases x with
  | inl i =>
    simp only [blockDiagGL, linMat, Units.val_mk, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.zero_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero, mapGL_val, Matrix.map_apply]
    calc ∑ k, (∑ l, Polynomial.C (L.1 i l) * -Polynomial.C (B l k)) * Polynomial.C (R.1 k j)
        = -(∑ k, (∑ l, Polynomial.C (L.1 i l * B l k)) * Polynomial.C (R.1 k j)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← neg_mul, ← Finset.sum_neg_distrib]
            congr 1; refine Finset.sum_congr rfl fun l _ ↦ by simp [map_mul]
      _ = -Polynomial.C ((L.1 * B * R.1) i j) := by
            congr 1
            simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
  | inr i =>
    have hch := congrFun (congrFun (charmatrix_conj T R) i) j
    simp only [blockDiagGL, linMat, Units.val_mk, Matrix.mul_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add, mapGL_val]
    simpa [Matrix.mul_apply] using hch

private theorem exists_unit_entry_of_left_inv {A : Type u} [CommRing A] [IsLocalRing A]
    {r d : ℕ} (B : Matrix (Fin r) (Fin (d + 1)) A) (T : Matrix (Fin (d + 1)) (Fin (d + 1)) A)
    (ρ : Matrix (Fin (d + 1)) (Fin r ⊕ Fin (d + 1)) (Polynomial A))
    (hρ : ρ * linMat B T = 1) : ∃ i j, IsUnit (B i j) := by
  by_contra hno
  push Not at hno
  let k := IsLocalRing.ResidueField A
  let π : A →+* k := IsLocalRing.residue A
  have hBπ : ∀ i j, π (B i j) = 0 := fun i j ↦
    (IsLocalRing.residue_eq_zero_iff (B i j)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (hno i j))
  let φ := Polynomial.mapRingHom π
  have h1 : ρ.map φ * (linMat B T).map φ = 1 := by
    rw [← matrix_map_mul, hρ, matrix_map_one]
  let D : Matrix (Fin (d + 1)) (Fin (d + 1)) (Polynomial k) :=
    Matrix.of fun i j ↦ (ρ.map φ) i (Sum.inr j)
  have hD : D * Matrix.charmatrix (T.map π) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hij
    have htop : ∀ l : Fin r, ((linMat B T).map φ) (Sum.inl l) j = 0 := fun l ↦ by
      simp [φ, linMat, hBπ l j]
    have hbot : ∀ l : Fin (d + 1),
        ((linMat B T).map φ) (Sum.inr l) j = Matrix.charmatrix (T.map π) l j := fun l ↦ by
      have hch := congrFun (congrFun (Matrix.charmatrix_map T π) l) j
      simpa [φ, linMat] using hch.symm
    simp only [htop, mul_zero, Finset.sum_const_zero, zero_add, hbot] at hij
    simpa [D, Matrix.mul_apply] using hij
  have hdet : D.det * (T.map π).charpoly = 1 := by
    have h := congrArg Matrix.det hD
    rwa [Matrix.det_mul, Matrix.det_one, ← Matrix.charpoly] at h
  have hmon : (T.map π).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : (T.map π).charpoly.natDegree = d + 1 := by simp
  have hD0 : D.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet
  have hC0 : (T.map π).charpoly ≠ 0 := hmon.ne_zero
  have hnat := congrArg Polynomial.natDegree hdet
  rw [Polynomial.natDegree_mul hD0 hC0, Polynomial.natDegree_one, hdeg] at hnat
  omega

private theorem exists_gl_reduce_pivot {A : Type u} [CommRing A] {r d : ℕ}
    (B : Matrix (Fin (r + 1)) (Fin (d + 1)) A) {i₀ : Fin (r + 1)} {j₀ : Fin (d + 1)}
    (hu : IsUnit (B i₀ j₀)) :
    ∃ (L : GeneralLinearGroup (Fin (r + 1)) A) (R : GeneralLinearGroup (Fin (d + 1)) A),
      (L.1 * B * R.1) 0 0 = 1 ∧
      (∀ i : Fin r, (L.1 * B * R.1) i.succ 0 = 0) ∧
      (∀ j : Fin d, (L.1 * B * R.1) 0 j.succ = 0) := by
  obtain ⟨u, hu_eq⟩ := hu
  let L₁ : GeneralLinearGroup (Fin (r + 1)) A := permGL (Equiv.swap (0 : Fin (r + 1)) i₀)
  let R₁ : GeneralLinearGroup (Fin (d + 1)) A := permGL (Equiv.swap (0 : Fin (d + 1)) j₀)
  let B₁ := L₁.1 * B * R₁.1
  have hB₁_00 : B₁ 0 0 = (u : A) := by
    change (L₁.1 * B * R₁.1) 0 0 = (u : A)
    rw [mul_permGL_apply, permGL_mul_apply]
    simpa using hu_eq.symm
  let L₂ : GeneralLinearGroup (Fin (r + 1)) A := diagUnitGL fun i ↦ if i = 0 then u⁻¹ else 1
  let B₂ := L₂.1 * B₁
  have hB₂_00 : B₂ 0 0 = 1 := by
    change (L₂.1 * B₁) 0 0 = 1
    rw [diagUnitGL_mul_apply]
    simp [hB₁_00]
  let cR : Fin (r + 1) → A := fun i ↦ if i = 0 then 0 else -B₂ i 0
  let L₃ : GeneralLinearGroup (Fin (r + 1)) A := transvectionRowGL 0 cR (by simp [cR])
  let B₃ := L₃.1 * B₂
  have hB₃_00 : B₃ 0 0 = 1 := by
    change (L₃.1 * B₂) 0 0 = 1
    rw [transvectionRowGL_mul_apply]
    simp [cR, hB₂_00]
  have hB₃_col0 : ∀ i : Fin r, B₃ i.succ 0 = 0 := fun i ↦ by
    change (L₃.1 * B₂) i.succ 0 = 0
    rw [transvectionRowGL_mul_apply]
    simp [cR, hB₂_00, Fin.succ_ne_zero]
  let cC : Fin (d + 1) → A := fun j ↦ if j = 0 then 0 else -B₃ 0 j
  let R₂ : GeneralLinearGroup (Fin (d + 1)) A := transvectionColGL 0 cC (by simp [cC])
  let B₄ := B₃ * R₂.1
  have hB₄_eq : ((L₃ * L₂ * L₁).1 * B * (R₁ * R₂).1) = B₄ := by
    simp only [B₄, B₃, B₂, B₁, Units.val_mul, Matrix.mul_assoc]
  refine ⟨L₃ * L₂ * L₁, R₁ * R₂, ?_, ?_, ?_⟩
  · rw [hB₄_eq]; change (B₃ * R₂.1) 0 0 = 1
    rw [mul_transvectionColGL_apply]; simp [cC, hB₃_00]
  · intro i; rw [hB₄_eq]; change (B₃ * R₂.1) i.succ 0 = 0
    rw [mul_transvectionColGL_apply]; simp [cC, hB₃_col0 i]
  · intro j; rw [hB₄_eq]; change (B₃ * R₂.1) 0 j.succ = 0
    rw [mul_transvectionColGL_apply]; simp [cC, hB₃_00, Fin.succ_ne_zero]

private def stepLinMatGL {A : Type u} [CommRing A] {r d : ℕ}
    (T : Matrix (Fin (d + 1)) (Fin (d + 1)) A) :
    GeneralLinearGroup (Fin (r + 1) ⊕ Fin (d + 1)) (Polynomial A) :=
  let cElim : Fin (r + 1) ⊕ Fin (d + 1) → Polynomial A
    | Sum.inl _ => 0
    | Sum.inr k => Matrix.charmatrix T k 0
  let E₁ := transvectionRowGL (Sum.inl (0 : Fin (r + 1))) cElim rfl
  let Eswap : GeneralLinearGroup (Fin (r + 1) ⊕ Fin (d + 1)) (Polynomial A) :=
    permGL (Equiv.swap (Sum.inl 0) (Sum.inr 0))
  let Eneg : GeneralLinearGroup (Fin (r + 1) ⊕ Fin (d + 1)) (Polynomial A) :=
    diagUnitGL fun x ↦ if x = Sum.inr 0 then (-1 : (Polynomial A)ˣ) else 1
  Eneg * Eswap * E₁

private theorem stepLinMatGL_mul_eq {A : Type u} [CommRing A] {r d : ℕ}
    (B : Matrix (Fin (r + 1)) (Fin (d + 1)) A) (T : Matrix (Fin (d + 1)) (Fin (d + 1)) A)
    (hB00 : B 0 0 = 1) (hBcol : ∀ i : Fin r, B i.succ 0 = 0)
    (hBrow : ∀ j : Fin d, B 0 j.succ = 0) :
    let M₂ := (stepLinMatGL (r := r) T).1 * linMat B T
    let Bnew : Matrix (Fin (r + 1)) (Fin d) A :=
      Matrix.of fun i j ↦ Fin.cases (T 0 j.succ) (fun i' ↦ B i'.succ j.succ) i
    let Tsub : Matrix (Fin d) (Fin d) A := Matrix.of fun i j ↦ T i.succ j.succ
    M₂ (Sum.inr 0) 0 = 1 ∧
    (∀ x : Fin (r + 1) ⊕ Fin (d + 1), x ≠ Sum.inr 0 → M₂ x 0 = 0) ∧
    (∀ j : Fin d, M₂ (Sum.inr 0) j.succ = 0) ∧
    (∀ i : Fin (r + 1), ∀ j : Fin d, M₂ (Sum.inl i) j.succ = linMat Bnew Tsub (Sum.inl i) j) ∧
    (∀ i j : Fin d, M₂ (Sum.inr i.succ) j.succ = linMat Bnew Tsub (Sum.inr i) j) := by
  intro M₂ Bnew Tsub
  let cElim : Fin (r + 1) ⊕ Fin (d + 1) → Polynomial A
    | Sum.inl _ => 0
    | Sum.inr k => Matrix.charmatrix T k 0
  let E₁ := transvectionRowGL (Sum.inl (0 : Fin (r + 1))) cElim rfl
  let Eswap : GeneralLinearGroup (Fin (r + 1) ⊕ Fin (d + 1)) (Polynomial A) :=
    permGL (Equiv.swap (Sum.inl 0) (Sum.inr 0))
  let Eneg : GeneralLinearGroup (Fin (r + 1) ⊕ Fin (d + 1)) (Polynomial A) :=
    diagUnitGL fun x ↦ if x = Sum.inr 0 then (-1 : (Polynomial A)ˣ) else 1
  let M₁ := E₁.1 * linMat B T
  have hM₂_apply : ∀ x j,
      M₂ x j = (if x = Sum.inr 0 then (-1 : Polynomial A) else 1) *
        M₁ (Equiv.swap (Sum.inl 0) (Sum.inr 0) x) j := fun x j ↦ by
    have h1 : M₂ = Eneg.1 * (Eswap.1 * M₁) := by
      simp only [M₂, M₁, Eneg, Eswap, E₁, cElim, stepLinMatGL, Units.val_mul, Matrix.mul_assoc]
    rw [h1, diagUnitGL_mul_apply, permGL_mul_apply]
    by_cases hx : x = Sum.inr 0 <;> simp [hx]
  have hM₁_apply : ∀ x j, M₁ x j = linMat B T x j + cElim x * linMat B T (Sum.inl 0) j :=
    fun x j ↦ transvectionRowGL_mul_apply _ cElim rfl (linMat B T) x j
  have hM₁_inl0_0 : M₁ (Sum.inl 0) 0 = -1 := by
    rw [hM₁_apply]; simp [cElim, linMat, hB00]
  have hM₁_inl0_succ : ∀ j : Fin d, M₁ (Sum.inl 0) j.succ = 0 := fun j ↦ by
    rw [hM₁_apply]; simp [cElim, linMat, hBrow j]
  have hM₁_inl_succ_0 : ∀ i : Fin r, M₁ (Sum.inl i.succ) 0 = 0 := fun i ↦ by
    rw [hM₁_apply]; simp [cElim, linMat, hBcol i]
  have hM₁_inl_succ_succ : ∀ (i : Fin r) (j : Fin d),
      M₁ (Sum.inl i.succ) j.succ = -Polynomial.C (B i.succ j.succ) := fun i j ↦ by
    rw [hM₁_apply]; simp [cElim, linMat]
  have hM₁_inr_0 : ∀ k : Fin (d + 1), M₁ (Sum.inr k) 0 = 0 := fun k ↦ by
    rw [hM₁_apply]; simp [cElim, linMat, hB00]
  have hM₁_inr_succ : ∀ (k : Fin (d + 1)) (j : Fin d),
      M₁ (Sum.inr k) j.succ = Matrix.charmatrix T k j.succ := fun k j ↦ by
    rw [hM₁_apply]; simp [cElim, linMat, hBrow j]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hM₂_apply, hM₁_inl0_0]
  · intro x hx
    cases x with
    | inl i =>
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp [hM₂_apply, hM₁_inr_0]
      · have hne : (Sum.inl i'.succ : Fin (r + 1) ⊕ Fin (d + 1)) ≠ Sum.inl 0 := by
          simp [Fin.succ_ne_zero]
        have hsw : Equiv.swap (Sum.inl (0 : Fin (r + 1))) (Sum.inr (0 : Fin (d + 1)))
            (Sum.inl i'.succ) = Sum.inl i'.succ :=
          Equiv.swap_apply_of_ne_of_ne hne (by simp)
        rw [hM₂_apply, hsw, hM₁_inl_succ_0]; simp
    | inr k =>
      revert hx
      refine Fin.cases (fun h ↦ (h rfl).elim) (fun k' _ ↦ ?_) k
      have hne : (Sum.inr k'.succ : Fin (r + 1) ⊕ Fin (d + 1)) ≠ Sum.inr 0 := by
        simp [Fin.succ_ne_zero]
      have hsw : Equiv.swap (Sum.inl (0 : Fin (r + 1))) (Sum.inr (0 : Fin (d + 1)))
          (Sum.inr k'.succ) = Sum.inr k'.succ :=
        Equiv.swap_apply_of_ne_of_ne (by simp) hne
      rw [hM₂_apply, hsw, hM₁_inr_0]; simp
  · intro j; simp [hM₂_apply, hM₁_inl0_succ j]
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [hM₂_apply]
      simp [hM₁_inr_succ, linMat, Bnew, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm]
    · have hne : (Sum.inl i'.succ : Fin (r + 1) ⊕ Fin (d + 1)) ≠ Sum.inl 0 := by
        simp [Fin.succ_ne_zero]
      have hsw : Equiv.swap (Sum.inl (0 : Fin (r + 1))) (Sum.inr (0 : Fin (d + 1)))
          (Sum.inl i'.succ) = Sum.inl i'.succ :=
        Equiv.swap_apply_of_ne_of_ne hne (by simp)
      rw [hM₂_apply, hsw, hM₁_inl_succ_succ]
      simp [linMat, Bnew]
  · intro i j
    have hne : (Sum.inr i.succ : Fin (r + 1) ⊕ Fin (d + 1)) ≠ Sum.inr 0 := by
      simp [Fin.succ_ne_zero]
    have hsw : Equiv.swap (Sum.inl (0 : Fin (r + 1))) (Sum.inr (0 : Fin (d + 1)))
        (Sum.inr i.succ) = Sum.inr i.succ :=
      Equiv.swap_apply_of_ne_of_ne (by simp) hne
    rw [hM₂_apply, hsw, hM₁_inr_succ]
    simp only [hne, ↓reduceIte, one_mul, linMat, Matrix.of_apply, Tsub]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij']

private def splitIndexEquiv (r d : ℕ) :
    (Fin r ⊕ Fin d) ⊕ Unit ≃ Fin r ⊕ Fin (d + 1) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr i) => Sum.inr i.succ
    | Sum.inr () => Sum.inr 0
  invFun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr k => Fin.cases (Sum.inr ()) (fun i ↦ Sum.inl (Sum.inr i)) k
  left_inv x := by
    rcases x with (i | i) | u <;> simp
  right_inv y := by
    rcases y with i | k
    · rfl
    · refine Fin.cases rfl (fun _ ↦ rfl) k

private theorem extendGL_mul_eq {A : Type u} [CommRing A] {r d : ℕ}
    (Usub : GeneralLinearGroup (Fin r ⊕ Fin d) (Polynomial A))
    (M₂ : Matrix (Fin r ⊕ Fin (d + 1)) (Fin (d + 1)) (Polynomial A))
    (Bnew : Matrix (Fin r) (Fin d) A) (Tsub : Matrix (Fin d) (Fin d) A)
    (h00 : M₂ (Sum.inr 0) 0 = 1)
    (hcol0 : ∀ x : Fin r ⊕ Fin (d + 1), x ≠ Sum.inr 0 → M₂ x 0 = 0)
    (hrow0 : ∀ j : Fin d, M₂ (Sum.inr 0) j.succ = 0)
    (hinl : ∀ (i : Fin r) (j : Fin d), M₂ (Sum.inl i) j.succ = linMat Bnew Tsub (Sum.inl i) j)
    (hinr : ∀ i j : Fin d, M₂ (Sum.inr i.succ) j.succ = linMat Bnew Tsub (Sum.inr i) j)
    (hUsub : Usub.1 * linMat Bnew Tsub = stdCol A r d) :
    (reindexGL (splitIndexEquiv r d) (blockDiagGL Usub 1)).1 * M₂ = stdCol A r (d + 1) := by
  let e := splitIndexEquiv r d
  let Uext := reindexGL e (blockDiagGL Usub 1)
  have hmul : ∀ x j, (Uext.1 * M₂) x j =
      ∑ y : (Fin r ⊕ Fin d) ⊕ Unit, (blockDiagGL Usub 1).1 (e.symm x) y * M₂ (e y) j := by
    intro x j
    rw [Matrix.mul_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Uext, reindexGL, e]
  refine Matrix.ext fun x j ↦ ?_
  rw [hmul x j, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · have hsum0 : ∀ z : Fin r ⊕ Fin d, M₂ (e (Sum.inl z)) 0 = 0 := fun z ↦
      hcol0 (e (Sum.inl z)) (by cases z <;> simp [e, splitIndexEquiv])
    simp only [hsum0, mul_zero, Finset.sum_const_zero, zero_add]
    have heu : e (Sum.inr ()) = Sum.inr 0 := rfl
    rw [heu, h00, mul_one]
    cases x with
    | inl i => simp [e, splitIndexEquiv, blockDiagGL, stdCol]
    | inr k =>
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp [e, splitIndexEquiv, blockDiagGL, stdCol]
      · simp [e, splitIndexEquiv, blockDiagGL, stdCol, Fin.succ_ne_zero]
  · have hM2_eq : ∀ z : Fin r ⊕ Fin d, M₂ (e (Sum.inl z)) j'.succ = linMat Bnew Tsub z j' := by
      intro z; cases z with
      | inl i => exact hinl i j'
      | inr i => exact hinr i j'
    have heu : e (Sum.inr ()) = Sum.inr 0 := rfl
    rw [heu, hrow0 j', mul_zero, add_zero]
    cases x with
    | inl i =>
      have he : e.symm (Sum.inl i) = Sum.inl (Sum.inl i) := rfl
      rw [he]
      have hsub := congrFun (congrFun hUsub (Sum.inl i)) j'
      simp only [Matrix.mul_apply, stdCol, Matrix.of_apply] at hsub
      simpa [blockDiagGL, hM2_eq, stdCol] using hsub
    | inr k =>
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · have he : e.symm (Sum.inr 0) = Sum.inr () := rfl
        rw [he]
        simp [blockDiagGL, stdCol, (Fin.succ_ne_zero j').symm]
      · have he : e.symm (Sum.inr k'.succ) = Sum.inl (Sum.inr k') := rfl
        rw [he]
        have hsub := congrFun (congrFun hUsub (Sum.inr k')) j'
        simp only [Matrix.mul_apply, stdCol, Matrix.of_apply] at hsub
        have hne : (k'.succ = j'.succ) ↔ (k' = j') := Fin.succ_inj
        simpa [blockDiagGL, hM2_eq, stdCol, hne] using hsub

end HorrocksLinearHelpers

/-- **Linearized Affine Horrocks Reduction**: over a local commutative ring `A`, if `linMat B T`
admits a left inverse over `A[X]`, then there is `U ∈ GL_{r+d}(A[X])` with
`U * linMat B T = stdCol A r d`. -/
theorem exists_gl_mul_linMat_eq_stdCol {A : Type u} [CommRing A] [IsLocalRing A] :
    ∀ (d r : ℕ) (B : Matrix (Fin r) (Fin d) A) (T : Matrix (Fin d) (Fin d) A),
      (∃ ρ : Matrix (Fin d) (Fin r ⊕ Fin d) (Polynomial A), ρ * linMat B T = 1) →
      ∃ U : GeneralLinearGroup (Fin r ⊕ Fin d) (Polynomial A), U.1 * linMat B T = stdCol A r d
  | 0, r, B, T, _ => ⟨1, Matrix.ext fun _ j ↦ Fin.elim0 j⟩
  | d + 1, r, B, T, ⟨ρ, hρ⟩ => by
    obtain ⟨i₀, j₀, hu⟩ := exists_unit_entry_of_left_inv B T ρ hρ
    cases r with
    | zero => exact Fin.elim0 i₀
    | succ r' =>
      obtain ⟨L, R, hB00, hBcol, hBrow⟩ := exists_gl_reduce_pivot B hu
      let B' := L.1 * B * R.1
      let T' := (R⁻¹).1 * T * R.1
      let Φ : GeneralLinearGroup (Fin (r' + 1) ⊕ Fin (d + 1)) (Polynomial A) :=
        blockDiagGL (mapGL Polynomial.C L) (mapGL Polynomial.C R⁻¹)
      have hΦ_eq : Φ.1 * linMat B T * R.1.map Polynomial.C = linMat B' T' :=
        blockDiagGL_mul_linMat B T L R
      let E := stepLinMatGL (r := r') T'
      let M₂ := E.1 * linMat B' T'
      let Bnew : Matrix (Fin (r' + 1)) (Fin d) A :=
        Matrix.of fun i j ↦ Fin.cases (T' 0 j.succ) (fun i' ↦ B' i'.succ j.succ) i
      let Tsub : Matrix (Fin d) (Fin d) A := Matrix.of fun i j ↦ T' i.succ j.succ
      obtain ⟨h00, hcol0, hrow0, hinl, hinr⟩ := stepLinMatGL_mul_eq B' T' hB00 hBcol hBrow
      let ρ₂ : Matrix (Fin (d + 1)) (Fin (r' + 1) ⊕ Fin (d + 1)) (Polynomial A) :=
        (R⁻¹).1.map Polynomial.C * ρ * (Φ⁻¹).1 * (E⁻¹).1
      have hρ₂ : ρ₂ * M₂ = 1 := by
        calc ρ₂ * M₂
            = (R⁻¹).1.map Polynomial.C * ρ * (Φ⁻¹).1 * ((E⁻¹).1 * E.1) * linMat B' T' := by
                simp only [ρ₂, M₂, Matrix.mul_assoc]
          _ = (R⁻¹).1.map Polynomial.C * ρ * ((Φ⁻¹).1 * Φ.1) * linMat B T *
                R.1.map Polynomial.C := by
                rw [Units.inv_mul, Matrix.mul_one, ← hΦ_eq]
                simp only [Matrix.mul_assoc]
          _ = (R⁻¹).1.map Polynomial.C * (ρ * linMat B T) * R.1.map Polynomial.C := by
                rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [hρ, Matrix.mul_one, ← matrix_map_mul, Units.inv_mul, matrix_map_one]
      let ρsub : Matrix (Fin d) (Fin (r' + 1) ⊕ Fin d) (Polynomial A) :=
        Matrix.of fun i x ↦ match x with
          | Sum.inl l => ρ₂ i.succ (Sum.inl l)
          | Sum.inr l => ρ₂ i.succ (Sum.inr l.succ)
      have hρsub : ρsub * linMat Bnew Tsub = 1 := by
        refine Matrix.ext fun i j ↦ ?_
        have hij := congrFun (congrFun hρ₂ i.succ) j.succ
        rw [Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_succ (f := fun k : Fin (d + 1) ↦
            ρ₂ i.succ (Sum.inr k) * M₂ (Sum.inr k) j.succ)] at hij
        rw [show M₂ (Sum.inr 0) j.succ = 0 from hrow0 j, mul_zero, zero_add] at hij
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        have h1 : ∀ l : Fin (r' + 1),
            ρsub i (Sum.inl l) * linMat Bnew Tsub (Sum.inl l) j =
              ρ₂ i.succ (Sum.inl l) * M₂ (Sum.inl l) j.succ := fun l ↦
          congrArg (ρ₂ i.succ (Sum.inl l) * ·) (hinl l j).symm
        have h2 : ∀ l : Fin d,
            ρsub i (Sum.inr l) * linMat Bnew Tsub (Sum.inr l) j =
              ρ₂ i.succ (Sum.inr l.succ) * M₂ (Sum.inr l.succ) j.succ := fun l ↦
          congrArg (ρ₂ i.succ (Sum.inr l.succ) * ·) (hinr l j).symm
        simp only [h1, h2]
        rw [hij]
        simp [Matrix.one_apply, Fin.succ_inj]
      obtain ⟨Usub, hUsub⟩ := exists_gl_mul_linMat_eq_stdCol d (r' + 1) Bnew Tsub ⟨ρsub, hρsub⟩
      let Uext := reindexGL (splitIndexEquiv (r' + 1) d) (blockDiagGL Usub 1)
      have hUext : Uext.1 * M₂ = stdCol A (r' + 1) (d + 1) :=
        extendGL_mul_eq Usub M₂ Bnew Tsub h00 hcol0 hrow0 hinl hinr hUsub
      let Rblock : GeneralLinearGroup (Fin (r' + 1) ⊕ Fin (d + 1)) (Polynomial A) :=
        blockDiagGL 1 (mapGL Polynomial.C R)
      refine ⟨Rblock * Uext * E * Φ, ?_⟩
      have hRstd : Rblock.1 * stdCol A (r' + 1) (d + 1) * (R⁻¹).1.map Polynomial.C =
          stdCol A (r' + 1) (d + 1) := by
        refine Matrix.ext fun x j ↦ ?_
        cases x with
        | inl i =>
          simp [Rblock, blockDiagGL, stdCol, Matrix.mul_apply]
        | inr i =>
          have hinv := congrFun (congrFun (by
            rw [← matrix_map_mul, Units.mul_inv, matrix_map_one] :
              R.1.map Polynomial.C * (R⁻¹).1.map Polynomial.C = 1) i) j
          simp only [Rblock, blockDiagGL, stdCol, Units.val_mk, Matrix.mul_apply,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
            Matrix.zero_apply, Fintype.sum_sum_type, Finset.sum_const_zero, zero_add,
            mapGL_val, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simpa [Matrix.mul_apply, Matrix.one_apply] using hinv
      calc (Rblock * Uext * E * Φ).1 * linMat B T
          = Rblock.1 * (Uext.1 * (E.1 * (Φ.1 * linMat B T * R.1.map Polynomial.C))) *
              (R⁻¹).1.map Polynomial.C := by
              simp only [Units.val_mul, Matrix.mul_assoc]
              rw [← matrix_map_mul, Units.mul_inv, matrix_map_one, Matrix.mul_one]
        _ = Rblock.1 * stdCol A (r' + 1) (d + 1) * (R⁻¹).1.map Polynomial.C := by
              rw [hΦ_eq, show E.1 * linMat B' T' = M₂ from rfl, hUext]
        _ = stdCol A (r' + 1) (d + 1) := hRstd

/-- Over a nontrivial commutative ring `B`, if an idempotent matrix `E ∈ M_m(B[X])` and its
complement `1 - E` both admit rectangular factorizations `U₁ * V₁ = E`, `V₁ * U₁ = 1` and
`U₂ * V₂ = 1 - E`, `V₂ * U₂ = 1`, then `E` is conjugate in `GL_m(B[X])` to
`(constAtZero B).mapMatrix E`. -/
theorem exists_gl_conj_eq_const_of_idempotent_factors {B : Type u} [CommRing B] [Nontrivial B]
    {m r₁ r₂ : ℕ} (E : Matrix (Fin m) (Fin m) (Polynomial B)) (hE : E * E = E)
    (U₁ : Matrix (Fin m) (Fin r₁) (Polynomial B)) (V₁ : Matrix (Fin r₁) (Fin m) (Polynomial B))
    (hUV₁ : U₁ * V₁ = E) (hVU₁ : V₁ * U₁ = 1)
    (U₂ : Matrix (Fin m) (Fin r₂) (Polynomial B)) (V₂ : Matrix (Fin r₂) (Fin m) (Polynomial B))
    (hUV₂ : U₂ * V₂ = 1 - E) (hVU₂ : V₂ * U₂ = 1) :
    ∃ W : GeneralLinearGroup (Fin m) (Polynomial B),
      W.1 * E * (W⁻¹).1 = (constAtZero B).mapMatrix E := by
  have hE_comp : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hE, sub_self]
  have hcomp_E : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hE, sub_self]
  have hV₁E : V₁ * E = V₁ := by rw [← hUV₁, ← Matrix.mul_assoc, hVU₁, Matrix.one_mul]
  have hEU₁ : E * U₁ = U₁ := by rw [← hUV₁, Matrix.mul_assoc, hVU₁, Matrix.mul_one]
  have hV₂C : V₂ * (1 - E) = V₂ := by rw [← hUV₂, ← Matrix.mul_assoc, hVU₂, Matrix.one_mul]
  have hCU₂ : (1 - E) * U₂ = U₂ := by rw [← hUV₂, Matrix.mul_assoc, hVU₂, Matrix.mul_one]
  have hV₁U₂ : V₁ * U₂ = 0 := by
    calc V₁ * U₂ = (V₁ * E) * ((1 - E) * U₂) := by rw [hV₁E, hCU₂]
      _ = V₁ * (E * (1 - E)) * U₂ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hE_comp, Matrix.mul_zero, Matrix.zero_mul]
  have hV₂U₁ : V₂ * U₁ = 0 := by
    calc V₂ * U₁ = (V₂ * (1 - E)) * (E * U₁) := by rw [hV₂C, hEU₁]
      _ = V₂ * ((1 - E) * E) * U₁ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hcomp_E, Matrix.mul_zero, Matrix.zero_mul]
  let P : Matrix (Fin m) (Fin r₁ ⊕ Fin r₂) (Polynomial B) :=
    Matrix.of fun i y ↦ match y with
      | Sum.inl j => U₁ i j
      | Sum.inr j => U₂ i j
  let Q : Matrix (Fin r₁ ⊕ Fin r₂) (Fin m) (Polynomial B) :=
    Matrix.of fun x j ↦ match x with
      | Sum.inl i => V₁ i j
      | Sum.inr i => V₂ i j
  have hPQ : P * Q = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [P, Q, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply]
    have h1 := congrFun (congrFun hUV₁ i) j
    have h2 := congrFun (congrFun hUV₂ i) j
    simp only [Matrix.mul_apply, Matrix.sub_apply] at h1 h2
    rw [h1, h2]; ring
  have hQP : Q * P = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simpa [P, Q, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hVU₁ i) j
      | inr j =>
        simpa [P, Q, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hV₁U₂ i) j
    | inr i =>
      cases y with
      | inl j =>
        simpa [P, Q, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hV₂U₁ i) j
      | inr j =>
        simpa [P, Q, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hVU₂ i) j
  let eLin : (Fin r₁ ⊕ Fin r₂ → Polynomial B) ≃ₗ[Polynomial B] (Fin m → Polynomial B) :=
    LinearEquiv.ofLinearMap P.mulVecLin Q.mulVecLin
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hPQ])
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hQP])
  let eProd : ((Fin r₁ → Polynomial B) × (Fin r₂ → Polynomial B)) ≃ₗ[Polynomial B]
      (Fin m → Polynomial B) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin r₁) (Fin r₂) (Polynomial B) (Polynomial B)).symm.trans
      eLin
  have hrm : r₁ + r₂ = m := by
    have hfin := eProd.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hfin
    exact hfin
  let e : Fin r₁ ⊕ Fin r₂ ≃ Fin m := finSumFinEquiv.trans (finCongr hrm)
  let P' : Matrix (Fin m) (Fin m) (Polynomial B) := P.submatrix id e.symm
  let Q' : Matrix (Fin m) (Fin m) (Polynomial B) := Q.submatrix e.symm id
  have hQ'P' : Q' * P' = 1 := by
    rw [show Q' * P' = (Q * P).submatrix e.symm e.symm from
      (Matrix.submatrix_mul_equiv Q P e.symm (Equiv.refl _) e.symm).symm, hQP,
      Matrix.submatrix_one_equiv]
  have hP'Q' : P' * Q' = 1 := by
    rw [show P' * Q' = (P * Q).submatrix id id from
      Matrix.submatrix_mul_equiv P Q id e.symm id, hPQ]
    rfl
  let G : GeneralLinearGroup (Fin m) (Polynomial B) := ⟨Q', P', hQ'P', hP'Q'⟩
  let D₀ : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) (Polynomial B) := Matrix.fromBlocks 1 0 0 0
  have hQEP : Q * E * P = D₀ := by
    have hQE : Q * E = Matrix.of fun x j ↦ match x with
        | Sum.inl i => V₁ i j
        | Sum.inr _ => 0 := by
      refine Matrix.ext fun x j ↦ ?_
      cases x with
      | inl i => simpa [Q, Matrix.mul_apply] using congrFun (congrFun hV₁E i) j
      | inr i =>
        have hV₂E : V₂ * E = 0 := by
          calc V₂ * E = (V₂ * (1 - E)) * E := by rw [hV₂C]
            _ = V₂ * ((1 - E) * E) := Matrix.mul_assoc _ _ _
            _ = 0 := by rw [hcomp_E, Matrix.mul_zero]
        simpa [Q, Matrix.mul_apply] using congrFun (congrFun hV₂E i) j
    rw [hQE]
    refine Matrix.ext fun x y ↦ ?_
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simpa [P, D₀, Matrix.mul_apply] using congrFun (congrFun hVU₁ i) j
      | inr j =>
        simpa [P, D₀, Matrix.mul_apply] using congrFun (congrFun hV₁U₂ i) j
    | inr i =>
      cases y <;> simp [P, D₀, Matrix.mul_apply]
  let D : Matrix (Fin m) (Fin m) (Polynomial B) := D₀.submatrix e.symm e.symm
  have hGEG : G.1 * E * (G⁻¹).1 = D := by
    change Q' * E * P' = D
    have h1 : Q' * E = (Q * E).submatrix e.symm id :=
      (Matrix.submatrix_mul_equiv Q E e.symm (Equiv.refl _) id).symm
    rw [h1, show (Q * E).submatrix e.symm id * P' = (Q * E * P).submatrix e.symm e.symm from
      (Matrix.submatrix_mul_equiv (Q * E) P e.symm (Equiv.refl _) e.symm).symm, hQEP]
  have hD_const : (constAtZero B).mapMatrix D = D := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [D, D₀, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
    cases e.symm i <;> cases e.symm j <;> simp [Matrix.one_apply]
  let G₀ := mapGL (constAtZero B) G
  have hG₀_conj : G₀.1 * (constAtZero B).mapMatrix E * (G₀⁻¹).1 = D := by
    have h := congrArg (fun M ↦ M.map (constAtZero B)) hGEG
    rw [matrix_map_mul, matrix_map_mul] at h
    have hinv : (G₀⁻¹).1 = (G⁻¹).1.map (constAtZero B) := by
      rw [show G₀⁻¹ = mapGL (constAtZero B) G⁻¹ from (map_inv (mapGL (constAtZero B)) G).symm]
      rfl
    have hDmap : D.map (constAtZero B) = D := hD_const
    rw [hinv, show G₀.1 = G.1.map (constAtZero B) from rfl, RingHom.mapMatrix_apply, h, hDmap]
  refine ⟨G₀⁻¹ * G, ?_⟩
  calc (G₀⁻¹ * G).1 * E * ((G₀⁻¹ * G)⁻¹).1
      = (G₀⁻¹).1 * (G.1 * E * (G⁻¹).1) * G₀.1 := by
          rw [_root_.mul_inv_rev, inv_inv]; simp only [Units.val_mul, Matrix.mul_assoc]
    _ = (G₀⁻¹).1 * (G₀.1 * (constAtZero B).mapMatrix E * (G₀⁻¹).1) * G₀.1 := by
          rw [hGEG, ← hG₀_conj]
    _ = ((G₀⁻¹).1 * G₀.1) * (constAtZero B).mapMatrix E * ((G₀⁻¹).1 * G₀.1) := by
          simp only [Matrix.mul_assoc]
    _ = (constAtZero B).mapMatrix E := by
          rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]

/-- Over any nontrivial commutative ring `A`, the `2 × 1` linear matrix `linMat 1 0` is distinct
from the standard column block `stdCol A 1 1`. -/
theorem linMat_one_zero_ne_stdCol (A : Type u) [CommRing A] [Nontrivial A] :
    linMat (1 : Matrix (Fin 1) (Fin 1) A) 0 ≠ stdCol A 1 1 := by
  intro h
  have h0 := congrFun (congrFun h (Sum.inl 0)) 0
  simp at h0

/-- Over any commutative ring `A`, the `2 × 1` linear matrix `linMat 1 0` admits an explicit left
inverse over `Polynomial A`. -/
theorem exists_left_inv_linMat_one_zero (A : Type u) [CommRing A] :
    ∃ ρ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) (Polynomial A),
      ρ * linMat (1 : Matrix (Fin 1) (Fin 1) A) 0 = 1 := by
  refine ⟨Matrix.of fun _ x ↦ match x with
    | Sum.inl _ => -1
    | Sum.inr _ => 0, Matrix.ext fun i j ↦ ?_⟩
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Active-hypothesis witness for `exists_gl_mul_linMat_eq_stdCol`: over any local commutative
ring `A`, the non-standard `2 × 1` linear matrix `linMat 1 0` reduces to `stdCol A 1 1` via a
left factor in `GL₂(A[X])`. -/
theorem exists_gl_mul_linMat_one_zero_eq_stdCol (A : Type u) [CommRing A] [IsLocalRing A] :
    linMat (1 : Matrix (Fin 1) (Fin 1) A) 0 ≠ stdCol A 1 1 ∧
      ∃ U : GeneralLinearGroup (Fin 1 ⊕ Fin 1) (Polynomial A),
        U.1 * linMat (1 : Matrix (Fin 1) (Fin 1) A) 0 = stdCol A 1 1 :=
  ⟨linMat_one_zero_ne_stdCol A,
    exists_gl_mul_linMat_eq_stdCol 1 1 1 0 (exists_left_inv_linMat_one_zero A)⟩

end Matrix

end
