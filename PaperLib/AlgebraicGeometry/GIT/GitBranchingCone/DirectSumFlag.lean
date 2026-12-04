/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag

import TauCeti.LinearAlgebra.Basis.Fin

/-!
# Direct-Sum Complete Flag Triples, Transverse Sum Bases, and Stabilizer Rigidity

This module develops endomorphism stabilizer subalgebras for complete flags in `Fin n → K` and
direct-sum flag triples in `Fl_e(K^e) × Fl_f(K^f) × Fl_{e+f}(K^e ⊕ K^f)` over any field `K`,
proves conjugation equivariance along `GL_e(K) × GL_f(K)`-orbits, constructs the characteristic-free
generic transverse sum flag and split contrast flag, proves generic scalar stabilizer rigidity
(`finrank = 1`), and derives the Chevalley fiber-dimension identities.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicGeometry.GIT.flagEndStabilizer`: the `K`-subalgebra of
  `Matrix (Fin n) (Fin n) K` preserving every subspace of a complete flag `F`.
- `PaperLib.AlgebraicGeometry.GIT.flagEndStabilizerStdLinearEquiv`: `K`-linear identification of
  `flagEndStabilizer K (stdCompleteFlag K n)` with upper-triangular entry functions.
- `PaperLib.AlgebraicGeometry.GIT.flagEndStabilizerSmulAlgEquiv`: `K`-algebra isomorphism induced by
  conjugation along `GL_n(K)`-action on complete flags.
- `PaperLib.AlgebraicGeometry.GIT.DirectSumFlagTriple`: configuration space of direct-sum
  complete flag triples in
  `Fl_e(K^e) × Fl_f(K^f) × Fl_{e+f}((Fin e → K) × (Fin f → K))`.
- `PaperLib.AlgebraicGeometry.GIT.blockDiagLinEquiv`: block-diagonal `K`-linear automorphism of
  `(Fin e → K) × (Fin f → K)` induced by `g ∈ GL_e(K) × GL_f(K)`.
- `PaperLib.AlgebraicGeometry.GIT.flagTripleEndStabilizer`: endomorphism stabilizer subalgebra in
  `M_e(K) × M_f(K)` of a direct-sum flag triple `(F₁, F₂, H)`.
- `PaperLib.AlgebraicGeometry.GIT.flagTripleEndStabilizerSmulAlgEquiv`: `GL_e(K) × GL_f(K)`
  conjugation isomorphism on triple endomorphism stabilizers.
- `PaperLib.AlgebraicGeometry.GIT.splitSumLinearEquiv`,
  `PaperLib.AlgebraicGeometry.GIT.splitSumBasis`,
  `PaperLib.AlgebraicGeometry.GIT.splitSumCompleteFlag`: coordinate-splitting equivalence,
  concatenated block-sum basis, and split block-sum complete flag.
- `PaperLib.AlgebraicGeometry.GIT.flagTripleEndStabilizerSplitSumLinearEquiv`: `K`-linear
  identification of the split sum triple stabilizer with the product of factor Borel stabilizers.
- `PaperLib.AlgebraicGeometry.GIT.genericSumVecPos`,
  `PaperLib.AlgebraicGeometry.GIT.genericSumInvMapPos`,
  `PaperLib.AlgebraicGeometry.GIT.genericSumLinearEquivPos`,
  `PaperLib.AlgebraicGeometry.GIT.genericSumLinearEquiv`,
  `PaperLib.AlgebraicGeometry.GIT.genericSumBasis`,
  `PaperLib.AlgebraicGeometry.GIT.genericSumCompleteFlag`: characteristic-free generic transverse
  sum basis and complete flag in `(Fin e → K) × (Fin f → K)`.

## Main results

- `PaperLib.AlgebraicGeometry.GIT.mem_flagEndStabilizer_stdCompleteFlag_iff`,
  `PaperLib.AlgebraicGeometry.GIT.flagEndStabilizer_stdCompleteFlag_eq_blockTriangularSubalgebra`,
  `PaperLib.AlgebraicGeometry.GIT.finrank_flagEndStabilizer_stdCompleteFlag`: Borel
  upper-triangular characterization and dimension `(n + 1).choose 2`.
- `PaperLib.AlgebraicGeometry.GIT.mem_flagEndStabilizer_smul_iff`,
  `PaperLib.AlgebraicGeometry.GIT.mem_flagTripleEndStabilizer_smul_iff`,
  `PaperLib.AlgebraicGeometry.GIT.finrank_flagTripleEndStabilizer_smul`: conjugation equivariance
  and orbit-dimension invariance for `flagTripleEndStabilizer`.
- `PaperLib.AlgebraicGeometry.GIT.mem_flagTripleEndStabilizer_splitSum_iff`,
  `PaperLib.AlgebraicGeometry.GIT.finrank_flagTripleEndStabilizer_splitSum`: product
  characterization and dimension `(e + 1).choose 2 + (f + 1).choose 2` of the split sum
  stabilizer.
- `PaperLib.AlgebraicGeometry.GIT.mem_flagTripleEndStabilizer_genericSum_iff`,
  `PaperLib.AlgebraicGeometry.GIT.finrank_flagTripleEndStabilizer`,
  `PaperLib.AlgebraicGeometry.GIT.stabilizer_genericDirectSumFlagTriple_iff`: generic scalar
  stabilizer rigidity (`finrank = 1`, group stabilizer equal to diagonal scalar `Kˣ`).
- `PaperLib.AlgebraicGeometry.GIT.choose_two_sum_flag_triple_dim_int`,
  `PaperLib.AlgebraicGeometry.GIT.choose_two_sum_flag_triple_dim_nat`,
  `PaperLib.AlgebraicGeometry.GIT.exists_directSumFlagTriple_chevalley_bound`: Chevalley
  fiber-dimension identities equating the generic fiber dimension to `(e - 1) * (f - 1)`.

## References

* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics 9, Ch. I, §§1–4; Ch. IV, §16, MR323842.
* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II, §3
  (Ex. 3.22), ISBN 0-387-90244-9, MR463157.
* [R. W. Carter, *Lie Algebras of Finite and Affine Type*][carter2005] (2005), Cambridge Studies in
  Advanced Mathematics 96, Ch. 2–3, ISBN 978-0-521-85138-1, MR2188930.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  Ch. III–IV, §§10–11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Progress in Mathematics 9, Birkhäuser, 1998,
  Ch. 6–8.
* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004), Springer,
  Lecture 23.

## Tags

complete flag, Borel subalgebra, stabilizer rigidity, geometric invariant theory, branching cone
-/

public section

namespace PaperLib.AlgebraicGeometry.GIT

open Module

section FlagEndStabilizer

variable {K : Type*} [Field K] {n : ℕ}

variable (K) in
/-- The `K`-subalgebra of `Matrix (Fin n) (Fin n) K` consisting of matrices `A` whose left action
`Matrix.mulVec A` preserves every subspace `F.subspace i` (`0 ≤ i ≤ n`) of a complete flag `F`. -/
def flagEndStabilizer (F : CompleteFlag K n (Fin n → K)) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier :=
    {A | ∀ (i : Fin (n + 1)) (v : Fin n → K), v ∈ F.subspace i → A.mulVec v ∈ F.subspace i}
  mul_mem' {A B} hA hB i v hv := by
    rw [← Matrix.mulVec_mulVec]
    exact hA i _ (hB i v hv)
  add_mem' {A B} hA hB i v hv := by
    rw [Matrix.add_mulVec]
    exact (F.subspace i).add_mem (hA i v hv) (hB i v hv)
  algebraMap_mem' c i v hv := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact (F.subspace i).smul_mem c hv

/-- Membership criterion for `flagEndStabilizer K F`: a matrix belongs to the stabilizer if and
only if its left multiplication preserves every subspace of `F`. -/
@[grind =]
theorem mem_flagEndStabilizer_iff {F : CompleteFlag K n (Fin n → K)}
    {A : Matrix (Fin n) (Fin n) K} :
    A ∈ flagEndStabilizer K F ↔
      ∀ (i : Fin (n + 1)) (v : Fin n → K), v ∈ F.subspace i → A.mulVec v ∈ F.subspace i :=
  Iff.rfl

private theorem mulVec_eq_zero_of_isUpperTriangular {m : ℕ} {M : Matrix (Fin m) (Fin m) K}
    {v : Fin m → K} {r : Fin m} {bound : ℕ}
    (hM : ∀ i j : Fin m, j < i → M i j = 0)
    (hr : bound ≤ r.1) (hv : ∀ c : Fin m, bound ≤ c.1 → v c = 0) :
    M.mulVec v r = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c.1 < bound
  · rw [hM r c (by rw [Fin.lt_def]; omega), zero_mul]
  · rw [hv c (not_lt.mp hc), mul_zero]

/-- A matrix `A` stabilizes `stdCompleteFlag K n` if and only if `A` is upper triangular
(`A i j = 0` for all `j < i`). -/
theorem mem_flagEndStabilizer_stdCompleteFlag_iff {A : Matrix (Fin n) (Fin n) K} :
    A ∈ flagEndStabilizer K (stdCompleteFlag K n) ↔ ∀ i j : Fin n, j < i → A i j = 0 := by
  rw [mem_flagEndStabilizer_iff]
  refine ⟨fun h i j hji ↦ ?_, fun h i v hv ↦ ?_⟩
  · have hj : Pi.single j (1 : K) ∈ (stdCompleteFlag K n).subspace j.succ :=
      mem_stdCompleteFlag_subspace_iff.mpr fun m hm ↦
        Pi.single_eq_of_ne (Fin.succ_le_castSucc_iff.mp hm).ne' 1
    simpa [Matrix.mulVec_single_one] using
      mem_stdCompleteFlag_subspace_iff.mp (h j.succ _ hj) i (Fin.succ_le_castSucc_iff.mpr hji)
  · have hv' : ∀ c : Fin n, i.1 ≤ c.1 → v c = 0 := fun c hc ↦
      mem_stdCompleteFlag_subspace_iff.mp hv c (by simpa [Fin.le_def] using hc)
    exact mem_stdCompleteFlag_subspace_iff.mpr fun r hr ↦
      mulVec_eq_zero_of_isUpperTriangular h (by simpa [Fin.le_def] using hr) hv'

/-- A matrix `A` stabilizes `stdCompleteFlag K n` if and only if `A.IsUpperTriangular`. -/
theorem mem_flagEndStabilizer_stdCompleteFlag_iff_isUpperTriangular
    {A : Matrix (Fin n) (Fin n) K} :
    A ∈ flagEndStabilizer K (stdCompleteFlag K n) ↔ A.IsUpperTriangular := by
  rw [mem_flagEndStabilizer_stdCompleteFlag_iff]
  rfl

variable (K n) in
/-- The endomorphism stabilizer of `stdCompleteFlag K n` equals Mathlib's upper-triangular matrix
subalgebra `Matrix.blockTriangularSubalgebra K K (id : Fin n → Fin n)`. -/
theorem flagEndStabilizer_stdCompleteFlag_eq_blockTriangularSubalgebra :
    flagEndStabilizer K (stdCompleteFlag K n) =
      Matrix.blockTriangularSubalgebra K K (id : Fin n → Fin n) := by
  ext A
  rw [mem_flagEndStabilizer_stdCompleteFlag_iff_isUpperTriangular,
    Matrix.mem_blockTriangularSubalgebra]

variable (K) in
/-- Explicit `K`-linear equivalence identifying `flagEndStabilizer K (stdCompleteFlag K n)` with
upper-triangular entry functions on `{ p : Fin n × Fin n // p.1 ≤ p.2 }`. -/
def flagEndStabilizerStdLinearEquiv (n : ℕ) :
    flagEndStabilizer K (stdCompleteFlag K n) ≃ₗ[K] ({ p : Fin n × Fin n // p.1 ≤ p.2 } → K) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then c ⟨(i, j), h⟩ else 0,
      mem_flagEndStabilizer_stdCompleteFlag_iff.mpr fun i j hji ↦ by
        simp [not_le.mpr hji]⟩
  left_inv A := by
    ext i j
    by_cases hij : i ≤ j
    · simp [hij]
    · simp [hij, mem_flagEndStabilizer_stdCompleteFlag_iff.mp A.2 i j (not_le.mp hij)]
  right_inv c := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

/-- Forward evaluation formula for `flagEndStabilizerStdLinearEquiv K n`. -/
@[simp, grind =]
theorem flagEndStabilizerStdLinearEquiv_apply
    (A : flagEndStabilizer K (stdCompleteFlag K n)) (p : { p : Fin n × Fin n // p.1 ≤ p.2 }) :
    flagEndStabilizerStdLinearEquiv K n A p = A.1 p.1.1 p.1.2 := by
  unfold flagEndStabilizerStdLinearEquiv
  rfl

/-- Inverse matrix-entry formula for `(flagEndStabilizerStdLinearEquiv K n).symm`. -/
@[simp, grind =]
theorem coe_flagEndStabilizerStdLinearEquiv_symm_apply
    (c : { p : Fin n × Fin n // p.1 ≤ p.2 } → K) (i j : Fin n) :
    ((flagEndStabilizerStdLinearEquiv K n).symm c : Matrix (Fin n) (Fin n) K) i j =
      if h : i ≤ j then c ⟨(i, j), h⟩ else 0 := by
  unfold flagEndStabilizerStdLinearEquiv
  rfl

variable (K) in
/-- Over any field `K` and `n : ℕ`, the endomorphism stabilizer of the standard complete flag in
`Fin n → K` has `K`-dimension `(n + 1).choose 2`. -/
theorem finrank_flagEndStabilizer_stdCompleteFlag (n : ℕ) :
    Module.finrank K (flagEndStabilizer K (stdCompleteFlag K n)) = (n + 1).choose 2 := by
  rw [(flagEndStabilizerStdLinearEquiv K n).finrank_eq, Module.finrank_pi]
  let e : { p : Fin n × Fin n // p.1 ≤ p.2 } ≃ Σ j : Fin n, Fin (j.1 + 1) :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i.1, Nat.lt_succ_of_le hij⟩⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i.1, lt_of_lt_of_le i.2 j.2⟩, j), Nat.le_of_lt_succ i.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (· + 1) n]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]

private theorem exists_mem_flagEndStabilizer_fin_two_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ∈ flagEndStabilizer ℚ (stdCompleteFlag ℚ 2) :=
  ⟨1, (flagEndStabilizer ℚ (stdCompleteFlag ℚ 2)).one_mem⟩

private theorem exists_not_mem_flagEndStabilizer_fin_two_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ∉ flagEndStabilizer ℚ (stdCompleteFlag ℚ 2) := by
  refine ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0, fun h ↦ ?_⟩
  have h10 := mem_flagEndStabilizer_stdCompleteFlag_iff.mp h 1 0 (by decide)
  simp at h10

private theorem smul_eq_iff_mem_flagEndStabilizer {g : Matrix.GeneralLinearGroup (Fin n) K}
    {F : CompleteFlag K n (Fin n → K)} :
    g • F = F ↔ g.1 ∈ flagEndStabilizer K F := by
  rw [mem_flagEndStabilizer_iff]
  refine ⟨fun h i v hv ↦ ?_, fun h ↦ CompleteFlag.ext (funext fun i ↦ ?_)⟩
  · have himg : g.1.mulVecLin v ∈ (g • F).subspace i := by
      rw [CompleteFlag.smul_subspace]
      exact Submodule.mem_map_of_mem hv
    rwa [h] at himg
  · refine Submodule.eq_of_le_of_finrank_eq ?_
      (((g • F).finrank_subspace i).trans (F.finrank_subspace i).symm)
    rw [CompleteFlag.smul_subspace]
    rintro _ ⟨v, hv, rfl⟩
    exact h i v hv

/-- Conjugation by `g : Matrix.GeneralLinearGroup (Fin n) K` sends `flagEndStabilizer K F` to
`flagEndStabilizer K (g • F)`. -/
theorem mem_flagEndStabilizer_smul_iff (g : Matrix.GeneralLinearGroup (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) (A : Matrix (Fin n) (Fin n) K) :
    g.1 * A * g⁻¹.1 ∈ flagEndStabilizer K (g • F) ↔ A ∈ flagEndStabilizer K F := by
  rw [mem_flagEndStabilizer_iff, mem_flagEndStabilizer_iff]
  refine ⟨fun h i v hv ↦ ?_, fun h i u hu ↦ ?_⟩
  · have hgv : g.1.mulVec v ∈ (g • F).subspace i := by
      rw [CompleteFlag.smul_subspace]
      exact Submodule.mem_map_of_mem hv
    have himg := h i (g.1.mulVec v) hgv
    rw [CompleteFlag.smul_subspace, Submodule.mem_map] at himg
    rcases himg with ⟨w, hw, hgw⟩
    have hmul : (g.1 * A * g⁻¹.1).mulVec (g.1.mulVec v) = g.1.mulVec (A.mulVec v) := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change g.1.mulVecLin w = (g.1 * A * g⁻¹.1).mulVec (g.1.mulVec v) at hgw
    rw [hmul] at hgw
    exact (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective hgw ▸ hw
  · rw [CompleteFlag.smul_subspace, Submodule.mem_map] at hu ⊢
    rcases hu with ⟨v, hv, rfl⟩
    exact ⟨A.mulVec v, h i v hv, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩

/-- Conjugation by `g : Matrix.GeneralLinearGroup (Fin n) K` defines a `K`-algebra isomorphism
`flagEndStabilizer K F ≃ₐ[K] flagEndStabilizer K (g • F)`. -/
def flagEndStabilizerSmulAlgEquiv (g : Matrix.GeneralLinearGroup (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) :
    flagEndStabilizer K F ≃ₐ[K] flagEndStabilizer K (g • F) where
  toFun x := ⟨g.1 * x.1 * g⁻¹.1, (mem_flagEndStabilizer_smul_iff g F x.1).mpr x.2⟩
  invFun y := ⟨g⁻¹.1 * y.1 * g.1, by
    refine (mem_flagEndStabilizer_smul_iff g F _).mp ?_
    have heq : g.1 * (g⁻¹.1 * y.1 * g.1) * g⁻¹.1 = y.1 := by simp [Matrix.mul_assoc]
    exact heq.symm ▸ y.2⟩
  left_inv x := by ext; simp [Matrix.mul_assoc]
  right_inv y := by ext; simp [Matrix.mul_assoc]
  map_mul' x y := by ext; simp [Matrix.mul_assoc]
  map_add' x y := by ext; simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by ext; simp [Algebra.algebraMap_eq_smul_one]

/-- Underlying matrix formula for `flagEndStabilizerSmulAlgEquiv g F`. -/
@[simp, grind =]
theorem coe_flagEndStabilizerSmulAlgEquiv_apply (g : Matrix.GeneralLinearGroup (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) (x : flagEndStabilizer K F) :
    (flagEndStabilizerSmulAlgEquiv g F x : Matrix (Fin n) (Fin n) K) = g.1 * x.1 * g⁻¹.1 := by
  unfold flagEndStabilizerSmulAlgEquiv
  rfl

/-- Underlying matrix formula for `(flagEndStabilizerSmulAlgEquiv g F).symm`. -/
@[simp, grind =]
theorem coe_flagEndStabilizerSmulAlgEquiv_symm_apply (g : Matrix.GeneralLinearGroup (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) (y : flagEndStabilizer K (g • F)) :
    ((flagEndStabilizerSmulAlgEquiv g F).symm y : Matrix (Fin n) (Fin n) K) =
      g⁻¹.1 * y.1 * g.1 := by
  unfold flagEndStabilizerSmulAlgEquiv
  rfl

end FlagEndStabilizer

/-- Configuration space `Fl_e(K^e) × Fl_f(K^f) × Fl_{e+f}(K^e ⊕ K^f)` of direct-sum complete
flag triples. -/
abbrev DirectSumFlagTriple (K : Type*) [Field K] (e f : ℕ) : Type _ :=
  CompleteFlag K e (Fin e → K) × CompleteFlag K f (Fin f → K) ×
    CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K))

section DirectSumFlagTriple

variable {K : Type*} [Field K] {e f : ℕ}

/-- Block-diagonal `K`-linear automorphism `(u, v) ↦ (g.1 *ᵥ u, g.2 *ᵥ v)` of
`(Fin e → K) × (Fin f → K)` for `g : GL (Fin e) K × GL (Fin f) K`. -/
def blockDiagLinEquiv
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K) :
    ((Fin e → K) × (Fin f → K)) ≃ₗ[K] ((Fin e → K) × (Fin f → K)) :=
  LinearEquiv.prodCongr (Matrix.GeneralLinearGroup.toLin g.1).toLinearEquiv
    (Matrix.GeneralLinearGroup.toLin g.2).toLinearEquiv

/-- Evaluation of `blockDiagLinEquiv g` on a vector pair `z : (Fin e → K) × (Fin f → K)`. -/
@[simp, grind =]
theorem blockDiagLinEquiv_apply
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (z : (Fin e → K) × (Fin f → K)) :
    blockDiagLinEquiv g z = (g.1.1.mulVec z.1, g.2.1.mulVec z.2) := by
  unfold blockDiagLinEquiv
  rfl

/-- The inverse of `blockDiagLinEquiv g` equals `blockDiagLinEquiv g⁻¹`. -/
@[simp]
theorem blockDiagLinEquiv_symm
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K) :
    (blockDiagLinEquiv g).symm = blockDiagLinEquiv g⁻¹ := by
  unfold blockDiagLinEquiv
  rfl

/-- The identity of `GL (Fin e) K × GL (Fin f) K` acts trivially under `blockDiagLinEquiv`. -/
@[simp]
theorem blockDiagLinEquiv_one :
    blockDiagLinEquiv (1 : Matrix.GeneralLinearGroup (Fin e) K ×
      Matrix.GeneralLinearGroup (Fin f) K) = LinearEquiv.refl K _ := by
  ext ⟨u, v⟩ <;> simp

/-- Multiplicativity of `blockDiagLinEquiv` under multiplication in
`GL (Fin e) K × GL (Fin f) K`. -/
@[simp]
theorem blockDiagLinEquiv_mul
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K) :
    blockDiagLinEquiv (g₁ * g₂) = (blockDiagLinEquiv g₂).trans (blockDiagLinEquiv g₁) := by
  ext ⟨u, v⟩ <;> simp [Matrix.mulVec_mulVec]

/-- Diagonal left action of `GL (Fin e) K × GL (Fin f) K` on `DirectSumFlagTriple`. -/
scoped instance instSMulProdGLDirectSumFlagTriple :
    SMul (Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
      (DirectSumFlagTriple K e f) where
  smul g x := (g.1 • x.1, g.2 • x.2.1, CompleteFlag.mapEquiv (blockDiagLinEquiv g) x.2.2)

/-- First flag component of the diagonal `GL (Fin e) K × GL (Fin f) K`-action on
`DirectSumFlagTriple K e f`. -/
@[simp, grind =]
theorem prodGL_smul_directSumFlagTriple_fst
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (x : DirectSumFlagTriple K e f) : (g • x).1 = g.1 • x.1 :=
  rfl

/-- Second flag component of the diagonal `GL (Fin e) K × GL (Fin f) K`-action on
`DirectSumFlagTriple K e f`. -/
@[simp, grind =]
theorem prodGL_smul_directSumFlagTriple_snd_fst
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (x : DirectSumFlagTriple K e f) : (g • x).2.1 = g.2 • x.2.1 :=
  rfl

/-- Ambient direct-sum flag component of the diagonal `GL (Fin e) K × GL (Fin f) K`-action on
`DirectSumFlagTriple K e f`. -/
@[simp, grind =]
theorem prodGL_smul_directSumFlagTriple_snd_snd
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (x : DirectSumFlagTriple K e f) :
    (g • x).2.2 = CompleteFlag.mapEquiv (blockDiagLinEquiv g) x.2.2 :=
  rfl

/-- Multiplicative action of `GL (Fin e) K × GL (Fin f) K` on `DirectSumFlagTriple`. -/
scoped instance instMulActionProdGLDirectSumFlagTriple :
    MulAction (Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
      (DirectSumFlagTriple K e f) where
  one_smul x := by
    rcases x with ⟨F₁, F₂, H⟩
    exact Prod.ext (one_smul _ _) (Prod.ext (one_smul _ _) (by simp))
  mul_smul g₁ g₂ x := by
    rcases x with ⟨F₁, F₂, H⟩
    exact Prod.ext (mul_smul _ _ _) (Prod.ext (mul_smul _ _ _) (by simp))

variable (K) in
/-- Endomorphism stabilizer `K`-subalgebra in `M_e(K) × M_f(K)` of `(F₁, F₂, H)`, consisting of
pairs `(A, B)` stabilizing `F₁`, `F₂`, and `H` block-diagonally. -/
def flagTripleEndStabilizer
    (F₁ : CompleteFlag K e (Fin e → K)) (F₂ : CompleteFlag K f (Fin f → K))
    (H : CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K))) :
    Subalgebra K (Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) where
  carrier := {AB | AB.1 ∈ flagEndStabilizer K F₁ ∧ AB.2 ∈ flagEndStabilizer K F₂ ∧
    ∀ (k : Fin (e + f + 1)) (z : (Fin e → K) × (Fin f → K)),
      z ∈ H.subspace k → (AB.1.mulVec z.1, AB.2.mulVec z.2) ∈ H.subspace k}
  mul_mem' {X Y} hX hY :=
    ⟨(flagEndStabilizer K F₁).mul_mem hX.1 hY.1,
      (flagEndStabilizer K F₂).mul_mem hX.2.1 hY.2.1, fun k z hz ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, ← Matrix.mulVec_mulVec]
        exact hX.2.2 k _ (hY.2.2 k z hz)⟩
  add_mem' {X Y} hX hY :=
    ⟨(flagEndStabilizer K F₁).add_mem hX.1 hY.1,
      (flagEndStabilizer K F₂).add_mem hX.2.1 hY.2.1, fun k z hz ↦ by
        have hsum : ((X + Y).1.mulVec z.1, (X + Y).2.mulVec z.2) =
            (X.1.mulVec z.1, X.2.mulVec z.2) + (Y.1.mulVec z.1, Y.2.mulVec z.2) := by
          ext <;> simp [Matrix.add_mulVec]
        exact hsum ▸ (H.subspace k).add_mem (hX.2.2 k z hz) (hY.2.2 k z hz)⟩
  algebraMap_mem' c :=
    ⟨(flagEndStabilizer K F₁).algebraMap_mem c,
      (flagEndStabilizer K F₂).algebraMap_mem c, fun k z hz ↦ by
        let s := algebraMap K (Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) c
        have hsc : (s.1.mulVec z.1, s.2.mulVec z.2) = c • z := by
          ext <;> simp [s, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
        exact hsc ▸ (H.subspace k).smul_mem c hz⟩

/-- Membership criterion for `flagTripleEndStabilizer K F₁ F₂ H`: `(A, B)` stabilizes `F₁`, `F₂`,
and acts block-diagonally preserving every subspace of `H`. -/
@[grind =]
theorem mem_flagTripleEndStabilizer_iff
    {F₁ : CompleteFlag K e (Fin e → K)} {F₂ : CompleteFlag K f (Fin f → K)}
    {H : CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K))}
    {AB : Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K} :
    AB ∈ flagTripleEndStabilizer K F₁ F₂ H ↔
      AB.1 ∈ flagEndStabilizer K F₁ ∧ AB.2 ∈ flagEndStabilizer K F₂ ∧
        ∀ (k : Fin (e + f + 1)) (z : (Fin e → K) × (Fin f → K)),
          z ∈ H.subspace k → (AB.1.mulVec z.1, AB.2.mulVec z.2) ∈ H.subspace k :=
  Iff.rfl

/-- Every scalar pair `(c I_e, c I_f)` lies in `flagTripleEndStabilizer`. -/
theorem algebraMap_mem_flagTripleEndStabilizer
    (F₁ : CompleteFlag K e (Fin e → K)) (F₂ : CompleteFlag K f (Fin f → K))
    (H : CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K))) (c : K) :
    algebraMap K (Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) c ∈
      flagTripleEndStabilizer K F₁ F₂ H :=
  (flagTripleEndStabilizer K F₁ F₂ H).algebraMap_mem c

/-- The identity pair `(1, 1)` lies in `flagTripleEndStabilizer`. -/
theorem one_mem_flagTripleEndStabilizer
    (F₁ : CompleteFlag K e (Fin e → K)) (F₂ : CompleteFlag K f (Fin f → K))
    (H : CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K))) :
    (1 : Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) ∈
      flagTripleEndStabilizer K F₁ F₂ H :=
  (flagTripleEndStabilizer K F₁ F₂ H).one_mem

private theorem smul_directSumFlagTriple_eq_iff
    {g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K}
    {F₁ : CompleteFlag K e (Fin e → K)} {F₂ : CompleteFlag K f (Fin f → K)}
    {H : CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K))} :
    g • ((F₁, F₂, H) : DirectSumFlagTriple K e f) = (F₁, F₂, H) ↔
      (g.1.1, g.2.1) ∈ flagTripleEndStabilizer K F₁ F₂ H := by
  rw [Prod.ext_iff, Prod.ext_iff]
  dsimp only [prodGL_smul_directSumFlagTriple_fst, prodGL_smul_directSumFlagTriple_snd_fst,
    prodGL_smul_directSumFlagTriple_snd_snd]
  rw [smul_eq_iff_mem_flagEndStabilizer, smul_eq_iff_mem_flagEndStabilizer,
    mem_flagTripleEndStabilizer_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k z hz ↦ ?_, fun h ↦ ?_⟩
  · have himg : blockDiagLinEquiv g z ∈
        (CompleteFlag.mapEquiv (blockDiagLinEquiv g) H).subspace k := by
      rw [CompleteFlag.mapEquiv_subspace]
      exact Submodule.mem_map_of_mem hz
    rwa [h] at himg
  · refine CompleteFlag.ext (funext fun k ↦ Submodule.eq_of_le_of_finrank_eq ?_
      (((CompleteFlag.mapEquiv (blockDiagLinEquiv g) H).finrank_subspace k).trans
        (H.finrank_subspace k).symm))
    rw [CompleteFlag.mapEquiv_subspace]
    rintro _ ⟨z, hz, rfl⟩
    exact h k z hz

/-- Componentwise conjugation by `g : GL (Fin e) K × GL (Fin f) K` identifies membership in
`flagTripleEndStabilizer` before and after acting by `g`. -/
theorem mem_flagTripleEndStabilizer_smul_iff
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (F₁ : CompleteFlag K e (Fin e → K)) (F₂ : CompleteFlag K f (Fin f → K))
    (H : CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K)))
    (AB : Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) :
    (g.1.1 * AB.1 * g.1⁻¹.1, g.2.1 * AB.2 * g.2⁻¹.1) ∈
      flagTripleEndStabilizer K (g.1 • F₁) (g.2 • F₂)
        (CompleteFlag.mapEquiv (blockDiagLinEquiv g) H) ↔
      AB ∈ flagTripleEndStabilizer K F₁ F₂ H := by
  rw [mem_flagTripleEndStabilizer_iff, mem_flagTripleEndStabilizer_iff,
    mem_flagEndStabilizer_smul_iff, mem_flagEndStabilizer_smul_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k z hz ↦ ?_, fun h k w hw ↦ ?_⟩
  · have hgz : blockDiagLinEquiv g z ∈
        (CompleteFlag.mapEquiv (blockDiagLinEquiv g) H).subspace k := by
      rw [CompleteFlag.mapEquiv_subspace]
      exact Submodule.mem_map_of_mem hz
    have himg := h k (blockDiagLinEquiv g z) hgz
    rw [CompleteFlag.mapEquiv_subspace, Submodule.mem_map] at himg
    rcases himg with ⟨w, hw, hgw⟩
    have hmul : ((g.1.1 * AB.1 * g.1⁻¹.1).mulVec (g.1.1.mulVec z.1),
        (g.2.1 * AB.2 * g.2⁻¹.1).mulVec (g.2.1.mulVec z.2)) =
        blockDiagLinEquiv g (AB.1.mulVec z.1, AB.2.mulVec z.2) := by
      ext <;> simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change _ = ((g.1.1 * AB.1 * g.1⁻¹.1).mulVec (g.1.1.mulVec z.1),
      (g.2.1 * AB.2 * g.2⁻¹.1).mulVec (g.2.1.mulVec z.2)) at hgw
    rw [hmul] at hgw
    exact (blockDiagLinEquiv g).injective hgw ▸ hw
  · rw [CompleteFlag.mapEquiv_subspace, Submodule.mem_map] at hw ⊢
    rcases hw with ⟨z, hz, rfl⟩
    refine ⟨(AB.1.mulVec z.1, AB.2.mulVec z.2), h k z hz, ?_⟩
    ext <;> simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Componentwise conjugation by `g : GL (Fin e) K × GL (Fin f) K` identifies the endomorphism
stabilizer subalgebras of `x` and `g • x`. -/
def flagTripleEndStabilizerSmulAlgEquiv
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (x : DirectSumFlagTriple K e f) :
    flagTripleEndStabilizer K x.1 x.2.1 x.2.2 ≃ₐ[K]
      flagTripleEndStabilizer K (g.1 • x.1) (g.2 • x.2.1)
        (CompleteFlag.mapEquiv (blockDiagLinEquiv g) x.2.2) where
  toFun u := ⟨(g.1.1 * u.1.1 * g.1⁻¹.1, g.2.1 * u.1.2 * g.2⁻¹.1),
    (mem_flagTripleEndStabilizer_smul_iff g x.1 x.2.1 x.2.2 u.1).mpr u.2⟩
  invFun v := ⟨(g.1⁻¹.1 * v.1.1 * g.1.1, g.2⁻¹.1 * v.1.2 * g.2.1), by
    refine (mem_flagTripleEndStabilizer_smul_iff g x.1 x.2.1 x.2.2 _).mp ?_
    have heq : (g.1.1 * (g.1⁻¹.1 * v.1.1 * g.1.1) * g.1⁻¹.1,
        g.2.1 * (g.2⁻¹.1 * v.1.2 * g.2.1) * g.2⁻¹.1) = v.1 := by ext <;> simp [Matrix.mul_assoc]
    exact heq.symm ▸ v.2⟩
  left_inv u := by ext <;> simp [Matrix.mul_assoc]
  right_inv v := by ext <;> simp [Matrix.mul_assoc]
  map_mul' u v := by ext <;> simp [Matrix.mul_assoc]
  map_add' u v := by ext <;> simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Underlying matrix-pair formula for `flagTripleEndStabilizerSmulAlgEquiv g x`. -/
@[simp, grind =]
theorem coe_flagTripleEndStabilizerSmulAlgEquiv_apply
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (x : DirectSumFlagTriple K e f) (u : flagTripleEndStabilizer K x.1 x.2.1 x.2.2) :
    (flagTripleEndStabilizerSmulAlgEquiv g x u :
      Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) =
      (g.1.1 * u.1.1 * g.1⁻¹.1, g.2.1 * u.1.2 * g.2⁻¹.1) := by
  unfold flagTripleEndStabilizerSmulAlgEquiv
  rfl

/-- Underlying matrix-pair formula for `(flagTripleEndStabilizerSmulAlgEquiv g x).symm`. -/
@[simp, grind =]
theorem coe_flagTripleEndStabilizerSmulAlgEquiv_symm_apply
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (x : DirectSumFlagTriple K e f)
    (v : flagTripleEndStabilizer K (g.1 • x.1) (g.2 • x.2.1)
      (CompleteFlag.mapEquiv (blockDiagLinEquiv g) x.2.2)) :
    ((flagTripleEndStabilizerSmulAlgEquiv g x).symm v :
      Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) =
      (g.1⁻¹.1 * v.1.1 * g.1.1, g.2⁻¹.1 * v.1.2 * g.2.1) := by
  unfold flagTripleEndStabilizerSmulAlgEquiv
  rfl

/-- The vector-space dimension `Module.finrank K` of `flagTripleEndStabilizer` is invariant along
`GL (Fin e) K × GL (Fin f) K`-orbits on `DirectSumFlagTriple K e f`. -/
theorem finrank_flagTripleEndStabilizer_smul
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K)
    (x : DirectSumFlagTriple K e f) :
    Module.finrank K (flagTripleEndStabilizer K (g • x).1 (g • x).2.1 (g • x).2.2) =
      Module.finrank K (flagTripleEndStabilizer K x.1 x.2.1 x.2.2) :=
  (flagTripleEndStabilizerSmulAlgEquiv g x).toLinearEquiv.finrank_eq.symm

end DirectSumFlagTriple

section SplitSumFlag

variable {K : Type*} [Field K] {e f : ℕ}

/-- Explicit `K`-linear equivalence `(Fin (e + f) → K) ≃ₗ[K] ((Fin e → K) × (Fin f → K))`
splitting coordinates into the first `e` indices and the remaining `f` indices. -/
def splitSumLinearEquiv (e f : ℕ) : (Fin (e + f) → K) ≃ₗ[K] ((Fin e → K) × (Fin f → K)) :=
  (LinearEquiv.piCongrLeft K (fun _ ↦ K) finSumFinEquiv).symm.trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin e) (Fin f) K K)

/-- Forward coordinate-splitting formula for `splitSumLinearEquiv e f`. -/
@[simp, grind =]
theorem splitSumLinearEquiv_apply (c : Fin (e + f) → K) :
    splitSumLinearEquiv e f c =
      (fun i : Fin e ↦ c ⟨i.1, by omega⟩, fun j : Fin f ↦ c ⟨e + j.1, by omega⟩) := by
  ext i <;> simp [splitSumLinearEquiv, LinearEquiv.piCongrLeft] <;> rfl

/-- Inverse coordinate-concatenation formula for `(splitSumLinearEquiv e f).symm`. -/
@[grind =]
theorem splitSumLinearEquiv_symm_apply (z : (Fin e → K) × (Fin f → K)) (k : Fin (e + f)) :
    (splitSumLinearEquiv e f).symm z k =
      if hk : k.1 < e then z.1 ⟨k.1, hk⟩ else z.2 ⟨k.1 - e, by omega⟩ := by
  induction k using Fin.addCases with
  | left i =>
    have hlt : (Fin.castAdd f i).1 < e := i.isLt
    split_ifs
    simp [splitSumLinearEquiv, LinearEquiv.piCongrLeft]
    rfl
  | right j =>
    have hge : ¬ (Fin.natAdd e j).1 < e := by simp
    split_ifs
    simp [splitSumLinearEquiv, LinearEquiv.piCongrLeft]
    rfl

variable (K) in
/-- Ordered block-sum basis `((e₀, 0), …, (0, f_{f-1}))` of `(Fin e → K) × (Fin f → K)`. -/
noncomputable def splitSumBasis (e f : ℕ) :
    Basis (Fin (e + f)) K ((Fin e → K) × (Fin f → K)) :=
  ((Pi.basisFun K (Fin e)).prod (Pi.basisFun K (Fin f))).reindex finSumFinEquiv

/-- Coordinates of a vector `z : (Fin e → K) × (Fin f → K)` in `splitSumBasis K e f` are given by
`(splitSumLinearEquiv e f).symm`. -/
@[simp, grind =]
theorem splitSumBasis_repr_apply (z : (Fin e → K) × (Fin f → K)) (k : Fin (e + f)) :
    (splitSumBasis K e f).repr z k = (splitSumLinearEquiv e f).symm z k := by
  induction k using Fin.addCases with
  | left i =>
    have hlt : (Fin.castAdd f i).1 < e := i.isLt
    rw [splitSumLinearEquiv_symm_apply]
    split_ifs
    simp [splitSumBasis]
  | right j =>
    have hge : ¬ (Fin.natAdd e j).1 < e := by simp
    rw [splitSumLinearEquiv_symm_apply]
    split_ifs
    simp [splitSumBasis]

/-- Explicit formula for the `k`-th basis vector of `splitSumBasis K e f`. -/
@[grind =]
theorem splitSumBasis_apply (k : Fin (e + f)) :
    splitSumBasis K e f k =
      if hk : k.1 < e then (Pi.single ⟨k.1, hk⟩ 1, 0)
      else (0, Pi.single ⟨k.1 - e, by omega⟩ 1) := by
  have hcoe : splitSumBasis K e f k =
      Fin.append (fun i : Fin e ↦ (Pi.single i (1 : K), (0 : Fin f → K)))
        (fun j : Fin f ↦ ((0 : Fin e → K), Pi.single j (1 : K))) k := by
    have hfun := Module.Basis.coe_prod_reindex_finSumFinEquiv
      (Pi.basisFun K (Fin e)) (Pi.basisFun K (Fin f))
    simpa [splitSumBasis] using congrFun hfun k
  rw [hcoe]
  induction k using Fin.addCases with
  | left i =>
    have hlt : (Fin.castAdd f i).1 < e := i.isLt
    split_ifs
    simp
  | right j =>
    have hge : ¬ (Fin.natAdd e j).1 < e := by simp
    split_ifs
    simp

variable (K) in
/-- The **split block-sum complete flag** in `(Fin e → K) × (Fin f → K)`. -/
noncomputable def splitSumCompleteFlag (e f : ℕ) :
    CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K)) :=
  CompleteFlag.ofBasis (splitSumBasis K e f)

/-- The `m`-th subspace of `splitSumCompleteFlag K e f` equals `(splitSumBasis K e f).flag m`. -/
@[simp, grind =]
theorem splitSumCompleteFlag_subspace (m : Fin (e + f + 1)) :
    (splitSumCompleteFlag K e f).subspace m = (splitSumBasis K e f).flag m := by
  unfold splitSumCompleteFlag
  rfl

/-- Membership criterion for the `m`-th subspace of `splitSumCompleteFlag K e f`. -/
theorem mem_splitSumCompleteFlag_subspace_iff {m : Fin (e + f + 1)}
    {z : (Fin e → K) × (Fin f → K)} :
    z ∈ (splitSumCompleteFlag K e f).subspace m ↔
      ∀ k : Fin (e + f), m ≤ k.castSucc → (splitSumLinearEquiv e f).symm z k = 0 := by
  rw [splitSumCompleteFlag_subspace, Module.Basis.mem_flag_iff_repr_eq_zero]
  simp

/-- `(A, B)` stabilizes `(stdCompleteFlag K e, stdCompleteFlag K f, splitSumCompleteFlag K e f)` if
and only if `A` and `B` individually stabilize the standard factor flags. -/
theorem mem_flagTripleEndStabilizer_splitSum_iff
    {AB : Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K} :
    AB ∈ flagTripleEndStabilizer K (stdCompleteFlag K e) (stdCompleteFlag K f)
        (splitSumCompleteFlag K e f) ↔
      AB.1 ∈ flagEndStabilizer K (stdCompleteFlag K e) ∧
        AB.2 ∈ flagEndStabilizer K (stdCompleteFlag K f) := by
  rw [mem_flagTripleEndStabilizer_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hA, hB⟩ ↦ ⟨hA, hB, fun m z hz ↦ ?_⟩⟩
  have hA' := mem_flagEndStabilizer_stdCompleteFlag_iff.mp hA
  have hB' := mem_flagEndStabilizer_stdCompleteFlag_iff.mp hB
  have hz' := mem_splitSumCompleteFlag_subspace_iff.mp hz
  refine mem_splitSumCompleteFlag_subspace_iff.mpr fun k hmk ↦ ?_
  have hmk_val : m.1 ≤ k.1 := Fin.le_def.mp hmk
  rw [splitSumLinearEquiv_symm_apply]
  split_ifs with hk
  · refine mulVec_eq_zero_of_isUpperTriangular hA' (by dsimp; omega) fun c hc ↦ ?_
    have hc0 := hz' ⟨c.1, by omega⟩ (by rw [Fin.le_def, Fin.val_castSucc]; dsimp; omega)
    simpa [splitSumLinearEquiv_symm_apply, c.2] using hc0
  · refine mulVec_eq_zero_of_isUpperTriangular hB' (bound := m.1 - e) (by dsimp; omega)
      fun c hc ↦ ?_
    have hc0 := hz' ⟨e + c.1, by omega⟩ (by rw [Fin.le_def, Fin.val_castSucc]; dsimp; omega)
    have hne : ¬ e + c.1 < e := by omega
    have hidx : (⟨e + c.1 - e, by omega⟩ : Fin f) = c := Fin.ext (by simp)
    simpa [splitSumLinearEquiv_symm_apply, hne, hidx] using hc0

variable (K) in
/-- Explicit `K`-linear equivalence identifying the endomorphism stabilizer of the split block-sum
flag triple with the product of the two standard flag stabilizers. -/
def flagTripleEndStabilizerSplitSumLinearEquiv (e f : ℕ) :
    flagTripleEndStabilizer K (stdCompleteFlag K e) (stdCompleteFlag K f)
        (splitSumCompleteFlag K e f) ≃ₗ[K]
      flagEndStabilizer K (stdCompleteFlag K e) × flagEndStabilizer K (stdCompleteFlag K f) where
  toFun u :=
    (⟨u.1.1, (mem_flagTripleEndStabilizer_splitSum_iff.mp u.2).1⟩,
      ⟨u.1.2, (mem_flagTripleEndStabilizer_splitSum_iff.mp u.2).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(v.1.1, v.2.1), mem_flagTripleEndStabilizer_splitSum_iff.mpr ⟨v.1.2, v.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- First matrix component of `flagTripleEndStabilizerSplitSumLinearEquiv K e f`. -/
@[simp, grind =]
theorem coe_flagTripleEndStabilizerSplitSumLinearEquiv_apply_fst
    (u : flagTripleEndStabilizer K (stdCompleteFlag K e) (stdCompleteFlag K f)
      (splitSumCompleteFlag K e f)) :
    ((flagTripleEndStabilizerSplitSumLinearEquiv K e f u).1 : Matrix (Fin e) (Fin e) K) =
      u.1.1 := by
  unfold flagTripleEndStabilizerSplitSumLinearEquiv
  rfl

/-- Second matrix component of `flagTripleEndStabilizerSplitSumLinearEquiv K e f`. -/
@[simp, grind =]
theorem coe_flagTripleEndStabilizerSplitSumLinearEquiv_apply_snd
    (u : flagTripleEndStabilizer K (stdCompleteFlag K e) (stdCompleteFlag K f)
      (splitSumCompleteFlag K e f)) :
    ((flagTripleEndStabilizerSplitSumLinearEquiv K e f u).2 : Matrix (Fin f) (Fin f) K) =
      u.1.2 := by
  unfold flagTripleEndStabilizerSplitSumLinearEquiv
  rfl

/-- Underlying matrix-pair formula for `(flagTripleEndStabilizerSplitSumLinearEquiv K e f).symm`. -/
@[simp, grind =]
theorem coe_flagTripleEndStabilizerSplitSumLinearEquiv_symm_apply
    (v : flagEndStabilizer K (stdCompleteFlag K e) × flagEndStabilizer K (stdCompleteFlag K f)) :
    ((flagTripleEndStabilizerSplitSumLinearEquiv K e f).symm v :
      Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) = (v.1.1, v.2.1) := by
  unfold flagTripleEndStabilizerSplitSumLinearEquiv
  rfl

variable (K) in
/-- For arbitrary `e, f : ℕ` over any field `K`, the endomorphism stabilizer of the split
block-sum flag triple has `K`-dimension `(e + 1).choose 2 + (f + 1).choose 2`. -/
theorem finrank_flagTripleEndStabilizer_splitSum (e f : ℕ) :
    Module.finrank K
      (flagTripleEndStabilizer K (stdCompleteFlag K e) (stdCompleteFlag K f)
        (splitSumCompleteFlag K e f)) =
      (e + 1).choose 2 + (f + 1).choose 2 := by
  rw [(flagTripleEndStabilizerSplitSumLinearEquiv K e f).finrank_eq, Module.finrank_prod,
    finrank_flagEndStabilizer_stdCompleteFlag, finrank_flagEndStabilizer_stdCompleteFlag]

end SplitSumFlag

section GenericSumFlag

variable {K : Type*} [Field K] {e f : ℕ}

/-- The `k`-th generic transverse sum basis vector in `(Fin e → K) × (Fin f → K)`
(`1 ≤ e`, `1 ≤ f`). -/
def genericSumVecPos (he : 1 ≤ e) (hf : 1 ≤ f) (k : Fin (e + f)) :
    (Fin e → K) × (Fin f → K) :=
  if hk1 : k.1 < e then (Pi.single ⟨e - 1 - k.1, by omega⟩ 1, Pi.single ⟨f - 1, by omega⟩ 1)
  else if hk2 : k.1 < e + f - 1 then
    (Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨f - 2 - (k.1 - e), by omega⟩ 1)
  else (0, Pi.single ⟨f - 1, by omega⟩ 1)

/-- Explicit inverse coordinate map `((Fin e → K) × (Fin f → K)) →ₗ[K] (Fin (e + f) → K)`
for `1 ≤ e` and `1 ≤ f`. -/
def genericSumInvMapPos (he : 1 ≤ e) (hf : 1 ≤ f) :
    ((Fin e → K) × (Fin f → K)) →ₗ[K] (Fin (e + f) → K) where
  toFun z k :=
    if hk1 : k.1 < e - 1 then z.1 ⟨e - 1 - k.1, by omega⟩
    else if hk2 : k.1 = e - 1 then z.1 ⟨0, by omega⟩ - ∑ j : Fin (f - 1), z.2 ⟨j.1, by omega⟩
    else if hk3 : k.1 < e + f - 1 then z.2 ⟨e + f - 2 - k.1, by omega⟩
    else z.2 ⟨f - 1, by omega⟩ - ∑ i : Fin e, z.1 i + ∑ j : Fin (f - 1), z.2 ⟨j.1, by omega⟩
  map_add' z₁ z₂ := by
    ext k
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> simp [Finset.sum_add_distrib] <;> abel
  map_smul' r z := by
    ext k
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [Finset.mul_sum, mul_sub, mul_add]

private theorem genericSumInvMapPos_eval_lt_pred (he : 1 ≤ e) (hf : 1 ≤ f)
    (z : (Fin e → K) × (Fin f → K)) {k : Fin (e + f)} (hk : k.1 < e - 1) :
    genericSumInvMapPos he hf z k = z.1 ⟨e - 1 - k.1, by omega⟩ := by
  dsimp only [genericSumInvMapPos, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs; rfl

private theorem genericSumInvMapPos_eval_pred (he : 1 ≤ e) (hf : 1 ≤ f)
    (z : (Fin e → K) × (Fin f → K)) :
    genericSumInvMapPos he hf z ⟨e - 1, by omega⟩ =
      z.1 ⟨0, by omega⟩ - ∑ j : Fin (f - 1), z.2 ⟨j.1, by omega⟩ := by
  dsimp only [genericSumInvMapPos, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> first | omega | rfl

private theorem genericSumInvMapPos_eval_mid (he : 1 ≤ e) (hf : 1 ≤ f)
    (z : (Fin e → K) × (Fin f → K)) {j : Fin f} (hj : j.1 < f - 1) :
    genericSumInvMapPos he hf z ⟨e + f - 2 - j.1, by omega⟩ = z.2 j := by
  dsimp only [genericSumInvMapPos, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> try omega
  exact congrArg z.2 (Fin.ext (by dsimp; omega))

private theorem genericSumInvMapPos_eval_last (he : 1 ≤ e) (hf : 1 ≤ f)
    (z : (Fin e → K) × (Fin f → K)) :
    genericSumInvMapPos he hf z ⟨e + f - 1, by omega⟩ =
      z.2 ⟨f - 1, by omega⟩ - ∑ i : Fin e, z.1 i + ∑ j : Fin (f - 1), z.2 ⟨j.1, by omega⟩ := by
  dsimp only [genericSumInvMapPos, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> first | omega | rfl

private theorem sum_pi_single_one {m : ℕ} (i : Fin m) :
    ∑ a : Fin m, (Pi.single i (1 : K) : Fin m → K) a = 1 := by
  rw [Fintype.sum_eq_single i]
  · simp
  · intro a ha
    exact Pi.single_eq_of_ne ha 1

private theorem sum_init_pi_single_last_eq_zero (hf : 1 ≤ f) :
    ∑ j : Fin (f - 1), (Pi.single ⟨f - 1, by omega⟩ (1 : K) : Fin f → K) ⟨j.1, by omega⟩ = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ Pi.single_eq_of_ne ?_ 1
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

private theorem genericSumInvMapPos_apply_vec (he : 1 ≤ e) (hf : 1 ≤ f) (m k : Fin (e + f)) :
    genericSumInvMapPos (K := K) he hf (genericSumVecPos he hf m) k =
      (Pi.single m (1 : K) : Fin (e + f) → K) k := by
  dsimp only [genericSumVecPos]
  split_ifs with hm1 hm2 <;> dsimp only [genericSumInvMapPos, LinearMap.coe_mk, AddHom.coe_mk]
  · rw [sum_pi_single_one, sum_init_pi_single_last_eq_zero hf]
    split_ifs with hk hk1 hk2
    · simp [Pi.single_apply, Fin.ext_iff, show e - 1 - k.1 = e - 1 - m.1 ↔ k.1 = m.1 by omega]
    · simp [Pi.single_apply, Fin.ext_iff, show (0 : ℕ) = e - 1 - m.1 ↔ k.1 = m.1 by omega]
    · simp [Fin.ext_iff, show e + f - 2 - k.1 ≠ f - 1 by omega, show k.1 ≠ m.1 by omega]
    · simp [Fin.ext_iff, show k.1 ≠ m.1 by omega]
  · have hsum2 : ∑ j : Fin (f - 1),
        (Pi.single ⟨f - 2 - (m.1 - e), by omega⟩ (1 : K) : Fin f → K) ⟨j.1, by omega⟩ = 1 := by
      rw [Fintype.sum_eq_single ⟨f - 2 - (m.1 - e), by omega⟩]
      · simp
      · intro j hj
        refine Pi.single_eq_of_ne ?_ 1
        intro h
        apply hj
        exact Fin.ext (congrArg (Fin.val : Fin f → ℕ) h)
    rw [sum_pi_single_one, hsum2]
    split_ifs with hk hk1 hk2
    · simp [Fin.ext_iff, show e - 1 - k.1 ≠ 0 by omega, show k.1 ≠ m.1 by omega]
    · simp [Fin.ext_iff, show k.1 ≠ m.1 by omega]
    · have hiff : e + f - 2 - k.1 = f - 2 - (m.1 - e) ↔ k.1 = m.1 := by omega
      simp [Pi.single_apply, Fin.ext_iff, hiff]
    · have h1 : (Pi.single ⟨f - 2 - (m.1 - e), by omega⟩ (1 : K) : Fin f → K)
          ⟨f - 1, by omega⟩ = 0 := by
        refine Pi.single_eq_of_ne ?_ 1
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      have h2 : k.1 ≠ m.1 := by omega
      simp [h1, Fin.ext_iff, h2]
  · rw [sum_init_pi_single_last_eq_zero hf]
    split_ifs with hk hk1 hk2
    · simp [Fin.ext_iff, show k.1 ≠ m.1 by omega]
    · simp [Fin.ext_iff, show k.1 ≠ m.1 by omega]
    · simp [Fin.ext_iff, show e + f - 2 - k.1 ≠ f - 1 by omega, show k.1 ≠ m.1 by omega]
    · simp [show k = m from Fin.ext (by omega)]

private theorem genericSumVecPos_lt_e (he : 1 ≤ e) (hf : 1 ≤ f) (i : Fin e) :
    genericSumVecPos (K := K) he hf ⟨e - 1 - i.1, by omega⟩ =
      (Pi.single i 1, Pi.single ⟨f - 1, by omega⟩ 1) := by
  dsimp only [genericSumVecPos]
  split_ifs
  · congr 2
    exact Fin.ext (by dsimp; omega)
  · omega
  · omega

private theorem genericSumVecPos_mid (he : 1 ≤ e) (hf : 1 ≤ f) {j : Fin f} (hj : j.1 < f - 1) :
    genericSumVecPos (K := K) he hf ⟨e + f - 2 - j.1, by omega⟩ =
      (Pi.single ⟨0, by omega⟩ 1, Pi.single j 1) := by
  dsimp only [genericSumVecPos]
  split_ifs
  · omega
  · congr 2
    exact Fin.ext (by dsimp; omega)
  · omega

private theorem genericSumVecPos_last (he : 1 ≤ e) (hf : 1 ≤ f) :
    genericSumVecPos (K := K) he hf ⟨e + f - 1, by omega⟩ =
      (0, Pi.single ⟨f - 1, by omega⟩ 1) := by
  dsimp only [genericSumVecPos]
  split_ifs <;> first | omega | rfl

private theorem genericSumLinearMapPos_fst (he : 1 ≤ e) (hf : 1 ≤ f) (i : Fin e) :
    (Pi.single i (1 : K), (0 : Fin f → K)) =
      genericSumVecPos he hf ⟨e - 1 - i.1, by omega⟩ -
        genericSumVecPos he hf ⟨e + f - 1, by omega⟩ := by
  rw [genericSumVecPos_lt_e he hf i, genericSumVecPos_last he hf]
  ext a <;> simp

private theorem genericSumLinearMapPos_snd (he : 1 ≤ e) (hf : 1 ≤ f) (j : Fin f) :
    ((0 : Fin e → K), Pi.single j (1 : K)) =
      if hj : j.1 < f - 1 then
        genericSumVecPos he hf ⟨e + f - 2 - j.1, by omega⟩ -
          genericSumVecPos he hf ⟨e - 1, by omega⟩ +
          genericSumVecPos he hf ⟨e + f - 1, by omega⟩
      else genericSumVecPos he hf ⟨e + f - 1, by omega⟩ := by
  split_ifs with hj
  · have h2 := genericSumVecPos_lt_e (K := K) he hf ⟨0, by omega⟩
    dsimp only [Nat.sub_zero] at h2
    rw [genericSumVecPos_mid he hf hj, h2, genericSumVecPos_last he hf]
    ext a <;> simp
  · rw [genericSumVecPos_last he hf]
    congr 2
    exact Fin.ext (by dsimp; omega)

/-- Right-inverse identity showing `genericSumInvMapPos he hf` is a section of
`Fintype.linearCombination K (genericSumVecPos he hf)` for `1 ≤ e` and `1 ≤ f`. -/
theorem genericSumLinearMapPos_right_inv (he : 1 ≤ e) (hf : 1 ≤ f)
    (z : (Fin e → K) × (Fin f → K)) :
    Fintype.linearCombination K (genericSumVecPos (K := K) he hf)
      (genericSumInvMapPos he hf z) = z := by
  rcases z with ⟨u, v⟩
  let L := Fintype.linearCombination K (genericSumVecPos (K := K) he hf)
  have hvec : ∀ m, L (genericSumInvMapPos he hf (genericSumVecPos he hf m)) =
      genericSumVecPos he hf m := fun m ↦ by
    rw [funext (genericSumInvMapPos_apply_vec he hf m)]
    simp [L]
  have hu : u = ∑ i : Fin e, u i • Pi.single i 1 := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : Fin f, v j • Pi.single j 1 := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  have hz : (u, v) = ∑ i : Fin e, u i • (Pi.single i (1 : K), (0 : Fin f → K)) +
      ∑ j : Fin f, v j • ((0 : Fin e → K), Pi.single j (1 : K)) := by
    ext a
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
      exact congr_fun hu a
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add]
      exact congr_fun hv a
  change L (genericSumInvMapPos he hf (u, v)) = (u, v)
  rw [hz, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, genericSumLinearMapPos_fst he hf i, map_sub, map_sub, hvec, hvec]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, genericSumLinearMapPos_snd he hf j]
    split_ifs <;> simp [map_add, map_sub, hvec]

/-- Explicit `K`-linear equivalence `(Fin (e + f) → K) ≃ₗ[K] ((Fin e → K) × (Fin f → K))` for
`1 ≤ e` and `1 ≤ f`. -/
def genericSumLinearEquivPos (he : 1 ≤ e) (hf : 1 ≤ f) :
    (Fin (e + f) → K) ≃ₗ[K] ((Fin e → K) × (Fin f → K)) where
  toLinearMap := Fintype.linearCombination K (genericSumVecPos (K := K) he hf)
  invFun := genericSumInvMapPos he hf
  left_inv c := by
    change ((genericSumInvMapPos he hf).comp
      (Fintype.linearCombination K (genericSumVecPos (K := K) he hf))) c = c
    have hcomp : (genericSumInvMapPos (K := K) he hf).comp
        (Fintype.linearCombination K (genericSumVecPos (K := K) he hf)) = LinearMap.id := by
      ext m k
      simp [genericSumInvMapPos_apply_vec]
    rw [hcomp]
    rfl
  right_inv := genericSumLinearMapPos_right_inv he hf

/-- Characteristic-free `K`-linear equivalence `(Fin (e + f) → K) ≃ₗ[K] ((Fin e → K) × (Fin f → K))`
realizing the generic staircase basis when `1 ≤ e, 1 ≤ f` and `splitSumLinearEquiv` otherwise. -/
def genericSumLinearEquiv (e f : ℕ) : (Fin (e + f) → K) ≃ₗ[K] ((Fin e → K) × (Fin f → K)) :=
  if h : 1 ≤ e ∧ 1 ≤ f then genericSumLinearEquivPos h.1 h.2 else splitSumLinearEquiv e f

/-- When `1 ≤ e` and `1 ≤ f`, `genericSumLinearEquiv` equals `genericSumLinearEquivPos`. -/
theorem genericSumLinearEquiv_of_pos (he : 1 ≤ e) (hf : 1 ≤ f) :
    genericSumLinearEquiv (K := K) e f = genericSumLinearEquivPos he hf := by
  simp [genericSumLinearEquiv, he, hf]

/-- Outside the nondegenerate regime `1 ≤ e ∧ 1 ≤ f`, `genericSumLinearEquiv` reduces to
`splitSumLinearEquiv`. -/
theorem genericSumLinearEquiv_of_not_pos (h : ¬ (1 ≤ e ∧ 1 ≤ f)) :
    genericSumLinearEquiv (K := K) e f = splitSumLinearEquiv e f := by
  simp [genericSumLinearEquiv, h]

variable (K) in
/-- Characteristic-free ordered **generic transverse sum basis** of `(Fin e → K) × (Fin f → K)`,
matching the staircase basis when `1 ≤ e, 1 ≤ f` and `splitSumBasis` otherwise. -/
noncomputable def genericSumBasis (e f : ℕ) :
    Basis (Fin (e + f)) K ((Fin e → K) × (Fin f → K)) :=
  (Pi.basisFun K (Fin (e + f))).map (genericSumLinearEquiv e f)

/-- Coordinates of a vector `z : (Fin e → K) × (Fin f → K)` in `genericSumBasis K e f` are given by
`(genericSumLinearEquiv e f).symm`. -/
@[simp, grind =]
theorem genericSumBasis_repr_apply (z : (Fin e → K) × (Fin f → K)) (k : Fin (e + f)) :
    (genericSumBasis K e f).repr z k = (genericSumLinearEquiv e f).symm z k := by
  simp [genericSumBasis]

/-- Explicit staircase formula for `genericSumBasis K e f k` (`1 ≤ e`, `1 ≤ f`). -/
theorem genericSumBasis_apply_of_pos (he : 1 ≤ e) (hf : 1 ≤ f) (k : Fin (e + f)) :
    genericSumBasis K e f k =
      if hk1 : k.1 < e then (Pi.single ⟨e - 1 - k.1, by omega⟩ 1, Pi.single ⟨f - 1, by omega⟩ 1)
      else if hk2 : k.1 < e + f - 1 then
        (Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨f - 2 - (k.1 - e), by omega⟩ 1)
      else (0, Pi.single ⟨f - 1, by omega⟩ 1) := by
  have hpos : 1 ≤ e ∧ 1 ≤ f := ⟨he, hf⟩
  simp only [genericSumBasis, Basis.map_apply, Pi.basisFun_apply, genericSumLinearEquiv,
    dite_eq_left_of_eq_true (eq_true hpos)]
  change Fintype.linearCombination K (genericSumVecPos (K := K) he hf) (Pi.single k 1) =
    genericSumVecPos he hf k
  simp [genericSumVecPos]

/-- Explicit inverse formula for `(genericSumBasis K e f).repr z k` (`1 ≤ e`, `1 ≤ f`). -/
theorem genericSumBasis_repr_of_pos (he : 1 ≤ e) (hf : 1 ≤ f)
    (z : (Fin e → K) × (Fin f → K)) (k : Fin (e + f)) :
    (genericSumBasis K e f).repr z k =
      if hk1 : k.1 < e - 1 then z.1 ⟨e - 1 - k.1, by omega⟩
      else if hk2 : k.1 = e - 1 then z.1 ⟨0, by omega⟩ - ∑ j : Fin (f - 1), z.2 ⟨j.1, by omega⟩
      else if k.1 < e + f - 1 then z.2 ⟨e + f - 2 - k.1, by omega⟩
      else z.2 ⟨f - 1, by omega⟩ - ∑ i : Fin e, z.1 i + ∑ j : Fin (f - 1), z.2 ⟨j.1, by omega⟩ := by
  rw [genericSumBasis_repr_apply, genericSumLinearEquiv_of_pos he hf]
  rfl

/-- Outside the nondegenerate regime `1 ≤ e ∧ 1 ≤ f`, `genericSumBasis K e f` agrees pointwise
with `splitSumBasis K e f`. -/
theorem genericSumBasis_of_not_pos (h : ¬ (1 ≤ e ∧ 1 ≤ f)) (k : Fin (e + f)) :
    genericSumBasis K e f k = splitSumBasis K e f k := by
  apply (splitSumBasis K e f).repr.injective
  ext m
  rw [Basis.repr_self, genericSumBasis, Basis.map_apply, Pi.basisFun_apply,
    genericSumLinearEquiv_of_not_pos h, splitSumBasis_repr_apply,
    LinearEquiv.symm_apply_apply]
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

variable (K) in
/-- The **generic transverse sum complete flag** in `(Fin e → K) × (Fin f → K)`. -/
noncomputable def genericSumCompleteFlag (e f : ℕ) :
    CompleteFlag K (e + f) ((Fin e → K) × (Fin f → K)) :=
  CompleteFlag.ofBasis (genericSumBasis K e f)

/-- The `m`-th subspace of `genericSumCompleteFlag K e f` equals
`(genericSumBasis K e f).flag m`. -/
@[simp, grind =]
theorem genericSumCompleteFlag_subspace (m : Fin (e + f + 1)) :
    (genericSumCompleteFlag K e f).subspace m = (genericSumBasis K e f).flag m := by
  unfold genericSumCompleteFlag
  rfl

/-- Membership criterion for the `m`-th subspace of `genericSumCompleteFlag K e f`. -/
theorem mem_genericSumCompleteFlag_subspace_iff {m : Fin (e + f + 1)}
    {z : (Fin e → K) × (Fin f → K)} :
    z ∈ (genericSumCompleteFlag K e f).subspace m ↔
      ∀ k : Fin (e + f), m ≤ k.castSucc → (genericSumLinearEquiv e f).symm z k = 0 := by
  rw [genericSumCompleteFlag_subspace, Module.Basis.mem_flag_iff_repr_eq_zero]
  simp

/-- Outside the nondegenerate regime `1 ≤ e ∧ 1 ≤ f`, `genericSumCompleteFlag K e f` equals
`splitSumCompleteFlag K e f`. -/
theorem genericSumCompleteFlag_of_not_pos (h : ¬ (1 ≤ e ∧ 1 ≤ f)) :
    genericSumCompleteFlag K e f = splitSumCompleteFlag K e f := by
  ext m z
  rw [mem_genericSumCompleteFlag_subspace_iff, mem_splitSumCompleteFlag_subspace_iff,
    genericSumLinearEquiv_of_not_pos h]

private theorem genericSum_offdiag_left (he : 1 ≤ e) (hf : 1 ≤ f)
    {A : Matrix (Fin e) (Fin e) K} {B : Matrix (Fin f) (Fin f) K}
    (hA : ∀ i j : Fin e, j < i → A i j = 0)
    (hH : ∀ m k : Fin (e + f), m.succ ≤ k.castSucc →
      genericSumInvMapPos he hf
        (A.mulVec (genericSumVecPos he hf m).1, B.mulVec (genericSumVecPos he hf m).2) k = 0) :
    (∀ j : Fin f, j.1 < f - 1 → B j ⟨f - 1, by omega⟩ = 0) ∧
      (∀ i p : Fin e, i ≠ p → A i p = 0) ∧
      (∀ p : Fin e, A p p = B ⟨f - 1, by omega⟩ ⟨f - 1, by omega⟩) := by
  let fmax : Fin f := ⟨f - 1, by omega⟩
  -- Step 1: vanish the strictly upper entries in the last column of `B`.
  have hB_last : ∀ j : Fin f, j.1 < f - 1 → B j fmax = 0 := fun j hj ↦ by
    let p : Fin e := ⟨e - 1, by omega⟩
    have h0 := hH ⟨e - 1 - p.1, by omega⟩ ⟨e + f - 2 - j.1, by omega⟩
      (by rw [Fin.succ_le_castSucc_iff, Fin.lt_def]; dsimp [p]; omega)
    rw [genericSumVecPos_lt_e he hf p, genericSumInvMapPos_eval_mid he hf _ hj] at h0
    simpa [fmax, Matrix.mulVec_single_one] using h0
  have hB_sum : ∑ j : Fin (f - 1), (B.mulVec (Pi.single fmax 1)) ⟨j.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.mulVec_single_one]
      exact hB_last ⟨j.1, by omega⟩ j.2
  -- Step 2: show `A` is diagonal by checking coordinates `< e` of `(A ⊕ B) w_{e-1-p}`.
  have hA_off : ∀ i p : Fin e, i ≠ p → A i p = 0 := fun i p hip ↦ by
    rcases lt_trichotomy i p with hlt | rfl | hgt
    · by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
        have h0 := hH ⟨e - 1 - p.1, by omega⟩ ⟨e - 1, by omega⟩
          (by rw [Fin.succ_le_castSucc_iff, Fin.lt_def]; dsimp; omega)
        rw [genericSumVecPos_lt_e he hf p, genericSumInvMapPos_eval_pred he hf] at h0
        rwa [hB_sum, sub_zero, Matrix.mulVec_single_one] at h0
      · have hk : e - 1 - i.1 < e - 1 := by omega
        have h0 := hH ⟨e - 1 - p.1, by omega⟩ ⟨e - 1 - i.1, by omega⟩
          (by rw [Fin.succ_le_castSucc_iff, Fin.lt_def]; dsimp; omega)
        rw [genericSumVecPos_lt_e he hf p, genericSumInvMapPos_eval_lt_pred he hf _ hk] at h0
        rwa [show (⟨e - 1 - (e - 1 - i.1), _⟩ : Fin e) = i from Fin.ext (by dsimp; omega),
          Matrix.mulVec_single_one] at h0
    · exact (hip rfl).elim
    · exact hA i p hgt
  -- Step 3: equate every diagonal entry `A p p` to `B fmax fmax` via index `e + f - 1`.
  refine ⟨hB_last, hA_off, fun p ↦ ?_⟩
  have h0 := hH ⟨e - 1 - p.1, by omega⟩ ⟨e + f - 1, by omega⟩
    (by rw [Fin.succ_le_castSucc_iff, Fin.lt_def]; dsimp; omega)
  rw [genericSumVecPos_lt_e he hf p, genericSumInvMapPos_eval_last he hf, hB_sum, add_zero] at h0
  have hAsum : ∑ i : Fin e, (A.mulVec (Pi.single p 1)) i = A p p := by
    rw [Fintype.sum_eq_single p]
    · simp
    · intro i hi
      rw [Matrix.mulVec_single_one]
      exact hA_off i p hi
  dsimp only at h0
  rw [hAsum, Matrix.mulVec_single_one] at h0
  exact (sub_eq_zero.mp h0).symm

private theorem scalar_of_genericSum_inv (he : 1 ≤ e) (hf : 1 ≤ f)
    {A : Matrix (Fin e) (Fin e) K} {B : Matrix (Fin f) (Fin f) K}
    (hA : ∀ i j : Fin e, j < i → A i j = 0)
    (hB : ∀ i j : Fin f, j < i → B i j = 0)
    (hH : ∀ m k : Fin (e + f), m.succ ≤ k.castSucc →
      genericSumInvMapPos he hf
        (A.mulVec (genericSumVecPos he hf m).1, B.mulVec (genericSumVecPos he hf m).2) k = 0) :
    A = B ⟨f - 1, by omega⟩ ⟨f - 1, by omega⟩ • 1 ∧
      B = B ⟨f - 1, by omega⟩ ⟨f - 1, by omega⟩ • 1 := by
  -- Step 1: extract `A = c I_e` and vanishing off-diagonal entries in the last column of `B`.
  obtain ⟨hB_last, hA_off, hA_diag⟩ := genericSum_offdiag_left he hf hA hH
  let fmax : Fin f := ⟨f - 1, by omega⟩
  let zero_e : Fin e := ⟨0, by omega⟩
  -- Step 2: show `B` is diagonal using `(A ⊕ B) w_{e + f - 2 - q}` at indices `e + f - 2 - i`.
  have hB_off : ∀ i q : Fin f, i ≠ q → B i q = 0 := fun i q hiq ↦ by
    rcases lt_trichotomy i q with hlt | rfl | hgt
    · by_cases hq : q.1 < f - 1
      · have hi_lt : i.1 < f - 1 := lt_trans hlt hq
        have h0 := hH ⟨e + f - 2 - q.1, by omega⟩ ⟨e + f - 2 - i.1, by omega⟩
          (by rw [Fin.succ_le_castSucc_iff, Fin.lt_def]; dsimp; have : i.1 < q.1 := hlt; omega)
        rw [genericSumVecPos_mid he hf hq, genericSumInvMapPos_eval_mid he hf _ hi_lt] at h0
        simpa [Matrix.mulVec_single_one] using h0
      · have hqeq : q = fmax := Fin.ext (by dsimp [fmax]; omega)
        exact hqeq ▸ hB_last i (by omega)
    · exact (hiq rfl).elim
    · exact hB i q hgt
  -- Step 3: equate every diagonal entry `B q q` to `B fmax fmax` via index `e + f - 1`.
  have hB_diag : ∀ q : Fin f, B q q = B fmax fmax := fun q ↦ by
    by_cases hq : q.1 < f - 1
    · have h0 := hH ⟨e + f - 2 - q.1, by omega⟩ ⟨e + f - 1, by omega⟩
        (by rw [Fin.succ_le_castSucc_iff, Fin.lt_def]; dsimp; omega)
      rw [genericSumVecPos_mid he hf hq, genericSumInvMapPos_eval_last he hf] at h0
      have hAsum0 : ∑ i : Fin e, (A.mulVec (Pi.single zero_e 1)) i = B fmax fmax := by
        rw [Fintype.sum_eq_single zero_e]
        · rw [Matrix.mulVec_single_one]
          exact hA_diag zero_e
        · intro i hi
          rw [Matrix.mulVec_single_one]
          exact hA_off i zero_e hi
      have hBsumq : ∑ j : Fin (f - 1), (B.mulVec (Pi.single q 1)) ⟨j.1, by omega⟩ = B q q := by
        rw [Fintype.sum_eq_single ⟨q.1, hq⟩]
        · have hidx : (⟨(⟨q.1, hq⟩ : Fin (f - 1)).1, by omega⟩ : Fin f) = q := Fin.ext rfl
          rw [hidx, Matrix.mulVec_single_one]
          rfl
        · intro j hj
          rw [Matrix.mulVec_single_one]
          refine hB_off ⟨j.1, by omega⟩ q ?_
          intro h
          apply hj
          exact Fin.ext (congrArg (Fin.val : Fin f → ℕ) h)
      have hBfmaxq : (B.mulVec (Pi.single q 1)) fmax = 0 := by
        rw [Matrix.mulVec_single_one]
        exact hB_off fmax q (by intro h; have := congrArg Fin.val h; dsimp [fmax] at this; omega)
      dsimp only at h0
      rw [hBfmaxq, hAsum0, hBsumq, zero_sub, neg_add_eq_zero] at h0
      exact h0.symm
    · have hqeq : q = fmax := Fin.ext (by dsimp [fmax]; omega)
      rw [hqeq]
  refine ⟨Matrix.ext fun i p ↦ ?_, Matrix.ext fun i q ↦ ?_⟩
  · by_cases hip : i = p
    · subst hip
      simp [hA_diag i]
    · simp [hA_off i p hip, Matrix.one_apply_ne hip]
  · by_cases hiq : i = q
    · subst hiq
      simp [hB_diag i, fmax]
    · simp [hB_off i q hiq, Matrix.one_apply_ne hiq]

/-- **Main Endomorphism Stabilizer Rigidity Theorem**: for `1 ≤ e` and `1 ≤ f`, the endomorphism
stabilizer of the generic direct-sum flag triple consists solely of equal scalar multiples
`(c • 1, c • 1)`. -/
theorem mem_flagTripleEndStabilizer_genericSum_iff (he : 1 ≤ e) (hf : 1 ≤ f)
    {AB : Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K} :
    AB ∈ flagTripleEndStabilizer K (stdCompleteFlag K e) (stdCompleteFlag K f)
        (genericSumCompleteFlag K e f) ↔
      ∃ c : K, AB.1 = c • 1 ∧ AB.2 = c • 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hA, hB⟩ ↦ ?_⟩
  · rw [mem_flagTripleEndStabilizer_iff] at h
    have hA := mem_flagEndStabilizer_stdCompleteFlag_iff.mp h.1
    have hB := mem_flagEndStabilizer_stdCompleteFlag_iff.mp h.2.1
    have hpos : 1 ≤ e ∧ 1 ≤ f := ⟨he, hf⟩
    have hH : ∀ m k : Fin (e + f), m.succ ≤ k.castSucc →
        genericSumInvMapPos he hf
          (AB.1.mulVec (genericSumVecPos he hf m).1,
            AB.2.mulVec (genericSumVecPos he hf m).2) k = 0 := fun m k hmk ↦ by
      have hm_mem : genericSumBasis K e f m ∈
          (genericSumCompleteFlag K e f).subspace m.succ := by
        rw [genericSumCompleteFlag_subspace, Module.Basis.mem_flag_iff_repr_eq_zero]
        intro j hj
        rw [Basis.repr_self]
        exact Finsupp.single_eq_of_ne (Fin.succ_le_castSucc_iff.mp hj).ne'
      have himg := h.2.2 m.succ (genericSumBasis K e f m) hm_mem
      rw [genericSumCompleteFlag_subspace, Module.Basis.mem_flag_iff_repr_eq_zero] at himg
      have hk0 := himg k hmk
      rwa [genericSumBasis_apply_of_pos he hf m, genericSumBasis_repr_apply,
        genericSumLinearEquiv, dite_eq_left_of_eq_true (eq_true hpos)] at hk0
    exact ⟨AB.2 ⟨f - 1, by omega⟩ ⟨f - 1, by omega⟩, scalar_of_genericSum_inv he hf hA hB hH⟩
  · have heq : AB = algebraMap K (Matrix (Fin e) (Fin e) K × Matrix (Fin f) (Fin f) K) c := by
      ext <;> simp [hA, hB, Algebra.algebraMap_eq_smul_one]
    exact heq ▸ algebraMap_mem_flagTripleEndStabilizer _ _ _ c

variable (K) in
/-- When `1 ≤ e` and `1 ≤ f`, the endomorphism stabilizer subalgebra of the generic direct-sum flag
triple has vector-space dimension `1` over `K`. -/
theorem finrank_flagTripleEndStabilizer (he : 1 ≤ e) (hf : 1 ≤ f) :
    Module.finrank K (flagTripleEndStabilizer K (stdCompleteFlag K e) (stdCompleteFlag K f)
      (genericSumCompleteFlag K e f)) = 1 := by
  let S := flagTripleEndStabilizer K (stdCompleteFlag K e) (stdCompleteFlag K f)
    (genericSumCompleteFlag K e f)
  refine (LinearEquiv.ofBijective (Algebra.linearMap K S)
    ⟨fun c₁ c₂ hc ↦ by
        simpa [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using
          congrArg (fun x : S ↦ x.1.1 ⟨0, by omega⟩ ⟨0, by omega⟩) hc,
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨c, hA, hB⟩ := (mem_flagTripleEndStabilizer_genericSum_iff he hf).mp hx
        refine ⟨c, Subtype.ext ?_⟩
        ext <;> simp [hA, hB, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]⟩
    |>.finrank_eq.symm.trans (Module.finrank_self K))

/-- **Group-Level Stabilizer Rigidity Theorem**: for `1 ≤ e` and `1 ≤ f`,
`g : GL (Fin e) K × GL (Fin f) K` fixes the generic direct-sum flag triple if and only if
`g.1.1 = (u : K) • 1` and `g.2.1 = (u : K) • 1` for a common unit `u : Kˣ`. -/
theorem stabilizer_genericDirectSumFlagTriple_iff (he : 1 ≤ e) (hf : 1 ≤ f)
    (g : Matrix.GeneralLinearGroup (Fin e) K × Matrix.GeneralLinearGroup (Fin f) K) :
    g • ((stdCompleteFlag K e, stdCompleteFlag K f, genericSumCompleteFlag K e f) :
        DirectSumFlagTriple K e f) =
      (stdCompleteFlag K e, stdCompleteFlag K f, genericSumCompleteFlag K e f) ↔
      ∃ u : Kˣ, g.1.1 = (u : K) • 1 ∧ g.2.1 = (u : K) • 1 := by
  rw [smul_directSumFlagTriple_eq_iff, mem_flagTripleEndStabilizer_genericSum_iff he hf]
  refine ⟨fun ⟨c, hg1, hg2⟩ ↦ ?_, fun ⟨u, hg1, hg2⟩ ↦ ⟨u, hg1, hg2⟩⟩
  refine ⟨Units.mk0 c fun hc0 ↦ ?_, hg1, hg2⟩
  have hinv : g.1.1 * g.1⁻¹.1 = 1 := g.1.val_inv
  have hzero : g.1.1 = 0 := by simpa [hc0] using hg1
  rw [hzero, Matrix.zero_mul] at hinv
  have h01 := congr_fun (congr_fun hinv ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at h01

end GenericSumFlag

section ChevalleyIdentities

/-- Over `ℚ`, the `(1, 1)` split sum flag triple stabilizer has `finrank = 2`. -/
theorem finrank_flagTripleEndStabilizer_splitSum_one_one_rat :
    Module.finrank ℚ (flagTripleEndStabilizer ℚ (stdCompleteFlag ℚ 1) (stdCompleteFlag ℚ 1)
      (splitSumCompleteFlag ℚ 1 1)) = 2 := by
  simpa using finrank_flagTripleEndStabilizer_splitSum ℚ 1 1

/-- At `(e, f) = (1, 1)` over `ℚ`, the generic sum flag triple stabilizer has `finrank = 1`,
separating `genericSumCompleteFlag` from `splitSumCompleteFlag`. -/
theorem finrank_flagTripleEndStabilizer_genericSum_one_one_rat :
    Module.finrank ℚ (flagTripleEndStabilizer ℚ (stdCompleteFlag ℚ 1) (stdCompleteFlag ℚ 1)
      (genericSumCompleteFlag ℚ 1 1)) = 1 :=
  finrank_flagTripleEndStabilizer ℚ le_rfl le_rfl

/-- Non-triviality witness for `DirectSumFlagTriple ℚ 1 1`, separating the generic and split sum
flag triples by their stabilizer dimensions (`1 ≠ 2`). -/
theorem nontrivial_directSumFlagTriple_one_one_rat : Nontrivial (DirectSumFlagTriple ℚ 1 1) := by
  refine ⟨⟨(stdCompleteFlag ℚ 1, stdCompleteFlag ℚ 1, genericSumCompleteFlag ℚ 1 1),
    (stdCompleteFlag ℚ 1, stdCompleteFlag ℚ 1, splitSumCompleteFlag ℚ 1 1), fun h ↦ ?_⟩⟩
  have hflag : genericSumCompleteFlag ℚ 1 1 = splitSumCompleteFlag ℚ 1 1 :=
    congrArg (fun x : DirectSumFlagTriple ℚ 1 1 ↦ x.2.2) h
  have hdim : Module.finrank ℚ (flagTripleEndStabilizer ℚ (stdCompleteFlag ℚ 1)
      (stdCompleteFlag ℚ 1) (genericSumCompleteFlag ℚ 1 1)) =
    Module.finrank ℚ (flagTripleEndStabilizer ℚ (stdCompleteFlag ℚ 1)
      (stdCompleteFlag ℚ 1) (splitSumCompleteFlag ℚ 1 1)) := by
    rw [hflag]
  rw [finrank_flagTripleEndStabilizer_genericSum_one_one_rat,
    finrank_flagTripleEndStabilizer_splitSum_one_one_rat] at hdim
  omega

/-- Exact integer Chevalley dimension identity for direct-sum flag triples:
`e.choose 2 + f.choose 2 + (e + f).choose 2 + 1 = e^2 + f^2 + (e - 1)(f - 1)`. -/
theorem choose_two_sum_flag_triple_dim_int (e f : ℕ) :
    (e.choose 2 : ℤ) + (f.choose 2 : ℤ) + ((e + f).choose 2 : ℤ) + 1 =
      (e : ℤ) ^ 2 + (f : ℤ) ^ 2 + ((e : ℤ) - 1) * ((f : ℤ) - 1) := by
  have hc : ∀ n : ℕ, 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := fun n ↦ by
    have hmul : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hcast : (2 : ℤ) * (n.choose 2 : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast hmul
    rcases n with _ | m
    · simp at hcast ⊢
    · push_cast at hcast ⊢
      linarith
  have h1 := hc e
  have h2 := hc f
  have h3 := hc (e + f)
  push_cast at h3
  linarith

/-- Natural-number Chevalley dimension identity (`1 ≤ e`, `1 ≤ f`):
`e.choose 2 + f.choose 2 + (e + f).choose 2 + 1 - (e ^ 2 + f ^ 2) = (e - 1) * (f - 1)`. -/
theorem choose_two_sum_flag_triple_dim_nat {e f : ℕ} (he : 1 ≤ e) (hf : 1 ≤ f) :
    e.choose 2 + f.choose 2 + (e + f).choose 2 + 1 - (e ^ 2 + f ^ 2) = (e - 1) * (f - 1) := by
  have hint := choose_two_sum_flag_triple_dim_int e f
  have hnonneg : (0 : ℤ) ≤ ((e : ℤ) - 1) * ((f : ℤ) - 1) := mul_nonneg (by omega) (by omega)
  have hle : e ^ 2 + f ^ 2 ≤ e.choose 2 + f.choose 2 + (e + f).choose 2 + 1 := by
    exact_mod_cast (show ((e ^ 2 + f ^ 2 : ℕ) : ℤ) ≤
      ((e.choose 2 + f.choose 2 + (e + f).choose 2 + 1 : ℕ) : ℤ) by push_cast; linarith)
  zify [hle, he, hf]
  linarith

/-- For `1 ≤ e` and `1 ≤ f`, there exists a direct-sum complete flag triple `x` realizing
`e.choose 2 + f.choose 2 + (e + f).choose 2 + finrank K (flagTripleEndStabilizer ...) - (e^2 + f^2)
= (e - 1) * (f - 1)`. -/
theorem exists_directSumFlagTriple_chevalley_bound (K : Type*) [Field K] {e f : ℕ}
    (he : 1 ≤ e) (hf : 1 ≤ f) :
    ∃ x : DirectSumFlagTriple K e f,
      e.choose 2 + f.choose 2 + (e + f).choose 2 +
        Module.finrank K (flagTripleEndStabilizer K x.1 x.2.1 x.2.2) - (e ^ 2 + f ^ 2) =
        (e - 1) * (f - 1) :=
  ⟨(stdCompleteFlag K e, stdCompleteFlag K f, genericSumCompleteFlag K e f),
    (finrank_flagTripleEndStabilizer K he hf).symm ▸ choose_two_sum_flag_triple_dim_nat he hf⟩

end ChevalleyIdentities

-- Sanity checks verifying non-vacuity, non-tautology, and `(1, 1)` stabilizer separation.
example : ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ∈ flagEndStabilizer ℚ (stdCompleteFlag ℚ 2) :=
  exists_mem_flagEndStabilizer_fin_two_rat

example : ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ∉ flagEndStabilizer ℚ (stdCompleteFlag ℚ 2) :=
  exists_not_mem_flagEndStabilizer_fin_two_rat

example :
    Module.finrank ℚ (flagTripleEndStabilizer ℚ (stdCompleteFlag ℚ 1) (stdCompleteFlag ℚ 1)
      (genericSumCompleteFlag ℚ 1 1)) <
    Module.finrank ℚ (flagTripleEndStabilizer ℚ (stdCompleteFlag ℚ 1) (stdCompleteFlag ℚ 1)
      (splitSumCompleteFlag ℚ 1 1)) := by
  rw [finrank_flagTripleEndStabilizer_genericSum_one_one_rat,
    finrank_flagTripleEndStabilizer_splitSum_one_one_rat]
  decide

end PaperLib.AlgebraicGeometry.GIT
