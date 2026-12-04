module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.NumberField.AdeleRing

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shalika's Inductive Mirabolic Fourier Unfolding and Global Whittaker Expansion
This module formalizes J. A. Shalika's global mirabolic Whittaker unfolding expansion for cuspidal
automorphic forms on $\mathrm{GL}_n$ over a global field, together with global Whittaker
injectivity, strict global genericity, closed ground instances, and sharpness counterexamples.
## References
* J. A. Shalika, *The multiplicity one theorem for $GL_n$*, Ann. of Math. (2) **100** (1974),
  171–193, Section 5 and Theorem 5.9.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group $GL(n, K)$ where $K$ is a local
  field*, in *Lie Groups and Their Representations*, Halsted Press, New York, 1975, 95–118.
* D. Bump, *Automorphic Forms and Representations*, Studies in Advanced Mathematics **55**
  (1997), Section 3.5 and Theorem 3.5.5.
-/

@[expose] public section

open Matrix BigOperators NumberField QuotientGroup AddChar
open scoped MatrixGroups

namespace NumberTheory.Automorphic.ShalikaMirabolicSum

section MirabolicMatrices
/-- Top-left `m × m` principal block of an `(m + 1) × (m + 1)` matrix. -/
def topLeftSubmat {R : Type*} {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m)
  (Fin m) R := A.submatrix Fin.castSucc Fin.castSucc
@[scoped simp] theorem topLeftSubmat_apply {R : Type*} {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m
    + 1)) R) (i j : Fin m) : topLeftSubmat A i j = A i.castSucc j.castSucc := rfl
variable {R : Type*} [CommRing R]
/-- Mirabolic predicate on `(m + 1) × (m + 1)` matrices requiring bottom row `(0, …, 0, 1)`. -/
def IsMirabolicSucc {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Prop := (∀ i : Fin m, A
  (Fin.last m) i.castSucc = 0) ∧ A (Fin.last m) (Fin.last m) = 1
/-- Rank-indexed mirabolic predicate on `Fin n` (`2 ≤ n`), with bottom row `(0, …, 0, 1)`. -/
def IsMirabolicRank {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  (∀ j : Fin n, j.val < n - 1 → A lastIdx j = 0) ∧ A lastIdx lastIdx = 1
variable (R) in
theorem isMirabolicSucc_one (m : ℕ) : IsMirabolicSucc (1 : Matrix (Fin (m + 1)) (Fin (m + 1))
  R) := ⟨fun i ↦ Matrix.one_apply_ne (Fin.castSucc_ne_last i).symm, Matrix.one_apply_eq (Fin.last
  m)⟩
variable (R) in
theorem isMirabolicRank_one {n : ℕ} (hn : 2 ≤ n) : IsMirabolicRank hn (1 : Matrix (Fin n) (Fin n)
  R) := ⟨fun _ hj ↦ Matrix.one_apply_ne (Fin.ne_of_val_ne (Nat.ne_of_gt hj)),
  Matrix.one_apply_eq _⟩
theorem isMirabolicSucc_mul {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA :
    IsMirabolicSucc A) (hB : IsMirabolicSucc B) : IsMirabolicSucc (A * B) :=
  ⟨fun j ↦ by rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero (fun k _ ↦ by rw [hA.1 k, zero_mul]), zero_add, hA.2, hB.1 j, mul_zero],
   by rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero (fun k _ ↦ by rw [hA.1 k, zero_mul]), zero_add, hA.2, hB.2, mul_one]⟩
theorem topLeftSubmat_mul_of_right {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) {B : Matrix
    (Fin (m + 1)) (Fin (m + 1)) R} (hB : IsMirabolicSucc B) : topLeftSubmat (A * B) =
    topLeftSubmat A * topLeftSubmat B :=
  Matrix.ext fun _ j ↦ by
    simp only [topLeftSubmat_apply, Matrix.mul_apply]
    rw [Fin.sum_univ_castSucc, hB.1 j, mul_zero, add_zero]
theorem det_of_isMirabolicSucc {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA :
    IsMirabolicSucc A) : A.det = (topLeftSubmat A).det := by
  rw [Matrix.det_succ_row A (Fin.last m), Fin.sum_univ_castSucc, Finset.sum_eq_zero
    (fun i _ ↦ by rw [hA.1 i, mul_zero, zero_mul]), zero_add, hA.2,
    Fin.val_last, Fin.succAbove_last, show (-1 : R) ^ (m + m) = 1 by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow], one_mul, one_mul]
  rfl
theorem isMirabolicSucc_inv_of_det {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA :
    IsMirabolicSucc A) (hu : IsUnit A.det) : IsMirabolicSucc A⁻¹ := by
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have htu : IsUnit (topLeftSubmat A).det := det_of_isMirabolicSucc hA ▸ hu
  have hrow : ∀ j : Fin m, A⁻¹ (Fin.last m) j.castSucc = 0 := fun j₀ ↦ by
    have hprod : Matrix.vecMul (fun j : Fin m ↦ A⁻¹ (Fin.last m) j.castSucc) (topLeftSubmat A) =
      0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_castSucc, hA.1 j,
        Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm] using congrArg (fun M ↦ M (Fin.last m)
        j.castSucc) hmul
    have hv := congrArg (fun w ↦ Matrix.vecMul w (topLeftSubmat A)⁻¹) hprod
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ htu, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hv
    exact congrFun hv j₀
  refine ⟨hrow, ?_⟩
  have hl := congrArg (fun M ↦ M (Fin.last m) (Fin.last m)) hmul
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq, Finset.sum_eq_zero
    (fun k _ ↦ by rw [hrow k, zero_mul]), zero_add, hA.2, mul_one] at hl
  exact hl
private theorem isMirabolicRank_succ_iff {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin (m + 1)) (Fin (m +
  1)) R) : IsMirabolicRank (Nat.add_le_add_right hm 1) A ↔ IsMirabolicSucc A := ⟨fun ⟨hc, hd⟩ ↦
  ⟨fun i ↦ hc i.castSucc i.isLt, hd⟩, fun ⟨hc, hd⟩ ↦ ⟨fun j hj ↦ hc ⟨j.val, hj⟩, hd⟩⟩
private theorem mirabolic_ext {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA :
  IsMirabolicSucc A) (hB : IsMirabolicSucc B) (htop : ∀ i j : Fin m, A i.castSucc j.castSucc = B
  i.castSucc j.castSucc) (hcol : ∀ i : Fin m, A i.castSucc (Fin.last m) = B i.castSucc (Fin.last
  m)) : A = B := Matrix.ext fun i j ↦ Fin.lastCases (Fin.lastCases (hA.2.trans hB.2.symm) (fun j'
  ↦ (hA.1 j').trans (hB.1 j').symm) j) (fun i' ↦ Fin.lastCases (hcol i') (fun j' ↦ htop i' j') j)
  i
private theorem mulVec_last_of_mirabolic {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA :
    IsMirabolicSucc A) (v : Fin (m + 1) → R) : (A.mulVec v) (Fin.last m) = v (Fin.last m) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Finset.sum_eq_zero
    (fun j _ ↦ by rw [hA.1 j, zero_mul]), zero_add, hA.2, one_mul]
variable (R) in
/-- Mirabolic subgroup $P_{m+1}(R) \le \mathrm{GL}_{m+1}(R)$. -/
def mirabolicGroup (m : ℕ) : Subgroup (GL (Fin (m + 1)) R) :=
  { carrier := {g | IsMirabolicSucc g.val}, one_mem' := isMirabolicSucc_one R m
    mul_mem' := fun ha hb ↦ isMirabolicSucc_mul ha hb
    inv_mem' := fun {g} hg ↦ by
      rw [Set.mem_ofPred_eq, Matrix.coe_units_inv]
      exact isMirabolicSucc_inv_of_det hg (GeneralLinearGroup.det g).isUnit }
@[scoped simp] theorem mem_mirabolicGroup_iff {m : ℕ} {g : GL (Fin (m + 1)) R} : g ∈
    mirabolicGroup R m ↔ IsMirabolicSucc g.val := Iff.rfl
variable (R) in
/-- Rank-indexed mirabolic subgroup $P_n(R) \le \mathrm{GL}_n(R)$ for `2 ≤ n`. -/
def mirabolicRankGroup {n : ℕ} (hn : 2 ≤ n) : Subgroup (GL (Fin n) R) :=
  { carrier := {g | IsMirabolicRank hn g.val}, one_mem' := isMirabolicRank_one R hn
    mul_mem' := fun {a b} ha hb ↦ by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [Set.mem_ofPred_eq, isMirabolicRank_succ_iff (by omega)] at ha hb ⊢
      exact isMirabolicSucc_mul ha hb
    inv_mem' := fun {g} hg ↦ by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [Set.mem_ofPred_eq, isMirabolicRank_succ_iff (by omega)] at hg ⊢
      exact (mirabolicGroup R m).inv_mem hg }
/-- Block-diagonal Levi matrix $\mathrm{diag}(A, 1)$ on `Fin (m + 1)`. -/
def leviDiagMat {m : ℕ} (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of <| Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0)) (fun i ↦ Fin.lastCases 0 (fun j ↦ A i
  j))
theorem isMirabolicSucc_leviDiagMat {m : ℕ} (A : Matrix (Fin m) (Fin m) R) : IsMirabolicSucc
  (leviDiagMat A) := ⟨fun _ ↦ by simp [leviDiagMat], by simp [leviDiagMat]⟩
@[scoped simp] theorem topLeftSubmat_leviDiagMat {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    topLeftSubmat (leviDiagMat A) = A := Matrix.ext fun _ _ ↦ by simp [leviDiagMat]
variable (R) in
@[scoped simp] theorem leviDiagMat_one (m : ℕ) : leviDiagMat (1 : Matrix (Fin m) (Fin m) R) = 1
  := mirabolic_ext (isMirabolicSucc_leviDiagMat 1) (isMirabolicSucc_one R m)
  (fun _ _ ↦ by simp [leviDiagMat, Matrix.one_apply])
  (fun i ↦ by simp [leviDiagMat, Matrix.one_apply_ne (Fin.castSucc_ne_last i)])
theorem leviDiagMat_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) : leviDiagMat (A * B) =
  leviDiagMat A * leviDiagMat B := mirabolic_ext (isMirabolicSucc_leviDiagMat _)
  (isMirabolicSucc_mul (isMirabolicSucc_leviDiagMat A) (isMirabolicSucc_leviDiagMat B))
  (fun _ _ ↦ by simp [leviDiagMat, Matrix.mul_apply, Fin.sum_univ_castSucc])
  (fun _ ↦ by simp [leviDiagMat, Matrix.mul_apply, Fin.sum_univ_castSucc])
@[scoped simp] theorem det_leviDiagMat {m : ℕ} (A : Matrix (Fin m) (Fin m) R) : (leviDiagMat
    A).det = A.det := by
  rw [det_of_isMirabolicSucc (isMirabolicSucc_leviDiagMat A), topLeftSubmat_leviDiagMat]
variable (R) in
/-- Group homomorphism $\gamma \mapsto \mathrm{diag}(\gamma, 1)$ into $\mathrm{GL}_{m+1}(R)$. -/
def leviDiagHom (m : ℕ) : GL (Fin m) R →* GL (Fin (m + 1)) R :=
  { toFun := fun γ ↦
      { val := leviDiagMat γ.val, inv := leviDiagMat (γ⁻¹).val
        val_inv := by rw [← leviDiagMat_mul, Units.mul_inv, leviDiagMat_one]
        inv_val := by rw [← leviDiagMat_mul, Units.inv_mul, leviDiagMat_one] }
    map_one' := Units.ext (leviDiagMat_one R m)
    map_mul' := fun γ₁ γ₂ ↦ Units.ext (leviDiagMat_mul γ₁.val γ₂.val) }
@[scoped simp] theorem val_leviDiagHom {m : ℕ} (γ : GL (Fin m) R) : (leviDiagHom R m γ).val =
    leviDiagMat γ.val := rfl
variable (R) in
theorem leviDiagHom_injective_and_det (m : ℕ) : Function.Injective (leviDiagHom R m) ∧ ∀ γ : GL
    (Fin m) R, leviDiagHom R m γ ∈ mirabolicGroup R m ∧ GeneralLinearGroup.det (leviDiagHom R m γ)
    = GeneralLinearGroup.det γ :=
  ⟨fun _ _ h ↦ Units.ext (by simpa using congrArg topLeftSubmat (congrArg Units.val h)),
    fun γ ↦ ⟨isMirabolicSucc_leviDiagMat γ.val, Units.ext (det_leviDiagMat γ.val)⟩⟩
variable (R) in
/-- Rank-indexed Levi embedding $\mathrm{GL}_{n-1}(R) \to^* \mathrm{GL}_n(R)$ (`2 ≤ n`). -/
def rankLeviHom {n : ℕ} (hn : 2 ≤ n) : GL (Fin (n - 1)) R →* GL (Fin n) R :=
  let e := finCongr (show (n - 1) + 1 = n from Nat.sub_add_cancel (by omega))
  (GeneralLinearGroup.reindex R e).toMonoidHom.comp (leviDiagHom R (n - 1))
theorem rankLeviHom_mem_and_det {n : ℕ} (hn : 2 ≤ n) (γ : GL (Fin (n - 1)) R) : rankLeviHom R hn
    γ ∈ mirabolicRankGroup R hn ∧ (rankLeviHom R hn γ).val.det = γ.val.det := by
  have hEq : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
  have hl : Fin.cast hEq.symm ⟨n - 1, by omega⟩ = Fin.last (n - 1) := Fin.ext (by simp)
  refine ⟨⟨fun j hj ↦ ?_, by simp [rankLeviHom, hl, leviDiagMat]⟩,
    by simp [rankLeviHom, Matrix.reindex_apply, Matrix.det_submatrix_equiv_self]⟩
  have hj_eq : Fin.cast hEq.symm j = (⟨j.val, hj⟩ : Fin (n - 1)).castSucc := Fin.ext (by simp)
  simpa [rankLeviHom, hl, hj_eq] using (isMirabolicSucc_leviDiagMat γ.val).1 ⟨j.val, hj⟩
/-- Column-translation unipotent matrix $u(v) = I + \sum_{i < m} v_i E_{i, m}$. -/
def colUnipMat {m : ℕ} (v : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of <|
  Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0)) (fun i ↦ Fin.lastCases (v i) (fun j ↦ (1 : Matrix
  (Fin m) (Fin m) R) i j))
theorem isMirabolicSucc_colUnipMat {m : ℕ} (v : Fin m → R) : IsMirabolicSucc (colUnipMat v) ∧
    topLeftSubmat (colUnipMat v) = 1 ∧ (colUnipMat v).det = 1 := by
  have hmir : IsMirabolicSucc (colUnipMat v) :=
    ⟨fun _ ↦ by simp [colUnipMat], by simp [colUnipMat]⟩
  have htop : topLeftSubmat (colUnipMat v) = 1 := Matrix.ext fun _ _ ↦ by simp [colUnipMat]
  exact ⟨hmir, htop, (det_of_isMirabolicSucc hmir).trans (htop.symm ▸ Matrix.det_one)⟩
variable (R) in
@[scoped simp] theorem colUnipMat_zero (m : ℕ) : colUnipMat (0 : Fin m → R) = 1 :=
  mirabolic_ext (isMirabolicSucc_colUnipMat 0).1 (isMirabolicSucc_one R m)
    (fun _ _ ↦ by simp [colUnipMat, Matrix.one_apply])
    (fun i ↦ by simp [colUnipMat, Matrix.one_apply_ne (Fin.castSucc_ne_last i)])
theorem colUnipMat_add {m : ℕ} (v w : Fin m → R) : colUnipMat (v + w) = colUnipMat v * colUnipMat
    w :=
  mirabolic_ext (isMirabolicSucc_colUnipMat _).1
    (isMirabolicSucc_mul (isMirabolicSucc_colUnipMat v).1 (isMirabolicSucc_colUnipMat w).1)
    (fun _ _ ↦ by simp [colUnipMat, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply])
    (fun _ ↦ by simp [colUnipMat, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply,
      add_comm])
theorem leviDiagMat_mul_colUnipMat {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (v : Fin m → R) :
    leviDiagMat A * colUnipMat v = colUnipMat (A.mulVec v) * leviDiagMat A :=
  mirabolic_ext (isMirabolicSucc_mul (isMirabolicSucc_leviDiagMat A) (isMirabolicSucc_colUnipMat
    v).1)
    (isMirabolicSucc_mul (isMirabolicSucc_colUnipMat (A.mulVec v)).1 (isMirabolicSucc_leviDiagMat
      A))
    (fun _ _ ↦ by simp [leviDiagMat, colUnipMat, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.one_apply])
    (fun _ ↦ by simp [leviDiagMat, colUnipMat, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.mulVec, dotProduct])
/-- Column unipotent element $u(v) \in \mathrm{GL}_{m+1}(R)$. -/
def colUnipGL {m : ℕ} (v : Fin m → R) : GL (Fin (m + 1)) R :=
  { val := colUnipMat v, inv := colUnipMat (-v)
    val_inv := by rw [← colUnipMat_add, add_neg_cancel, colUnipMat_zero]
    inv_val := by rw [← colUnipMat_add, neg_add_cancel, colUnipMat_zero] }
@[scoped simp] theorem val_colUnipGL {m : ℕ} (v : Fin m → R) : (colUnipGL v).val = colUnipMat v
    := rfl
variable (R) in
/-- Additive-to-multiplicative homomorphism $R^m \to^* \mathrm{GL}_{m+1}(R)$ via `colUnipGL`. -/
def colUnipHom (m : ℕ) : Multiplicative (Fin m → R) →* GL (Fin (m + 1)) R :=
  { toFun := fun v ↦ colUnipGL (Multiplicative.toAdd v)
    map_one' := Units.ext (colUnipMat_zero R m)
    map_mul' := fun v w ↦ Units.ext (colUnipMat_add (Multiplicative.toAdd v)
      (Multiplicative.toAdd w)) }
theorem colUnipHom_mem_mirabolic {m : ℕ} (v : Multiplicative (Fin m → R)) : colUnipHom R m v ∈
  mirabolicGroup R m := (isMirabolicSucc_colUnipMat (Multiplicative.toAdd v)).1
theorem conj_leviDiagHom_colUnipGL {m : ℕ} (γ : GL (Fin m) R) (v : Fin m → R) : leviDiagHom R m γ
    * colUnipGL v * (leviDiagHom R m γ)⁻¹ = colUnipGL (γ.val.mulVec v) := by
  apply Units.ext
  change leviDiagMat γ.val * colUnipMat v * leviDiagMat (γ⁻¹).val = colUnipMat (γ.val.mulVec v)
  rw [leviDiagMat_mul_colUnipMat, mul_assoc, ← leviDiagMat_mul, Units.mul_inv, leviDiagMat_one,
    mul_one]
end MirabolicMatrices
section MirabolicUnipotent
variable {R : Type*} [CommRing R]
theorem colUnipMat_mul_leviDiagMat_apply {m : ℕ} (v : Fin m → R) (A : Matrix (Fin m) (Fin m) R) :
    (∀ i j : Fin m, (colUnipMat v * leviDiagMat A) i.castSucc j.castSucc = A i j) ∧ (∀ i : Fin m,
    (colUnipMat v * leviDiagMat A) i.castSucc (Fin.last m) = v i) :=
  ⟨fun _ _ ↦ by simp [colUnipMat, leviDiagMat, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.one_apply],
    fun _ ↦ by simp [colUnipMat, leviDiagMat, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.one_apply]⟩
variable (R) in
/-- Group homomorphism projecting $P_{m+1}(R)$ onto $\mathrm{GL}_m(R)$. -/
def mirabolicTopLeft (m : ℕ) : mirabolicGroup R m →* GL (Fin m) R :=
  { toFun := fun p ↦
      { val := topLeftSubmat p.1.val, inv := topLeftSubmat (p.1⁻¹).val
        val_inv := by
          rw [← topLeftSubmat_mul_of_right _ ((mirabolicGroup R m).inv_mem p.2), Units.mul_inv]
          exact Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply]
        inv_val := by
          rw [← topLeftSubmat_mul_of_right _ p.2, Units.inv_mul]
          exact Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply] }
    map_one' := (Units.ext <| Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply])
    map_mul' := fun p q ↦ Units.ext <| topLeftSubmat_mul_of_right p.1.val q.2 }
@[scoped simp] theorem val_mirabolicTopLeft {m : ℕ} (p : mirabolicGroup R m) : (mirabolicTopLeft
    R m p).val = topLeftSubmat p.1.val := rfl
/-- Unipotent right-column vector of $p \in P_{m+1}(R)$. -/
def mirabolicRadVec {m : ℕ} (p : mirabolicGroup R m) : Fin m → R := fun i ↦ p.1.val i.castSucc
  (Fin.last m)
/-- Semidirect factorization $p = u(v)\,\mathrm{diag}(\gamma, 1)$ for $p \in P_{m+1}(R)$. -/
theorem mirabolic_eq_colUnip_mul_levi {m : ℕ} (p : mirabolicGroup R m) : p.1 = colUnipGL
    (mirabolicRadVec p) * leviDiagHom R m (mirabolicTopLeft R m p) := by
  apply Units.ext
  have hblk := colUnipMat_mul_leviDiagMat_apply (mirabolicRadVec p) (topLeftSubmat p.1.val)
  exact mirabolic_ext p.2 (isMirabolicSucc_mul (isMirabolicSucc_colUnipMat _).1
    (isMirabolicSucc_leviDiagMat _)) (fun i j ↦ (hblk.1 i j).symm) (fun i ↦ (hblk.2 i).symm)
/-- Upper-triangular unipotent predicate on `Matrix (Fin n) (Fin n) R`. -/
def IsUpperUnip {n : ℕ} (U : Matrix (Fin n) (Fin n) R) : Prop := (∀ i : Fin n, U i i = 1) ∧ ∀ i j
  : Fin n, j < i → U i j = 0
variable (R) in
theorem isUpperUnip_one (n : ℕ) : IsUpperUnip (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun i ↦ Matrix.one_apply_eq i, fun _ _ hji ↦ Matrix.one_apply_ne (ne_of_gt hji)⟩
theorem isUpperUnip_mul {n : ℕ} {U V : Matrix (Fin n) (Fin n) R} (hU : IsUpperUnip U) (hV :
    IsUpperUnip V) : IsUpperUnip (U * V) := by
  refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hU.1 i, hV.1 i, one_mul]
    · exact fun k _ hki ↦ (lt_or_gt_of_ne hki).elim (fun h ↦ by rw [hU.2 i k h, zero_mul])
        (fun h ↦ by rw [hV.2 k i h, mul_zero])
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ (lt_or_ge k i).elim (fun h ↦ by rw [hU.2 i k h, zero_mul])
      (fun h ↦ by rw [hV.2 k j (lt_of_lt_of_le hji h), mul_zero])
private theorem isUpperUnip_mirabolic_and_topLeft {m : ℕ} {U : Matrix (Fin (m + 1)) (Fin (m + 1))
  R} (hU : IsUpperUnip U) : IsMirabolicSucc U ∧ IsUpperUnip (topLeftSubmat U) := ⟨⟨fun j ↦ hU.2
  (Fin.last m) j.castSucc (Fin.castSucc_lt_last j), hU.1 (Fin.last m)⟩, ⟨fun i ↦ hU.1 i.castSucc,
  fun i j hji ↦ hU.2 i.castSucc j.castSucc (by simpa using hji)⟩⟩
private theorem isUpperUnip_of_mirabolic_and_topLeft {m : ℕ} {U : Matrix (Fin (m + 1)) (Fin (m +
  1)) R} (hm : IsMirabolicSucc U) (ht : IsUpperUnip (topLeftSubmat U)) : IsUpperUnip U := ⟨fun i
  ↦ Fin.lastCases hm.2 (fun i' ↦ ht.1 i') i, fun i j ↦ Fin.lastCases (Fin.lastCases (fun h ↦
  False.elim (lt_irrefl _ h)) (fun j' _ ↦ hm.1 j') j) (fun i' ↦ Fin.lastCases (fun h ↦ False.elim
  (not_lt_of_ge (Fin.le_last i'.castSucc) h)) (fun j' hlt ↦ ht.2 i' j'
  (Fin.castSucc_lt_castSucc_iff.mp hlt)) j) i⟩
private theorem isUpperUnip_det_and_inv {n : ℕ} : ∀ {U : Matrix (Fin n) (Fin n) R}, IsUpperUnip U
    → U.det = 1 ∧ IsUpperUnip U⁻¹ := by
  induction n with
  | zero =>
    exact fun _ ↦ ⟨Matrix.det_isEmpty, ⟨fun i ↦ False.elim (Nat.not_lt_zero i.val i.isLt), fun i
      ↦ False.elim (Nat.not_lt_zero i.val i.isLt)⟩⟩
  | succ m ih =>
    intro U hU
    obtain ⟨hmir, htop⟩ := isUpperUnip_mirabolic_and_topLeft hU
    obtain ⟨hdet_top, hinv_top⟩ := ih htop
    have hdet : U.det = 1 := (det_of_isMirabolicSucc hmir).trans hdet_top
    have hmir_inv : IsMirabolicSucc U⁻¹ := isMirabolicSucc_inv_of_det hmir (hdet ▸ isUnit_one)
    have htop_mul : topLeftSubmat U⁻¹ * topLeftSubmat U = 1 := by
      rw [← topLeftSubmat_mul_of_right U⁻¹ hmir, Matrix.nonsing_inv_mul U (hdet ▸ isUnit_one)]
      exact Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply]
    have htop_eq : topLeftSubmat U⁻¹ = (topLeftSubmat U)⁻¹ := by
      simpa only [mul_assoc, Matrix.mul_nonsing_inv _ (hdet_top ▸ isUnit_one), mul_one, one_mul]
        using congrArg (· * (topLeftSubmat U)⁻¹) htop_mul
    exact ⟨hdet, isUpperUnip_of_mirabolic_and_topLeft hmir_inv (htop_eq.symm ▸ hinv_top)⟩
variable (R) in
/-- Maximal upper-triangular unipotent subgroup $N_n(R) \le \mathrm{GL}_n(R)$. -/
def upperUnipGroup (n : ℕ) : Subgroup (GL (Fin n) R) :=
  { carrier := {u | IsUpperUnip u.val}, one_mem' := isUpperUnip_one R n
    mul_mem' := fun ha hb ↦ isUpperUnip_mul ha hb
    inv_mem' := fun {u} hu ↦ by
      rw [Set.mem_ofPred_eq, Matrix.coe_units_inv]
      exact (isUpperUnip_det_and_inv hu).2 }
@[scoped simp] theorem mem_upperUnipGroup_iff {n : ℕ} {u : GL (Fin n) R} : u ∈ upperUnipGroup R n
    ↔ IsUpperUnip u.val := Iff.rfl
theorem colUnipGL_mem_upperUnip {m : ℕ} (v : Fin m → R) : colUnipGL v ∈ upperUnipGroup R (m + 1)
  := isUpperUnip_of_mirabolic_and_topLeft (isMirabolicSucc_colUnipMat v).1
  ((isMirabolicSucc_colUnipMat v).2.1.symm ▸ isUpperUnip_one R m)
theorem leviDiagHom_mem_upperUnip_iff {m : ℕ} (γ : GL (Fin m) R) : leviDiagHom R m γ ∈
    upperUnipGroup R (m + 1) ↔ γ ∈ upperUnipGroup R m :=
  ⟨fun h ↦ by simpa [mem_upperUnipGroup_iff] using (isUpperUnip_mirabolic_and_topLeft h).2,
    fun h ↦ isUpperUnip_of_mirabolic_and_topLeft (isMirabolicSucc_leviDiagMat γ.val)
      ((topLeftSubmat_leviDiagMat γ.val).symm ▸ h)⟩
end MirabolicUnipotent
section CharactersAndStabilizer
/-- Superdiagonal root-sum functional $\ell_N(U) = \sum_{i < m} U_{i, i+1}$. -/
def superdiagSucc {R : Type*} [CommRing R] {m : ℕ} (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : R
  := ∑ i : Fin m, U i.castSucc i.succ
theorem superdiagSucc_mul {R : Type*} [CommRing R] {m : ℕ} {U V : Matrix (Fin (m + 1)) (Fin (m +
    1)) R} (hU : IsUpperUnip U) (hV : IsUpperUnip V) : superdiagSucc (U * V) = superdiagSucc U +
    superdiagSucc V := by
  simp only [superdiagSucc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i.castSucc, i.succ} : Finset
    _))]
  · rw [Finset.sum_pair (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.val))), hU.1
      i.castSucc, hV.1 i.succ, one_mul, mul_one, add_comm]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact (lt_or_gt_of_ne hk.1).elim (fun h ↦ by rw [hU.2 i.castSucc k h, zero_mul])
      (fun h ↦ by rw [hV.2 k i.succ (lt_of_le_of_ne (Nat.succ_le_of_lt h) (Ne.symm hk.2)),
        mul_zero])
theorem superdiagSucc_colUnip_mul {R : Type*} [CommRing R] {d : ℕ} (v : Fin (d + 1) → R) (A :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R) : superdiagSucc (colUnipMat v * leviDiagMat A) =
    superdiagSucc A + v (Fin.last d) := by
  have hblk := colUnipMat_mul_leviDiagMat_apply v A
  rw [superdiagSucc, Fin.sum_univ_castSucc, show (∑ i : Fin d, (colUnipMat v * leviDiagMat A)
    i.castSucc.castSucc i.castSucc.succ) = superdiagSucc A from Finset.sum_congr rfl fun i _ ↦
    hblk.1 i.castSucc i.succ, show (Fin.last d).succ = Fin.last (d + 1) from Fin.ext (by simp),
    hblk.2 (Fin.last d)]
/-- Nondegenerate upper-triangular unipotent character $\psi_N : N_{m+1}(R) \to^* K^\times$. -/
def unipotentChar {R K : Type*} [CommRing R] [Field K] (ψ : AddChar R K) (m : ℕ) : upperUnipGroup
    R (m + 1) →* Kˣ :=
  { toFun := fun u ↦
      { val := ψ (superdiagSucc u.1.val), inv := ψ (-superdiagSucc u.1.val)
        val_inv := (by rw [← map_add_eq_mul, add_neg_cancel, map_zero_eq_one])
        inv_val := (by rw [← map_add_eq_mul, neg_add_cancel, map_zero_eq_one]) }
    map_one' := Units.ext <| show
      ψ (∑ i : Fin m, (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.castSucc i.succ) = 1 by
        rw [Finset.sum_eq_zero fun i _ ↦ Matrix.one_apply_ne (Fin.ne_of_val_ne (Nat.ne_of_lt
          (Nat.lt_succ_self i.val))), map_zero_eq_one]
    map_mul' := fun u v ↦ Units.ext <| show
      ψ (superdiagSucc (u.1.val * v.1.val)) =
        ψ (superdiagSucc u.1.val) * ψ (superdiagSucc v.1.val) by
          rw [superdiagSucc_mul u.2 v.2, map_add_eq_mul] }
@[scoped simp] theorem val_unipotentChar {R K : Type*} [CommRing R] [Field K] (ψ : AddChar R K)
    (m : ℕ) (u : upperUnipGroup R (m + 1)) : (unipotentChar ψ m u).val = ψ (superdiagSucc
    u.1.val) := rfl
theorem val_unipotentChar_colUnip_mul {R K : Type*} [CommRing R] [Field K] (ψ : AddChar R K) (d :
    ℕ) (v : Fin (d + 1) → R) (u : upperUnipGroup R (d + 1)) : (unipotentChar ψ (d + 1) ⟨colUnipGL
    v * leviDiagHom R (d + 1) u.1, (upperUnipGroup R (d + 2)).mul_mem (colUnipGL_mem_upperUnip v)
    ((leviDiagHom_mem_upperUnip_iff u.1).mpr u.2)⟩).val = ψ (v (Fin.last d)) * (unipotentChar ψ d
    u).val :=
  show ψ (superdiagSucc (colUnipMat v * leviDiagMat u.1.val)) = _ by
    rw [superdiagSucc_colUnip_mul, add_comm, map_add_eq_mul, val_unipotentChar]
private theorem mulVec_single_entry {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m)
    R) (i k : Fin m) (c : R) : (M.mulVec (Pi.single k c)) i = M i k * c := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · simp
  · exact fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]
  · exact fun h ↦ absurd (Finset.mem_univ k) h
section FieldStabilizer
variable {E : Type*} [Field E]
theorem transpose_inv_mulVec_last_iff {d : ℕ} (γ : GL (Fin (d + 1)) E) : (γ⁻¹).valᵀ.mulVec
    (Pi.single (Fin.last d) 1) = Pi.single (Fin.last d) 1 ↔ γ ∈ mirabolicGroup E d := by
  rw [show (γ ∈ mirabolicGroup E d) ↔ γ⁻¹ ∈ mirabolicGroup E d from ⟨(mirabolicGroup E
    d).inv_mem, fun h ↦ inv_inv γ ▸ (mirabolicGroup E d).inv_mem h⟩]
  have hev : ∀ j, ((γ⁻¹).valᵀ.mulVec (Pi.single (Fin.last d) 1)) j = (γ⁻¹).val (Fin.last d) j :=
    fun j ↦ (mulVec_single_entry _ j (Fin.last d) 1).trans (mul_one _)
  exact ⟨fun h ↦ ⟨fun i ↦ by rw [← hev i.castSucc, congrFun h i.castSucc,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i)],
    by rw [← hev (Fin.last d), congrFun h (Fin.last d), Pi.single_eq_same]⟩,
    fun h ↦ funext fun j ↦ (hev j).trans <| Fin.lastCases (by rw [h.2, Pi.single_eq_same])
      (fun j' ↦ by rw [h.1 j', Pi.single_eq_of_ne (Fin.castSucc_ne_last j')]) j⟩
/-- Shalika's mirabolic character stabilizer theorem on $\mathrm{GL}_{d+1}(E)$. -/
theorem mirabolicStabilizer_iff {K : Type*} [Field K] {ψ : AddChar E K} (hψ : ∃ x₀ : E, ψ x₀ ≠ 1)
    {d : ℕ} (γ : GL (Fin (d + 1)) E) : (∀ v : Fin (d + 1) → E, ψ (((γ⁻¹).val.mulVec v) (Fin.last
    d)) = ψ (v (Fin.last d))) ↔ γ ∈ mirabolicGroup E d := by
  rw [show (γ ∈ mirabolicGroup E d) ↔ γ⁻¹ ∈ mirabolicGroup E d from ⟨(mirabolicGroup E
    d).inv_mem, fun h ↦ inv_inv γ ▸ (mirabolicGroup E d).inv_mem h⟩]
  have hs := fun (k : Fin (d + 1)) (c : E) ↦ mulVec_single_entry (γ⁻¹).val (Fin.last d) k c
  refine ⟨fun hstab ↦ ?_, fun hmir v ↦ congrArg ψ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hψ
    refine ⟨fun i ↦ by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
    · let c := ((γ⁻¹).val (Fin.last d) i.castSucc)⁻¹ * x₀
      have hv := hstab (Pi.single i.castSucc c)
      rw [hs i.castSucc c, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, map_zero_eq_one]
        at hv
      have harg : (γ⁻¹).val (Fin.last d) i.castSucc * c = x₀ := by
        dsimp [c]
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      exact hx₀ (harg ▸ hv)
    · have hdiff : (γ⁻¹).val (Fin.last d) (Fin.last d) - 1 ≠ 0 := sub_ne_zero.mpr hne
      let c := ((γ⁻¹).val (Fin.last d) (Fin.last d) - 1)⁻¹ * x₀
      have hv := congrArg (· * ψ (-c)) (hstab (Pi.single (Fin.last d) c))
      rw [hs (Fin.last d) c, Pi.single_eq_same] at hv
      simp only [← map_add_eq_mul, add_neg_cancel, map_zero_eq_one] at hv
      have harg : (γ⁻¹).val (Fin.last d) (Fin.last d) * c + -c = x₀ := by
        calc (γ⁻¹).val (Fin.last d) (Fin.last d) * c + -c
            = ((γ⁻¹).val (Fin.last d) (Fin.last d) - 1) * c := by ring
          _ = x₀ := by
                dsimp [c]
                rw [← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]
      exact hx₀ (harg ▸ hv)
  · exact mulVec_last_of_mirabolic hmir v
theorem mirabolicLeviStabilizer_iff {K : Type*} [Field K] {ψ : AddChar E K} (hψ : ∃ x₀ : E, ψ x₀
  ≠ 1) {d : ℕ} (p : mirabolicGroup E (d + 1)) : (∀ v : Fin (d + 1) → E, ψ ((((mirabolicTopLeft E
  (d + 1) p)⁻¹).val.mulVec v) (Fin.last d)) = ψ (v (Fin.last d))) ↔ mirabolicTopLeft E (d + 1) p
  ∈ mirabolicGroup E d := mirabolicStabilizer_iff hψ (mirabolicTopLeft E (d + 1) p)
private def lastRowLowerMat {d : ℕ} (w : Fin (d + 1) → E) : Matrix (Fin (d + 1)) (Fin (d + 1)) E
  := Matrix.of fun i j ↦ if i = Fin.last d then w j else if i = j then 1 else 0
private theorem det_lastRowLowerMat {d : ℕ} (w : Fin (d + 1) → E) : (lastRowLowerMat w).det = w
    (Fin.last d) := by
  rw [Matrix.det_succ_column (lastRowLowerMat w) (Fin.last d), Fin.sum_univ_castSucc,
    Finset.sum_eq_zero (fun i _ ↦ by simp [lastRowLowerMat, Fin.castSucc_ne_last]), zero_add,
    Fin.val_last, Fin.succAbove_last, show (-1 : E) ^ (d + d) = 1 by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow], one_mul,
    show (lastRowLowerMat w).submatrix Fin.castSucc Fin.castSucc = 1 from
      Matrix.ext fun _ _ ↦ by simp [lastRowLowerMat, Fin.castSucc_ne_last, Matrix.one_apply],
    Matrix.det_one, mul_one]
  simp [lastRowLowerMat]
theorem exists_gl_bottomRow_eq {d : ℕ} {w : Fin (d + 1) → E} (hw : w ≠ 0) : ∃ γ : GL (Fin (d +
    1)) E, (fun j ↦ γ.val (Fin.last d) j) = w := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap j₀ (Fin.last d)
  let w' : Fin (d + 1) → E := fun j ↦ w (σ j)
  have hw' : w' (Fin.last d) ≠ 0 := by simpa [w', σ] using hj₀
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) E := (lastRowLowerMat w').submatrix id σ
  have hBu : IsUnit B.det := by
    have hd : B.det = ((Equiv.Perm.sign σ : ℤ) : E) * w' (Fin.last d) := show ((lastRowLowerMat
      w').submatrix id σ).det = _ by
        rw [Matrix.det_permute', det_lastRowLowerMat]
    rw [hd]
    exact (Int.units_eq_one_or (Equiv.Perm.sign σ)).elim
      (fun hs ↦ by simpa [hs] using Ne.isUnit hw')
      (fun hs ↦ by simpa [hs] using (Ne.isUnit hw').neg)
  exact ⟨GeneralLinearGroup.mk'' B hBu, funext fun j ↦
    show lastRowLowerMat w' (Fin.last d) (σ j) = w j by simp [lastRowLowerMat, w', σ]⟩
theorem bottomRow_ne_zero_and_rightRel {d : ℕ} (γ₁ γ₂ : GL (Fin (d + 1)) E) : (fun j ↦ γ₁.val
    (Fin.last d) j) ≠ 0 ∧ ((fun j ↦ γ₁.val (Fin.last d) j) = (fun j ↦ γ₂.val (Fin.last d) j) ↔
    rightRel (mirabolicGroup E d) γ₁ γ₂) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hm := congrArg (fun M ↦ M (Fin.last d) (Fin.last d)) (Units.mul_inv γ₁)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero
      (fun k _ ↦ by rw [congrFun hz k, Pi.zero_apply, zero_mul])] at hm
    exact zero_ne_one hm
  · rw [rightRel_apply, mem_mirabolicGroup_iff]
    refine ⟨fun hrow ↦ ?_, fun hmir ↦ funext fun j ↦ ?_⟩
    · have hmul : ∀ k, (γ₂ * γ₁⁻¹).val (Fin.last d) k = (1 : Matrix (Fin (d + 1)) (Fin (d + 1))
        E) (Fin.last d) k := fun k ↦ by
        have h1 : (γ₁.val * (γ₁⁻¹).val) (Fin.last d) k =
            (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) E) (Fin.last d) k := by rw [Units.mul_inv]
        rw [Units.val_mul, Matrix.mul_apply, ← h1, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [congrFun hrow x]
      exact ⟨fun i ↦ (hmul i.castSucc).trans (Matrix.one_apply_ne (Fin.castSucc_ne_last i).symm),
        (hmul (Fin.last d)).trans (Matrix.one_apply_eq _)⟩
    · have h2 : γ₂ = (γ₂ * γ₁⁻¹) * γ₁ := by group
      rw [congrArg (fun g : GL (Fin (d + 1)) E ↦ g.val (Fin.last d) j) h2, Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero
        (fun k _ ↦ by rw [hmir.1 k, zero_mul]), zero_add, hmir.2, one_mul]
end FieldStabilizer
/-- Orbit bijection $P_{d+1}(E) \backslash \mathrm{GL}_{d+1}(E) \simeq E^{d+1} \setminus \{0\}$.
-/
noncomputable def mirabolicOrbitEquiv (E : Type*) [Field E] (d : ℕ) : Quotient (rightRel
    (mirabolicGroup E d)) ≃ {w : Fin (d + 1) → E // w ≠ 0} :=
  Equiv.ofBijective (Quotient.lift (fun γ : GL (Fin (d + 1)) E ↦
        ⟨fun j ↦ γ.val (Fin.last d) j, (bottomRow_ne_zero_and_rightRel γ γ).1⟩)
      (fun γ₁ γ₂ hrel ↦ Subtype.ext ((bottomRow_ne_zero_and_rightRel γ₁ γ₂).2.mpr hrel)))
    ⟨Quotient.ind₂ fun γ₁ γ₂ hEq ↦ Quotient.sound
        ((bottomRow_ne_zero_and_rightRel γ₁ γ₂).2.mp (congrArg Subtype.val hEq)),
      fun ⟨_, hw⟩ ↦ let ⟨γ, hγ⟩ := exists_gl_bottomRow_eq hw
        ⟨Quotient.mk _ γ, Subtype.ext hγ⟩⟩
theorem mirabolicOrbitEquiv_mk {E : Type*} [Field E] {d : ℕ} (γ : GL (Fin (d + 1)) E) :
  (mirabolicOrbitEquiv E d (Quotient.mk _ γ)).1 ≠ 0 ∧ (mirabolicOrbitEquiv E d (Quotient.mk _
  γ)).1 = fun j ↦ γ.val (Fin.last d) j := ⟨(mirabolicOrbitEquiv E d (Quotient.mk _ γ)).2, rfl⟩
/-- Coset telescoping $(P_{d+2} \backslash \mathrm{GL}_{d+2}) \times (N_{d+1} \backslash
\mathrm{GL}_{d+1}) \simeq N_{d+2} \backslash \mathrm{GL}_{d+2}$. -/
noncomputable def mirabolicCosetEquiv (E : Type*) [Field E] (d : ℕ) : Quotient (rightRel
    (mirabolicGroup E (d + 1))) × Quotient (rightRel (upperUnipGroup E (d + 1))) ≃ Quotient
    (rightRel (upperUnipGroup E (d + 2))) :=
  have hmk : ∀ (c : Quotient (rightRel (mirabolicGroup E (d + 1)))) (δ : GL (Fin (d + 1)) E),
    Quotient.mk (rightRel (mirabolicGroup E (d + 1))) (leviDiagHom E (d + 1) δ * Quotient.out c)
    = c := fun c δ ↦
    (Quotient.sound (rightRel_apply.mpr (by
      rw [show leviDiagHom E (d + 1) δ * Quotient.out c * (Quotient.out c)⁻¹ =
        leviDiagHom E (d + 1) δ by group]
      exact isMirabolicSucc_leviDiagMat δ.val))).symm.trans (Quotient.out_eq c)
  have hcan : ∀ (δ₁ δ₂ : GL (Fin (d + 1)) E) (x : GL (Fin (d + 2)) E), (leviDiagHom E (d + 1) δ₂
    * x) * (leviDiagHom E (d + 1) δ₁ * x)⁻¹ = leviDiagHom E (d + 1) (δ₂ * δ₁⁻¹) := fun δ₁ δ₂ x ↦
    by
    rw [map_mul, map_inv]
    group
  Equiv.ofBijective (fun pair ↦ Quotient.liftOn pair.2
      (fun δ ↦ Quotient.mk (rightRel (upperUnipGroup E (d + 2)))
        (leviDiagHom E (d + 1) δ * Quotient.out pair.1))
      (fun δ₁ δ₂ hδ ↦ Quotient.sound <| rightRel_apply.mpr <| by
        rw [hcan, leviDiagHom_mem_upperUnip_iff]
        exact rightRel_apply.mp hδ))
    ⟨fun ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ ↦ Quotient.inductionOn₂ q₁ q₂ fun δ₁ δ₂ hEq ↦ by
        have hrel : IsUpperUnip ((leviDiagHom E (d + 1) δ₂ * Quotient.out c₂) * (leviDiagHom E (d
          + 1) δ₁ * Quotient.out c₁)⁻¹).val := rightRel_apply.mp (Quotient.exact hEq)
        have hc : c₁ = c₂ := (hmk c₁ δ₁).symm.trans <| (Quotient.sound (rightRel_apply.mpr
          (isUpperUnip_mirabolic_and_topLeft hrel).1)).trans (hmk c₂ δ₂)
        subst hc
        exact Prod.ext rfl (Quotient.sound (rightRel_apply.mpr ((leviDiagHom_mem_upperUnip_iff
          _).mp (hcan δ₁ δ₂ _ ▸ hrel)))),
      Quotient.ind fun g ↦ by
        let c := Quotient.mk (rightRel (mirabolicGroup E (d + 1))) g
        let p : mirabolicGroup E (d + 1) := ⟨g * (Quotient.out c)⁻¹, rightRel_apply.mp
          (Quotient.exact (Quotient.out_eq c))⟩
        refine ⟨(c, Quotient.mk _ (mirabolicTopLeft E (d + 1) p)), Quotient.sound
          (rightRel_apply.mpr ?_)⟩
        have hpeq : g * (Quotient.out c)⁻¹ = _ := mirabolic_eq_colUnip_mul_levi p
        have hgeq : g * (leviDiagHom E (d + 1) (mirabolicTopLeft E (d + 1) p) * Quotient.out c)⁻¹
          = colUnipGL (mirabolicRadVec p) := by
          rw [show g * (leviDiagHom E (d + 1) (mirabolicTopLeft E (d + 1) p) *
            Quotient.out c)⁻¹ = (g * (Quotient.out c)⁻¹) *
              (leviDiagHom E (d + 1) (mirabolicTopLeft E (d + 1) p))⁻¹ by group, hpeq]
          group
        exact hgeq ▸ colUnipGL_mem_upperUnip (mirabolicRadVec p)⟩
@[scoped simp] theorem mirabolicCosetEquiv_apply {E : Type*} [Field E] (d : ℕ) (c : Quotient
    (rightRel (mirabolicGroup E (d + 1)))) (δ : GL (Fin (d + 1)) E) : mirabolicCosetEquiv E d (c,
    Quotient.mk (rightRel (upperUnipGroup E (d + 1))) δ) = Quotient.mk (rightRel (upperUnipGroup
    E (d + 2))) (leviDiagHom E (d + 1) δ * Quotient.out c) := rfl
end CharactersAndStabilizer
section WhittakerKernels
/-- Unipotent Fourier kernel pairing normalized column integrals `vecHaar` with `baseChar`. -/
structure WhittakerKernel (A K : Type*) [CommRing A] [Field K] where
  /-- Normalized $K$-linear column integration operator on `(Fin (d + 1) → A) → K`. -/
  vecHaar : ∀ d : ℕ, ((Fin (d + 1) → A) → K) →ₗ[K] K
  /-- Base additive character $\psi : A \to K$. -/
  baseChar : AddChar A K
/-- Scalar center embedding $z \mapsto z I_n \in \mathrm{GL}_n(A)$ for $z \in A^\times$. -/
def centerScalarGL (n : ℕ) {A : Type*} [CommRing A] (z : Aˣ) : GL (Fin n) A :=
  { val := z.val • (1 : Matrix (Fin n) (Fin n) A), inv := (z⁻¹).val • (1 : Matrix (Fin n) (Fin n)
    A)
    val_inv := by simp [smul_smul], inv_val := by simp [smul_smul] }
theorem centerScalarGL_mul (n : ℕ) {A : Type*} [CommRing A] (z₁ z₂ : Aˣ) : centerScalarGL n (z₁ *
    z₂) = centerScalarGL n z₁ * centerScalarGL n z₂ :=
  Units.ext <| Matrix.ext fun i j ↦ by
    change ((z₁ * z₂).val • (1 : Matrix (Fin n) (Fin n) A)) i j = ((z₁.val • 1) * (z₂.val • (1 :
      Matrix (Fin n) (Fin n) A))) i j
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.val_mul]
private theorem map_colUnipGL_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
  (x : Fin m → R) : colUnipGL (fun i ↦ f (x i)) = GeneralLinearGroup.map f (colUnipGL x) :=
  Units.ext <| mirabolic_ext (isMirabolicSucc_colUnipMat _).1 ⟨fun _ ↦ by simp
  [colUnipMat], by simp [colUnipMat]⟩ (fun _ _ ↦ by simp [colUnipMat, Matrix.one_apply])
  (fun _ ↦ by simp [colUnipMat])
private theorem map_leviDiagHom_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ)
  (γ : GL (Fin m) R) : GeneralLinearGroup.map f (leviDiagHom R m γ) = leviDiagHom S m
  (GeneralLinearGroup.map f γ) := Units.ext <| mirabolic_ext ⟨fun _ ↦ by simp
  [leviDiagMat], by simp [leviDiagMat]⟩ (isMirabolicSucc_leviDiagMat _)
  (fun _ _ ↦ by simp [leviDiagMat]) (fun _ ↦ by simp [leviDiagMat])
variable {A K : Type*} [CommRing A] [Field K]
/-- Contragredient character involution $\kappa \mapsto \kappa^{-1}$. -/
scoped instance instInvKernel : Inv (WhittakerKernel A K) where
  inv κ :=
    { vecHaar := κ.vecHaar, baseChar :=
        { toFun := fun a ↦ κ.baseChar (-a)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b ↦ by rw [neg_add, map_add_eq_mul] } }
/-- Involutive contragredient character inversion $(\kappa^{-1})^{-1} = \kappa$. -/
scoped instance instInvolutiveInvKernel : InvolutiveInv (WhittakerKernel A K) where
  inv_inv κ := by
    rcases κ with ⟨vh, bc⟩
    dsimp [Inv.inv]
    congr 1
    ext a
    exact congrArg bc (neg_neg a)
/-- Automorphic translation, dilation, and nontriviality axioms on `κ : WhittakerKernel A K`. -/
def IsAutomorphicKernel (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A K) : Prop :=
  (∀ x : E, κ.baseChar (algebraMap E A x) = 1) ∧ (∃ a : A, κ.baseChar a ≠ 1) ∧ (∀ d : ℕ,
  κ.vecHaar d 1 = 1) ∧ ∀ (d : ℕ) (f : (Fin (d + 1) → A) → K), (∀ (x : Fin (d + 1) → E) (v : Fin
  (d + 1) → A), f (v + fun i ↦ algebraMap E A (x i)) = f v) → (∀ v₀ : Fin (d + 1) → A, κ.vecHaar
  d (fun v ↦ f (v + v₀)) = κ.vecHaar d f) ∧ ∀ γ : GL (Fin (d + 1)) E, κ.vecHaar d (fun v ↦ f
  ((GeneralLinearGroup.map (algebraMap E A) γ).val.mulVec v)) = κ.vecHaar d f
/-- Partial Whittaker step reducing $\mathrm{GL}_{d+2}(A)$ to $\mathrm{GL}_{d+1}(A)$. -/
def nextMirabolicStage (κ : WhittakerKernel A K) (d : ℕ) (φ : GL (Fin (d + 2)) A → K) (g : GL
  (Fin (d + 2)) A) : GL (Fin (d + 1)) A → K := fun h ↦ κ.vecHaar d (fun v ↦ φ (colUnipGL v *
  leviDiagHom A (d + 1) h * g) * κ.baseChar (-(v (Fin.last d))))
/-- Iterated nondegenerate Whittaker $K$-linear map on `GL (Fin (d + 2)) A → K`. -/
def whittakerSucc (κ : WhittakerKernel A K) : ∀ d : ℕ, (GL (Fin (d + 2)) A → K) →ₗ[K] (GL (Fin (d
    + 2)) A → K)
  | 0 =>
      { toFun := fun φ g ↦ nextMirabolicStage κ 0 φ g 1, map_add' := fun _ _ ↦ funext fun _ ↦
          congrArg (κ.vecHaar 0) (funext fun _ ↦ add_mul _ _ _) |>.trans (LinearMap.map_add _ _
            _)
        map_smul' := fun c _ ↦ funext fun _ ↦
          congrArg (κ.vecHaar 0) (funext fun _ ↦ mul_assoc c _ _) |>.trans
            (LinearMap.map_smul _ _ _) }
  | d + 1 =>
      { toFun := fun φ g ↦ whittakerSucc κ d (nextMirabolicStage κ (d + 1) φ g) 1
        map_add' := fun _ _ ↦ funext fun _ ↦
          congrFun (congrArg (whittakerSucc κ d) (funext fun _ ↦
            congrArg (κ.vecHaar (d + 1)) (funext fun _ ↦ add_mul _ _ _) |>.trans
              (LinearMap.map_add _ _ _)) |>.trans (LinearMap.map_add _ _ _)) 1
        map_smul' := fun c _ ↦ funext fun _ ↦
          congrFun (congrArg (whittakerSucc κ d) (funext fun _ ↦
            congrArg (κ.vecHaar (d + 1)) (funext fun _ ↦ mul_assoc c _ _) |>.trans
              (LinearMap.map_smul _ _ _)) |>.trans (LinearMap.map_smul _ _ _)) 1 }
@[scoped simp] theorem whittakerSucc_zero (κ : WhittakerKernel A K) (φ : GL (Fin 2) A → K) (g :
    GL (Fin 2) A) : whittakerSucc κ 0 φ g = nextMirabolicStage κ 0 φ g 1 := rfl
@[scoped simp] theorem whittakerSucc_succ (κ : WhittakerKernel A K) (d : ℕ) (φ : GL (Fin (d + 3))
    A → K) (g : GL (Fin (d + 3)) A) : whittakerSucc κ (d + 1) φ g = whittakerSucc κ d
    (nextMirabolicStage κ (d + 1) φ g) 1 := rfl
/-- Rank-indexed Whittaker $K$-linear map on `GL (Fin n) A → K` for `2 ≤ n`. -/
def whittakerLinear (κ : WhittakerKernel A K) {n : ℕ} (hn : 2 ≤ n) : (GL (Fin n) A → K) →ₗ[K] (GL
    (Fin n) A → K) :=
  let e := GeneralLinearGroup.reindex A (finCongr (Nat.sub_add_cancel hn))
  { toFun := fun φ g ↦ whittakerSucc κ (n - 2) (fun x ↦ φ (e x)) (e.symm g)
    map_add' := fun φ₁ φ₂ ↦ funext fun g ↦
      congrFun (LinearMap.map_add (whittakerSucc κ (n - 2)) (fun x ↦ φ₁ (e x))
        (fun x ↦ φ₂ (e x))) (e.symm g)
    map_smul' := fun c φ ↦ funext fun g ↦
      congrFun (LinearMap.map_smul (whittakerSucc κ (n - 2)) c (fun x ↦ φ (e x))) (e.symm g) }
private theorem whittakerSucc_rightTranslate (κ : WhittakerKernel A K) (d : ℕ) : ∀ (φ : GL (Fin
    (d + 2)) A → K) (g h : GL (Fin (d + 2)) A), whittakerSucc κ d (fun x ↦ φ (x * h)) g =
    whittakerSucc κ d φ (g * h) := by
  induction d with
  | zero => exact fun _ _ _ ↦ by simp only [whittakerSucc_zero, nextMirabolicStage, mul_assoc]
  | succ m _ =>
    exact fun _ _ _ ↦ by
      simp only [whittakerSucc_succ]
      exact congrFun (congrArg (whittakerSucc κ m)
        (funext fun _ ↦ by simp only [nextMirabolicStage, mul_assoc])) 1
theorem whittakerLinear_rightTranslate (κ : WhittakerKernel A K) {n : ℕ} (hn : 2 ≤ n) (φ : GL
    (Fin n) A → K) (g h : GL (Fin n) A) : whittakerLinear κ hn (fun x ↦ φ (x * h)) g =
    whittakerLinear κ hn φ (g * h) := by
  let e := GeneralLinearGroup.reindex A (finCongr (Nat.sub_add_cancel hn))
  let Φ : GL (Fin ((n - 2) + 2)) A → K := fun y ↦ φ (e y)
  change whittakerSucc κ (n - 2) (fun x ↦ φ (e x * h)) (e.symm g) = whittakerSucc κ (n - 2) Φ
    (e.symm (g * h))
  rw [show (fun x ↦ φ (e x * h)) = fun x ↦ Φ (x * e.symm h) from
    funext fun _ ↦ by simp [Φ, map_mul], whittakerSucc_rightTranslate, map_mul]
theorem whittakerLinear_center_homog (κ : WhittakerKernel A K) {n : ℕ} (hn : 2 ≤ n) (z : Aˣ) (ωz
    : K) {φ : GL (Fin n) A → K} (hφ : ∀ g, φ (centerScalarGL n z * g) = ωz * φ g) (g : GL (Fin n)
    A) : whittakerLinear κ hn φ (centerScalarGL n z * g) = ωz * whittakerLinear κ hn φ g := by
  have hc : ∀ x : GL (Fin n) A, x * centerScalarGL n z = centerScalarGL n z * x := fun x ↦
    Units.ext <| Matrix.ext fun i j ↦ by
      change (x.val * (z.val • 1)) i j = ((z.val • 1) * x.val) i j
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  rw [← hc g, ← whittakerLinear_rightTranslate, show (fun x ↦ φ (x * centerScalarGL n z)) = ωz •
    φ
    from funext fun x ↦ by rw [hc x, hφ x, Pi.smul_apply, smul_eq_mul], LinearMap.map_smul,
    Pi.smul_apply, smul_eq_mul]
private theorem whittakerSucc_congr_upper (κ : WhittakerKernel A K) (d : ℕ) : ∀ {φ₁ φ₂ : GL (Fin
    (d + 2)) A → K} {g : GL (Fin (d + 2)) A}, (∀ u ∈ upperUnipGroup A (d + 2), φ₁ (u * g) = φ₂ (u
    * g)) → whittakerSucc κ d φ₁ g = whittakerSucc κ d φ₂ g := by
  induction d with
  | zero =>
    intro φ₁ φ₂ g hEq
    rw [whittakerSucc_zero, whittakerSucc_zero]
    exact congrArg (κ.vecHaar 0) (funext fun v ↦ by
      rw [map_one, mul_one, hEq (colUnipGL v) (colUnipGL_mem_upperUnip v)])
  | succ m ih =>
    intro φ₁ φ₂ g hEq
    rw [whittakerSucc_succ, whittakerSucc_succ]
    refine ih fun u hu ↦ ?_
    rw [mul_one]
    exact congrArg (κ.vecHaar (m + 1)) (funext fun v ↦ by
      rw [hEq _ ((upperUnipGroup A (m + 3)).mul_mem (colUnipGL_mem_upperUnip v)
        ((leviDiagHom_mem_upperUnip_iff u).mpr hu))])
/-- Right-coset invariant summand $N_{d+1}(E) \backslash \mathrm{GL}_{d+1}(E) \to K$. -/
noncomputable def shalikaQuotSummand (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A
  K) (d : ℕ) (φ : GL (Fin (d + 2)) A → K) (g : GL (Fin (d + 2)) A) : Quotient (rightRel
  (upperUnipGroup E (d + 1))) → K := fun c ↦ whittakerSucc κ d φ (GeneralLinearGroup.map
  (algebraMap E A) (leviDiagHom E (d + 1) (Quotient.out c)) * g)
/-- Shalika's mirabolic Whittaker sum at stage index `d`. -/
noncomputable def shalikaSuccSum (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A K) (d
  : ℕ) (φ : GL (Fin (d + 2)) A → K) (g : GL (Fin (d + 2)) A) : K := ∑ᶠ c : Quotient (rightRel
  (upperUnipGroup E (d + 1))), shalikaQuotSummand E κ d φ g c
/-- Rank-indexed Shalika mirabolic Whittaker sum over $N_{n-1}(E) \backslash
\mathrm{GL}_{n-1}(E)$. -/
noncomputable def shalikaMirabolicSum (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A
  K) {n : ℕ} (hn : 2 ≤ n) (φ : GL (Fin n) A → K) (g : GL (Fin n) A) : K := ∑ᶠ c : Quotient
  (rightRel (upperUnipGroup E (n - 1))), whittakerLinear κ hn φ (GeneralLinearGroup.map
  (algebraMap E A) (rankLeviHom E hn (Quotient.out c)) * g)
theorem shalikaMirabolicSum_succ_eq (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A K)
    (d : ℕ) (φ : GL (Fin (d + 2)) A → K) (g : GL (Fin (d + 2)) A) : shalikaMirabolicSum E κ
    (Nat.le_add_left 2 d) φ g = shalikaSuccSum E κ d φ g := by
  have hrl : ∀ γ : GL (Fin (d + 1)) E, rankLeviHom E (Nat.le_add_left 2 d) γ = leviDiagHom E (d +
    1) γ := fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ rfl)
  refine finsum_congr fun _ ↦ ?_
  simp only [hrl]
  rfl
section Equivariance
variable {E : Type*} [Field E] [Algebra E A]
theorem isAutomorphicKernel_inv {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) :
    IsAutomorphicKernel E κ⁻¹ :=
  ⟨fun x ↦ by
    change κ.baseChar (-algebraMap E A x) = 1
    rw [← RingHom.map_neg, hκ.1 (-x)],
   let ⟨a₀, ha₀⟩ := hκ.2.1
   ⟨-a₀, by
    change κ.baseChar (- -a₀) ≠ 1
    rwa [neg_neg]⟩,
   hκ.2.2.1, hκ.2.2.2⟩
theorem vecHaar_char_last_eq_zero {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) (d :
    ℕ) : κ.vecHaar d (fun v ↦ κ.baseChar (-(v (Fin.last d)))) = 0 := by
  obtain ⟨hE, ⟨a₀, ha₀⟩, _, hinv⟩ := hκ
  let g : (Fin (d + 1) → A) → K := fun v ↦ κ.baseChar (-(v (Fin.last d)))
  have hper : ∀ (x : Fin (d + 1) → E) (v : Fin (d + 1) → A), g (v + fun i ↦ algebraMap E A (x i))
    = g v := fun x v ↦ by
    simp only [g, Pi.add_apply, neg_add, map_add_eq_mul, ← RingHom.map_neg, hE (-(x (Fin.last
      d))), mul_one]
  have hsh := (hinv d g hper).1 (Pi.single (Fin.last d) (-a₀))
  have hsc : κ.vecHaar d (fun v ↦ g (v + Pi.single (Fin.last d) (-a₀))) = κ.baseChar a₀ *
    κ.vecHaar d g := by
    rw [show (fun v ↦ g (v + Pi.single (Fin.last d) (-a₀))) = κ.baseChar a₀ • g from
      funext fun v ↦ by
        simp only [g, Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
        rw [show -(v (Fin.last d) + -a₀) = a₀ + -(v (Fin.last d)) by ring,
          map_add_eq_mul], LinearMap.map_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (by linear_combination hsc.symm.trans hsh :
    (κ.baseChar a₀ - 1) * κ.vecHaar d g = 0)).resolve_left (sub_ne_zero.mpr ha₀)
private theorem periodic_colUnip_char {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) {d
    : ℕ} {φ : GL (Fin (d + 2)) A → K} (hφ : ∀ p ∈ mirabolicGroup E (d + 1), ∀ x, φ
    (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) (b : GL (Fin (d + 2)) A) (x : Fin (d +
    1) → E) (v : Fin (d + 1) → A) : φ (colUnipGL (v + fun i ↦ algebraMap E A (x i)) * b) *
    κ.baseChar (-((v + fun i ↦ algebraMap E A (x i)) (Fin.last d))) = φ (colUnipGL v * b) *
    κ.baseChar (-(v (Fin.last d))) := by
  have hc : colUnipGL (v + fun i ↦ algebraMap E A (x i)) = GeneralLinearGroup.map (algebraMap E
    A) (colUnipGL x) * colUnipGL v := by
    rw [← map_colUnipGL_hom (algebraMap E A) x]
    exact Units.ext ((congrArg colUnipMat (add_comm _ _)).trans (colUnipMat_add _ _))
  rw [hc, mul_assoc, hφ (colUnipGL x) (isMirabolicSucc_colUnipMat x).1]
  simp only [Pi.add_apply, neg_add, map_add_eq_mul, ← RingHom.map_neg, hκ.1 (-(x (Fin.last d))),
    mul_one]
theorem nextMirabolicStage_colUnip_mul {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ)
    (d : ℕ) {φ : GL (Fin (d + 2)) A → K} (hφ : ∀ p ∈ mirabolicGroup E (d + 1), ∀ x, φ
    (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) (v₀ : Fin (d + 1) → A) (g : GL (Fin (d
    + 2)) A) {h : GL (Fin (d + 1)) A} (hh : h ∈ upperUnipGroup A (d + 1)) : nextMirabolicStage κ
    d φ (colUnipGL v₀ * g) h = κ.baseChar (v₀ (Fin.last d)) * nextMirabolicStage κ d φ g h := by
  let w₀ : Fin (d + 1) → A := h.val.mulVec v₀
  let F : (Fin (d + 1) → A) → K := fun v ↦ φ (colUnipGL v * leviDiagHom A (d + 1) h * g) *
    κ.baseChar (-(v (Fin.last d)))
  have hw₀ : w₀ (Fin.last d) = v₀ (Fin.last d) := mulVec_last_of_mirabolic
    (isUpperUnip_mirabolic_and_topLeft hh).1 v₀
  have hfn : (fun v ↦ φ (colUnipGL v * leviDiagHom A (d + 1) h * (colUnipGL v₀ * g)) * κ.baseChar
    (-(v (Fin.last d)))) = κ.baseChar (v₀ (Fin.last d)) • fun v ↦ F (v + w₀) := funext fun v ↦ by
      have hc : leviDiagHom A (d + 1) h * colUnipGL v₀ = colUnipGL w₀ * leviDiagHom A (d + 1) h
        := Units.ext (leviDiagMat_mul_colUnipMat h.val v₀)
      have hm : colUnipGL v * leviDiagHom A (d + 1) h * (colUnipGL v₀ * g) = colUnipGL (v + w₀) *
        leviDiagHom A (d + 1) h * g := by
        rw [show colUnipGL v * leviDiagHom A (d + 1) h * (colUnipGL v₀ * g) =
          colUnipGL v * (leviDiagHom A (d + 1) h * colUnipGL v₀) * g by group, hc,
          ← mul_assoc (colUnipGL v),
          show colUnipGL v * colUnipGL w₀ = colUnipGL (v + w₀) from
            (Units.ext (colUnipMat_add v w₀)).symm]
      have hch : κ.baseChar (-(v (Fin.last d))) = κ.baseChar (v₀ (Fin.last d)) * κ.baseChar (-((v
        + w₀) (Fin.last d))) := by
        rw [Pi.add_apply, hw₀, ← map_add_eq_mul, show -(v (Fin.last d)) =
          v₀ (Fin.last d) + -(v (Fin.last d) + v₀ (Fin.last d)) by ring]
      simp only [F, Pi.smul_apply, smul_eq_mul, hm, hch]
      ring
  change κ.vecHaar d _ = κ.baseChar (v₀ (Fin.last d)) * κ.vecHaar d F
  rw [hfn, LinearMap.map_smul, smul_eq_mul]
  exact congrArg (κ.baseChar (v₀ (Fin.last d)) * ·)
    ((hκ.2.2.2 d F fun x v ↦ by
      simpa only [F, mul_assoc] using periodic_colUnip_char hκ hφ (leviDiagHom A (d + 1) h * g) x
        v).1 w₀)
theorem nextMirabolicStage_mirabolic_inv {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ)
    {d : ℕ} {φ : GL (Fin (d + 2)) A → K} (hφ : ∀ p ∈ mirabolicGroup E (d + 1), ∀ x, φ
    (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) (g : GL (Fin (d + 2)) A) {p : GL (Fin
    (d + 1)) E} (hp : p ∈ mirabolicGroup E d) (h : GL (Fin (d + 1)) A) : nextMirabolicStage κ d φ
    g (GeneralLinearGroup.map (algebraMap E A) p * h) = nextMirabolicStage κ d φ g h := by
  let ι₁ := GeneralLinearGroup.map (algebraMap E A) (n := Fin (d + 1))
  let ι₂ := GeneralLinearGroup.map (algebraMap E A) (n := Fin (d + 2))
  have hp' : IsMirabolicSucc (p⁻¹).val := (mirabolicGroup E d).inv_mem hp
  have hp_mir : IsMirabolicSucc (ι₁ p⁻¹).val := ⟨fun i ↦ by
      change algebraMap E A ((p⁻¹).val (Fin.last d) i.castSucc) = 0
      rw [hp'.1 i, map_zero],
     by
      change algebraMap E A ((p⁻¹).val (Fin.last d) (Fin.last d)) = 1
      rw [hp'.2, map_one]⟩
  have hfn : (fun v ↦ φ (colUnipGL v * leviDiagHom A (d + 1) (ι₁ p * h) * g) * κ.baseChar (-(v
    (Fin.last d)))) = fun v ↦ φ (colUnipGL ((ι₁ p⁻¹).val.mulVec v) * leviDiagHom A (d + 1) h * g)
    * κ.baseChar (-(((ι₁ p⁻¹).val.mulVec v) (Fin.last d))) := funext fun v ↦ by
    rw [← hφ (leviDiagHom E (d + 1) p⁻¹) (isMirabolicSucc_leviDiagMat (p⁻¹).val) _]
    have hg : ι₂ (leviDiagHom E (d + 1) p⁻¹) * (colUnipGL v * leviDiagHom A (d + 1) (ι₁ p * h) *
      g) = colUnipGL ((ι₁ p⁻¹).val.mulVec v) * leviDiagHom A (d + 1) h * g := by
      rw [← conj_leviDiagHom_colUnipGL (ι₁ p⁻¹) v, map_leviDiagHom_hom (algebraMap E A) (d + 1)
        p⁻¹, map_mul (leviDiagHom A (d + 1)), map_inv ι₁, map_inv (leviDiagHom A (d + 1))]
      group
    have hl : ((ι₁ p⁻¹).val.mulVec v) (Fin.last d) = v (Fin.last d) := mulVec_last_of_mirabolic
      hp_mir v
    rw [hg, hl]
  change κ.vecHaar d _ = κ.vecHaar d _
  rw [hfn]
  exact (hκ.2.2.2 d (fun v ↦ φ (colUnipGL v * leviDiagHom A (d + 1) h * g) *
    κ.baseChar (-(v (Fin.last d)))) fun x v ↦ by
      simpa only [mul_assoc] using periodic_colUnip_char hκ hφ (leviDiagHom A (d + 1) h * g) x
        v).2 p⁻¹
/-- Left $(N_{d+2}(A), \psi_N)$-transformation of `whittakerSucc`. -/
theorem whittakerSucc_upperUnip_mul {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) (d :
    ℕ) : ∀ {φ : GL (Fin (d + 2)) A → K}, (∀ p ∈ mirabolicGroup E (d + 1), ∀ x, φ
    (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) → ∀ (u : upperUnipGroup A (d + 2)) (g
    : GL (Fin (d + 2)) A), whittakerSucc κ d φ (u.1 * g) = (unipotentChar κ.baseChar (d + 1)
    u).val * whittakerSucc κ d φ g := by
  induction d with
  | zero =>
    intro φ hφ u g
    rw [whittakerSucc_zero, whittakerSucc_zero]
    let p : mirabolicGroup A 1 := ⟨u.1, (isUpperUnip_mirabolic_and_topLeft u.2).1⟩
    have hsl : mirabolicTopLeft A 1 p = 1 := Units.ext <| Matrix.ext fun i j ↦ by
      have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      have hj : j = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hi
      subst hj
      exact ((isUpperUnip_mirabolic_and_topLeft u.2).2.1 (Fin.last 0)).trans (Matrix.one_apply_eq
        (Fin.last 0)).symm
    have hu : u.1 = colUnipGL (mirabolicRadVec p) * leviDiagHom A 1 (1 : upperUnipGroup A 1).1 :=
      by
      simpa [hsl] using mirabolic_eq_colUnip_mul_levi p
    have hch := val_unipotentChar_colUnip_mul κ.baseChar 0 (mirabolicRadVec p) 1
    rw [show (⟨colUnipGL (mirabolicRadVec p) * leviDiagHom A 1 (1 : upperUnipGroup A 1).1, _⟩ :
      upperUnipGroup A 2) = u from Subtype.ext hu.symm, map_one, Units.val_one, mul_one] at hch
    rw [hu, show leviDiagHom A 1 (1 : upperUnipGroup A 1).1 = 1 from map_one _, mul_one, hch]
    exact nextMirabolicStage_colUnip_mul hκ 0 hφ (mirabolicRadVec p) g (upperUnipGroup A
      1).one_mem
  | succ m ih =>
    intro φ hφ u g
    let p : mirabolicGroup A (m + 2) := ⟨u.1, (isUpperUnip_mirabolic_and_topLeft u.2).1⟩
    let u' : upperUnipGroup A (m + 2) := ⟨mirabolicTopLeft A (m + 2) p,
      (isUpperUnip_mirabolic_and_topLeft u.2).2⟩
    have hu : u.1 = colUnipGL (mirabolicRadVec p) * leviDiagHom A (m + 2) u'.1 :=
      mirabolic_eq_colUnip_mul_levi p
    have hch : (unipotentChar κ.baseChar (m + 2) u).val = κ.baseChar (mirabolicRadVec p (Fin.last
      (m + 1))) * (unipotentChar κ.baseChar (m + 1) u').val := by
      have hu_sub : u = ⟨colUnipGL (mirabolicRadVec p) * leviDiagHom A (m + 2) u'.1,
        (upperUnipGroup A (m + 3)).mul_mem (colUnipGL_mem_upperUnip (mirabolicRadVec p))
        ((leviDiagHom_mem_upperUnip_iff u'.1).mpr u'.2)⟩ := Subtype.ext hu
      rw [hu_sub]
      exact val_unipotentChar_colUnip_mul κ.baseChar (m + 1) (mirabolicRadVec p) u'
    rw [hch, hu, mul_assoc]
    let g' := leviDiagHom A (m + 2) u'.1 * g
    have hc_st : whittakerSucc κ (m + 1) φ (colUnipGL (mirabolicRadVec p) * g') = κ.baseChar
      (mirabolicRadVec p (Fin.last (m + 1))) * whittakerSucc κ (m + 1) φ g' := by
      rw [whittakerSucc_succ, whittakerSucc_succ, whittakerSucc_congr_upper κ m (g := 1) (φ₂ :=
        κ.baseChar (mirabolicRadVec p (Fin.last (m + 1))) • nextMirabolicStage κ (m + 1) φ g')
        (fun h hh ↦ by
          simpa only [mul_one, Pi.smul_apply, smul_eq_mul] using nextMirabolicStage_colUnip_mul
            hκ (m + 1) hφ (mirabolicRadVec p) g' hh),
        LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    have hl_st : whittakerSucc κ (m + 1) φ g' = (unipotentChar κ.baseChar (m + 1) u').val *
      whittakerSucc κ (m + 1) φ g := by
      rw [whittakerSucc_succ, whittakerSucc_succ, show nextMirabolicStage κ (m + 1) φ g' = fun h
        ↦ nextMirabolicStage κ (m + 1) φ g (h * u'.1) from funext fun h ↦
          congrArg (κ.vecHaar (m + 1)) (funext fun v ↦ by
            dsimp [g']
            rw [← mul_assoc (colUnipGL v * leviDiagHom A (m + 2) h), mul_assoc (colUnipGL v), ←
              map_mul]),
        whittakerSucc_rightTranslate, one_mul]
      simpa only [mul_one] using ih (fun q hq h ↦ nextMirabolicStage_mirabolic_inv hκ hφ g hq h)
        u' 1
    rw [hc_st, hl_st, mul_assoc]
theorem shalikaQuotSummand_mk {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) {d : ℕ} {φ
    : GL (Fin (d + 2)) A → K} (hφ : ∀ p ∈ mirabolicGroup E (d + 1), ∀ x, φ
    (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) (g : GL (Fin (d + 2)) A) (γ : GL (Fin
    (d + 1)) E) : shalikaQuotSummand E κ d φ g (Quotient.mk (rightRel (upperUnipGroup E (d + 1)))
    γ) = whittakerSucc κ d φ (GeneralLinearGroup.map (algebraMap E A) (leviDiagHom E (d + 1) γ) *
    g) := by
  let q := Quotient.mk (rightRel (upperUnipGroup E (d + 1))) γ
  let u₀ := leviDiagHom E (d + 1) (γ * (Quotient.out q)⁻¹)
  have huE : u₀ ∈ upperUnipGroup E (d + 2) := (leviDiagHom_mem_upperUnip_iff _).mpr
    (rightRel_apply.mp (Quotient.exact (Quotient.out_eq q)))
  let ι := GeneralLinearGroup.map (algebraMap E A) (n := Fin (d + 2))
  have huA : ι u₀ ∈ upperUnipGroup A (d + 2) := ⟨fun i ↦ by
      change algebraMap E A (u₀.val i i) = 1
      rw [huE.1 i, map_one],
     fun i j hji ↦ by
      change algebraMap E A (u₀.val i j) = 0
      rw [huE.2 i j hji, map_zero]⟩
  have hγ : leviDiagHom E (d + 1) γ = u₀ * leviDiagHom E (d + 1) (Quotient.out q) := by
    dsimp [u₀]
    rw [← map_mul]
    exact congrArg (leviDiagHom E (d + 1)) (by group)
  change whittakerSucc κ d φ (ι (leviDiagHom E (d + 1) (Quotient.out q)) * g) = whittakerSucc κ d
    φ (ι (leviDiagHom E (d + 1) γ) * g)
  rw [hγ, map_mul, mul_assoc, whittakerSucc_upperUnip_mul hκ d hφ ⟨ι u₀, huA⟩]
  have hch1 : (unipotentChar κ.baseChar (d + 1) ⟨ι u₀, huA⟩).val = 1 := by
    change κ.baseChar (superdiagSucc (ι u₀).val) = 1
    rw [show superdiagSucc (ι u₀).val = algebraMap E A (superdiagSucc u₀.val) by
      simp [superdiagSucc, ι, map_sum], hκ.1]
  rw [hch1, one_mul]
end Equivariance
end WhittakerKernels
section InductiveUnfolding
private theorem finsum_prod_of_finite {α β M : Type*} [AddCommMonoid M] {H : α × β → M} (hH :
    (Function.support H).Finite) : (∑ᶠ p : α × β, H p) = ∑ᶠ a : α, ∑ᶠ b : β, H (a, b) := by
  classical
  let S : Finset (α × β) := hH.toFinset
  let A₀ : Finset α := S.image Prod.fst
  let B₀ : Finset β := S.image Prod.snd
  rw [finsum_eq_sum_of_support_subset H (s := A₀ ×ˢ B₀) (fun p hp ↦ Finset.mem_coe.mpr
    (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (hH.mem_toFinset.mpr hp),
    Finset.mem_image_of_mem _ (hH.mem_toFinset.mpr hp)⟩)), Finset.sum_product]
  simp_rw [show ∀ a : α, (∑ᶠ b : β, H (a, b)) = ∑ b ∈ B₀, H (a, b) from fun a ↦
    finsum_eq_sum_of_support_subset _ fun b hb ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem
    Prod.snd (hH.mem_toFinset.mpr hb))]
  refine (finsum_eq_sum_of_support_subset (fun a ↦ ∑ b ∈ B₀, H (a, b)) fun a ha ↦ ?_).symm
  by_contra haA
  exact ha (Finset.sum_eq_zero fun b _ ↦ by_contra fun hne ↦ haA (Finset.mem_coe.mpr
    (Finset.mem_image_of_mem Prod.fst (hH.mem_toFinset.mpr hne))))
private theorem map_rankLeviHom_mem {E A : Type*} [Field E] [CommRing A] [Algebra E A] {n : ℕ}
    (hn : 2 ≤ n) (γ : GL (Fin (n - 1)) E) : GeneralLinearGroup.map (algebraMap E A) (rankLeviHom
    E hn γ) ∈ mirabolicRankGroup A hn := by
  have hE := (rankLeviHom_mem_and_det hn γ).1
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  exact ⟨fun j hj ↦ by
    change algebraMap E A ((rankLeviHom E hn γ).val lastIdx j) = 0
    rw [hE.1 j hj, map_zero],
    by
    change algebraMap E A ((rankLeviHom E hn γ).val lastIdx lastIdx) = 1
    rw [hE.2, map_one]⟩
variable {A K : Type*} [CommRing A] [Field K]
/-- Zero-character constant-term projection along $U_{d+1}(A)$. -/
def colConstTerm (κ : WhittakerKernel A K) (d : ℕ) (φ : GL (Fin (d + 2)) A → K) (g : GL (Fin (d +
  2)) A) : K := κ.vecHaar d (fun v ↦ φ (colUnipGL v * g))
/-- Abelian Fourier coefficient at global covector $w \in E^{d+1}$. -/
def colFourierCoeff (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A K) (d : ℕ) (φ : GL
  (Fin (d + 2)) A → K) (g : GL (Fin (d + 2)) A) (w : Fin (d + 1) → E) : K := κ.vecHaar d (fun v ↦
  φ (colUnipGL v * g) * κ.baseChar (-(∑ j : Fin (d + 1), algebraMap E A (w j) * v j)))
/-- Compact abelian Fourier decomposition along $U_{d+1}(E) \backslash U_{d+1}(A)$. -/
def HasColFourier (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A K) (d : ℕ) (φ : GL
    (Fin (d + 2)) A → K) : Prop :=
  ∀ g : GL (Fin (d + 2)) A, (Function.support (fun w : {w : Fin (d + 1) → E // w ≠ 0} ↦
      colFourierCoeff E κ d φ g w.1)).Finite ∧
      φ g = colConstTerm κ d φ g +
        ∑ᶠ w : {w : Fin (d + 1) → E // w ≠ 0}, colFourierCoeff E κ d φ g w.1
/-- Inductive mirabolic cuspidality predicate across stage index `d : ℕ`. -/
def IsStageCusp (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A K) : ∀ d : ℕ, (GL (Fin
    (d + 2)) A → K) → Prop
  | 0, φ => (∀ p ∈ mirabolicGroup E 1, ∀ x,
        φ (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) ∧
        HasColFourier E κ 0 φ ∧ ∀ g, colConstTerm κ 0 φ g = 0
  | d + 1, φ => (∀ p ∈ mirabolicGroup E (d + 2), ∀ x,
        φ (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) ∧
        HasColFourier E κ (d + 1) φ ∧ (∀ g, colConstTerm κ (d + 1) φ g = 0) ∧
        ∀ g, IsStageCusp E κ d (nextMirabolicStage κ (d + 1) φ g) ∧
          (Function.support (shalikaQuotSummand E κ (d + 1) φ g)).Finite
/-- Rank-indexed mirabolic cuspidal expansion predicate on `GL (Fin n) A → K` for `2 ≤ n`. -/
def IsMirabolicCusp (E : Type*) [Field E] [Algebra E A] (κ : WhittakerKernel A K) {n : ℕ} (hn : 2
  ≤ n) (φ : GL (Fin n) A → K) : Prop := IsStageCusp E κ (n - 2) (fun x ↦ φ
  (GeneralLinearGroup.reindex A (finCongr (Nat.sub_add_cancel hn)) x))
section UnfoldingTheorems
variable {E : Type*} [Field E] [Algebra E A]
theorem colFourierCoeff_bottomRow_eq {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) {d
    : ℕ} {φ : GL (Fin (d + 2)) A → K} (hφ : ∀ p ∈ mirabolicGroup E (d + 1), ∀ x, φ
    (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) (g : GL (Fin (d + 2)) A) (γ : GL (Fin
    (d + 1)) E) : colFourierCoeff E κ d φ g (fun j ↦ γ.val (Fin.last d) j) = nextMirabolicStage κ
    d φ g (GeneralLinearGroup.map (algebraMap E A) γ) := by
  let ι₁ := GeneralLinearGroup.map (algebraMap E A) (n := Fin (d + 1))
  let F : (Fin (d + 1) → A) → K := fun v ↦ φ (colUnipGL v * leviDiagHom A (d + 1) (ι₁ γ) * g) *
    κ.baseChar (-(v (Fin.last d)))
  have hfn : (fun v : Fin (d + 1) → A ↦ φ (colUnipGL v * g) * κ.baseChar (-(∑ j : Fin (d + 1),
    algebraMap E A (γ.val (Fin.last d) j) * v j))) = fun v ↦ F ((ι₁ γ).val.mulVec v) := funext
    fun v ↦ by
    dsimp [F]
    have hc : leviDiagHom A (d + 1) (ι₁ γ) * colUnipGL v = colUnipGL ((ι₁ γ).val.mulVec v) *
      leviDiagHom A (d + 1) (ι₁ γ) := Units.ext (leviDiagMat_mul_colUnipMat (ι₁ γ).val v)
    rw [← hφ (leviDiagHom E (d + 1) γ) (isMirabolicSucc_leviDiagMat γ.val) (colUnipGL v * g),
      map_leviDiagHom_hom (algebraMap E A) (d + 1) γ, ← mul_assoc, hc]
    rfl
  change κ.vecHaar d _ = κ.vecHaar d F
  rw [hfn]
  exact (hκ.2.2.2 d F fun x v ↦ by
    simpa only [F, mul_assoc] using periodic_colUnip_char hκ hφ (leviDiagHom A (d + 1) (ι₁ γ) *
      g) x v).2 γ
theorem mirabolic_col_fourier_decomp {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) {d
    : ℕ} {φ : GL (Fin (d + 2)) A → K} (hφ : ∀ p ∈ mirabolicGroup E (d + 1), ∀ x, φ
    (GeneralLinearGroup.map (algebraMap E A) p * x) = φ x) (hfourier : HasColFourier E κ d φ) (g
    : GL (Fin (d + 2)) A) : φ g = colConstTerm κ d φ g + ∑ᶠ c : Quotient (rightRel
    (mirabolicGroup E d)), nextMirabolicStage κ d φ g (GeneralLinearGroup.map (algebraMap E A)
    (Quotient.out c)) := by
  rw [(hfourier g).2, ← finsum_comp_equiv (mirabolicOrbitEquiv E d)]
  refine congrArg (colConstTerm κ d φ g + ·) (finsum_congr fun c ↦ ?_)
  have hout : (mirabolicOrbitEquiv E d c).1 = fun j ↦ (Quotient.out c).val (Fin.last d) j := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rw [hout, colFourierCoeff_bottomRow_eq hκ hφ g (Quotient.out c)]
theorem shalikaSucc_unfolding {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) (d : ℕ) :
    ∀ {φ : GL (Fin (d + 2)) A → K}, IsStageCusp E κ d φ → ∀ g : GL (Fin (d + 2)) A, φ g =
    shalikaSuccSum E κ d φ g := by
  induction d with
  | zero =>
    intro φ ⟨hφ, hfour, hcusp⟩ g
    rw [mirabolic_col_fourier_decomp hκ hφ hfour g, hcusp g, zero_add]
    have hbot : mirabolicGroup E 0 = upperUnipGroup E 1 := by
      ext γ
      refine ⟨fun hm ↦ ⟨fun i ↦ (Fin.ext (Nat.lt_one_iff.mp i.isLt) : i = Fin.last 0) ▸ hm.2, fun
        i j hji ↦ ?_⟩, fun hu ↦ ⟨fun i ↦ False.elim (Nat.not_lt_zero i.val i.isLt), hu.1
        (Fin.last 0)⟩⟩
      rw [(Fin.ext (Nat.lt_one_iff.mp i.isLt) : i = Fin.last 0), (Fin.ext (Nat.lt_one_iff.mp
        j.isLt) : j = Fin.last 0)] at hji
      exact False.elim (lt_irrefl _ hji)
    rw [hbot]
    refine finsum_congr fun c ↦ ?_
    dsimp [shalikaQuotSummand, nextMirabolicStage]
    exact congrArg (κ.vecHaar 0) (funext fun v ↦ by
      rw [← map_leviDiagHom_hom (algebraMap E A) 1 (Quotient.out c), map_one, mul_one,
        mul_assoc])
  | succ m ih =>
    intro φ ⟨hφ, hfour, hcusp, hnext⟩ g
    rw [mirabolic_col_fourier_decomp hκ hφ hfour g, hcusp g, zero_add]
    have hst : ∀ c : Quotient (rightRel (mirabolicGroup E (m + 1))), nextMirabolicStage κ (m + 1)
      φ g (GeneralLinearGroup.map (algebraMap E A) (Quotient.out c)) = ∑ᶠ qδ : Quotient (rightRel
      (upperUnipGroup E (m + 1))), shalikaQuotSummand E κ (m + 1) φ g (mirabolicCosetEquiv E m
      (c, qδ)) := fun c ↦ by
      rw [ih (hnext g).1]
      refine finsum_congr fun qδ ↦ ?_
      let δ := Quotient.out qδ
      conv_rhs => rw [(Quotient.out_eq qδ).symm, mirabolicCosetEquiv_apply,
        shalikaQuotSummand_mk hκ hφ g]
      rw [whittakerSucc_succ]
      let ι₂ := GeneralLinearGroup.map (algebraMap E A) (n := Fin (m + 2))
      let ι₃ := GeneralLinearGroup.map (algebraMap E A) (n := Fin (m + 3))
      have hm : ι₃ (leviDiagHom E (m + 2) (leviDiagHom E (m + 1) δ * Quotient.out c)) =
        leviDiagHom A (m + 2) (ι₂ (leviDiagHom E (m + 1) δ) * ι₂ (Quotient.out c)) := by
        rw [← map_mul ι₂]
        exact map_leviDiagHom_hom (algebraMap E A) (m + 2) _
      change whittakerSucc κ m (nextMirabolicStage κ (m + 1) φ g) (ι₂ (leviDiagHom E (m + 1) δ) *
        ι₂ (Quotient.out c)) = whittakerSucc κ m (nextMirabolicStage κ (m + 1) φ (ι₃ (leviDiagHom
        E (m + 2) (leviDiagHom E (m + 1) δ * Quotient.out c)) * g)) 1
      rw [show nextMirabolicStage κ (m + 1) φ (ι₃ (leviDiagHom E (m + 2) (leviDiagHom E (m + 1) δ
        * Quotient.out c)) * g) = fun h ↦ nextMirabolicStage κ (m + 1) φ g (h * (ι₂ (leviDiagHom
        E (m + 1) δ) * ι₂ (Quotient.out c))) from
        funext fun h ↦ congrArg (κ.vecHaar (m + 1)) (funext fun v ↦ by
          rw [hm, ← mul_assoc (colUnipGL v * leviDiagHom A (m + 2) h), mul_assoc (colUnipGL v), ←
            map_mul]),
        whittakerSucc_rightTranslate, one_mul]
    simp_rw [hst]
    exact (finsum_prod_of_finite ((hnext g).2.preimage (mirabolicCosetEquiv E
      m).injective.injOn)).symm.trans (finsum_comp_equiv (mirabolicCosetEquiv E m))
/-- Shalika's rank-$n$ mirabolic Whittaker unfolding theorem (Shalika 1974, Theorem 5.9). -/
theorem shalika_mirabolic_unfolding {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ)
    {n : ℕ} (hn : 2 ≤ n) {φ : GL (Fin n) A → K} (hcusp : IsMirabolicCusp E κ hn φ)
    (g : GL (Fin n) A) : φ g = shalikaMirabolicSum E κ hn φ g := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [shalikaMirabolicSum_succ_eq]
  exact shalikaSucc_unfolding hκ d hcusp g
theorem cuspForm_mirabolic_vanish {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ)
    {n : ℕ} (hn : 2 ≤ n) {φ : GL (Fin n) A → K} (hcusp : IsMirabolicCusp E κ hn φ)
    (hW : ∀ p ∈ mirabolicRankGroup A hn, whittakerLinear κ hn φ p = 0) {p : GL (Fin n) A}
    (hp : p ∈ mirabolicRankGroup A hn) : φ p = 0 := by
  rw [shalika_mirabolic_unfolding hκ hn hcusp p]
  exact finsum_eq_zero_of_forall_eq_zero fun c ↦ hW _ ((mirabolicRankGroup A hn).mul_mem
    (map_rankLeviHom_mem hn (Quotient.out c)) hp)
/-- Global Whittaker injectivity: $W_\varphi = 0 \implies \varphi = 0$. -/
theorem cuspForm_eq_zero_of_whittaker_zero {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ)
    {n : ℕ} (hn : 2 ≤ n) {φ : GL (Fin n) A → K} (hcusp : IsMirabolicCusp E κ hn φ)
    (hW : whittakerLinear κ hn φ = 0) : φ = 0 :=
  funext fun g ↦ by
    rw [shalika_mirabolic_unfolding hκ hn hcusp g, Pi.zero_apply]
    dsimp [shalikaMirabolicSum]
    rw [hW]
    exact finsum_eq_zero_of_forall_eq_zero fun _ ↦ rfl
theorem cuspForm_whittaker_injective {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ)
    {n : ℕ} (hn : 2 ≤ n) {φ₁ φ₂ : GL (Fin n) A → K} (h₁ : IsMirabolicCusp E κ hn φ₁)
    (h₂ : IsMirabolicCusp E κ hn φ₂)
    (hEq : whittakerLinear κ hn φ₁ = whittakerLinear κ hn φ₂) : φ₁ = φ₂ :=
  funext fun g ↦ by
    rw [shalika_mirabolic_unfolding hκ hn h₁ g, shalika_mirabolic_unfolding hκ hn h₂ g]
    exact finsum_congr fun _ ↦ congrFun hEq _
/-- Strict global genericity: $\varphi \ne 0 \implies \exists g,\,W_\varphi(g) \ne 0$. -/
theorem exists_whittaker_ne_zero_of_cuspForm {κ : WhittakerKernel A K}
    (hκ : IsAutomorphicKernel E κ) {n : ℕ} (hn : 2 ≤ n) {φ : GL (Fin n) A → K}
    (hcusp : IsMirabolicCusp E κ hn φ) (hne : φ ≠ 0) :
    ∃ g : GL (Fin n) A, whittakerLinear κ hn φ g ≠ 0 := by
  by_contra hall
  exact hne (cuspForm_eq_zero_of_whittaker_zero hκ hn hcusp (funext fun g ↦ by_contra fun hg ↦
    hall ⟨g, hg⟩))
end UnfoldingTheorems
end InductiveUnfolding
section GlobalNumberField
variable (E : Type*) [Field E] [NumberField E] {K : Type*} [Field K]
/-- Canonical diagonal embedding $\mathrm{GL}_n(E) \to^* \mathrm{GL}_n(\mathbb{A}_E)$. -/
noncomputable def globalAdeleDiagHom (n : ℕ) : GL (Fin n) E →* GL (Fin n) (AdeleRing
  (RingOfIntegers E) E) := GeneralLinearGroup.map (algebraMap E (AdeleRing (RingOfIntegers E) E))
theorem globalAdeleDiagHom_rankLevi_mem {n : ℕ} (hn : 2 ≤ n) (γ : GL (Fin (n - 1)) E) :
  globalAdeleDiagHom E n (rankLeviHom E hn γ) ∈ mirabolicRankGroup (AdeleRing (RingOfIntegers E)
  E) hn := map_rankLeviHom_mem hn γ
/-- Global adelic Shalika mirabolic Whittaker sum on $\mathrm{GL}_n(\mathbb{A}_E)$. -/
noncomputable def adelicShalikaSum (κ : WhittakerKernel (AdeleRing (RingOfIntegers E) E) K) {n :
  ℕ} (hn : 2 ≤ n) (φ : GL (Fin n) (AdeleRing (RingOfIntegers E) E) → K) (g : GL (Fin n)
  (AdeleRing (RingOfIntegers E) E)) : K := ∑ᶠ c : Quotient (rightRel (upperUnipGroup E (n - 1))),
  whittakerLinear κ hn φ (globalAdeleDiagHom E n (rankLeviHom E hn (Quotient.out c)) * g)
/-- Global number-field specialization of Shalika's mirabolic Whittaker unfolding. -/
theorem adelic_shalika_unfolding {κ : WhittakerKernel (AdeleRing (RingOfIntegers E) E) K} (hκ :
  IsAutomorphicKernel E κ) {n : ℕ} (hn : 2 ≤ n) {φ : GL (Fin n) (AdeleRing (RingOfIntegers E) E)
  → K} (hcusp : IsMirabolicCusp E κ hn φ) (g : GL (Fin n) (AdeleRing (RingOfIntegers E) E)) : φ g
  = adelicShalikaSum E κ hn φ g := shalika_mirabolic_unfolding hκ hn hcusp g
/-- Global number-field Whittaker injectivity on $\mathrm{GL}_n(\mathbb{A}_E)$. -/
theorem adelic_cuspForm_whittaker_injective {κ : WhittakerKernel (AdeleRing (RingOfIntegers E) E)
  K} (hκ : IsAutomorphicKernel E κ) {n : ℕ} (hn : 2 ≤ n) {φ₁ φ₂ : GL (Fin n) (AdeleRing
  (RingOfIntegers E) E) → K} (h₁ : IsMirabolicCusp E κ hn φ₁) (h₂ : IsMirabolicCusp E κ hn φ₂)
  (hEq : whittakerLinear κ hn φ₁ = whittakerLinear κ hn φ₂) : φ₁ = φ₂ :=
  cuspForm_whittaker_injective hκ hn h₁ h₂ hEq
end GlobalNumberField
section GroundInstances
/-- Closed rational-complex Whittaker kernel on $\mathbb{Q}(\sqrt{2})$. -/
noncomputable def ratQuadKernel : WhittakerKernel (QuadraticAlgebra ℚ 2 0) ℂ :=
  { vecHaar := fun d ↦
      { toFun := fun f ↦ (2 : ℂ)⁻¹ * (f 0 + f (Pi.single (Fin.last d) ⟨0, 1⟩))
        map_add' := fun _ _ ↦ by
          simp only [Pi.add_apply]
          ring
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    baseChar :=
      { toFun := fun z ↦ Complex.exp (↑Real.pi * Complex.I * (z.im : ℂ))
        map_zero_eq_one' := (by simp), map_add_eq_mul' := fun z₁ z₂ ↦ show
          Complex.exp (↑Real.pi * Complex.I * ((z₁.im + z₂.im : ℚ) : ℂ)) = _ by
            push_cast
            rw [← Complex.exp_add]
            exact congrArg Complex.exp (by ring) } }
theorem ratQuadKernel_eval : WhittakerKernel.baseChar ratQuadKernel ⟨0, 1⟩ = -1 ∧ (∀ q : ℚ,
    ratQuadKernel.baseChar (algebraMap ℚ (QuadraticAlgebra ℚ 2 0) q) = 1) ∧ ratQuadKernel.vecHaar
    0 1 = 1 ∧ ratQuadKernel.vecHaar 0 (fun v ↦ ratQuadKernel.baseChar (v (Fin.last 0))) = 0 := by
  have hs : ratQuadKernel.baseChar ⟨0, 1⟩ = -1 := show Complex.exp (↑Real.pi * Complex.I * ((1 :
    ℚ) : ℂ)) = -1 by
      rw [Rat.cast_one, mul_one, Complex.exp_pi_mul_I]
  refine ⟨hs, fun q ↦ show Complex.exp (↑Real.pi * Complex.I *
    ((algebraMap ℚ (QuadraticAlgebra ℚ 2 0) q).im : ℂ)) = 1 by simp,
    show (2 : ℂ)⁻¹ * (1 + 1) = 1 by norm_num, ?_⟩
  change (2 : ℂ)⁻¹ * (ratQuadKernel.baseChar ((0 : Fin (0 + 1) → _) (Fin.last 0)) +
    ratQuadKernel.baseChar ((Pi.single (Fin.last 0) ⟨0, 1⟩ : Fin (0 + 1) → QuadraticAlgebra ℚ 2
    0) (Fin.last 0))) = 0
  rw [Pi.zero_apply, Pi.single_eq_same, map_zero_eq_one, hs]
  norm_num
private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (Nat.lt_succ_iff_lt_or_eq.mp (ZMod.val_lt x)).elim (fun h ↦ Or.inl (ZMod.val_injective 2
  (Nat.lt_one_iff.mp h))) (fun h ↦ Or.inr (ZMod.val_injective 2 h))
private theorem neg_one_pow_zmod_add (x y : ZMod 2) : (-1 : ℚ) ^ (x + y).val = (-1 : ℚ) ^ x.val *
    (-1 : ℚ) ^ y.val := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl
  · simp
  · rcases zmod_two_eq_zero_or_one y with rfl | rfl
    · simp
    · rw [show ((1 : ZMod 2) + 1).val = 0 by decide, show (1 : ZMod 2).val = 1 from rfl]
      norm_num
/-- Semilocal dyadic rational Whittaker kernel on $\mathbb{F}_2 \times \mathbb{F}_2$. -/
def dyadicKernel : WhittakerKernel (ZMod 2 × ZMod 2) ℚ :=
  { vecHaar := fun d ↦
      { toFun := fun f ↦ ((2 : ℚ) ^ (d + 1))⁻¹ * ∑ t : Fin (d + 1) → ZMod 2, f (fun i ↦ (0, t i))
        map_add' := (fun _ _ ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add])
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
          ring }
    baseChar :=
      { toFun := fun p ↦ (-1 : ℚ) ^ (p.2 - p.1).val, map_zero_eq_one' := (by decide)
        map_add_eq_mul' := fun p₁ p₂ ↦ by
          rw [show (p₁ + p₂).2 - (p₁ + p₂).1 = (p₁.2 - p₁.1) + (p₂.2 - p₂.1) from
            show (p₁.2 + p₂.2) - (p₁.1 + p₂.1) = _ by ring, neg_one_pow_zmod_add] } }
private theorem vecHaar_dyadic_zero (f : (Fin (0 + 1) → ZMod 2 × ZMod 2) → ℚ) :
    dyadicKernel.vecHaar 0 f = (2 : ℚ)⁻¹ * (f (fun _ ↦ (0, 0)) + f (fun _ ↦ (0, 1))) :=
  show ((2 : ℚ) ^ 1)⁻¹ * (∑ t : Fin (0 + 1) → ZMod 2, f (fun i ↦ (0, t i))) = _ by
    rw [pow_one, show (Finset.univ : Finset (Fin (0 + 1) → ZMod 2)) = {fun _ ↦ 0, fun _ ↦ 1} by
      decide, Finset.sum_pair (by decide)]
theorem dyadicKernel_eval : dyadicKernel.baseChar (0, 1) = -1 ∧ dyadicKernel.baseChar (1, 1) = 1
    ∧ dyadicKernel.vecHaar 0 1 = 1 ∧ dyadicKernel.vecHaar 0 (fun v ↦ dyadicKernel.baseChar (v
    (Fin.last 0))) = 0 :=
  ⟨by decide, by decide, by norm_num [vecHaar_dyadic_zero],
    by norm_num [vecHaar_dyadic_zero, show dyadicKernel.baseChar (0, 0) = 1 by decide,
      show dyadicKernel.baseChar (0, 1) = -1 by decide]⟩
theorem isAutomorphicKernel_dyadicKernel : IsAutomorphicKernel (ZMod 2) dyadicKernel := by
  refine ⟨fun x ↦ show (-1 : ℚ) ^ (x - x).val = 1 by simp, ⟨(0, 1), by decide⟩,
    fun d ↦ show ((2 : ℚ) ^ (d + 1))⁻¹ * ∑ _ : Fin (d + 1) → ZMod 2, (1 : ℚ) = 1 by
      simp [Finset.card_univ, ZMod.card],
    fun d f hper ↦ ⟨fun v₀ ↦ ?_, fun γ ↦ ?_⟩⟩
  · refine congrArg (((2 : ℚ) ^ (d + 1))⁻¹ * ·) <| Fintype.sum_equiv (Equiv.addRight (fun i : Fin
      (d + 1) ↦ (v₀ i).2 - (v₀ i).1)) (fun t ↦ f ((fun i ↦ (0, t i)) + v₀)) (fun t ↦ f (fun i ↦
      (0, t i))) fun t ↦ ?_
    change f ((fun i ↦ (0, t i)) + v₀) = f (fun i ↦ (0, t i + ((v₀ i).2 - (v₀ i).1)))
    rw [← hper (fun i ↦ (v₀ i).1) (fun i ↦ (0, t i + ((v₀ i).2 - (v₀ i).1)))]
    exact congrArg f (funext fun i ↦ Prod.ext rfl
      (show t i + (v₀ i).2 = (t i + ((v₀ i).2 - (v₀ i).1)) + (v₀ i).1 by ring))
  · let eγ : (Fin (d + 1) → ZMod 2) ≃ (Fin (d + 1) → ZMod 2) :=
      { toFun := γ.val.mulVec, invFun := (γ⁻¹).val.mulVec
        left_inv := (fun _ ↦ by simp [Matrix.mulVec_mulVec])
        right_inv := (fun _ ↦ by simp [Matrix.mulVec_mulVec]) }
    exact congrArg (((2 : ℚ) ^ (d + 1))⁻¹ * ·) <| Fintype.sum_equiv eγ _ _ fun t ↦ congrArg f <|
      funext fun i ↦ Prod.ext (by simp [Matrix.mulVec, dotProduct, Prod.fst_sum])
      (by simp [Matrix.mulVec, dotProduct, Prod.snd_sum, eγ])
/-- Left matrix-vector permutation action of $\mathrm{GL}_n(R)$ on $R^n$. -/
def vecPermHom (n : ℕ) (R : Type*) [CommRing R] : GL (Fin n) R →* Equiv.Perm (Fin n → R) :=
  { toFun := fun g ↦
      { toFun := g.val.mulVec, invFun := (g⁻¹).val.mulVec
        left_inv := (fun _ ↦ by simp [Matrix.mulVec_mulVec])
        right_inv := (fun _ ↦ by simp [Matrix.mulVec_mulVec]) }
    map_one' := Equiv.ext fun _ ↦ funext fun _ ↦ by simp
    map_mul' := fun _ _ ↦ Equiv.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.mulVec_mulVec] }
@[scoped simp] theorem vecPermHom_apply {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R)
    (v : Fin n → R) : vecPermHom n R g v = g.val.mulVec v := rfl
/-- Sign character $\mathrm{GL}_2(\mathbb{F}_2) \to^* \mathbb{Z}^\times$ via `vecPermHom`. -/
def dyadicSignHom : GL (Fin 2) (ZMod 2) →* ℤˣ := Equiv.Perm.sign.comp (vecPermHom 2 (ZMod 2))
theorem dyadicSignHom_shear : dyadicSignHom (colUnipGL (Pi.single (Fin.last 0) (1 : ZMod 2))) =
    -1 := by decide
/-- Cuspidal sign automorphic form on $\mathrm{GL}_2(\mathbb{F}_2 \times \mathbb{F}_2)$. -/
def dyadicSignForm (g : GL (Fin 2) (ZMod 2 × ZMod 2)) : ℚ :=
  let π₁ := GeneralLinearGroup.map (RingHom.fst (ZMod 2) (ZMod 2)) (n := Fin 2)
  let π₂ := GeneralLinearGroup.map (RingHom.snd (ZMod 2) (ZMod 2)) (n := Fin 2)
  ((dyadicSignHom ((π₁ g)⁻¹ * π₂ g) : ℤ) : ℚ)
private theorem dyadicSignForm_shear_neg (g : GL (Fin 2) (ZMod 2 × ZMod 2)) : dyadicSignForm
    (colUnipGL (fun _ : Fin (0 + 1) ↦ ((0, 1) : ZMod 2 × ZMod 2)) * g) = -dyadicSignForm g := by
  let p₁ : Fin (0 + 1) → ZMod 2 × ZMod 2 := fun _ ↦ (0, 1)
  let π₁ := GeneralLinearGroup.map (RingHom.fst (ZMod 2) (ZMod 2)) (n := Fin 2)
  let π₂ := GeneralLinearGroup.map (RingHom.snd (ZMod 2) (ZMod 2)) (n := Fin 2)
  have hπ₁ : π₁ (colUnipGL p₁) = 1 := by decide
  have hπ₂ : π₂ (colUnipGL p₁) = colUnipGL (Pi.single (Fin.last 0) (1 : ZMod 2)) := by decide
  have hcn : (dyadicSignHom (π₁ g))⁻¹ * -1 * dyadicSignHom (π₁ g) = -1 := by
    rcases Int.units_eq_one_or (dyadicSignHom (π₁ g)) with hs | hs
    · rw [hs]
      decide
    · rw [hs]
      decide
  change ((dyadicSignHom ((π₁ (colUnipGL p₁ * g))⁻¹ * π₂ (colUnipGL p₁ * g)) : ℤ) : ℚ) =
    -((dyadicSignHom ((π₁ g)⁻¹ * π₂ g) : ℤ) : ℚ)
  rw [map_mul π₁, map_mul π₂, hπ₁, hπ₂, one_mul, show (π₁ g)⁻¹ * (colUnipGL (Pi.single (Fin.last
    0) (1 : ZMod 2)) * π₂ g) = ((π₁ g)⁻¹ * colUnipGL (Pi.single (Fin.last 0) (1 : ZMod 2)) * π₁
    g) *
        ((π₁ g)⁻¹ * π₂ g) by group,
    map_mul dyadicSignHom, map_mul dyadicSignHom, map_mul dyadicSignHom, map_inv dyadicSignHom,
    dyadicSignHom_shear, hcn,
    Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
    neg_one_mul]
theorem hasColFourier_dyadicSignForm : HasColFourier (ZMod 2) dyadicKernel 0 dyadicSignForm := by
  intro g
  refine ⟨Set.toFinite _, ?_⟩
  let w₁ : {w : Fin (0 + 1) → ZMod 2 // w ≠ 0} := ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h
    (Fin.last 0))⟩
  have hw_cases : ∀ v : Fin (0 + 1) → ZMod 2, v = 0 ∨ v = fun _ ↦ 1 := by decide
  rw [finsum_eq_single _ w₁ (fun ⟨w, hw⟩ hne ↦ False.elim (hne (Subtype.ext ((hw_cases
    w).resolve_left hw)))), colConstTerm, colFourierCoeff, vecHaar_dyadic_zero,
    vecHaar_dyadic_zero]
  have hz : colUnipGL (fun _ : Fin (0 + 1) ↦ ((0, 0) : ZMod 2 × ZMod 2)) = 1 := Units.ext
    (colUnipMat_zero _ _)
  have hs0 : (∑ j : Fin (0 + 1), algebraMap (ZMod 2) (ZMod 2 × ZMod 2) (w₁.1 j) * (0, 0)) = 0 :=
    by decide
  have hs1 : (∑ j : Fin (0 + 1), algebraMap (ZMod 2) (ZMod 2 × ZMod 2) (w₁.1 j) * ((0 : ZMod 2),
    (1 : ZMod 2))) = (0, 1) :=
    by decide
  rw [hz, one_mul, dyadicSignForm_shear_neg, hs0, neg_zero, map_zero_eq_one, hs1,
    show dyadicKernel.baseChar (-(0, 1)) = -1 by decide]
  ring
theorem isStageCusp_dyadicSignForm : IsStageCusp (ZMod 2) dyadicKernel 0 dyadicSignForm := by
  refine ⟨fun γ _ g ↦ ?_, hasColFourier_dyadicSignForm, fun g ↦ ?_⟩
  · let π₁ := GeneralLinearGroup.map (RingHom.fst (ZMod 2) (ZMod 2)) (n := Fin 2)
    let π₂ := GeneralLinearGroup.map (RingHom.snd (ZMod 2) (ZMod 2)) (n := Fin 2)
    let Δ := GeneralLinearGroup.map (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)) (n := Fin 2)
    change ((dyadicSignHom ((π₁ (Δ γ * g))⁻¹ * π₂ (Δ γ * g)) : ℤ) : ℚ) = ((dyadicSignHom ((π₁
      g)⁻¹ * π₂ g) : ℤ) : ℚ)
    rw [map_mul π₁, map_mul π₂, show π₁ (Δ γ) = γ from Units.ext rfl,
      show π₂ (Δ γ) = γ from Units.ext rfl, show (γ * π₁ g)⁻¹ * (γ * π₂ g) = (π₁ g)⁻¹ * π₂ g by
        group]
  · rw [colConstTerm, vecHaar_dyadic_zero, show colUnipGL (fun _ : Fin (0 + 1) ↦ ((0, 0) : ZMod 2
      × ZMod 2)) = 1 from Units.ext (colUnipMat_zero _ _), one_mul, dyadicSignForm_shear_neg]
    ring
theorem isMirabolicCusp_dyadicSignForm : IsMirabolicCusp (ZMod 2) dyadicKernel (Nat.le_refl 2)
  dyadicSignForm := isStageCusp_dyadicSignForm
theorem dyadicSignForm_whittaker_eval : dyadicSignForm 1 = 1 ∧ whittakerLinear dyadicKernel
    (Nat.le_refl 2) dyadicSignForm 1 = 1 ∧ shalikaMirabolicSum (ZMod 2) dyadicKernel (Nat.le_refl
    2) dyadicSignForm 1 = 1 := by
  have h1 : dyadicSignForm 1 = 1 := by decide
  refine ⟨h1, ?_, (shalika_mirabolic_unfolding isAutomorphicKernel_dyadicKernel (Nat.le_refl 2)
    isMirabolicCusp_dyadicSignForm 1).symm.trans h1⟩
  change whittakerSucc dyadicKernel 0 dyadicSignForm 1 = 1
  rw [whittakerSucc_zero, nextMirabolicStage, vecHaar_dyadic_zero, map_one, mul_one, mul_one,
    mul_one, mul_one,
    show dyadicSignForm (colUnipGL (fun _ : Fin (0 + 1) ↦ (0, 0))) = 1 by decide,
    show dyadicSignForm (colUnipGL (fun _ : Fin (0 + 1) ↦ (0, 1))) = -1 by decide,
    show dyadicKernel.baseChar (-(0, 0)) = 1 by decide,
    show dyadicKernel.baseChar (-(0, 1)) = -1 by decide]
  norm_num
end GroundInstances
section SharpnessCounterexamples
/-- Constant automorphic function $\varphi \equiv c$ on $\mathrm{GL}_n(A)$. -/
def constAutoForm (n : ℕ) (A : Type*) [CommRing A] {K : Type*} (c : K) : GL (Fin n) A → K := fun
    _ ↦ c
/-- Sharpness 1: Constant automorphic functions have zero Whittaker function and Shalika sum. -/
theorem constAutoForm_whittaker_zero {E A K : Type*} [Field E] [CommRing A] [Algebra E A] [Field
    K] {κ : WhittakerKernel A K} (hκ : IsAutomorphicKernel E κ) {n : ℕ} (hn : 2 ≤ n) {c : K} (hc
    : c ≠ 0) : (∀ (γ : GL (Fin n) E) (g : GL (Fin n) A), constAutoForm n A c
    (GeneralLinearGroup.map (algebraMap E A) γ * g) = constAutoForm n A c g) ∧ whittakerLinear κ
    hn (constAutoForm n A c) = 0 ∧ shalikaMirabolicSum E κ hn (constAutoForm n A c) 1 = 0 ∧
    constAutoForm n A c 1 ≠ shalikaMirabolicSum E κ hn (constAutoForm n A c) 1 := by
  have hns : ∀ (k : ℕ) (g : GL (Fin (k + 2)) A), nextMirabolicStage κ k (constAutoForm (k + 2) A
    c) g = 0 := fun k _ ↦ funext fun _ ↦ by
    change κ.vecHaar k _ = 0
    rw [show (fun v : Fin (k + 1) → A ↦ constAutoForm (k + 2) A c _ * κ.baseChar (-(v (Fin.last
      k)))) = c • fun v ↦ κ.baseChar (-(v (Fin.last k))) from funext fun _ ↦ rfl,
      LinearMap.map_smul, vecHaar_char_last_eq_zero hκ k, smul_zero]
  have hz : ∀ d : ℕ, whittakerSucc κ d (constAutoForm (d + 2) A c) = 0 := fun d ↦ by
    induction d with
    | zero => exact funext fun g ↦ by simp [whittakerSucc_zero, hns 0 g]
    | succ m _ => exact funext fun g ↦ by simp [whittakerSucc_succ, hns (m + 1) g]
  have hW : whittakerLinear κ hn (constAutoForm n A c) = 0 := funext fun _ ↦ congrFun (hz (n -
    2)) _
  have hsum : shalikaMirabolicSum E κ hn (constAutoForm n A c) 1 = 0 := by
    simp [shalikaMirabolicSum, hW]
  exact ⟨fun _ _ ↦ rfl, hW, hsum, hsum ▸ hc⟩
theorem adelic_constAutoForm_sum_ne (E : Type*) [Field E] [NumberField E] {K : Type*} [Field K]
    {κ : WhittakerKernel (AdeleRing (RingOfIntegers E) E) K} (hκ : IsAutomorphicKernel E κ)
    {n : ℕ} (hn : 2 ≤ n) {c : K} (hc : c ≠ 0) : whittakerLinear κ hn
    (constAutoForm n (AdeleRing (RingOfIntegers E) E) c) = 0 ∧ adelicShalikaSum E κ hn
    (constAutoForm n (AdeleRing (RingOfIntegers E) E) c) 1 = 0 ∧ constAutoForm n (AdeleRing
    (RingOfIntegers E) E) c 1 ≠ adelicShalikaSum E κ hn (constAutoForm n (AdeleRing
    (RingOfIntegers E) E) c) 1 :=
  let h := constAutoForm_whittaker_zero hκ hn hc
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩
/-- Degenerate simple-root character on $N_3(A)$ vanishing on the second simple root. -/
def degenSimpleRootChar {A K : Type*} [CommRing A] [Field K] (ψ : AddChar A K) : upperUnipGroup A
    3 →* Kˣ :=
  { toFun := fun u ↦
      { val := ψ (u.1.val 0 1), inv := ψ (-(u.1.val 0 1))
        val_inv := (by rw [← map_add_eq_mul, add_neg_cancel, map_zero_eq_one])
        inv_val := (by rw [← map_add_eq_mul, neg_add_cancel, map_zero_eq_one]) }
    map_one' := Units.ext <| show ψ ((1 : Matrix (Fin 3) (Fin 3) A) 0 1) = 1 by
      rw [Matrix.one_apply_ne (by decide), map_zero_eq_one]
    map_mul' := fun u v ↦ Units.ext <| show
      ψ ((u.1.val * v.1.val) 0 1) = ψ (u.1.val 0 1) * ψ (v.1.val 0 1) by
        rw [Matrix.mul_apply, Fin.sum_univ_three, u.2.1 0, one_mul, v.2.1 1, mul_one, v.2.2 2 1
          (by decide), mul_zero, add_zero, add_comm, map_add_eq_mul] }
theorem degenSimpleRootChar_colUnip_one {A K : Type*} [CommRing A] [Field K] (ψ : AddChar A K) (w
    : Fin 2 → A) : degenSimpleRootChar ψ ⟨colUnipGL w, colUnipGL_mem_upperUnip w⟩ = 1 :=
  Units.ext <| show ψ (topLeftSubmat (colUnipMat w) 0 1) = 1 by
    rw [(isMirabolicSucc_colUnipMat w).2.1, Matrix.one_apply_ne (by decide), map_zero_eq_one]
/-- Degenerate rank-$3$ Whittaker operator attached to `degenSimpleRootChar`. -/
def degenerateRootWhittaker {A K : Type*} [CommRing A] [Field K] (κ : WhittakerKernel A K) (φ :
  GL (Fin 3) A → K) (g : GL (Fin 3) A) : K := κ.vecHaar 0 fun x ↦ colConstTerm κ 1 φ (leviDiagHom
  A 2 (colUnipGL x) * g) * κ.baseChar (-(x (Fin.last 0)))
/-- Sharpness 2a: Degenerate simple-root character collapses every rank-$3$ cusp form to $0$. -/
theorem degenerateRootWhittaker_eq_zero {E A K : Type*} [Field E] [CommRing A] [Algebra E A]
    [Field K] {κ : WhittakerKernel A K} {φ : GL (Fin 3) A → K}
    (hcusp : IsMirabolicCusp E κ (by decide : 2 ≤ 3) φ) : degenerateRootWhittaker κ φ = 0 := by
  have hct : ∀ b, colConstTerm κ 1 φ b = 0 := by
    simpa [show (fun x ↦ φ (GeneralLinearGroup.reindex A
      (finCongr (Nat.sub_add_cancel (by decide : 2 ≤ 3))) x)) = φ from
        funext fun x ↦ congrArg φ (Units.ext (Matrix.ext fun _ _ ↦ rfl))] using hcusp.2.2.1
  exact funext fun g ↦ show κ.vecHaar 0 _ = 0 by
    rw [show (fun x ↦ colConstTerm κ 1 φ (leviDiagHom A 2 (colUnipGL x) * g) *
      κ.baseChar (-(x (Fin.last 0)))) = 0 from funext fun _ ↦ by simp [hct], LinearMap.map_zero]
/-- Sharpness 2b: Weyl swap matrix fixes $0$ while lying outside $P_2(\mathbb{Q})$. -/
theorem ratSwapGL2_stabilizes_zero : ∃ w₀ : GL (Fin 2) ℚ, (w₀⁻¹).valᵀ.mulVec (0 : Fin 2 → ℚ) = 0
  ∧ w₀ ∉ mirabolicGroup ℚ 1 := ⟨GeneralLinearGroup.mk'' (Matrix.of ![![(0 : ℚ), 1], ![1, 0]])
  (by norm_num [Matrix.det_fin_two_of]), Matrix.mulVec_zero _, fun hmir ↦ one_ne_zero (hmir.1
  (Fin.last 0))⟩
end SharpnessCounterexamples

end NumberTheory.Automorphic.ShalikaMirabolicSum
end
